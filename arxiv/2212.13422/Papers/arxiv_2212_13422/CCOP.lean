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

public import PaperLib.LinearAlgebra.QuadraticForm.Signature
public import PaperLib.Optimization.NonlinearProgramming.SecondOrderNecessity
public import PaperLib.Optimization.SparseSphere.Basic
public import Mathlib.Analysis.Matrix.Spectrum

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.Dual

/-!
# Cardinality-Constrained Optimization Problems, M-Stationarity, and M-Index

Foundational theory of cardinality-constrained optimization problems (CCOPs) from Sections 1–2 of
Lämmel and Shikhman ("Global aspects of the continuous reformulation for cardinality-constrained
optimization problems", arXiv:2212.13422), together with the local minimizer vanishing-index theorem
(Lemma 3 of Lämmel and Shikhman's CCOP Morse-theory paper), all proved in Lean with standard axioms.

## Main declarations

- `Papers.arxiv_2212_13422.eVec`, `Papers.arxiv_2212_13422.vanishingSet`: standard basis vectors
  and vanishing support $I_0(x)$ in `EuclideanSpace ℝ (Fin n)`.
- `Papers.arxiv_2212_13422.CCOP`, `CCOP.IsSmooth`, `CCOP.IsSmoothAt`, `CCOP.IsFeasible`,
  `CCOP.feasibleSet`, `CCOP.activeIneq`: CCOP data $(f, h, g, s)$, $C^2$ regularity, feasibility,
  and active inequality indices $Q_0(x)$.
- `CCOP.branchNLP`, `CCOP.HasCCLICQ`: local equality branch NLP and CC-LICQ
  (`hasCCLICQ_iff_nonlinearProgram_hasLICQ`).
- `CCOPMultipliers`, `CCOP.IsMStationaryAt`, `CCOP.IsMStationary`: M-stationarity multipliers and
  uniqueness under CC-LICQ (`existsUnique_multipliers_of_hasCCLICQ`).
- `CCOP.lagrangian`, `CCOP.tangentSpace`, `CCOP.hessianBilin`, `CCOP.hessianRestricted`: CCOP
  Lagrangian, tangent space $\mathcal{T}_{\bar x}$, and restricted Hessian bilinear form.
- `CCOP.IsNondegenerateMStatAt`, `CCOP.IsNondegenerateMStat`, `CCOP.quadraticIndex`,
  `CCOP.sparsityIndex`, `CCOP.mIndex`: nondegenerate M-stationarity (NDM1–NDM4), quadratic index
  $QI$ (`quadraticIndex_eq_card_neg_eigenvalues`), sparsity index $SI$, and M-index $MI = SI + QI$.
- `CCOP.IsNondegenerateMStatAt.mIndex_eq_zero_of_isLocalMinOn`,
  `CCOP.IsNondegenerateMStat.mIndex_eq_zero_of_isLocalMinOn`: vanishing of $SI$, $QI$, and $MI$
  at nondegenerate local minimizers with $s \le n$.

## Source correspondence

- Section 1 (CCOP formulation): `CCOP`, `CCOP.IsSmooth`, `CCOP.IsFeasible`, `CCOP.feasibleSet`.
- Section 2 (Active sets, CC-LICQ, M-stationarity): `CCOP.activeIneq`, `vanishingSet`,
  `CCOP.HasCCLICQ`, `CCOPMultipliers`, `CCOP.IsMStationaryAt`, `CCOP.IsMStationary`,
  `CCOP.existsUnique_multipliers_of_hasCCLICQ`.
- Section 2 (Lagrangian, tangent space, NDM1–NDM4, M-index): `CCOP.lagrangian`,
  `CCOP.tangentSpace`, `CCOP.hessianRestricted`, `CCOP.IsNondegenerateMStatAt`,
  `CCOP.IsNondegenerateMStat`, `CCOP.quadraticIndex`, `CCOP.sparsityIndex`, `CCOP.mIndex`,
  `CCOP.quadraticIndex_eq_card_neg_eigenvalues`.
- Local-minimizer index theorem: `CCOP.IsNondegenerateMStatAt.mIndex_eq_zero_of_isLocalMinOn`,
  `CCOP.IsNondegenerateMStat.mIndex_eq_zero_of_isLocalMinOn`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set Matrix
open scoped Topology BigOperators Gradient InnerProductSpace ContDiff

namespace Papers.arxiv_2212_13422

/-! ### 1. Standard Coordinate Vectors, Vanishing Support Sets, and CCOP Problems -/

section CoordAndVanishing

/-- The $i$-th standard coordinate vector $e_i$ in `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def eVec {n : ℕ} (i : Fin n) : EuclideanSpace ℝ (Fin n) :=
  EuclideanSpace.single i (1 : ℝ)

theorem eVec_def {n : ℕ} (i : Fin n) : eVec i = EuclideanSpace.single i (1 : ℝ) := rfl
@[simp, grind =] theorem eVec_apply {n : ℕ} (i j : Fin n) :
    eVec i j = if j = i then (1 : ℝ) else 0 := by simp [eVec_def, PiLp.single_apply]
@[simp, grind =] theorem inner_eVec_left {n : ℕ} (i : Fin n) (v : EuclideanSpace ℝ (Fin n)) :
    ⟪eVec i, v⟫_ℝ = v i := by simp [eVec_def, EuclideanSpace.inner_single_left]
@[simp, grind =] theorem inner_eVec_right {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    ⟪v, eVec i⟫_ℝ = v i := by simp [eVec_def, EuclideanSpace.inner_single_right]
theorem eVec_ne_zero {n : ℕ} (i : Fin n) : eVec i ≠ 0 := fun h ↦ by
  have hi := congr_arg (fun v : EuclideanSpace ℝ (Fin n) ↦ v i) h; simp at hi
theorem linearIndependent_eVec {n : ℕ} : LinearIndependent ℝ (eVec (n := n)) := by
  rw [Fintype.linearIndependent_iff]; intro c hc i
  simpa [Finset.sum_apply] using congr_arg (fun v : EuclideanSpace ℝ (Fin n) ↦ v i) hc
theorem sum_smul_eVec_apply {n : ℕ} (S : Finset (Fin n)) (c : Fin n → ℝ) (j : Fin n) :
    (∑ i ∈ S, c i • eVec i) j = if j ∈ S then c j else 0 := by classical simp [Finset.sum_apply]
theorem eq_sum_eVec {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) : v = ∑ i : Fin n, v i • eVec i := by
  ext j; simp [Finset.sum_apply]
theorem fderiv_coord {n : ℕ} (i : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (fun y : EuclideanSpace ℝ (Fin n) ↦ y i) x = EuclideanSpace.proj (𝕜 := ℝ) i :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.fderiv
theorem gradient_coord {n : ℕ} (i : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    ∇ (fun y : EuclideanSpace ℝ (Fin n) ↦ y i) x = eVec i := by
  apply (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).injective
  rw [toDual_gradient, fderiv_coord]; ext v; simp

/-- The index set $I_0(x) = \{i \in \{0, \dots, n-1\} \mid x_i = 0\}$ of vanishing components. -/
noncomputable def vanishingSet {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) : Finset (Fin n) := by
  classical exact Finset.univ.filter fun i ↦ x i = 0
theorem vanishingSet_def {n : ℕ} (x : EuclideanSpace ℝ (Fin n))
    [DecidablePred fun i : Fin n ↦ x i = 0] :
    vanishingSet x = Finset.univ.filter fun i ↦ x i = 0 := by ext i; simp [vanishingSet]
@[simp, grind =] theorem mem_vanishingSet_iff {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} {i : Fin n} :
    i ∈ vanishingSet x ↔ x i = 0 := by classical simp [vanishingSet]
theorem card_vanishingSet_add_l0Norm {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    (vanishingSet x).card + x.l0Norm = n := by
  classical rw [vanishingSet_def, EuclideanSpace.l0Norm_def]
  simpa using Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
    (p := fun i ↦ x i = 0)
theorem card_vanishingSet_eq_sub_l0Norm {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    (vanishingSet x).card = n - x.l0Norm := by have h := card_vanishingSet_add_l0Norm x; omega
theorem l0Norm_le_s_iff_le_card_vanishingSet {n s : ℕ} (hs : s ≤ n)
    (x : EuclideanSpace ℝ (Fin n)) : x.l0Norm ≤ s ↔ n - s ≤ (vanishingSet x).card := by
  have h := card_vanishingSet_add_l0Norm x; omega
theorem nonempty_vanishingSet_of_l0Norm_le {n s : ℕ} (hs : s < n)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x.l0Norm ≤ s) : (vanishingSet x).Nonempty := by
  have h := card_vanishingSet_add_l0Norm x; rw [← Finset.card_pos]; omega
theorem sub_lt_card_vanishingSet_of_l0Norm_lt {n s : ℕ} (hs : s ≤ n)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x.l0Norm < s) : n - s < (vanishingSet x).card := by
  have h := card_vanishingSet_add_l0Norm x; omega
theorem eventually_vanishingSet_subset {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    ∀ᶠ y in 𝓝 x, vanishingSet y ⊆ vanishingSet x := by
  have hev : ∀ᶠ y in 𝓝 x, ∀ i : Fin n, y i = 0 → x i = 0 := Filter.eventually_all.2 fun i ↦ by
    by_cases hi : x i = 0
    · exact Eventually.of_forall fun _ _ ↦ hi
    · filter_upwards [(EuclideanSpace.proj (𝕜 := ℝ) i).continuous.continuousAt.eventually
        (isOpen_ne.mem_nhds hi)] with y hy hz using absurd hz hy
  filter_upwards [hev] with y hy i hi; rw [mem_vanishingSet_iff] at hi ⊢; exact hy i hi
theorem l0Norm_le_of_vanishingSet_subset {n : ℕ} {x y : EuclideanSpace ℝ (Fin n)}
    (hsub : vanishingSet x ⊆ vanishingSet y) : y.l0Norm ≤ x.l0Norm := by
  have hc := Finset.card_le_card hsub
  have hx := card_vanishingSet_add_l0Norm x; have hy := card_vanishingSet_add_l0Norm y; omega
theorem sum_vanishingSet_eq_sum {n : ℕ} {M : Type*} [AddCommMonoid M] [Module ℝ M]
    (x : EuclideanSpace ℝ (Fin n)) (γ : Fin n → ℝ) (v : Fin n → M)
    (hzero : ∀ i, i ∉ vanishingSet x → γ i = 0) :
    (∑ i ∈ vanishingSet x, γ i • v i) = ∑ i : Fin n, γ i • v i := by
  classical
  exact Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ by rw [hzero i hi, zero_smul]

end CoordAndVanishing

/-- A cardinality-constrained optimization problem (CCOP) over $\mathbb{R}^n$:
$\min \{ f(x) \mid h_p(x) = 0\ (p \in P),\ g_q(x) \ge 0\ (q \in Q),\ \|x\|_0 \le s \}$. -/
@[ext]
structure CCOP (n : ℕ) (P Q : Type*) where
  /-- Objective function $f : \mathbb{R}^n \to \mathbb{R}$. -/
  f : EuclideanSpace ℝ (Fin n) → ℝ
  /-- Equality constraint functions $h_p : \mathbb{R}^n \to \mathbb{R}$ ($p \in P$). -/
  h : P → EuclideanSpace ℝ (Fin n) → ℝ
  /-- Inequality constraint functions $g_q : \mathbb{R}^n \to \mathbb{R}$ ($q \in Q$). -/
  g : Q → EuclideanSpace ℝ (Fin n) → ℝ
  /-- Sparsity upper bound $s \in \mathbb{N}$ ($\|x\|_0 \le s$). -/
  s : ℕ

namespace CCOP

section SmoothAndFeasible
variable {n : ℕ} {P Q : Type*}

/-- Local $C^2$ regularity of all defining functions of a CCOP at `x`. -/
def IsSmoothAt (C : CCOP n P Q) (x : EuclideanSpace ℝ (Fin n)) : Prop :=
  ContDiffAt ℝ 2 C.f x ∧ (∀ p, ContDiffAt ℝ 2 (C.h p) x) ∧ (∀ q, ContDiffAt ℝ 2 (C.g q) x)
theorem isSmoothAt_def (C : CCOP n P Q) (x : EuclideanSpace ℝ (Fin n)) :
    C.IsSmoothAt x = (ContDiffAt ℝ 2 C.f x ∧ (∀ p, ContDiffAt ℝ 2 (C.h p) x) ∧
      (∀ q, ContDiffAt ℝ 2 (C.g q) x)) := rfl
@[simp, grind =] theorem isSmoothAt_iff (C : CCOP n P Q) (x : EuclideanSpace ℝ (Fin n)) :
    C.IsSmoothAt x ↔ ContDiffAt ℝ 2 C.f x ∧ (∀ p, ContDiffAt ℝ 2 (C.h p) x) ∧
      (∀ q, ContDiffAt ℝ 2 (C.g q) x) := Iff.rfl
theorem IsSmoothAt.differentiableAt_f {C : CCOP n P Q} {x : EuclideanSpace ℝ (Fin n)}
    (hs : C.IsSmoothAt x) : DifferentiableAt ℝ C.f x := hs.1.differentiableAt (by norm_num)
theorem IsSmoothAt.continuousAt_g {C : CCOP n P Q} {x : EuclideanSpace ℝ (Fin n)}
    (hs : C.IsSmoothAt x) (q : Q) : ContinuousAt (C.g q) x := (hs.2.2 q).continuousAt

/-- Global $C^2$ regularity of all defining functions of a CCOP on $\mathbb{R}^n$. -/
def IsSmooth (C : CCOP n P Q) : Prop :=
  ContDiff ℝ 2 C.f ∧ (∀ p, ContDiff ℝ 2 (C.h p)) ∧ (∀ q, ContDiff ℝ 2 (C.g q))
theorem isSmooth_def (C : CCOP n P Q) : C.IsSmooth =
    (ContDiff ℝ 2 C.f ∧ (∀ p, ContDiff ℝ 2 (C.h p)) ∧ (∀ q, ContDiff ℝ 2 (C.g q))) := rfl
@[simp, grind =] theorem isSmooth_iff (C : CCOP n P Q) : C.IsSmooth ↔
    ContDiff ℝ 2 C.f ∧ (∀ p, ContDiff ℝ 2 (C.h p)) ∧ (∀ q, ContDiff ℝ 2 (C.g q)) := Iff.rfl
theorem IsSmooth.isSmoothAt {C : CCOP n P Q} (hs : C.IsSmooth)
    (x : EuclideanSpace ℝ (Fin n)) : C.IsSmoothAt x :=
  ⟨hs.1.contDiffAt, fun p ↦ (hs.2.1 p).contDiffAt, fun q ↦ (hs.2.2 q).contDiffAt⟩

/-- CCOP feasibility predicate at `x`: equality, inequality, and sparsity constraints hold. -/
def IsFeasible (C : CCOP n P Q) (x : EuclideanSpace ℝ (Fin n)) : Prop :=
  (∀ p, C.h p x = 0) ∧ (∀ q, 0 ≤ C.g q x) ∧ x.l0Norm ≤ C.s
theorem isFeasible_def (C : CCOP n P Q) (x : EuclideanSpace ℝ (Fin n)) :
    C.IsFeasible x = ((∀ p, C.h p x = 0) ∧ (∀ q, 0 ≤ C.g q x) ∧ x.l0Norm ≤ C.s) := rfl
@[simp, grind =] theorem isFeasible_iff (C : CCOP n P Q) (x : EuclideanSpace ℝ (Fin n)) :
    C.IsFeasible x ↔ (∀ p, C.h p x = 0) ∧ (∀ q, 0 ≤ C.g q x) ∧ x.l0Norm ≤ C.s := Iff.rfl
theorem IsFeasible.h_eq {C : CCOP n P Q} {x : EuclideanSpace ℝ (Fin n)}
    (hx : C.IsFeasible x) (p : P) : C.h p x = 0 := hx.1 p
theorem IsFeasible.g_nonneg {C : CCOP n P Q} {x : EuclideanSpace ℝ (Fin n)}
    (hx : C.IsFeasible x) (q : Q) : 0 ≤ C.g q x := hx.2.1 q
theorem IsFeasible.l0Norm_le {C : CCOP n P Q} {x : EuclideanSpace ℝ (Fin n)}
    (hx : C.IsFeasible x) : x.l0Norm ≤ C.s := hx.2.2

/-- The feasible set $\{x \in \mathbb{R}^n \mid C.\mathrm{IsFeasible}\,x\}$ of a CCOP. -/
def feasibleSet (C : CCOP n P Q) : Set (EuclideanSpace ℝ (Fin n)) := {x | C.IsFeasible x}
theorem feasibleSet_def (C : CCOP n P Q) : C.feasibleSet = {x | C.IsFeasible x} := rfl
@[simp, grind =] theorem mem_feasibleSet_iff (C : CCOP n P Q)
    {x : EuclideanSpace ℝ (Fin n)} : x ∈ C.feasibleSet ↔ C.IsFeasible x := Iff.rfl

end SmoothAndFeasible
section ActiveIneq
variable {n : ℕ} {P Q : Type*} [Fintype Q]

/-- The active inequality constraint index set $Q_0(x) = \{q \in Q \mid g_q(x) = 0\}$. -/
noncomputable def activeIneq (C : CCOP n P Q) (x : EuclideanSpace ℝ (Fin n)) : Finset Q := by
  classical exact Finset.univ.filter fun q ↦ C.g q x = 0

theorem activeIneq_def (C : CCOP n P Q) (x : EuclideanSpace ℝ (Fin n))
    [DecidablePred fun q : Q ↦ C.g q x = 0] :
    C.activeIneq x = Finset.univ.filter fun q ↦ C.g q x = 0 := by ext q; simp [activeIneq]
@[simp, grind =] theorem mem_activeIneq_iff (C : CCOP n P Q)
    {x : EuclideanSpace ℝ (Fin n)} {q : Q} : q ∈ C.activeIneq x ↔ C.g q x = 0 := by
  classical simp [activeIneq]
theorem IsFeasible.g_pos_of_not_mem_activeIneq {C : CCOP n P Q}
    {x : EuclideanSpace ℝ (Fin n)} (hx : C.IsFeasible x) {q : Q}
    (hq : q ∉ C.activeIneq x) : 0 < C.g q x :=
  lt_of_le_of_ne (hx.2.1 q) (Ne.symm ((C.mem_activeIneq_iff).not.1 hq))
theorem eventually_activeIneq_subset (C : CCOP n P Q) {x : EuclideanSpace ℝ (Fin n)}
    (hcont : ∀ q, ContinuousAt (C.g q) x) :
    ∀ᶠ y in 𝓝 x, C.activeIneq y ⊆ C.activeIneq x := by
  have hev : ∀ᶠ y in 𝓝 x, ∀ q : Q, C.g q y = 0 → C.g q x = 0 := Filter.eventually_all.2 fun q ↦ by
    by_cases hq : C.g q x = 0
    · exact Eventually.of_forall fun _ _ ↦ hq
    · filter_upwards [(hcont q).eventually (isOpen_ne.mem_nhds hq)] with y hy hz using absurd hz hy
  filter_upwards [hev] with y hy q hq; rw [mem_activeIneq_iff] at hq ⊢; exact hy q hq
theorem sum_activeIneq_eq_sum {M : Type*} [AddCommMonoid M] [Module ℝ M] (C : CCOP n P Q)
    (x : EuclideanSpace ℝ (Fin n)) (μ : Q → ℝ) (v : Q → M)
    (hzero : ∀ q, q ∉ C.activeIneq x → μ q = 0) :
    (∑ q ∈ C.activeIneq x, μ q • v q) = ∑ q : Q, μ q • v q := by
  classical
  exact Finset.sum_subset (Finset.subset_univ _) fun q _ hq ↦ by rw [hzero q hq, zero_smul]
end ActiveIneq
/-! ### 2. Branch Nonlinear Programs and CC-LICQ -/
section BranchNLP
variable {n : ℕ} {P Q : Type*} [Fintype Q]

/-- Equality-constrained nonlinear program obtained by locking the active inequality constraints
$g_q(x) = 0$ ($q \in Q_0(\bar x)$) and the vanishing coordinates $x_i = 0$ ($i \in I_0(\bar x)$). -/
noncomputable def branchNLP (C : CCOP n P Q) (xBar : EuclideanSpace ℝ (Fin n)) :
    Optimization.NonlinearProgram (EuclideanSpace ℝ (Fin n))
      (P ⊕ {q : Q // q ∈ C.activeIneq xBar} ⊕ {i : Fin n // i ∈ vanishingSet xBar}) Empty where
  obj := C.f
  eqCon := Sum.elim C.h (Sum.elim (fun q x ↦ C.g q.1 x) (fun i x ↦ x i.1))
  ineqCon := isEmptyElim

theorem branchNLP_def (C : CCOP n P Q) (xBar : EuclideanSpace ℝ (Fin n)) : C.branchNLP xBar =
    ⟨C.f, Sum.elim C.h (Sum.elim (fun q x ↦ C.g q.1 x) (fun i x ↦ x i.1)), isEmptyElim⟩ := rfl
@[simp, grind =] theorem branchNLP_obj (C : CCOP n P Q) (xBar : EuclideanSpace ℝ (Fin n)) :
    (C.branchNLP xBar).obj = C.f := rfl
@[simp, grind =] theorem branchNLP_eqCon_inl (C : CCOP n P Q) (xBar : EuclideanSpace ℝ (Fin n))
    (p : P) : (C.branchNLP xBar).eqCon (Sum.inl p) = C.h p := rfl
@[simp, grind =] theorem branchNLP_eqCon_inr_inl (C : CCOP n P Q)
    (xBar : EuclideanSpace ℝ (Fin n)) (q : {q : Q // q ∈ C.activeIneq xBar}) :
    (C.branchNLP xBar).eqCon (Sum.inr (Sum.inl q)) = fun x ↦ C.g q.1 x := rfl
@[simp, grind =] theorem branchNLP_eqCon_inr_inr (C : CCOP n P Q)
    (xBar : EuclideanSpace ℝ (Fin n)) (i : {i : Fin n // i ∈ vanishingSet xBar}) :
    (C.branchNLP xBar).eqCon (Sum.inr (Sum.inr i)) = fun x ↦ x i.1 := rfl
@[simp, grind =] theorem branchNLP_ineqCon (C : CCOP n P Q) (xBar : EuclideanSpace ℝ (Fin n)) :
    (C.branchNLP xBar).ineqCon = isEmptyElim := rfl
theorem branchNLP_isFeasible_self {C : CCOP n P Q} {xBar : EuclideanSpace ℝ (Fin n)}
    (hx : C.IsFeasible xBar) : (C.branchNLP xBar).IsFeasible xBar := ⟨fun k ↦ by
  rcases k with p | q | i <;>
    [exact hx.h_eq p; exact (C.mem_activeIneq_iff).1 q.2; exact (mem_vanishingSet_iff).1 i.2],
  isEmptyElim⟩
theorem branchNLP_contDiffAt {C : CCOP n P Q} {xBar x : EuclideanSpace ℝ (Fin n)}
    (hs : C.IsSmoothAt x) : ContDiffAt ℝ 2 (C.branchNLP xBar).obj x ∧
      ∀ k, ContDiffAt ℝ 2 ((C.branchNLP xBar).eqCon k) x := ⟨hs.1, fun k ↦ by
  rcases k with p | q | i
  · exact hs.2.1 p
  · exact hs.2.2 q.1
  · exact (EuclideanSpace.proj (𝕜 := ℝ) i.1).contDiff.contDiffAt⟩

private lemma eventually_inactive_g_pos {C : CCOP n P Q} {xBar : EuclideanSpace ℝ (Fin n)}
    (hx : C.IsFeasible xBar) (hcont : ∀ q, ContinuousAt (C.g q) xBar) :
    ∀ᶠ x in 𝓝 xBar, ∀ q : Q, q ∉ C.activeIneq xBar → 0 < C.g q x :=
  Filter.eventually_all.2 fun q ↦ by
    by_cases hq : q ∈ C.activeIneq xBar
    · exact Eventually.of_forall fun _ hnot ↦ absurd hq hnot
    · exact ((hcont q).eventually (Ioi_mem_nhds (hx.g_pos_of_not_mem_activeIneq hq))).mono
        fun _ hy _ ↦ hy

theorem branchNLP_eventually_feasibleSet_subset {C : CCOP n P Q}
    {xBar : EuclideanSpace ℝ (Fin n)} (hx : C.IsFeasible xBar)
    (hcont : ∀ q, ContinuousAt (C.g q) xBar) :
    ∀ᶠ x in 𝓝 xBar, x ∈ (C.branchNLP xBar).feasibleSet → x ∈ C.feasibleSet := by
  filter_upwards [eventually_inactive_g_pos hx hcont] with x hxpos hxbranch
  have hbf := ((C.branchNLP xBar).isFeasible_iff x).1 hxbranch
  refine ⟨fun p ↦ hbf.1 (Sum.inl p), fun q ↦ ?_,
    (l0Norm_le_of_vanishingSet_subset fun i hi ↦ by
      rw [mem_vanishingSet_iff]; exact hbf.1 (Sum.inr (Sum.inr ⟨i, hi⟩))).trans hx.l0Norm_le⟩
  by_cases hq : q ∈ C.activeIneq xBar
  · exact le_of_eq (hbf.1 (Sum.inr (Sum.inl ⟨q, hq⟩))).symm
  · exact (hxpos q hq).le

private noncomputable def branchNLPSub (C : CCOP n P Q) (xBar : EuclideanSpace ℝ (Fin n))
    (i₀ : Fin n) : Optimization.NonlinearProgram (EuclideanSpace ℝ (Fin n))
      (P ⊕ {q : Q // q ∈ C.activeIneq xBar} ⊕
        {i : Fin n // i ∈ (vanishingSet xBar).erase i₀}) Empty where
  obj := C.f
  eqCon := Sum.elim C.h (Sum.elim (fun q x ↦ C.g q.1 x) (fun i x ↦ x i.1))
  ineqCon := isEmptyElim

private lemma branchNLPSub_eventually_feasibleSet_subset {C : CCOP n P Q}
    {xBar : EuclideanSpace ℝ (Fin n)} (hx : C.IsFeasible xBar) (hs : C.s ≤ n)
    (hlt : xBar.l0Norm < C.s) {i₀ : Fin n} (hi₀ : i₀ ∈ vanishingSet xBar)
    (hcont : ∀ q, ContinuousAt (C.g q) xBar) :
    ∀ᶠ x in 𝓝 xBar, x ∈ (C.branchNLPSub xBar i₀).feasibleSet → x ∈ C.feasibleSet := by
  filter_upwards [eventually_inactive_g_pos hx hcont] with x hxpos hxbranch
  have hbf := ((C.branchNLPSub xBar i₀).isFeasible_iff x).1 hxbranch
  refine ⟨fun p ↦ hbf.1 (Sum.inl p), fun q ↦ ?_, ?_⟩
  · by_cases hq : q ∈ C.activeIneq xBar
    · exact le_of_eq (hbf.1 (Sum.inr (Sum.inl ⟨q, hq⟩))).symm
    · exact (hxpos q hq).le
  · have hcard := Finset.card_le_card fun i hi ↦ by
      rw [mem_vanishingSet_iff]; exact hbf.1 (Sum.inr (Sum.inr ⟨i, hi⟩))
    have herase := Finset.card_erase_of_mem hi₀
    have hxbar_card := card_vanishingSet_add_l0Norm xBar
    have hx_card := card_vanishingSet_add_l0Norm x; omega

end BranchNLP

section CCLICQ
variable {n : ℕ} {P Q : Type*} [Fintype Q]

/-- Cardinality-constrained linear independence constraint qualification (CC-LICQ) at `x`. -/
def HasCCLICQ (C : CCOP n P Q) (x : EuclideanSpace ℝ (Fin n)) : Prop :=
  LinearIndependent ℝ (Sum.elim (fun p : P ↦ ∇ (C.h p) x)
    (Sum.elim (fun q : {q : Q // q ∈ C.activeIneq x} ↦ ∇ (C.g q.1) x)
      (fun i : {i : Fin n // i ∈ vanishingSet x} ↦ eVec i.1)))

theorem hasCCLICQ_def (C : CCOP n P Q) (x : EuclideanSpace ℝ (Fin n)) :
    C.HasCCLICQ x = LinearIndependent ℝ (Sum.elim (fun p : P ↦ ∇ (C.h p) x)
      (Sum.elim (fun q : {q : Q // q ∈ C.activeIneq x} ↦ ∇ (C.g q.1) x)
        (fun i : {i : Fin n // i ∈ vanishingSet x} ↦ eVec i.1))) := rfl
@[simp, grind =] theorem hasCCLICQ_iff (C : CCOP n P Q) (x : EuclideanSpace ℝ (Fin n)) :
    C.HasCCLICQ x ↔ LinearIndependent ℝ (Sum.elim (fun p : P ↦ ∇ (C.h p) x)
      (Sum.elim (fun q : {q : Q // q ∈ C.activeIneq x} ↦ ∇ (C.g q.1) x)
        (fun i : {i : Fin n // i ∈ vanishingSet x} ↦ eVec i.1))) := Iff.rfl

theorem hasCCLICQ_iff_fderiv (C : CCOP n P Q) (x : EuclideanSpace ℝ (Fin n)) :
    C.HasCCLICQ x ↔ LinearIndependent ℝ (Sum.elim (fun p : P ↦ fderiv ℝ (C.h p) x)
      (Sum.elim (fun q : {q : Q // q ∈ C.activeIneq x} ↦ fderiv ℝ (C.g q.1) x)
        (fun i : {i : Fin n // i ∈ vanishingSet x} ↦ EuclideanSpace.proj (𝕜 := ℝ) i.1))) := by
  let e := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).toLinearEquiv
  have hcomp : Sum.elim (fun p : P ↦ fderiv ℝ (C.h p) x)
        (Sum.elim (fun q : {q : Q // q ∈ C.activeIneq x} ↦ fderiv ℝ (C.g q.1) x)
          (fun i : {i : Fin n // i ∈ vanishingSet x} ↦ EuclideanSpace.proj (𝕜 := ℝ) i.1)) =
      e.toLinearMap ∘ Sum.elim (fun p : P ↦ ∇ (C.h p) x)
        (Sum.elim (fun q : {q : Q // q ∈ C.activeIneq x} ↦ ∇ (C.g q.1) x)
          (fun i : {i : Fin n // i ∈ vanishingSet x} ↦ eVec i.1)) := by
    funext k; rcases k with p | q | i <;> [simp [e]; simp [e]; (ext v; simp [e])]
  rw [hasCCLICQ_iff, hcomp]
  exact ⟨fun h ↦ h.map' e.toLinearMap e.ker, fun h ↦ h.of_comp e.toLinearMap⟩

theorem hasCCLICQ_iff_forall_sum_eq_zero [Fintype P] (C : CCOP n P Q)
    (x : EuclideanSpace ℝ (Fin n)) :
    C.HasCCLICQ x ↔
      ∀ (lam : P → ℝ) (mu : Q → ℝ) (gamma : Fin n → ℝ),
        (∀ q, q ∉ C.activeIneq x → mu q = 0) → (∀ i, i ∉ vanishingSet x → gamma i = 0) →
        (∑ p : P, lam p • ∇ (C.h p) x) + (∑ q ∈ C.activeIneq x, mu q • ∇ (C.g q) x) +
          (∑ i ∈ vanishingSet x, gamma i • eVec i) = 0 →
        lam = 0 ∧ mu = 0 ∧ gamma = 0 := by
  classical
  rw [hasCCLICQ_iff, Fintype.linearIndependent_iff]
  refine ⟨fun hlicq lam mu gamma hmu hgamma hsum ↦ ?_, fun hall c hcsum ↦ ?_⟩
  · have hc := hlicq (Sum.elim lam (Sum.elim (fun q ↦ mu q.1) (fun i ↦ gamma i.1))) (by
      rw [Fintype.sum_sum_type, Fintype.sum_sum_type]; simp only [Sum.elim_inl, Sum.elim_inr]
      rw [Finset.sum_coe_sort (C.activeIneq x) (fun q ↦ mu q • ∇ (C.g q) x),
        Finset.sum_coe_sort (vanishingSet x) (fun i ↦ gamma i • eVec i)]
      simpa [add_assoc] using hsum)
    exact ⟨funext fun p ↦ hc (Sum.inl p),
      funext fun q ↦ if hq : q ∈ C.activeIneq x then hc (Sum.inr (Sum.inl ⟨q, hq⟩)) else hmu q hq,
      funext fun i ↦ if hi : i ∈ vanishingSet x then hc (Sum.inr (Sum.inr ⟨i, hi⟩)) else
        hgamma i hi⟩
  · let mu : Q → ℝ := fun q ↦
      if hq : q ∈ C.activeIneq x then c (Sum.inr (Sum.inl ⟨q, hq⟩)) else 0
    let gamma : Fin n → ℝ := fun i ↦
      if hi : i ∈ vanishingSet x then c (Sum.inr (Sum.inr ⟨i, hi⟩)) else 0
    have hsum' : (∑ p : P, c (Sum.inl p) • ∇ (C.h p) x) +
        (∑ q ∈ C.activeIneq x, mu q • ∇ (C.g q) x) + (∑ i ∈ vanishingSet x, gamma i • eVec i) =
        0 := by
      have hqsum : ∑ q ∈ C.activeIneq x, mu q • ∇ (C.g q) x =
          ∑ q : {q : Q // q ∈ C.activeIneq x}, c (Sum.inr (Sum.inl q)) • ∇ (C.g q.1) x := by
        rw [← Finset.sum_coe_sort (C.activeIneq x) (fun q ↦ mu q • ∇ (C.g q) x)]
        exact Finset.sum_congr rfl fun q _ ↦ by simp only [mu, q.2, ↓reduceDIte]
      have hisum : ∑ i ∈ vanishingSet x, gamma i • eVec i =
          ∑ i : {i : Fin n // i ∈ vanishingSet x}, c (Sum.inr (Sum.inr i)) • eVec i.1 := by
        rw [← Finset.sum_coe_sort (vanishingSet x) (fun i ↦ gamma i • eVec i)]
        exact Finset.sum_congr rfl fun i _ ↦ by simp only [gamma, i.2, ↓reduceDIte]
      rw [hqsum, hisum, add_assoc]; rw [Fintype.sum_sum_type, Fintype.sum_sum_type] at hcsum
      simpa using hcsum
    obtain ⟨hl, hm, hg⟩ := hall (fun p ↦ c (Sum.inl p)) mu gamma
      (fun q hq ↦ dite_eq_right_iff.2 fun hm ↦ absurd hm hq)
      (fun i hi ↦ dite_eq_right_iff.2 fun hm ↦ absurd hm hi) hsum'
    rintro (p | q | i)
    · exact congr_fun hl p
    · simpa only [mu, q.2, ↓reduceDIte, Subtype.coe_eta, Pi.zero_apply] using congr_fun hm q.1
    · simpa only [gamma, i.2, ↓reduceDIte, Subtype.coe_eta, Pi.zero_apply] using congr_fun hg i.1

theorem hasCCLICQ_iff_forall_sum_eq_zero_all [Fintype P] (C : CCOP n P Q)
    (x : EuclideanSpace ℝ (Fin n)) : C.HasCCLICQ x ↔
      ∀ (lam : P → ℝ) (mu : Q → ℝ) (gamma : Fin n → ℝ),
        (∀ q, q ∉ C.activeIneq x → mu q = 0) → (∀ i, i ∉ vanishingSet x → gamma i = 0) →
        (∑ p : P, lam p • ∇ (C.h p) x) + (∑ q : Q, mu q • ∇ (C.g q) x) +
          (∑ i : Fin n, gamma i • eVec i) = 0 →
        lam = 0 ∧ mu = 0 ∧ gamma = 0 := by
  rw [hasCCLICQ_iff_forall_sum_eq_zero]
  refine ⟨fun h lam mu gamma hmu hgamma hsum ↦ h lam mu gamma hmu hgamma ?_,
    fun h lam mu gamma hmu hgamma hsum ↦ h lam mu gamma hmu hgamma ?_⟩
  · rwa [C.sum_activeIneq_eq_sum x mu (fun q ↦ ∇ (C.g q) x) hmu,
      sum_vanishingSet_eq_sum x gamma eVec hgamma]
  · rwa [← C.sum_activeIneq_eq_sum x mu (fun q ↦ ∇ (C.g q) x) hmu,
      ← sum_vanishingSet_eq_sum x gamma eVec hgamma]

theorem hasCCLICQ_iff_nonlinearProgram_hasLICQ (C : CCOP n P Q)
    (x : EuclideanSpace ℝ (Fin n)) : (C.branchNLP x).HasLICQ x ↔ C.HasCCLICQ x := by
  rw [Optimization.NonlinearProgram.hasLICQ_iff, hasCCLICQ_iff_fderiv]
  let equiv : (P ⊕ {q : Q // q ∈ C.activeIneq x} ⊕ {i : Fin n // i ∈ vanishingSet x}) ≃
        ((P ⊕ {q : Q // q ∈ C.activeIneq x} ⊕ {i : Fin n // i ∈ vanishingSet x}) ⊕
          {j : Empty // (C.branchNLP x).ineqCon j x = 0}) := (Equiv.sumEmpty _ _).symm
  have hcomp : Sum.elim (fun p : P ↦ fderiv ℝ (C.h p) x)
        (Sum.elim (fun q : {q : Q // q ∈ C.activeIneq x} ↦ fderiv ℝ (C.g q.1) x)
          (fun i : {i : Fin n // i ∈ vanishingSet x} ↦ EuclideanSpace.proj (𝕜 := ℝ) i.1)) =
      (Sum.elim (fun k ↦ fderiv ℝ ((C.branchNLP x).eqCon k) x)
        (fun j : {j : Empty // (C.branchNLP x).ineqCon j x = 0} ↦
          fderiv ℝ ((C.branchNLP x).ineqCon j.1) x)) ∘ equiv := by
    funext k; rcases k with p | q | i <;> [rfl; rfl; exact (fderiv_coord i.1 x).symm]
  have hcomp' : Sum.elim (fun k ↦ fderiv ℝ ((C.branchNLP x).eqCon k) x)
        (fun j : {j : Empty // (C.branchNLP x).ineqCon j x = 0} ↦
          fderiv ℝ ((C.branchNLP x).ineqCon j.1) x) =
      (Sum.elim (fun p : P ↦ fderiv ℝ (C.h p) x)
        (Sum.elim (fun q : {q : Q // q ∈ C.activeIneq x} ↦ fderiv ℝ (C.g q.1) x)
          (fun i : {i : Fin n // i ∈ vanishingSet x} ↦ EuclideanSpace.proj (𝕜 := ℝ) i.1))) ∘
        equiv.symm := by
    funext k; rcases k with (p | q | i) | j <;>
      [rfl; rfl; exact fderiv_coord i.1 x; exact isEmptyElim j.1]
  exact ⟨fun h ↦ by rw [hcomp]; exact h.comp equiv equiv.injective,
    fun h ↦ by rw [hcomp']; exact h.comp equiv.symm equiv.symm.injective⟩

private lemma HasCCLICQ.branchNLPSub_hasLICQ {C : CCOP n P Q} {x : EuclideanSpace ℝ (Fin n)}
    (hlicq : C.HasCCLICQ x) (i₀ : Fin n) : (C.branchNLPSub x i₀).HasLICQ x := by
  have hbranch := (C.hasCCLICQ_iff_nonlinearProgram_hasLICQ x).2 hlicq
  rw [Optimization.NonlinearProgram.hasLICQ_iff] at hbranch ⊢
  let incl : ((P ⊕ {q : Q // q ∈ C.activeIneq x} ⊕
          {i : Fin n // i ∈ (vanishingSet x).erase i₀}) ⊕
        {j : Empty // (C.branchNLPSub x i₀).ineqCon j x = 0}) →
      ((P ⊕ {q : Q // q ∈ C.activeIneq x} ⊕ {i : Fin n // i ∈ vanishingSet x}) ⊕
        {j : Empty // (C.branchNLP x).ineqCon j x = 0})
    | Sum.inl (Sum.inl p) => Sum.inl (Sum.inl p)
    | Sum.inl (Sum.inr (Sum.inl q)) => Sum.inl (Sum.inr (Sum.inl q))
    | Sum.inl (Sum.inr (Sum.inr i)) =>
        Sum.inl (Sum.inr (Sum.inr ⟨i.1, Finset.erase_subset _ _ i.2⟩))
    | Sum.inr j => isEmptyElim j.1
  have hinj : Function.Injective incl := by
    rintro ((p₁ | q₁ | i₁) | j₁) ((p₂ | q₂ | i₂) | j₂) heq <;>
      first | exact isEmptyElim j₁.1 | exact isEmptyElim j₂.1 |
        (simp only [incl, Sum.inl.injEq, Sum.inr.injEq, Subtype.mk.injEq] at heq; try contradiction)
    · subst heq; rfl
    · subst heq; rfl
    · exact congrArg (fun z ↦ Sum.inl (Sum.inr (Sum.inr z))) (Subtype.ext heq)
  rw [show Sum.elim (fun k ↦ fderiv ℝ ((C.branchNLPSub x i₀).eqCon k) x)
        (fun j : {j : Empty // (C.branchNLPSub x i₀).ineqCon j x = 0} ↦
          fderiv ℝ ((C.branchNLPSub x i₀).ineqCon j.1) x) =
      (Sum.elim (fun k ↦ fderiv ℝ ((C.branchNLP x).eqCon k) x)
        (fun j : {j : Empty // (C.branchNLP x).ineqCon j x = 0} ↦
          fderiv ℝ ((C.branchNLP x).ineqCon j.1) x)) ∘ incl from by
    funext k; rcases k with (p | q | i) | j <;> [rfl; rfl; rfl; exact isEmptyElim j.1]]
  exact hbranch.comp incl hinj

end CCLICQ
end CCOP

/-! ### 3. M-Stationarity Multipliers and Uniqueness -/

/-- Lagrange multipliers $(\lambda, \mu, \gamma)$ for M-stationarity and the CCOP Lagrangian,
extended by zero off active inequality constraints and vanishing coordinates. -/
@[ext]
structure CCOPMultipliers (n : ℕ) (P Q : Type*) where
  /-- Multipliers $\bar \lambda_p$ ($p \in P$) for equality constraints. -/
  lam : P → ℝ
  /-- Multipliers $\bar \mu_q$ ($q \in Q$) for inequality constraints. -/
  mu : Q → ℝ
  /-- Multipliers $\bar \gamma_i$ ($i \in \{0, \dots, n-1\}$) for vanishing coordinates. -/
  gamma : Fin n → ℝ

namespace CCOPMultipliers
variable {n : ℕ} {P Q : Type*}

/-- Pack `CCOPMultipliers` into the equality-multiplier vector of `C.branchNLP x`. -/
noncomputable def toBranchMult (m : CCOPMultipliers n P Q) (C : CCOP n P Q) [Fintype Q]
    (x : EuclideanSpace ℝ (Fin n)) :
    P ⊕ {q : Q // q ∈ C.activeIneq x} ⊕ {i : Fin n // i ∈ vanishingSet x} → ℝ :=
  Sum.elim m.lam (Sum.elim (fun q ↦ m.mu q.1) (fun i ↦ m.gamma i.1))
theorem toBranchMult_def (m : CCOPMultipliers n P Q) (C : CCOP n P Q) [Fintype Q]
    (x : EuclideanSpace ℝ (Fin n)) : m.toBranchMult C x =
      Sum.elim m.lam (Sum.elim (fun q ↦ m.mu q.1) (fun i ↦ m.gamma i.1)) := rfl
@[simp, grind =] theorem toBranchMult_inl (m : CCOPMultipliers n P Q) (C : CCOP n P Q)
    [Fintype Q] (x : EuclideanSpace ℝ (Fin n)) (p : P) :
    m.toBranchMult C x (Sum.inl p) = m.lam p := rfl
@[simp, grind =] theorem toBranchMult_inr_inl (m : CCOPMultipliers n P Q) (C : CCOP n P Q)
    [Fintype Q] (x : EuclideanSpace ℝ (Fin n)) (q : {q : Q // q ∈ C.activeIneq x}) :
    m.toBranchMult C x (Sum.inr (Sum.inl q)) = m.mu q.1 := rfl
@[simp, grind =] theorem toBranchMult_inr_inr (m : CCOPMultipliers n P Q) (C : CCOP n P Q)
    [Fintype Q] (x : EuclideanSpace ℝ (Fin n)) (i : {i : Fin n // i ∈ vanishingSet x}) :
    m.toBranchMult C x (Sum.inr (Sum.inr i)) = m.gamma i.1 := rfl

/-- Construct `CCOPMultipliers` by zeroing `mu` off `C.activeIneq x` and `gamma` off
`vanishingSet x`. -/
noncomputable def restrictAt (C : CCOP n P Q) [Fintype Q] (x : EuclideanSpace ℝ (Fin n))
    (lam : P → ℝ) (mu : Q → ℝ) (gamma : Fin n → ℝ) : CCOPMultipliers n P Q where
  lam := lam
  mu := by classical exact fun q ↦ if q ∈ C.activeIneq x then mu q else 0
  gamma := by classical exact fun i ↦ if i ∈ vanishingSet x then gamma i else 0
theorem restrictAt_def (C : CCOP n P Q) [Fintype Q] (x : EuclideanSpace ℝ (Fin n))
    (lam : P → ℝ) (mu : Q → ℝ) (gamma : Fin n → ℝ) : restrictAt C x lam mu gamma =
      ⟨lam, fun q ↦ by classical exact if q ∈ C.activeIneq x then mu q else 0,
        fun i ↦ by classical exact if i ∈ vanishingSet x then gamma i else 0⟩ := rfl
@[simp, grind =] theorem restrictAt_lam (C : CCOP n P Q) [Fintype Q]
    (x : EuclideanSpace ℝ (Fin n)) (lam : P → ℝ) (mu : Q → ℝ) (gamma : Fin n → ℝ) (p : P) :
    (restrictAt C x lam mu gamma).lam p = lam p := rfl
@[simp, grind =] theorem restrictAt_mu_eq (C : CCOP n P Q) [Fintype Q]
    (x : EuclideanSpace ℝ (Fin n)) (lam : P → ℝ) (mu : Q → ℝ) (gamma : Fin n → ℝ) (q : Q) :
    (restrictAt C x lam mu gamma).mu q = if C.g q x = 0 then mu q else 0 := by
  classical simp [restrictAt]
@[simp, grind =] theorem restrictAt_gamma_eq (C : CCOP n P Q) [Fintype Q]
    (x : EuclideanSpace ℝ (Fin n)) (lam : P → ℝ) (mu : Q → ℝ) (gamma : Fin n → ℝ) (i : Fin n) :
    (restrictAt C x lam mu gamma).gamma i = if x i = 0 then gamma i else 0 := by
  classical simp [restrictAt]

end CCOPMultipliers

namespace CCOP

section MStationarity
variable {n : ℕ} {P Q : Type*} [Fintype P] [Fintype Q]

/-- M-stationarity of `C` at `x` with explicit multipliers `m`. -/
def IsMStationaryAt (C : CCOP n P Q) (x : EuclideanSpace ℝ (Fin n))
    (m : CCOPMultipliers n P Q) : Prop :=
  C.IsFeasible x ∧ (∀ q, C.g q x ≠ 0 → m.mu q = 0) ∧ (∀ i, x i ≠ 0 → m.gamma i = 0) ∧
    ∇ C.f x = (∑ p : P, m.lam p • ∇ (C.h p) x) +
      (∑ q ∈ C.activeIneq x, m.mu q • ∇ (C.g q) x) +
      (∑ i ∈ vanishingSet x, m.gamma i • eVec i) ∧ (∀ q, C.g q x = 0 → 0 ≤ m.mu q)

theorem isMStationaryAt_def (C : CCOP n P Q) (x : EuclideanSpace ℝ (Fin n))
    (m : CCOPMultipliers n P Q) : C.IsMStationaryAt x m =
      (C.IsFeasible x ∧ (∀ q, C.g q x ≠ 0 → m.mu q = 0) ∧ (∀ i, x i ≠ 0 → m.gamma i = 0) ∧
        ∇ C.f x = (∑ p : P, m.lam p • ∇ (C.h p) x) +
          (∑ q ∈ C.activeIneq x, m.mu q • ∇ (C.g q) x) +
          (∑ i ∈ vanishingSet x, m.gamma i • eVec i) ∧
        (∀ q, C.g q x = 0 → 0 ≤ m.mu q)) := rfl
@[simp, grind =] theorem isMStationaryAt_iff (C : CCOP n P Q) (x : EuclideanSpace ℝ (Fin n))
    (m : CCOPMultipliers n P Q) : C.IsMStationaryAt x m ↔
      C.IsFeasible x ∧ (∀ q, C.g q x ≠ 0 → m.mu q = 0) ∧ (∀ i, x i ≠ 0 → m.gamma i = 0) ∧
        ∇ C.f x = (∑ p : P, m.lam p • ∇ (C.h p) x) +
          (∑ q ∈ C.activeIneq x, m.mu q • ∇ (C.g q) x) +
          (∑ i ∈ vanishingSet x, m.gamma i • eVec i) ∧
        (∀ q, C.g q x = 0 → 0 ≤ m.mu q) := Iff.rfl
theorem isMStationaryAt_iff_active (C : CCOP n P Q) (x : EuclideanSpace ℝ (Fin n))
    (m : CCOPMultipliers n P Q) : C.IsMStationaryAt x m ↔
      C.IsFeasible x ∧ (∀ q, q ∉ C.activeIneq x → m.mu q = 0) ∧
        (∀ i, i ∉ vanishingSet x → m.gamma i = 0) ∧
        ∇ C.f x = (∑ p : P, m.lam p • ∇ (C.h p) x) +
          (∑ q ∈ C.activeIneq x, m.mu q • ∇ (C.g q) x) +
          (∑ i ∈ vanishingSet x, m.gamma i • eVec i) ∧
        (∀ q ∈ C.activeIneq x, 0 ≤ m.mu q) := by simp [isMStationaryAt_iff]
theorem IsMStationaryAt.isFeasible {C : CCOP n P Q} {x : EuclideanSpace ℝ (Fin n)}
    {m : CCOPMultipliers n P Q} (hm : C.IsMStationaryAt x m) : C.IsFeasible x := hm.1
theorem IsMStationaryAt.mu_eq_zero_of_not_mem {C : CCOP n P Q} {x : EuclideanSpace ℝ (Fin n)}
    {m : CCOPMultipliers n P Q} (hm : C.IsMStationaryAt x m) {q : Q}
    (hq : q ∉ C.activeIneq x) : m.mu q = 0 := hm.2.1 q ((C.mem_activeIneq_iff).not.1 hq)
theorem IsMStationaryAt.gamma_eq_zero_of_not_mem {C : CCOP n P Q}
    {x : EuclideanSpace ℝ (Fin n)} {m : CCOPMultipliers n P Q}
    (hm : C.IsMStationaryAt x m) {i : Fin n} (hi : i ∉ vanishingSet x) : m.gamma i = 0 :=
  hm.2.2.1 i ((mem_vanishingSet_iff).not.1 hi)
theorem IsMStationaryAt.grad_eq {C : CCOP n P Q} {x : EuclideanSpace ℝ (Fin n)}
    {m : CCOPMultipliers n P Q} (hm : C.IsMStationaryAt x m) :
    ∇ C.f x = (∑ p : P, m.lam p • ∇ (C.h p) x) +
      (∑ q ∈ C.activeIneq x, m.mu q • ∇ (C.g q) x) +
      (∑ i ∈ vanishingSet x, m.gamma i • eVec i) := hm.2.2.2.1
theorem IsMStationaryAt.mu_nonneg_of_mem {C : CCOP n P Q} {x : EuclideanSpace ℝ (Fin n)}
    {m : CCOPMultipliers n P Q} (hm : C.IsMStationaryAt x m) {q : Q}
    (hq : q ∈ C.activeIneq x) : 0 ≤ m.mu q := hm.2.2.2.2 q ((C.mem_activeIneq_iff).1 hq)
theorem IsMStationaryAt.mu_nonneg {C : CCOP n P Q} {x : EuclideanSpace ℝ (Fin n)}
    {m : CCOPMultipliers n P Q} (hm : C.IsMStationaryAt x m) (q : Q) : 0 ≤ m.mu q := by
  by_cases hq : q ∈ C.activeIneq x
  · exact hm.mu_nonneg_of_mem hq
  · rw [hm.mu_eq_zero_of_not_mem hq]

theorem isMStationaryAt_iff_fderiv (C : CCOP n P Q) (x : EuclideanSpace ℝ (Fin n))
    (m : CCOPMultipliers n P Q) : C.IsMStationaryAt x m ↔
      C.IsFeasible x ∧ (∀ q, q ∉ C.activeIneq x → m.mu q = 0) ∧
        (∀ i, i ∉ vanishingSet x → m.gamma i = 0) ∧
        fderiv ℝ C.f x = (∑ p : P, m.lam p • fderiv ℝ (C.h p) x) +
          (∑ q ∈ C.activeIneq x, m.mu q • fderiv ℝ (C.g q) x) +
          (∑ i ∈ vanishingSet x, m.gamma i • EuclideanSpace.proj (𝕜 := ℝ) i) ∧
        (∀ q ∈ C.activeIneq x, 0 ≤ m.mu q) := by
  have heq : InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))
        ((∑ p : P, m.lam p • ∇ (C.h p) x) + (∑ q ∈ C.activeIneq x, m.mu q • ∇ (C.g q) x) +
          (∑ i ∈ vanishingSet x, m.gamma i • eVec i)) =
      (∑ p : P, m.lam p • fderiv ℝ (C.h p) x) +
        (∑ q ∈ C.activeIneq x, m.mu q • fderiv ℝ (C.g q) x) +
        (∑ i ∈ vanishingSet x, m.gamma i • EuclideanSpace.proj (𝕜 := ℝ) i) := by
    simp only [map_add, map_sum, map_smul, toDual_gradient]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_; congr 1; ext v; simp
  rw [isMStationaryAt_iff_active]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    and_congr_left fun _ ↦ ?_
  rw [← heq, ← toDual_gradient (𝕜 := ℝ) (F := EuclideanSpace ℝ (Fin n)) (f := C.f) (x := x)]
  exact ⟨fun h ↦ congrArg (InnerProductSpace.toDual ℝ _) h,
    fun h ↦ (InnerProductSpace.toDual ℝ _).injective h⟩

theorem isMStationaryAt_iff_branchNLP_isKKTPoint (C : CCOP n P Q)
    (x : EuclideanSpace ℝ (Fin n)) (m : CCOPMultipliers n P Q) : C.IsMStationaryAt x m ↔
      C.IsFeasible x ∧ (∀ q, q ∉ C.activeIneq x → m.mu q = 0) ∧
        (∀ i, i ∉ vanishingSet x → m.gamma i = 0) ∧ (∀ q ∈ C.activeIneq x, 0 ≤ m.mu q) ∧
        (C.branchNLP x).IsKKTPoint x (m.toBranchMult C x) isEmptyElim := by
  rw [isMStationaryAt_iff_fderiv, Optimization.NonlinearProgram.isKKTPoint_iff]
  have hsum : (∑ k : P ⊕ {q : Q // q ∈ C.activeIneq x} ⊕ {i : Fin n // i ∈ vanishingSet x},
        m.toBranchMult C x k • fderiv ℝ ((C.branchNLP x).eqCon k) x) =
      (∑ p : P, m.lam p • fderiv ℝ (C.h p) x) +
        (∑ q ∈ C.activeIneq x, m.mu q • fderiv ℝ (C.g q) x) +
        (∑ i ∈ vanishingSet x, m.gamma i • EuclideanSpace.proj (𝕜 := ℝ) i) := by
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
    simp only [CCOPMultipliers.toBranchMult_inl, branchNLP_eqCon_inl,
      CCOPMultipliers.toBranchMult_inr_inl, branchNLP_eqCon_inr_inl,
      CCOPMultipliers.toBranchMult_inr_inr, branchNLP_eqCon_inr_inr]
    rw [Finset.sum_coe_sort (C.activeIneq x) (fun q ↦ m.mu q • fderiv ℝ (C.g q) x),
      Finset.sum_coe_sort (vanishingSet x) (fun i ↦ m.gamma i • fderiv ℝ (fun y ↦ y i) x)]
    have hcoord : (∑ i ∈ vanishingSet x,
          m.gamma i • fderiv ℝ (fun y : EuclideanSpace ℝ (Fin n) ↦ y i) x) =
        ∑ i ∈ vanishingSet x, m.gamma i • EuclideanSpace.proj (𝕜 := ℝ) i :=
      Finset.sum_congr rfl fun i _ ↦ by rw [fderiv_coord]
    rw [hcoord, add_assoc]
  exact ⟨fun ⟨hx, hmu, hgamma, hfd, hpos⟩ ↦ ⟨hx, hmu, hgamma, hpos, C.branchNLP_isFeasible_self hx,
      isEmptyElim, isEmptyElim, by
        rw [Fintype.sum_empty (ι := Empty), sub_zero, hsum, branchNLP_obj, ← hfd, sub_self]⟩,
    fun ⟨hx, hmu, hgamma, hpos, _, _, _, hstat⟩ ↦ ⟨hx, hmu, hgamma, by
      rw [Fintype.sum_empty (ι := Empty), sub_zero, hsum, branchNLP_obj, sub_eq_zero] at hstat
      exact hstat, hpos⟩⟩

/-- A point `x` is M-stationary for `C` if there exist multipliers `m` with
`C.IsMStationaryAt x m`. -/
def IsMStationary (C : CCOP n P Q) (x : EuclideanSpace ℝ (Fin n)) : Prop :=
  ∃ m : CCOPMultipliers n P Q, C.IsMStationaryAt x m
theorem isMStationary_def (C : CCOP n P Q) (x : EuclideanSpace ℝ (Fin n)) :
    C.IsMStationary x = ∃ m : CCOPMultipliers n P Q, C.IsMStationaryAt x m := rfl
@[simp, grind =] theorem isMStationary_iff (C : CCOP n P Q) (x : EuclideanSpace ℝ (Fin n)) :
    C.IsMStationary x ↔ ∃ m : CCOPMultipliers n P Q, C.IsMStationaryAt x m := Iff.rfl
theorem IsMStationaryAt.isMStationary {C : CCOP n P Q} {x : EuclideanSpace ℝ (Fin n)}
    {m : CCOPMultipliers n P Q} (hm : C.IsMStationaryAt x m) : C.IsMStationary x := ⟨m, hm⟩

/-- Under CC-LICQ, the M-stationarity multipliers at `x` are uniquely determined. -/
theorem IsMStationaryAt.unique_of_hasCCLICQ {C : CCOP n P Q}
    {x : EuclideanSpace ℝ (Fin n)} {m₁ m₂ : CCOPMultipliers n P Q}
    (hlicq : C.HasCCLICQ x) (h₁ : C.IsMStationaryAt x m₁)
    (h₂ : C.IsMStationaryAt x m₂) : m₁ = m₂ := by
  have hdiff : (∑ p : P, (m₁.lam - m₂.lam) p • ∇ (C.h p) x) +
      (∑ q ∈ C.activeIneq x, (m₁.mu - m₂.mu) q • ∇ (C.g q) x) +
      (∑ i ∈ vanishingSet x, (m₁.gamma - m₂.gamma) i • eVec i) = 0 := by
    have h0 : ((∑ p : P, m₁.lam p • ∇ (C.h p) x) +
          (∑ q ∈ C.activeIneq x, m₁.mu q • ∇ (C.g q) x) +
          (∑ i ∈ vanishingSet x, m₁.gamma i • eVec i)) -
        ((∑ p : P, m₂.lam p • ∇ (C.h p) x) + (∑ q ∈ C.activeIneq x, m₂.mu q • ∇ (C.g q) x) +
          (∑ i ∈ vanishingSet x, m₂.gamma i • eVec i)) = 0 := by
      rw [← h₁.grad_eq, ← h₂.grad_eq, sub_self]
    simp only [Pi.sub_apply, sub_smul, Finset.sum_sub_distrib]; rw [← h0]; abel
  obtain ⟨hl, hm, hg⟩ := (C.hasCCLICQ_iff_forall_sum_eq_zero x).1 hlicq
    (m₁.lam - m₂.lam) (m₁.mu - m₂.mu) (m₁.gamma - m₂.gamma)
    (fun q hq ↦ by simp [h₁.mu_eq_zero_of_not_mem hq, h₂.mu_eq_zero_of_not_mem hq])
    (fun i hi ↦ by simp [h₁.gamma_eq_zero_of_not_mem hi, h₂.gamma_eq_zero_of_not_mem hi]) hdiff
  exact CCOPMultipliers.ext (sub_eq_zero.1 hl) (sub_eq_zero.1 hm) (sub_eq_zero.1 hg)
theorem existsUnique_multipliers_of_hasCCLICQ {C : CCOP n P Q}
    {x : EuclideanSpace ℝ (Fin n)} (hlicq : C.HasCCLICQ x) (hstat : C.IsMStationary x) :
    ∃! m : CCOPMultipliers n P Q, C.IsMStationaryAt x m := by
  obtain ⟨m, hm⟩ := hstat; exact ⟨m, hm, fun m' hm' ↦ hm'.unique_of_hasCCLICQ hlicq hm⟩

end MStationarity

/-! ### 4. CCOP Lagrangian, Tangent Space, and Restricted Hessian -/

section LagrangianAndTangent
variable {n : ℕ} {P Q : Type*} [Fintype P] [Fintype Q]

/-- The CCOP Lagrangian at reference point `xBar` and multipliers `m`. -/
noncomputable def lagrangian (C : CCOP n P Q) (xBar : EuclideanSpace ℝ (Fin n))
    (m : CCOPMultipliers n P Q) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  C.f x - (∑ p : P, m.lam p * C.h p x) -
    (∑ q ∈ C.activeIneq xBar, m.mu q * C.g q x) - (∑ i ∈ vanishingSet xBar, m.gamma i * x i)
theorem lagrangian_def (C : CCOP n P Q) (xBar : EuclideanSpace ℝ (Fin n))
    (m : CCOPMultipliers n P Q) : C.lagrangian xBar m = fun x ↦
      C.f x - (∑ p : P, m.lam p * C.h p x) - (∑ q ∈ C.activeIneq xBar, m.mu q * C.g q x) -
        (∑ i ∈ vanishingSet xBar, m.gamma i * x i) := rfl
@[simp, grind =] theorem lagrangian_apply (C : CCOP n P Q) (xBar : EuclideanSpace ℝ (Fin n))
    (m : CCOPMultipliers n P Q) (x : EuclideanSpace ℝ (Fin n)) :
    C.lagrangian xBar m x = C.f x - (∑ p : P, m.lam p * C.h p x) -
      (∑ q ∈ C.activeIneq xBar, m.mu q * C.g q x) -
      (∑ i ∈ vanishingSet xBar, m.gamma i * x i) := rfl
theorem lagrangian_eq_branchNLP_lagrangian (C : CCOP n P Q)
    (xBar : EuclideanSpace ℝ (Fin n)) (m : CCOPMultipliers n P Q)
    (x : EuclideanSpace ℝ (Fin n)) : C.lagrangian xBar m x =
      (C.branchNLP xBar).lagrangian x (m.toBranchMult C xBar) isEmptyElim := by
  rw [lagrangian_apply, Optimization.NonlinearProgram.lagrangian_apply,
    Fintype.sum_empty (ι := Empty), sub_zero, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [branchNLP_obj, CCOPMultipliers.toBranchMult_inl, branchNLP_eqCon_inl,
    CCOPMultipliers.toBranchMult_inr_inl, branchNLP_eqCon_inr_inl,
    CCOPMultipliers.toBranchMult_inr_inr, branchNLP_eqCon_inr_inr]
  rw [Finset.sum_coe_sort (C.activeIneq xBar) (fun q ↦ m.mu q * C.g q x),
    Finset.sum_coe_sort (vanishingSet xBar) (fun i ↦ m.gamma i * x i)]; ring
theorem contDiffAt_lagrangian (C : CCOP n P Q) (xBar : EuclideanSpace ℝ (Fin n))
    (m : CCOPMultipliers n P Q) {x : EuclideanSpace ℝ (Fin n)} (hs : C.IsSmoothAt x) :
    ContDiffAt ℝ 2 (C.lagrangian xBar m) x := by
  have heq : C.lagrangian xBar m =
      fun y ↦ (C.branchNLP xBar).lagrangian y (m.toBranchMult C xBar) isEmptyElim :=
    funext fun y ↦ C.lagrangian_eq_branchNLP_lagrangian xBar m y
  rw [heq]; have hb := C.branchNLP_contDiffAt (xBar := xBar) hs
  exact (C.branchNLP xBar).contDiffAt_lagrangian _ isEmptyElim hb.1 hb.2 isEmptyElim
theorem fderiv_lagrangian (C : CCOP n P Q) (xBar : EuclideanSpace ℝ (Fin n))
    (m : CCOPMultipliers n P Q) {x : EuclideanSpace ℝ (Fin n)}
    (hf : DifferentiableAt ℝ C.f x) (hh : ∀ p, DifferentiableAt ℝ (C.h p) x)
    (hg : ∀ q, DifferentiableAt ℝ (C.g q) x) :
    fderiv ℝ (C.lagrangian xBar m) x =
      fderiv ℝ C.f x - (∑ p : P, m.lam p • fderiv ℝ (C.h p) x) -
        (∑ q ∈ C.activeIneq xBar, m.mu q • fderiv ℝ (C.g q) x) -
        (∑ i ∈ vanishingSet xBar, m.gamma i • EuclideanSpace.proj (𝕜 := ℝ) i) := by
  have heq : C.lagrangian xBar m = fun y ↦
      (C.branchNLP xBar).lagrangian y (m.toBranchMult C xBar) isEmptyElim :=
    funext fun y ↦ C.lagrangian_eq_branchNLP_lagrangian xBar m y
  have hbe : ∀ k, DifferentiableAt ℝ ((C.branchNLP xBar).eqCon k) x := fun k ↦ by
    rcases k with p | q | i <;>
      [exact hh p; exact hg q.1; exact (EuclideanSpace.proj (𝕜 := ℝ) i.1).differentiableAt]
  rw [heq, (C.branchNLP xBar).fderiv_lagrangian (m.toBranchMult C xBar) isEmptyElim hf hbe
    isEmptyElim, Fintype.sum_empty (ι := Empty), sub_zero, Fintype.sum_sum_type,
    Fintype.sum_sum_type]
  simp only [branchNLP_obj, CCOPMultipliers.toBranchMult_inl, branchNLP_eqCon_inl,
    CCOPMultipliers.toBranchMult_inr_inl, branchNLP_eqCon_inr_inl,
    CCOPMultipliers.toBranchMult_inr_inr, branchNLP_eqCon_inr_inr]
  rw [Finset.sum_coe_sort (C.activeIneq xBar) (fun q ↦ m.mu q • fderiv ℝ (C.g q) x),
    Finset.sum_coe_sort (vanishingSet xBar)
      (fun i ↦ m.gamma i • fderiv ℝ (fun y : EuclideanSpace ℝ (Fin n) ↦ y i) x)]
  have hcoord : (∑ i ∈ vanishingSet xBar,
        m.gamma i • fderiv ℝ (fun y : EuclideanSpace ℝ (Fin n) ↦ y i) x) =
      ∑ i ∈ vanishingSet xBar, m.gamma i • EuclideanSpace.proj (𝕜 := ℝ) i :=
    Finset.sum_congr rfl fun i _ ↦ by rw [fderiv_coord]
  rw [hcoord]; abel
theorem gradient_lagrangian (C : CCOP n P Q) (xBar : EuclideanSpace ℝ (Fin n))
    (m : CCOPMultipliers n P Q) {x : EuclideanSpace ℝ (Fin n)}
    (hf : DifferentiableAt ℝ C.f x) (hh : ∀ p, DifferentiableAt ℝ (C.h p) x)
    (hg : ∀ q, DifferentiableAt ℝ (C.g q) x) :
    ∇ (C.lagrangian xBar m) x = ∇ C.f x - (∑ p : P, m.lam p • ∇ (C.h p) x) -
      (∑ q ∈ C.activeIneq xBar, m.mu q • ∇ (C.g q) x) -
      (∑ i ∈ vanishingSet xBar, m.gamma i • eVec i) := by
  apply (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).injective
  simp only [map_sub, map_sum, map_smul, toDual_gradient, C.fderiv_lagrangian xBar m hf hh hg]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_; congr 1; ext v; simp
theorem fderiv_lagrangian_self_eq_zero {C : CCOP n P Q}
    {xBar : EuclideanSpace ℝ (Fin n)} {m : CCOPMultipliers n P Q}
    (hm : C.IsMStationaryAt xBar m) (hf : DifferentiableAt ℝ C.f xBar)
    (hh : ∀ p, DifferentiableAt ℝ (C.h p) xBar) (hg : ∀ q, DifferentiableAt ℝ (C.g q) xBar) :
    fderiv ℝ (C.lagrangian xBar m) xBar = 0 := by
  rw [C.fderiv_lagrangian xBar m hf hh hg, ((C.isMStationaryAt_iff_fderiv xBar m).1 hm).2.2.2.1]
  abel

end LagrangianAndTangent

section TangentAndHessian
variable {n : ℕ} {P Q : Type*}

/-- The CCOP tangent space $\mathcal{T}_{\bar x}$ at `xBar`. -/
noncomputable def tangentSpace (C : CCOP n P Q) (xBar : EuclideanSpace ℝ (Fin n)) :
    Submodule ℝ (EuclideanSpace ℝ (Fin n)) where
  carrier := {ξ | (∀ p, fderiv ℝ (C.h p) xBar ξ = 0) ∧
    (∀ q, C.g q xBar = 0 → fderiv ℝ (C.g q) xBar ξ = 0) ∧ (∀ i, xBar i = 0 → ξ i = 0)}
  add_mem' ha hb := ⟨fun p ↦ by rw [map_add, ha.1 p, hb.1 p, add_zero],
    fun q hq ↦ by rw [map_add, ha.2.1 q hq, hb.2.1 q hq, add_zero],
    fun i hi ↦ by simp [ha.2.2 i hi, hb.2.2 i hi]⟩
  zero_mem' := ⟨fun _ ↦ map_zero _, fun _ _ ↦ map_zero _, fun _ _ ↦ rfl⟩
  smul_mem' _ _ ha := ⟨fun p ↦ by rw [map_smul, ha.1 p, smul_zero],
    fun q hq ↦ by rw [map_smul, ha.2.1 q hq, smul_zero], fun i hi ↦ by simp [ha.2.2 i hi]⟩
theorem tangentSpace_def (C : CCOP n P Q) (xBar : EuclideanSpace ℝ (Fin n)) :
    (C.tangentSpace xBar : Set (EuclideanSpace ℝ (Fin n))) =
      {ξ | (∀ p, fderiv ℝ (C.h p) xBar ξ = 0) ∧
        (∀ q, C.g q xBar = 0 → fderiv ℝ (C.g q) xBar ξ = 0) ∧
        (∀ i, xBar i = 0 → ξ i = 0)} := rfl
@[simp, grind =] theorem mem_tangentSpace_iff (C : CCOP n P Q)
    {xBar ξ : EuclideanSpace ℝ (Fin n)} :
    ξ ∈ C.tangentSpace xBar ↔ (∀ p, fderiv ℝ (C.h p) xBar ξ = 0) ∧
      (∀ q, C.g q xBar = 0 → fderiv ℝ (C.g q) xBar ξ = 0) ∧
      (∀ i, xBar i = 0 → ξ i = 0) := Iff.rfl
theorem mem_tangentSpace_iff_active [Fintype Q] (C : CCOP n P Q)
    {xBar ξ : EuclideanSpace ℝ (Fin n)} :
    ξ ∈ C.tangentSpace xBar ↔ (∀ p, fderiv ℝ (C.h p) xBar ξ = 0) ∧
      (∀ q ∈ C.activeIneq xBar, fderiv ℝ (C.g q) xBar ξ = 0) ∧
      (∀ i ∈ vanishingSet xBar, ξ i = 0) := by simp [mem_tangentSpace_iff]
theorem mem_tangentSpace_iff_gradient [Fintype Q] (C : CCOP n P Q)
    {xBar ξ : EuclideanSpace ℝ (Fin n)} :
    ξ ∈ C.tangentSpace xBar ↔ (∀ p, ⟪∇ (C.h p) xBar, ξ⟫_ℝ = 0) ∧
      (∀ q ∈ C.activeIneq xBar, ⟪∇ (C.g q) xBar, ξ⟫_ℝ = 0) ∧
      (∀ i ∈ vanishingSet xBar, ⟪eVec i, ξ⟫_ℝ = 0) := by
  have hi : ∀ (φ : EuclideanSpace ℝ (Fin n) → ℝ), ⟪∇ φ xBar, ξ⟫_ℝ = fderiv ℝ φ xBar ξ :=
    fun φ ↦ by change InnerProductSpace.toDual ℝ _ (∇ φ xBar) ξ = _; simp [gradient]
  simp only [mem_tangentSpace_iff_active, hi, inner_eVec_left]
theorem tangentSpace_eq_branchNLP_activeKernel [Fintype Q] (C : CCOP n P Q)
    (xBar : EuclideanSpace ℝ (Fin n)) :
    C.tangentSpace xBar = (C.branchNLP xBar).activeKernel xBar := by
  ext ξ; rw [C.mem_tangentSpace_iff_active, Optimization.NonlinearProgram.mem_activeKernel_iff]
  refine ⟨fun ⟨hh, hg, hx⟩ ↦ ⟨fun k ↦ ?_, fun j ↦ isEmptyElim j⟩,
    fun ⟨hk, _⟩ ↦ ⟨fun p ↦ hk (Sum.inl p), fun q hq ↦ hk (Sum.inr (Sum.inl ⟨q, hq⟩)),
      fun i hi ↦ by simpa [fderiv_coord] using hk (Sum.inr (Sum.inr ⟨i, hi⟩))⟩⟩
  rcases k with p | q | i <;> [exact hh p; exact hg q.1 q.2; simpa [fderiv_coord] using hx i.1 i.2]

variable [Fintype P] [Fintype Q]

/-- The ambient second Fréchet derivative of `C.lagrangian xBar m` at `xBar`. -/
noncomputable def hessianBilin (C : CCOP n P Q) (xBar : EuclideanSpace ℝ (Fin n))
    (m : CCOPMultipliers n P Q) : LinearMap.BilinForm ℝ (EuclideanSpace ℝ (Fin n)) :=
  LinearMap.mk₂ ℝ (fun u v ↦ fderiv ℝ (fderiv ℝ (C.lagrangian xBar m)) xBar u v)
    (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
theorem hessianBilin_def (C : CCOP n P Q) (xBar : EuclideanSpace ℝ (Fin n))
    (m : CCOPMultipliers n P Q) : C.hessianBilin xBar m = LinearMap.mk₂ ℝ
      (fun u v ↦ fderiv ℝ (fderiv ℝ (C.lagrangian xBar m)) xBar u v) (fun _ _ _ ↦ by simp)
      (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) := rfl
@[simp, grind =] theorem hessianBilin_apply (C : CCOP n P Q) (xBar : EuclideanSpace ℝ (Fin n))
    (m : CCOPMultipliers n P Q) (u v : EuclideanSpace ℝ (Fin n)) :
    C.hessianBilin xBar m u v = fderiv ℝ (fderiv ℝ (C.lagrangian xBar m)) xBar u v := rfl
theorem hessianBilin_eq_branchNLP (C : CCOP n P Q) (xBar : EuclideanSpace ℝ (Fin n))
    (m : CCOPMultipliers n P Q) (u v : EuclideanSpace ℝ (Fin n)) : C.hessianBilin xBar m u v =
      (C.branchNLP xBar).lagrangianSecondDeriv xBar (m.toBranchMult C xBar) isEmptyElim u v := by
  rw [hessianBilin_apply, Optimization.NonlinearProgram.lagrangianSecondDeriv_apply,
    show C.lagrangian xBar m = fun y ↦
      (C.branchNLP xBar).lagrangian y (m.toBranchMult C xBar) isEmptyElim from
    funext fun y ↦ C.lagrangian_eq_branchNLP_lagrangian xBar m y]
theorem isSymm_hessianBilin {C : CCOP n P Q} {xBar : EuclideanSpace ℝ (Fin n)}
    (m : CCOPMultipliers n P Q) (hs : C.IsSmoothAt xBar) : (C.hessianBilin xBar m).IsSymm :=
  LinearMap.BilinForm.isSymm_iff.2 ⟨fun u v ↦
    (C.contDiffAt_lagrangian xBar m hs).isSymmSndFDerivAt (by norm_num) u v⟩
theorem hessianBilin_eq_sub {C : CCOP n P Q} {xBar : EuclideanSpace ℝ (Fin n)}
    (m : CCOPMultipliers n P Q) (hs : C.IsSmoothAt xBar) (u v : EuclideanSpace ℝ (Fin n)) :
    C.hessianBilin xBar m u v = fderiv ℝ (fderiv ℝ C.f) xBar u v -
      (∑ p : P, m.lam p * fderiv ℝ (fderiv ℝ (C.h p)) xBar u v) -
      (∑ q ∈ C.activeIneq xBar, m.mu q * fderiv ℝ (fderiv ℝ (C.g q)) xBar u v) := by
  rw [hessianBilin_eq_branchNLP]; have hb := C.branchNLP_contDiffAt (xBar := xBar) hs
  rw [(C.branchNLP xBar).lagrangianSecondDeriv_eq_sub (m.toBranchMult C xBar) isEmptyElim hb.1
    hb.2 isEmptyElim]
  simp only [sub_apply, FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul,
    Fintype.sum_empty, sub_zero]
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [branchNLP_obj, CCOPMultipliers.toBranchMult_inl, branchNLP_eqCon_inl,
    CCOPMultipliers.toBranchMult_inr_inl, branchNLP_eqCon_inr_inl,
    CCOPMultipliers.toBranchMult_inr_inr, branchNLP_eqCon_inr_inr]
  have hlin : (∑ i : {i : Fin n // i ∈ vanishingSet xBar},
      m.gamma i.1 * fderiv ℝ (fderiv ℝ (fun x : EuclideanSpace ℝ (Fin n) ↦ x i.1)) xBar u v) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by
      rw [show fderiv ℝ (fun x : EuclideanSpace ℝ (Fin n) ↦ x i.1) = fun _ ↦
          EuclideanSpace.proj (𝕜 := ℝ) i.1 from funext fun x ↦ fderiv_coord i.1 x,
        fderiv_const_apply]; simp
  rw [hlin, add_zero, Finset.sum_coe_sort (C.activeIneq xBar)
    (fun q ↦ m.mu q * fderiv ℝ (fderiv ℝ (C.g q)) xBar u v)]; ring

/-- The restricted second derivative $D^2 L(\bar x)\restriction_{\mathcal{T}_{\bar x}}$. -/
noncomputable def hessianRestricted (C : CCOP n P Q) (xBar : EuclideanSpace ℝ (Fin n))
    (m : CCOPMultipliers n P Q) : LinearMap.BilinForm ℝ (C.tangentSpace xBar) :=
  (C.hessianBilin xBar m).restrict (C.tangentSpace xBar)
theorem hessianRestricted_def (C : CCOP n P Q) (xBar : EuclideanSpace ℝ (Fin n))
    (m : CCOPMultipliers n P Q) :
    C.hessianRestricted xBar m = (C.hessianBilin xBar m).restrict (C.tangentSpace xBar) := rfl
@[simp, grind =] theorem hessianRestricted_apply (C : CCOP n P Q)
    (xBar : EuclideanSpace ℝ (Fin n)) (m : CCOPMultipliers n P Q) (u v : C.tangentSpace xBar) :
    C.hessianRestricted xBar m u v = fderiv ℝ (fderiv ℝ (C.lagrangian xBar m)) xBar u.1 v.1 := rfl
theorem isSymm_hessianRestricted {C : CCOP n P Q} {xBar : EuclideanSpace ℝ (Fin n)}
    (m : CCOPMultipliers n P Q) (hs : C.IsSmoothAt xBar) :
    (C.hessianRestricted xBar m).IsSymm :=
  LinearMap.BilinForm.isSymm_iff.2 ⟨fun u v ↦ (C.isSymm_hessianBilin m hs).eq u.1 v.1⟩
theorem hessianRestricted_eq_sub {C : CCOP n P Q} {xBar : EuclideanSpace ℝ (Fin n)}
    (m : CCOPMultipliers n P Q) (hs : C.IsSmoothAt xBar) (u v : C.tangentSpace xBar) :
    C.hessianRestricted xBar m u v = fderiv ℝ (fderiv ℝ C.f) xBar u.1 v.1 -
      (∑ p : P, m.lam p * fderiv ℝ (fderiv ℝ (C.h p)) xBar u.1 v.1) -
      (∑ q ∈ C.activeIneq xBar, m.mu q * fderiv ℝ (fderiv ℝ (C.g q)) xBar u.1 v.1) :=
  C.hessianBilin_eq_sub m hs u.1 v.1

end TangentAndHessian

/-! ### 5. Nondegenerate M-Stationarity, M-Index, and Spectral Equivalence -/

section NondegenerateAndMIndex

section IndicesBasic
variable {n : ℕ} {P Q : Type*}

/-- The sparsity index ($SI$) at `xBar`: $s - \|\bar x\|_0$. -/
noncomputable def sparsityIndex (C : CCOP n P Q) (xBar : EuclideanSpace ℝ (Fin n)) : ℕ :=
  C.s - xBar.l0Norm
theorem sparsityIndex_def (C : CCOP n P Q) (xBar : EuclideanSpace ℝ (Fin n)) :
    C.sparsityIndex xBar = C.s - xBar.l0Norm := rfl
theorem exists_orthonormalBasis_tangentSpace (C : CCOP n P Q) (xBar : EuclideanSpace ℝ (Fin n)) :
    Nonempty (OrthonormalBasis (Fin (Module.finrank ℝ (C.tangentSpace xBar))) ℝ
      (C.tangentSpace xBar)) := ⟨stdOrthonormalBasis ℝ (C.tangentSpace xBar)⟩

end IndicesBasic

variable {n : ℕ} {P Q : Type*} [Fintype P] [Fintype Q]

/-- Nondegenerate M-stationarity (NDM1–NDM4) at `(x, m)`. -/
def IsNondegenerateMStatAt (C : CCOP n P Q) (x : EuclideanSpace ℝ (Fin n))
    (m : CCOPMultipliers n P Q) : Prop :=
  C.IsMStationaryAt x m ∧ C.HasCCLICQ x ∧ (∀ q, C.g q x = 0 → 0 < m.mu q) ∧
    (x.l0Norm < C.s → ∀ i, x i = 0 → m.gamma i ≠ 0) ∧ (C.hessianRestricted x m).Nondegenerate
theorem isNondegenerateMStatAt_def (C : CCOP n P Q) (x : EuclideanSpace ℝ (Fin n))
    (m : CCOPMultipliers n P Q) : C.IsNondegenerateMStatAt x m =
      (C.IsMStationaryAt x m ∧ C.HasCCLICQ x ∧ (∀ q, C.g q x = 0 → 0 < m.mu q) ∧
        (x.l0Norm < C.s → ∀ i, x i = 0 → m.gamma i ≠ 0) ∧
        (C.hessianRestricted x m).Nondegenerate) := rfl
@[simp, grind =] theorem isNondegenerateMStatAt_iff (C : CCOP n P Q)
    (x : EuclideanSpace ℝ (Fin n)) (m : CCOPMultipliers n P Q) : C.IsNondegenerateMStatAt x m ↔
      C.IsMStationaryAt x m ∧ C.HasCCLICQ x ∧ (∀ q, C.g q x = 0 → 0 < m.mu q) ∧
        (x.l0Norm < C.s → ∀ i, x i = 0 → m.gamma i ≠ 0) ∧
        (C.hessianRestricted x m).Nondegenerate := Iff.rfl
theorem isNondegenerateMStatAt_iff_active (C : CCOP n P Q)
    (x : EuclideanSpace ℝ (Fin n)) (m : CCOPMultipliers n P Q) : C.IsNondegenerateMStatAt x m ↔
      C.IsMStationaryAt x m ∧ C.HasCCLICQ x ∧ (∀ q ∈ C.activeIneq x, 0 < m.mu q) ∧
        (x.l0Norm < C.s → ∀ i ∈ vanishingSet x, m.gamma i ≠ 0) ∧
        (C.hessianRestricted x m).Nondegenerate := by simp [isNondegenerateMStatAt_iff]
theorem IsNondegenerateMStatAt.isMStationaryAt {C : CCOP n P Q} {x : EuclideanSpace ℝ (Fin n)}
    {m : CCOPMultipliers n P Q} (h : C.IsNondegenerateMStatAt x m) : C.IsMStationaryAt x m := h.1
theorem IsNondegenerateMStatAt.hasCCLICQ {C : CCOP n P Q} {x : EuclideanSpace ℝ (Fin n)}
    {m : CCOPMultipliers n P Q} (h : C.IsNondegenerateMStatAt x m) : C.HasCCLICQ x := h.2.1
theorem IsNondegenerateMStatAt.mu_pos {C : CCOP n P Q} {x : EuclideanSpace ℝ (Fin n)}
    {m : CCOPMultipliers n P Q} (h : C.IsNondegenerateMStatAt x m) {q : Q}
    (hq : q ∈ C.activeIneq x) : 0 < m.mu q := h.2.2.1 q ((C.mem_activeIneq_iff).1 hq)
theorem IsNondegenerateMStatAt.gamma_ne_zero {C : CCOP n P Q} {x : EuclideanSpace ℝ (Fin n)}
    {m : CCOPMultipliers n P Q} (h : C.IsNondegenerateMStatAt x m) (hlt : x.l0Norm < C.s)
    {i : Fin n} (hi : i ∈ vanishingSet x) : m.gamma i ≠ 0 :=
  h.2.2.2.1 hlt i ((mem_vanishingSet_iff).1 hi)
theorem IsNondegenerateMStatAt.hessian_nondegenerate {C : CCOP n P Q}
    {x : EuclideanSpace ℝ (Fin n)} {m : CCOPMultipliers n P Q}
    (h : C.IsNondegenerateMStatAt x m) : (C.hessianRestricted x m).Nondegenerate := h.2.2.2.2

/-- A point `x` is nondegenerate M-stationary for `C` if NDM1–NDM4 hold for some `m`. -/
def IsNondegenerateMStat (C : CCOP n P Q) (x : EuclideanSpace ℝ (Fin n)) : Prop :=
  ∃ m : CCOPMultipliers n P Q, C.IsNondegenerateMStatAt x m
theorem isNondegenerateMStat_def (C : CCOP n P Q) (x : EuclideanSpace ℝ (Fin n)) :
    C.IsNondegenerateMStat x = ∃ m : CCOPMultipliers n P Q, C.IsNondegenerateMStatAt x m := rfl
@[simp, grind =] theorem isNondegenerateMStat_iff (C : CCOP n P Q)
    (x : EuclideanSpace ℝ (Fin n)) :
    C.IsNondegenerateMStat x ↔ ∃ m : CCOPMultipliers n P Q, C.IsNondegenerateMStatAt x m := Iff.rfl
theorem IsNondegenerateMStatAt.isNondegenerateMStat {C : CCOP n P Q}
    {x : EuclideanSpace ℝ (Fin n)} {m : CCOPMultipliers n P Q}
    (h : C.IsNondegenerateMStatAt x m) : C.IsNondegenerateMStat x := ⟨m, h⟩
theorem IsNondegenerateMStat.isMStationary {C : CCOP n P Q} {x : EuclideanSpace ℝ (Fin n)}
    (h : C.IsNondegenerateMStat x) : C.IsMStationary x := let ⟨m, hm⟩ := h; ⟨m, hm.isMStationaryAt⟩
theorem IsNondegenerateMStat.hasCCLICQ {C : CCOP n P Q} {x : EuclideanSpace ℝ (Fin n)}
    (h : C.IsNondegenerateMStat x) : C.HasCCLICQ x := let ⟨_, hm⟩ := h; hm.hasCCLICQ
theorem isNondegenerateMStat_iff_of_isMStationaryAt {C : CCOP n P Q}
    {x : EuclideanSpace ℝ (Fin n)} {m : CCOPMultipliers n P Q} (hm : C.IsMStationaryAt x m) :
    C.IsNondegenerateMStat x ↔ C.IsNondegenerateMStatAt x m :=
  ⟨fun ⟨_, hm'⟩ ↦ by rwa [hm.unique_of_hasCCLICQ hm'.hasCCLICQ hm'.isMStationaryAt], fun h ↦ ⟨m, h⟩⟩

/-- The quadratic index ($QI$) at `(xBar, m)`: negative index of inertia of
`C.hessianRestricted xBar m`. -/
noncomputable def quadraticIndex (C : CCOP n P Q) (xBar : EuclideanSpace ℝ (Fin n))
    (m : CCOPMultipliers n P Q) : ℕ := _root_.sigNeg (C.hessianRestricted xBar m).toQuadraticMap
theorem quadraticIndex_def (C : CCOP n P Q) (xBar : EuclideanSpace ℝ (Fin n))
    (m : CCOPMultipliers n P Q) :
    C.quadraticIndex xBar m = _root_.sigNeg (C.hessianRestricted xBar m).toQuadraticMap := rfl

/-- The M-index ($MI$) at `(xBar, m)`: sum $SI + QI$. -/
noncomputable def mIndex (C : CCOP n P Q) (xBar : EuclideanSpace ℝ (Fin n))
    (m : CCOPMultipliers n P Q) : ℕ := C.sparsityIndex xBar + C.quadraticIndex xBar m
theorem mIndex_def (C : CCOP n P Q) (xBar : EuclideanSpace ℝ (Fin n))
    (m : CCOPMultipliers n P Q) :
    C.mIndex xBar m = C.sparsityIndex xBar + C.quadraticIndex xBar m := rfl
theorem mIndex_eq (C : CCOP n P Q) (xBar : EuclideanSpace ℝ (Fin n))
    (m : CCOPMultipliers n P Q) :
    C.mIndex xBar m = (C.s - xBar.l0Norm) + C.quadraticIndex xBar m := rfl
theorem quadraticIndex_le_finrank (C : CCOP n P Q) (xBar : EuclideanSpace ℝ (Fin n))
    (m : CCOPMultipliers n P Q) :
    C.quadraticIndex xBar m ≤ Module.finrank ℝ (C.tangentSpace xBar) := by
  rw [quadraticIndex_def, ← sigPos_neg]; exact sigPos_le_finrank _

/-- Spectral characterization of the quadratic index in any orthonormal basis `b` of
`C.tangentSpace xBar`. -/
theorem quadraticIndex_eq_card_neg_eigenvalues {I : Type*} [Fintype I] [DecidableEq I]
    {C : CCOP n P Q} {xBar : EuclideanSpace ℝ (Fin n)} (m : CCOPMultipliers n P Q)
    (hs : C.IsSmoothAt xBar) (b : OrthonormalBasis I ℝ (C.tangentSpace xBar))
    (hG : ((C.hessianRestricted xBar m).toMatrix b.toBasis).IsHermitian :=
      Matrix.isHermitian_iff_isSymm.2 (Matrix.IsSymm.ext_iff.2 fun i j ↦ by
        simp only [LinearMap.BilinForm.toMatrix_apply]
        exact (C.isSymm_hessianRestricted m hs).eq (b j) (b i))) :
    C.quadraticIndex xBar m = (Finset.univ.filter fun i : I ↦ hG.eigenvalues i < 0).card := by
  let G : Matrix I I ℝ := (C.hessianRestricted xBar m).toMatrix b.toBasis
  have hG' : G.IsHermitian := hG
  rw [quadraticIndex_def, ← LinearMap.BilinForm.sigNeg_toMatrix b.toBasis]
  change _root_.sigNeg G.toQuadraticForm' = _
  let U : Matrix I I ℝ := (hG'.eigenvectorUnitary : Matrix I I ℝ)
  have hU_mul : Uᵀ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_star_mul_self hG'.eigenvectorUnitary
  have hdiag : Uᵀ * G * (Uᵀ)ᵀ = Matrix.diagonal hG'.eigenvalues := by
    simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial] using hG'.conjStarAlgAut_star_eigenvectorUnitary
  have hequiv : (Matrix.diagonal hG'.eigenvalues).toQuadraticForm'.Equivalent G.toQuadraticForm' :=
    by rw [← hdiag]; exact ⟨Matrix.isometryEquivCongr (Matrix.isUnit_det_of_mul_eq_one hU_mul) G⟩
  rw [← hequiv.sigNeg_eq, Matrix.toQuadraticForm'_diagonal, QuadraticForm.sigNeg_weightedSumSquares,
    Set.ncard_eq_toFinset_card', Set.toFinset_ofPred, Finset.card_filter]

theorem isPosSemidef_hessianRestricted_iff_quadraticIndex_eq_zero {C : CCOP n P Q}
    {xBar : EuclideanSpace ℝ (Fin n)} (m : CCOPMultipliers n P Q) :
    (∀ u : C.tangentSpace xBar, 0 ≤ C.hessianRestricted xBar m u u) ↔
      C.quadraticIndex xBar m = 0 := by
  simpa [quadraticIndex_def, LinearMap.BilinMap.toQuadraticMap_apply] using
    QuadraticForm.forall_nonneg_iff_sigNeg_eq_zero (C.hessianRestricted xBar m).toQuadraticMap

end NondegenerateAndMIndex

/-! ### 6. Vanishing M-Index at Nondegenerate Local Minimizers -/

section LocalMinZeroIndex
variable {n : ℕ} {P Q : Type*} [Fintype P] [Fintype Q]

/-- At a nondegenerate M-stationary local minimizer of a $C^2$ CCOP with $s \le n$, the
sparsity constraint is active (`xBar.l0Norm = C.s`). -/
theorem IsNondegenerateMStatAt.l0Norm_eq_s_of_isLocalMinOn {C : CCOP n P Q}
    {xBar : EuclideanSpace ℝ (Fin n)} {m : CCOPMultipliers n P Q} (hs : C.s ≤ n)
    (hSmooth : C.IsSmoothAt xBar) (hndm : C.IsNondegenerateMStatAt xBar m)
    (hmin : IsLocalMinOn C.f C.feasibleSet xBar) : xBar.l0Norm = C.s := by
  classical
  have hx := hndm.isMStationaryAt.isFeasible
  refine le_antisymm hx.l0Norm_le ?_; by_contra hnot
  have hlt : xBar.l0Norm < C.s := not_le.1 hnot
  have hcard_lt := sub_lt_card_vanishingSet_of_l0Norm_lt hs hlt
  obtain ⟨i₀, hi₀⟩ := Finset.card_pos.1 (by omega : 0 < (vanishingSet xBar).card)
  let P₀ := C.branchNLPSub xBar i₀
  have hP₀_feas : P₀.IsFeasible xBar := ⟨fun k ↦ by
    rcases k with p | q | i
    · exact hx.h_eq p
    · exact (C.mem_activeIneq_iff).1 q.2
    · exact (mem_vanishingSet_iff).1 (Finset.erase_subset _ _ i.2), isEmptyElim⟩
  have hP₀_min : IsLocalMinOn P₀.obj P₀.feasibleSet xBar := by
    rw [IsLocalMinOn, IsMinFilter, eventually_nhdsWithin_iff] at hmin ⊢
    filter_upwards [hmin, C.branchNLPSub_eventually_feasibleSet_subset hx hs hlt hi₀
      (fun q ↦ hSmooth.continuousAt_g q)] with x hxmin hxsub hxP₀ using hxmin (hxsub hxP₀)
  have hP₀_cd : ∀ k, ContDiffAt ℝ 1 (P₀.eqCon k) xBar := fun k ↦ by
    rcases k with p | q | i
    · exact (hSmooth.2.1 p).of_le one_le_two
    · exact (hSmooth.2.2 q.1).of_le one_le_two
    · exact ((EuclideanSpace.proj (𝕜 := ℝ) i.1).contDiff.contDiffAt).of_le one_le_two
  obtain ⟨μ₀, lam₀, hkkt₀⟩ := P₀.exists_isKKTPoint_of_isLocalMinOn_contDiffAt_hasLICQ
    hP₀_feas hP₀_min hSmooth.differentiableAt_f hP₀_cd isEmptyElim
    (hndm.hasCCLICQ.branchNLPSub_hasLICQ i₀)
  rw [show lam₀ = isEmptyElim from funext isEmptyElim] at hkkt₀
  have hkkt_grad := ((P₀.isKKTPoint_iff_gradient xBar μ₀ isEmptyElim).1 hkkt₀).2.2.2
  rw [Fintype.sum_empty (ι := Empty), sub_zero, sub_eq_zero] at hkkt_grad
  let lam' : P → ℝ := fun p ↦ μ₀ (Sum.inl p)
  let mu' : Q → ℝ := fun q ↦
    if hq : q ∈ C.activeIneq xBar then μ₀ (Sum.inr (Sum.inl ⟨q, hq⟩)) else 0
  let gamma' : Fin n → ℝ := fun i ↦
    if hi : i ∈ (vanishingSet xBar).erase i₀ then μ₀ (Sum.inr (Sum.inr ⟨i, hi⟩)) else 0
  have hmu'_zero : ∀ q, q ∉ C.activeIneq xBar → mu' q = 0 := fun q hq ↦
    dite_eq_right_iff.2 fun hm ↦ absurd hm hq
  have hgamma'_zero : ∀ i, i ∉ vanishingSet xBar → gamma' i = 0 := fun i hi ↦
    dite_eq_right_iff.2 fun hm ↦ absurd (Finset.erase_subset _ _ hm) hi
  have hgi₀' : gamma' i₀ = 0 := dite_eq_right_iff.2 fun hm ↦ absurd hm (Finset.notMem_erase _ _)
  have hgrad' : ∇ C.f xBar = (∑ p : P, lam' p • ∇ (C.h p) xBar) +
      (∑ q ∈ C.activeIneq xBar, mu' q • ∇ (C.g q) xBar) +
      (∑ i ∈ vanishingSet xBar, gamma' i • eVec i) := by
    have hq_sum : ∑ q ∈ C.activeIneq xBar, mu' q • ∇ (C.g q) xBar =
        ∑ q : {q : Q // q ∈ C.activeIneq xBar}, μ₀ (Sum.inr (Sum.inl q)) • ∇ (C.g q.1) xBar := by
      rw [← Finset.sum_coe_sort (C.activeIneq xBar) (fun q ↦ mu' q • ∇ (C.g q) xBar)]
      exact Finset.sum_congr rfl fun q _ ↦ by simp only [mu', q.2, ↓reduceDIte]
    have hi_sum : ∑ i ∈ vanishingSet xBar, gamma' i • eVec i =
        ∑ i : {i : Fin n // i ∈ (vanishingSet xBar).erase i₀},
          μ₀ (Sum.inr (Sum.inr i)) • eVec i.1 := by
      conv_lhs => rw [← Finset.insert_erase hi₀]
      rw [Finset.sum_insert (Finset.notMem_erase i₀ _), hgi₀', zero_smul, zero_add,
        ← Finset.sum_coe_sort ((vanishingSet xBar).erase i₀) (fun i ↦ gamma' i • eVec i)]
      exact Finset.sum_congr rfl fun i _ ↦ by simp only [gamma', i.2, ↓reduceDIte]
    rw [hq_sum, hi_sum, add_assoc]; rw [Fintype.sum_sum_type, Fintype.sum_sum_type] at hkkt_grad
    dsimp only [P₀, branchNLPSub] at hkkt_grad; simpa [gradient_coord] using hkkt_grad
  have hdiff : (∑ p : P, (m.lam - lam') p • ∇ (C.h p) xBar) +
      (∑ q ∈ C.activeIneq xBar, (m.mu - mu') q • ∇ (C.g q) xBar) +
      (∑ i ∈ vanishingSet xBar, (m.gamma - gamma') i • eVec i) = 0 := by
    simp only [Pi.sub_apply, sub_smul, Finset.sum_sub_distrib]
    have h0 : ((∑ p : P, m.lam p • ∇ (C.h p) xBar) +
        (∑ q ∈ C.activeIneq xBar, m.mu q • ∇ (C.g q) xBar) +
        (∑ i ∈ vanishingSet xBar, m.gamma i • eVec i)) -
      ((∑ p : P, lam' p • ∇ (C.h p) xBar) + (∑ q ∈ C.activeIneq xBar, mu' q • ∇ (C.g q) xBar) +
        (∑ i ∈ vanishingSet xBar, gamma' i • eVec i)) = 0 := by
      rw [← hndm.isMStationaryAt.grad_eq, ← hgrad', sub_self]
    rw [← h0]; abel
  obtain ⟨_, _, hgamma0⟩ := (C.hasCCLICQ_iff_forall_sum_eq_zero xBar).1 hndm.hasCCLICQ
    (m.lam - lam') (m.mu - mu') (m.gamma - gamma')
    (fun q hq ↦ by simp [hndm.isMStationaryAt.mu_eq_zero_of_not_mem hq, hmu'_zero q hq])
    (fun i hi ↦ by simp [hndm.isMStationaryAt.gamma_eq_zero_of_not_mem hi, hgamma'_zero i hi]) hdiff
  exact hndm.gamma_ne_zero hlt hi₀ (by simpa [hgi₀', sub_eq_zero] using congr_fun hgamma0 i₀)

theorem IsNondegenerateMStatAt.sparsityIndex_eq_zero_of_isLocalMinOn {C : CCOP n P Q}
    {xBar : EuclideanSpace ℝ (Fin n)} {m : CCOPMultipliers n P Q} (hs : C.s ≤ n)
    (hSmooth : C.IsSmoothAt xBar) (hndm : C.IsNondegenerateMStatAt xBar m)
    (hmin : IsLocalMinOn C.f C.feasibleSet xBar) : C.sparsityIndex xBar = 0 := by
  rw [sparsityIndex_def, hndm.l0Norm_eq_s_of_isLocalMinOn hs hSmooth hmin, Nat.sub_self]

theorem IsNondegenerateMStatAt.quadraticIndex_eq_zero_of_isLocalMinOn {C : CCOP n P Q}
    {xBar : EuclideanSpace ℝ (Fin n)} {m : CCOPMultipliers n P Q}
    (hSmooth : C.IsSmoothAt xBar) (hndm : C.IsNondegenerateMStatAt xBar m)
    (hmin : IsLocalMinOn C.f C.feasibleSet xBar) : C.quadraticIndex xBar m = 0 := by
  let P₁ := C.branchNLP xBar
  have hP₁_min : IsLocalMinOn P₁.obj P₁.feasibleSet xBar := by
    rw [IsLocalMinOn, IsMinFilter, eventually_nhdsWithin_iff] at hmin ⊢
    filter_upwards [hmin, C.branchNLP_eventually_feasibleSet_subset hndm.isMStationaryAt.isFeasible
      (fun q ↦ hSmooth.continuousAt_g q)] with x hxmin hxsub hxP₁ using hxmin (hxsub hxP₁)
  have hP₁_cd := C.branchNLP_contDiffAt (xBar := xBar) hSmooth
  refine (C.isPosSemidef_hessianRestricted_iff_quadraticIndex_eq_zero m).1 fun u ↦ ?_
  rw [hessianRestricted_apply, ← C.hessianBilin_apply xBar m u.1 u.1, C.hessianBilin_eq_branchNLP]
  exact P₁.lagrangianSecondDeriv_nonneg_of_isLocalMinOn_hasLICQ hP₁_min hP₁_cd.1 hP₁_cd.2
    ((C.hasCCLICQ_iff_nonlinearProgram_hasLICQ xBar).2 hndm.hasCCLICQ)
    ((C.isMStationaryAt_iff_branchNLP_isKKTPoint xBar m).1 hndm.isMStationaryAt).2.2.2.2
    (by rw [← C.tangentSpace_eq_branchNLP_activeKernel xBar]; exact u.2)

/-- **Vanishing M-index at nondegenerate local minimizers**: if `xBar` is a local minimizer of a
$C^2$ CCOP `C` with `C.s ≤ n` and is nondegenerate M-stationary with multiplier `m`, then
`C.mIndex xBar m = 0`. -/
theorem IsNondegenerateMStatAt.mIndex_eq_zero_of_isLocalMinOn {C : CCOP n P Q}
    {xBar : EuclideanSpace ℝ (Fin n)} {m : CCOPMultipliers n P Q} (hs : C.s ≤ n)
    (hSmooth : C.IsSmoothAt xBar) (hndm : C.IsNondegenerateMStatAt xBar m)
    (hmin : IsLocalMinOn C.f C.feasibleSet xBar) : C.mIndex xBar m = 0 := by
  rw [mIndex_def, hndm.sparsityIndex_eq_zero_of_isLocalMinOn hs hSmooth hmin,
    hndm.quadraticIndex_eq_zero_of_isLocalMinOn hSmooth hmin]

theorem IsNondegenerateMStat.l0Norm_eq_s_of_isLocalMinOn {C : CCOP n P Q}
    {xBar : EuclideanSpace ℝ (Fin n)} (hs : C.s ≤ n) (hSmooth : C.IsSmoothAt xBar)
    (hndm : C.IsNondegenerateMStat xBar) (hmin : IsLocalMinOn C.f C.feasibleSet xBar) :
    xBar.l0Norm = C.s := let ⟨_, hm⟩ := hndm; hm.l0Norm_eq_s_of_isLocalMinOn hs hSmooth hmin

theorem IsNondegenerateMStat.mIndex_eq_zero_of_isLocalMinOn {C : CCOP n P Q}
    {xBar : EuclideanSpace ℝ (Fin n)} (hs : C.s ≤ n) (hSmooth : C.IsSmoothAt xBar)
    (hndm : C.IsNondegenerateMStat xBar) (hmin : IsLocalMinOn C.f C.feasibleSet xBar) :
    ∃ m : CCOPMultipliers n P Q,
      C.IsNondegenerateMStatAt xBar m ∧ xBar.l0Norm = C.s ∧ C.mIndex xBar m = 0 :=
  let ⟨m, hm⟩ := hndm
  ⟨m, hm, hm.l0Norm_eq_s_of_isLocalMinOn hs hSmooth hmin,
    hm.mIndex_eq_zero_of_isLocalMinOn hs hSmooth hmin⟩

end LocalMinZeroIndex
end CCOP

end Papers.arxiv_2212_13422
