module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julia Grübel, Richard Krug, Martin Schmidt,
   Winnifried Wollner, "A Successive Linear Relaxation Method for MINLPs with Multivariate
   Lipschitz Continuous Nonlinearities", arXiv:2208.06444 (v1), https://arxiv.org/abs/2208.06444.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2208_06444.ProblemAndMaster

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.Compact

/-!
# Subproblem Separability and Hyperrectangular Box Splitting

This module formalizes under standard Lean axioms the $\lambda$-shrunk subproblem construction,
parallel separability under non-overlapping nonlinear variable index sets, and hyperrectangular
box splitting with cover preservation and $(1 - \lambda)$-width contraction.

## Main declarations

* `Papers.arxiv_2208_06444.hatShrinkLb`, `Papers.arxiv_2208_06444.hatShrinkUb`,
  `Papers.arxiv_2208_06444.hatOmegaBox`, `Papers.arxiv_2208_06444.tildeOmegaBox`:
  $\lambda$-shrunk box endpoints and subproblem domain restrictions.
* `Papers.arxiv_2208_06444.HasDisjointNonlinearIndices`,
  `Papers.arxiv_2208_06444.IsSubproblemFeasible`,
  `Papers.arxiv_2208_06444.IsSubproblemOptimal`,
  `Papers.arxiv_2208_06444.IsSepSubproblemFeasible`,
  `Papers.arxiv_2208_06444.IsSepSubproblemOptimal`,
  `Papers.arxiv_2208_06444.glueSepSolutions`: full and separated subproblem formulations,
  separability equivalence, feasibility, global attainment, and midpoint collapse at
  $\lambda = 1 / 2$.
* `Papers.arxiv_2208_06444.splitChildLb`, `Papers.arxiv_2208_06444.splitChildUb`,
  `Papers.arxiv_2208_06444.splitChildBox`, `Papers.arxiv_2208_06444.splitBoxSet`,
  `Papers.arxiv_2208_06444.refineBoxes`, `Papers.arxiv_2208_06444.refineDepths`,
  `Papers.arxiv_2208_06444.boxSplitPotential`: box splitting, cardinality $2^{l_i}$ for interior
  points, pairwise disjoint interiors, $(1 - \lambda)$ width contraction, indexed box cover
  refinement, and $2^{l_i}$-ary potential decrease.

## Source correspondence

* Section 3.2 (`\label{sec:constr-subprobl}`, `\eqref{eq:mult-problem-sub}`,
  `\eqref{eq:non-overlapping-indices}`, Lemma 3.3 `\eqref{eq:mult-problem-sub_sepa}`):
  `hatShrinkLb`, `hatShrinkUb`, `hatOmegaBox`, `tildeOmegaBox`, `HasDisjointNonlinearIndices`,
  `IsSubproblemFeasible`, `IsSubproblemOptimal`, `IsSepSubproblemFeasible`,
  `IsSepSubproblemOptimal`, `glueSepSolutions`, `isSubproblemOptimal_glueSepSolutions`,
  `isSepSubproblemOptimal_projAll_of_isSubproblemOptimal`.
* Section 3.3 (Proposition 3.4, Lemma 3.5, Remark 3.8): `splitChildLb`, `splitChildUb`,
  `splitBoxSet`, `refineBoxes`, `exists_isSubproblemFeasible`, `exists_isSubproblemOptimal`,
  `isSepSubproblemFeasible_half_iff`, `boxRhsWidth_splitChild_le`,
  `sum_boxSplitPotential_refineDepths`.

## Formalization Notes

None (child-box $(1 - \lambda)$-width contraction in `boxRhsWidth_splitChild_le` uses the
coordinatewise monotonicity hypothesis `IsMonotoneSeminorm` documented in
`Papers.arxiv_2208_06444.ProblemAndMaster`).
-/

@[expose] public section

namespace Papers.arxiv_2208_06444

open Matrix

/-! ### Coordinate-space box interiors and $\lambda$-shrunk sub-boxes -/

/-- The topological interior of a coordinate hyperrectangle `Set.Icc a b` in a finite product space
`ι → ℝ` consists precisely of strict coordinatewise interior points. -/
theorem interior_Icc_pi {ι : Type*} [Finite ι] (a b : ι → ℝ) :
    interior (Set.Icc a b) = {y : ι → ℝ | ∀ ℓ : ι, a ℓ < y ℓ ∧ y ℓ < b ℓ} := by
  have hEq : Set.Icc a b = Set.pi Set.univ fun ℓ : ι ↦ Set.Icc (a ℓ) (b ℓ) := by
    ext y; simp [Set.mem_Icc, Pi.le_def]
  rw [hEq, interior_pi_set Set.finite_univ]
  ext y; simp [interior_Icc]

/-- Lower endpoint `(1 - lam) • vLb + lam • vUb` of the $\lambda$-shrunk sub-box. -/
def hatShrinkLb {ι : Type*} (lam : ℝ) (vLb vUb : ι → ℝ) : ι → ℝ :=
  (1 - lam) • vLb + lam • vUb

/-- Upper endpoint `lam • vLb + (1 - lam) • vUb` of the $\lambda$-shrunk sub-box. -/
def hatShrinkUb {ι : Type*} (lam : ℝ) (vLb vUb : ι → ℝ) : ι → ℝ :=
  lam • vLb + (1 - lam) • vUb

theorem hatShrinkLb_def {ι : Type*} (lam : ℝ) (vLb vUb : ι → ℝ) :
    hatShrinkLb lam vLb vUb = (1 - lam) • vLb + lam • vUb := rfl
theorem hatShrinkUb_def {ι : Type*} (lam : ℝ) (vLb vUb : ι → ℝ) :
    hatShrinkUb lam vLb vUb = lam • vLb + (1 - lam) • vUb := rfl

@[simp, grind =] theorem hatShrinkLb_apply {ι : Type*} (lam : ℝ) (vLb vUb : ι → ℝ) (ℓ : ι) :
    hatShrinkLb lam vLb vUb ℓ = (1 - lam) * vLb ℓ + lam * vUb ℓ := rfl
@[simp, grind =] theorem hatShrinkUb_apply {ι : Type*} (lam : ℝ) (vLb vUb : ι → ℝ) (ℓ : ι) :
    hatShrinkUb lam vLb vUb ℓ = lam * vLb ℓ + (1 - lam) * vUb ℓ := rfl

theorem vLb_le_hatShrinkLb {ι : Type*} {lam : ℝ} {vLb vUb : ι → ℝ} (hlam : 0 ≤ lam)
    (hv : vLb ≤ vUb) : vLb ≤ hatShrinkLb lam vLb vUb := fun ℓ ↦ by
  simp only [hatShrinkLb_apply]; nlinarith [hv ℓ]

theorem hatShrinkLb_le_hatShrinkUb {ι : Type*} {lam : ℝ} {vLb vUb : ι → ℝ} (hlam : lam ≤ 1 / 2)
    (hv : vLb ≤ vUb) : hatShrinkLb lam vLb vUb ≤ hatShrinkUb lam vLb vUb := fun ℓ ↦ by
  simp only [hatShrinkLb_apply, hatShrinkUb_apply]; nlinarith [hv ℓ]

theorem hatShrinkUb_le_vUb {ι : Type*} {lam : ℝ} {vLb vUb : ι → ℝ} (hlam : 0 ≤ lam)
    (hv : vLb ≤ vUb) : hatShrinkUb lam vLb vUb ≤ vUb := fun ℓ ↦ by
  simp only [hatShrinkUb_apply]; nlinarith [hv ℓ]

theorem Icc_hatShrink_subset_Icc {ι : Type*} {lam : ℝ} {vLb vUb : ι → ℝ}
    (hlam : lam ∈ Set.Ioc (0 : ℝ) (1 / 2)) (hv : vLb ≤ vUb) :
    Set.Icc (hatShrinkLb lam vLb vUb) (hatShrinkUb lam vLb vUb) ⊆ Set.Icc vLb vUb :=
  Set.Icc_subset_Icc (vLb_le_hatShrinkLb hlam.1.le hv) (hatShrinkUb_le_vUb hlam.1.le hv)

theorem boxCenter_mem_Icc_hatShrink {ι : Type*} {lam : ℝ} {vLb vUb : ι → ℝ}
    (hlam : lam ≤ 1 / 2) (hv : vLb ≤ vUb) :
    boxCenter vLb vUb ∈ Set.Icc (hatShrinkLb lam vLb vUb) (hatShrinkUb lam vLb vUb) := by
  refine ⟨fun ℓ ↦ ?_, fun ℓ ↦ ?_⟩ <;>
    simp only [hatShrinkLb_apply, hatShrinkUb_apply, boxCenter_apply] <;> nlinarith [hv ℓ]

theorem strict_mem_of_mem_Icc_hatShrink {ι : Type*} {lam : ℝ} {vLb vUb x : ι → ℝ}
    (hlam : lam ∈ Set.Ioc (0 : ℝ) (1 / 2)) (hv : ∀ ℓ : ι, vLb ℓ < vUb ℓ)
    (hx : x ∈ Set.Icc (hatShrinkLb lam vLb vUb) (hatShrinkUb lam vLb vUb)) (ℓ : ι) :
    vLb ℓ < x ℓ ∧ x ℓ < vUb ℓ := by
  have h1 := hx.1 ℓ; have h2 := hx.2 ℓ
  simp only [hatShrinkLb_apply, hatShrinkUb_apply] at h1 h2
  exact ⟨by nlinarith [hv ℓ, hlam.1], by nlinarith [hv ℓ, hlam.1]⟩

theorem mem_interior_Icc_of_mem_Icc_hatShrink {ι : Type*} [Finite ι] {lam : ℝ}
    {vLb vUb x : ι → ℝ} (hlam : lam ∈ Set.Ioc (0 : ℝ) (1 / 2)) (hv : ∀ ℓ : ι, vLb ℓ < vUb ℓ)
    (hx : x ∈ Set.Icc (hatShrinkLb lam vLb vUb) (hatShrinkUb lam vLb vUb)) :
    x ∈ interior (Set.Icc vLb vUb) := by
  rw [interior_Icc_pi]; exact strict_mem_of_mem_Icc_hatShrink hlam hv hx

@[simp] theorem hatShrinkLb_inv_two {ι : Type*} (vLb vUb : ι → ℝ) :
    hatShrinkLb (2⁻¹ : ℝ) vLb vUb = boxCenter vLb vUb := by
  ext ℓ; simp only [hatShrinkLb_apply, boxCenter_apply]; ring

@[simp] theorem hatShrinkUb_inv_two {ι : Type*} (vLb vUb : ι → ℝ) :
    hatShrinkUb (2⁻¹ : ℝ) vLb vUb = boxCenter vLb vUb := by
  ext ℓ; simp only [hatShrinkUb_apply, boxCenter_apply]; ring

theorem hatShrinkLb_half {ι : Type*} (vLb vUb : ι → ℝ) :
    hatShrinkLb (1 / 2 : ℝ) vLb vUb = boxCenter vLb vUb := by
  rw [one_div]; exact hatShrinkLb_inv_two vLb vUb

theorem hatShrinkUb_half {ι : Type*} (vLb vUb : ι → ℝ) :
    hatShrinkUb (1 / 2 : ℝ) vLb vUb = boxCenter vLb vUb := by
  rw [one_div]; exact hatShrinkUb_inv_two vLb vUb

theorem Icc_hatShrink_half_eq_singleton {ι : Type*} (vLb vUb : ι → ℝ) :
    Set.Icc (hatShrinkLb (1 / 2 : ℝ) vLb vUb) (hatShrinkUb (1 / 2 : ℝ) vLb vUb) =
      {boxCenter vLb vUb} := by
  rw [hatShrinkLb_half, hatShrinkUb_half, Set.Icc_self]

/-! ### Subproblem regions $\hat{\Omega}_i^k(j)$ and $\tilde{\Omega}_i^k(j)$ -/

/-- Cylindrical $\lambda$-shrunk argument strip restricting the first component to
`Set.Icc (hatShrinkLb lam vLb vUb) (hatShrinkUb lam vLb vUb)`. -/
def hatOmegaBox {ι : Type*} (lam : ℝ) (vLb vUb : ι → ℝ) : Set ((ι → ℝ) × ℝ) :=
  {p | p.1 ∈ Set.Icc (hatShrinkLb lam vLb vUb) (hatShrinkUb lam vLb vUb)}

theorem hatOmegaBox_def {ι : Type*} (lam : ℝ) (vLb vUb : ι → ℝ) :
    hatOmegaBox lam vLb vUb =
      {p | p.1 ∈ Set.Icc (hatShrinkLb lam vLb vUb) (hatShrinkUb lam vLb vUb)} := rfl

@[simp, grind =] theorem mem_hatOmegaBox_iff {ι : Type*} {lam : ℝ} {vLb vUb : ι → ℝ}
    {p : (ι → ℝ) × ℝ} : p ∈ hatOmegaBox lam vLb vUb ↔
      p.1 ∈ Set.Icc (hatShrinkLb lam vLb vUb) (hatShrinkUb lam vLb vUb) := Iff.rfl

theorem isClosed_hatOmegaBox {ι : Type*} (lam : ℝ) (vLb vUb : ι → ℝ) :
    IsClosed (hatOmegaBox lam vLb vUb) := isClosed_Icc.preimage continuous_fst

/-- Shrunk graph-relaxation box `omegaBox f N L vLb vUb ∩ hatOmegaBox lam vLb vUb` used in the
subproblem. -/
def tildeOmegaBox {ι : Type*} (f : (ι → ℝ) → ℝ) (N : Seminorm ℝ (ι → ℝ)) (L lam : ℝ)
    (vLb vUb : ι → ℝ) : Set ((ι → ℝ) × ℝ) :=
  omegaBox f N L vLb vUb ∩ hatOmegaBox lam vLb vUb

theorem tildeOmegaBox_def {ι : Type*} (f : (ι → ℝ) → ℝ) (N : Seminorm ℝ (ι → ℝ)) (L lam : ℝ)
    (vLb vUb : ι → ℝ) :
    tildeOmegaBox f N L lam vLb vUb = omegaBox f N L vLb vUb ∩ hatOmegaBox lam vLb vUb := rfl

@[simp, grind =] theorem mem_tildeOmegaBox_iff {ι : Type*} {f : (ι → ℝ) → ℝ}
    {N : Seminorm ℝ (ι → ℝ)} {L lam : ℝ} {vLb vUb : ι → ℝ} {p : (ι → ℝ) × ℝ} :
    p ∈ tildeOmegaBox f N L lam vLb vUb ↔
      p ∈ omegaBox f N L vLb vUb ∧ p ∈ hatOmegaBox lam vLb vUb := Iff.rfl

theorem isClosed_tildeOmegaBox {ι : Type*} (f : (ι → ℝ) → ℝ) (N : Seminorm ℝ (ι → ℝ))
    (L lam : ℝ) (vLb vUb : ι → ℝ) : IsClosed (tildeOmegaBox f N L lam vLb vUb) :=
  (isClosed_omegaBox f N L vLb vUb).inter (isClosed_hatOmegaBox lam vLb vUb)

theorem isCompact_tildeOmegaBox {ι : Type*} (f : (ι → ℝ) → ℝ) (N : Seminorm ℝ (ι → ℝ))
    (L lam : ℝ) (vLb vUb : ι → ℝ) : IsCompact (tildeOmegaBox f N L lam vLb vUb) :=
  (isCompact_omegaBox f N L vLb vUb).inter_right (isClosed_hatOmegaBox lam vLb vUb)

/-! ### Subproblem formulation, non-overlapping index sets, and parallel separability -/

section Subproblem

variable {n m q p : ℕ}

/-- Pairwise disjointness of the combined nonlinear variable index sets
$I_i \cup \{r_i\}$ across $i \in [p]$. -/
def HasDisjointNonlinearIndices (P : MINLPData n m q p) : Prop :=
  Pairwise fun i j : Fin p ↦
    Disjoint (insert (P.rhsIndex i) (P.argIndices i)) (insert (P.rhsIndex j) (P.argIndices j))

theorem hasDisjointNonlinearIndices_def (P : MINLPData n m q p) :
    HasDisjointNonlinearIndices P = Pairwise fun i j : Fin p ↦
      Disjoint (insert (P.rhsIndex i) (P.argIndices i))
        (insert (P.rhsIndex j) (P.argIndices j)) := rfl

@[simp, grind =] theorem hasDisjointNonlinearIndices_iff {P : MINLPData n m q p} :
    HasDisjointNonlinearIndices P ↔ Pairwise fun i j : Fin p ↦
      Disjoint (insert (P.rhsIndex i) (P.argIndices i))
        (insert (P.rhsIndex j) (P.argIndices j)) := Iff.rfl

theorem hasDisjointNonlinearIndices_of_le_one (P : MINLPData n m q p) (hp : p ≤ 1) :
    HasDisjointNonlinearIndices P := fun _ _ _ ↦ by omega

theorem hasDisjointNonlinearIndices_benchmarkMINLP :
    HasDisjointNonlinearIndices benchmarkMINLP :=
  hasDisjointNonlinearIndices_of_le_one benchmarkMINLP le_rfl

/-- Squared Euclidean distance objective $\lVert \tilde{x} - x^k \rVert_2^2$ of the full
subproblem. -/
def subproblemObj (xk xTilde : Fin n ⊕ Fin m → ℝ) : ℝ :=
  ∑ idx : Fin n ⊕ Fin m, (xTilde idx - xk idx) ^ 2

theorem subproblemObj_def (xk xTilde : Fin n ⊕ Fin m → ℝ) :
    subproblemObj xk xTilde = ∑ idx : Fin n ⊕ Fin m, (xTilde idx - xk idx) ^ 2 := rfl
@[simp, grind =] theorem subproblemObj_apply (xk xTilde : Fin n ⊕ Fin m → ℝ) :
    subproblemObj xk xTilde = ∑ idx : Fin n ⊕ Fin m, (xTilde idx - xk idx) ^ 2 := rfl

/-- Feasibility of `xTilde : Fin n ⊕ Fin m → ℝ` for the full subproblem with active box selection
`jSel`. -/
def IsSubproblemFeasible (P : MINLPData n m q p)
    (N : (i : Fin p) → Seminorm ℝ (P.argIndices i → ℝ)) (lam : ℝ) (J : Fin p → ℕ)
    (boxes : (i : Fin p) → Fin (J i) → (P.argIndices i → ℝ) × (P.argIndices i → ℝ))
    (jSel : (i : Fin p) → Fin (J i)) (xTilde : Fin n ⊕ Fin m → ℝ) : Prop :=
  ∀ i : Fin p, P.nonlin i (projArgs (P.argIndices i) xTilde) = projRhs (P.rhsIndex i) xTilde ∧
    projAll (P.argIndices i) (P.rhsIndex i) xTilde ∈
      tildeOmegaBox (P.nonlin i) (N i) (P.lipConst i) lam
        (boxes i (jSel i)).1 (boxes i (jSel i)).2

theorem isSubproblemFeasible_def (P : MINLPData n m q p)
    (N : (i : Fin p) → Seminorm ℝ (P.argIndices i → ℝ)) (lam : ℝ) (J : Fin p → ℕ)
    (boxes : (i : Fin p) → Fin (J i) → (P.argIndices i → ℝ) × (P.argIndices i → ℝ))
    (jSel : (i : Fin p) → Fin (J i)) (xTilde : Fin n ⊕ Fin m → ℝ) :
    IsSubproblemFeasible P N lam J boxes jSel xTilde = ∀ i : Fin p,
      P.nonlin i (projArgs (P.argIndices i) xTilde) = projRhs (P.rhsIndex i) xTilde ∧
      projAll (P.argIndices i) (P.rhsIndex i) xTilde ∈
        tildeOmegaBox (P.nonlin i) (N i) (P.lipConst i) lam
          (boxes i (jSel i)).1 (boxes i (jSel i)).2 := rfl

@[simp, grind =] theorem isSubproblemFeasible_iff {P : MINLPData n m q p}
    {N : (i : Fin p) → Seminorm ℝ (P.argIndices i → ℝ)} {lam : ℝ} {J : Fin p → ℕ}
    {boxes : (i : Fin p) → Fin (J i) → (P.argIndices i → ℝ) × (P.argIndices i → ℝ)}
    {jSel : (i : Fin p) → Fin (J i)} {xTilde : Fin n ⊕ Fin m → ℝ} :
    IsSubproblemFeasible P N lam J boxes jSel xTilde ↔ ∀ i : Fin p,
      P.nonlin i (projArgs (P.argIndices i) xTilde) = projRhs (P.rhsIndex i) xTilde ∧
      projAll (P.argIndices i) (P.rhsIndex i) xTilde ∈
        tildeOmegaBox (P.nonlin i) (N i) (P.lipConst i) lam
          (boxes i (jSel i)).1 (boxes i (jSel i)).2 := Iff.rfl

/-- Global optimality of `xTilde` for the full subproblem around master iterate `xk`. -/
def IsSubproblemOptimal (P : MINLPData n m q p)
    (N : (i : Fin p) → Seminorm ℝ (P.argIndices i → ℝ)) (lam : ℝ) (J : Fin p → ℕ)
    (boxes : (i : Fin p) → Fin (J i) → (P.argIndices i → ℝ) × (P.argIndices i → ℝ))
    (jSel : (i : Fin p) → Fin (J i)) (xk xTilde : Fin n ⊕ Fin m → ℝ) : Prop :=
  IsSubproblemFeasible P N lam J boxes jSel xTilde ∧
    ∀ y : Fin n ⊕ Fin m → ℝ, IsSubproblemFeasible P N lam J boxes jSel y →
      subproblemObj xk xTilde ≤ subproblemObj xk y

theorem isSubproblemOptimal_def (P : MINLPData n m q p)
    (N : (i : Fin p) → Seminorm ℝ (P.argIndices i → ℝ)) (lam : ℝ) (J : Fin p → ℕ)
    (boxes : (i : Fin p) → Fin (J i) → (P.argIndices i → ℝ) × (P.argIndices i → ℝ))
    (jSel : (i : Fin p) → Fin (J i)) (xk xTilde : Fin n ⊕ Fin m → ℝ) :
    IsSubproblemOptimal P N lam J boxes jSel xk xTilde =
      (IsSubproblemFeasible P N lam J boxes jSel xTilde ∧
        ∀ y : Fin n ⊕ Fin m → ℝ, IsSubproblemFeasible P N lam J boxes jSel y →
          subproblemObj xk xTilde ≤ subproblemObj xk y) := rfl

@[simp, grind =] theorem isSubproblemOptimal_iff {P : MINLPData n m q p}
    {N : (i : Fin p) → Seminorm ℝ (P.argIndices i → ℝ)} {lam : ℝ} {J : Fin p → ℕ}
    {boxes : (i : Fin p) → Fin (J i) → (P.argIndices i → ℝ) × (P.argIndices i → ℝ)}
    {jSel : (i : Fin p) → Fin (J i)} {xk xTilde : Fin n ⊕ Fin m → ℝ} :
    IsSubproblemOptimal P N lam J boxes jSel xk xTilde ↔
      IsSubproblemFeasible P N lam J boxes jSel xTilde ∧
        ∀ y : Fin n ⊕ Fin m → ℝ, IsSubproblemFeasible P N lam J boxes jSel y →
          subproblemObj xk xTilde ≤ subproblemObj xk y := Iff.rfl

/-- Squared Euclidean distance objective $\lVert u - x_{\bar{I}_i}^k \rVert_2^2$ of the $i$-th
separated subproblem. -/
def sepSubproblemObj (P : MINLPData n m q p) (xk : Fin n ⊕ Fin m → ℝ) (i : Fin p)
    (u : (P.argIndices i → ℝ) × ℝ) : ℝ :=
  (∑ ℓ : P.argIndices i, (u.1 ℓ - projArgs (P.argIndices i) xk ℓ) ^ 2) +
    (u.2 - projRhs (P.rhsIndex i) xk) ^ 2

theorem sepSubproblemObj_def (P : MINLPData n m q p) (xk : Fin n ⊕ Fin m → ℝ) (i : Fin p)
    (u : (P.argIndices i → ℝ) × ℝ) : sepSubproblemObj P xk i u =
      (∑ ℓ : P.argIndices i, (u.1 ℓ - projArgs (P.argIndices i) xk ℓ) ^ 2) +
        (u.2 - projRhs (P.rhsIndex i) xk) ^ 2 := rfl
@[simp, grind =] theorem sepSubproblemObj_apply (P : MINLPData n m q p) (xk : Fin n ⊕ Fin m → ℝ)
    (i : Fin p) (u : (P.argIndices i → ℝ) × ℝ) : sepSubproblemObj P xk i u =
      (∑ ℓ : P.argIndices i, (u.1 ℓ - projArgs (P.argIndices i) xk ℓ) ^ 2) +
        (u.2 - projRhs (P.rhsIndex i) xk) ^ 2 := rfl

/-- Feasibility of `u : (P.argIndices i → ℝ) × ℝ` for the $i$-th separated subproblem on
`Set.Icc vLb vUb`. -/
def IsSepSubproblemFeasible (P : MINLPData n m q p)
    (N : (i : Fin p) → Seminorm ℝ (P.argIndices i → ℝ)) (lam : ℝ) (i : Fin p)
    (vLb vUb : P.argIndices i → ℝ) (u : (P.argIndices i → ℝ) × ℝ) : Prop :=
  P.nonlin i u.1 = u.2 ∧ u ∈ tildeOmegaBox (P.nonlin i) (N i) (P.lipConst i) lam vLb vUb

theorem isSepSubproblemFeasible_def (P : MINLPData n m q p)
    (N : (i : Fin p) → Seminorm ℝ (P.argIndices i → ℝ)) (lam : ℝ) (i : Fin p)
    (vLb vUb : P.argIndices i → ℝ) (u : (P.argIndices i → ℝ) × ℝ) :
    IsSepSubproblemFeasible P N lam i vLb vUb u = (P.nonlin i u.1 = u.2 ∧
      u ∈ tildeOmegaBox (P.nonlin i) (N i) (P.lipConst i) lam vLb vUb) := rfl
@[simp, grind =] theorem isSepSubproblemFeasible_iff {P : MINLPData n m q p}
    {N : (i : Fin p) → Seminorm ℝ (P.argIndices i → ℝ)} {lam : ℝ} {i : Fin p}
    {vLb vUb : P.argIndices i → ℝ} {u : (P.argIndices i → ℝ) × ℝ} :
    IsSepSubproblemFeasible P N lam i vLb vUb u ↔ P.nonlin i u.1 = u.2 ∧
      u ∈ tildeOmegaBox (P.nonlin i) (N i) (P.lipConst i) lam vLb vUb := Iff.rfl

/-- Global optimality of `u` for the $i$-th separated subproblem around master iterate `xk`. -/
def IsSepSubproblemOptimal (P : MINLPData n m q p)
    (N : (i : Fin p) → Seminorm ℝ (P.argIndices i → ℝ)) (lam : ℝ) (i : Fin p)
    (vLb vUb : P.argIndices i → ℝ) (xk : Fin n ⊕ Fin m → ℝ)
    (u : (P.argIndices i → ℝ) × ℝ) : Prop :=
  IsSepSubproblemFeasible P N lam i vLb vUb u ∧
    ∀ v : (P.argIndices i → ℝ) × ℝ, IsSepSubproblemFeasible P N lam i vLb vUb v →
      sepSubproblemObj P xk i u ≤ sepSubproblemObj P xk i v

theorem isSepSubproblemOptimal_def (P : MINLPData n m q p)
    (N : (i : Fin p) → Seminorm ℝ (P.argIndices i → ℝ)) (lam : ℝ) (i : Fin p)
    (vLb vUb : P.argIndices i → ℝ) (xk : Fin n ⊕ Fin m → ℝ)
    (u : (P.argIndices i → ℝ) × ℝ) :
    IsSepSubproblemOptimal P N lam i vLb vUb xk u =
      (IsSepSubproblemFeasible P N lam i vLb vUb u ∧
        ∀ v : (P.argIndices i → ℝ) × ℝ, IsSepSubproblemFeasible P N lam i vLb vUb v →
          sepSubproblemObj P xk i u ≤ sepSubproblemObj P xk i v) := rfl
@[simp, grind =] theorem isSepSubproblemOptimal_iff {P : MINLPData n m q p}
    {N : (i : Fin p) → Seminorm ℝ (P.argIndices i → ℝ)} {lam : ℝ} {i : Fin p}
    {vLb vUb : P.argIndices i → ℝ} {xk : Fin n ⊕ Fin m → ℝ} {u : (P.argIndices i → ℝ) × ℝ} :
    IsSepSubproblemOptimal P N lam i vLb vUb xk u ↔
      IsSepSubproblemFeasible P N lam i vLb vUb u ∧
        ∀ v : (P.argIndices i → ℝ) × ℝ, IsSepSubproblemFeasible P N lam i vLb vUb v →
          sepSubproblemObj P xk i u ≤ sepSubproblemObj P xk i v := Iff.rfl

/-- Assembles a full vector `Fin n ⊕ Fin m → ℝ` from separated subproblem candidates `u i` on
each `insert (P.rhsIndex i) (P.argIndices i)` while matching `xk` on all remaining coordinates. -/
noncomputable def glueSepSolutions (P : MINLPData n m q p) (xk : Fin n ⊕ Fin m → ℝ)
    (u : (i : Fin p) → (P.argIndices i → ℝ) × ℝ) : Fin n ⊕ Fin m → ℝ
  | Sum.inr k => xk (Sum.inr k)
  | Sum.inl r =>
    if h : ∃ i : Fin p, r ∈ insert (P.rhsIndex i) (P.argIndices i) then
      let i := Classical.choose h
      if hr : r ∈ P.argIndices i then (u i).1 ⟨r, hr⟩ else (u i).2
    else xk (Sum.inl r)

private theorem choose_eq_of_mem_insert {P : MINLPData n m q p}
    (hDisj : HasDisjointNonlinearIndices P) {i : Fin p} {r : Fin n}
    (hr : r ∈ insert (P.rhsIndex i) (P.argIndices i))
    (hEx : ∃ j : Fin p, r ∈ insert (P.rhsIndex j) (P.argIndices j)) :
    Classical.choose hEx = i := by
  by_contra hne
  exact Finset.disjoint_left.mp (hDisj hne) (Classical.choose_spec hEx) hr

private theorem glueSep_arg_eq {P : MINLPData n m q p}
    (u : (i : Fin p) → (P.argIndices i → ℝ) × ℝ) {i j : Fin p} (hij : j = i)
    (ℓ : P.argIndices i) (hr : ℓ.1 ∈ P.argIndices j) : (u j).1 ⟨ℓ.1, hr⟩ = (u i).1 ℓ := by
  cases hij; rfl

theorem glueSepSolutions_inl_arg {P : MINLPData n m q p} (hDisj : HasDisjointNonlinearIndices P)
    (xk : Fin n ⊕ Fin m → ℝ) (u : (i : Fin p) → (P.argIndices i → ℝ) × ℝ)
    (i : Fin p) (ℓ : P.argIndices i) :
    glueSepSolutions P xk u (Sum.inl ℓ.1) = (u i).1 ℓ := by
  have hMem : ℓ.1 ∈ insert (P.rhsIndex i) (P.argIndices i) := Finset.mem_insert_of_mem ℓ.2
  simp only [glueSepSolutions]; split_ifs with hEx hr
  · exact glueSep_arg_eq u (choose_eq_of_mem_insert hDisj hMem hEx) ℓ hr
  · exact False.elim (hr ((choose_eq_of_mem_insert hDisj hMem hEx).symm ▸ ℓ.2))
  · exact False.elim (hEx ⟨i, hMem⟩)

theorem glueSepSolutions_inl_rhs {P : MINLPData n m q p}
    (hRhs : ∀ i : Fin p, P.rhsIndex i ∉ P.argIndices i) (hDisj : HasDisjointNonlinearIndices P)
    (xk : Fin n ⊕ Fin m → ℝ) (u : (i : Fin p) → (P.argIndices i → ℝ) × ℝ) (i : Fin p) :
    glueSepSolutions P xk u (Sum.inl (P.rhsIndex i)) = (u i).2 := by
  have hMem : P.rhsIndex i ∈ insert (P.rhsIndex i) (P.argIndices i) := Finset.mem_insert_self _ _
  simp only [glueSepSolutions]; split_ifs with hEx hr
  · have hj := choose_eq_of_mem_insert hDisj hMem hEx; rw [hj] at hr; exact False.elim (hRhs i hr)
  · exact congrArg (fun k ↦ (u k).2) (choose_eq_of_mem_insert hDisj hMem hEx)
  · exact False.elim (hEx ⟨i, hMem⟩)

theorem glueSepSolutions_outside {P : MINLPData n m q p} (xk : Fin n ⊕ Fin m → ℝ)
    (u : (i : Fin p) → (P.argIndices i → ℝ) × ℝ) (idx : Fin n ⊕ Fin m)
    (hOut : ∀ i : Fin p, ∀ r : Fin n, idx = Sum.inl r →
      r ∉ insert (P.rhsIndex i) (P.argIndices i)) :
    glueSepSolutions P xk u idx = xk idx := by
  rcases idx with r | k
  · simp only [glueSepSolutions]; split_ifs with hEx
    · obtain ⟨i, hi⟩ := hEx; exact False.elim (hOut i r rfl hi)
    · obtain ⟨i, hi⟩ := hEx; exact False.elim (hOut i r rfl hi)
    · rfl
  · rfl

theorem projArgs_glueSepSolutions {P : MINLPData n m q p} (hDisj : HasDisjointNonlinearIndices P)
    (xk : Fin n ⊕ Fin m → ℝ) (u : (i : Fin p) → (P.argIndices i → ℝ) × ℝ) (i : Fin p) :
    projArgs (P.argIndices i) (glueSepSolutions P xk u) = (u i).1 := by
  ext ℓ; exact glueSepSolutions_inl_arg hDisj xk u i ℓ

theorem projRhs_glueSepSolutions {P : MINLPData n m q p}
    (hRhs : ∀ i : Fin p, P.rhsIndex i ∉ P.argIndices i) (hDisj : HasDisjointNonlinearIndices P)
    (xk : Fin n ⊕ Fin m → ℝ) (u : (i : Fin p) → (P.argIndices i → ℝ) × ℝ) (i : Fin p) :
    projRhs (P.rhsIndex i) (glueSepSolutions P xk u) = (u i).2 :=
  glueSepSolutions_inl_rhs hRhs hDisj xk u i

theorem projAll_glueSepSolutions {P : MINLPData n m q p}
    (hRhs : ∀ i : Fin p, P.rhsIndex i ∉ P.argIndices i) (hDisj : HasDisjointNonlinearIndices P)
    (xk : Fin n ⊕ Fin m → ℝ) (u : (i : Fin p) → (P.argIndices i → ℝ) × ℝ) (i : Fin p) :
    projAll (P.argIndices i) (P.rhsIndex i) (glueSepSolutions P xk u) = u i :=
  Prod.ext (projArgs_glueSepSolutions hDisj xk u i) (projRhs_glueSepSolutions hRhs hDisj xk u i)

private theorem sepSubproblemObj_projAll_eq_sum {P : MINLPData n m q p}
    (hRhs : ∀ i : Fin p, P.rhsIndex i ∉ P.argIndices i) (xk y : Fin n ⊕ Fin m → ℝ) (i : Fin p) :
    sepSubproblemObj P xk i (projAll (P.argIndices i) (P.rhsIndex i) y) =
      ∑ r ∈ insert (P.rhsIndex i) (P.argIndices i), (y (Sum.inl r) - xk (Sum.inl r)) ^ 2 := by
  rw [Finset.sum_insert (hRhs i), add_comm, sepSubproblemObj_apply, projAll_apply]
  congr 1; exact Finset.sum_coe_sort (P.argIndices i) fun r ↦ (y (Sum.inl r) - xk (Sum.inl r)) ^ 2

/-- For every `y : Fin n ⊕ Fin m → ℝ` under `HasDisjointNonlinearIndices`, the full subproblem
objective bounds from above the sum of separated objectives. -/
theorem sum_sepSubproblemObj_projAll_le {P : MINLPData n m q p}
    (hRhs : ∀ i : Fin p, P.rhsIndex i ∉ P.argIndices i) (hDisj : HasDisjointNonlinearIndices P)
    (xk y : Fin n ⊕ Fin m → ℝ) :
    ∑ i : Fin p, sepSubproblemObj P xk i (projAll (P.argIndices i) (P.rhsIndex i) y) ≤
      subproblemObj xk y := by
  have hEq : ∑ i : Fin p, sepSubproblemObj P xk i (projAll (P.argIndices i) (P.rhsIndex i) y) =
      ∑ r ∈ Finset.univ.biUnion (fun i : Fin p ↦ insert (P.rhsIndex i) (P.argIndices i)),
        (y (Sum.inl r) - xk (Sum.inl r)) ^ 2 := by
    rw [Finset.sum_biUnion (fun i _ j _ hij ↦ hDisj hij)]
    exact Finset.sum_congr rfl fun i _ ↦ sepSubproblemObj_projAll_eq_sum hRhs xk y i
  rw [hEq, subproblemObj_apply, Fintype.sum_sum_type]
  have hInl := Finset.sum_le_univ_sum_of_nonneg (s := Finset.univ.biUnion
    (fun i : Fin p ↦ insert (P.rhsIndex i) (P.argIndices i)))
    (fun r : Fin n ↦ sq_nonneg (y (Sum.inl r) - xk (Sum.inl r)))
  have hInr : 0 ≤ ∑ k : Fin m, (y (Sum.inr k) - xk (Sum.inr k)) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  linarith

/-- Objective decoupling identity for `glueSepSolutions`. -/
theorem subproblemObj_glueSepSolutions {P : MINLPData n m q p}
    (hRhs : ∀ i : Fin p, P.rhsIndex i ∉ P.argIndices i) (hDisj : HasDisjointNonlinearIndices P)
    (xk : Fin n ⊕ Fin m → ℝ) (u : (i : Fin p) → (P.argIndices i → ℝ) × ℝ) :
    subproblemObj xk (glueSepSolutions P xk u) = ∑ i : Fin p, sepSubproblemObj P xk i (u i) := by
  let xT := glueSepSolutions P xk u
  let S := Finset.univ.biUnion (fun i : Fin p ↦ insert (P.rhsIndex i) (P.argIndices i))
  rw [subproblemObj_apply, Fintype.sum_sum_type]
  have hInr : ∑ k : Fin m, (xT (Sum.inr k) - xk (Sum.inr k)) ^ 2 = 0 := by
    simp [xT, glueSepSolutions]
  have hInl : ∑ r : Fin n, (xT (Sum.inl r) - xk (Sum.inl r)) ^ 2 =
      ∑ r ∈ S, (xT (Sum.inl r) - xk (Sum.inl r)) ^ 2 := by
    symm
    refine Finset.sum_subset (Finset.subset_univ S) fun r _ hrNot ↦ ?_
    have hEq : xT (Sum.inl r) = xk (Sum.inl r) := glueSepSolutions_outside xk u (Sum.inl r)
      fun i r' hEq' hMem ↦ by
        cases hEq'; exact hrNot (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hMem⟩)
    simp [hEq]
  rw [hInr, add_zero, hInl, Finset.sum_biUnion (fun i _ j _ hij ↦ hDisj hij)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← sepSubproblemObj_projAll_eq_sum hRhs xk xT i, projAll_glueSepSolutions hRhs hDisj]

/-- Gluing feasible solutions of the $p$ separated subproblems yields a feasible solution of the
full subproblem. -/
theorem isSubproblemFeasible_glueSepSolutions {P : MINLPData n m q p}
    {N : (i : Fin p) → Seminorm ℝ (P.argIndices i → ℝ)} {lam : ℝ} {J : Fin p → ℕ}
    {boxes : (i : Fin p) → Fin (J i) → (P.argIndices i → ℝ) × (P.argIndices i → ℝ)}
    {jSel : (i : Fin p) → Fin (J i)} (hRhs : ∀ i : Fin p, P.rhsIndex i ∉ P.argIndices i)
    (hDisj : HasDisjointNonlinearIndices P) (xk : Fin n ⊕ Fin m → ℝ)
    {u : (i : Fin p) → (P.argIndices i → ℝ) × ℝ}
    (hu : ∀ i : Fin p,
      IsSepSubproblemFeasible P N lam i (boxes i (jSel i)).1 (boxes i (jSel i)).2 (u i)) :
    IsSubproblemFeasible P N lam J boxes jSel (glueSepSolutions P xk u) := fun i ↦ by
  rw [projArgs_glueSepSolutions hDisj, projRhs_glueSepSolutions hRhs hDisj,
    projAll_glueSepSolutions hRhs hDisj]
  exact hu i

/-- Forward separability: under `r_i ∉ I_i` and `HasDisjointNonlinearIndices`, gluing optimal
solutions of the $p$ separated subproblems produces a globally optimal solution of the full
subproblem. -/
theorem isSubproblemOptimal_glueSepSolutions {P : MINLPData n m q p}
    {N : (i : Fin p) → Seminorm ℝ (P.argIndices i → ℝ)} {lam : ℝ} {J : Fin p → ℕ}
    {boxes : (i : Fin p) → Fin (J i) → (P.argIndices i → ℝ) × (P.argIndices i → ℝ)}
    {jSel : (i : Fin p) → Fin (J i)} {xk : Fin n ⊕ Fin m → ℝ}
    (hRhs : ∀ i : Fin p, P.rhsIndex i ∉ P.argIndices i) (hDisj : HasDisjointNonlinearIndices P)
    {u : (i : Fin p) → (P.argIndices i → ℝ) × ℝ}
    (hu : ∀ i : Fin p,
      IsSepSubproblemOptimal P N lam i (boxes i (jSel i)).1 (boxes i (jSel i)).2 xk (u i)) :
    IsSubproblemOptimal P N lam J boxes jSel xk (glueSepSolutions P xk u) := by
  refine ⟨isSubproblemFeasible_glueSepSolutions hRhs hDisj xk (fun i ↦ (hu i).1), fun y hy ↦ ?_⟩
  rw [subproblemObj_glueSepSolutions hRhs hDisj]
  have hSum : ∑ i : Fin p, sepSubproblemObj P xk i (u i) ≤
      ∑ i : Fin p, sepSubproblemObj P xk i (projAll (P.argIndices i) (P.rhsIndex i) y) :=
    Finset.sum_le_sum fun i _ ↦ (hu i).2 _ (hy i)
  exact hSum.trans (sum_sepSubproblemObj_projAll_le hRhs hDisj xk y)

/-- Converse separability: every optimal solution `xTilde` of the full subproblem projects to an
optimal solution of each separated subproblem and agrees with `xk` on all coordinates outside the
nonlinear index sets. -/
theorem isSepSubproblemOptimal_projAll_of_isSubproblemOptimal {P : MINLPData n m q p}
    {N : (i : Fin p) → Seminorm ℝ (P.argIndices i → ℝ)} {lam : ℝ} {J : Fin p → ℕ}
    {boxes : (i : Fin p) → Fin (J i) → (P.argIndices i → ℝ) × (P.argIndices i → ℝ)}
    {jSel : (i : Fin p) → Fin (J i)} {xk xTilde : Fin n ⊕ Fin m → ℝ}
    (hRhs : ∀ i : Fin p, P.rhsIndex i ∉ P.argIndices i) (hDisj : HasDisjointNonlinearIndices P)
    (hOpt : IsSubproblemOptimal P N lam J boxes jSel xk xTilde) :
    (∀ i : Fin p, IsSepSubproblemOptimal P N lam i (boxes i (jSel i)).1 (boxes i (jSel i)).2 xk
      (projAll (P.argIndices i) (P.rhsIndex i) xTilde)) ∧
    (∀ r : Fin n, (∀ i : Fin p, r ∉ insert (P.rhsIndex i) (P.argIndices i)) →
      xTilde (Sum.inl r) = xk (Sum.inl r)) ∧
    (∀ k : Fin m, xTilde (Sum.inr k) = xk (Sum.inr k)) := by
  classical
  let u0 : (i : Fin p) → (P.argIndices i → ℝ) × ℝ :=
    fun i ↦ projAll (P.argIndices i) (P.rhsIndex i) xTilde
  have hEqGlue : xTilde = glueSepSolutions P xk u0 := by
    have hCmp := hOpt.2 (glueSepSolutions P xk u0)
      (isSubproblemFeasible_glueSepSolutions hRhs hDisj xk (u := u0) hOpt.1)
    let xG := glueSepSolutions P xk u0
    have hTermLe : ∀ idx : Fin n ⊕ Fin m, (xG idx - xk idx) ^ 2 ≤ (xTilde idx - xk idx) ^ 2 := by
      rintro (r | k)
      · by_cases hEx : ∃ i : Fin p, r ∈ insert (P.rhsIndex i) (P.argIndices i)
        · obtain ⟨i, hi⟩ := hEx
          rcases Finset.mem_insert.mp hi with rfl | hrArg
          · rw [show xG (Sum.inl (P.rhsIndex i)) = xTilde (Sum.inl (P.rhsIndex i)) from
              glueSepSolutions_inl_rhs hRhs hDisj xk u0 i]
          · rw [show xG (Sum.inl r) = xTilde (Sum.inl r) from
              glueSepSolutions_inl_arg hDisj xk u0 i ⟨r, hrArg⟩]
        · have hOut : xG (Sum.inl r) = xk (Sum.inl r) := glueSepSolutions_outside xk u0 _
            fun i r' hEq hi ↦ by cases hEq; exact hEx ⟨i, hi⟩
          rw [hOut, sub_self, sq (0 : ℝ), mul_zero]; exact sq_nonneg _
      · change (xk (Sum.inr k) - xk (Sum.inr k)) ^ 2 ≤ (xTilde (Sum.inr k) - xk (Sum.inr k)) ^ 2
        rw [sub_self, sq (0 : ℝ), mul_zero]; exact sq_nonneg _
    have hDiffZero : ∑ idx : Fin n ⊕ Fin m,
        ((xTilde idx - xk idx) ^ 2 - (xG idx - xk idx) ^ 2) = 0 := by
      refine le_antisymm ?_ (Finset.sum_nonneg fun idx _ ↦ sub_nonneg.mpr (hTermLe idx))
      rw [Finset.sum_sub_distrib]; exact sub_nonpos.mpr hCmp
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun idx _ ↦ sub_nonneg.mpr (hTermLe idx))] at hDiffZero
    ext idx
    have hSqEq : (xTilde idx - xk idx) ^ 2 = (xG idx - xk idx) ^ 2 :=
      sub_eq_zero.mp (hDiffZero idx (Finset.mem_univ idx))
    rcases idx with r | k
    · by_cases hEx : ∃ i : Fin p, r ∈ insert (P.rhsIndex i) (P.argIndices i)
      · obtain ⟨i, hi⟩ := hEx
        rcases Finset.mem_insert.mp hi with rfl | hrArg
        · exact (glueSepSolutions_inl_rhs hRhs hDisj xk u0 i).symm
        · exact (glueSepSolutions_inl_arg hDisj xk u0 i ⟨r, hrArg⟩).symm
      · have hOut : xG (Sum.inl r) = xk (Sum.inl r) := glueSepSolutions_outside xk u0 _
          fun i r' hEq hi ↦ by cases hEq; exact hEx ⟨i, hi⟩
        change xTilde (Sum.inl r) = xG (Sum.inl r)
        rw [hOut, sub_self] at hSqEq
        have hZ := sq_eq_zero_iff.mp (by linarith : (xTilde (Sum.inl r) - xk (Sum.inl r)) ^ 2 = 0)
        rw [hOut]; linarith
    · have hOut : xG (Sum.inr k) = xk (Sum.inr k) := rfl
      change xTilde (Sum.inr k) = xG (Sum.inr k)
      rw [hOut, sub_self] at hSqEq
      have hZ := sq_eq_zero_iff.mp (by linarith : (xTilde (Sum.inr k) - xk (Sum.inr k)) ^ 2 = 0)
      rw [hOut]; linarith
  refine ⟨fun i₀ ↦ ⟨hOpt.1 i₀, fun v hv ↦ ?_⟩, fun r hr ↦ ?_, fun k ↦ ?_⟩
  · let u' : (i : Fin p) → (P.argIndices i → ℝ) × ℝ := Function.update u0 i₀ v
    have hu'Feas : ∀ i : Fin p,
        IsSepSubproblemFeasible P N lam i (boxes i (jSel i)).1 (boxes i (jSel i)).2 (u' i) := by
      intro i; by_cases hi : i = i₀
      · subst hi; simpa [u'] using hv
      · simpa [u', hi, u0] using hOpt.1 i
    have hCmp := hOpt.2 (glueSepSolutions P xk u')
      (isSubproblemFeasible_glueSepSolutions hRhs hDisj xk hu'Feas)
    rw [subproblemObj_glueSepSolutions hRhs hDisj] at hCmp
    have hLe := (sum_sepSubproblemObj_projAll_le hRhs hDisj xk xTilde).trans hCmp
    have hSplit1 := Finset.add_sum_erase Finset.univ (fun i ↦ sepSubproblemObj P xk i (u0 i))
      (Finset.mem_univ i₀)
    have hSplit2 := Finset.add_sum_erase Finset.univ (fun i ↦ sepSubproblemObj P xk i (u' i))
      (Finset.mem_univ i₀)
    have hRest : ∑ i ∈ Finset.univ.erase i₀, sepSubproblemObj P xk i (u' i) =
        ∑ i ∈ Finset.univ.erase i₀, sepSubproblemObj P xk i (u0 i) :=
      Finset.sum_congr rfl fun i hi ↦ by simp [u', Finset.ne_of_mem_erase hi]
    have hu'i₀ : sepSubproblemObj P xk i₀ (u' i₀) = sepSubproblemObj P xk i₀ v := by simp [u']
    linarith
  · rw [hEqGlue]
    exact glueSepSolutions_outside xk u0 (Sum.inl r) fun i r' hEq ↦ by cases hEq; exact hr i
  · rw [hEqGlue]; rfl

/-! ### Subproblem feasibility, global attainment, and midpoint collapse at $\lambda = 1 / 2$ -/

/-- Exact graph characterization of separated subproblem feasibility on a sub-box of the bounding
domain. -/
theorem isSepSubproblemFeasible_iff_mem_Icc_hatShrink {P : MINLPData n m q p}
    {N : (i : Fin p) → Seminorm ℝ (P.argIndices i → ℝ)} {lam : ℝ} {i : Fin p}
    {vLb vUb : P.argIndices i → ℝ} {u : (P.argIndices i → ℝ) × ℝ}
    (hWF : IsWellFormedMINLP P N) (hlam : lam ∈ Set.Ioc (0 : ℝ) (1 / 2)) (hv : vLb ≤ vUb)
    (hSub : Set.Icc vLb vUb ⊆
      Set.Icc (projArgs (P.argIndices i) P.xLb) (projArgs (P.argIndices i) P.xUb)) :
    IsSepSubproblemFeasible P N lam i vLb vUb u ↔
      P.nonlin i u.1 = u.2 ∧ u.1 ∈ Set.Icc (hatShrinkLb lam vLb vUb) (hatShrinkUb lam vLb vUb) := by
  refine ⟨fun ⟨hEq, hMem⟩ ↦ ⟨hEq, hMem.2⟩, fun ⟨hEq, hHat⟩ ↦ ⟨hEq, ?_, hHat⟩⟩
  rcases u with ⟨v, r⟩; dsimp at hEq hHat; subst hEq
  exact mem_omegaBox_graph (hWF.monotoneSeminorm i) (hWF.lipschitzOnBox i) hSub
    (Icc_hatShrink_subset_Icc hlam hv hHat)

/-- The box midpoint pair `(boxCenter vLb vUb, P.nonlin i (boxCenter vLb vUb))` is always feasible
for the $i$-th separated subproblem. -/
theorem isSepSubproblemFeasible_boxCenter {P : MINLPData n m q p}
    {N : (i : Fin p) → Seminorm ℝ (P.argIndices i → ℝ)} {lam : ℝ} {i : Fin p}
    {vLb vUb : P.argIndices i → ℝ} (hWF : IsWellFormedMINLP P N)
    (hlam : lam ∈ Set.Ioc (0 : ℝ) (1 / 2)) (hv : vLb ≤ vUb)
    (hSub : Set.Icc vLb vUb ⊆
      Set.Icc (projArgs (P.argIndices i) P.xLb) (projArgs (P.argIndices i) P.xUb)) :
    IsSepSubproblemFeasible P N lam i vLb vUb
      (boxCenter vLb vUb, P.nonlin i (boxCenter vLb vUb)) :=
  (isSepSubproblemFeasible_iff_mem_Icc_hatShrink hWF hlam hv hSub).mpr
    ⟨rfl, boxCenter_mem_Icc_hatShrink hlam.2 hv⟩

/-- At $\lambda = 1 / 2$, the unique feasible point of the $i$-th separated subproblem is the box
midpoint evaluation `(boxCenter vLb vUb, P.nonlin i (boxCenter vLb vUb))`. -/
theorem isSepSubproblemFeasible_half_iff {P : MINLPData n m q p}
    {N : (i : Fin p) → Seminorm ℝ (P.argIndices i → ℝ)} {i : Fin p}
    {vLb vUb : P.argIndices i → ℝ} {u : (P.argIndices i → ℝ) × ℝ}
    (hWF : IsWellFormedMINLP P N) (hv : vLb ≤ vUb)
    (hSub : Set.Icc vLb vUb ⊆
      Set.Icc (projArgs (P.argIndices i) P.xLb) (projArgs (P.argIndices i) P.xUb)) :
    IsSepSubproblemFeasible P N (1 / 2 : ℝ) i vLb vUb u ↔
      u = (boxCenter vLb vUb, P.nonlin i (boxCenter vLb vUb)) := by
  have hlam : (1 / 2 : ℝ) ∈ Set.Ioc (0 : ℝ) (1 / 2) := ⟨by norm_num, le_rfl⟩
  rw [isSepSubproblemFeasible_iff_mem_Icc_hatShrink hWF hlam hv hSub,
    Icc_hatShrink_half_eq_singleton, Set.mem_singleton_iff]
  rcases u with ⟨v, r⟩
  exact ⟨fun ⟨h1, h2⟩ ↦ Prod.ext h2 (h1.symm.trans (congrArg _ h2)),
    fun h ↦ ⟨by cases h; rfl, congrArg Prod.fst h⟩⟩

theorem isSepSubproblemOptimal_half_boxCenter {P : MINLPData n m q p}
    {N : (i : Fin p) → Seminorm ℝ (P.argIndices i → ℝ)} {i : Fin p}
    {vLb vUb : P.argIndices i → ℝ} (xk : Fin n ⊕ Fin m → ℝ)
    (hWF : IsWellFormedMINLP P N) (hv : vLb ≤ vUb)
    (hSub : Set.Icc vLb vUb ⊆
      Set.Icc (projArgs (P.argIndices i) P.xLb) (projArgs (P.argIndices i) P.xUb)) :
    IsSepSubproblemOptimal P N (1 / 2 : ℝ) i vLb vUb xk
      (boxCenter vLb vUb, P.nonlin i (boxCenter vLb vUb)) := by
  refine ⟨(isSepSubproblemFeasible_half_iff hWF hv hSub).mpr rfl, fun v hvFeas ↦ ?_⟩
  rw [(isSepSubproblemFeasible_half_iff hWF hv hSub).mp hvFeas]

/-- Compactness of the feasible set of the $i$-th separated subproblem. -/
theorem isCompact_setOf_isSepSubproblemFeasible {P : MINLPData n m q p}
    {N : (i : Fin p) → Seminorm ℝ (P.argIndices i → ℝ)} {lam : ℝ} {i : Fin p}
    {vLb vUb : P.argIndices i → ℝ} (hWF : IsWellFormedMINLP P N)
    (hlam : lam ∈ Set.Ioc (0 : ℝ) (1 / 2)) (hv : vLb ≤ vUb)
    (hSub : Set.Icc vLb vUb ⊆
      Set.Icc (projArgs (P.argIndices i) P.xLb) (projArgs (P.argIndices i) P.xUb)) :
    IsCompact {u : (P.argIndices i → ℝ) × ℝ | IsSepSubproblemFeasible P N lam i vLb vUb u} := by
  have hEq : {u : (P.argIndices i → ℝ) × ℝ | IsSepSubproblemFeasible P N lam i vLb vUb u} =
      (fun v : P.argIndices i → ℝ ↦ (v, P.nonlin i v)) ''
        Set.Icc (hatShrinkLb lam vLb vUb) (hatShrinkUb lam vLb vUb) := by
    ext ⟨v, r⟩
    simp only [Set.mem_ofPred_eq, isSepSubproblemFeasible_iff_mem_Icc_hatShrink hWF hlam hv hSub,
      Set.mem_image, Prod.mk.injEq]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨v, h2, rfl, h1⟩, fun ⟨w, hw, hvw, hr⟩ ↦ ⟨hvw ▸ hr, hvw ▸ hw⟩⟩
  rw [hEq]
  have hContF := (hWF.lipschitzOnBox i).continuousOn.mono
    ((Icc_hatShrink_subset_Icc hlam hv).trans hSub)
  exact isCompact_Icc.image_of_continuousOn (continuousOn_id.prodMk hContF)

private theorem continuous_finset_sum_aux {α β : Type*} [TopologicalSpace α]
    (s : Finset β) (g : β → α → ℝ) (hg : ∀ b ∈ s, Continuous (g b)) :
    Continuous (fun a : α ↦ ∑ b ∈ s, g b a) := by
  classical
  induction s using Finset.induction with
  | empty => simpa only [Finset.sum_empty] using (continuous_const : Continuous fun _ : α ↦ (0 : ℝ))
  | insert b t hb ih =>
    have hIns : (fun a : α ↦ ∑ x ∈ insert b t, g x a) =
        fun a : α ↦ g b a + ∑ x ∈ t, g x a := funext fun _ ↦ Finset.sum_insert hb
    rw [hIns]
    exact (hg b (Finset.mem_insert_self b t)).add
      (ih fun x hx ↦ hg x (Finset.mem_insert_of_mem hx))

/-- Every separated subproblem attains a global minimum. -/
theorem exists_isSepSubproblemOptimal {P : MINLPData n m q p}
    {N : (i : Fin p) → Seminorm ℝ (P.argIndices i → ℝ)} {lam : ℝ} {i : Fin p}
    {vLb vUb : P.argIndices i → ℝ} (xk : Fin n ⊕ Fin m → ℝ) (hWF : IsWellFormedMINLP P N)
    (hlam : lam ∈ Set.Ioc (0 : ℝ) (1 / 2)) (hv : vLb ≤ vUb)
    (hSub : Set.Icc vLb vUb ⊆
      Set.Icc (projArgs (P.argIndices i) P.xLb) (projArgs (P.argIndices i) P.xUb)) :
    ∃ u : (P.argIndices i → ℝ) × ℝ, IsSepSubproblemOptimal P N lam i vLb vUb xk u := by
  have hContObj : Continuous (sepSubproblemObj P xk i) := by
    unfold sepSubproblemObj
    refine Continuous.add ?_ ((continuous_snd.sub continuous_const).pow 2)
    exact continuous_finset_sum_aux Finset.univ _ fun ℓ _ ↦
      (((continuous_apply ℓ).comp continuous_fst).sub continuous_const).pow 2
  obtain ⟨u, hu, hMin⟩ := (isCompact_setOf_isSepSubproblemFeasible hWF hlam hv hSub).exists_isMinOn
    ⟨(boxCenter vLb vUb, P.nonlin i (boxCenter vLb vUb)),
      isSepSubproblemFeasible_boxCenter hWF hlam hv hSub⟩
    hContObj.continuousOn
  exact ⟨u, hu, fun v hvFeas ↦ hMin hvFeas⟩

/-- Under `IsWellFormedMINLP` and `HasDisjointNonlinearIndices`, the full subproblem is feasible. -/
theorem exists_isSubproblemFeasible {P : MINLPData n m q p}
    {N : (i : Fin p) → Seminorm ℝ (P.argIndices i → ℝ)} {lam : ℝ} {J : Fin p → ℕ}
    {boxes : (i : Fin p) → Fin (J i) → (P.argIndices i → ℝ) × (P.argIndices i → ℝ)}
    (jSel : (i : Fin p) → Fin (J i)) (hWF : IsWellFormedMINLP P N)
    (hDisj : HasDisjointNonlinearIndices P) (hlam : lam ∈ Set.Ioc (0 : ℝ) (1 / 2))
    (hBoxesLe : ∀ i : Fin p, (boxes i (jSel i)).1 ≤ (boxes i (jSel i)).2)
    (hBoxesSub : ∀ i : Fin p, Set.Icc (boxes i (jSel i)).1 (boxes i (jSel i)).2 ⊆
      Set.Icc (projArgs (P.argIndices i) P.xLb) (projArgs (P.argIndices i) P.xUb)) :
    ∃ xTilde : Fin n ⊕ Fin m → ℝ, IsSubproblemFeasible P N lam J boxes jSel xTilde :=
  ⟨glueSepSolutions P 0 fun i ↦
      (boxCenter (boxes i (jSel i)).1 (boxes i (jSel i)).2,
        P.nonlin i (boxCenter (boxes i (jSel i)).1 (boxes i (jSel i)).2)),
    isSubproblemFeasible_glueSepSolutions hWF.rhsIndex_notMem hDisj 0 fun i ↦
      isSepSubproblemFeasible_boxCenter hWF hlam (hBoxesLe i) (hBoxesSub i)⟩

/-- Under `IsWellFormedMINLP` and `HasDisjointNonlinearIndices`, the full subproblem attains a
globally optimal solution. -/
theorem exists_isSubproblemOptimal {P : MINLPData n m q p}
    {N : (i : Fin p) → Seminorm ℝ (P.argIndices i → ℝ)} {lam : ℝ} {J : Fin p → ℕ}
    {boxes : (i : Fin p) → Fin (J i) → (P.argIndices i → ℝ) × (P.argIndices i → ℝ)}
    (jSel : (i : Fin p) → Fin (J i)) (xk : Fin n ⊕ Fin m → ℝ) (hWF : IsWellFormedMINLP P N)
    (hDisj : HasDisjointNonlinearIndices P) (hlam : lam ∈ Set.Ioc (0 : ℝ) (1 / 2))
    (hBoxesLe : ∀ i : Fin p, (boxes i (jSel i)).1 ≤ (boxes i (jSel i)).2)
    (hBoxesSub : ∀ i : Fin p, Set.Icc (boxes i (jSel i)).1 (boxes i (jSel i)).2 ⊆
      Set.Icc (projArgs (P.argIndices i) P.xLb) (projArgs (P.argIndices i) P.xUb)) :
    ∃ xTilde : Fin n ⊕ Fin m → ℝ, IsSubproblemOptimal P N lam J boxes jSel xk xTilde := by
  have hEx : ∀ i : Fin p, ∃ u : (P.argIndices i → ℝ) × ℝ,
      IsSepSubproblemOptimal P N lam i (boxes i (jSel i)).1 (boxes i (jSel i)).2 xk u :=
    fun i ↦ exists_isSepSubproblemOptimal xk hWF hlam (hBoxesLe i) (hBoxesSub i)
  exact ⟨glueSepSolutions P xk (fun i ↦ Classical.choose (hEx i)),
    isSubproblemOptimal_glueSepSolutions hWF.rhsIndex_notMem hDisj
      (fun i ↦ Classical.choose_spec (hEx i))⟩

end Subproblem

/-! ### Box splitting, cover preservation, and $(1 - \lambda)$-width contraction -/

/-- Lower endpoint of the child box indexed by `σ : ι → Bool` when splitting `[vLb, vUb]` at `x`. -/
def splitChildLb {ι : Type*} (vLb x : ι → ℝ) (σ : ι → Bool) : ι → ℝ :=
  fun ℓ ↦ if σ ℓ then x ℓ else vLb ℓ

/-- Upper endpoint of the child box indexed by `σ : ι → Bool` when splitting `[vLb, vUb]` at `x`. -/
def splitChildUb {ι : Type*} (vUb x : ι → ℝ) (σ : ι → Bool) : ι → ℝ :=
  fun ℓ ↦ if σ ℓ then vUb ℓ else x ℓ

/-- Endpoint pair of the child box indexed by `σ : ι → Bool` when splitting `[vLb, vUb]` at `x`. -/
def splitChildBox {ι : Type*} (vLb vUb x : ι → ℝ) (σ : ι → Bool) : (ι → ℝ) × (ι → ℝ) :=
  (splitChildLb vLb x σ, splitChildUb vUb x σ)

@[simp, grind =] theorem splitChildLb_apply {ι : Type*} (vLb x : ι → ℝ) (σ : ι → Bool) (ℓ : ι) :
    splitChildLb vLb x σ ℓ = if σ ℓ then x ℓ else vLb ℓ := rfl
@[simp, grind =] theorem splitChildUb_apply {ι : Type*} (vUb x : ι → ℝ) (σ : ι → Bool) (ℓ : ι) :
    splitChildUb vUb x σ ℓ = if σ ℓ then vUb ℓ else x ℓ := rfl
@[simp, grind =] theorem splitChildBox_apply {ι : Type*} (vLb vUb x : ι → ℝ) (σ : ι → Bool) :
    splitChildBox vLb vUb x σ = (splitChildLb vLb x σ, splitChildUb vUb x σ) := rfl

/-- The set of child hyperrectangles obtained by splitting `Set.Icc vLb vUb` at `x`. -/
def splitBoxSet {ι : Type*} (vLb vUb x : ι → ℝ) : Set (Set (ι → ℝ)) :=
  {B | ∃ wLb wUb : ι → ℝ, B = Set.Icc wLb wUb ∧
    ∀ ℓ : ι, (wLb ℓ = vLb ℓ ∧ wUb ℓ = x ℓ) ∨ (wLb ℓ = x ℓ ∧ wUb ℓ = vUb ℓ)}

theorem splitBoxSet_def {ι : Type*} (vLb vUb x : ι → ℝ) :
    splitBoxSet vLb vUb x = {B | ∃ wLb wUb : ι → ℝ, B = Set.Icc wLb wUb ∧
      ∀ ℓ : ι, (wLb ℓ = vLb ℓ ∧ wUb ℓ = x ℓ) ∨ (wLb ℓ = x ℓ ∧ wUb ℓ = vUb ℓ)} := rfl
@[simp, grind =] theorem mem_splitBoxSet_iff {ι : Type*} {vLb vUb x : ι → ℝ} {B : Set (ι → ℝ)} :
    B ∈ splitBoxSet vLb vUb x ↔ ∃ wLb wUb : ι → ℝ, B = Set.Icc wLb wUb ∧
      ∀ ℓ : ι, (wLb ℓ = vLb ℓ ∧ wUb ℓ = x ℓ) ∨ (wLb ℓ = x ℓ ∧ wUb ℓ = vUb ℓ) := Iff.rfl

theorem splitBoxSet_eq_range {ι : Type*} (vLb vUb x : ι → ℝ) :
    splitBoxSet vLb vUb x =
      Set.range (fun σ : ι → Bool ↦ Set.Icc (splitChildLb vLb x σ) (splitChildUb vUb x σ)) := by
  classical
  ext B; simp only [mem_splitBoxSet_iff, Set.mem_range]; constructor
  · rintro ⟨wLb, wUb, rfl, hw⟩
    let σ : ι → Bool := fun ℓ ↦ decide (¬ (wLb ℓ = vLb ℓ ∧ wUb ℓ = x ℓ))
    refine ⟨σ, ?_⟩
    have hLb : splitChildLb vLb x σ = wLb := funext fun ℓ ↦ by
      by_cases hLeft : wLb ℓ = vLb ℓ ∧ wUb ℓ = x ℓ
      · have hσ : σ ℓ = false := decide_eq_false (not_not.mpr hLeft)
        simp [splitChildLb_apply, hσ, hLeft.1]
      · have hσ : σ ℓ = true := decide_eq_true hLeft
        simp [splitChildLb_apply, hσ, ((hw ℓ).resolve_left hLeft).1]
    have hUb : splitChildUb vUb x σ = wUb := funext fun ℓ ↦ by
      by_cases hLeft : wLb ℓ = vLb ℓ ∧ wUb ℓ = x ℓ
      · have hσ : σ ℓ = false := decide_eq_false (not_not.mpr hLeft)
        simp [splitChildUb_apply, hσ, hLeft.2]
      · have hσ : σ ℓ = true := decide_eq_true hLeft
        simp [splitChildUb_apply, hσ, ((hw ℓ).resolve_left hLeft).2]
    rw [hLb, hUb]
  · rintro ⟨σ, rfl⟩
    exact ⟨splitChildLb vLb x σ, splitChildUb vUb x σ, rfl, fun ℓ ↦ by cases hσ : σ ℓ <;> simp [hσ]⟩

theorem splitChildLb_le_splitChildUb {ι : Type*} {vLb vUb x : ι → ℝ}
    (hx : x ∈ Set.Icc vLb vUb) (σ : ι → Bool) :
    splitChildLb vLb x σ ≤ splitChildUb vUb x σ := fun ℓ ↦ by
  simp only [splitChildLb_apply, splitChildUb_apply]; split_ifs; exacts [hx.2 ℓ, hx.1 ℓ]

theorem Icc_splitChild_subset_Icc {ι : Type*} {vLb vUb x : ι → ℝ}
    (hx : x ∈ Set.Icc vLb vUb) (σ : ι → Bool) :
    Set.Icc (splitChildLb vLb x σ) (splitChildUb vUb x σ) ⊆ Set.Icc vLb vUb :=
  Set.Icc_subset_Icc (fun ℓ ↦ by simp only [splitChildLb_apply]; split_ifs; exacts [hx.1 ℓ, le_rfl])
    (fun ℓ ↦ by simp only [splitChildUb_apply]; split_ifs; exacts [le_rfl, hx.2 ℓ])

/-- For every `x ∈ Set.Icc vLb vUb`, the child hyperrectangles cover `Set.Icc vLb vUb`. -/
theorem iUnion_Icc_splitChild {ι : Type*} {vLb vUb x : ι → ℝ} (hx : x ∈ Set.Icc vLb vUb) :
    (⋃ σ : ι → Bool, Set.Icc (splitChildLb vLb x σ) (splitChildUb vUb x σ)) =
      Set.Icc vLb vUb := by
  classical
  refine Set.Subset.antisymm (Set.iUnion_subset (Icc_splitChild_subset_Icc hx)) fun y hy ↦ ?_
  refine Set.mem_iUnion.mpr ⟨fun ℓ ↦ decide (x ℓ ≤ y ℓ), ⟨fun ℓ ↦ ?_, fun ℓ ↦ ?_⟩⟩
  · simp only [splitChildLb_apply, decide_eq_true_eq]; split_ifs with hxy; exacts [hxy, hy.1 ℓ]
  · simp only [splitChildUb_apply, decide_eq_true_eq]
    split_ifs with hxy; exacts [hy.2 ℓ, le_of_not_ge hxy]

theorem sUnion_splitBoxSet {ι : Type*} {vLb vUb x : ι → ℝ} (hx : x ∈ Set.Icc vLb vUb) :
    ⋃₀ splitBoxSet vLb vUb x = Set.Icc vLb vUb := by
  rw [splitBoxSet_eq_range, Set.sUnion_range, iUnion_Icc_splitChild hx]

/-- Child hyperrectangles indexed by distinct sign vectors have pairwise disjoint interiors. -/
theorem pairwise_disjoint_interior_splitChild {ι : Type*} [Finite ι] (vLb vUb x : ι → ℝ) :
    Pairwise fun σ₁ σ₂ : ι → Bool ↦
      Disjoint (interior (Set.Icc (splitChildLb vLb x σ₁) (splitChildUb vUb x σ₁)))
        (interior (Set.Icc (splitChildLb vLb x σ₂) (splitChildUb vUb x σ₂))) := by
  intro σ₁ σ₂ hne; rw [Set.disjoint_left]; intro y hy₁ hy₂
  rw [interior_Icc_pi] at hy₁ hy₂
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : ι, σ₁ ℓ ≠ σ₂ ℓ := by
    by_contra hAll; push Not at hAll; exact hne (funext hAll)
  have h1 := hy₁ ℓ; have h2 := hy₂ ℓ
  cases hσ₁ : σ₁ ℓ <;> cases hσ₂ : σ₂ ℓ
  · exact hℓ (hσ₁.trans hσ₂.symm)
  · simp only [splitChildUb_apply, splitChildLb_apply, hσ₁, hσ₂] at h1 h2; exact lt_asymm h1.2 h2.1
  · simp only [splitChildUb_apply, splitChildLb_apply, hσ₁, hσ₂] at h1 h2; exact lt_asymm h1.1 h2.2
  · exact hℓ (hσ₁.trans hσ₂.symm)

/-- Distinct elements of `splitBoxSet vLb vUb x` have disjoint interiors. -/
theorem disjoint_interior_of_mem_splitBoxSet {ι : Type*} [Finite ι] {vLb vUb x : ι → ℝ}
    {B₁ B₂ : Set (ι → ℝ)} (h₁ : B₁ ∈ splitBoxSet vLb vUb x) (h₂ : B₂ ∈ splitBoxSet vLb vUb x)
    (hne : B₁ ≠ B₂) : Disjoint (interior B₁) (interior B₂) := by
  rw [splitBoxSet_eq_range] at h₁ h₂
  rcases h₁ with ⟨σ₁, rfl⟩; rcases h₂ with ⟨σ₂, rfl⟩
  exact pairwise_disjoint_interior_splitChild vLb vUb x (fun hEq ↦ hne (by rw [hEq]))

/-- When `x` is a strict interior point (`∀ ℓ, vLb ℓ < x ℓ ∧ x ℓ < vUb ℓ`), the child-box map
`σ ↦ Set.Icc (splitChildLb vLb x σ) (splitChildUb vUb x σ)` is injective. -/
theorem injective_Icc_splitChild {ι : Type*} {vLb vUb x : ι → ℝ}
    (hx : ∀ ℓ : ι, vLb ℓ < x ℓ ∧ x ℓ < vUb ℓ) :
    Function.Injective
      (fun σ : ι → Bool ↦ Set.Icc (splitChildLb vLb x σ) (splitChildUb vUb x σ)) := by
  classical
  intro σ₁ σ₂ hEq; dsimp only at hEq; ext ℓ
  let z : ι → ℝ := Function.update x ℓ (if σ₁ ℓ then vUb ℓ else vLb ℓ)
  have hz₁ : z ∈ Set.Icc (splitChildLb vLb x σ₁) (splitChildUb vUb x σ₁) := by
    refine ⟨fun k ↦ ?_, fun k ↦ ?_⟩
    · by_cases hk : k = ℓ
      · subst hk; cases hσ : σ₁ k <;> simp [z, hσ, (hx k).2.le]
      · cases hσ : σ₁ k <;> simp [z, hk, hσ, (hx k).1.le]
    · by_cases hk : k = ℓ
      · subst hk; cases hσ : σ₁ k <;> simp [z, hσ, (hx k).1.le]
      · cases hσ : σ₁ k <;> simp [z, hk, hσ, (hx k).2.le]
  have hz₂ : z ∈ Set.Icc (splitChildLb vLb x σ₂) (splitChildUb vUb x σ₂) := by rwa [← hEq]
  have hLb := hz₂.1 ℓ; have hUb := hz₂.2 ℓ
  simp only [z, Function.update_self, splitChildLb_apply, splitChildUb_apply] at hLb hUb
  cases hσ₁ : σ₁ ℓ <;> cases hσ₂ : σ₂ ℓ
  · rfl
  · simp only [hσ₁, hσ₂, ↓reduceIte, Bool.false_eq_true] at hLb; linarith [(hx ℓ).1]
  · simp only [hσ₁, hσ₂, ↓reduceIte, Bool.false_eq_true] at hUb; linarith [(hx ℓ).2]
  · rfl

/-- For an interior splitting point `x ∈ interior (Set.Icc vLb vUb)` on a finite coordinate space
`ι`, `splitBoxSet vLb vUb x` contains exactly `2 ^ Fintype.card ι` distinct child boxes. -/
theorem exists_finset_splitBoxSet_card {ι : Type*} [Fintype ι] {vLb vUb x : ι → ℝ}
    (hx : x ∈ interior (Set.Icc vLb vUb)) :
    ∃ S : Finset (Set (ι → ℝ)), (S : Set (Set (ι → ℝ))) = splitBoxSet vLb vUb x ∧
      S.card = 2 ^ Fintype.card ι := by
  classical
  rw [interior_Icc_pi] at hx
  refine ⟨Finset.univ.image
      (fun σ : ι → Bool ↦ Set.Icc (splitChildLb vLb x σ) (splitChildUb vUb x σ)), ?_, ?_⟩
  · rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, splitBoxSet_eq_range]
  · rw [Finset.card_image_of_injective _ (injective_Icc_splitChild hx), Finset.card_univ,
      Fintype.card_fun, Fintype.card_bool]

/-- Under a coordinatewise monotone seminorm `N`, splitting `Set.Icc vLb vUb` at any point `x` in
the $\lambda$-shrunk sub-box contracts the seminorm width of every child box by at least
`(1 - lam)`. -/
theorem seminorm_splitChild_sub_le {ι : Type*} {N : Seminorm ℝ (ι → ℝ)}
    (hMono : IsMonotoneSeminorm N) {lam : ℝ} {vLb vUb x : ι → ℝ}
    (hlam : lam ∈ Set.Ioc (0 : ℝ) (1 / 2)) (hv : vLb ≤ vUb)
    (hx : x ∈ Set.Icc (hatShrinkLb lam vLb vUb) (hatShrinkUb lam vLb vUb)) (σ : ι → Bool) :
    N (splitChildUb vUb x σ - splitChildLb vLb x σ) ≤ (1 - lam) * N (vUb - vLb) := by
  have hxBox := Icc_hatShrink_subset_Icc hlam hv hx
  have h1lam : 0 ≤ 1 - lam := by linarith [hlam.2]
  calc N (splitChildUb vUb x σ - splitChildLb vLb x σ)
      ≤ N ((1 - lam) • (vUb - vLb)) := by
        refine hMono _ _ fun ℓ ↦ ?_
        have hLb := hx.1 ℓ; have hUb := hx.2 ℓ
        have hBoxLb := hxBox.1 ℓ; have hBoxUb := hxBox.2 ℓ
        simp only [hatShrinkLb_apply, hatShrinkUb_apply] at hLb hUb
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, splitChildLb_apply, splitChildUb_apply]
        rw [abs_of_nonneg (mul_nonneg h1lam (sub_nonneg.mpr (hv ℓ)))]
        split_ifs
        · rw [abs_of_nonneg (sub_nonneg.mpr hBoxUb)]; linarith
        · rw [abs_of_nonneg (sub_nonneg.mpr hBoxLb)]; linarith
    _ = ‖1 - lam‖ * N (vUb - vLb) := map_smul_eq_mul N _ _
    _ = (1 - lam) * N (vUb - vLb) := by rw [Real.norm_of_nonneg h1lam]

/-- Contraction of the vertical right-hand-side relaxation width `boxRhsWidth` on every child box
by a factor of `(1 - lam)`. -/
theorem boxRhsWidth_splitChild_le {ι : Type*} {N : Seminorm ℝ (ι → ℝ)} {L lam : ℝ}
    (hMono : IsMonotoneSeminorm N) (hL : 0 ≤ L) (hlam : lam ∈ Set.Ioc (0 : ℝ) (1 / 2))
    {vLb vUb x : ι → ℝ} (hv : vLb ≤ vUb)
    (hx : x ∈ Set.Icc (hatShrinkLb lam vLb vUb) (hatShrinkUb lam vLb vUb)) (σ : ι → Bool) :
    boxRhsWidth N L (splitChildLb vLb x σ) (splitChildUb vUb x σ) ≤
      (1 - lam) * boxRhsWidth N L vLb vUb := by
  simp only [boxRhsWidth_apply]
  calc L * N (splitChildUb vUb x σ - splitChildLb vLb x σ)
      ≤ L * ((1 - lam) * N (vUb - vLb)) :=
        mul_le_mul_of_nonneg_left (seminorm_splitChild_sub_le hMono hlam hv hx σ) hL
    _ = (1 - lam) * (L * N (vUb - vLb)) := by ring

/-! ### Indexed box refinement and `2^{l_i}`-ary split potential -/

/-- Canonical index equivalence between surviving boxes plus `2 ^ Fintype.card ι` child boxes and
`Fin (J - 1 + 2 ^ Fintype.card ι)`. -/
noncomputable def refineBoxesEquiv (ι : Type*) [Fintype ι] {J : ℕ} (jSplit : Fin J) :
    ({j : Fin J // j ≠ jSplit} ⊕ (ι → Bool)) ≃ Fin (J - 1 + 2 ^ Fintype.card ι) := by
  classical
  have hCard : Fintype.card ({j : Fin J // j ≠ jSplit} ⊕ (ι → Bool)) =
      J - 1 + 2 ^ Fintype.card ι := by
    rw [Fintype.card_sum, Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique,
      Fintype.card_fun, Fintype.card_bool]
  exact (Fintype.equivFin ({j : Fin J // j ≠ jSplit} ⊕ (ι → Bool))).trans (finCongr hCard)

/-- Replaces box `jSplit` in `boxes : Fin J → (ι → ℝ) × (ι → ℝ)` with its `2 ^ Fintype.card ι`
child sub-boxes split at `x`. -/
noncomputable def refineBoxes {ι : Type*} [Fintype ι] {J : ℕ}
    (boxes : Fin J → (ι → ℝ) × (ι → ℝ)) (jSplit : Fin J) (x : ι → ℝ) :
    Fin (J - 1 + 2 ^ Fintype.card ι) → (ι → ℝ) × (ι → ℝ) :=
  fun k ↦ match (refineBoxesEquiv ι jSplit).symm k with
    | Sum.inl j => boxes j.1
    | Sum.inr σ => splitChildBox (boxes jSplit).1 (boxes jSplit).2 x σ

@[simp, grind =] theorem refineBoxes_apply {ι : Type*} [Fintype ι] {J : ℕ}
    (boxes : Fin J → (ι → ℝ) × (ι → ℝ)) (jSplit : Fin J) (x : ι → ℝ)
    (k : Fin (J - 1 + 2 ^ Fintype.card ι)) :
    refineBoxes boxes jSplit x k = match (refineBoxesEquiv ι jSplit).symm k with
      | Sum.inl j => boxes j.1
      | Sum.inr σ => splitChildBox (boxes jSplit).1 (boxes jSplit).2 x σ := rfl

theorem range_refineBoxes {ι : Type*} [Fintype ι] {J : ℕ}
    (boxes : Fin J → (ι → ℝ) × (ι → ℝ)) (jSplit : Fin J) (x : ι → ℝ) :
    Set.range (refineBoxes boxes jSplit x) =
      {boxes j | j ≠ jSplit} ∪
        Set.range (splitChildBox (boxes jSplit).1 (boxes jSplit).2 x) := by
  ext B; simp only [refineBoxes, Set.mem_range, Set.mem_union, Set.mem_ofPred_eq]; constructor
  · rintro ⟨k, rfl⟩
    rcases (refineBoxesEquiv ι jSplit).symm k with ⟨j, hj⟩ | σ
    · exact Or.inl ⟨j, hj, rfl⟩
    · exact Or.inr ⟨σ, rfl⟩
  · rintro (⟨j, hj, rfl⟩ | ⟨σ, rfl⟩)
    · exact ⟨refineBoxesEquiv ι jSplit (Sum.inl ⟨j, hj⟩), by simp⟩
    · exact ⟨refineBoxesEquiv ι jSplit (Sum.inr σ), by simp⟩

/-- Refining a box cover at any point `x ∈ Set.Icc (boxes jSplit).1 (boxes jSplit).2` produces a
valid box cover. -/
theorem IsBoxCover.refineBoxes {ι : Type*} [Fintype ι] {J : ℕ} {xLb0 xUb0 : ι → ℝ}
    {boxes : Fin J → (ι → ℝ) × (ι → ℝ)} (hCover : IsBoxCover xLb0 xUb0 boxes)
    (jSplit : Fin J) {x : ι → ℝ} (hx : x ∈ Set.Icc (boxes jSplit).1 (boxes jSplit).2) :
    IsBoxCover xLb0 xUb0 (Papers.arxiv_2208_06444.refineBoxes boxes jSplit x) := by
  refine ⟨fun k ↦ ?_, fun k₁ k₂ hne ↦ ?_, ?_⟩
  · dsimp only [Papers.arxiv_2208_06444.refineBoxes]
    rcases (refineBoxesEquiv ι jSplit).symm k with ⟨j, _⟩ | σ
    · exact hCover.1 j
    · exact splitChildLb_le_splitChildUb hx σ
  · dsimp only [Papers.arxiv_2208_06444.refineBoxes]
    have hne' : (refineBoxesEquiv ι jSplit).symm k₁ ≠ (refineBoxesEquiv ι jSplit).symm k₂ :=
      fun hEq ↦ hne ((refineBoxesEquiv ι jSplit).symm.injective hEq)
    rcases h₁ : (refineBoxesEquiv ι jSplit).symm k₁ with ⟨j₁, hj₁⟩ | σ₁ <;>
      rcases h₂ : (refineBoxesEquiv ι jSplit).symm k₂ with ⟨j₂, hj₂⟩ | σ₂
    · exact hCover.2.1 (fun hEq ↦ hne' (by rw [h₁, h₂]; exact congrArg Sum.inl (Subtype.ext hEq)))
    · exact (hCover.2.1 hj₁).mono_right (interior_mono (Icc_splitChild_subset_Icc hx σ₂))
    · exact (hCover.2.1 hj₂.symm).mono_left (interior_mono (Icc_splitChild_subset_Icc hx σ₁))
    · exact pairwise_disjoint_interior_splitChild _ _ x
        (fun hEq ↦ hne' (by rw [h₁, h₂]; exact congrArg Sum.inr hEq))
  · ext y; simp only [Set.mem_iUnion]; constructor
    · rintro ⟨k, hk⟩
      dsimp only [Papers.arxiv_2208_06444.refineBoxes] at hk
      rcases hEq : (refineBoxesEquiv ι jSplit).symm k with ⟨j, _⟩ | σ
      · rw [hEq] at hk; exact hCover.subset_Icc j hk
      · rw [hEq] at hk; exact hCover.subset_Icc jSplit (Icc_splitChild_subset_Icc hx σ hk)
    · intro hy
      obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (hCover.2.2.symm ▸ hy)
      by_cases hEq : j = jSplit
      · obtain ⟨σ, hσ⟩ := Set.mem_iUnion.mp ((iUnion_Icc_splitChild hx).symm ▸ (hEq ▸ hj))
        exact ⟨refineBoxesEquiv ι jSplit (Sum.inr σ),
          by simpa [Papers.arxiv_2208_06444.refineBoxes] using hσ⟩
      · exact ⟨refineBoxesEquiv ι jSplit (Sum.inl ⟨j, hEq⟩),
          by simpa [Papers.arxiv_2208_06444.refineBoxes] using hj⟩

/-- Updates box subdivision depths when box `jSplit` is refined into `2 ^ Fintype.card ι` children
of depth `depths jSplit + 1`. -/
noncomputable def refineDepths (ι : Type*) [Fintype ι] {J : ℕ} (depths : Fin J → ℕ)
    (jSplit : Fin J) : Fin (J - 1 + 2 ^ Fintype.card ι) → ℕ :=
  fun k ↦ match (refineBoxesEquiv ι jSplit).symm k with
    | Sum.inl j => depths j.1
    | Sum.inr _ => depths jSplit + 1

theorem refineDepths_def (ι : Type*) [Fintype ι] {J : ℕ} (depths : Fin J → ℕ)
    (jSplit : Fin J) (k : Fin (J - 1 + 2 ^ Fintype.card ι)) :
    refineDepths ι depths jSplit k = match (refineBoxesEquiv ι jSplit).symm k with
      | Sum.inl j => depths j.1
      | Sum.inr _ => depths jSplit + 1 := rfl
@[simp, grind =] theorem refineDepths_apply (ι : Type*) [Fintype ι] {J : ℕ} (depths : Fin J → ℕ)
    (jSplit : Fin J) (k : Fin (J - 1 + 2 ^ Fintype.card ι)) :
    refineDepths ι depths jSplit k = match (refineBoxesEquiv ι jSplit).symm k with
      | Sum.inl j => depths j.1
      | Sum.inr _ => depths jSplit + 1 := rfl

/-- Remaining splittable descendant potential $\sum_{r = 0}^{S - s - 1} B^r$ of a box at depth `s`
in a `B`-ary subdivision tree truncated at depth `S`. -/
def boxSplitPotential (B S s : ℕ) : ℕ :=
  ∑ r ∈ Finset.range (S - s), B ^ r

theorem boxSplitPotential_def (B S s : ℕ) :
    boxSplitPotential B S s = ∑ r ∈ Finset.range (S - s), B ^ r := rfl
@[simp, grind =] theorem boxSplitPotential_apply (B S s : ℕ) :
    boxSplitPotential B S s = ∑ r ∈ Finset.range (S - s), B ^ r := rfl

theorem boxSplitPotential_of_lt {B S s : ℕ} (hs : s < S) :
    boxSplitPotential B S s = B * boxSplitPotential B S (s + 1) + 1 := by
  unfold boxSplitPotential
  have hSub : S - s = (S - (s + 1)) + 1 := by omega
  rw [hSub, Finset.sum_range_succ', pow_zero, Finset.mul_sum]
  congr 1; exact Finset.sum_congr rfl fun _ _ ↦ pow_succ' _ _

/-- Splitting a single box `jSplit` at depth `depths jSplit < S` strictly decreases the total
`boxSplitPotential` sum by exactly `1`. -/
theorem sum_boxSplitPotential_refineDepths {ι : Type*} [Fintype ι] {J : ℕ}
    (depths : Fin J → ℕ) (jSplit : Fin J) {S : ℕ} (hLt : depths jSplit < S) :
    (∑ k : Fin (J - 1 + 2 ^ Fintype.card ι),
      boxSplitPotential (2 ^ Fintype.card ι) S (refineDepths ι depths jSplit k)) + 1 =
      ∑ j : Fin J, boxSplitPotential (2 ^ Fintype.card ι) S (depths j) := by
  classical
  let B := 2 ^ Fintype.card ι
  let f : ({j : Fin J // j ≠ jSplit} ⊕ (ι → Bool)) → ℕ := fun u ↦ match u with
    | Sum.inl j => boxSplitPotential B S (depths j.1)
    | Sum.inr _ => boxSplitPotential B S (depths jSplit + 1)
  have hSumEquiv : (∑ k : Fin (J - 1 + B),
      boxSplitPotential B S (refineDepths ι depths jSplit k)) = ∑ u, f u :=
    Fintype.sum_equiv (refineBoxesEquiv ι jSplit).symm _ f fun k ↦ by
      dsimp only [refineDepths, f]; rcases (refineBoxesEquiv ι jSplit).symm k with j | σ <;> rfl
  rw [hSumEquiv, Fintype.sum_sum_type]; dsimp only [f]
  have hRight : (∑ _ : ι → Bool, boxSplitPotential B S (depths jSplit + 1)) =
      B * boxSplitPotential B S (depths jSplit + 1) := by simp [B, Fintype.card_bool]
  have hLeft : (∑ j : {j : Fin J // j ≠ jSplit}, boxSplitPotential B S (depths j.1)) +
      boxSplitPotential B S (depths jSplit) =
      ∑ j : Fin J, boxSplitPotential B S (depths j) := by
    have hErase : (∑ j : {j : Fin J // j ≠ jSplit}, boxSplitPotential B S (depths j.1)) =
        ∑ j ∈ Finset.univ.erase jSplit, boxSplitPotential B S (depths j) := by
      rw [← Finset.sum_coe_sort (Finset.univ.erase jSplit)]
      exact Fintype.sum_equiv
        { toFun := fun j ↦ ⟨j.1, Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ j.1⟩⟩
          invFun := fun j ↦ ⟨j.1, Finset.ne_of_mem_erase j.2⟩
          left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl } _ _ fun _ ↦ rfl
    rw [hErase, add_comm]
    exact Finset.add_sum_erase Finset.univ (fun j ↦ boxSplitPotential B S (depths j))
      (Finset.mem_univ jSplit)
  have hPot := boxSplitPotential_of_lt (B := B) hLt
  change (∑ j : {j : Fin J // j ≠ jSplit}, boxSplitPotential B S (depths j.1)) +
      (∑ _ : ι → Bool, boxSplitPotential B S (depths jSplit + 1)) + 1 =
      ∑ j : Fin J, boxSplitPotential B S (depths j)
  rw [hRight, ← hLeft, hPot]; omega

end Papers.arxiv_2208_06444
