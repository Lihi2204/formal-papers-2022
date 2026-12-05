module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Devansh Jalota, Karthik Gopalakrishnan,
   Navid Azizan, Ramesh Johari, Marco Pavone, "Online Learning for Traffic Routing under Unknown
   Preferences", arXiv:2203.17150 (v1), https://arxiv.org/abs/2203.17150. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_17150.Equilibrium

/-!
# Linear Programming Relaxation and Toll-Only Concave Dual Reformulation

This module formalizes optimality for the linear programming relaxation of the system-optimum
traffic routing problem, its joint dual linear program in edge tolls and user cost potentials, weak
LP duality, and the equivalent toll-only concave dual reformulation from Section 4.1 of Jalota,
Gopalakrishnan, Azizan, Johari, and Pavone, *Online Learning for Traffic Routing under Unknown
Preferences* (`arXiv:2203.17150v1`).

## Main declarations

* `Papers.arxiv_2203_17150.IsLPOptimal`,
  `Papers.arxiv_2203_17150.IsLPOptimal.to_isLPFeasible`,
  `Papers.arxiv_2203_17150.IsLPOptimal.systemCost_le`: optimality for the system-optimum LP
  relaxation.
* `Papers.arxiv_2203_17150.IsDualLPFeasible`, `Papers.arxiv_2203_17150.dualLPObj`,
  `Papers.arxiv_2203_17150.IsDualLPOptimal`,
  `Papers.arxiv_2203_17150.isDualLPFeasible_iff_minUserCost`,
  `Papers.arxiv_2203_17150.dualLP_weak_duality`: dual LP feasibility, objective, optimality, and
  weak duality.
* `Papers.arxiv_2203_17150.tollDualObj`, `Papers.arxiv_2203_17150.IsTollDualOptimal`,
  `Papers.arxiv_2203_17150.dualLPObj_le_tollDualObj`,
  `Papers.arxiv_2203_17150.tollDualObj_le_systemCost`,
  `Papers.arxiv_2203_17150.isDualLPOptimal_iff_isTollDualOptimal`: toll-only concave dual
  reformulation and exact equivalence with joint dual LP optimality.

## Source correspondence

Formalizes Section 4.1 of `Arxiv_March_2022.tex`
(`arXiv:2203.17150v1`):

* Section 4.1 (, Problem `\eqref{eq:capacityObj1}`–`\eqref{eq:capacityCon3}`):
  `IsLPOptimal`.
* Section 4.1 (, Problem
  `\eqref{eq:DualOPT-Obj-Roughgarden2}`–`\eqref{eq:DualOPTcon2-Roughgarden3}`): `IsDualLPFeasible`,
  `dualLPObj`, `IsDualLPOptimal`, `isDualLPFeasible_iff_minUserCost`, `dualLP_weak_duality`.
* Section 4.1 (, Problem `\eqref{eq:DualOPT-Obj-Roughgarden3}`): `tollDualObj`,
  `IsTollDualOptimal`, `dualLPObj_le_tollDualObj`, `tollDualObj_le_systemCost`,
  `isDualLPOptimal_iff_isTollDualOptimal`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2203_17150

open Finset

/-! ### Primal LP optimality -/

section PrimalLP

variable {V : Type*} {Q : V → V → Type*} [Finite V] [∀ a b, Finite (Q a b)]
  {U : Type*} [Fintype U]

/-- Optimality for the linear programming relaxation of the system-optimum problem: `(f, f₀)` is
LP-feasible and minimizes `systemCost N.latency v lam` among all LP-feasible flows. -/
def IsLPOptimal (N : RoadNetwork V Q) (od : U → V × V) (v lam : U → ℝ)
    (f : PathFlow V Q U od) (f₀ : U → ℝ) : Prop :=
  IsLPFeasible N od f f₀ ∧
    ∀ f' f₀', IsLPFeasible N od f' f₀' →
      systemCost N.latency v lam f f₀ ≤ systemCost N.latency v lam f' f₀'

/-- Definitional unfolding of `IsLPOptimal`. -/
theorem isLPOptimal_def (N : RoadNetwork V Q) (od : U → V × V) (v lam : U → ℝ)
    (f : PathFlow V Q U od) (f₀ : U → ℝ) :
    IsLPOptimal N od v lam f f₀ =
      (IsLPFeasible N od f f₀ ∧
        ∀ f' f₀', IsLPFeasible N od f' f₀' →
          systemCost N.latency v lam f f₀ ≤ systemCost N.latency v lam f' f₀') := rfl

/-- Characterization of `IsLPOptimal`. -/
@[simp, grind =]
theorem isLPOptimal_iff {N : RoadNetwork V Q} {od : U → V × V} {v lam : U → ℝ}
    {f : PathFlow V Q U od} {f₀ : U → ℝ} :
    IsLPOptimal N od v lam f f₀ ↔
      IsLPFeasible N od f f₀ ∧
        ∀ f' f₀', IsLPFeasible N od f' f₀' →
          systemCost N.latency v lam f f₀ ≤ systemCost N.latency v lam f' f₀' := Iff.rfl

/-- Every LP-optimal flow is LP-feasible. -/
theorem IsLPOptimal.to_isLPFeasible {N : RoadNetwork V Q} {od : U → V × V} {v lam : U → ℝ}
    {f : PathFlow V Q U od} {f₀ : U → ℝ} (h : IsLPOptimal N od v lam f f₀) :
    IsLPFeasible N od f f₀ := h.1

/-- Every LP-optimal flow achieves system cost at most that of any LP-feasible flow. -/
theorem IsLPOptimal.systemCost_le {N : RoadNetwork V Q} {od : U → V × V} {v lam : U → ℝ}
    {f : PathFlow V Q U od} {f₀ : U → ℝ} (h : IsLPOptimal N od v lam f f₀)
    {f' : PathFlow V Q U od} {f₀' : U → ℝ} (hf' : IsLPFeasible N od f' f₀') :
    systemCost N.latency v lam f f₀ ≤ systemCost N.latency v lam f' f₀' := h.2 f' f₀' hf'

end PrimalLP

/-! ### Dual LP feasibility, objective, optimality, and weak duality -/

section DualLPFeasible

variable {V : Type*} {Q : V → V → Type*} {U : Type*}

/-- Dual LP feasibility for edge tolls `τ` and user cost potentials `μ`: tolls are nonnegative,
and each user's potential `μ u` is bounded above by the travel cost `pathCost N.latency τ (v u) P`
on every simple path `P` connecting `od u` and by the outside-option cost `lam u`. -/
def IsDualLPFeasible (N : RoadNetwork V Q) (od : U → V × V) (v lam : U → ℝ)
    (τ : TauCeti.Assignment Q ℝ) (μ : U → ℝ) : Prop :=
  (∀ ⦃a b : V⦄ (e : Q a b), 0 ≤ τ e) ∧
    (∀ u (P : TauCeti.SimplePath Q (od u).1 (od u).2),
      μ u ≤ pathCost N.latency τ (v u) P) ∧
    (∀ u, μ u ≤ lam u)

/-- Definitional unfolding of `IsDualLPFeasible`. -/
theorem isDualLPFeasible_def (N : RoadNetwork V Q) (od : U → V × V) (v lam : U → ℝ)
    (τ : TauCeti.Assignment Q ℝ) (μ : U → ℝ) :
    IsDualLPFeasible N od v lam τ μ =
      ((∀ ⦃a b : V⦄ (e : Q a b), 0 ≤ τ e) ∧
        (∀ u (P : TauCeti.SimplePath Q (od u).1 (od u).2),
          μ u ≤ pathCost N.latency τ (v u) P) ∧
        (∀ u, μ u ≤ lam u)) := rfl

/-- Characterization of `IsDualLPFeasible`. -/
@[simp, grind =]
theorem isDualLPFeasible_iff {N : RoadNetwork V Q} {od : U → V × V} {v lam : U → ℝ}
    {τ : TauCeti.Assignment Q ℝ} {μ : U → ℝ} :
    IsDualLPFeasible N od v lam τ μ ↔
      (∀ ⦃a b : V⦄ (e : Q a b), 0 ≤ τ e) ∧
        (∀ u (P : TauCeti.SimplePath Q (od u).1 (od u).2),
          μ u ≤ pathCost N.latency τ (v u) P) ∧
        (∀ u, μ u ≤ lam u) := Iff.rfl

/-- Dual LP-feasible edge tolls are nonnegative on every directed edge. -/
theorem IsDualLPFeasible.toll_nonneg {N : RoadNetwork V Q} {od : U → V × V} {v lam : U → ℝ}
    {τ : TauCeti.Assignment Q ℝ} {μ : U → ℝ}
    (h : IsDualLPFeasible N od v lam τ μ) :
    ∀ ⦃a b : V⦄ (e : Q a b), 0 ≤ τ e := h.1

/-- Dual LP-feasible potentials bound every simple path cost from below. -/
theorem IsDualLPFeasible.le_pathCost {N : RoadNetwork V Q} {od : U → V × V} {v lam : U → ℝ}
    {τ : TauCeti.Assignment Q ℝ} {μ : U → ℝ}
    (h : IsDualLPFeasible N od v lam τ μ) (u : U)
    (P : TauCeti.SimplePath Q (od u).1 (od u).2) :
    μ u ≤ pathCost N.latency τ (v u) P := h.2.1 u P

/-- Dual LP-feasible potentials bound every outside-option cost from below. -/
theorem IsDualLPFeasible.le_outside {N : RoadNetwork V Q} {od : U → V × V} {v lam : U → ℝ}
    {τ : TauCeti.Assignment Q ℝ} {μ : U → ℝ}
    (h : IsDualLPFeasible N od v lam τ μ) (u : U) :
    μ u ≤ lam u := h.2.2 u

end DualLPFeasible

section DualLP

variable {V : Type*} {Q : V → V → Type*} [Fintype V] [∀ a b, Fintype (Q a b)]

/-- Characterization of `IsDualLPFeasible` in terms of `minUserCost`. -/
theorem isDualLPFeasible_iff_minUserCost {U : Type*}
    {N : RoadNetwork V Q} {od : U → V × V} {v lam : U → ℝ}
    {τ : TauCeti.Assignment Q ℝ} {μ : U → ℝ} :
    IsDualLPFeasible N od v lam τ μ ↔
      (∀ ⦃a b : V⦄ (e : Q a b), 0 ≤ τ e) ∧
        ∀ u, μ u ≤ minUserCost N.latency τ (v u) (lam u) (od u) := by
  rw [isDualLPFeasible_iff]
  simp_rw [le_minUserCost_iff, forall_and]

/-- Dual LP-feasible potentials are bounded above by `minUserCost` for every user. -/
theorem IsDualLPFeasible.le_minUserCost {U : Type*}
    {N : RoadNetwork V Q} {od : U → V × V} {v lam : U → ℝ}
    {τ : TauCeti.Assignment Q ℝ} {μ : U → ℝ}
    (h : IsDualLPFeasible N od v lam τ μ) (u : U) :
    μ u ≤ minUserCost N.latency τ (v u) (lam u) (od u) :=
  (isDualLPFeasible_iff_minUserCost.mp h).2 u

variable {U : Type*} [Fintype U]

/-- Dual LP objective value `∑ u, μ u - ∑ e, τ e * c e` for edge tolls `τ` and user cost
potentials `μ` on road network `N`. -/
def dualLPObj (N : RoadNetwork V Q) (τ : TauCeti.Assignment Q ℝ) (μ : U → ℝ) : ℝ :=
  (∑ u : U, μ u) - TauCeti.assignmentCost τ N.capacity

/-- Definitional unfolding of `dualLPObj`. -/
theorem dualLPObj_def (N : RoadNetwork V Q) (τ : TauCeti.Assignment Q ℝ) (μ : U → ℝ) :
    dualLPObj N τ μ = (∑ u : U, μ u) - TauCeti.assignmentCost τ N.capacity := rfl

/-- Dual LP optimality: `(τ, μ)` is dual LP-feasible and maximizes `dualLPObj N` among all dual
LP-feasible pairs. -/
def IsDualLPOptimal (N : RoadNetwork V Q) (od : U → V × V) (v lam : U → ℝ)
    (τ : TauCeti.Assignment Q ℝ) (μ : U → ℝ) : Prop :=
  IsDualLPFeasible N od v lam τ μ ∧
    ∀ τ' μ', IsDualLPFeasible N od v lam τ' μ' →
      dualLPObj N τ' μ' ≤ dualLPObj N τ μ

/-- Definitional unfolding of `IsDualLPOptimal`. -/
theorem isDualLPOptimal_def (N : RoadNetwork V Q) (od : U → V × V) (v lam : U → ℝ)
    (τ : TauCeti.Assignment Q ℝ) (μ : U → ℝ) :
    IsDualLPOptimal N od v lam τ μ =
      (IsDualLPFeasible N od v lam τ μ ∧
        ∀ τ' μ', IsDualLPFeasible N od v lam τ' μ' →
          dualLPObj N τ' μ' ≤ dualLPObj N τ μ) := rfl

/-- Characterization of `IsDualLPOptimal`. -/
@[simp, grind =]
theorem isDualLPOptimal_iff {N : RoadNetwork V Q} {od : U → V × V} {v lam : U → ℝ}
    {τ : TauCeti.Assignment Q ℝ} {μ : U → ℝ} :
    IsDualLPOptimal N od v lam τ μ ↔
      IsDualLPFeasible N od v lam τ μ ∧
        ∀ τ' μ', IsDualLPFeasible N od v lam τ' μ' →
          dualLPObj N τ' μ' ≤ dualLPObj N τ μ := Iff.rfl

/-- Every dual LP-optimal pair is dual LP-feasible. -/
theorem IsDualLPOptimal.to_isDualLPFeasible {N : RoadNetwork V Q} {od : U → V × V} {v lam : U → ℝ}
    {τ : TauCeti.Assignment Q ℝ} {μ : U → ℝ} (h : IsDualLPOptimal N od v lam τ μ) :
    IsDualLPFeasible N od v lam τ μ := h.1

/-- Every dual LP-optimal pair achieves dual objective at least that of any dual LP-feasible
pair. -/
theorem IsDualLPOptimal.dualLPObj_le {N : RoadNetwork V Q} {od : U → V × V} {v lam : U → ℝ}
    {τ : TauCeti.Assignment Q ℝ} {μ : U → ℝ} (h : IsDualLPOptimal N od v lam τ μ)
    {τ' : TauCeti.Assignment Q ℝ} {μ' : U → ℝ} (h' : IsDualLPFeasible N od v lam τ' μ') :
    dualLPObj N τ' μ' ≤ dualLPObj N τ μ := h.2 τ' μ' h'

/-- Weak LP duality: for any LP-feasible flow `(f, f₀)` and any dual LP-feasible pair `(τ, μ)`,
the dual objective `dualLPObj N τ μ` is at most `systemCost N.latency v lam f f₀`. -/
theorem dualLP_weak_duality {N : RoadNetwork V Q} {od : U → V × V} {v lam : U → ℝ}
    {f : PathFlow V Q U od} {f₀ : U → ℝ} {τ : TauCeti.Assignment Q ℝ} {μ : U → ℝ}
    (hf : IsLPFeasible N od f f₀) (hdual : IsDualLPFeasible N od v lam τ μ) :
    dualLPObj N τ μ ≤ systemCost N.latency v lam f f₀ := by
  rw [dualLPObj_def]
  have hsum_μ : ∑ u : U, μ u ≤ ∑ u : U, minUserCost N.latency τ (v u) (lam u) (od u) :=
    Finset.sum_le_sum fun u _ ↦ hdual.le_minUserCost u
  have hmin := sum_minUserCost_le N.latency v lam τ hf.unitSum hf.nonneg hf.outside_nonneg
  have hcap := assignmentCost_le_capacity_of_isLPFeasible hdual.toll_nonneg hf
  linarith

end DualLP

/-! ### Toll-only concave dual reformulation -/

section TollDual

variable {V : Type*} {Q : V → V → Type*} [Fintype V] [∀ a b, Fintype (Q a b)]
  {U : Type*} [Fintype U]

/-- Toll-only concave dual objective `∑ u, minUserCost N.latency τ (v u) (lam u) (od u) - ∑ e,
τ e * c e` obtained by eliminating the user cost potential variables `μ`. -/
noncomputable def tollDualObj (N : RoadNetwork V Q) (od : U → V × V) (v lam : U → ℝ)
    (τ : TauCeti.Assignment Q ℝ) : ℝ :=
  (∑ u : U, minUserCost N.latency τ (v u) (lam u) (od u)) - TauCeti.assignmentCost τ N.capacity

/-- Definitional unfolding of `tollDualObj`. -/
theorem tollDualObj_def (N : RoadNetwork V Q) (od : U → V × V) (v lam : U → ℝ)
    (τ : TauCeti.Assignment Q ℝ) :
    tollDualObj N od v lam τ =
      (∑ u : U, minUserCost N.latency τ (v u) (lam u) (od u)) -
        TauCeti.assignmentCost τ N.capacity := rfl

/-- Optimality for the toll-only concave dual problem: `τ` is nonnegative on every edge and
maximizes `tollDualObj N od v lam` among all nonnegative edge toll assignments. -/
def IsTollDualOptimal (N : RoadNetwork V Q) (od : U → V × V) (v lam : U → ℝ)
    (τ : TauCeti.Assignment Q ℝ) : Prop :=
  (∀ ⦃a b : V⦄ (e : Q a b), 0 ≤ τ e) ∧
    ∀ τ', (∀ ⦃a b : V⦄ (e : Q a b), 0 ≤ τ' e) →
      tollDualObj N od v lam τ' ≤ tollDualObj N od v lam τ

/-- Definitional unfolding of `IsTollDualOptimal`. -/
theorem isTollDualOptimal_def (N : RoadNetwork V Q) (od : U → V × V) (v lam : U → ℝ)
    (τ : TauCeti.Assignment Q ℝ) :
    IsTollDualOptimal N od v lam τ =
      ((∀ ⦃a b : V⦄ (e : Q a b), 0 ≤ τ e) ∧
        ∀ τ', (∀ ⦃a b : V⦄ (e : Q a b), 0 ≤ τ' e) →
          tollDualObj N od v lam τ' ≤ tollDualObj N od v lam τ) := rfl

/-- Characterization of `IsTollDualOptimal`. -/
@[simp, grind =]
theorem isTollDualOptimal_iff {N : RoadNetwork V Q} {od : U → V × V} {v lam : U → ℝ}
    {τ : TauCeti.Assignment Q ℝ} :
    IsTollDualOptimal N od v lam τ ↔
      (∀ ⦃a b : V⦄ (e : Q a b), 0 ≤ τ e) ∧
        ∀ τ', (∀ ⦃a b : V⦄ (e : Q a b), 0 ≤ τ' e) →
          tollDualObj N od v lam τ' ≤ tollDualObj N od v lam τ := Iff.rfl

/-- Toll-dual optimal edge tolls are nonnegative on every directed edge. -/
theorem IsTollDualOptimal.toll_nonneg {N : RoadNetwork V Q} {od : U → V × V} {v lam : U → ℝ}
    {τ : TauCeti.Assignment Q ℝ} (h : IsTollDualOptimal N od v lam τ) :
    ∀ ⦃a b : V⦄ (e : Q a b), 0 ≤ τ e := h.1

/-- Toll-dual optimal tolls maximize `tollDualObj N od v lam` among nonnegative tolls. -/
theorem IsTollDualOptimal.tollDualObj_le {N : RoadNetwork V Q} {od : U → V × V} {v lam : U → ℝ}
    {τ : TauCeti.Assignment Q ℝ} (h : IsTollDualOptimal N od v lam τ)
    {τ' : TauCeti.Assignment Q ℝ} (hτ' : ∀ ⦃a b : V⦄ (e : Q a b), 0 ≤ τ' e) :
    tollDualObj N od v lam τ' ≤ tollDualObj N od v lam τ := h.2 τ' hτ'

/-- For any dual LP-feasible pair `(τ, μ)`, `dualLPObj N τ μ` is bounded above by
`tollDualObj N od v lam τ`. -/
theorem dualLPObj_le_tollDualObj {N : RoadNetwork V Q} {od : U → V × V} {v lam : U → ℝ}
    {τ : TauCeti.Assignment Q ℝ} {μ : U → ℝ} (hdual : IsDualLPFeasible N od v lam τ μ) :
    dualLPObj N τ μ ≤ tollDualObj N od v lam τ := by
  rw [dualLPObj_def, tollDualObj_def]
  exact sub_le_sub_right (Finset.sum_le_sum fun u _ ↦ hdual.le_minUserCost u) _

/-- Weak duality for the toll-only dual: for any nonnegative toll assignment `τ` and any
LP-feasible flow `(f, f₀)`, `tollDualObj N od v lam τ ≤ systemCost N.latency v lam f f₀`. -/
theorem tollDualObj_le_systemCost {N : RoadNetwork V Q} {od : U → V × V} {v lam : U → ℝ}
    {τ : TauCeti.Assignment Q ℝ} (hτ : ∀ ⦃a b : V⦄ (e : Q a b), 0 ≤ τ e)
    {f : PathFlow V Q U od} {f₀ : U → ℝ} (hf : IsLPFeasible N od f f₀) :
    tollDualObj N od v lam τ ≤ systemCost N.latency v lam f f₀ := by
  rw [tollDualObj_def]
  have hmin := sum_minUserCost_le N.latency v lam τ hf.unitSum hf.nonneg hf.outside_nonneg
  have hcap := assignmentCost_le_capacity_of_isLPFeasible hτ hf
  linarith

/-- Equivalence between joint dual LP optimality of `(τ, μ)` and toll-only dual optimality of `τ`
with exact user-cost potential attainment `μ u = minUserCost N.latency τ (v u) (lam u) (od u)`. -/
theorem isDualLPOptimal_iff_isTollDualOptimal {N : RoadNetwork V Q} {od : U → V × V}
    {v lam : U → ℝ} {τ : TauCeti.Assignment Q ℝ} {μ : U → ℝ} :
    IsDualLPOptimal N od v lam τ μ ↔
      IsTollDualOptimal N od v lam τ ∧
        ∀ u, μ u = minUserCost N.latency τ (v u) (lam u) (od u) := by
  refine ⟨fun hopt ↦ ?_, fun ⟨htoll, hμ⟩ ↦ ?_⟩
  · have hfeas := hopt.to_isDualLPFeasible
    let μOpt : U → ℝ := fun u ↦ minUserCost N.latency τ (v u) (lam u) (od u)
    have hfeasOpt : IsDualLPFeasible N od v lam τ μOpt :=
      isDualLPFeasible_iff_minUserCost.mpr ⟨hfeas.toll_nonneg, fun _ ↦ le_rfl⟩
    have hle_obj := hopt.dualLPObj_le hfeasOpt
    rw [dualLPObj_def, dualLPObj_def] at hle_obj
    have hsum_eq : ∑ u : U, (μOpt u - μ u) = 0 := by
      refine le_antisymm ?_
        (Finset.sum_nonneg fun u _ ↦ sub_nonneg.mpr (hfeas.le_minUserCost u))
      rw [Finset.sum_sub_distrib]
      linarith
    have hμ_eq : ∀ u, μ u = μOpt u := fun u ↦ by
      have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun u' _ ↦
        sub_nonneg.mpr (hfeas.le_minUserCost u')).mp hsum_eq u (Finset.mem_univ u)
      linarith
    refine ⟨⟨hfeas.toll_nonneg, fun τ' hτ' ↦ ?_⟩, hμ_eq⟩
    let μ' : U → ℝ := fun u ↦ minUserCost N.latency τ' (v u) (lam u) (od u)
    have hfeas' : IsDualLPFeasible N od v lam τ' μ' :=
      isDualLPFeasible_iff_minUserCost.mpr ⟨hτ', fun _ ↦ le_rfl⟩
    have hle' := hopt.dualLPObj_le hfeas'
    rw [tollDualObj_def, tollDualObj_def]
    rw [dualLPObj_def, dualLPObj_def] at hle'
    have hsum_μ : ∑ u : U, μ u = ∑ u : U, μOpt u := Finset.sum_congr rfl fun u _ ↦ hμ_eq u
    linarith
  · have hfeas : IsDualLPFeasible N od v lam τ μ :=
      isDualLPFeasible_iff_minUserCost.mpr ⟨htoll.toll_nonneg, fun u ↦ (hμ u).le⟩
    refine ⟨hfeas, fun τ' μ' hfeas' ↦ ?_⟩
    have h1 := dualLPObj_le_tollDualObj hfeas'
    have h2 := htoll.tollDualObj_le hfeas'.toll_nonneg
    have hEq : tollDualObj N od v lam τ = dualLPObj N τ μ := by
      rw [tollDualObj_def, dualLPObj_def]
      simp_rw [hμ]
    exact h1.trans (h2.trans_eq hEq)

end TollDual

end Papers.arxiv_2203_17150
