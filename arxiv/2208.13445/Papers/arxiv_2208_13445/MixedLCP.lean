module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Biefel and Martin Schmidt,
   "On the Relation Between Affinely Adjustable Robust Linear Complementarity and Mixed-Integer
   Linear Feasibility Problems", arXiv:2208.13445 (v3), https://arxiv.org/abs/2208.13445.
   Original paper copyright (c) 2022 Christian Biefel and Martin Schmidt, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2208_13445.MainResults

/-!
# Decision-Dependent Uncertainty Sets and Affinely Adjustable Robust Mixed LCPs

This module formalizes Subsections 4.3 (*Decision-Dependent Uncertainty Sets*) and 4.4
(*Mixed LCPs*) of Christian Biefel and Martin Schmidt, *"On the Relation Between Affinely
Adjustable Robust Linear Complementarity and Mixed-Integer Linear Feasibility Problems"*
(`arXiv:2208.13445v3`).

In Subsection 4.3, the polyhedral uncertainty set depends affinely on the nominal decision $r$ via
$\mathcal{U}(r) = \{u \in \mathbb{R}^k \mid \Theta u \ge \zeta + \Psi r\}$. Under linear-hull
invariance $\mathrm{lin}(\mathcal{U}(r)) = \mathrm{lin}(\mathcal{U}(0))$ and
$0 \in \mathrm{relint}(\mathcal{U}(r))$, extending the dual objective constraints by the bilinear
terms $(\Psi r)^\top A_{\bullet, i}$ and $(\Psi r)^\top C_{\bullet, i}$ yields an exact MIQP
reformulation; moreover, small deviations $\Psi r$ vanishing on nominal implicit equalities and
preserving strict slackness at $0$ keep the implicit equalities, $0 \in \mathrm{relint}$, and linear
hull unchanged. In Subsection 4.4, we formalize deterministic and uncertain mixed LCPs (for both
non-adjustable $y$ and affinely adjustable $y(u) = E u + s$), their basis and active-support
characterizations, and big-$M$ equivalences for the adapted MILP formulations.

## Main declarations

- **Decision-dependent uncertainty and MIQP**:
  `Papers.arxiv_2208_13445.decisionDepUncertaintySet`,
  `Papers.arxiv_2208_13445.IsDecisionDepMIQPFeasible`,
  `Papers.arxiv_2208_13445.isDecisionDepMIQPFeasible_iff_isAARLCPMILPFeasible`,
  `Papers.arxiv_2208_13445.IsDecisionDepMIQPFeasible.isAARLCPSolution`,
  `Papers.arxiv_2208_13445.isAARLCPSolution_decisionDep_iff_miqp_of_le`,
  `Papers.arxiv_2208_13445.isAARLCPSolution_decisionDep_iff_exists_bigM_miqp`,
  `Papers.arxiv_2208_13445.polyhedralImplicitEqSet_decisionDep_eq`,
  `Papers.arxiv_2208_13445.zero_mem_intrinsicInterior_decisionDepUncertaintySet`,
  `Papers.arxiv_2208_13445.span_decisionDepUncertaintySet_eq`.
- **Deterministic and uncertain mixed LCPs**: `Papers.arxiv_2208_13445.IsMixedLCPSolution`,
  `Papers.arxiv_2208_13445.IsAARMixedLCPSolution`,
  `Papers.arxiv_2208_13445.IsStaticYAARMixedLCPSolution`,
  `Papers.arxiv_2208_13445.mixed_equality_adjustable_iff_basis`,
  `Papers.arxiv_2208_13445.mixed_equality_staticY_iff_basis`,
  `Papers.arxiv_2208_13445.isAARMixedLCPSolution_iff_active_and_basis`,
  `Papers.arxiv_2208_13445.isStaticYAARMixedLCPSolution_iff_active_and_basis`.
- **Adapted MILP formulations and benchmarks**:
  `Papers.arxiv_2208_13445.IsStaticYMixedLCPMILPFeasible`,
  `Papers.arxiv_2208_13445.IsAARMixedLCPMILPFeasible`,
  `Papers.arxiv_2208_13445.exists_bigM_staticYMixedLCPMILPFeasible_iff`,
  `Papers.arxiv_2208_13445.exists_bigM_aarMixedLCPMILPFeasible_iff`,
  `Papers.arxiv_2208_13445.witness_decisionDep_fin_two`,
  `Papers.arxiv_2208_13445.witness_staticY_mixedLCP_fin_two`,
  `Papers.arxiv_2208_13445.witness_adjustable_mixedLCP_fin_two`.

## Source correspondence

- `arXiv:2208.13445v3`, Subsection 4.3 (`remarks.tex`, lines 111–129): decision-dependent
  uncertainty $\mathcal{U}(r) = \{u \in \mathbb{R}^k : \Theta u \ge \zeta + \Psi r\}$, quadratic
  extension of `\eqref{eq:MIP-A1}` and `\eqref{eq:MIP-C1}`, and small-deviation linear-hull
  invariance.
- `arXiv:2208.13445v3`, Subsection 4.4 (`\label{sec:mixedlcp}`, `mixedlcp.tex`, lines 1–55):
  deterministic mixed LCP `\eqref{eq:mixedlcp}` and `\eqref{eq:mixedlcp-equality}`, uncertain mixed
  LCPs with static and adjustable $y$, equality basis constraints, and adapted MILPs.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2208_13445

open Complementarity Matrix Optimization

/-! ### 1. Decision-dependent polyhedral uncertainty sets and MIQP reformulation -/

section DecisionDepUncertaintySet
variable {γ κ ι : Type*} [Fintype κ] [Fintype ι]

/-- Decision-dependent polyhedral uncertainty set
$\mathcal{U}(r) = \{u \in \mathbb{R}^\kappa \mid \Theta u \ge \zeta + \Psi r\}$. -/
@[expose] def decisionDepUncertaintySet (Θ : Matrix γ κ ℝ) (ζ : γ → ℝ) (Ψ : Matrix γ ι ℝ)
    (r : ι → ℝ) : Set (κ → ℝ) := polyhedralUncertaintySet Θ (ζ + Ψ *ᵥ r)
theorem decisionDepUncertaintySet_def (Θ : Matrix γ κ ℝ) (ζ : γ → ℝ) (Ψ : Matrix γ ι ℝ)
    (r : ι → ℝ) :
    decisionDepUncertaintySet Θ ζ Ψ r = polyhedralUncertaintySet Θ (ζ + Ψ *ᵥ r) := rfl
@[simp, grind =] theorem mem_decisionDepUncertaintySet_iff {Θ : Matrix γ κ ℝ} {ζ : γ → ℝ}
    {Ψ : Matrix γ ι ℝ} {r : ι → ℝ} {u : κ → ℝ} :
    u ∈ decisionDepUncertaintySet Θ ζ Ψ r ↔ ζ + Ψ *ᵥ r ≤ Θ *ᵥ u := Iff.rfl
/-- At `r = 0`, `decisionDepUncertaintySet Θ ζ Ψ 0` recovers `polyhedralUncertaintySet Θ ζ`. -/
@[simp] theorem decisionDepUncertaintySet_zero (Θ : Matrix γ κ ℝ) (ζ : γ → ℝ) (Ψ : Matrix γ ι ℝ) :
    decisionDepUncertaintySet Θ ζ Ψ (0 : ι → ℝ) = polyhedralUncertaintySet Θ ζ := by
  rw [decisionDepUncertaintySet_def, mulVec_zero, add_zero]
/-- When `Ψ = 0`, `decisionDepUncertaintySet Θ ζ 0 r` equals `polyhedralUncertaintySet Θ ζ`. -/
@[simp] theorem decisionDepUncertaintySet_zero_matrix (Θ : Matrix γ κ ℝ) (ζ : γ → ℝ) (r : ι → ℝ) :
    decisionDepUncertaintySet Θ ζ (0 : Matrix γ ι ℝ) r = polyhedralUncertaintySet Θ ζ := by
  rw [decisionDepUncertaintySet_def, zero_mulVec, add_zero]
/-- Every decision-dependent polyhedral uncertainty set is convex for fixed `r`. -/
theorem convex_decisionDepUncertaintySet (Θ : Matrix γ κ ℝ) (ζ : γ → ℝ) (Ψ : Matrix γ ι ℝ)
    (r : ι → ℝ) : Convex ℝ (decisionDepUncertaintySet Θ ζ Ψ r) :=
  convex_polyhedralUncertaintySet Θ (ζ + Ψ *ᵥ r)
/-- Every decision-dependent polyhedral uncertainty set is closed for fixed `r`. -/
theorem isClosed_decisionDepUncertaintySet (Θ : Matrix γ κ ℝ) (ζ : γ → ℝ) (Ψ : Matrix γ ι ℝ)
    (r : ι → ℝ) : IsClosed (decisionDepUncertaintySet Θ ζ Ψ r) :=
  isClosed_polyhedralUncertaintySet Θ (ζ + Ψ *ᵥ r)
end DecisionDepUncertaintySet

section DecisionDepMIQP
variable {n k g : ℕ} {ν : Type*} (M : Matrix (Fin n) (Fin n) ℝ) (q : Fin n → ℝ)
  (T : Matrix (Fin n) (Fin k) ℝ) (Θ : Matrix (Fin g) (Fin k) ℝ) (ζ : Fin g → ℝ)
  (Ψ : Matrix (Fin g) (Fin n) ℝ)
  (v : Module.Basis ν ℝ (Submodule.span ℝ (polyhedralUncertaintySet Θ ζ))) (h : ℕ)

/-- Mixed-integer quadratic feasibility predicate for AAR-LCPs over
$\mathcal{U}(r) = \{u \in \mathbb{R}^k \mid \Theta u \ge \zeta + \Psi r\}$, retaining the nominal
basis `v` and adjoining the bilinear terms `(Ψ *ᵥ r) ⬝ᵥ A_{•, i}` and `(Ψ *ᵥ r) ⬝ᵥ C_{•, i}`. -/
def IsDecisionDepMIQPFeasible (b : ℝ) (x : Fin n → ℝ) (D : Matrix (Fin n) (Fin k) ℝ)
    (r : Fin n → ℝ) (A C : Matrix (Fin g) (Fin n) ℝ) : Prop :=
  IsBinaryVec x ∧ (∀ i, 0 ≤ r i) ∧ (∀ s i, 0 ≤ A s i) ∧ (∀ s i, 0 ≤ C s i) ∧ (∀ i, r i ≤ b * x i) ∧
    (∀ i, 0 ≤ (M *ᵥ r + q) i ∧ (M *ᵥ r + q) i ≤ b * (1 - x i)) ∧
    (∀ i j, -b * (1 - x i) ≤ ((M * D + T) *ᵥ (v j : Fin k → ℝ)) i ∧
      ((M * D + T) *ᵥ (v j : Fin k → ℝ)) i ≤ b * (1 - x i)) ∧
    (∀ i, 0 ≤ ζ ⬝ᵥ (fun s ↦ A s i) + (Ψ *ᵥ r) ⬝ᵥ (fun s ↦ A s i) + r i) ∧
    (∀ i, Θᵀ *ᵥ (fun s ↦ A s i) = D i) ∧
    (∀ i, 0 ≤ ζ ⬝ᵥ (fun s ↦ C s i) + (Ψ *ᵥ r) ⬝ᵥ (fun s ↦ C s i) + (M *ᵥ r + q) i) ∧
    (∀ i, Θᵀ *ᵥ (fun s ↦ C s i) = (M * D + T) i) ∧ HasFixedFirstRows h D
theorem isDecisionDepMIQPFeasible_def (b : ℝ) (x : Fin n → ℝ) (D : Matrix (Fin n) (Fin k) ℝ)
    (r : Fin n → ℝ) (A C : Matrix (Fin g) (Fin n) ℝ) :
    IsDecisionDepMIQPFeasible M q T Θ ζ Ψ v h b x D r A C ↔
      IsBinaryVec x ∧ (∀ i, 0 ≤ r i) ∧ (∀ s i, 0 ≤ A s i) ∧ (∀ s i, 0 ≤ C s i) ∧
        (∀ i, r i ≤ b * x i) ∧ (∀ i, 0 ≤ (M *ᵥ r + q) i ∧ (M *ᵥ r + q) i ≤ b * (1 - x i)) ∧
        (∀ i j, -b * (1 - x i) ≤ ((M * D + T) *ᵥ (v j : Fin k → ℝ)) i ∧
          ((M * D + T) *ᵥ (v j : Fin k → ℝ)) i ≤ b * (1 - x i)) ∧
        (∀ i, 0 ≤ ζ ⬝ᵥ (fun s ↦ A s i) + (Ψ *ᵥ r) ⬝ᵥ (fun s ↦ A s i) + r i) ∧
        (∀ i, Θᵀ *ᵥ (fun s ↦ A s i) = D i) ∧
        (∀ i, 0 ≤ ζ ⬝ᵥ (fun s ↦ C s i) + (Ψ *ᵥ r) ⬝ᵥ (fun s ↦ C s i) + (M *ᵥ r + q) i) ∧
        (∀ i, Θᵀ *ᵥ (fun s ↦ C s i) = (M * D + T) i) ∧ HasFixedFirstRows h D := Iff.rfl
end DecisionDepMIQP

section DecisionDepMIQPAPI
variable {n k g : ℕ} {ν : Type*} {M : Matrix (Fin n) (Fin n) ℝ} {q : Fin n → ℝ}
  {T : Matrix (Fin n) (Fin k) ℝ} {Θ : Matrix (Fin g) (Fin k) ℝ} {ζ : Fin g → ℝ}
  {Ψ : Matrix (Fin g) (Fin n) ℝ}
  {v : Module.Basis ν ℝ (Submodule.span ℝ (polyhedralUncertaintySet Θ ζ))} {h : ℕ}
  {b : ℝ} {x : Fin n → ℝ} {D : Matrix (Fin n) (Fin k) ℝ} {r : Fin n → ℝ}
  {A C : Matrix (Fin g) (Fin n) ℝ}

@[simp, grind =] theorem isDecisionDepMIQPFeasible_iff :
    IsDecisionDepMIQPFeasible M q T Θ ζ Ψ v h b x D r A C ↔
      IsBinaryVec x ∧ (∀ i, 0 ≤ r i) ∧ (∀ s i, 0 ≤ A s i) ∧ (∀ s i, 0 ≤ C s i) ∧
        (∀ i, r i ≤ b * x i) ∧ (∀ i, 0 ≤ (M *ᵥ r + q) i ∧ (M *ᵥ r + q) i ≤ b * (1 - x i)) ∧
        (∀ i j, -b * (1 - x i) ≤ ((M * D + T) *ᵥ (v j : Fin k → ℝ)) i ∧
          ((M * D + T) *ᵥ (v j : Fin k → ℝ)) i ≤ b * (1 - x i)) ∧
        (∀ i, 0 ≤ ζ ⬝ᵥ (fun s ↦ A s i) + (Ψ *ᵥ r) ⬝ᵥ (fun s ↦ A s i) + r i) ∧
        (∀ i, Θᵀ *ᵥ (fun s ↦ A s i) = D i) ∧
        (∀ i, 0 ≤ ζ ⬝ᵥ (fun s ↦ C s i) + (Ψ *ᵥ r) ⬝ᵥ (fun s ↦ C s i) + (M *ᵥ r + q) i) ∧
        (∀ i, Θᵀ *ᵥ (fun s ↦ C s i) = (M * D + T) i) ∧ HasFixedFirstRows h D := Iff.rfl

/-- Extraction of `HasFixedFirstRows h D` from `IsDecisionDepMIQPFeasible`. -/
theorem IsDecisionDepMIQPFeasible.hasFixedFirstRows
    (hfeas : IsDecisionDepMIQPFeasible M q T Θ ζ Ψ v h b x D r A C) : HasFixedFirstRows h D :=
  hfeas.2.2.2.2.2.2.2.2.2.2.2
/-- Under linear-hull invariance, `IsDecisionDepMIQPFeasible` coincides with
`IsAARLCPMILPFeasible` for right-hand side `ζ + Ψ *ᵥ r` and the transported basis. -/
theorem isDecisionDepMIQPFeasible_iff_isAARLCPMILPFeasible
    (hspan : Submodule.span ℝ (polyhedralUncertaintySet Θ (ζ + Ψ *ᵥ r)) =
      Submodule.span ℝ (polyhedralUncertaintySet Θ ζ)) :
    IsDecisionDepMIQPFeasible M q T Θ ζ Ψ v h b x D r A C ↔
      IsAARLCPMILPFeasible M q T Θ (ζ + Ψ *ᵥ r)
        (v.map (LinearEquiv.ofEq _ _ hspan.symm)) h b x D r A C := by
  rw [isDecisionDepMIQPFeasible_iff, isAARLCPMILPFeasible_iff]
  simp only [Module.Basis.map_apply, LinearEquiv.coe_ofEq_apply, add_dotProduct]
/-- Increasing `b₁ ≤ b₂` preserves `IsDecisionDepMIQPFeasible` for the same `(x, D, r, A, C)`. -/
theorem IsDecisionDepMIQPFeasible.mono_bigM {b₁ b₂ : ℝ}
    (hfeas : IsDecisionDepMIQPFeasible M q T Θ ζ Ψ v h b₁ x D r A C) (hb : b₁ ≤ b₂) :
    IsDecisionDepMIQPFeasible M q T Θ ζ Ψ v h b₂ x D r A C := by
  rcases hfeas with ⟨hx, hr_nn, hA_nn, hC_nn, hr_ub, hnom, hbas, hA_obj, hA_eq, hC_obj, hC_eq,
    hfix⟩
  have hx_nn : ∀ i, 0 ≤ x i := fun i ↦ by rcases isBinaryVec_iff.mp hx i with h | h <;> simp [h]
  have hx_sub : ∀ i, 0 ≤ 1 - x i := fun i ↦ by
    rcases isBinaryVec_iff.mp hx i with h | h <;> norm_num [h]
  refine ⟨hx, hr_nn, hA_nn, hC_nn,
    fun i ↦ (hr_ub i).trans (mul_le_mul_of_nonneg_right hb (hx_nn i)),
    fun i ↦ ⟨(hnom i).1, (hnom i).2.trans (mul_le_mul_of_nonneg_right hb (hx_sub i))⟩,
    fun i j ↦ ⟨?_, (hbas i j).2.trans (mul_le_mul_of_nonneg_right hb (hx_sub i))⟩,
    hA_obj, hA_eq, hC_obj, hC_eq, hfix⟩
  linarith [(hbas i j).1, mul_le_mul_of_nonneg_right hb (hx_sub i)]
/-- **Decision-dependent MIQP soundness (for arbitrary `b : ℝ`)**: under
`(0 : Fin k → ℝ) ∈ intrinsicInterior ℝ (decisionDepUncertaintySet Θ ζ Ψ r)` and linear-hull
invariance, `IsDecisionDepMIQPFeasible` yields an AAR-LCP solution `(D, r)` fixing `h` rows. -/
theorem IsDecisionDepMIQPFeasible.isAARLCPSolution
    (hfeas : IsDecisionDepMIQPFeasible M q T Θ ζ Ψ v h b x D r A C)
    (h0r : (0 : Fin k → ℝ) ∈ intrinsicInterior ℝ (decisionDepUncertaintySet Θ ζ Ψ r))
    (hspan : Submodule.span ℝ (decisionDepUncertaintySet Θ ζ Ψ r) =
      Submodule.span ℝ (polyhedralUncertaintySet Θ ζ)) :
    IsAARLCPSolution M q T (decisionDepUncertaintySet Θ ζ Ψ r) D r ∧ HasFixedFirstRows h D := by
  have hspan' : Submodule.span ℝ (polyhedralUncertaintySet Θ (ζ + Ψ *ᵥ r)) =
      Submodule.span ℝ (polyhedralUncertaintySet Θ ζ) := by rwa [← decisionDepUncertaintySet_def]
  have hmilp := (isDecisionDepMIQPFeasible_iff_isAARLCPMILPFeasible hspan').mp hfeas
  rw [decisionDepUncertaintySet_def] at h0r ⊢
  exact ⟨hmilp.isAARLCPSolution h0r, hmilp.hasFixedFirstRows⟩
/-- **Decision-dependent MIQP equivalence above `aarLCPBigM`**. -/
theorem isAARLCPSolution_decisionDep_iff_miqp_of_le [Fintype ν]
    (h0r : (0 : Fin k → ℝ) ∈ intrinsicInterior ℝ (decisionDepUncertaintySet Θ ζ Ψ r))
    (hspan : Submodule.span ℝ (decisionDepUncertaintySet Θ ζ Ψ r) =
      Submodule.span ℝ (polyhedralUncertaintySet Θ ζ)) (hb : aarLCPBigM M q T v D r ≤ b) :
    (IsAARLCPSolution M q T (decisionDepUncertaintySet Θ ζ Ψ r) D r ∧ HasFixedFirstRows h D) ↔
      ∃ (x : Fin n → ℝ) (A C : Matrix (Fin g) (Fin n) ℝ),
        IsDecisionDepMIQPFeasible M q T Θ ζ Ψ v h b x D r A C := by
  have hspan' : Submodule.span ℝ (polyhedralUncertaintySet Θ (ζ + Ψ *ᵥ r)) =
      Submodule.span ℝ (polyhedralUncertaintySet Θ ζ) := by rwa [← decisionDepUncertaintySet_def]
  let v' := v.map (LinearEquiv.ofEq _ _ hspan'.symm)
  have hb' : aarLCPBigM M q T v' D r ≤ b := by
    simpa only [aarLCPBigM_def, v', Module.Basis.map_apply, LinearEquiv.coe_ofEq_apply] using hb
  have h0r' : (0 : Fin k → ℝ) ∈ intrinsicInterior ℝ (polyhedralUncertaintySet Θ (ζ + Ψ *ᵥ r)) := by
    rwa [← decisionDepUncertaintySet_def]
  simp only [isDecisionDepMIQPFeasible_iff_isAARLCPMILPFeasible hspan']
  rw [decisionDepUncertaintySet_def]
  exact isAARLCPSolution_and_hasFixedFirstRows_iff_milp_of_le h0r' hb'
/-- **Existential big-$M$ MIQP equivalence for decision-dependent uncertainty sets**. -/
theorem isAARLCPSolution_decisionDep_iff_exists_bigM_miqp
    (h0r : (0 : Fin k → ℝ) ∈ intrinsicInterior ℝ (decisionDepUncertaintySet Θ ζ Ψ r))
    (hspan : Submodule.span ℝ (decisionDepUncertaintySet Θ ζ Ψ r) =
      Submodule.span ℝ (polyhedralUncertaintySet Θ ζ)) :
    (IsAARLCPSolution M q T (decisionDepUncertaintySet Θ ζ Ψ r) D r ∧ HasFixedFirstRows h D) ↔
      ∃ (b : ℝ) (x : Fin n → ℝ) (A C : Matrix (Fin g) (Fin n) ℝ),
        IsDecisionDepMIQPFeasible M q T Θ ζ Ψ v h b x D r A C := by
  have _ : Finite ν := Module.Finite.finite_basis v
  let _ : Fintype ν := Fintype.ofFinite ν
  exact ⟨fun hsol ↦ ⟨aarLCPBigM M q T v D r,
      (isAARLCPSolution_decisionDep_iff_miqp_of_le h0r hspan le_rfl).mp hsol⟩,
    fun ⟨_, _, _, _, hfeas⟩ ↦ hfeas.isAARLCPSolution h0r hspan⟩
end DecisionDepMIQPAPI

/-! ### 2. Small-deviation linear-hull and relative-interior invariance -/

section SmallDeviationInvariance
variable {γ κ ι : Type*} [Finite γ] [Fintype κ] [Fintype ι]
  {Θ : Matrix γ κ ℝ} {ζ : γ → ℝ} {Ψ : Matrix γ ι ℝ} {r : ι → ℝ}

/-- **Small-deviation invariance of implicit equalities**: if `(0 : κ → ℝ)` lies in
`intrinsicInterior ℝ (polyhedralUncertaintySet Θ ζ)`, `(Ψ *ᵥ r) s = 0` on
`polyhedralImplicitEqSet Θ ζ`, and `(ζ + Ψ *ᵥ r) s < 0` outside `polyhedralImplicitEqSet Θ ζ`, then
`polyhedralImplicitEqSet Θ (ζ + Ψ *ᵥ r) = polyhedralImplicitEqSet Θ ζ`. -/
theorem polyhedralImplicitEqSet_decisionDep_eq
    (h0 : (0 : κ → ℝ) ∈ intrinsicInterior ℝ (polyhedralUncertaintySet Θ ζ))
    (hΨ_eq : ∀ s ∈ polyhedralImplicitEqSet Θ ζ, (Ψ *ᵥ r) s = 0)
    (hΨ_lt : ∀ s ∉ polyhedralImplicitEqSet Θ ζ, (ζ + Ψ *ᵥ r) s < 0) :
    polyhedralImplicitEqSet Θ (ζ + Ψ *ᵥ r) = polyhedralImplicitEqSet Θ ζ := by
  let _ : Fintype γ := Fintype.ofFinite γ
  let E : Set γ := polyhedralImplicitEqSet Θ ζ
  obtain ⟨hζ_eq, hζ_lt⟩ := zero_mem_intrinsicInterior_polyhedralUncertaintySet_iff.mp h0
  have h0U := zero_mem_of_zero_mem_intrinsicInterior h0
  have h0Ur : (0 : κ → ℝ) ∈ polyhedralUncertaintySet Θ (ζ + Ψ *ᵥ r) := by
    rw [zero_mem_polyhedralUncertaintySet_iff]; intro s
    by_cases hs : s ∈ E
    · simp only [Pi.add_apply, Pi.zero_apply, hζ_eq s hs, hΨ_eq s hs, add_zero, le_rfl]
    · exact (hΨ_lt s hs).le
  refine Set.Subset.antisymm (fun j hj ↦ ?_) (fun j hj ↦ ?_)
  · by_contra hjE
    exact (hΨ_lt j hjE).ne (zeta_eq_zero_of_mem_polyhedralImplicitEqSet h0Ur hj)
  · have hprimal : ∀ u ∈ polyhedralUncertaintySet Θ ζ, 0 ≤ (-Θ j) ⬝ᵥ u + 0 := fun u hu ↦ by
      have heq : (Θ *ᵥ u) j = 0 := by rw [mem_polyhedralImplicitEqSet_iff.mp hj u hu, hζ_eq j hj]
      rw [neg_dotProduct, add_zero]; change 0 ≤ -((Θ *ᵥ u) j); linarith
    obtain ⟨a, ha_nn, ha_eq, ha_obj⟩ :=
      (forall_mem_polyhedralUncertaintySet_dotProduct_add_nonneg_iff ⟨0, h0U⟩ (-Θ j) 0).mp hprimal
    have ha_compl : ∀ s ∉ E, a s = 0 := by
      have hterm_nn : ∀ s : γ, 0 ≤ -(ζ s * a s) := fun s ↦ by
        have hζ_le : ζ s ≤ 0 := by
          by_cases hs : s ∈ E <;> [exact (hζ_eq s hs).le; exact (hζ_lt s hs).le]
        exact neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg hζ_le (ha_nn s))
      have hsum_zero : ∑ s : γ, -(ζ s * a s) = 0 := by
        have hsum_le : ∑ s : γ, -(ζ s * a s) ≤ 0 := by
          rw [Finset.sum_neg_distrib]; change -(ζ ⬝ᵥ a) ≤ 0; linarith
        exact le_antisymm hsum_le (Finset.sum_nonneg fun s _ ↦ hterm_nn s)
      have hall_zero := (Finset.sum_eq_zero_iff_of_nonneg fun s _ ↦ hterm_nn s).mp hsum_zero
      exact fun s hs ↦ (_root_.mul_eq_zero.mp
        (neg_eq_zero.mp (hall_zero s (Finset.mem_univ s)))).resolve_left (hζ_lt s hs).ne
    have hpert_obj : 0 ≤ (ζ + Ψ *ᵥ r) ⬝ᵥ a + 0 := by
      have hdot0 : (ζ + Ψ *ᵥ r) ⬝ᵥ a = 0 := Finset.sum_eq_zero fun s _ ↦ by
        by_cases hs : s ∈ E
        · simp only [Pi.add_apply, hζ_eq s hs, hΨ_eq s hs, add_zero, zero_mul]
        · simp only [ha_compl s hs, mul_zero]
      rw [hdot0, add_zero]
    have hweak := forall_mem_polyhedralUncertaintySet_dotProduct_add_nonneg_of_exists
      (Θ := Θ) (ζ := ζ + Ψ *ᵥ r) ⟨a, ha_nn, ha_eq, hpert_obj⟩
    rw [mem_polyhedralImplicitEqSet_iff_forall_le]; intro u hu
    have hu_le := hweak u hu; rw [neg_dotProduct, add_zero] at hu_le
    change 0 ≤ -((Θ *ᵥ u) j) at hu_le
    have hζr0 : (ζ + Ψ *ᵥ r) j = 0 := by simp only [Pi.add_apply, hζ_eq j hj, hΨ_eq j hj, add_zero]
    linarith

/-- **Small-deviation invariance of `0 ∈ intrinsicInterior`**. -/
theorem zero_mem_intrinsicInterior_decisionDepUncertaintySet
    (h0 : (0 : κ → ℝ) ∈ intrinsicInterior ℝ (polyhedralUncertaintySet Θ ζ))
    (hΨ_eq : ∀ s ∈ polyhedralImplicitEqSet Θ ζ, (Ψ *ᵥ r) s = 0)
    (hΨ_lt : ∀ s ∉ polyhedralImplicitEqSet Θ ζ, (ζ + Ψ *ᵥ r) s < 0) :
    (0 : κ → ℝ) ∈ intrinsicInterior ℝ (decisionDepUncertaintySet Θ ζ Ψ r) := by
  obtain ⟨hζ_eq, -⟩ := zero_mem_intrinsicInterior_polyhedralUncertaintySet_iff.mp h0
  rw [decisionDepUncertaintySet_def, zero_mem_intrinsicInterior_polyhedralUncertaintySet_iff,
    polyhedralImplicitEqSet_decisionDep_eq h0 hΨ_eq hΨ_lt]
  exact ⟨fun s hs ↦ by simp only [Pi.add_apply, hζ_eq s hs, hΨ_eq s hs, add_zero], hΨ_lt⟩
/-- **Small-deviation linear-hull invariance**: the linear hull of
`decisionDepUncertaintySet Θ ζ Ψ r` equals `Submodule.span ℝ (polyhedralUncertaintySet Θ ζ)`. -/
theorem span_decisionDepUncertaintySet_eq
    (h0 : (0 : κ → ℝ) ∈ intrinsicInterior ℝ (polyhedralUncertaintySet Θ ζ))
    (hΨ_eq : ∀ s ∈ polyhedralImplicitEqSet Θ ζ, (Ψ *ᵥ r) s = 0)
    (hΨ_lt : ∀ s ∉ polyhedralImplicitEqSet Θ ζ, (ζ + Ψ *ᵥ r) s < 0) :
    Submodule.span ℝ (decisionDepUncertaintySet Θ ζ Ψ r) =
      Submodule.span ℝ (polyhedralUncertaintySet Θ ζ) := by
  have h0U := zero_mem_of_zero_mem_intrinsicInterior h0
  have h0Ur : (0 : κ → ℝ) ∈ polyhedralUncertaintySet Θ (ζ + Ψ *ᵥ r) := by
    rw [← decisionDepUncertaintySet_def]
    exact zero_mem_of_zero_mem_intrinsicInterior
      (zero_mem_intrinsicInterior_decisionDepUncertaintySet h0 hΨ_eq hΨ_lt)
  rw [decisionDepUncertaintySet_def, span_polyhedralUncertaintySet_eq_ker h0Ur,
    span_polyhedralUncertaintySet_eq_ker h0U,
    polyhedralImplicitEqSet_decisionDep_eq h0 hΨ_eq hΨ_lt]
/-- Direct combination of small-deviation invariance with the decision-dependent MIQP equivalence.
-/
theorem isAARLCPSolution_decisionDep_iff_exists_bigM_miqp_of_smallDeviation
    {n k g : ℕ} {ν : Type*} {M : Matrix (Fin n) (Fin n) ℝ} {q : Fin n → ℝ}
    {T : Matrix (Fin n) (Fin k) ℝ} {Θ : Matrix (Fin g) (Fin k) ℝ} {ζ : Fin g → ℝ}
    {Ψ : Matrix (Fin g) (Fin n) ℝ}
    {v : Module.Basis ν ℝ (Submodule.span ℝ (polyhedralUncertaintySet Θ ζ))} {h : ℕ}
    {D : Matrix (Fin n) (Fin k) ℝ} {r : Fin n → ℝ}
    (h0 : (0 : Fin k → ℝ) ∈ intrinsicInterior ℝ (polyhedralUncertaintySet Θ ζ))
    (hΨ_eq : ∀ s ∈ polyhedralImplicitEqSet Θ ζ, (Ψ *ᵥ r) s = 0)
    (hΨ_lt : ∀ s ∉ polyhedralImplicitEqSet Θ ζ, (ζ + Ψ *ᵥ r) s < 0) :
    (IsAARLCPSolution M q T (decisionDepUncertaintySet Θ ζ Ψ r) D r ∧ HasFixedFirstRows h D) ↔
      ∃ (b : ℝ) (x : Fin n → ℝ) (A C : Matrix (Fin g) (Fin n) ℝ),
        IsDecisionDepMIQPFeasible M q T Θ ζ Ψ v h b x D r A C :=
  isAARLCPSolution_decisionDep_iff_exists_bigM_miqp
    (zero_mem_intrinsicInterior_decisionDepUncertaintySet h0 hΨ_eq hΨ_lt)
    (span_decisionDepUncertaintySet_eq h0 hΨ_eq hΨ_lt)
end SmallDeviationInvariance

/-! ### 3. Deterministic and affinely adjustable robust mixed LCPs -/

section DeterministicMixedLCP
variable {ι μ : Type*} [Fintype ι] [Fintype μ]
/-- A pair `(z, y)` solves the deterministic **mixed linear complementarity problem** associated
with `(M, N, q, V, W, p)` if `V *ᵥ z + W *ᵥ y + p = 0` and `z` solves `LCP(M, q + N *ᵥ y)`. -/
@[expose] def IsMixedLCPSolution (M : Matrix ι ι ℝ) (N : Matrix ι μ ℝ) (q : ι → ℝ)
    (V : Matrix μ ι ℝ) (W : Matrix μ μ ℝ) (p : μ → ℝ) (z : ι → ℝ) (y : μ → ℝ) : Prop :=
  V *ᵥ z + W *ᵥ y + p = 0 ∧ IsLCPSolution M (q + N *ᵥ y) z
theorem isMixedLCPSolution_def (M : Matrix ι ι ℝ) (N : Matrix ι μ ℝ) (q : ι → ℝ)
    (V : Matrix μ ι ℝ) (W : Matrix μ μ ℝ) (p : μ → ℝ) (z : ι → ℝ) (y : μ → ℝ) :
    IsMixedLCPSolution M N q V W p z y ↔
      V *ᵥ z + W *ᵥ y + p = 0 ∧ IsLCPSolution M (q + N *ᵥ y) z := Iff.rfl
@[simp, grind =] theorem isMixedLCPSolution_iff {M : Matrix ι ι ℝ} {N : Matrix ι μ ℝ} {q : ι → ℝ}
    {V : Matrix μ ι ℝ} {W : Matrix μ μ ℝ} {p : μ → ℝ} {z : ι → ℝ} {y : μ → ℝ} :
    IsMixedLCPSolution M N q V W p z y ↔
      V *ᵥ z + W *ᵥ y + p = 0 ∧ IsLCPSolution M (q + N *ᵥ y) z := Iff.rfl
/-- Explicit four-condition characterization of `Papers.arxiv_2208_13445.IsMixedLCPSolution`:
`V *ᵥ z + W *ᵥ y + p = 0`, `z ≥ 0`, `M *ᵥ z + N *ᵥ y + q ≥ 0`, and
`z ⬝ᵥ (M *ᵥ z + N *ᵥ y + q) = 0`. -/
theorem isMixedLCPSolution_iff_explicit {M : Matrix ι ι ℝ} {N : Matrix ι μ ℝ} {q : ι → ℝ}
    {V : Matrix μ ι ℝ} {W : Matrix μ μ ℝ} {p : μ → ℝ} {z : ι → ℝ} {y : μ → ℝ} :
    IsMixedLCPSolution M N q V W p z y ↔
      V *ᵥ z + W *ᵥ y + p = 0 ∧ (∀ i, 0 ≤ z i) ∧ (∀ i, 0 ≤ (M *ᵥ z + N *ᵥ y + q) i) ∧
        z ⬝ᵥ (M *ᵥ z + N *ᵥ y + q) = 0 := by
  have hslack : M *ᵥ z + (q + N *ᵥ y) = M *ᵥ z + N *ᵥ y + q := by abel
  rw [isMixedLCPSolution_iff, isLCPSolution_iff_dotProduct_eq_zero, hslack]
/-- When `(N, V, W, p)` vanish, `IsMixedLCPSolution` reduces to `IsLCPSolution M q z`. -/
theorem isMixedLCPSolution_zero_coupling_iff {M : Matrix ι ι ℝ} {q z : ι → ℝ}
    {y : μ → ℝ} : IsMixedLCPSolution M (0 : Matrix ι μ ℝ) q 0 0 0 z y ↔ IsLCPSolution M q z := by
  simp [isMixedLCPSolution_iff]
end DeterministicMixedLCP

private lemma forall_mem_mulVec_add_eq_zero_iff_basis {μ κ ν : Type*} [Fintype κ] {U : Set (κ → ℝ)}
    (h0 : (0 : κ → ℝ) ∈ U) (v : Module.Basis ν ℝ (Submodule.span ℝ U))
    (A : Matrix μ κ ℝ) (c : μ → ℝ) :
    (∀ u ∈ U, A *ᵥ u + c = 0) ↔ c = 0 ∧ ∀ j : ν, A *ᵥ (v j : κ → ℝ) = 0 := by
  rw [span_basis_vanish_iff v A]
  refine ⟨fun hall ↦ ?_, fun ⟨hc, hspan⟩ u hu ↦ by
    rw [hc, add_zero]; exact hspan u (Submodule.subset_span hu)⟩
  have hc : c = 0 := by simpa using hall 0 h0
  refine ⟨hc, fun u hu ↦ ?_⟩
  have hle : Submodule.span ℝ U ≤ LinearMap.ker A.mulVecLin := Submodule.span_le.mpr fun w hw ↦ by
    rw [SetLike.mem_coe, LinearMap.mem_ker, mulVecLin_apply]
    have hw0 := hall w hw; rwa [hc, add_zero] at hw0
  exact LinearMap.mem_ker.mp (hle hu)

section UncertainMixedLCP
variable {ι μ κ : Type*} [Fintype ι] [Fintype μ] [Fintype κ]
/-- A tuple `(D, r, E, s)` defines an **affinely adjustable robust mixed LCP solution** if
`(D *ᵥ u + r, E *ᵥ u + s)` solves the perturbed mixed LCP for every `u ∈ U`. -/
@[expose] def IsAARMixedLCPSolution (M : Matrix ι ι ℝ) (N : Matrix ι μ ℝ) (q : ι → ℝ)
    (V : Matrix μ ι ℝ) (W : Matrix μ μ ℝ) (p : μ → ℝ) (T : Matrix ι κ ℝ) (P : Matrix μ κ ℝ)
    (U : Set (κ → ℝ)) (D : Matrix ι κ ℝ) (r : ι → ℝ) (E : Matrix μ κ ℝ) (s : μ → ℝ) : Prop :=
  ∀ u ∈ U, IsMixedLCPSolution M N (q + T *ᵥ u) V W (p + P *ᵥ u) (D *ᵥ u + r) (E *ᵥ u + s)
theorem isAARMixedLCPSolution_def (M : Matrix ι ι ℝ) (N : Matrix ι μ ℝ) (q : ι → ℝ)
    (V : Matrix μ ι ℝ) (W : Matrix μ μ ℝ) (p : μ → ℝ) (T : Matrix ι κ ℝ) (P : Matrix μ κ ℝ)
    (U : Set (κ → ℝ)) (D : Matrix ι κ ℝ) (r : ι → ℝ) (E : Matrix μ κ ℝ) (s : μ → ℝ) :
    IsAARMixedLCPSolution M N q V W p T P U D r E s ↔
      ∀ u ∈ U, IsMixedLCPSolution M N (q + T *ᵥ u) V W (p + P *ᵥ u) (D *ᵥ u + r) (E *ᵥ u + s) :=
  Iff.rfl
@[simp, grind =] theorem isAARMixedLCPSolution_iff {M : Matrix ι ι ℝ} {N : Matrix ι μ ℝ} {q : ι → ℝ}
    {V : Matrix μ ι ℝ} {W : Matrix μ μ ℝ} {p : μ → ℝ} {T : Matrix ι κ ℝ} {P : Matrix μ κ ℝ}
    {U : Set (κ → ℝ)} {D : Matrix ι κ ℝ} {r : ι → ℝ} {E : Matrix μ κ ℝ} {s : μ → ℝ} :
    IsAARMixedLCPSolution M N q V W p T P U D r E s ↔
      ∀ u ∈ U, IsMixedLCPSolution M N (q + T *ᵥ u) V W (p + P *ᵥ u) (D *ᵥ u + r) (E *ᵥ u + s) :=
  Iff.rfl
/-- Decomposition of `IsAARMixedLCPSolution` into robust equality satisfaction and
`IsAARLCPSolution M (q + N *ᵥ s) (T + N * E) U D r`. -/
theorem isAARMixedLCPSolution_iff_eq_and_aarLCP {M : Matrix ι ι ℝ} {N : Matrix ι μ ℝ} {q : ι → ℝ}
    {V : Matrix μ ι ℝ} {W : Matrix μ μ ℝ} {p : μ → ℝ} {T : Matrix ι κ ℝ} {P : Matrix μ κ ℝ}
    {U : Set (κ → ℝ)} {D : Matrix ι κ ℝ} {r : ι → ℝ} {E : Matrix μ κ ℝ} {s : μ → ℝ} :
    IsAARMixedLCPSolution M N q V W p T P U D r E s ↔
      (∀ u ∈ U, V *ᵥ (D *ᵥ u + r) + W *ᵥ (E *ᵥ u + s) + (p + P *ᵥ u) = 0) ∧
        IsAARLCPSolution M (q + N *ᵥ s) (T + N * E) U D r := by
  rw [isAARMixedLCPSolution_iff, isAARLCPSolution_iff]
  have hshift : ∀ u : κ → ℝ,
      q + T *ᵥ u + N *ᵥ (E *ᵥ u + s) = q + N *ᵥ s + (T + N * E) *ᵥ u := fun u ↦ by
    rw [mulVec_add, mulVec_mulVec, add_mulVec]; abel
  refine ⟨fun hall ↦ ⟨fun u hu ↦ (isMixedLCPSolution_iff.mp (hall u hu)).1, fun u hu ↦ ?_⟩,
    fun ⟨heq, hlcp⟩ u hu ↦ isMixedLCPSolution_iff.mpr ⟨heq u hu, ?_⟩⟩
  · rw [← hshift u]; exact (isMixedLCPSolution_iff.mp (hall u hu)).2
  · rw [hshift u]; exact hlcp u hu
/-- Whenever `(0 : κ → ℝ) ∈ U`, the nominal pair `(r, s)` solves the deterministic mixed LCP. -/
theorem IsAARMixedLCPSolution.nominal_isMixedLCPSolution {M : Matrix ι ι ℝ} {N : Matrix ι μ ℝ}
    {q : ι → ℝ} {V : Matrix μ ι ℝ} {W : Matrix μ μ ℝ} {p : μ → ℝ} {T : Matrix ι κ ℝ}
    {P : Matrix μ κ ℝ} {U : Set (κ → ℝ)} {D : Matrix ι κ ℝ} {r : ι → ℝ}
    {E : Matrix μ κ ℝ} {s : μ → ℝ}
    (hsol : IsAARMixedLCPSolution M N q V W p T P U D r E s) (h0 : (0 : κ → ℝ) ∈ U) :
    IsMixedLCPSolution M N q V W p r s := by simpa using hsol 0 h0
/-- A tuple `(D, r, y)` defines a **non-adjustable-`y` AAR mixed LCP solution** if `(D *ᵥ u + r, y)`
solves the perturbed mixed LCP for every `u ∈ U`. -/
@[expose] def IsStaticYAARMixedLCPSolution (M : Matrix ι ι ℝ) (N : Matrix ι μ ℝ) (q : ι → ℝ)
    (V : Matrix μ ι ℝ) (W : Matrix μ μ ℝ) (p : μ → ℝ) (T : Matrix ι κ ℝ) (P : Matrix μ κ ℝ)
    (U : Set (κ → ℝ)) (D : Matrix ι κ ℝ) (r : ι → ℝ) (y : μ → ℝ) : Prop :=
  ∀ u ∈ U, IsMixedLCPSolution M N (q + T *ᵥ u) V W (p + P *ᵥ u) (D *ᵥ u + r) y
theorem isStaticYAARMixedLCPSolution_def (M : Matrix ι ι ℝ) (N : Matrix ι μ ℝ) (q : ι → ℝ)
    (V : Matrix μ ι ℝ) (W : Matrix μ μ ℝ) (p : μ → ℝ) (T : Matrix ι κ ℝ) (P : Matrix μ κ ℝ)
    (U : Set (κ → ℝ)) (D : Matrix ι κ ℝ) (r : ι → ℝ) (y : μ → ℝ) :
    IsStaticYAARMixedLCPSolution M N q V W p T P U D r y ↔
      ∀ u ∈ U, IsMixedLCPSolution M N (q + T *ᵥ u) V W (p + P *ᵥ u) (D *ᵥ u + r) y := Iff.rfl
@[simp, grind =] theorem isStaticYAARMixedLCPSolution_iff {M : Matrix ι ι ℝ} {N : Matrix ι μ ℝ}
    {q : ι → ℝ} {V : Matrix μ ι ℝ} {W : Matrix μ μ ℝ} {p : μ → ℝ} {T : Matrix ι κ ℝ}
    {P : Matrix μ κ ℝ} {U : Set (κ → ℝ)} {D : Matrix ι κ ℝ} {r : ι → ℝ} {y : μ → ℝ} :
    IsStaticYAARMixedLCPSolution M N q V W p T P U D r y ↔
      ∀ u ∈ U, IsMixedLCPSolution M N (q + T *ᵥ u) V W (p + P *ᵥ u) (D *ᵥ u + r) y := Iff.rfl
/-- Non-adjustable-`y` solutions coincide with adjustable solutions having `E = 0`. -/
theorem isStaticYAARMixedLCPSolution_iff_adjustable_zero {M : Matrix ι ι ℝ} {N : Matrix ι μ ℝ}
    {q : ι → ℝ} {V : Matrix μ ι ℝ} {W : Matrix μ μ ℝ} {p : μ → ℝ} {T : Matrix ι κ ℝ}
    {P : Matrix μ κ ℝ} {U : Set (κ → ℝ)} {D : Matrix ι κ ℝ} {r : ι → ℝ} {y : μ → ℝ} :
    IsStaticYAARMixedLCPSolution M N q V W p T P U D r y ↔
      IsAARMixedLCPSolution M N q V W p T P U D r 0 y := by
  simp [isStaticYAARMixedLCPSolution_iff, isAARMixedLCPSolution_iff]
/-- Decomposition of `IsStaticYAARMixedLCPSolution` into robust equality satisfaction and
`IsAARLCPSolution M (q + N *ᵥ y) T U D r`. -/
theorem isStaticYAARMixedLCPSolution_iff_eq_and_aarLCP {M : Matrix ι ι ℝ} {N : Matrix ι μ ℝ}
    {q : ι → ℝ} {V : Matrix μ ι ℝ} {W : Matrix μ μ ℝ} {p : μ → ℝ} {T : Matrix ι κ ℝ}
    {P : Matrix μ κ ℝ} {U : Set (κ → ℝ)} {D : Matrix ι κ ℝ} {r : ι → ℝ} {y : μ → ℝ} :
    IsStaticYAARMixedLCPSolution M N q V W p T P U D r y ↔
      (∀ u ∈ U, V *ᵥ (D *ᵥ u + r) + W *ᵥ y + (p + P *ᵥ u) = 0) ∧
        IsAARLCPSolution M (q + N *ᵥ y) T U D r := by
  rw [isStaticYAARMixedLCPSolution_iff_adjustable_zero, isAARMixedLCPSolution_iff_eq_and_aarLCP]
  simp only [zero_mulVec, zero_add, Matrix.mul_zero, add_zero]

/-! ### 4. Equality-block linear-hull basis and active-support characterizations -/

/-- **Equality-block linear-hull basis equivalence (adjustable `y`)**. -/
theorem mixed_equality_adjustable_iff_basis {ν : Type*} {U : Set (κ → ℝ)}
    (h0 : (0 : κ → ℝ) ∈ U) (v : Module.Basis ν ℝ (Submodule.span ℝ U))
    {V : Matrix μ ι ℝ} {W : Matrix μ μ ℝ} {p : μ → ℝ} {P : Matrix μ κ ℝ}
    {D : Matrix ι κ ℝ} {r : ι → ℝ} {E : Matrix μ κ ℝ} {s : μ → ℝ} :
    (∀ u ∈ U, V *ᵥ (D *ᵥ u + r) + W *ᵥ (E *ᵥ u + s) + (p + P *ᵥ u) = 0) ↔
      V *ᵥ r + W *ᵥ s + p = 0 ∧ ∀ j : ν, (V * D + W * E + P) *ᵥ (v j : κ → ℝ) = 0 := by
  have haff : ∀ u : κ → ℝ, V *ᵥ (D *ᵥ u + r) + W *ᵥ (E *ᵥ u + s) + (p + P *ᵥ u) =
      (V * D + W * E + P) *ᵥ u + (V *ᵥ r + W *ᵥ s + p) := fun u ↦ by
    rw [mulVec_add, mulVec_add, mulVec_mulVec, mulVec_mulVec, add_mulVec, add_mulVec]; abel
  simp only [haff]
  exact forall_mem_mulVec_add_eq_zero_iff_basis h0 v (V * D + W * E + P) (V *ᵥ r + W *ᵥ s + p)
/-- **Equality-block linear-hull basis equivalence (non-adjustable `y`)**. -/
theorem mixed_equality_staticY_iff_basis {ν : Type*} {U : Set (κ → ℝ)}
    (h0 : (0 : κ → ℝ) ∈ U) (v : Module.Basis ν ℝ (Submodule.span ℝ U))
    {V : Matrix μ ι ℝ} {W : Matrix μ μ ℝ} {p : μ → ℝ} {P : Matrix μ κ ℝ}
    {D : Matrix ι κ ℝ} {r : ι → ℝ} {y : μ → ℝ} :
    (∀ u ∈ U, V *ᵥ (D *ᵥ u + r) + W *ᵥ y + (p + P *ᵥ u) = 0) ↔
      V *ᵥ r + W *ᵥ y + p = 0 ∧ ∀ j : ν, (V * D + P) *ᵥ (v j : κ → ℝ) = 0 := by
  simpa only [zero_mulVec, zero_add, Matrix.mul_zero, add_zero] using
    mixed_equality_adjustable_iff_basis h0 v (V := V) (W := W) (p := p) (P := P) (D := D) (r := r)
      (E := 0) (s := y)
/-- **Equality-block linear-hull basis equivalence (non-adjustable `y` and certain `p`)**. -/
theorem mixed_equality_staticY_certainP_iff_basis {ν : Type*} {U : Set (κ → ℝ)}
    (h0 : (0 : κ → ℝ) ∈ U) (v : Module.Basis ν ℝ (Submodule.span ℝ U))
    {V : Matrix μ ι ℝ} {W : Matrix μ μ ℝ} {p : μ → ℝ}
    {D : Matrix ι κ ℝ} {r : ι → ℝ} {y : μ → ℝ} :
    (∀ u ∈ U, V *ᵥ (D *ᵥ u + r) + W *ᵥ y + p = 0) ↔
      V *ᵥ r + W *ᵥ y + p = 0 ∧ ∀ j : ν, (V * D) *ᵥ (v j : κ → ℝ) = 0 := by
  simpa only [zero_mulVec, add_zero] using
    mixed_equality_staticY_iff_basis h0 v (V := V) (W := W) (p := p) (P := 0) (D := D) (r := r)
      (y := y)
/-- **Active-support and linear-hull basis characterization for adjustable AAR mixed LCPs**. -/
theorem isAARMixedLCPSolution_iff_active_and_basis {ν : Type*} {M : Matrix ι ι ℝ}
    {N : Matrix ι μ ℝ} {q : ι → ℝ} {V : Matrix μ ι ℝ} {W : Matrix μ μ ℝ} {p : μ → ℝ}
    {T : Matrix ι κ ℝ} {P : Matrix μ κ ℝ} {U : Set (κ → ℝ)} {D : Matrix ι κ ℝ} {r : ι → ℝ}
    {E : Matrix μ κ ℝ} {s : μ → ℝ}
    (h0 : (0 : κ → ℝ) ∈ intrinsicInterior ℝ U) (v : Module.Basis ν ℝ (Submodule.span ℝ U))
    (hz : ∀ u ∈ U, 0 ≤ D *ᵥ u + r)
    (hslack : ∀ u ∈ U, 0 ≤ M *ᵥ (D *ᵥ u + r) + N *ᵥ (E *ᵥ u + s) + (q + T *ᵥ u)) :
    IsAARMixedLCPSolution M N q V W p T P U D r E s ↔
      V *ᵥ r + W *ᵥ s + p = 0 ∧ (∀ j : ν, (V * D + W * E + P) *ᵥ (v j : κ → ℝ) = 0) ∧
        rowSubmatrix M (posSupport r) *ᵥ r + subvec (q + N *ᵥ s) (posSupport r) = 0 ∧
        ∀ j : ν, (rowSubmatrix M (posSupport r) * D + rowSubmatrix (T + N * E) (posSupport r)) *ᵥ
          (v j : κ → ℝ) = 0 := by
  have hslack' : ∀ u ∈ U, 0 ≤ M *ᵥ (D *ᵥ u + r) + ((q + N *ᵥ s) + (T + N * E) *ᵥ u) := fun u hu ↦ by
    have hrew : M *ᵥ (D *ᵥ u + r) + ((q + N *ᵥ s) + (T + N * E) *ᵥ u) =
        M *ᵥ (D *ᵥ u + r) + N *ᵥ (E *ᵥ u + s) + (q + T *ᵥ u) := by
      rw [mulVec_add N, mulVec_mulVec, add_mulVec]; abel
    rw [hrew]; exact hslack u hu
  rw [isAARMixedLCPSolution_iff_eq_and_aarLCP,
    mixed_equality_adjustable_iff_basis (zero_mem_of_zero_mem_intrinsicInterior h0) v,
    isAARLCPSolution_iff_active_nominal_and_basis h0 v hz hslack', and_assoc]
/-- **Active-support and linear-hull basis characterization for non-adjustable-`y` AAR mixed LCPs**.
-/
theorem isStaticYAARMixedLCPSolution_iff_active_and_basis {ν : Type*} {M : Matrix ι ι ℝ}
    {N : Matrix ι μ ℝ} {q : ι → ℝ} {V : Matrix μ ι ℝ} {W : Matrix μ μ ℝ} {p : μ → ℝ}
    {T : Matrix ι κ ℝ} {P : Matrix μ κ ℝ} {U : Set (κ → ℝ)} {D : Matrix ι κ ℝ} {r : ι → ℝ}
    {y : μ → ℝ}
    (h0 : (0 : κ → ℝ) ∈ intrinsicInterior ℝ U) (v : Module.Basis ν ℝ (Submodule.span ℝ U))
    (hz : ∀ u ∈ U, 0 ≤ D *ᵥ u + r)
    (hslack : ∀ u ∈ U, 0 ≤ M *ᵥ (D *ᵥ u + r) + N *ᵥ y + (q + T *ᵥ u)) :
    IsStaticYAARMixedLCPSolution M N q V W p T P U D r y ↔
      V *ᵥ r + W *ᵥ y + p = 0 ∧ (∀ j : ν, (V * D + P) *ᵥ (v j : κ → ℝ) = 0) ∧
        rowSubmatrix M (posSupport r) *ᵥ r + subvec (q + N *ᵥ y) (posSupport r) = 0 ∧
        ∀ j : ν, (rowSubmatrix M (posSupport r) * D + rowSubmatrix T (posSupport r)) *ᵥ
          (v j : κ → ℝ) = 0 := by
  have hslack0 : ∀ u ∈ U,
      0 ≤ M *ᵥ (D *ᵥ u + r) + N *ᵥ ((0 : Matrix μ κ ℝ) *ᵥ u + y) + (q + T *ᵥ u) := by
    simpa only [zero_mulVec, zero_add] using hslack
  rw [isStaticYAARMixedLCPSolution_iff_adjustable_zero,
    isAARMixedLCPSolution_iff_active_and_basis h0 v hz hslack0]
  simp only [Matrix.mul_zero, add_zero]
end UncertainMixedLCP

/-! ### 5. Adapted MILP formulations and equivalences for mixed LCPs -/

section MixedLCPMILPPredicates
variable {n m k g : ℕ} {ν : Type*} (M : Matrix (Fin n) (Fin n) ℝ) (N : Matrix (Fin n) (Fin m) ℝ)
  (q : Fin n → ℝ) (V : Matrix (Fin m) (Fin n) ℝ) (W : Matrix (Fin m) (Fin m) ℝ) (p : Fin m → ℝ)
  (T : Matrix (Fin n) (Fin k) ℝ) (P : Matrix (Fin m) (Fin k) ℝ) (Θ : Matrix (Fin g) (Fin k) ℝ)
  (ζ : Fin g → ℝ) (v : Module.Basis ν ℝ (Submodule.span ℝ (polyhedralUncertaintySet Θ ζ))) (h : ℕ)
/-- Adapted MILP feasibility predicate for mixed LCPs with non-adjustable `y : Fin m → ℝ`. -/
def IsStaticYMixedLCPMILPFeasible (b : ℝ) (x : Fin n → ℝ) (D : Matrix (Fin n) (Fin k) ℝ)
    (r : Fin n → ℝ) (y : Fin m → ℝ) (A C : Matrix (Fin g) (Fin n) ℝ) : Prop :=
  IsBinaryVec x ∧ (∀ i, 0 ≤ r i) ∧ (∀ s' i, 0 ≤ A s' i) ∧ (∀ s' i, 0 ≤ C s' i) ∧
    (∀ i, r i ≤ b * x i) ∧
    (∀ i, 0 ≤ (M *ᵥ r + N *ᵥ y + q) i ∧ (M *ᵥ r + N *ᵥ y + q) i ≤ b * (1 - x i)) ∧
    (∀ i j, -b * (1 - x i) ≤ ((M * D + T) *ᵥ (v j : Fin k → ℝ)) i ∧
      ((M * D + T) *ᵥ (v j : Fin k → ℝ)) i ≤ b * (1 - x i)) ∧
    (∀ i, 0 ≤ ζ ⬝ᵥ (fun s' ↦ A s' i) + r i) ∧ (∀ i, Θᵀ *ᵥ (fun s' ↦ A s' i) = D i) ∧
    (∀ i, 0 ≤ ζ ⬝ᵥ (fun s' ↦ C s' i) + (M *ᵥ r + N *ᵥ y + q) i) ∧
    (∀ i, Θᵀ *ᵥ (fun s' ↦ C s' i) = (M * D + T) i) ∧ HasFixedFirstRows h D ∧
    V *ᵥ r + W *ᵥ y + p = 0 ∧ ∀ j, (V * D + P) *ᵥ (v j : Fin k → ℝ) = 0
theorem isStaticYMixedLCPMILPFeasible_def (b : ℝ) (x : Fin n → ℝ) (D : Matrix (Fin n) (Fin k) ℝ)
    (r : Fin n → ℝ) (y : Fin m → ℝ) (A C : Matrix (Fin g) (Fin n) ℝ) :
    IsStaticYMixedLCPMILPFeasible M N q V W p T P Θ ζ v h b x D r y A C ↔
      IsBinaryVec x ∧ (∀ i, 0 ≤ r i) ∧ (∀ s' i, 0 ≤ A s' i) ∧ (∀ s' i, 0 ≤ C s' i) ∧
        (∀ i, r i ≤ b * x i) ∧
        (∀ i, 0 ≤ (M *ᵥ r + N *ᵥ y + q) i ∧ (M *ᵥ r + N *ᵥ y + q) i ≤ b * (1 - x i)) ∧
        (∀ i j, -b * (1 - x i) ≤ ((M * D + T) *ᵥ (v j : Fin k → ℝ)) i ∧
          ((M * D + T) *ᵥ (v j : Fin k → ℝ)) i ≤ b * (1 - x i)) ∧
        (∀ i, 0 ≤ ζ ⬝ᵥ (fun s' ↦ A s' i) + r i) ∧ (∀ i, Θᵀ *ᵥ (fun s' ↦ A s' i) = D i) ∧
        (∀ i, 0 ≤ ζ ⬝ᵥ (fun s' ↦ C s' i) + (M *ᵥ r + N *ᵥ y + q) i) ∧
        (∀ i, Θᵀ *ᵥ (fun s' ↦ C s' i) = (M * D + T) i) ∧ HasFixedFirstRows h D ∧
        V *ᵥ r + W *ᵥ y + p = 0 ∧ ∀ j, (V * D + P) *ᵥ (v j : Fin k → ℝ) = 0 := Iff.rfl
/-- Adapted MILP feasibility predicate for mixed LCPs with adjustable `y(u) = E *ᵥ u + s`. -/
def IsAARMixedLCPMILPFeasible (b : ℝ) (x : Fin n → ℝ) (D : Matrix (Fin n) (Fin k) ℝ)
    (r : Fin n → ℝ) (E : Matrix (Fin m) (Fin k) ℝ) (s : Fin m → ℝ)
    (A C : Matrix (Fin g) (Fin n) ℝ) : Prop :=
  IsBinaryVec x ∧ (∀ i, 0 ≤ r i) ∧ (∀ s' i, 0 ≤ A s' i) ∧ (∀ s' i, 0 ≤ C s' i) ∧
    (∀ i, r i ≤ b * x i) ∧
    (∀ i, 0 ≤ (M *ᵥ r + N *ᵥ s + q) i ∧ (M *ᵥ r + N *ᵥ s + q) i ≤ b * (1 - x i)) ∧
    (∀ i j, -b * (1 - x i) ≤ ((M * D + N * E + T) *ᵥ (v j : Fin k → ℝ)) i ∧
      ((M * D + N * E + T) *ᵥ (v j : Fin k → ℝ)) i ≤ b * (1 - x i)) ∧
    (∀ i, 0 ≤ ζ ⬝ᵥ (fun s' ↦ A s' i) + r i) ∧ (∀ i, Θᵀ *ᵥ (fun s' ↦ A s' i) = D i) ∧
    (∀ i, 0 ≤ ζ ⬝ᵥ (fun s' ↦ C s' i) + (M *ᵥ r + N *ᵥ s + q) i) ∧
    (∀ i, Θᵀ *ᵥ (fun s' ↦ C s' i) = (M * D + N * E + T) i) ∧ HasFixedFirstRows h D ∧
    V *ᵥ r + W *ᵥ s + p = 0 ∧ ∀ j, (V * D + W * E + P) *ᵥ (v j : Fin k → ℝ) = 0
theorem isAARMixedLCPMILPFeasible_def (b : ℝ) (x : Fin n → ℝ) (D : Matrix (Fin n) (Fin k) ℝ)
    (r : Fin n → ℝ) (E : Matrix (Fin m) (Fin k) ℝ) (s : Fin m → ℝ)
    (A C : Matrix (Fin g) (Fin n) ℝ) :
    IsAARMixedLCPMILPFeasible M N q V W p T P Θ ζ v h b x D r E s A C ↔
      IsBinaryVec x ∧ (∀ i, 0 ≤ r i) ∧ (∀ s' i, 0 ≤ A s' i) ∧ (∀ s' i, 0 ≤ C s' i) ∧
        (∀ i, r i ≤ b * x i) ∧
        (∀ i, 0 ≤ (M *ᵥ r + N *ᵥ s + q) i ∧ (M *ᵥ r + N *ᵥ s + q) i ≤ b * (1 - x i)) ∧
        (∀ i j, -b * (1 - x i) ≤ ((M * D + N * E + T) *ᵥ (v j : Fin k → ℝ)) i ∧
          ((M * D + N * E + T) *ᵥ (v j : Fin k → ℝ)) i ≤ b * (1 - x i)) ∧
        (∀ i, 0 ≤ ζ ⬝ᵥ (fun s' ↦ A s' i) + r i) ∧ (∀ i, Θᵀ *ᵥ (fun s' ↦ A s' i) = D i) ∧
        (∀ i, 0 ≤ ζ ⬝ᵥ (fun s' ↦ C s' i) + (M *ᵥ r + N *ᵥ s + q) i) ∧
        (∀ i, Θᵀ *ᵥ (fun s' ↦ C s' i) = (M * D + N * E + T) i) ∧ HasFixedFirstRows h D ∧
        V *ᵥ r + W *ᵥ s + p = 0 ∧ ∀ j, (V * D + W * E + P) *ᵥ (v j : Fin k → ℝ) = 0 := Iff.rfl
end MixedLCPMILPPredicates

section MixedLCPMILPAPI
variable {n m k g : ℕ} {ν : Type*} {M : Matrix (Fin n) (Fin n) ℝ} {N : Matrix (Fin n) (Fin m) ℝ}
  {q : Fin n → ℝ} {V : Matrix (Fin m) (Fin n) ℝ} {W : Matrix (Fin m) (Fin m) ℝ} {p : Fin m → ℝ}
  {T : Matrix (Fin n) (Fin k) ℝ} {P : Matrix (Fin m) (Fin k) ℝ} {Θ : Matrix (Fin g) (Fin k) ℝ}
  {ζ : Fin g → ℝ} {v : Module.Basis ν ℝ (Submodule.span ℝ (polyhedralUncertaintySet Θ ζ))} {h : ℕ}
  {b : ℝ} {x : Fin n → ℝ} {D : Matrix (Fin n) (Fin k) ℝ} {r : Fin n → ℝ}
  {E : Matrix (Fin m) (Fin k) ℝ} {s y : Fin m → ℝ} {A C : Matrix (Fin g) (Fin n) ℝ}
@[simp, grind =] theorem isStaticYMixedLCPMILPFeasible_iff :
    IsStaticYMixedLCPMILPFeasible M N q V W p T P Θ ζ v h b x D r y A C ↔
      IsBinaryVec x ∧ (∀ i, 0 ≤ r i) ∧ (∀ s' i, 0 ≤ A s' i) ∧ (∀ s' i, 0 ≤ C s' i) ∧
        (∀ i, r i ≤ b * x i) ∧
        (∀ i, 0 ≤ (M *ᵥ r + N *ᵥ y + q) i ∧ (M *ᵥ r + N *ᵥ y + q) i ≤ b * (1 - x i)) ∧
        (∀ i j, -b * (1 - x i) ≤ ((M * D + T) *ᵥ (v j : Fin k → ℝ)) i ∧
          ((M * D + T) *ᵥ (v j : Fin k → ℝ)) i ≤ b * (1 - x i)) ∧
        (∀ i, 0 ≤ ζ ⬝ᵥ (fun s' ↦ A s' i) + r i) ∧ (∀ i, Θᵀ *ᵥ (fun s' ↦ A s' i) = D i) ∧
        (∀ i, 0 ≤ ζ ⬝ᵥ (fun s' ↦ C s' i) + (M *ᵥ r + N *ᵥ y + q) i) ∧
        (∀ i, Θᵀ *ᵥ (fun s' ↦ C s' i) = (M * D + T) i) ∧ HasFixedFirstRows h D ∧
        V *ᵥ r + W *ᵥ y + p = 0 ∧ ∀ j, (V * D + P) *ᵥ (v j : Fin k → ℝ) = 0 := Iff.rfl
@[simp, grind =] theorem isAARMixedLCPMILPFeasible_iff :
    IsAARMixedLCPMILPFeasible M N q V W p T P Θ ζ v h b x D r E s A C ↔
      IsBinaryVec x ∧ (∀ i, 0 ≤ r i) ∧ (∀ s' i, 0 ≤ A s' i) ∧ (∀ s' i, 0 ≤ C s' i) ∧
        (∀ i, r i ≤ b * x i) ∧
        (∀ i, 0 ≤ (M *ᵥ r + N *ᵥ s + q) i ∧ (M *ᵥ r + N *ᵥ s + q) i ≤ b * (1 - x i)) ∧
        (∀ i j, -b * (1 - x i) ≤ ((M * D + N * E + T) *ᵥ (v j : Fin k → ℝ)) i ∧
          ((M * D + N * E + T) *ᵥ (v j : Fin k → ℝ)) i ≤ b * (1 - x i)) ∧
        (∀ i, 0 ≤ ζ ⬝ᵥ (fun s' ↦ A s' i) + r i) ∧ (∀ i, Θᵀ *ᵥ (fun s' ↦ A s' i) = D i) ∧
        (∀ i, 0 ≤ ζ ⬝ᵥ (fun s' ↦ C s' i) + (M *ᵥ r + N *ᵥ s + q) i) ∧
        (∀ i, Θᵀ *ᵥ (fun s' ↦ C s' i) = (M * D + N * E + T) i) ∧ HasFixedFirstRows h D ∧
        V *ᵥ r + W *ᵥ s + p = 0 ∧ ∀ j, (V * D + W * E + P) *ᵥ (v j : Fin k → ℝ) = 0 := Iff.rfl
/-- `IsAARMixedLCPMILPFeasible` decomposes into `IsAARLCPMILPFeasible` for
`(M, q + N *ᵥ s, T + N * E)` together with the equality-block nominal and basis constraints. -/
theorem isAARMixedLCPMILPFeasible_iff_aarLCPMILP :
    IsAARMixedLCPMILPFeasible M N q V W p T P Θ ζ v h b x D r E s A C ↔
      IsAARLCPMILPFeasible M (q + N *ᵥ s) (T + N * E) Θ ζ v h b x D r A C ∧
        V *ᵥ r + W *ᵥ s + p = 0 ∧ ∀ j, (V * D + W * E + P) *ᵥ (v j : Fin k → ℝ) = 0 := by
  have hvec : M *ᵥ r + N *ᵥ s + q = M *ᵥ r + (q + N *ᵥ s) := by abel
  have hmat : M * D + N * E + T = M * D + (T + N * E) := by abel
  rw [isAARMixedLCPMILPFeasible_iff, isAARLCPMILPFeasible_iff, hvec, hmat]; tauto
/-- `IsStaticYMixedLCPMILPFeasible` coincides with `IsAARMixedLCPMILPFeasible` at `E = 0`. -/
theorem isStaticYMixedLCPMILPFeasible_iff_adjustable_zero :
    IsStaticYMixedLCPMILPFeasible M N q V W p T P Θ ζ v h b x D r y A C ↔
      IsAARMixedLCPMILPFeasible M N q V W p T P Θ ζ v h b x D r 0 y A C := by
  rw [isStaticYMixedLCPMILPFeasible_iff, isAARMixedLCPMILPFeasible_iff]
  simp only [Matrix.mul_zero, add_zero]
/-- `IsStaticYMixedLCPMILPFeasible` decomposes into `IsAARLCPMILPFeasible` for `(M, q + N *ᵥ y, T)`
together with `V *ᵥ r + W *ᵥ y + p = 0` and `∀ j, (V * D + P) *ᵥ v j = 0`. -/
theorem isStaticYMixedLCPMILPFeasible_iff_aarLCPMILP :
    IsStaticYMixedLCPMILPFeasible M N q V W p T P Θ ζ v h b x D r y A C ↔
      IsAARLCPMILPFeasible M (q + N *ᵥ y) T Θ ζ v h b x D r A C ∧
        V *ᵥ r + W *ᵥ y + p = 0 ∧ ∀ j, (V * D + P) *ᵥ (v j : Fin k → ℝ) = 0 := by
  rw [isStaticYMixedLCPMILPFeasible_iff_adjustable_zero, isAARMixedLCPMILPFeasible_iff_aarLCPMILP]
  simp only [Matrix.mul_zero, add_zero]
/-- Increasing `b₁ ≤ b₂` preserves `IsAARMixedLCPMILPFeasible`. -/
theorem IsAARMixedLCPMILPFeasible.mono_bigM {b₁ b₂ : ℝ}
    (hfeas : IsAARMixedLCPMILPFeasible M N q V W p T P Θ ζ v h b₁ x D r E s A C) (hb : b₁ ≤ b₂) :
    IsAARMixedLCPMILPFeasible M N q V W p T P Θ ζ v h b₂ x D r E s A C := by
  obtain ⟨hmilp, heq, hbas⟩ := isAARMixedLCPMILPFeasible_iff_aarLCPMILP.mp hfeas
  exact isAARMixedLCPMILPFeasible_iff_aarLCPMILP.mpr ⟨hmilp.mono_bigM hb, heq, hbas⟩
/-- Increasing `b₁ ≤ b₂` preserves `IsStaticYMixedLCPMILPFeasible`. -/
theorem IsStaticYMixedLCPMILPFeasible.mono_bigM {b₁ b₂ : ℝ}
    (hfeas : IsStaticYMixedLCPMILPFeasible M N q V W p T P Θ ζ v h b₁ x D r y A C) (hb : b₁ ≤ b₂) :
    IsStaticYMixedLCPMILPFeasible M N q V W p T P Θ ζ v h b₂ x D r y A C :=
  isStaticYMixedLCPMILPFeasible_iff_adjustable_zero.mpr
    ((isStaticYMixedLCPMILPFeasible_iff_adjustable_zero.mp hfeas).mono_bigM hb)
/-- Extraction of `HasFixedFirstRows h D` from `IsAARMixedLCPMILPFeasible`. -/
theorem IsAARMixedLCPMILPFeasible.hasFixedFirstRows
    (hfeas : IsAARMixedLCPMILPFeasible M N q V W p T P Θ ζ v h b x D r E s A C) :
    HasFixedFirstRows h D := (isAARMixedLCPMILPFeasible_iff_aarLCPMILP.mp hfeas).1.hasFixedFirstRows
/-- Extraction of `HasFixedFirstRows h D` from `IsStaticYMixedLCPMILPFeasible`. -/
theorem IsStaticYMixedLCPMILPFeasible.hasFixedFirstRows
    (hfeas : IsStaticYMixedLCPMILPFeasible M N q V W p T P Θ ζ v h b x D r y A C) :
    HasFixedFirstRows h D :=
  (isStaticYMixedLCPMILPFeasible_iff_aarLCPMILP.mp hfeas).1.hasFixedFirstRows
/-- **Soundness of `IsAARMixedLCPMILPFeasible` (for arbitrary `b : ℝ`)**. -/
theorem IsAARMixedLCPMILPFeasible.isAARMixedLCPSolution
    (hfeas : IsAARMixedLCPMILPFeasible M N q V W p T P Θ ζ v h b x D r E s A C)
    (h0 : (0 : Fin k → ℝ) ∈ intrinsicInterior ℝ (polyhedralUncertaintySet Θ ζ)) :
    IsAARMixedLCPSolution M N q V W p T P (polyhedralUncertaintySet Θ ζ) D r E s := by
  obtain ⟨hmilp, heq, hbas⟩ := isAARMixedLCPMILPFeasible_iff_aarLCPMILP.mp hfeas
  rw [isAARMixedLCPSolution_iff_eq_and_aarLCP]
  exact ⟨(mixed_equality_adjustable_iff_basis (zero_mem_of_zero_mem_intrinsicInterior h0) v).mpr
    ⟨heq, hbas⟩, hmilp.isAARLCPSolution h0⟩
/-- **Soundness of `IsStaticYMixedLCPMILPFeasible` (for arbitrary `b : ℝ`)**. -/
theorem IsStaticYMixedLCPMILPFeasible.isStaticYAARMixedLCPSolution
    (hfeas : IsStaticYMixedLCPMILPFeasible M N q V W p T P Θ ζ v h b x D r y A C)
    (h0 : (0 : Fin k → ℝ) ∈ intrinsicInterior ℝ (polyhedralUncertaintySet Θ ζ)) :
    IsStaticYAARMixedLCPSolution M N q V W p T P (polyhedralUncertaintySet Θ ζ) D r y :=
  isStaticYAARMixedLCPSolution_iff_adjustable_zero.mpr
    ((isStaticYMixedLCPMILPFeasible_iff_adjustable_zero.mp hfeas).isAARMixedLCPSolution h0)
/-- **Fixed-rule MILP equivalence for adjustable AAR mixed LCPs above `aarLCPBigM`**. -/
theorem isAARMixedLCPSolution_and_hasFixedFirstRows_iff_milp_of_le [Fintype ν]
    (h0 : (0 : Fin k → ℝ) ∈ intrinsicInterior ℝ (polyhedralUncertaintySet Θ ζ))
    (hb : aarLCPBigM M (q + N *ᵥ s) (T + N * E) v D r ≤ b) :
    (IsAARMixedLCPSolution M N q V W p T P (polyhedralUncertaintySet Θ ζ) D r E s ∧
        HasFixedFirstRows h D) ↔
      ∃ (x : Fin n → ℝ) (A C : Matrix (Fin g) (Fin n) ℝ),
        IsAARMixedLCPMILPFeasible M N q V W p T P Θ ζ v h b x D r E s A C := by
  simp only [isAARMixedLCPMILPFeasible_iff_aarLCPMILP]
  rw [isAARMixedLCPSolution_iff_eq_and_aarLCP,
    mixed_equality_adjustable_iff_basis (zero_mem_of_zero_mem_intrinsicInterior h0) v]
  refine ⟨fun ⟨⟨heq, hlcp⟩, hfix⟩ ↦ ?_,
    fun ⟨x, A, C, hmilp, heq, hbas⟩ ↦ ⟨⟨⟨heq, hbas⟩, hmilp.isAARLCPSolution h0⟩,
      hmilp.hasFixedFirstRows⟩⟩
  obtain ⟨x, A, C, hmilp⟩ :=
    (isAARLCPSolution_and_hasFixedFirstRows_iff_milp_of_le h0 hb).mp ⟨hlcp, hfix⟩
  exact ⟨x, A, C, hmilp, heq⟩
/-- **Existential big-$M$ MILP equivalence for fixed adjustable mixed-LCP rules `(D, r, E, s)`**. -/
theorem isAARMixedLCPSolution_and_hasFixedFirstRows_iff_exists_bigM_milp
    (h0 : (0 : Fin k → ℝ) ∈ intrinsicInterior ℝ (polyhedralUncertaintySet Θ ζ)) :
    (IsAARMixedLCPSolution M N q V W p T P (polyhedralUncertaintySet Θ ζ) D r E s ∧
        HasFixedFirstRows h D) ↔
      ∃ (b : ℝ) (x : Fin n → ℝ) (A C : Matrix (Fin g) (Fin n) ℝ),
        IsAARMixedLCPMILPFeasible M N q V W p T P Θ ζ v h b x D r E s A C := by
  have _ : Finite ν := Module.Finite.finite_basis v
  let _ : Fintype ν := Fintype.ofFinite ν
  exact ⟨fun hsol ↦ ⟨aarLCPBigM M (q + N *ᵥ s) (T + N * E) v D r,
      (isAARMixedLCPSolution_and_hasFixedFirstRows_iff_milp_of_le h0 le_rfl).mp hsol⟩,
    fun ⟨_, _, _, _, hfeas⟩ ↦ ⟨hfeas.isAARMixedLCPSolution h0, hfeas.hasFixedFirstRows⟩⟩
/-- **Fixed-rule MILP equivalence for non-adjustable-`y` AAR mixed LCPs above `aarLCPBigM`**. -/
theorem isStaticYAARMixedLCPSolution_and_hasFixedFirstRows_iff_milp_of_le [Fintype ν]
    (h0 : (0 : Fin k → ℝ) ∈ intrinsicInterior ℝ (polyhedralUncertaintySet Θ ζ))
    (hb : aarLCPBigM M (q + N *ᵥ y) T v D r ≤ b) :
    (IsStaticYAARMixedLCPSolution M N q V W p T P (polyhedralUncertaintySet Θ ζ) D r y ∧
        HasFixedFirstRows h D) ↔
      ∃ (x : Fin n → ℝ) (A C : Matrix (Fin g) (Fin n) ℝ),
        IsStaticYMixedLCPMILPFeasible M N q V W p T P Θ ζ v h b x D r y A C := by
  have hb0 : aarLCPBigM M (q + N *ᵥ y) (T + N * (0 : Matrix (Fin m) (Fin k) ℝ)) v D r ≤ b := by
    simpa only [Matrix.mul_zero, add_zero] using hb
  simp only [isStaticYAARMixedLCPSolution_iff_adjustable_zero,
    isStaticYMixedLCPMILPFeasible_iff_adjustable_zero]
  exact isAARMixedLCPSolution_and_hasFixedFirstRows_iff_milp_of_le h0 hb0
/-- **Existential big-$M$ MILP equivalence for fixed non-adjustable-`y` rules `(D, r, y)`**. -/
theorem isStaticYAARMixedLCPSolution_and_hasFixedFirstRows_iff_exists_bigM_milp
    (h0 : (0 : Fin k → ℝ) ∈ intrinsicInterior ℝ (polyhedralUncertaintySet Θ ζ)) :
    (IsStaticYAARMixedLCPSolution M N q V W p T P (polyhedralUncertaintySet Θ ζ) D r y ∧
        HasFixedFirstRows h D) ↔
      ∃ (b : ℝ) (x : Fin n → ℝ) (A C : Matrix (Fin g) (Fin n) ℝ),
        IsStaticYMixedLCPMILPFeasible M N q V W p T P Θ ζ v h b x D r y A C := by
  simp only [isStaticYAARMixedLCPSolution_iff_adjustable_zero,
    isStaticYMixedLCPMILPFeasible_iff_adjustable_zero]
  exact isAARMixedLCPSolution_and_hasFixedFirstRows_iff_exists_bigM_milp h0
end MixedLCPMILPAPI

section MixedLCPProblemEquivalence
variable {n m k g : ℕ} {ν : Type*}
  (M : Matrix (Fin n) (Fin n) ℝ) (N : Matrix (Fin n) (Fin m) ℝ) (q : Fin n → ℝ)
  (V : Matrix (Fin m) (Fin n) ℝ) (W : Matrix (Fin m) (Fin m) ℝ) (p : Fin m → ℝ)
  (T : Matrix (Fin n) (Fin k) ℝ) (P : Matrix (Fin m) (Fin k) ℝ)
  (Θ : Matrix (Fin g) (Fin k) ℝ) (ζ : Fin g → ℝ)
  (v : Module.Basis ν ℝ (Submodule.span ℝ (polyhedralUncertaintySet Θ ζ)))

/-- **Problem-level MILP feasibility equivalence for adjustable AAR mixed LCPs**. -/
theorem exists_bigM_aarMixedLCPMILPFeasible_iff (h : ℕ)
    (h0 : (0 : Fin k → ℝ) ∈ intrinsicInterior ℝ (polyhedralUncertaintySet Θ ζ)) :
    ∃ b₀ : ℝ, 0 ≤ b₀ ∧ ∀ b ≥ b₀,
      (∀ x D r E s A C, IsAARMixedLCPMILPFeasible M N q V W p T P Θ ζ v h b x D r E s A C →
        IsAARMixedLCPSolution M N q V W p T P (polyhedralUncertaintySet Θ ζ) D r E s ∧
          HasFixedFirstRows h D) ∧
      ((∃ x D r E s A C, IsAARMixedLCPMILPFeasible M N q V W p T P Θ ζ v h b x D r E s A C) ↔
        ∃ D r E s, IsAARMixedLCPSolution M N q V W p T P (polyhedralUncertaintySet Θ ζ) D r E s ∧
          HasFixedFirstRows h D) := by
  classical
  have _ : Finite ν := Module.Finite.finite_basis v
  let _ : Fintype ν := Fintype.ofFinite ν
  by_cases hex : ∃ D r E s,
      IsAARMixedLCPSolution M N q V W p T P (polyhedralUncertaintySet Θ ζ) D r E s ∧
        HasFixedFirstRows h D
  · obtain ⟨D₀, r₀, E₀, s₀, hsol₀, hfix₀⟩ := hex
    refine ⟨aarLCPBigM M (q + N *ᵥ s₀) (T + N * E₀) v D₀ r₀,
      aarLCPBigM_nonneg M (q + N *ᵥ s₀) (T + N * E₀) v D₀ r₀, fun b hb ↦
      ⟨fun _ _ _ _ _ _ _ hfeas ↦ ⟨hfeas.isAARMixedLCPSolution h0, hfeas.hasFixedFirstRows⟩,
        ⟨fun ⟨_, D, r, E, s, _, _, hfeas⟩ ↦
          ⟨D, r, E, s, hfeas.isAARMixedLCPSolution h0, hfeas.hasFixedFirstRows⟩, fun _ ↦ ?_⟩⟩⟩
    obtain ⟨x, A, C, hfeas⟩ :=
      (isAARMixedLCPSolution_and_hasFixedFirstRows_iff_milp_of_le h0 hb).mp ⟨hsol₀, hfix₀⟩
    exact ⟨x, D₀, r₀, E₀, s₀, A, C, hfeas⟩
  · exact ⟨0, le_rfl, fun _ _ ↦ ⟨fun _ _ _ _ _ _ _ hfeas ↦
      ⟨hfeas.isAARMixedLCPSolution h0, hfeas.hasFixedFirstRows⟩,
      ⟨fun ⟨_, D, r, E, s, _, _, hfeas⟩ ↦
        absurd ⟨D, r, E, s, hfeas.isAARMixedLCPSolution h0, hfeas.hasFixedFirstRows⟩ hex,
        fun h' ↦ absurd h' hex⟩⟩⟩
/-- **Problem-level MILP feasibility equivalence for non-adjustable-`y` AAR mixed LCPs**. -/
theorem exists_bigM_staticYMixedLCPMILPFeasible_iff (h : ℕ)
    (h0 : (0 : Fin k → ℝ) ∈ intrinsicInterior ℝ (polyhedralUncertaintySet Θ ζ)) :
    ∃ b₀ : ℝ, 0 ≤ b₀ ∧ ∀ b ≥ b₀,
      (∀ x D r y A C, IsStaticYMixedLCPMILPFeasible M N q V W p T P Θ ζ v h b x D r y A C →
        IsStaticYAARMixedLCPSolution M N q V W p T P (polyhedralUncertaintySet Θ ζ) D r y ∧
          HasFixedFirstRows h D) ∧
      ((∃ x D r y A C, IsStaticYMixedLCPMILPFeasible M N q V W p T P Θ ζ v h b x D r y A C) ↔
        ∃ D r y, IsStaticYAARMixedLCPSolution M N q V W p T P (polyhedralUncertaintySet Θ ζ) D r y ∧
          HasFixedFirstRows h D) := by
  classical
  have _ : Finite ν := Module.Finite.finite_basis v
  let _ : Fintype ν := Fintype.ofFinite ν
  by_cases hex : ∃ D r y,
      IsStaticYAARMixedLCPSolution M N q V W p T P (polyhedralUncertaintySet Θ ζ) D r y ∧
        HasFixedFirstRows h D
  · obtain ⟨D₀, r₀, y₀, hsol₀, hfix₀⟩ := hex
    refine ⟨aarLCPBigM M (q + N *ᵥ y₀) T v D₀ r₀,
      aarLCPBigM_nonneg M (q + N *ᵥ y₀) T v D₀ r₀, fun b hb ↦
      ⟨fun _ _ _ _ _ _ hfeas ↦ ⟨hfeas.isStaticYAARMixedLCPSolution h0, hfeas.hasFixedFirstRows⟩,
        ⟨fun ⟨_, D, r, y, _, _, hfeas⟩ ↦
          ⟨D, r, y, hfeas.isStaticYAARMixedLCPSolution h0, hfeas.hasFixedFirstRows⟩, fun _ ↦ ?_⟩⟩⟩
    obtain ⟨x, A, C, hfeas⟩ :=
      (isStaticYAARMixedLCPSolution_and_hasFixedFirstRows_iff_milp_of_le h0 hb).mp ⟨hsol₀, hfix₀⟩
    exact ⟨x, D₀, r₀, y₀, A, C, hfeas⟩
  · exact ⟨0, le_rfl, fun _ _ ↦ ⟨fun _ _ _ _ _ _ hfeas ↦
      ⟨hfeas.isStaticYAARMixedLCPSolution h0, hfeas.hasFixedFirstRows⟩,
      ⟨fun ⟨_, D, r, y, _, _, hfeas⟩ ↦
        absurd ⟨D, r, y, hfeas.isStaticYAARMixedLCPSolution h0, hfeas.hasFixedFirstRows⟩ hex,
        fun h' ↦ absurd h' hex⟩⟩⟩
end MixedLCPProblemEquivalence

/-! ### 6. Concrete `Fin 2` sanity benchmarks -/

section Benchmarks
/-- Concrete `Fin 2` decision-dependent uncertainty benchmark on `(example1M, example1q, example1Θ,
example1ζ)` with `Ψ ≠ 0`, verifying the small-deviation hypotheses, `0 ∈ relint`, linear-hull
invariance, `IsDecisionDepMIQPFeasible`, and `IsAARLCPSolution`. -/
theorem witness_decisionDep_fin_two :
    let Ψ : Matrix (Fin 4) (Fin 2) ℝ :=
      Matrix.of ![![(0 : ℝ), 0], ![0, 0], ![1 / 2, 0], ![0, 1]]
    let A : Matrix (Fin 4) (Fin 2) ℝ := Matrix.of ![![(0 : ℝ), 0], ![0, 0], ![0, 0], ![1, 0]]
    let C : Matrix (Fin 4) (Fin 2) ℝ := Matrix.of ![![(0 : ℝ), 0], ![0, 1], ![0, 0], ![0, 0]]
    Ψ ≠ 0 ∧ decisionDepUncertaintySet example1Θ example1ζ Ψ example1r ≠ example1U ∧
      (∀ s ∈ polyhedralImplicitEqSet example1Θ example1ζ, (Ψ *ᵥ example1r) s = 0) ∧
      (∀ s ∉ polyhedralImplicitEqSet example1Θ example1ζ,
        (example1ζ + Ψ *ᵥ example1r) s < 0) ∧
      (0 : Fin 2 → ℝ) ∈
        intrinsicInterior ℝ (decisionDepUncertaintySet example1Θ example1ζ Ψ example1r) ∧
      Submodule.span ℝ (decisionDepUncertaintySet example1Θ example1ζ Ψ example1r) =
        Submodule.span ℝ (polyhedralUncertaintySet example1Θ example1ζ) ∧
      IsDecisionDepMIQPFeasible example1M example1q 1 example1Θ example1ζ Ψ example1Basis 0 2
        ![(1 : ℝ), 1] example1D example1r A C ∧
      IsAARLCPSolution example1M example1q 1
        (decisionDepUncertaintySet example1Θ example1ζ Ψ example1r) example1D example1r := by
  intro Ψ A C
  have h0_nom : (0 : Fin 2 → ℝ) ∈
      intrinsicInterior ℝ (polyhedralUncertaintySet example1Θ example1ζ) :=
    example1U_def ▸ zero_mem_intrinsicInterior_example1U
  have hΨ_ne : Ψ ≠ 0 := fun h ↦ by have h20 := congrFun (congrFun h 2) 0; norm_num [Ψ] at h20
  have hset_ne : decisionDepUncertaintySet example1Θ example1ζ Ψ example1r ≠ example1U := by
    intro heq
    have hmem2 : ![(2 : ℝ), 2] ∈ example1U :=
      mem_example1U_iff_coords.mpr ⟨rfl, by norm_num, by norm_num⟩
    rw [← heq, mem_decisionDepUncertaintySet_iff] at hmem2
    have h3 := hmem2 3
    norm_num [Ψ, mulVec, dotProduct, Fin.sum_univ_two, example1Θ_apply, example1ζ_apply,
      example1r_apply] at h3
  have hΨ_eq : ∀ s ∈ polyhedralImplicitEqSet example1Θ example1ζ, (Ψ *ᵥ example1r) s = 0 := by
    rw [polyhedralImplicitEqSet_example1]
    rintro s (rfl | rfl) <;> norm_num [Ψ, mulVec, dotProduct, Fin.sum_univ_two, example1r_apply]
  have hΨ_lt : ∀ s ∉ polyhedralImplicitEqSet example1Θ example1ζ,
      (example1ζ + Ψ *ᵥ example1r) s < 0 := by
    rw [polyhedralImplicitEqSet_example1]; intro s hs
    fin_cases s <;> first | exact absurd (Or.inl rfl) hs | exact absurd (Or.inr rfl) hs |
      norm_num [Ψ, mulVec, dotProduct, Fin.sum_univ_two, example1ζ_apply, example1r_apply]
  have h0r := zero_mem_intrinsicInterior_decisionDepUncertaintySet h0_nom hΨ_eq hΨ_lt
  have hspan := span_decisionDepUncertaintySet_eq h0_nom hΨ_eq hΨ_lt
  have hmiqp : IsDecisionDepMIQPFeasible example1M example1q 1 example1Θ example1ζ Ψ example1Basis
      0 2 ![(1 : ℝ), 1] example1D example1r A C := by
    refine ⟨by rw [isBinaryVec_iff]; intro i; fin_cases i <;> simp,
      fun i ↦ by fin_cases i <;> norm_num [example1r_apply],
      fun s i ↦ by fin_cases s <;> fin_cases i <;> norm_num [A],
      fun s i ↦ by fin_cases s <;> fin_cases i <;> norm_num [C],
      fun i ↦ by fin_cases i <;> norm_num [example1r_apply],
      fun i ↦ by fin_cases i <;> norm_num [mulVec, dotProduct, Fin.sum_univ_two, example1M_apply,
        example1r_apply, example1q_apply],
      fun i j ↦ ?_,
      fun i ↦ by fin_cases i <;> norm_num [A, Ψ, mulVec, dotProduct, Fin.sum_univ_two,
        Fin.sum_univ_four, example1ζ_apply, example1r_apply],
      fun i ↦ ?_,
      fun i ↦ by fin_cases i <;> norm_num [C, Ψ, mulVec, dotProduct, Fin.sum_univ_two,
        Fin.sum_univ_four, example1M_apply, example1ζ_apply, example1r_apply, example1q_apply],
      fun i ↦ ?_, hasFixedFirstRows_zero example1D⟩
    · obtain rfl : j = 0 := Subsingleton.elim j 0
      change -2 * (1 - ![(1 : ℝ), 1] i) ≤
          ((example1M * example1D + 1) *ᵥ (example1Basis 0 : Fin 2 → ℝ)) i ∧
        ((example1M * example1D + 1) *ᵥ (example1Basis 0 : Fin 2 → ℝ)) i ≤
          2 * (1 - ![(1 : ℝ), 1] i)
      rw [coe_example1Basis_zero]
      fin_cases i <;> norm_num [mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_two,
        example1M_apply, example1D_apply]
    · ext k; fin_cases i <;> fin_cases k <;>
        norm_num [A, mulVec, dotProduct, Fin.sum_univ_four, example1Θ_apply, example1D_apply]
    · ext k; fin_cases i <;> fin_cases k <;> norm_num [C, mulVec, dotProduct, Matrix.mul_apply,
        Fin.sum_univ_two, Fin.sum_univ_four, example1Θ_apply, example1M_apply, example1D_apply]
  exact ⟨hΨ_ne, hset_ne, hΨ_eq, hΨ_lt, h0r, hspan, hmiqp, (hmiqp.isAARLCPSolution h0r hspan).1⟩
/-- Concrete `Fin 2` benchmark for a non-adjustable-`y` uncertain mixed LCP over `example1U` with
here-and-now prefix `h = 1`, exhibiting both inactive (`r 0 = 0`) and active (`r 1 = 3`) variables.
-/
theorem witness_staticY_mixedLCP_fin_two :
    let T : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(1 : ℝ), 0], ![-1, 0]]
    let P : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(0 : ℝ), 0], ![-1, 0]]
    let D : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(0 : ℝ), 0], ![1, 0]]
    let A : Matrix (Fin 4) (Fin 2) ℝ := Matrix.of ![![(0 : ℝ), 0], ![0, 0], ![0, 1], ![0, 0]]
    let C : Matrix (Fin 4) (Fin 2) ℝ := Matrix.of ![![(0 : ℝ), 0], ![0, 0], ![1, 0], ![0, 0]]
    D ≠ 0 ∧ P ≠ 0 ∧
      IsStaticYMixedLCPMILPFeasible 1 1 ![(1 : ℝ), -4] 1 1 ![-2, -4] T P example1Θ example1ζ
        example1Basis 1 4 ![(0 : ℝ), 1] D ![0, 3] ![2, 1] A C ∧
      IsStaticYAARMixedLCPSolution 1 1 ![(1 : ℝ), -4] 1 1 ![-2, -4] T P example1U D ![0, 3]
        ![2, 1] ∧ HasFixedFirstRows 1 D := by
  intro T P D A C
  have hD_ne : D ≠ 0 := fun h ↦ by have h10 := congrFun (congrFun h 1) 0; norm_num [D] at h10
  have hP_ne : P ≠ 0 := fun h ↦ by have h10 := congrFun (congrFun h 1) 0; norm_num [P] at h10
  have hmilp : IsStaticYMixedLCPMILPFeasible 1 1 ![(1 : ℝ), -4] 1 1 ![-2, -4] T P example1Θ
      example1ζ example1Basis 1 4 ![(0 : ℝ), 1] D ![0, 3] ![2, 1] A C := by
    refine ⟨by rw [isBinaryVec_iff]; intro i; fin_cases i <;> simp,
      fun i ↦ by fin_cases i <;> norm_num,
      fun s' i ↦ by fin_cases s' <;> fin_cases i <;> norm_num [A],
      fun s' i ↦ by fin_cases s' <;> fin_cases i <;> norm_num [C],
      fun i ↦ by fin_cases i <;> norm_num,
      fun i ↦ by fin_cases i <;> norm_num [mulVec, dotProduct, Fin.sum_univ_two], fun i j ↦ ?_,
      fun i ↦ by fin_cases i <;> norm_num [A, dotProduct, Fin.sum_univ_four, example1ζ_apply],
      fun i ↦ ?_,
      fun i ↦ by fin_cases i <;> norm_num [C, mulVec, dotProduct, Fin.sum_univ_two,
        Fin.sum_univ_four, example1ζ_apply],
      fun i ↦ ?_, ?_, ?_, fun j ↦ ?_⟩
    · obtain rfl : j = 0 := Subsingleton.elim j 0
      change -4 * (1 - ![(0 : ℝ), 1] i) ≤ ((1 * D + T) *ᵥ (example1Basis 0 : Fin 2 → ℝ)) i ∧
        ((1 * D + T) *ᵥ (example1Basis 0 : Fin 2 → ℝ)) i ≤ 4 * (1 - ![(0 : ℝ), 1] i)
      rw [coe_example1Basis_zero]
      fin_cases i <;> norm_num [D, T, mulVec, dotProduct, Fin.sum_univ_two]
    · ext k; fin_cases i <;> fin_cases k <;>
        norm_num [A, D, mulVec, dotProduct, Fin.sum_univ_four, example1Θ_apply]
    · ext k; fin_cases i <;> fin_cases k <;>
        norm_num [C, D, T, mulVec, dotProduct, Fin.sum_univ_four, example1Θ_apply]
    · rw [hasFixedFirstRows_iff]; intro i hi k
      fin_cases i <;> [(fin_cases k <;> norm_num [D]); norm_num at hi]
    · ext i; fin_cases i <;> norm_num [mulVec, dotProduct, Fin.sum_univ_two]
    · obtain rfl : j = 0 := Subsingleton.elim j 0
      change (1 * D + P) *ᵥ (example1Basis 0 : Fin 2 → ℝ) = 0
      rw [coe_example1Basis_zero]
      ext i; fin_cases i <;> norm_num [D, P, mulVec, dotProduct, Fin.sum_univ_two]
  have h0_nom : (0 : Fin 2 → ℝ) ∈
      intrinsicInterior ℝ (polyhedralUncertaintySet example1Θ example1ζ) :=
    example1U_def ▸ zero_mem_intrinsicInterior_example1U
  have hsol : IsStaticYAARMixedLCPSolution 1 1 ![(1 : ℝ), -4] 1 1 ![-2, -4] T P example1U D ![0, 3]
      ![2, 1] := by rw [example1U_def]; exact hmilp.isStaticYAARMixedLCPSolution h0_nom
  exact ⟨hD_ne, hP_ne, hmilp, hsol, hmilp.hasFixedFirstRows⟩
/-- Concrete `Fin 2` benchmark for an affinely adjustable mixed LCP over `example1U` with a
genuinely adjustable equality decision rule `y(u) = E *ᵥ u + s` (`E ≠ 0`). -/
theorem witness_adjustable_mixedLCP_fin_two :
    let T : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(0 : ℝ), 0], ![1, -1]]
    let P : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(0 : ℝ), 0], ![0, -1]]
    let D : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(1 : ℝ), 0], ![0, 0]]
    let E : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(-1 : ℝ), 0], ![0, 1]]
    let A : Matrix (Fin 4) (Fin 2) ℝ := Matrix.of ![![(0 : ℝ), 0], ![0, 0], ![1, 0], ![0, 0]]
    let C : Matrix (Fin 4) (Fin 2) ℝ := Matrix.of ![![(0 : ℝ), 0], ![0, 0], ![0, 1], ![0, 0]]
    D ≠ 0 ∧ E ≠ 0 ∧
      IsAARMixedLCPMILPFeasible 1 1 ![(-4 : ℝ), 1] 1 1 ![-4, -2] T P example1Θ example1ζ
        example1Basis 0 4 ![(1 : ℝ), 0] D ![3, 0] E ![1, 2] A C ∧
      IsAARMixedLCPSolution 1 1 ![(-4 : ℝ), 1] 1 1 ![-4, -2] T P example1U D ![3, 0] E ![1, 2] := by
  intro T P D E A C
  have hD_ne : D ≠ 0 := fun h ↦ by have h00 := congrFun (congrFun h 0) 0; norm_num [D] at h00
  have hE_ne : E ≠ 0 := fun h ↦ by have h00 := congrFun (congrFun h 0) 0; norm_num [E] at h00
  have hmilp : IsAARMixedLCPMILPFeasible 1 1 ![(-4 : ℝ), 1] 1 1 ![-4, -2] T P example1Θ example1ζ
      example1Basis 0 4 ![(1 : ℝ), 0] D ![3, 0] E ![1, 2] A C := by
    refine ⟨by rw [isBinaryVec_iff]; intro i; fin_cases i <;> simp,
      fun i ↦ by fin_cases i <;> norm_num,
      fun s' i ↦ by fin_cases s' <;> fin_cases i <;> norm_num [A],
      fun s' i ↦ by fin_cases s' <;> fin_cases i <;> norm_num [C],
      fun i ↦ by fin_cases i <;> norm_num,
      fun i ↦ by fin_cases i <;> norm_num [mulVec, dotProduct, Fin.sum_univ_two], fun i j ↦ ?_,
      fun i ↦ by fin_cases i <;> norm_num [A, dotProduct, Fin.sum_univ_four, example1ζ_apply],
      fun i ↦ ?_,
      fun i ↦ by fin_cases i <;> norm_num [C, mulVec, dotProduct, Fin.sum_univ_two,
        Fin.sum_univ_four, example1ζ_apply],
      fun i ↦ ?_, hasFixedFirstRows_zero D, ?_, fun j ↦ ?_⟩
    · obtain rfl : j = 0 := Subsingleton.elim j 0
      change -4 * (1 - ![(1 : ℝ), 0] i) ≤
          ((1 * D + 1 * E + T) *ᵥ (example1Basis 0 : Fin 2 → ℝ)) i ∧
        ((1 * D + 1 * E + T) *ᵥ (example1Basis 0 : Fin 2 → ℝ)) i ≤ 4 * (1 - ![(1 : ℝ), 0] i)
      rw [coe_example1Basis_zero]
      fin_cases i <;> norm_num [D, E, T, mulVec, dotProduct, Fin.sum_univ_two]
    · ext k; fin_cases i <;> fin_cases k <;>
        norm_num [A, D, mulVec, dotProduct, Fin.sum_univ_four, example1Θ_apply]
    · ext k; fin_cases i <;> fin_cases k <;>
        norm_num [C, D, E, T, mulVec, dotProduct, Fin.sum_univ_four, example1Θ_apply]
    · ext i; fin_cases i <;> norm_num [mulVec, dotProduct, Fin.sum_univ_two]
    · obtain rfl : j = 0 := Subsingleton.elim j 0
      change (1 * D + 1 * E + P) *ᵥ (example1Basis 0 : Fin 2 → ℝ) = 0
      rw [coe_example1Basis_zero]
      ext i; fin_cases i <;> norm_num [D, E, P, mulVec, dotProduct, Fin.sum_univ_two]
  have h0_nom : (0 : Fin 2 → ℝ) ∈
      intrinsicInterior ℝ (polyhedralUncertaintySet example1Θ example1ζ) :=
    example1U_def ▸ zero_mem_intrinsicInterior_example1U
  have hsol : IsAARMixedLCPSolution 1 1 ![(-4 : ℝ), 1] 1 1 ![-4, -2] T P example1U D ![3, 0] E
      ![1, 2] := by rw [example1U_def]; exact hmilp.isAARMixedLCPSolution h0_nom
  exact ⟨hD_ne, hE_ne, hmilp, hsol⟩
end Benchmarks

end Papers.arxiv_2208_13445
