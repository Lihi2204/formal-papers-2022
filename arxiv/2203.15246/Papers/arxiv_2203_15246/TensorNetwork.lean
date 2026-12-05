module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tianyi Hao, Xuxin Huang, Chunjing Jia,
   Cheng Peng, "A quantum-inspired tensor network method for constrained combinatorial
   optimization problems", arXiv:2203.15246, https://arxiv.org/abs/2203.15246, DOI:
   https://doi.org/10.3389/fphy.2022.906590. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork
public import CslibFrontier.Logics.Propositional.CSP
public import Papers.arxiv_2203_15246.Hamiltonian

import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Ring

/-!
# Tensor Network Construction of the Projected Feasible State

Formalizes Section 2.3 (`main.tex:128-161`, Eqs. 8–12, Fig. 1) and the single-layer observable
contraction representation of Fig. 4(b) (`main.tex:187, 256`) of Tianyi Hao, Xuxin Huang,
Chunjing Jia, and Cheng Peng, *A quantum-inspired tensor network method for constrained
combinatorial optimization problems* (`arXiv:2203.15246`).

A general locally constrained binary optimization problem is represented by a constraint
satisfaction instance `F : Cslib.Logic.PL.CSP Rel V` with Boolean relation semantics
`sem : Rel → List Bool → Bool`. Following Eq. (8), we build a bipartite
`Cslib.Circuits.Frontier.TensorNetwork` whose variable vertices carry copy tensors `T^{[x]}`
(`T_{0...0} = T_{1...1} = 1`, zero elsewhere) and whose constraint vertices carry indicator
tensors `R^{[c]}`.

## Main definitions

- `Papers.arxiv_2203_15246.IncidenceEdge`: virtual bond `(c, p)` joining variable
  `(F.get c).scope.get p` to constraint `c`.
- `Papers.arxiv_2203_15246.weightedCspTensorNetwork` and
  `Papers.arxiv_2203_15246.cspTensorNetwork`: bipartite `Cslib.Circuits.Frontier.TensorNetwork`
  encoding the copy tensors `T^{[x]}` (optionally weighted by local diagonal site factors `u`)
  and constraint tensors `R^{[c]}` (Eq. 8).
- `Papers.arxiv_2203_15246.cspTensorNetworkState`: the quantum state
  `|Ψ⟩ = ∑ α, (cspTensorNetwork F sem α).contraction |α⟩` (Eq. 8).
- `Papers.arxiv_2203_15246.expectationTensorNetwork`: single-layer scalar tensor network with
  squared virtual bond alphabet `Bool × Bool` contracting physical indices to evaluate
  `⟨Ψ | O | Ψ⟩` (Fig. 4(b)).
- `Papers.arxiv_2203_15246.threeVarParityCSP`: the 3-variable parity example
  `x_1 + x_2 + x_3 mod 2 = 1` (Eqs. 9–12, Fig. 1).

## Main results

- `Papers.arxiv_2203_15246.cspTensorNetwork_isBipartite` and
  `Papers.arxiv_2203_15246.cspTensorNetwork_maxDegreeLE`: structural bipartiteness and local
  virtual-degree bounds.
- `Papers.arxiv_2203_15246.weightedCspTensorNetwork_contraction` and
  `Papers.arxiv_2203_15246.cspTensorNetwork_contraction`: exact amplitude formula proving that
  the contracted network evaluates to `1` on feasible assignments and `0` on infeasible ones.
- `Papers.arxiv_2203_15246.cspTensorNetworkState_eq_projected`: the tensor network state equals
  `P ∑_x |x⟩`, the projected uniform superposition over all feasible assignments.
- `Papers.arxiv_2203_15246.expectationTensorNetwork_contraction`: exact agreement between the
  single-layer scalar contraction and the Hilbert-space expectation `⟨Ψ | O | Ψ⟩`.
- `Papers.arxiv_2203_15246.threeVarParity_state_eq`: explicit verification of Eqs. (9)–(12).
-/

public section

namespace Papers.arxiv_2203_15246

open scoped InnerProductSpace
open Cslib.Circuits.Frontier Cslib.Logic.PL Cslib.Quantum Finset

variable {Rel V : Type*}

/-- The finite set of feasible Boolean assignments satisfying a CSP instance `F` under `sem`. -/
def cspFeasibleSet [Fintype V] [DecidableEq V] (F : CSP Rel V)
    (sem : Rel → List Bool → Bool) : Finset (V → Bool) :=
  Finset.univ.filter fun x ↦ F.eval sem x = true

/-- Membership in `cspFeasibleSet F sem` is equivalent to `F.eval sem x = true`. -/
@[simp]
theorem mem_cspFeasibleSet [Fintype V] [DecidableEq V] (F : CSP Rel V)
    (sem : Rel → List Bool → Bool) (x : V → Bool) :
    x ∈ cspFeasibleSet F sem ↔ F.eval sem x = true := by
  simp [cspFeasibleSet]

/-- Virtual bonds (incidence edges) of the variable–constraint bipartite tensor network: each bond
pairs a constraint index `c : Fin F.length` with a slot `p : Fin (F.get c).scope.length` in its
scope (`main.tex:141`). -/
abbrev IncidenceEdge (F : CSP Rel V) : Type :=
  Σ c : Fin F.length, Fin (F.get c).scope.length

/-- The variable incident to virtual bond `e : IncidenceEdge F`. -/
def IncidenceEdge.var {F : CSP Rel V} (e : IncidenceEdge F) : V :=
  (F.get e.1).scope.get e.2

/-- Formula for `IncidenceEdge.var e` as the scope entry at slot `e.2` of constraint `e.1`. -/
theorem IncidenceEdge.var_eq {F : CSP Rel V} (e : IncidenceEdge F) :
    e.var = (F.get e.1).scope.get e.2 := by
  unfold IncidenceEdge.var
  rfl

/-- Local copy tensor `T^{[v]}` weighted by site factor `u v α_v`: equals `u v α_v` if every
virtual bond incident to `v` carries the physical bit `α_v`, and `0` otherwise (`main.tex:142`). -/
noncomputable def weightedCopyTensor [DecidableEq V] (F : CSP Rel V)
    (u : V → Bool → ℂ) (v : V) (αv : Bool) (β : IncidenceEdge F → Bool) : ℂ :=
  if ∀ e : IncidenceEdge F, e.var = v → β e = αv then u v αv else 0

/-- Unweighted copy tensor `T^{[v]}` (`T_{0...0} = T_{1...1} = 1`, zero elsewhere; `main.tex:142`).
-/
noncomputable def copyTensor [DecidableEq V] (F : CSP Rel V)
    (v : V) (αv : Bool) (β : IncidenceEdge F → Bool) : ℂ :=
  weightedCopyTensor F (fun _ _ ↦ 1) v αv β

/-- Local constraint tensor `R^{[c]}`: equals `1` if the virtual indices incident to constraint `c`
satisfy `sem (F.get c).rel`, and `0` otherwise (`main.tex:142`). -/
noncomputable def constraintTensor (F : CSP Rel V) (sem : Rel → List Bool → Bool)
    (c : Fin F.length) (β : IncidenceEdge F → Bool) : ℂ :=
  if sem (F.get c).rel (List.ofFn fun p : Fin (F.get c).scope.length ↦ β ⟨c, p⟩) = true
  then 1 else 0

/-- Bipartite `Cslib.Circuits.Frontier.TensorNetwork` for a weighted CSP state at physical
assignment `α : V → Bool` (Eq. 8 & Fig. 4(a), `main.tex:134, 256`). -/
noncomputable def weightedCspTensorNetwork [DecidableEq V] (F : CSP Rel V)
    (sem : Rel → List Bool → Bool) (u : V → Bool → ℂ) (α : V → Bool) :
    TensorNetwork ℂ Bool (V ⊕ Fin F.length) (IncidenceEdge F) where
  src e := Sum.inl e.var
  tgt e := Sum.inr e.1
  tensor
    | Sum.inl v, β => weightedCopyTensor F u v (α v) β
    | Sum.inr c, β => constraintTensor F sem c β
  tensor_congr := by
    intro w β₁ β₂ h
    cases w with
    | inl v =>
      simp only [weightedCopyTensor]
      have heq :
          (∀ e : IncidenceEdge F, e.var = v → β₁ e = α v) ↔
            ∀ e : IncidenceEdge F, e.var = v → β₂ e = α v := by
        constructor <;> intro hβ e he
        · rw [← h e (Or.inl (congrArg Sum.inl he))]
          exact hβ e he
        · rw [h e (Or.inl (congrArg Sum.inl he))]
          exact hβ e he
      simp [heq]
    | inr c =>
      simp only [constraintTensor]
      have hlist :
          (List.ofFn fun p : Fin (F.get c).scope.length ↦ β₁ ⟨c, p⟩) =
            List.ofFn fun p : Fin (F.get c).scope.length ↦ β₂ ⟨c, p⟩ := by
        congr 1
        funext p
        exact h ⟨c, p⟩ (Or.inr rfl)
      rw [hlist]

/-- The unweighted Eq. (8) `Cslib.Circuits.Frontier.TensorNetwork` encoding all feasible
assignments of `F` at physical configuration `α` (`main.tex:134`). -/
noncomputable def cspTensorNetwork [DecidableEq V] (F : CSP Rel V)
    (sem : Rel → List Bool → Bool) (α : V → Bool) :
    TensorNetwork ℂ Bool (V ⊕ Fin F.length) (IncidenceEdge F) :=
  weightedCspTensorNetwork F sem (fun _ _ ↦ 1) α

/-- The variable–constraint tensor network is bipartite (variable tensors `T^{[v]}` on one side,
constraint tensors `R^{[c]}` on the other). -/
theorem weightedCspTensorNetwork_isBipartite [DecidableEq V] (F : CSP Rel V)
    (sem : Rel → List Bool → Bool) (u : V → Bool → ℂ) (α : V → Bool) :
    (weightedCspTensorNetwork F sem u α).IsBipartite := by
  refine ⟨Sum.elim (fun _ ↦ false) (fun _ ↦ true), ?_⟩
  intro e
  simp [weightedCspTensorNetwork]

/-- The unweighted Eq. (8) tensor network is bipartite. -/
theorem cspTensorNetwork_isBipartite [DecidableEq V] (F : CSP Rel V)
    (sem : Rel → List Bool → Bool) (α : V → Bool) :
    (cspTensorNetwork F sem α).IsBipartite :=
  weightedCspTensorNetwork_isBipartite F sem (fun _ _ ↦ 1) α

/-- The Eq. (8) tensor network is loopless. -/
theorem cspTensorNetwork_loopless [DecidableEq V] (F : CSP Rel V)
    (sem : Rel → List Bool → Bool) (α : V → Bool) :
    (cspTensorNetwork F sem α).Loopless :=
  (cspTensorNetwork_isBipartite F sem α).loopless

/-- Virtual incidence set at a variable vertex `Sum.inl v`. -/
theorem cspTensorNetwork_incidenceSet_var [DecidableEq V] (F : CSP Rel V)
    (sem : Rel → List Bool → Bool) (α : V → Bool) (v : V) :
    (cspTensorNetwork F sem α).incidenceSet (Sum.inl v) =
      {e : IncidenceEdge F | e.var = v} := by
  ext e
  simp [Multigraph.incidenceSet, cspTensorNetwork, weightedCspTensorNetwork]

/-- Virtual incidence set at a constraint vertex `Sum.inr c`. -/
theorem cspTensorNetwork_incidenceSet_constraint [DecidableEq V] (F : CSP Rel V)
    (sem : Rel → List Bool → Bool) (α : V → Bool) (c : Fin F.length) :
    (cspTensorNetwork F sem α).incidenceSet (Sum.inr c) =
      {e : IncidenceEdge F | e.1 = c} := by
  ext e
  simp [Multigraph.incidenceSet, cspTensorNetwork, weightedCspTensorNetwork]

/-- Number of virtual bonds incident to a constraint vertex equals its scope arity. -/
theorem cspTensorNetwork_ncard_incidenceSet_constraint [DecidableEq V] (F : CSP Rel V)
    (sem : Rel → List Bool → Bool) (α : V → Bool) (c : Fin F.length) :
    ((cspTensorNetwork F sem α).incidenceSet (Sum.inr c)).ncard =
      (F.get c).scope.length := by
  rw [cspTensorNetwork_incidenceSet_constraint]
  have heq :
      {e : IncidenceEdge F | e.1 = c} =
        Set.range (fun p : Fin (F.get c).scope.length ↦ (⟨c, p⟩ : IncidenceEdge F)) := by
    ext ⟨c', p⟩
    constructor
    · intro h
      subst h
      exact ⟨p, rfl⟩
    · rintro ⟨p', hp'⟩
      cases hp'
      rfl
  rw [heq, Set.ncard_range_of_injective]
  · simp
  · intro p₁ p₂ h
    exact eq_of_heq (Sigma.mk.inj h).2

/-- Local virtual-degree bound for the CSP tensor network: if every variable occurs in at most `d`
constraint slots and every constraint has arity at most `d`, then the tensor network has
`MaxDegreeLE d`. -/
theorem cspTensorNetwork_maxDegreeLE [DecidableEq V] (F : CSP Rel V)
    (sem : Rel → List Bool → Bool) (α : V → Bool) (d : ℕ)
    (hvar : ∀ v : V, (Finset.univ.filter fun e : IncidenceEdge F ↦ e.var = v).card ≤ d)
    (hcon : ∀ c : Fin F.length, (F.get c).scope.length ≤ d) :
    (cspTensorNetwork F sem α).MaxDegreeLE d := by
  intro w
  cases w with
  | inl v =>
    rw [cspTensorNetwork_incidenceSet_var]
    have hset :
        {e : IncidenceEdge F | e.var = v} =
          ((Finset.univ.filter fun e : IncidenceEdge F ↦ e.var = v) : Set (IncidenceEdge F)) := by
      ext e; simp
    rw [hset, Set.ncard_coe_finset]
    exact hvar v
  | inr c =>
    rw [cspTensorNetwork_ncard_incidenceSet_constraint]
    exact hcon c

/-- Helper: product of all constraint tensors evaluated on the copied assignment
`e ↦ α e.var` equals `1` if `F.eval sem α = true` and `0` otherwise. -/
private theorem prod_constraintTensor_copied (F : CSP Rel V) (sem : Rel → List Bool → Bool)
    (α : V → Bool) :
    (∏ c : Fin F.length, constraintTensor F sem c (fun e ↦ α e.var)) =
      if F.eval sem α = true then 1 else 0 := by
  have heval_iff :
      F.eval sem α = true ↔
        ∀ c : Fin F.length,
          sem (F.get c).rel
            (List.ofFn fun p : Fin (F.get c).scope.length ↦
              α (IncidenceEdge.var ⟨c, p⟩)) = true := by
    rw [CSP.eval, List.all_eq_true]
    constructor
    · intro h c
      have hc := h (F.get c) (List.get_mem F c)
      rw [Constraint.eval] at hc
      have hmap :
          (List.ofFn fun p : Fin (F.get c).scope.length ↦ α (IncidenceEdge.var ⟨c, p⟩)) =
            (F.get c).scope.map α := by
        apply List.ext_getElem
        · simp
        · intro i h1 h2
          simp [IncidenceEdge.var]
      rw [hmap]
      exact hc
    · intro h ctr hctr
      rcases List.mem_iff_get.mp hctr with ⟨c, rfl⟩
      rw [Constraint.eval]
      have hmap :
          (F.get c).scope.map α =
            List.ofFn fun p : Fin (F.get c).scope.length ↦ α (IncidenceEdge.var ⟨c, p⟩) := by
        apply List.ext_getElem
        · simp
        · intro i h1 h2
          simp [IncidenceEdge.var]
      rw [hmap]
      exact h c
  by_cases hsat : F.eval sem α = true
  · rw [ite_eq_left_iff.mpr fun h ↦ (h hsat).elim]
    have hall := heval_iff.mp hsat
    refine Finset.prod_eq_one fun c _ ↦ ?_
    rw [constraintTensor, ite_eq_left_iff.mpr fun h ↦ (h (hall c)).elim]
  · rw [ite_eq_right_iff.mpr fun h ↦ (hsat h).elim]
    have hnot : ¬ ∀ c : Fin F.length,
        sem (F.get c).rel
          (List.ofFn fun p : Fin (F.get c).scope.length ↦ α (IncidenceEdge.var ⟨c, p⟩)) = true :=
      fun hall ↦ hsat (heval_iff.mpr hall)
    push Not at hnot
    rcases hnot with ⟨c, hc⟩
    refine Finset.prod_eq_zero (Finset.mem_univ c) ?_
    rw [constraintTensor, ite_eq_right_iff.mpr fun h ↦ (hc h).elim]

/-- Main contraction theorem for weighted CSP tensor networks (Eq. 8 & Fig. 4(a),
`main.tex:134, 160, 256`): contracting all virtual bonds collapses to the unique consistent copy
assignment `β e = α e.var`, yielding `∏ v, u v (α v)` when `F.eval sem α = true` and `0`
otherwise. -/
theorem weightedCspTensorNetwork_contraction [Fintype V] [DecidableEq V] (F : CSP Rel V)
    (sem : Rel → List Bool → Bool) (u : V → Bool → ℂ) (α : V → Bool) :
    (weightedCspTensorNetwork F sem u α).contraction =
      if F.eval sem α = true then ∏ v : V, u v (α v) else 0 := by
  rw [TensorNetwork.contraction]
  let βstar : IncidenceEdge F → Bool := fun e ↦ α e.var
  rw [Finset.sum_eq_single βstar]
  · rw [Fintype.prod_sum_type]
    have hleft :
        (∏ v : V, (weightedCspTensorNetwork F sem u α).tensor (Sum.inl v) βstar) =
          ∏ v : V, u v (α v) := by
      refine Finset.prod_congr rfl fun v _ ↦ ?_
      change weightedCopyTensor F u v (α v) βstar = u v (α v)
      rw [weightedCopyTensor, ite_eq_left_iff.mpr]
      intro hnot
      exact (hnot fun e he ↦ by simp only [βstar, he]).elim
    have hright :
        (∏ c : Fin F.length, (weightedCspTensorNetwork F sem u α).tensor (Sum.inr c) βstar) =
          if F.eval sem α = true then 1 else 0 :=
      prod_constraintTensor_copied F sem α
    rw [hleft, hright]
    split_ifs <;> simp
  · intro β _ hβ
    rw [Fintype.prod_sum_type]
    have hex : ∃ e : IncidenceEdge F, β e ≠ α e.var := by
      by_contra hall
      push Not at hall
      exact hβ (funext hall)
    rcases hex with ⟨e, he⟩
    have hleft_zero :
        (∏ v : V, (weightedCspTensorNetwork F sem u α).tensor (Sum.inl v) β) = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_univ e.var) ?_
      change weightedCopyTensor F u e.var (α e.var) β = 0
      rw [weightedCopyTensor, ite_eq_right_iff.mpr]
      intro hall
      exact (he (hall e rfl)).elim
    rw [hleft_zero, zero_mul]
  · intro hmem; exact (hmem (Finset.mem_univ _)).elim

/-- Exact contraction theorem for the paper's Eq. (8) tensor network (`main.tex:134, 160`): the
contracted amplitude on basis configuration `|α⟩` is `1` if `α` satisfies all constraints of `F`,
and `0` otherwise. -/
theorem cspTensorNetwork_contraction [Fintype V] [DecidableEq V] (F : CSP Rel V)
    (sem : Rel → List Bool → Bool) (α : V → Bool) :
    (cspTensorNetwork F sem α).contraction = if F.eval sem α = true then 1 else 0 := by
  rw [cspTensorNetwork, weightedCspTensorNetwork_contraction]
  simp

/-! ### Assembled quantum state and projected-superposition identity (Eq. 8) -/

/-- Unnormalized uniform superposition `∑_x |x⟩` over all `2^|V|` computational basis states. -/
noncomputable def uniformSuperposition [Fintype V] [DecidableEq V] :
    EuclideanSpace ℂ (V → Bool) :=
  ∑ x : V → Bool, ket x

/-- Weighted tensor network quantum state
`∑_α (weightedCspTensorNetwork F sem u α).contraction |α⟩`. -/
noncomputable def weightedCspTensorNetworkState [Fintype V] [DecidableEq V] (F : CSP Rel V)
    (sem : Rel → List Bool → Bool) (u : V → Bool → ℂ) :
    EuclideanSpace ℂ (V → Bool) :=
  ∑ α : V → Bool, (weightedCspTensorNetwork F sem u α).contraction • ket α

/-- The initialized tensor network quantum state of Eq. (8) (`main.tex:134`):
`|Ψ⟩ = ∑_α (cspTensorNetwork F sem α).contraction |α⟩`. -/
noncomputable def cspTensorNetworkState [Fintype V] [DecidableEq V] (F : CSP Rel V)
    (sem : Rel → List Bool → Bool) :
    EuclideanSpace ℂ (V → Bool) :=
  ∑ α : V → Bool, (cspTensorNetwork F sem α).contraction • ket α

/-- Coordinate formula for `weightedCspTensorNetworkState`. -/
@[simp]
theorem weightedCspTensorNetworkState_apply_ofLp [Fintype V] [DecidableEq V] (F : CSP Rel V)
    (sem : Rel → List Bool → Bool) (u : V → Bool → ℂ) (α : V → Bool) :
    (weightedCspTensorNetworkState F sem u).ofLp α =
      if F.eval sem α = true then ∏ v : V, u v (α v) else 0 := by
  rw [weightedCspTensorNetworkState, WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single α]
  · rw [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, weightedCspTensorNetwork_contraction,
      ket_apply]
    simp
  · intro β _ hβα
    simp [ket_apply, Ne.symm hβα]
  · intro hmem; exact (hmem (Finset.mem_univ α)).elim

/-- Coordinate formula for `cspTensorNetworkState`: amplitude `1` on feasible assignments and `0`
on infeasible ones. -/
@[simp]
theorem cspTensorNetworkState_apply_ofLp [Fintype V] [DecidableEq V] (F : CSP Rel V)
    (sem : Rel → List Bool → Bool) (α : V → Bool) :
    (cspTensorNetworkState F sem).ofLp α = if F.eval sem α = true then 1 else 0 := by
  have h := weightedCspTensorNetworkState_apply_ofLp F sem (fun _ _ ↦ 1) α
  simpa [cspTensorNetworkState, weightedCspTensorNetworkState, cspTensorNetwork] using h

/-- Eq. (8) tensor network state is the exact sum `∑_{x ∈ V} |x⟩` over all feasible assignments. -/
theorem cspTensorNetworkState_eq_sum_feasible [Fintype V] [DecidableEq V] (F : CSP Rel V)
    (sem : Rel → List Bool → Bool) :
    cspTensorNetworkState F sem = ∑ x ∈ cspFeasibleSet F sem, ket x := by
  ext α
  rw [cspTensorNetworkState_apply_ofLp, WithLp.ofLp_sum, Finset.sum_apply]
  by_cases h : F.eval sem α = true
  · rw [ite_eq_left_iff.mpr fun hc ↦ (hc h).elim]
    rw [Finset.sum_eq_single α]
    · simp [ket_apply]
    · intro β _ hβα
      simp [ket_apply, Ne.symm hβα]
    · intro hnot
      exact (hnot ((mem_cspFeasibleSet F sem α).mpr h)).elim
  · rw [ite_eq_right_iff.mpr fun hc ↦ (h hc).elim]
    symm
    refine Finset.sum_eq_zero fun β hβ ↦ ?_
    have hne : α ≠ β := fun heq ↦ h ((mem_cspFeasibleSet F sem α).mp (heq ▸ hβ))
    simp [ket_apply, hne]

/-- Equivalence between Section 2.2 postselection and Section 2.3 tensor network construction:
`|Ψ_TN⟩ = P (∑_x |x⟩)`. -/
theorem cspTensorNetworkState_eq_projected [Fintype V] [DecidableEq V] (F : CSP Rel V)
    (sem : Rel → List Bool → Bool) :
    cspTensorNetworkState F sem =
      feasibleProjector (cspFeasibleSet F sem) uniformSuperposition := by
  ext α
  rw [cspTensorNetworkState_apply_ofLp, feasibleProjector_apply_ofLp]
  have hunif : uniformSuperposition.ofLp α = 1 := by
    rw [uniformSuperposition, WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single α]
    · simp [ket_apply]
    · intro β _ hβα
      simp [ket_apply, Ne.symm hβα]
    · intro hmem; exact (hmem (Finset.mem_univ α)).elim
  simp [hunif]

/-- Norm squared of `cspTensorNetworkState F sem` equals the number of feasible solutions. -/
theorem norm_sq_cspTensorNetworkState [Fintype V] [DecidableEq V] (F : CSP Rel V)
    (sem : Rel → List Bool → Bool) :
    ‖cspTensorNetworkState F sem‖ ^ 2 = ((cspFeasibleSet F sem).card : ℝ) := by
  rw [EuclideanSpace.norm_sq_eq]
  rw [← Finset.sum_subset (Finset.subset_univ (cspFeasibleSet F sem))]
  · calc
      ∑ x ∈ cspFeasibleSet F sem, ‖(cspTensorNetworkState F sem).ofLp x‖ ^ 2
          = ∑ x ∈ cspFeasibleSet F sem, (1 : ℝ) := by
            refine Finset.sum_congr rfl fun x hx ↦ ?_
            rw [cspTensorNetworkState_apply_ofLp,
              ite_eq_left_iff.mpr fun h ↦ (h ((mem_cspFeasibleSet F sem x).mp hx)).elim]
            simp
      _ = ((cspFeasibleSet F sem).card : ℝ) := by simp
  · intro x _ hx
    rw [cspTensorNetworkState_apply_ofLp,
      ite_eq_right_iff.mpr fun h ↦ (hx ((mem_cspFeasibleSet F sem x).mpr h)).elim]
    simp

/-- Applying a product-form real diagonal operator `x ↦ ∏ v, g v (x v)` to `cspTensorNetworkState`
is identical to updating each local tensor `T^{[v]}` by multiplying with `g v (α v)` (Fig. 4(a),
`main.tex:256`). -/
theorem weightedCspTensorNetworkState_eq_diag_apply [Fintype V] [DecidableEq V] (F : CSP Rel V)
    (sem : Rel → List Bool → Bool) (g : V → Bool → ℝ) :
    weightedCspTensorNetworkState F sem (fun v b ↦ (g v b : ℂ)) =
      diagHamiltonian (fun α ↦ ∏ v : V, g v (α v)) (cspTensorNetworkState F sem) := by
  ext α
  rw [weightedCspTensorNetworkState_apply_ofLp, diagHamiltonian_apply_ofLp,
    cspTensorNetworkState_apply_ofLp]
  split_ifs
  · simp [Complex.ofReal_prod]
  · simp

/-! ### Single-layer scalar tensor network for expectation values (Fig. 4(b)) -/

/-- Single-layer doubled-bond scalar `TensorNetwork` computing `⟨Ψ | O | Ψ⟩` for a site-product
diagonal observable `O : V → Bool → ℂ` on the weighted state `weightedCspTensorNetworkState`
(Fig. 4(b), `main.tex:187, 256`). Each virtual bond carries a pair `(β_bra, β_ket) : Bool × Bool`
(bond dimension `2^2 = 4`), and the physical index `α_v ∈ Bool` is contracted locally inside each
variable tensor. -/
noncomputable def expectationTensorNetwork [DecidableEq V] (F : CSP Rel V)
    (sem : Rel → List Bool → Bool) (u O : V → Bool → ℂ) :
    TensorNetwork ℂ (Bool × Bool) (V ⊕ Fin F.length) (IncidenceEdge F) where
  src e := Sum.inl e.var
  tgt e := Sum.inr e.1
  tensor
    | Sum.inl v, β =>
      ∑ b : Bool,
        O v b *
          starRingEnd ℂ (weightedCopyTensor F u v b (fun e ↦ (β e).1)) *
          weightedCopyTensor F u v b (fun e ↦ (β e).2)
    | Sum.inr c, β =>
      starRingEnd ℂ (constraintTensor F sem c (fun e ↦ (β e).1)) *
        constraintTensor F sem c (fun e ↦ (β e).2)
  tensor_congr := by
    intro w β₁ β₂ h
    cases w with
    | inl v =>
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      have h1 :
          weightedCopyTensor F u v b (fun e ↦ (β₁ e).1) =
            weightedCopyTensor F u v b (fun e ↦ (β₂ e).1) := by
        simp only [weightedCopyTensor]
        have heq :
            (∀ e : IncidenceEdge F, e.var = v → (β₁ e).1 = b) ↔
              ∀ e : IncidenceEdge F, e.var = v → (β₂ e).1 = b := by
          constructor <;> intro hβ e he
          · rw [← congrArg Prod.fst (h e (Or.inl (congrArg Sum.inl he)))]
            exact hβ e he
          · rw [congrArg Prod.fst (h e (Or.inl (congrArg Sum.inl he)))]
            exact hβ e he
        simp [heq]
      have h2 :
          weightedCopyTensor F u v b (fun e ↦ (β₁ e).2) =
            weightedCopyTensor F u v b (fun e ↦ (β₂ e).2) := by
        simp only [weightedCopyTensor]
        have heq :
            (∀ e : IncidenceEdge F, e.var = v → (β₁ e).2 = b) ↔
              ∀ e : IncidenceEdge F, e.var = v → (β₂ e).2 = b := by
          constructor <;> intro hβ e he
          · rw [← congrArg Prod.snd (h e (Or.inl (congrArg Sum.inl he)))]
            exact hβ e he
          · rw [congrArg Prod.snd (h e (Or.inl (congrArg Sum.inl he)))]
            exact hβ e he
        simp [heq]
      rw [h1, h2]
    | inr c =>
      have h1 :
          constraintTensor F sem c (fun e ↦ (β₁ e).1) =
            constraintTensor F sem c (fun e ↦ (β₂ e).1) := by
        simp only [constraintTensor]
        have hl :
            (List.ofFn fun p : Fin (F.get c).scope.length ↦ (β₁ ⟨c, p⟩).1) =
              List.ofFn fun p : Fin (F.get c).scope.length ↦ (β₂ ⟨c, p⟩).1 := by
          congr 1; funext p; exact congrArg Prod.fst (h ⟨c, p⟩ (Or.inr rfl))
        rw [hl]
      have h2 :
          constraintTensor F sem c (fun e ↦ (β₁ e).2) =
            constraintTensor F sem c (fun e ↦ (β₂ e).2) := by
        simp only [constraintTensor]
        have hl :
            (List.ofFn fun p : Fin (F.get c).scope.length ↦ (β₁ ⟨c, p⟩).2) =
              List.ofFn fun p : Fin (F.get c).scope.length ↦ (β₂ ⟨c, p⟩).2 := by
          congr 1; funext p; exact congrArg Prod.snd (h ⟨c, p⟩ (Or.inr rfl))
        rw [hl]
      dsimp only
      rw [h1, h2]

/-- Exact scalar contraction identity for Fig. 4(b) (`main.tex:187, 256`): contracting the
single-layer doubled-bond `expectationTensorNetwork` reproduces the exact Hilbert-space inner
product `⟨Ψ | diag(α ↦ ∏ v, O_real v (α v)) | Ψ⟩`. -/
theorem expectationTensorNetwork_contraction [Fintype V] [DecidableEq V] (F : CSP Rel V)
    (sem : Rel → List Bool → Bool) (u : V → Bool → ℂ) (Oreal : V → Bool → ℝ) :
    (expectationTensorNetwork F sem u (fun v b ↦ (Oreal v b : ℂ))).contraction =
      ⟪weightedCspTensorNetworkState F sem u,
        diagHamiltonian (fun α ↦ ∏ v : V, Oreal v (α v))
          (weightedCspTensorNetworkState F sem u)⟫_ℂ := by
  let O : V → Bool → ℂ := fun v b ↦ (Oreal v b : ℂ)
  rw [TensorNetwork.contraction]
  -- Expand the product of sums over `b : Bool` at variable vertices into a sum over `α : V → Bool`.
  have hexpand :
      ∀ β : IncidenceEdge F → Bool × Bool,
        (∏ w : V ⊕ Fin F.length, (expectationTensorNetwork F sem u O).tensor w β) =
          ∑ α : V → Bool,
            (∏ v : V, O v (α v)) *
              starRingEnd ℂ (∏ w : V ⊕ Fin F.length,
                (weightedCspTensorNetwork F sem u α).tensor w (fun e ↦ (β e).1)) *
              (∏ w : V ⊕ Fin F.length,
                (weightedCspTensorNetwork F sem u α).tensor w (fun e ↦ (β e).2)) := by
    intro β
    rw [Fintype.prod_sum_type]
    simp only [expectationTensorNetwork]
    rw [Fintype.prod_sum]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [Fintype.prod_sum_type, Fintype.prod_sum_type, map_mul, map_prod, map_prod]
    dsimp only [weightedCspTensorNetwork]
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_mul_distrib]
    ring
  rw [Finset.sum_congr rfl fun β _ ↦ hexpand β]
  rw [Finset.sum_comm]
  rw [inner_diagHamiltonian, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  -- Split the sum over `β : E → Bool × Bool` into independent sums over `(β₁, β₂)`.
  let eProd : (IncidenceEdge F → Bool × Bool) ≃
      (IncidenceEdge F → Bool) × (IncidenceEdge F → Bool) :=
    { toFun := fun f ↦ (fun e ↦ (f e).1, fun e ↦ (f e).2)
      invFun := fun p e ↦ (p.1 e, p.2 e)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hsum_eq :
      (∑ x : IncidenceEdge F → Bool × Bool,
        (∏ v : V, O v (α v)) *
          starRingEnd ℂ (∏ w : V ⊕ Fin F.length,
            (weightedCspTensorNetwork F sem u α).tensor w (fun e ↦ (x e).1)) *
          (∏ w : V ⊕ Fin F.length,
            (weightedCspTensorNetwork F sem u α).tensor w (fun e ↦ (x e).2))) =
        ∑ p : (IncidenceEdge F → Bool) × (IncidenceEdge F → Bool),
          (∏ v : V, O v (α v)) *
            starRingEnd ℂ (∏ w : V ⊕ Fin F.length,
              (weightedCspTensorNetwork F sem u α).tensor w p.1) *
            (∏ w : V ⊕ Fin F.length,
              (weightedCspTensorNetwork F sem u α).tensor w p.2) :=
    Fintype.sum_equiv eProd _ _ fun _ ↦ rfl
  rw [hsum_eq]
  rw [Fintype.sum_prod_type]
  have hfact :
      (∑ β₁ : IncidenceEdge F → Bool, ∑ β₂ : IncidenceEdge F → Bool,
        (∏ v : V, O v (α v)) *
          starRingEnd ℂ (∏ w, (weightedCspTensorNetwork F sem u α).tensor w β₁) *
          (∏ w, (weightedCspTensorNetwork F sem u α).tensor w β₂)) =
        (∏ v : V, O v (α v)) *
          starRingEnd ℂ ((weightedCspTensorNetwork F sem u α).contraction) *
          (weightedCspTensorNetwork F sem u α).contraction := by
    simp only [TensorNetwork.contraction, map_sum, mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]
  rw [hfact, weightedCspTensorNetwork_contraction, weightedCspTensorNetworkState_apply_ofLp]
  split_ifs with hsat
  · have hnorm :
        starRingEnd ℂ (∏ v : V, u v (α v)) * (∏ v : V, u v (α v)) =
          ((‖∏ v : V, u v (α v)‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_comm, Complex.mul_conj']
      norm_cast
    rw [mul_assoc, hnorm, Complex.ofReal_mul, Complex.ofReal_prod]
  · simp

/-! ### Three-variable parity example (Eqs. 9–12, Fig. 1, `main.tex:142-151`) -/

/-- Parity constraint semantics for the Section 2.3 example: `x_1 + x_2 + x_3 mod 2 = 1`
(`main.tex:142`). -/
def threeVarParitySem : Unit → List Bool → Bool
  | (), bs => (bs.count true) % 2 == 1

/-- The three-variable, single-constraint CSP instance of Section 2.3 (`main.tex:142-151`). -/
def threeVarParityCSP : CSP Unit (Fin 3) :=
  [⟨(), [0, 1, 2]⟩]

/-- The single constraint index `c_1` in `threeVarParityCSP`. -/
def threeVarParityConstraint : Fin threeVarParityCSP.length :=
  ⟨0, by simp [threeVarParityCSP]⟩

/-- The virtual bond connecting variable `i : Fin 3` to constraint `c_1` in `threeVarParityCSP`. -/
def threeVarParityEdge (i : Fin 3) : IncidenceEdge threeVarParityCSP :=
  ⟨threeVarParityConstraint, ⟨i.1, by simp [threeVarParityCSP, threeVarParityConstraint]⟩⟩

/-- Verification of Eqs. (9)–(11) (`main.tex:145-147`): for each variable `i : Fin 3`, the copy
tensor `T^{[x_i]}` has `T_{00} = T_{11} = 1` and `T_{01} = T_{10} = 0`. -/
theorem threeVarParity_copyTensor_entries (i : Fin 3) (αv : Bool)
    (β : IncidenceEdge threeVarParityCSP → Bool) :
    copyTensor threeVarParityCSP i αv β =
      if β (threeVarParityEdge i) = αv then 1 else 0 := by
  simp only [copyTensor, weightedCopyTensor]
  have hiff :
      (∀ e : IncidenceEdge threeVarParityCSP, e.var = i → β e = αv) ↔
        β (threeVarParityEdge i) = αv := by
    constructor
    · intro h
      apply h
      fin_cases i <;> rfl
    · intro h e he
      rcases e with ⟨⟨c, hc⟩, ⟨p, hp⟩⟩
      have hc0 : c = 0 := by
        simp only [threeVarParityCSP, List.length_cons, List.length_nil, zero_add] at hc
        omega
      subst hc0
      have hp3 : p < 3 := by
        simpa [threeVarParityCSP] using hp
      have hpi : p = i.1 := by
        fin_cases i <;>
          (interval_cases p <;> simp_all [IncidenceEdge.var, threeVarParityCSP])
      have hedge :
          (⟨⟨0, hc⟩, ⟨p, hp⟩⟩ : IncidenceEdge threeVarParityCSP) = threeVarParityEdge i := by
        simp only [threeVarParityEdge, threeVarParityConstraint]
        congr 1
        exact Fin.ext hpi
      rw [hedge]
      exact h
  simp [hiff]

/-- Verification of Eq. (12) (`main.tex:148`): `R^{[c_1]}_{β_1 β_2 β_3} = 1` precisely on the four
odd-parity triples `(0,0,1), (0,1,0), (1,0,0), (1,1,1)` and `0` otherwise. -/
theorem threeVarParity_constraintTensor_entries
    (β : IncidenceEdge threeVarParityCSP → Bool) :
    let e0 := threeVarParityEdge 0
    let e1 := threeVarParityEdge 1
    let e2 := threeVarParityEdge 2
    constraintTensor threeVarParityCSP threeVarParitySem threeVarParityConstraint β =
      if (β e0, β e1, β e2) = (false, false, true) ∨
          (β e0, β e1, β e2) = (false, true, false) ∨
          (β e0, β e1, β e2) = (true, false, false) ∨
          (β e0, β e1, β e2) = (true, true, true)
      then 1 else 0 := by
  intro e0 e1 e2
  have hlist :
      (List.ofFn fun p : Fin (threeVarParityCSP.get threeVarParityConstraint).scope.length ↦
        β ⟨threeVarParityConstraint, p⟩) = [β e0, β e1, β e2] := by
    apply List.ext_getElem
    · simp [threeVarParityCSP, threeVarParityConstraint]
    · intro k hk1 hk2
      simp only [List.length_cons, List.length_nil] at hk2
      interval_cases k <;> rfl
  rw [constraintTensor, hlist]
  have hrel : (threeVarParityCSP.get threeVarParityConstraint).rel = () := rfl
  rw [hrel]
  cases h0 : β e0 <;> cases h1 : β e1 <;> cases h2 : β e2 <;>
    simp [threeVarParitySem]

/-- Exact contracted quantum state for the three-variable parity example (Fig. 1, `main.tex:151`):
`|Ψ⟩ = |001⟩ + |010⟩ + |100⟩ + |111⟩`. -/
theorem threeVarParity_state_eq :
    cspTensorNetworkState threeVarParityCSP threeVarParitySem =
      ket ![false, false, true] + ket ![false, true, false] +
        ket ![true, false, false] + ket ![true, true, true] := by
  ext α
  rw [cspTensorNetworkState_apply_ofLp]
  simp only [WithLp.ofLp_add, Pi.add_apply, ket_apply]
  have heval :
      threeVarParityCSP.eval threeVarParitySem α =
        ((List.count true [α 0, α 1, α 2]) % 2 == 1) := by
    simp [threeVarParityCSP, threeVarParitySem, CSP.eval, Constraint.eval]
  have heq : ∀ b0 b1 b2 : Bool,
      (α = ![b0, b1, b2]) ↔ (α 0 = b0 ∧ α 1 = b1 ∧ α 2 = b2) := by
    intro b0 b1 b2
    constructor
    · intro h; subst h; simp
    · rintro ⟨h0, h1, h2⟩
      funext i; fin_cases i <;> simp [h0, h1, h2]
  rw [heval]
  simp only [heq]
  cases h0 : α 0 <;> cases h1 : α 1 <;> cases h2 : α 2 <;> simp

end Papers.arxiv_2203_15246
