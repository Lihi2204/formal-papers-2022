module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rajni Dabas, Neelima Gupta, "Locating
   Charging Stations: Connected, Capacitated and Prize- Collecting", arXiv:2202.06262,
   https://arxiv.org/abs/2202.06262. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Papers.arxiv_2202_06262.ConCapPrize
public import Papers.arxiv_2202_06262.ConPFLLP
public import Papers.arxiv_2202_06262.Defs

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Logic.Equiv.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Topology.MetricSpace.Pseudo.Constructions

/-!
# Solving CPFL via Reduction to CFL (Section 5: Theorem 5 & ConCPFL Corollary)

Formalizes Section 5 (, Theorem 5 ) of Dabas and Gupta
(`arXiv:2202.06262`), reducing Capacitated Prize-Collecting Facility Location (`CPFL`) to
Capacitated Facility Location (`CFL`) with zero loss in approximation factor by introducing a
collocated unit-capacity dummy facility for each client whose opening cost equals the client's
penalty. Also derives the end-to-end `(2α + 2β)`-approximation corollary for `ConCPFL` by
composing Theorems 3, 4, and 5 (Section 3, line 731 & Table 2).

## Main definitions

- `Papers.arxiv_2202_06262.DummyLoc`: disjoint copy `orig v | dummy v` of the location space
  `V` carrying the induced pseudometric (`dist (orig j) (dummy j) = 0`).
- `Papers.arxiv_2202_06262.CPFLInstance.toCFLInstance`: Section 5 reduction adding collocated
  unit-capacity dummy facilities `i_j` with `f_{i_j} = p_j` and `u_{i_j} = 1`.
- `Papers.arxiv_2202_06262.cpflToCFLSol`: forward embedding of `CPFL` solutions into `CFL`.

## Main results

- `Papers.arxiv_2202_06262.cpflToCFLSol_isCFLFeasible`,
  `Papers.arxiv_2202_06262.cpflToCFLSol_cost`: exact cost-preserving forward reduction.
- `Papers.arxiv_2202_06262.exists_aligned_cflSol`: swap-normalization lemma (Section 5,
  line 824) ensuring every opened dummy facility `i_j` serves its collocated client `j` in at
  most `|𝒞|` swaps without increasing cost.
- `Papers.arxiv_2202_06262.thm_CPFL`: Theorem 5, converting any
  `β`-approximate `CFL` solution of `I.toCFLInstance` into a `β`-approximate `CPFL` solution of
  `I`.
- `Papers.arxiv_2202_06262.corollary_ConCPFL_of_ConFL_CFL`: end-to-end `(2α + 2β)`-factor
  approximation for `ConCPFL` composing Theorems 3, 4, and 5.
-/

public section

namespace Papers.arxiv_2202_06262

/-! ### Collocated dummy-facility location space -/

section DummySpace

/-- Extended location space `V ⊔ V` separating original locations `orig v` from collocated
dummy facility copies `dummy v` (Section 5, line 820). -/
inductive DummyLoc (V : Type*)
  /-- Original location in `V`. -/
  | orig (v : V)
  /-- Collocated dummy facility copy associated with a location in `V`. -/
  | dummy (v : V)
  deriving DecidableEq

/-- Projection forgetting whether a location is an original site or a collocated dummy copy. -/
def DummyLoc.proj {V : Type*} : DummyLoc V → V
  | .orig v => v
  | .dummy v => v

@[simp]
theorem DummyLoc.proj_orig {V : Type*} (v : V) : (DummyLoc.orig v).proj = v := by
  rfl

@[simp]
theorem DummyLoc.proj_dummy {V : Type*} (v : V) : (DummyLoc.dummy v).proj = v := by
  rfl

theorem DummyLoc.orig_injective {V : Type*} : Function.Injective (DummyLoc.orig (V := V)) := by
  intro a b h
  cases h
  rfl

theorem DummyLoc.dummy_injective {V : Type*} : Function.Injective (DummyLoc.dummy (V := V)) := by
  intro a b h
  cases h
  rfl

instance {V : Type*} [Fintype V] : Fintype (DummyLoc V) :=
  Fintype.ofEquiv (V ⊕ V)
    { toFun := Sum.elim DummyLoc.orig DummyLoc.dummy
      invFun := fun
        | .orig v => Sum.inl v
        | .dummy v => Sum.inr v
      left_inv := fun s => by cases s <;> rfl
      right_inv := fun d => by cases d <;> rfl }

instance {V : Type*} [PseudoMetricSpace V] : PseudoMetricSpace (DummyLoc V) :=
  PseudoMetricSpace.induced DummyLoc.proj inferInstance

@[simp]
theorem DummyLoc.dist_eq {V : Type*} [PseudoMetricSpace V] (a b : DummyLoc V) :
    dist a b = dist a.proj b.proj :=
  rfl

end DummySpace

/-! ### Construction of the reduced `CFL` instance (Section 5, line 820) -/

section ReductionDef

variable {V : Type*}

/-- Section 5 reduction `I_cpfl ↦ I_cfl`: preserves original facilities `ℱ` with their costs and
capacities, adds a collocated dummy facility `dummy j` for every client `j ∈ 𝒞` with opening cost
`p_j` and capacity `1`, and places clients at `orig j`. -/
noncomputable def CPFLInstance.toCFLInstance (I : CPFLInstance V) : CFLInstance (DummyLoc V) := by
  classical
  let origFacs : Finset (DummyLoc V) := I.facilities.map ⟨DummyLoc.orig, DummyLoc.orig_injective⟩
  let dummyFacs : Finset (DummyLoc V) := I.clients.map ⟨DummyLoc.dummy, DummyLoc.dummy_injective⟩
  exact
    { facilities := origFacs ∪ dummyFacs
      clients := I.clients.map ⟨DummyLoc.orig, DummyLoc.orig_injective⟩
      openCost := fun
        | .orig i => I.openCost i
        | .dummy j => I.penalty j
      openCost_nonneg := by
        intro x hx
        rcases Finset.mem_union.1 hx with h1 | h2
        · rcases Finset.mem_map.1 h1 with ⟨i, hi, rfl⟩
          exact I.openCost_nonneg i hi
        · rcases Finset.mem_map.1 h2 with ⟨j, hj, rfl⟩
          exact I.penalty_nonneg j hj
      capacity := fun
        | .orig i => I.capacity i
        | .dummy _ => 1 }

theorem mem_toCFLInstance_facilities_orig {I : CPFLInstance V} {i : V} :
    DummyLoc.orig i ∈ I.toCFLInstance.facilities ↔ i ∈ I.facilities := by
  classical
  unfold CPFLInstance.toCFLInstance
  simp

theorem mem_toCFLInstance_facilities_dummy {I : CPFLInstance V} {j : V} :
    DummyLoc.dummy j ∈ I.toCFLInstance.facilities ↔ j ∈ I.clients := by
  classical
  unfold CPFLInstance.toCFLInstance
  simp

theorem mem_toCFLInstance_clients_iff {I : CPFLInstance V} {x : DummyLoc V} :
    x ∈ I.toCFLInstance.clients ↔ ∃ j ∈ I.clients, x = DummyLoc.orig j := by
  classical
  unfold CPFLInstance.toCFLInstance
  simp [eq_comm]

theorem toCFLInstance_openCost_orig (I : CPFLInstance V) (i : V) :
    I.toCFLInstance.openCost (DummyLoc.orig i) = I.openCost i := by
  classical
  unfold CPFLInstance.toCFLInstance
  rfl

theorem toCFLInstance_openCost_dummy (I : CPFLInstance V) (j : V) :
    I.toCFLInstance.openCost (DummyLoc.dummy j) = I.penalty j := by
  classical
  unfold CPFLInstance.toCFLInstance
  rfl

theorem toCFLInstance_capacity_orig (I : CPFLInstance V) (i : V) :
    I.toCFLInstance.capacity (DummyLoc.orig i) = I.capacity i := by
  classical
  unfold CPFLInstance.toCFLInstance
  rfl

theorem toCFLInstance_capacity_dummy (I : CPFLInstance V) (j : V) :
    I.toCFLInstance.capacity (DummyLoc.dummy j) = 1 := by
  classical
  unfold CPFLInstance.toCFLInstance
  rfl

/-! ### Forward reduction: `CPFL` solution → `CFL` solution -/

/-- Map a `CPFL` solution `S` on `I` to a `CFL` solution on `I.toCFLInstance`: open every true
facility in `S.opened` and every dummy facility `dummy j` for `j ∈ S.penaltyClients`, assigning
penalty clients to their own collocated dummy facility and served clients to their assigned true
facility. -/
noncomputable def cpflToCFLSol (S : PFLSolution V) : FLSolution (DummyLoc V) := by
  classical
  exact
    { opened := S.opened.map ⟨DummyLoc.orig, DummyLoc.orig_injective⟩ ∪
        S.penaltyClients.map ⟨DummyLoc.dummy, DummyLoc.dummy_injective⟩
      assign := fun
        | .orig j => if j ∈ S.penaltyClients then DummyLoc.dummy j else DummyLoc.orig (S.assign j)
        | .dummy j => DummyLoc.dummy j }

/-- Forward feasibility preservation: any exact feasible `CPFL` solution maps to an exact
feasible `CFL` solution of `I.toCFLInstance`. -/
theorem cpflToCFLSol_isCFLFeasible {I : CPFLInstance V} {S : PFLSolution V}
    (hS : S.IsCPFLFeasible I) : (cpflToCFLSol S).IsCFLFeasible I.toCFLInstance := by
  classical
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro x hx
    unfold cpflToCFLSol at hx
    rcases Finset.mem_union.1 hx with h1 | h2
    · rcases Finset.mem_map.1 h1 with ⟨i, hi, rfl⟩
      exact mem_toCFLInstance_facilities_orig.2 (hS.toPFL.opened_subset hi)
    · rcases Finset.mem_map.1 h2 with ⟨j, hj, rfl⟩
      exact mem_toCFLInstance_facilities_dummy.2 (hS.toPFL.penalty_subset hj)
  · intro x hx
    rcases mem_toCFLInstance_clients_iff.1 hx with ⟨j, hj, rfl⟩
    unfold cpflToCFLSol
    dsimp only
    by_cases hjP : j ∈ S.penaltyClients
    · simp only [hjP, ↓reduceIte]
      exact Finset.mem_union_right _ (Finset.mem_map.2 ⟨j, hjP, rfl⟩)
    · simp only [hjP, ↓reduceIte]
      exact Finset.mem_union_left _
        (Finset.mem_map.2 ⟨S.assign j, hS.toPFL.assign_mem j hj hjP, rfl⟩)
  · intro f hf
    unfold cpflToCFLSol at hf
    rcases Finset.mem_union.1 hf with h1 | h2
    · rcases Finset.mem_map.1 h1 with ⟨i, hi, rfl⟩
      dsimp only [Function.Embedding.coeFn_mk]
      rw [toCFLInstance_capacity_orig, one_mul]
      have hload : clientLoad I.toCFLInstance.clients (cpflToCFLSol S).assign (DummyLoc.orig i) =
          clientLoad (servedClients I.clients S.penaltyClients) S.assign i := by
        rw [clientLoad_eq, clientLoad_eq]
        apply Finset.card_bij (fun x _ => x.proj)
        · intro x hx
          rcases Finset.mem_filter.1 hx with ⟨hxC, hxA⟩
          rcases mem_toCFLInstance_clients_iff.1 hxC with ⟨j, hj, rfl⟩
          unfold cpflToCFLSol at hxA
          dsimp only at hxA
          by_cases hjP : j ∈ S.penaltyClients
          · simp [hjP] at hxA
          · simp only [hjP, ↓reduceIte, DummyLoc.orig.injEq] at hxA
            exact Finset.mem_filter.2 ⟨mem_servedClients_iff.2 ⟨hj, hjP⟩, hxA⟩
        · intro x₁ hx₁ x₂ hx₂ heq
          rcases mem_toCFLInstance_clients_iff.1 (Finset.mem_filter.1 hx₁).1 with ⟨j₁, _, rfl⟩
          rcases mem_toCFLInstance_clients_iff.1 (Finset.mem_filter.1 hx₂).1 with ⟨j₂, _, rfl⟩
          simpa using congrArg DummyLoc.orig heq
        · intro j hj
          rcases Finset.mem_filter.1 hj with ⟨hjServ, hjA⟩
          obtain ⟨hjC, hjP⟩ := mem_servedClients_iff.1 hjServ
          refine ⟨DummyLoc.orig j, Finset.mem_filter.2
            ⟨mem_toCFLInstance_clients_iff.2 ⟨j, hjC, rfl⟩, ?_⟩, rfl⟩
          unfold cpflToCFLSol
          simp [hjP, hjA]
      rw [hload]
      simpa using hS.cap_le i hi
    · rcases Finset.mem_map.1 h2 with ⟨j, hjP, rfl⟩
      dsimp only [Function.Embedding.coeFn_mk]
      rw [toCFLInstance_capacity_dummy, one_mul]
      have hload : clientLoad I.toCFLInstance.clients (cpflToCFLSol S).assign (DummyLoc.dummy j) ≤
          1 := by
        rw [clientLoad_eq]
        have hsub : (I.toCFLInstance.clients.filter fun x =>
            (cpflToCFLSol S).assign x = DummyLoc.dummy j) ⊆ {DummyLoc.orig j} := by
          intro x hx
          rcases Finset.mem_filter.1 hx with ⟨hxC, hxA⟩
          rcases mem_toCFLInstance_clients_iff.1 hxC with ⟨k, _, rfl⟩
          unfold cpflToCFLSol at hxA
          dsimp only at hxA
          by_cases hkP : k ∈ S.penaltyClients
          · simp only [hkP, ↓reduceIte, DummyLoc.dummy.injEq] at hxA
            simp [hxA]
          · simp [hkP] at hxA
        exact (Finset.card_le_card hsub).trans (by simp)
      exact_mod_cast hload

/-- Exact cost preservation of the forward reduction:
`Cost_{I_cfl}(cpflToCFLSol S) = Cost_{I_cpfl}(S)`. -/
theorem cpflToCFLSol_cost [PseudoMetricSpace V] (I : CPFLInstance V) (S : PFLSolution V) :
    (cpflToCFLSol S).cost I.toCFLInstance.toFLInstance = S.cost I.toPFLInstance := by
  classical
  rw [FLSolution.cost_eq, PFLSolution.cost_eq, facilityCost_eq, facilityCost_eq,
    serviceCost_eq, serviceCost_eq, penaltyCost_eq]
  -- Step 1: Facility opening cost splits into true facilities plus dummy (= penalty) facilities.
  have hdisj : Disjoint (S.opened.map ⟨DummyLoc.orig, DummyLoc.orig_injective⟩)
      (S.penaltyClients.map ⟨DummyLoc.dummy, DummyLoc.dummy_injective⟩) := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    rcases Finset.mem_map.1 h1 with ⟨i, _, rfl⟩
    rcases Finset.mem_map.1 h2 with ⟨j, _, heq⟩
    simp at heq
  have hfac : (∑ f ∈ (cpflToCFLSol S).opened, I.toCFLInstance.toFLInstance.openCost f) =
      (∑ i ∈ S.opened, I.openCost i) + ∑ j ∈ S.penaltyClients, I.penalty j := by
    change (∑ f ∈ (S.opened.map ⟨DummyLoc.orig, DummyLoc.orig_injective⟩ ∪
        S.penaltyClients.map ⟨DummyLoc.dummy, DummyLoc.dummy_injective⟩),
        I.toCFLInstance.openCost f) = _
    rw [Finset.sum_union hdisj, Finset.sum_map, Finset.sum_map]
    simp only [Function.Embedding.coeFn_mk]
    rw [Finset.sum_congr rfl fun i _ => toCFLInstance_openCost_orig I i,
      Finset.sum_congr rfl fun j _ => toCFLInstance_openCost_dummy I j]
  -- Step 2: Service cost equals the service cost on `servedClients` (dummy clients have dist 0).
  have hserv : (∑ x ∈ I.toCFLInstance.toFLInstance.clients, dist ((cpflToCFLSol S).assign x) x) =
      ∑ j ∈ servedClients I.clients S.penaltyClients, dist (S.assign j) j := by
    have hcli : I.toCFLInstance.toFLInstance.clients =
        I.clients.map ⟨DummyLoc.orig, DummyLoc.orig_injective⟩ := by
      unfold CPFLInstance.toCFLInstance
      rfl
    rw [hcli, Finset.sum_map]
    simp only [Function.Embedding.coeFn_mk]
    have hsplit : (∑ j ∈ I.clients,
        dist ((cpflToCFLSol S).assign (DummyLoc.orig j)) (DummyLoc.orig j)) =
        ∑ j ∈ I.clients, if j ∈ S.penaltyClients then 0 else dist (S.assign j) j := by
      apply Finset.sum_congr rfl
      intro j _
      unfold cpflToCFLSol
      dsimp only
      by_cases hjP : j ∈ S.penaltyClients
      · simp [hjP]
      · simp [hjP]
    rw [hsplit]
    have hpart := Finset.sum_filter_add_sum_filter_not I.clients (· ∈ S.penaltyClients)
      (fun j => if j ∈ S.penaltyClients then (0 : ℝ) else dist (S.assign j) j)
    have h1 : (∑ j ∈ I.clients.filter (· ∈ S.penaltyClients),
        if j ∈ S.penaltyClients then (0 : ℝ) else dist (S.assign j) j) = 0 := by
      apply Finset.sum_eq_zero
      intro j hj
      simp [(Finset.mem_filter.1 hj).2]
    have h2 : (∑ j ∈ I.clients.filter (fun j => j ∉ S.penaltyClients),
        if j ∈ S.penaltyClients then (0 : ℝ) else dist (S.assign j) j) =
        ∑ j ∈ servedClients I.clients S.penaltyClients, dist (S.assign j) j := by
      have hset : I.clients.filter (fun j => j ∉ S.penaltyClients) =
          servedClients I.clients S.penaltyClients := by
        ext j
        simp [mem_servedClients_iff]
      rw [hset]
      apply Finset.sum_congr rfl
      intro j hj
      simp [(mem_servedClients_iff.1 hj).2]
    linarith
  linarith

end ReductionDef

/-! ### Backward swap normalization & extraction (Section 5, line 824) -/

section SwapAndTheorem5

variable {V : Type*}

/-- Number of clients `j ∈ 𝒞` whose collocated dummy facility `dummy j` is opened in `S` yet `j`
is not assigned to `dummy j`. -/
private noncomputable def misalignedDummy (I : CPFLInstance V) (S : FLSolution (DummyLoc V)) :
    Finset V := by
  classical
  exact I.clients.filter fun j =>
    DummyLoc.dummy j ∈ S.opened ∧ S.assign (DummyLoc.orig j) ≠ DummyLoc.dummy j

private lemma mem_misalignedDummy_iff {I : CPFLInstance V} {S : FLSolution (DummyLoc V)} {j : V} :
    j ∈ misalignedDummy I S ↔
      j ∈ I.clients ∧ DummyLoc.dummy j ∈ S.opened ∧
        S.assign (DummyLoc.orig j) ≠ DummyLoc.dummy j := by
  classical
  simp [misalignedDummy]

/-- One swap step (Section 5, line 824): if some opened dummy facility `dummy j` does not serve
its own collocated client `orig j`, reassigning `orig j ↦ dummy j` (and swapping any client `j'`
formerly served by `dummy j` to `S.assign (orig j)`) preserves exact `CFL` feasibility, does not
increase cost (by the triangle inequality), and strictly decreases `(misalignedDummy I S).card`. -/
private lemma swapDummyStep [PseudoMetricSpace V] {I : CPFLInstance V}
    {S : FLSolution (DummyLoc V)} (hS : S.IsCFLFeasible I.toCFLInstance)
    (hne : (misalignedDummy I S).Nonempty) :
    ∃ S' : FLSolution (DummyLoc V),
      S'.opened = S.opened ∧
      S'.IsCFLFeasible I.toCFLInstance ∧
      S'.cost I.toCFLInstance.toFLInstance ≤ S.cost I.toCFLInstance.toFLInstance ∧
      (misalignedDummy I S').card < (misalignedDummy I S).card := by
  classical
  obtain ⟨j, hjMis⟩ := hne
  obtain ⟨hjC, hjOpen, hjNe⟩ := mem_misalignedDummy_iff.1 hjMis
  set i' := S.assign (DummyLoc.orig j)
  have hi'_open : i' ∈ S.opened :=
    hS.toFL.assign_mem (DummyLoc.orig j) (mem_toCFLInstance_clients_iff.2 ⟨j, hjC, rfl⟩)
  let servDummy := I.clients.filter fun k => S.assign (DummyLoc.orig k) = DummyLoc.dummy j
  by_cases hserv : servDummy.Nonempty
  · -- Subcase B: Some client `j' ≠ j` is served by `dummy j`. Swap assignments of `orig j` and
    -- `orig j'` via the transposition `Equiv.swap (orig j) (orig j')`.
    obtain ⟨j', hj'Mem⟩ := hserv
    obtain ⟨hj'C, hj'Assign⟩ := Finset.mem_filter.1 hj'Mem
    have hjj' : j ≠ j' := by
      rintro rfl
      exact hjNe hj'Assign
    let τ : Equiv.Perm (DummyLoc V) := Equiv.swap (DummyLoc.orig j) (DummyLoc.orig j')
    let S' : FLSolution (DummyLoc V) :=
      { opened := S.opened
        assign := fun x => S.assign (τ x) }
    have hτ_clients : ∀ x, x ∈ I.toCFLInstance.clients → τ x ∈ I.toCFLInstance.clients := by
      intro x hx
      by_cases h1 : x = DummyLoc.orig j
      · subst h1
        have : τ (DummyLoc.orig j) = DummyLoc.orig j' := Equiv.swap_apply_left _ _
        rw [this]
        exact mem_toCFLInstance_clients_iff.2 ⟨j', hj'C, rfl⟩
      · by_cases h2 : x = DummyLoc.orig j'
        · subst h2
          have : τ (DummyLoc.orig j') = DummyLoc.orig j := Equiv.swap_apply_right _ _
          rw [this]
          exact mem_toCFLInstance_clients_iff.2 ⟨j, hjC, rfl⟩
        · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
          exact hx
    have hS'_feas : S'.IsCFLFeasible I.toCFLInstance := by
      refine ⟨⟨hS.toFL.opened_subset, ?_⟩, ?_⟩
      · intro x hx
        exact hS.toFL.assign_mem (τ x) (hτ_clients x hx)
      · intro f hf
        -- Transposing two clients preserves the exact load of every facility `f`.
        have hload : clientLoad I.toCFLInstance.clients S'.assign f =
            clientLoad I.toCFLInstance.clients S.assign f := by
          rw [clientLoad_eq, clientLoad_eq]
          apply Finset.card_bij (fun x _ => τ x)
          · intro x hx
            rcases Finset.mem_filter.1 hx with ⟨hxC, hxA⟩
            exact Finset.mem_filter.2 ⟨hτ_clients x hxC, hxA⟩
          · intro x₁ _ x₂ _ heq
            exact τ.injective heq
          · intro y hy
            rcases Finset.mem_filter.1 hy with ⟨hyC, hyA⟩
            refine ⟨τ y, Finset.mem_filter.2 ⟨hτ_clients y hyC, ?_⟩, ?_⟩
            · change S.assign (τ (τ y)) = f
              simpa [τ] using hyA
            · simp [τ]
        rw [hload]
        exact hS.cap_le f hf
    -- Cost bound: only terms at `orig j` and `orig j'` change; apply triangle inequality.
    have hS'_cost : S'.cost I.toCFLInstance.toFLInstance ≤ S.cost I.toCFLInstance.toFLInstance := by
      rw [FLSolution.cost_eq, FLSolution.cost_eq, serviceCost_eq, serviceCost_eq]
      dsimp only [S']
      have horig_ne : DummyLoc.orig j ≠ DummyLoc.orig j' := fun h =>
        hjj' (DummyLoc.orig_injective h)
      have hpair_sub : ({DummyLoc.orig j, DummyLoc.orig j'} : Finset (DummyLoc V)) ⊆
          I.toCFLInstance.toFLInstance.clients := by
        intro x hx
        rcases Finset.mem_insert.1 hx with rfl | hx'
        · exact mem_toCFLInstance_clients_iff.2 ⟨j, hjC, rfl⟩
        · rcases Finset.mem_singleton.1 hx' with rfl
          exact mem_toCFLInstance_clients_iff.2 ⟨j', hj'C, rfl⟩
      have hsplit1 := (Finset.sum_sdiff hpair_sub (f := fun x => dist (S.assign (τ x)) x)).symm
      have hsplit2 := (Finset.sum_sdiff hpair_sub (f := fun x => dist (S.assign x) x)).symm
      have hrest : (∑ x ∈ I.toCFLInstance.toFLInstance.clients \
          {DummyLoc.orig j, DummyLoc.orig j'}, dist (S.assign (τ x)) x) =
          ∑ x ∈ I.toCFLInstance.toFLInstance.clients \
          {DummyLoc.orig j, DummyLoc.orig j'}, dist (S.assign x) x := by
        apply Finset.sum_congr rfl
        intro x hx
        have hnot := (Finset.mem_sdiff.1 hx).2
        have hx1 : x ≠ DummyLoc.orig j := fun h => hnot (Finset.mem_insert.2 (Or.inl h))
        have hx2 : x ≠ DummyLoc.orig j' := fun h =>
          hnot (Finset.mem_insert.2 (Or.inr (Finset.mem_singleton.2 h)))
        rw [Equiv.swap_apply_of_ne_of_ne hx1 hx2]
      have hpair_le :
          (∑ x ∈ ({DummyLoc.orig j, DummyLoc.orig j'} : Finset (DummyLoc V)),
            dist (S.assign (τ x)) x) ≤
          ∑ x ∈ ({DummyLoc.orig j, DummyLoc.orig j'} : Finset (DummyLoc V)),
            dist (S.assign x) x := by
        rw [Finset.sum_pair horig_ne, Finset.sum_pair horig_ne]
        have hτ1 : τ (DummyLoc.orig j) = DummyLoc.orig j' := Equiv.swap_apply_left _ _
        have hτ2 : τ (DummyLoc.orig j') = DummyLoc.orig j := Equiv.swap_apply_right _ _
        rw [hτ1, hτ2, hj'Assign]
        simp only [DummyLoc.dist_eq, DummyLoc.proj_dummy, DummyLoc.proj_orig, dist_self, zero_add]
        exact dist_triangle (S.assign (DummyLoc.orig j)).proj j j'
      linarith
    -- Misaligned set strictly shrinks because `j` leaves and `j'` was already misaligned if open.
    have hcard_lt : (misalignedDummy I S').card < (misalignedDummy I S).card := by
      have hsub : misalignedDummy I S' ⊆ (misalignedDummy I S).erase j := by
        intro k hk
        obtain ⟨hkC, hkOpen, hkNe⟩ := mem_misalignedDummy_iff.1 hk
        refine Finset.mem_erase.2 ⟨?_, mem_misalignedDummy_iff.2 ⟨hkC, hkOpen, ?_⟩⟩
        · intro hkj
          subst hkj
          apply hkNe
          change S.assign (τ (DummyLoc.orig k)) = DummyLoc.dummy k
          rw [show τ (DummyLoc.orig k) = DummyLoc.orig j' from Equiv.swap_apply_left _ _,
            hj'Assign]
        · by_cases hkj' : k = j'
          · subst hkj'
            rw [hj'Assign]
            intro hEq
            exact hjj' (DummyLoc.dummy_injective hEq)
          · have hkj : k ≠ j := by
              intro hEq
              subst hEq
              apply hkNe
              change S.assign (τ (DummyLoc.orig k)) = DummyLoc.dummy k
              rw [show τ (DummyLoc.orig k) = DummyLoc.orig j' from Equiv.swap_apply_left _ _,
                hj'Assign]
            have hτk : τ (DummyLoc.orig k) = DummyLoc.orig k :=
              Equiv.swap_apply_of_ne_of_ne (fun h => hkj (DummyLoc.orig_injective h))
                (fun h => hkj' (DummyLoc.orig_injective h))
            simpa [S', hτk] using hkNe
      exact (Finset.card_le_card hsub).trans_lt (Finset.card_erase_lt_of_mem hjMis)
    exact ⟨S', rfl, hS'_feas, hS'_cost, hcard_lt⟩
  · -- Subcase A: No client is assigned to `dummy j`; directly reassign `orig j ↦ dummy j`.
    have hnone : ∀ k ∈ I.clients, S.assign (DummyLoc.orig k) ≠ DummyLoc.dummy j := by
      intro k hk hEq
      exact hserv ⟨k, Finset.mem_filter.2 ⟨hk, hEq⟩⟩
    let S' : FLSolution (DummyLoc V) :=
      { opened := S.opened
        assign := fun x => if x = DummyLoc.orig j then DummyLoc.dummy j else S.assign x }
    have hS'_feas : S'.IsCFLFeasible I.toCFLInstance := by
      refine ⟨⟨hS.toFL.opened_subset, ?_⟩, ?_⟩
      · intro x hx
        dsimp [S']
        split_ifs
        · exact hjOpen
        · exact hS.toFL.assign_mem x hx
      · intro f hf
        by_cases hfj : f = DummyLoc.dummy j
        · subst hfj
          rw [toCFLInstance_capacity_dummy, one_mul]
          have hload : clientLoad I.toCFLInstance.clients S'.assign (DummyLoc.dummy j) ≤ 1 := by
            rw [clientLoad_eq]
            have hsub : (I.toCFLInstance.clients.filter fun x =>
                S'.assign x = DummyLoc.dummy j) ⊆ {DummyLoc.orig j} := by
              intro x hx
              rcases Finset.mem_filter.1 hx with ⟨hxC, hxA⟩
              rcases mem_toCFLInstance_clients_iff.1 hxC with ⟨k, hkC, rfl⟩
              dsimp [S'] at hxA
              by_cases hkj : DummyLoc.orig k = DummyLoc.orig j
              · simp [hkj]
              · simp only [hkj, ↓reduceIte] at hxA
                exact False.elim (hnone k hkC hxA)
            exact (Finset.card_le_card hsub).trans (by simp)
          exact_mod_cast hload
        · have hload : clientLoad I.toCFLInstance.clients S'.assign f ≤
              clientLoad I.toCFLInstance.clients S.assign f := by
            rw [clientLoad_eq, clientLoad_eq]
            apply Finset.card_le_card
            intro x hx
            rcases Finset.mem_filter.1 hx with ⟨hxC, hxA⟩
            dsimp [S'] at hxA
            by_cases hxj : x = DummyLoc.orig j
            · simp only [hxj, ↓reduceIte] at hxA
              exact False.elim (hfj hxA.symm)
            · simp only [hxj, ↓reduceIte] at hxA
              exact Finset.mem_filter.2 ⟨hxC, hxA⟩
          exact le_trans (by exact_mod_cast hload) (hS.cap_le f hf)
    have hS'_cost : S'.cost I.toCFLInstance.toFLInstance ≤ S.cost I.toCFLInstance.toFLInstance := by
      rw [FLSolution.cost_eq, FLSolution.cost_eq, serviceCost_eq, serviceCost_eq]
      dsimp only [S']
      have hserv_le : (∑ x ∈ I.toCFLInstance.toFLInstance.clients,
          dist (if x = DummyLoc.orig j then DummyLoc.dummy j else S.assign x) x) ≤
          ∑ x ∈ I.toCFLInstance.toFLInstance.clients, dist (S.assign x) x := by
        apply Finset.sum_le_sum
        intro x _
        split_ifs with hxj
        · subst hxj
          simp only [DummyLoc.dist_eq, DummyLoc.proj_dummy, DummyLoc.proj_orig, dist_self]
          exact dist_nonneg
        · exact le_rfl
      linarith
    have hcard_lt : (misalignedDummy I S').card < (misalignedDummy I S).card := by
      have hsub : misalignedDummy I S' ⊆ (misalignedDummy I S).erase j := by
        intro k hk
        obtain ⟨hkC, hkOpen, hkNe⟩ := mem_misalignedDummy_iff.1 hk
        have hkj : k ≠ j := by
          rintro rfl
          exact hkNe (by simp [S'])
        refine Finset.mem_erase.2 ⟨hkj, mem_misalignedDummy_iff.2 ⟨hkC, hkOpen, ?_⟩⟩
        have hne_orig : DummyLoc.orig k ≠ DummyLoc.orig j := fun h =>
          hkj (DummyLoc.orig_injective h)
        simpa [S', hne_orig] using hkNe
      exact (Finset.card_le_card hsub).trans_lt (Finset.card_erase_lt_of_mem hjMis)
    exact ⟨S', rfl, hS'_feas, hS'_cost, hcard_lt⟩

/-- **Swap-normalization lemma (Section 5, line 824)**: every exact feasible `CFL` solution `S`
of `I.toCFLInstance` can be normalized (in at most `|𝒞|` swaps) to an exact feasible `CFL`
solution `S'` of cost `≤ Cost(S)` such that every opened dummy facility `dummy j` serves its own
collocated client `orig j`. -/
theorem exists_aligned_cflSol [PseudoMetricSpace V] (I : CPFLInstance V)
    (S : FLSolution (DummyLoc V)) (hS : S.IsCFLFeasible I.toCFLInstance) :
    ∃ S' : FLSolution (DummyLoc V),
      S'.IsCFLFeasible I.toCFLInstance ∧
      S'.cost I.toCFLInstance.toFLInstance ≤ S.cost I.toCFLInstance.toFLInstance ∧
      ∀ j ∈ I.clients, DummyLoc.dummy j ∈ S'.opened →
        S'.assign (DummyLoc.orig j) = DummyLoc.dummy j := by
  have hind : ∀ n : ℕ, ∀ T : FLSolution (DummyLoc V),
      T.IsCFLFeasible I.toCFLInstance → (misalignedDummy I T).card ≤ n →
      ∃ S' : FLSolution (DummyLoc V),
        S'.IsCFLFeasible I.toCFLInstance ∧
        S'.cost I.toCFLInstance.toFLInstance ≤ T.cost I.toCFLInstance.toFLInstance ∧
        ∀ j ∈ I.clients, DummyLoc.dummy j ∈ S'.opened →
          S'.assign (DummyLoc.orig j) = DummyLoc.dummy j := by
    intro n
    induction n with
    | zero =>
      intro T hT hcard
      refine ⟨T, hT, le_rfl, ?_⟩
      intro j hjC hjOpen
      by_contra hne
      have hmem : j ∈ misalignedDummy I T := mem_misalignedDummy_iff.2 ⟨hjC, hjOpen, hne⟩
      have hpos : 0 < (misalignedDummy I T).card := Finset.card_pos.2 ⟨j, hmem⟩
      omega
    | succ n ih =>
      intro T hT hcard
      by_cases hne : (misalignedDummy I T).Nonempty
      · obtain ⟨T₁, _, hT₁_feas, hT₁_cost, hlt⟩ := swapDummyStep hT hne
        obtain ⟨S', hS'_feas, hS'_cost, hS'_align⟩ := ih T₁ hT₁_feas (by omega)
        exact ⟨S', hS'_feas, hS'_cost.trans hT₁_cost, hS'_align⟩
      · refine ⟨T, hT, le_rfl, ?_⟩
        intro j hjC hjOpen
        by_contra hne_assign
        exact hne ⟨j, mem_misalignedDummy_iff.2 ⟨hjC, hjOpen, hne_assign⟩⟩
  exact hind (misalignedDummy I S).card S hS le_rfl

/-- Extract a `CPFL` solution on `I` from an aligned `CFL` solution `S'` of `I.toCFLInstance`
(Section 5, line 824): open every true facility `i` with `orig i ∈ S'.opened`, pay penalty for
every client `j` with `dummy j ∈ S'.opened`, and assign each remaining client `j` to
`(S'.assign (orig j)).proj`. -/
private noncomputable def extractCPFLSol (I : CPFLInstance V) (S' : FLSolution (DummyLoc V)) :
    PFLSolution V := by
  classical
  exact
    { opened := I.facilities.filter fun i => DummyLoc.orig i ∈ S'.opened
      penaltyClients := I.clients.filter fun j => DummyLoc.dummy j ∈ S'.opened
      assign := fun j => (S'.assign (DummyLoc.orig j)).proj }

/-- Extracting a `CPFL` solution from an aligned exact `CFL` solution preserves exact capacities
and has cost at most `S'.cost`. -/
private lemma extractCPFLSol_feasible_and_cost [PseudoMetricSpace V] {I : CPFLInstance V}
    {S' : FLSolution (DummyLoc V)} (hS' : S'.IsCFLFeasible I.toCFLInstance)
    (halign : ∀ j ∈ I.clients, DummyLoc.dummy j ∈ S'.opened →
      S'.assign (DummyLoc.orig j) = DummyLoc.dummy j) :
    (extractCPFLSol I S').IsCPFLFeasible I ∧
      (extractCPFLSol I S').cost I.toPFLInstance ≤ S'.cost I.toCFLInstance.toFLInstance := by
  classical
  set P := extractCPFLSol I S'
  -- Key property: every non-penalty client `j` is assigned by `S'` to a TRUE facility `orig i`.
  have hserved_orig : ∀ j ∈ I.clients, j ∉ P.penaltyClients →
      ∃ i ∈ P.opened, S'.assign (DummyLoc.orig j) = DummyLoc.orig i := by
    intro j hjC hjNotPen
    have hmem_open : S'.assign (DummyLoc.orig j) ∈ S'.opened :=
      hS'.toFL.assign_mem (DummyLoc.orig j) (mem_toCFLInstance_clients_iff.2 ⟨j, hjC, rfl⟩)
    cases hval : S'.assign (DummyLoc.orig j) with
    | orig i =>
      have hiF : i ∈ I.facilities :=
        mem_toCFLInstance_facilities_orig.1 (hS'.toFL.opened_subset (hval ▸ hmem_open))
      exact ⟨i, Finset.mem_filter.2 ⟨hiF, hval ▸ hmem_open⟩, rfl⟩
    | dummy k =>
      exfalso
      have hkOpen : DummyLoc.dummy k ∈ S'.opened := hval ▸ hmem_open
      have hkC : k ∈ I.clients :=
        mem_toCFLInstance_facilities_dummy.1 (hS'.toFL.opened_subset hkOpen)
      have hjk : j ≠ k := by
        rintro rfl
        exact hjNotPen (Finset.mem_filter.2 ⟨hjC, hkOpen⟩)
      have hkAssign : S'.assign (DummyLoc.orig k) = DummyLoc.dummy k := halign k hkC hkOpen
      have hcap := hS'.cap_le (DummyLoc.dummy k) hkOpen
      rw [toCFLInstance_capacity_dummy, one_mul] at hcap
      have hpair : ({DummyLoc.orig j, DummyLoc.orig k} : Finset (DummyLoc V)) ⊆
          I.toCFLInstance.clients.filter fun x => S'.assign x = DummyLoc.dummy k := by
        intro x hx
        rcases Finset.mem_insert.1 hx with rfl | hx'
        · exact Finset.mem_filter.2 ⟨mem_toCFLInstance_clients_iff.2 ⟨j, hjC, rfl⟩, hval⟩
        · rcases Finset.mem_singleton.1 hx' with rfl
          exact Finset.mem_filter.2 ⟨mem_toCFLInstance_clients_iff.2 ⟨k, hkC, rfl⟩, hkAssign⟩
      have hcard2 : 2 ≤ clientLoad I.toCFLInstance.clients S'.assign (DummyLoc.dummy k) := by
        rw [clientLoad_eq]
        have h2 : ({DummyLoc.orig j, DummyLoc.orig k} : Finset (DummyLoc V)).card = 2 :=
          Finset.card_pair (fun h => hjk (DummyLoc.orig_injective h))
        exact h2 ▸ Finset.card_le_card hpair
      have hcap_nat : clientLoad I.toCFLInstance.clients S'.assign (DummyLoc.dummy k) ≤ 1 := by
        exact_mod_cast hcap
      omega
  have hP_feas : P.IsCPFLFeasible I := by
    refine ⟨⟨Finset.filter_subset _ _, Finset.filter_subset _ _, ?_⟩, ?_⟩
    · intro j hjC hjNotPen
      obtain ⟨i, hiOpen, hiEq⟩ := hserved_orig j hjC hjNotPen
      have hassign : P.assign j = i := by simp [P, extractCPFLSol, hiEq]
      rwa [hassign]
    · intro i hiOpen
      have hiOrig : DummyLoc.orig i ∈ S'.opened := (Finset.mem_filter.1 hiOpen).2
      have hload : clientLoad (servedClients I.clients P.penaltyClients) P.assign i ≤
          clientLoad I.toCFLInstance.clients S'.assign (DummyLoc.orig i) := by
        rw [clientLoad_eq, clientLoad_eq]
        apply Finset.card_le_card_of_injOn DummyLoc.orig
        · intro j hj
          rcases Finset.mem_filter.1 hj with ⟨hjServ, hjA⟩
          obtain ⟨hjC, hjNotPen⟩ := mem_servedClients_iff.1 hjServ
          obtain ⟨i', _, hi'Eq⟩ := hserved_orig j hjC hjNotPen
          have hii' : i' = i := by
            have : P.assign j = i' := by simp [P, extractCPFLSol, hi'Eq]
            exact this.symm.trans hjA
          subst hii'
          exact Finset.mem_filter.2 ⟨mem_toCFLInstance_clients_iff.2 ⟨j, hjC, rfl⟩, hi'Eq⟩
        · intro a _ b _ h; exact DummyLoc.orig_injective h
      have hcap := hS'.cap_le (DummyLoc.orig i) hiOrig
      rw [toCFLInstance_capacity_orig] at hcap
      exact le_trans (by exact_mod_cast hload) hcap
  -- Cost bound: `P.cost ≤ S'.cost`.
  have hP_cost : P.cost I.toPFLInstance ≤ S'.cost I.toCFLInstance.toFLInstance := by
    rw [PFLSolution.cost_eq, FLSolution.cost_eq, facilityCost_eq, facilityCost_eq,
      serviceCost_eq, serviceCost_eq, penaltyCost_eq]
    -- Partition `S'.opened` into true facilities (`P.opened`) and dummy ones (`P.penaltyClients`).
    have hopen_eq : S'.opened =
        P.opened.map ⟨DummyLoc.orig, DummyLoc.orig_injective⟩ ∪
        P.penaltyClients.map ⟨DummyLoc.dummy, DummyLoc.dummy_injective⟩ := by
      ext x
      simp only [Finset.mem_union, Finset.mem_map, Function.Embedding.coeFn_mk]
      constructor
      · intro hx
        have hxF := hS'.toFL.opened_subset hx
        cases x with
        | orig i =>
          exact Or.inl ⟨i, Finset.mem_filter.2 ⟨mem_toCFLInstance_facilities_orig.1 hxF, hx⟩, rfl⟩
        | dummy j =>
          exact Or.inr ⟨j, Finset.mem_filter.2 ⟨mem_toCFLInstance_facilities_dummy.1 hxF, hx⟩, rfl⟩
      · rintro (⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩)
        · exact (Finset.mem_filter.1 hi).2
        · exact (Finset.mem_filter.1 hj).2
    have hdisj : Disjoint (P.opened.map ⟨DummyLoc.orig, DummyLoc.orig_injective⟩)
        (P.penaltyClients.map ⟨DummyLoc.dummy, DummyLoc.dummy_injective⟩) := by
      rw [Finset.disjoint_left]
      intro x h1 h2
      rcases Finset.mem_map.1 h1 with ⟨i, _, rfl⟩
      rcases Finset.mem_map.1 h2 with ⟨j, _, heq⟩
      simp at heq
    have hfac : (∑ i ∈ P.opened, I.openCost i) + (∑ j ∈ P.penaltyClients, I.penalty j) =
        ∑ f ∈ S'.opened, I.toCFLInstance.toFLInstance.openCost f := by
      rw [hopen_eq, Finset.sum_union hdisj, Finset.sum_map, Finset.sum_map]
      simp only [Function.Embedding.coeFn_mk]
      rw [Finset.sum_congr rfl fun i _ => (toCFLInstance_openCost_orig I i).symm,
        Finset.sum_congr rfl fun j _ => (toCFLInstance_openCost_dummy I j).symm]
    have hserv : (∑ j ∈ servedClients I.clients P.penaltyClients, dist (P.assign j) j) ≤
        ∑ x ∈ I.toCFLInstance.toFLInstance.clients, dist (S'.assign x) x := by
      have hcli : I.toCFLInstance.toFLInstance.clients =
          I.clients.map ⟨DummyLoc.orig, DummyLoc.orig_injective⟩ := by
        unfold CPFLInstance.toCFLInstance
        rfl
      rw [hcli, Finset.sum_map]
      simp only [Function.Embedding.coeFn_mk]
      have hsub : servedClients I.clients P.penaltyClients ⊆ I.clients :=
        servedClients_subset _ _
      calc
        ∑ j ∈ servedClients I.clients P.penaltyClients, dist (P.assign j) j
            = ∑ j ∈ servedClients I.clients P.penaltyClients,
                dist (S'.assign (DummyLoc.orig j)) (DummyLoc.orig j) := by
          apply Finset.sum_congr rfl
          intro j _
          simp [P, extractCPFLSol]
        _ ≤ ∑ j ∈ I.clients, dist (S'.assign (DummyLoc.orig j)) (DummyLoc.orig j) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => dist_nonneg
    linarith
  exact ⟨hP_feas, hP_cost⟩

/-- **Theorem 5**:
Given a `β`-approximate exact `CFL` solution `S_cfl` for the reduced instance `I.toCFLInstance`,
there exists an exact feasible `CPFL` solution `S` for `I` with
`Cost(S) ≤ β · Cost(opt)` for every exact feasible `CPFL` solution `opt` of `I`. -/
theorem thm_CPFL [PseudoMetricSpace V] (I : CPFLInstance V) {β : ℝ}
    (S_cfl : FLSolution (DummyLoc V))
    (hS_feas : S_cfl.IsCFLFeasible I.toCFLInstance)
    (hS_approx : ∀ T : FLSolution (DummyLoc V), T.IsCFLFeasible I.toCFLInstance →
      S_cfl.cost I.toCFLInstance.toFLInstance ≤ β * T.cost I.toCFLInstance.toFLInstance) :
    ∃ S : PFLSolution V, S.IsCPFLFeasible I ∧
      ∀ opt : PFLSolution V, opt.IsCPFLFeasible I →
        S.cost I.toPFLInstance ≤ β * opt.cost I.toPFLInstance := by
  obtain ⟨S', hS'_feas, hS'_cost, hS'_align⟩ := exists_aligned_cflSol I S_cfl hS_feas
  obtain ⟨hP_feas, hP_cost⟩ := extractCPFLSol_feasible_and_cost hS'_feas hS'_align
  refine ⟨extractCPFLSol I S', hP_feas, ?_⟩
  intro opt hopt
  have hfwd_feas : (cpflToCFLSol opt).IsCFLFeasible I.toCFLInstance :=
    cpflToCFLSol_isCFLFeasible hopt
  have hfwd_cost :
      (cpflToCFLSol opt).cost I.toCFLInstance.toFLInstance = opt.cost I.toPFLInstance :=
    cpflToCFLSol_cost I opt
  have happrox := hS_approx (cpflToCFLSol opt) hfwd_feas
  rw [hfwd_cost] at happrox
  have h_le : (extractCPFLSol I S').cost I.toPFLInstance ≤
      S_cfl.cost I.toCFLInstance.toFLInstance := hP_cost.trans hS'_cost
  exact h_le.trans happrox

/-- **End-to-end `ConCPFL` composition corollary (Section 3, line 731 & Table 2)**:
Composing Theorem 4 (`ConFL → ConPFL`, factor `2α`), Theorem 5 (`CFL → CPFL`, factor `β`), and
Theorem 3 (`ConPFL + CPFL → ConCPFL`, factor `2α + 2β`) yields a `(2α + 2β)`-approximation for
exact `ConCPFL` (for instance `α = 10.66, β = 5 ↦ 31.32`). -/
theorem corollary_ConCPFL_of_ConFL_CFL [PseudoMetricSpace V] [Fintype V] (I : CPFLInstance V)
    {α β : ℝ} (hα : 1 ≤ α) (hβ : 0 ≤ β)
    (solveConFL : ∀ (v : V) (clients' : Finset V), v ∈ I.facilities → clients' ⊆ I.clients →
      ConFLSolution V)
    (hsolve_feas : ∀ (v : V) (clients' : Finset V) (hv : v ∈ I.facilities)
      (hc : clients' ⊆ I.clients),
      (solveConFL v clients' hv hc).IsConFLFeasible
        { facilities := I.facilities
          clients := clients'
          openCost := I.openCost
          openCost_nonneg := I.openCost_nonneg })
    (hsolve_approx : ∀ (v : V) (clients' : Finset V) (hv : v ∈ I.facilities)
      (hc : clients' ⊆ I.clients) (ρ' : ConFLLPSol V),
      ρ'.IsFeasible
        { facilities := I.facilities
          clients := clients'
          openCost := I.openCost
          openCost_nonneg := I.openCost_nonneg } v →
      (solveConFL v clients' hv hc).cost
        { facilities := I.facilities
          clients := clients'
          openCost := I.openCost
          openCost_nonneg := I.openCost_nonneg } ≤
        α * ρ'.cost
          { facilities := I.facilities
            clients := clients'
            openCost := I.openCost
            openCost_nonneg := I.openCost_nonneg })
    (S_cfl : FLSolution (DummyLoc V))
    (hS_cfl_feas : S_cfl.IsCFLFeasible I.toCFLInstance)
    (hS_cfl_approx : ∀ T : FLSolution (DummyLoc V), T.IsCFLFeasible I.toCFLInstance →
      S_cfl.cost I.toCFLInstance.toFLInstance ≤ β * T.cost I.toCFLInstance.toFLInstance) :
    ∃ S : ConPFLSolution V, S.IsConCPFLFeasible I ∧
      ∀ opt : ConPFLSolution V, opt.IsConCPFLFeasible I →
        S.cost I.toPFLInstance ≤ (2 * α + 2 * β) * opt.cost I.toPFLInstance := by
  obtain ⟨S₁, hS₁_feas, hS₁_approx⟩ :=
    thm_ConPFL I.toPFLInstance hα solveConFL hsolve_feas hsolve_approx
  obtain ⟨S₂, hS₂_feas, hS₂_approx⟩ :=
    thm_CPFL I S_cfl hS_cfl_feas hS_cfl_approx
  have hcomb := thm_ConCPFL I hβ S₁ S₂ hS₁_feas hS₁_approx hS₂_feas hS₂_approx
  exact ⟨combineConCapPrize I.clients S₁ S₂ hS₁_feas.toPFL.assign_mem hS₁_feas.isSteinerTree,
    hcomb.1, hcomb.2⟩

end SwapAndTheorem5

end Papers.arxiv_2202_06262
