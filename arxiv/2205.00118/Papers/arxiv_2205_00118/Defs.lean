module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoyuan Liu, Ruslan Shaydulin, Ilya Safro,
   "Quantum Approximate Optimization Algorithm with Sparsified Phase Operator",
   arXiv:2205.00118, https://arxiv.org/abs/2205.00118, DOI:
   https://doi.org/10.1109/QCE53715.2022.00032. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Data.BitString.Sign
public import CslibFrontier.Foundations.Quantum.Measurement
public import CslibFrontier.Foundations.Quantum.PauliTwirl
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Combinatorics.SimpleGraph.Finite

import CslibFrontier.Foundations.LinearAlgebra.Matrix.UnitaryGroup
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions for QAOA with Sparsified Phase Operator (`arXiv:2205.00118`)

This module defines the mathematical objects from Sections 2 and 3 of Xiaoyuan Liu,
Ruslan Shaydulin, and Ilya Safro, *Quantum Approximate Optimization Algorithm with Sparsified
Phase Operator* (`arXiv:2205.00118`):

* Combinatorial MaxCut on undirected unweighted simple graphs (`SimpleGraph V`), including
  cut edges, cut values, maximum cut value `C_max`, optimal cut sets, cut/non-cut spanning
  subgraphs, edge-subset removal, and graph `ε`-sparsification (`main.tex:75-79, 104-106`).
* Multi-qubit Pauli operators `σ_j^x`, `σ_j^z`, the MaxCut problem Hamiltonian
  `H = (1/2) ∑_{ij ∈ E} (I - σ_i^z σ_j^z)` (`eq:maxcut_hamiltonian`, `main.tex:77`), and the
  QAOA mixing Hamiltonian `B = ∑_j σ_j^x` (`main.tex:59`), constructed directly over
  `Cslib.Quantum.pauliXPow` and `Cslib.Quantum.pauliZPow`.
* Unitary matrix-exponential phase and mixing operators `U(H, γ) = exp(-i γ H)` and
  `U(B, β) = exp(-i β B)`, the uniform superposition initial state `|+⟩^{⊗ n}`, the `p`-level
  QAOA trial state (`eq:qaoa_trial_state`, `main.tex:62`), Sparse QAOA (`alg:sparse_qaoa`),
  two-parameter Cut QAOA (`alg:cut_qaoa`), and Random Cut QAOA (`alg:random_cut_qaoa`) trial
  states, objective expectation values `⟨γ, β | H | γ, β⟩`, approximation ratios
  `ρ = ⟨H⟩_p / C_max` (`eq:approximationratio`, `main.tex:72`), and optimal `p`-level
  suprema.
-/

public section

namespace Papers.arxiv_2205_00118

open Matrix Finset Cslib.Quantum Cslib.BitString

section Combinatorics

variable {V : Type*}

/-- Boolean indicator testing whether a bit-string assignment `x : V → Bool` places the two
endpoints of an unordered pair `e : Sym2 V` on opposite sides of the cut. -/
@[expose] def isCutEdge (x : V → Bool) : Sym2 V → Bool :=
  Sym2.lift ⟨fun u v ↦ x u != x v, fun _ _ ↦ bne_comm⟩

@[simp]
theorem isCutEdge_mk (x : V → Bool) (u v : V) : isCutEdge x s(u, v) = (x u != x v) := by
  rfl

theorem isCutEdge_eq_true_iff (x : V → Bool) (u v : V) :
    isCutEdge x s(u, v) = true ↔ x u ≠ x v := by
  simp [isCutEdge_mk]

@[simp]
theorem isCutEdge_not (x : V → Bool) (e : Sym2 V) :
    isCutEdge (fun v ↦ !x v) e = isCutEdge x e := by
  induction e using Sym2.ind with
  | _ u v =>
    rw [isCutEdge_mk, isCutEdge_mk]
    cases x u <;> cases x v <;> rfl

/-- The finset of edges of a finite simple graph `G` cut by the bit string `x : V → Bool`. -/
@[expose] def cutEdges [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (x : V → Bool) : Finset (Sym2 V) :=
  G.edgeFinset.filter fun e ↦ isCutEdge x e = true

/-- The MaxCut objective function `C(x)` (`main.tex:57, 76`): the number of edges of `G` whose
endpoints receive distinct bits under `x`. -/
@[expose] def cutValue [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (x : V → Bool) : ℕ :=
  (cutEdges G x).card

theorem cutValue_eq_card_cutEdges [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (x : V → Bool) : cutValue G x = (cutEdges G x).card := by
  rfl

/-- The optimal MaxCut value `C_max` of a finite simple graph `G` (`main.tex:57, 72`). -/
@[expose] def maxCutValue [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : ℕ :=
  Finset.univ.sup (cutValue G)

/-- The set of all bit strings achieving the maximum cut value `C_max` of `G` (`main.tex:229`). -/
@[expose] def optimalCuts [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    Finset (V → Bool) :=
  Finset.univ.filter fun x ↦ cutValue G x = maxCutValue G

/-- The spanning subgraph of `G` consisting solely of edges cut by `x` (`alg:sparse_qaoa`,
`main.tex:165`: sparsifying `G` by removing all edges not in the cut). -/
@[expose] def cutSubgraph (G : SimpleGraph V) (x : V → Bool) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ x u ≠ x v
  symm := ⟨fun _ _ h ↦ ⟨G.symm.symm _ _ h.1, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.2 rfl⟩

/-- The spanning subgraph of `G` consisting of edges NOT cut by `x` (`main.tex:147, 242`). -/
@[expose] def nonCutSubgraph (G : SimpleGraph V) (x : V → Bool) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ x u = x v
  symm := ⟨fun _ _ h ↦ ⟨G.symm.symm _ _ h.1, h.2.symm⟩⟩
  loopless := ⟨fun v h ↦ G.loopless.irrefl v h.1⟩

/-- The spanning subgraph of `G` obtained by removing a finite set `S` of edges
(`main.tex:147, 188, 259`). -/
@[expose] def removeEdgeFinset (G : SimpleGraph V) (S : Finset (Sym2 V)) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ s(u, v) ∉ S
  symm := ⟨fun _ _ h ↦ ⟨G.symm.symm _ _ h.1, by simpa [Sym2.eq_swap] using h.2⟩⟩
  loopless := ⟨fun v h ↦ G.loopless.irrefl v h.1⟩

/-- The spanning subgraph of `G` restricted to edges in a finite set `S` (`main.tex:260`). -/
@[expose] def keepEdgeFinset (G : SimpleGraph V) (S : Finset (Sym2 V)) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ s(u, v) ∈ S
  symm := ⟨fun _ _ h ↦ ⟨G.symm.symm _ _ h.1, by simpa [Sym2.eq_swap] using h.2⟩⟩
  loopless := ⟨fun v h ↦ G.loopless.irrefl v h.1⟩

/-- General `ε`-sparsification condition from Section 2.4 (`main.tex:104-106`): a spanning
subgraph `Gₛ ≤ G₀` satisfies `(1 - ε) f(G₀) ≤ f(Gₛ) ≤ (1 + ε) f(G₀)`. -/
@[expose] def IsEpsSparsifier (f : SimpleGraph V → ℝ) (ε : ℝ) (G₀ Gₛ : SimpleGraph V) : Prop :=
  Gₛ ≤ G₀ ∧ (1 - ε) * f G₀ ≤ f Gₛ ∧ f Gₛ ≤ (1 + ε) * f G₀

instance instDecidableRelCutSubgraph (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → Bool) :
    DecidableRel (cutSubgraph G x).Adj :=
  fun _ _ ↦ inferInstanceAs (Decidable (_ ∧ _))

instance instDecidableRelNonCutSubgraph (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → Bool) :
    DecidableRel (nonCutSubgraph G x).Adj :=
  fun _ _ ↦ inferInstanceAs (Decidable (_ ∧ _))

instance instDecidableRelRemoveEdgeFinset [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S : Finset (Sym2 V)) : DecidableRel (removeEdgeFinset G S).Adj :=
  fun _ _ ↦ inferInstanceAs (Decidable (_ ∧ _))

instance instDecidableRelKeepEdgeFinset [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S : Finset (Sym2 V)) : DecidableRel (keepEdgeFinset G S).Adj :=
  fun _ _ ↦ inferInstanceAs (Decidable (_ ∧ _))

@[simp]
theorem cutSubgraph_adj (G : SimpleGraph V) (x : V → Bool) (u v : V) :
    (cutSubgraph G x).Adj u v ↔ G.Adj u v ∧ x u ≠ x v := by
  rfl

@[simp]
theorem nonCutSubgraph_adj (G : SimpleGraph V) (x : V → Bool) (u v : V) :
    (nonCutSubgraph G x).Adj u v ↔ G.Adj u v ∧ x u = x v := by
  rfl

@[simp]
theorem removeEdgeFinset_adj (G : SimpleGraph V) (S : Finset (Sym2 V)) (u v : V) :
    (removeEdgeFinset G S).Adj u v ↔ G.Adj u v ∧ s(u, v) ∉ S := by
  rfl

@[simp]
theorem keepEdgeFinset_adj (G : SimpleGraph V) (S : Finset (Sym2 V)) (u v : V) :
    (keepEdgeFinset G S).Adj u v ↔ G.Adj u v ∧ s(u, v) ∈ S := by
  rfl

theorem cutSubgraph_le (G : SimpleGraph V) (x : V → Bool) : cutSubgraph G x ≤ G :=
  fun _ _ h ↦ h.1

theorem nonCutSubgraph_le (G : SimpleGraph V) (x : V → Bool) : nonCutSubgraph G x ≤ G :=
  fun _ _ h ↦ h.1

theorem removeEdgeFinset_le (G : SimpleGraph V) (S : Finset (Sym2 V)) :
    removeEdgeFinset G S ≤ G :=
  fun _ _ h ↦ h.1

theorem keepEdgeFinset_le (G : SimpleGraph V) (S : Finset (Sym2 V)) :
    keepEdgeFinset G S ≤ G :=
  fun _ _ h ↦ h.1

theorem cutSubgraph_sup_nonCutSubgraph (G : SimpleGraph V) (x : V → Bool) :
    cutSubgraph G x ⊔ nonCutSubgraph G x = G := by
  ext u v
  simp only [SimpleGraph.sup_adj, cutSubgraph_adj, nonCutSubgraph_adj]
  by_cases h : x u = x v <;> simp [h]

theorem disjoint_cutSubgraph_nonCutSubgraph (G : SimpleGraph V) (x : V → Bool) :
    Disjoint (cutSubgraph G x) (nonCutSubgraph G x) := by
  intro H h₁ h₂ u v huv
  exact (h₁ huv).2 (h₂ huv).2

theorem keepEdgeFinset_sup_removeEdgeFinset (G : SimpleGraph V) (S : Finset (Sym2 V)) :
    keepEdgeFinset G S ⊔ removeEdgeFinset G S = G := by
  ext u v
  simp only [SimpleGraph.sup_adj, keepEdgeFinset_adj, removeEdgeFinset_adj]
  by_cases h : s(u, v) ∈ S <;> simp [h]

theorem disjoint_keepEdgeFinset_removeEdgeFinset (G : SimpleGraph V) (S : Finset (Sym2 V)) :
    Disjoint (keepEdgeFinset G S) (removeEdgeFinset G S) := by
  intro H h₁ h₂ u v huv
  exact (h₂ huv).2 (h₁ huv).2

section FiniteCombinatorics

variable [Fintype V]

theorem mem_cutEdges_iff (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → Bool) (e : Sym2 V) :
    e ∈ cutEdges G x ↔ e ∈ G.edgeFinset ∧ isCutEdge x e = true :=
  Finset.mem_filter

theorem cutEdges_eq_edgeFinset_cutSubgraph (G : SimpleGraph V) [DecidableRel G.Adj]
    (x : V → Bool) : cutEdges G x = (cutSubgraph G x).edgeFinset := by
  ext e
  induction e using Sym2.ind with
  | _ u v =>
    simp [cutEdges, SimpleGraph.mem_edgeFinset]

theorem edgeFinset_nonCutSubgraph (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → Bool) :
    (nonCutSubgraph G x).edgeFinset = G.edgeFinset.filter fun e ↦ isCutEdge x e = false := by
  ext e
  induction e using Sym2.ind with
  | _ u v =>
    simp [SimpleGraph.mem_edgeFinset, isCutEdge_mk]

theorem edgeFinset_removeEdgeFinset [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset (Sym2 V)) : (removeEdgeFinset G S).edgeFinset = G.edgeFinset \ S := by
  ext e
  induction e using Sym2.ind with
  | _ u v =>
    simp [SimpleGraph.mem_edgeFinset]

theorem edgeFinset_keepEdgeFinset [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset (Sym2 V)) : (keepEdgeFinset G S).edgeFinset = G.edgeFinset ∩ S := by
  ext e
  induction e using Sym2.ind with
  | _ u v =>
    simp [SimpleGraph.mem_edgeFinset]

theorem cutValue_le_card_edgeFinset (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → Bool) :
    cutValue G x ≤ G.edgeFinset.card :=
  Finset.card_filter_le _ _

theorem cutValue_mono {G₁ G₂ : SimpleGraph V} [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (h : G₁ ≤ G₂) (x : V → Bool) : cutValue G₁ x ≤ cutValue G₂ x := by
  apply Finset.card_le_card
  intro e he
  rw [mem_cutEdges_iff] at he ⊢
  exact ⟨SimpleGraph.edgeFinset_mono h he.1, he.2⟩

theorem cutValue_compl (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → Bool) :
    cutValue G (fun v ↦ !x v) = cutValue G x := by
  simp only [cutValue, cutEdges, isCutEdge_not]

@[simp]
theorem cutValue_const (G : SimpleGraph V) [DecidableRel G.Adj] (b : Bool) :
    cutValue G (fun _ ↦ b) = 0 := by
  rw [cutValue, cutEdges, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro e _
  induction e using Sym2.ind with
  | _ u v => simp

theorem cutValue_le_maxCutValue [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (x : V → Bool) : cutValue G x ≤ maxCutValue G :=
  Finset.le_sup (f := cutValue G) (Finset.mem_univ x)

theorem maxCutValue_le_card_edgeFinset [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    maxCutValue G ≤ G.edgeFinset.card :=
  Finset.sup_le fun x _ ↦ cutValue_le_card_edgeFinset G x

theorem maxCutValue_mono [DecidableEq V] {G₁ G₂ : SimpleGraph V} [DecidableRel G₁.Adj]
    [DecidableRel G₂.Adj] (h : G₁ ≤ G₂) : maxCutValue G₁ ≤ maxCutValue G₂ :=
  Finset.sup_mono_fun fun x _ ↦ cutValue_mono h x

theorem exists_cutValue_eq_maxCutValue [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∃ x : V → Bool, cutValue G x = maxCutValue G := by
  have hne : (Finset.univ : Finset (V → Bool)).Nonempty := ⟨fun _ ↦ false, Finset.mem_univ _⟩
  obtain ⟨x, _, hx⟩ := Finset.exists_mem_eq_sup Finset.univ hne (cutValue G)
  exact ⟨x, hx.symm⟩

theorem optimalCuts_nonempty [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    (optimalCuts G).Nonempty := by
  obtain ⟨x, hx⟩ := exists_cutValue_eq_maxCutValue G
  exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩⟩

theorem mem_optimalCuts_iff [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (x : V → Bool) : x ∈ optimalCuts G ↔ cutValue G x = maxCutValue G := by
  simp [optimalCuts]

theorem maxCutValue_pos_of_edgeFinset_nonempty [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hne : G.edgeFinset.Nonempty) : 0 < maxCutValue G := by
  obtain ⟨e, he⟩ := hne
  induction e using Sym2.ind with
  | _ u v =>
    have huv : G.Adj u v := SimpleGraph.mem_edgeFinset.mp he
    have hne_uv : u ≠ v := G.ne_of_adj huv
    let x : V → Bool := fun w ↦ decide (w = u)
    have hmem : s(u, v) ∈ cutEdges G x := by
      rw [mem_cutEdges_iff]
      exact ⟨he, by simp [x, hne_uv.symm]⟩
    have hpos : 0 < cutValue G x := Finset.card_pos.mpr ⟨s(u, v), hmem⟩
    exact lt_of_lt_of_le hpos (cutValue_le_maxCutValue G x)

theorem cutValue_add_of_disjoint {G G₁ G₂ : SimpleGraph V} [DecidableRel G.Adj]
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] (hsup : G₁ ⊔ G₂ = G) (hdisj : Disjoint G₁ G₂)
    (x : V → Bool) : cutValue G x = cutValue G₁ x + cutValue G₂ x := by
  classical
  have hedge : G.edgeFinset = G₁.edgeFinset ∪ G₂.edgeFinset := by
    ext e
    induction e using Sym2.ind with
    | _ u v =>
      rw [Finset.mem_union, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeFinset,
        SimpleGraph.mem_edgeFinset, ← hsup]
      rfl
  have hdisjE : Disjoint G₁.edgeFinset G₂.edgeFinset := by
    rw [Finset.disjoint_left]
    intro e he₁ he₂
    induction e using Sym2.ind with
    | _ u v =>
      have h1 : G₁.Adj u v := SimpleGraph.mem_edgeFinset.mp he₁
      have h2 : G₂.Adj u v := SimpleGraph.mem_edgeFinset.mp he₂
      have hbot : G₁ ⊓ G₂ ≤ ⊥ := hdisj inf_le_left inf_le_right
      exact hbot ⟨h1, h2⟩
  simp only [cutValue, cutEdges, hedge, Finset.filter_union]
  exact Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisjE)

theorem cutValue_eq_cutSubgraph_add_nonCutSubgraph (G : SimpleGraph V) [DecidableRel G.Adj]
    (x₀ x : V → Bool) :
    cutValue G x = cutValue (cutSubgraph G x₀) x + cutValue (nonCutSubgraph G x₀) x :=
  cutValue_add_of_disjoint (cutSubgraph_sup_nonCutSubgraph G x₀)
    (disjoint_cutSubgraph_nonCutSubgraph G x₀) x

end FiniteCombinatorics

end Combinatorics

section QuantumOperators

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Single-qubit Pauli-`X` operator `σ_j^x` acting on qubit `j` in the `|V|`-qubit Hilbert space
(`main.tex:59`), built directly from `Cslib.Quantum.pauliXPow`. -/
def sigmaX (j : V) : Matrix (V → Bool) (V → Bool) ℂ :=
  pauliXPow (Pi.single j true)

/-- Single-qubit Pauli-`Z` operator `σ_j^z` acting on qubit `j` in the `|V|`-qubit Hilbert space
(`main.tex:77`), built directly from `Cslib.Quantum.pauliZPow`. -/
noncomputable def sigmaZ (j : V) : Matrix (V → Bool) (V → Bool) ℂ :=
  pauliZPow (Pi.single j true)

theorem sigmaX_apply (j : V) (y z : V → Bool) :
    sigmaX j y z = if z = y + Pi.single j true then 1 else 0 :=
  pauliXPow_apply (Pi.single j true) y z

theorem sigmaZ_apply (j : V) (y z : V → Bool) :
    sigmaZ j y z = if y = z then (signVal (z j) : ℂ) else 0 := by
  rw [sigmaZ, pauliZPow_apply]
  split_ifs with h
  · have hdot : (Pi.single j true : V → Bool) ⬝ᵥ z = z j := by
      simp only [dotProduct]
      rw [Finset.sum_eq_single j]
      · rw [Pi.single_eq_same]
        cases z j <;> rfl
      · intro w _ hw
        rw [Pi.single_eq_of_ne hw]
        cases z w <;> rfl
      · simp
    rw [hdot]
  · rfl

theorem sigmaX_isHermitian (j : V) : (sigmaX j).IsHermitian :=
  pauliXPow_isHermitian _

theorem sigmaZ_isHermitian (j : V) : (sigmaZ j).IsHermitian :=
  pauliZPow_isHermitian _

theorem sigmaX_mul_self (j : V) : sigmaX j * sigmaX j = 1 :=
  pauliXPow_mul_self _

theorem sigmaZ_mul_self (j : V) : sigmaZ j * sigmaZ j = 1 :=
  pauliZPow_mul_self _

theorem commute_sigmaX (i j : V) : Commute (sigmaX i) (sigmaX j) := by
  simp only [Commute, SemiconjBy, sigmaX, pauliXPow_mul, add_comm]

theorem commute_pauliXPow_sigmaX (a : V → Bool) (j : V) : Commute (pauliXPow a) (sigmaX j) := by
  simp only [Commute, SemiconjBy, sigmaX, pauliXPow_mul, add_comm]

theorem commute_sigmaZ (i j : V) : Commute (sigmaZ i) (sigmaZ j) := by
  simp only [Commute, SemiconjBy, sigmaZ, pauliZPow_mul, add_comm]

/-- Two-qubit Pauli-`ZZ` operator `σ_i^z σ_j^z` associated with an unordered pair `s(i, j)`. -/
noncomputable def edgeZZ : Sym2 V → Matrix (V → Bool) (V → Bool) ℂ :=
  Sym2.lift ⟨fun i j ↦ sigmaZ i * sigmaZ j, fun i j ↦ commute_sigmaZ i j⟩

@[simp]
theorem edgeZZ_mk (i j : V) : edgeZZ s(i, j) = sigmaZ i * sigmaZ j := by
  rfl

theorem edgeZZ_apply (i j : V) (y z : V → Bool) :
    edgeZZ s(i, j) y z =
      if y = z then ((signVal (z i) * signVal (z j) : ℝ) : ℂ) else 0 := by
  rw [edgeZZ_mk, sigmaZ, sigmaZ, pauliZPow_mul, pauliZPow_apply]
  split_ifs with h
  · have hdot : (Pi.single i true + Pi.single j true) ⬝ᵥ z = (z i ^^ z j) := by
      simp only [dotProduct, Pi.add_apply, add_mul, Finset.sum_add_distrib]
      have h1 : ∀ k : V, (∑ w : V, (Pi.single k true : V → Bool) w * z w) = z k := by
        intro k
        rw [Finset.sum_eq_single k]
        · rw [Pi.single_eq_same]
          cases z k <;> rfl
        · intro w _ hw
          rw [Pi.single_eq_of_ne hw]
          cases z w <;> rfl
        · simp
      rw [h1 i, h1 j]
      rfl
    rw [hdot, signVal_xor]
  · rfl

theorem edgeZZ_isHermitian (e : Sym2 V) : (edgeZZ e).IsHermitian := by
  induction e using Sym2.ind with
  | _ i j =>
    rw [edgeZZ_mk, sigmaZ, sigmaZ, pauliZPow_mul]
    exact pauliZPow_isHermitian _

theorem edgeZZ_mul_self (e : Sym2 V) : edgeZZ e * edgeZZ e = 1 := by
  induction e using Sym2.ind with
  | _ i j =>
    rw [edgeZZ_mk, sigmaZ, sigmaZ, pauliZPow_mul]
    exact pauliZPow_mul_self _

/-- Single-edge MaxCut Hamiltonian term `(1/2)(I - σ_i^z σ_j^z)` (`eq:maxcut_hamiltonian`,
`main.tex:77`). -/
noncomputable def edgeCutTerm (e : Sym2 V) : Matrix (V → Bool) (V → Bool) ℂ :=
  ((1 / 2 : ℝ) : ℂ) • (1 - edgeZZ e)

theorem edgeCutTerm_eq_diagonal (e : Sym2 V) :
    edgeCutTerm e = Matrix.diagonal fun x : V → Bool ↦
      if isCutEdge x e = true then (1 : ℂ) else 0 := by
  induction e using Sym2.ind with
  | _ i j =>
    ext y z
    rw [edgeCutTerm, Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply, edgeZZ_apply,
      Matrix.diagonal_apply]
    by_cases h : y = z
    · subst h
      simp only [ite_true, isCutEdge_mk]
      cases y i <;> cases y j <;> simp [signVal] <;> norm_num
    · simp [h]

theorem edgeCutTerm_isHermitian (e : Sym2 V) : (edgeCutTerm e).IsHermitian := by
  rw [edgeCutTerm_eq_diagonal]
  refine Matrix.isHermitian_diagonal_of_self_adjoint _ (funext fun x ↦ ?_)
  by_cases h : isCutEdge x e = true <;> simp [h]

theorem commute_edgeCutTerm (e₁ e₂ : Sym2 V) : Commute (edgeCutTerm e₁) (edgeCutTerm e₂) := by
  rw [edgeCutTerm_eq_diagonal, edgeCutTerm_eq_diagonal]
  simp only [Commute, SemiconjBy, Matrix.diagonal_mul_diagonal]
  congr 1
  ext x
  ring

/-- The MaxCut Hamiltonian `H = (1/2) ∑_{ij ∈ E} (I - σ_i^z σ_j^z)` (`eq:maxcut_hamiltonian`,
`main.tex:77`). -/
noncomputable def maxCutHamiltonian (G : SimpleGraph V) [DecidableRel G.Adj] :
    Matrix (V → Bool) (V → Bool) ℂ :=
  ∑ e ∈ G.edgeFinset, edgeCutTerm e

/-- The MaxCut Hamiltonian is diagonal in the computational basis with diagonal entry `C(x)` on
basis state `|x⟩` (`main.tex:59, 77`). -/
theorem maxCutHamiltonian_eq_diagonal (G : SimpleGraph V) [DecidableRel G.Adj] :
    maxCutHamiltonian G = Matrix.diagonal fun x : V → Bool ↦ (cutValue G x : ℂ) := by
  ext y z
  rw [maxCutHamiltonian, Matrix.sum_apply, Matrix.diagonal_apply]
  simp_rw [edgeCutTerm_eq_diagonal, Matrix.diagonal_apply]
  split_ifs with h
  · subst h
    simp only [cutValue, cutEdges, Finset.sum_boole]
  · simp

theorem maxCutHamiltonian_isHermitian (G : SimpleGraph V) [DecidableRel G.Adj] :
    (maxCutHamiltonian G).IsHermitian := by
  rw [maxCutHamiltonian_eq_diagonal]
  exact Matrix.isHermitian_diagonal_of_self_adjoint _ (funext fun x ↦ by simp)

theorem commute_maxCutHamiltonian (G₁ G₂ : SimpleGraph V) [DecidableRel G₁.Adj]
    [DecidableRel G₂.Adj] : Commute (maxCutHamiltonian G₁) (maxCutHamiltonian G₂) := by
  rw [maxCutHamiltonian_eq_diagonal, maxCutHamiltonian_eq_diagonal]
  simp only [Commute, SemiconjBy, Matrix.diagonal_mul_diagonal]
  congr 1
  ext x
  ring

theorem maxCutHamiltonian_add_of_disjoint {G G₁ G₂ : SimpleGraph V} [DecidableRel G.Adj]
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] (hsup : G₁ ⊔ G₂ = G) (hdisj : Disjoint G₁ G₂) :
    maxCutHamiltonian G = maxCutHamiltonian G₁ + maxCutHamiltonian G₂ := by
  rw [maxCutHamiltonian_eq_diagonal, maxCutHamiltonian_eq_diagonal,
    maxCutHamiltonian_eq_diagonal]
  ext y z
  simp only [Matrix.add_apply, Matrix.diagonal_apply]
  split_ifs with h
  · subst h
    simp [cutValue_add_of_disjoint hsup hdisj]
  · simp

theorem maxCutHamiltonian_cut_add_nonCut (G : SimpleGraph V) [DecidableRel G.Adj]
    (x₀ : V → Bool) :
    maxCutHamiltonian G =
      maxCutHamiltonian (cutSubgraph G x₀) + maxCutHamiltonian (nonCutSubgraph G x₀) :=
  maxCutHamiltonian_add_of_disjoint (cutSubgraph_sup_nonCutSubgraph G x₀)
    (disjoint_cutSubgraph_nonCutSubgraph G x₀)

end QuantumOperators

/-- The QAOA mixing Hamiltonian `B = ∑_{j ∈ V} σ_j^x` (`main.tex:59`). -/
def mixerHamiltonian (V : Type*) [Fintype V] [DecidableEq V] :
    Matrix (V → Bool) (V → Bool) ℂ :=
  ∑ j : V, sigmaX j

section MixerAndExponentials

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem mixerHamiltonian_eq_sum : mixerHamiltonian V = ∑ j : V, sigmaX j := by
  rfl

theorem mixerHamiltonian_isHermitian : (mixerHamiltonian V).IsHermitian := by
  rw [mixerHamiltonian, Matrix.IsHermitian, Matrix.conjTranspose_sum]
  exact Finset.sum_congr rfl fun j _ ↦ sigmaX_isHermitian j

/-- Unitary matrix exponential `exp(-i θ H)` for a Hamiltonian `H` and real angle `θ`
(`main.tex:59`). -/
noncomputable def unitaryExp (H : Matrix (V → Bool) (V → Bool) ℂ) (θ : ℝ) :
    Matrix (V → Bool) (V → Bool) ℂ :=
  NormedSpace.exp ((-Complex.I * (θ : ℂ)) • H)

/-- The QAOA phase-separating operator `U(H, γ) = exp(-i γ H)` (`main.tex:59`). -/
noncomputable def phaseOp (H : Matrix (V → Bool) (V → Bool) ℂ) (γ : ℝ) :
    Matrix (V → Bool) (V → Bool) ℂ :=
  unitaryExp H γ

end MixerAndExponentials

/-- The QAOA mixing operator `U(B, β) = exp(-i β B)` (`main.tex:59`). -/
noncomputable def mixerOp (V : Type*) [Fintype V] [DecidableEq V] (β : ℝ) :
    Matrix (V → Bool) (V → Bool) ℂ :=
  unitaryExp (mixerHamiltonian V) β

section PhaseAndMixerAPI

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The two-parameter phase operator `exp(-i (γ₁ H₁ + γ₂ H₂))` used in Cut QAOA (`alg:cut_qaoa`)
and Random Cut QAOA (`alg:random_cut_qaoa`, `main.tex:242-263`). -/
noncomputable def twoParamPhaseOp (H₁ H₂ : Matrix (V → Bool) (V → Bool) ℂ) (γ₁ γ₂ : ℝ) :
    Matrix (V → Bool) (V → Bool) ℂ :=
  NormedSpace.exp ((-Complex.I) • ((γ₁ : ℂ) • H₁ + (γ₂ : ℂ) • H₂))

@[simp]
theorem unitaryExp_zero (H : Matrix (V → Bool) (V → Bool) ℂ) : unitaryExp H 0 = 1 := by
  simp [unitaryExp]

@[simp]
theorem phaseOp_zero (H : Matrix (V → Bool) (V → Bool) ℂ) : phaseOp H 0 = 1 :=
  unitaryExp_zero H

@[simp]
theorem mixerOp_zero : mixerOp V 0 = 1 :=
  unitaryExp_zero _

theorem unitaryExp_conjTranspose {H : Matrix (V → Bool) (V → Bool) ℂ} (hH : H.IsHermitian)
    (θ : ℝ) : (unitaryExp H θ)ᴴ = NormedSpace.exp (-((-Complex.I * (θ : ℂ)) • H)) := by
  rw [unitaryExp, ← Matrix.exp_conjTranspose, Matrix.conjTranspose_smul, hH.eq]
  congr 1
  rw [← neg_smul]
  congr 1
  simp [Complex.conj_ofReal]

theorem unitaryExp_mem_unitaryGroup {H : Matrix (V → Bool) (V → Bool) ℂ} (hH : H.IsHermitian)
    (θ : ℝ) : unitaryExp H θ ∈ Matrix.unitaryGroup (V → Bool) ℂ := by
  have hcomm : Commute (-((-Complex.I * (θ : ℂ)) • H)) ((-Complex.I * (θ : ℂ)) • H) := by
    simp [Commute, SemiconjBy]
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose,
    unitaryExp_conjTranspose hH θ, unitaryExp,
    ← Matrix.exp_add_of_commute _ _ hcomm, neg_add_cancel,
    NormedSpace.exp_zero]

theorem phaseOp_mem_unitaryGroup {H : Matrix (V → Bool) (V → Bool) ℂ} (hH : H.IsHermitian)
    (γ : ℝ) : phaseOp H γ ∈ Matrix.unitaryGroup (V → Bool) ℂ :=
  unitaryExp_mem_unitaryGroup hH γ

theorem mixerOp_mem_unitaryGroup (β : ℝ) :
    mixerOp V β ∈ Matrix.unitaryGroup (V → Bool) ℂ :=
  unitaryExp_mem_unitaryGroup mixerHamiltonian_isHermitian β

theorem twoParamPhaseOp_mem_unitaryGroup {H₁ H₂ : Matrix (V → Bool) (V → Bool) ℂ}
    (h₁ : H₁.IsHermitian) (h₂ : H₂.IsHermitian) (γ₁ γ₂ : ℝ) :
    twoParamPhaseOp H₁ H₂ γ₁ γ₂ ∈ Matrix.unitaryGroup (V → Bool) ℂ := by
  have hH : ((γ₁ : ℂ) • H₁ + (γ₂ : ℂ) • H₂).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_smul, h₁.eq, h₂.eq]
    simp [Complex.conj_ofReal]
  have heq : twoParamPhaseOp H₁ H₂ γ₁ γ₂ =
      unitaryExp ((γ₁ : ℂ) • H₁ + (γ₂ : ℂ) • H₂) 1 := by
    simp [twoParamPhaseOp, unitaryExp]
  rw [heq]
  exact unitaryExp_mem_unitaryGroup hH 1

theorem unitaryExp_diagonal (f : (V → Bool) → ℝ) (θ : ℝ) :
    unitaryExp (Matrix.diagonal fun x ↦ (f x : ℂ)) θ =
      Matrix.diagonal fun x ↦ Complex.exp (-Complex.I * (θ : ℂ) * (f x : ℂ)) := by
  rw [unitaryExp, ← Matrix.diagonal_smul, Matrix.exp_diagonal]
  congr 1
  ext x
  rw [Pi.coe_exp, Complex.exp_eq_exp_ℂ]
  simp [mul_assoc]

theorem phaseOp_eq_unitaryExp (H : Matrix (V → Bool) (V → Bool) ℂ) (γ : ℝ) :
    phaseOp H γ = unitaryExp H γ := by
  rfl

theorem mixerOp_eq_unitaryExp (β : ℝ) : mixerOp V β = unitaryExp (mixerHamiltonian V) β := by
  rfl

theorem commute_unitaryExp_right {A H : Matrix (V → Bool) (V → Bool) ℂ} (h : Commute A H) (θ : ℝ) :
    Commute A (unitaryExp H θ) := by
  simpa only [unitaryExp] using (h.smul_right _).exp_right

theorem commute_unitaryExp {H₁ H₂ : Matrix (V → Bool) (V → Bool) ℂ} (h : Commute H₁ H₂)
    (θ₁ θ₂ : ℝ) : Commute (unitaryExp H₁ θ₁) (unitaryExp H₂ θ₂) := by
  simpa only [unitaryExp] using ((h.smul_left _).smul_right _).exp

theorem commute_phaseOp {H₁ H₂ : Matrix (V → Bool) (V → Bool) ℂ} (h : Commute H₁ H₂)
    (γ₁ γ₂ : ℝ) : Commute (phaseOp H₁ γ₁) (phaseOp H₂ γ₂) :=
  commute_unitaryExp h γ₁ γ₂

theorem unitaryExp_smul (H : Matrix (V → Bool) (V → Bool) ℂ) (a θ : ℝ) :
    unitaryExp ((a : ℂ) • H) θ = unitaryExp H (a * θ) := by
  rw [unitaryExp, unitaryExp, smul_smul]
  congr 2
  push_cast
  ring

theorem mixerOp_fin1 (β : ℝ) : mixerOp (Fin 1) β = unitaryExp (sigmaX (0 : Fin 1)) β := by
  simp [mixerOp, mixerHamiltonian]

/-- Euler's formula for `unitaryExp` of an involutory matrix `A` (`A * A = 1`):
`unitaryExp A θ = (cos θ) • 1 + (-i sin θ) • A`. -/
theorem unitaryExp_of_sq_eq_one {A : Matrix (V → Bool) (V → Bool) ℂ} (hA : A * A = 1) (θ : ℝ) :
    unitaryExp A θ = (Real.cos θ : ℂ) • 1 + (-Complex.I * (Real.sin θ : ℂ)) • A := by
  rw [unitaryExp]
  set P : Matrix (V → Bool) (V → Bool) ℂ := ((1 / 2 : ℝ) : ℂ) • (1 + A)
  set Q : Matrix (V → Bool) (V → Bool) ℂ := ((1 / 2 : ℝ) : ℂ) • (1 - A)
  have hPQ_add : P + Q = 1 := by
    simp only [P, Q, ← smul_add]
    have h1 : (1 + A) + (1 - A) = (2 : ℂ) • (1 : Matrix (V → Bool) (V → Bool) ℂ) := by
      rw [two_smul]
      abel
    rw [h1, smul_smul]
    norm_num
  have hPA : P * A = P := by
    simp only [P, smul_mul_assoc, add_mul, one_mul, hA, add_comm]
  have hQA : Q * A = -Q := by
    simp only [Q, smul_mul_assoc, sub_mul, one_mul, hA]
    rw [← smul_neg, neg_sub]
  have hpow : ∀ n : ℕ, A ^ n = P + ((-1 : ℂ) ^ n) • Q := by
    intro n
    induction n with
    | zero =>
      simp [hPQ_add]
    | succ k ih =>
      rw [pow_succ, ih, add_mul, hPA, smul_mul_assoc, hQA, smul_neg, ← neg_smul, pow_succ,
        mul_neg_one]
  have hterm : ∀ n : ℕ,
      ((n.factorial : ℂ)⁻¹) • (((-Complex.I * (θ : ℂ)) • A) ^ n) =
        (((-Complex.I * (θ : ℂ)) ^ n / (n.factorial : ℂ)) • P) +
          (((Complex.I * (θ : ℂ)) ^ n / (n.factorial : ℂ)) • Q) := by
    intro n
    have h1 : (n.factorial : ℂ)⁻¹ * (-Complex.I * (θ : ℂ)) ^ n =
        (-Complex.I * (θ : ℂ)) ^ n / (n.factorial : ℂ) := by
      ring
    have h2 : (-Complex.I * (θ : ℂ)) ^ n / (n.factorial : ℂ) * (-1 : ℂ) ^ n =
        (Complex.I * (θ : ℂ)) ^ n / (n.factorial : ℂ) := by
      rw [div_mul_eq_mul_div, ← mul_pow]
      have hneg : -Complex.I * (θ : ℂ) * (-1 : ℂ) = Complex.I * (θ : ℂ) := by ring
      rw [hneg]
    rw [smul_pow, hpow n, smul_smul, h1, smul_add]
    congr 1
    rw [smul_smul, h2]
  have hsumP : Summable fun n : ℕ ↦ ((-Complex.I * (θ : ℂ)) ^ n / (n.factorial : ℂ)) • P :=
    (NormedSpace.expSeries_div_summable (-Complex.I * (θ : ℂ))).smul_const P
  have hsumQ : Summable fun n : ℕ ↦ ((Complex.I * (θ : ℂ)) ^ n / (n.factorial : ℂ)) • Q :=
    (NormedSpace.expSeries_div_summable (Complex.I * (θ : ℂ))).smul_const Q
  rw [NormedSpace.exp_eq_tsum ℂ]
  simp_rw [hterm]
  rw [hsumP.tsum_add hsumQ,
    (NormedSpace.expSeries_div_summable (-Complex.I * (θ : ℂ))).tsum_smul_const P,
    (NormedSpace.expSeries_div_summable (Complex.I * (θ : ℂ))).tsum_smul_const Q]
  have hexp1 : (∑' n : ℕ, (-Complex.I * (θ : ℂ)) ^ n / (n.factorial : ℂ)) =
      Complex.exp (-Complex.I * (θ : ℂ)) := by
    rw [Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum_div]
  have hexp2 : (∑' n : ℕ, (Complex.I * (θ : ℂ)) ^ n / (n.factorial : ℂ)) =
      Complex.exp (Complex.I * (θ : ℂ)) := by
    rw [Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum_div]
  rw [hexp1, hexp2]
  have hE1 : Complex.exp (-Complex.I * (θ : ℂ)) =
      (Real.cos θ : ℂ) - Complex.I * (Real.sin θ : ℂ) := by
    have harg : -Complex.I * (θ : ℂ) = ((-θ : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [harg, Complex.exp_mul_I]
    simp [Complex.ofReal_cos, Complex.ofReal_sin]
    ring
  have hE2 : Complex.exp (Complex.I * (θ : ℂ)) =
      (Real.cos θ : ℂ) + Complex.I * (Real.sin θ : ℂ) := by
    rw [mul_comm, Complex.exp_mul_I]
    simp [Complex.ofReal_cos, Complex.ofReal_sin]
    ring
  rw [hE1, hE2]
  simp only [P, Q, smul_add, smul_sub, smul_smul]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  push_cast
  ring

theorem phaseOp_diagonal (f : (V → Bool) → ℝ) (γ : ℝ) :
    phaseOp (Matrix.diagonal fun x ↦ (f x : ℂ)) γ =
      Matrix.diagonal fun x ↦ Complex.exp (-Complex.I * (γ : ℂ) * (f x : ℂ)) :=
  unitaryExp_diagonal f γ

/-- Pure `ZZ`-interaction Hamiltonian `∑_{e ∈ E(G)} σ_e^z` (`main.tex:143, 202`). -/
noncomputable def zzHamiltonian (G : SimpleGraph V) [DecidableRel G.Adj] :
    Matrix (V → Bool) (V → Bool) ℂ :=
  ∑ e ∈ G.edgeFinset, edgeZZ e

theorem zzHamiltonian_isHermitian (G : SimpleGraph V) [DecidableRel G.Adj] :
    (zzHamiltonian G).IsHermitian := by
  rw [zzHamiltonian, Matrix.IsHermitian, Matrix.conjTranspose_sum]
  exact Finset.sum_congr rfl fun e _ ↦ edgeZZ_isHermitian e

theorem maxCutHamiltonian_eq_const_sub_half_zz (G : SimpleGraph V) [DecidableRel G.Adj] :
    maxCutHamiltonian G =
      ((-1 / 2 : ℝ) : ℂ) • zzHamiltonian G + (((G.edgeFinset.card : ℝ) / 2 : ℝ) : ℂ) • 1 := by
  ext y z
  rw [maxCutHamiltonian, zzHamiltonian]
  simp only [edgeCutTerm, Matrix.sum_apply, Matrix.add_apply, Matrix.smul_apply,
    Matrix.sub_apply, Matrix.one_apply, smul_eq_mul, mul_sub, Finset.sum_sub_distrib,
    Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
  push_cast
  ring

theorem phaseOp_maxCut_diagonal (G : SimpleGraph V) [DecidableRel G.Adj] (γ : ℝ) :
    phaseOp (maxCutHamiltonian G) γ =
      Matrix.diagonal fun x ↦ Complex.exp (-Complex.I * (γ : ℂ) * (cutValue G x : ℂ)) := by
  rw [maxCutHamiltonian_eq_diagonal]
  exact phaseOp_diagonal (fun x ↦ (cutValue G x : ℝ)) γ

/-- Adding a constant multiple `c • 1` to a Hamiltonian multiplies `phaseOp` by the global phase
`exp(-i γ c)`. -/
theorem phaseOp_add_scalar (H : Matrix (V → Bool) (V → Bool) ℂ) (c γ : ℝ) :
    phaseOp (H + (c : ℂ) • 1) γ =
      Complex.exp (-Complex.I * (γ : ℂ) * (c : ℂ)) • phaseOp H γ := by
  rw [phaseOp, phaseOp, unitaryExp, unitaryExp, smul_add]
  have hcomm : Commute ((-Complex.I * (γ : ℂ)) • H) ((-Complex.I * (γ : ℂ)) • ((c : ℂ) • 1)) := by
    rw [smul_smul]
    exact (Commute.one_right _).smul_right _
  have hconst : ∀ z : ℂ, z • (1 : Matrix (V → Bool) (V → Bool) ℂ) =
      Matrix.diagonal (fun _ : V → Bool ↦ z) := by
    intro z
    ext y w
    simp [Matrix.diagonal_apply, Matrix.one_apply]
  rw [Matrix.exp_add_of_commute _ _ hcomm, smul_smul, hconst, Matrix.exp_diagonal]
  have hdiag : NormedSpace.exp (fun _ : V → Bool ↦ -Complex.I * (γ : ℂ) * (c : ℂ)) =
      fun _ ↦ Complex.exp (-Complex.I * (γ : ℂ) * (c : ℂ)) := by
    ext x
    rw [Pi.coe_exp, Complex.exp_eq_exp_ℂ]
  rw [hdiag, ← hconst, Matrix.mul_smul, Matrix.mul_one]

/-- Phase-operator edge factorization (`main.tex:86-88`):
`U(H_G, γ) = ∏_{e ∈ E(G)} exp(-i γ · (1/2)(I - σ_e^z))`. -/
theorem phaseOp_maxCut_eq_noncommProd (G : SimpleGraph V) [DecidableRel G.Adj] (γ : ℝ) :
    phaseOp (maxCutHamiltonian G) γ =
      G.edgeFinset.noncommProd (fun e ↦ phaseOp (edgeCutTerm e) γ)
        (fun e₁ _ e₂ _ _ ↦ by
          simpa only [phaseOp, unitaryExp] using
            ((commute_edgeCutTerm e₁ e₂).smul_left _ |>.smul_right _).exp) := by
  rw [phaseOp, unitaryExp, maxCutHamiltonian, Finset.smul_sum]
  exact Matrix.exp_sum_of_commute G.edgeFinset
    (fun e ↦ (-Complex.I * (γ : ℂ)) • edgeCutTerm e)
    (fun e₁ _ e₂ _ _ ↦ (commute_edgeCutTerm e₁ e₂).smul_left _ |>.smul_right _)

/-- Mixer-operator qubit factorization (`main.tex:59, 89`):
`U(B, β) = ∏_{j ∈ V} exp(-i β σ_j^x)`. -/
theorem mixerOp_eq_noncommProd (β : ℝ) :
    mixerOp V β =
      Finset.univ.noncommProd (fun j : V ↦ unitaryExp (sigmaX j) β)
        (fun i _ j _ _ ↦ by
          simpa only [unitaryExp] using
            ((commute_sigmaX i j).smul_left _ |>.smul_right _).exp) := by
  rw [mixerOp, unitaryExp, mixerHamiltonian, Finset.smul_sum]
  exact Matrix.exp_sum_of_commute Finset.univ
    (fun j : V ↦ (-Complex.I * (β : ℂ)) • sigmaX j)
    (fun i _ j _ _ ↦ (commute_sigmaX i j).smul_left _ |>.smul_right _)

theorem twoParamPhaseOp_eq_mul_of_commute {H₁ H₂ : Matrix (V → Bool) (V → Bool) ℂ}
    (hcomm : Commute H₁ H₂) (γ₁ γ₂ : ℝ) :
    twoParamPhaseOp H₁ H₂ γ₁ γ₂ = phaseOp H₁ γ₁ * phaseOp H₂ γ₂ := by
  rw [twoParamPhaseOp, smul_add, smul_smul, smul_smul]
  exact Matrix.exp_add_of_commute _ _
    ((hcomm.smul_left _).smul_right _)

theorem twoParamPhaseOp_diag_angle (H₁ H₂ : Matrix (V → Bool) (V → Bool) ℂ) (γ : ℝ) :
    twoParamPhaseOp H₁ H₂ γ γ = phaseOp (H₁ + H₂) γ := by
  rw [twoParamPhaseOp, phaseOp, unitaryExp, ← smul_add, smul_smul]

theorem twoParamPhaseOp_right_zero (H₁ H₂ : Matrix (V → Bool) (V → Bool) ℂ) (γ₁ : ℝ) :
    twoParamPhaseOp H₁ H₂ γ₁ 0 = phaseOp H₁ γ₁ := by
  rw [twoParamPhaseOp, phaseOp, unitaryExp, Complex.ofReal_zero, zero_smul, add_zero, smul_smul]

theorem twoParamPhaseOp_left_zero (H₁ H₂ : Matrix (V → Bool) (V → Bool) ℂ) (γ₂ : ℝ) :
    twoParamPhaseOp H₁ H₂ 0 γ₂ = phaseOp H₂ γ₂ := by
  rw [twoParamPhaseOp, phaseOp, unitaryExp, Complex.ofReal_zero, zero_smul, zero_add, smul_smul]

@[simp]
theorem twoParamPhaseOp_zero_zero (H₁ H₂ : Matrix (V → Bool) (V → Bool) ℂ) :
    twoParamPhaseOp H₁ H₂ 0 0 = 1 := by
  simp [twoParamPhaseOp]

end PhaseAndMixerAPI

section PlusState

/-- The uniform superposition initial state `|+⟩^{⊗ n}` over all computational basis states
(`main.tex:62-64`). -/
noncomputable def plusState (V : Type*) [Fintype V] : EuclideanSpace ℂ (V → Bool) :=
  WithLp.toLp 2 fun _ ↦ (((Real.sqrt ((2 : ℝ) ^ Fintype.card V))⁻¹ : ℝ) : ℂ)

variable {V : Type*} [Fintype V]

theorem plusState_apply (x : V → Bool) :
    (plusState V).ofLp x = (((Real.sqrt ((2 : ℝ) ^ Fintype.card V))⁻¹ : ℝ) : ℂ) := by
  rfl

theorem norm_plusState [DecidableEq V] : ‖plusState V‖ = 1 := by
  have hsq : ‖plusState V‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hpos : (0 : ℝ) < (2 : ℝ) ^ Fintype.card V := by positivity
    simp only [plusState_apply, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), inv_pow,
      Real.sq_sqrt hpos.le, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
      Fintype.card_bool, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    exact mul_inv_cancel₀ hpos.ne'
  nlinarith [norm_nonneg (plusState V)]

end PlusState

section QAOAStates

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The `p`-level QAOA trial state `|γ, β⟩ = U(B, β_p) U(H, γ_p) ⋯ U(B, β_1) U(H, γ_1) |+⟩^{⊗ n}`
with phase Hamiltonian `H` (`eq:qaoa_trial_state`, `main.tex:62`). -/
noncomputable def qaoaTrialState (H : Matrix (V → Bool) (V → Bool) ℂ) :
    {p : ℕ} → (Fin p → ℝ) → (Fin p → ℝ) → EuclideanSpace ℂ (V → Bool)
  | 0, _, _ => plusState V
  | p + 1, γ, β =>
      Matrix.toEuclideanCLM (𝕜 := ℂ) (mixerOp V (β (Fin.last p)) * phaseOp H (γ (Fin.last p)))
        (qaoaTrialState H (Fin.init γ) (Fin.init β))

@[simp]
theorem qaoaTrialState_zero (H : Matrix (V → Bool) (V → Bool) ℂ) (γ β : Fin 0 → ℝ) :
    qaoaTrialState H γ β = plusState V := by
  rfl

@[simp]
theorem qaoaTrialState_succ (H : Matrix (V → Bool) (V → Bool) ℂ) {p : ℕ}
    (γ β : Fin (p + 1) → ℝ) :
    qaoaTrialState H γ β =
      Matrix.toEuclideanCLM (𝕜 := ℂ) (mixerOp V (β (Fin.last p)) * phaseOp H (γ (Fin.last p)))
        (qaoaTrialState H (Fin.init γ) (Fin.init β)) := by
  rfl

/-- The `p`-level two-parameter QAOA trial state using phase operator
`exp(-i (γ₁_l H₁ + γ₂_l H₂))` at each layer (`alg:cut_qaoa`, `alg:random_cut_qaoa`,
`main.tex:242-263`). -/
noncomputable def twoParamQAOAState (H₁ H₂ : Matrix (V → Bool) (V → Bool) ℂ) :
    {p : ℕ} → (Fin p → ℝ) → (Fin p → ℝ) → (Fin p → ℝ) → EuclideanSpace ℂ (V → Bool)
  | 0, _, _, _ => plusState V
  | p + 1, γ₁, γ₂, β =>
      Matrix.toEuclideanCLM (𝕜 := ℂ)
        (mixerOp V (β (Fin.last p)) *
          twoParamPhaseOp H₁ H₂ (γ₁ (Fin.last p)) (γ₂ (Fin.last p)))
        (twoParamQAOAState H₁ H₂ (Fin.init γ₁) (Fin.init γ₂) (Fin.init β))

@[simp]
theorem twoParamQAOAState_zero (H₁ H₂ : Matrix (V → Bool) (V → Bool) ℂ)
    (γ₁ γ₂ β : Fin 0 → ℝ) : twoParamQAOAState H₁ H₂ γ₁ γ₂ β = plusState V := by
  rfl

@[simp]
theorem twoParamQAOAState_succ (H₁ H₂ : Matrix (V → Bool) (V → Bool) ℂ) {p : ℕ}
    (γ₁ γ₂ β : Fin (p + 1) → ℝ) :
    twoParamQAOAState H₁ H₂ γ₁ γ₂ β =
      Matrix.toEuclideanCLM (𝕜 := ℂ)
        (mixerOp V (β (Fin.last p)) *
          twoParamPhaseOp H₁ H₂ (γ₁ (Fin.last p)) (γ₂ (Fin.last p)))
        (twoParamQAOAState H₁ H₂ (Fin.init γ₁) (Fin.init γ₂) (Fin.init β)) := by
  rfl

/-- Standard `p`-level QAOA trial state on graph `G` (`main.tex:62, 83`). -/
noncomputable abbrev standardQAOAState (G : SimpleGraph V) [DecidableRel G.Adj] {p : ℕ}
    (γ β : Fin p → ℝ) : EuclideanSpace ℂ (V → Bool) :=
  qaoaTrialState (maxCutHamiltonian G) γ β

/-- Algorithm 1 (Sparse QAOA) `p`-level trial state (`alg:sparse_qaoa`, `main.tex:160-169`):
uses `cutSubgraph G x₀` as the phase-operator Hamiltonian. -/
noncomputable abbrev sparseQAOAState (G : SimpleGraph V) [DecidableRel G.Adj]
    (x₀ : V → Bool) {p : ℕ} (γ β : Fin p → ℝ) : EuclideanSpace ℂ (V → Bool) :=
  qaoaTrialState (maxCutHamiltonian (cutSubgraph G x₀)) γ β

/-- Algorithm 3 (Cut QAOA) `p`-level trial state (`alg:cut_qaoa`, `main.tex:244-252`):
assigns `γ₁` to cut edges of `x₀` and `γ₂` to non-cut edges of `x₀`. -/
noncomputable abbrev cutQAOAState (G : SimpleGraph V) [DecidableRel G.Adj]
    (x₀ : V → Bool) {p : ℕ} (γ₁ γ₂ β : Fin p → ℝ) : EuclideanSpace ℂ (V → Bool) :=
  twoParamQAOAState (maxCutHamiltonian (cutSubgraph G x₀))
    (maxCutHamiltonian (nonCutSubgraph G x₀)) γ₁ γ₂ β

theorem cutQAOAState_succ (G : SimpleGraph V) [DecidableRel G.Adj] (x₀ : V → Bool) {p : ℕ}
    (γ₁ γ₂ β : Fin (p + 1) → ℝ) :
    cutQAOAState G x₀ γ₁ γ₂ β =
      Matrix.toEuclideanCLM (𝕜 := ℂ)
        (mixerOp V (β (Fin.last p)) *
          twoParamPhaseOp (maxCutHamiltonian (cutSubgraph G x₀))
            (maxCutHamiltonian (nonCutSubgraph G x₀)) (γ₁ (Fin.last p)) (γ₂ (Fin.last p)))
        (cutQAOAState G x₀ (Fin.init γ₁) (Fin.init γ₂) (Fin.init β)) :=
  twoParamQAOAState_succ _ _ γ₁ γ₂ β

/-- Algorithm 4 (Random Cut QAOA) `p`-level trial state for a selected subset `S` of edges
(`alg:random_cut_qaoa`, `main.tex:254-263`): assigns `γ₁` to edges `e ∈ S` and `γ₂` to remaining
edges `e ∉ S`. -/
noncomputable abbrev randomCutQAOAState (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset (Sym2 V)) {p : ℕ} (γ₁ γ₂ β : Fin p → ℝ) : EuclideanSpace ℂ (V → Bool) :=
  twoParamQAOAState (maxCutHamiltonian (keepEdgeFinset G S))
    (maxCutHamiltonian (removeEdgeFinset G S)) γ₁ γ₂ β

theorem norm_qaoaTrialState {H : Matrix (V → Bool) (V → Bool) ℂ} (hH : H.IsHermitian) :
    ∀ {p : ℕ} (γ β : Fin p → ℝ), ‖qaoaTrialState H γ β‖ = 1
  | 0, _, _ => norm_plusState
  | p + 1, γ, β => by
    simp only [qaoaTrialState_succ]
    have hU : mixerOp V (β (Fin.last p)) * phaseOp H (γ (Fin.last p)) ∈
        Matrix.unitaryGroup (V → Bool) ℂ :=
      Submonoid.mul_mem _ (mixerOp_mem_unitaryGroup _) (phaseOp_mem_unitaryGroup hH _)
    rw [(Matrix.mem_unitaryGroup_iff_forall_norm_toEuclideanCLM _).mp hU,
      norm_qaoaTrialState hH]

theorem norm_twoParamQAOAState {H₁ H₂ : Matrix (V → Bool) (V → Bool) ℂ} (h₁ : H₁.IsHermitian)
    (h₂ : H₂.IsHermitian) :
    ∀ {p : ℕ} (γ₁ γ₂ β : Fin p → ℝ), ‖twoParamQAOAState H₁ H₂ γ₁ γ₂ β‖ = 1
  | 0, _, _, _ => norm_plusState
  | p + 1, γ₁, γ₂, β => by
    simp only [twoParamQAOAState_succ]
    have hU : mixerOp V (β (Fin.last p)) *
        twoParamPhaseOp H₁ H₂ (γ₁ (Fin.last p)) (γ₂ (Fin.last p)) ∈
        Matrix.unitaryGroup (V → Bool) ℂ :=
      Submonoid.mul_mem _ (mixerOp_mem_unitaryGroup _)
        (twoParamPhaseOp_mem_unitaryGroup h₁ h₂ _ _)
    rw [(Matrix.mem_unitaryGroup_iff_forall_norm_toEuclideanCLM _).mp hU,
      norm_twoParamQAOAState h₁ h₂]

/-- Real expectation value `Re ⟨ψ | H | ψ⟩` of an observable matrix `H` in state `ψ`
(`main.tex:66`). -/
noncomputable def expectation (H : Matrix (V → Bool) (V → Bool) ℂ)
    (ψ : EuclideanSpace ℂ (V → Bool)) : ℝ :=
  (inner ℂ ψ (Matrix.toEuclideanCLM (𝕜 := ℂ) H ψ)).re

theorem expectation_diagonal (f : (V → Bool) → ℝ) (ψ : EuclideanSpace ℂ (V → Bool)) :
    expectation (Matrix.diagonal fun x ↦ (f x : ℂ)) ψ = ∑ x : V → Bool, f x * ‖ψ.ofLp x‖ ^ 2 := by
  rw [expectation, EuclideanSpace.inner_eq_star_dotProduct, Matrix.ofLp_toEuclideanCLM]
  simp only [dotProduct, Matrix.mulVec_diagonal, Pi.star_apply, Complex.star_def,
    Complex.re_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hmul : (f x : ℂ) * ψ.ofLp x * starRingEnd ℂ (ψ.ofLp x) =
      ((f x * ‖ψ.ofLp x‖ ^ 2 : ℝ) : ℂ) := by
    rw [mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_mul,
      Complex.ofReal_pow]
  rw [hmul, Complex.ofReal_re]

theorem expectation_maxCut (G : SimpleGraph V) [DecidableRel G.Adj]
    (ψ : EuclideanSpace ℂ (V → Bool)) :
    expectation (maxCutHamiltonian G) ψ = ∑ x : V → Bool, (cutValue G x : ℝ) * ‖ψ.ofLp x‖ ^ 2 := by
  rw [maxCutHamiltonian_eq_diagonal]
  exact expectation_diagonal (fun x ↦ (cutValue G x : ℝ)) ψ

theorem expectation_maxCut_nonneg (G : SimpleGraph V) [DecidableRel G.Adj]
    (ψ : EuclideanSpace ℂ (V → Bool)) : 0 ≤ expectation (maxCutHamiltonian G) ψ := by
  rw [expectation_maxCut]
  exact Finset.sum_nonneg fun x _ ↦ by positivity

theorem expectation_maxCut_le_maxCutValue (G : SimpleGraph V) [DecidableRel G.Adj]
    {ψ : EuclideanSpace ℂ (V → Bool)} (hψ : ‖ψ‖ = 1) :
    expectation (maxCutHamiltonian G) ψ ≤ (maxCutValue G : ℝ) := by
  rw [expectation_maxCut]
  calc
    ∑ x : V → Bool, (cutValue G x : ℝ) * ‖ψ.ofLp x‖ ^ 2
      ≤ ∑ x : V → Bool, (maxCutValue G : ℝ) * ‖ψ.ofLp x‖ ^ 2 := by
        refine Finset.sum_le_sum fun x _ ↦ ?_
        have hle : (cutValue G x : ℝ) ≤ (maxCutValue G : ℝ) :=
          Nat.cast_le.mpr (cutValue_le_maxCutValue G x)
        exact mul_le_mul_of_nonneg_right hle (sq_nonneg _)
    _ = (maxCutValue G : ℝ) * ∑ x : V → Bool, ‖ψ.ofLp x‖ ^ 2 := by
        rw [← Finset.mul_sum]
    _ = (maxCutValue G : ℝ) := by
        rw [← EuclideanSpace.norm_sq_eq, hψ, one_pow, mul_one]

theorem expectation_maxCut_smul_unit (G : SimpleGraph V) [DecidableRel G.Adj]
    {c : ℂ} (hc : ‖c‖ = 1) (ψ : EuclideanSpace ℂ (V → Bool)) :
    expectation (maxCutHamiltonian G) (c • ψ) = expectation (maxCutHamiltonian G) ψ := by
  simp only [expectation_maxCut, PiLp.smul_apply, smul_eq_mul, norm_mul, hc, one_mul]

/-- The MaxCut approximation ratio `ρ = ⟨ψ | H_G | ψ⟩ / C_max` (`eq:approximationratio`,
`main.tex:72`). -/
noncomputable def approxRatio (G : SimpleGraph V) [DecidableRel G.Adj]
    (ψ : EuclideanSpace ℂ (V → Bool)) : ℝ :=
  expectation (maxCutHamiltonian G) ψ / (maxCutValue G : ℝ)

theorem approxRatio_nonneg (G : SimpleGraph V) [DecidableRel G.Adj]
    (ψ : EuclideanSpace ℂ (V → Bool)) : 0 ≤ approxRatio G ψ :=
  div_nonneg (expectation_maxCut_nonneg G ψ) (Nat.cast_nonneg _)

theorem approxRatio_le_one (G : SimpleGraph V) [DecidableRel G.Adj]
    {ψ : EuclideanSpace ℂ (V → Bool)} (hψ : ‖ψ‖ = 1) : approxRatio G ψ ≤ 1 := by
  by_cases h0 : maxCutValue G = 0
  · simp [approxRatio, h0]
  · have hpos : (0 : ℝ) < (maxCutValue G : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0)
    exact (div_le_one hpos).mpr (expectation_maxCut_le_maxCutValue G hψ)

/-- A unit state `ψ` achieves full expectation `C_max` iff its support is contained in
`optimalCuts G`. -/
theorem expectation_maxCut_eq_maxCutValue_iff (G : SimpleGraph V) [DecidableRel G.Adj]
    {ψ : EuclideanSpace ℂ (V → Bool)} (hψ : ‖ψ‖ = 1) :
    expectation (maxCutHamiltonian G) ψ = (maxCutValue G : ℝ) ↔
      ∀ x : V → Bool, x ∉ optimalCuts G → ψ.ofLp x = 0 := by
  have hnorm_sum : (∑ x : V → Bool, ‖ψ.ofLp x‖ ^ 2) = 1 := by
    rw [← EuclideanSpace.norm_sq_eq, hψ, one_pow]
  rw [expectation_maxCut]
  have hdiff :
      (maxCutValue G : ℝ) - ∑ x : V → Bool, (cutValue G x : ℝ) * ‖ψ.ofLp x‖ ^ 2 =
        ∑ x : V → Bool, ((maxCutValue G : ℝ) - (cutValue G x : ℝ)) * ‖ψ.ofLp x‖ ^ 2 := by
    calc
      (maxCutValue G : ℝ) - ∑ x : V → Bool, (cutValue G x : ℝ) * ‖ψ.ofLp x‖ ^ 2
        = (maxCutValue G : ℝ) * (∑ x : V → Bool, ‖ψ.ofLp x‖ ^ 2) -
            ∑ x : V → Bool, (cutValue G x : ℝ) * ‖ψ.ofLp x‖ ^ 2 := by
          rw [hnorm_sum, mul_one]
      _ = ∑ x : V → Bool, ((maxCutValue G : ℝ) - (cutValue G x : ℝ)) * ‖ψ.ofLp x‖ ^ 2 := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun x _ ↦ by ring
  constructor
  · intro heq x hx
    have hzero :
        ∑ y : V → Bool, ((maxCutValue G : ℝ) - (cutValue G y : ℝ)) * ‖ψ.ofLp y‖ ^ 2 = 0 := by
      linarith
    have hnonneg : ∀ y ∈ (Finset.univ : Finset (V → Bool)),
        0 ≤ ((maxCutValue G : ℝ) - (cutValue G y : ℝ)) * ‖ψ.ofLp y‖ ^ 2 := by
      intro y _
      have hle : (cutValue G y : ℝ) ≤ (maxCutValue G : ℝ) :=
        Nat.cast_le.mpr (cutValue_le_maxCutValue G y)
      exact mul_nonneg (sub_nonneg.mpr hle) (sq_nonneg _)
    have hx0 := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hzero x (Finset.mem_univ x)
    have hne : (maxCutValue G : ℝ) - (cutValue G x : ℝ) ≠ 0 := by
      intro hsub
      apply hx
      rw [mem_optimalCuts_iff]
      have : (cutValue G x : ℝ) = (maxCutValue G : ℝ) := by linarith
      exact_mod_cast this
    have hsq0 : ‖ψ.ofLp x‖ ^ 2 = 0 := (mul_eq_zero.mp hx0).resolve_left hne
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
  · intro hsupp
    have hzero :
        ∑ y : V → Bool, ((maxCutValue G : ℝ) - (cutValue G y : ℝ)) * ‖ψ.ofLp y‖ ^ 2 = 0 := by
      refine Finset.sum_eq_zero fun y _ ↦ ?_
      by_cases hy : y ∈ optimalCuts G
      · rw [(mem_optimalCuts_iff G y).mp hy, sub_self, zero_mul]
      · rw [hsupp y hy, norm_zero, zero_pow two_ne_zero, mul_zero]
    linarith

theorem expectation_maxCut_plusState (G : SimpleGraph V) [DecidableRel G.Adj] :
    expectation (maxCutHamiltonian G) (plusState V) = (G.edgeFinset.card : ℝ) / 2 := by
  rw [expectation_maxCut]
  have hpos : (0 : ℝ) < (2 : ℝ) ^ Fintype.card V := by positivity
  have hnorm : ∀ x : V → Bool, ‖(plusState V).ofLp x‖ ^ 2 = ((2 : ℝ) ^ Fintype.card V)⁻¹ := by
    intro x
    simp only [plusState_apply, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), inv_pow, Real.sq_sqrt hpos.le]
  simp_rw [hnorm, ← Finset.sum_mul]
  have hsum : (∑ x : V → Bool, (cutValue G x : ℝ)) =
      (G.edgeFinset.card : ℝ) * ((2 : ℝ) ^ Fintype.card V / 2) := by
    have hnat : (∑ x : V → Bool, cutValue G x) * 2 =
        G.edgeFinset.card * 2 ^ Fintype.card V := by
      simp only [cutValue, cutEdges, Finset.card_eq_sum_ones]
      simp_rw [Finset.sum_filter]
      rw [Finset.sum_comm, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun e he ↦ ?_
      rw [one_mul]
      induction e using Sym2.ind with
      | _ u v =>
        have huv : u ≠ v := G.ne_of_adj (SimpleGraph.mem_edgeFinset.mp he)
        let flipU : (V → Bool) → (V → Bool) := fun x w ↦ if w = u then !x w else x w
        have hflip_inv : Function.Involutive flipU := by
          intro x
          ext w
          by_cases hw : w = u <;> simp [flipU, hw]
        have hflip_cut : ∀ x : V → Bool,
            isCutEdge (flipU x) s(u, v) = !(isCutEdge x s(u, v)) := by
          intro x
          simp only [isCutEdge_mk, flipU, ite_true, ite_eq_right huv.symm]
          cases x u <;> cases x v <;> rfl
        have hpart :
            (∑ x : V → Bool, if isCutEdge x s(u, v) = true then 1 else 0) +
              (∑ x : V → Bool, if isCutEdge x s(u, v) = false then 1 else 0) =
              2 ^ Fintype.card V := by
          rw [← Finset.sum_add_distrib]
          calc
            ∑ x : V → Bool, ((if isCutEdge x s(u, v) = true then 1 else 0) +
                if isCutEdge x s(u, v) = false then 1 else 0)
              = ∑ _x : V → Bool, (1 : ℕ) := by
                refine Finset.sum_congr rfl fun x _ ↦ ?_
                cases isCutEdge x s(u, v) <;> simp
            _ = 2 ^ Fintype.card V := by
                simp [Fintype.card_bool]
        have heq_counts :
            (∑ x : V → Bool, if isCutEdge x s(u, v) = false then 1 else 0) =
              ∑ x : V → Bool, if isCutEdge x s(u, v) = true then 1 else 0 := by
          refine Fintype.sum_equiv hflip_inv.toPerm _ _ fun x ↦ ?_
          simp only [Function.Involutive.coe_toPerm, hflip_cut]
          cases isCutEdge x s(u, v) <;> simp
        rw [heq_counts] at hpart
        omega
    have hreal : ((∑ x : V → Bool, cutValue G x : ℕ) : ℝ) * 2 =
        (G.edgeFinset.card : ℝ) * (2 : ℝ) ^ Fintype.card V := by
      exact_mod_cast hnat
    rw [Nat.cast_sum] at hreal
    linarith
  rw [hsum]
  field_simp [hpos.ne']

/-- Optimal `p`-level QAOA expected objective value over all parameter vectors `(γ, β)`
(`main.tex:66`). -/
noncomputable def optQAOAExpectation (Hobj Hphase : Matrix (V → Bool) (V → Bool) ℂ) (p : ℕ) : ℝ :=
  sSup (Set.range fun params : (Fin p → ℝ) × (Fin p → ℝ) ↦
    expectation Hobj (qaoaTrialState Hphase params.1 params.2))

/-- Optimal `p`-level two-parameter QAOA expected objective value over all `(γ₁, γ₂, β)`
(`alg:cut_qaoa`, `alg:random_cut_qaoa`, `main.tex:250, 261`). -/
noncomputable def optTwoParamQAOAExpectation
    (Hobj H₁ H₂ : Matrix (V → Bool) (V → Bool) ℂ) (p : ℕ) : ℝ :=
  sSup (Set.range fun params : (Fin p → ℝ) × (Fin p → ℝ) × (Fin p → ℝ) ↦
    expectation Hobj (twoParamQAOAState H₁ H₂ params.1 params.2.1 params.2.2))

/-- Optimal `p`-level approximation ratio `sup_{γ, β} ⟨H_G⟩_p / C_max` (`main.tex:72`). -/
noncomputable def optQAOAApproxRatio (G : SimpleGraph V) [DecidableRel G.Adj]
    (Hphase : Matrix (V → Bool) (V → Bool) ℂ) (p : ℕ) : ℝ :=
  optQAOAExpectation (maxCutHamiltonian G) Hphase p / (maxCutValue G : ℝ)

theorem optQAOAApproxRatio_eq (G : SimpleGraph V) [DecidableRel G.Adj]
    (Hphase : Matrix (V → Bool) (V → Bool) ℂ) (p : ℕ) :
    optQAOAApproxRatio G Hphase p =
      optQAOAExpectation (maxCutHamiltonian G) Hphase p / (maxCutValue G : ℝ) := by
  rfl

/-- Optimal `p`-level two-parameter QAOA approximation ratio (`main.tex:72, 242`). -/
noncomputable def optTwoParamQAOAApproxRatio (G : SimpleGraph V) [DecidableRel G.Adj]
    (H₁ H₂ : Matrix (V → Bool) (V → Bool) ℂ) (p : ℕ) : ℝ :=
  optTwoParamQAOAExpectation (maxCutHamiltonian G) H₁ H₂ p / (maxCutValue G : ℝ)

theorem bddAbove_range_qaoaExpectation (G : SimpleGraph V) [DecidableRel G.Adj]
    {Hphase : Matrix (V → Bool) (V → Bool) ℂ} (hH : Hphase.IsHermitian) (p : ℕ) :
    BddAbove (Set.range fun params : (Fin p → ℝ) × (Fin p → ℝ) ↦
      expectation (maxCutHamiltonian G) (qaoaTrialState Hphase params.1 params.2)) := by
  refine ⟨(maxCutValue G : ℝ), ?_⟩
  rintro _ ⟨⟨γ, β⟩, rfl⟩
  exact expectation_maxCut_le_maxCutValue G (norm_qaoaTrialState hH γ β)

theorem bddAbove_range_twoParamQAOAExpectation (G : SimpleGraph V) [DecidableRel G.Adj]
    {H₁ H₂ : Matrix (V → Bool) (V → Bool) ℂ} (h₁ : H₁.IsHermitian) (h₂ : H₂.IsHermitian) (p : ℕ) :
    BddAbove (Set.range fun params : (Fin p → ℝ) × (Fin p → ℝ) × (Fin p → ℝ) ↦
      expectation (maxCutHamiltonian G)
        (twoParamQAOAState H₁ H₂ params.1 params.2.1 params.2.2)) := by
  refine ⟨(maxCutValue G : ℝ), ?_⟩
  rintro _ ⟨⟨γ₁, γ₂, β⟩, rfl⟩
  exact expectation_maxCut_le_maxCutValue G (norm_twoParamQAOAState h₁ h₂ γ₁ γ₂ β)

theorem expectation_le_optQAOAExpectation (G : SimpleGraph V) [DecidableRel G.Adj]
    {Hphase : Matrix (V → Bool) (V → Bool) ℂ} (hH : Hphase.IsHermitian) {p : ℕ}
    (γ β : Fin p → ℝ) :
    expectation (maxCutHamiltonian G) (qaoaTrialState Hphase γ β) ≤
      optQAOAExpectation (maxCutHamiltonian G) Hphase p :=
  le_csSup (bddAbove_range_qaoaExpectation G hH p) ⟨(γ, β), rfl⟩

theorem optQAOAExpectation_le_of_forall (G : SimpleGraph V) [DecidableRel G.Adj]
    (Hphase : Matrix (V → Bool) (V → Bool) ℂ) (p : ℕ) {M : ℝ}
    (hM : ∀ γ β : Fin p → ℝ, expectation (maxCutHamiltonian G) (qaoaTrialState Hphase γ β) ≤ M) :
    optQAOAExpectation (maxCutHamiltonian G) Hphase p ≤ M := by
  apply csSup_le
  · exact ⟨_, ⟨(0, 0), rfl⟩⟩
  · rintro _ ⟨⟨γ, β⟩, rfl⟩
    exact hM γ β

theorem expectation_le_optTwoParamQAOAExpectation (G : SimpleGraph V) [DecidableRel G.Adj]
    {H₁ H₂ : Matrix (V → Bool) (V → Bool) ℂ} (h₁ : H₁.IsHermitian) (h₂ : H₂.IsHermitian) {p : ℕ}
    (γ₁ γ₂ β : Fin p → ℝ) :
    expectation (maxCutHamiltonian G) (twoParamQAOAState H₁ H₂ γ₁ γ₂ β) ≤
      optTwoParamQAOAExpectation (maxCutHamiltonian G) H₁ H₂ p :=
  le_csSup (bddAbove_range_twoParamQAOAExpectation G h₁ h₂ p) ⟨(γ₁, γ₂, β), rfl⟩

theorem optTwoParamQAOAExpectation_le_of_forall (G : SimpleGraph V) [DecidableRel G.Adj]
    (H₁ H₂ : Matrix (V → Bool) (V → Bool) ℂ) (p : ℕ) {M : ℝ}
    (hM : ∀ γ₁ γ₂ β : Fin p → ℝ,
      expectation (maxCutHamiltonian G) (twoParamQAOAState H₁ H₂ γ₁ γ₂ β) ≤ M) :
    optTwoParamQAOAExpectation (maxCutHamiltonian G) H₁ H₂ p ≤ M := by
  apply csSup_le
  · exact ⟨_, ⟨(0, 0, 0), rfl⟩⟩
  · rintro _ ⟨⟨γ₁, γ₂, β⟩, rfl⟩
    exact hM γ₁ γ₂ β

theorem optQAOAExpectation_le_maxCutValue (G : SimpleGraph V) [DecidableRel G.Adj]
    {Hphase : Matrix (V → Bool) (V → Bool) ℂ} (hH : Hphase.IsHermitian) (p : ℕ) :
    optQAOAExpectation (maxCutHamiltonian G) Hphase p ≤ (maxCutValue G : ℝ) :=
  optQAOAExpectation_le_of_forall G Hphase p fun γ β ↦
    expectation_maxCut_le_maxCutValue G (norm_qaoaTrialState hH γ β)

theorem optTwoParamQAOAExpectation_le_maxCutValue (G : SimpleGraph V) [DecidableRel G.Adj]
    {H₁ H₂ : Matrix (V → Bool) (V → Bool) ℂ} (h₁ : H₁.IsHermitian) (h₂ : H₂.IsHermitian) (p : ℕ) :
    optTwoParamQAOAExpectation (maxCutHamiltonian G) H₁ H₂ p ≤ (maxCutValue G : ℝ) :=
  optTwoParamQAOAExpectation_le_of_forall G H₁ H₂ p fun γ₁ γ₂ β ↦
    expectation_maxCut_le_maxCutValue G (norm_twoParamQAOAState h₁ h₂ γ₁ γ₂ β)

theorem optQAOAApproxRatio_le_of_expectation_le (G : SimpleGraph V) [DecidableRel G.Adj]
    {H₁ H₂ : Matrix (V → Bool) (V → Bool) ℂ} {p₁ p₂ : ℕ}
    (hle : optQAOAExpectation (maxCutHamiltonian G) H₁ p₁ ≤
      optQAOAExpectation (maxCutHamiltonian G) H₂ p₂) :
    optQAOAApproxRatio G H₁ p₁ ≤ optQAOAApproxRatio G H₂ p₂ :=
  div_le_div_of_nonneg_right hle (Nat.cast_nonneg _)

theorem optQAOAApproxRatio_le_twoParam_of_expectation_le (G : SimpleGraph V) [DecidableRel G.Adj]
    {Hphase H₁ H₂ : Matrix (V → Bool) (V → Bool) ℂ} {p : ℕ}
    (hle : optQAOAExpectation (maxCutHamiltonian G) Hphase p ≤
      optTwoParamQAOAExpectation (maxCutHamiltonian G) H₁ H₂ p) :
    optQAOAApproxRatio G Hphase p ≤ optTwoParamQAOAApproxRatio G H₁ H₂ p :=
  div_le_div_of_nonneg_right hle (Nat.cast_nonneg _)

end QAOAStates

end Papers.arxiv_2205_00118
