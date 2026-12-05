module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eammon Hart, Joshua A. McGinnis, "Physical
   Zero-knowledge Proofs for Flow Free, Hamiltonian Cycles, and Many-to-many k-disjoint Covering
   Paths", arXiv:2202.04113, https://arxiv.org/abs/2202.04113. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.Prod
public import Papers.arxiv_2202_04113.DisjointPathCoverZK

import Mathlib.Combinatorics.SimpleGraph.Walk.Operations

/-!
# Section 3: Physical Zero-Knowledge Proof for Flow Free

This module formalizes Section 3 (`main.tex:238-350`) and the Flow Free card-complexity bounds of
Section 4 (`main.tex:356`) of Hart and McGinnis (`arXiv:2202.04113`):

- `gridGraph m n`: the `m × n` rectangular grid adjacency graph, defined as the Cartesian product
  `SimpleGraph.pathGraph m □ SimpleGraph.pathGraph n` (`gridGraph_eq`), with exact vertex count
  `m * n` (`gridGraph_card_verts`) and exact edge count `(m - 1) * n + m * (n - 1)`
  (`gridGraph_card_edges`).
- `FlowFreePuzzle m n k`, `FlowFreeSolution P`, `FlowFreeDeployment m n k`,
  `honestFlowFreeDeployment`, `flowFreeAccepts`, `flowFreeProtocolView`, and `flowFreeSimulator`,
  instantiating the paired many-to-many `k`-disjoint covering path framework on `gridGraph m n`.
- **Lemma 3.1 (Perfect Completeness, `main.tex:307-318`)**: `flowFree_perfect_completeness` and
  transcript-level `flowFree_perfect_completeness_transcript`.
- **Lemma 3.2 (Perfect Soundness, `main.tex:320-333`)**: `flowFree_perfect_soundness` and
  contrapositive `flowFree_perfect_soundness_reject`.
- **Lemma 3.3 (Zero-Knowledge, `main.tex:335-349`)**: `flowFree_zero_knowledge`,
  `flowFree_witness_indistinguishable`, and `flowFree_posterior_eq_prior` (via
  `Cslib.Probability.PMF`).
- **Card Complexity (`main.tex:356`)**: `flowFreeEncodingCards_eq` (showing `k` cancels out) and
  `flowFreeTotalCards_theta_bounds` (`Θ((mn)^2)` cards).
- **Formalization Note (`main.tex:303`)**: `flowFree_literal_globalCheck_counterexample`, showing
  on an unsolvable `2 × 4` puzzle (`k = 2`) that the literal row-only global check
  (`dpcLiteralRowGlobalAccepts`) accepts a multi-heart cheating deployment rejected by the
  well-formed check (`flowFreeAccepts`).
- **Non-Degenerate Non-Simple Path Witness**: `flowFree_nonSimple_witness` on a `3 × 3` board with
  `k = 2`, explicitly exhibiting a valid Flow Free solution containing grid-adjacent cells along the
  same path (`main.tex:59-64`).
-/

public section

namespace Papers.arxiv_2202_04113

open SimpleGraph

/-! ### The `m × n` Rectangular Grid Graph -/

/-- The `m × n` rectangular grid adjacency graph (`pathGraph m □ pathGraph n`),
representing the cells (vertices) and interior walls (edges) of an `m × n` Flow Free board. -/
def gridGraph (m n : ℕ) : SimpleGraph (Fin m × Fin n) :=
  SimpleGraph.pathGraph m □ SimpleGraph.pathGraph n

/-- `gridGraph m n` is definitionally Mathlib's Cartesian product of path graphs. -/
theorem gridGraph_eq (m n : ℕ) :
    gridGraph m n = SimpleGraph.pathGraph m □ SimpleGraph.pathGraph n := by
  rfl

/-- Explicit adjacency characterization for `gridGraph m n`. -/
theorem gridGraph_adj {m n : ℕ} {x y : Fin m × Fin n} :
    (gridGraph m n).Adj x y ↔
      ((x.1.val + 1 = y.1.val ∨ y.1.val + 1 = x.1.val) ∧ x.2 = y.2) ∨
      ((x.2.val + 1 = y.2.val ∨ y.2.val + 1 = x.2.val) ∧ x.1 = y.1) := by
  rw [gridGraph_eq, SimpleGraph.boxProd_adj, SimpleGraph.pathGraph_adj, SimpleGraph.pathGraph_adj]

instance (m n : ℕ) : DecidableRel (gridGraph m n).Adj :=
  fun _ _ ↦ decidable_of_iff _ gridGraph_adj.symm

/-- An `m × n` Flow Free board has `m * n` cells. -/
theorem gridGraph_card_verts (m n : ℕ) : Fintype.card (Fin m × Fin n) = m * n := by
  simp

/-- Exact number of walls (edges) of an `m × n` grid graph: `(m - 1) * n + m * (n - 1)`. -/
theorem gridGraph_card_edges (m n : ℕ) :
    (gridGraph m n).edgeFinset.card = (m - 1) * n + m * (n - 1) := by
  have hcard :
      (Finset.univ : Finset ((Fin (m - 1) × Fin n) ⊕ (Fin m × Fin (n - 1)))).card =
        (m - 1) * n + m * (n - 1) := by
    simp [Finset.card_univ]
  rw [← hcard]
  symm
  refine Finset.card_bij
    (fun x _ ↦
      match x with
      | Sum.inl (i, j) => s((⟨i.val, by omega⟩, j), (⟨i.val + 1, by omega⟩, j))
      | Sum.inr (i, j) => s((i, ⟨j.val, by omega⟩), (i, ⟨j.val + 1, by omega⟩)))
    ?_ ?_ ?_
  · intro x _
    rw [SimpleGraph.mem_edgeFinset]
    cases x with
    | inl p =>
      rcases p with ⟨i, j⟩
      exact gridGraph_adj.mpr (Or.inl ⟨Or.inl rfl, rfl⟩)
    | inr p =>
      rcases p with ⟨i, j⟩
      exact gridGraph_adj.mpr (Or.inr ⟨Or.inl rfl, rfl⟩)
  · intro x _ y _ hxy
    cases x with
    | inl p =>
      rcases p with ⟨i₁, j₁⟩
      cases y with
      | inl q =>
        rcases q with ⟨i₂, j₂⟩
        simp only [Sym2.eq_iff, Prod.mk.injEq, Fin.mk.injEq] at hxy
        rcases hxy with ⟨⟨h1, h2⟩, _⟩ | ⟨⟨h1, _⟩, ⟨h3, _⟩⟩
        · congr 1; exact Prod.ext (Fin.ext h1) h2
        · omega
      | inr q =>
        rcases q with ⟨i₂, j₂⟩
        simp only [Sym2.eq_iff, Prod.mk.injEq] at hxy
        rcases hxy with ⟨⟨h1, _⟩, ⟨h3, _⟩⟩ | ⟨⟨h1, _⟩, ⟨h3, _⟩⟩
        · have hv1 := congrArg Fin.val h1
          have hv3 := congrArg Fin.val h3
          dsimp only at hv1 hv3; omega
        · have hv1 := congrArg Fin.val h1
          have hv3 := congrArg Fin.val h3
          dsimp only at hv1 hv3; omega
    | inr p =>
      rcases p with ⟨i₁, j₁⟩
      cases y with
      | inl q =>
        rcases q with ⟨i₂, j₂⟩
        simp only [Sym2.eq_iff, Prod.mk.injEq] at hxy
        rcases hxy with ⟨⟨h1, _⟩, ⟨h3, _⟩⟩ | ⟨⟨h1, _⟩, ⟨h3, _⟩⟩
        · have hv1 := congrArg Fin.val h1
          have hv3 := congrArg Fin.val h3
          dsimp only at hv1 hv3; omega
        · have hv1 := congrArg Fin.val h1
          have hv3 := congrArg Fin.val h3
          dsimp only at hv1 hv3; omega
      | inr q =>
        rcases q with ⟨i₂, j₂⟩
        simp only [Sym2.eq_iff, Prod.mk.injEq, Fin.mk.injEq] at hxy
        rcases hxy with ⟨⟨h1, h2⟩, _⟩ | ⟨⟨_, h2⟩, ⟨_, h4⟩⟩
        · congr 1; exact Prod.ext h1 (Fin.ext h2)
        · omega
  · intro e he
    rw [SimpleGraph.mem_edgeFinset] at he
    induction e using Sym2.ind with | _ a b =>
    have hadj : (gridGraph m n).Adj a b := he
    rw [gridGraph_adj] at hadj
    rcases hadj with ⟨hrow | hrow, hcol⟩ | ⟨hcol | hcol, hrow⟩
    · refine ⟨Sum.inl (⟨a.1.val, by omega⟩, a.2), Finset.mem_univ _, ?_⟩
      apply Sym2.eq_iff.mpr; left
      exact ⟨Prod.ext (Fin.ext rfl) rfl, Prod.ext (Fin.ext hrow) hcol⟩
    · refine ⟨Sum.inl (⟨b.1.val, by omega⟩, b.2), Finset.mem_univ _, ?_⟩
      apply Sym2.eq_iff.mpr; right
      exact ⟨Prod.ext (Fin.ext rfl) rfl, Prod.ext (Fin.ext hrow) hcol.symm⟩
    · refine ⟨Sum.inr (a.1, ⟨a.2.val, by omega⟩), Finset.mem_univ _, ?_⟩
      apply Sym2.eq_iff.mpr; left
      exact ⟨Prod.ext rfl (Fin.ext rfl), Prod.ext hrow (Fin.ext hcol)⟩
    · refine ⟨Sum.inr (b.1, ⟨b.2.val, by omega⟩), Finset.mem_univ _, ?_⟩
      apply Sym2.eq_iff.mpr; right
      exact ⟨Prod.ext rfl (Fin.ext rfl), Prod.ext hrow.symm (Fin.ext hcol)⟩

/-! ### Flow Free Puzzle, Solution, Deployment, and Security (Lemmas 3.1–3.3) -/

/-- An `m × n` Flow Free puzzle with `k ≥ 1` distinct pairs of terminal cells (`main.tex:59-64`). -/
abbrev FlowFreePuzzle (m n k : ℕ) : Type :=
  TerminalPairs (gridGraph m n) k

/-- A valid Flow Free solution (`main.tex:59-64`): `k` vertex-disjoint simple grid paths connecting
each terminal pair `(src i, snk i)` and covering every cell of the `m × n` board. Note that a path
is allowed to visit grid-adjacent cells without using the wall between them (non-simple paths in the
sense of `main.tex:59-64`). -/
abbrev FlowFreeSolution {m n k : ℕ} (P : FlowFreePuzzle m n k) : Type :=
  PairedDPC (gridGraph m n) P

/-- Raw physical card deployment on the walls of an `m × n` Flow Free board (`main.tex:241-252`):
each wall holds a Type I stack of `k` cards and a Type II stack of `m * n - k` cards. -/
abbrev FlowFreeDeployment (m n k : ℕ) : Type :=
  DPCDeployment (gridGraph m n) k

/-- Honest prover card deployment for a Flow Free solution `sol`. -/
noncomputable abbrev honestFlowFreeDeployment {m n k : ℕ} {P : FlowFreePuzzle m n k}
    (sol : FlowFreeSolution P) : FlowFreeDeployment m n k :=
  honestPairedDeployment (gridGraph m n) sol

/-- Deterministic verifier acceptance predicate for the Flow Free protocol (Section 3,
`main.tex:254-304`). -/
abbrev flowFreeAccepts {m n k : ℕ} (P : FlowFreePuzzle m n k)
    (D : FlowFreeDeployment m n k) : Prop :=
  pairedDPCAccepts (gridGraph m n) P D

/-- Full verifier transcript type for the Flow Free protocol. -/
abbrev FlowFreeTranscript {m n k : ℕ} (P : FlowFreePuzzle m n k) : Type :=
  PairedDPCProtocolTranscript (gridGraph m n) P

/-- Complete verifier transcript distribution for the Flow Free protocol under any public cell-wall
enumerations `orderV` and global wall enumeration `orderE`. -/
noncomputable abbrev flowFreeProtocolView {m n k : ℕ} (P : FlowFreePuzzle m n k)
    (orderV : ∀ v : Fin m × Fin n,
      Fin ((gridGraph m n).degree v) ≃ (gridGraph m n).incidenceSet v)
    (orderE : Fin (Fintype.card (gridGraph m n).edgeSet) ≃ (gridGraph m n).edgeSet)
    (D : FlowFreeDeployment m n k) : PMF (FlowFreeTranscript P) :=
  pairedDPCProtocolView (gridGraph m n) P orderV orderE D

/-- Solution-independent simulator for the Flow Free protocol depending only on `(m, n, k, P)`. -/
noncomputable abbrev flowFreeSimulator {m n k : ℕ} (P : FlowFreePuzzle m n k) :
    PMF (FlowFreeTranscript P) :=
  pairedDPCSimulator (gridGraph m n) P

/-- **Lemma 3.1 (Perfect Completeness, `main.tex:307-318`)**: If the prover has a solution `sol` to
a Flow Free puzzle `P`, the verifier always accepts the honest card deployment. -/
theorem flowFree_perfect_completeness {m n k : ℕ} (P : FlowFreePuzzle m n k)
    (sol : FlowFreeSolution P) :
    flowFreeAccepts P (honestFlowFreeDeployment sol) :=
  pairedDPC_perfect_completeness (gridGraph m n) P sol

/-- Transcript-level Lemma 3.1: every transcript in the support of the honest Flow Free execution is
accepted by the verifier (acceptance probability 1). -/
theorem flowFree_perfect_completeness_transcript {m n k : ℕ} (P : FlowFreePuzzle m n k)
    (orderV : ∀ v : Fin m × Fin n,
      Fin ((gridGraph m n).degree v) ≃ (gridGraph m n).incidenceSet v)
    (orderE : Fin (Fintype.card (gridGraph m n).edgeSet) ≃ (gridGraph m n).edgeSet)
    (sol : FlowFreeSolution P)
    {tr : FlowFreeTranscript P}
    (htr : tr ∈ (flowFreeProtocolView P orderV orderE (honestFlowFreeDeployment sol)).support) :
    pairedDPCTranscriptAccepted tr :=
  pairedDPC_perfect_completeness_transcript (gridGraph m n) P orderV orderE sol htr

/-- **Lemma 3.2 (Perfect Soundness, `main.tex:320-333`)**: If any raw card deployment `D` is
accepted by the Flow Free verifier, then the puzzle `P` admits a valid Flow Free solution. -/
theorem flowFree_perfect_soundness {m n k : ℕ} (P : FlowFreePuzzle m n k)
    (D : FlowFreeDeployment m n k) (hacc : flowFreeAccepts P D) :
    Nonempty (FlowFreeSolution P) :=
  pairedDPC_perfect_soundness (gridGraph m n) P D hacc

/-- Contrapositive form of Lemma 3.2 (matching the exact wording of `main.tex:321`): if `P` has no
solution, then every card deployment is rejected by the verifier. -/
theorem flowFree_perfect_soundness_reject {m n k : ℕ} (P : FlowFreePuzzle m n k)
    (hno : IsEmpty (FlowFreeSolution P)) (D : FlowFreeDeployment m n k) :
    ¬ flowFreeAccepts P D :=
  pairedDPC_perfect_soundness_reject (gridGraph m n) P hno D

/-- **Lemma 3.3 (Zero-Knowledge, `main.tex:335-349`)**: For every Flow Free solution `sol` and
every public board layout `(orderV, orderE)`, the verifier's complete transcript distribution equals
the solution-independent simulator `flowFreeSimulator P`. -/
theorem flowFree_zero_knowledge {m n k : ℕ} (P : FlowFreePuzzle m n k)
    (orderV : ∀ v : Fin m × Fin n,
      Fin ((gridGraph m n).degree v) ≃ (gridGraph m n).incidenceSet v)
    (orderE : Fin (Fintype.card (gridGraph m n).edgeSet) ≃ (gridGraph m n).edgeSet)
    (sol : FlowFreeSolution P) :
    flowFreeProtocolView P orderV orderE (honestFlowFreeDeployment sol) =
      flowFreeSimulator P :=
  pairedDPC_zero_knowledge (gridGraph m n) P orderV orderE sol

/-- Witness indistinguishability corollary of Lemma 3.3: any two solutions to the same Flow Free
puzzle induce the exact same transcript distribution. -/
theorem flowFree_witness_indistinguishable {m n k : ℕ} (P : FlowFreePuzzle m n k)
    (orderV : ∀ v : Fin m × Fin n,
      Fin ((gridGraph m n).degree v) ≃ (gridGraph m n).incidenceSet v)
    (orderE : Fin (Fintype.card (gridGraph m n).edgeSet) ≃ (gridGraph m n).edgeSet)
    (sol₁ sol₂ : FlowFreeSolution P) :
    flowFreeProtocolView P orderV orderE (honestFlowFreeDeployment sol₁) =
      flowFreeProtocolView P orderV orderE (honestFlowFreeDeployment sol₂) :=
  pairedDPC_witness_indistinguishable (gridGraph m n) P orderV orderE sol₁ sol₂

/-- Bayesian zero-knowledge corollary of Lemma 3.3 (via `Cslib.Probability.PMF`): conditioning any
prior over Flow Free solutions on any realized transcript leaves the posterior equal to the
prior. -/
theorem flowFree_posterior_eq_prior {m n k : ℕ} (P : FlowFreePuzzle m n k)
    (orderV : ∀ v : Fin m × Fin n,
      Fin ((gridGraph m n).degree v) ≃ (gridGraph m n).incidenceSet v)
    (orderE : Fin (Fintype.card (gridGraph m n).edgeSet) ≃ (gridGraph m n).edgeSet)
    (prior : PMF (FlowFreeSolution P))
    (tr : FlowFreeTranscript P)
    (htr : tr ∈ (prior.bind fun s ↦
      flowFreeProtocolView P orderV orderE (honestFlowFreeDeployment s)).support) :
    Cslib.Probability.PMF.posteriorDist prior
      (fun s ↦ flowFreeProtocolView P orderV orderE (honestFlowFreeDeployment s))
      tr htr = prior :=
  pairedDPC_posterior_eq_prior (gridGraph m n) P orderV orderE prior tr htr

/-! ### Flow Free Card Complexity Bounds (Section 4, `main.tex:356`) -/

/-- Exact edge-deployed encoding card count on an `m × n` Flow Free board (`main.tex:356`):
for any `k ≤ m * n`, the parameter `k` cancels out completely (`k + (m * n - k) = m * n`), leaving
`((m - 1) * n + m * (n - 1)) * (m * n)` cards. -/
theorem flowFreeEncodingCards_eq (m n k : ℕ) (hk : k ≤ m * n) :
    dpcEncodingCards (gridGraph m n) k = ((m - 1) * n + m * (n - 1)) * (m * n) := by
  have hk' : k ≤ Fintype.card (Fin m × Fin n) := by simpa using hk
  rw [dpcEncodingCards_eq (gridGraph m n) hk', gridGraph_card_edges, gridGraph_card_verts]

/-- Section 4 Flow Free card complexity (`main.tex:356`): on any `m × n` grid with `m ≥ 2`, `n ≥ 2`
and `k ≤ m * n`, the total card count is `Θ((mn)^2)` — explicitly,
`(m * n) ^ 2 ≤ dpcTotalCards (gridGraph m n) k ≤ 6 * (m * n) ^ 2`. -/
theorem flowFreeTotalCards_theta_bounds (m n k : ℕ)
    (hm : 2 ≤ m) (hn : 2 ≤ n) (hk : k ≤ m * n) :
    (m * n) ^ 2 ≤ dpcTotalCards (gridGraph m n) k ∧
      dpcTotalCards (gridGraph m n) k ≤ 6 * (m * n) ^ 2 := by
  have hE_lo : m * n ≤ (gridGraph m n).edgeFinset.card := by
    rw [gridGraph_card_edges]
    have hprod : m + n ≤ m * n := by
      have : (m - 1) * (n - 1) ≥ 1 := Nat.mul_pos (by omega) (by omega)
      nlinarith
    have hm1 : (m - 1) * n + n = m * n := by
      have := Nat.sub_add_cancel (show 1 ≤ m by omega)
      nlinarith
    have hn1 : m * (n - 1) + m = m * n := by
      have := Nat.sub_add_cancel (show 1 ≤ n by omega)
      nlinarith
    omega
  have hE_hi : (gridGraph m n).edgeFinset.card ≤ 2 * (m * n) := by
    rw [gridGraph_card_edges]
    have h1 : (m - 1) * n ≤ m * n := Nat.mul_le_mul_right n (Nat.sub_le m 1)
    have h2 : m * (n - 1) ≤ m * n := Nat.mul_le_mul_left m (Nat.sub_le n 1)
    omega
  have hE_pos : 1 ≤ (gridGraph m n).edgeFinset.card := by
    have : 4 ≤ m * n := by nlinarith
    omega
  have hk' : k ≤ Fintype.card (Fin m × Fin n) := by simpa using hk
  have hbounds := dpcTotalCards_theta_bounds (gridGraph m n) hk' hE_pos
  rw [gridGraph_card_verts] at hbounds
  have hsq_lo : (m * n) ^ 2 ≤ (gridGraph m n).edgeFinset.card * (m * n) := by
    rw [sq]; exact Nat.mul_le_mul_right (m * n) hE_lo
  have hsq_hi : (gridGraph m n).edgeFinset.card * (m * n) ≤ 2 * (m * n) ^ 2 := by
    rw [sq]
    calc (gridGraph m n).edgeFinset.card * (m * n)
        ≤ (2 * (m * n)) * (m * n) := Nat.mul_le_mul_right (m * n) hE_hi
      _ = 2 * (m * n * (m * n)) := by ring
  constructor
  · omega
  · omega

/-! ### Formalization Note Counterexample: Literal Row-Only Global Check (`main.tex:303`) -/

private lemma walk_getVert_injective_ff {V : Type*} {G : SimpleGraph V} {u v : V}
    {p : G.Walk u v} (hp : p.IsPath) (a b : ℕ)
    (ha : a ≤ p.length) (hb : b ≤ p.length) (hab : p.getVert a = p.getVert b) : a = b := by
  have hinj := (Walk.isPath_iff_injective_get_support p).mp hp
  have h1 : p.support.get ⟨a, by rw [Walk.length_support]; omega⟩ =
      p.support.get ⟨b, by rw [Walk.length_support]; omega⟩ := by
    rw [← Walk.getVert_comp_val_eq_get_support]
    exact hab
  exact congrArg Fin.val (hinj h1)

/-- **Formalization Note (`main.tex:303`)**: On an unsolvable `2 × 4` Flow Free puzzle with `k = 2`
terminal pairs (`(0,0)-(0,1)` and `(1,0)-(1,1)`), the literal row-only global check
(`dpcLiteralRowGlobalAccepts`, checking only "1 heart per row" without checking stack validity on
columns) accepts a cheating deployment that places a multi-heart Type II stack `{4, 5, 6}` on a
4-cycle in columns 2–3, whereas the well-formed global check (`flowFreeAccepts`) rejects it as
guaranteed by `flowFree_perfect_soundness_reject`. -/
theorem flowFree_literal_globalCheck_counterexample :
    ∃ (P : FlowFreePuzzle 2 4 2) (D : FlowFreeDeployment 2 4 2),
      IsEmpty (FlowFreeSolution P) ∧
      (∀ i : Fin 2, dpcTerminalFixedAccepts (gridGraph 2 4) D (P.src i) i) ∧
      (∀ i : Fin 2, dpcTerminalFixedAccepts (gridGraph 2 4) D (P.snk i) i) ∧
      (∀ v : Fin 2 × Fin 4, ¬ P.IsTerminal v →
        dpcNonTerminalType1Accepts (gridGraph 2 4) D v ∧
        dpcNonTerminalType2Accepts (gridGraph 2 4) D v) ∧
      dpcLiteralRowGlobalAccepts (gridGraph 2 4) D ∧
      ¬ flowFreeAccepts P D := by
  let P : FlowFreePuzzle 2 4 2 :=
    { hk := by omega
      src := fun i ↦ if i = 0 then (0, 0) else (1, 0)
      snk := fun i ↦ if i = 0 then (0, 1) else (1, 1)
      src_injective := by intro a b h; fin_cases a <;> fin_cases b <;> simp_all
      snk_injective := by intro a b h; fin_cases a <;> fin_cases b <;> simp_all
      src_ne_snk := by intro a b; fin_cases a <;> fin_cases b <;> decide }
  -- Step 1: Prove `P` has no Flow Free solution by a cut argument across columns 1 and 2.
  have hEmpty : IsEmpty (FlowFreeSolution P) := by
    refine ⟨fun sol ↦ ?_⟩
    obtain ⟨i, hi_cov⟩ := sol.covers (0, 2)
    set p := sol.path i
    obtain ⟨m, hm_eq, hm_le⟩ := Walk.mem_support_iff_exists_getVert.mp hi_cov
    let S : Finset (Fin (p.length + 1)) :=
      Finset.univ.filter fun t ↦ 2 ≤ (p.getVert t.val).2.val
    have hS_ne : S.Nonempty := ⟨⟨m, by omega⟩, by simp [S, hm_eq]⟩
    let a : Fin (p.length + 1) := S.min' hS_ne
    let b : Fin (p.length + 1) := S.max' hS_ne
    have ha_mem : a ∈ S := Finset.min'_mem S hS_ne
    have hb_mem : b ∈ S := Finset.max'_mem S hS_ne
    have ha_ge2 : 2 ≤ (p.getVert a.val).2.val := (Finset.mem_filter.mp ha_mem).2
    have hb_ge2 : 2 ≤ (p.getVert b.val).2.val := (Finset.mem_filter.mp hb_mem).2
    have hab_le : a.val ≤ b.val := Finset.min'_le S b hb_mem
    have ha_pos : 0 < a.val := by
      by_contra h0
      have ha0 : a.val = 0 := by omega
      rw [ha0, Walk.getVert_zero] at ha_ge2
      fin_cases i <;> simp [P] at ha_ge2
    have hb_lt : b.val < p.length := by
      by_contra hge
      have hbL : b.val = p.length := by omega
      rw [hbL, Walk.getVert_length] at hb_ge2
      fin_cases i <;> simp [P] at hb_ge2
    have ha_prev_le1 : (p.getVert (a.val - 1)).2.val ≤ 1 := by
      by_contra hgt
      have hmem : (⟨a.val - 1, by omega⟩ : Fin (p.length + 1)) ∈ S := by
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]; omega
      have := Finset.min'_le S _ hmem
      have : a.val ≤ a.val - 1 := this
      omega
    have hb_next_le1 : (p.getVert (b.val + 1)).2.val ≤ 1 := by
      by_contra hgt
      have hmem : (⟨b.val + 1, by omega⟩ : Fin (p.length + 1)) ∈ S := by
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]; omega
      have := Finset.le_max' S _ hmem
      have : b.val + 1 ≤ b.val := this
      omega
    have hadj_a : (gridGraph 2 4).Adj (p.getVert (a.val - 1)) (p.getVert a.val) := by
      have h := Walk.adj_getVert_succ p (i := a.val - 1) (by omega)
      rwa [show a.val - 1 + 1 = a.val by omega] at h
    have hadj_b : (gridGraph 2 4).Adj (p.getVert b.val) (p.getVert (b.val + 1)) :=
      Walk.adj_getVert_succ p (i := b.val) hb_lt
    have ha_col1 : (p.getVert (a.val - 1)).2 = 1 := by
      rw [gridGraph_adj] at hadj_a
      ext
      rcases hadj_a with ⟨_, hcol⟩ | ⟨hcol | hcol, _⟩
      · have := congrArg Fin.val hcol; omega
      · omega
      · omega
    have hb_col1 : (p.getVert (b.val + 1)).2 = 1 := by
      rw [gridGraph_adj] at hadj_b
      ext
      rcases hadj_b with ⟨_, hcol⟩ | ⟨hcol | hcol, _⟩
      · have := congrArg Fin.val hcol; omega
      · omega
      · omega
    have hne_ab : p.getVert (a.val - 1) ≠ p.getVert (b.val + 1) := fun h ↦ by
      have hp_path : p.IsPath := sol.isPath i
      have := walk_getVert_injective_ff hp_path (a.val - 1) (b.val + 1)
        (by omega) (by omega) h
      omega
    have hsnk_mem : ∀ x : Fin 2 × Fin 4, x.2 = 1 → x = P.snk 0 ∨ x = P.snk 1 := by
      rintro ⟨r, c⟩ hc
      subst hc
      fin_cases r
      · left; rfl
      · right; rfl
    have hboth : P.snk 0 ∈ p.support ∧ P.snk 1 ∈ p.support := by
      have hma : p.getVert (a.val - 1) ∈ p.support := Walk.getVert_mem_support p (a.val - 1)
      have hmb : p.getVert (b.val + 1) ∈ p.support := Walk.getVert_mem_support p (b.val + 1)
      rcases hsnk_mem _ ha_col1 with ha0 | ha1 <;> rcases hsnk_mem _ hb_col1 with hb0 | hb1
      · exact (hne_ab (ha0.trans hb0.symm)).elim
      · exact ⟨ha0 ▸ hma, hb1 ▸ hmb⟩
      · exact ⟨hb0 ▸ hmb, ha1 ▸ hma⟩
      · exact (hne_ab (ha1.trans hb1.symm)).elim
    let j : Fin 2 := if i = 0 then 1 else 0
    have hij : i ≠ j := by fin_cases i <;> decide
    have hsnk_j_in_i : P.snk j ∈ (sol.path i).support := by
      fin_cases i
      · exact hboth.2
      · exact hboth.1
    exact sol.pairwiseDisjoint hij hsnk_j_in_i (Walk.end_mem_support (sol.path j))
  -- Step 2: Construct the cheating deployment with multi-heart Type II stack `{3, 4, 5}` on `e_c3`.
  let e_t0 : Sym2 (Fin 2 × Fin 4) := s((0, 0), (0, 1))
  let e_t1 : Sym2 (Fin 2 × Fin 4) := s((1, 0), (1, 1))
  let e_c0 : Sym2 (Fin 2 × Fin 4) := s((0, 2), (0, 3))
  let e_c1 : Sym2 (Fin 2 × Fin 4) := s((0, 3), (1, 3))
  let e_c2 : Sym2 (Fin 2 × Fin 4) := s((1, 3), (1, 2))
  let e_c3 : Sym2 (Fin 2 × Fin 4) := s((1, 2), (0, 2))
  have hN : Fintype.card (Fin 2 × Fin 4) - 2 = 6 := by decide
  let sMulti : CardStack (Fintype.card (Fin 2 × Fin 4) - 2) :=
    fun r ↦ if 3 ≤ r.val then .heart else .spade
  let D : FlowFreeDeployment 2 4 2 :=
    { type1 := fun e ↦
        if e.1 = e_t0 ∨ e.1 = e_c0 ∨ e.1 = e_c1 ∨ e.1 = e_c2 ∨ e.1 = e_c3 then
          encodeFin 2 (some 0)
        else if e.1 = e_t1 then
          encodeFin 2 (some 1)
        else
          encodeFin 2 none
      type2 := fun e ↦
        if e.1 = e_c0 then encodeFin _ (some ⟨0, by omega⟩)
        else if e.1 = e_c1 then encodeFin _ (some ⟨1, by omega⟩)
        else if e.1 = e_c2 then encodeFin _ (some ⟨2, by omega⟩)
        else if e.1 = e_c3 then sMulti
        else encodeFin _ none }
  have hAdj_t0 : e_t0 ∈ (gridGraph 2 4).edgeSet :=
    gridGraph_adj.mpr (Or.inr ⟨Or.inl rfl, rfl⟩)
  have hAdj_t1 : e_t1 ∈ (gridGraph 2 4).edgeSet :=
    gridGraph_adj.mpr (Or.inr ⟨Or.inl rfl, rfl⟩)
  have hAdj_c0 : e_c0 ∈ (gridGraph 2 4).edgeSet :=
    gridGraph_adj.mpr (Or.inr ⟨Or.inl rfl, rfl⟩)
  have hAdj_c1 : e_c1 ∈ (gridGraph 2 4).edgeSet :=
    gridGraph_adj.mpr (Or.inl ⟨Or.inl rfl, rfl⟩)
  have hAdj_c2 : e_c2 ∈ (gridGraph 2 4).edgeSet :=
    gridGraph_adj.mpr (Or.inr ⟨Or.inr rfl, rfl⟩)
  have hAdj_c3 : e_c3 ∈ (gridGraph 2 4).edgeSet :=
    gridGraph_adj.mpr (Or.inl ⟨Or.inr rfl, rfl⟩)
  -- Helper: check terminal fixed acceptance for a vertex whose unique active incident edge is `e₀`.
  have hTermCheck : ∀ (v : Fin 2 × Fin 4) (c : Fin 2) (e₀ : (gridGraph 2 4).incidenceSet v),
      D.type1 ⟨e₀.1, e₀.2.1⟩ = encodeFin 2 (some c) →
      (∀ e : (gridGraph 2 4).incidenceSet v, e ≠ e₀ → D.type1 ⟨e.1, e.2.1⟩ = encodeFin 2 none) →
      dpcTerminalFixedAccepts (gridGraph 2 4) D v c := by
    intro v c e₀ he0 hother
    rw [dpcTerminalFixedAccepts_iff]
    refine ⟨?_, fun c' hc' e ↦ ?_⟩
    · have hfilt : (Finset.univ.filter fun e : (gridGraph 2 4).incidenceSet v ↦
          D.type1 ⟨e.1, e.2.1⟩ c = .heart) = {e₀} := by
        ext e
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        by_cases he : e = e₀
        · subst he; simp [he0]
        · simp [hother e he, he]
      rw [hfilt, Finset.card_singleton]
    · by_cases he : e = e₀
      · subst he; rw [he0, encodeFin_some_of_ne hc']
      · rw [hother e he, encodeFin_none_apply]
  -- Helper: for any active edge `e` of `D`, `e.1` is one of the 6 marked edges.
  have hActive_cases : ∀ (e : (gridGraph 2 4).edgeSet),
      D.type1 e ≠ encodeFin 2 none →
      e.1 = e_t0 ∨ e.1 = e_t1 ∨ e.1 = e_c0 ∨ e.1 = e_c1 ∨ e.1 = e_c2 ∨ e.1 = e_c3 := by
    intro e hne
    dsimp only [D] at hne
    split_ifs at hne with h1 h2
    · rcases h1 with h | h | h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))
    · exact Or.inr (Or.inl h2)
    · exact (hne rfl).elim
  refine ⟨P, D, hEmpty, ?_, ?_, ?_, ?_, flowFree_perfect_soundness_reject P hEmpty D⟩
  · -- Sources `(0,0)` (col 0) and `(1,0)` (col 1).
    intro i
    fin_cases i
    · refine hTermCheck (0, 0) 0 ⟨e_t0, hAdj_t0, by simp [e_t0]⟩ (by simp [D]) fun e hne ↦ ?_
      by_contra hact
      rcases hActive_cases ⟨e.1, e.2.1⟩ hact with h | h | h | h | h | h
      · exact hne (Subtype.ext h)
      · have := e.2.2; rw [h] at this; simp [e_t1] at this
      · have := e.2.2; rw [h] at this; simp [e_c0] at this
      · have := e.2.2; rw [h] at this; simp [e_c1] at this
      · have := e.2.2; rw [h] at this; simp [e_c2] at this
      · have := e.2.2; rw [h] at this; simp [e_c3] at this
    · refine hTermCheck (1, 0) 1 ⟨e_t1, hAdj_t1, by simp [e_t1]⟩
        (by simp [D, e_t1, e_t0, e_c0, e_c1, e_c2, e_c3]) fun e hne ↦ ?_
      by_contra hact
      rcases hActive_cases ⟨e.1, e.2.1⟩ hact with h | h | h | h | h | h
      · have := e.2.2; rw [h] at this; simp [e_t0] at this
      · exact hne (Subtype.ext h)
      · have := e.2.2; rw [h] at this; simp [e_c0] at this
      · have := e.2.2; rw [h] at this; simp [e_c1] at this
      · have := e.2.2; rw [h] at this; simp [e_c2] at this
      · have := e.2.2; rw [h] at this; simp [e_c3] at this
  · -- Sinks `(0,1)` (col 0) and `(1,1)` (col 1).
    intro i
    fin_cases i
    · refine hTermCheck (0, 1) 0 ⟨e_t0, hAdj_t0, by simp [e_t0]⟩ (by simp [D]) fun e hne ↦ ?_
      by_contra hact
      rcases hActive_cases ⟨e.1, e.2.1⟩ hact with h | h | h | h | h | h
      · exact hne (Subtype.ext h)
      · have := e.2.2; rw [h] at this; simp [e_t1] at this
      · have := e.2.2; rw [h] at this; simp [e_c0] at this
      · have := e.2.2; rw [h] at this; simp [e_c1] at this
      · have := e.2.2; rw [h] at this; simp [e_c2] at this
      · have := e.2.2; rw [h] at this; simp [e_c3] at this
    · refine hTermCheck (1, 1) 1 ⟨e_t1, hAdj_t1, by simp [e_t1]⟩
        (by simp [D, e_t1, e_t0, e_c0, e_c1, e_c2, e_c3]) fun e hne ↦ ?_
      by_contra hact
      rcases hActive_cases ⟨e.1, e.2.1⟩ hact with h | h | h | h | h | h
      · have := e.2.2; rw [h] at this; simp [e_t0] at this
      · exact hne (Subtype.ext h)
      · have := e.2.2; rw [h] at this; simp [e_c0] at this
      · have := e.2.2; rw [h] at this; simp [e_c1] at this
      · have := e.2.2; rw [h] at this; simp [e_c2] at this
      · have := e.2.2; rw [h] at this; simp [e_c3] at this
  · -- Non-terminals: `(0,2)`, `(0,3)`, `(1,3)`, `(1,2)`.
    have hNonTermCheck : ∀ (v : Fin 2 × Fin 4) (e₁ e₂ : (gridGraph 2 4).incidenceSet v),
        e₁ ≠ e₂ →
        D.type1 ⟨e₁.1, e₁.2.1⟩ = encodeFin 2 (some 0) →
        D.type1 ⟨e₂.1, e₂.2.1⟩ = encodeFin 2 (some 0) →
        (∀ e : (gridGraph 2 4).incidenceSet v, e ≠ e₁ → e ≠ e₂ →
          D.type1 ⟨e.1, e.2.1⟩ = encodeFin 2 none) →
        adjacentCheckPasses (D.type2 ⟨e₁.1, e₁.2.1⟩) (D.type2 ⟨e₂.1, e₂.2.1⟩) →
        dpcNonTerminalType1Accepts (gridGraph 2 4) D v ∧
        dpcNonTerminalType2Accepts (gridGraph 2 4) D v := by
      intro v e₁ e₂ hne ht1₁ ht1₂ hother hadj12
      rw [dpcNonTerminalType1Accepts_iff, dpcNonTerminalType2Accepts_iff]
      refine ⟨⟨0, ?_, fun c' hc' e ↦ ?_⟩, fun c a₁ a₂ hne_a ha₁ ha₂ ↦ ?_⟩
      · have hfilt : (Finset.univ.filter fun e : (gridGraph 2 4).incidenceSet v ↦
            D.type1 ⟨e.1, e.2.1⟩ 0 = .heart) = {e₁, e₂} := by
          ext e
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton]
          by_cases h1 : e = e₁
          · subst h1; simp [ht1₁]
          · by_cases h2 : e = e₂
            · subst h2; simp [ht1₂]
            · simp [hother e h1 h2, h1, h2]
        rw [hfilt, Finset.card_pair hne]
      · by_cases h1 : e = e₁
        · subst h1; rw [ht1₁, encodeFin_some_of_ne hc']
        · by_cases h2 : e = e₂
          · subst h2; rw [ht1₂, encodeFin_some_of_ne hc']
          · rw [hother e h1 h2, encodeFin_none_apply]
      · have hmem : ∀ a : (gridGraph 2 4).incidenceSet v,
            D.type1 ⟨a.1, a.2.1⟩ c = .heart → a = e₁ ∨ a = e₂ := by
          intro a ha
          by_contra hnot
          push Not at hnot
          rw [hother a hnot.1 hnot.2, encodeFin_none_apply] at ha
          cases ha
        rcases hmem a₁ ha₁ with rfl | rfl <;> rcases hmem a₂ ha₂ with rfl | rfl
        · exact (hne_a rfl).elim
        · exact hadj12
        · exact (adjacentCheckPasses_comm _ _).mp hadj12
        · exact (hne_a rfl).elim
    rintro ⟨r, c⟩ hnt
    fin_cases r <;> fin_cases c
    · exact (hnt ((P.isTerminal_iff _).mpr (Or.inl ⟨0, rfl⟩))).elim
    · exact (hnt ((P.isTerminal_iff _).mpr (Or.inr ⟨0, rfl⟩))).elim
    · -- `(0, 2)`: incident active edges `e_c3` (multi-heart `{3,4,5}`) and `e_c0` (`{0}`).
      refine hNonTermCheck (0, 2) ⟨e_c3, hAdj_c3, by simp [e_c3]⟩ ⟨e_c0, hAdj_c0, by simp [e_c0]⟩
        (fun h ↦ by have := congrArg Subtype.val h; simp [e_c3, e_c0] at this)
        (by simp [D]) (by simp [D]) (fun e h1 h2 ↦ ?_) ?_
      · by_contra hact
        rcases hActive_cases ⟨e.1, e.2.1⟩ hact with h | h | h | h | h | h
        · have := e.2.2; rw [h] at this; simp [e_t0] at this
        · have := e.2.2; rw [h] at this; simp [e_t1] at this
        · exact h2 (Subtype.ext h)
        · have := e.2.2; rw [h] at this; simp [e_c1] at this
        · have := e.2.2; rw [h] at this; simp [e_c2] at this
        · exact h1 (Subtype.ext h)
      · refine Or.inr ⟨⟨5, by omega⟩, ?_, ?_⟩
        · simp [D, e_c3, e_c0, e_c1, e_c2, sMulti]
        · have hsh : shiftDownPerm (Fintype.card (Fin 2 × Fin 4) - 2) ⟨5, by omega⟩ =
              ⟨0, by omega⟩ := by
            apply Fin.ext; rw [shiftDownPerm_val]; dsimp only; rw [hN]
          simp [D, e_c0, shiftUp_apply, hsh]
    · -- `(0, 3)`: incident active edges `e_c0` (`{0}`) and `e_c1` (`{1}`).
      refine hNonTermCheck (0, 3) ⟨e_c0, hAdj_c0, by simp [e_c0]⟩ ⟨e_c1, hAdj_c1, by simp [e_c1]⟩
        (fun h ↦ by have := congrArg Subtype.val h; simp [e_c0, e_c1] at this)
        (by simp [D]) (by simp [D]) (fun e h1 h2 ↦ ?_) ?_
      · by_contra hact
        rcases hActive_cases ⟨e.1, e.2.1⟩ hact with h | h | h | h | h | h
        · have := e.2.2; rw [h] at this; simp [e_t0] at this
        · have := e.2.2; rw [h] at this; simp [e_t1] at this
        · exact h1 (Subtype.ext h)
        · exact h2 (Subtype.ext h)
        · have := e.2.2; rw [h] at this; simp [e_c2] at this
        · have := e.2.2; rw [h] at this; simp [e_c3] at this
      · refine Or.inr ⟨⟨0, by omega⟩, ?_, ?_⟩
        · simp [D, e_c0]
        · have hsh : shiftDownPerm (Fintype.card (Fin 2 × Fin 4) - 2) ⟨0, by omega⟩ =
              ⟨1, by omega⟩ := by
            apply Fin.ext; rw [shiftDownPerm_val]; dsimp only; rw [hN]
          simp [D, e_c1, e_c0, show e_c1 ≠ e_c0 by decide, shiftUp_apply, hsh]
    · exact (hnt ((P.isTerminal_iff _).mpr (Or.inl ⟨1, rfl⟩))).elim
    · exact (hnt ((P.isTerminal_iff _).mpr (Or.inr ⟨1, rfl⟩))).elim
    · -- `(1, 2)`: incident active edges `e_c2` (`{2}`) and `e_c3` (`{3,4,5}`).
      refine hNonTermCheck (1, 2) ⟨e_c2, hAdj_c2, by simp [e_c2]⟩ ⟨e_c3, hAdj_c3, by simp [e_c3]⟩
        (fun h ↦ by have := congrArg Subtype.val h; simp [e_c2, e_c3] at this)
        (by simp [D]) (by simp [D]) (fun e h1 h2 ↦ ?_) ?_
      · by_contra hact
        rcases hActive_cases ⟨e.1, e.2.1⟩ hact with h | h | h | h | h | h
        · have := e.2.2; rw [h] at this; simp [e_t0] at this
        · have := e.2.2; rw [h] at this; simp [e_t1] at this
        · have := e.2.2; rw [h] at this; simp [e_c0] at this
        · have := e.2.2; rw [h] at this; simp [e_c1] at this
        · exact h1 (Subtype.ext h)
        · exact h2 (Subtype.ext h)
      · refine Or.inr ⟨⟨2, by omega⟩, ?_, ?_⟩
        · simp [D, e_c2, e_c0, e_c1]
        · have hval : (shiftDownPerm (Fintype.card (Fin 2 × Fin 4) - 2) ⟨2, by omega⟩).val = 3 := by
            rw [shiftDownPerm_val]; dsimp only; rw [hN]
          simp [D, e_c3, e_c0, e_c1, e_c2, show e_c3 ≠ e_c0 by decide,
            show e_c3 ≠ e_c1 by decide, show e_c3 ≠ e_c2 by decide, shiftUp_apply, sMulti, hval]
    · -- `(1, 3)`: incident active edges `e_c1` (`{1}`) and `e_c2` (`{2}`).
      refine hNonTermCheck (1, 3) ⟨e_c1, hAdj_c1, by simp [e_c1]⟩ ⟨e_c2, hAdj_c2, by simp [e_c2]⟩
        (fun h ↦ by have := congrArg Subtype.val h; simp [e_c1, e_c2] at this)
        (by simp [D]) (by simp [D]) (fun e h1 h2 ↦ ?_) ?_
      · by_contra hact
        rcases hActive_cases ⟨e.1, e.2.1⟩ hact with h | h | h | h | h | h
        · have := e.2.2; rw [h] at this; simp [e_t0] at this
        · have := e.2.2; rw [h] at this; simp [e_t1] at this
        · have := e.2.2; rw [h] at this; simp [e_c0] at this
        · exact h1 (Subtype.ext h)
        · exact h2 (Subtype.ext h)
        · have := e.2.2; rw [h] at this; simp [e_c3] at this
      · refine Or.inr ⟨⟨1, by omega⟩, ?_, ?_⟩
        · simp [D, e_c1, e_c0]
        · have hsh : shiftDownPerm (Fintype.card (Fin 2 × Fin 4) - 2) ⟨1, by omega⟩ =
              ⟨2, by omega⟩ := by
            apply Fin.ext; rw [shiftDownPerm_val]; dsimp only; rw [hN]
          simp [D, e_c2, e_c0, e_c1, show e_c2 ≠ e_c0 by decide,
            show e_c2 ≠ e_c1 by decide, shiftUp_apply, hsh]
  · -- Literal row-only global check (`main.tex:303`): every row `r : Fin 6` has exactly 1 heart!
    rw [dpcLiteralRowGlobalAccepts_iff]
    intro r
    have hsingleton : ∀ (e₀ : (gridGraph 2 4).edgeSet),
        (∀ e : (gridGraph 2 4).edgeSet, D.type2 e r = .heart ↔ e = e₀) →
        (Finset.univ.filter fun e : (gridGraph 2 4).edgeSet ↦ D.type2 e r = .heart).card = 1 := by
      intro e₀ he₀
      have hfilt : (Finset.univ.filter fun e : (gridGraph 2 4).edgeSet ↦ D.type2 e r = .heart) =
          {e₀} := by
        ext e
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact he₀ e
      rw [hfilt, Finset.card_singleton]
    have hrv : r.val = 0 ∨ r.val = 1 ∨ r.val = 2 ∨ 3 ≤ r.val := by omega
    rcases hrv with h0 | h1 | h2 | h3
    · refine hsingleton ⟨e_c0, hAdj_c0⟩ fun e ↦ ?_
      dsimp only [D]
      split_ifs with hc0 hc1 hc2 hc3
      · simp [encodeFin_some_apply, Subtype.ext_iff, hc0, Fin.ext_iff, h0]
      · simp [encodeFin_some_apply, Subtype.ext_iff, hc0, Fin.ext_iff, h0]
      · simp [encodeFin_some_apply, Subtype.ext_iff, hc0, Fin.ext_iff, h0]
      · simp [sMulti, h0, Subtype.ext_iff, hc0]
      · simp [Subtype.ext_iff, hc0]
    · refine hsingleton ⟨e_c1, hAdj_c1⟩ fun e ↦ ?_
      dsimp only [D]
      split_ifs with hc0 hc1 hc2 hc3
      · have hne : e.1 ≠ e_c1 := by rw [hc0]; decide
        simp [encodeFin_some_apply, Subtype.ext_iff, hne, Fin.ext_iff, h1]
      · simp [encodeFin_some_apply, Subtype.ext_iff, hc1, Fin.ext_iff, h1]
      · simp [encodeFin_some_apply, Subtype.ext_iff, hc1, Fin.ext_iff, h1]
      · simp [sMulti, h1, Subtype.ext_iff, hc1]
      · simp [Subtype.ext_iff, hc1]
    · refine hsingleton ⟨e_c2, hAdj_c2⟩ fun e ↦ ?_
      dsimp only [D]
      split_ifs with hc0 hc1 hc2 hc3
      · have hne : e.1 ≠ e_c2 := by rw [hc0]; decide
        simp [encodeFin_some_apply, Subtype.ext_iff, hne, Fin.ext_iff, h2]
      · have hne : e.1 ≠ e_c2 := by rw [hc1]; decide
        simp [encodeFin_some_apply, Subtype.ext_iff, hne, Fin.ext_iff, h2]
      · simp [encodeFin_some_apply, Subtype.ext_iff, hc2, Fin.ext_iff, h2]
      · simp [sMulti, h2, Subtype.ext_iff, hc2]
      · simp [Subtype.ext_iff, hc2]
    · refine hsingleton ⟨e_c3, hAdj_c3⟩ fun e ↦ ?_
      dsimp only [D]
      split_ifs with hc0 hc1 hc2 hc3
      · have hne : e.1 ≠ e_c3 := by rw [hc0]; decide
        have hr0 : r ≠ ⟨0, by omega⟩ := fun h ↦ by
          have := congrArg Fin.val h; dsimp only at this; omega
        simp [encodeFin_some_apply, Subtype.ext_iff, hne, hr0]
      · have hne : e.1 ≠ e_c3 := by rw [hc1]; decide
        have hr1 : r ≠ ⟨1, by omega⟩ := fun h ↦ by
          have := congrArg Fin.val h; dsimp only at this; omega
        simp [encodeFin_some_apply, Subtype.ext_iff, hne, hr1]
      · have hne : e.1 ≠ e_c3 := by rw [hc2]; decide
        have hr2 : r ≠ ⟨2, by omega⟩ := fun h ↦ by
          have := congrArg Fin.val h; dsimp only at this; omega
        simp [encodeFin_some_apply, Subtype.ext_iff, hne, hr2]
      · simp [sMulti, h3, Subtype.ext_iff, hc3]
      · simp [Subtype.ext_iff, hc3]

/-! ### Non-Degenerate Non-Simple Path Witness (`3 × 3`, `k = 2`) -/

/-- Non-degenerate joint-hypothesis witness for Flow Free on a `3 × 3` grid with `k = 2` terminal
pairs (matching the board scale of Figures 4–5, `main.tex:250, 294`), explicitly demonstrating a
**non-simple** Flow Free path (`main.tex:59-64`): Path 0 visits
`(0,0)-(0,1)-(0,2)-(1,2)-(2,2)-(2,1)-(1,1)`, so cells `(0,1)` and `(1,1)` are grid-adjacent on the
same path without using the wall between them; yet the protocol achieves perfect completeness and
exact zero-knowledge. -/
theorem flowFree_nonSimple_witness
    (orderV : ∀ v : Fin 3 × Fin 3,
      Fin ((gridGraph 3 3).degree v) ≃ (gridGraph 3 3).incidenceSet v)
    (orderE : Fin (Fintype.card (gridGraph 3 3).edgeSet) ≃ (gridGraph 3 3).edgeSet) :
    ∃ (P : FlowFreePuzzle 3 3 2) (sol : FlowFreeSolution P),
      (gridGraph 3 3).Adj (0, 1) (1, 1) ∧
      (0, 1) ∈ (sol.path 0).support ∧
      (1, 1) ∈ (sol.path 0).support ∧
      s(((0 : Fin 3), (1 : Fin 3)), ((1 : Fin 3), (1 : Fin 3))) ∉ (sol.path 0).edges ∧
      flowFreeAccepts P (honestFlowFreeDeployment sol) ∧
      flowFreeProtocolView P orderV orderE (honestFlowFreeDeployment sol) =
        flowFreeSimulator P := by
  let P : FlowFreePuzzle 3 3 2 :=
    { hk := by omega
      src := fun i ↦ if i = 0 then (0, 0) else (1, 0)
      snk := fun i ↦ if i = 0 then (1, 1) else (2, 0)
      src_injective := by intro a b h; fin_cases a <;> fin_cases b <;> simp_all
      snk_injective := by intro a b h; fin_cases a <;> fin_cases b <;> simp_all
      src_ne_snk := by intro a b; fin_cases a <;> fin_cases b <;> decide }
  have ha01 : (gridGraph 3 3).Adj (0, 0) (0, 1) := gridGraph_adj.mpr (Or.inr ⟨Or.inl rfl, rfl⟩)
  have ha12 : (gridGraph 3 3).Adj (0, 1) (0, 2) := gridGraph_adj.mpr (Or.inr ⟨Or.inl rfl, rfl⟩)
  have ha23 : (gridGraph 3 3).Adj (0, 2) (1, 2) := gridGraph_adj.mpr (Or.inl ⟨Or.inl rfl, rfl⟩)
  have ha34 : (gridGraph 3 3).Adj (1, 2) (2, 2) := gridGraph_adj.mpr (Or.inl ⟨Or.inl rfl, rfl⟩)
  have ha45 : (gridGraph 3 3).Adj (2, 2) (2, 1) := gridGraph_adj.mpr (Or.inr ⟨Or.inr rfl, rfl⟩)
  have ha56 : (gridGraph 3 3).Adj (2, 1) (1, 1) := gridGraph_adj.mpr (Or.inl ⟨Or.inr rfl, rfl⟩)
  have hb01 : (gridGraph 3 3).Adj (1, 0) (2, 0) := gridGraph_adj.mpr (Or.inl ⟨Or.inl rfl, rfl⟩)
  let w0 : (gridGraph 3 3).Walk (0, 0) (1, 1) :=
    Walk.cons ha01 (Walk.cons ha12 (Walk.cons ha23 (Walk.cons ha34
      (Walk.cons ha45 (Walk.cons ha56 Walk.nil)))))
  let w1 : (gridGraph 3 3).Walk (1, 0) (2, 0) := Walk.cons hb01 Walk.nil
  let sol : FlowFreeSolution P :=
    { path := fun i ↦
        if h : i = 0 then
          w0.copy (by simp [P, h]) (by simp [P, h])
        else
          w1.copy (by simp [P, h]) (by simp [P, h])
      isPath := fun i ↦ by
        fin_cases i
        · simp [P, w0, Walk.isPath_def]
        · simp [P, w1, Walk.isPath_def]
      pairwiseDisjoint := fun i j hij ↦ by
        fin_cases i <;> fin_cases j
        · exact (hij rfl).elim
        · rintro ⟨r, c⟩ hx1 hx2; fin_cases r <;> fin_cases c <;> simp [P, w0, w1] at hx1 hx2
        · rintro ⟨r, c⟩ hx1 hx2; fin_cases r <;> fin_cases c <;> simp [P, w0, w1] at hx1 hx2
        · exact (hij rfl).elim
      covers := fun ⟨r, c⟩ ↦ by
        fin_cases r <;> fin_cases c
        · exact ⟨0, by simp [P, w0]⟩
        · exact ⟨0, by simp [P, w0]⟩
        · exact ⟨0, by simp [P, w0]⟩
        · exact ⟨1, by simp [P, w1]⟩
        · exact ⟨0, by simp [P, w0]⟩
        · exact ⟨0, by simp [P, w0]⟩
        · exact ⟨1, by simp [P, w1]⟩
        · exact ⟨0, by simp [P, w0]⟩
        · exact ⟨0, by simp [P, w0]⟩ }
  refine ⟨P, sol,
    gridGraph_adj.mpr (Or.inl ⟨Or.inl rfl, rfl⟩),
    by simp [sol, P, w0],
    by simp [sol, P, w0],
    by simp [sol, P, w0],
    flowFree_perfect_completeness P sol,
    flowFree_zero_knowledge P orderV orderE sol⟩

end Papers.arxiv_2202_04113
