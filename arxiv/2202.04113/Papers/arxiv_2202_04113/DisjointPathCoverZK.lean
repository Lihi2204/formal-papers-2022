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

public import Cslib.Probability.PMF
public import Papers.arxiv_2202_04113.DisjointPathCoverSoundness

import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Fintype.Card

/-!
# Section 4: Probabilistic Transcripts and Perfect Zero-Knowledge for Many-to-Many `k`-DPC

This module formalizes the complete randomized verifier views, solution-independent simulators,
transcript-level perfect completeness, exact perfect zero-knowledge, witness indistinguishability,
and Bayesian posterior-equals-prior theorems (via `Cslib.Probability.PMF`) for both the **paired**
and **unpaired** many-to-many `k`-disjoint covering path protocols of Hart and McGinnis
(`arXiv:2202.04113`, Section 4, `main.tex:352-355`, also powering Lemma 3.3 for Flow Free):

- `DPCTerminalFixedTranscript` / `dpcLocalTerminalFixedView` / `canonicalTerminalFixedView`:
  Terminal Cell Check Steps 1–4 (`main.tex:258-264`, fixed color column `c`).
- `DPCTerminalFreeTranscript` / `dpcLocalTerminalFreeView` / `canonicalTerminalFreeView`:
  Section 4 sink check with column scramble (`main.tex:354`, hiding which source connects to each
  sink in the unpaired problem).
- `DPCNonTerminalTranscript` / `dpcLocalNonTerminalView` / `canonicalNonTerminalView`:
  Non-Terminal Cell Check Steps 1–9 (`main.tex:271-288`, row + column scrambles, Type II adjacent
  check, and post-check row + column scrambles before revealing indexing cards).
- `pairedDPCProtocolView` / `pairedDPCSimulator` and `unpairedDPCProtocolView` /
  `unpairedDPCSimulator`: full joint transcript distributions across all sources, sinks,
  non-terminals, and the global check.
- **Transcript-level Completeness**: `unpairedDPC_perfect_completeness_transcript`,
  `pairedDPC_perfect_completeness_transcript`.
- **Perfect Zero-Knowledge**: `unpairedDPC_zero_knowledge`, `pairedDPC_zero_knowledge`, together
  with witness indistinguishability and Bayesian posterior invariance (`Cslib.Probability.PMF`).
- **Non-degenerate Witness**: `dpc_protocol_nonvacuous` on `K_6` (`k = 2`), witnessing both a
  paired solution and a strictly non-identity unpaired solution (`perm = Equiv.swap 0 1`).
-/

public section

namespace Papers.arxiv_2202_04113

open SimpleGraph

/-! ### Fixed-Column Terminal Check Transcripts and Views (`main.tex:258-264`) -/

/-- Transcript of the fixed-column terminal cell check (Steps 1–4, `main.tex:258-264`):
`step3Matrix` is the revealed `d × k` Type I matrix after Step 2's row scramble, and
`step4RowIdx` is the revealed column-0 indexing permutation after Step 4's row scramble (present
iff Step 3 accepted column `c`). -/
@[ext]
structure DPCTerminalFixedTranscript (d k : ℕ) : Type where
  /-- Revealed `d × k` Type I matrix at Step 3. -/
  step3Matrix : Fin d → Fin k → Suit
  /-- Revealed row indexing permutation at Step 4 (if Step 3 passed). -/
  step4RowIdx : Option (Equiv.Perm (Fin d))
  deriving DecidableEq

/-- Equivalence between `DPCTerminalFixedTranscript d k` and its underlying product type. -/
def dpcTerminalFixedTranscriptEquiv (d k : ℕ) :
    DPCTerminalFixedTranscript d k ≃
      (Fin d → Fin k → Suit) × Option (Equiv.Perm (Fin d)) where
  toFun tr := (tr.step3Matrix, tr.step4RowIdx)
  invFun p := ⟨p.1, p.2⟩
  left_inv tr := by cases tr; rfl
  right_inv p := by rcases p with ⟨_, _⟩; rfl

noncomputable instance (d k : ℕ) : Fintype (DPCTerminalFixedTranscript d k) :=
  Fintype.ofEquiv _ (dpcTerminalFixedTranscriptEquiv d k).symm

/-- Decidable check that a `d × k` matrix has exactly 1 heart in fixed column `c` and 0 hearts in
all other columns (`main.tex:262`). -/
def matFixedColOneHeart {d k : ℕ} (c : Fin k) (mat : Fin d → Fin k → Suit) : Prop :=
  (Finset.univ.filter fun r : Fin d ↦ mat r c = .heart).card = 1 ∧
    ∀ c' : Fin k, c' ≠ c → ∀ r : Fin d, mat r c' = .spade

/-- Definitional characterization of `matFixedColOneHeart`. -/
theorem matFixedColOneHeart_iff {d k : ℕ} (c : Fin k) (mat : Fin d → Fin k → Suit) :
    matFixedColOneHeart c mat ↔
      (Finset.univ.filter fun r : Fin d ↦ mat r c = .heart).card = 1 ∧
        ∀ c' : Fin k, c' ≠ c → ∀ r : Fin d, mat r c' = .spade := by
  rfl

instance {d k : ℕ} (c : Fin k) (mat : Fin d → Fin k → Suit) :
    Decidable (matFixedColOneHeart c mat) :=
  decidable_of_iff _ (matFixedColOneHeart_iff c mat).symm

/-- Verifier acceptance predicate for a fixed-column terminal check transcript. -/
def DPCTerminalFixedTranscript.accepted {d k : ℕ} (c : Fin k)
    (tr : DPCTerminalFixedTranscript d k) : Bool :=
  decide (matFixedColOneHeart c tr.step3Matrix) && tr.step4RowIdx.isSome

/-- Local verifier view for the fixed-column terminal cell check (`main.tex:258-264`). -/
noncomputable def dpcLocalTerminalFixedView {d k : ℕ} (c : Fin k)
    (locT1 : Fin d → CardStack k) : PMF (DPCTerminalFixedTranscript d k) :=
  (Cslib.Probability.PMF.uniformOfFintype (Equiv.Perm (Fin d))).bind fun π ↦
    let mat : Fin d → Fin k → Suit := fun r j ↦ locT1 (π r) j
    if matFixedColOneHeart c mat then
      (Cslib.Probability.PMF.uniformOfFintype (Equiv.Perm (Fin d))).map fun π' ↦
        DPCTerminalFixedTranscript.mk mat (some (π'.trans π))
    else
      PMF.pure (DPCTerminalFixedTranscript.mk mat none)

/-- Canonical solution-independent simulator for a fixed-column terminal cell of degree `d` and
public path color `c : Fin k`. -/
noncomputable def canonicalTerminalFixedView (d k : ℕ) (c : Fin k) :
    PMF (DPCTerminalFixedTranscript d k) :=
  if h : 1 ≤ d then
    dpcLocalTerminalFixedView c fun r ↦
      if r = ⟨0, by omega⟩ then encodeFin k (some c) else encodeFin k none
  else
    dpcLocalTerminalFixedView c fun _ ↦ encodeFin k none

/-! ### Free-Column (Column-Scrambled) Terminal Check Transcripts (`main.tex:354`) -/

/-- Transcript of the column-scrambled sink check for unpaired many-to-many `k`-DPC (Section 4,
`main.tex:354`): after random row and column scrambles `(π, γ)`, the `d × k` Type I matrix is
revealed; if accepted, post-check row and column scrambles `(π', γ')` precede revealing both row-0
and column-0 indexing cards. -/
@[ext]
structure DPCTerminalFreeTranscript (d k : ℕ) : Type where
  /-- Revealed `d × k` Type I matrix after row and column scrambles. -/
  step3Matrix : Fin d → Fin k → Suit
  /-- Revealed `(row, col)` indexing permutations after post-check scrambles (if accepted). -/
  step4Idx : Option (Equiv.Perm (Fin d) × Equiv.Perm (Fin k))
  deriving DecidableEq

/-- Equivalence between `DPCTerminalFreeTranscript d k` and its underlying product type. -/
def dpcTerminalFreeTranscriptEquiv (d k : ℕ) :
    DPCTerminalFreeTranscript d k ≃
      (Fin d → Fin k → Suit) × Option (Equiv.Perm (Fin d) × Equiv.Perm (Fin k)) where
  toFun tr := (tr.step3Matrix, tr.step4Idx)
  invFun p := ⟨p.1, p.2⟩
  left_inv tr := by cases tr; rfl
  right_inv p := by rcases p with ⟨_, _⟩; rfl

noncomputable instance (d k : ℕ) : Fintype (DPCTerminalFreeTranscript d k) :=
  Fintype.ofEquiv _ (dpcTerminalFreeTranscriptEquiv d k).symm

/-- Decidable check that some column `c : Fin k` contains exactly 1 heart and all other columns
contain 0 hearts. -/
def matSomeColOneHeart {d k : ℕ} (mat : Fin d → Fin k → Suit) : Prop :=
  ∃ c : Fin k, matFixedColOneHeart c mat

/-- Definitional characterization of `matSomeColOneHeart`. -/
theorem matSomeColOneHeart_iff {d k : ℕ} (mat : Fin d → Fin k → Suit) :
    matSomeColOneHeart mat ↔ ∃ c : Fin k, matFixedColOneHeart c mat := by
  rfl

instance {d k : ℕ} (mat : Fin d → Fin k → Suit) : Decidable (matSomeColOneHeart mat) :=
  decidable_of_iff _ (matSomeColOneHeart_iff mat).symm

/-- Verifier acceptance predicate for a column-scrambled terminal check transcript. -/
def DPCTerminalFreeTranscript.accepted {d k : ℕ}
    (tr : DPCTerminalFreeTranscript d k) : Bool :=
  decide (matSomeColOneHeart tr.step3Matrix) && tr.step4Idx.isSome

/-- Local verifier view for the column-scrambled sink check (`main.tex:354`). -/
noncomputable def dpcLocalTerminalFreeView {d k : ℕ}
    (locT1 : Fin d → CardStack k) : PMF (DPCTerminalFreeTranscript d k) :=
  (Cslib.Probability.PMF.uniformOfFintype (Equiv.Perm (Fin d))).bind fun π ↦
    (Cslib.Probability.PMF.uniformOfFintype (Equiv.Perm (Fin k))).bind fun γ ↦
      let mat : Fin d → Fin k → Suit := fun r j ↦ locT1 (π r) (γ j)
      if matSomeColOneHeart mat then
        (Cslib.Probability.PMF.uniformOfFintype (Equiv.Perm (Fin d))).bind fun π' ↦
          (Cslib.Probability.PMF.uniformOfFintype (Equiv.Perm (Fin k))).map fun γ' ↦
            DPCTerminalFreeTranscript.mk mat (some (π'.trans π, γ'.trans γ))
      else
        PMF.pure (DPCTerminalFreeTranscript.mk mat none)

/-- Canonical solution-independent simulator for a column-scrambled sink vertex of degree `d`. -/
noncomputable def canonicalTerminalFreeView (d k : ℕ) :
    PMF (DPCTerminalFreeTranscript d k) :=
  if h : 1 ≤ d ∧ 1 ≤ k then
    dpcLocalTerminalFreeView fun r ↦
      if r = ⟨0, by omega⟩ then encodeFin k (some ⟨0, by omega⟩) else encodeFin k none
  else
    dpcLocalTerminalFreeView fun _ ↦ encodeFin k none

/-! ### Non-Terminal Cell Check Transcripts and Views (`main.tex:271-288`) -/

/-- Transcript of the non-terminal cell check (Steps 1–9, `main.tex:271-288`):
- `step3Matrix`: revealed `d × k` Type I matrix after Step 2's row and column scrambles.
- `step5Adj`: if Step 3 sees exactly 2 hearts in the same column and 0 elsewhere, contains the
  Steps 4–5 adjacent-number check transcript on the two heart rows' Type II stacks, and (if Step 5
  accepts) the Steps 8–9 revealed `(row, col)` indexing permutations after Step 7's scrambles. -/
@[ext]
structure DPCNonTerminalTranscript (d k N : ℕ) : Type where
  /-- Revealed `d × k` Type I matrix at Step 3. -/
  step3Matrix : Fin d → Fin k → Suit
  /-- Steps 4–9 continuation (present iff Step 3 accepts). -/
  step5Adj : Option (AdjacentCheckTranscript N × Option (Equiv.Perm (Fin d) × Equiv.Perm (Fin k)))
  deriving DecidableEq

/-- Equivalence between `DPCNonTerminalTranscript d k N` and its underlying product type. -/
def dpcNonTerminalTranscriptEquiv (d k N : ℕ) :
    DPCNonTerminalTranscript d k N ≃
      (Fin d → Fin k → Suit) ×
        Option (AdjacentCheckTranscript N × Option (Equiv.Perm (Fin d) × Equiv.Perm (Fin k))) where
  toFun tr := (tr.step3Matrix, tr.step5Adj)
  invFun p := ⟨p.1, p.2⟩
  left_inv tr := by cases tr; rfl
  right_inv p := by rcases p with ⟨_, _⟩; rfl

noncomputable instance (d k N : ℕ) : Fintype (DPCNonTerminalTranscript d k N) :=
  Fintype.ofEquiv _ (dpcNonTerminalTranscriptEquiv d k N).symm

/-- Decidable Step 3 check (`main.tex:275`): there exists a column `c : Fin k` with exactly 2
hearts among the `d` rows and 0 hearts in all other columns. -/
def matSomeColTwoHearts {d k : ℕ} (mat : Fin d → Fin k → Suit) : Prop :=
  ∃ c : Fin k,
    (Finset.univ.filter fun r : Fin d ↦ mat r c = .heart).card = 2 ∧
      ∀ c' : Fin k, c' ≠ c → ∀ r : Fin d, mat r c' = .spade

/-- Definitional characterization of `matSomeColTwoHearts`. -/
theorem matSomeColTwoHearts_iff {d k : ℕ} (mat : Fin d → Fin k → Suit) :
    matSomeColTwoHearts mat ↔
      ∃ c : Fin k,
        (Finset.univ.filter fun r : Fin d ↦ mat r c = .heart).card = 2 ∧
          ∀ c' : Fin k, c' ≠ c → ∀ r : Fin d, mat r c' = .spade := by
  rfl

instance {d k : ℕ} (mat : Fin d → Fin k → Suit) : Decidable (matSomeColTwoHearts mat) :=
  decidable_of_iff _ (matSomeColTwoHearts_iff mat).symm

/-- Verifier acceptance predicate for a non-terminal cell check transcript. -/
def DPCNonTerminalTranscript.accepted {d k N : ℕ}
    (tr : DPCNonTerminalTranscript d k N) : Bool :=
  if matSomeColTwoHearts tr.step3Matrix then
    match tr.step5Adj with
    | some (tr₂, some _) => tr₂.accepted
    | _ => false
  else
    false

private lemma heartRows_card_two {d k : ℕ} {mat : Fin d → Fin k → Suit}
    (h : matSomeColTwoHearts mat) :
    (Finset.univ.filter fun r : Fin d ↦ ∃ j : Fin k, mat r j = .heart).card = 2 := by
  obtain ⟨c, hc2, hsp⟩ := h
  have heq : (Finset.univ.filter fun r : Fin d ↦ ∃ j : Fin k, mat r j = .heart) =
      Finset.univ.filter fun r : Fin d ↦ mat r c = .heart := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨j, hj⟩
      by_cases hjc : j = c
      · rwa [← hjc]
      · rw [hsp j hjc r] at hj; cases hj
    · intro hr; exact ⟨c, hr⟩
  rw [heq, hc2]

/-- Local verifier view for the non-terminal cell check (Steps 1–9, `main.tex:271-288`). -/
noncomputable def dpcLocalNonTerminalView {d k N : ℕ}
    (locT1 : Fin d → CardStack k) (locT2 : Fin d → CardStack N) :
    PMF (DPCNonTerminalTranscript d k N) :=
  (Cslib.Probability.PMF.uniformOfFintype (Equiv.Perm (Fin d))).bind fun π ↦
    (Cslib.Probability.PMF.uniformOfFintype (Equiv.Perm (Fin k))).bind fun γ ↦
      let mat : Fin d → Fin k → Suit := fun r j ↦ locT1 (π r) (γ j)
      if h2 : matSomeColTwoHearts mat then
        let hearts : Finset (Fin d) :=
          Finset.univ.filter fun r : Fin d ↦ ∃ j : Fin k, mat r j = .heart
        let hne : hearts.Nonempty :=
          Finset.card_pos.mp (by rw [heartRows_card_two h2]; omega)
        let i : Fin d := hearts.min' hne
        let j : Fin d := hearts.max' hne
        (adjacentCheckView (locT2 (π i)) (locT2 (π j))).bind fun tr₂ ↦
          if tr₂.accepted then
            (Cslib.Probability.PMF.uniformOfFintype (Equiv.Perm (Fin d))).bind fun π' ↦
              (Cslib.Probability.PMF.uniformOfFintype (Equiv.Perm (Fin k))).map fun γ' ↦
                DPCNonTerminalTranscript.mk mat (some (tr₂, some (π'.trans π, γ'.trans γ)))
          else
            PMF.pure (DPCNonTerminalTranscript.mk mat (some (tr₂, none)))
      else
        PMF.pure (DPCNonTerminalTranscript.mk mat none)

/-- Canonical solution-independent simulator for a non-terminal vertex of degree `d`. -/
noncomputable def canonicalNonTerminalView (d k N : ℕ) :
    PMF (DPCNonTerminalTranscript d k N) :=
  if h : 2 ≤ d ∧ 1 ≤ k ∧ 0 < N then
    let r₀ : Fin d := ⟨0, by omega⟩
    let r₁ : Fin d := ⟨1, by omega⟩
    let c₀ : Fin k := ⟨0, by omega⟩
    let a₀ : Fin N := ⟨0, h.2.2⟩
    dpcLocalNonTerminalView
      (fun r ↦ if r = r₀ ∨ r = r₁ then encodeFin k (some c₀) else encodeFin k none)
      (fun r ↦
        if r = r₀ then encodeFin N (some a₀)
        else if r = r₁ then encodeFin N (some (shiftDownPerm N a₀))
        else encodeFin N none)
  else
    dpcLocalNonTerminalView (fun _ ↦ encodeFin k none) (fun _ ↦ encodeFin N none)

/-! ### Full Protocol Transcripts, Views, and Simulators -/

/-- Complete verifier transcript for the **paired** many-to-many `k`-disjoint covering path
protocol (and Flow Free): transcripts for all `k` sources, all `k` sinks, all non-terminal
vertices, and the global Type II stack check. -/
abbrev PairedDPCProtocolTranscript {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ} (inst : TerminalPairs G k) : Type _ :=
  ((∀ i : Fin k, DPCTerminalFixedTranscript (G.degree (inst.src i)) k) ×
   (∀ i : Fin k, DPCTerminalFixedTranscript (G.degree (inst.snk i)) k) ×
   (∀ v : {v : V // ¬ inst.IsTerminal v},
     DPCNonTerminalTranscript (G.degree v.1) k (Fintype.card V - k))) ×
  (Fin (Fintype.card G.edgeSet) → CardStack (Fintype.card V - k))

/-- Complete verifier transcript for the **unpaired** many-to-many `k`-disjoint covering path
protocol (Section 4, `main.tex:354`): fixed-column checks on sources, column-scrambled checks on
sinks, non-terminal checks, and global Type II stack check. -/
abbrev UnpairedDPCProtocolTranscript {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ} (inst : TerminalPairs G k) : Type _ :=
  ((∀ i : Fin k, DPCTerminalFixedTranscript (G.degree (inst.src i)) k) ×
   (∀ j : Fin k, DPCTerminalFreeTranscript (G.degree (inst.snk j)) k) ×
   (∀ v : {v : V // ¬ inst.IsTerminal v},
     DPCNonTerminalTranscript (G.degree v.1) k (Fintype.card V - k))) ×
  (Fin (Fintype.card G.edgeSet) → CardStack (Fintype.card V - k))

/-- Verifier acceptance predicate for a full paired `k`-DPC transcript. -/
def pairedDPCTranscriptAccepted {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} {inst : TerminalPairs G k}
    (tr : PairedDPCProtocolTranscript G inst) : Prop :=
  (∀ i : Fin k, (tr.1.1 i).accepted i = true) ∧
  (∀ i : Fin k, (tr.1.2.1 i).accepted i = true) ∧
  (∀ v : {v : V // ¬ inst.IsTerminal v}, (tr.1.2.2 v).accepted = true) ∧
  globalStackAccepts tr.2

/-- Verifier acceptance predicate for a full unpaired `k`-DPC transcript. -/
def unpairedDPCTranscriptAccepted {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} {inst : TerminalPairs G k}
    (tr : UnpairedDPCProtocolTranscript G inst) : Prop :=
  (∀ i : Fin k, (tr.1.1 i).accepted i = true) ∧
  (∀ j : Fin k, (tr.1.2.1 j).accepted = true) ∧
  (∀ v : {v : V // ¬ inst.IsTerminal v}, (tr.1.2.2 v).accepted = true) ∧
  globalStackAccepts tr.2

/-- Complete verifier transcript distribution for the **paired** many-to-many `k`-DPC protocol
(and Flow Free) on deployment `D`. -/
noncomputable def pairedDPCProtocolView {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ} (inst : TerminalPairs G k)
    (orderV : ∀ v : V, Fin (G.degree v) ≃ G.incidenceSet v)
    (orderE : Fin (Fintype.card G.edgeSet) ≃ G.edgeSet)
    (D : DPCDeployment G k) : PMF (PairedDPCProtocolTranscript G inst) :=
  pmfProd
    (pmfProd
      (pmfPi fun i : Fin k ↦
        dpcLocalTerminalFixedView i fun r ↦
          D.type1 ⟨(orderV (inst.src i) r).1, (orderV (inst.src i) r).2.1⟩)
      (pmfProd
        (pmfPi fun i : Fin k ↦
          dpcLocalTerminalFixedView i fun r ↦
            D.type1 ⟨(orderV (inst.snk i) r).1, (orderV (inst.snk i) r).2.1⟩)
        (pmfPi fun v : {v : V // ¬ inst.IsTerminal v} ↦
          dpcLocalNonTerminalView
            (fun r ↦ D.type1 ⟨(orderV v.1 r).1, (orderV v.1 r).2.1⟩)
            (fun r ↦ D.type2 ⟨(orderV v.1 r).1, (orderV v.1 r).2.1⟩))))
    (globalStackView orderE D.type2)

/-- Complete solution-independent simulator for the **paired** many-to-many `k`-DPC protocol
(and Flow Free): depends only on `G` and `inst`. -/
noncomputable def pairedDPCSimulator {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ} (inst : TerminalPairs G k) :
    PMF (PairedDPCProtocolTranscript G inst) :=
  pmfProd
    (pmfProd
      (pmfPi fun i : Fin k ↦ canonicalTerminalFixedView (G.degree (inst.src i)) k i)
      (pmfProd
        (pmfPi fun i : Fin k ↦ canonicalTerminalFixedView (G.degree (inst.snk i)) k i)
        (pmfPi fun v : {v : V // ¬ inst.IsTerminal v} ↦
          canonicalNonTerminalView (G.degree v.1) k (Fintype.card V - k))))
    (canonicalGlobalView (Fintype.card G.edgeSet) (Fintype.card V - k))

/-- Complete verifier transcript distribution for the **unpaired** many-to-many `k`-DPC protocol
(Section 4, `main.tex:354`) on deployment `D`. -/
noncomputable def unpairedDPCProtocolView {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ} (inst : TerminalPairs G k)
    (orderV : ∀ v : V, Fin (G.degree v) ≃ G.incidenceSet v)
    (orderE : Fin (Fintype.card G.edgeSet) ≃ G.edgeSet)
    (D : DPCDeployment G k) : PMF (UnpairedDPCProtocolTranscript G inst) :=
  pmfProd
    (pmfProd
      (pmfPi fun i : Fin k ↦
        dpcLocalTerminalFixedView i fun r ↦
          D.type1 ⟨(orderV (inst.src i) r).1, (orderV (inst.src i) r).2.1⟩)
      (pmfProd
        (pmfPi fun j : Fin k ↦
          dpcLocalTerminalFreeView fun r ↦
            D.type1 ⟨(orderV (inst.snk j) r).1, (orderV (inst.snk j) r).2.1⟩)
        (pmfPi fun v : {v : V // ¬ inst.IsTerminal v} ↦
          dpcLocalNonTerminalView
            (fun r ↦ D.type1 ⟨(orderV v.1 r).1, (orderV v.1 r).2.1⟩)
            (fun r ↦ D.type2 ⟨(orderV v.1 r).1, (orderV v.1 r).2.1⟩))))
    (globalStackView orderE D.type2)

/-- Complete solution-independent simulator for the **unpaired** many-to-many `k`-DPC protocol:
depends only on `G` and `inst`. -/
noncomputable def unpairedDPCSimulator {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ} (inst : TerminalPairs G k) :
    PMF (UnpairedDPCProtocolTranscript G inst) :=
  pmfProd
    (pmfProd
      (pmfPi fun i : Fin k ↦ canonicalTerminalFixedView (G.degree (inst.src i)) k i)
      (pmfProd
        (pmfPi fun j : Fin k ↦ canonicalTerminalFreeView (G.degree (inst.snk j)) k)
        (pmfPi fun v : {v : V // ¬ inst.IsTerminal v} ↦
          canonicalNonTerminalView (G.degree v.1) k (Fintype.card V - k))))
    (canonicalGlobalView (Fintype.card G.edgeSet) (Fintype.card V - k))

/-! ### Local Simulation Lemmas -/

private lemma dpcLocalTerminalFixedView_eq_canonical {d k : ℕ} (hd : 1 ≤ d)
    (c : Fin k) (locT1 : Fin d → CardStack k) (r₀ : Fin d)
    (hr₀ : locT1 r₀ = encodeFin k (some c))
    (hother : ∀ r : Fin d, r ≠ r₀ → locT1 r = encodeFin k none) :
    dpcLocalTerminalFixedView c locT1 = canonicalTerminalFixedView d k c := by
  let z₀ : Fin d := ⟨0, by omega⟩
  let cT1 : Fin d → CardStack k := fun r ↦
    if r = z₀ then encodeFin k (some c) else encodeFin k none
  have hcanon : canonicalTerminalFixedView d k c = dpcLocalTerminalFixedView c cT1 := by
    unfold canonicalTerminalFixedView
    simp only [hd, ↓reduceDIte]
    rfl
  rw [hcanon]
  let stepBody : (Fin d → CardStack k) → Equiv.Perm (Fin d) →
      PMF (DPCTerminalFixedTranscript d k) :=
    fun t1 π ↦
      let mat : Fin d → Fin k → Suit := fun r j ↦ t1 (π r) j
      if matFixedColOneHeart c mat then
        (Cslib.Probability.PMF.uniformOfFintype (Equiv.Perm (Fin d))).map fun idx ↦
          DPCTerminalFixedTranscript.mk mat (some idx)
      else
        PMF.pure (DPCTerminalFixedTranscript.mk mat none)
  have hInner : ∀ t1 : Fin d → CardStack k,
      dpcLocalTerminalFixedView c t1 =
        (Cslib.Probability.PMF.uniformOfFintype (Equiv.Perm (Fin d))).bind (stepBody t1) := by
    intro t1
    unfold dpcLocalTerminalFixedView
    congr 1
    funext π
    dsimp only [stepBody]
    split_ifs with hacc
    · simp only [PMF.map]
      exact uniformOfFintype_bind_trans_fixed π
        (fun idx ↦ PMF.pure (DPCTerminalFixedTranscript.mk (fun r j ↦ t1 (π r) j) (some idx)))
    · rfl
  rw [hInner locT1, hInner cT1]
  obtain ⟨α, hα⟩ := exists_perm_map_single z₀ r₀
  have hT1_α : ∀ r : Fin d, locT1 (α r) = cT1 r := by
    intro r
    by_cases hr : r = z₀
    · subst hr; simp [cT1, hα, hr₀]
    · have hne : α r ≠ r₀ := fun h ↦ hr (α.injective (h.trans hα.symm))
      simp [cT1, hr, hother (α r) hne]
  have hstep : stepBody cT1 = fun π ↦ stepBody locT1 (π.trans α) := by
    funext π
    dsimp only [stepBody]
    have hmat : (fun r j ↦ cT1 (π r) j) = fun r j ↦ locT1 ((π.trans α) r) j := by
      funext r j
      exact congrFun (hT1_α (π r)).symm j
    simp only [hmat]
  rw [hstep]
  exact (uniformOfFintype_bind_trans_equiv α (stepBody locT1)).symm

private lemma dpcLocalTerminalFreeView_eq_canonical {d k : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k)
    (c : Fin k) (locT1 : Fin d → CardStack k) (r₀ : Fin d)
    (hr₀ : locT1 r₀ = encodeFin k (some c))
    (hother : ∀ r : Fin d, r ≠ r₀ → locT1 r = encodeFin k none) :
    dpcLocalTerminalFreeView locT1 = canonicalTerminalFreeView d k := by
  let z₀ : Fin d := ⟨0, by omega⟩
  let c₀ : Fin k := ⟨0, by omega⟩
  let cT1 : Fin d → CardStack k := fun r ↦
    if r = z₀ then encodeFin k (some c₀) else encodeFin k none
  have hcanon : canonicalTerminalFreeView d k = dpcLocalTerminalFreeView cT1 := by
    unfold canonicalTerminalFreeView
    have hcond : 1 ≤ d ∧ 1 ≤ k := ⟨hd, hk⟩
    simp only [hcond]
    rfl
  rw [hcanon]
  let stepBody : (Fin d → CardStack k) → Equiv.Perm (Fin d) → Equiv.Perm (Fin k) →
      PMF (DPCTerminalFreeTranscript d k) :=
    fun t1 π γ ↦
      let mat : Fin d → Fin k → Suit := fun r j ↦ t1 (π r) (γ j)
      if matSomeColOneHeart mat then
        (Cslib.Probability.PMF.uniformOfFintype (Equiv.Perm (Fin d))).bind fun idxR ↦
          (Cslib.Probability.PMF.uniformOfFintype (Equiv.Perm (Fin k))).map fun idxC ↦
            DPCTerminalFreeTranscript.mk mat (some (idxR, idxC))
      else
        PMF.pure (DPCTerminalFreeTranscript.mk mat none)
  have hInner : ∀ t1 : Fin d → CardStack k,
      dpcLocalTerminalFreeView t1 =
        (Cslib.Probability.PMF.uniformOfFintype (Equiv.Perm (Fin d))).bind fun π ↦
          (Cslib.Probability.PMF.uniformOfFintype (Equiv.Perm (Fin k))).bind (stepBody t1 π) := by
    intro t1
    unfold dpcLocalTerminalFreeView
    congr 1; funext π; congr 1; funext γ
    dsimp only [stepBody]
    split_ifs with hacc
    · have hinner_γ : ∀ π' : Equiv.Perm (Fin d),
          ((Cslib.Probability.PMF.uniformOfFintype (Equiv.Perm (Fin k))).map fun γ' ↦
            DPCTerminalFreeTranscript.mk (fun r j ↦ t1 (π r) (γ j))
              (some (π'.trans π, γ'.trans γ))) =
          ((Cslib.Probability.PMF.uniformOfFintype (Equiv.Perm (Fin k))).map fun idxC ↦
            DPCTerminalFreeTranscript.mk (fun r j ↦ t1 (π r) (γ j))
              (some (π'.trans π, idxC))) := by
        intro π'
        simp only [PMF.map]
        exact uniformOfFintype_bind_trans_fixed γ
          (fun idxC ↦ PMF.pure (DPCTerminalFreeTranscript.mk _ (some (π'.trans π, idxC))))
      simp_rw [hinner_γ]
      exact uniformOfFintype_bind_trans_fixed π
        (fun idxR ↦ (Cslib.Probability.PMF.uniformOfFintype (Equiv.Perm (Fin k))).map fun idxC ↦
          DPCTerminalFreeTranscript.mk (fun r j ↦ t1 (π r) (γ j)) (some (idxR, idxC)))
    · rfl
  rw [hInner locT1, hInner cT1]
  obtain ⟨α, hα⟩ := exists_perm_map_single z₀ r₀
  obtain ⟨β, hβ⟩ := exists_perm_map_single c₀ c
  have hT1_αβ : ∀ (r : Fin d) (j : Fin k), locT1 (α r) (β j) = cT1 r j := by
    intro r j
    by_cases hr : r = z₀
    · subst hr
      simp only [cT1, ↓reduceIte, hα, hr₀]
      by_cases hj : j = c₀
      · subst hj; rw [hβ, encodeFin_some_self, encodeFin_some_self]
      · have hne : β j ≠ c := fun h ↦ hj (β.injective (h.trans hβ.symm))
        rw [encodeFin_some_of_ne hne, encodeFin_some_of_ne hj]
    · have hne : α r ≠ r₀ := fun h ↦ hr (α.injective (h.trans hα.symm))
      simp [cT1, hr, hother (α r) hne]
  have hstep : ∀ π : Equiv.Perm (Fin d),
      (Cslib.Probability.PMF.uniformOfFintype (Equiv.Perm (Fin k))).bind (stepBody cT1 π) =
      (Cslib.Probability.PMF.uniformOfFintype (Equiv.Perm (Fin k))).bind
        (stepBody locT1 (π.trans α)) := by
    intro π
    have heq : stepBody cT1 π = fun γ ↦ stepBody locT1 (π.trans α) (γ.trans β) := by
      funext γ
      dsimp only [stepBody]
      have hmat : (fun r j ↦ cT1 (π r) (γ j)) =
          fun r j ↦ locT1 ((π.trans α) r) ((γ.trans β) j) := by
        funext r j
        exact (hT1_αβ (π r) (γ j)).symm
      simp only [hmat]
    rw [heq]
    exact uniformOfFintype_bind_trans_equiv β (stepBody locT1 (π.trans α))
  simp_rw [hstep]
  exact (uniformOfFintype_bind_trans_equiv α
    (fun π ↦ (Cslib.Probability.PMF.uniformOfFintype (Equiv.Perm (Fin k))).bind
      (stepBody locT1 π))).symm

private lemma dpcLocalNonTerminalView_eq_canonical {d k N : ℕ}
    (hd : 2 ≤ d) (hk : 1 ≤ k) (hN : 0 < N)
    (locT1 : Fin d → CardStack k) (locT2 : Fin d → CardStack N)
    (c : Fin k) {r₁ r₂ : Fin d} (hr₁₂ : r₁ ≠ r₂) (a : Fin N)
    (ht1₁ : locT1 r₁ = encodeFin k (some c))
    (ht1₂ : locT1 r₂ = encodeFin k (some c))
    (hother : ∀ r : Fin d, r ≠ r₁ → r ≠ r₂ → locT1 r = encodeFin k none)
    (ht2₁ : locT2 r₁ = encodeFin N (some a))
    (ht2₂ : locT2 r₂ = encodeFin N (some (shiftDownPerm N a))) :
    dpcLocalNonTerminalView locT1 locT2 = canonicalNonTerminalView d k N := by
  let z₀ : Fin d := ⟨0, by omega⟩
  let z₁ : Fin d := ⟨1, by omega⟩
  have hz01 : z₀ ≠ z₁ := by intro h; have := congrArg Fin.val h; simp [z₀, z₁] at this
  let c₀ : Fin k := ⟨0, by omega⟩
  let a₀ : Fin N := ⟨0, hN⟩
  let cT1 : Fin d → CardStack k := fun r ↦
    if r = z₀ ∨ r = z₁ then encodeFin k (some c₀) else encodeFin k none
  let cT2 : Fin d → CardStack N := fun r ↦
    if r = z₀ then encodeFin N (some a₀)
    else if r = z₁ then encodeFin N (some (shiftDownPerm N a₀))
    else encodeFin N none
  have hcanon : canonicalNonTerminalView d k N = dpcLocalNonTerminalView cT1 cT2 := by
    unfold canonicalNonTerminalView
    have hcond : 2 ≤ d ∧ 1 ≤ k ∧ 0 < N := ⟨hd, hk, hN⟩
    simp only [hcond]
    rfl
  rw [hcanon]
  let stepBody : (Fin d → CardStack k) → (Fin d → CardStack N) →
      Equiv.Perm (Fin d) → Equiv.Perm (Fin k) → PMF (DPCNonTerminalTranscript d k N) :=
    fun t1 t2 π γ ↦
      let mat : Fin d → Fin k → Suit := fun r j ↦ t1 (π r) (γ j)
      if h2 : matSomeColTwoHearts mat then
        let hearts : Finset (Fin d) :=
          Finset.univ.filter fun r : Fin d ↦ ∃ j : Fin k, mat r j = .heart
        let hne : hearts.Nonempty :=
          Finset.card_pos.mp (by rw [heartRows_card_two h2]; omega)
        let i : Fin d := hearts.min' hne
        let j : Fin d := hearts.max' hne
        (adjacentCheckView (t2 (π i)) (t2 (π j))).bind fun tr₂ ↦
          if tr₂.accepted then
            (Cslib.Probability.PMF.uniformOfFintype (Equiv.Perm (Fin d))).bind fun idxR ↦
              (Cslib.Probability.PMF.uniformOfFintype (Equiv.Perm (Fin k))).map fun idxC ↦
                DPCNonTerminalTranscript.mk mat (some (tr₂, some (idxR, idxC)))
          else
            PMF.pure (DPCNonTerminalTranscript.mk mat (some (tr₂, none)))
      else
        PMF.pure (DPCNonTerminalTranscript.mk mat none)
  have hInner : ∀ (t1 : Fin d → CardStack k) (t2 : Fin d → CardStack N),
      dpcLocalNonTerminalView t1 t2 =
        (Cslib.Probability.PMF.uniformOfFintype (Equiv.Perm (Fin d))).bind fun π ↦
          (Cslib.Probability.PMF.uniformOfFintype (Equiv.Perm (Fin k))).bind
            (stepBody t1 t2 π) := by
    intro t1 t2
    unfold dpcLocalNonTerminalView
    congr 1; funext π; congr 1; funext γ
    dsimp only [stepBody]
    split_ifs with h2
    · congr 1; funext tr₂
      split_ifs with hacc
      · have hinner_γ : ∀ π' : Equiv.Perm (Fin d),
            ((Cslib.Probability.PMF.uniformOfFintype (Equiv.Perm (Fin k))).map fun γ' ↦
              DPCNonTerminalTranscript.mk (fun r j ↦ t1 (π r) (γ j))
                (some (tr₂, some (π'.trans π, γ'.trans γ)))) =
            ((Cslib.Probability.PMF.uniformOfFintype (Equiv.Perm (Fin k))).map fun idxC ↦
              DPCNonTerminalTranscript.mk (fun r j ↦ t1 (π r) (γ j))
                (some (tr₂, some (π'.trans π, idxC)))) := by
          intro π'
          simp only [PMF.map]
          exact uniformOfFintype_bind_trans_fixed γ
            (fun idxC ↦ PMF.pure (DPCNonTerminalTranscript.mk _
              (some (tr₂, some (π'.trans π, idxC)))))
        simp_rw [hinner_γ]
        exact uniformOfFintype_bind_trans_fixed π
          (fun idxR ↦ (Cslib.Probability.PMF.uniformOfFintype (Equiv.Perm (Fin k))).map fun idxC ↦
            DPCNonTerminalTranscript.mk (fun r j ↦ t1 (π r) (γ j))
              (some (tr₂, some (idxR, idxC))))
      · rfl
    · rfl
  rw [hInner locT1 locT2, hInner cT1 cT2]
  obtain ⟨α, hα0, hα1⟩ := exists_perm_map_pair hz01 hr₁₂
  obtain ⟨β, hβ⟩ := exists_perm_map_single c₀ c
  have hT1_αβ : ∀ (r : Fin d) (j : Fin k), locT1 (α r) (β j) = cT1 r j := by
    intro r j
    by_cases hr : r = z₀ ∨ r = z₁
    · have ht : locT1 (α r) = encodeFin k (some c) := by
        rcases hr with rfl | rfl
        · rw [hα0, ht1₁]
        · rw [hα1, ht1₂]
      simp only [cT1, hr, ↓reduceIte, ht]
      by_cases hj : j = c₀
      · subst hj; rw [hβ, encodeFin_some_self, encodeFin_some_self]
      · have hne : β j ≠ c := fun h ↦ hj (β.injective (h.trans hβ.symm))
        rw [encodeFin_some_of_ne hne, encodeFin_some_of_ne hj]
    · push Not at hr
      have hne1 : α r ≠ r₁ := fun h ↦ hr.1 (α.injective (h.trans hα0.symm))
      have hne2 : α r ≠ r₂ := fun h ↦ hr.2 (α.injective (h.trans hα1.symm))
      have hnot : ¬ (r = z₀ ∨ r = z₁) := fun h ↦ h.elim hr.1 hr.2
      simp [cT1, hnot, hother (α r) hne1 hne2]
  have hstep : ∀ π : Equiv.Perm (Fin d),
      (Cslib.Probability.PMF.uniformOfFintype (Equiv.Perm (Fin k))).bind (stepBody cT1 cT2 π) =
      (Cslib.Probability.PMF.uniformOfFintype (Equiv.Perm (Fin k))).bind
        (stepBody locT1 locT2 (π.trans α)) := by
    intro π
    have heq : stepBody cT1 cT2 π = fun γ ↦ stepBody locT1 locT2 (π.trans α) (γ.trans β) := by
      funext γ
      dsimp only [stepBody]
      have hmat_pt : ∀ (r : Fin d) (j : Fin k),
          cT1 (π r) (γ j) = locT1 ((π.trans α) r) ((γ.trans β) j) :=
        fun r j ↦ (hT1_αβ (π r) (γ j)).symm
      simp_rw [hmat_pt]
      split_ifs with h2
      · congr 1
        let hearts : Finset (Fin d) :=
          Finset.univ.filter fun r : Fin d ↦
            ∃ j : Fin k, locT1 ((π.trans α) r) ((γ.trans β) j) = .heart
        have hhearts_card : hearts.card = 2 := heartRows_card_two h2
        let hne : hearts.Nonempty := Finset.card_pos.mp (by omega)
        let i : Fin d := hearts.min' hne
        let j : Fin d := hearts.max' hne
        have hi_mem : i ∈ hearts := Finset.min'_mem hearts hne
        have hj_mem : j ∈ hearts := Finset.max'_mem hearts hne
        have hij_ne : i ≠ j := by
          intro heq_ij
          have hsub : hearts ⊆ {i} := fun x hx ↦
            Finset.mem_singleton.mpr
              (le_antisymm (heq_ij ▸ Finset.le_max' hearts x hx) (Finset.min'_le hearts x hx))
          have hle := Finset.card_le_card hsub
          simp only [Finset.card_singleton] at hle
          omega
        have hπ_row : ∀ r ∈ hearts, π r = z₀ ∨ π r = z₁ := by
          intro r hr
          obtain ⟨col, hcol⟩ := (Finset.mem_filter.mp hr).2
          have hcol' : cT1 (π r) (γ col) = .heart := (hmat_pt r col).trans hcol
          by_contra hnot
          simp only [cT1, hnot, ↓reduceIte, encodeFin_none_apply] at hcol'
          cases hcol'
        rcases hπ_row i hi_mem with hi0 | hi1 <;> rcases hπ_row j hj_mem with hj0 | hj1
        · exact (hij_ne (π.injective (hi0.trans hj0.symm))).elim
        · change adjacentCheckView (cT2 (π i)) (cT2 (π j)) =
            adjacentCheckView (locT2 (α (π i))) (locT2 (α (π j)))
          rw [hi0, hj1, hα0, hα1, ht2₁, ht2₂]
          simp only [cT2, ↓reduceIte, hz01.symm]
          exact (adjacentCheckView_encodeFin_succ hN a).symm
        · change adjacentCheckView (cT2 (π i)) (cT2 (π j)) =
            adjacentCheckView (locT2 (α (π i))) (locT2 (α (π j)))
          rw [hi1, hj0, hα0, hα1, ht2₁, ht2₂]
          simp only [cT2, ↓reduceIte, hz01.symm]
          exact (adjacentCheckView_encodeFin_pred hN a).symm
        · exact (hij_ne (π.injective (hi1.trans hj1.symm))).elim
      · rfl
    rw [heq]
    exact uniformOfFintype_bind_trans_equiv β (stepBody locT1 locT2 (π.trans α))
  simp_rw [hstep]
  exact (uniformOfFintype_bind_trans_equiv α
    (fun π ↦ (Cslib.Probability.PMF.uniformOfFintype (Equiv.Perm (Fin k))).bind
      (stepBody locT1 locT2 π))).symm

/-! ### Transcript-Level Perfect Completeness -/

private lemma mem_support_localTerminalFixedView_accepted {d k : ℕ} {c : Fin k}
    {locT1 : Fin d → CardStack k} {r₀ : Fin d}
    (hr₀ : locT1 r₀ = encodeFin k (some c))
    (hother : ∀ r : Fin d, r ≠ r₀ → locT1 r = encodeFin k none)
    {tr : DPCTerminalFixedTranscript d k}
    (htr : tr ∈ (dpcLocalTerminalFixedView c locT1).support) :
    tr.accepted c = true := by
  simp only [dpcLocalTerminalFixedView, PMF.mem_support_bind_iff,
    Cslib.Probability.PMF.mem_support_uniformOfFintype, true_and] at htr
  rcases htr with ⟨π, hπ⟩
  have hacc : matFixedColOneHeart c (fun r j ↦ locT1 (π r) j) := by
    refine ⟨?_, fun c' hc' r ↦ ?_⟩
    · have hfilt : (Finset.univ.filter fun r : Fin d ↦ locT1 (π r) c = .heart) = {π.symm r₀} := by
        ext r
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        by_cases h : π r = r₀
        · have h' : r = π.symm r₀ := (Equiv.eq_symm_apply π).mpr h
          simp [h', hr₀]
        · have h' : r ≠ π.symm r₀ := fun heq ↦ h ((Equiv.eq_symm_apply π).mp heq)
          simp [h', hother (π r) h]
      rw [hfilt, Finset.card_singleton]
    · dsimp only
      by_cases h : π r = r₀
      · rw [h, hr₀, encodeFin_some_of_ne hc']
      · rw [hother (π r) h, encodeFin_none_apply]
  simp only [hacc, ↓reduceIte, PMF.mem_support_map_iff,
    Cslib.Probability.PMF.mem_support_uniformOfFintype, true_and] at hπ
  rcases hπ with ⟨π', rfl⟩
  simp [DPCTerminalFixedTranscript.accepted, hacc]

private lemma mem_support_localTerminalFreeView_accepted {d k : ℕ} {c : Fin k}
    {locT1 : Fin d → CardStack k} {r₀ : Fin d}
    (hr₀ : locT1 r₀ = encodeFin k (some c))
    (hother : ∀ r : Fin d, r ≠ r₀ → locT1 r = encodeFin k none)
    {tr : DPCTerminalFreeTranscript d k}
    (htr : tr ∈ (dpcLocalTerminalFreeView locT1).support) :
    tr.accepted = true := by
  simp only [dpcLocalTerminalFreeView, PMF.mem_support_bind_iff,
    Cslib.Probability.PMF.mem_support_uniformOfFintype, true_and] at htr
  rcases htr with ⟨π, γ, hπγ⟩
  have hacc : matSomeColOneHeart (fun r j ↦ locT1 (π r) (γ j)) := by
    refine ⟨γ.symm c, ?_, fun c' hc' r ↦ ?_⟩
    · have hfilt : (Finset.univ.filter fun r : Fin d ↦ locT1 (π r) (γ (γ.symm c)) = .heart) =
          {π.symm r₀} := by
        ext r
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          Equiv.apply_symm_apply]
        by_cases h : π r = r₀
        · have h' : r = π.symm r₀ := (Equiv.eq_symm_apply π).mpr h
          simp [h', hr₀]
        · have h' : r ≠ π.symm r₀ := fun heq ↦ h ((Equiv.eq_symm_apply π).mp heq)
          simp [h', hother (π r) h]
      rw [hfilt, Finset.card_singleton]
    · dsimp only
      have hne : γ c' ≠ c := fun h ↦ hc' ((Equiv.eq_symm_apply γ).mpr h)
      by_cases h : π r = r₀
      · rw [h, hr₀, encodeFin_some_of_ne hne]
      · rw [hother (π r) h, encodeFin_none_apply]
  simp only [hacc, ↓reduceIte, PMF.mem_support_bind_iff, PMF.mem_support_map_iff,
    Cslib.Probability.PMF.mem_support_uniformOfFintype, true_and] at hπγ
  rcases hπγ with ⟨π', γ', rfl⟩
  simp [DPCTerminalFreeTranscript.accepted, hacc]

private lemma mem_support_localNonTerminalView_accepted {d k N : ℕ}
    {locT1 : Fin d → CardStack k} {locT2 : Fin d → CardStack N}
    {c : Fin k} {r₁ r₂ : Fin d} (hr₁₂ : r₁ ≠ r₂) {a : Fin N}
    (ht1₁ : locT1 r₁ = encodeFin k (some c))
    (ht1₂ : locT1 r₂ = encodeFin k (some c))
    (hother : ∀ r : Fin d, r ≠ r₁ → r ≠ r₂ → locT1 r = encodeFin k none)
    (ht2₁ : locT2 r₁ = encodeFin N (some a))
    (ht2₂ : locT2 r₂ = encodeFin N (some (shiftDownPerm N a)))
    {tr : DPCNonTerminalTranscript d k N}
    (htr : tr ∈ (dpcLocalNonTerminalView locT1 locT2).support) :
    tr.accepted = true := by
  simp only [dpcLocalNonTerminalView, PMF.mem_support_bind_iff,
    Cslib.Probability.PMF.mem_support_uniformOfFintype, true_and] at htr
  rcases htr with ⟨π, γ, hπγ⟩
  have h2 : matSomeColTwoHearts (fun r j ↦ locT1 (π r) (γ j)) := by
    refine ⟨γ.symm c, ?_, fun c' hc' r ↦ ?_⟩
    · have hne_sym : π.symm r₁ ≠ π.symm r₂ := fun h ↦ hr₁₂ (π.symm.injective h)
      have hfilt : (Finset.univ.filter fun r : Fin d ↦ locT1 (π r) (γ (γ.symm c)) = .heart) =
          {π.symm r₁, π.symm r₂} := by
        ext r
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, Equiv.apply_symm_apply]
        by_cases h1 : π r = r₁
        · have h1' : r = π.symm r₁ := (Equiv.eq_symm_apply π).mpr h1
          simp [h1', ht1₁]
        · by_cases h2' : π r = r₂
          · have h2'' : r = π.symm r₂ := (Equiv.eq_symm_apply π).mpr h2'
            simp [h2'', ht1₂]
          · have h1' : r ≠ π.symm r₁ := fun h ↦ h1 ((Equiv.eq_symm_apply π).mp h)
            have h2'' : r ≠ π.symm r₂ := fun h ↦ h2' ((Equiv.eq_symm_apply π).mp h)
            simp [h1', h2'', hother (π r) h1 h2']
      rw [hfilt, Finset.card_pair hne_sym]
    · dsimp only
      have hne : γ c' ≠ c := fun h ↦ hc' ((Equiv.eq_symm_apply γ).mpr h)
      by_cases h1 : π r = r₁
      · rw [h1, ht1₁, encodeFin_some_of_ne hne]
      · by_cases h2' : π r = r₂
        · rw [h2', ht1₂, encodeFin_some_of_ne hne]
        · rw [hother (π r) h1 h2', encodeFin_none_apply]
  simp only [h2, ↓reduceDIte, PMF.mem_support_bind_iff] at hπγ
  rcases hπγ with ⟨tr₂, htr₂, hrest⟩
  let hearts : Finset (Fin d) :=
    Finset.univ.filter fun r : Fin d ↦ ∃ j : Fin k, locT1 (π r) (γ j) = .heart
  have hhearts_card : hearts.card = 2 := heartRows_card_two h2
  let hne : hearts.Nonempty := Finset.card_pos.mp (by omega)
  let i : Fin d := hearts.min' hne
  let j : Fin d := hearts.max' hne
  have hij_ne : i ≠ j := by
    intro heq
    have hsub : hearts ⊆ {i} := fun x hx ↦
      Finset.mem_singleton.mpr
        (le_antisymm (heq ▸ Finset.le_max' hearts x hx) (Finset.min'_le hearts x hx))
    have hle := Finset.card_le_card hsub
    simp only [Finset.card_singleton] at hle
    omega
  have hπ_mem : ∀ r ∈ hearts, π r = r₁ ∨ π r = r₂ := by
    intro r hr
    obtain ⟨col, hcol⟩ := (Finset.mem_filter.mp hr).2
    by_contra hnot
    push Not at hnot
    rw [hother (π r) hnot.1 hnot.2, encodeFin_none_apply] at hcol
    cases hcol
  have hadj_pass : adjacentCheckPasses (locT2 (π i)) (locT2 (π j)) := by
    rcases hπ_mem i (Finset.min'_mem hearts hne) with hi1 | hi2 <;>
      rcases hπ_mem j (Finset.max'_mem hearts hne) with hj1 | hj2
    · exact (hij_ne (π.injective (hi1.trans hj1.symm))).elim
    · rw [hi1, hj2, ht2₁, ht2₂, adjacentCheckPasses_encodeFin_iff]
      exact ⟨a, shiftDownPerm N a, rfl, rfl, Or.inr (shiftUpPerm_shiftDownPerm a).symm⟩
    · rw [hi2, hj1, ht2₁, ht2₂, adjacentCheckPasses_encodeFin_iff]
      exact ⟨shiftDownPerm N a, a, rfl, rfl, Or.inl rfl⟩
    · exact (hij_ne (π.injective (hi2.trans hj2.symm))).elim
  have htr₂_acc : tr₂.accepted = true :=
    (mem_support_adjacentCheckView_accepted _ _ htr₂).mpr hadj_pass
  simp only [htr₂_acc, ↓reduceIte, PMF.mem_support_bind_iff, PMF.mem_support_map_iff,
    Cslib.Probability.PMF.mem_support_uniformOfFintype, true_and] at hrest
  rcases hrest with ⟨π', γ', rfl⟩
  simp [DPCNonTerminalTranscript.accepted, h2, htr₂_acc]

/-- Transcript-level perfect completeness for **unpaired** many-to-many `k`-DPC: every transcript
in the support of the honest execution is accepted (acceptance probability 1). -/
theorem unpairedDPC_perfect_completeness_transcript {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ} (inst : TerminalPairs G k)
    (orderV : ∀ v : V, Fin (G.degree v) ≃ G.incidenceSet v)
    (orderE : Fin (Fintype.card G.edgeSet) ≃ G.edgeSet)
    (sol : UnpairedDPC G inst)
    {tr : UnpairedDPCProtocolTranscript G inst}
    (htr : tr ∈ (unpairedDPCProtocolView G inst orderV orderE
      (honestUnpairedDeployment G sol)).support) :
    unpairedDPCTranscriptAccepted tr := by
  rw [unpairedDPCProtocolView, mem_support_pmfProd_iff, mem_support_pmfProd_iff,
    mem_support_pmfProd_iff, mem_support_pmfPi_iff, mem_support_pmfPi_iff,
    mem_support_pmfPi_iff] at htr
  obtain ⟨⟨hsrc, hsnk, hnonterm⟩, hglob⟩ := htr
  refine ⟨fun i ↦ ?_, fun j ↦ ?_, fun v ↦ ?_, ?_⟩
  · obtain ⟨e₀, he0, hother⟩ := honestUnpairedDeployment_src_spec G sol i
    refine mem_support_localTerminalFixedView_accepted (r₀ := (orderV (inst.src i)).symm e₀)
      (by simpa using he0) (fun r hr ↦ ?_) (hsrc i)
    exact hother (orderV (inst.src i) r) (fun h ↦ hr ((Equiv.eq_symm_apply _).mpr h))
  · obtain ⟨e₀, he0, hother⟩ := honestUnpairedDeployment_snk_spec G sol j
    refine mem_support_localTerminalFreeView_accepted (r₀ := (orderV (inst.snk j)).symm e₀)
      (by simpa using he0) (fun r hr ↦ ?_) (hsnk j)
    exact hother (orderV (inst.snk j) r) (fun h ↦ hr ((Equiv.eq_symm_apply _).mpr h))
  · obtain ⟨c, e₁, e₂, a, he₁₂, ht1₁, ht1₂, hother, ht2₁, ht2₂⟩ :=
      honestUnpairedDeployment_nonTerminal_spec G sol v.2
    have hr₁₂ : (orderV v.1).symm e₁ ≠ (orderV v.1).symm e₂ :=
      fun h ↦ he₁₂ ((orderV v.1).symm.injective h)
    refine mem_support_localNonTerminalView_accepted hr₁₂
      (by simpa using ht1₁) (by simpa using ht1₂)
      (fun r hr1 hr2 ↦ hother (orderV v.1 r)
        (fun h ↦ hr1 ((Equiv.eq_symm_apply _).mpr h))
        (fun h ↦ hr2 ((Equiv.eq_symm_apply _).mpr h)))
      (by simpa using ht2₁) (by simpa using ht2₂) (hnonterm v)
  · exact (mem_support_globalStackView_accepts orderE _ hglob).mpr
      ((dpcGlobalAccepts_iff G _).mp (honestUnpairedDeployment_globalAccepts G sol))

/-- Transcript-level perfect completeness for **paired** many-to-many `k`-DPC (and Flow Free):
every transcript in the support of the honest execution is accepted (acceptance probability 1). -/
theorem pairedDPC_perfect_completeness_transcript {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ} (inst : TerminalPairs G k)
    (orderV : ∀ v : V, Fin (G.degree v) ≃ G.incidenceSet v)
    (orderE : Fin (Fintype.card G.edgeSet) ≃ G.edgeSet)
    (sol : PairedDPC G inst)
    {tr : PairedDPCProtocolTranscript G inst}
    (htr : tr ∈ (pairedDPCProtocolView G inst orderV orderE
      (honestPairedDeployment G sol)).support) :
    pairedDPCTranscriptAccepted tr := by
  rw [pairedDPCProtocolView, mem_support_pmfProd_iff, mem_support_pmfProd_iff,
    mem_support_pmfProd_iff, mem_support_pmfPi_iff, mem_support_pmfPi_iff,
    mem_support_pmfPi_iff] at htr
  obtain ⟨⟨hsrc, hsnk, hnonterm⟩, hglob⟩ := htr
  refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun v ↦ ?_, ?_⟩
  · obtain ⟨e₀, he0, hother⟩ := honestUnpairedDeployment_src_spec G sol.toUnpairedDPC i
    refine mem_support_localTerminalFixedView_accepted (r₀ := (orderV (inst.src i)).symm e₀)
      (by simpa [honestPairedDeployment_eq] using he0) (fun r hr ↦ ?_) (hsrc i)
    rw [honestPairedDeployment_eq]
    exact hother (orderV (inst.src i) r) (fun h ↦ hr ((Equiv.eq_symm_apply _).mpr h))
  · obtain ⟨e₀, he0, hother⟩ := honestUnpairedDeployment_snk_spec G sol.toUnpairedDPC i
    have he0' : (honestPairedDeployment G sol).type1 ⟨e₀.1, e₀.2.1⟩ = encodeFin k (some i) := by
      simpa [honestPairedDeployment_eq, sol.toUnpairedDPC_perm] using he0
    refine mem_support_localTerminalFixedView_accepted (r₀ := (orderV (inst.snk i)).symm e₀)
      (by simpa using he0') (fun r hr ↦ ?_) (hsnk i)
    rw [honestPairedDeployment_eq]
    exact hother (orderV (inst.snk i) r) (fun h ↦ hr ((Equiv.eq_symm_apply _).mpr h))
  · obtain ⟨c, e₁, e₂, a, he₁₂, ht1₁, ht1₂, hother, ht2₁, ht2₂⟩ :=
      honestUnpairedDeployment_nonTerminal_spec G sol.toUnpairedDPC v.2
    have hr₁₂ : (orderV v.1).symm e₁ ≠ (orderV v.1).symm e₂ :=
      fun h ↦ he₁₂ ((orderV v.1).symm.injective h)
    refine mem_support_localNonTerminalView_accepted hr₁₂
      (by simpa [honestPairedDeployment_eq] using ht1₁)
      (by simpa [honestPairedDeployment_eq] using ht1₂)
      (fun r hr1 hr2 ↦ by
        rw [honestPairedDeployment_eq]
        exact hother (orderV v.1 r)
          (fun h ↦ hr1 ((Equiv.eq_symm_apply _).mpr h))
          (fun h ↦ hr2 ((Equiv.eq_symm_apply _).mpr h)))
      (by simpa [honestPairedDeployment_eq] using ht2₁)
      (by simpa [honestPairedDeployment_eq] using ht2₂) (hnonterm v)
  · rw [honestPairedDeployment_eq] at hglob
    exact (mem_support_globalStackView_accepts orderE _ hglob).mpr
      ((dpcGlobalAccepts_iff G _).mp (honestUnpairedDeployment_globalAccepts G sol.toUnpairedDPC))

/-! ### Perfect Zero-Knowledge, Witness Indistinguishability, and Bayesian Security -/

/-- **Perfect Zero-Knowledge (Unpaired Many-to-Many `k`-DPC, Section 4, `main.tex:354`)**:
For every unpaired `k`-disjoint covering path solution `sol` and every public layout
`(orderV, orderE)`, the verifier's complete transcript distribution equals the solution-independent
simulator `unpairedDPCSimulator G inst`. -/
theorem unpairedDPC_zero_knowledge {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ} (inst : TerminalPairs G k)
    (orderV : ∀ v : V, Fin (G.degree v) ≃ G.incidenceSet v)
    (orderE : Fin (Fintype.card G.edgeSet) ≃ G.edgeSet)
    (sol : UnpairedDPC G inst) :
    unpairedDPCProtocolView G inst orderV orderE (honestUnpairedDeployment G sol) =
      unpairedDPCSimulator G inst := by
  have hk : 1 ≤ k := inst.hk
  have h2k : 2 * k ≤ Fintype.card V := inst.two_mul_le_card
  have hN : 0 < Fintype.card V - k := by omega
  unfold unpairedDPCProtocolView unpairedDPCSimulator
  refine pmfProd_congr
    (pmfProd_congr (pmfPi_congr fun i ↦ ?_)
      (pmfProd_congr (pmfPi_congr fun j ↦ ?_) (pmfPi_congr fun v ↦ ?_)))
    (globalStackView_eq_canonical orderE _
      ((dpcGlobalAccepts_iff G _).mp (honestUnpairedDeployment_globalAccepts G sol)))
  · obtain ⟨e₀, he0, hother⟩ := honestUnpairedDeployment_src_spec G sol i
    have hd : 1 ≤ G.degree (inst.src i) := by
      have := ((orderV (inst.src i)).symm e₀).isLt; omega
    refine dpcLocalTerminalFixedView_eq_canonical hd i _ ((orderV (inst.src i)).symm e₀)
      (by simpa using he0) (fun r hr ↦ ?_)
    exact hother (orderV (inst.src i) r) (fun h ↦ hr ((Equiv.eq_symm_apply _).mpr h))
  · obtain ⟨e₀, he0, hother⟩ := honestUnpairedDeployment_snk_spec G sol j
    have hd : 1 ≤ G.degree (inst.snk j) := by
      have := ((orderV (inst.snk j)).symm e₀).isLt; omega
    refine dpcLocalTerminalFreeView_eq_canonical hd hk (sol.perm.symm j) _
      ((orderV (inst.snk j)).symm e₀) (by simpa using he0) (fun r hr ↦ ?_)
    exact hother (orderV (inst.snk j) r) (fun h ↦ hr ((Equiv.eq_symm_apply _).mpr h))
  · obtain ⟨c, e₁, e₂, a, he₁₂, ht1₁, ht1₂, hother, ht2₁, ht2₂⟩ :=
      honestUnpairedDeployment_nonTerminal_spec G sol v.2
    let r₁ := (orderV v.1).symm e₁
    let r₂ := (orderV v.1).symm e₂
    have hr₁₂ : r₁ ≠ r₂ := fun h ↦ he₁₂ ((orderV v.1).symm.injective h)
    have hd : 2 ≤ G.degree v.1 := by
      have hcard : ({r₁, r₂} : Finset (Fin (G.degree v.1))).card = 2 := Finset.card_pair hr₁₂
      have hle := Finset.card_le_univ ({r₁, r₂} : Finset (Fin (G.degree v.1)))
      simp only [Fintype.card_fin] at hle
      omega
    refine dpcLocalNonTerminalView_eq_canonical hd hk hN _ _ c hr₁₂ a
      (by simpa [r₁] using ht1₁) (by simpa [r₂] using ht1₂)
      (fun r hr1 hr2 ↦ hother (orderV v.1 r)
        (fun h ↦ hr1 ((Equiv.eq_symm_apply _).mpr h))
        (fun h ↦ hr2 ((Equiv.eq_symm_apply _).mpr h)))
      (by simpa [r₁] using ht2₁) (by simpa [r₂] using ht2₂)

/-- Witness indistinguishability for unpaired many-to-many `k`-DPC. -/
theorem unpairedDPC_witness_indistinguishable {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ} (inst : TerminalPairs G k)
    (orderV : ∀ v : V, Fin (G.degree v) ≃ G.incidenceSet v)
    (orderE : Fin (Fintype.card G.edgeSet) ≃ G.edgeSet)
    (sol₁ sol₂ : UnpairedDPC G inst) :
    unpairedDPCProtocolView G inst orderV orderE (honestUnpairedDeployment G sol₁) =
      unpairedDPCProtocolView G inst orderV orderE (honestUnpairedDeployment G sol₂) := by
  rw [unpairedDPC_zero_knowledge G inst orderV orderE sol₁,
    unpairedDPC_zero_knowledge G inst orderV orderE sol₂]

/-- Bayesian zero-knowledge for unpaired many-to-many `k`-DPC (via `Cslib.Probability.PMF`):
conditioning any prior over solutions on any realized transcript leaves the posterior unchanged. -/
theorem unpairedDPC_posterior_eq_prior {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ} (inst : TerminalPairs G k)
    (orderV : ∀ v : V, Fin (G.degree v) ≃ G.incidenceSet v)
    (orderE : Fin (Fintype.card G.edgeSet) ≃ G.edgeSet)
    (prior : PMF (UnpairedDPC G inst))
    (tr : UnpairedDPCProtocolTranscript G inst)
    (htr : tr ∈ (prior.bind fun s ↦
      unpairedDPCProtocolView G inst orderV orderE (honestUnpairedDeployment G s)).support) :
    Cslib.Probability.PMF.posteriorDist prior
      (fun s ↦ unpairedDPCProtocolView G inst orderV orderE (honestUnpairedDeployment G s))
      tr htr = prior :=
  Cslib.Probability.PMF.posteriorDist_eq_prior_of_outputIndist prior _
    (unpairedDPC_witness_indistinguishable G inst orderV orderE) tr htr

/-- **Perfect Zero-Knowledge (Paired Many-to-Many `k`-DPC, Section 4, `main.tex:354`)**:
For every paired `k`-disjoint covering path solution `sol` and every public layout
`(orderV, orderE)`, the verifier's complete transcript distribution equals the solution-independent
simulator `pairedDPCSimulator G inst`. -/
theorem pairedDPC_zero_knowledge {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ} (inst : TerminalPairs G k)
    (orderV : ∀ v : V, Fin (G.degree v) ≃ G.incidenceSet v)
    (orderE : Fin (Fintype.card G.edgeSet) ≃ G.edgeSet)
    (sol : PairedDPC G inst) :
    pairedDPCProtocolView G inst orderV orderE (honestPairedDeployment G sol) =
      pairedDPCSimulator G inst := by
  have hk : 1 ≤ k := inst.hk
  have h2k : 2 * k ≤ Fintype.card V := inst.two_mul_le_card
  have hN : 0 < Fintype.card V - k := by omega
  unfold pairedDPCProtocolView pairedDPCSimulator
  rw [honestPairedDeployment_eq]
  refine pmfProd_congr
    (pmfProd_congr (pmfPi_congr fun i ↦ ?_)
      (pmfProd_congr (pmfPi_congr fun i ↦ ?_) (pmfPi_congr fun v ↦ ?_)))
    (globalStackView_eq_canonical orderE _
      ((dpcGlobalAccepts_iff G _).mp
        (honestUnpairedDeployment_globalAccepts G sol.toUnpairedDPC)))
  · obtain ⟨e₀, he0, hother⟩ := honestUnpairedDeployment_src_spec G sol.toUnpairedDPC i
    have hd : 1 ≤ G.degree (inst.src i) := by
      have := ((orderV (inst.src i)).symm e₀).isLt; omega
    refine dpcLocalTerminalFixedView_eq_canonical hd i _ ((orderV (inst.src i)).symm e₀)
      (by simpa using he0) (fun r hr ↦ ?_)
    exact hother (orderV (inst.src i) r) (fun h ↦ hr ((Equiv.eq_symm_apply _).mpr h))
  · obtain ⟨e₀, he0, hother⟩ := honestUnpairedDeployment_snk_spec G sol.toUnpairedDPC i
    have he0' : (honestUnpairedDeployment G sol.toUnpairedDPC).type1 ⟨e₀.1, e₀.2.1⟩ =
        encodeFin k (some i) := by
      simpa [sol.toUnpairedDPC_perm] using he0
    have hd : 1 ≤ G.degree (inst.snk i) := by
      have := ((orderV (inst.snk i)).symm e₀).isLt; omega
    refine dpcLocalTerminalFixedView_eq_canonical hd i _ ((orderV (inst.snk i)).symm e₀)
      (by simpa using he0') (fun r hr ↦ ?_)
    exact hother (orderV (inst.snk i) r) (fun h ↦ hr ((Equiv.eq_symm_apply _).mpr h))
  · obtain ⟨c, e₁, e₂, a, he₁₂, ht1₁, ht1₂, hother, ht2₁, ht2₂⟩ :=
      honestUnpairedDeployment_nonTerminal_spec G sol.toUnpairedDPC v.2
    let r₁ := (orderV v.1).symm e₁
    let r₂ := (orderV v.1).symm e₂
    have hr₁₂ : r₁ ≠ r₂ := fun h ↦ he₁₂ ((orderV v.1).symm.injective h)
    have hd : 2 ≤ G.degree v.1 := by
      have hcard : ({r₁, r₂} : Finset (Fin (G.degree v.1))).card = 2 := Finset.card_pair hr₁₂
      have hle := Finset.card_le_univ ({r₁, r₂} : Finset (Fin (G.degree v.1)))
      simp only [Fintype.card_fin] at hle
      omega
    refine dpcLocalNonTerminalView_eq_canonical hd hk hN _ _ c hr₁₂ a
      (by simpa [r₁] using ht1₁) (by simpa [r₂] using ht1₂)
      (fun r hr1 hr2 ↦ hother (orderV v.1 r)
        (fun h ↦ hr1 ((Equiv.eq_symm_apply _).mpr h))
        (fun h ↦ hr2 ((Equiv.eq_symm_apply _).mpr h)))
      (by simpa [r₁] using ht2₁) (by simpa [r₂] using ht2₂)

/-- Witness indistinguishability for paired many-to-many `k`-DPC (and Flow Free). -/
theorem pairedDPC_witness_indistinguishable {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ} (inst : TerminalPairs G k)
    (orderV : ∀ v : V, Fin (G.degree v) ≃ G.incidenceSet v)
    (orderE : Fin (Fintype.card G.edgeSet) ≃ G.edgeSet)
    (sol₁ sol₂ : PairedDPC G inst) :
    pairedDPCProtocolView G inst orderV orderE (honestPairedDeployment G sol₁) =
      pairedDPCProtocolView G inst orderV orderE (honestPairedDeployment G sol₂) := by
  rw [pairedDPC_zero_knowledge G inst orderV orderE sol₁,
    pairedDPC_zero_knowledge G inst orderV orderE sol₂]

/-- Bayesian zero-knowledge for paired many-to-many `k`-DPC (via `Cslib.Probability.PMF`):
conditioning any prior over solutions on any realized transcript leaves the posterior unchanged. -/
theorem pairedDPC_posterior_eq_prior {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ} (inst : TerminalPairs G k)
    (orderV : ∀ v : V, Fin (G.degree v) ≃ G.incidenceSet v)
    (orderE : Fin (Fintype.card G.edgeSet) ≃ G.edgeSet)
    (prior : PMF (PairedDPC G inst))
    (tr : PairedDPCProtocolTranscript G inst)
    (htr : tr ∈ (prior.bind fun s ↦
      pairedDPCProtocolView G inst orderV orderE (honestPairedDeployment G s)).support) :
    Cslib.Probability.PMF.posteriorDist prior
      (fun s ↦ pairedDPCProtocolView G inst orderV orderE (honestPairedDeployment G s))
      tr htr = prior :=
  Cslib.Probability.PMF.posteriorDist_eq_prior_of_outputIndist prior _
    (pairedDPC_witness_indistinguishable G inst orderV orderE) tr htr

/-! ### Non-Degenerate Witness on a Non-Grid Graph (`K_6`, `k = 2`) -/

/-- Non-degenerate joint-hypothesis witness for both paired and unpaired many-to-many `k`-DPC on
the complete graph `K_6` with `k = 2` terminal pairs (`src = [0, 1]`, `snk = [4, 5]`, non-terminals
`2, 3`): exhibits both a paired solution (`0-2-4`, `1-3-5`) and a strictly non-paired unpaired
solution (`perm = swap 0 1`: `0-2-5`, `1-3-4`), both accepted and perfectly zero-knowledge. -/
theorem dpc_protocol_nonvacuous
    (G : SimpleGraph (Fin 6)) [DecidableRel G.Adj] (hG : G = completeGraph (Fin 6))
    (orderV : ∀ v : Fin 6, Fin (G.degree v) ≃ G.incidenceSet v)
    (orderE : Fin (Fintype.card G.edgeSet) ≃ G.edgeSet) :
    ∃ (inst : TerminalPairs G 2) (solP : PairedDPC G inst) (solU : UnpairedDPC G inst),
      solU.perm ≠ Equiv.refl (Fin 2) ∧
      pairedDPCAccepts G inst (honestPairedDeployment G solP) ∧
      unpairedDPCAccepts G inst (honestUnpairedDeployment G solU) ∧
      pairedDPCProtocolView G inst orderV orderE (honestPairedDeployment G solP) =
        pairedDPCSimulator G inst ∧
      unpairedDPCProtocolView G inst orderV orderE (honestUnpairedDeployment G solU) =
        unpairedDPCSimulator G inst := by
  have hadj : ∀ a b : Fin 6, a ≠ b → G.Adj a b := by
    intro a b hab; rw [hG]; exact hab
  let inst : TerminalPairs G 2 :=
    { hk := by omega
      src := fun i ↦ if i = 0 then (0 : Fin 6) else 1
      snk := fun i ↦ if i = 0 then (4 : Fin 6) else 5
      src_injective := by intro a b h; fin_cases a <;> fin_cases b <;> simp_all
      snk_injective := by intro a b h; fin_cases a <;> fin_cases b <;> simp_all
      src_ne_snk := by intro a b; fin_cases a <;> fin_cases b <;> decide }
  let pP0 : G.Walk (0 : Fin 6) 4 :=
    Walk.cons (hadj 0 2 (by decide)) (Walk.cons (hadj 2 4 (by decide)) Walk.nil)
  let pP1 : G.Walk (1 : Fin 6) 5 :=
    Walk.cons (hadj 1 3 (by decide)) (Walk.cons (hadj 3 5 (by decide)) Walk.nil)
  let solP : PairedDPC G inst :=
    { path := fun i ↦
        if h : i = 0 then
          pP0.copy (by simp [inst, h]) (by simp [inst, h])
        else
          pP1.copy (by simp [inst, h]) (by simp [inst, h])
      isPath := fun i ↦ by
        fin_cases i
        · simp [inst, pP0, Walk.isPath_def]
        · simp [inst, pP1, Walk.isPath_def]
      pairwiseDisjoint := fun i j hij ↦ by
        fin_cases i <;> fin_cases j
        · exact (hij rfl).elim
        · intro x hx1 hx2; simp [inst, pP0, pP1] at hx1 hx2; omega
        · intro x hx1 hx2; simp [inst, pP0, pP1] at hx1 hx2; omega
        · exact (hij rfl).elim
      covers := fun v ↦ by
        fin_cases v
        · exact ⟨0, by simp [inst, pP0]⟩
        · exact ⟨1, by simp [inst, pP1]⟩
        · exact ⟨0, by simp [inst, pP0]⟩
        · exact ⟨1, by simp [inst, pP1]⟩
        · exact ⟨0, by simp [inst, pP0]⟩
        · exact ⟨1, by simp [inst, pP1]⟩ }
  let pU0 : G.Walk (0 : Fin 6) 5 :=
    Walk.cons (hadj 0 2 (by decide)) (Walk.cons (hadj 2 5 (by decide)) Walk.nil)
  let pU1 : G.Walk (1 : Fin 6) 4 :=
    Walk.cons (hadj 1 3 (by decide)) (Walk.cons (hadj 3 4 (by decide)) Walk.nil)
  let sw : Equiv.Perm (Fin 2) := Equiv.swap 0 1
  let solU : UnpairedDPC G inst :=
    { perm := sw
      path := fun i ↦
        if h : i = 0 then
          pU0.copy (by simp [inst, h]) (by simp [inst, sw, h])
        else
          have h1 : i = 1 := by omega
          pU1.copy (by simp [inst, h]) (by simp [inst, sw, h1])
      isPath := fun i ↦ by
        fin_cases i
        · simp [inst, pU0, Walk.isPath_def]
        · simp [inst, pU1, Walk.isPath_def]
      pairwiseDisjoint := fun i j hij ↦ by
        fin_cases i <;> fin_cases j
        · exact (hij rfl).elim
        · intro x hx1 hx2; simp [inst, pU0, pU1] at hx1 hx2; omega
        · intro x hx1 hx2; simp [inst, pU0, pU1] at hx1 hx2; omega
        · exact (hij rfl).elim
      covers := fun v ↦ by
        fin_cases v
        · exact ⟨0, by simp [inst, pU0]⟩
        · exact ⟨1, by simp [inst, pU1]⟩
        · exact ⟨0, by simp [inst, pU0]⟩
        · exact ⟨1, by simp [inst, pU1]⟩
        · exact ⟨1, by simp [inst, pU1]⟩
        · exact ⟨0, by simp [inst, pU0]⟩ }
  have hsw_ne : sw ≠ Equiv.refl (Fin 2) := by
    intro h
    have := congrArg (fun f : Equiv.Perm (Fin 2) ↦ f 0) h
    simp [sw] at this
  exact ⟨inst, solP, solU, hsw_ne,
    pairedDPC_perfect_completeness G inst solP,
    unpairedDPC_perfect_completeness G inst solU,
    pairedDPC_zero_knowledge G inst orderV orderE solP,
    unpairedDPC_zero_knowledge G inst orderV orderE solU⟩

end Papers.arxiv_2202_04113
