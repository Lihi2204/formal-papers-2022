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

public import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.Prod
public import Papers.arxiv_2202_04113.Cards

import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Section 2: Physical Zero-Knowledge Proof for Hamiltonian Cycles

This module formalizes Section 2 (`main.tex:89-237`) and the Hamiltonian-cycle card-complexity
bound of Section 4 (`main.tex:356`) from Hart and McGinnis (`arXiv:2202.04113`):

- Raw physical card deployment (`HamDeployment`, Steps 1–2) and honest prover encoding
  (`honestHamDeployment`).
- Vertex checks (Steps 3–9: `hamVertexDegAccepts`, `hamVertexAdjAccepts`, `hamVertexView`) and
  global check (Step 11: `hamGlobalAccepts`, `hamGlobalView`).
- **Lemma 2.1 (`ham_perfect_completeness`)**: Perfect Completeness (`main.tex:197-205`).
- **Lemma 2.2 (`ham_perfect_soundness`)**: Perfect Soundness (`main.tex:207-220`).
- **Lemma 2.3 (`ham_zero_knowledge`, `ham_posterior_eq_prior`)**: Perfect Zero-Knowledge
  (`main.tex:222-234`), both via exact simulator indistinguishability (`PMF` equality) and
  Bayesian posterior invariance (`Cslib.Probability.PMF.posteriorDist_eq_prior_of_outputIndist`).
- **Card complexity (`hamEncodingCards`, `hamTotalCards_theta_bounds`)**: exact card count and
  `Θ(|E||V|)` bounds (`main.tex:356`).
- **Formalization Note counterexample (`ham_literal_step11_counterexample`)**: a connected
  8-vertex non-Hamiltonian graph showing that omitting stack well-formedness on remaining stacks
  in the literal wording of Step 11 (`main.tex:131`) breaks soundness.
- **Intended-domain witness (`ham_protocol_nonvacuous`)**: concrete non-degenerate witness on
  the 6-vertex, 7-edge grid graph `pathGraph 2 □ pathGraph 3`.
-/

public section

namespace Papers.arxiv_2202_04113

open SimpleGraph

/-! ### Physical Card Deployment (Steps 1–2) -/

/-- A raw physical card deployment for the Hamiltonian cycle protocol on a finite simple graph `G`:
each edge receives one single card (`mark`, Step 1: `E_1(1)` or `E_1(0)`) and one stack of `|V|`
cards (`stack`, Step 2: intended to encode `E_n(k)` for `k ∈ {0, ..., n}`). -/
@[ext]
structure HamDeployment {V : Type*} [Fintype V] (G : SimpleGraph V) : Type _ where
  /-- Single marking card (`♡` or `♠`) placed on each edge in Step 1. -/
  mark : G.edgeSet → Suit
  /-- Stack of `|V|` marking cards placed on each edge in Step 2. -/
  stack : G.edgeSet → CardStack (Fintype.card V)

/-- A bundled witness of a Hamiltonian cycle in `G`. -/
structure HamCycleWitness {V : Type*} [DecidableEq V] (G : SimpleGraph V) : Type _ where
  /-- Base vertex of the cycle. -/
  base : V
  /-- Closed walk starting and ending at `base`. -/
  walk : G.Walk base base
  /-- Proof that `walk` is a Hamiltonian cycle. -/
  isHamCycle : walk.IsHamiltonianCycle

/-- Honest prover card deployment (Steps 1–2, `main.tex:104-106`) from a Hamiltonian cycle `p`:
cycle edges receive `♡` and consecutive encodings `E_n(1), ..., E_n(n)` along `p.edges`; all
non-cycle edges receive `♠` and `E_n(0)`. -/
def honestHamDeployment {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {v₀ : V} (p : G.Walk v₀ v₀) (hp : p.IsHamiltonianCycle) :
    HamDeployment G where
  mark e := if e.1 ∈ p.edges then .heart else .spade
  stack e :=
    if h : e.1 ∈ p.edges then
      encodeFin (Fintype.card V)
        (some ⟨p.edges.idxOf e.1, by
          rw [← hp.length_eq, ← Walk.length_edges]
          exact List.idxOf_lt_length_of_mem h⟩)
    else
      encodeFin (Fintype.card V) none

/-! ### Deterministic Acceptance Predicates (Steps 3–11) -/

/-- Step 4 acceptance at vertex `v` (`main.tex:112`): exactly 2 incident edges are marked `♡`. -/
def hamVertexDegAccepts {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (D : HamDeployment G) (v : V) : Prop :=
  (Finset.univ.filter fun e : G.incidenceSet v ↦ D.mark ⟨e.1, e.2.1⟩ = .heart).card = 2

/-- Steps 5–8 acceptance at vertex `v` (`main.tex:115-124`): any two distinct incident edges marked
`♡` pass the cyclic-shift adjacent-number check on Matrix 2. -/
def hamVertexAdjAccepts {V : Type*} [Fintype V]
    (G : SimpleGraph V) (D : HamDeployment G) (v : V) : Prop :=
  ∀ e₁ e₂ : G.incidenceSet v, e₁ ≠ e₂ →
    D.mark ⟨e₁.1, e₁.2.1⟩ = .heart → D.mark ⟨e₂.1, e₂.2.1⟩ = .heart →
      adjacentCheckPasses (D.stack ⟨e₁.1, e₁.2.1⟩) (D.stack ⟨e₂.1, e₂.2.1⟩)

/-- Step 11 global check (`main.tex:131`, `main.tex:217`): every edge carries a valid `E_n(k)`
encoding (`0 ≤ k ≤ n`) and each `E_n(i)` (`1 ≤ i ≤ n`) appears on exactly one edge. -/
def hamGlobalAccepts {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (D : HamDeployment G) : Prop :=
  globalStackAccepts D.stack

/-- Literal wording of Step 11 (`main.tex:131`) without checking well-formedness on the remaining
`|E| - n` stacks (used to demonstrate the formalization-note counterexample). -/
def hamLiteralStep11Accepts {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (D : HamDeployment G) : Prop :=
  ∀ i : Fin (Fintype.card V),
    (Finset.univ.filter fun e : G.edgeSet ↦
      D.stack e = encodeFin (Fintype.card V) (some i)).card = 1

/-- Full deterministic verifier acceptance for the Hamiltonian cycle protocol (Steps 3–11). -/
def hamAccepts {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (D : HamDeployment G) : Prop :=
  (∀ v : V, hamVertexDegAccepts G D v ∧ hamVertexAdjAccepts G D v) ∧ hamGlobalAccepts G D

/-- Definitional characterization of `hamVertexDegAccepts`. -/
theorem hamVertexDegAccepts_iff {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (D : HamDeployment G) (v : V) :
    hamVertexDegAccepts G D v ↔
      (Finset.univ.filter fun e : G.incidenceSet v ↦ D.mark ⟨e.1, e.2.1⟩ = .heart).card = 2 := by
  rfl

/-- Definitional characterization of `hamVertexAdjAccepts`. -/
theorem hamVertexAdjAccepts_iff {V : Type*} [Fintype V]
    (G : SimpleGraph V) (D : HamDeployment G) (v : V) :
    hamVertexAdjAccepts G D v ↔
      ∀ e₁ e₂ : G.incidenceSet v, e₁ ≠ e₂ →
        D.mark ⟨e₁.1, e₁.2.1⟩ = .heart → D.mark ⟨e₂.1, e₂.2.1⟩ = .heart →
          adjacentCheckPasses (D.stack ⟨e₁.1, e₁.2.1⟩) (D.stack ⟨e₂.1, e₂.2.1⟩) := by
  rfl

/-- Definitional characterization of `hamGlobalAccepts`. -/
theorem hamGlobalAccepts_iff {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (D : HamDeployment G) :
    hamGlobalAccepts G D ↔ globalStackAccepts D.stack := by
  rfl

/-- Definitional characterization of `hamLiteralStep11Accepts`. -/
theorem hamLiteralStep11Accepts_iff {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (D : HamDeployment G) :
    hamLiteralStep11Accepts G D ↔
      ∀ i : Fin (Fintype.card V),
        (Finset.univ.filter fun e : G.edgeSet ↦
          D.stack e = encodeFin (Fintype.card V) (some i)).card = 1 := by
  rfl

/-- Definitional characterization of `hamAccepts`. -/
theorem hamAccepts_iff {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (D : HamDeployment G) :
    hamAccepts G D ↔
      (∀ v : V, hamVertexDegAccepts G D v ∧ hamVertexAdjAccepts G D v) ∧ hamGlobalAccepts G D := by
  rfl

/-! ### Probabilistic Verifier Transcripts and Simulator -/

/-- Observable verifier transcript during one vertex check (Steps 3–9) on a vertex of degree `d`
in an `n`-vertex graph:
- `step4Col1`: face-up column 1 revealed after the Step 4 row scramble shuffle.
- `step5To9`: `none` if Step 4 rejected (not 2 hearts); otherwise `some (tr₂, optIdx)` giving the
  Steps 6–8 Matrix-2 transcript and (when Matrix 2 accepted) the Step 9 revealed column-0 indexing
  permutation. -/
@[ext]
structure HamVertexTranscript (d n : ℕ) : Type where
  /-- Face-up cards in column 1 of Matrix 1 revealed in Step 4. -/
  step4Col1 : Fin d → Suit
  /-- Continuation of Steps 5–9 when Step 4 sees exactly 2 hearts. -/
  step5To9 : Option (AdjacentCheckTranscript n × Option (Equiv.Perm (Fin d)))
  deriving DecidableEq

/-- Equivalence between `HamVertexTranscript d n` and its underlying product type. -/
def hamVertexTranscriptEquiv (d n : ℕ) :
    HamVertexTranscript d n ≃
      (Fin d → Suit) × Option (AdjacentCheckTranscript n × Option (Equiv.Perm (Fin d))) where
  toFun tr := (tr.step4Col1, tr.step5To9)
  invFun p := ⟨p.1, p.2⟩
  left_inv tr := by cases tr; rfl
  right_inv p := by rcases p with ⟨_, _⟩; rfl

noncomputable instance (d n : ℕ) : Fintype (HamVertexTranscript d n) :=
  Fintype.ofEquiv _ (hamVertexTranscriptEquiv d n).symm

/-- Whether a vertex-check transcript was accepted by the verifier in Steps 4–8. -/
def HamVertexTranscript.accepted {d n : ℕ} (tr : HamVertexTranscript d n) : Bool :=
  if (Finset.univ.filter fun r : Fin d ↦ tr.step4Col1 r = .heart).card = 2 then
    match tr.step5To9 with
    | none => false
    | some (tr₂, _) => tr₂.accepted
  else
    false

/-- Generic Steps 3–9 vertex-check transcript distribution on a `d`-row local Matrix 1 given
column-1 marks `locMark : Fin d → Suit` and column-2 stacks `locStack : Fin d → CardStack n`. -/
noncomputable def hamLocalVertexView {d n : ℕ}
    (locMark : Fin d → Suit) (locStack : Fin d → CardStack n) :
    PMF (HamVertexTranscript d n) :=
  (Cslib.Probability.PMF.uniformOfFintype (Equiv.Perm (Fin d))).bind fun π ↦
    let col1 : Fin d → Suit := fun r ↦ locMark (π r)
    if h2 : (Finset.univ.filter fun r : Fin d ↦ col1 r = .heart).card = 2 then
      let hearts := Finset.univ.filter fun r : Fin d ↦ col1 r = .heart
      let hne : hearts.Nonempty := Finset.card_pos.mp (by dsimp [hearts]; omega)
      let i : Fin d := hearts.min' hne
      let j : Fin d := hearts.max' hne
      (adjacentCheckView (locStack (π i)) (locStack (π j))).bind fun tr₂ ↦
        if tr₂.accepted then
          (Cslib.Probability.PMF.uniformOfFintype (Equiv.Perm (Fin d))).map fun π' ↦
            HamVertexTranscript.mk col1 (some (tr₂, some (π'.trans π)))
        else
          PMF.pure (HamVertexTranscript.mk col1 (some (tr₂, none)))
    else
      PMF.pure (HamVertexTranscript.mk col1 none)

/-- Verifier's probabilistic view at vertex `v` (Steps 3–9) under any public enumeration
`orderV : Fin (G.degree v) ≃ G.incidenceSet v` of incident edges. -/
noncomputable def hamVertexView {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (D : HamDeployment G) (v : V) (orderV : Fin (G.degree v) ≃ G.incidenceSet v) :
    PMF (HamVertexTranscript (G.degree v) (Fintype.card V)) :=
  hamLocalVertexView
    (fun r ↦ D.mark ⟨(orderV r).1, (orderV r).2.1⟩)
    (fun r ↦ D.stack ⟨(orderV r).1, (orderV r).2.1⟩)

/-- Canonical solution-independent simulator distribution for a single vertex of degree `d` in
an `n`-vertex graph. -/
noncomputable def canonicalHamVertexView (d n : ℕ) : PMF (HamVertexTranscript d n) :=
  if h : 2 ≤ d ∧ 0 < n then
    let r₀ : Fin d := ⟨0, by omega⟩
    let r₁ : Fin d := ⟨1, by omega⟩
    let a₀ : Fin n := ⟨0, h.2⟩
    hamLocalVertexView
      (fun r ↦ if r = r₀ ∨ r = r₁ then .heart else .spade)
      (fun r ↦
        if r = r₀ then encodeFin n (some a₀)
        else if r = r₁ then encodeFin n (some (shiftDownPerm n a₀))
        else encodeFin n none)
  else
    hamLocalVertexView (fun _ ↦ .spade) (fun _ ↦ encodeFin n none)

/-- Full protocol transcript type across all vertices (Step 10) and the global check (Step 11). -/
abbrev HamProtocolTranscript {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : Type _ :=
  ((v : V) → HamVertexTranscript (G.degree v) (Fintype.card V)) ×
    (Fin (Fintype.card G.edgeSet) → CardStack (Fintype.card V))

/-- Full verifier acceptance on a realized protocol transcript: every vertex transcript accepts
and the Step 11 revealed stacks satisfy `globalStackAccepts`. -/
def HamProtocolTranscript.accepted {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (tr : HamProtocolTranscript G) : Prop :=
  (∀ v : V, (tr.1 v).accepted = true) ∧ globalStackAccepts tr.2

/-- Full probabilistic transcript of the Hamiltonian cycle protocol (Steps 3–11) for any public
incident-edge enumerations `orderV` and global edge enumeration `orderE`. -/
noncomputable def hamProtocolView {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (orderV : ∀ v : V, Fin (G.degree v) ≃ G.incidenceSet v)
    (orderE : Fin (Fintype.card G.edgeSet) ≃ G.edgeSet)
    (D : HamDeployment G) : PMF (HamProtocolTranscript G) :=
  pmfProd
    (pmfPi fun v ↦ hamVertexView G D v (orderV v))
    (globalStackView orderE D.stack)

/-- Solution-independent simulator for the Hamiltonian cycle protocol depending only on `G`. -/
noncomputable def hamSimulator {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : PMF (HamProtocolTranscript G) :=
  pmfProd
    (pmfPi fun v ↦ canonicalHamVertexView (G.degree v) (Fintype.card V))
    (canonicalGlobalView (Fintype.card G.edgeSet) (Fintype.card V))

/-! ### Helper Lemmas on Hamiltonian Cycle Walks -/

private lemma walk_edges_getElem {V : Type*} {G : SimpleGraph V} :
    ∀ {u v : V} (p : G.Walk u v) (i : ℕ) (hi : i < p.length),
      p.edges[i]'(by rw [Walk.length_edges]; exact hi) = s(p.getVert i, p.getVert (i + 1))
  | _, _, .nil, _, hi => by simp at hi
  | _, _, .cons h q, 0, _ => by simp
  | _, _, .cons h q, i + 1, hi => by
    simp only [Walk.edges_cons, List.getElem_cons_succ, Walk.getVert_cons_succ]
    exact walk_edges_getElem q i (by simpa using hi)

private lemma hamCycle_three_le_card {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {v₀ : V} {p : G.Walk v₀ v₀} (hp : p.IsHamiltonianCycle) :
    3 ≤ Fintype.card V := by
  have hlen := hp.length_eq
  have h3 := hp.isCycle.three_le_length
  omega

private lemma hamCycle_getVert_next {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {v₀ : V} {p : G.Walk v₀ v₀} (hp : p.IsHamiltonianCycle) (i : Fin (Fintype.card V)) :
    p.getVert (i.val + 1) = p.getVert (shiftDownPerm (Fintype.card V) i).val := by
  by_cases h : i.val + 1 < Fintype.card V
  · rw [shiftDownPerm_val, Nat.mod_eq_of_lt h]
  · have heq : i.val + 1 = Fintype.card V := by omega
    rw [shiftDownPerm_val, heq, Nat.mod_self, ← hp.length_eq, Walk.getVert_length,
      Walk.getVert_zero]

private lemma hamCycle_getVert_inj {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {v₀ : V} {p : G.Walk v₀ v₀} (hp : p.IsHamiltonianCycle)
    {i j : Fin (Fintype.card V)} (hij : p.getVert i.val = p.getVert j.val) : i = j := by
  have hdrop := hp.isHamiltonian_dropLast
  have hlen_drop : p.dropLast.support.length = Fintype.card V := hdrop.length_support
  have hget_drop : ∀ k : Fin (Fintype.card V), p.dropLast.getVert k.val = p.getVert k.val := by
    intro k
    have hlt : k.val < p.length := by rw [hp.length_eq]; exact k.isLt
    exact Walk.getVert_dropLast hlt
  let heqv := hdrop.getVertEquiv
  have h1 : heqv ⟨i.val, by rw [hlen_drop]; exact i.isLt⟩ =
      heqv ⟨j.val, by rw [hlen_drop]; exact j.isLt⟩ := by
    simp only [heqv, Walk.IsHamiltonian.getVertEquiv_apply, Function.comp_apply]
    rw [hget_drop i, hget_drop j, hij]
  have h2 := heqv.injective h1
  exact Fin.ext (congrArg (fun x : Fin p.dropLast.support.length ↦ x.val) h2)

private lemma hamCycle_exists_unique_getVert {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {v₀ : V} {p : G.Walk v₀ v₀} (hp : p.IsHamiltonianCycle) (v : V) :
    ∃! k : Fin (Fintype.card V), p.getVert k.val = v := by
  have hdrop := hp.isHamiltonian_dropLast
  have hlen_drop : p.dropLast.support.length = Fintype.card V := hdrop.length_support
  let k0 : Fin p.dropLast.support.length := hdrop.getVertEquiv.symm v
  let k : Fin (Fintype.card V) := ⟨k0.val, hlen_drop ▸ k0.isLt⟩
  have hk_drop : p.dropLast.getVert k.val = v := by
    have h := hdrop.getVertEquiv.apply_symm_apply v
    simpa [k, k0] using h
  have hk_lt : k.val < p.length := by rw [hp.length_eq]; exact k.isLt
  have hk_eq : p.getVert k.val = v := by
    rw [← Walk.getVert_dropLast hk_lt]
    exact hk_drop
  refine ⟨k, hk_eq, fun j hj ↦ ?_⟩
  exact hamCycle_getVert_inj hp (hj.trans hk_eq.symm)

private lemma hamCycle_incident_edges_spec {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {v₀ : V} {p : G.Walk v₀ v₀} (hp : p.IsHamiltonianCycle) (v : V) :
    ∃ (k : Fin (Fintype.card V)) (e₁ e₂ : G.incidenceSet v),
      e₁ ≠ e₂ ∧
      (∀ e : G.incidenceSet v, (honestHamDeployment G p hp).mark ⟨e.1, e.2.1⟩ = .heart ↔
        e = e₁ ∨ e = e₂) ∧
      (honestHamDeployment G p hp).stack ⟨e₁.1, e₁.2.1⟩ =
        encodeFin (Fintype.card V) (some (shiftUpPerm (Fintype.card V) k)) ∧
      (honestHamDeployment G p hp).stack ⟨e₂.1, e₂.2.1⟩ =
        encodeFin (Fintype.card V) (some k) := by
  let n := Fintype.card V
  have h3 : 3 ≤ n := hamCycle_three_le_card hp
  obtain ⟨k, hk_eq, _⟩ := hamCycle_exists_unique_getVert hp v
  have hlen_e : p.edges.length = n := by rw [Walk.length_edges, hp.length_eq]
  have hnodup : p.edges.Nodup := hp.isCycle.edges_nodup
  let kp : Fin n := shiftUpPerm n k
  have hkp_ne : kp ≠ k := by
    intro h
    have h1 : ((shiftDownPerm n) ^ 1) k = k := by
      have := congrArg (shiftDownPerm n) h
      simpa [kp] using this.symm
    have hdvd : n ∣ 1 := (shiftDownPerm_pow_eq_self_iff 1 k).mp h1
    have := Nat.le_of_dvd (by omega) hdvd
    omega
  let e₁_sym : Sym2 V := p.edges[kp.val]'(by omega)
  let e₂_sym : Sym2 V := p.edges[k.val]'(by omega)
  have he_mem_edgeSet : ∀ i : Fin n, p.edges[i.val]'(by omega) ∈ G.edgeSet := fun i ↦
    Walk.edges_subset_edgeSet p (List.getElem_mem _)
  have he_eq_sym : ∀ i : Fin n,
      p.edges[i.val]'(by omega) = s(p.getVert i.val, p.getVert (shiftDownPerm n i).val) := by
    intro i
    rw [walk_edges_getElem p i.val (by rw [hp.length_eq]; exact i.isLt),
      hamCycle_getVert_next hp i]
  have hv_e₁ : v ∈ e₁_sym := by
    change v ∈ p.edges[kp.val]'(by omega)
    rw [he_eq_sym kp]
    simp [kp, hk_eq]
  have hv_e₂ : v ∈ e₂_sym := by
    change v ∈ p.edges[k.val]'(by omega)
    rw [he_eq_sym k]
    simp [hk_eq]
  let e₁ : G.incidenceSet v := ⟨e₁_sym, he_mem_edgeSet kp, hv_e₁⟩
  let e₂ : G.incidenceSet v := ⟨e₂_sym, he_mem_edgeSet k, hv_e₂⟩
  have he₁₂_ne : e₁ ≠ e₂ := by
    intro h
    have hval : p.edges[kp.val]'(by omega) = p.edges[k.val]'(by omega) := congrArg Subtype.val h
    have hidx := (List.Nodup.getElem_inj_iff hnodup).mp hval
    exact hkp_ne (Fin.ext hidx)
  have hidxOf : ∀ i : Fin n, p.edges.idxOf (p.edges[i.val]'(by omega)) = i.val :=
    fun i ↦ List.Nodup.idxOf_getElem hnodup i.val (by omega)
  refine ⟨k, e₁, e₂, he₁₂_ne, ?_, ?_, ?_⟩
  · intro e
    simp only [honestHamDeployment]
    constructor
    · intro hmark
      have hmem : e.1 ∈ p.edges := by
        by_contra hnot
        simp [hnot] at hmark
      obtain ⟨i, hi_lt, hi_eq⟩ := List.mem_iff_getElem.mp hmem
      let fi : Fin n := ⟨i, hlen_e ▸ hi_lt⟩
      have hve : v ∈ s(p.getVert fi.val, p.getVert (shiftDownPerm n fi).val) := by
        have hv' : v ∈ e.1 := e.2.2
        rw [← hi_eq] at hv'
        simpa [he_eq_sym fi, fi] using hv'
      rw [Sym2.mem_iff] at hve
      rcases hve with h1 | h2
      · have hfik : fi = k := hamCycle_getVert_inj hp (h1.symm.trans hk_eq.symm)
        right
        apply Subtype.ext
        rw [← hi_eq]
        exact congrArg (fun j : Fin n ↦ p.edges[j.val]'(by omega)) hfik
      · have hfik : shiftDownPerm n fi = k := hamCycle_getVert_inj hp (h2.symm.trans hk_eq.symm)
        have hfi : fi = kp := by
          have := congrArg (shiftUpPerm n) hfik
          simpa [kp] using this
        left
        apply Subtype.ext
        rw [← hi_eq]
        exact congrArg (fun j : Fin n ↦ p.edges[j.val]'(by omega)) hfi
    · rintro (rfl | rfl)
      · have hmem : e₁.1 ∈ p.edges := List.getElem_mem _
        simp [hmem]
      · have hmem : e₂.1 ∈ p.edges := List.getElem_mem _
        simp [hmem]
  · have hmem : e₁.1 ∈ p.edges := List.getElem_mem _
    simp only [honestHamDeployment, hmem, ↓reduceDIte]
    congr 2
    ext
    exact hidxOf kp
  · have hmem : e₂.1 ∈ p.edges := List.getElem_mem _
    simp only [honestHamDeployment, hmem, ↓reduceDIte]
    congr 2
    ext
    exact hidxOf k

/-! ### Lemma 2.1: Perfect Completeness (`main.tex:197-205`) -/

/-- **Lemma 2.1 (Perfect Completeness, `main.tex:197-205`)**: If the prover possesses a Hamiltonian
cycle `p` and deploys cards according to Steps 1–2 (`honestHamDeployment`), then the verifier
accepts at every vertex and in the Step 11 global check. -/
theorem ham_perfect_completeness {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {v₀ : V} (p : G.Walk v₀ v₀) (hp : p.IsHamiltonianCycle) :
    hamAccepts G (honestHamDeployment G p hp) := by
  let n := Fintype.card V
  let D := honestHamDeployment G p hp
  have hlen_e : p.edges.length = n := by rw [Walk.length_edges, hp.length_eq]
  have hnodup : p.edges.Nodup := hp.isCycle.edges_nodup
  refine ⟨fun v ↦ ?_, ?_⟩
  · obtain ⟨k, e₁, e₂, he₁₂, hmarks, hst₁, hst₂⟩ := hamCycle_incident_edges_spec hp v
    constructor
    · -- Step 4: exactly 2 hearts in column 1.
      unfold hamVertexDegAccepts
      have hfilt : (Finset.univ.filter fun e : G.incidenceSet v ↦ D.mark ⟨e.1, e.2.1⟩ = .heart) =
          {e₁, e₂} := by
        ext e
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        exact hmarks e
      rw [hfilt, Finset.card_pair he₁₂]
    · -- Steps 5–8: the two active stacks encode consecutive numbers mod `n`.
      intro a b hab ha hb
      rcases (hmarks a).mp ha with rfl | rfl <;> rcases (hmarks b).mp hb with rfl | rfl
      · exact (hab rfl).elim
      · rw [hst₁, hst₂, adjacentCheckPasses_encodeFin_iff]
        exact ⟨shiftUpPerm n k, k, rfl, rfl, Or.inr rfl⟩
      · rw [hst₂, hst₁, adjacentCheckPasses_encodeFin_iff]
        exact ⟨k, shiftUpPerm n k, rfl, rfl, Or.inl (shiftDownPerm_shiftUpPerm k).symm⟩
      · exact (hab rfl).elim
  · -- Step 11: global check passes.
    rw [hamGlobalAccepts, globalStackAccepts_iff]
    refine ⟨fun e ↦ ?_, fun i ↦ ?_⟩
    · simp only [honestHamDeployment]
      split_ifs <;> exact isValidEncoding_encodeFin _ _
    · let ei : G.edgeSet :=
        ⟨p.edges[i.val]'(by omega), Walk.edges_subset_edgeSet p (List.getElem_mem _)⟩
      have hei : D.stack ei = encodeFin n (some i) := by
        have hmem : ei.1 ∈ p.edges := List.getElem_mem _
        simp only [D, honestHamDeployment, hmem, ↓reduceDIte]
        congr 2
        ext
        exact List.Nodup.idxOf_getElem hnodup i.val (by omega)
      have hfilt : (Finset.univ.filter fun e : G.edgeSet ↦ D.stack e = encodeFin n (some i)) =
          {ei} := by
        ext e
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · intro he
          simp only [D, honestHamDeployment] at he
          split_ifs at he with hmem
          · have hidx := Option.some.inj (encodeFin_injective n he)
            have hidx_val : p.edges.idxOf e.1 = i.val := congrArg Fin.val hidx
            apply Subtype.ext
            have hget := List.getElem_idxOf (xs := p.edges) (x := e.1)
              (List.idxOf_lt_length_of_mem hmem)
            simpa [ei, hidx_val] using hget.symm
          · cases encodeFin_injective n he
        · rintro rfl
          exact hei
      rw [hfilt, Finset.card_singleton]

/-- Transcript-level completeness: every transcript in the support of the honest execution of the
Hamiltonian cycle protocol is accepted by the verifier (acceptance probability 1). -/
theorem ham_perfect_completeness_transcript {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (orderV : ∀ v : V, Fin (G.degree v) ≃ G.incidenceSet v)
    (orderE : Fin (Fintype.card G.edgeSet) ≃ G.edgeSet)
    {v₀ : V} (p : G.Walk v₀ v₀) (hp : p.IsHamiltonianCycle)
    {tr : HamProtocolTranscript G}
    (htr : tr ∈ (hamProtocolView G orderV orderE (honestHamDeployment G p hp)).support) :
    tr.accepted := by
  have hacc := ham_perfect_completeness G p hp
  rw [hamProtocolView, mem_support_pmfProd_iff, mem_support_pmfPi_iff] at htr
  obtain ⟨hverts, hglob⟩ := htr
  refine ⟨fun v ↦ ?_, (mem_support_globalStackView_accepts orderE _ hglob).mpr hacc.2⟩
  have hv := hverts v
  have hdeg := (hacc.1 v).1
  have hadj := (hacc.1 v).2
  simp only [hamVertexView, hamLocalVertexView, PMF.mem_support_bind_iff,
    Cslib.Probability.PMF.mem_support_uniformOfFintype, true_and] at hv
  rcases hv with ⟨π, hπ⟩
  let col1 : Fin (G.degree v) → Suit :=
    fun r ↦ (honestHamDeployment G p hp).mark ⟨(orderV v (π r)).1, (orderV v (π r)).2.1⟩
  have hcard2 : (Finset.univ.filter fun r : Fin (G.degree v) ↦ col1 r = .heart).card = 2 := by
    let eqv : Fin (G.degree v) ≃ G.incidenceSet v := π.trans (orderV v)
    have hbij : (Finset.univ.filter fun r : Fin (G.degree v) ↦ col1 r = .heart).card =
        (Finset.univ.filter fun e : G.incidenceSet v ↦
          (honestHamDeployment G p hp).mark ⟨e.1, e.2.1⟩ = .heart).card := by
      refine Finset.card_bij (fun r _ ↦ eqv r) ?_ ?_ ?_
      · intro r hr; simpa [col1, eqv] using hr
      · intro r₁ _ r₂ _ h; exact eqv.injective h
      · intro e he
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
        exact ⟨eqv.symm e, by simpa [col1, eqv] using he, by simp⟩
    rw [hbij]
    exact hdeg
  have hcard2' : (Finset.univ.filter fun r : Fin (G.degree v) ↦
      (honestHamDeployment G p hp).mark ⟨(orderV v (π r)).1, (orderV v (π r)).2.1⟩ = .heart).card =
      2 := hcard2
  simp only [hcard2', ↓reduceDIte, PMF.mem_support_bind_iff] at hπ
  rcases hπ with ⟨tr₂, htr₂, hrest⟩
  let hearts := Finset.univ.filter fun r : Fin (G.degree v) ↦ col1 r = .heart
  have hhearts_card : hearts.card = 2 := hcard2
  let hne : hearts.Nonempty := Finset.card_pos.mp (by omega)
  let i : Fin (G.degree v) := hearts.min' hne
  let j : Fin (G.degree v) := hearts.max' hne
  have hij_ne : i ≠ j := by
    intro heq
    have hsub : hearts ⊆ {i} := by
      intro x hx
      rw [Finset.mem_singleton]
      exact le_antisymm (heq ▸ Finset.le_max' hearts x hx) (Finset.min'_le hearts x hx)
    have hle := Finset.card_le_card hsub
    simp only [Finset.card_singleton] at hle
    omega
  have hi_heart : (honestHamDeployment G p hp).mark ⟨(orderV v (π i)).1, (orderV v (π i)).2.1⟩ =
      .heart := (Finset.mem_filter.mp (Finset.min'_mem hearts hne)).2
  have hj_heart : (honestHamDeployment G p hp).mark ⟨(orderV v (π j)).1, (orderV v (π j)).2.1⟩ =
      .heart := (Finset.mem_filter.mp (Finset.max'_mem hearts hne)).2
  have he_ne : orderV v (π i) ≠ orderV v (π j) :=
    fun h ↦ hij_ne (π.injective ((orderV v).injective h))
  have htr₂_acc : tr₂.accepted = true :=
    (mem_support_adjacentCheckView_accepted _ _ htr₂).mpr (hadj _ _ he_ne hi_heart hj_heart)
  simp only [htr₂_acc, ↓reduceIte, PMF.mem_support_map_iff,
    Cslib.Probability.PMF.mem_support_uniformOfFintype, true_and] at hrest
  rcases hrest with ⟨π', htrv⟩
  rw [← htrv]
  simp only [HamVertexTranscript.accepted, hcard2', ↓reduceIte, htr₂_acc]

/-! ### Lemma 2.2: Perfect Soundness (`main.tex:207-220`) -/

/-- **Lemma 2.2 (Perfect Soundness, `main.tex:207-220`)**: On any nonempty finite simple graph `G`,
if a card deployment `D` is accepted by the verifier (`hamAccepts G D`), then `G` possesses a
Hamiltonian cycle. (Equivalently, if `G` has no Hamiltonian cycle, the verifier rejects every
deployment.) -/
theorem ham_perfect_soundness {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (D : HamDeployment G) (hacc : hamAccepts G D) :
    ∃ (v₀ : V) (p : G.Walk v₀ v₀), p.IsHamiltonianCycle := by
  classical
  obtain ⟨hverts, hglob⟩ := hacc
  obtain ⟨hglob_val, hglob_cnt⟩ := (globalStackAccepts_iff D.stack).mp hglob
  let n := Fintype.card V
  -- Step 1: Define the subgraph `H ≤ G` of edges marked with `♡`.
  let H : SimpleGraph V :=
    { Adj := fun u v ↦ ∃ h : G.Adj u v, D.mark ⟨s(u, v), h⟩ = .heart
      symm := ⟨fun u v ⟨h, hm⟩ ↦ ⟨h.symm, by
        have hsym : (⟨s(v, u), h.symm⟩ : G.edgeSet) = ⟨s(u, v), h⟩ :=
          Subtype.ext Sym2.eq_swap
        rwa [hsym]⟩⟩
      loopless := ⟨fun u ⟨h, _⟩ ↦ G.loopless.irrefl u h⟩ }
  have hH_le : H ≤ G := fun _ _ ⟨h, _⟩ ↦ h
  have hH_edge : ∀ {e : Sym2 V}, e ∈ H.edgeSet → e ∈ G.edgeSet :=
    fun he ↦ SimpleGraph.edgeSet_mono hH_le he
  -- Step 2: Every vertex has `H.degree v = 2` (from Step 4).
  have hH_deg : ∀ v : V, H.degree v = 2 := by
    intro v
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have hbij : (H.neighborFinset v).card =
        (Finset.univ.filter fun e : G.incidenceSet v ↦ D.mark ⟨e.1, e.2.1⟩ = .heart).card := by
      refine Finset.card_bij
        (fun w hw ↦
          let hw' := (SimpleGraph.mem_neighborFinset H v w).mp hw
          ⟨s(v, w), hw'.1, by simp⟩)
        ?_ ?_ ?_
      · intro w hw
        have hw' := (SimpleGraph.mem_neighborFinset H v w).mp hw
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact hw'.2
      · intro w₁ hw₁ w₂ hw₂ heq
        have hsym : s(v, w₁) = s(v, w₂) := congrArg Subtype.val heq
        have h2 := ((SimpleGraph.mem_neighborFinset H v w₂).mp hw₂).1
        rw [Sym2.eq_iff] at hsym
        rcases hsym with ⟨_, h⟩ | ⟨h, _⟩
        · exact h
        · exact (h2.ne h).elim
      · intro e he
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
        obtain ⟨w, hw_eq⟩ := Sym2.mem_iff_exists.mp e.2.2
        have hvw : G.Adj v w := by
          have : s(v, w) ∈ G.edgeSet := hw_eq ▸ e.2.1
          exact this
        refine ⟨w, ?_, ?_⟩
        · rw [SimpleGraph.mem_neighborFinset]
          refine ⟨hvw, ?_⟩
          have heq : (⟨s(v, w), hvw⟩ : G.edgeSet) = ⟨e.1, e.2.1⟩ := Subtype.ext hw_eq.symm
          rwa [heq]
        · exact Subtype.ext hw_eq.symm
    rw [hbij]
    exact (hverts v).1
  -- Step 3: Since `Nonempty V` and `H.degree v = 2`, we have `3 ≤ n`.
  obtain ⟨v₀⟩ := ‹Nonempty V›
  have h3 : 3 ≤ n := by
    have hlt := H.degree_lt_card_verts v₀
    rw [hH_deg v₀] at hlt
    omega
  -- Step 4: Extract the `Fin n` label of every `H`-edge from Step 11 and Steps 5–8.
  have hstack_code : ∀ e : G.edgeSet, ∃ a : Option (Fin n), D.stack e = encodeFin n a :=
    fun e ↦ (isValidEncoding_iff (D.stack e)).mp (hglob_val e)
  have hH_nonzero : ∀ e : G.edgeSet, e.1 ∈ H.edgeSet →
      ∃ x : Fin n, D.stack e = encodeFin n (some x) := by
    intro e heH
    rcases e with ⟨e_sym, heG⟩
    induction e_sym using Sym2.ind with
    | _ u w =>
      have huwH : H.Adj u w := heH
      have hdeg_u := hH_deg u
      have hcard_nb : (H.neighborFinset u).card = 2 := by
        rw [SimpleGraph.card_neighborFinset_eq_degree, hdeg_u]
      have hw_mem : w ∈ H.neighborFinset u := (SimpleGraph.mem_neighborFinset H u w).mpr huwH
      have hpos : 0 < ((H.neighborFinset u).erase w).card := by
        rw [Finset.card_erase_of_mem hw_mem, hcard_nb]; omega
      obtain ⟨z, hz⟩ := Finset.card_pos.mp hpos
      rw [Finset.mem_erase, SimpleGraph.mem_neighborFinset] at hz
      have hne_wz : z ≠ w := hz.1
      have huzH : H.Adj u z := hz.2
      let e₁ : G.incidenceSet u := ⟨s(u, w), huwH.1, by simp⟩
      let e₂ : G.incidenceSet u := ⟨s(u, z), huzH.1, by simp⟩
      have he₁₂ : e₁ ≠ e₂ := by
        intro h
        have hsym : s(u, w) = s(u, z) := congrArg Subtype.val h
        rw [Sym2.eq_iff] at hsym
        rcases hsym with ⟨_, h⟩ | ⟨h, _⟩
        · exact hne_wz h.symm
        · exact huzH.1.ne h
      have hpass := (hverts u).2 e₁ e₂ he₁₂ huwH.2 huzH.2
      obtain ⟨a₁, ha₁⟩ := hstack_code ⟨e₁.1, e₁.2.1⟩
      obtain ⟨a₂, ha₂⟩ := hstack_code ⟨e₂.1, e₂.2.1⟩
      rw [ha₁, ha₂, adjacentCheckPasses_encodeFin_iff] at hpass
      rcases hpass with ⟨x, _, rfl, _, _⟩
      exact ⟨x, ha₁⟩
  -- Define `lbl : Sym2 V → Fin n` on all pairs, agreeing with the unique `encodeFin` on `H`-edges.
  let lbl : Sym2 V → Fin n := fun e ↦
    if h : e ∈ H.edgeSet then
      Classical.choose (hH_nonzero ⟨e, hH_edge h⟩ h)
    else
      ⟨0, by omega⟩
  have hlbl_spec : ∀ (e : Sym2 V) (h : e ∈ H.edgeSet),
      D.stack ⟨e, hH_edge h⟩ = encodeFin n (some (lbl e)) := by
    intro e h
    simp only [lbl, h, ↓reduceDIte]
    exact Classical.choose_spec (hH_nonzero ⟨e, hH_edge h⟩ h)
  have hlbl_inj : ∀ e₁ e₂ : Sym2 V, e₁ ∈ H.edgeSet → e₂ ∈ H.edgeSet →
      (∀ x ∈ e₁, x ∈ (Set.univ : Set V)) → (∀ x ∈ e₂, x ∈ (Set.univ : Set V)) →
      lbl e₁ = lbl e₂ → e₁ = e₂ := by
    intro e₁ e₂ h1 h2 _ _ heq
    let i : Fin n := lbl e₁
    have hs1 : D.stack ⟨e₁, hH_edge h1⟩ = encodeFin n (some i) := hlbl_spec e₁ h1
    have hs2 : D.stack ⟨e₂, hH_edge h2⟩ = encodeFin n (some i) := by
      rw [hlbl_spec e₂ h2, ← heq]
    have hcnt :
        (Finset.univ.filter fun e : G.edgeSet ↦ D.stack e = encodeFin n (some i)).card = 1 :=
      hglob_cnt i
    have hm1 : (⟨e₁, hH_edge h1⟩ : G.edgeSet) ∈
        Finset.univ.filter fun e : G.edgeSet ↦ D.stack e = encodeFin n (some i) := by
      simp [hs1]
    have hm2 : (⟨e₂, hH_edge h2⟩ : G.edgeSet) ∈
        Finset.univ.filter fun e : G.edgeSet ↦ D.stack e = encodeFin n (some i) := by
      simp [hs2]
    by_contra hne
    have hne' : (⟨e₁, hH_edge h1⟩ : G.edgeSet) ≠ ⟨e₂, hH_edge h2⟩ :=
      fun h ↦ hne (congrArg Subtype.val h)
    have hlt := Finset.one_lt_card.mpr ⟨_, hm1, _, hm2, hne'⟩
    omega
  have hlbl_adj : ∀ u ∈ (Set.univ : Set V), ∀ v w : V, H.Adj u v → H.Adj u w → v ≠ w →
      lbl s(u, v) = shiftDownPerm n (lbl s(u, w)) ∨
        lbl s(u, v) = shiftUpPerm n (lbl s(u, w)) := by
    intro u _ v w huv huw hvw
    let e₁ : G.incidenceSet u := ⟨s(u, v), huv.1, by simp⟩
    let e₂ : G.incidenceSet u := ⟨s(u, w), huw.1, by simp⟩
    have he₁₂ : e₁ ≠ e₂ := by
      intro h
      have hsym : s(u, v) = s(u, w) := congrArg Subtype.val h
      rw [Sym2.eq_iff] at hsym
      rcases hsym with ⟨_, h⟩ | ⟨h, _⟩
      · exact hvw h
      · exact huw.1.ne h
    have hpass := (hverts u).2 e₁ e₂ he₁₂ huv.2 huw.2
    have hs1 : D.stack ⟨e₁.1, e₁.2.1⟩ = encodeFin n (some (lbl s(u, v))) := hlbl_spec s(u, v) huv
    have hs2 : D.stack ⟨e₂.1, e₂.2.1⟩ = encodeFin n (some (lbl s(u, w))) := hlbl_spec s(u, w) huw
    rw [hs1, hs2, adjacentCheckPasses_encodeFin_iff] at hpass
    rcases hpass with ⟨x, y, hx, hy, hstep⟩
    have hx' : x = lbl s(u, v) := (Option.some.inj hx).symm
    have hy' : y = lbl s(u, w) := (Option.some.inj hy).symm
    subst hx'; subst hy'
    exact hstep
  -- Step 5: Invoke the unified cyclic-labeling walk theorem on `S = Set.univ`, `N = n`.
  obtain ⟨pH, hpH_cyc, hpH_len, _⟩ :=
    cyclicLabeling_walk_spec H Set.univ (fun _ _ _ _ ↦ trivial) (fun u _ ↦ hH_deg u)
      h3 lbl hlbl_inj hlbl_adj v₀ trivial
  let pG : G.Walk v₀ v₀ := pH.mapLe hH_le
  refine ⟨v₀, pG, ?_⟩
  rw [Walk.isHamiltonianCycle_iff_isCycle_and_length_eq]
  refine ⟨?_, ?_⟩
  · exact hpH_cyc.map (f := SimpleGraph.Hom.ofLE hH_le) Function.injective_id
  · simpa [pG] using hpH_len

/-- Contrapositive form of Lemma 2.2 (matching the exact wording of `main.tex:208`): if `G` has
no Hamiltonian cycle, then no card deployment is accepted by the verifier. -/
theorem ham_perfect_soundness_reject {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hno : ¬ ∃ (v₀ : V) (p : G.Walk v₀ v₀), p.IsHamiltonianCycle)
    (D : HamDeployment G) : ¬ hamAccepts G D :=
  fun hacc ↦ hno (ham_perfect_soundness G D hacc)

/-! ### Lemma 2.3: Perfect Zero-Knowledge (`main.tex:222-234`) -/

private lemma hamLocalVertexView_eq_canonical {d n : ℕ} (hd : 2 ≤ d) (hn : 0 < n)
    (locMark : Fin d → Suit) (locStack : Fin d → CardStack n)
    {r₁ r₂ : Fin d} (hr₁₂ : r₁ ≠ r₂) (a : Fin n)
    (hmark : ∀ r : Fin d, locMark r = .heart ↔ r = r₁ ∨ r = r₂)
    (hst₁ : locStack r₁ = encodeFin n (some a))
    (hst₂ : locStack r₂ = encodeFin n (some (shiftDownPerm n a))) :
    hamLocalVertexView locMark locStack = canonicalHamVertexView d n := by
  let r₀ : Fin d := ⟨0, by omega⟩
  let r₁' : Fin d := ⟨1, by omega⟩
  have hr01 : r₀ ≠ r₁' := by intro h; have := congrArg Fin.val h; simp [r₀, r₁'] at this
  let a₀ : Fin n := ⟨0, hn⟩
  let cMark : Fin d → Suit := fun r ↦ if r = r₀ ∨ r = r₁' then .heart else .spade
  let cStack : Fin d → CardStack n := fun r ↦
    if r = r₀ then encodeFin n (some a₀)
    else if r = r₁' then encodeFin n (some (shiftDownPerm n a₀))
    else encodeFin n none
  have hcanon : canonicalHamVertexView d n = hamLocalVertexView cMark cStack := by
    unfold canonicalHamVertexView
    have hcond : 2 ≤ d ∧ 0 < n := ⟨hd, hn⟩
    simp only [hcond]
    rfl
  rw [hcanon]
  -- Step 1: Simplify the Step 9 `π'.trans π` to an independent uniform `idx`.
  let stepBody : (Fin d → Suit) → (Fin d → CardStack n) → Equiv.Perm (Fin d) →
      PMF (HamVertexTranscript d n) :=
    fun m st π ↦
      let col1 : Fin d → Suit := fun r ↦ m (π r)
      if h2 : (Finset.univ.filter fun r : Fin d ↦ col1 r = .heart).card = 2 then
        let hearts := Finset.univ.filter fun r : Fin d ↦ col1 r = .heart
        let hne : hearts.Nonempty := Finset.card_pos.mp (by dsimp [hearts]; omega)
        let i : Fin d := hearts.min' hne
        let j : Fin d := hearts.max' hne
        (adjacentCheckView (st (π i)) (st (π j))).bind fun tr₂ ↦
          if tr₂.accepted then
            (Cslib.Probability.PMF.uniformOfFintype (Equiv.Perm (Fin d))).map fun idx ↦
              HamVertexTranscript.mk col1 (some (tr₂, some idx))
          else
            PMF.pure (HamVertexTranscript.mk col1 (some (tr₂, none)))
      else
        PMF.pure (HamVertexTranscript.mk col1 none)
  have hInner : ∀ (m : Fin d → Suit) (st : Fin d → CardStack n),
      hamLocalVertexView m st =
        (Cslib.Probability.PMF.uniformOfFintype (Equiv.Perm (Fin d))).bind (stepBody m st) := by
    intro m st
    unfold hamLocalVertexView
    congr 1
    funext π
    dsimp only [stepBody]
    split_ifs with h2
    · congr 1
      funext tr₂
      split_ifs with hacc
      · simp only [PMF.map]
        exact uniformOfFintype_bind_trans_fixed π
          (fun idx ↦ PMF.pure (HamVertexTranscript.mk (fun r ↦ m (π r)) (some (tr₂, some idx))))
      · rfl
    · rfl
  rw [hInner locMark locStack, hInner cMark cStack]
  -- Step 2: Pick a permutation `α` sending `r₀ ↦ r₁` and `r₁' ↦ r₂`.
  obtain ⟨α, hα0, hα1⟩ := exists_perm_map_pair hr01 hr₁₂
  have hmark_α : ∀ r : Fin d, locMark (α r) = cMark r := by
    intro r
    by_cases hr : r = r₀ ∨ r = r₁'
    · have h1 : locMark (α r) = .heart := by
        rw [hmark]
        rcases hr with rfl | rfl
        · exact Or.inl hα0
        · exact Or.inr hα1
      simp [cMark, hr, h1]
    · have h1 : locMark (α r) ≠ .heart := by
        intro hm
        rw [hmark] at hm
        rcases hm with h | h
        · exact hr (Or.inl (α.injective (h.trans hα0.symm)))
        · exact hr (Or.inr (α.injective (h.trans hα1.symm)))
      cases hval : locMark (α r)
      · exact (h1 hval).elim
      · simp [cMark, hr]
  have hstep : stepBody cMark cStack = fun π ↦ stepBody locMark locStack (π.trans α) := by
    funext π
    dsimp only [stepBody]
    have hcol_pt : ∀ r : Fin d, cMark (π r) = locMark ((π.trans α) r) :=
      fun r ↦ (hmark_α (π r)).symm
    simp_rw [hcol_pt]
    split_ifs with h2
    · congr 1
      let hearts := Finset.univ.filter fun r : Fin d ↦ locMark ((π.trans α) r) = .heart
      have hhearts_card : hearts.card = 2 := h2
      let hne : hearts.Nonempty := Finset.card_pos.mp (by omega)
      let i : Fin d := hearts.min' hne
      let j : Fin d := hearts.max' hne
      have hi_mem : i ∈ hearts := Finset.min'_mem hearts hne
      have hj_mem : j ∈ hearts := Finset.max'_mem hearts hne
      have hij_ne : i ≠ j := by
        intro heq
        have hsub : hearts ⊆ {i} := fun x hx ↦
          Finset.mem_singleton.mpr
            (le_antisymm (heq ▸ Finset.le_max' hearts x hx) (Finset.min'_le hearts x hx))
        have hle := Finset.card_le_card hsub
        simp only [Finset.card_singleton] at hle
        omega
      have hπi : π i = r₀ ∨ π i = r₁' := by
        have hm : cMark (π i) = .heart := by
          have := (Finset.mem_filter.mp hi_mem).2
          simpa [hmark_α] using this
        by_contra hnot
        simp [cMark, hnot] at hm
      have hπj : π j = r₀ ∨ π j = r₁' := by
        have hm : cMark (π j) = .heart := by
          have := (Finset.mem_filter.mp hj_mem).2
          simpa [hmark_α] using this
        by_contra hnot
        simp [cMark, hnot] at hm
      rcases hπi with hi0 | hi1 <;> rcases hπj with hj0 | hj1
      · exact (hij_ne (π.injective (hi0.trans hj0.symm))).elim
      · change adjacentCheckView (cStack (π i)) (cStack (π j)) =
          adjacentCheckView (locStack (α (π i))) (locStack (α (π j)))
        rw [hi0, hj1, hα0, hα1, hst₁, hst₂]
        simp only [cStack, ↓reduceIte, hr01.symm]
        exact (adjacentCheckView_encodeFin_succ hn a).symm
      · change adjacentCheckView (cStack (π i)) (cStack (π j)) =
          adjacentCheckView (locStack (α (π i))) (locStack (α (π j)))
        rw [hi1, hj0, hα0, hα1, hst₁, hst₂]
        simp only [cStack, ↓reduceIte, hr01.symm]
        exact (adjacentCheckView_encodeFin_pred hn a).symm
      · exact (hij_ne (π.injective (hi1.trans hj1.symm))).elim
    · rfl
  rw [hstep]
  exact (uniformOfFintype_bind_trans_equiv α (stepBody locMark locStack)).symm

/-- **Lemma 2.3 (Perfect Zero-Knowledge, `main.tex:222-234`)**: For every Hamiltonian cycle `p` of
`G` and every public layout `(orderV, orderE)`, the verifier's complete transcript distribution
`hamProtocolView` equals the solution-independent simulator `hamSimulator G`. -/
theorem ham_zero_knowledge {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (orderV : ∀ v : V, Fin (G.degree v) ≃ G.incidenceSet v)
    (orderE : Fin (Fintype.card G.edgeSet) ≃ G.edgeSet)
    {v₀ : V} (p : G.Walk v₀ v₀) (hp : p.IsHamiltonianCycle) :
    hamProtocolView G orderV orderE (honestHamDeployment G p hp) = hamSimulator G := by
  have hacc := ham_perfect_completeness G p hp
  have hn : 0 < Fintype.card V := by
    have := hamCycle_three_le_card hp
    omega
  refine pmfProd_congr (pmfPi_congr fun v ↦ ?_) (globalStackView_eq_canonical orderE _ hacc.2)
  obtain ⟨k, e₁, e₂, he₁₂, hmarks, hst₁, hst₂⟩ := hamCycle_incident_edges_spec hp v
  have hd : 2 ≤ G.degree v := by
    have hdeg := (hacc.1 v).1
    unfold hamVertexDegAccepts at hdeg
    have hle := Finset.card_filter_le (s := (Finset.univ : Finset (G.incidenceSet v)))
      (p := fun e ↦ (honestHamDeployment G p hp).mark ⟨e.1, e.2.1⟩ = .heart)
    have hcard : (Finset.univ : Finset (G.incidenceSet v)).card = G.degree v := by
      rw [Finset.card_univ]
      have := Fintype.card_congr (orderV v)
      simp only [Fintype.card_fin] at this
      exact this.symm
    omega
  let r₁ : Fin (G.degree v) := (orderV v).symm e₁
  let r₂ : Fin (G.degree v) := (orderV v).symm e₂
  have hr₁₂ : r₁ ≠ r₂ := fun h ↦ he₁₂ ((orderV v).symm.injective h)
  refine hamLocalVertexView_eq_canonical hd hn _ _ hr₁₂ (shiftUpPerm (Fintype.card V) k) ?_ ?_ ?_
  · intro r
    rw [hmarks (orderV v r)]
    simp only [r₁, r₂, Equiv.eq_symm_apply]
  · simpa [r₁] using hst₁
  · simpa [r₂] using hst₂

/-- Witness indistinguishability corollary: any two Hamiltonian cycles of `G` induce the exact
same transcript distribution. -/
theorem ham_witness_indistinguishable {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (orderV : ∀ v : V, Fin (G.degree v) ≃ G.incidenceSet v)
    (orderE : Fin (Fintype.card G.edgeSet) ≃ G.edgeSet)
    (w₁ w₂ : HamCycleWitness G) :
    hamProtocolView G orderV orderE (honestHamDeployment G w₁.walk w₁.isHamCycle) =
      hamProtocolView G orderV orderE (honestHamDeployment G w₂.walk w₂.isHamCycle) := by
  rw [ham_zero_knowledge G orderV orderE w₁.walk w₁.isHamCycle,
    ham_zero_knowledge G orderV orderE w₂.walk w₂.isHamCycle]

/-- Bayesian zero-knowledge corollary (via `Cslib.Probability.PMF`): for any prior distribution over
Hamiltonian cycles of `G`, conditioning on any realized protocol transcript leaves the posterior
distribution over solutions identically equal to the prior. -/
theorem ham_posterior_eq_prior {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (orderV : ∀ v : V, Fin (G.degree v) ≃ G.incidenceSet v)
    (orderE : Fin (Fintype.card G.edgeSet) ≃ G.edgeSet)
    (prior : PMF (HamCycleWitness G))
    (tr : HamProtocolTranscript G)
    (htr : tr ∈ (prior.bind fun w ↦
      hamProtocolView G orderV orderE (honestHamDeployment G w.walk w.isHamCycle)).support) :
    Cslib.Probability.PMF.posteriorDist prior
      (fun w ↦ hamProtocolView G orderV orderE (honestHamDeployment G w.walk w.isHamCycle))
      tr htr = prior :=
  Cslib.Probability.PMF.posteriorDist_eq_prior_of_outputIndist prior _
    (ham_witness_indistinguishable G orderV orderE) tr htr

/-! ### Card Complexity Bounds (Section 4, `main.tex:356`) -/

/-- Exact number of edge-deployed encoding cards used by the Hamiltonian cycle protocol:
each edge receives `1` card (`E_1`) and `|V|` cards (`E_n`), totaling `(|V| + 1) * |E|`. -/
def hamEncodingCards {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ :=
  (Fintype.card V + 1) * G.edgeFinset.card

/-- Total number of physical cards including reusable indexing cards (`maxDegree` for Matrix 1
and `|V|` for Matrix 2, reused across vertex checks). -/
def hamTotalCards {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ :=
  hamEncodingCards G + G.maxDegree + Fintype.card V

/-- Section 4 card complexity (`main.tex:356`): for any finite simple graph `G` with `|V| ≥ 1`
and `|E| ≥ 1`, the Hamiltonian cycle protocol uses `Θ(|E| |V|)` cards (explicitly,
`|E| * |V| ≤ hamTotalCards G ≤ 4 * |E| * |V|`). -/
theorem hamTotalCards_theta_bounds {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hV : 1 ≤ Fintype.card V) (hE : 1 ≤ G.edgeFinset.card) :
    G.edgeFinset.card * Fintype.card V ≤ hamTotalCards G ∧
      hamTotalCards G ≤ 4 * (G.edgeFinset.card * Fintype.card V) := by
  have hmax : G.maxDegree ≤ Fintype.card V := by
    rw [SimpleGraph.maxDegree]
    cases h : (Finset.univ.image fun v ↦ G.degree v).max with
    | bot => simp
    | coe m =>
      obtain ⟨v, _, hv⟩ := Finset.mem_image.mp (Finset.mem_of_max h)
      simp only [WithBot.unbotD_coe]
      have hlt := G.degree_lt_card_verts v
      omega
  unfold hamTotalCards hamEncodingCards
  have h1 : G.edgeFinset.card ≤ G.edgeFinset.card * Fintype.card V :=
    Nat.le_mul_of_pos_right _ hV
  have h2 : Fintype.card V ≤ G.edgeFinset.card * Fintype.card V :=
    Nat.le_mul_of_pos_left _ hE
  constructor
  · nlinarith
  · nlinarith

/-! ### Formalization Note Counterexample: Literal Step 11 Without Stack Well-Formedness -/

/-- Two `K_4` cliques on `{0, 1, 2, 3}` and `{4, 5, 6, 7}` joined by a single bridge edge
`{3, 4}`: a connected 8-vertex non-Hamiltonian graph with 13 edges. -/
private def twoK4BridgeGraph : SimpleGraph (Fin 8) where
  Adj u v :=
    u ≠ v ∧ ((u.val < 4 ∧ v.val < 4) ∨ (4 ≤ u.val ∧ 4 ≤ v.val) ∨
      (u = 3 ∧ v = 4) ∨ (u = 4 ∧ v = 3))
  symm := ⟨fun _ _ h ↦ by
    refine ⟨h.1.symm, ?_⟩
    rcases h.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨h2, h1⟩
    · exact Or.inr (Or.inl ⟨h2, h1⟩)
    · exact Or.inr (Or.inr (Or.inr ⟨h2, h1⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨h2, h1⟩))⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

private instance : DecidableRel twoK4BridgeGraph.Adj := fun u v ↦ by
  unfold twoK4BridgeGraph
  infer_instance

private lemma twoK4BridgeGraph_connected : twoK4BridgeGraph.Connected := by
  refine ⟨fun u v ↦ ?_⟩
  have hreach3 : ∀ x : Fin 8, x.val < 4 → twoK4BridgeGraph.Reachable x 3 := by
    intro x hx
    by_cases h : x = 3
    · subst h; exact Reachable.refl _
    · exact Adj.reachable ⟨h, Or.inl ⟨hx, by decide⟩⟩
  have hreach4 : ∀ x : Fin 8, 4 ≤ x.val → twoK4BridgeGraph.Reachable 4 x := by
    intro x hx
    by_cases h : x = 4
    · subst h; exact Reachable.refl _
    · exact Adj.reachable ⟨Ne.symm h, Or.inr (Or.inl ⟨by decide, hx⟩)⟩
  have h34 : twoK4BridgeGraph.Reachable 3 4 :=
    Adj.reachable ⟨by decide, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
  by_cases hu : u.val < 4 <;> by_cases hv : v.val < 4
  · exact (hreach3 u hu).trans (hreach3 v hv).symm
  · exact (hreach3 u hu).trans (h34.trans (hreach4 v (by omega)))
  · exact ((hreach4 u (by omega)).symm.trans h34.symm).trans (hreach3 v hv).symm
  · exact (hreach4 u (by omega)).symm.trans (hreach4 v (by omega))

private lemma twoK4BridgeGraph_not_hamiltonian :
    ¬ ∃ (v₀ : Fin 8) (p : twoK4BridgeGraph.Walk v₀ v₀), p.IsHamiltonianCycle := by
  rintro ⟨v₀, p, hp⟩
  have hbridge : twoK4BridgeGraph.IsBridge s((3 : Fin 8), (4 : Fin 8)) := by
    rw [SimpleGraph.isBridge_iff]
    intro hreach
    obtain ⟨w⟩ := hreach
    have hstay : ∀ {a b : Fin 8}
        (q : (twoK4BridgeGraph.deleteEdges {s((3 : Fin 8), (4 : Fin 8))}).Walk a b),
        a.val < 4 → b.val < 4 := by
      intro a b q
      induction q with
      | nil => exact id
      | cons hadj _ ih =>
        intro ha
        rw [SimpleGraph.deleteEdges_adj] at hadj
        rcases hadj.1.2 with ⟨_, hb⟩ | ⟨hge, _⟩ | ⟨h3, h4⟩ | ⟨h4, h3⟩
        · exact ih hb
        · omega
        · exfalso; exact hadj.2 (by simp [h3, h4])
        · omega
    have hlt := hstay w (by decide)
    omega
  exact SimpleGraph.IsBridge.not_isHamiltonian hbridge hp.isHamiltonian

/-- Multi-heart stack with hearts at positions `3` and `7` (1-indexed 4 and 8) in `Fin 8`. -/
private def multiHeartStack48 : CardStack 8 :=
  fun r ↦ if r.val = 3 ∨ r.val = 7 then .heart else .spade

private lemma multiHeartStack48_ne_encodeFin (i : Fin 8) :
    multiHeartStack48 ≠ encodeFin 8 (some i) := by
  intro h
  have h3 := congrFun h ⟨3, by omega⟩
  have h7 := congrFun h ⟨7, by omega⟩
  have hi3 : (⟨3, by omega⟩ : Fin 8) = i := by
    by_contra hne
    rw [encodeFin_some_of_ne hne] at h3
    simp [multiHeartStack48] at h3
  have hi7 : (⟨7, by omega⟩ : Fin 8) = i := by
    by_contra hne
    rw [encodeFin_some_of_ne hne] at h7
    simp [multiHeartStack48] at h7
  have hval : (3 : ℕ) = 7 := congrArg Fin.val (hi3.trans hi7.symm)
  omega

/-- Adversarial card deployment on `twoK4BridgeGraph` that marks two disjoint 4-cycles
`(0-1-2-3-0)` and `(4-5-6-7-4)`, uses the multi-heart stack `{4, 8}` on the closing edge of each
4-cycle, places `E_8(4)` and `E_8(8)` on two diagonal decoy edges, and marks the bridge `{3, 4}`
with `♠` and `E_8(0)`. -/
private def cheatingTwoK4Deployment : HamDeployment twoK4BridgeGraph where
  mark e :=
    if e.1 = s(0, 1) ∨ e.1 = s(1, 2) ∨ e.1 = s(2, 3) ∨ e.1 = s(3, 0) ∨
       e.1 = s(4, 5) ∨ e.1 = s(5, 6) ∨ e.1 = s(6, 7) ∨ e.1 = s(7, 4) then
      .heart
    else
      .spade
  stack e :=
    if e.1 = s(0, 1) then encodeFin 8 (some ⟨0, by omega⟩)
    else if e.1 = s(1, 2) then encodeFin 8 (some ⟨1, by omega⟩)
    else if e.1 = s(2, 3) then encodeFin 8 (some ⟨2, by omega⟩)
    else if e.1 = s(3, 0) then multiHeartStack48
    else if e.1 = s(4, 5) then encodeFin 8 (some ⟨4, by omega⟩)
    else if e.1 = s(5, 6) then encodeFin 8 (some ⟨5, by omega⟩)
    else if e.1 = s(6, 7) then encodeFin 8 (some ⟨6, by omega⟩)
    else if e.1 = s(7, 4) then multiHeartStack48
    else if e.1 = s(0, 2) then encodeFin 8 (some ⟨3, by omega⟩)
    else if e.1 = s(4, 6) then encodeFin 8 (some ⟨7, by omega⟩)
    else encodeFin 8 none

private lemma cheating_adj_check_pair :
    adjacentCheckPasses (encodeFin 8 (some ⟨0, by omega⟩)) (encodeFin 8 (some ⟨1, by omega⟩)) ∧
    adjacentCheckPasses (encodeFin 8 (some ⟨1, by omega⟩)) (encodeFin 8 (some ⟨2, by omega⟩)) ∧
    adjacentCheckPasses (encodeFin 8 (some ⟨2, by omega⟩)) multiHeartStack48 ∧
    adjacentCheckPasses multiHeartStack48 (encodeFin 8 (some ⟨0, by omega⟩)) ∧
    adjacentCheckPasses (encodeFin 8 (some ⟨4, by omega⟩)) (encodeFin 8 (some ⟨5, by omega⟩)) ∧
    adjacentCheckPasses (encodeFin 8 (some ⟨5, by omega⟩)) (encodeFin 8 (some ⟨6, by omega⟩)) ∧
    adjacentCheckPasses (encodeFin 8 (some ⟨6, by omega⟩)) multiHeartStack48 ∧
    adjacentCheckPasses multiHeartStack48 (encodeFin 8 (some ⟨4, by omega⟩)) := by
  have hup : ∀ (a b : Fin 8), a.val = (b.val + 7) % 8 → a = shiftUpPerm 8 b := by
    intro a b h
    exact Fin.ext (by rw [shiftUpPerm_val]; exact h)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [adjacentCheckPasses_encodeFin_iff]
    exact ⟨_, _, rfl, rfl, Or.inr (hup ⟨0, by omega⟩ ⟨1, by omega⟩ (by decide))⟩
  · rw [adjacentCheckPasses_encodeFin_iff]
    exact ⟨_, _, rfl, rfl, Or.inr (hup ⟨1, by omega⟩ ⟨2, by omega⟩ (by decide))⟩
  · right; refine ⟨⟨2, by omega⟩, by simp, ?_⟩
    dsimp only
    rw [shiftUp_apply]
    simp [multiHeartStack48, shiftDownPerm_val]
  · right; refine ⟨⟨7, by omega⟩, by simp [multiHeartStack48], ?_⟩
    dsimp only
    rw [shiftUp_apply, encodeFin_some_apply]
    have h0 : shiftDownPerm 8 ⟨7, by omega⟩ = ⟨0, by omega⟩ :=
      Fin.ext (by rw [shiftDownPerm_val]; decide)
    rw [h0]
    rfl
  · rw [adjacentCheckPasses_encodeFin_iff]
    exact ⟨_, _, rfl, rfl, Or.inr (hup ⟨4, by omega⟩ ⟨5, by omega⟩ (by decide))⟩
  · rw [adjacentCheckPasses_encodeFin_iff]
    exact ⟨_, _, rfl, rfl, Or.inr (hup ⟨5, by omega⟩ ⟨6, by omega⟩ (by decide))⟩
  · right; refine ⟨⟨6, by omega⟩, by simp, ?_⟩
    dsimp only
    rw [shiftUp_apply]
    simp [multiHeartStack48, shiftDownPerm_val]
  · right; refine ⟨⟨3, by omega⟩, by simp [multiHeartStack48], ?_⟩
    dsimp only
    rw [shiftUp_apply, encodeFin_some_apply]
    have h4 : shiftDownPerm 8 ⟨3, by omega⟩ = ⟨4, by omega⟩ :=
      Fin.ext (by rw [shiftDownPerm_val]; decide)
    rw [h4]
    rfl

/-- **Formalization Note Counterexample (Section 2, Step 11, `main.tex:131`)**:
Without checking stack well-formedness (`IsValidEncoding`, i.e., at most one heart per stack, as
assumed in the soundness proof at `main.tex:217`), there exists a connected 8-vertex
non-Hamiltonian graph (`twoK4BridgeGraph`) and a raw card deployment that passes every vertex check
(Steps 3–10) and the literal Step 11 count check (`hamLiteralStep11Accepts`), yet is rejected by
the well-formed check `hamAccepts`. -/
theorem ham_literal_step11_counterexample :
    ∃ (G : SimpleGraph (Fin 8)) (_ : DecidableRel G.Adj) (D : HamDeployment G),
      G.Connected ∧
      (¬ ∃ (v₀ : Fin 8) (p : G.Walk v₀ v₀), p.IsHamiltonianCycle) ∧
      (∀ v : Fin 8, hamVertexDegAccepts G D v ∧ hamVertexAdjAccepts G D v) ∧
      hamLiteralStep11Accepts G D ∧
      ¬ hamAccepts G D := by
  refine ⟨twoK4BridgeGraph, inferInstance, cheatingTwoK4Deployment, twoK4BridgeGraph_connected,
    twoK4BridgeGraph_not_hamiltonian, ?_, ?_, ?_⟩
  · have hpair := cheating_adj_check_pair
    have hmark_iff : ∀ (v : Fin 8) (w₁ w₂ : Fin 8) (hw₁ : twoK4BridgeGraph.Adj v w₁)
        (hw₂ : twoK4BridgeGraph.Adj v w₂),
        (∀ w : Fin 8, twoK4BridgeGraph.Adj v w →
          ((s(v, w) = s(0, 1) ∨ s(v, w) = s(1, 2) ∨ s(v, w) = s(2, 3) ∨ s(v, w) = s(3, 0) ∨
            s(v, w) = s(4, 5) ∨ s(v, w) = s(5, 6) ∨ s(v, w) = s(6, 7) ∨ s(v, w) = s(7, 4)) ↔
            w = w₁ ∨ w = w₂)) →
        ∀ e : twoK4BridgeGraph.incidenceSet v,
          cheatingTwoK4Deployment.mark ⟨e.1, e.2.1⟩ = .heart ↔
            e = ⟨s(v, w₁), hw₁, by simp⟩ ∨ e = ⟨s(v, w₂), hw₂, by simp⟩ := by
      intro v w₁ w₂ hw₁ hw₂ hchar e
      obtain ⟨w, hw_eq⟩ := Sym2.mem_iff_exists.mp e.2.2
      have hvw : twoK4BridgeGraph.Adj v w := by
        have : s(v, w) ∈ twoK4BridgeGraph.edgeSet := hw_eq ▸ e.2.1
        exact this
      have he_eq : e = ⟨s(v, w), hvw, by simp⟩ := Subtype.ext hw_eq
      rw [he_eq]
      simp only [cheatingTwoK4Deployment, ite_eq_left_iff, reduceCtorEq, imp_false, not_not]
      rw [hchar w hvw]
      constructor
      · rintro (rfl | rfl)
        · exact Or.inl rfl
        · exact Or.inr rfl
      · rintro (h | h)
        · have hsym : s(v, w) = s(v, w₁) := congrArg Subtype.val h
          rw [Sym2.eq_iff] at hsym
          rcases hsym with ⟨_, rfl⟩ | ⟨h', _⟩
          · exact Or.inl rfl
          · exact (hw₁.ne h').elim
        · have hsym : s(v, w) = s(v, w₂) := congrArg Subtype.val h
          rw [Sym2.eq_iff] at hsym
          rcases hsym with ⟨_, rfl⟩ | ⟨h', _⟩
          · exact Or.inr rfl
          · exact (hw₂.ne h').elim
    have hdeg_and_adj : ∀ v : Fin 8,
        ∃ e₁ e₂ : twoK4BridgeGraph.incidenceSet v,
          e₁ ≠ e₂ ∧
          (∀ e : twoK4BridgeGraph.incidenceSet v,
            cheatingTwoK4Deployment.mark ⟨e.1, e.2.1⟩ = .heart ↔ e = e₁ ∨ e = e₂) ∧
          adjacentCheckPasses (cheatingTwoK4Deployment.stack ⟨e₁.1, e₁.2.1⟩)
            (cheatingTwoK4Deployment.stack ⟨e₂.1, e₂.2.1⟩) := by
      intro v
      fin_cases v
      · refine ⟨⟨s(0, 3), by decide, by simp⟩, ⟨s(0, 1), by decide, by simp⟩, by decide,
          hmark_iff 0 3 1 (by decide) (by decide) (by decide), ?_⟩
        have hst1 : cheatingTwoK4Deployment.stack ⟨s(0, 3), by decide⟩ = multiHeartStack48 := by
          rw [show (⟨s(0, 3), by decide⟩ : twoK4BridgeGraph.edgeSet) = ⟨s(3, 0), by decide⟩ from
            Subtype.ext Sym2.eq_swap]; simp [cheatingTwoK4Deployment]; rfl
        have hst2 : cheatingTwoK4Deployment.stack ⟨s(0, 1), by decide⟩ =
            encodeFin 8 (some ⟨0, by omega⟩) := by simp [cheatingTwoK4Deployment]; rfl
        rw [hst1, hst2]; exact hpair.2.2.2.1
      · refine ⟨⟨s(1, 0), by decide, by simp⟩, ⟨s(1, 2), by decide, by simp⟩, by decide,
          hmark_iff 1 0 2 (by decide) (by decide) (by decide), ?_⟩
        have hst1 : cheatingTwoK4Deployment.stack ⟨s(1, 0), by decide⟩ =
            encodeFin 8 (some ⟨0, by omega⟩) := by
          rw [show (⟨s(1, 0), by decide⟩ : twoK4BridgeGraph.edgeSet) = ⟨s(0, 1), by decide⟩ from
            Subtype.ext Sym2.eq_swap]; simp [cheatingTwoK4Deployment]; rfl
        have hst2 : cheatingTwoK4Deployment.stack ⟨s(1, 2), by decide⟩ =
            encodeFin 8 (some ⟨1, by omega⟩) := by simp [cheatingTwoK4Deployment]; rfl
        rw [hst1, hst2]; exact hpair.1
      · refine ⟨⟨s(2, 1), by decide, by simp⟩, ⟨s(2, 3), by decide, by simp⟩, by decide,
          hmark_iff 2 1 3 (by decide) (by decide) (by decide), ?_⟩
        have hst1 : cheatingTwoK4Deployment.stack ⟨s(2, 1), by decide⟩ =
            encodeFin 8 (some ⟨1, by omega⟩) := by
          rw [show (⟨s(2, 1), by decide⟩ : twoK4BridgeGraph.edgeSet) = ⟨s(1, 2), by decide⟩ from
            Subtype.ext Sym2.eq_swap]; simp [cheatingTwoK4Deployment]; rfl
        have hst2 : cheatingTwoK4Deployment.stack ⟨s(2, 3), by decide⟩ =
            encodeFin 8 (some ⟨2, by omega⟩) := by simp [cheatingTwoK4Deployment]; rfl
        rw [hst1, hst2]; exact hpair.2.1
      · refine ⟨⟨s(3, 2), by decide, by simp⟩, ⟨s(3, 0), by decide, by simp⟩, by decide,
          hmark_iff 3 2 0 (by decide) (by decide) (by decide), ?_⟩
        have hst1 : cheatingTwoK4Deployment.stack ⟨s(3, 2), by decide⟩ =
            encodeFin 8 (some ⟨2, by omega⟩) := by
          rw [show (⟨s(3, 2), by decide⟩ : twoK4BridgeGraph.edgeSet) = ⟨s(2, 3), by decide⟩ from
            Subtype.ext Sym2.eq_swap]; simp [cheatingTwoK4Deployment]; rfl
        have hst2 : cheatingTwoK4Deployment.stack ⟨s(3, 0), by decide⟩ = multiHeartStack48 := by
          simp [cheatingTwoK4Deployment]; rfl
        rw [hst1, hst2]; exact hpair.2.2.1
      · refine ⟨⟨s(4, 7), by decide, by simp⟩, ⟨s(4, 5), by decide, by simp⟩, by decide,
          hmark_iff 4 7 5 (by decide) (by decide) (by decide), ?_⟩
        have hst1 : cheatingTwoK4Deployment.stack ⟨s(4, 7), by decide⟩ = multiHeartStack48 := by
          rw [show (⟨s(4, 7), by decide⟩ : twoK4BridgeGraph.edgeSet) = ⟨s(7, 4), by decide⟩ from
            Subtype.ext Sym2.eq_swap]; simp [cheatingTwoK4Deployment]; rfl
        have hst2 : cheatingTwoK4Deployment.stack ⟨s(4, 5), by decide⟩ =
            encodeFin 8 (some ⟨4, by omega⟩) := by simp [cheatingTwoK4Deployment]; rfl
        rw [hst1, hst2]; exact hpair.2.2.2.2.2.2.2
      · refine ⟨⟨s(5, 4), by decide, by simp⟩, ⟨s(5, 6), by decide, by simp⟩, by decide,
          hmark_iff 5 4 6 (by decide) (by decide) (by decide), ?_⟩
        have hst1 : cheatingTwoK4Deployment.stack ⟨s(5, 4), by decide⟩ =
            encodeFin 8 (some ⟨4, by omega⟩) := by
          rw [show (⟨s(5, 4), by decide⟩ : twoK4BridgeGraph.edgeSet) = ⟨s(4, 5), by decide⟩ from
            Subtype.ext Sym2.eq_swap]; simp [cheatingTwoK4Deployment]; rfl
        have hst2 : cheatingTwoK4Deployment.stack ⟨s(5, 6), by decide⟩ =
            encodeFin 8 (some ⟨5, by omega⟩) := by simp [cheatingTwoK4Deployment]; rfl
        rw [hst1, hst2]; exact hpair.2.2.2.2.1
      · refine ⟨⟨s(6, 5), by decide, by simp⟩, ⟨s(6, 7), by decide, by simp⟩, by decide,
          hmark_iff 6 5 7 (by decide) (by decide) (by decide), ?_⟩
        have hst1 : cheatingTwoK4Deployment.stack ⟨s(6, 5), by decide⟩ =
            encodeFin 8 (some ⟨5, by omega⟩) := by
          rw [show (⟨s(6, 5), by decide⟩ : twoK4BridgeGraph.edgeSet) = ⟨s(5, 6), by decide⟩ from
            Subtype.ext Sym2.eq_swap]; simp [cheatingTwoK4Deployment]; rfl
        have hst2 : cheatingTwoK4Deployment.stack ⟨s(6, 7), by decide⟩ =
            encodeFin 8 (some ⟨6, by omega⟩) := by simp [cheatingTwoK4Deployment]; rfl
        rw [hst1, hst2]; exact hpair.2.2.2.2.2.1
      · refine ⟨⟨s(7, 6), by decide, by simp⟩, ⟨s(7, 4), by decide, by simp⟩, by decide,
          hmark_iff 7 6 4 (by decide) (by decide) (by decide), ?_⟩
        have hst1 : cheatingTwoK4Deployment.stack ⟨s(7, 6), by decide⟩ =
            encodeFin 8 (some ⟨6, by omega⟩) := by
          rw [show (⟨s(7, 6), by decide⟩ : twoK4BridgeGraph.edgeSet) = ⟨s(6, 7), by decide⟩ from
            Subtype.ext Sym2.eq_swap]; simp [cheatingTwoK4Deployment]; rfl
        have hst2 : cheatingTwoK4Deployment.stack ⟨s(7, 4), by decide⟩ = multiHeartStack48 := by
          simp [cheatingTwoK4Deployment]; rfl
        rw [hst1, hst2]; exact hpair.2.2.2.2.2.2.1
    intro v
    obtain ⟨e₁, e₂, he₁₂, hmarks, hpass⟩ := hdeg_and_adj v
    constructor
    · unfold hamVertexDegAccepts
      have hfilt : (Finset.univ.filter fun e : twoK4BridgeGraph.incidenceSet v ↦
          cheatingTwoK4Deployment.mark ⟨e.1, e.2.1⟩ = .heart) = {e₁, e₂} := by
        ext e
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        exact hmarks e
      rw [hfilt, Finset.card_pair he₁₂]
    · intro a b hab ha hb
      rcases (hmarks a).mp ha with rfl | rfl <;> rcases (hmarks b).mp hb with rfl | rfl
      · exact (hab rfl).elim
      · exact hpass
      · exact (adjacentCheckPasses_comm _ _).mp hpass
      · exact (hab rfl).elim
  · classical
    unfold hamLiteralStep11Accepts
    intro i
    let targetOf : Fin 8 → Sym2 (Fin 8) := fun k ↦
      match k.val with
      | 0 => s(0, 1) | 1 => s(1, 2) | 2 => s(2, 3) | 3 => s(0, 2)
      | 4 => s(4, 5) | 5 => s(5, 6) | 6 => s(6, 7) | _ => s(4, 6)
    have htarget_mem : ∀ k : Fin 8, targetOf k ∈ twoK4BridgeGraph.edgeSet := by
      intro k; fin_cases k <;> decide
    have htarget_stack : ∀ k : Fin 8,
        cheatingTwoK4Deployment.stack ⟨targetOf k, htarget_mem k⟩ = encodeFin 8 (some k) := by
      intro k
      fin_cases k <;> simp [targetOf, cheatingTwoK4Deployment] <;> rfl
    have hstack_only : ∀ (e : twoK4BridgeGraph.edgeSet) (k : Fin 8),
        cheatingTwoK4Deployment.stack e = encodeFin 8 (some k) → e.1 = targetOf k := by
      intro e k he
      have hstep : ∀ {a : Fin 8} {t : Sym2 (Fin 8)},
          e.1 = t → encodeFin 8 (some a) = encodeFin 8 (some k) → t = targetOf a →
          e.1 = targetOf k := by
        intro a t het heq hta
        have hk : a = k := Option.some.inj (encodeFin_injective 8 heq)
        subst hk; exact het.trans hta
      have he' : @Eq (CardStack 8) (fun r ↦ cheatingTwoK4Deployment.stack e r)
          (encodeFin 8 (some k)) := funext fun r ↦ congrFun he r
      by_cases h1 : e.1 = s(0, 1)
      · exact hstep h1 (by simpa [cheatingTwoK4Deployment, h1] using he') rfl
      by_cases h2 : e.1 = s(1, 2)
      · exact hstep h2 (by simpa [cheatingTwoK4Deployment, h1, h2] using he') rfl
      by_cases h3 : e.1 = s(2, 3)
      · exact hstep h3 (by simpa [cheatingTwoK4Deployment, h1, h2, h3] using he') rfl
      by_cases h4 : e.1 = s(3, 0)
      · exact (multiHeartStack48_ne_encodeFin k
          (by simpa [cheatingTwoK4Deployment, h1, h2, h3, h4] using he')).elim
      by_cases h5 : e.1 = s(4, 5)
      · exact hstep h5 (by simpa [cheatingTwoK4Deployment, h1, h2, h3, h4, h5] using he') rfl
      by_cases h6 : e.1 = s(5, 6)
      · exact hstep h6 (by simpa [cheatingTwoK4Deployment, h1, h2, h3, h4, h5, h6] using he') rfl
      by_cases h7 : e.1 = s(6, 7)
      · exact hstep h7
          (by simpa [cheatingTwoK4Deployment, h1, h2, h3, h4, h5, h6, h7] using he') rfl
      by_cases h8 : e.1 = s(7, 4)
      · exact (multiHeartStack48_ne_encodeFin k
          (by simpa [cheatingTwoK4Deployment, h1, h2, h3, h4, h5, h6, h7, h8] using he')).elim
      by_cases h9 : e.1 = s(0, 2)
      · exact hstep h9
          (by simpa [cheatingTwoK4Deployment, h1, h2, h3, h4, h5, h6, h7, h8, h9] using he') rfl
      by_cases h10 : e.1 = s(4, 6)
      · exact hstep h10
          (by simpa [cheatingTwoK4Deployment, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]
            using he') rfl
      · exfalso
        have hsp : (fun _ : Fin 8 ↦ Suit.spade) = encodeFin 8 (some k) := by
          simpa [cheatingTwoK4Deployment, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10] using he'
        have hk := congrFun hsp k
        simp at hk
    have hfilt : (Finset.univ.filter fun e : twoK4BridgeGraph.edgeSet ↦
        cheatingTwoK4Deployment.stack e = encodeFin (Fintype.card (Fin 8)) (some i)) =
        {⟨targetOf i, htarget_mem i⟩} := by
      ext e
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun he ↦ Subtype.ext (hstack_only e i he),
        fun he ↦ by rw [he]; exact htarget_stack i⟩
    rw [hfilt, Finset.card_singleton]
  · intro hacc
    exact twoK4BridgeGraph_not_hamiltonian
      (ham_perfect_soundness twoK4BridgeGraph cheatingTwoK4Deployment hacc)

/-! ### Non-Degenerate Intended-Domain Witness -/

/-- Non-degenerate joint-hypothesis witness for Section 2: on the 6-vertex, 7-edge rectangular
grid `G = pathGraph 2 □ pathGraph 3` (which contains an unused non-cycle edge `{(0, 1), (1, 1)}`),
there exists a Hamiltonian cycle whose honest deployment is accepted by the verifier and has
transcript distribution identically equal to `hamSimulator G`. -/
theorem ham_protocol_nonvacuous
    (G : SimpleGraph (Fin 2 × Fin 3)) [DecidableRel G.Adj]
    (hG : G = SimpleGraph.pathGraph 2 □ SimpleGraph.pathGraph 3)
    (orderV : ∀ v : Fin 2 × Fin 3, Fin (G.degree v) ≃ G.incidenceSet v)
    (orderE : Fin (Fintype.card G.edgeSet) ≃ G.edgeSet) :
    ∃ (v₀ : Fin 2 × Fin 3) (p : G.Walk v₀ v₀) (hp : p.IsHamiltonianCycle),
      Fintype.card (Fin 2 × Fin 3) = 6 ∧
      G.edgeFinset.card = 7 ∧
      hamAccepts G (honestHamDeployment G p hp) ∧
      hamProtocolView G orderV orderE (honestHamDeployment G p hp) = hamSimulator G := by
  have hadj : ∀ (a b : Fin 2 × Fin 3),
      ((a.1.val + 1 = b.1.val ∨ b.1.val + 1 = a.1.val) ∧ a.2 = b.2) ∨
      ((a.2.val + 1 = b.2.val ∨ b.2.val + 1 = a.2.val) ∧ a.1 = b.1) → G.Adj a b := by
    intro a b h
    rw [hG]
    simpa [SimpleGraph.boxProd_adj, SimpleGraph.pathGraph_adj] using h
  let p : G.Walk (0, 0) (0, 0) :=
    Walk.cons (hadj (0, 0) (0, 1) (by decide)) <|
    Walk.cons (hadj (0, 1) (0, 2) (by decide)) <|
    Walk.cons (hadj (0, 2) (1, 2) (by decide)) <|
    Walk.cons (hadj (1, 2) (1, 1) (by decide)) <|
    Walk.cons (hadj (1, 1) (1, 0) (by decide)) <|
    Walk.cons (hadj (1, 0) (0, 0) (by decide)) Walk.nil
  have hp : p.IsHamiltonianCycle := by
    rw [Walk.isHamiltonianCycle_iff_isCycle_and_length_eq]
    refine ⟨?_, by simp [p]⟩
    rw [Walk.isCycle_iff_isPath_tail_and_le_length]
    refine ⟨Walk.IsPath.mk' (by simp [p]), by simp [p]⟩
  have hdeg2 : ∀ i : Fin 2, (SimpleGraph.pathGraph 2).degree i = 1 := by
    intro i
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    fin_cases i
    · dsimp only
      have h : (SimpleGraph.pathGraph 2).neighborFinset ⟨0, by omega⟩ = {⟨1, by omega⟩} := by
        ext x; fin_cases x <;> simp [SimpleGraph.mem_neighborFinset, SimpleGraph.pathGraph_adj]
      rw [h]; rfl
    · dsimp only
      have h : (SimpleGraph.pathGraph 2).neighborFinset ⟨1, by omega⟩ = {⟨0, by omega⟩} := by
        ext x; fin_cases x <;> simp [SimpleGraph.mem_neighborFinset, SimpleGraph.pathGraph_adj]
      rw [h]; rfl
  have hdeg3 : ∀ j : Fin 3, (SimpleGraph.pathGraph 3).degree j = if j = 1 then 2 else 1 := by
    intro j
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    fin_cases j
    · dsimp only
      have h : (SimpleGraph.pathGraph 3).neighborFinset ⟨0, by omega⟩ = {⟨1, by omega⟩} := by
        ext x; fin_cases x <;> simp [SimpleGraph.mem_neighborFinset, SimpleGraph.pathGraph_adj]
      rw [h]; rfl
    · dsimp only
      have h : (SimpleGraph.pathGraph 3).neighborFinset ⟨1, by omega⟩ =
          {⟨0, by omega⟩, ⟨2, by omega⟩} := by
        ext x; fin_cases x <;> simp [SimpleGraph.mem_neighborFinset, SimpleGraph.pathGraph_adj]
      rw [h]; rfl
    · dsimp only
      have h : (SimpleGraph.pathGraph 3).neighborFinset ⟨2, by omega⟩ = {⟨1, by omega⟩} := by
        ext x; fin_cases x <;> simp [SimpleGraph.mem_neighborFinset, SimpleGraph.pathGraph_adj]
      rw [h]; rfl
  have hcardE : G.edgeFinset.card = 7 := by
    have hsum : ∑ v : Fin 2 × Fin 3, G.degree v = 2 * G.edgeFinset.card :=
      SimpleGraph.sum_degrees_eq_twice_card_edges G
    have hdegG : ∀ v : Fin 2 × Fin 3,
        G.degree v =
          (SimpleGraph.pathGraph 2).degree v.1 + (SimpleGraph.pathGraph 3).degree v.2 := by
      intro v
      subst hG
      convert SimpleGraph.degree_boxProd v
    have hsum_val : ∑ v : Fin 2 × Fin 3, G.degree v = 14 := by
      simp_rw [hdegG, hdeg2, hdeg3]
      decide
    omega
  exact ⟨(0, 0), p, hp, by decide, hcardE,
    ham_perfect_completeness G p hp,
    ham_zero_knowledge G orderV orderE p hp⟩

end Papers.arxiv_2202_04113
