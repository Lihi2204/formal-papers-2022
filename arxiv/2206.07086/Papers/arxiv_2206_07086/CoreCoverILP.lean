module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ian Briggs, Pavel Panchekha, "Synthesizing
   Mathematical Identities with E-Graphs", arXiv:2206.07086, https://arxiv.org/abs/2206.07086.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Card
public import Papers.arxiv_2206_07086.Deduplication
public import Papers.arxiv_2206_07086.Defs
import Mathlib.Tactic.Linarith

/-!
# Composition Cover, Age-Variable ILP Minimization, and End-to-End Pipeline Soundness

Formalizes the Phase-2 composition-based core identity minimization and age-variable integer
linear programming (ILP) encoding of Ian Briggs and Pavel Panchekha,
*Synthesizing Mathematical Identities with E-Graphs* (`arXiv:2206.07086`,
`main.tex`, §§4–5):

- **Inductive composition closure and derivation trees (`§4`, `main.tex:632-637`)**:
  `Derivable C S k` and `DerivationTree C S k` formalize finite binary composition derivations
  from a core set `S` under a composition hypergraph `C i j k` (`I_i ∘ I_j = I_k`).
- **Cyclic failure of the naive SAT encoding (`§4`, `main.tex:655-658`)**:
  `naiveSAT_cyclic_counterexample` proves that for any idempotent identity `C k k k`, the
  naive Boolean encoding admits the empty core set `∅` while claiming `k` is covered.
- **Exact soundness, completeness, and optimality of the Age-Variable ILP (`§4`,
  `main.tex:659-692`)**:
  - `ageILP_sound_tree` / `ageILP_sound`: positive age variables `aI k ≥ 1` with
    `aI k = aI i + aI j` eliminate all cyclic derivations and guarantee every covered identity
    has a finite binary derivation tree from the core set with leaf count `aI k`.
  - `ageILP_self_loop_forces_core`: proves the paper's cycle rejection (`main.tex:674-682`).
  - `ageILP_complete`: conversely, every core set `S` admits a positive age assignment
    (minimum derivation leaf count) satisfying the exact age-variable constraints.
  - `isGeneratingCore_iff_ageILP` and `isMinGeneratingCore_iff_optimalAgeILP`: proves that
    minimizing core cardinality over the age-variable ILP is exact for minimum generating
    core sets.
- **Exponential age bound and pure big-M Integer Linear Program (`§4`, `main.tex:683-684`)**:
  proves `minLeaves_le_two_pow` (`≤ 2 ^ Fintype.card α`) via bounded-depth closure
  stabilization and proves exact equivalence `linearILP_iff_isGeneratingCore` with a pure
  linear-inequality integer program.
- **End-to-end synthesis-and-deduplication pipeline soundness (`§1`–`§4`, `main.tex:192-203,
  688-692`)** plus worked ILP examples for `tan(x) - sin(x)`, idempotent cycles, and
  involution-covered trivial identities (`main.tex:668-682, 737-743`).
-/

public section

namespace Papers.arxiv_2206_07086

/-! ### Finite Composition Closure and Derivation Trees (§4) -/

/-- Inductive closure of a core set `S` under a binary composition relation `C`
(`C i j k` means `I_i ∘ I_j = I_k`, `main.tex:632-637`). -/
inductive Derivable {α : Type*} (C : α → α → α → Prop) (S : Set α) : α → Prop
  | core {k : α} : k ∈ S → Derivable C S k
  | comp {i j k : α} : C i j k → Derivable C S i → Derivable C S j → Derivable C S k

/-- Explicit finite binary derivation tree witnessing that identity `k` is generated from
core set `S` via compositions in `C` (`main.tex:659-661`). -/
inductive DerivationTree {α : Type*} (C : α → α → α → Prop) (S : Set α) : α → Type _
  | leaf {k : α} : k ∈ S → DerivationTree C S k
  | node {i j k : α} : C i j k → DerivationTree C S i → DerivationTree C S j →
      DerivationTree C S k

/-- Number of leaves (core-identity uses) in a derivation tree, matching the paper's additive
age recurrence `aI k = 1` for leaves and `aI k = aI i + aI j` for compositions
(`main.tex:664-667`). -/
def DerivationTree.leaves {α : Type*} {C : α → α → α → Prop} {S : Set α} :
    {k : α} → DerivationTree C S k → ℕ
  | _, .leaf _ => 1
  | _, .node _ l r => l.leaves + r.leaves

@[simp]
theorem DerivationTree.leaves_leaf {α : Type*} {C : α → α → α → Prop} {S : Set α}
    {k : α} (hk : k ∈ S) : (DerivationTree.leaf (C := C) hk).leaves = 1 := by
  rw [DerivationTree.leaves]

@[simp]
theorem DerivationTree.leaves_node {α : Type*} {C : α → α → α → Prop} {S : Set α}
    {i j k : α} (hC : C i j k) (l : DerivationTree C S i) (r : DerivationTree C S j) :
    (DerivationTree.node hC l r).leaves = l.leaves + r.leaves := by
  rw [DerivationTree.leaves]

theorem DerivationTree.leaves_pos {α : Type*} {C : α → α → α → Prop} {S : Set α}
    {k : α} (t : DerivationTree C S k) : 1 ≤ t.leaves := by
  induction t with
  | leaf _ => simp
  | node _ _ _ ihl ihr => simp only [leaves_node]; omega

theorem DerivationTree.toDerivable {α : Type*} {C : α → α → α → Prop} {S : Set α}
    {k : α} (t : DerivationTree C S k) : Derivable C S k := by
  induction t with
  | leaf hk => exact .core hk
  | node hC _ _ ihl ihr => exact .comp hC ihl ihr

theorem derivable_iff_nonempty_tree {α : Type*} {C : α → α → α → Prop} {S : Set α} {k : α} :
    Derivable C S k ↔ Nonempty (DerivationTree C S k) := by
  constructor
  · intro h
    induction h with
    | core hk => exact ⟨.leaf hk⟩
    | comp hC _ _ ihl ihr =>
        rcases ihl with ⟨tl⟩
        rcases ihr with ⟨tr⟩
        exact ⟨.node hC tl tr⟩
  · rintro ⟨t⟩
    exact t.toDerivable

theorem not_derivable_empty {α : Type*} (C : α → α → α → Prop) (k : α) :
    ¬ Derivable C ∅ k := by
  intro h
  induction h with
  | core hk => exact hk
  | comp _ _ _ ih _ => exact ih

/-- `IsGeneratingCore C S` asserts that every identity `k : α` is finitely derivable from
the core set `S` via compositions in `C` (`main.tex:636-637`). -/
def IsGeneratingCore {α : Type*} (C : α → α → α → Prop) (S : Set α) : Prop :=
  ∀ k : α, Derivable C S k

theorem isGeneratingCore_iff {α : Type*} (C : α → α → α → Prop) (S : Set α) :
    IsGeneratingCore C S ↔ ∀ k : α, Derivable C S k :=
  Iff.rfl

/-! ### Failure of the Naive SAT Encoding (§4, `main.tex:641-658`) -/

/-- The naive Boolean/SAT encoding of composition cover (`main.tex:641-650`):
`cI k ↔ I k ∨ ∃ i j, C i j k ∧ cI i ∧ cI j`. -/
def NaiveSATValid {α : Type*} (C : α → α → α → Prop) (I cI : α → Prop) : Prop :=
  ∀ k : α, cI k ↔ I k ∨ ∃ i j, C i j k ∧ cI i ∧ cI j

theorem naiveSATValid_iff {α : Type*} (C : α → α → α → Prop) (I cI : α → Prop) :
    NaiveSATValid C I cI ↔ ∀ k : α, cI k ↔ I k ∨ ∃ i j, C i j k ∧ cI i ∧ cI j :=
  Iff.rfl

/-- **Unsoundness of the Naive SAT Encoding on Cycles (`§4`, `main.tex:655-658`)**:
whenever there is an idempotent identity `C k k k` (`I_k ∘ I_k = I_k`), the naive SAT
constraints are satisfied with the *empty* core set `I = fun _ ↦ False` while claiming `k`
(and everything derivable from `{k}`) is covered, even though nothing is finitely derivable
from `∅`. -/
theorem naiveSAT_cyclic_counterexample {α : Type*} {C : α → α → α → Prop} {k : α}
    (hloop : C k k k) :
    NaiveSATValid C (fun _ ↦ False) (Derivable C {k}) ∧
    Derivable C {k} k ∧
    ¬ Derivable C ∅ k := by
  refine ⟨?_, Derivable.core rfl, not_derivable_empty C k⟩
  intro m
  constructor
  · intro hm
    right
    cases hm with
    | core hmk =>
        cases hmk
        exact ⟨k, k, hloop, Derivable.core rfl, Derivable.core rfl⟩
    | comp hC hi hj =>
        exact ⟨_, _, hC, hi, hj⟩
  · rintro (hfalse | ⟨i, j, hC, hi, hj⟩)
    · exact hfalse.elim
    · exact Derivable.comp hC hi hj

/-! ### Exact Soundness, Completeness, and Optimality of the Age-Variable ILP (§4) -/

/-- The paper's age-variable ILP constraints (`§4`, `main.tex:662-687`):
each identity `k` has a positive integer age `aI k ≥ 1`, and
`cI k ↔ (I k ∧ aI k = 1) ∨ ∃ i j, C i j k ∧ cI i ∧ cI j ∧ aI k = aI i + aI j`. -/
def AgeILPValid {α : Type*} (C : α → α → α → Prop) (I cI : α → Prop) (aI : α → ℕ) : Prop :=
  (∀ k : α, 1 ≤ aI k) ∧
  ∀ k : α, cI k ↔
    (I k ∧ aI k = 1) ∨
    ∃ i j, C i j k ∧ cI i ∧ cI j ∧ aI k = aI i + aI j

theorem ageILPValid_iff {α : Type*} (C : α → α → α → Prop) (I cI : α → Prop) (aI : α → ℕ) :
    AgeILPValid C I cI aI ↔
      (∀ k : α, 1 ≤ aI k) ∧
      ∀ k : α, cI k ↔
        (I k ∧ aI k = 1) ∨
        ∃ i j, C i j k ∧ cI i ∧ cI j ∧ aI k = aI i + aI j :=
  Iff.rfl

/-- **Soundness and Exact Provenance of the Age-Variable ILP (`§4`, `main.tex:673-687`)**:
under any valid age-variable assignment, every covered identity `k` has a finite binary
derivation tree from the core set `{m | I m}` whose leaf count equals `aI k`. -/
theorem ageILP_sound_tree {α : Type*} {C : α → α → α → Prop} {I cI : α → Prop} {aI : α → ℕ}
    (hvalid : AgeILPValid C I cI aI) :
    ∀ k : α, cI k → ∃ t : DerivationTree C {m | I m} k, t.leaves = aI k := by
  have haux : ∀ (n : ℕ) (k : α), aI k = n → cI k →
      ∃ t : DerivationTree C {m | I m} k, t.leaves = n := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
        intro k hage hc
        rcases (hvalid.2 k).mp hc with ⟨hIk, h1⟩ | ⟨i, j, hC, hci, hcj, hsum⟩
        · refine ⟨DerivationTree.leaf hIk, ?_⟩
          rw [DerivationTree.leaves_leaf, ← hage, h1]
        · have hi_pos : 1 ≤ aI i := hvalid.1 i
          have hj_pos : 1 ≤ aI j := hvalid.1 j
          have hi_lt : aI i < n := by omega
          have hj_lt : aI j < n := by omega
          rcases ih (aI i) hi_lt i rfl hci with ⟨ti, hti⟩
          rcases ih (aI j) hj_lt j rfl hcj with ⟨tj, htj⟩
          refine ⟨DerivationTree.node hC ti tj, ?_⟩
          rw [DerivationTree.leaves_node, hti, htj, ← hsum, hage]
  intro k hc
  exact haux (aI k) k rfl hc

/-- **Soundness Corollary (`§4`, `main.tex:685-687`)**: every covered identity in a valid
age-variable ILP solution is finitely derivable from the core set `{m | I m}`. -/
theorem ageILP_sound {α : Type*} {C : α → α → α → Prop} {I cI : α → Prop} {aI : α → ℕ}
    (hvalid : AgeILPValid C I cI aI) {k : α} (hc : cI k) :
    Derivable C {m | I m} k := by
  rcases ageILP_sound_tree hvalid k hc with ⟨t, _⟩
  exact t.toDerivable

/-- **Cycle Rejection on Self-Composing Identities (`§4`, `main.tex:674-682`)**:
if every composition producing `k` uses `k` itself on the left or right (in particular, the
idempotent case `I_1 ∘ I_1 = I_1`), then covering `k` under the age-variable ILP forces `I k`
to be in the core set with age `1`. -/
theorem ageILP_self_loop_forces_core {α : Type*} {C : α → α → α → Prop}
    {I cI : α → Prop} {aI : α → ℕ} (hvalid : AgeILPValid C I cI aI) {k : α}
    (hself : ∀ i j, C i j k → i = k ∨ j = k) (hc : cI k) :
    I k ∧ aI k = 1 := by
  rcases (hvalid.2 k).mp hc with hcore | ⟨i, j, hC, _, _, hsum⟩
  · exact hcore
  · have hi := hvalid.1 i
    have hj := hvalid.1 j
    rcases hself i j hC with rfl | rfl <;> omega

/-- Minimum leaf count of a derivation tree of `k` from `S` via `C` (defaulting to `1` when
`k` is not derivable from `S`). -/
noncomputable def minLeaves {α : Type*} (C : α → α → α → Prop) (S : Set α) (k : α) : ℕ := by
  classical
  exact if h : ∃ n : ℕ, ∃ t : DerivationTree C S k, t.leaves = n then Nat.find h else 1

private theorem minLeaves_spec_of_derivable {α : Type*} {C : α → α → α → Prop} {S : Set α}
    {k : α} (hd : Derivable C S k) :
    ∃ t : DerivationTree C S k, t.leaves = minLeaves C S k := by
  classical
  rcases derivable_iff_nonempty_tree.mp hd with ⟨t₀⟩
  have hex : ∃ n : ℕ, ∃ t : DerivationTree C S k, t.leaves = n := ⟨t₀.leaves, t₀, rfl⟩
  simp only [minLeaves, hex, ↓reduceDIte]
  exact Nat.find_spec hex

private theorem minLeaves_le_leaves {α : Type*} {C : α → α → α → Prop} {S : Set α}
    {k : α} (t : DerivationTree C S k) :
    minLeaves C S k ≤ t.leaves := by
  classical
  have hex : ∃ n : ℕ, ∃ t' : DerivationTree C S k, t'.leaves = n := ⟨t.leaves, t, rfl⟩
  simp only [minLeaves, hex, ↓reduceDIte]
  exact Nat.find_min' hex ⟨t, rfl⟩

theorem minLeaves_pos {α : Type*} (C : α → α → α → Prop) (S : Set α) (k : α) :
    1 ≤ minLeaves C S k := by
  classical
  rw [minLeaves]
  split_ifs with h
  · rcases Nat.find_spec h with ⟨t, ht⟩
    rw [← ht]
    exact t.leaves_pos
  · exact le_rfl

/-- **Exact Completeness of the Age-Variable ILP (`§4`, `main.tex:662-692`)**:
for any core set `S`, assigning `aI k := minLeaves C S k` satisfies the exact age-variable
ILP constraints with covered set `cI := Derivable C S`. -/
theorem ageILP_complete {α : Type*} (C : α → α → α → Prop) (S : Set α) :
    AgeILPValid C (fun k ↦ k ∈ S) (Derivable C S) (minLeaves C S) := by
  refine ⟨minLeaves_pos C S, ?_⟩
  intro k
  constructor
  · intro hd
    rcases minLeaves_spec_of_derivable hd with ⟨t, ht⟩
    cases t with
    | leaf hk =>
        left
        refine ⟨hk, ?_⟩
        rw [← ht, DerivationTree.leaves_leaf]
    | @node i j _ hC ti tj =>
        right
        have hdi : Derivable C S i := ti.toDerivable
        have hdj : Derivable C S j := tj.toDerivable
        have hli : minLeaves C S i ≤ ti.leaves := minLeaves_le_leaves ti
        have hlj : minLeaves C S j ≤ tj.leaves := minLeaves_le_leaves tj
        rcases minLeaves_spec_of_derivable hdi with ⟨ti', hti'⟩
        rcases minLeaves_spec_of_derivable hdj with ⟨tj', htj'⟩
        have hcomb : minLeaves C S k ≤ (DerivationTree.node hC ti' tj').leaves :=
          minLeaves_le_leaves (DerivationTree.node hC ti' tj')
        rw [DerivationTree.leaves_node, hti', htj'] at hcomb
        rw [DerivationTree.leaves_node] at ht
        have heq : minLeaves C S k = minLeaves C S i + minLeaves C S j := by omega
        exact ⟨i, j, hC, hdi, hdj, heq⟩
  · rintro (⟨hk, _⟩ | ⟨i, j, hC, hi, hj, _⟩)
    · exact Derivable.core hk
    · exact Derivable.comp hC hi hj

/-- **Exact Full-Cover Equivalence (`§4`, `main.tex:636-692`)**: a core set `S` finitely
generates all identities via `C` if and only if there exists a positive age assignment
satisfying the paper's age-variable ILP constraints with every identity covered (`cI ≡ True`). -/
theorem isGeneratingCore_iff_ageILP {α : Type*} (C : α → α → α → Prop) (S : Set α) :
    IsGeneratingCore C S ↔ ∃ aI : α → ℕ, AgeILPValid C (fun k ↦ k ∈ S) (fun _ ↦ True) aI := by
  constructor
  · intro hgen
    refine ⟨minLeaves C S, ?_⟩
    have hcomp := ageILP_complete C S
    refine ⟨hcomp.1, fun k ↦ ?_⟩
    have heqv : ∀ m, Derivable C S m ↔ True := fun m ↦ iff_true_intro (hgen m)
    simpa only [heqv] using hcomp.2 k
  · rintro ⟨aI, hvalid⟩ k
    exact ageILP_sound hvalid trivial

/-- `IsMinGeneratingCore C S` asserts that `S` is a minimum-cardinality finite core set
generating all identities in `α` via `C`. -/
def IsMinGeneratingCore {α : Type*} (C : α → α → α → Prop) (S : Finset α) : Prop :=
  IsGeneratingCore C (S : Set α) ∧
  ∀ S' : Finset α, IsGeneratingCore C (S' : Set α) → S.card ≤ S'.card

/-- `IsOptimalAgeILPSolution C S aI` asserts that `(S, aI)` solves the full-cover age-variable
ILP and minimizes the number of selected core identities `S.card` (`main.tex:651-652`). -/
def IsOptimalAgeILPSolution {α : Type*} (C : α → α → α → Prop)
    (S : Finset α) (aI : α → ℕ) : Prop :=
  AgeILPValid C (fun k ↦ k ∈ S) (fun _ ↦ True) aI ∧
  ∀ (S' : Finset α) (aI' : α → ℕ),
    AgeILPValid C (fun k ↦ k ∈ S') (fun _ ↦ True) aI' → S.card ≤ S'.card

/-- **Exact Optimality of the Age-Variable ILP (`§4`, `main.tex:651-652, 688-692`)**:
a finite core set `S` is a minimum-cardinality generating core set if and only if it extends
to an optimal solution of the paper's age-variable ILP. -/
theorem isMinGeneratingCore_iff_optimalAgeILP {α : Type*}
    (C : α → α → α → Prop) (S : Finset α) :
    IsMinGeneratingCore C S ↔ ∃ aI : α → ℕ, IsOptimalAgeILPSolution C S aI := by
  constructor
  · rintro ⟨hgen, hmin⟩
    rcases (isGeneratingCore_iff_ageILP C (S : Set α)).mp hgen with ⟨aI, hval⟩
    refine ⟨aI, hval, fun S' aI' hval' ↦ hmin S' ?_⟩
    exact (isGeneratingCore_iff_ageILP C (S' : Set α)).mpr ⟨aI', hval'⟩
  · rintro ⟨aI, hval, hopt⟩
    refine ⟨(isGeneratingCore_iff_ageILP C (S : Set α)).mpr ⟨aI, hval⟩, fun S' hgen' ↦ ?_⟩
    rcases (isGeneratingCore_iff_ageILP C (S' : Set α)).mp hgen' with ⟨aI', hval'⟩
    exact hopt S' aI' hval'

/-- Every finite composition system admits at least one optimal Age-Variable ILP solution
(since `Finset.univ` is always a valid generating core set). -/
theorem exists_optimal_ageILP_solution {α : Type*} [Finite α] (C : α → α → α → Prop) :
    ∃ (S : Finset α) (aI : α → ℕ), IsOptimalAgeILPSolution C S aI := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  have hex : ∃ n : ℕ, ∃ S : Finset α, IsGeneratingCore C (S : Set α) ∧ S.card = n :=
    ⟨(Finset.univ : Finset α).card, Finset.univ, fun k ↦ Derivable.core (Finset.mem_univ k), rfl⟩
  rcases Nat.find_spec hex with ⟨S, hgen, hcard⟩
  have hmin : IsMinGeneratingCore C S := by
    refine ⟨hgen, fun S' hgen' ↦ ?_⟩
    rw [hcard]
    exact Nat.find_min' hex ⟨S', hgen', rfl⟩
  rcases (isMinGeneratingCore_iff_optimalAgeILP C S).mp hmin with ⟨aI, hopt⟩
  exact ⟨S, aI, hopt⟩

/-! ### Bounded-Depth Stabilization and Pure Linearized Big-M ILP (§4, `main.tex:683-684`) -/

/-- Set of identities derivable from `S` via `C` in derivation depth at most `d`. -/
def ReachableIn {α : Type*} (C : α → α → α → Prop) (S : Set α) : ℕ → Set α
  | 0 => S
  | d + 1 => ReachableIn C S d ∪
      {k | ∃ i j, C i j k ∧ i ∈ ReachableIn C S d ∧ j ∈ ReachableIn C S d}

private theorem reachableIn_mono {α : Type*} (C : α → α → α → Prop) (S : Set α) :
    ∀ d : ℕ, ReachableIn C S d ⊆ ReachableIn C S (d + 1) :=
  fun _ _ hx ↦ Or.inl hx

private theorem reachableIn_le_mono {α : Type*} (C : α → α → α → Prop) (S : Set α) :
    ∀ {d₁ d₂ : ℕ}, d₁ ≤ d₂ → ReachableIn C S d₁ ⊆ ReachableIn C S d₂ := by
  intro d₁ d₂ hle
  induction hle with
  | refl => exact Set.Subset.refl _
  | step _ ih => exact ih.trans (reachableIn_mono C S _)

private theorem reachableIn_exists_tree_bound {α : Type*} (C : α → α → α → Prop) (S : Set α) :
    ∀ (d : ℕ) {k : α}, k ∈ ReachableIn C S d →
      ∃ t : DerivationTree C S k, t.leaves ≤ 2 ^ d := by
  intro d
  induction d with
  | zero =>
      intro k hk
      have hkS : k ∈ S := hk
      refine ⟨DerivationTree.leaf hkS, ?_⟩
      rw [DerivationTree.leaves_leaf, pow_zero]
  | succ d ih =>
      intro k hk
      rcases hk with hprev | ⟨i, j, hC, hi, hj⟩
      · rcases ih hprev with ⟨t, ht⟩
        have hpow : 2 ^ d ≤ 2 ^ (d + 1) := Nat.pow_le_pow_right (by norm_num) (Nat.le_succ d)
        exact ⟨t, ht.trans hpow⟩
      · rcases ih hi with ⟨ti, hti⟩
        rcases ih hj with ⟨tj, htj⟩
        refine ⟨DerivationTree.node hC ti tj, ?_⟩
        rw [DerivationTree.leaves_node, pow_succ]
        omega

private theorem derivable_subset_of_fixed {α : Type*} {C : α → α → α → Prop} {S : Set α}
    {d : ℕ} (hfix : ReachableIn C S (d + 1) ⊆ ReachableIn C S d) {k : α}
    (hd : Derivable C S k) : k ∈ ReachableIn C S d := by
  induction hd with
  | core hk => exact reachableIn_le_mono C S (Nat.zero_le d) hk
  | comp hC _ _ ihi ihj => exact hfix (Or.inr ⟨_, _, hC, ihi, ihj⟩)

/-- **Exponential Age Bound on Finite Identity Systems**: on any finite type `α`, every
derivable identity admits a derivation tree with at most `2 ^ Fintype.card α` leaves, so
`minLeaves C S k ≤ 2 ^ Fintype.card α`. -/
theorem minLeaves_le_two_pow {α : Type*} [Fintype α] (C : α → α → α → Prop) (S : Set α)
    {k : α} (hd : Derivable C S k) :
    minLeaves C S k ≤ 2 ^ Fintype.card α := by
  classical
  have hstabilizes : ∃ d ≤ Fintype.card α, ReachableIn C S (d + 1) ⊆ ReachableIn C S d := by
    by_contra hno
    push Not at hno
    have hcard : ∀ d ≤ Fintype.card α + 1,
        d ≤ (Finset.univ.filter (fun x ↦ x ∈ ReachableIn C S d)).card := by
      intro d hdle
      induction d with
      | zero => exact Nat.zero_le _
      | succ d ih =>
          have hlt : d ≤ Fintype.card α := by omega
          have hih := ih (by omega)
          have hnot_sub : ¬ (ReachableIn C S (d + 1) ⊆ ReachableIn C S d) := hno d hlt
          rw [Set.not_subset] at hnot_sub
          rcases hnot_sub with ⟨x, hx_succ, hx_not⟩
          have hss : Finset.univ.filter (fun y ↦ y ∈ ReachableIn C S d) ⊂
              Finset.univ.filter (fun y ↦ y ∈ ReachableIn C S (d + 1)) := by
            rw [Finset.ssubset_iff_of_subset]
            · exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx_succ⟩,
                fun hmem ↦ hx_not (Finset.mem_filter.mp hmem).2⟩
            · intro y hy
              exact Finset.mem_filter.mpr
                ⟨Finset.mem_univ y, reachableIn_mono C S d (Finset.mem_filter.mp hy).2⟩
          have hstrict := Finset.card_lt_card hss
          omega
    have hcontra := hcard (Fintype.card α + 1) le_rfl
    have hle_univ : (Finset.univ.filter (fun x ↦ x ∈ ReachableIn C S (Fintype.card α + 1))).card ≤
        Fintype.card α := Finset.card_filter_le _ _
    omega
  rcases hstabilizes with ⟨d, hdle, hfix⟩
  have hk_reach : k ∈ ReachableIn C S d := derivable_subset_of_fixed hfix hd
  rcases reachableIn_exists_tree_bound C S d hk_reach with ⟨t, ht⟩
  have hpow : 2 ^ d ≤ 2 ^ Fintype.card α := Nat.pow_le_pow_right (by norm_num) hdle
  exact (minLeaves_le_leaves t).trans (ht.trans hpow)

/-- Pure linear-inequality Integer Linear Program encoding of full-cover core minimization
with big-`M` linearization (`§4`, `main.tex:683-684`):
- `I : α → ℤ` is binary (`0` or `1`, indicating core membership),
- `z : α × α × α → ℤ` is binary (`0` or `1`, selecting a witnessing composition edge),
- `a : α → ℤ` is an integer age in `[1, M]`,
- Every identity `k` is covered either as a core (`I k = 1`) or by one composition
  (`∑ z = 1`), with big-`M` linear inequalities enforcing `I k = 1 → a k = 1` and
  `z (i, j, k) = 1 → a k = a i + a j`. -/
def LinearILPFeasible {α : Type*} [DecidableEq α]
    (C : Finset (α × α × α)) (M : ℤ)
    (I : α → ℤ) (z : α × α × α → ℤ) (a : α → ℤ) : Prop :=
  (∀ k : α, I k = 0 ∨ I k = 1) ∧
  (∀ e : α × α × α, z e = 0 ∨ z e = 1) ∧
  (∀ k : α, 1 ≤ a k ∧ a k ≤ M) ∧
  (∀ k : α, I k + ∑ e ∈ C.filter (fun e ↦ e.2.2 = k), z e = 1) ∧
  (∀ k : α, a k - 1 ≤ M * (1 - I k)) ∧
  (∀ e ∈ C,
    -(2 * M) * (1 - z e) ≤ a e.2.2 - a e.1 - a e.2.1 ∧
    a e.2.2 - a e.1 - a e.2.1 ≤ M * (1 - z e))

/-- **Exact Equivalence with Pure Linear Integer Programming (`§4`, `main.tex:683-684`)**:
for any finite set of composition triples `C` and big-`M` bound `M ≥ 2 ^ Fintype.card α`,
a core set `S : Finset α` generates all identities in `α` if and only if its `{0, 1}`
indicator vector extends to a feasible solution of `LinearILPFeasible`. -/
theorem linearILP_iff_isGeneratingCore {α : Type*} [Fintype α] [DecidableEq α]
    (C : Finset (α × α × α)) {M : ℤ} (hM : ((2 ^ Fintype.card α : ℕ) : ℤ) ≤ M) (S : Finset α) :
    IsGeneratingCore (fun i j k ↦ (i, j, k) ∈ C) (S : Set α) ↔
    ∃ (z : α × α × α → ℤ) (a : α → ℤ),
      LinearILPFeasible C M (fun k ↦ if k ∈ S then 1 else 0) z a := by
  let Crel : α → α → α → Prop := fun i j k ↦ (i, j, k) ∈ C
  constructor
  · intro hgen
    classical
    let a : α → ℤ := fun k ↦ (minLeaves Crel (S : Set α) k : ℤ)
    have hcomp := ageILP_complete Crel (S : Set α)
    have ha_bounds : ∀ k : α, 1 ≤ a k ∧ a k ≤ M := by
      intro k
      have hpos : 1 ≤ minLeaves Crel (S : Set α) k := minLeaves_pos Crel (S : Set α) k
      have hle : minLeaves Crel (S : Set α) k ≤ 2 ^ Fintype.card α :=
        minLeaves_le_two_pow Crel (S : Set α) (hgen k)
      exact ⟨Nat.one_le_cast.mpr hpos, le_trans (Nat.cast_le.mpr hle) hM⟩
    have hwit : ∀ k : α, k ∉ S →
        ∃ e ∈ C.filter (fun e ↦ e.2.2 = k), a k = a e.1 + a e.2.1 := by
      intro k hkS
      rcases (hcomp.2 k).mp (hgen k) with ⟨hmem, _⟩ | ⟨i, j, hC, _, _, hsum⟩
      · exact (hkS hmem).elim
      · refine ⟨(i, j, k), Finset.mem_filter.mpr ⟨hC, rfl⟩, ?_⟩
        simp only [a]
        exact_mod_cast hsum
    let z : α × α × α → ℤ := fun e ↦
      if hk : e.2.2 ∉ S then
        if e = (hwit e.2.2 hk).choose then 1 else 0
      else 0
    refine ⟨z, a, ?_, ?_, ha_bounds, ?_, ?_, ?_⟩
    · intro k; dsimp only; split_ifs <;> simp
    · intro e; simp only [z]; split_ifs <;> simp
    · intro k
      by_cases hk : k ∈ S
      · have hzero : ∀ e ∈ C.filter (fun e ↦ e.2.2 = k), z e = 0 := by
          intro e he
          have hek : e.2.2 = k := (Finset.mem_filter.mp he).2
          simp only [z, hek, hk, not_true_eq_false, ↓reduceDIte]
        rw [Finset.sum_eq_zero hzero]
        simp [hk]
      · set e₀ := (hwit k hk).choose
        have he₀_mem : e₀ ∈ C.filter (fun e ↦ e.2.2 = k) := (hwit k hk).choose_spec.1
        have hsum : ∑ e ∈ C.filter (fun e ↦ e.2.2 = k), z e = 1 := by
          rw [Finset.sum_eq_single e₀]
          · have he₀k : e₀.2.2 = k := (Finset.mem_filter.mp he₀_mem).2
            simp only [z, he₀k, hk, not_false_eq_true, ↓reduceDIte, e₀, ↓reduceIte]
          · intro e he hne
            have hek : e.2.2 = k := (Finset.mem_filter.mp he).2
            simp only [z, hek, hk, not_false_eq_true, ↓reduceDIte]
            split_ifs with hEq
            · exact (hne hEq).elim
            · rfl
          · intro hnot; exact (hnot he₀_mem).elim
        simp only [hk, ↓reduceIte, zero_add, hsum]
    · intro k
      by_cases hk : k ∈ S
      · have h1 : minLeaves Crel (S : Set α) k = 1 := by
          have hle := minLeaves_le_leaves (DerivationTree.leaf (C := Crel) hk)
          have hge := minLeaves_pos Crel (S : Set α) k
          rw [DerivationTree.leaves_leaf] at hle
          omega
        simp only [hk, ↓reduceIte, sub_self, mul_zero, a, h1, Nat.cast_one, le_refl]
      · simp only [hk, ↓reduceIte, sub_zero, mul_one]
        linarith [(ha_bounds k).2]
    · intro e heC
      by_cases hz : z e = 1
      · simp only [hz, sub_self, mul_zero]
        have hnotS : e.2.2 ∉ S := by
          by_contra hmem
          simp only [z, hmem, not_true_eq_false, ↓reduceDIte] at hz
          omega
        have heEq : e = (hwit e.2.2 hnotS).choose := by
          simp only [z, hnotS, not_false_eq_true, ↓reduceDIte] at hz
          split_ifs at hz with hEq
          · exact hEq
          · omega
        have hesum : a e.2.2 = a e.1 + a e.2.1 := by
          have hspec := (hwit e.2.2 hnotS).choose_spec.2
          rw [← heEq] at hspec
          exact hspec
        constructor <;> linarith
      · have hz0 : z e = 0 := by
          have hbin : z e = 0 ∨ z e = 1 := by simp only [z]; split_ifs <;> simp
          rcases hbin with h0 | h1
          · exact h0
          · exact (hz h1).elim
        simp only [hz0, sub_zero, mul_one]
        have hb1 := ha_bounds e.1
        have hb2 := ha_bounds e.2.1
        have hb3 := ha_bounds e.2.2
        constructor <;> linarith
  · rintro ⟨z, a, _, hzBin, haBnd, hcov, hcoreAge, hcompAge⟩
    have hageValid : AgeILPValid Crel (fun k ↦ k ∈ S) (fun _ ↦ True) (fun k ↦ (a k).toNat) := by
      refine ⟨fun k ↦ ?_, fun k ↦ ?_⟩
      · have h1 : (1 : ℤ) ≤ a k := (haBnd k).1
        dsimp only
        omega
      · constructor
        · intro _
          by_cases hk : k ∈ S
          · left
            have hle := hcoreAge k
            simp only [hk, ↓reduceIte, sub_self, mul_zero] at hle
            have h1 := (haBnd k).1
            have ha1 : a k = 1 := by linarith
            exact ⟨hk, by dsimp only; omega⟩
          · right
            have hsum1 : ∑ e ∈ C.filter (fun e ↦ e.2.2 = k), z e = 1 := by
              have hc := hcov k
              simp only [hk, ↓reduceIte, zero_add] at hc
              exact hc
            have hex : ∃ e ∈ C.filter (fun e ↦ e.2.2 = k), z e = 1 := by
              by_contra hnone
              push Not at hnone
              have hzero : ∀ e ∈ C.filter (fun e ↦ e.2.2 = k), z e = 0 := by
                intro e he
                rcases hzBin e with h0 | h1
                · exact h0
                · exact (hnone e he h1).elim
              rw [Finset.sum_eq_zero hzero] at hsum1
              omega
            rcases hex with ⟨⟨i, j, k'⟩, he_mem, hze⟩
            rcases Finset.mem_filter.mp he_mem with ⟨heC, hk'⟩
            dsimp only at hk'
            subst k'
            have hlin := hcompAge (i, j, k) heC
            rw [hze] at hlin
            have hsum_int : a k = a i + a j := by linarith
            have hi1 := (haBnd i).1
            have hj1 := (haBnd j).1
            have hk1 := (haBnd k).1
            exact ⟨i, j, heC, trivial, trivial, by dsimp only; omega⟩
        · intro _; trivial
    exact (isGeneratingCore_iff_ageILP Crel (S : Set α)).mpr ⟨fun k ↦ (a k).toNat, hageValid⟩

/-! ### End-to-End Pipeline Soundness (§1–§4) and Concrete ILP Examples (§4–§5) -/

/-- **End-to-End Two-Phase Synthesis & Deduplication Soundness (`§1`–`§4`,
`main.tex:192-203, 688-692`)**:
suppose `cands : α → Expr` are deduplicated candidate identities, `C` records composition
equalities verified in the abstract-`thefunc` composition e-graph
(`C i j k → UniversallyEquiv ((cands i).composeThefunc (cands j)) (cands k)`), and
`(S, aI)` is any feasible full-cover solution to `AgeILPValid`. Then:
1. Every candidate identity `k` is finitely derivable from the core set `S`.
2. Any function `g : ℝ → Option ℝ` that satisfies every core identity in `S` everywhere
   automatically satisfies every discovered candidate identity `cands k` at every point in the
   domain of `g`. -/
theorem pipeline_core_generates_all_identities {α : Type*}
    (cands : α → Expr) (C : α → α → α → Prop)
    (hC_sound : ∀ i j k, C i j k →
      UniversallyEquiv ((cands i).composeThefunc (cands j)) (cands k))
    (S : Set α) (aI : α → ℕ)
    (hilp : AgeILPValid C (fun k ↦ k ∈ S) (fun _ ↦ True) aI) :
    IsGeneratingCore C S ∧
    ∀ (g : ℝ → Option ℝ),
      (∀ s ∈ S, ∀ y : ℝ, (cands s).evalPartial g y = g y) →
      ∀ (k : α) (x v : ℝ), g x = some v → (cands k).evalPartial g x = some v := by
  have hgen : IsGeneratingCore C S :=
    (isGeneratingCore_iff_ageILP C S).mpr ⟨aI, hilp⟩
  refine ⟨hgen, fun g hcore k ↦ ?_⟩
  have hind : ∀ m : α, Derivable C S m →
      ∀ x v : ℝ, g x = some v → (cands m).evalPartial g x = some v := by
    intro m hm
    induction hm with
    | core hs =>
        intro x v hgx
        rw [hcore _ hs x, hgx]
    | @comp i j m hC _ _ ihi ihj =>
        intro x v hgx
        have hcomp_eq : ((cands i).composeThefunc (cands j)).evalPartial g x =
            (cands m).evalPartial g x :=
          (universallyEquiv_iff _ _).mp (hC_sound i j m hC) g x
        have hstep : ∀ e₁ : Expr, ∀ w : ℝ, e₁.evalPartial g x = some w →
            (∀ y u, g y = some u → (cands j).evalPartial g y = some u) →
            (e₁.composeThefunc (cands j)).evalPartial g x = some w := by
          intro e₁
          induction e₁ with
          | const r => intro w hw _; simpa only [Expr.composeThefunc_const] using hw
          | var => intro w hw _; simpa only [Expr.composeThefunc_var] using hw
          | thefunc arg iharg =>
              intro w hw hsat₂
              simp only [Expr.evalPartial_thefunc, Option.bind_eq_some_iff] at hw
              rcases hw with ⟨u, harg, hgu⟩
              have harg' := iharg u harg hsat₂
              rw [Expr.composeThefunc_thefunc, Expr.evalPartial_substVar harg', hsat₂ u w hgu]
          | unary op arg iharg =>
              intro w hw hsat₂
              simp only [Expr.evalPartial_unary, Option.bind_eq_some_iff] at hw
              rcases hw with ⟨u, harg, hop⟩
              rw [Expr.composeThefunc_unary, Expr.evalPartial_unary, iharg u harg hsat₂,
                Option.bind_some, hop]
          | binary op l r ihl ihr =>
              intro w hw hsat₂
              simp only [Expr.evalPartial_binary, Option.bind_eq_some_iff] at hw
              rcases hw with ⟨a, hl, b, hr, hop⟩
              rw [Expr.composeThefunc_binary, Expr.evalPartial_binary, ihl a hl hsat₂,
                Option.bind_some, ihr b hr hsat₂, Option.bind_some, hop]
        rw [← hcomp_eq]
        exact hstep _ v (ihi x v hgx) ihj
  exact hind k (hgen k)

/-- Worked ILP Example 1 (`§4`, `main.tex:668-672`, `tan(x) - sin(x)`): with two identities
`0 = [f(x) = f(x + 2π)]` and `1 = [f(x) = f(x + 4π)]` and composition `0 ∘ 0 = 1`, the core
set `{0}` with ages `aI(0) = 1, aI(1) = 2` is an optimal Age-Variable ILP solution of
cardinality `1`. -/
theorem tanSubSin_ilp_example :
    let C : Fin 2 → Fin 2 → Fin 2 → Prop := fun i j k ↦ i = 0 ∧ j = 0 ∧ k = 1
    let aI : Fin 2 → ℕ := fun k ↦ if k = 0 then 1 else 2
    IsOptimalAgeILPSolution C {0} aI := by
  intro C aI
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro k; fin_cases k <;> simp [aI]
  · intro k
    fin_cases k
    · constructor
      · intro _; left; simp [aI]
      · intro _; trivial
    · constructor
      · intro _; right; exact ⟨0, 0, ⟨rfl, rfl, rfl⟩, trivial, trivial, by simp [aI]⟩
      · intro _; trivial
  · intro S' aI' hval'
    have h0 : 0 ∈ S' := by
      rcases (hval'.2 0).mp trivial with ⟨hmem, _⟩ | ⟨i, j, hC, _, _, _⟩
      · exact hmem
      · exact absurd hC.2.2 (by decide)
    have hpos : 0 < S'.card := Finset.card_pos.mpr ⟨0, h0⟩
    simp only [Finset.card_singleton]
    omega

/-- Worked ILP Example 2 (`§4`, `main.tex:655-658, 674-682`, idempotent cycle `I₁ ∘ I₁ = I₁`):
on a single idempotent identity `0 : Fin 1`, the naive SAT encoding admits the empty core
set `∅`, whereas the Age-Variable ILP rejects `∅` and uniquely selects `{0}` with age `1`. -/
theorem idempotent_ilp_example :
    let C : Fin 1 → Fin 1 → Fin 1 → Prop := fun _ _ _ ↦ True
    NaiveSATValid C (fun _ ↦ False) (fun _ ↦ True) ∧
    (¬ ∃ aI : Fin 1 → ℕ, AgeILPValid C (fun _ ↦ False) (fun _ ↦ True) aI) ∧
    IsOptimalAgeILPSolution C {0} (fun _ ↦ 1) := by
  intro C
  refine ⟨?_, ?_, ?_⟩
  · intro k
    constructor
    · intro _; right; exact ⟨0, 0, trivial, trivial, trivial⟩
    · intro _; trivial
  · rintro ⟨aI, hval⟩
    have h0 := ageILP_self_loop_forces_core hval
      (k := (0 : Fin 1)) (fun i _ _ ↦ Or.inl (Fin.eq_zero i)) trivial
    exact h0.1
  · refine ⟨⟨fun _ ↦ le_rfl, fun k ↦ ?_⟩, fun S' aI' hval' ↦ ?_⟩
    · fin_cases k
      exact ⟨fun _ ↦ Or.inl ⟨by simp, rfl⟩, fun _ ↦ trivial⟩
    · have h0 := ageILP_self_loop_forces_core hval'
        (k := (0 : Fin 1)) (fun i _ _ ↦ Or.inl (Fin.eq_zero i)) trivial
      have hpos : 0 < S'.card := Finset.card_pos.mpr ⟨0, h0.1⟩
      simp only [Finset.card_singleton]
      omega

/-- Worked ILP Example 3 (`§5`, `main.tex:737-743`, involution covering the trivial identity):
with `0 = [f(x) = -f(-x)]` and `1 = [f(x) = f(x)]` and composition `0 ∘ 0 = 1`, the minimal
core set `{0}` omits the trivial identity `1` with ages `aI(0) = 1, aI(1) = 2`. -/
theorem involution_omits_trivial_ilp_example :
    let C : Fin 2 → Fin 2 → Fin 2 → Prop := fun i j k ↦ i = 0 ∧ j = 0 ∧ k = 1
    let aI : Fin 2 → ℕ := fun k ↦ if k = 0 then 1 else 2
    IsOptimalAgeILPSolution C {0} aI ∧ (1 : Fin 2) ∉ ({0} : Finset (Fin 2)) :=
  ⟨tanSubSin_ilp_example, by decide⟩

/-- Concrete joint-hypothesis non-vacuity witness for `pipeline_core_generates_all_identities`
and `linearILP_iff_isGeneratingCore` (`§4`, `main.tex:607-692`): on the 2-identity candidate
family `cands = [thefunc(x + 2π), thefunc(x + 4π)]` with composition `0 ∘ 0 = 1`, core set
`S = {0}`, and big-`M` bound `M = 4`, both `AgeILPValid` and `LinearILPFeasible` hold
unconditionally, and any function satisfying `cands 0` (witnessed by `Real.sin`) automatically
satisfies `cands 1` at every real input. -/
theorem pipeline_and_linearILP_nonvacuity :
    let cands : Fin 2 → Expr := fun k ↦ if k = 0 then exprShiftTwoPi else exprShiftFourPi
    let Cfin : Finset (Fin 2 × Fin 2 × Fin 2) := {(0, 0, 1)}
    let C : Fin 2 → Fin 2 → Fin 2 → Prop := fun i j k ↦ (i, j, k) ∈ Cfin
    let Sfin : Finset (Fin 2) := {0}
    IsGeneratingCore C (Sfin : Set (Fin 2)) ∧
    (∃ (z : Fin 2 × Fin 2 × Fin 2 → ℤ) (a : Fin 2 → ℤ),
      LinearILPFeasible Cfin 4 (fun k ↦ if k ∈ Sfin then 1 else 0) z a) ∧
    ∀ x : ℝ, (cands 1).evalPartial (fun y ↦ some (Real.sin y)) x = some (Real.sin x) := by
  intro cands Cfin C Sfin
  have hC_iff : ∀ i j k : Fin 2, C i j k ↔ i = 0 ∧ j = 0 ∧ k = 1 := by
    intro i j k
    simp [C, Cfin]
  have hC_sound : ∀ i j k, C i j k →
      UniversallyEquiv ((cands i).composeThefunc (cands j)) (cands k) := by
    intro i j k hC
    rcases (hC_iff i j k).mp hC with ⟨rfl, rfl, rfl⟩
    simpa [cands] using shiftTwoPi_compose_and_separate.2
  have hilp : AgeILPValid C (fun k ↦ k ∈ (Sfin : Set (Fin 2))) (fun _ ↦ True)
      (fun k ↦ if k = 0 then 1 else 2) := by
    refine ⟨tanSubSin_ilp_example.1.1, fun k ↦ ?_⟩
    constructor
    · intro hk
      rcases (tanSubSin_ilp_example.1.2 k).mp hk with h1 | ⟨i, j, hC, hi, hj, ha⟩
      · exact Or.inl h1
      · exact Or.inr ⟨i, j, (hC_iff i j k).mpr hC, hi, hj, ha⟩
    · intro _; trivial
  have hpipe := pipeline_core_generates_all_identities cands C hC_sound (Sfin : Set (Fin 2))
    (fun k ↦ if k = 0 then 1 else 2) hilp
  have hM : ((2 ^ Fintype.card (Fin 2) : ℕ) : ℤ) ≤ 4 := by decide
  have hlin : ∃ (z : Fin 2 × Fin 2 × Fin 2 → ℤ) (a : Fin 2 → ℤ),
      LinearILPFeasible Cfin 4 (fun k ↦ if k ∈ Sfin then 1 else 0) z a :=
    (linearILP_iff_isGeneratingCore Cfin hM Sfin).mp hpipe.1
  refine ⟨hpipe.1, hlin, fun x ↦ hpipe.2 (fun y ↦ some (Real.sin y)) ?_ 1 x (Real.sin x) rfl⟩
  intro s hs y
  have hs0 : s = 0 := by simpa [Sfin] using hs
  subst hs0
  simp only [cands, ↓reduceIte, evalPartial_exprShiftTwoPi, Real.sin_add_two_pi]

end Papers.arxiv_2206_07086
