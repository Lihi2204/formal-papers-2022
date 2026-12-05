module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christof Löding, Max Philip Stachon, "On
   Minimization and Learning of Deterministic $ω$-Automata in the Presence of Don't Care Words",
   arXiv:2211.08787, https://arxiv.org/abs/2211.08787, DOI: https://doi.org/10.46298/fi.10322.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Bits
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Option
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import Papers.arxiv_2211_08787.Congruence
public import Papers.arxiv_2211_08787.Defs
public import Papers.arxiv_2211_08787.Encodings
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import Mathlib.Data.Finset.Max

/-!
# Consistency Characterization and Subset-Parity-Oracle Algorithm

Formalizes Lemma `lem:consistent-parity` (`main.tex:296-302`) and Theorem
`thm:subset-priority-oracle` (`main.tex:309-311`, Bohn & Löding 2021 Theorem 4) of Löding &
Stachon (`arXiv:2211.08787`), proved unconditionally under standard Lean axioms.

Also provides the exact two-step Subset-Parity-Oracle characterizations for Büchi (`U₀(U₁(Q')) = ∅`)
and co-Büchi (`U₁(U₀(Q')) = ∅`) acceptance conditions used in Theorem `thm:decide-IRCD`.

## Main definitions

* `reqAccepting`, `reqRejecting`: the families $(\mathcal{F}_0', \mathcal{F}_1')$ induced by a DPA
  $\mathcal{A}$, don't-care DPA $\mathcal{D}$, and homomorphism $h : \mathcal{T} \to \mathcal{T}'$.
* `IsConsistentParity`: consistency of a priority function $c'$ with
  $(\mathcal{F}_0', \mathcal{F}_1')$.
* `subsetUnion`, `IsSubsetParityOracle`: the Subset-Parity-Oracle $U_t(P')$.
* `oracleChain`: alternating oracle-refinement chain $P_0 \supseteq P_1 \supseteq \cdots$.
* `solveParityList`: executable polynomial-time algorithm computing an optimal consistent priority
  assignment on `{0, ..., n - 1}` from a Subset-Parity-Oracle.

## Main results

* `dEquiv_iff_isConsistentParity` (`lem:consistent-parity`):
  $L(\mathcal{T}', c') \equiv_D L(\mathcal{T}, c)$ iff $c'$ is consistent with
  $(\mathcal{F}_0', \mathcal{F}_1')$.
* `exists_consistent_parity_iff_chain_empty`, `oracleChain_construct_optimal`: exact semantic
  correctness and priority-count optimality of the alternating chain construction.
* `exists_consistent_buchi_iff`, `exists_consistent_coBuchi_iff`: exact Büchi and co-Büchi
  criteria via $U_0(U_1(Q')) = \emptyset$ and $U_1(U_0(Q')) = \emptyset$.
* `solveParityList_spec` & `computableInPolyTime_solveParityList` (`thm:subset-priority-oracle`):
  given any polynomial-time Subset-Parity-Oracle, `solveParityList` runs in polynomial time and
  computes an optimal consistent parity condition iff one exists.
-/

public section

namespace Papers.arxiv_2211_08787

open Cslib Cslib.Automata Cslib.Automata.ωAcceptor Set Turing.MultiTapeTM

universe u v w

/-! ### Lemma `lem:consistent-parity`: Consistency with $(\mathcal{F}_0', \mathcal{F}_1')$ -/

section ConsistentParity

variable {Q : Type u} {Q_D : Type v} {Q' : Type w} {Alph : Type*}

/-- The family $\mathcal{F}_0'$ of subsets of `Q'` that must be accepting (`main.tex:291`). -/
def reqAccepting (A : DPA Q Alph) (D : DPA Q_D Alph) {T' : DA Q' Alph} (h : DAHom A.toDA T') :
    Set (Set Q') :=
  { R' | ∃ α : ωSequence Alph, α ∈ language A ∧ α ∉ language D ∧ h '' (A.run α).infOcc = R' }

/-- The family $\mathcal{F}_1'$ of subsets of `Q'` that must be rejecting (`main.tex:292`). -/
def reqRejecting (A : DPA Q Alph) (D : DPA Q_D Alph) {T' : DA Q' Alph} (h : DAHom A.toDA T') :
    Set (Set Q') :=
  { R' | ∃ α : ωSequence Alph, α ∉ language A ∧ α ∉ language D ∧ h '' (A.run α).infOcc = R' }

/-- Membership characterization for `reqAccepting`. -/
theorem mem_reqAccepting_iff {A : DPA Q Alph} {D : DPA Q_D Alph} {T' : DA Q' Alph}
    {h : DAHom A.toDA T'} {R' : Set Q'} :
    R' ∈ reqAccepting A D h ↔
      ∃ α : ωSequence Alph, α ∈ language A ∧ α ∉ language D ∧ h '' (A.run α).infOcc = R' :=
  Iff.rfl

/-- Membership characterization for `reqRejecting`. -/
theorem mem_reqRejecting_iff {A : DPA Q Alph} {D : DPA Q_D Alph} {T' : DA Q' Alph}
    {h : DAHom A.toDA T'} {R' : Set Q'} :
    R' ∈ reqRejecting A D h ↔
      ∃ α : ωSequence Alph, α ∉ language A ∧ α ∉ language D ∧ h '' (A.run α).infOcc = R' :=
  Iff.rfl

/-- Every set in `reqAccepting` is nonempty when `Q` is finite. -/
theorem reqAccepting_nonempty [Finite Q] {A : DPA Q Alph} {D : DPA Q_D Alph} {T' : DA Q' Alph}
    {h : DAHom A.toDA T'} {R' : Set Q'} (hR : R' ∈ reqAccepting A D h) :
    R'.Nonempty := by
  obtain ⟨α, -, -, rfl⟩ := mem_reqAccepting_iff.1 hR
  exact (infOcc_nonempty_of_finite (A.run α)).image h

/-- Every set in `reqRejecting` is nonempty when `Q` is finite. -/
theorem reqRejecting_nonempty [Finite Q] {A : DPA Q Alph} {D : DPA Q_D Alph} {T' : DA Q' Alph}
    {h : DAHom A.toDA T'} {R' : Set Q'} (hR : R' ∈ reqRejecting A D h) :
    R'.Nonempty := by
  obtain ⟨α, -, -, rfl⟩ := mem_reqRejecting_iff.1 hR
  exact (infOcc_nonempty_of_finite (A.run α)).image h

/-- Consistency of a priority function `c' : Q' → ℕ` with `(F₀, F₁)` (`main.tex:295`):
$\max(c'(R'))$ is even for all $R' \in \mathcal{F}_0'$ and odd for all $R' \in \mathcal{F}_1'$. -/
def IsConsistentParity (F₀ F₁ : Set (Set Q')) (c' : Q' → ℕ) : Prop :=
  (∀ R' ∈ F₀, ∃ m : ℕ, Even m ∧ (∃ q ∈ R', c' q = m) ∧ (∀ q ∈ R', c' q ≤ m)) ∧
  (∀ R' ∈ F₁, ∃ m : ℕ, Odd m ∧ (∃ q ∈ R', c' q = m) ∧ (∀ q ∈ R', c' q ≤ m))

/-- Characterization of `IsConsistentParity`. -/
theorem isConsistentParity_iff {F₀ F₁ : Set (Set Q')} {c' : Q' → ℕ} :
    IsConsistentParity F₀ F₁ c' ↔
      (∀ R' ∈ F₀, ∃ m : ℕ, Even m ∧ (∃ q ∈ R', c' q = m) ∧ (∀ q ∈ R', c' q ≤ m)) ∧
      (∀ R' ∈ F₁, ∃ m : ℕ, Odd m ∧ (∃ q ∈ R', c' q = m) ∧ (∀ q ∈ R', c' q ≤ m)) :=
  Iff.rfl

/-- **Lemma `lem:consistent-parity` (`main.tex:296-302`)**: With `A = (T, c)`, `D`, and
homomorphism `h : T → T'`, $L(\mathcal{T}', c') \equiv_D L(\mathcal{T}, c)$ iff `c'` is consistent
with $(\mathcal{F}_0', \mathcal{F}_1')$. -/
theorem dEquiv_iff_isConsistentParity [Finite Q] [Finite Q']
    (A : DPA Q Alph) (D : DPA Q_D Alph) (T' : DA Q' Alph) (h : DAHom A.toDA T') (c' : Q' → ℕ) :
    DEquiv (language D) (language (DPA.mk T' c')) (language A) ↔
      IsConsistentParity (reqAccepting A D h) (reqRejecting A D h) c' := by
  rw [dEquiv_iff, isConsistentParity_iff]
  constructor
  · intro hdeq
    constructor
    · intro R' hR
      obtain ⟨α, hαA, hαD, rfl⟩ := mem_reqAccepting_iff.1 hR
      have hα' : α ∈ language (DPA.mk T' c') := (hdeq α hαD).2 hαA
      rw [DPA.mem_language_iff] at hα'
      simpa only [← h.infOcc_run_eq α] using hα'
    · intro R' hR
      obtain ⟨α, hαA, hαD, rfl⟩ := mem_reqRejecting_iff.1 hR
      have hα' : α ∉ language (DPA.mk T' c') := fun hmem => hαA ((hdeq α hαD).1 hmem)
      rw [DPA.notMem_language_iff] at hα'
      simpa only [← h.infOcc_run_eq α] using hα'
  · rintro ⟨h0, h1⟩ α hαD
    constructor
    · intro hα'
      by_contra hαA
      have hR : h '' (A.run α).infOcc ∈ reqRejecting A D h :=
        mem_reqRejecting_iff.2 ⟨α, hαA, hαD, rfl⟩
      have hodd := h1 _ hR
      rw [← h.infOcc_run_eq α] at hodd
      have hnot : α ∉ language (DPA.mk T' c') := (DPA.notMem_language_iff (DPA.mk T' c') α).2 hodd
      exact hnot hα'
    · intro hαA
      have hR : h '' (A.run α).infOcc ∈ reqAccepting A D h :=
        mem_reqAccepting_iff.2 ⟨α, hαA, hαD, rfl⟩
      have heven := h0 _ hR
      rw [← h.infOcc_run_eq α] at heven
      exact (DPA.mem_language_iff (DPA.mk T' c') α).2 heven

end ConsistentParity

/-! ### Abstract Subset-Parity-Oracle Algorithm (Theorem `thm:subset-priority-oracle`) -/

section AbstractOracle

variable {Q' : Type w}

/-- The Subset-Parity-Oracle union operator
$U_t(P') = \bigcup \{ R' \subseteq P' \mid R' \in \mathcal{F}_t' \}$ (`main.tex:305`). -/
def subsetUnion (F : Set (Set Q')) (P' : Set Q') : Set Q' :=
  ⋃₀ { R' | R' ⊆ P' ∧ R' ∈ F }

/-- Membership characterization for `subsetUnion`. -/
theorem mem_subsetUnion_iff {F : Set (Set Q')} {P' : Set Q'} {q : Q'} :
    q ∈ subsetUnion F P' ↔ ∃ R' ∈ F, R' ⊆ P' ∧ q ∈ R' := by
  simp only [subsetUnion, Set.mem_sUnion, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨R', ⟨hsub, hR⟩, hq⟩; exact ⟨R', hR, hsub, hq⟩
  · rintro ⟨R', hR, hsub, hq⟩; exact ⟨R', ⟨hsub, hR⟩, hq⟩

/-- `subsetUnion F P'` is always a subset of `P'`. -/
theorem subsetUnion_subset (F : Set (Set Q')) (P' : Set Q') :
    subsetUnion F P' ⊆ P' := by
  intro q hq
  obtain ⟨R', -, hsub, hqR⟩ := mem_subsetUnion_iff.1 hq
  exact hsub hqR

/-- Every `R' ∈ F` with `R' ⊆ P'` is contained in `subsetUnion F P'`. -/
theorem subset_subsetUnion {F : Set (Set Q')} {P' R' : Set Q'}
    (hR : R' ∈ F) (hsub : R' ⊆ P') : R' ⊆ subsetUnion F P' :=
  fun _ hq => mem_subsetUnion_iff.2 ⟨R', hR, hsub, hq⟩

/-- `subsetUnion` is idempotent: `U(U(P')) = U(P')`. -/
theorem subsetUnion_idem (F : Set (Set Q')) (P' : Set Q') :
    subsetUnion F (subsetUnion F P') = subsetUnion F P' := by
  apply Set.Subset.antisymm (subsetUnion_subset F _)
  intro q hq
  obtain ⟨R', hR, hsub, hqR⟩ := mem_subsetUnion_iff.1 hq
  exact mem_subsetUnion_iff.2 ⟨R', hR, subset_subsetUnion hR hsub, hqR⟩

/-- A pair of functions `(U₀, U₁)` is a Subset-Parity-Oracle for `(F₀, F₁)`. -/
def IsSubsetParityOracle (F₀ F₁ : Set (Set Q')) (U₀ U₁ : Set Q' → Set Q') : Prop :=
  (∀ P', U₀ P' = subsetUnion F₀ P') ∧ (∀ P', U₁ P' = subsetUnion F₁ P')

/-- Characterization of `IsSubsetParityOracle`. -/
theorem isSubsetParityOracle_iff {F₀ F₁ : Set (Set Q')} {U₀ U₁ : Set Q' → Set Q'} :
    IsSubsetParityOracle F₀ F₁ U₀ U₁ ↔
      (∀ P', U₀ P' = subsetUnion F₀ P') ∧ (∀ P', U₁ P' = subsetUnion F₁ P') :=
  Iff.rfl

/-- Alternating oracle chain starting from `Set.univ` with top parity `startOdd` (`false` = even,
`true` = odd):
- `startOdd = false`: `P₀ = univ, P₁ = U₁(P₀), P₂ = U₀(P₁), P₃ = U₁(P₂), ...`
- `startOdd = true`:  `P₀ = univ, P₁ = U₀(P₀), P₂ = U₁(P₁), P₃ = U₀(P₂), ...` -/
@[expose]
def oracleChain (U₀ U₁ : Set Q' → Set Q') (startOdd : Bool) : ℕ → Set Q'
  | 0 => Set.univ
  | k + 1 =>
    let prev := oracleChain U₀ U₁ startOdd k
    if (startOdd.toNat + k) % 2 = 0 then U₁ prev else U₀ prev

/-- The chain is antitone: `P_{k+1} ⊆ P_k`. -/
theorem oracleChain_succ_subset {F₀ F₁ : Set (Set Q')} {U₀ U₁ : Set Q' → Set Q'}
    (hO : IsSubsetParityOracle F₀ F₁ U₀ U₁) (startOdd : Bool) (k : ℕ) :
    oracleChain U₀ U₁ startOdd (k + 1) ⊆ oracleChain U₀ U₁ startOdd k := by
  rw [isSubsetParityOracle_iff] at hO
  dsimp only [oracleChain]
  split_ifs
  · rw [hO.2]; exact subsetUnion_subset F₁ _
  · rw [hO.1]; exact subsetUnion_subset F₀ _

/-- Monotonicity of `oracleChain` for `i ≤ j`. -/
theorem oracleChain_anti {F₀ F₁ : Set (Set Q')} {U₀ U₁ : Set Q' → Set Q'}
    (hO : IsSubsetParityOracle F₀ F₁ U₀ U₁) (startOdd : Bool) {i j : ℕ} (hij : i ≤ j) :
    oracleChain U₀ U₁ startOdd j ⊆ oracleChain U₀ U₁ startOdd i := by
  induction j with
  | zero =>
    have hi : i = 0 := by omega
    subst hi; exact Subset.rfl
  | succ j ih =>
    rcases Nat.eq_or_lt_of_le hij with rfl | hlt
    · exact Subset.rfl
    · exact (oracleChain_succ_subset hO startOdd j).trans (ih (by omega))

/-- Key lower bound: if `c'` is consistent with `(F₀, F₁)` and `startOdd` matches the parity of
`max_{q ∈ Q'} c'(q)`, then each nonempty step of `oracleChain` strictly drops the number of
distinct priorities of `c'` remaining on `P_k`. -/
theorem oracleChain_card_priorities_bound [Fintype Q'] [Nonempty Q']
    {F₀ F₁ : Set (Set Q')} {U₀ U₁ : Set Q' → Set Q'}
    (hO : IsSubsetParityOracle F₀ F₁ U₀ U₁)
    {c' : Q' → ℕ} (hc : IsConsistentParity F₀ F₁ c') :
    let M := (Finset.univ.image c').max' (Finset.univ_nonempty.image c')
    let startOdd : Bool := decide (M % 2 = 1)
    ∀ k : ℕ,
      (oracleChain U₀ U₁ startOdd k = ∅) ∨
        (∃ m : ℕ, ∃ S : Finset Q',
          m % 2 = (startOdd.toNat + k) % 2 ∧
          (∀ q, q ∈ S ↔ q ∈ oracleChain U₀ U₁ startOdd k) ∧
          (∃ q ∈ oracleChain U₀ U₁ startOdd k, c' q = m) ∧
          (∀ q ∈ oracleChain U₀ U₁ startOdd k, c' q ≤ m) ∧
          (S.image c').card + k ≤ (Finset.univ.image c').card) := by
  classical
  rw [isSubsetParityOracle_iff] at hO
  rw [isConsistentParity_iff] at hc
  intro M startOdd k
  induction k with
  | zero =>
    right
    have hM_mem := Finset.mem_image.1 (Finset.max'_mem _ (Finset.univ_nonempty.image c'))
    obtain ⟨q₀, -, hq₀⟩ := hM_mem
    refine ⟨M, Finset.univ, ?_, fun q => by simp [oracleChain],
      ⟨q₀, Set.mem_univ _, hq₀⟩, fun q _ =>
        Finset.le_max' _ _ (Finset.mem_image.2 ⟨q, Finset.mem_univ q, rfl⟩), by simp⟩
    simp only [startOdd, Nat.add_zero]
    by_cases hodd : M % 2 = 1
    · simp [hodd]
    · simp [hodd]; omega
  | succ k ih =>
    rcases ih with hempty | ⟨m, S_prev, hmpar, hS_prev, ⟨q_m, hqm_mem, hqm_eq⟩, hle_m, hcard_k⟩
    · left
      have hsub := oracleChain_succ_subset hO startOdd k
      rw [hempty, Set.subset_empty_iff] at hsub
      exact hsub
    · -- Every state in `P_{k+1}` must have priority strictly less than `m`.
      have hlt_m : ∀ q ∈ oracleChain U₀ U₁ startOdd (k + 1), c' q < m := by
        intro q hq
        have hq_prev : q ∈ oracleChain U₀ U₁ startOdd k :=
          oracleChain_succ_subset hO startOdd k hq
        have hq_le : c' q ≤ m := hle_m q hq_prev
        by_contra hnot
        have hq_eq : c' q = m := by omega
        dsimp only [oracleChain] at hq
        split_ifs at hq with hpar
        · rw [hO.2] at hq
          obtain ⟨R', hR', hsubR, hqR⟩ := mem_subsetUnion_iff.1 hq
          obtain ⟨m', hm'odd, ⟨r, hrR, hrm'⟩, hRle⟩ := hc.2 R' hR'
          have h1 : m ≤ m' := hq_eq ▸ hRle q hqR
          have h2 : m' ≤ m := hrm' ▸ hle_m r (hsubR hrR)
          have heq : m' = m := le_antisymm h2 h1
          have hmod : m' % 2 = 1 := Nat.odd_iff.1 hm'odd
          omega
        · rw [hO.1] at hq
          obtain ⟨R', hR', hsubR, hqR⟩ := mem_subsetUnion_iff.1 hq
          obtain ⟨m', hm'even, ⟨r, hrR, hrm'⟩, hRle⟩ := hc.1 R' hR'
          have h1 : m ≤ m' := hq_eq ▸ hRle q hqR
          have h2 : m' ≤ m := hrm' ▸ hle_m r (hsubR hrR)
          have heq : m' = m := le_antisymm h2 h1
          have hmod : m' % 2 = 0 := Nat.even_iff.1 hm'even
          omega
      by_cases hne : (oracleChain U₀ U₁ startOdd (k + 1)).Nonempty
      · right
        let S_next := Finset.univ.filter fun q => q ∈ oracleChain U₀ U₁ startOdd (k + 1)
        have hS_next : ∀ q, q ∈ S_next ↔ q ∈ oracleChain U₀ U₁ startOdd (k + 1) := fun q => by
          simp [S_next]
        have hS_next_ne : (S_next.image c').Nonempty := by
          obtain ⟨q, hq⟩ := hne
          exact ⟨c' q, Finset.mem_image.2 ⟨q, (hS_next q).2 hq, rfl⟩⟩
        let m_next := (S_next.image c').max' hS_next_ne
        obtain ⟨q_n, hqnF, hqn_eq⟩ := Finset.mem_image.1 (Finset.max'_mem _ hS_next_ne)
        have hqn_mem : q_n ∈ oracleChain U₀ U₁ startOdd (k + 1) := (hS_next q_n).1 hqnF
        have hle_next : ∀ q ∈ oracleChain U₀ U₁ startOdd (k + 1), c' q ≤ m_next := fun q hq =>
          Finset.le_max' _ _ (Finset.mem_image.2 ⟨q, (hS_next q).2 hq, rfl⟩)
        -- `m_next` must have parity `(startOdd.toNat + (k + 1)) % 2` by idempotence of `U_t`.
        have hm_next_par : m_next % 2 = (startOdd.toNat + (k + 1)) % 2 := by
          by_contra hbad
          have hnext_eq : oracleChain U₀ U₁ startOdd (k + 1) =
              if (startOdd.toNat + k) % 2 = 0 then U₁ (oracleChain U₀ U₁ startOdd k)
              else U₀ (oracleChain U₀ U₁ startOdd k) := rfl
          split_ifs at hnext_eq with hpar
          · have hqn' : q_n ∈ subsetUnion F₁ (oracleChain U₀ U₁ startOdd (k + 1)) := by
              rw [hnext_eq, hO.2, subsetUnion_idem]
              rwa [← hO.2, ← hnext_eq]
            obtain ⟨R', hR', hsubR, hqnR⟩ := mem_subsetUnion_iff.1 hqn'
            obtain ⟨m', hm'odd, ⟨r, hrR, hrm'⟩, hRle⟩ := hc.2 R' hR'
            have h1 : m_next ≤ m' := calc
              m_next = c' q_n := hqn_eq.symm
              _ ≤ m' := hRle q_n hqnR
            have h2 : m' ≤ m_next := calc
              m' = c' r := hrm'.symm
              _ ≤ m_next := hle_next r (hsubR hrR)
            have heq : m' = m_next := le_antisymm h2 h1
            have hmod : m' % 2 = 1 := Nat.odd_iff.1 hm'odd
            omega
          · have hqn' : q_n ∈ subsetUnion F₀ (oracleChain U₀ U₁ startOdd (k + 1)) := by
              rw [hnext_eq, hO.1, subsetUnion_idem]
              rwa [← hO.1, ← hnext_eq]
            obtain ⟨R', hR', hsubR, hqnR⟩ := mem_subsetUnion_iff.1 hqn'
            obtain ⟨m', hm'even, ⟨r, hrR, hrm'⟩, hRle⟩ := hc.1 R' hR'
            have h1 : m_next ≤ m' := calc
              m_next = c' q_n := hqn_eq.symm
              _ ≤ m' := hRle q_n hqnR
            have h2 : m' ≤ m_next := calc
              m' = c' r := hrm'.symm
              _ ≤ m_next := hle_next r (hsubR hrR)
            have heq : m' = m_next := le_antisymm h2 h1
            have hmod : m' % 2 = 0 := Nat.even_iff.1 hm'even
            omega
        have hssub : S_next.image c' ⊂ S_prev.image c' := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨Finset.image_subset_image fun q hq => ?_, ?_⟩
          · exact (hS_prev q).2 (oracleChain_succ_subset hO startOdd k ((hS_next q).1 hq))
          · intro heq
            have hm_in : m ∈ S_next.image c' := by
              rw [heq]
              exact Finset.mem_image.2 ⟨q_m, (hS_prev q_m).2 hqm_mem, hqm_eq⟩
            obtain ⟨q', hq'F, hq'm⟩ := Finset.mem_image.1 hm_in
            have := hlt_m q' ((hS_next q').1 hq'F)
            omega
        have hcard_lt : (S_next.image c').card < (S_prev.image c').card :=
          Finset.card_lt_card hssub
        exact ⟨m_next, S_next, hm_next_par, hS_next, ⟨q_n, hqn_mem, hqn_eq⟩, hle_next, by omega⟩
      · left
        exact Set.not_nonempty_iff_eq_empty.1 hne

/-- If `c'` is consistent with `(F₀, F₁)` on nonempty finite `Q'`, then one of the two chains
reaches `∅` within `(Finset.univ.image c').card` steps. -/
theorem oracleChain_empty_of_consistent [Fintype Q'] [Nonempty Q']
    {F₀ F₁ : Set (Set Q')} {U₀ U₁ : Set Q' → Set Q'}
    (hO : IsSubsetParityOracle F₀ F₁ U₀ U₁)
    {c' : Q' → ℕ} (hc : IsConsistentParity F₀ F₁ c') :
    ∃ startOdd : Bool, oracleChain U₀ U₁ startOdd (Finset.univ.image c').card = ∅ := by
  classical
  have hbound := oracleChain_card_priorities_bound hO hc ((Finset.univ.image c').card)
  let M := (Finset.univ.image c').max' (Finset.univ_nonempty.image c')
  refine ⟨decide (M % 2 = 1), ?_⟩
  rcases hbound with hempty | ⟨_, S, _, hS, ⟨q, hq, _⟩, _, hcard⟩
  · exact hempty
  · have hpos : 0 < (S.image c').card :=
      Finset.card_pos.2 ⟨c' q, Finset.mem_image.2 ⟨q, (hS q).2 hq, rfl⟩⟩
    omega

/-- Given `K` such that `oracleChain U₀ U₁ startOdd K = ∅`, assign each state `q` to the layer
corresponding to the largest `k < K` with `q ∈ P_k`, yielding a consistent priority function
using at most `K` priorities. -/
theorem oracleChain_construct_consistent [Fintype Q']
    {F₀ F₁ : Set (Set Q')} {U₀ U₁ : Set Q' → Set Q'}
    (hO : IsSubsetParityOracle F₀ F₁ U₀ U₁)
    (hF₀ne : ∀ R' ∈ F₀, R'.Nonempty) (hF₁ne : ∀ R' ∈ F₁, R'.Nonempty)
    {startOdd : Bool} {K : ℕ} (hK : oracleChain U₀ U₁ startOdd K = ∅)
    (c' : Q' → ℕ)
    (hc'_spec : ∀ q : Q', ∃ k < K,
      q ∈ oracleChain U₀ U₁ startOdd k ∧
      q ∉ oracleChain U₀ U₁ startOdd (k + 1) ∧
      c' q = if (K - 1) % 2 = startOdd.toNat then (K - 1 - k) else (K - k)) :
    IsConsistentParity F₀ F₁ c' ∧ (Finset.univ.image c').card ≤ K := by
  classical
  rw [isSubsetParityOracle_iff] at hO
  have hlayer : ∀ q : Q', ∃! k : ℕ, k < K ∧
      q ∈ oracleChain U₀ U₁ startOdd k ∧ q ∉ oracleChain U₀ U₁ startOdd (k + 1) := by
    intro q
    obtain ⟨k, hk, hqin, hqout, _⟩ := hc'_spec q
    refine ⟨k, ⟨hk, hqin, hqout⟩, fun k' ⟨_, hq'in, hq'out⟩ => ?_⟩
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hq'out (oracleChain_anti (isSubsetParityOracle_iff.2 hO) startOdd
        (Nat.succ_le_of_lt hlt) hqin)
    · exact hqout (oracleChain_anti (isSubsetParityOracle_iff.2 hO) startOdd
        (Nat.succ_le_of_lt hgt) hq'in)
  -- Helper: compute the priority assigned to layer `k < K`.
  let prioOfLayer : ℕ → ℕ := fun k =>
    if (K - 1) % 2 = startOdd.toNat then (K - 1 - k) else (K - k)
  have hprio_anti : ∀ {k₁ k₂ : ℕ}, k₁ < K → k₂ < K → k₁ ≤ k₂ →
      prioOfLayer k₂ ≤ prioOfLayer k₁ := by
    intro k₁ k₂ hk₁ hk₂ hle
    dsimp only [prioOfLayer]
    split_ifs <;> omega
  have hprio_par : ∀ {k : ℕ}, k < K → prioOfLayer k % 2 = (startOdd.toNat + k) % 2 := by
    intro k hk
    dsimp only [prioOfLayer]
    split_ifs with hcond
    · cases startOdd <;> simp only [Bool.toNat_false, Bool.toNat_true] at hcond ⊢ <;> omega
    · cases startOdd <;> simp only [Bool.toNat_false, Bool.toNat_true] at hcond ⊢ <;> omega
  have hq_val : ∀ q k, k < K → q ∈ oracleChain U₀ U₁ startOdd k →
      q ∉ oracleChain U₀ U₁ startOdd (k + 1) → c' q = prioOfLayer k := by
    intro q k hk hqin hqout
    obtain ⟨k₀, hk₀, hq₀in, hq₀out, hq₀val⟩ := hc'_spec q
    have heq : k = k₀ := (hlayer q).unique ⟨hk, hqin, hqout⟩ ⟨hk₀, hq₀in, hq₀out⟩
    simpa only [heq] using hq₀val
  have hmax_on : ∀ (R' : Set Q'), R'.Nonempty →
      ∃ k < K, R' ⊆ oracleChain U₀ U₁ startOdd k ∧
        ¬ (R' ⊆ oracleChain U₀ U₁ startOdd (k + 1)) ∧
        (∃ q ∈ R', c' q = prioOfLayer k) ∧ (∀ q ∈ R', c' q ≤ prioOfLayer k) := by
    intro R' hRne
    have hS_ne : ((Finset.range K).filter fun k => R' ⊆ oracleChain U₀ U₁ startOdd k).Nonempty := by
      have hKpos : 0 < K := by
        cases K with
        | zero =>
          obtain ⟨q, _⟩ := hRne
          have : q ∈ (∅ : Set Q') := hK ▸ Set.mem_univ q
          exact this.elim
        | succ _ => exact Nat.succ_pos _
      exact ⟨0, Finset.mem_filter.2 ⟨Finset.mem_range.2 hKpos, fun _ _ => Set.mem_univ _⟩⟩
    let k := ((Finset.range K).filter fun j => R' ⊆ oracleChain U₀ U₁ startOdd j).max' hS_ne
    have hk_mem := Finset.mem_filter.1 (Finset.max'_mem _ hS_ne)
    have hk_lt : k < K := Finset.mem_range.1 hk_mem.1
    have hk_sub : R' ⊆ oracleChain U₀ U₁ startOdd k := hk_mem.2
    have hk_not_sub : ¬ (R' ⊆ oracleChain U₀ U₁ startOdd (k + 1)) := by
      intro hsub1
      by_cases hlt1 : k + 1 < K
      · have hmem1 : k + 1 ∈ (Finset.range K).filter fun j => R' ⊆ oracleChain U₀ U₁ startOdd j :=
          Finset.mem_filter.2 ⟨Finset.mem_range.2 hlt1, hsub1⟩
        have hle := Finset.le_max' _ (k + 1) hmem1
        omega
      · have heqK : k + 1 = K := by omega
        rw [heqK, hK] at hsub1
        obtain ⟨q, hqR⟩ := hRne
        exact hsub1 hqR
    obtain ⟨q₀, hq₀R, hq₀not⟩ := Set.not_subset.1 hk_not_sub
    refine ⟨k, hk_lt, hk_sub, hk_not_sub,
      ⟨q₀, hq₀R, hq_val q₀ k hk_lt (hk_sub hq₀R) hq₀not⟩, ?_⟩
    intro q hqR
    obtain ⟨kq, hkq_lt, hkq_in, hkq_out, hkq_val⟩ := hc'_spec q
    have hkle : k ≤ kq := by
      by_contra hlt
      push Not at hlt
      exact hkq_out (oracleChain_anti (isSubsetParityOracle_iff.2 hO) startOdd
        (Nat.succ_le_of_lt hlt) (hk_sub hqR))
    rw [hq_val q kq hkq_lt hkq_in hkq_out]
    exact hprio_anti hk_lt hkq_lt hkle
  constructor
  · rw [isConsistentParity_iff]
    constructor
    · intro R' hR'
      obtain ⟨k, hk, hsub, hnsub, hex, hle⟩ := hmax_on R' (hF₀ne R' hR')
      refine ⟨prioOfLayer k, ?_, hex, hle⟩
      rw [Nat.even_iff, hprio_par hk]
      by_contra hne0
      have hpar1 : (startOdd.toNat + k) % 2 ≠ 0 := hne0
      apply hnsub
      have hstep : oracleChain U₀ U₁ startOdd (k + 1) =
          subsetUnion F₀ (oracleChain U₀ U₁ startOdd k) := by
        simp [oracleChain, hpar1, hO.1]
      rw [hstep]
      exact subset_subsetUnion hR' hsub
    · intro R' hR'
      obtain ⟨k, hk, hsub, hnsub, hex, hle⟩ := hmax_on R' (hF₁ne R' hR')
      refine ⟨prioOfLayer k, ?_, hex, hle⟩
      rw [Nat.odd_iff, hprio_par hk]
      by_contra hne1
      have hpar0 : (startOdd.toNat + k) % 2 = 0 := by omega
      apply hnsub
      have hstep : oracleChain U₀ U₁ startOdd (k + 1) =
          subsetUnion F₁ (oracleChain U₀ U₁ startOdd k) := by
        simp [oracleChain, hpar0, hO.2]
      rw [hstep]
      exact subset_subsetUnion hR' hsub
  · have himg : Finset.univ.image c' ⊆ (Finset.range K).image prioOfLayer := by
      intro m hm
      obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 hm
      obtain ⟨k, hk, _, _, hval⟩ := hc'_spec q
      exact Finset.mem_image.2 ⟨k, Finset.mem_range.2 hk, hval.symm⟩
    calc (Finset.univ.image c').card
        ≤ ((Finset.range K).image prioOfLayer).card := Finset.card_le_card himg
      _ ≤ (Finset.range K).card := Finset.card_image_le
      _ = K := Finset.card_range K

/-- Exact Subset-Parity-Oracle criterion for existence of a consistent **Büchi** acceptance
condition (`prio q = if q ∈ F then 2 else 1`): exists iff `U₀ (U₁ univ) = ∅`. -/
theorem exists_consistent_buchi_iff
    {F₀ F₁ : Set (Set Q')} {U₀ U₁ : Set Q' → Set Q'}
    (hO : IsSubsetParityOracle F₀ F₁ U₀ U₁)
    (hF₀ne : ∀ R' ∈ F₀, R'.Nonempty) (hF₁ne : ∀ R' ∈ F₁, R'.Nonempty) :
    (∃ F : Set Q', IsConsistentParity F₀ F₁
      (fun q => by classical exact if q ∈ F then 2 else 1)) ↔
      U₀ (U₁ Set.univ) = ∅ := by
  classical
  rw [isSubsetParityOracle_iff] at hO
  constructor
  · rintro ⟨F, hcon⟩
    rw [isConsistentParity_iff] at hcon
    have hU1_sub : U₁ Set.univ ⊆ Fᶜ := by
      intro q hq
      rw [hO.2] at hq
      obtain ⟨R', hR', -, hqR⟩ := mem_subsetUnion_iff.1 hq
      obtain ⟨m, hmodd, ⟨r, hrR, hrm⟩, hRle⟩ := hcon.2 R' hR'
      intro hqF
      have h2le : 2 ≤ m := by simpa [hqF] using hRle q hqR
      have hmle : m ≤ 2 := by rw [← hrm]; split_ifs <;> omega
      have hm2 : m = 2 := by omega
      subst hm2
      exact (Nat.not_even_iff_odd.2 hmodd) even_two
    rw [Set.eq_empty_iff_forall_notMem]
    intro q hq
    rw [hO.1] at hq
    obtain ⟨R', hR', hsubR, -⟩ := mem_subsetUnion_iff.1 hq
    obtain ⟨m, hmeven, ⟨r, hrR, hrm⟩, -⟩ := hcon.1 R' hR'
    have hrnotF : r ∉ F := hU1_sub (hsubR hrR)
    simp only [hrnotF, ↓reduceIte] at hrm
    subst hrm
    exact Nat.not_even_one hmeven
  · intro hempty
    refine ⟨(U₁ Set.univ)ᶜ, isConsistentParity_iff.2 ⟨?_, ?_⟩⟩
    · intro R' hR'
      have hnsub : ¬ (R' ⊆ U₁ Set.univ) := by
        intro hsub
        obtain ⟨q, hqR⟩ := hF₀ne R' hR'
        have hq : q ∈ U₀ (U₁ Set.univ) := by
          rw [hO.1]; exact mem_subsetUnion_iff.2 ⟨R', hR', hsub, hqR⟩
        rw [hempty] at hq
        exact hq
      obtain ⟨q₀, hq₀R, hq₀not⟩ := Set.not_subset.1 hnsub
      refine ⟨2, even_two, ⟨q₀, hq₀R, by simp [hq₀not]⟩, fun q _ => ?_⟩
      split_ifs <;> omega
    · intro R' hR'
      obtain ⟨q₀, hq₀R⟩ := hF₁ne R' hR'
      have hsub : R' ⊆ U₁ Set.univ := by
        rw [hO.2]; exact subset_subsetUnion hR' (Set.subset_univ _)
      refine ⟨1, odd_one, ⟨q₀, hq₀R, by simp [hsub hq₀R]⟩, fun q hq => ?_⟩
      simp [hsub hq]

/-- Exact Subset-Parity-Oracle criterion for existence of a consistent **co-Büchi** acceptance
condition (`prio q = if q ∈ F then 0 else 1`): exists iff `U₁ (U₀ univ) = ∅`. -/
theorem exists_consistent_coBuchi_iff
    {F₀ F₁ : Set (Set Q')} {U₀ U₁ : Set Q' → Set Q'}
    (hO : IsSubsetParityOracle F₀ F₁ U₀ U₁)
    (hF₀ne : ∀ R' ∈ F₀, R'.Nonempty) (hF₁ne : ∀ R' ∈ F₁, R'.Nonempty) :
    (∃ F : Set Q', IsConsistentParity F₀ F₁
      (fun q => by classical exact if q ∈ F then 0 else 1)) ↔
      U₁ (U₀ Set.univ) = ∅ := by
  classical
  rw [isSubsetParityOracle_iff] at hO
  constructor
  · rintro ⟨F, hcon⟩
    rw [isConsistentParity_iff] at hcon
    have hU0_sub : U₀ Set.univ ⊆ F := by
      intro q hq
      rw [hO.1] at hq
      obtain ⟨R', hR', -, hqR⟩ := mem_subsetUnion_iff.1 hq
      obtain ⟨m, hmeven, ⟨r, hrR, hrm⟩, hRle⟩ := hcon.1 R' hR'
      by_contra hqnotF
      have h1le : 1 ≤ m := by simpa [hqnotF] using hRle q hqR
      have hmle : m ≤ 1 := by rw [← hrm]; split_ifs <;> omega
      have hm1 : m = 1 := by omega
      subst hm1
      exact Nat.not_even_one hmeven
    rw [Set.eq_empty_iff_forall_notMem]
    intro q hq
    rw [hO.2] at hq
    obtain ⟨R', hR', hsubR, -⟩ := mem_subsetUnion_iff.1 hq
    obtain ⟨m, hmodd, ⟨r, hrR, hrm⟩, -⟩ := hcon.2 R' hR'
    have hrF : r ∈ F := hU0_sub (hsubR hrR)
    simp only [hrF, ↓reduceIte] at hrm
    subst hrm
    exact (Nat.not_even_iff_odd.2 hmodd) Even.zero
  · intro hempty
    refine ⟨U₀ Set.univ, isConsistentParity_iff.2 ⟨?_, ?_⟩⟩
    · intro R' hR'
      obtain ⟨q₀, hq₀R⟩ := hF₀ne R' hR'
      have hsub : R' ⊆ U₀ Set.univ := by
        rw [hO.1]; exact subset_subsetUnion hR' (Set.subset_univ _)
      refine ⟨0, Even.zero, ⟨q₀, hq₀R, by simp [hsub hq₀R]⟩, fun q hq => ?_⟩
      simp [hsub hq]
    · intro R' hR'
      have hnsub : ¬ (R' ⊆ U₀ Set.univ) := by
        intro hsub
        obtain ⟨q, hqR⟩ := hF₁ne R' hR'
        have hq : q ∈ U₁ (U₀ Set.univ) := by
          rw [hO.2]; exact mem_subsetUnion_iff.2 ⟨R', hR', hsub, hqR⟩
        rw [hempty] at hq
        exact hq
      obtain ⟨q₀, hq₀R, hq₀not⟩ := Set.not_subset.1 hnsub
      refine ⟨1, odd_one, ⟨q₀, hq₀R, by simp [hq₀not]⟩, fun q _ => ?_⟩
      split_ifs <;> omega

end AbstractOracle

/-! ### Executable Polynomial-Time Subset-Parity-Oracle Algorithm -/

section ConcreteOracleAlgo

/-- Single step of the executable alternating oracle chain on `{0, ..., n - 1}`, carrying the
current parity flag `oddTurn` together with the current subset list `P'`. -/
@[expose]
def oracleStepList (n : ℕ) (oracle : Bool → List ℕ → List ℕ)
    (st : Bool × List ℕ) : Bool × List ℕ :=
  let next := (List.range n).filter fun q => (oracle (!st.1) st.2).contains q
  (!st.1, next)

/-- The `k`-th subset `P_k` of the executable alternating oracle chain starting from
`List.range n` with initial top-parity flag `startOdd`. -/
@[expose]
def oracleChainList (n : ℕ) (oracle : Bool → List ℕ → List ℕ)
    (startOdd : Bool) (k : ℕ) : List ℕ :=
  ((oracleStepList n oracle)^[k] (startOdd, List.range n)).2

/-- Number of nonempty levels `K ≤ n` in the alternating chain starting at `startOdd`. -/
@[expose]
def oracleChainHeight (n : ℕ) (oracle : Bool → List ℕ → List ℕ) (startOdd : Bool) : ℕ :=
  ((List.range n).filter fun k => !(oracleChainList n oracle startOdd k).isEmpty).length

/-- Priority list constructed from a terminating chain `(startOdd, K)` of length `K`. -/
@[expose]
def buildPrioritiesFromChain (n : ℕ) (oracle : Bool → List ℕ → List ℕ)
    (startOdd : Bool) (K : ℕ) : List ℕ :=
  (List.range n).map fun q =>
    let layer := ((List.range K).filter fun k =>
      (oracleChainList n oracle startOdd k).contains q).length - 1
    if decide ((K - 1) % 2 = startOdd.toNat) then K - 1 - layer else K - layer

/-- **Executable Bohn–Löding Subset-Parity-Oracle algorithm (`thm:subset-priority-oracle`)**:
runs both alternating chains (`startOdd = false` and `startOdd = true`) on `{0, ..., n - 1}`,
returns `none` if neither empties by step `n`, and otherwise returns the priority list from the
shorter terminating chain. -/
@[expose]
def solveParityList (n : ℕ) (oracle : Bool → List ℕ → List ℕ) : Option (List ℕ) :=
  let ok0 := (oracleChainList n oracle false n).isEmpty
  let ok1 := (oracleChainList n oracle true n).isEmpty
  let k0 := oracleChainHeight n oracle false
  let k1 := oracleChainHeight n oracle true
  if ok0 && ok1 then
    if decide (k0 ≤ k1) then
      some (buildPrioritiesFromChain n oracle false k0)
    else
      some (buildPrioritiesFromChain n oracle true k1)
  else if ok0 then
    some (buildPrioritiesFromChain n oracle false k0)
  else if ok1 then
    some (buildPrioritiesFromChain n oracle true k1)
  else
    none

private theorem oracleStepList_fst (n : ℕ) (oracle : Bool → List ℕ → List ℕ)
    (startOdd : Bool) (k : ℕ) :
    ((oracleStepList n oracle)^[k] (startOdd, List.range n)).1 =
      decide ((startOdd.toNat + k) % 2 = 1) := by
  induction k with
  | zero => cases startOdd <;> simp [Function.iterate_zero]
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    dsimp only [oracleStepList]
    rw [ih]
    cases startOdd <;> simp only [Bool.toNat_false, Bool.toNat_true] <;>
      by_cases h : k % 2 = 1 <;>
      have hmod : (k + 1) % 2 = 1 ↔ ¬ (k % 2 = 1) := by omega
    all_goals
      by_cases h2 : (1 + k) % 2 = 1 <;> by_cases h3 : (1 + (k + 1)) % 2 = 1 <;>
        simp_all <;> omega

private theorem oracleChainList_sublist (n : ℕ) (oracle : Bool → List ℕ → List ℕ)
    (startOdd : Bool) (k : ℕ) :
    List.Sublist (oracleChainList n oracle startOdd k) (List.range n) := by
  cases k with
  | zero => exact List.Sublist.refl _
  | succ k =>
    dsimp only [oracleChainList]
    rw [Function.iterate_succ_apply']
    exact List.filter_sublist

/-- Agreement between `oracleChainList` and abstract `oracleChain` on `Fin n`. -/
theorem mem_oracleChainList_iff {n : ℕ}
    {U₀ U₁ : Set (Fin n) → Set (Fin n)} {oracle : Bool → List ℕ → List ℕ}
    (horacle : ∀ (t : Bool) (P : List ℕ) (q : Fin n),
      q.1 ∈ oracle t P ↔
        q ∈ (if t then U₁ else U₀) { r : Fin n | r.1 ∈ P })
    (startOdd : Bool) (k : ℕ) (q : Fin n) :
    q.1 ∈ oracleChainList n oracle startOdd k ↔ q ∈ oracleChain U₀ U₁ startOdd k := by
  induction k generalizing q with
  | zero => simp [oracleChainList, oracleChain, q.2]
  | succ k ih =>
    dsimp only [oracleChainList, oracleChain]
    rw [Function.iterate_succ_apply']
    dsimp only [oracleStepList]
    rw [List.mem_filter, List.mem_range, List.contains_iff_mem]
    have hfst := oracleStepList_fst n oracle startOdd k
    rw [hfst, horacle]
    have hset : { r : Fin n | r.1 ∈ ((oracleStepList n oracle)^[k] (startOdd, List.range n)).2 } =
        oracleChain U₀ U₁ startOdd k := by
      ext r; exact ih r
    rw [hset]
    by_cases hpar : (startOdd.toNat + k) % 2 = 0
    · simp [q.2, hpar]
    · have h1 : (startOdd.toNat + k) % 2 = 1 := by omega
      simp [q.2, h1]

/-- **Theorem `thm:subset-priority-oracle` (`main.tex:309-311`, correctness & optimality)**:
For any nonempty finite state space `Fin n` (`0 < n`), nonempty-set families `(F₀, F₁)`, and
a concrete `oracle` implementing the Subset-Parity-Oracle `(U₀, U₁)`, `solveParityList n oracle`
returns `some cList` iff a consistent parity function exists; and when it returns `some cList`,
`cList.length = n`, `fun q : Fin n => cList.getD q.1 0` is consistent with `(F₀, F₁)`, and no
consistent parity function uses strictly fewer distinct priorities. -/
theorem solveParityList_spec {n : ℕ} (hn : 0 < n)
    {F₀ F₁ : Set (Set (Fin n))} {U₀ U₁ : Set (Fin n) → Set (Fin n)}
    (hO : IsSubsetParityOracle F₀ F₁ U₀ U₁)
    (hF₀ne : ∀ R' ∈ F₀, R'.Nonempty) (hF₁ne : ∀ R' ∈ F₁, R'.Nonempty)
    {oracle : Bool → List ℕ → List ℕ}
    (horacle : ∀ (t : Bool) (P : List ℕ) (q : Fin n),
      q.1 ∈ oracle t P ↔ q ∈ (if t then U₁ else U₀) { r : Fin n | r.1 ∈ P }) :
    (∀ cList, solveParityList n oracle = some cList →
      cList.length = n ∧
      IsConsistentParity F₀ F₁ (fun q : Fin n => cList.getD q.1 0) ∧
      ∀ c'' : Fin n → ℕ, IsConsistentParity F₀ F₁ c'' →
        (Finset.univ.image (fun q : Fin n => cList.getD q.1 0)).card ≤
          (Finset.univ.image c'').card) ∧
    (solveParityList n oracle = none → ¬ ∃ c'' : Fin n → ℕ, IsConsistentParity F₀ F₁ c'') := by
  classical
  have _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hisEmpty_iff : ∀ startOdd k,
      (oracleChainList n oracle startOdd k).isEmpty = true ↔
        oracleChain U₀ U₁ startOdd k = ∅ := by
    intro startOdd k
    rw [List.isEmpty_iff, List.eq_nil_iff_forall_not_mem, Set.eq_empty_iff_forall_notMem]
    constructor
    · intro h q hq
      exact h q.1 ((mem_oracleChainList_iff horacle startOdd k q).2 hq)
    · intro h x hx
      have hxlt : x < n :=
        List.mem_range.1 ((oracleChainList_sublist n oracle startOdd k).subset hx)
      exact h ⟨x, hxlt⟩ ((mem_oracleChainList_iff horacle startOdd k ⟨x, hxlt⟩).1 hx)
  -- Helper: when chain `startOdd` empties by step `n`, `K := oracleChainHeight n oracle startOdd`
  -- satisfies `K ≤ n`, `oracleChain ... K = ∅`, and `buildPrioritiesFromChain` is consistent with
  -- `≤ K` priorities; furthermore `K ≤ k` for every `k` with `oracleChain ... k = ∅`.
  have hheight_props : ∀ startOdd, (oracleChainList n oracle startOdd n).isEmpty = true →
      let K := oracleChainHeight n oracle startOdd
      K ≤ n ∧
      oracleChain U₀ U₁ startOdd K = ∅ ∧
      (∀ k, oracleChain U₀ U₁ startOdd k = ∅ → K ≤ k) ∧
      (buildPrioritiesFromChain n oracle startOdd K).length = n ∧
      IsConsistentParity F₀ F₁
        (fun q : Fin n => (buildPrioritiesFromChain n oracle startOdd K).getD q.1 0) ∧
      (Finset.univ.image
        (fun q : Fin n => (buildPrioritiesFromChain n oracle startOdd K).getD q.1 0)).card ≤ K := by
    intro startOdd hok
    have hKn_empty : oracleChain U₀ U₁ startOdd n = ∅ := (hisEmpty_iff startOdd n).1 hok
    have hK_le : oracleChainHeight n oracle startOdd ≤ n := by
      dsimp only [oracleChainHeight]
      exact (List.length_filter_le _ _).trans (by simp)
    -- Nonempty indices below `n` form an initial segment `List.range K`.
    have hseg : ∀ (K₀ : ℕ), K₀ ≤ n →
        (∀ k < K₀, oracleChain U₀ U₁ startOdd k ≠ ∅) →
        oracleChain U₀ U₁ startOdd K₀ = ∅ →
        oracleChainHeight n oracle startOdd = K₀ := by
      intro K₀ hK₀le hne hzero
      have hfilt : (List.range n).filter (fun k => !(oracleChainList n oracle startOdd k).isEmpty) =
          List.range K₀ := by
        have h1 : List.range n = List.range K₀ ++ (List.range (n - K₀)).map (· + K₀) := by
          have : n = K₀ + (n - K₀) := (Nat.add_sub_of_le hK₀le).symm
          conv_lhs => rw [this, List.range_add]
          simp [Nat.add_comm]
        rw [h1, List.filter_append]
        have hleft : (List.range K₀).filter
            (fun k => !(oracleChainList n oracle startOdd k).isEmpty) = List.range K₀ := by
          rw [List.filter_eq_self]
          intro k hk
          rw [Bool.not_eq_true', Bool.eq_false_iff]
          intro hem
          exact hne k (List.mem_range.1 hk) ((hisEmpty_iff startOdd k).1 hem)
        have hright : ((List.range (n - K₀)).map (· + K₀)).filter
            (fun k => !(oracleChainList n oracle startOdd k).isEmpty) = [] := by
          rw [List.filter_eq_nil_iff]
          intro k hk
          rcases List.mem_map.1 hk with ⟨j, -, rfl⟩
          rw [Bool.not_eq_true', Bool.eq_false_iff, not_not]
          apply (hisEmpty_iff startOdd (j + K₀)).2
          have hsub := oracleChain_anti hO startOdd (Nat.le_add_left K₀ j)
          rw [hzero, Set.subset_empty_iff] at hsub
          exact hsub
        rw [hleft, hright, List.append_nil]
      dsimp only [oracleChainHeight]
      rw [hfilt, List.length_range]
    -- Find the minimal `K₀ ≤ n` where the chain becomes empty.
    have hex_min : ∃ K₀, oracleChain U₀ U₁ startOdd K₀ = ∅ := ⟨n, hKn_empty⟩
    let K₀ := Nat.find hex_min
    have hK₀_empty : oracleChain U₀ U₁ startOdd K₀ = ∅ := Nat.find_spec hex_min
    have hK₀_min : ∀ k, oracleChain U₀ U₁ startOdd k = ∅ → K₀ ≤ k :=
      fun k hk => Nat.find_min' hex_min hk
    have hK₀_le : K₀ ≤ n := hK₀_min n hKn_empty
    have hK₀_ne : ∀ k < K₀, oracleChain U₀ U₁ startOdd k ≠ ∅ := fun k hk => Nat.find_min hex_min hk
    have hheight_eq : oracleChainHeight n oracle startOdd = K₀ := hseg K₀ hK₀_le hK₀_ne hK₀_empty
    -- Verify `buildPrioritiesFromChain` matches `oracleChain_construct_consistent`.
    have hlen : (buildPrioritiesFromChain n oracle startOdd K₀).length = n := by
      simp [buildPrioritiesFromChain]
    have hspec : ∀ q : Fin n, ∃ k < K₀,
        q ∈ oracleChain U₀ U₁ startOdd k ∧
        q ∉ oracleChain U₀ U₁ startOdd (k + 1) ∧
        (buildPrioritiesFromChain n oracle startOdd K₀).getD q.1 0 =
          if (K₀ - 1) % 2 = startOdd.toNat then K₀ - 1 - k else K₀ - k := by
      intro q
      have hex_out : ∃ j, q ∉ oracleChain U₀ U₁ startOdd j := ⟨K₀, by rw [hK₀_empty]; simp⟩
      let j₀ := Nat.find hex_out
      have hj₀_out : q ∉ oracleChain U₀ U₁ startOdd j₀ := Nat.find_spec hex_out
      have hj₀_le : j₀ ≤ K₀ := Nat.find_min' hex_out (by rw [hK₀_empty]; simp)
      have hj₀_pos : 0 < j₀ := by
        cases hj₀ : j₀ with
        | zero => rw [hj₀] at hj₀_out; exact (hj₀_out (Set.mem_univ q)).elim
        | succ _ => exact Nat.succ_pos _
      let k := j₀ - 1
      have hk_lt : k < K₀ := by omega
      have hk_in : q ∈ oracleChain U₀ U₁ startOdd k :=
        Classical.not_not.1 (Nat.find_min hex_out (by omega))
      have hk_out : q ∉ oracleChain U₀ U₁ startOdd (k + 1) := by
        have : k + 1 = j₀ := by omega
        rwa [this]
      refine ⟨k, hk_lt, hk_in, hk_out, ?_⟩
      -- Compute the filtered list length `((List.range K₀).filter ...).length = k + 1`.
      have hfilt_q : (List.range K₀).filter
          (fun j => (oracleChainList n oracle startOdd j).contains q.1) = List.range (k + 1) := by
        have hsplit : List.range K₀ =
            List.range (k + 1) ++ (List.range (K₀ - (k + 1))).map (· + (k + 1)) := by
          have : K₀ = (k + 1) + (K₀ - (k + 1)) := by omega
          conv_lhs => rw [this, List.range_add]
          simp [Nat.add_comm]
        rw [hsplit, List.filter_append]
        have hL : (List.range (k + 1)).filter
            (fun j => (oracleChainList n oracle startOdd j).contains q.1) = List.range (k + 1) := by
          rw [List.filter_eq_self]
          intro j hj
          rw [List.contains_iff_mem, mem_oracleChainList_iff horacle]
          exact oracleChain_anti hO startOdd (by have := List.mem_range.1 hj; omega) hk_in
        have hR : ((List.range (K₀ - (k + 1))).map (· + (k + 1))).filter
            (fun j => (oracleChainList n oracle startOdd j).contains q.1) = [] := by
          rw [List.filter_eq_nil_iff]
          intro j hj
          rcases List.mem_map.1 hj with ⟨m, -, rfl⟩
          rw [List.contains_iff_mem, mem_oracleChainList_iff horacle]
          intro hmem
          exact hk_out (oracleChain_anti hO startOdd (Nat.le_add_left (k + 1) m) hmem)
        rw [hL, hR, List.append_nil]
      have hget : (buildPrioritiesFromChain n oracle startOdd K₀).getD q.1 0 =
          let layer := ((List.range K₀).filter fun j =>
            (oracleChainList n oracle startOdd j).contains q.1).length - 1
          if decide ((K₀ - 1) % 2 = startOdd.toNat) then K₀ - 1 - layer else K₀ - layer := by
        simp [List.getD_eq_getElem?_getD, buildPrioritiesFromChain, q.2]
      rw [hget, hfilt_q, List.length_range, Nat.add_sub_cancel]
      by_cases hpar : (K₀ - 1) % 2 = startOdd.toNat <;> simp [hpar]
    obtain ⟨hcon, hcard⟩ := oracleChain_construct_consistent hO hF₀ne hF₁ne hK₀_empty _ hspec
    rw [hheight_eq]
    exact ⟨hK₀_le, hK₀_empty, hK₀_min, hlen, hcon, hcard⟩
  -- Helper: optimality for any consistent `c''`.
  have hopt_bound : ∀ c'' : Fin n → ℕ, IsConsistentParity F₀ F₁ c'' →
      ((oracleChainList n oracle false n).isEmpty = true ∧
        oracleChainHeight n oracle false ≤ (Finset.univ.image c'').card) ∨
      ((oracleChainList n oracle true n).isEmpty = true ∧
        oracleChainHeight n oracle true ≤ (Finset.univ.image c'').card) := by
    intro c'' hc''
    obtain ⟨startOdd, hem⟩ := oracleChain_empty_of_consistent hO hc''
    have hcard_le_n : (Finset.univ.image c'').card ≤ n := by
      calc (Finset.univ.image c'').card
          ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_image_le
        _ = n := Fintype.card_fin n
    have hem_n : oracleChain U₀ U₁ startOdd n = ∅ := by
      have hsub := oracleChain_anti hO startOdd hcard_le_n
      rw [hem, Set.subset_empty_iff] at hsub
      exact hsub
    have hok : (oracleChainList n oracle startOdd n).isEmpty = true :=
      (hisEmpty_iff startOdd n).2 hem_n
    have hmin := (hheight_props startOdd hok).2.2.1 _ hem
    cases startOdd
    · exact Or.inl ⟨hok, hmin⟩
    · exact Or.inr ⟨hok, hmin⟩
  -- Now dispatch on `solveParityList n oracle`.
  constructor
  · intro cList hsol
    dsimp only [solveParityList] at hsol
    by_cases h0 : (oracleChainList n oracle false n).isEmpty = true <;>
    by_cases h1 : (oracleChainList n oracle true n).isEmpty = true
    · simp only [h0, h1, Bool.and_self, ↓reduceIte] at hsol
      split_ifs at hsol with hle
      · rw [Option.some.injEq] at hsol; subst hsol
        have hp0 := hheight_props false h0
        refine ⟨hp0.2.2.2.1, hp0.2.2.2.2.1, fun c'' hc'' => ?_⟩
        rcases hopt_bound c'' hc'' with ⟨_, hb⟩ | ⟨_, hb⟩
        · exact hp0.2.2.2.2.2.trans hb
        · exact hp0.2.2.2.2.2.trans ((of_decide_eq_true hle).trans hb)
      · rw [Option.some.injEq] at hsol; subst hsol
        have hp1 := hheight_props true h1
        have hgt : oracleChainHeight n oracle true ≤ oracleChainHeight n oracle false := by
          have := of_decide_eq_false (Bool.eq_false_iff.2 hle); omega
        refine ⟨hp1.2.2.2.1, hp1.2.2.2.2.1, fun c'' hc'' => ?_⟩
        rcases hopt_bound c'' hc'' with ⟨_, hb⟩ | ⟨_, hb⟩
        · exact hp1.2.2.2.2.2.trans (hgt.trans hb)
        · exact hp1.2.2.2.2.2.trans hb
    · have h1f : (oracleChainList n oracle true n).isEmpty = false := Bool.eq_false_iff.2 h1
      simp only [h0, h1f, Bool.and_false, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hsol
      subst hsol
      have hp0 := hheight_props false h0
      refine ⟨hp0.2.2.2.1, hp0.2.2.2.2.1, fun c'' hc'' => ?_⟩
      rcases hopt_bound c'' hc'' with ⟨_, hb⟩ | ⟨hbad, _⟩
      · exact hp0.2.2.2.2.2.trans hb
      · exact (h1 hbad).elim
    · have h0f : (oracleChainList n oracle false n).isEmpty = false := Bool.eq_false_iff.2 h0
      simp only [h0f, h1, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hsol
      subst hsol
      have hp1 := hheight_props true h1
      refine ⟨hp1.2.2.2.1, hp1.2.2.2.2.1, fun c'' hc'' => ?_⟩
      rcases hopt_bound c'' hc'' with ⟨hbad, _⟩ | ⟨_, hb⟩
      · exact (h0 hbad).elim
      · exact hp1.2.2.2.2.2.trans hb
    · have h0f : (oracleChainList n oracle false n).isEmpty = false := Bool.eq_false_iff.2 h0
      have h1f : (oracleChainList n oracle true n).isEmpty = false := Bool.eq_false_iff.2 h1
      simp [h0f, h1f] at hsol
  · intro hnone ⟨c'', hc''⟩
    dsimp only [solveParityList] at hnone
    rcases hopt_bound c'' hc'' with ⟨h0, _⟩ | ⟨h1, _⟩
    · by_cases h1 : (oracleChainList n oracle true n).isEmpty = true
      · simp only [h0, h1, Bool.and_self, ↓reduceIte] at hnone
        split_ifs at hnone
      · simp [h0, Bool.eq_false_iff.2 h1] at hnone
    · by_cases h0 : (oracleChainList n oracle false n).isEmpty = true
      · simp only [h0, h1, Bool.and_self, ↓reduceIte] at hnone
        split_ifs at hnone
      · simp [Bool.eq_false_iff.2 h0, h1] at hnone

/-! ### Polynomial-Time Certificate for `solveParityList` (`thm:subset-priority-oracle`) -/

section SolveParityPolyTime

variable {γ : Type} {encIn : γ ↪ List Bool}

private theorem computableInPolyTime_oracleChainList
    {n : γ → ℕ} {oracle : γ → Bool → List ℕ → List ℕ}
    (hn : ComputableInPolyTime n encIn encUnary)
    (horacle : ComputableInPolyTime
      (fun p : (γ × Bool) × List ℕ => oracle p.1.1 p.1.2 p.2)
      (encPair (encPair encIn encBool) (encList encNat)) (encList encNat))
    (startOdd : Bool) {k : γ → ℕ} (hk : ComputableInPolyTime k encIn encUnary) :
    ComputableInPolyTime (fun x => oracleChainList (n x) (oracle x) startOdd (k x))
      encIn (encList encNat) := by
  have hrange : ComputableInPolyTime (fun x => List.range (n x)) encIn (encList encNat) :=
    computableInPolyTime_range_binary hn
  have hstep : ComputableInPolyTime
      (fun p : γ × (Bool × List ℕ) => oracleStepList (n p.1) (oracle p.1) p.2)
      (encPair encIn (encPair encBool (encList encNat))) (encPair encBool (encList encNat)) := by
    have hp1 := ComputableInPolyTime.fst encIn (encPair encBool (encList encNat))
    have hp2 := ComputableInPolyTime.snd encIn (encPair encBool (encList encNat))
    have hnot : ComputableInPolyTime (fun p : γ × (Bool × List ℕ) => !p.2.1)
        (encPair encIn (encPair encBool (encList encNat))) encBool :=
      ComputableInPolyTime.bool_not.comp hp2.fst'
    have hcall : ComputableInPolyTime
        (fun p : γ × (Bool × List ℕ) => oracle p.1 (!p.2.1) p.2.2)
        (encPair encIn (encPair encBool (encList encNat))) (encList encNat) :=
      horacle.comp ((hp1.prod hnot).prod hp2.snd')
    have hfilt : ComputableInPolyTime
        (fun p : γ × (Bool × List ℕ) =>
          (List.range (n p.1)).filter fun q => (oracle p.1 (!p.2.1) p.2.2).contains q)
        (encPair encIn (encPair encBool (encList encNat))) (encList encNat) := by
      refine ComputableInPolyTime.filterWithInput (hrange.comp hp1) ?_
      exact ComputableInPolyTime.contains (hcall.comp (ComputableInPolyTime.fst _ _))
        (ComputableInPolyTime.snd _ _)
    exact hnot.prod hfilt
  have hinit : ComputableInPolyTime (fun x => (startOdd, List.range (n x)))
      encIn (encPair encBool (encList encNat)) :=
    (ComputableInPolyTime.const startOdd).prod hrange
  have hiter : ComputableInPolyTime
      (fun x => (oracleStepList (n x) (oracle x))^[k x] (startOdd, List.range (n x)))
      encIn (encPair encBool (encList encNat)) := by
    refine ComputableInPolyTime.iterateWith
      (step := fun x st => oracleStepList (n x) (oracle x) st)
      ComputableInPolyTime.id' hk hinit hstep
      (bound := fun x => 4 + (encList encNat (List.range (n x))).length)
      ((PolyBounded.const 4).add hrange.polyBounded_length) fun x i _ => ?_
    rw [length_encPair]
    change 2 * (encBool ((oracleStepList (n x) (oracle x))^[i]
        (startOdd, List.range (n x))).1).length + 1 +
      (encList encNat ((oracleStepList (n x) (oracle x))^[i]
        (startOdd, List.range (n x))).2).length ≤ _
    have h1 : (encBool ((oracleStepList (n x) (oracle x))^[i]
        (startOdd, List.range (n x))).1).length = 1 := by simp
    have h2 : (encList encNat ((oracleStepList (n x) (oracle x))^[i]
        (startOdd, List.range (n x))).2).length ≤ (encList encNat (List.range (n x))).length :=
      length_encList_sublist encNat (oracleChainList_sublist (n x) (oracle x) startOdd i)
    omega
  exact (ComputableInPolyTime.snd encBool (encList encNat)).comp hiter

private theorem computableInPolyTime_oracleChainHeight
    {n : γ → ℕ} {oracle : γ → Bool → List ℕ → List ℕ}
    (hn : ComputableInPolyTime n encIn encUnary)
    (horacle : ComputableInPolyTime
      (fun p : (γ × Bool) × List ℕ => oracle p.1.1 p.1.2 p.2)
      (encPair (encPair encIn encBool) (encList encNat)) (encList encNat))
    (startOdd : Bool) :
    ComputableInPolyTime (fun x => oracleChainHeight (n x) (oracle x) startOdd)
      encIn encUnary := by
  have horacle' : ComputableInPolyTime
      (fun p : ((γ × ℕ) × Bool) × List ℕ => oracle p.1.1.1 p.1.2 p.2)
      (encPair (encPair (encPair encIn encUnary) encBool) (encList encNat)) (encList encNat) := by
    have h1 := ComputableInPolyTime.fst (encPair (encPair encIn encUnary) encBool) (encList encNat)
    have h2 := ComputableInPolyTime.snd (encPair (encPair encIn encUnary) encBool) (encList encNat)
    exact horacle.comp ((h1.fst'.fst'.prod h1.snd').prod h2)
  have hchain : ComputableInPolyTime
      (fun p : γ × ℕ => oracleChainList (n p.1) (oracle p.1) startOdd p.2)
      (encPair encIn encUnary) (encList encNat) :=
    computableInPolyTime_oracleChainList (hn.comp (ComputableInPolyTime.fst _ _))
      horacle' startOdd (ComputableInPolyTime.snd _ _)
  have htest : ComputableInPolyTime
      (fun p : γ × ℕ => !(oracleChainList (n p.1) (oracle p.1) startOdd p.2).isEmpty)
      (encPair encIn encUnary) encBool :=
    ComputableInPolyTime.bool_not.comp
      ((ComputableInPolyTime.listIsEmpty' encNat).comp hchain)
  have hfilt : ComputableInPolyTime
      (fun x => (List.range (n x)).filter fun k =>
        !(oracleChainList (n x) (oracle x) startOdd k).isEmpty)
      encIn (encList encUnary) :=
    ComputableInPolyTime.filterWithInput (ComputableInPolyTime.unary_range' hn) htest
  exact (ComputableInPolyTime.length_list encUnary).comp hfilt

private theorem computableInPolyTime_buildPrioritiesFromChain
    {n : γ → ℕ} {oracle : γ → Bool → List ℕ → List ℕ}
    (hn : ComputableInPolyTime n encIn encUnary)
    (horacle : ComputableInPolyTime
      (fun p : (γ × Bool) × List ℕ => oracle p.1.1 p.1.2 p.2)
      (encPair (encPair encIn encBool) (encList encNat)) (encList encNat))
    (startOdd : Bool) {K : γ → ℕ} (hK : ComputableInPolyTime K encIn encUnary) :
    ComputableInPolyTime (fun x => buildPrioritiesFromChain (n x) (oracle x) startOdd (K x))
      encIn (encList encNat) := by
  have horacle2 : ComputableInPolyTime
      (fun p : (((γ × ℕ) × ℕ) × Bool) × List ℕ => oracle p.1.1.1.1 p.1.2 p.2)
      (encPair (encPair (encPair (encPair encIn encNat) encUnary) encBool) (encList encNat))
      (encList encNat) := by
    have h1 := ComputableInPolyTime.fst
      (encPair (encPair (encPair encIn encNat) encUnary) encBool) (encList encNat)
    have h2 := ComputableInPolyTime.snd
      (encPair (encPair (encPair encIn encNat) encUnary) encBool) (encList encNat)
    exact horacle.comp ((h1.fst'.fst'.fst'.prod h1.snd').prod h2)
  have hchain2 : ComputableInPolyTime
      (fun p : (γ × ℕ) × ℕ => oracleChainList (n p.1.1) (oracle p.1.1) startOdd p.2)
      (encPair (encPair encIn encNat) encUnary) (encList encNat) :=
    computableInPolyTime_oracleChainList
      (hn.comp (ComputableInPolyTime.fst _ _ |>.fst')) horacle2 startOdd
      (ComputableInPolyTime.snd _ _)
  have hlayer : ComputableInPolyTime
      (fun p : γ × ℕ =>
        ((List.range (K p.1)).filter fun k =>
          (oracleChainList (n p.1) (oracle p.1) startOdd k).contains p.2).length - 1)
      (encPair encIn encNat) encUnary := by
    have hrK : ComputableInPolyTime (fun p : γ × ℕ => List.range (K p.1))
        (encPair encIn encNat) (encList encUnary) :=
      ComputableInPolyTime.unary_range' (hK.comp (ComputableInPolyTime.fst _ _))
    have hcont : ComputableInPolyTime
        (fun p : (γ × ℕ) × ℕ =>
          (oracleChainList (n p.1.1) (oracle p.1.1) startOdd p.2).contains p.1.2)
        (encPair (encPair encIn encNat) encUnary) encBool :=
      ComputableInPolyTime.contains hchain2 ((ComputableInPolyTime.fst _ _).snd')
    have hfilt : ComputableInPolyTime
        (fun p : γ × ℕ => (List.range (K p.1)).filter fun k =>
          (oracleChainList (n p.1) (oracle p.1) startOdd k).contains p.2)
        (encPair encIn encNat) (encList encUnary) :=
      ComputableInPolyTime.filterWithInput hrK hcont
    have hlen := (ComputableInPolyTime.length_list encUnary).comp hfilt
    exact ComputableInPolyTime.unary_sub' hlen (ComputableInPolyTime.const 1)
  have hbody : ComputableInPolyTime
      (fun p : γ × ℕ =>
        let layer := ((List.range (K p.1)).filter fun k =>
          (oracleChainList (n p.1) (oracle p.1) startOdd k).contains p.2).length - 1
        if decide ((K p.1 - 1) % 2 = startOdd.toNat) then K p.1 - 1 - layer else K p.1 - layer)
      (encPair encIn encNat) encNat := by
    have hKp := hK.comp (ComputableInPolyTime.fst encIn encNat)
    have hKm1 : ComputableInPolyTime (fun p : γ × ℕ => K p.1 - 1)
        (encPair encIn encNat) encUnary :=
      ComputableInPolyTime.unary_sub' hKp (ComputableInPolyTime.const 1)
    have hKm1_bin : ComputableInPolyTime (fun p : γ × ℕ => K p.1 - 1)
        (encPair encIn encNat) encNat :=
      ComputableInPolyTime.unary_to_binary.comp hKm1
    have hcond : ComputableInPolyTime
        (fun p : γ × ℕ => decide ((K p.1 - 1) % 2 = startOdd.toNat))
        (encPair encIn encNat) encBool := by
      have hbit := computableInPolyTime_isOdd_binary hKm1_bin
      have heq : (fun p : γ × ℕ => decide ((K p.1 - 1) % 2 = startOdd.toNat)) =
          fun p => if startOdd then (K p.1 - 1).testBit 0 else !((K p.1 - 1).testBit 0) := by
        funext p
        cases startOdd
        · simp only [Bool.toNat_false, Bool.false_eq_true, ↓reduceIte]
          by_cases he : Even (K p.1 - 1)
          · have h0 : (K p.1 - 1) % 2 = 0 := Nat.even_iff.1 he
            have hb : (K p.1 - 1).testBit 0 = false := (testBit_zero_eq_false_iff_even _).2 he
            simp [h0, hb]
          · have ho : Odd (K p.1 - 1) := Nat.not_even_iff_odd.1 he
            have h1 : (K p.1 - 1) % 2 = 1 := Nat.odd_iff.1 ho
            have hb : (K p.1 - 1).testBit 0 = true := (testBit_zero_eq_true_iff_odd _).2 ho
            simp [h1, hb]
        · simp only [Bool.toNat_true, ↓reduceIte]
          by_cases ho : Odd (K p.1 - 1)
          · have h1 : (K p.1 - 1) % 2 = 1 := Nat.odd_iff.1 ho
            have hb : (K p.1 - 1).testBit 0 = true := (testBit_zero_eq_true_iff_odd _).2 ho
            simp [h1, hb]
          · have he : Even (K p.1 - 1) := Nat.not_odd_iff_even.1 ho
            have h0 : (K p.1 - 1) % 2 = 0 := Nat.even_iff.1 he
            have hb : (K p.1 - 1).testBit 0 = false := (testBit_zero_eq_false_iff_even _).2 he
            simp [h0, hb]
      rw [heq]
      cases startOdd
      · exact ComputableInPolyTime.bool_not.comp hbit
      · exact hbit
    have ht1 : ComputableInPolyTime
        (fun p : γ × ℕ => K p.1 - 1 - (((List.range (K p.1)).filter fun k =>
          (oracleChainList (n p.1) (oracle p.1) startOdd k).contains p.2).length - 1))
        (encPair encIn encNat) encNat :=
      ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.unary_sub' hKm1 hlayer)
    have ht2 : ComputableInPolyTime
        (fun p : γ × ℕ => K p.1 - (((List.range (K p.1)).filter fun k =>
          (oracleChainList (n p.1) (oracle p.1) startOdd k).contains p.2).length - 1))
        (encPair encIn encNat) encNat :=
      ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.unary_sub' hKp hlayer)
    exact hcond.ite ht1 ht2
  exact ComputableInPolyTime.mapWithInput (computableInPolyTime_range_binary hn) hbody

/-- **Theorem `thm:subset-priority-oracle` (`main.tex:309-311`, polynomial-time certificate)**:
Given any polynomial-time computable Subset-Parity-Oracle `oracle`, `solveParityList` is
computable in polynomial time on a multi-tape Turing machine. -/
theorem computableInPolyTime_solveParityList
    {n : γ → ℕ} {oracle : γ → Bool → List ℕ → List ℕ}
    (hn : ComputableInPolyTime n encIn encUnary)
    (horacle : ComputableInPolyTime
      (fun p : (γ × Bool) × List ℕ => oracle p.1.1 p.1.2 p.2)
      (encPair (encPair encIn encBool) (encList encNat)) (encList encNat)) :
    ComputableInPolyTime (fun x => solveParityList (n x) (oracle x))
      encIn (encOption (encList encNat)) := by
  have hok0 : ComputableInPolyTime
      (fun x => (oracleChainList (n x) (oracle x) false (n x)).isEmpty) encIn encBool :=
    (ComputableInPolyTime.listIsEmpty' encNat).comp
      (computableInPolyTime_oracleChainList hn horacle false hn)
  have hok1 : ComputableInPolyTime
      (fun x => (oracleChainList (n x) (oracle x) true (n x)).isEmpty) encIn encBool :=
    (ComputableInPolyTime.listIsEmpty' encNat).comp
      (computableInPolyTime_oracleChainList hn horacle true hn)
  have hk0 := computableInPolyTime_oracleChainHeight hn horacle false
  have hk1 := computableInPolyTime_oracleChainHeight hn horacle true
  have hb0 := (ComputableInPolyTime.optionSome (encList encNat)).comp
    (computableInPolyTime_buildPrioritiesFromChain hn horacle false hk0)
  have hb1 := (ComputableInPolyTime.optionSome (encList encNat)).comp
    (computableInPolyTime_buildPrioritiesFromChain hn horacle true hk1)
  have hle : ComputableInPolyTime
      (fun x => decide (oracleChainHeight (n x) (oracle x) false ≤
        oracleChainHeight (n x) (oracle x) true)) encIn encBool :=
    ComputableInPolyTime.unary_le' hk0 hk1
  have hboth := ComputableInPolyTime.bool_and.comp (hok0.prod hok1)
  exact hboth.ite (hle.ite hb0 hb1)
    (hok0.ite hb0 (hok1.ite hb1 (ComputableInPolyTime.const none)))

end SolveParityPolyTime

end ConcreteOracleAlgo

end Papers.arxiv_2211_08787
