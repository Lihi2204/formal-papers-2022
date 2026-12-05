module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johannes Bund, Christoph Lenzen, and Moti
   Medina, "Small Hazard-Free Transducers", lipics-itcs-2022-32, DOI:
   https://doi.org/10.4230/LIPIcs.ITCS.2022.32. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Cslib.Computability.Circuit.Boolean.Basic
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Matrix.Basic
public import Papers.lipics_itcs_2022_32.Prefix
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Mealy Machines and Universal Function Encoding

This module formalizes Section 2.2 and Section 3.2–3.3 of Bund, Lenzen, and Medina
("Small Hazard-Free Transducers", LIPIcs ITCS 2022, DOI: 10.4230/LIPIcs.ITCS.2022.32):

- **Definition 6 & Definition 7**: Finite-state transducers (`MealyMachine`), their state runs
  (`MealyMachine.stateAt`), and transcription functions (`MealyMachine.transcription`,
  `MealyMachine.transcriptionBits`).
- **Definition 10**: Bounded powersets `BoundedPowerset S t`, exact cardinality
  `∑_{i=0}^{min(|S|, t)} (|S| choose i)`, universal encoding matrices `universalMatrix`, and state
  vectors `stateVec`.
- **Lemma 16**: Compatibility of `universalMatrix` with Boolean matrix multiplication.
- **Theorem 11**: Compatibility of `universalMatrix` superpositions with hazard-free matrix
  multiplication `·_u` under `|J| * |A| ≤ 2^k`.
- **Corollary 20**: Both a concrete disproof (`corollary_20_literal_false`) showing that the
  unrestricted statement fails without a cardinality bound on `|A|` and `unknownCount x`, and the
  repaired statement (`corollary_20_repaired`) under `2 ^ unknownCount x * |A| ≤ 2^k`.
- **Corollary 21**: Hazard-free matrix-vector evaluation of universal encodings on superposed
  state vectors, together with the prefix state-vector invariant (`prefixMatProdGen_mul_stateVec`)
  used in Steps 1–3 of Theorem 27.
-/

public section

namespace Papers.lipics_itcs_2022_32

open Cslib.Logic.Kleene
open Cslib.Circuits

/-! ### Definition 6 & Definition 7: Mealy Machines and Transcription Functions -/

/-- **Definition 6 (Mealy Machine / Finite-State Transducer)**: A tuple
`(S, In, Out, s₀, trans, out)` mapping each state and input symbol to a next state and an output
symbol. -/
@[ext]
structure MealyMachine (S In Out : Type*) where
  /-- Initial state `s₀ ∈ S`. -/
  s₀ : S
  /-- State transition function `t : S → In → S`. -/
  trans : S → In → S
  /-- Output function `o : S → In → Out`. -/
  out : S → In → Out

/-- State of Mealy machine `T` after reading the first `r` symbols of `x : Fin n → In`. -/
def MealyMachine.stateAt {S In Out : Type*} (T : MealyMachine S In Out) {n : ℕ}
    (x : Fin n → In) : (r : ℕ) → r ≤ n → S
  | 0, _ => T.s₀
  | r + 1, h => T.trans (T.stateAt x r (Nat.le_of_succ_le h)) (x ⟨r, h⟩)

/-- Base case: `stateAt` at step `0` is the initial state `T.s₀`. -/
@[simp]
theorem MealyMachine.stateAt_zero {S In Out : Type*} (T : MealyMachine S In Out) {n : ℕ}
    (x : Fin n → In) (h0 : 0 ≤ n) :
    T.stateAt x 0 h0 = T.s₀ := by rfl

/-- Inductive step: `stateAt` at `r + 1` applies `T.trans` to `stateAt r` and `x r`. -/
@[simp]
theorem MealyMachine.stateAt_succ {S In Out : Type*} (T : MealyMachine S In Out) {n : ℕ}
    (x : Fin n → In) {r : ℕ} (hr : r + 1 ≤ n) :
    T.stateAt x (r + 1) hr = T.trans (T.stateAt x r (Nat.le_of_succ_le hr)) (x ⟨r, hr⟩) := by rfl

/-- `stateAt` at step `r` depends only on input symbols at indices `< r`. -/
theorem MealyMachine.stateAt_congr {S In Out : Type*} (T : MealyMachine S In Out) {n : ℕ}
    {x y : Fin n → In} {r : ℕ} (hr : r ≤ n)
    (hxy : ∀ j : Fin n, j.val < r → x j = y j) :
    T.stateAt x r hr = T.stateAt y r hr := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [stateAt_succ, stateAt_succ,
      ih (Nat.le_of_succ_le hr) (fun j hj ↦ hxy j (Nat.lt_succ_of_lt hj)),
      hxy ⟨r, hr⟩ (Nat.lt_succ_self r)]

/-- **Definition 7 (Transcription Function)**: Maps an input word `x : Fin n → In` to the output
word `r ↦ T.out (T.stateAt x r) (x r)`. -/
def MealyMachine.transcription {S In Out : Type*} (T : MealyMachine S In Out) {n : ℕ}
    (x : Fin n → In) : Fin n → Out :=
  fun r ↦ T.out (T.stateAt x r.val (Nat.le_of_lt r.isLt)) (x r)

/-- Flat bit-level transcription function `τ_{T,n} : B^(n*ℓ) → B^(n*m)` when `In = B^ℓ` and
`Out = B^m`. -/
def MealyMachine.transcriptionBits {S : Type*} {ℓ m : ℕ}
    (T : MealyMachine S (Cslib.BitString ℓ) (Cslib.BitString m)) (n : ℕ)
    (x : Cslib.BitString (n * ℓ)) : Cslib.BitString (n * m) :=
  packBlocks (T.transcription (unpackBlocks x))

/-- Pointwise evaluation of `MealyMachine.transcription`. -/
@[simp]
theorem MealyMachine.transcription_apply {S In Out : Type*} (T : MealyMachine S In Out) {n : ℕ}
    (x : Fin n → In) (r : Fin n) :
    T.transcription x r = T.out (T.stateAt x r.val (Nat.le_of_lt r.isLt)) (x r) := by rfl

/-- Pointwise evaluation of `MealyMachine.transcriptionBits` at block `r` and bit `j`. -/
@[simp]
theorem MealyMachine.transcriptionBits_apply {S : Type*} {ℓ m n : ℕ}
    (T : MealyMachine S (Cslib.BitString ℓ) (Cslib.BitString m))
    (x : Cslib.BitString (n * ℓ)) (r : Fin n) (j : Fin m) :
    T.transcriptionBits n x (finProdFinEquiv (r, j)) =
      T.out (T.stateAt (unpackBlocks x) r.val (Nat.le_of_lt r.isLt)) (unpackBlocks x r) j := by
  simp only [transcriptionBits, packBlocks_apply, Equiv.symm_apply_apply, transcription_apply]

/-! ### Fintype-Indexed Boolean and Kleene Matrix Multiplication -/

/-- Boolean matrix multiplication over arbitrary finite index types. -/
def boolMatMulGen {α β γ : Type*} [Fintype β]
    (A : Matrix α β Bool) (B : Matrix β γ Bool) : Matrix α γ Bool :=
  fun i k ↦ decide (∃ j : β, A i j = true ∧ B j k = true)

/-- Characterization of `boolMatMulGen A B i k = true`. -/
theorem boolMatMulGen_eq_true_iff {α β γ : Type*} [Fintype β]
    (A : Matrix α β Bool) (B : Matrix β γ Bool) (i : α) (k : γ) :
    boolMatMulGen A B i k = true ↔ ∃ j : β, A i j = true ∧ B j k = true := by
  simp [boolMatMulGen]

/-- Characterization of `boolMatMulGen A B i k = false`. -/
theorem boolMatMulGen_eq_false_iff {α β γ : Type*} [Fintype β]
    (A : Matrix α β Bool) (B : Matrix β γ Bool) (i : α) (k : γ) :
    boolMatMulGen A B i k = false ↔ ∀ j : β, A i j = false ∨ B j k = false := by
  simp only [boolMatMulGen, decide_eq_false_iff_not, not_exists, not_and]
  constructor
  · intro h j
    cases ha : A i j
    · exact Or.inl rfl
    · right
      cases hb : B j k
      · rfl
      · exact absurd hb (h j ha)
  · intro h j ha hb
    rcases h j with h1 | h2
    · rw [ha] at h1; cases h1
    · rw [hb] at h2; cases h2

/-- Kleene (hazard-free) matrix multiplication over arbitrary finite index types. -/
def kleeneMatMulGen {α β γ : Type*} [Fintype β]
    (A : Matrix α β KleeneVal) (B : Matrix β γ KleeneVal) : Matrix α γ KleeneVal :=
  fun i k ↦ Finset.univ.sup fun j : β ↦ A i j ⊓ B j k

/-- Entrywise formula for `kleeneMatMulGen`. -/
theorem kleeneMatMulGen_apply {α β γ : Type*} [Fintype β]
    (A : Matrix α β KleeneVal) (B : Matrix β γ KleeneVal) (i : α) (k : γ) :
    kleeneMatMulGen A B i k = Finset.univ.sup fun j : β ↦ A i j ⊓ B j k := by rfl

/-- Left distributivity of `⊓` over `Finset.sup` in `KleeneVal`. -/
private theorem inf_sup_finset_left {ι : Type*} (s : Finset ι) (f : ι → KleeneVal)
    (c : KleeneVal) : c ⊓ s.sup f = s.sup (fun i ↦ c ⊓ f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Value.bot_eq_false]
  | insert a s _ ih =>
    rw [Finset.sup_insert, Finset.sup_insert, inf_sup_left, ih]

/-- Right distributivity of `⊓` over `Finset.sup` in `KleeneVal`. -/
private theorem inf_sup_finset_right {ι : Type*} (s : Finset ι) (f : ι → KleeneVal)
    (c : KleeneVal) : s.sup f ⊓ c = s.sup (fun i ↦ f i ⊓ c) := by
  rw [inf_comm, inf_sup_finset_left]
  exact Finset.sup_congr rfl fun _ _ ↦ inf_comm _ _

/-- Associativity of `kleeneMatMulGen`. -/
theorem kleeneMatMulGen_assoc {α β γ δ : Type*} [Fintype β] [Fintype γ]
    (A : Matrix α β KleeneVal) (B : Matrix β γ KleeneVal) (C : Matrix γ δ KleeneVal) :
    kleeneMatMulGen (kleeneMatMulGen A B) C = kleeneMatMulGen A (kleeneMatMulGen B C) := by
  ext i l
  simp only [kleeneMatMulGen_apply, inf_sup_finset_right, inf_sup_finset_left]
  rw [Finset.sup_comm]
  exact Finset.sup_congr rfl fun _ _ ↦ Finset.sup_congr rfl fun _ _ ↦ inf_assoc _ _ _

/-- `kleeneMatMulGen G F i k = .true` iff some `j` has `G i j = .true ∧ F j k = .true`. -/
theorem kleeneMatMulGen_eq_true_iff {α β γ : Type*} [Fintype β]
    (G : Matrix α β KleeneVal) (F : Matrix β γ KleeneVal) (i : α) (k : γ) :
    kleeneMatMulGen G F i k = .true ↔ ∃ j : β, G i j = .true ∧ F j k = .true := by
  rw [kleeneMatMulGen_apply]
  constructor
  · intro h
    by_contra hno
    push Not at hno
    have hle : (Finset.univ.sup fun j : β ↦ G i j ⊓ F j k) ≤ .unknown := by
      refine Finset.sup_le fun j _ ↦ ?_
      have hj : ¬(G i j = .true ∧ F j k = .true) := fun ⟨hg, hf⟩ ↦ hno j hg hf
      cases hg : G i j <;> cases hf : F j k
      · exact absurd ⟨hg, hf⟩ hj
      · decide
      · decide
      · decide
      · decide
      · decide
      · decide
      · decide
      · decide
    rw [h] at hle
    exact absurd hle (by decide)
  · rintro ⟨j, hg, hf⟩
    rw [← Value.top_eq_true]
    exact top_unique (by
      calc (⊤ : KleeneVal) = G i j ⊓ F j k := by simp [hg, hf]
        _ ≤ _ := Finset.le_sup (f := fun j : β ↦ G i j ⊓ F j k) (Finset.mem_univ j))

/-- `kleeneMatMulGen G F i k = .false` iff every `j` has `G i j = .false ∨ F j k = .false`. -/
theorem kleeneMatMulGen_eq_false_iff {α β γ : Type*} [Fintype β]
    (G : Matrix α β KleeneVal) (F : Matrix β γ KleeneVal) (i : α) (k : γ) :
    kleeneMatMulGen G F i k = .false ↔ ∀ j : β, G i j = .false ∨ F j k = .false := by
  rw [kleeneMatMulGen_apply, ← Value.bot_eq_false, Finset.sup_eq_bot_iff]
  refine forall_congr' fun j ↦ ?_
  simp only [Finset.mem_univ, true_implies, Value.bot_eq_false]
  cases G i j <;> cases F j k <;> decide

/-- Reindexing commutes with `kleeneMatMulGen` and bridges to `Fin`-indexed `kleeneMatMul`. -/
theorem kleeneMatMulGen_reindex {α β γ : Type*} [Fintype β] {a b c : ℕ}
    (eα : α ≃ Fin a) (eβ : β ≃ Fin b) (eγ : γ ≃ Fin c)
    (A : Matrix α β KleeneVal) (B : Matrix β γ KleeneVal) :
    Matrix.reindex eα eγ (kleeneMatMulGen A B) =
      kleeneMatMul (Matrix.reindex eα eβ A) (Matrix.reindex eβ eγ B) := by
  ext i k
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, kleeneMatMulGen_apply,
    kleeneMatMul_apply]
  apply le_antisymm
  · refine Finset.sup_le fun j _ ↦ ?_
    have hle := Finset.le_sup
      (f := fun t : Fin b ↦ A (eα.symm i) (eβ.symm t) ⊓ B (eβ.symm t) (eγ.symm k))
      (Finset.mem_univ (eβ j))
    simpa [Equiv.symm_apply_apply] using hle
  · refine Finset.sup_le fun t _ ↦ ?_
    exact Finset.le_sup
      (f := fun j : β ↦ A (eα.symm i) j ⊓ B j (eγ.symm k))
      (Finset.mem_univ (eβ.symm t))

/-- Entrywise superposition of a nonempty family of Boolean matrices. -/
def superposeMatGen {ι α β : Type*} (I : Finset ι) (M : ι → Matrix α β Bool) :
    Matrix α β KleeneVal :=
  fun r c ↦ superposeFamily I (fun i ↦ Value.ofBool (M i r c))

/-- Entrywise formula for `superposeMatGen`. -/
theorem superposeMatGen_apply {ι α β : Type*} (I : Finset ι) (M : ι → Matrix α β Bool)
    (r : α) (c : β) :
    superposeMatGen I M r c = superposeFamily I (fun i ↦ Value.ofBool (M i r c)) := by rfl

/-- Right-to-left prefix product `A_i ·_u ... ·_u A_0` of `Fintype`-indexed square matrices. -/
def prefixMatProdGen {α : Type*} [Fintype α] {n : ℕ}
    (A : Fin n → Matrix α α KleeneVal) (i : Fin n) : Matrix α α KleeneVal :=
  leftPrefixProd (fun X Y ↦ kleeneMatMulGen Y X) A i

/-- Base case of `prefixMatProdGen` at `0`. -/
@[simp]
theorem prefixMatProdGen_zero {α : Type*} [Fintype α] {n : ℕ} (h0 : 0 < n)
    (A : Fin n → Matrix α α KleeneVal) :
    prefixMatProdGen A ⟨0, h0⟩ = A ⟨0, h0⟩ :=
  leftPrefixProd_zero _ h0 A

/-- Inductive step of `prefixMatProdGen` at `m + 1`. -/
@[simp]
theorem prefixMatProdGen_succ {α : Type*} [Fintype α] {n m : ℕ} (hm : m + 1 < n)
    (A : Fin n → Matrix α α KleeneVal) :
    prefixMatProdGen A ⟨m + 1, hm⟩ =
      kleeneMatMulGen (A ⟨m + 1, hm⟩) (prefixMatProdGen A ⟨m, Nat.lt_of_succ_lt hm⟩) :=
  leftPrefixProd_succ _ hm A

/-- Reindexing commutes with `prefixMatProdGen` and `prefixMatProd`. -/
theorem prefixMatProdGen_reindex {α : Type*} [Fintype α] {a n : ℕ}
    (e : α ≃ Fin a) (A : Fin n → Matrix α α KleeneVal) (i : Fin n) :
    Matrix.reindex e e (prefixMatProdGen A i) =
      prefixMatProd (fun j ↦ Matrix.reindex e e (A j)) i := by
  rcases i with ⟨m, hm⟩
  induction m with
  | zero =>
    simp [prefixMatProdGen_zero, prefixMatProd_zero]
  | succ m ih =>
    rw [prefixMatProdGen_succ, prefixMatProd_succ, kleeneMatMulGen_reindex e e e,
      ih (Nat.lt_of_succ_lt hm)]

/-! ### Definition 10: Bounded Powersets and Universal Function Encoding -/

/-- **Definition 10 (`P_t(S)`)**: Subsets of `S` of cardinality at most `t`. -/
abbrev BoundedPowerset (S : Type*) (t : ℕ) := {A : Finset S // A.card ≤ t}

/-- Exact cardinality of `BoundedPowerset S t`:
`|P_t(S)| = ∑_{i=0}^{min(|S|, t)} (|S| choose i)`. -/
theorem card_boundedPowerset (S : Type*) [Fintype S] (t : ℕ) :
    Fintype.card (BoundedPowerset S t) =
      ∑ i ∈ Finset.range (min (Fintype.card S) t + 1), (Fintype.card S).choose i := by
  classical
  rw [Fintype.card_subtype]
  have hfilter : (Finset.univ.filter fun A : Finset S ↦ A.card ≤ t) =
      (Finset.range (min (Fintype.card S) t + 1)).biUnion
        (fun i ↦ Finset.powersetCard i (Finset.univ : Finset S)) := by
    ext A
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_range, Finset.mem_powersetCard, Finset.subset_univ]
    constructor
    · intro hle
      have hcard : A.card ≤ Fintype.card S := Finset.card_le_univ A
      exact ⟨A.card, by omega, rfl⟩
    · rintro ⟨i, hi, heq⟩
      omega
  rw [hfilter, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.card_powersetCard, Finset.card_univ]
  · intro i _ j _ hij
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro A hAi hAj
    rw [Finset.mem_powersetCard] at hAi hAj
    exact hij (hAi.2.symm.trans hAj.2)

/-- `BoundedPowerset S t` has cardinality at least `1` (it always contains `∅`). -/
theorem one_le_card_boundedPowerset (S : Type*) [Fintype S] (t : ℕ) :
    1 ≤ Fintype.card (BoundedPowerset S t) := by
  have : Nonempty (BoundedPowerset S t) := ⟨⟨∅, Nat.zero_le t⟩⟩
  exact Fintype.card_pos

/-- If `S` is nonempty and `1 ≤ t`, then `2 ≤ |P_t(S)|` (it contains `∅` and `{s}`). -/
theorem two_le_card_boundedPowerset {S : Type*} [Fintype S]
    (s : S) {t : ℕ} (ht : 1 ≤ t) :
    2 ≤ Fintype.card (BoundedPowerset S t) := by
  classical
  let a : BoundedPowerset S t := ⟨∅, Nat.zero_le t⟩
  let b : BoundedPowerset S t := ⟨{s}, by simpa using ht⟩
  have hne : a ≠ b := by
    intro h
    have hv := congrArg Subtype.val h
    exact Finset.empty_ne_singleton s hv
  have hpair : ({a, b} : Finset (BoundedPowerset S t)).card = 2 := Finset.card_pair hne
  rw [← hpair]
  exact Finset.card_le_univ _

/-- `|P_t(S)| ≤ 2 ^ |S|` for every `t`. -/
theorem card_boundedPowerset_le_two_pow (S : Type*) [Fintype S] (t : ℕ) :
    Fintype.card (BoundedPowerset S t) ≤ 2 ^ Fintype.card S := by
  calc Fintype.card (BoundedPowerset S t)
      ≤ Fintype.card (Finset S) := Fintype.card_subtype_le _
    _ = 2 ^ Fintype.card S := Fintype.card_finset

/-- When `|S| ≤ t`, `|P_t(S)| = 2 ^ |S|`. -/
theorem card_boundedPowerset_eq_two_pow (S : Type*) [Fintype S]
    {t : ℕ} (ht : Fintype.card S ≤ t) :
    Fintype.card (BoundedPowerset S t) = 2 ^ Fintype.card S := by
  rw [card_boundedPowerset, Nat.min_eq_left ht, Nat.sum_range_choose]

/-- Elementary geometric-sum bound: for `s ≥ 2` and any `t : ℕ`,
`∑_{i=0}^{min(s, t)} (s choose i) ≤ 2 * s ^ t`. -/
theorem card_boundedPowerset_le_two_mul_pow (S : Type*) [Fintype S]
    (hs : 2 ≤ Fintype.card S) (t : ℕ) :
    Fintype.card (BoundedPowerset S t) ≤ 2 * (Fintype.card S) ^ t := by
  rw [card_boundedPowerset]
  set s := Fintype.card S
  have hchoose_le : ∀ n i : ℕ, n.choose i ≤ n ^ i := by
    intro n
    induction n with
    | zero =>
      intro i
      cases i <;> simp
    | succ n ih =>
      intro i
      cases i with
      | zero => simp
      | succ i =>
        rw [Nat.choose_succ_succ]
        have h1 : n.choose i ≤ n ^ i := ih i
        have h2 : n.choose i.succ ≤ n ^ (i + 1) := ih (i + 1)
        have h3 : (n + 1) * n ^ i ≤ (n + 1) * (n + 1) ^ i :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ n) i)
        have h4 : n ^ i + n ^ (i + 1) = (n + 1) * n ^ i := by ring
        have h5 : (n + 1) * (n + 1) ^ i = (n + 1) ^ (i + 1) := by ring
        omega
  have hgeom : ∀ m : ℕ, ∑ i ∈ Finset.range (m + 1), s ^ i ≤ 2 * s ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ]
      have hmul : 2 * s ^ m ≤ s ^ (m + 1) := by
        rw [pow_succ, mul_comm 2]
        exact Nat.mul_le_mul_left _ hs
      omega
  calc ∑ i ∈ Finset.range (min s t + 1), s.choose i
      ≤ ∑ i ∈ Finset.range (t + 1), s.choose i :=
        Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
    _ ≤ ∑ i ∈ Finset.range (t + 1), s ^ i :=
        Finset.sum_le_sum fun i _ ↦ hchoose_le s i
    _ ≤ 2 * s ^ t := hgeom t

/-- **Definition 10 (Universal Encoding Matrix `M_f`)**: For `f : S → T`, `(M_f)_{B, A} = 1` iff
`f(A) ⊆ B`. -/
def universalMatrix {S T : Type*} [DecidableEq T] (t : ℕ) (f : S → T) :
    Matrix (BoundedPowerset T t) (BoundedPowerset S t) Bool :=
  fun B A ↦ decide (A.val.image f ⊆ B.val)

/-- Characterization of `universalMatrix t f B A = true`. -/
theorem universalMatrix_eq_true_iff {S T : Type*} [DecidableEq T] (t : ℕ) (f : S → T)
    (B : BoundedPowerset T t) (A : BoundedPowerset S t) :
    universalMatrix t f B A = true ↔ A.val.image f ⊆ B.val := by
  simp [universalMatrix]

/-- Characterization of `universalMatrix t f B A = false`. -/
theorem universalMatrix_eq_false_iff {S T : Type*} [DecidableEq T] (t : ℕ) (f : S → T)
    (B : BoundedPowerset T t) (A : BoundedPowerset S t) :
    universalMatrix t f B A = false ↔ ¬ A.val.image f ⊆ B.val := by
  simp [universalMatrix]

/-- **Definition 10 (State Vector `e^(s)`)**: Column vector indexed by `A ∈ P_t(S)` with
`(e^(s))_A = 1` iff `s ∈ A`. -/
def stateVec {S : Type*} [DecidableEq S] (t : ℕ) (s : S) :
    Matrix (BoundedPowerset S t) Unit Bool :=
  fun A _ ↦ decide (s ∈ A.val)

/-- Characterization of `stateVec t s A () = true`. -/
theorem stateVec_eq_true_iff {S : Type*} [DecidableEq S] (t : ℕ) (s : S)
    (A : BoundedPowerset S t) :
    stateVec t s A () = true ↔ s ∈ A.val := by
  simp [stateVec]

/-- Characterization of `stateVec t s A () = false`. -/
theorem stateVec_eq_false_iff {S : Type*} [DecidableEq S] (t : ℕ) (s : S)
    (A : BoundedPowerset S t) :
    stateVec t s A () = false ↔ s ∉ A.val := by
  simp [stateVec]

/-- `stateVec t s` equals column `{()}` of `universalMatrix t (fun _ : Unit ↦ s)` when `1 ≤ t`. -/
theorem stateVec_eq_universalMatrix_col {S : Type*} [DecidableEq S] {t : ℕ} (ht : 1 ≤ t)
    (s : S) (A : BoundedPowerset S t) :
    stateVec t s A () =
      universalMatrix t (fun _ : Unit ↦ s) A ⟨{()}, by simpa using ht⟩ := by
  simp [stateVec, universalMatrix]

/-! ### Lemma 16 & Theorem 11 -/

/-- **Lemma 16**: For `f : S → T` and `g : T → U`, Boolean matrix multiplication of universal
encodings computes the universal encoding of the composition: `M_g · M_f = M_{g ∘ f}`. -/
theorem lemma_16 {S T U : Type*} [Fintype T] [DecidableEq T] [DecidableEq U]
    (t : ℕ) (g : T → U) (f : S → T) :
    boolMatMulGen (universalMatrix t g) (universalMatrix t f) = universalMatrix t (g ∘ f) := by
  ext C A
  cases h : universalMatrix t (g ∘ f) C A
  · rw [universalMatrix_eq_false_iff] at h
    rw [boolMatMulGen_eq_false_iff]
    intro B
    by_cases hB : A.val.image f ⊆ B.val
    · left
      rw [universalMatrix_eq_false_iff]
      intro hC
      apply h
      rw [← Finset.image_image]
      exact (Finset.image_subset_image hB).trans hC
    · right
      exact (universalMatrix_eq_false_iff t f B A).mpr hB
  · rw [universalMatrix_eq_true_iff] at h
    rw [boolMatMulGen_eq_true_iff]
    let B : BoundedPowerset T t := ⟨A.val.image f, Finset.card_image_le.trans A.property⟩
    refine ⟨B, ?_, ?_⟩
    · rw [universalMatrix_eq_true_iff]
      simpa [B, Finset.image_image] using h
    · exact (universalMatrix_eq_true_iff t f B A).mpr (Finset.Subset.refl _)

/-- `Value.ofBool b = .true` iff `b = true`. -/
@[simp]
theorem ofBool_eq_true_iff {b : Bool} : Value.ofBool b = .true ↔ b = true := by
  cases b <;> decide

/-- `Value.ofBool b = .false` iff `b = false`. -/
@[simp]
theorem ofBool_eq_false_iff {b : Bool} : Value.ofBool b = .false ↔ b = false := by
  cases b <;> decide

/-- **Theorem 11 (Composition of Superposed Universal Encodings)**: For nonempty `I, J`, families
`g_i : T → U` (`i ∈ I`) and `f_j : S → T` (`j ∈ J`), and `A ∈ P_t(S)`, `C ∈ P_t(U)` satisfying
`|J| * |A| ≤ t` (in the paper `t = 2^k`),
`((*_{i ∈ I} M_{g_i}) ·_u (*_{j ∈ J} M_{f_j}))_{C, A}` equals
`(*_{(i, j) ∈ I × J} M_{g_i ∘ f_j})_{C, A}`. -/
theorem theorem_11 {ι₁ ι₂ S T U : Type*} [Fintype T] [DecidableEq T] [DecidableEq U]
    {t : ℕ} {I : Finset ι₁} {J : Finset ι₂} (hI : I.Nonempty) (hJ : J.Nonempty)
    (g : ι₁ → T → U) (f : ι₂ → S → T)
    (C : BoundedPowerset U t) (A : BoundedPowerset S t)
    (hcard : J.card * A.val.card ≤ t) :
    kleeneMatMulGen (superposeMatGen I (fun i ↦ universalMatrix t (g i)))
      (superposeMatGen J (fun j ↦ universalMatrix t (f j))) C A =
    superposeFamily (I ×ˢ J) (fun p ↦ Value.ofBool (universalMatrix t (g p.1 ∘ f p.2) C A)) := by
  have hIJ : (I ×ˢ J).Nonempty := hI.product hJ
  have htrue :
      kleeneMatMulGen (superposeMatGen I (fun i ↦ universalMatrix t (g i)))
        (superposeMatGen J (fun j ↦ universalMatrix t (f j))) C A = .true ↔
      superposeFamily (I ×ˢ J)
        (fun p ↦ Value.ofBool (universalMatrix t (g p.1 ∘ f p.2) C A)) = .true := by
    rw [kleeneMatMulGen_eq_true_iff, superposeFamily_eq_true_iff hIJ]
    simp only [superposeMatGen_apply, superposeFamily_eq_true_iff hI,
      superposeFamily_eq_true_iff hJ, ofBool_eq_true_iff, universalMatrix_eq_true_iff,
      Finset.mem_product]
    constructor
    · rintro ⟨B, hB₁, hB₂⟩ ⟨i, j⟩ ⟨hi, hj⟩
      rw [← Finset.image_image]
      exact (Finset.image_subset_image (hB₂ j hj)).trans (hB₁ i hi)
    · intro hall
      let B0 : Finset T := J.biUnion fun j ↦ A.val.image (f j)
      have hB0_card : B0.card ≤ t := by
        calc B0.card
            ≤ ∑ j ∈ J, (A.val.image (f j)).card := Finset.card_biUnion_le
          _ ≤ ∑ _j ∈ J, A.val.card := Finset.sum_le_sum fun _ _ ↦ Finset.card_image_le
          _ = J.card * A.val.card := by simp [Finset.sum_const, smul_eq_mul]
          _ ≤ t := hcard
      refine ⟨⟨B0, hB0_card⟩, ?_, ?_⟩
      · intro i hi u hu
        simp only [Finset.mem_image, B0, Finset.mem_biUnion] at hu
        rcases hu with ⟨t', ⟨j, hj, a, ha, rfl⟩, rfl⟩
        exact hall (i, j) ⟨hi, hj⟩ (Finset.mem_image.mpr ⟨a, ha, rfl⟩)
      · intro j hj
        exact Finset.subset_biUnion_of_mem (fun j ↦ A.val.image (f j)) hj
  have hfalse :
      kleeneMatMulGen (superposeMatGen I (fun i ↦ universalMatrix t (g i)))
        (superposeMatGen J (fun j ↦ universalMatrix t (f j))) C A = .false ↔
      superposeFamily (I ×ˢ J)
        (fun p ↦ Value.ofBool (universalMatrix t (g p.1 ∘ f p.2) C A)) = .false := by
    rw [kleeneMatMulGen_eq_false_iff, superposeFamily_eq_false_iff hIJ]
    simp only [superposeMatGen_apply, superposeFamily_eq_false_iff hI,
      superposeFamily_eq_false_iff hJ, ofBool_eq_false_iff, universalMatrix_eq_false_iff,
      Finset.mem_product]
    constructor
    · intro h ⟨i, j⟩ ⟨hi, hj⟩ hsub
      let B : BoundedPowerset T t := ⟨A.val.image (f j), Finset.card_image_le.trans A.property⟩
      rcases h B with h1 | h2
      · exact h1 i hi (by simpa [B, Finset.image_image] using hsub)
      · exact h2 j hj (Finset.Subset.refl _)
    · intro hall B
      by_cases hB : ∃ j ∈ J, A.val.image (f j) ⊆ B.val
      · obtain ⟨j, hj, hsub⟩ := hB
        left
        intro i hi hg
        apply hall (i, j) ⟨hi, hj⟩
        rw [← Finset.image_image]
        exact (Finset.image_subset_image hsub).trans hg
      · right
        push Not at hB
        exact hB
  cases hL : kleeneMatMulGen (superposeMatGen I (fun i ↦ universalMatrix t (g i)))
      (superposeMatGen J (fun j ↦ universalMatrix t (f j))) C A <;>
    cases hR : superposeFamily (I ×ˢ J)
      (fun p ↦ Value.ofBool (universalMatrix t (g p.1 ∘ f p.2) C A))
  · rfl
  · exact absurd (htrue.mp hL) (by rw [hR]; decide)
  · exact absurd (htrue.mp hL) (by rw [hR]; decide)
  · exact absurd (hfalse.mp hL) (by rw [hR]; decide)
  · rfl
  · exact absurd (hfalse.mp hL) (by rw [hR]; decide)
  · exact absurd (htrue.mpr hR) (by rw [hL]; decide)
  · exact absurd (hfalse.mpr hR) (by rw [hL]; decide)
  · rfl

/-! ### Corollary 20: Counterexample to Unrestricted Form & Repaired Version -/

/-- **Counterexample to Literal Unrestricted Corollary 20**: Even with `k = 1`, `n = 2`, `ℓ = 1`,
and a ternary input `x = (u, 0)` having only `1 ≤ k` unstable bit, the unrestricted matrix
identity `(M_{E(·)})_u(x) = (M_{E_1})_u(x_1) ·_u (M_{E_0})_u(x_0)` fails at column `A = {0, 1}`
(where `|res(x_0)| * |A| = 2 * 2 = 4 > 2 = 2^1`) and row `C = {0}`: the RHS evaluates to `.true`,
whereas the LHS evaluates to `.unknown`. -/
theorem corollary_20_literal_false :
    ∃ (E₀ E₁ : Cslib.BitString 1 → Fin 3 → Fin 3)
      (x₀ x₁ : TernaryString 1)
      (C A : BoundedPowerset (Fin 3) (2 ^ 1)),
      unknownCount x₀ + unknownCount x₁ ≤ 1 ∧
      kleeneMatMulGen
        (superposeMatGen (res x₁) (fun σ ↦ universalMatrix (2 ^ 1) (E₁ σ)))
        (superposeMatGen (res x₀) (fun σ ↦ universalMatrix (2 ^ 1) (E₀ σ))) C A ≠
      superposeFamily (res x₁ ×ˢ res x₀)
        (fun p ↦ Value.ofBool (universalMatrix (2 ^ 1) (E₁ p.1 ∘ E₀ p.2) C A)) := by
  let E₀ : Cslib.BitString 1 → Fin 3 → Fin 3 :=
    fun σ s ↦ if σ 0 then ⟨(s.val + 1) % 3, Nat.mod_lt _ (by omega)⟩ else s
  let E₁ : Cslib.BitString 1 → Fin 3 → Fin 3 := fun _ _ ↦ 0
  let x₀ : TernaryString 1 := fun _ ↦ .unknown
  let x₁ : TernaryString 1 := fun _ ↦ .false
  let C : BoundedPowerset (Fin 3) (2 ^ 1) := ⟨{0}, by decide⟩
  let A : BoundedPowerset (Fin 3) (2 ^ 1) := ⟨{0, 1}, by decide⟩
  refine ⟨E₀, E₁, x₀, x₁, C, A, ?_, ?_⟩
  · have hu0 : unknownCount x₀ = 1 := by
      rw [unknownCount_def]
      decide
    have hu1 : unknownCount x₁ = 0 := by
      rw [unknownCount_def]
      decide
    omega
  · have hR : superposeFamily (res x₁ ×ˢ res x₀)
        (fun p ↦ Value.ofBool (universalMatrix (2 ^ 1) (E₁ p.1 ∘ E₀ p.2) C A)) = .true := by
      rw [superposeFamily_eq_true_iff ((res_nonempty x₁).product (res_nonempty x₀))]
      intro p _
      rw [ofBool_eq_true_iff, universalMatrix_eq_true_iff]
      intro u hu
      simp only [Finset.mem_image, Function.comp_apply, E₁] at hu
      rcases hu with ⟨_, _, rfl⟩
      simp [C]
    have hL_not_true :
        kleeneMatMulGen
          (superposeMatGen (res x₁) (fun σ ↦ universalMatrix (2 ^ 1) (E₁ σ)))
          (superposeMatGen (res x₀) (fun σ ↦ universalMatrix (2 ^ 1) (E₀ σ))) C A ≠ .true := by
      rw [ne_eq, kleeneMatMulGen_eq_true_iff]
      rintro ⟨B, _, hF⟩
      rw [superposeMatGen_apply, superposeFamily_eq_true_iff (res_nonempty x₀)] at hF
      have h0 : (fun _ : Fin 1 ↦ false) ∈ res x₀ := by
        rw [mem_res_iff_infoLE]; intro _; exact Value.unknown_infoLE _
      have h1 : (fun _ : Fin 1 ↦ true) ∈ res x₀ := by
        rw [mem_res_iff_infoLE]; intro _; exact Value.unknown_infoLE _
      have hsub0 : A.val.image (E₀ fun _ ↦ false) ⊆ B.val := by
        have := hF (fun _ ↦ false) h0
        rwa [ofBool_eq_true_iff, universalMatrix_eq_true_iff] at this
      have hsub1 : A.val.image (E₀ fun _ ↦ true) ⊆ B.val := by
        have := hF (fun _ ↦ true) h1
        rwa [ofBool_eq_true_iff, universalMatrix_eq_true_iff] at this
      have hmem0 : (0 : Fin 3) ∈ B.val :=
        hsub0 (Finset.mem_image.mpr ⟨0, by simp [A], by decide⟩)
      have hmem1 : (1 : Fin 3) ∈ B.val :=
        hsub0 (Finset.mem_image.mpr ⟨1, by simp [A], by decide⟩)
      have hmem2 : (2 : Fin 3) ∈ B.val :=
        hsub1 (Finset.mem_image.mpr ⟨1, by simp [A], by decide⟩)
      have huniv : (Finset.univ : Finset (Fin 3)) ⊆ B.val := by
        intro s _
        fin_cases s
        · exact hmem0
        · exact hmem1
        · exact hmem2
      have hcard := Finset.card_le_card huniv
      have hB := B.property
      simp at hcard
      omega
    rw [hR]
    exact hL_not_true

/-- Composition of a sequence of endomorphisms `E_r(x_r) ∘ ... ∘ E_0(x_0)` on `S`. -/
def composeEndos {S : Type*} {ℓ n : ℕ} (E : Fin n → Cslib.BitString ℓ → S → S)
    (y : Fin n → Cslib.BitString ℓ) : (r : ℕ) → r < n → S → S
  | 0, h0 => E ⟨0, h0⟩ (y ⟨0, h0⟩)
  | r + 1, hr => E ⟨r + 1, hr⟩ (y ⟨r + 1, hr⟩) ∘ composeEndos E y r (Nat.lt_of_succ_lt hr)

/-- Helper: splitting `res x` on `Fin (n * ℓ)` for the prefix up to block `r + 1` into independent
resolutions of block `r + 1` and resolutions of the whole string `x`. -/
theorem res_block_independent {n ℓ : ℕ} (x : TernaryString (n * ℓ)) (i : Fin n)
    {y : Cslib.BitString (n * ℓ)} (hy : y ∈ res x)
    {σ : Cslib.BitString ℓ} (hσ : σ ∈ res (unpackBlocks x i)) :
    ∃ z ∈ res x, unpackBlocks z i = σ ∧
      ∀ j : Fin n, j ≠ i → unpackBlocks z j = unpackBlocks y j := by
  let z : Cslib.BitString (n * ℓ) :=
    packBlocks fun j ↦ if j = i then σ else unpackBlocks y j
  refine ⟨z, ?_, ?_, ?_⟩
  · rw [mem_res_iff_infoLE]
    intro p
    rw [← finProdFinEquiv.apply_symm_apply p]
    set j := (finProdFinEquiv.symm p).1
    set b := (finProdFinEquiv.symm p).2
    have hz : z (finProdFinEquiv (j, b)) = (if j = i then σ else unpackBlocks y j) b := by
      simp only [z, packBlocks_apply, Equiv.symm_apply_apply]
    rw [hz]
    by_cases hji : j = i
    · subst hji
      simp only [↓reduceIte]
      have hxb : x (finProdFinEquiv (j, b)) = unpackBlocks x j b := by
        simp only [unpackBlocks_apply]
      rw [hxb]
      exact mem_res_iff_infoLE.mp hσ b
    · simp only [hji, ↓reduceIte, unpackBlocks_apply]
      exact mem_res_iff_infoLE.mp hy (finProdFinEquiv (j, b))
  · simp [z]
  · intro j hji
    simp [z, hji]

/-- **Repaired Corollary 20**: For a sequence of symbol-indexed endomorphisms
`E_i : B^ℓ → S → S`, a ternary input `x ∈ T^(n*ℓ)`, and any column `A ∈ P_{2^k}(S)` satisfying
`2 ^ unknownCount x * |A| ≤ 2 ^ k`, the `(C, A)` entry of the prefix matrix product
`M_{E_r}(x_r) ·_u ... ·_u M_{E_0}(x_0)` equals the hazard-free extension of the composed
universal matrix `(*_{y ∈ res x} M_{E_r(y_r) ∘ ... ∘ E_0(y_0)})_{C, A}`. -/
theorem corollary_20_repaired {S : Type*} [Fintype S] [DecidableEq S] {k ℓ n : ℕ}
    (E : Fin n → Cslib.BitString ℓ → S → S) (x : TernaryString (n * ℓ))
    (C A : BoundedPowerset S (2 ^ k)) (hcard : 2 ^ unknownCount x * A.val.card ≤ 2 ^ k)
    (r : Fin n) :
    prefixMatProdGen
      (fun j ↦ superposeMatGen (res (unpackBlocks x j))
        (fun σ ↦ universalMatrix (2 ^ k) (E j σ))) r C A =
    superposeFamily (res x)
      (fun y ↦ Value.ofBool (universalMatrix (2 ^ k) (composeEndos E (unpackBlocks y) r.val r.isLt)
        C A)) := by
  let M : Fin n → Matrix (BoundedPowerset S (2 ^ k)) (BoundedPowerset S (2 ^ k)) KleeneVal :=
    fun j ↦ superposeMatGen (res (unpackBlocks x j)) (fun σ ↦ universalMatrix (2 ^ k) (E j σ))
  rcases r with ⟨r, hr⟩
  induction r generalizing C with
  | zero =>
    rw [prefixMatProdGen_zero]
    simp only [superposeMatGen_apply, composeEndos]
    apply superposeFamily_eq_of_image_eq (res_nonempty (unpackBlocks x ⟨0, hr⟩)) (res_nonempty x)
    ext v
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨σ, hσ, rfl⟩
      obtain ⟨y₀, hy₀⟩ := res_nonempty x
      obtain ⟨z, hz, hzi, _⟩ := res_block_independent x ⟨0, hr⟩ hy₀ hσ
      exact ⟨z, hz, by rw [hzi]⟩
    · rintro ⟨y, hy, rfl⟩
      refine ⟨unpackBlocks y ⟨0, hr⟩, ?_, rfl⟩
      rw [mem_res_iff_infoLE]
      intro b
      simp only [unpackBlocks_apply]
      exact mem_res_iff_infoLE.mp hy (finProdFinEquiv (⟨0, hr⟩, b))
  | succ r ih =>
    rw [prefixMatProdGen_succ]
    have hprev : ∀ B : BoundedPowerset S (2 ^ k),
        prefixMatProdGen M ⟨r, Nat.lt_of_succ_lt hr⟩ B A =
          superposeMatGen (res x)
            (fun y ↦ universalMatrix (2 ^ k)
              (composeEndos E (unpackBlocks y) r (Nat.lt_of_succ_lt hr))) B A :=
      fun B ↦ ih B (Nat.lt_of_succ_lt hr)
    have hmul_eq : kleeneMatMulGen (M ⟨r + 1, hr⟩) (prefixMatProdGen M ⟨r, Nat.lt_of_succ_lt hr⟩)
        C A =
        kleeneMatMulGen (M ⟨r + 1, hr⟩)
          (superposeMatGen (res x)
            (fun y ↦ universalMatrix (2 ^ k)
              (composeEndos E (unpackBlocks y) r (Nat.lt_of_succ_lt hr)))) C A := by
      simp only [kleeneMatMulGen_apply]
      exact Finset.sup_congr rfl fun B _ ↦ by rw [hprev B]
    rw [hmul_eq]
    have hcard_res : (res x).card * A.val.card ≤ 2 ^ k := by
      rw [card_res]
      exact hcard
    rw [theorem_11 (res_nonempty (unpackBlocks x ⟨r + 1, hr⟩)) (res_nonempty x)
      (fun σ ↦ E ⟨r + 1, hr⟩ σ)
      (fun y ↦ composeEndos E (unpackBlocks y) r (Nat.lt_of_succ_lt hr)) C A hcard_res]
    apply superposeFamily_eq_of_image_eq
      ((res_nonempty (unpackBlocks x ⟨r + 1, hr⟩)).product (res_nonempty x)) (res_nonempty x)
    ext v
    simp only [Finset.mem_image, Finset.mem_product, Prod.exists]
    constructor
    · rintro ⟨σ, y, ⟨hσ, hy⟩, rfl⟩
      obtain ⟨z, hz, hzi, hzj⟩ := res_block_independent x ⟨r + 1, hr⟩ hy hσ
      refine ⟨z, hz, ?_⟩
      have hcomp : composeEndos E (unpackBlocks z) r (Nat.lt_of_succ_lt hr) =
          composeEndos E (unpackBlocks y) r (Nat.lt_of_succ_lt hr) := by
        have hstep : ∀ m (hm : m < n), m ≤ r →
            composeEndos E (unpackBlocks z) m hm = composeEndos E (unpackBlocks y) m hm := by
          intro m hm hmr
          induction m with
          | zero =>
            simp only [composeEndos]
            rw [hzj ⟨0, hm⟩ (by intro heq; have := congrArg Fin.val heq; dsimp at this; omega)]
          | succ m ihm =>
            simp only [composeEndos]
            rw [ihm (Nat.lt_of_succ_lt hm) (by omega),
              hzj ⟨m + 1, hm⟩ (by intro heq; have := congrArg Fin.val heq; dsimp at this; omega)]
        exact hstep r (Nat.lt_of_succ_lt hr) le_rfl
      simp only [composeEndos, hzi, hcomp]
    · rintro ⟨y, hy, rfl⟩
      refine ⟨unpackBlocks y ⟨r + 1, hr⟩, y, ⟨?_, hy⟩, rfl⟩
      rw [mem_res_iff_infoLE]
      intro b
      simp only [unpackBlocks_apply]
      exact mem_res_iff_infoLE.mp hy (finProdFinEquiv (⟨r + 1, hr⟩, b))

/-! ### Corollary 21 & Prefix State-Vector Invariant -/

/-- **Corollary 21 (Hazard-Free Matrix-Vector Evaluation)**: For nonempty `J` and `S' ⊆ S` with
`|S'| ≤ 2^k`, and functions `f_j : S → T` (`j ∈ J`),
`((*_{j ∈ J} M_{f_j}) ·_u (*_{s ∈ S'} e^(s)))_A = (*_{(j, s) ∈ J × S'} e^(f_j(s)))_A`.
Note that the paper's stated bound `|J| * |S'| ≤ k` (typo for `2^k`) is not needed: `|S'| ≤ 2^k`
alone suffices via Theorem 11 with column `{()}` of size `1`. -/
theorem corollary_21 {ι S T : Type*} [Fintype S] [DecidableEq S] [DecidableEq T]
    {k : ℕ} {J : Finset ι} {S' : Finset S} (hJ : J.Nonempty) (hS' : S'.Nonempty)
    (hS'_card : S'.card ≤ 2 ^ k) (f : ι → S → T) (A : BoundedPowerset T (2 ^ k)) :
    kleeneMatMulGen
      (superposeMatGen J (fun j ↦ universalMatrix (2 ^ k) (f j)))
      (superposeMatGen S' (fun s ↦ stateVec (2 ^ k) s)) A () =
    superposeFamily (J ×ˢ S') (fun p ↦ Value.ofBool (stateVec (2 ^ k) (f p.1 p.2) A ())) := by
  have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  let pt : BoundedPowerset Unit (2 ^ k) := ⟨{()}, by simpa using h1⟩
  have hcol : ∀ B : BoundedPowerset S (2 ^ k),
      superposeMatGen S' (fun s ↦ stateVec (2 ^ k) s) B () =
        superposeMatGen S' (fun s ↦ universalMatrix (2 ^ k) (fun _ : Unit ↦ s)) B pt := by
    intro B
    simp only [superposeMatGen_apply]
    exact superposeFamily_congr fun s _ ↦
      congrArg Value.ofBool (stateVec_eq_universalMatrix_col h1 s B)
  have hmul : kleeneMatMulGen
      (superposeMatGen J (fun j ↦ universalMatrix (2 ^ k) (f j)))
      (superposeMatGen S' (fun s ↦ stateVec (2 ^ k) s)) A () =
      kleeneMatMulGen
        (superposeMatGen J (fun j ↦ universalMatrix (2 ^ k) (f j)))
        (superposeMatGen S' (fun s ↦ universalMatrix (2 ^ k) (fun _ : Unit ↦ s))) A pt := by
    simp only [kleeneMatMulGen_apply]
    exact Finset.sup_congr rfl fun B _ ↦ by rw [hcol B]
  rw [hmul]
  have hcard : S'.card * pt.val.card ≤ 2 ^ k := by
    simpa [pt] using hS'_card
  rw [theorem_11 hJ hS' f (fun s _ ↦ s) A pt hcard]
  refine superposeFamily_congr fun p _ ↦ ?_
  exact congrArg Value.ofBool (stateVec_eq_universalMatrix_col h1 (f p.1 p.2) A).symm

/-- **Prefix State-Vector Invariant (Steps 1–3 of Theorem 27)**: For any Mealy machine `T`,
`k : ℕ`, `n ≥ 1`, and ternary input `x ∈ T^(n*ℓ)` with `unknownCount x ≤ k`, multiplying the
`r`-th prefix matrix product `(M_{t_{x_r}} ·_u ... ·_u M_{t_{x_0}})` with `e^(s₀)` produces the
exact superposition `*_{y ∈ res x} e^(stateAt y (r + 1))`. -/
theorem prefixMatProdGen_mul_stateVec {S : Type*} [Fintype S] [DecidableEq S]
    {k ℓ m n : ℕ} (T : MealyMachine S (Cslib.BitString ℓ) (Cslib.BitString m))
    (x : TernaryString (n * ℓ)) (hx : unknownCount x ≤ k) (r : Fin n) :
    kleeneMatMulGen
      (prefixMatProdGen
        (fun j ↦ superposeMatGen (res (unpackBlocks x j))
          (fun σ ↦ universalMatrix (2 ^ k) (fun s ↦ T.trans s σ))) r)
      ((stateVec (2 ^ k) T.s₀).map Value.ofBool) =
    superposeMatGen (res x)
      (fun y ↦ stateVec (2 ^ k) (T.stateAt (unpackBlocks y) (r.val + 1) r.isLt)) := by
  let M : Fin n → Matrix (BoundedPowerset S (2 ^ k)) (BoundedPowerset S (2 ^ k)) KleeneVal :=
    fun j ↦ superposeMatGen (res (unpackBlocks x j))
      (fun σ ↦ universalMatrix (2 ^ k) (fun s ↦ T.trans s σ))
  have he0 : (stateVec (2 ^ k) T.s₀).map Value.ofBool =
      superposeMatGen ({T.s₀} : Finset S) (fun s ↦ stateVec (2 ^ k) s) := by
    ext A u
    cases u
    simp only [Matrix.map_apply, superposeMatGen_apply, superposeFamily_singleton]
  rcases r with ⟨r, hr⟩
  induction r with
  | zero =>
    ext A u
    cases u
    rw [prefixMatProdGen_zero, he0]
    have h1 : ({T.s₀} : Finset S).card ≤ 2 ^ k := by simpa using Nat.one_le_two_pow (n := k)
    rw [corollary_21 (res_nonempty (unpackBlocks x ⟨0, hr⟩)) (Finset.singleton_nonempty T.s₀) h1
      (fun σ s ↦ T.trans s σ) A]
    rw [superposeMatGen_apply]
    apply superposeFamily_eq_of_image_eq
      ((res_nonempty (unpackBlocks x ⟨0, hr⟩)).product (Finset.singleton_nonempty T.s₀))
      (res_nonempty x)
    ext v
    simp only [Finset.mem_image, Finset.mem_product, Finset.mem_singleton, Prod.exists]
    constructor
    · rintro ⟨σ, s, ⟨hσ, rfl⟩, rfl⟩
      obtain ⟨y₀, hy₀⟩ := res_nonempty x
      obtain ⟨z, hz, hzi, _⟩ := res_block_independent x ⟨0, hr⟩ hy₀ hσ
      exact ⟨z, hz, by simp [hzi]⟩
    · rintro ⟨y, hy, rfl⟩
      refine ⟨unpackBlocks y ⟨0, hr⟩, T.s₀, ⟨?_, rfl⟩, by simp⟩
      rw [mem_res_iff_infoLE]
      intro b
      simp only [unpackBlocks_apply]
      exact mem_res_iff_infoLE.mp hy (finProdFinEquiv (⟨0, hr⟩, b))
  | succ r ih =>
    ext A u
    cases u
    rw [prefixMatProdGen_succ, kleeneMatMulGen_assoc, ih (Nat.lt_of_succ_lt hr)]
    let S' : Finset S :=
      (res x).image (fun y ↦ T.stateAt (unpackBlocks y) (r + 1) (Nat.lt_of_succ_lt hr))
    have hS'_ne : S'.Nonempty := (res_nonempty x).image _
    have hS'_card : S'.card ≤ 2 ^ k := by
      calc S'.card
          ≤ (res x).card := Finset.card_image_le
        _ = 2 ^ unknownCount x := card_res x
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hx
    have hvec : superposeMatGen (res x)
        (fun y ↦ stateVec (2 ^ k) (T.stateAt (unpackBlocks y) (r + 1) (Nat.lt_of_succ_lt hr))) =
        superposeMatGen S' (fun s ↦ stateVec (2 ^ k) s) := by
      ext B u'
      cases u'
      simp only [superposeMatGen_apply, S', superposeFamily_image (res_nonempty x)]
    rw [hvec]
    rw [corollary_21 (res_nonempty (unpackBlocks x ⟨r + 1, hr⟩)) hS'_ne hS'_card
      (fun σ s ↦ T.trans s σ) A]
    rw [superposeMatGen_apply]
    apply superposeFamily_eq_of_image_eq
      ((res_nonempty (unpackBlocks x ⟨r + 1, hr⟩)).product hS'_ne) (res_nonempty x)
    ext v
    simp only [Finset.mem_image, Finset.mem_product, Prod.exists, S']
    constructor
    · rintro ⟨σ, s, ⟨hσ, ⟨y, hy, rfl⟩⟩, rfl⟩
      obtain ⟨z, hz, hzi, hzj⟩ := res_block_independent x ⟨r + 1, hr⟩ hy hσ
      refine ⟨z, hz, ?_⟩
      have hst : T.stateAt (unpackBlocks z) (r + 1) (Nat.lt_of_succ_lt hr) =
          T.stateAt (unpackBlocks y) (r + 1) (Nat.lt_of_succ_lt hr) :=
        T.stateAt_congr _ fun j hj ↦ hzj j (by
          intro heq
          have := congrArg Fin.val heq
          dsimp at this
          omega)
      rw [MealyMachine.stateAt_succ, hzi, hst]
    · rintro ⟨y, hy, rfl⟩
      refine ⟨unpackBlocks y ⟨r + 1, hr⟩,
        T.stateAt (unpackBlocks y) (r + 1) (Nat.lt_of_succ_lt hr),
        ⟨?_, ⟨y, hy, rfl⟩⟩, by simp⟩
      rw [mem_res_iff_infoLE]
      intro b
      simp only [unpackBlocks_apply]
      exact mem_res_iff_infoLE.mp hy (finProdFinEquiv (⟨r + 1, hr⟩, b))

end Papers.lipics_itcs_2022_32
