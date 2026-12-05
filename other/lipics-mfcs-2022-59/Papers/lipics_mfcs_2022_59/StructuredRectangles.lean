module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry Itsykson and Artur Riazanov,
   "Automating OBDD proofs is NP-hard", lipics-mfcs-2022-59, DOI:
   https://doi.org/10.4230/LIPIcs.MFCS.2022.59. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_mfcs_2022_59.BlockWidthGame
public import Papers.lipics_mfcs_2022_59.Prelims
public import CslibFrontier.Computability.Communication.Lifting.Density
public import CslibFrontier.Computability.Communication.Lifting.Partition
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Index-Gadget Composition and Structured Rectangles (Sections 4.1–4.2)

This module formalizes:
- **Definition 7**: The multi-party index gadget `IND_{ℓ × m}^n`, search-problem composition
  `relComposeInd`, and CNF composition `cnfComposeInd` (using binary encoding of Alice's pointers
  for `m = 2 ^ d`), together with satisfiability preservation and search-relation reduction.
- **Theorem 8**: A resolution refutation of `φ` of size `s` and block-width `b` lifts to a
  resolution refutation of `cnfComposeInd n ℓ d φ` of size at most `3 * (2 ^ d) ^ (b + 1) * s`.
- **Definitions 10, 11, 12 & Theorem 13**: Structured rectangles `IsGoodRect` over `IND_m^n`
  satisfying row-structure, partitionability, and largeness unconditionally via
  `Cslib.Communication.Lifting.{IsDense, exists_forall_eq_of_isDense, exists_dense_agreeOn}`.
-/

public section

namespace Papers.lipics_mfcs_2022_59

open Cslib.Logic.PL Cslib.Communication.Lifting Finset

/-! ### Part 1: Definition 7 (Index Gadget Composition) -/

section IndexComposition

/-- The `ℓ + 1` player input types for `IND_{ℓ × 2^d}^n`: player `0` (Alice) holds `n` pointers
in `Fin (2 ^ d)`; each player `t + 1` (Bob `t`) holds an `n × 2 ^ d` Boolean table. -/
@[expose] def indPlayer (n ℓ d : ℕ) : Fin (ℓ + 1) → Type :=
  Fin.cases (Fin n → Fin (2 ^ d)) (fun _ => Fin n → Fin (2 ^ d) → Bool)

/-- Extract Alice's pointer vector from a joint `(ℓ + 1)`-player input. -/
@[expose] def indAlice {n ℓ d : ℕ} (p : (i : Fin (ℓ + 1)) → indPlayer n ℓ d i) :
    Fin n → Fin (2 ^ d) :=
  p 0

/-- Extract Bob `t`'s Boolean table from a joint `(ℓ + 1)`-player input. -/
@[expose] def indBob {n ℓ d : ℕ} (p : (i : Fin (ℓ + 1)) → indPlayer n ℓ d i) (t : Fin ℓ) :
    Fin n → Fin (2 ^ d) → Bool :=
  p t.succ

/-- Evaluate the `IND_{ℓ × 2^d}^n` gadget on `(x, y_0, ..., y_{ℓ-1})`. -/
@[expose] def indEval {n ℓ d : ℕ} (p : (i : Fin (ℓ + 1)) → indPlayer n ℓ d i) :
    (Fin n × Fin ℓ) → Bool :=
  fun ⟨i, t⟩ => indBob p t i (indAlice p i)

/-- **Definition 7 (Search-problem composition)**: `R ∘ IND_{ℓ × 2^d}^n`. -/
@[expose] def relComposeInd {n ℓ d : ℕ} {𝒪 : Type*}
    (R : ((Fin n × Fin ℓ) → Bool) → 𝒪 → Prop) :
    ((i : Fin (ℓ + 1)) → indPlayer n ℓ d i) → 𝒪 → Prop :=
  fun p o => R (indEval p) o
theorem relComposeInd_iff {n ℓ d : ℕ} {𝒪 : Type*} {R : ((Fin n × Fin ℓ) → Bool) → 𝒪 → Prop}
    {p : (i : Fin (ℓ + 1)) → indPlayer n ℓ d i} {o : 𝒪} : relComposeInd R p o ↔ R (indEval p) o :=
  Iff.rfl

/-- Variable index for bit `j < d` of Alice's pointer `x_i` (`i < n`). -/
@[expose] def varAlice (d i j : ℕ) : ℕ := i * d + j
theorem varAlice_eq (d i j : ℕ) : varAlice d i j = i * d + j := rfl

/-- Variable index for Bob `t`'s bit `y_{t, i, a}` (`t < ℓ`, `i < n`, `a < 2 ^ d`). -/
@[expose] def varBob (n d t i a : ℕ) : ℕ :=
  n * d + t * (n * 2 ^ d) + i * 2 ^ d + a
theorem varBob_eq (n d t i a : ℕ) : varBob n d t i a = n * d + t * (n * 2 ^ d) + i * 2 ^ d + a :=
  rfl

/-- Total number of propositional variables in `cnfComposeInd n ℓ d φ`. -/
@[expose] def indNumVars (n ℓ d : ℕ) : ℕ := n * d + ℓ * (n * 2 ^ d)
theorem indNumVars_eq (n ℓ d : ℕ) : indNumVars n ℓ d = n * d + ℓ * (n * 2 ^ d) := rfl

theorem varAlice_lt_indNumVars {n ℓ d i j : ℕ} (hi : i < n) (hj : j < d) :
    varAlice d i j < indNumVars n ℓ d := by
  unfold varAlice indNumVars
  have h1 : (i + 1) * d ≤ n * d := Nat.mul_le_mul_right d hi
  rw [Nat.succ_mul] at h1
  omega

theorem varBob_lt_indNumVars {n ℓ d t i a : ℕ} (ht : t < ℓ) (hi : i < n) (ha : a < 2 ^ d) :
    varBob n d t i a < indNumVars n ℓ d := by
  unfold varBob indNumVars
  have h1 : (i + 1) * 2 ^ d ≤ n * 2 ^ d := Nat.mul_le_mul_right _ hi
  rw [Nat.succ_mul] at h1
  have h2 : (t + 1) * (n * 2 ^ d) ≤ ℓ * (n * 2 ^ d) := Nat.mul_le_mul_right _ ht
  rw [Nat.succ_mul] at h2
  omega

/-- Decode a `d`-bit little-endian natural number `< 2 ^ d` from a Boolean assignment starting
at `base`. -/
@[expose] def readBits (α : ℕ → Bool) (base : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => readBits α base k + if α (base + k) then 2 ^ k else 0

theorem readBits_lt (α : ℕ → Bool) (base : ℕ) : ∀ k, readBits α base k < 2 ^ k
  | 0 => by simp [readBits]
  | k + 1 => by
    have ih := readBits_lt α base k
    simp only [readBits, pow_succ, mul_two]
    cases α (base + k) <;> simp <;> omega

theorem testBit_readBits (α : ℕ → Bool) (base : ℕ) :
    ∀ k j, j < k → Nat.testBit (readBits α base k) j = α (base + j)
  | 0, _, hj => (Nat.not_lt_zero _ hj).elim
  | k + 1, j, hj => by
    simp only [readBits]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hlt | rfl
    · cases hα : α (base + k)
      · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        exact testBit_readBits α base k j hlt
      · simp only [↓reduceIte]
        have hsplit : 2 ^ k = 2 ^ j * 2 ^ (k - j) := by rw [← pow_add]; congr 1; omega
        have heven : 2 ^ (k - j) = 2 * 2 ^ (k - j - 1) := by
          rw [← pow_succ']; congr 1; omega
        rw [Nat.testBit_eq_decide_div_mod_eq, hsplit,
          Nat.add_mul_div_left _ _ (Nat.two_pow_pos j), heven, Nat.add_mul_mod_self_left,
          ← Nat.testBit_eq_decide_div_mod_eq]
        exact testBit_readBits α base k j hlt
    · have hrb := readBits_lt α base j
      cases hα : α (base + j)
      · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        exact Nat.testBit_lt_two_pow hrb
      · simp only [↓reduceIte]
        rw [Nat.add_comm, Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hrb]; rfl

theorem eval_bitsNe_readBits_false (α : ℕ → Bool) (base k : ℕ) :
    (bitsNe base k (readBits α base k)).eval α = false :=
  (eval_bitsNe_eq_false_iff α base k (readBits α base k)).2 fun j hj =>
    (testBit_readBits α base k j hj).symm

theorem eval_bitsNe_ne_readBits_true (α : ℕ → Bool) (base k val : ℕ)
    (hval : val < 2 ^ k) (hne : readBits α base k ≠ val) :
    (bitsNe base k val).eval α = true :=
  eval_bitsNe_of_bits_eq (readBits_lt α base k) hval hne fun j hj =>
    (testBit_readBits α base k j hj).symm

/-- Construct a joint `(ℓ + 1)`-player input from Alice's vector and the `ℓ` Bob tables. -/
@[expose] def mkIndInput {n ℓ d : ℕ} (x : Fin n → Fin (2 ^ d))
    (y : Fin ℓ → Fin n → Fin (2 ^ d) → Bool) : (i : Fin (ℓ + 1)) → indPlayer n ℓ d i :=
  Fin.cases x y

@[simp] theorem indAlice_mkIndInput {n ℓ d : ℕ} (x : Fin n → Fin (2 ^ d))
    (y : Fin ℓ → Fin n → Fin (2 ^ d) → Bool) :
    indAlice (mkIndInput x y) = x := rfl

@[simp] theorem indBob_mkIndInput {n ℓ d : ℕ} (x : Fin n → Fin (2 ^ d))
    (y : Fin ℓ → Fin n → Fin (2 ^ d) → Bool) (t : Fin ℓ) :
    indBob (mkIndInput x y) t = y t := rfl

/-- Decode a Boolean assignment on `indNumVars n ℓ d` variables into a joint `(ℓ + 1)`-player
input for `IND_{ℓ × 2^d}^n`. -/
@[expose] def decodeIndInput (n ℓ d : ℕ) (α : ℕ → Bool) :
    (i : Fin (ℓ + 1)) → indPlayer n ℓ d i :=
  mkIndInput
    (fun i => ⟨readBits α (varAlice d i.val 0) d, readBits_lt α _ d⟩)
    (fun t i a => α (varBob n d t.val i.val a.val))

theorem decodeIndInput_zero (n ℓ d : ℕ) (α : ℕ → Bool) :
    decodeIndInput n ℓ d α 0 =
      fun i => ⟨readBits α (varAlice d i.val 0) d, readBits_lt α _ d⟩ := rfl

theorem decodeIndInput_succ (n ℓ d : ℕ) (α : ℕ → Bool) (t : Fin ℓ) :
    decodeIndInput n ℓ d α t.succ = fun i a => α (varBob n d t.val i.val a.val) := rfl

/-- Encode a joint `(ℓ + 1)`-player input as a Boolean assignment on `ℕ`. -/
@[expose] def encodeIndInput {n ℓ d : ℕ} (p : (i : Fin (ℓ + 1)) → indPlayer n ℓ d i) :
    ℕ → Bool :=
  fun v =>
    if v < n * d then
      if d = 0 then false
      else
        let i := v / d
        let j := v % d
        if hi : i < n then Nat.testBit (indAlice p ⟨i, hi⟩).val j else false
    else
      let off := v - n * d
      if n * 2 ^ d = 0 then false
      else
        let t := off / (n * 2 ^ d)
        let rem := off % (n * 2 ^ d)
        let i := rem / 2 ^ d
        let a := rem % 2 ^ d
        if ht : t < ℓ then
          if hi : i < n then
            if ha : a < 2 ^ d then indBob p ⟨t, ht⟩ ⟨i, hi⟩ ⟨a, ha⟩ else false
          else false
        else false
theorem encodeIndInput_of_ge_indNumVars {n ℓ d v : ℕ}
    (p : (i : Fin (ℓ + 1)) → indPlayer n ℓ d i) (hv : indNumVars n ℓ d ≤ v) :
    encodeIndInput p v = false := by
  unfold encodeIndInput; unfold indNumVars at hv
  have h1 : ¬ v < n * d := by omega
  simp only [h1, ↓reduceIte]; split_ifs with h0 ht <;> try rfl
  exact absurd ((Nat.div_lt_iff_lt_mul (Nat.pos_of_ne_zero h0)).1 ht) (by omega)

theorem encodeIndInput_varAlice {n ℓ d : ℕ} (p : (i : Fin (ℓ + 1)) → indPlayer n ℓ d i)
    {i j : ℕ} (hi : i < n) (hj : j < d) :
    encodeIndInput p (varAlice d i j) = Nat.testBit (indAlice p ⟨i, hi⟩).val j := by
  unfold encodeIndInput varAlice
  have h1 : i * d + j < n * d := by
    have := Nat.mul_le_mul_right d hi; rw [Nat.succ_mul] at this; omega
  have hd : d ≠ 0 := by omega
  have hdpos : 0 < d := by omega
  have hdiv : (i * d + j) / d = i := by
    rw [Nat.mul_comm, Nat.mul_add_div hdpos, Nat.div_eq_of_lt hj, Nat.add_zero]
  have hmod : (i * d + j) % d = j := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
  simp only [h1, ↓reduceIte, hd, hdiv, hmod, hi, ↓reduceDIte]

theorem encodeIndInput_varBob {n ℓ d : ℕ} (p : (i : Fin (ℓ + 1)) → indPlayer n ℓ d i)
    {t i a : ℕ} (ht : t < ℓ) (hi : i < n) (ha : a < 2 ^ d) :
    encodeIndInput p (varBob n d t i a) = indBob p ⟨t, ht⟩ ⟨i, hi⟩ ⟨a, ha⟩ := by
  unfold encodeIndInput varBob
  have hge : ¬ (n * d + t * (n * 2 ^ d) + i * 2 ^ d + a < n * d) := by omega
  have hpos2 : 0 < 2 ^ d := Nat.two_pow_pos d
  have hposN : 0 < n * 2 ^ d := Nat.mul_pos (by omega) hpos2
  have hnd : n * 2 ^ d ≠ 0 := by omega
  have hoff : n * d + t * (n * 2 ^ d) + i * 2 ^ d + a - n * d =
      t * (n * 2 ^ d) + (i * 2 ^ d + a) := by omega
  have hrem_lt : i * 2 ^ d + a < n * 2 ^ d := by
    have := Nat.mul_le_mul_right (2 ^ d) hi; rw [Nat.succ_mul] at this; omega
  have ht_eq : (t * (n * 2 ^ d) + (i * 2 ^ d + a)) / (n * 2 ^ d) = t := by
    rw [Nat.mul_comm, Nat.mul_add_div hposN, Nat.div_eq_of_lt hrem_lt, Nat.add_zero]
  have hrem_eq : (t * (n * 2 ^ d) + (i * 2 ^ d + a)) % (n * 2 ^ d) = i * 2 ^ d + a := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hrem_lt]
  have hi_eq : (i * 2 ^ d + a) / 2 ^ d = i := by
    rw [Nat.mul_comm, Nat.mul_add_div hpos2, Nat.div_eq_of_lt ha, Nat.add_zero]
  have ha_eq : (i * 2 ^ d + a) % 2 ^ d = a := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt ha]
  simp only [hge, ↓reduceIte, hnd, hoff, ht_eq, hrem_eq, hi_eq, ha_eq, ht, hi, ha, ↓reduceDIte]

theorem decodeIndInput_encodeIndInput {n ℓ d : ℕ}
    (p : (i : Fin (ℓ + 1)) → indPlayer n ℓ d i) :
    decodeIndInput n ℓ d (encodeIndInput p) = p := by
  funext k
  refine Fin.cases ?_ ?_ k
  · funext i
    rw [decodeIndInput_zero]
    apply Fin.ext
    apply Nat.eq_of_testBit_eq
    intro j
    by_cases hj : j < d
    · rw [testBit_readBits _ _ d j hj]
      have hvar : varAlice d i.val 0 + j = varAlice d i.val j := by unfold varAlice; omega
      rw [hvar, encodeIndInput_varAlice p i.isLt hj]; rfl
    · have hpow : 2 ^ d ≤ 2 ^ j := Nat.pow_le_pow_right (by omega) (by omega)
      change (readBits (encodeIndInput p) (varAlice d i.val 0) d).testBit j =
        ((indAlice p i).val).testBit j
      rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (readBits_lt _ _ d) hpow),
        Nat.testBit_lt_two_pow (lt_of_lt_of_le (indAlice p i).isLt hpow)]
  · intro t
    funext i a
    rw [decodeIndInput_succ]
    exact encodeIndInput_varBob p t.isLt i.isLt a.isLt

/-- Decoded Boolean assignment on `ℕ` (variables `v < n * ℓ` representing block `v / ℓ` and
offset `v % ℓ`) induced by a Boolean assignment `α` on `indNumVars n ℓ d` variables. -/
@[expose] def decodeIndAssign (n ℓ d : ℕ) (α : ℕ → Bool) : ℕ → Bool :=
  fun v => α (varBob n d (v % ℓ) (v / ℓ) (readBits α (varAlice d (v / ℓ) 0) d))

theorem decodeIndAssign_eq_indEval {n ℓ d : ℕ} (hℓ : 0 < ℓ) (α : ℕ → Bool)
    {v : ℕ} (hv : v < n * ℓ) :
    decodeIndAssign n ℓ d α v =
      indEval (decodeIndInput n ℓ d α)
        (⟨v / ℓ, Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])⟩, ⟨v % ℓ, Nat.mod_lt v hℓ⟩) := by
  rfl

/-- Recursively expand a clause `c` over all pointer values `< 2 ^ d` for the blocks in `bs`,
updating the pointer map `a : ℕ → ℕ`. -/
@[expose] def liftClauseAux (n ℓ d : ℕ) (c : Clause ℕ) : (ℕ → ℕ) → List ℕ → CNF ℕ
  | a, [] => [c.map fun l => (varBob n d (l.1 % ℓ) (l.1 / ℓ) (a (l.1 / ℓ)), l.2)]
  | a, i :: rest =>
    (List.range (2 ^ d)).flatMap fun val =>
      (liftClauseAux n ℓ d c (Function.update a i val) rest).map fun cl =>
        bitsNe (varAlice d i 0) d val ++ cl
@[simp] theorem liftClauseAux_nil (n ℓ d : ℕ) (c : Clause ℕ) (a : ℕ → ℕ) :
    liftClauseAux n ℓ d c a [] =
      [c.map fun l => (varBob n d (l.1 % ℓ) (l.1 / ℓ) (a (l.1 / ℓ)), l.2)] := rfl
@[simp] theorem liftClauseAux_cons (n ℓ d : ℕ) (c : Clause ℕ) (a : ℕ → ℕ) (i : ℕ) (rest : List ℕ) :
    liftClauseAux n ℓ d c a (i :: rest) = (List.range (2 ^ d)).flatMap fun val =>
      (liftClauseAux n ℓ d c (Function.update a i val) rest).map fun cl =>
        bitsNe (varAlice d i 0) d val ++ cl := rfl

/-- **Definition 7 (CNF clause lifting)**: expand clause `c` over all `2 ^ d` pointer choices for
each block touched by `c`. -/
@[expose] def liftClause (n ℓ d : ℕ) (c : Clause ℕ) : CNF ℕ :=
  liftClauseAux n ℓ d c (fun _ => 0) (c.map fun l => l.1 / ℓ).dedup
theorem liftClause_eq (n ℓ d : ℕ) (c : Clause ℕ) :
    liftClause n ℓ d c = liftClauseAux n ℓ d c (fun _ => 0) (c.map fun l => l.1 / ℓ).dedup := rfl

/-- **Definition 7 (CNF composition)**: `φ ∘ IND_{ℓ × 2^d}^n`. -/
@[expose] def cnfComposeInd (n ℓ d : ℕ) (φ : CNF ℕ) : CNF ℕ :=
  φ.flatMap (liftClause n ℓ d)
theorem cnfComposeInd_eq (n ℓ d : ℕ) (φ : CNF ℕ) :
    cnfComposeInd n ℓ d φ = φ.flatMap (liftClause n ℓ d) := rfl

theorem length_liftClauseAux (n ℓ d : ℕ) (c : Clause ℕ) (a : ℕ → ℕ) (bs : List ℕ) :
    (liftClauseAux n ℓ d c a bs).length = (2 ^ d) ^ bs.length := by
  induction bs generalizing a with
  | nil => simp [liftClauseAux]
  | cons i rest ih =>
    simp only [liftClauseAux, List.length_flatMap, List.length_map, ih, List.length_cons,
      pow_succ', List.map_const', List.sum_replicate, smul_eq_mul, List.length_range]

theorem length_liftClause (n ℓ d : ℕ) (c : Clause ℕ) :
    (liftClause n ℓ d c).length = (2 ^ d) ^ (clauseBlockWidth (fun v => v / ℓ) c) := by
  unfold liftClause; rw [clauseBlockWidth_eq, length_liftClauseAux]
  have hcard : (c.map fun l => l.1 / ℓ).dedup.length =
      (c.map fun l => l.1 / ℓ).toFinset.card := by
    rw [← List.toFinset_card_of_nodup (List.nodup_dedup _), List.toFinset_dedup]
  rw [hcard]

theorem clause_eval_append_ind (α : ℕ → Bool) (c₁ c₂ : Clause ℕ) :
    (c₁ ++ c₂).eval α = (c₁.eval α || c₂.eval α) := by
  induction c₁ with
  | nil => simp [Clause.eval]
  | cons l ls _ => simp [Clause.eval, Bool.or_assoc]

theorem eval_liftClauseAux (n ℓ d : ℕ) (c : Clause ℕ) (α : ℕ → Bool) :
    ∀ (bs : List ℕ) (a : ℕ → ℕ),
      (liftClauseAux n ℓ d c a bs).eval α =
        c.eval (fun v =>
          α (varBob n d (v % ℓ) (v / ℓ)
            (if v / ℓ ∈ bs then readBits α (varAlice d (v / ℓ) 0) d else a (v / ℓ)))) := by
  intro bs
  induction bs with
  | nil =>
    intro a
    simp only [liftClauseAux, CNF.eval, List.all_cons, List.all_nil, Bool.and_true,
      List.not_mem_nil, ↓reduceIte]
    induction c with
    | nil => rfl
    | cons l ls ih => simp only [List.map_cons, Clause.eval_cons, Literal.eval, ih]
  | cons i rest ih =>
    intro a
    rw [Bool.eq_iff_iff]
    rw [CNF.eval_eq_true_iff]
    constructor
    · intro hall
      set ri := readBits α (varAlice d i 0) d
      have hri_lt : ri < 2 ^ d := readBits_lt α _ d
      have hrest : (liftClauseAux n ℓ d c (Function.update a i ri) rest).eval α = true := by
        rw [CNF.eval_eq_true_iff]
        intro cl hcl
        have hmem : bitsNe (varAlice d i 0) d ri ++ cl ∈ liftClauseAux n ℓ d c a (i :: rest) := by
          simp only [liftClauseAux, List.mem_flatMap, List.mem_range, List.mem_map]
          exact ⟨ri, hri_lt, cl, hcl, rfl⟩
        have hev := hall _ hmem
        rw [clause_eval_append_ind, eval_bitsNe_readBits_false, Bool.false_or] at hev
        exact hev
      rw [ih (Function.update a i ri)] at hrest
      convert hrest using 2
      funext v
      congr 1
      by_cases hmem : v / ℓ ∈ rest
      · simp [hmem]
      · by_cases hvi : v / ℓ = i
        · simp [hvi, ri]
        · simp [hmem, hvi]
    · intro hc cl hcl
      simp only [liftClauseAux, List.mem_flatMap, List.mem_range, List.mem_map] at hcl
      obtain ⟨val, hval, cl', hcl', rfl⟩ := hcl
      rw [clause_eval_append_ind]
      set ri := readBits α (varAlice d i 0) d
      by_cases heq : ri = val
      · rw [Bool.or_eq_true]; right
        have hrest : (liftClauseAux n ℓ d c (Function.update a i val) rest).eval α = true := by
          rw [ih (Function.update a i val)]
          convert hc using 2
          funext v
          congr 1
          by_cases hmem : v / ℓ ∈ rest
          · simp [hmem]
          · by_cases hvi : v / ℓ = i
            · simp [hvi, ← heq, ri]
            · simp [hmem, hvi]
        exact (CNF.eval_eq_true_iff α _).1 hrest cl' hcl'
      · rw [Bool.or_eq_true]; left
        exact eval_bitsNe_ne_readBits_true α (varAlice d i 0) d val hval heq

private theorem clause_eval_congr {α β : ℕ → Bool} {c : Clause ℕ}
    (h : ∀ l ∈ c, α l.1 = β l.1) : c.eval α = c.eval β := by
  induction c with
  | nil => rfl
  | cons l ls ih =>
    simp only [Clause.eval_cons, Literal.eval, h l List.mem_cons_self]
    congr 1
    exact ih fun l' hl' => h l' (List.mem_cons_of_mem _ hl')

theorem eval_liftClause (n ℓ d : ℕ) (c : Clause ℕ) (α : ℕ → Bool) :
    (liftClause n ℓ d c).eval α = c.eval (decodeIndAssign n ℓ d α) := by
  unfold liftClause
  rw [eval_liftClauseAux]
  exact clause_eval_congr fun l hl => by
    have hmem : l.1 / ℓ ∈ (c.map fun l => l.1 / ℓ).dedup :=
      List.mem_dedup.2 (List.mem_map.2 ⟨l, hl, rfl⟩)
    simp [hmem, decodeIndAssign]

theorem eval_cnfComposeInd (n ℓ d : ℕ) (φ : CNF ℕ) (α : ℕ → Bool) :
    (cnfComposeInd n ℓ d φ).eval α = φ.eval (decodeIndAssign n ℓ d α) := by
  rw [Bool.eq_iff_iff, CNF.eval_eq_true_iff, CNF.eval_eq_true_iff]
  constructor
  · intro hall c hc
    rw [← eval_liftClause n ℓ d c α, CNF.eval_eq_true_iff]
    intro cl hcl
    exact hall cl (List.mem_flatMap.2 ⟨c, hc, hcl⟩)
  · intro hall cl hcl
    obtain ⟨c, hc, hcl'⟩ := List.mem_flatMap.1 hcl
    have hlc := eval_liftClause n ℓ d c α
    rw [hall c hc] at hlc
    exact (CNF.eval_eq_true_iff α _).1 hlc cl hcl'

theorem vars_cnfComposeInd_lt {n ℓ d : ℕ} (hℓ : 0 < ℓ) {φ : CNF ℕ}
    (hvars : ∀ c ∈ φ, ∀ l ∈ c, l.1 < n * ℓ) :
    ∀ cl ∈ cnfComposeInd n ℓ d φ, ∀ l ∈ cl, l.1 < indNumVars n ℓ d := by
  have haux : ∀ (c : Clause ℕ), (∀ l ∈ c, l.1 < n * ℓ) →
      ∀ (bs : List ℕ) (a : ℕ → ℕ),
      (∀ i ∈ bs, i < n) → (∀ i, i ∉ bs → a i < 2 ^ d) →
      ∀ cl ∈ liftClauseAux n ℓ d c a bs, ∀ l ∈ cl, l.1 < indNumVars n ℓ d := by
    intro c hc bs
    induction bs with
    | nil =>
      intro a _ ha cl hcl l hl
      simp only [liftClauseAux, List.mem_singleton] at hcl; subst hcl
      obtain ⟨lit, hlit, rfl⟩ := List.mem_map.1 hl
      have hdiv : lit.1 / ℓ < n :=
        Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hc lit hlit)
      exact varBob_lt_indNumVars (Nat.mod_lt _ hℓ) hdiv (ha _ (List.not_mem_nil))
    | cons i rest ih =>
      intro a hbs ha cl hcl l hl
      simp only [liftClauseAux, List.mem_flatMap, List.mem_range, List.mem_map] at hcl
      obtain ⟨val, hval, cl', hcl', rfl⟩ := hcl
      rcases List.mem_append.1 hl with hb | hr
      · obtain ⟨j, hj, rfl⟩ := mem_bitsNe_iff.1 hb
        have hvar : varAlice d i 0 + j = varAlice d i j := by unfold varAlice; omega
        rw [hvar]
        exact varAlice_lt_indNumVars (hbs i List.mem_cons_self) hj
      · refine ih (Function.update a i val)
          (fun b hb => hbs b (List.mem_cons_of_mem _ hb)) (fun b hb => ?_) cl' hcl' l hr
        by_cases hbi : b = i
        · subst hbi; simp [hval]
        · rw [Function.update_of_ne hbi]
          exact ha b (by simp [hbi, hb])
  intro cl hcl l hl
  obtain ⟨c, hc, hcl'⟩ := List.mem_flatMap.1 hcl
  unfold liftClause at hcl'
  exact haux c (hvars c hc) (c.map fun l => l.1 / ℓ).dedup (fun _ => 0)
    (fun i hi => by
      obtain ⟨lit, hlit, rfl⟩ := List.mem_map.1 (List.mem_dedup.1 hi)
      exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hvars c hc lit hlit))
    (fun _ _ => Nat.two_pow_pos d) cl hcl' l hl

/-- Satisfiability equivalence for `cnfComposeInd`: `φ ∘ IND` is satisfiable iff `φ` is. -/
theorem satisfiable_cnfComposeInd_iff {n ℓ d : ℕ} (hℓ : 0 < ℓ) {φ : CNF ℕ}
    (hvars : ∀ c ∈ φ, ∀ l ∈ c, l.1 < n * ℓ) :
    (cnfComposeInd n ℓ d φ).Satisfiable ↔ φ.Satisfiable := by
  constructor
  · rintro ⟨α, hα⟩
    rw [eval_cnfComposeInd] at hα
    exact ⟨decodeIndAssign n ℓ d α, hα⟩
  · rintro ⟨β, hβ⟩
    let p : (i : Fin (ℓ + 1)) → indPlayer n ℓ d i :=
      mkIndInput (fun _ => ⟨0, Nat.two_pow_pos d⟩) (fun t i _ => β (i.val * ℓ + t.val))
    refine ⟨encodeIndInput p, ?_⟩
    rw [eval_cnfComposeInd, CNF.eval_eq_true_iff]
    intro c hc
    have hcb := (CNF.eval_eq_true_iff β φ).1 hβ c hc
    rw [clause_eval_congr fun l hl => ?_]
    · exact hcb
    · have hlv : l.1 < n * ℓ := hvars c hc l hl
      rw [decodeIndAssign_eq_indEval hℓ (encodeIndInput p) hlv, decodeIndInput_encodeIndInput]
      simp only [indEval, p, indBob_mkIndInput, indAlice_mkIndInput]
      have hdiv_mod : l.1 / ℓ * ℓ + l.1 % ℓ = l.1 := by
        rw [Nat.mul_comm]; exact Nat.div_add_mod l.1 ℓ
      rw [hdiv_mod]

/-- A `BoxDag` solving `searchRel (cnfComposeInd n ℓ d φ)` over the `(ℓ + 1)`-player partition
immediately yields a `BoxDag` of the same size solving `relComposeInd (searchRel φ')`, where `φ'`
is `φ` viewed over `Fin n × Fin ℓ`. -/
noncomputable def boxDag_of_cnfComposeInd {n ℓ d : ℕ} (hℓ : 0 < ℓ) {φ : CNF ℕ}
    (hvars : ∀ c ∈ φ, ∀ l ∈ c, l.1 < n * ℓ)
    (D : BoxDag (indPlayer n ℓ d) (Clause ℕ)
      (fun p cl => searchRel (cnfComposeInd n ℓ d φ) (encodeIndInput p) cl)) :
    BoxDag (indPlayer n ℓ d) (Clause ℕ)
      (relComposeInd fun z c =>
        c ∈ φ ∧ c.eval (fun v =>
          if hv : v < n * ℓ then
            z (⟨v / ℓ, Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])⟩, ⟨v % ℓ, Nat.mod_lt v hℓ⟩)
          else false) = false) := by
  classical
  let mapOut : Clause ℕ → Clause ℕ := fun cl =>
    if h : ∃ c ∈ φ, cl ∈ liftClause n ℓ d c then h.choose else []
  refine
    { size := D.size
      root := D.root
      label := D.label
      label_mem := D.label_mem
      root_eq := D.root_eq
      step := fun u =>
        match D.step u with
        | .inl cl => .inl (mapOut cl)
        | .inr vw => .inr vw
      leaf_ok := fun u c hstep p hp => ?_
      inner_ok := fun u v w hstep => ?_ }
  · cases hs : D.step u with
    | inr vw => rw [hs] at hstep; cases hstep
    | inl cl =>
      rw [hs] at hstep
      have hc_eq : mapOut cl = c := Sum.inl.inj hstep
      subst hc_eq
      have hsr := D.leaf_ok u cl hs p hp
      obtain ⟨hcl_mem, hcl_false⟩ := hsr
      have hex : ∃ c₀ ∈ φ, cl ∈ liftClause n ℓ d c₀ := List.mem_flatMap.1 hcl_mem
      have hmap : mapOut cl = hex.choose := by simp [mapOut, hex]
      rw [hmap]
      obtain ⟨hc0_mem, hcl_in⟩ := hex.choose_spec
      refine ⟨hc0_mem, ?_⟩
      have hlc_false : (liftClause n ℓ d hex.choose).eval (encodeIndInput p) = false := by
        rw [Bool.eq_false_iff]
        intro htrue
        have := (CNF.eval_eq_true_iff _ _).1 htrue cl hcl_in
        rw [this] at hcl_false; exact Bool.noConfusion hcl_false
      rw [eval_liftClause] at hlc_false
      rw [← hlc_false]
      exact clause_eval_congr fun l hl => by
        have hlv : l.1 < n * ℓ := hvars _ hc0_mem l hl
        simp only [hlv, ↓reduceDIte]
        rw [decodeIndAssign_eq_indEval hℓ (encodeIndInput p) hlv, decodeIndInput_encodeIndInput]
  · cases hs : D.step u with
    | inl cl => rw [hs] at hstep; cases hstep
    | inr vw =>
      rw [hs] at hstep
      have heq : vw = (v, w) := Sum.inr.inj hstep
      subst heq
      exact D.inner_ok u v w hs

@[simp] theorem boxDag_of_cnfComposeInd_size {n ℓ d : ℕ} (hℓ : 0 < ℓ) {φ : CNF ℕ}
    (hvars : ∀ c ∈ φ, ∀ l ∈ c, l.1 < n * ℓ)
    (D : BoxDag (indPlayer n ℓ d) (Clause ℕ)
      (fun p cl => searchRel (cnfComposeInd n ℓ d φ) (encodeIndInput p) cl)) :
    (boxDag_of_cnfComposeInd hℓ hvars D).size = D.size := by
  unfold boxDag_of_cnfComposeInd; rfl

end IndexComposition

/-! ### Part 2: Theorem 8 (Resolution Upper Bound under `IND` Composition) -/

section Theorem8

/-- The single lifted clause for `c` under pointer assignment `f : ℕ → ℕ`. -/
@[expose] def singleLift (n ℓ d : ℕ) (c : Clause ℕ) (f : ℕ → ℕ) : Clause ℕ :=
  ((c.map fun l => l.1 / ℓ).dedup.flatMap fun i => bitsNe (varAlice d i 0) d (f i)) ++
    c.map fun l => (varBob n d (l.1 % ℓ) (l.1 / ℓ) (f (l.1 / ℓ)), l.2)

theorem singleLift_mem_liftClause (n ℓ d : ℕ) (c : Clause ℕ) (f : ℕ → ℕ)
    (hf : ∀ i, f i < 2 ^ d) :
    singleLift n ℓ d c f ∈ liftClause n ℓ d c := by
  unfold singleLift liftClause
  have haux : ∀ (bs : List ℕ) (a : ℕ → ℕ), bs.Nodup →
      (∀ l ∈ c, l.1 / ℓ ∈ bs ∨ a (l.1 / ℓ) = f (l.1 / ℓ)) →
      (bs.flatMap fun i => bitsNe (varAlice d i 0) d (f i)) ++
        c.map (fun l => (varBob n d (l.1 % ℓ) (l.1 / ℓ) (f (l.1 / ℓ)), l.2)) ∈
      liftClauseAux n ℓ d c a bs := by
    intro bs
    induction bs with
    | nil =>
      intro a _ ha
      simp only [liftClauseAux, List.flatMap_nil, List.nil_append, List.mem_singleton]
      refine List.map_congr_left fun l hl => ?_
      rcases ha l hl with hnil | heq
      · exact (List.not_mem_nil hnil).elim
      · rw [heq]
    | cons i rest ih =>
      intro a hnd ha
      rw [List.nodup_cons] at hnd
      simp only [liftClauseAux, List.mem_flatMap, List.mem_range, List.mem_map]
      refine ⟨f i, hf i,
        (rest.flatMap fun j => bitsNe (varAlice d j 0) d (f j)) ++
          c.map (fun l => (varBob n d (l.1 % ℓ) (l.1 / ℓ) (f (l.1 / ℓ)), l.2)),
        ?_, by simp [List.flatMap_cons, List.append_assoc]⟩
      refine ih (Function.update a i (f i)) hnd.2 fun l hl => ?_
      rcases ha l hl with hmem | heq
      · rcases List.mem_cons.1 hmem with hli | hlr
        · right; rw [hli]; simp
        · exact Or.inl hlr
      · by_cases hli : l.1 / ℓ = i
        · right; rw [hli]; simp
        · right; rw [Function.update_of_ne hli]; exact heq
  exact haux _ (fun _ => 0) (List.nodup_dedup _) fun l hl =>
    Or.inl (List.mem_dedup.2 (List.mem_map.2 ⟨l, hl, rfl⟩))

private theorem singleLift_congr {n ℓ d : ℕ} {c : Clause ℕ} {f g : ℕ → ℕ}
    (h : ∀ l ∈ c, f (l.1 / ℓ) = g (l.1 / ℓ)) :
    singleLift n ℓ d c f = singleLift n ℓ d c g := by
  unfold singleLift
  congr 1
  · refine List.flatMap_congr fun i hi => ?_
    obtain ⟨l, hl, rfl⟩ := List.mem_map.1 (List.mem_dedup.1 hi)
    rw [h l hl]
  · refine List.map_congr_left fun l hl => ?_
    rw [h l hl]

/-- Enumerate all `f : ℕ → ℕ` supported on `bs` with values `< 2 ^ d`. -/
private def enumMaps (d : ℕ) : List ℕ → List (ℕ → ℕ)
  | [] => [fun _ => 0]
  | i :: rest =>
    (List.range (2 ^ d)).flatMap fun val =>
      (enumMaps d rest).map fun f => Function.update f i val

private theorem length_enumMaps (d : ℕ) : ∀ bs, (enumMaps d bs).length = (2 ^ d) ^ bs.length
  | [] => by simp [enumMaps]
  | i :: rest => by
    simp only [enumMaps, List.length_flatMap, List.length_map, length_enumMaps d rest,
      List.length_cons, pow_succ', List.map_const', List.sum_replicate, smul_eq_mul,
      List.length_range]

private theorem enumMaps_lt (d : ℕ) :
    ∀ bs, ∀ f ∈ enumMaps d bs, ∀ i, f i < 2 ^ d
  | [], f, hf, _ => by
    simp only [enumMaps, List.mem_singleton] at hf; subst hf; exact Nat.two_pow_pos d
  | j :: rest, f, hf, i => by
    simp only [enumMaps, List.mem_flatMap, List.mem_range, List.mem_map] at hf
    obtain ⟨val, hval, f', hf', rfl⟩ := hf
    by_cases hij : i = j
    · subst hij; simp [hval]
    · rw [Function.update_of_ne hij]; exact enumMaps_lt d rest f' hf' i

private theorem exists_mem_enumMaps_agree (d : ℕ) :
    ∀ (bs : List ℕ), bs.Nodup → ∀ (f : ℕ → ℕ), (∀ i ∈ bs, f i < 2 ^ d) →
      ∃ g ∈ enumMaps d bs, ∀ i ∈ bs, g i = f i
  | [], _, _, _ => ⟨fun _ => 0, by simp [enumMaps], fun _ h => (List.not_mem_nil h).elim⟩
  | j :: rest, hnd, f, hf => by
    rw [List.nodup_cons] at hnd
    obtain ⟨g, hg, hag⟩ := exists_mem_enumMaps_agree d rest hnd.2 f
      (fun i hi => hf i (List.mem_cons_of_mem _ hi))
    refine ⟨Function.update g j (f j), ?_, fun i hi => ?_⟩
    · simp only [enumMaps, List.mem_flatMap, List.mem_range, List.mem_map]
      exact ⟨f j, hf j List.mem_cons_self, g, hg, rfl⟩
    · rcases List.mem_cons.1 hi with rfl | hir
      · simp
      · have hne : i ≠ j := fun h => hnd.1 (h ▸ hir)
        rw [Function.update_of_ne hne]; exact hag i hir

/-- **Theorem 8**: If `φ` has a resolution refutation of size `s` and block-width `b` (under the
uniform block partition `v ↦ v / ℓ`), then `cnfComposeInd n ℓ d φ` has a resolution refutation
of size at most `3 * (2 ^ d) ^ (b + 1) * s`. -/
theorem theorem8_composeInd_resolution {n ℓ d s b : ℕ} {φ : CNF ℕ}
    (href : RefutableInSizeAndBlockWidth (fun v => v / ℓ) φ s b) :
    ∃ ls : List (Clause ℕ),
      (cnfComposeInd n ℓ d φ).IsProof ls ∧
      [] ∈ ls ∧
      ls.length ≤ 3 * (2 ^ d) ^ (b + 1) * s := by
  obtain ⟨ls, hp, hnil, hlen, hbw⟩ := href
  set Φ := cnfComposeInd n ℓ d φ
  set M := 2 ^ d
  have hMpos : 1 ≤ M := Nat.two_pow_pos d
  -- Induct over `hp`: maintain that for every `c ∈ ls` and every `f` bounded by `M`,
  -- `ls'` contains a subclause of `singleLift n ℓ d c f`.
  suffices hbuild : ∀ {ms : List (Clause ℕ)}, φ.IsProof ms →
      (∀ c ∈ ms, clauseBlockWidth (fun v => v / ℓ) c ≤ b) →
      ∃ ls' : List (Clause ℕ),
        Φ.IsProof ls' ∧
        ls'.length ≤ 3 * M ^ (b + 1) * ms.length ∧
        (∀ c ∈ ms, ∀ f : ℕ → ℕ, (∀ i, f i < M) →
          ∃ c' ∈ ls', ∀ l ∈ c', l ∈ singleLift n ℓ d c f) by
    obtain ⟨ls', hp', hlen', hcov⟩ := hbuild hp hbw
    obtain ⟨c', hc'm, hc'sub⟩ := hcov [] hnil (fun _ => 0) (fun _ => hMpos)
    have hc'nil : c' = [] := List.eq_nil_iff_forall_not_mem.2 fun l hl => by
      have := hc'sub l hl; simp [singleLift] at this
    subst hc'nil
    exact ⟨ls', hp', hc'm, hlen'.trans (Nat.mul_le_mul_left _ hlen)⟩
  intro ms hms
  induction hms with
  | nil =>
    intro _
    exact ⟨[], CNF.IsProof.nil, by simp, fun _ hc => (List.not_mem_nil hc).elim⟩
  | @mem ms c _ hc ih =>
    intro hbw'
    obtain ⟨ls₁, hp₁, hlen₁, hcov₁⟩ := ih fun e he => hbw' e (List.mem_cons_of_mem _ he)
    have hbwc : (c.map fun l => l.1 / ℓ).dedup.length ≤ b := by
      have hcard : (c.map fun l => l.1 / ℓ).dedup.length =
          (c.map fun l => l.1 / ℓ).toFinset.card := by
        rw [← List.toFinset_card_of_nodup (List.nodup_dedup _), List.toFinset_dedup]
      rw [hcard]; exact hbw' c List.mem_cons_self
    -- Add all `liftClause n ℓ d c` axioms to `ls₁`
    have hadd : ∀ (axs : List (Clause ℕ)), (∀ a ∈ axs, a ∈ Φ) →
        ∀ ls0, Φ.IsProof ls0 →
        ∃ ls2, Φ.IsProof ls2 ∧ (∀ e ∈ ls0, e ∈ ls2) ∧ (∀ a ∈ axs, a ∈ ls2) ∧
          ls2.length ≤ ls0.length + axs.length := by
      intro axs
      induction axs with
      | nil =>
        intro _ ls0 hp0
        exact ⟨ls0, hp0, fun _ h => h, fun _ h => (List.not_mem_nil h).elim, by simp⟩
      | cons a rest iha =>
        intro hax ls0 hp0
        obtain ⟨ls2, hp2, hs0, hr, hl2⟩ :=
          iha (fun x hx => hax x (List.mem_cons_of_mem _ hx)) ls0 hp0
        refine ⟨a :: ls2, CNF.IsProof.mem hp2 (hax a List.mem_cons_self),
          fun e he => List.mem_cons_of_mem _ (hs0 e he),
          fun x hx => by
            rcases List.mem_cons.1 hx with rfl | hxr
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (hr x hxr),
          by simp; omega⟩
    obtain ⟨ls₂, hp₂, hsub₂, hax₂, hlen₂⟩ :=
      hadd (liftClause n ℓ d c) (fun a ha => List.mem_flatMap.2 ⟨c, hc, ha⟩) ls₁ hp₁
    refine ⟨ls₂, hp₂, ?_, fun e he f hf => ?_⟩
    · have hlc_len : (liftClause n ℓ d c).length ≤ M ^ b := by
        rw [length_liftClause]; exact Nat.pow_le_pow_right hMpos (hbw' c List.mem_cons_self)
      have hpow : M ^ b ≤ 3 * M ^ (b + 1) := by
        have : M ^ b ≤ M ^ (b + 1) := Nat.pow_le_pow_right hMpos (Nat.le_succ b)
        omega
      simp only [List.length_cons, Nat.mul_succ]; omega
    · rcases List.mem_cons.1 he with rfl | hem
      · exact ⟨singleLift n ℓ d e f, hax₂ _ (singleLift_mem_liftClause n ℓ d e f hf), fun _ h => h⟩
      · obtain ⟨c', hc'm, hc's⟩ := hcov₁ e hem f hf
        exact ⟨c', hsub₂ c' hc'm, hc's⟩
  | @resolvent ms c₁ c₂ v _ h₁ h₂ _ _ ih =>
    intro hbw'
    obtain ⟨ls₁, hp₁, hlen₁, hcov₁⟩ := ih fun e he => hbw' e (List.mem_cons_of_mem _ he)
    set r := c₁.resolvent c₂ v
    set bs := (r.map fun l => l.1 / ℓ).dedup
    have hbs_le : bs.length ≤ b := by
      have hcard : bs.length = (r.map fun l => l.1 / ℓ).toFinset.card := by
        rw [← List.toFinset_card_of_nodup (List.nodup_dedup _), List.toFinset_dedup]
      rw [hcard]; exact hbw' r List.mem_cons_self
    set i₀ := v / ℓ
    set t₀ := v % ℓ
    -- Helper: given `f` with `∀ i, f i < M`, derive a subclause of `singleLift n ℓ d r f`
    -- in `≤ 3 * M` steps
    have hderive_one : ∀ (f : ℕ → ℕ), (∀ i, f i < M) →
        ∀ (ls0 : List (Clause ℕ)), Φ.IsProof ls0 → (∀ e ∈ ls₁, e ∈ ls0) →
        ∃ (ls2 : List (Clause ℕ)) (cr : Clause ℕ),
          Φ.IsProof ls2 ∧ (∀ e ∈ ls0, e ∈ ls2) ∧ ls2.length ≤ ls0.length + 3 * M ∧
          cr ∈ ls2 ∧ (∀ l ∈ cr, l ∈ singleLift n ℓ d r f) := by
      intro f hf ls0 hp0 hsub0
      -- Step for a fixed value `val < M` of block `i₀`
      have hstep_val : ∀ (val : ℕ) (_ : val < M) (lsA : List (Clause ℕ)),
          Φ.IsProof lsA → (∀ e ∈ ls₁, e ∈ lsA) →
          ∃ (lsB : List (Clause ℕ)) (cw : Clause ℕ),
            Φ.IsProof lsB ∧ (∀ e ∈ lsA, e ∈ lsB) ∧ lsB.length ≤ lsA.length + 1 ∧
            cw ∈ lsB ∧
            (∀ l ∈ cw, l ∈ bitsNe (varAlice d i₀ 0) d val ∨
              l ∈ singleLift n ℓ d r (Function.update f i₀ val)) := by
        intro val hval lsA hpA hsubA
        set fv := Function.update f i₀ val
        have hfv : ∀ i, fv i < M := fun i => by
          by_cases h : i = i₀
          · subst h; simp [fv, hval]
          · simp [fv, h, hf i]
        obtain ⟨d₁, hd₁m, hd₁s⟩ := hcov₁ c₁ h₁ fv hfv
        obtain ⟨d₂, hd₂m, hd₂s⟩ := hcov₁ c₂ h₂ fv hfv
        set pv := varBob n d t₀ i₀ val
        have hlit_sub : ∀ {c : Clause ℕ} {pol : Bool} {l : Literal ℕ},
            l ∈ singleLift n ℓ d c fv →
            (∀ lit ∈ c, lit ≠ (v, pol) → lit ∈ r) →
            l ≠ (pv, pol) →
            l ∈ bitsNe (varAlice d i₀ 0) d val ∨ l ∈ singleLift n ℓ d r fv := by
          intro c pol l hl hcr hne
          rcases List.mem_append.1 hl with hb | hm
          · obtain ⟨j, hj, hlb⟩ := List.mem_flatMap.1 hb
            obtain ⟨lit, hlit, rfl⟩ := List.mem_map.1 (List.mem_dedup.1 hj)
            by_cases hji : lit.1 / ℓ = i₀
            · left; rw [hji] at hlb; simpa [fv] using hlb
            · right; apply List.mem_append_left
              have hlitr : lit ∈ r := hcr lit hlit (fun heq => by subst heq; exact hji rfl)
              exact List.mem_flatMap.2
                ⟨lit.1 / ℓ, List.mem_dedup.2 (List.mem_map.2 ⟨lit, hlitr, rfl⟩), hlb⟩
          · obtain ⟨lit, hlit, rfl⟩ := List.mem_map.1 hm
            by_cases hlitv : lit = (v, pol)
            · exfalso; apply hne; subst hlitv; simp [pv, t₀, i₀, fv]
            · right; apply List.mem_append_right
              exact List.mem_map.2 ⟨lit, hcr lit hlit hlitv, rfl⟩
        have hcr1 : ∀ lit ∈ c₁, lit ≠ (v, true) → lit ∈ r := fun lit hl hne =>
          List.mem_append_left _ (List.mem_filter.2 ⟨hl, by simp [hne]⟩)
        have hcr2 : ∀ lit ∈ c₂, lit ≠ (v, false) → lit ∈ r := fun lit hl hne =>
          List.mem_append_right _ (List.mem_filter.2 ⟨hl, by simp [hne]⟩)
        by_cases hp1 : (pv, true) ∈ d₁
        · by_cases hp2 : (pv, false) ∈ d₂
          · refine ⟨d₁.resolvent d₂ pv :: lsA, d₁.resolvent d₂ pv,
              CNF.IsProof.resolvent pv hpA (hsubA d₁ hd₁m) (hsubA d₂ hd₂m) hp1 hp2,
              fun e he => List.mem_cons_of_mem _ he, by simp, List.mem_cons_self, fun l hl => ?_⟩
            simp only [Clause.resolvent, List.mem_append, List.mem_filter, decide_eq_true_eq,
              ne_eq] at hl
            rcases hl with ⟨hld1, hne⟩ | ⟨hld2, hne⟩
            · exact hlit_sub (hd₁s l hld1) hcr1 hne
            · exact hlit_sub (hd₂s l hld2) hcr2 hne
          · refine ⟨lsA, d₂, hpA, fun _ h => h, Nat.le_add_right _ _, hsubA d₂ hd₂m, fun l hl => ?_⟩
            exact hlit_sub (hd₂s l hl) hcr2 (fun h => hp2 (h ▸ hl))
        · refine ⟨lsA, d₁, hpA, fun _ h => h, Nat.le_add_right _ _, hsubA d₁ hd₁m, fun l hl => ?_⟩
          exact hlit_sub (hd₁s l hl) hcr1 (fun h => hp1 (h ▸ hl))
      by_cases hi₀ : i₀ ∈ bs
      · -- `i₀ ∈ bs`: a single resolution step at `val = f i₀` suffices!
        obtain ⟨lsB, cw, hpB, hsubB, hlenB, hcwm, hcws⟩ :=
          hstep_val (f i₀) (hf i₀) ls0 hp0 hsub0
        have hupd : Function.update f i₀ (f i₀) = f := Function.update_eq_self i₀ f
        rw [hupd] at hcws
        refine ⟨lsB, cw, hpB, hsubB, by omega, hcwm, fun l hl => ?_⟩
        rcases hcws l hl with hb | hs
        · exact List.mem_append_left _ (List.mem_flatMap.2 ⟨i₀, hi₀, hb⟩)
        · exact hs
      · -- `i₀ ∉ bs`: run `hstep_val` for all `val < M`, then eliminate via `resolve_bits_tree`!
        have hloop : ∀ (t : ℕ) (_ : t ≤ M),
            ∃ lsA : List (Clause ℕ),
              Φ.IsProof lsA ∧ (∀ e ∈ ls0, e ∈ lsA) ∧ lsA.length ≤ ls0.length + t ∧
              (∀ val < t, ∃ cw ∈ lsA,
                ∀ l ∈ cw, l ∈ bitsNe (varAlice d i₀ 0) d val ∨ l ∈ singleLift n ℓ d r f) := by
          intro t
          induction t with
          | zero => intro _; exact ⟨ls0, hp0, fun _ h => h, by simp, fun _ h => by omega⟩
          | succ t iht =>
            intro ht
            obtain ⟨lsA, hpA, hsubA, hlenA, hdone⟩ := iht (Nat.le_of_lt ht)
            obtain ⟨lsB, cw, hpB, hsubB, hlenB, hcwm, hcws⟩ :=
              hstep_val t ht lsA hpA (fun e he => hsubA e (hsub0 e he))
            have hcongr : singleLift n ℓ d r (Function.update f i₀ t) = singleLift n ℓ d r f := by
              refine singleLift_congr fun l hl => ?_
              have hne : l.1 / ℓ ≠ i₀ := fun heq =>
                hi₀ (List.mem_dedup.2 (List.mem_map.2 ⟨l, hl, heq⟩))
              exact Function.update_of_ne hne _ _
            rw [hcongr] at hcws
            refine ⟨lsB, hpB, fun e he => hsubB e (hsubA e he), by omega, fun val hval => ?_⟩
            rcases Nat.lt_succ_iff_lt_or_eq.1 hval with hlt | rfl
            · obtain ⟨c₀, hc₀m, hc₀s⟩ := hdone val hlt
              exact ⟨c₀, hsubB c₀ hc₀m, hc₀s⟩
            · exact ⟨cw, hcwm, hcws⟩
        obtain ⟨lsA, hpA, hsubA, hlenA, hleaves⟩ := hloop M le_rfl
        have hbw0 : ∀ (k' val' : ℕ) (c : Clause ℕ),
            (∀ l ∈ c, l ∈ bitsNe (varAlice d i₀ 0) k' val' ∨ l ∈ singleLift n ℓ d r f) →
            k' ≤ d → clauseBlockWidth (fun _ => 0) c ≤ 2 := by
          intro _ _ c _ _
          rw [clauseBlockWidth_eq]
          have hsub : (c.map fun _ => (0 : ℕ)).toFinset ⊆ ({0} : Finset ℕ) := by
            intro x hx; simp only [List.mem_toFinset, List.mem_map] at hx
            obtain ⟨_, _, rfl⟩ := hx; simp
          exact (Finset.card_le_card hsub).trans (by simp)
        obtain ⟨lsB, cr, hpB, hsubB, hlenB, _, hcrm, hcrs⟩ :=
          resolve_bits_tree (fun _ => 0) (varAlice d i₀ 0) (singleLift n ℓ d r f) d hbw0
            d le_rfl lsA hpA hleaves
        exact ⟨lsB, cr, hpB, fun e he => hsubB e (hsubA e he), by omega, hcrm, hcrs⟩
    -- Iterate `hderive_one` over all `g ∈ enumMaps d bs` (length `M ^ bs.length ≤ M ^ b`)
    have hiter : ∀ (gs : List (ℕ → ℕ)), (∀ g ∈ gs, ∀ i, g i < M) →
        ∃ ls₂ : List (Clause ℕ),
          Φ.IsProof ls₂ ∧ (∀ e ∈ ls₁, e ∈ ls₂) ∧
          ls₂.length ≤ ls₁.length + gs.length * (3 * M) ∧
          (∀ g ∈ gs, ∃ cr ∈ ls₂, ∀ l ∈ cr, l ∈ singleLift n ℓ d r g) := by
      intro gs
      induction gs with
      | nil =>
        intro _; exact ⟨ls₁, hp₁, fun _ h => h, by simp, fun _ h => (List.not_mem_nil h).elim⟩
      | cons g rest ihg =>
        intro hgs
        obtain ⟨lsA, hpA, hsubA, hlenA, hdoneA⟩ :=
          ihg fun g' hg' => hgs g' (List.mem_cons_of_mem _ hg')
        obtain ⟨lsB, cr, hpB, hsubB, hlenB, hcrm, hcrs⟩ :=
          hderive_one g (hgs g List.mem_cons_self) lsA hpA hsubA
        refine ⟨lsB, hpB, fun e he => hsubB e (hsubA e he), ?_, fun g' hg' => ?_⟩
        · have hmul3 : (rest.length + 1) * (3 * M) = rest.length * (3 * M) + 3 * M :=
            Nat.succ_mul _ _
          rw [List.length_cons, hmul3]; omega
        · rcases List.mem_cons.1 hg' with rfl | hgr
          · exact ⟨cr, hcrm, hcrs⟩
          · obtain ⟨c₀, hc₀m, hc₀s⟩ := hdoneA g' hgr
            exact ⟨c₀, hsubB c₀ hc₀m, hc₀s⟩
    obtain ⟨ls₂, hp₂, hsub₂, hlen₂, hdone₂⟩ :=
      hiter (enumMaps d bs) (enumMaps_lt d bs)
    refine ⟨ls₂, hp₂, ?_, fun e he f hf => ?_⟩
    · have hpow_le : (enumMaps d bs).length ≤ M ^ b := by
        rw [length_enumMaps]; exact Nat.pow_le_pow_right hMpos hbs_le
      have hmul : (enumMaps d bs).length * (3 * M) ≤ 3 * M ^ (b + 1) := by
        calc (enumMaps d bs).length * (3 * M)
            ≤ M ^ b * (3 * M) := Nat.mul_le_mul_right _ hpow_le
          _ = 3 * M ^ (b + 1) := by rw [pow_succ]; ring
      simp only [List.length_cons, Nat.mul_succ]; omega
    · rcases List.mem_cons.1 he with rfl | hem
      · obtain ⟨g, hgm, hag⟩ := exists_mem_enumMaps_agree d bs (List.nodup_dedup _) f
          (fun i _ => hf i)
        obtain ⟨cr, hcrm, hcrs⟩ := hdone₂ g hgm
        have hcongr : singleLift n ℓ d r g = singleLift n ℓ d r f :=
          singleLift_congr fun l hl =>
            hag (l.1 / ℓ) (List.mem_dedup.2 (List.mem_map.2 ⟨l, hl, rfl⟩))
        exact ⟨cr, hcrm, by rwa [← hcongr]⟩
      · obtain ⟨c', hc'm, hc's⟩ := hcov₁ e hem f hf
        exact ⟨c', hsub₂ c' hc'm, hc's⟩

end Theorem8

/-! ### Part 3: Definitions 10, 11, 12 & Theorem 13 (Structured Rectangles for `IND_m^n`) -/

section StructuredRectangles

/-- The fixed coordinate set of a partial assignment `ρ : PartialAssign (Fin n)`. -/
@[expose] def fixSet {n : ℕ} (ρ : PartialAssign (Fin n)) : Finset (Fin n) :=
  Finset.univ.filter fun i => (ρ i).isSome
@[simp] theorem mem_fixSet {n : ℕ} (ρ : PartialAssign (Fin n)) (i : Fin n) :
    i ∈ fixSet ρ ↔ (ρ i).isSome = true := by simp [fixSet]

/-- **Structured rectangle predicate `𝒲`** for `IND_m^n` with `m = 2 ^ (4 * q)`, density
`τ = 2 ^ (3 * q)`, and deficiency bound `D_max = 16 * n * q`. -/
@[expose] def IsGoodRect (n q : ℕ)
    (X : Finset (Fin n → Fin (2 ^ (4 * q))))
    (Y : Finset (Fin n → Fin (2 ^ (4 * q)) → Bool))
    (ρ : PartialAssign (Fin n)) : Prop :=
  X.Nonempty ∧
  Y.Nonempty ∧
  (∀ x ∈ X, ∀ y ∈ Y, ∀ i b, ρ i = some b → y i (x i) = b) ∧
  (∀ x ∈ X, ∀ x' ∈ X, ∀ i, (ρ i).isSome → x i = x' i) ∧
  IsDense ((2 : ℝ) ^ (3 * q)) (fixSet ρ)ᶜ X ∧
  (2 : ℝ) ^ (n * 2 ^ (4 * q)) ≤ (2 : ℝ) ^ (16 * n * q) * #Y

/-- Helper: pigeonhole on Bob's tables outside `F` yields a fiber fixed outside `F` with the same
deficiency bound on `F`. -/
private theorem exists_bob_fiber_fixed_outside {n m D : ℕ} (F : Finset (Fin n))
    (Y : Finset (Fin n → Fin m → Bool))
    (hY : (2 : ℝ) ^ (n * m) ≤ (2 : ℝ) ^ D * #Y) :
    ∃ Y' : Finset (Fin n → Fin m → Bool),
      Y' ⊆ Y ∧
      (∀ y ∈ Y', ∀ y' ∈ Y', ∀ i ∉ F, y i = y' i) ∧
      (2 : ℝ) ^ (#F * m) ≤ (2 : ℝ) ^ D * #Y' := by
  classical
  let Fc : Finset (Fin n) := Fᶜ
  let proj : (Fin n → Fin m → Bool) → (↥Fc → Fin m → Bool) := fun y i => y i.1
  let fiber (z : ↥Fc → Fin m → Bool) : Finset (Fin n → Fin m → Bool) :=
    Y.filter fun y => proj y = z
  have hsum : ∑ z : ↥Fc → Fin m → Bool, #(fiber z) = #Y := by
    simpa [fiber] using (Finset.card_eq_sum_card_fiberwise
      (f := proj) (s := Y) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)).symm
  have hcard_cod : Fintype.card (↥Fc → Fin m → Bool) = 2 ^ (#Fc * m) := by
    simp [Fintype.card_pi, Finset.prod_const, Fintype.card_bool, ← pow_mul, mul_comm]
  have hne_cod : (Finset.univ : Finset (↥Fc → Fin m → Bool)).Nonempty :=
    ⟨fun _ _ => false, Finset.mem_univ _⟩
  obtain ⟨z₀, _, hz₀max⟩ := Finset.exists_max_image Finset.univ (fun z => #(fiber z)) hne_cod
  have hle_sum : #Y ≤ Fintype.card (↥Fc → Fin m → Bool) * #(fiber z₀) := by
    rw [← hsum]
    calc ∑ z : ↥Fc → Fin m → Bool, #(fiber z)
        ≤ ∑ _z : ↥Fc → Fin m → Bool, #(fiber z₀) :=
          Finset.sum_le_sum fun z hz => hz₀max z hz
      _ = Fintype.card (↥Fc → Fin m → Bool) * #(fiber z₀) := by simp
  refine ⟨fiber z₀, Finset.filter_subset _ _, fun y hy y' hy' i hi => ?_, ?_⟩
  · have h1 := (Finset.mem_filter.1 hy).2
    have h2 := (Finset.mem_filter.1 hy').2
    have hhi : i ∈ Fc := Finset.mem_compl.2 hi
    have := congrFun (h1.trans h2.symm) ⟨i, hhi⟩
    simpa [proj] using this
  · have hle_real : (#Y : ℝ) ≤ (2 : ℝ) ^ (#Fc * m) * #(fiber z₀) := by
      have : (#Y : ℝ) ≤ (2 ^ (#Fc * m) * #(fiber z₀) : ℕ) := by
        exact_mod_cast (hcard_cod ▸ hle_sum)
      simpa using this
    have hnm : n * m = #F * m + #Fc * m := by
      have hcard : #F + #Fc = n := by
        simp only [Fc, Finset.card_compl, Fintype.card_fin]
        exact Nat.add_sub_of_le (by simpa using Finset.card_le_univ F)
      rw [← Nat.add_mul, hcard]
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (#Fc * m) := by positivity
    have hcomb : (2 : ℝ) ^ (#F * m) * (2 : ℝ) ^ (#Fc * m) ≤
        ((2 : ℝ) ^ D * #(fiber z₀)) * (2 : ℝ) ^ (#Fc * m) := by
      calc (2 : ℝ) ^ (#F * m) * (2 : ℝ) ^ (#Fc * m)
          = (2 : ℝ) ^ (n * m) := by rw [← pow_add, hnm]
        _ ≤ (2 : ℝ) ^ D * #Y := hY
        _ ≤ (2 : ℝ) ^ D * ((2 : ℝ) ^ (#Fc * m) * #(fiber z₀)) :=
            mul_le_mul_of_nonneg_left hle_real (by positivity)
        _ = ((2 : ℝ) ^ D * #(fiber z₀)) * (2 : ℝ) ^ (#Fc * m) := by ring
    exact le_of_mul_le_mul_right hcomb hpow_pos

/-- **Definition 10 (Row-structure)**: If `IsGoodRect n q X Y ρ` holds and
`2 ^ q ≥ 64 * c * n ^ 2` (with `1 ≤ c`, `1 ≤ n`, `4 ≤ q`), then:
1. Every `(x, y) ∈ X × Y` maps into `Cube ρ`.
2. Any subset `Xbad ⊆ X` of rows failing to have full range `Cube ρ` under `Y` satisfies
   `#Xbad * c ≤ #X`.
Taking `c = 2 * max n ℓ` yields both `≤ 2 / n` (Definition 10) and `≤ 1 / (2 * ℓ)` (Lemma 15). -/
theorem rect_row_structure {n q c : ℕ} (hn : 1 ≤ n) (hc : 1 ≤ c) (hq4 : 4 ≤ q)
    (hq : 64 * c * n ^ 2 ≤ 2 ^ q)
    {X : Finset (Fin n → Fin (2 ^ (4 * q)))}
    {Y : Finset (Fin n → Fin (2 ^ (4 * q)) → Bool)}
    {ρ : PartialAssign (Fin n)}
    (hgood : IsGoodRect n q X Y ρ) :
    (∀ x ∈ X, ∀ y ∈ Y, (fun i => y i (x i)) ∈ Cube ρ) ∧
    (∀ Xbad ⊆ X, (∀ x ∈ Xbad, ∃ β ∈ Cube ρ, ∀ y ∈ Y, ∃ i, y i (x i) ≠ β i) →
      (#Xbad : ℝ) * (c : ℝ) ≤ #X) := by
  classical
  obtain ⟨_, _, hcons, hXfix, hdense, hYdef⟩ := hgood
  refine ⟨fun x hx y hy i b hρ => hcons x hx y hy i b hρ, ?_⟩
  intro Xbad hXbad_sub hXbad_prop
  by_contra hlt
  push Not at hlt
  have hc_pos : (0 : ℝ) < c := by exact_mod_cast (by omega : 0 < c)
  have hc_ge1 : (1 : ℝ) ≤ c := by exact_mod_cast hc
  have hXbad_ne : Xbad.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    rw [hemp, Finset.card_empty, Nat.cast_zero, zero_mul] at hlt
    exact not_lt.2 (Nat.cast_nonneg _) hlt
  -- `Xbad` is `(τ / c)`-dense on `(fixSet ρ)ᶜ`
  have hXbad_dense : IsDense ((2 : ℝ) ^ (3 * q) / (c : ℝ)) (fixSet ρ)ᶜ Xbad :=
    hdense.of_subset (by positivity) hc_ge1 hXbad_sub (by linarith)
  have hXbad_fix : ∀ x ∈ Xbad, ∀ x' ∈ Xbad, ∀ i ∉ (fixSet ρ)ᶜ, x i = x' i := by
    intro x hx x' hx' i hi
    have hsome : (ρ i).isSome := by
      simp only [Finset.mem_compl, fixSet, Finset.mem_filter, Finset.mem_univ, true_and,
        not_not] at hi
      exact hi
    exact hXfix x (hXbad_sub hx) x' (hXbad_sub hx') i hsome
  -- Extract a Bob fiber fixed outside `(fixSet ρ)ᶜ`
  obtain ⟨Y', hY'sub, hY'fix, hY'def⟩ := exists_bob_fiber_fixed_outside (fixSet ρ)ᶜ Y hYdef
  -- Check the spread condition `16 * #(fixSet ρ)ᶜ * (16 * n * q + 1) ≤ 2 ^ (3 * q) / c`
  have hspread : 16 * (#((fixSet ρ)ᶜ) : ℝ) * ((16 * n * q : ℕ) + 1) ≤
      (2 : ℝ) ^ (3 * q) / (c : ℝ) := by
    rw [le_div_iff₀ hc_pos]
    have hF_le : (#((fixSet ρ)ᶜ) : ℝ) ≤ n := by
      exact_mod_cast (Finset.card_le_univ (fixSet ρ)ᶜ).trans (by simp)
    have hq_le_pow : (q : ℝ) ≤ (2 : ℝ) ^ q := by
      exact_mod_cast Nat.le_of_lt (Nat.lt_two_pow_self (n := q))
    have h2q_ge : (16 : ℝ) ≤ (2 : ℝ) ^ q := by
      have : 2 ^ 4 ≤ 2 ^ q := Nat.pow_le_pow_right (by omega) hq4
      exact_mod_cast (by omega : 16 ≤ 2 ^ q)
    have hq_real : (64 : ℝ) * c * (n : ℝ) ^ 2 ≤ (2 : ℝ) ^ q := by
      exact_mod_cast hq
    have hnq_pos : (1 : ℝ) ≤ (n : ℝ) * q := by
      have : 1 ≤ n * q := Nat.mul_pos hn (by omega)
      exact_mod_cast this
    have hpow3 : (2 : ℝ) ^ (3 * q) = (2 : ℝ) ^ q * (2 : ℝ) ^ q * (2 : ℝ) ^ q := by
      rw [← pow_add, ← pow_add]; congr 1; omega
    have hstep1 : 16 * (#((fixSet ρ)ᶜ) : ℝ) * ((16 * n * q : ℕ) + 1) * (c : ℝ) ≤
        16 * (n : ℝ) * (17 * (n : ℝ) * (q : ℝ)) * (c : ℝ) := by
      have h17 : ((16 * n * q : ℕ) + 1 : ℝ) ≤ 17 * (n : ℝ) * (q : ℝ) := by
        push_cast; linarith
      calc 16 * (#((fixSet ρ)ᶜ) : ℝ) * ((16 * n * q : ℕ) + 1) * (c : ℝ)
          ≤ 16 * (n : ℝ) * ((16 * n * q : ℕ) + 1) * (c : ℝ) := by gcongr
        _ ≤ 16 * (n : ℝ) * (17 * (n : ℝ) * (q : ℝ)) * (c : ℝ) := by gcongr
    have hstep2 : 16 * (n : ℝ) * (17 * (n : ℝ) * (q : ℝ)) * (c : ℝ) ≤
        16 * ((64 : ℝ) * (c : ℝ) * (n : ℝ) ^ 2) * (2 : ℝ) ^ q := by
      have h272 : (272 : ℝ) * (c : ℝ) * (n : ℝ) ^ 2 ≤
          16 * ((64 : ℝ) * (c : ℝ) * (n : ℝ) ^ 2) := by
        nlinarith [show (0 : ℝ) ≤ (c : ℝ) * (n : ℝ) ^ 2 by positivity]
      calc 16 * (n : ℝ) * (17 * (n : ℝ) * (q : ℝ)) * (c : ℝ)
          = (272 * (c : ℝ) * (n : ℝ) ^ 2) * (q : ℝ) := by ring
        _ ≤ (16 * ((64 : ℝ) * (c : ℝ) * (n : ℝ) ^ 2)) * (2 : ℝ) ^ q :=
            mul_le_mul h272 hq_le_pow (by positivity) (by positivity)
        _ = 16 * ((64 : ℝ) * (c : ℝ) * (n : ℝ) ^ 2) * (2 : ℝ) ^ q := by ring
    have hstep3 : 16 * ((64 : ℝ) * (c : ℝ) * (n : ℝ) ^ 2) * (2 : ℝ) ^ q ≤ (2 : ℝ) ^ (3 * q) := by
      rw [hpow3]
      gcongr
    linarith
  -- Choose a witness `β x ∈ Cube ρ` missed by `Y` for each `x ∈ Xbad`
  let β : (Fin n → Fin (2 ^ (4 * q))) → Fin n → Bool := fun x =>
    if h : ∃ β₀ ∈ Cube ρ, ∀ y ∈ Y, ∃ i, y i (x i) ≠ β₀ i then h.choose else fun _ => false
  obtain ⟨x, hx, y, hy', hmatch⟩ := exists_forall_eq_of_isDense
    (by positivity : (0 : ℝ) < (2 : ℝ) ^ (3 * q) / (c : ℝ))
    hXbad_ne hXbad_fix hXbad_dense hY'fix hY'def hspread β
  have hxX : x ∈ X := hXbad_sub hx
  have hxbad : ∃ β₀ ∈ Cube ρ, ∀ y ∈ Y, ∃ i, y i (x i) ≠ β₀ i := hXbad_prop x hx
  have hβ_spec := hxbad.choose_spec
  have hβ_eq : β x = hxbad.choose := by simp [β, hxbad]
  obtain ⟨i, hne⟩ := hβ_spec.2 y (hY'sub hy')
  by_cases hi : i ∈ (fixSet ρ)ᶜ
  · exact hne (by rw [← hβ_eq]; exact hmatch i hi)
  · simp only [Finset.mem_compl, fixSet, Finset.mem_filter, Finset.mem_univ, true_and,
      not_not, Option.isSome_iff_exists] at hi
    obtain ⟨b, hb⟩ := hi
    have h1 := hcons x hxX y (hY'sub hy') i b hb
    have h2 := hβ_spec.1 i b hb
    exact hne (h1.trans h2.symm)

/-- **Definition 12 (Largeness)**: Any rectangle with `|X| ≥ m^n / 2` and `|Y| ≥ 2^(nm) / 2`
is `∅`-structured (`IsGoodRect n q X Y (fun _ => none)`). -/
theorem rect_largeness {n q : ℕ} (hn : 1 ≤ n) (hq : 1 ≤ q)
    {X : Finset (Fin n → Fin (2 ^ (4 * q)))}
    {Y : Finset (Fin n → Fin (2 ^ (4 * q)) → Bool)}
    (hX : (2 ^ (4 * q) : ℝ) ^ n ≤ 2 * #X)
    (hY : (2 : ℝ) ^ (n * 2 ^ (4 * q)) ≤ 2 * #Y) :
    IsGoodRect n q X Y (fun _ => none) := by
  have hXne : X.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    rw [hemp, Finset.card_empty, Nat.cast_zero, mul_zero] at hX
    exact not_lt.2 hX (by positivity)
  have hYne : Y.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    rw [hemp, Finset.card_empty, Nat.cast_zero, mul_zero] at hY
    exact not_lt.2 hY (by positivity)
  have hfix : fixSet (fun _ : Fin n => (none : Option Bool)) = ∅ := by
    ext i; simp [fixSet]
  have huniv_card : (#(Finset.univ : Finset (Fin n → Fin (2 ^ (4 * q)))) : ℝ) =
      (2 ^ (4 * q) : ℝ) ^ n := by
    simp [Fintype.card_pi, Finset.prod_const]
  have hd_univ : IsDense ((2 : ℝ) ^ (4 * q)) Finset.univ
      (Finset.univ : Finset (Fin n → Fin (2 ^ (4 * q)))) :=
    isDense_univ (by positivity) (by norm_cast) Finset.univ
  have hd_half : IsDense ((2 : ℝ) ^ (4 * q) / 2) Finset.univ X :=
    hd_univ.of_subset (by positivity) (by norm_num) (Finset.subset_univ _)
      (by rwa [huniv_card])
  have hτ_le : (2 : ℝ) ^ (3 * q) ≤ (2 : ℝ) ^ (4 * q) / 2 := by
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
    calc (2 : ℝ) ^ (3 * q) * 2 = (2 : ℝ) ^ (3 * q + 1) := by rw [pow_succ]
      _ ≤ (2 : ℝ) ^ (4 * q) := by
          exact_mod_cast Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega)
  refine ⟨hXne, hYne, (fun _ _ _ _ _ _ h => by cases h), (fun _ _ _ _ _ h => by simp at h), ?_, ?_⟩
  · rw [hfix, Finset.compl_empty]
    intro I hI hIne α
    have h1 := hd_half I hI hIne α
    have h2 : ((2 : ℝ) ^ (3 * q)) ^ #I ≤ ((2 : ℝ) ^ (4 * q) / 2) ^ #I :=
      pow_le_pow_left₀ (by positivity) hτ_le _
    exact (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)).trans h1
  · have hD : (2 : ℝ) ≤ (2 : ℝ) ^ (16 * n * q) := by
      have : 1 ≤ 16 * n * q := Nat.mul_pos (Nat.mul_pos (by omega) hn) hq
      calc (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one 2).symm
        _ ≤ (2 : ℝ) ^ (16 * n * q) := by
            exact_mod_cast Nat.pow_le_pow_right (by omega : 1 ≤ 2) this
    calc (2 : ℝ) ^ (n * 2 ^ (4 * q))
        ≤ 2 * #Y := hY
      _ ≤ (2 : ℝ) ^ (16 * n * q) * #Y := mul_le_mul_of_nonneg_right hD (Nat.cast_nonneg _)

/-- Phase I of the density-restoring partition: peels `X` into pairwise disjoint pieces
`(I_j, α_j, P_j)` plus an error set `X_err` with `2 ^ k * #X_err ≤ m ^ n`, where every piece is
`2^(3q)`-dense on `I_jᶜ`, fixed to `α_j` on `I_j`, nonempty, and satisfies `q * #I_j < k`. -/
theorem phaseI_partition {n q : ℕ} (k : ℕ)
    (X : Finset (Fin n → Fin (2 ^ (4 * q)))) :
    ∃ (Xerr : Finset (Fin n → Fin (2 ^ (4 * q)))) (L : List (Piece n (2 ^ (4 * q)))),
      Xerr ⊆ X ∧
      (2 : ℝ) ^ k * #Xerr ≤ ((2 ^ (4 * q) : ℕ) : ℝ) ^ n ∧
      (∀ p ∈ L, p.P ⊆ X \ Xerr) ∧
      L.Pairwise (fun p₁ p₂ => Disjoint p₁.P p₂.P) ∧
      (∀ x ∈ X \ Xerr, ∃ p ∈ L, x ∈ p.P) ∧
      (∀ p ∈ L, p.P.Nonempty) ∧
      (∀ p ∈ L, ∀ x ∈ p.P, ∀ i ∈ p.I, x i = p.α i) ∧
      (∀ p ∈ L, IsDense ((2 : ℝ) ^ (3 * q)) p.Iᶜ p.P) ∧
      (∀ p ∈ L, q * #p.I < k) := by
  classical
  let m := 2 ^ (4 * q)
  set τ : ℝ := (2 : ℝ) ^ (3 * q)
  have hτ_pos : 0 < τ := by positivity
  suffices hrec : ∀ (c : ℕ) (W : Finset (Fin n → Fin m)), #W = c →
      ∃ (Xerr : Finset (Fin n → Fin m)) (L : List (Piece n m)),
        Xerr ⊆ W ∧
        (2 : ℝ) ^ k * #Xerr ≤ (m : ℝ) ^ n ∧
        (∀ p ∈ L, p.P ⊆ W \ Xerr) ∧
        L.Pairwise (fun p₁ p₂ => Disjoint p₁.P p₂.P) ∧
        (∀ x ∈ W \ Xerr, ∃ p ∈ L, x ∈ p.P) ∧
        (∀ p ∈ L, p.P.Nonempty) ∧
        (∀ p ∈ L, ∀ x ∈ p.P, ∀ i ∈ p.I, x i = p.α i) ∧
        (∀ p ∈ L, IsDense τ p.Iᶜ p.P) ∧
        (∀ p ∈ L, q * #p.I < k) by
    exact hrec #X X rfl
  intro c
  induction c using Nat.strong_induction_on with
  | _ c ih =>
    intro W hWc
    by_cases hsmall : (2 : ℝ) ^ k * #W ≤ (m : ℝ) ^ n
    · refine ⟨W, [], subset_rfl, hsmall, by simp, by simp, fun x hx => by simp at hx,
        by simp, by simp, by simp, by simp⟩
    · push Not at hsmall
      have hWne : W.Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hemp
        rw [hemp, Finset.card_empty, Nat.cast_zero, mul_zero] at hsmall
        exact not_lt.2 (by positivity) hsmall
      obtain ⟨I, α, _, hPne, hPW, hPfix, hPdense, hWcard⟩ :=
        exists_dense_agreeOn hτ_pos Finset.univ hWne
      set P := agreeOn W I α
      have hcard_lt : #(W \ P) < c := by
        rw [← hWc]
        exact Finset.card_lt_card (Finset.sdiff_ssubset hPW hPne)
      obtain ⟨Xerr, L, hXsub, hXerr_le, hLP, hpair, hcov, hneL, hfixL, hdL, hIL⟩ :=
        ih #(W \ P) hcard_lt (W \ P) rfl
      -- Bound `q * #I < k` from `#P ≤ m ^ (n - #I)` and `m ^ n < 2 ^ k * #W ≤ 2 ^ k * #P * τ ^ #I`
      have hP_le : #P ≤ m ^ #Iᶜ :=
        card_le_pow_of_fixed fun x hx x' hx' i hi => by
          rw [hPfix x hx i hi, hPfix x' hx' i hi]
      have hP_real : (#P : ℝ) ≤ (m : ℝ) ^ #Iᶜ := by exact_mod_cast hP_le
      have hqI_lt : q * #I < k := by
        have hlt_pow : (2 : ℝ) ^ (q * #I) < (2 : ℝ) ^ k := by
          have hm_eq : (m : ℝ) = (2 : ℝ) ^ (4 * q) := by norm_cast
          have h1 : (m : ℝ) ^ n < (2 : ℝ) ^ k * ((m : ℝ) ^ #Iᶜ * τ ^ #I) := by
            calc (m : ℝ) ^ n < (2 : ℝ) ^ k * #W := hsmall
              _ ≤ (2 : ℝ) ^ k * (#P * τ ^ #I) :=
                  mul_le_mul_of_nonneg_left hWcard (by positivity)
              _ ≤ (2 : ℝ) ^ k * ((m : ℝ) ^ #Iᶜ * τ ^ #I) :=
                  mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hP_real (by positivity))
                    (by positivity)
          have h2 : (m : ℝ) ^ n = (m : ℝ) ^ #Iᶜ * (2 : ℝ) ^ (4 * q * #I) := by
            have hadd : #Iᶜ + #I = n := by
              rw [Finset.card_compl, Nat.sub_add_cancel (by simpa using Finset.card_le_univ I)]
              simp
            calc (m : ℝ) ^ n = (m : ℝ) ^ (#Iᶜ + #I) := by rw [hadd]
              _ = (m : ℝ) ^ #Iᶜ * (m : ℝ) ^ #I := pow_add _ _ _
              _ = (m : ℝ) ^ #Iᶜ * (2 : ℝ) ^ (4 * q * #I) := by congr 1; rw [hm_eq, ← pow_mul]
          have h3 : (2 : ℝ) ^ (4 * q * #I) = (2 : ℝ) ^ (q * #I) * τ ^ #I := by
            simp only [τ, ← pow_mul, ← pow_add]; congr 1; ring
          rw [h2, h3] at h1
          have hpos : (0 : ℝ) < (m : ℝ) ^ #Iᶜ * τ ^ #I := by positivity
          have h1' : (2 : ℝ) ^ (q * #I) * ((m : ℝ) ^ #Iᶜ * τ ^ #I) <
              (2 : ℝ) ^ k * ((m : ℝ) ^ #Iᶜ * τ ^ #I) := by linarith
          exact lt_of_mul_lt_mul_right h1' hpos.le
        have hlt_nat : 2 ^ (q * #I) < 2 ^ k := by exact_mod_cast hlt_pow
        exact (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).1 hlt_nat
      have hP_sub : P ⊆ W \ Xerr := by
        intro x hx
        refine Finset.mem_sdiff.2 ⟨hPW hx, fun hxerr => ?_⟩
        exact (Finset.mem_sdiff.1 (hXsub hxerr)).2 hx
      have hPdense' : IsDense τ Iᶜ P := by
        simpa [Finset.compl_eq_univ_sdiff] using hPdense
      refine ⟨Xerr, ⟨I, α, P⟩ :: L, hXsub.trans Finset.sdiff_subset, hXerr_le, ?_, ?_, ?_, ?_, ?_,
        ?_, ?_⟩
      · exact List.forall_mem_cons.2 ⟨hP_sub, fun p hp =>
          (hLP p hp).trans (Finset.sdiff_subset_sdiff Finset.sdiff_subset subset_rfl)⟩
      · refine List.Pairwise.cons (fun p hp => ?_) hpair
        exact Finset.disjoint_left.2 fun x hxP hxp =>
          (Finset.mem_sdiff.1 ((Finset.mem_sdiff.1 (hLP p hp hxp)).1)).2 hxP
      · intro x hx
        by_cases hxP : x ∈ P
        · exact ⟨⟨I, α, P⟩, List.mem_cons_self, hxP⟩
        · have hxW : x ∈ (W \ P) \ Xerr := by
            simp only [Finset.mem_sdiff] at hx ⊢
            exact ⟨⟨hx.1, hxP⟩, hx.2⟩
          obtain ⟨p, hp, hxp⟩ := hcov x hxW
          exact ⟨p, List.mem_cons_of_mem _ hp, hxp⟩
      · exact List.forall_mem_cons.2 ⟨hPne, hneL⟩
      · exact List.forall_mem_cons.2 ⟨hPfix, hfixL⟩
      · exact List.forall_mem_cons.2 ⟨hPdense', hdL⟩
      · exact List.forall_mem_cons.2 ⟨hqI_lt, hIL⟩

/-- Phase II of the density-restoring partition for a single Bob set `Y` relative to any fixed
list of Phase-I pieces `L` (each having `q * #p.I < k`).
Produces `Y_err ⊆ Y` with `2 ^ k * #Y_err ≤ 2 ^ (n * m)` such that for every piece `p ∈ L` and
every `y ∈ Y \ Y_err`, the Bob fiber agreeing with `y` on `(p.I, p.α)` has deficiency `≤ 8 * k`. -/
theorem phaseII_bob_error {n q k : ℕ} (hq1 : 1 ≤ q) (hnq : n ≤ 2 ^ q)
    (Y : Finset (Fin n → Fin (2 ^ (4 * q)) → Bool)) :
    ∃ Yerr : Finset (Fin n → Fin (2 ^ (4 * q)) → Bool),
      Yerr ⊆ Y ∧
      (2 : ℝ) ^ k * #Yerr ≤ (2 : ℝ) ^ (n * 2 ^ (4 * q)) ∧
      ∀ (I : Finset (Fin n)) (α : Fin n → Fin (2 ^ (4 * q))) (β : Fin n → Bool),
        q * #I < k →
        (∃ y ∈ Y \ Yerr, ∀ i ∈ I, y i (α i) = β i) →
        (2 : ℝ) ^ (n * 2 ^ (4 * q)) ≤
          (2 : ℝ) ^ (8 * k) * #(Y.filter fun y => ∀ i ∈ I, y i (α i) = β i) := by
  classical
  let m := 2 ^ (4 * q)
  -- Index canonical restricted triples `(I, α_I, β_I)` over `I ⊆ Fin n` with `q * #I < k`
  let Triple := Σ I : Finset (Fin n), (I → Fin m) × (I → Bool)
  let fiber (T : Triple) : Finset (Fin n → Fin m → Bool) :=
    Y.filter fun y => ∀ i : T.1, y i.1 (T.2.1 i) = T.2.2 i
  let smallTriples : Finset Triple :=
    (Finset.univ.filter fun I : Finset (Fin n) => q * #I < k).sigma fun I => Finset.univ
  let lightTriples : Finset Triple :=
    smallTriples.filter fun T => (2 : ℝ) ^ (8 * k) * #(fiber T) < (2 : ℝ) ^ (n * m)
  let Yerr : Finset (Fin n → Fin m → Bool) := lightTriples.biUnion fiber
  have hYerr_sub : Yerr ⊆ Y := by
    intro y hy
    obtain ⟨T, _, hyT⟩ := Finset.mem_biUnion.1 hy
    exact (Finset.mem_filter.1 hyT).1
  -- Count `smallTriples`: each `I` of size `s` contributes `(2 * m) ^ s`,
  -- and there are at most `n ^ s` subsets of size `s`.
  have hcount : #smallTriples ≤ 2 ^ (7 * k) := by
    rcases eq_or_ne k 0 with rfl | hk0
    · have : smallTriples = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro T hT
        have hlt := (Finset.mem_filter.1 (Finset.mem_sigma.1 hT).1).2
        omega
      simp [this]
    have hcard_sigma : #smallTriples =
        ∑ I ∈ Finset.univ.filter (fun I : Finset (Fin n) => q * #I < k), (m * 2) ^ #I := by
      rw [Finset.card_sigma]
      refine Finset.sum_congr rfl fun I _ => ?_
      simp [Fintype.card_pi, Finset.prod_const, mul_pow]
    rw [hcard_sigma]
    -- Group subsets `I` by cardinality `s = #I`, with `q * s < k`
    set S := (k - 1) / q with hS_def
    have hS_bound : ∀ I : Finset (Fin n), q * #I < k → #I ≤ S := by
      intro I hI
      exact (Nat.le_div_iff_mul_le (by omega)).2 (by rw [Nat.mul_comm]; omega)
    have hS_mul : q * S < k := by
      have hle : q * S ≤ k - 1 := by
        rw [hS_def, Nat.mul_comm]
        exact Nat.div_mul_le_self (k - 1) q
      omega
    have hsum_by_size :
        ∑ I ∈ Finset.univ.filter (fun I : Finset (Fin n) => q * #I < k), (m * 2) ^ #I ≤
        ∑ s ∈ Finset.range (S + 1), (n.choose s) * (m * 2) ^ s := by
      have hpart :
          ∑ s ∈ Finset.range (S + 1),
            ∑ I ∈ (Finset.univ.filter (fun I : Finset (Fin n) => #I = s)), (m * 2) ^ #I =
          ∑ s ∈ Finset.range (S + 1), (n.choose s) * (m * 2) ^ s := by
        refine Finset.sum_congr rfl fun s _ => ?_
        have h1 : ∑ I ∈ Finset.univ.filter (fun I : Finset (Fin n) => #I = s), (m * 2) ^ #I =
            ∑ _I ∈ Finset.univ.filter (fun I : Finset (Fin n) => #I = s), (m * 2) ^ s :=
          Finset.sum_congr rfl fun I hI => by rw [(Finset.mem_filter.1 hI).2]
        rw [h1, Finset.sum_const, smul_eq_mul]
        congr 1
        have hpeq : Finset.univ.filter (fun I : Finset (Fin n) => #I = s) =
            Finset.powersetCard s (Finset.univ : Finset (Fin n)) := by
          ext I; simp [Finset.mem_powersetCard]
        rw [hpeq, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
      rw [← hpart]
      have hsub : Finset.univ.filter (fun I : Finset (Fin n) => q * #I < k) ⊆
          (Finset.range (S + 1)).biUnion
            (fun s => Finset.univ.filter fun I : Finset (Fin n) => #I = s) := by
        intro I hI
        refine Finset.mem_biUnion.2 ⟨#I, Finset.mem_range.2 (Nat.lt_succ_of_le
          (hS_bound I (Finset.mem_filter.1 hI).2)), Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩⟩
      have hdisj : Set.PairwiseDisjoint (Finset.range (S + 1) : Set ℕ)
          (fun s => Finset.univ.filter fun I : Finset (Fin n) => #I = s) := by
        intro s₁ _ s₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro I h1 h2
        exact hne ((Finset.mem_filter.1 h1).2.symm.trans (Finset.mem_filter.1 h2).2)
      calc ∑ I ∈ Finset.univ.filter (fun I : Finset (Fin n) => q * #I < k), (m * 2) ^ #I
          ≤ ∑ I ∈ (Finset.range (S + 1)).biUnion
              (fun s => Finset.univ.filter fun I : Finset (Fin n) => #I = s), (m * 2) ^ #I :=
            Finset.sum_le_sum_of_subset hsub
        _ = ∑ s ∈ Finset.range (S + 1),
              ∑ I ∈ Finset.univ.filter (fun I : Finset (Fin n) => #I = s), (m * 2) ^ #I :=
            Finset.sum_biUnion hdisj
    -- Bound `(n.choose s) * (m * 2) ^ s ≤ (2 ^ (6 * q)) ^ s`
    have hterm : ∀ s, n.choose s * (m * 2) ^ s ≤ (2 ^ (6 * q)) ^ s := by
      intro s
      have hch : n.choose s ≤ n ^ s := by
        rw [Nat.choose_eq_descFactorial_div_factorial]
        exact (Nat.div_le_self _ _).trans (Nat.descFactorial_le_pow n s)
      have hbase : n * (m * 2) ≤ 2 ^ (6 * q) := by
        have h2 : 2 ≤ 2 ^ q := Nat.le_trans (by omega : 2 ≤ 2 ^ 1)
          (Nat.pow_le_pow_right (by omega) hq1)
        calc n * (m * 2) ≤ 2 ^ q * (2 ^ (4 * q) * 2 ^ q) :=
              Nat.mul_le_mul hnq (Nat.mul_le_mul_left _ h2)
          _ = 2 ^ (6 * q) := by rw [← pow_add, ← pow_add]; congr 1; omega
      calc n.choose s * (m * 2) ^ s ≤ n ^ s * (m * 2) ^ s := Nat.mul_le_mul_right _ hch
        _ = (n * (m * 2)) ^ s := (Nat.mul_pow _ _ _).symm
        _ ≤ (2 ^ (6 * q)) ^ s := Nat.pow_le_pow_left hbase s
    -- Geometric sum bound: `∑ s < S + 1, R ^ s ≤ 2 * R ^ S` for `R ≥ 2`
    have hgeom : ∀ (R : ℕ), 2 ≤ R → ∀ T, ∑ s ∈ Finset.range (T + 1), R ^ s ≤ 2 * R ^ T := by
      intro R hR T
      induction T with
      | zero => simp
      | succ T ih =>
        rw [Finset.sum_range_succ, pow_succ]
        have : 2 * R ^ T ≤ R ^ T * R := by rw [mul_comm]; exact Nat.mul_le_mul_left _ hR
        omega
    have hR2 : 2 ≤ 2 ^ (6 * q) :=
      Nat.le_trans (by omega : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by omega) (by omega))
    have hexp_le : 6 * q * S + 1 ≤ 7 * k := by nlinarith [hS_mul]
    calc ∑ I ∈ Finset.univ.filter (fun I : Finset (Fin n) => q * #I < k), (m * 2) ^ #I
        ≤ ∑ s ∈ Finset.range (S + 1), n.choose s * (m * 2) ^ s := hsum_by_size
      _ ≤ ∑ s ∈ Finset.range (S + 1), (2 ^ (6 * q)) ^ s :=
          Finset.sum_le_sum fun s _ => hterm s
      _ ≤ 2 * (2 ^ (6 * q)) ^ S := hgeom _ hR2 S
      _ = 2 ^ (6 * q * S + 1) := by rw [← pow_mul, pow_succ']
      _ ≤ 2 ^ (7 * k) := Nat.pow_le_pow_right (by omega) hexp_le
  refine ⟨Yerr, hYerr_sub, ?_, ?_⟩
  · -- Bound `#Yerr` by union bound over `lightTriples`
    have hbi : (#Yerr : ℝ) ≤ ∑ T ∈ lightTriples, (#(fiber T) : ℝ) := by
      exact_mod_cast Finset.card_biUnion_le
    have hmul : (2 : ℝ) ^ (8 * k) * #Yerr ≤ (lightTriples.card : ℝ) * (2 : ℝ) ^ (n * m) := by
      calc (2 : ℝ) ^ (8 * k) * #Yerr
          ≤ (2 : ℝ) ^ (8 * k) * ∑ T ∈ lightTriples, (#(fiber T) : ℝ) :=
            mul_le_mul_of_nonneg_left hbi (by positivity)
        _ = ∑ T ∈ lightTriples, (2 : ℝ) ^ (8 * k) * (#(fiber T) : ℝ) := Finset.mul_sum _ _ _
        _ ≤ ∑ _T ∈ lightTriples, (2 : ℝ) ^ (n * m) :=
            Finset.sum_le_sum fun T hT => (Finset.mem_filter.1 hT).2.le
        _ = (lightTriples.card : ℝ) * (2 : ℝ) ^ (n * m) := by simp
    have hlt_le : (lightTriples.card : ℝ) ≤ (2 : ℝ) ^ (7 * k) := by
      exact_mod_cast (Finset.card_le_card (Finset.filter_subset _ _)).trans hcount
    have hpow_split : (2 : ℝ) ^ (8 * k) = (2 : ℝ) ^ (7 * k) * (2 : ℝ) ^ k := by
      rw [← pow_add]; congr 1; omega
    have hcomb : (2 : ℝ) ^ (7 * k) * ((2 : ℝ) ^ k * #Yerr) ≤
        (2 : ℝ) ^ (7 * k) * (2 : ℝ) ^ (n * m) := by
      calc (2 : ℝ) ^ (7 * k) * ((2 : ℝ) ^ k * #Yerr)
          = (2 : ℝ) ^ (8 * k) * #Yerr := by rw [hpow_split]; ring
        _ ≤ (lightTriples.card : ℝ) * (2 : ℝ) ^ (n * m) := hmul
        _ ≤ (2 : ℝ) ^ (7 * k) * (2 : ℝ) ^ (n * m) :=
            mul_le_mul_of_nonneg_right hlt_le (by positivity)
    exact le_of_mul_le_mul_left hcomb (by positivity : (0 : ℝ) < (2 : ℝ) ^ (7 * k))
  · intro I α β hqI ⟨y, hy, hyβ⟩
    let T : Triple := ⟨I, (fun i => α i.1, fun i => β i.1)⟩
    have hT_small : T ∈ smallTriples :=
      Finset.mem_sigma.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, hqI⟩, Finset.mem_univ _⟩
    have hyT : y ∈ fiber T :=
      Finset.mem_filter.2 ⟨(Finset.mem_sdiff.1 hy).1, fun i => hyβ i.1 i.2⟩
    have hnot_light : T ∉ lightTriples := fun hlt =>
      (Finset.mem_sdiff.1 hy).2 (Finset.mem_biUnion.2 ⟨T, hlt, hyT⟩)
    have hge : (2 : ℝ) ^ (n * m) ≤ (2 : ℝ) ^ (8 * k) * #(fiber T) := by
      by_contra hlt
      push Not at hlt
      exact hnot_light (Finset.mem_filter.2 ⟨hT_small, hlt⟩)
    have hfeq : fiber T = Y.filter (fun y => ∀ i ∈ I, y i (α i) = β i) := by
      ext y'; simp only [fiber, T, Finset.mem_filter]
      exact ⟨fun ⟨hy', h⟩ => ⟨hy', fun i hi => h ⟨i, hi⟩⟩,
        fun ⟨hy', h⟩ => ⟨hy', fun i => h i.1 i.2⟩⟩
    rwa [← hfeq]

/-- **Definition 11 & Theorem 13 (Partitionability)**: Combining Phase I and Phase II yields
for any rectangle `X × Y` and any `k ≤ 2 * n * q` (with `q ≥ 1` and `n ≤ 2 ^ q`) error sets
`X_err ⊆ X`, `Y_err ⊆ Y` of size `≤ m^n / 2^k` and `≤ 2^(nm) / 2^k` plus a covering of
`(X \ X_err) × (Y \ Y_err)` by structured rectangles `IsGoodRect n q P Y' ρ` with
`#fixSet ρ ≤ k / q`. -/
theorem rect_partitionable {n q k : ℕ} (hq1 : 1 ≤ q) (hnq : n ≤ 2 ^ q) (hk : k ≤ 2 * n * q)
    (X : Finset (Fin n → Fin (2 ^ (4 * q))))
    (Y : Finset (Fin n → Fin (2 ^ (4 * q)) → Bool)) :
    ∃ (Xerr : Finset (Fin n → Fin (2 ^ (4 * q))))
      (Yerr : Finset (Fin n → Fin (2 ^ (4 * q)) → Bool))
      (L : List (Piece n (2 ^ (4 * q)))),
      Xerr ⊆ X ∧ Yerr ⊆ Y ∧
      (2 : ℝ) ^ k * #Xerr ≤ ((2 ^ (4 * q) : ℕ) : ℝ) ^ n ∧
      (2 : ℝ) ^ k * #Yerr ≤ (2 : ℝ) ^ (n * 2 ^ (4 * q)) ∧
      (∀ p ∈ L, p.P ⊆ X \ Xerr) ∧
      L.Pairwise (fun p₁ p₂ => Disjoint p₁.P p₂.P) ∧
      (∀ x ∈ X \ Xerr, ∃ p ∈ L, x ∈ p.P) ∧
      (∀ p ∈ L, ∀ y ∈ Y \ Yerr,
        let β : Fin n → Bool := fun i => y i (p.α i)
        let ρ : PartialAssign (Fin n) := fun i => if i ∈ p.I then some (β i) else none
        let Yp := Y.filter fun y' => ∀ i ∈ p.I, y' i (p.α i) = β i
        y ∈ Yp ∧ IsGoodRect n q p.P Yp ρ ∧ #(fixSet ρ) ≤ k / q) := by
  classical
  obtain ⟨Xerr, L, hXsub, hXerr_le, hLP, hpair, hcov, hneL, hfixL, hdL, hIL⟩ := phaseI_partition k X
  obtain ⟨Yerr, hYsub, hYerr_le, hYheavy⟩ := phaseII_bob_error (k := k) hq1 hnq Y
  refine ⟨Xerr, Yerr, L, hXsub, hYsub, hXerr_le, hYerr_le, hLP, hpair, hcov, fun p hp y hy => ?_⟩
  let β : Fin n → Bool := fun i => y i (p.α i)
  let ρ : PartialAssign (Fin n) := fun i => if i ∈ p.I then some (β i) else none
  let Yp := Y.filter fun y' => ∀ i ∈ p.I, y' i (p.α i) = β i
  have hyYp : y ∈ Yp := Finset.mem_filter.2 ⟨(Finset.mem_sdiff.1 hy).1, fun _ _ => rfl⟩
  have hfix_eq : fixSet ρ = p.I := by
    ext i; simp only [fixSet, ρ, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hi : i ∈ p.I <;> simp [hi]
  have hheavy := hYheavy p.I p.α β (hIL p hp) ⟨y, hy, fun _ _ => rfl⟩
  have hD_le : (2 : ℝ) ^ (8 * k) ≤ (2 : ℝ) ^ (16 * n * q) := by
    exact_mod_cast Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by nlinarith [hk] : 8 * k ≤ 16 * n * q)
  refine ⟨hyYp, ⟨hneL p hp, ⟨y, hyYp⟩, ?_, ?_, by rw [hfix_eq]; exact hdL p hp,
    hheavy.trans (mul_le_mul_of_nonneg_right hD_le (Nat.cast_nonneg _))⟩, ?_⟩
  · intro x hx y' hy' i b hρ; dsimp only [ρ] at hρ
    by_cases hi : i ∈ p.I
    · simp only [hi, ↓reduceIte, Option.some.injEq] at hρ
      rw [← hρ, hfixL p hp x hx i hi]; exact (Finset.mem_filter.1 hy').2 i hi
    · simp [hi] at hρ
  · intro x hx x' hx' i hsome
    have hi : i ∈ p.I := by dsimp only [ρ] at hsome; by_contra hni; simp [hni] at hsome
    rw [hfixL p hp x hx i hi, hfixL p hp x' hx' i hi]
  · rw [hfix_eq]
    exact (Nat.le_div_iff_mul_le (by omega)).2 (by rw [Nat.mul_comm]; exact Nat.le_of_lt (hIL p hp))

/-- **Theorem 13 (Summary)**: For `m = 2 ^ (4 * q)` with `64 * (2 * max n ℓ) * n ^ 2 ≤ 2 ^ q`
and `4 ≤ q`, `IsGoodRect n q` simultaneously observes row-structure (`≤ 1 / (2 * max n ℓ) ≤ 2 / n`),
is partitionable (with `|fix ρ| ≤ k / q` for all `k ≤ 2 * n * q`), and respects largeness. -/
theorem theorem13_structured_rectangles {n ℓ q : ℕ} (hn : 1 ≤ n) (hq4 : 4 ≤ q)
    (hq : 64 * (2 * max n ℓ) * n ^ 2 ≤ 2 ^ q) :
    (∀ X Y ρ, IsGoodRect n q X Y ρ →
      (∀ x ∈ X, ∀ y ∈ Y, (fun i => y i (x i)) ∈ Cube ρ) ∧
      (∀ Xbad ⊆ X, (∀ x ∈ Xbad, ∃ β ∈ Cube ρ, ∀ y ∈ Y, ∃ i, y i (x i) ≠ β i) →
        (#Xbad : ℝ) * (2 * max n ℓ : ℕ) ≤ #X)) ∧
    (∀ X Y, (2 ^ (4 * q) : ℝ) ^ n ≤ 2 * #X → (2 : ℝ) ^ (n * 2 ^ (4 * q)) ≤ 2 * #Y →
      IsGoodRect n q X Y (fun _ => none)) ∧
    (∀ k ≤ 2 * n * q, ∀ X Y,
      ∃ (Xerr : Finset (Fin n → Fin (2 ^ (4 * q))))
        (Yerr : Finset (Fin n → Fin (2 ^ (4 * q)) → Bool)) (L : List (Piece n (2 ^ (4 * q)))),
        Xerr ⊆ X ∧ Yerr ⊆ Y ∧
        (2 : ℝ) ^ k * #Xerr ≤ ((2 ^ (4 * q) : ℕ) : ℝ) ^ n ∧
        (2 : ℝ) ^ k * #Yerr ≤ (2 : ℝ) ^ (n * 2 ^ (4 * q)) ∧
        (∀ p ∈ L, p.P ⊆ X \ Xerr) ∧ L.Pairwise (fun p₁ p₂ => Disjoint p₁.P p₂.P) ∧
        (∀ x ∈ X \ Xerr, ∃ p ∈ L, x ∈ p.P) ∧
        (∀ p ∈ L, ∀ y ∈ Y \ Yerr,
          let β : Fin n → Bool := fun i => y i (p.α i)
          let ρ : PartialAssign (Fin n) := fun i => if i ∈ p.I then some (β i) else none
          let Yp := Y.filter fun y' => ∀ i ∈ p.I, y' i (p.α i) = β i
          y ∈ Yp ∧ IsGoodRect n q p.P Yp ρ ∧ #(fixSet ρ) ≤ k / q)) := by
  have hc : 1 ≤ 2 * max n ℓ := by omega
  have hnq : n ≤ 2 ^ q :=
    (by have : 1 ≤ 64 * (2 * max n ℓ) * n := Nat.mul_pos (Nat.mul_pos (by omega) hc) hn
        nlinarith [Nat.pow_two n] : n ≤ 64 * (2 * max n ℓ) * n ^ 2).trans hq
  exact ⟨fun _ _ _ hg => rect_row_structure hn hc hq4 hq hg,
    fun _ _ hX hY => rect_largeness hn (by omega) hX hY,
    fun _ hk X Y => rect_partitionable (by omega) hnq hk X Y⟩

end StructuredRectangles
end Papers.lipics_mfcs_2022_59
end
