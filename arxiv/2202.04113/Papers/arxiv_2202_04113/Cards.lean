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
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.Data.Fintype.EquivFin

import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Combinatorics.SimpleGraph.Walk.Decomp
import Mathlib.Combinatorics.SimpleGraph.Walk.Operations

/-!
# Physical Card Encodings, Scramble Shuffles, and Cyclic-Labeling Walks

This module formalizes the card-based cryptographic primitives and shared combinatorial machinery
for Hart and McGinnis (`arXiv:2202.04113`):

- Physical two-suit cards (`Suit.heart` and `Suit.spade`) and raw `k`-card stacks (`CardStack k`).
- Unary number encodings `E_k(i)` (`encodeCard` and `encodeFin`) and stack well-formedness
  (`IsValidEncoding`).
- Cyclic shifts `shiftDownPerm`, `shiftUpPerm`, `shiftDown`, and `shiftUp`, together with the
  shared Steps 5–8 adjacent-number verification subprotocol (`adjacentCheckPasses`,
  `AdjacentCheckTranscript`, `adjacentCheckView`) and its exact distribution invariance under
  cyclic shifts (`adjacentCheckView_comp_pow`).
- A unified cyclic-labeling walk theorem (`cyclicLabeling_walk_spec`) on degree-2 closed subsets
  of finite simple graphs, which powers both Hamiltonian-cycle soundness (Section 2) and the
  no-cycle step of Flow Free and many-to-many `k`-disjoint path cover soundness (Sections 3–4).
-/

public section

namespace Papers.arxiv_2202_04113

open SimpleGraph

/-! ### Physical Cards and Encodings -/

/-- The two marking card suits used in the physical protocols: hearts (`♡`) and spades (`♠`). -/
inductive Suit : Type
  | heart
  | spade
  deriving DecidableEq, Repr

instance : Fintype Suit where
  elems := {.heart, .spade}
  complete x := by cases x <;> simp

/-- A raw physical stack (row or column) of `k` face-down marking cards. -/
abbrev CardStack (k : ℕ) : Type := Fin k → Suit

/-- The encoding `E_k(i)` from Section 2.1 (`main.tex:97`): a sequence of `k` cards where the
`i`-th card (1-indexed, for `1 ≤ i ≤ k`) is a heart and all others are spades; for `i = 0`
(or `i > k`), all cards are spades. -/
def encodeCard (k i : ℕ) : CardStack k :=
  fun r ↦ if i = r.val + 1 then .heart else .spade

/-- Equivalent `Option (Fin k)`-indexed form of `E_k`: `none` encodes `0` (all spades) and
`some a` encodes `a.val + 1` (single heart at position `a`). -/
def encodeFin (k : ℕ) (a : Option (Fin k)) : CardStack k :=
  fun r ↦ match a with
    | none => .spade
    | some j => if r = j then .heart else .spade

/-- `encodeFin` agrees with `encodeCard` on `0` (`none`). -/
theorem encodeFin_none (k : ℕ) : encodeFin k none = encodeCard k 0 := by
  funext r
  simp [encodeFin, encodeCard]

/-- `encodeFin` agrees with `encodeCard` on `1 ≤ a.val + 1 ≤ k` (`some a`). -/
theorem encodeFin_some {k : ℕ} (a : Fin k) :
    encodeFin k (some a) = encodeCard k (a.val + 1) := by
  funext r
  simp [encodeFin, encodeCard, Fin.ext_iff, eq_comm]

/-- Evaluating `encodeFin k none` always returns `.spade`. -/
@[simp]
theorem encodeFin_none_apply (k : ℕ) (r : Fin k) : encodeFin k none r = .spade := by
  simp [encodeFin]

/-- Evaluating `encodeFin k (some a)` at `r` returns `.heart` iff `r = a`. -/
theorem encodeFin_some_apply {k : ℕ} (a r : Fin k) :
    encodeFin k (some a) r = if r = a then .heart else .spade := by
  simp [encodeFin]

/-- Evaluating `encodeFin k (some a)` at `a` returns `.heart`. -/
@[simp]
theorem encodeFin_some_self {k : ℕ} (a : Fin k) : encodeFin k (some a) a = .heart := by
  simp [encodeFin]

/-- Evaluating `encodeFin k (some a)` at `r ≠ a` returns `.spade`. -/
theorem encodeFin_some_of_ne {k : ℕ} {a r : Fin k} (h : r ≠ a) :
    encodeFin k (some a) r = .spade := by
  simp [encodeFin, h]

/-- `encodeFin k` is injective on `Option (Fin k)`. -/
theorem encodeFin_injective (k : ℕ) : Function.Injective (encodeFin k) := by
  intro a b hab
  cases a with
  | none =>
    cases b with
    | none => rfl
    | some j =>
      have h := congrFun hab j
      simp [encodeFin] at h
  | some i =>
    cases b with
    | none =>
      have h := congrFun hab i
      simp [encodeFin] at h
    | some j =>
      have h := congrFun hab i
      simp only [encodeFin_some_apply, ↓reduceIte] at h
      by_cases hij : i = j
      · exact congrArg some hij
      · simp [hij] at h

/-- A stack `s : CardStack k` is a valid `E_k` encoding if it equals `encodeFin k a` for some
`a : Option (Fin k)`. -/
def IsValidEncoding {k : ℕ} (s : CardStack k) : Prop :=
  ∃ a : Option (Fin k), s = encodeFin k a

/-- Characterization of `IsValidEncoding`. -/
theorem isValidEncoding_iff {k : ℕ} (s : CardStack k) :
    IsValidEncoding s ↔ ∃ a : Option (Fin k), s = encodeFin k a := by
  rfl

/-- A card stack is a valid `E_k` encoding iff it contains at most one heart. -/
theorem isValidEncoding_iff_card_hearts_le_one {k : ℕ} (s : CardStack k) :
    IsValidEncoding s ↔ (Finset.univ.filter fun r : Fin k ↦ s r = .heart).card ≤ 1 := by
  constructor
  · rintro ⟨a, rfl⟩
    cases a with
    | none =>
      simp [encodeFin]
    | some j =>
      have hfilt : (Finset.univ.filter fun r : Fin k ↦ encodeFin k (some j) r = .heart) = {j} := by
        ext r
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          encodeFin_some_apply]
        split_ifs with hr <;> simp [hr]
      rw [hfilt]
      simp
  · intro hcard
    by_cases h0 : (Finset.univ.filter fun r : Fin k ↦ s r = .heart) = ∅
    · refine ⟨none, ?_⟩
      funext r
      have hr : s r ≠ .heart := by
        intro hr'
        have : r ∈ Finset.univ.filter fun r : Fin k ↦ s r = .heart := by simp [hr']
        rw [h0] at this
        simp at this
      cases hsr : s r
      · exact (hr hsr).elim
      · simp [encodeFin]
    · obtain ⟨j, hj⟩ := Finset.nonempty_iff_ne_empty.mpr h0
      have hsub : Finset.univ.filter (fun r : Fin k ↦ s r = .heart) = {j} := by
        refine Finset.eq_singleton_iff_unique_mem.mpr ⟨hj, fun r hr ↦ ?_⟩
        by_contra hne
        have h2 : 2 ≤ (Finset.univ.filter fun r : Fin k ↦ s r = .heart).card :=
          Finset.one_lt_card.mpr ⟨r, hr, j, hj, hne⟩
        omega
      refine ⟨some j, ?_⟩
      funext r
      by_cases hrj : r = j
      · subst hrj
        have : r ∈ Finset.univ.filter fun r : Fin k ↦ s r = .heart := by rw [hsub]; simp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this
        simp [this]
      · have : r ∉ Finset.univ.filter fun r : Fin k ↦ s r = .heart := by rw [hsub]; simp [hrj]
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this
        cases hsr : s r
        · exact (this hsr).elim
        · simp [encodeFin, hrj]

/-- Every `encodeFin k a` is a valid encoding. -/
theorem isValidEncoding_encodeFin (k : ℕ) (a : Option (Fin k)) :
    IsValidEncoding (encodeFin k a) :=
  ⟨a, rfl⟩

/-- Permuting the coordinates of `encodeFin k (some a)` by `σ` moves the heart to `σ.symm a`. -/
theorem encodeFin_some_comp {k : ℕ} (a : Fin k) (σ : Equiv.Perm (Fin k)) :
    encodeFin k (some a) ∘ σ = encodeFin k (some (σ.symm a)) := by
  funext r
  simp [encodeFin, Equiv.eq_symm_apply]

/-- Permuting the coordinates of `encodeFin k none` leaves it unchanged. -/
@[simp]
theorem encodeFin_none_comp {k : ℕ} (σ : Equiv.Perm (Fin k)) :
    encodeFin k none ∘ σ = encodeFin k none := by
  funext r
  simp [encodeFin]

/-! ### Cyclic Shifts on `Fin n` -/

/-- Cyclic shift down by one row on `Fin n`: row `r` moves to `(r + 1) mod n`. -/
def shiftDownPerm (n : ℕ) : Equiv.Perm (Fin n) where
  toFun r := ⟨(r.val + 1) % n, Nat.mod_lt _ r.pos⟩
  invFun r := ⟨(r.val + n - 1) % n, Nat.mod_lt _ r.pos⟩
  left_inv r := by
    ext
    dsimp only
    by_cases h : r.val + 1 < n
    · rw [Nat.mod_eq_of_lt h]
      have h1 : r.val + 1 + n - 1 = r.val + n := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt r.isLt]
    · have h1 : r.val + 1 = n := by omega
      rw [h1, Nat.mod_self, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
      omega
  right_inv r := by
    ext
    dsimp only
    by_cases h : r.val = 0
    · have h0 : r.val + n - 1 = n - 1 := by omega
      have hlt : n - 1 < n := by omega
      rw [h0, Nat.mod_eq_of_lt hlt]
      have h1 : n - 1 + 1 = n := by omega
      rw [h1, Nat.mod_self, h]
    · have h1 : r.val + n - 1 = (r.val - 1) + n := by omega
      have hlt : r.val - 1 < n := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hlt]
      have h2 : r.val - 1 + 1 = r.val := by omega
      rw [h2, Nat.mod_eq_of_lt r.isLt]

/-- Cyclic shift up by one row on `Fin n`: inverse of `shiftDownPerm n`. -/
def shiftUpPerm (n : ℕ) : Equiv.Perm (Fin n) :=
  (shiftDownPerm n).symm

/-- Value formula for `shiftDownPerm`. -/
theorem shiftDownPerm_val {n : ℕ} (r : Fin n) :
    (shiftDownPerm n r).val = (r.val + 1) % n := by
  simp [shiftDownPerm]

/-- Value formula for `shiftUpPerm`. -/
theorem shiftUpPerm_val {n : ℕ} (r : Fin n) :
    (shiftUpPerm n r).val = (r.val + n - 1) % n := by
  simp [shiftUpPerm, shiftDownPerm]

/-- `shiftUpPerm` cancels `shiftDownPerm`. -/
@[simp]
theorem shiftUpPerm_shiftDownPerm {n : ℕ} (r : Fin n) :
    shiftUpPerm n (shiftDownPerm n r) = r :=
  (shiftDownPerm n).symm_apply_apply r

/-- `shiftDownPerm` cancels `shiftUpPerm`. -/
@[simp]
theorem shiftDownPerm_shiftUpPerm {n : ℕ} (r : Fin n) :
    shiftDownPerm n (shiftUpPerm n r) = r :=
  (shiftDownPerm n).apply_symm_apply r

/-- Iterating `shiftDownPerm n` `t` times adds `t` modulo `n`. -/
theorem shiftDownPerm_pow_val {n : ℕ} (t : ℕ) (r : Fin n) :
    (((shiftDownPerm n) ^ t) r).val = (r.val + t) % n := by
  induction t with
  | zero =>
    simp [Nat.mod_eq_of_lt r.isLt]
  | succ t ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, shiftDownPerm_val, ih]
    rw [Nat.mod_add_mod, Nat.add_assoc]

/-- Iterating `shiftDownPerm n` `n` times is the identity. -/
@[simp]
theorem shiftDownPerm_pow_self (n : ℕ) : (shiftDownPerm n) ^ n = 1 := by
  ext r
  simp [shiftDownPerm_pow_val, Nat.mod_eq_of_lt r.isLt]

/-- Iterating `shiftUpPerm n` `n` times is the identity. -/
@[simp]
theorem shiftUpPerm_pow_self (n : ℕ) : (shiftUpPerm n) ^ n = 1 := by
  change ((shiftDownPerm n)⁻¹) ^ n = 1
  rw [inv_pow, shiftDownPerm_pow_self, inv_one]

/-- Iterating `shiftDownPerm n` `t` times fixes `r` iff `n ∣ t`. -/
theorem shiftDownPerm_pow_eq_self_iff {n : ℕ} (t : ℕ) (r : Fin n) :
    ((shiftDownPerm n) ^ t) r = r ↔ n ∣ t := by
  constructor
  · intro h
    have hval := congrArg Fin.val h
    rw [shiftDownPerm_pow_val] at hval
    have hmod0 : (r.val + t % n) % n = r.val := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, hval]
    have htlt : t % n < n := Nat.mod_lt t r.pos
    have : t % n = 0 := by
      by_cases hsum : r.val + t % n < n
      · rw [Nat.mod_eq_of_lt hsum] at hmod0; omega
      · have hsub : (r.val + t % n) % n = r.val + t % n - n := by
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        rw [hsub] at hmod0; omega
    exact Nat.dvd_of_mod_eq_zero this
  · rintro ⟨q, rfl⟩
    ext
    rw [shiftDownPerm_pow_val, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt r.isLt]

/-- Shift every card in a stack down by one row (the bottom card wraps to the top; Step 6). -/
def shiftDown {n : ℕ} (s : CardStack n) : CardStack n :=
  s ∘ shiftUpPerm n

/-- Shift every card in a stack up by one row (the top card wraps to the bottom; Steps 7–8). -/
def shiftUp {n : ℕ} (s : CardStack n) : CardStack n :=
  s ∘ shiftDownPerm n

/-- Evaluation formula for `shiftDown`. -/
theorem shiftDown_apply {n : ℕ} (s : CardStack n) (r : Fin n) :
    shiftDown s r = s (shiftUpPerm n r) := by
  rfl

/-- Evaluation formula for `shiftUp`. -/
theorem shiftUp_apply {n : ℕ} (s : CardStack n) (r : Fin n) :
    shiftUp s r = s (shiftDownPerm n r) := by
  rfl

/-- Shifting down moves `encodeFin n (some a)` to `encodeFin n (some (shiftDownPerm n a))`. -/
@[simp]
theorem shiftDown_encodeFin_some {n : ℕ} (a : Fin n) :
    shiftDown (encodeFin n (some a)) = encodeFin n (some (shiftDownPerm n a)) := by
  funext r
  simp only [shiftDown, Function.comp_apply, encodeFin_some_apply]
  have h : shiftUpPerm n r = a ↔ r = shiftDownPerm n a :=
    (shiftDownPerm n).symm_apply_eq
  simp [h]

/-- Shifting up moves `encodeFin n (some a)` to `encodeFin n (some (shiftUpPerm n a))`. -/
@[simp]
theorem shiftUp_encodeFin_some {n : ℕ} (a : Fin n) :
    shiftUp (encodeFin n (some a)) = encodeFin n (some (shiftUpPerm n a)) := by
  funext r
  simp only [shiftUp, Function.comp_apply, encodeFin_some_apply]
  have h : shiftDownPerm n r = a ↔ r = shiftUpPerm n a :=
    ((shiftDownPerm n).eq_symm_apply).symm
  simp [h]

/-- Shifting down leaves the all-spades stack `encodeFin n none` unchanged. -/
@[simp]
theorem shiftDown_encodeFin_none (n : ℕ) : shiftDown (encodeFin n none) = encodeFin n none := by
  funext r
  simp [shiftDown]

/-- Shifting up leaves the all-spades stack `encodeFin n none` unchanged. -/
@[simp]
theorem shiftUp_encodeFin_none (n : ℕ) : shiftUp (encodeFin n none) = encodeFin n none := by
  funext r
  simp [shiftUp]

/-- Shifting up cancels shifting down. -/
@[simp]
theorem shiftUp_shiftDown {n : ℕ} (s : CardStack n) : shiftUp (shiftDown s) = s := by
  funext r
  simp [shiftUp, shiftDown]

/-- Shifting down cancels shifting up. -/
@[simp]
theorem shiftDown_shiftUp {n : ℕ} (s : CardStack n) : shiftDown (shiftUp s) = s := by
  funext r
  simp [shiftUp, shiftDown]

/-- Powers of `shiftDownPerm n` commute with `shiftDown` on stacks. -/
theorem shiftDown_comp_pow {n : ℕ} (s : CardStack n) (k : ℕ) :
    shiftDown s ∘ ⇑((shiftDownPerm n) ^ k) = shiftDown (s ∘ ⇑((shiftDownPerm n) ^ k)) := by
  funext r
  simp only [shiftDown, Function.comp_apply]
  congr 1
  change (shiftDownPerm n)⁻¹ (((shiftDownPerm n) ^ k) r) =
    ((shiftDownPerm n) ^ k) ((shiftDownPerm n)⁻¹ r)
  have hcomm : (shiftDownPerm n)⁻¹ * (shiftDownPerm n) ^ k =
      (shiftDownPerm n) ^ k * (shiftDownPerm n)⁻¹ :=
    (Commute.refl (shiftDownPerm n)).pow_right k |>.inv_left
  exact congrArg (fun p : Equiv.Perm (Fin n) ↦ p r) hcomm

/-- Powers of `shiftDownPerm n` commute with `shiftUp` on stacks. -/
theorem shiftUp_comp_pow {n : ℕ} (s : CardStack n) (k : ℕ) :
    shiftUp s ∘ ⇑((shiftDownPerm n) ^ k) = shiftUp (s ∘ ⇑((shiftDownPerm n) ^ k)) := by
  funext r
  simp only [shiftUp, Function.comp_apply]
  congr 1
  have hcomm : shiftDownPerm n * (shiftDownPerm n) ^ k =
      (shiftDownPerm n) ^ k * shiftDownPerm n :=
    (Commute.refl (shiftDownPerm n)).pow_right k
  exact congrArg (fun p : Equiv.Perm (Fin n) ↦ p r) hcomm

/-! ### Shared Steps 5–8 Adjacent-Number Verification Subprotocol -/

/-- Whether a two-column matrix of suits contains a row with two hearts. -/
@[expose]
def hasMatchingHeartRow {n : ℕ} (mat : Fin n → Suit × Suit) : Prop :=
  ∃ r : Fin n, (mat r).1 = .heart ∧ (mat r).2 = .heart

instance {n : ℕ} (mat : Fin n → Suit × Suit) : Decidable (hasMatchingHeartRow mat) :=
  inferInstanceAs (Decidable (∃ r : Fin n, (mat r).1 = .heart ∧ (mat r).2 = .heart))

/-- Row-permuting a two-column matrix preserves whether there is a row with two hearts. -/
theorem hasMatchingHeartRow_comp_perm {n : ℕ} (mat : Fin n → Suit × Suit)
    (σ : Equiv.Perm (Fin n)) :
    hasMatchingHeartRow (mat ∘ σ) ↔ hasMatchingHeartRow mat := by
  constructor
  · rintro ⟨r, h1, h2⟩; exact ⟨σ r, h1, h2⟩
  · rintro ⟨r, h1, h2⟩; exact ⟨σ.symm r, by simp [h1], by simp [h2]⟩

/-- Deterministic acceptance condition of the Steps 6–8 adjacent-number check:
either shifting `s₂` down by one row or shifting `s₂` up by one row aligns a heart of `s₂` with
a heart of `s₁`. -/
@[expose]
def adjacentCheckPasses {n : ℕ} (s₁ s₂ : CardStack n) : Prop :=
  hasMatchingHeartRow (fun r ↦ (s₁ r, shiftDown s₂ r)) ∨
    hasMatchingHeartRow (fun r ↦ (s₁ r, shiftUp s₂ r))

instance {n : ℕ} (s₁ s₂ : CardStack n) : Decidable (adjacentCheckPasses s₁ s₂) :=
  inferInstanceAs
    (Decidable (hasMatchingHeartRow (fun r ↦ (s₁ r, shiftDown s₂ r)) ∨
      hasMatchingHeartRow (fun r ↦ (s₁ r, shiftUp s₂ r))))

/-- The Steps 6–8 adjacent-number acceptance predicate is symmetric in the two stacks. -/
theorem adjacentCheckPasses_comm {n : ℕ} (s₁ s₂ : CardStack n) :
    adjacentCheckPasses s₁ s₂ ↔ adjacentCheckPasses s₂ s₁ := by
  have hswap : ∀ (a b : CardStack n),
      hasMatchingHeartRow (fun r ↦ (a r, shiftDown b r)) ↔
        hasMatchingHeartRow (fun r ↦ (b r, shiftUp a r)) := by
    intro a b
    constructor
    · rintro ⟨r, h1, h2⟩
      refine ⟨shiftUpPerm n r, h2, ?_⟩
      simpa [shiftUp] using h1
    · rintro ⟨r, h1, h2⟩
      refine ⟨shiftDownPerm n r, ?_, ?_⟩
      · simpa [shiftUp] using h2
      · simpa [shiftDown] using h1
  unfold adjacentCheckPasses
  rw [hswap s₁ s₂, ← hswap s₂ s₁, or_comm]

/-- Two valid encodings `encodeFin n a` and `encodeFin n b` pass the Steps 6–8 adjacent-number
check iff both encode nonzero numbers `x, y : Fin n` that are consecutive modulo `n`. -/
theorem adjacentCheckPasses_encodeFin_iff {n : ℕ} (a b : Option (Fin n)) :
    adjacentCheckPasses (encodeFin n a) (encodeFin n b) ↔
      ∃ x y : Fin n, a = some x ∧ b = some y ∧
        (x = shiftDownPerm n y ∨ x = shiftUpPerm n y) := by
  cases a with
  | none =>
    simp [adjacentCheckPasses, hasMatchingHeartRow]
  | some x =>
    cases b with
    | none =>
      simp [adjacentCheckPasses, hasMatchingHeartRow]
    | some y =>
      simp only [adjacentCheckPasses, hasMatchingHeartRow, shiftDown_encodeFin_some,
        shiftUp_encodeFin_some, encodeFin_some_apply, Option.some.injEq]
      constructor
      · rintro (⟨r, hr1, hr2⟩ | ⟨r, hr1, hr2⟩)
        · have hrx : r = x := by by_contra h; simp [h] at hr1
          have hry : r = shiftDownPerm n y := by by_contra h; simp [h] at hr2
          exact ⟨x, y, rfl, rfl, Or.inl (hrx.symm.trans hry)⟩
        · have hrx : r = x := by by_contra h; simp [h] at hr1
          have hry : r = shiftUpPerm n y := by by_contra h; simp [h] at hr2
          exact ⟨x, y, rfl, rfl, Or.inr (hrx.symm.trans hry)⟩
      · rintro ⟨x', y', hx, hy, hstep⟩
        subst hx; subst hy
        rcases hstep with rfl | rfl
        · exact Or.inl ⟨shiftDownPerm n y, by simp⟩
        · exact Or.inr ⟨shiftUpPerm n y, by simp⟩

/-- Observable verifier transcript of the Steps 6–8 adjacent-number check on Matrix 2:
- `step7Matrix`: face-up columns 1 and 2 revealed after the Step 7 row scramble shuffle.
- `step7Index`: face-up column 0 indexing cards revealed after the Step 7 post-check shuffle.
- `step8`: `none` if Step 7 already accepted; otherwise `some (mat₂, optIdx₂)` where `mat₂` is
  the Step 8 revealed matrix and `optIdx₂` is `some idx₂` if Step 8 accepted (revealing column 0
  after the post-check shuffle) or `none` if Step 8 rejected and terminated. -/
@[ext]
structure AdjacentCheckTranscript (n : ℕ) : Type where
  /-- Face-up cards in columns 1 and 2 revealed in Step 7. -/
  step7Matrix : Fin n → Suit × Suit
  /-- Face-up indexing cards in column 0 revealed at the end of Step 7. -/
  step7Index : Equiv.Perm (Fin n)
  /-- Optional Step 8 transcript (present iff Step 7 did not find a matching heart row). -/
  step8 : Option ((Fin n → Suit × Suit) × Option (Equiv.Perm (Fin n)))
  deriving DecidableEq

/-- Equivalence between `AdjacentCheckTranscript n` and its underlying product type. -/
def adjacentCheckTranscriptEquiv (n : ℕ) :
    AdjacentCheckTranscript n ≃
      (Fin n → Suit × Suit) × Equiv.Perm (Fin n) ×
        Option ((Fin n → Suit × Suit) × Option (Equiv.Perm (Fin n))) where
  toFun tr := (tr.step7Matrix, tr.step7Index, tr.step8)
  invFun p := ⟨p.1, p.2.1, p.2.2⟩
  left_inv tr := by cases tr; rfl
  right_inv p := by rcases p with ⟨_, _, _⟩; rfl

noncomputable instance (n : ℕ) : Fintype (AdjacentCheckTranscript n) :=
  Fintype.ofEquiv _ (adjacentCheckTranscriptEquiv n).symm

/-- Whether the verifier accepts the Steps 6–8 transcript. -/
def AdjacentCheckTranscript.accepted {n : ℕ} (tr : AdjacentCheckTranscript n) : Bool :=
  if hasMatchingHeartRow tr.step7Matrix then
    true
  else
    match tr.step8 with
    | none => false
    | some (mat₂, _) => decide (hasMatchingHeartRow mat₂)

/-- The exact probability mass function of the verifier's view during Steps 6–8 on stacks
`s₁, s₂ : CardStack n`, using uniformly random row scramble shuffles. -/
noncomputable def adjacentCheckView {n : ℕ} (s₁ s₂ : CardStack n) :
    PMF (AdjacentCheckTranscript n) :=
  (Cslib.Probability.PMF.uniformOfFintype (Equiv.Perm (Fin n))).bind fun σ₁ ↦
    (Cslib.Probability.PMF.uniformOfFintype (Equiv.Perm (Fin n))).bind fun σ₁' ↦
      if hasMatchingHeartRow (fun r ↦ (s₁ (σ₁ r), shiftDown s₂ (σ₁ r))) then
        PMF.pure
          (AdjacentCheckTranscript.mk
            (fun r ↦ (s₁ (σ₁ r), shiftDown s₂ (σ₁ r))) (σ₁'.trans σ₁) none)
      else
        (Cslib.Probability.PMF.uniformOfFintype (Equiv.Perm (Fin n))).bind fun σ₂ ↦
          if hasMatchingHeartRow (fun r ↦ (s₁ (σ₂ r), shiftUp s₂ (σ₂ r))) then
            (Cslib.Probability.PMF.uniformOfFintype (Equiv.Perm (Fin n))).map fun σ₂' ↦
              AdjacentCheckTranscript.mk
                (fun r ↦ (s₁ (σ₁ r), shiftDown s₂ (σ₁ r)))
                (σ₁'.trans σ₁)
                (some (fun r ↦ (s₁ (σ₂ r), shiftUp s₂ (σ₂ r)), some (σ₂'.trans σ₂)))
          else
            PMF.pure
              (AdjacentCheckTranscript.mk
                (fun r ↦ (s₁ (σ₁ r), shiftDown s₂ (σ₁ r)))
                (σ₁'.trans σ₁)
                (some (fun r ↦ (s₁ (σ₂ r), shiftUp s₂ (σ₂ r)), none)))

/-- Every transcript in the support of `adjacentCheckView s₁ s₂` has `accepted = true` iff
`adjacentCheckPasses s₁ s₂`. -/
theorem mem_support_adjacentCheckView_accepted {n : ℕ} (s₁ s₂ : CardStack n)
    {tr : AdjacentCheckTranscript n} (htr : tr ∈ (adjacentCheckView s₁ s₂).support) :
    tr.accepted = true ↔ adjacentCheckPasses s₁ s₂ := by
  simp only [adjacentCheckView, PMF.mem_support_bind_iff,
    Cslib.Probability.PMF.mem_support_uniformOfFintype, true_and] at htr
  rcases htr with ⟨σ₁, σ₁', htr⟩
  by_cases h1 : hasMatchingHeartRow (fun r ↦ (s₁ (σ₁ r), shiftDown s₂ (σ₁ r)))
  · simp only [h1, ↓reduceIte, PMF.mem_support_pure_iff] at htr
    subst htr
    have h1' : hasMatchingHeartRow (fun r ↦ (s₁ r, shiftDown s₂ r)) :=
      (hasMatchingHeartRow_comp_perm (fun r ↦ (s₁ r, shiftDown s₂ r)) σ₁).mp h1
    simp [AdjacentCheckTranscript.accepted, h1, adjacentCheckPasses, h1']
  · simp only [h1, ↓reduceIte, PMF.mem_support_bind_iff,
      Cslib.Probability.PMF.mem_support_uniformOfFintype, true_and] at htr
    rcases htr with ⟨σ₂, htr⟩
    have h1' : ¬ hasMatchingHeartRow (fun r ↦ (s₁ r, shiftDown s₂ r)) := by
      intro h
      exact h1 ((hasMatchingHeartRow_comp_perm (fun r ↦ (s₁ r, shiftDown s₂ r)) σ₁).mpr h)
    by_cases h2 : hasMatchingHeartRow (fun r ↦ (s₁ (σ₂ r), shiftUp s₂ (σ₂ r)))
    · simp only [h2, ↓reduceIte, PMF.mem_support_map_iff,
        Cslib.Probability.PMF.mem_support_uniformOfFintype, true_and] at htr
      rcases htr with ⟨σ₂', rfl⟩
      have h2' : hasMatchingHeartRow (fun r ↦ (s₁ r, shiftUp s₂ r)) :=
        (hasMatchingHeartRow_comp_perm (fun r ↦ (s₁ r, shiftUp s₂ r)) σ₂).mp h2
      simp [AdjacentCheckTranscript.accepted, h1, h2, adjacentCheckPasses, h2']
    · simp only [h2, ↓reduceIte, PMF.mem_support_pure_iff] at htr
      subst htr
      have h2' : ¬ hasMatchingHeartRow (fun r ↦ (s₁ r, shiftUp s₂ r)) := by
        intro h
        exact h2 ((hasMatchingHeartRow_comp_perm (fun r ↦ (s₁ r, shiftUp s₂ r)) σ₂).mpr h)
      simp [AdjacentCheckTranscript.accepted, h1, h2, adjacentCheckPasses, h1', h2']

/-- Auxiliary `PMF` symmetry lemma: post-composing a uniform bijection by a fixed permutation
leaves the distribution uniform. -/
theorem uniformOfFintype_bind_trans_equiv {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] [Nonempty (α ≃ β)] (e : Equiv.Perm β) {γ : Type*}
    (f : (α ≃ β) → PMF γ) :
    (Cslib.Probability.PMF.uniformOfFintype (α ≃ β)).bind (fun π ↦ f (π.trans e)) =
      (Cslib.Probability.PMF.uniformOfFintype (α ≃ β)).bind f := by
  let eqv : (α ≃ β) ≃ (α ≃ β) :=
    { toFun := fun π ↦ π.trans e
      invFun := fun π ↦ π.trans e.symm
      left_inv := fun π ↦ by ext x; simp
      right_inv := fun π ↦ by ext x; simp }
  exact Cslib.Probability.PMF.uniformOfFintype_bind_equiv eqv f

/-- Auxiliary `PMF` symmetry lemma: right-multiplying a uniform permutation `σ'` by a fixed
bijection `π` yields a uniform bijection independent of `π`. -/
theorem uniformOfFintype_bind_trans_fixed {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] [Nonempty (α ≃ β)] (π : α ≃ β) {γ : Type*}
    (f : (α ≃ β) → PMF γ) :
    (Cslib.Probability.PMF.uniformOfFintype (Equiv.Perm α)).bind (fun σ' ↦ f (σ'.trans π)) =
      (Cslib.Probability.PMF.uniformOfFintype (α ≃ β)).bind f := by
  let eqv : Equiv.Perm α ≃ (α ≃ β) :=
    { toFun := fun σ' ↦ σ'.trans π
      invFun := fun τ ↦ τ.trans π.symm
      left_inv := fun σ' ↦ by ext x; simp
      right_inv := fun τ ↦ by ext x; simp }
  exact Cslib.Probability.PMF.uniformOfFintype_bind_bijective eqv.bijective (fun _ ↦ rfl)

/-- Key zero-knowledge symmetry lemma for Steps 6–8: simultaneously rotating both stacks by any
cyclic shift `(shiftDownPerm n) ^ k` leaves the entire Steps 6–8 transcript distribution
identically unchanged. -/
theorem adjacentCheckView_comp_pow {n : ℕ} (s₁ s₂ : CardStack n) (k : ℕ) :
    adjacentCheckView (s₁ ∘ ⇑((shiftDownPerm n) ^ k)) (s₂ ∘ ⇑((shiftDownPerm n) ^ k)) =
      adjacentCheckView s₁ s₂ := by
  let τ : Equiv.Perm (Fin n) := (shiftDownPerm n) ^ k
  let step8Body : (Fin n → Suit × Suit) → Equiv.Perm (Fin n) → CardStack n → CardStack n →
      Equiv.Perm (Fin n) → PMF (AdjacentCheckTranscript n) :=
    fun mat₁ idx₁ t₁ t₂ σ₂ ↦
      if hasMatchingHeartRow (fun r ↦ (t₁ (σ₂ r), shiftUp t₂ (σ₂ r))) then
        (Cslib.Probability.PMF.uniformOfFintype (Equiv.Perm (Fin n))).map fun idx₂ ↦
          AdjacentCheckTranscript.mk mat₁ idx₁
            (some (fun r ↦ (t₁ (σ₂ r), shiftUp t₂ (σ₂ r)), some idx₂))
      else
        PMF.pure (AdjacentCheckTranscript.mk mat₁ idx₁
          (some (fun r ↦ (t₁ (σ₂ r), shiftUp t₂ (σ₂ r)), none)))
  let step7Body : CardStack n → CardStack n → Equiv.Perm (Fin n) →
      PMF (AdjacentCheckTranscript n) :=
    fun t₁ t₂ σ₁ ↦
      (Cslib.Probability.PMF.uniformOfFintype (Equiv.Perm (Fin n))).bind fun idx₁ ↦
        if hasMatchingHeartRow (fun r ↦ (t₁ (σ₁ r), shiftDown t₂ (σ₁ r))) then
          PMF.pure (AdjacentCheckTranscript.mk
            (fun r ↦ (t₁ (σ₁ r), shiftDown t₂ (σ₁ r))) idx₁ none)
        else
          (Cslib.Probability.PMF.uniformOfFintype (Equiv.Perm (Fin n))).bind
            (step8Body (fun r ↦ (t₁ (σ₁ r), shiftDown t₂ (σ₁ r))) idx₁ t₁ t₂)
  have hInner : ∀ (t₁ t₂ : CardStack n),
      adjacentCheckView t₁ t₂ =
        (Cslib.Probability.PMF.uniformOfFintype (Equiv.Perm (Fin n))).bind (step7Body t₁ t₂) := by
    intro t₁ t₂
    unfold adjacentCheckView
    congr 1
    funext σ₁
    refine (uniformOfFintype_bind_trans_fixed σ₁ (fun idx₁ ↦
      if hasMatchingHeartRow (fun r ↦ (t₁ (σ₁ r), shiftDown t₂ (σ₁ r))) then
        PMF.pure
          (AdjacentCheckTranscript.mk
            (fun r ↦ (t₁ (σ₁ r), shiftDown t₂ (σ₁ r))) idx₁ none)
      else
        (Cslib.Probability.PMF.uniformOfFintype (Equiv.Perm (Fin n))).bind fun σ₂ ↦
          if hasMatchingHeartRow (fun r ↦ (t₁ (σ₂ r), shiftUp t₂ (σ₂ r))) then
            (Cslib.Probability.PMF.uniformOfFintype (Equiv.Perm (Fin n))).map fun σ₂' ↦
              AdjacentCheckTranscript.mk
                (fun r ↦ (t₁ (σ₁ r), shiftDown t₂ (σ₁ r)))
                idx₁
                (some (fun r ↦ (t₁ (σ₂ r), shiftUp t₂ (σ₂ r)), some (σ₂'.trans σ₂)))
          else
            PMF.pure
              (AdjacentCheckTranscript.mk
                (fun r ↦ (t₁ (σ₁ r), shiftDown t₂ (σ₁ r)))
                idx₁
                (some (fun r ↦ (t₁ (σ₂ r), shiftUp t₂ (σ₂ r)), none))))).trans ?_
    congr 1
    funext idx₁
    split_ifs with h1
    · rfl
    · congr 1
      funext σ₂
      dsimp only [step8Body]
      split_ifs with h2
      · simp only [PMF.map]
        exact uniformOfFintype_bind_trans_fixed σ₂
          (fun idx₂ ↦ PMF.pure (AdjacentCheckTranscript.mk
            (fun r ↦ (t₁ (σ₁ r), shiftDown t₂ (σ₁ r))) idx₁
            (some (fun r ↦ (t₁ (σ₂ r), shiftUp t₂ (σ₂ r)), some idx₂))))
      · rfl
  change adjacentCheckView (s₁ ∘ ⇑τ) (s₂ ∘ ⇑τ) = adjacentCheckView s₁ s₂
  rw [hInner (s₁ ∘ ⇑τ) (s₂ ∘ ⇑τ), hInner s₁ s₂]
  have hstep7 : step7Body (s₁ ∘ ⇑τ) (s₂ ∘ ⇑τ) = fun σ₁ ↦ step7Body s₁ s₂ (σ₁.trans τ) := by
    funext σ₁
    dsimp only [step7Body]
    have hmat₁ : (fun r ↦ ((s₁ ∘ ⇑τ) (σ₁ r), shiftDown (s₂ ∘ ⇑τ) (σ₁ r))) =
        (fun r ↦ (s₁ ((σ₁.trans τ) r), shiftDown s₂ ((σ₁.trans τ) r))) := by
      funext r
      have hs₂ := congrFun (shiftDown_comp_pow s₂ k) (σ₁ r)
      exact Prod.ext rfl hs₂.symm
    simp only [hmat₁]
    congr 1
    funext idx₁
    split_ifs with h1
    · rfl
    · have hstep8 :
          step8Body (fun r ↦ (s₁ ((σ₁.trans τ) r), shiftDown s₂ ((σ₁.trans τ) r))) idx₁
              (s₁ ∘ ⇑τ) (s₂ ∘ ⇑τ) =
            fun σ₂ ↦
              step8Body (fun r ↦ (s₁ ((σ₁.trans τ) r), shiftDown s₂ ((σ₁.trans τ) r))) idx₁
                s₁ s₂ (σ₂.trans τ) := by
        funext σ₂
        dsimp only [step8Body]
        have hmat₂ : (fun r ↦ ((s₁ ∘ ⇑τ) (σ₂ r), shiftUp (s₂ ∘ ⇑τ) (σ₂ r))) =
            (fun r ↦ (s₁ ((σ₂.trans τ) r), shiftUp s₂ ((σ₂.trans τ) r))) := by
          funext r
          have hs₂ := congrFun (shiftUp_comp_pow s₂ k) (σ₂ r)
          exact Prod.ext rfl hs₂.symm
        simp only [hmat₂]
      rw [hstep8]
      exact uniformOfFintype_bind_trans_equiv τ _
  rw [hstep7]
  exact uniformOfFintype_bind_trans_equiv τ _

private lemma encodeFin_shift_to_zero {n : ℕ} (hn : 0 < n) (a : Fin n) :
    encodeFin n (some a) ∘ ⇑((shiftDownPerm n) ^ a.val) = encodeFin n (some ⟨0, hn⟩) ∧
      encodeFin n (some (shiftDownPerm n a)) ∘ ⇑((shiftDownPerm n) ^ a.val) =
        encodeFin n (some (shiftDownPerm n ⟨0, hn⟩)) := by
  have ha : ((shiftDownPerm n) ^ a.val) ⟨0, hn⟩ = a := by
    ext
    simpa [Nat.mod_eq_of_lt a.isLt] using shiftDownPerm_pow_val a.val ⟨0, hn⟩
  constructor
  · rw [encodeFin_some_comp]
    congr 2
    exact ((shiftDownPerm n ^ a.val).symm_apply_eq).mpr ha.symm
  · rw [encodeFin_some_comp]
    congr 2
    have hcomm : shiftDownPerm n * (shiftDownPerm n) ^ a.val =
        (shiftDownPerm n) ^ a.val * shiftDownPerm n :=
      (Commute.refl (shiftDownPerm n)).pow_right a.val
    have hstep : ((shiftDownPerm n) ^ a.val) (shiftDownPerm n ⟨0, hn⟩) = shiftDownPerm n a := by
      rw [← Equiv.Perm.mul_apply, ← hcomm, Equiv.Perm.mul_apply, ha]
    exact ((shiftDownPerm n ^ a.val).symm_apply_eq).mpr hstep.symm

/-- Corollary: for any `a : Fin n` (with `n ≥ 1`), the Steps 6–8 transcript on `(E_n(a), E_n(a+1))`
has the exact same distribution as on `(E_n(0), E_n(1))`. -/
theorem adjacentCheckView_encodeFin_succ {n : ℕ} (hn : 0 < n) (a : Fin n) :
    adjacentCheckView (encodeFin n (some a)) (encodeFin n (some (shiftDownPerm n a))) =
      adjacentCheckView (encodeFin n (some ⟨0, hn⟩))
        (encodeFin n (some (shiftDownPerm n ⟨0, hn⟩))) := by
  obtain ⟨h1, h2⟩ := encodeFin_shift_to_zero hn a
  rw [← h1, ← h2]
  exact (adjacentCheckView_comp_pow (encodeFin n (some a))
    (encodeFin n (some (shiftDownPerm n a))) a.val).symm

/-- Corollary: for any `a : Fin n` (with `n ≥ 1`), the Steps 6–8 transcript on `(E_n(a+1), E_n(a))`
has the exact same distribution as on `(E_n(1), E_n(0))`. -/
theorem adjacentCheckView_encodeFin_pred {n : ℕ} (hn : 0 < n) (a : Fin n) :
    adjacentCheckView (encodeFin n (some (shiftDownPerm n a))) (encodeFin n (some a)) =
      adjacentCheckView (encodeFin n (some (shiftDownPerm n ⟨0, hn⟩)))
        (encodeFin n (some ⟨0, hn⟩)) := by
  obtain ⟨h1, h2⟩ := encodeFin_shift_to_zero hn a
  rw [← h1, ← h2]
  exact (adjacentCheckView_comp_pow (encodeFin n (some (shiftDownPerm n a)))
    (encodeFin n (some a)) a.val).symm

/-! ### Independent Product of `PMF`s over a List -/

/-- Execute a list of independent `PMF`-valued steps and collect their outputs into a list. -/
noncomputable def pmfList {α : Type*} : List (PMF α) → PMF (List α)
  | [] => PMF.pure []
  | p :: ps => p.bind fun x ↦ (pmfList ps).map fun xs ↦ x :: xs

/-- Membership in the support of `pmfList` holds iff the output list has the same length and each
entry lies in the corresponding `PMF`'s support. -/
theorem mem_support_pmfList_iff {α : Type*} :
    ∀ {ps : List (PMF α)} {xs : List α},
      xs ∈ (pmfList ps).support ↔
        ∃ h : xs.length = ps.length,
          ∀ (i : Fin xs.length), xs[i] ∈ (ps[i.cast h]).support
  | [], [] => by simp [pmfList]
  | [], _ :: _ => by simp [pmfList]
  | _ :: _, [] => by simp [pmfList]
  | p :: ps, x :: xs => by
    simp only [pmfList, PMF.mem_support_bind_iff, PMF.mem_support_map_iff]
    constructor
    · rintro ⟨x', hx', xs', hxs', hcons⟩
      injection hcons with hx hxs
      subst hx; subst hxs
      obtain ⟨hlen, hmem⟩ := (mem_support_pmfList_iff (ps := ps) (xs := xs')).mp hxs'
      refine ⟨by simp [hlen], fun i ↦ ?_⟩
      cases i using Fin.cases with
      | zero => simpa using hx'
      | succ j => simpa using hmem j
    · rintro ⟨hlen, hmem⟩
      have hlen' : xs.length = ps.length := by simpa using hlen
      refine ⟨x, ?_, xs, ?_, rfl⟩
      · simpa using hmem ⟨0, by simp⟩
      · exact (mem_support_pmfList_iff (ps := ps) (xs := xs)).mpr
          ⟨hlen', fun j ↦ by simpa using hmem j.succ⟩

/-- Congruence lemma for `pmfList`: if two lists of `PMF`s are entrywise equal, their joint
distributions are equal. -/
theorem pmfList_congr {α : Type*} {ps qs : List (PMF α)} (h : ps = qs) :
    pmfList ps = pmfList qs :=
  congrArg pmfList h

/-- Canonical independent product of finitely many `PMF`s over a finite index type `ι`. -/
noncomputable def pmfPi {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ i, Fintype (α i)] (f : ∀ i, PMF (α i)) : PMF (∀ i, α i) :=
  PMF.ofFintype (fun g ↦ ∏ i : ι, f i (g i)) (by
    rw [← Fintype.prod_sum]
    refine Finset.prod_eq_one fun i _ ↦ ?_
    simpa [tsum_fintype] using (f i).tsum_coe)

/-- Evaluation formula for `pmfPi`. -/
@[simp]
theorem pmfPi_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ i, Fintype (α i)] (f : ∀ i, PMF (α i)) (g : ∀ i, α i) :
    pmfPi f g = ∏ i : ι, f i (g i) := by
  simp [pmfPi]

/-- Support characterization for `pmfPi`: a tuple lies in the support iff every coordinate lies
in the corresponding factor's support. -/
theorem mem_support_pmfPi_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ i, Fintype (α i)] (f : ∀ i, PMF (α i)) (g : ∀ i, α i) :
    g ∈ (pmfPi f).support ↔ ∀ i, g i ∈ (f i).support := by
  simp only [PMF.mem_support_iff, pmfPi_apply, Finset.prod_ne_zero_iff, Finset.mem_univ,
    forall_const]

/-- Congruence lemma for `pmfPi`. -/
theorem pmfPi_congr {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ i, Fintype (α i)] {f₁ f₂ : ∀ i, PMF (α i)}
    (h : ∀ i, f₁ i = f₂ i) : pmfPi f₁ = pmfPi f₂ := by
  congr 1
  exact funext h

/-- Independent pair product of two `PMF`s. -/
noncomputable def pmfProd {α β : Type*} (p : PMF α) (q : PMF β) : PMF (α × β) :=
  p.bind fun a ↦ q.map fun b ↦ (a, b)

/-- Support characterization for `pmfProd`. -/
theorem mem_support_pmfProd_iff {α β : Type*} (p : PMF α) (q : PMF β) (x : α × β) :
    x ∈ (pmfProd p q).support ↔ x.1 ∈ p.support ∧ x.2 ∈ q.support := by
  rcases x with ⟨a, b⟩
  simp only [pmfProd, PMF.mem_support_bind_iff, PMF.mem_support_map_iff]
  constructor
  · rintro ⟨a', ha', b', hb', hpair⟩
    injection hpair with h1 h2
    subst h1; subst h2
    exact ⟨ha', hb'⟩
  · rintro ⟨ha, hb⟩
    exact ⟨a, ha, b, hb, rfl⟩

/-- Congruence lemma for `pmfProd`. -/
theorem pmfProd_congr {α β : Type*} {p₁ p₂ : PMF α} {q₁ q₂ : PMF β}
    (hp : p₁ = p₂) (hq : q₁ = q₂) : pmfProd p₁ q₁ = pmfProd p₂ q₂ := by
  rw [hp, hq]

/-- Helper: given two distinct elements `a₁ ≠ a₂` and `b₁ ≠ b₂`, there exists a permutation
mapping `a₁ ↦ b₁` and `a₂ ↦ b₂`. -/
theorem exists_perm_map_pair {α : Type*}
    {a₁ a₂ b₁ b₂ : α} (ha : a₁ ≠ a₂) (hb : b₁ ≠ b₂) :
    ∃ σ : Equiv.Perm α, σ a₁ = b₁ ∧ σ a₂ = b₂ := by
  classical
  let τ₁ := Equiv.swap a₁ b₁
  let c := τ₁ a₂
  have hc : c ≠ b₁ := by
    intro h
    have : a₂ = a₁ := by
      have h' := congrArg τ₁ h
      simpa [c, τ₁] using h'
    exact ha this.symm
  let τ₂ := Equiv.swap c b₂
  refine ⟨τ₁.trans τ₂, ?_, ?_⟩
  · simp only [Equiv.trans_apply, τ₁, Equiv.swap_apply_left, τ₂]
    exact Equiv.swap_apply_of_ne_of_ne hc.symm hb
  · simp [Equiv.trans_apply, c, τ₂]

/-- Helper: given any two elements `a, b`, there exists a permutation mapping `a ↦ b`. -/
theorem exists_perm_map_single {α : Type*} (a b : α) :
    ∃ σ : Equiv.Perm α, σ a = b := by
  classical
  exact ⟨Equiv.swap a b, Equiv.swap_apply_left a b⟩

/-! ### Shared Global Stack Check (Step 11 of Section 2; Global Check of Sections 3–4) -/

/-- Well-formed global stack check: every edge stack is a valid `E_n` encoding (at most one heart)
and each nonzero encoding `E_n(i)` (`1 ≤ i ≤ n`) appears on exactly one edge. -/
def globalStackAccepts {E : Type*} [Fintype E] {n : ℕ} (stack : E → CardStack n) : Prop :=
  (∀ e : E, IsValidEncoding (stack e)) ∧
    ∀ i : Fin n, (Finset.univ.filter fun e : E ↦ stack e = encodeFin n (some i)).card = 1

/-- Characterization of `globalStackAccepts` in terms of encoding validity and unique occurrence
of each nonzero `E_n(i)`. -/
theorem globalStackAccepts_iff {E : Type*} [Fintype E] {n : ℕ} (stack : E → CardStack n) :
    globalStackAccepts stack ↔
      (∀ e : E, IsValidEncoding (stack e)) ∧
        ∀ i : Fin n, (Finset.univ.filter fun e : E ↦ stack e = encodeFin n (some i)).card = 1 := by
  rfl

/-- Equivalent row-and-column characterization of `globalStackAccepts`: every stack (column) is
a valid `E_n` encoding (at most one heart) and every row `i : Fin n` has exactly one heart across
all edges. -/
theorem globalStackAccepts_iff_valid_and_row_hearts {E : Type*} [Fintype E] {n : ℕ}
    (stack : E → CardStack n) :
    globalStackAccepts stack ↔
      (∀ e : E, IsValidEncoding (stack e)) ∧
        ∀ i : Fin n, (Finset.univ.filter fun e : E ↦ stack e i = .heart).card = 1 := by
  constructor
  · rintro ⟨hval, hcol⟩
    refine ⟨hval, fun i ↦ ?_⟩
    convert hcol i using 2
    ext e
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    obtain ⟨a, ha⟩ := hval e
    rw [ha]
    cases a with
    | none =>
      simp only [encodeFin_none_apply, reduceCtorEq, false_iff]
      intro h
      cases encodeFin_injective n h
    | some j =>
      constructor
      · intro h
        have hij : i = j := by
          by_contra hne
          simp [encodeFin_some_apply, hne] at h
        rw [hij]
      · intro h
        have hij : j = i := Option.some.inj (encodeFin_injective n h)
        rw [hij, encodeFin_some_self]
  · rintro ⟨hval, hrow⟩
    refine ⟨hval, fun i ↦ ?_⟩
    convert hrow i using 2
    ext e
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    obtain ⟨a, ha⟩ := hval e
    rw [ha]
    cases a with
    | none =>
      simp only [encodeFin_none_apply, reduceCtorEq, iff_false]
      intro h
      cases encodeFin_injective n h
    | some j =>
      constructor
      · intro h
        have hij : j = i := Option.some.inj (encodeFin_injective n h)
        rw [hij, encodeFin_some_self]
      · intro h
        have hij : i = j := by
          by_contra hne
          simp [encodeFin_some_apply, hne] at h
        rw [hij]

/-- Canonical ordering of `m` stacks of length `n` containing `E_n(1), ..., E_n(n)` in the first
`n` positions and `E_n(0)` in all remaining positions. -/
def canonicalGlobalStack (m n : ℕ) (idx : Fin m) : CardStack n :=
  if h : idx.val < n then encodeFin n (some ⟨idx.val, h⟩) else encodeFin n none

/-- Global stack check transcript distribution: lay out all stacks via a fixed public enumeration
`order : Fin m ≃ E`, apply a uniformly random scramble permutation `ρ : Equiv.Perm (Fin m)`, and
reveal all stacks. -/
noncomputable def globalStackView {E : Type*} {m n : ℕ}
    (order : Fin m ≃ E) (stack : E → CardStack n) : PMF (Fin m → CardStack n) :=
  (Cslib.Probability.PMF.uniformOfFintype (Equiv.Perm (Fin m))).map fun ρ r ↦
    stack (order (ρ r))

/-- Solution-independent simulator distribution for the global stack check. -/
noncomputable def canonicalGlobalView (m n : ℕ) : PMF (Fin m → CardStack n) :=
  (Cslib.Probability.PMF.uniformOfFintype (Equiv.Perm (Fin m))).map
    fun ρ r ↦ canonicalGlobalStack m n (ρ r)

/-- Any revealed global stack tuple in the support of `globalStackView order stack` satisfies
`globalStackAccepts` iff `stack` does. -/
theorem mem_support_globalStackView_accepts {E : Type*} [Fintype E] {m n : ℕ}
    (order : Fin m ≃ E) (stack : E → CardStack n) {view : Fin m → CardStack n}
    (hv : view ∈ (globalStackView order stack).support) :
    globalStackAccepts view ↔ globalStackAccepts stack := by
  simp only [globalStackView, PMF.mem_support_map_iff,
    Cslib.Probability.PMF.mem_support_uniformOfFintype, true_and] at hv
  rcases hv with ⟨ρ, rfl⟩
  let eqv : Fin m ≃ E := ρ.trans order
  have hbij : ∀ i : Fin n,
      (Finset.univ.filter fun r : Fin m ↦
          stack (order (ρ r)) = encodeFin n (some i)).card =
        (Finset.univ.filter fun e : E ↦ stack e = encodeFin n (some i)).card := by
    intro i
    refine Finset.card_bij (fun r _ ↦ eqv r) ?_ ?_ ?_
    · intro r hr
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
      exact hr
    · intro r₁ _ r₂ _ h; exact eqv.injective h
    · intro e he
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
      exact ⟨eqv.symm e, by simpa [eqv] using he, by simp⟩
  constructor <;> rintro ⟨hval, hcnt⟩
  · refine ⟨fun e ↦ by simpa [eqv] using hval (eqv.symm e), fun i ↦ ?_⟩
    rw [← hbij i, hcnt i]
  · refine ⟨fun r ↦ hval (order (ρ r)), fun i ↦ ?_⟩
    rw [hbij i, hcnt i]

/-- Zero-knowledge theorem for the global stack check: any stack assignment passing
`globalStackAccepts` produces the exact same revealed distribution as `canonicalGlobalView`,
independent of the secret assignment and the public enumeration `order`. -/
theorem globalStackView_eq_canonical {E : Type*} [Fintype E] {m n : ℕ}
    (order : Fin m ≃ E) (stack : E → CardStack n) (hacc : globalStackAccepts stack) :
    globalStackView order stack = canonicalGlobalView m n := by
  classical
  obtain ⟨hval, hcnt⟩ := hacc
  have hm : m = Fintype.card E := by
    simpa [Fintype.card_fin] using Fintype.card_congr order
  have hex : ∀ i : Fin n, ∃ e : E, stack e = encodeFin n (some i) := fun i ↦ by
    have hpos : 0 < (Finset.univ.filter fun e : E ↦ stack e = encodeFin n (some i)).card := by
      rw [hcnt i]; omega
    obtain ⟨e, he⟩ := Finset.card_pos.mp hpos
    exact ⟨e, (Finset.mem_filter.mp he).2⟩
  let pick : Fin n → E := fun i ↦ Classical.choose (hex i)
  have hpick_spec : ∀ i : Fin n, stack (pick i) = encodeFin n (some i) :=
    fun i ↦ Classical.choose_spec (hex i)
  have hpick_inj : Function.Injective pick := by
    intro i j hij
    have h := (hpick_spec i).symm.trans ((congrArg stack hij).trans (hpick_spec j))
    exact Option.some.inj (encodeFin_injective n h)
  have hpick_unique : ∀ (i : Fin n) (e : E), stack e = encodeFin n (some i) → e = pick i := by
    intro i e he
    have h1 : e ∈ Finset.univ.filter fun x : E ↦ stack x = encodeFin n (some i) := by simp [he]
    have h2 : pick i ∈ Finset.univ.filter fun x : E ↦ stack x = encodeFin n (some i) := by
      simp [hpick_spec i]
    have hcard := hcnt i
    by_contra hne
    have hlt : 1 < (Finset.univ.filter fun x : E ↦ stack x = encodeFin n (some i)).card :=
      Finset.one_lt_card.mpr ⟨e, h1, pick i, h2, hne⟩
    omega
  have hnle : n ≤ m := by
    rw [hm]
    simpa [Fintype.card_fin] using Fintype.card_le_of_injective pick hpick_inj
  let A : Finset (Fin m) := Finset.univ.filter fun idx ↦ idx.val < n
  let B : Finset E := Finset.univ.image pick
  have hAcard : A.card = n := by
    have hbij : A.card = (Finset.univ : Finset (Fin n)).card := by
      refine Finset.card_bij (fun idx hidx ↦ ⟨idx.val, (Finset.mem_filter.mp hidx).2⟩) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro a _ b _ h; exact Fin.ext (congrArg (fun x : Fin n ↦ x.val) h)
      · intro i _
        exact ⟨⟨i.val, lt_of_lt_of_le i.isLt hnle⟩, by simp [A, i.isLt], by ext; rfl⟩
    simpa using hbij
  have hBcard : B.card = n := by
    rw [Finset.card_image_of_injective _ hpick_inj, Finset.card_fin]
  have hAc_card : Aᶜ.card = Bᶜ.card := by
    rw [Finset.card_compl, Finset.card_compl, Fintype.card_fin, hAcard, hBcard]
    omega
  have heqvC : Nonempty (↥(Aᶜ) ≃ ↥(Bᶜ)) :=
    ⟨Fintype.equivOfCardEq (by rw [Fintype.card_coe, Fintype.card_coe, hAc_card])⟩
  obtain ⟨eC⟩ := heqvC
  let η : Fin m ≃ E :=
    { toFun := fun idx ↦
        if h : idx.val < n then pick ⟨idx.val, h⟩
        else (eC ⟨idx, Finset.mem_compl.mpr (by simp [A, h])⟩).1
      invFun := fun e ↦
        if h : e ∈ B then
          let i := Classical.choose (Finset.mem_image.mp h)
          ⟨i.val, lt_of_lt_of_le i.isLt hnle⟩
        else (eC.symm ⟨e, Finset.mem_compl.mpr h⟩).1
      left_inv := fun idx ↦ by
        by_cases h : idx.val < n
        · simp only [h, ↓reduceDIte]
          have hmem : pick ⟨idx.val, h⟩ ∈ B := Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩
          simp only [hmem, ↓reduceDIte]
          have hspec := (Classical.choose_spec (Finset.mem_image.mp hmem)).2
          have hi : Classical.choose (Finset.mem_image.mp hmem) = ⟨idx.val, h⟩ :=
            hpick_inj hspec
          ext
          exact congrArg (fun x : Fin n ↦ x.val) hi
        · simp only [h, ↓reduceDIte]
          have hidxA : idx ∈ Aᶜ := Finset.mem_compl.mpr (by simp [A, h])
          have hnotB : (eC ⟨idx, hidxA⟩).1 ∉ B := Finset.mem_compl.mp (eC ⟨idx, hidxA⟩).2
          simp only [hnotB, ↓reduceDIte]
          have hsub : (⟨(eC ⟨idx, hidxA⟩).1, Finset.mem_compl.mpr hnotB⟩ : ↥(Bᶜ)) =
              eC ⟨idx, hidxA⟩ := rfl
          rw [hsub, Equiv.symm_apply_apply]
      right_inv := fun e ↦ by
        by_cases h : e ∈ B
        · simp only [h, ↓reduceDIte]
          have hspec := (Classical.choose_spec (Finset.mem_image.mp h)).2
          have hlt : (Classical.choose (Finset.mem_image.mp h)).val < n :=
            (Classical.choose (Finset.mem_image.mp h)).isLt
          simp only [hlt, ↓reduceDIte]
          exact hspec
        · simp only [h, ↓reduceDIte]
          have heB : e ∈ Bᶜ := Finset.mem_compl.mpr h
          have hnotA : ¬ (eC.symm ⟨e, heB⟩).1.val < n := by
            have hm' : (eC.symm ⟨e, heB⟩).1 ∉ A := Finset.mem_compl.mp (eC.symm ⟨e, heB⟩).2
            simpa [A] using hm'
          simp only [hnotA, ↓reduceDIte]
          have hsub : (⟨(eC.symm ⟨e, heB⟩).1,
              Finset.mem_compl.mpr (by simp [A, hnotA])⟩ : ↥(Aᶜ)) = eC.symm ⟨e, heB⟩ := rfl
          rw [hsub, Equiv.apply_symm_apply] }
  have hη : ∀ idx : Fin m, stack (η idx) = canonicalGlobalStack m n idx := by
    intro idx
    unfold canonicalGlobalStack
    by_cases h : idx.val < n
    · simp only [η, Equiv.coe_fn_mk, h, ↓reduceDIte]
      exact hpick_spec ⟨idx.val, h⟩
    · simp only [η, Equiv.coe_fn_mk, h, ↓reduceDIte]
      have hidxA : idx ∈ Aᶜ := Finset.mem_compl.mpr (by simp [A, h])
      have hnotB : (eC ⟨idx, hidxA⟩).1 ∉ B := Finset.mem_compl.mp (eC ⟨idx, hidxA⟩).2
      obtain ⟨a, ha⟩ := hval (eC ⟨idx, hidxA⟩).1
      cases a with
      | none => exact ha
      | some i =>
        exfalso
        have heq := hpick_unique i _ ha
        exact hnotB (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, heq.symm⟩)
  unfold globalStackView canonicalGlobalView
  let σ : Equiv.Perm (Fin m) := η.trans order.symm
  let eqv : Equiv.Perm (Fin m) ≃ Equiv.Perm (Fin m) :=
    { toFun := fun ρ ↦ ρ.trans σ
      invFun := fun ρ ↦ ρ.trans σ.symm
      left_inv := fun ρ ↦ by ext x; simp
      right_inv := fun ρ ↦ by ext x; simp }
  conv_lhs => rw [← Cslib.Probability.PMF.uniformOfFintype_map_equiv eqv]
  rw [PMF.map_comp]
  congr 1
  funext ρ
  funext r
  simpa [eqv, σ] using hη (ρ r)

/-! ### Unified Cyclic-Labeling Walk Theorem -/

private lemma exists_other_neighbor {V : Type*} [Fintype V]
    {H : SimpleGraph V} [DecidableRel H.Adj]
    {u prev : V} (hdeg : H.degree u = 2) (hprev : H.Adj prev u) :
    ∃ next : V, H.Adj u next ∧ next ≠ prev := by
  classical
  have hmem : prev ∈ H.neighborFinset u := by
    rw [SimpleGraph.mem_neighborFinset]
    exact hprev.symm
  have hcard : (H.neighborFinset u).card = 2 := by
    rw [SimpleGraph.card_neighborFinset_eq_degree, hdeg]
  have hcard' : ((H.neighborFinset u).erase prev).card = 1 := by
    rw [Finset.card_erase_of_mem hmem, hcard]
  have hpos : 0 < ((H.neighborFinset u).erase prev).card := by omega
  obtain ⟨next, hnext⟩ := Finset.card_pos.mp hpos
  rw [Finset.mem_erase, SimpleGraph.mem_neighborFinset] at hnext
  exact ⟨next, hnext.2, hnext.1⟩

private lemma eq_of_degree_two {V : Type*} [Fintype V]
    {H : SimpleGraph V} [DecidableRel H.Adj]
    {u a b c : V} (hdeg : H.degree u = 2)
    (ha : H.Adj u a) (hb : H.Adj u b) (hc : H.Adj u c) (hab : a ≠ b) :
    c = a ∨ c = b := by
  classical
  have hsub : ({a, b} : Finset V) ⊆ H.neighborFinset u := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rw [SimpleGraph.mem_neighborFinset]
    rcases hx with rfl | rfl <;> assumption
  have hcard : ({a, b} : Finset V).card = (H.neighborFinset u).card := by
    rw [Finset.card_pair hab, SimpleGraph.card_neighborFinset_eq_degree, hdeg]
  have heq : ({a, b} : Finset V) = H.neighborFinset u :=
    Finset.eq_of_subset_of_card_le hsub hcard.ge
  have hcmem : c ∈ ({a, b} : Finset V) := by
    rw [heq, SimpleGraph.mem_neighborFinset]
    exact hc
  simpa using hcmem

private def walkFromSeq {V : Type*} {H : SimpleGraph V}
    (vert : ℕ → V) (hadj : ∀ t, H.Adj (vert t) (vert (t + 1))) :
    (start len : ℕ) → H.Walk (vert start) (vert (start + len))
  | _, 0 => Walk.nil
  | start, len + 1 =>
    Walk.cons (hadj start)
      ((walkFromSeq vert hadj (start + 1) len).copy rfl (by ring_nf))

private lemma walkFromSeq_length {V : Type*} {H : SimpleGraph V}
    (vert : ℕ → V) (hadj : ∀ t, H.Adj (vert t) (vert (t + 1))) (start len : ℕ) :
    (walkFromSeq vert hadj start len).length = len := by
  induction len generalizing start with
  | zero => rfl
  | succ len ih => simp [walkFromSeq, ih]

private lemma walkFromSeq_getVert {V : Type*} {H : SimpleGraph V}
    (vert : ℕ → V) (hadj : ∀ t, H.Adj (vert t) (vert (t + 1)))
    (start len i : ℕ) (hi : i ≤ len) :
    (walkFromSeq vert hadj start len).getVert i = vert (start + i) := by
  induction len generalizing start i with
  | zero =>
    have : i = 0 := by omega
    subst this; simp [walkFromSeq]
  | succ len ih =>
    cases i with
    | zero => simp [walkFromSeq]
    | succ i =>
      simp only [walkFromSeq, Walk.getVert_cons_succ, Walk.getVert_copy]
      rw [ih (start + 1) i (by omega)]
      congr 1
      omega

/-- Unified cyclic-labeling walk theorem powering both Hamiltonian-cycle soundness (Section 2)
and the no-cycles step of Flow Free and many-to-many `k`-disjoint path covers (Sections 3–4).

Given a finite simple graph `H`, a closed subset `S : Set V` on which every vertex has `H`-degree
`2`, a starting vertex `v₀ ∈ S`, a modulus `N ≥ 3`, and an edge labeling `lbl : Sym2 V → Fin N`
that is injective on `H`-edges inside `S` and assigns consecutive labels modulo `N` to the two
incident `H`-edges at every vertex of `S`, there exists a cycle `p : H.Walk v₀ v₀` of length `N`
contained in `S`. -/
theorem cyclicLabeling_walk_spec {V : Type*} [Fintype V]
    (H : SimpleGraph V) [DecidableRel H.Adj]
    (S : Set V) (hS_closed : ∀ u ∈ S, ∀ v, H.Adj u v → v ∈ S)
    (hS_deg : ∀ u ∈ S, H.degree u = 2)
    {N : ℕ} (hN : 3 ≤ N)
    (lbl : Sym2 V → Fin N)
    (hlbl_inj : ∀ e₁ e₂ : Sym2 V, e₁ ∈ H.edgeSet → e₂ ∈ H.edgeSet →
      (∀ x ∈ e₁, x ∈ S) → (∀ x ∈ e₂, x ∈ S) → lbl e₁ = lbl e₂ → e₁ = e₂)
    (hlbl_adj : ∀ u ∈ S, ∀ v w : V, H.Adj u v → H.Adj u w → v ≠ w →
      lbl s(u, v) = shiftDownPerm N (lbl s(u, w)) ∨
        lbl s(u, v) = shiftUpPerm N (lbl s(u, w)))
    (v₀ : V) (hv₀ : v₀ ∈ S) :
    ∃ p : H.Walk v₀ v₀, p.IsCycle ∧ p.length = N ∧ ∀ u ∈ p.support, u ∈ S := by
  classical
  -- Step 1: Pick a first neighbor `v₁` of `v₀` in `H` (possible since `H.degree v₀ = 2`).
  have hne_nb : (H.neighborFinset v₀).Nonempty := by
    rw [← Finset.card_pos, SimpleGraph.card_neighborFinset_eq_degree, hS_deg v₀ hv₀]
    omega
  obtain ⟨v₁, hv₁_mem⟩ := hne_nb
  have hv₀₁ : H.Adj v₀ v₁ := (SimpleGraph.mem_neighborFinset H v₀ v₁).mp hv₁_mem
  have hv₁S : v₁ ∈ S := hS_closed v₀ hv₀ v₁ hv₀₁
  -- Step 2: Build an infinite non-backtracking walk `(cur t, next t)` inside `S`.
  let state : Type _ := { p : V × V // p.1 ∈ S ∧ p.2 ∈ S ∧ H.Adj p.1 p.2 }
  let stepFn : state → state := fun s ↦
    let hEx := exists_other_neighbor (hS_deg s.1.2 s.2.2.1) s.2.2.2
    let z := Classical.choose hEx
    let hz := Classical.choose_spec hEx
    ⟨⟨s.1.2, z⟩, s.2.2.1, hS_closed s.1.2 s.2.2.1 z hz.1, hz.1⟩
  let seq : ℕ → state := fun t ↦ stepFn^[t] ⟨⟨v₀, v₁⟩, hv₀, hv₁S, hv₀₁⟩
  let vert : ℕ → V := fun t ↦ (seq t).1.1
  have hstep_fst : ∀ t, (seq (t + 1)).1.1 = (seq t).1.2 := by
    intro t
    simp only [seq, Function.iterate_succ_apply', stepFn]
  have hvert_S : ∀ t, vert t ∈ S := fun t ↦ (seq t).2.1
  have hvert_adj : ∀ t, H.Adj (vert t) (vert (t + 1)) := by
    intro t
    change H.Adj (seq t).1.1 (seq (t + 1)).1.1
    rw [hstep_fst t]
    exact (seq t).2.2.2
  have hnonback : ∀ t, vert (t + 2) ≠ vert t := by
    intro t
    change (seq (t + 2)).1.1 ≠ (seq t).1.1
    rw [hstep_fst (t + 1)]
    have hspec := Classical.choose_spec
      (exists_other_neighbor (hS_deg (seq t).1.2 (seq t).2.2.1) (seq t).2.2.2)
    simpa only [seq, Function.iterate_succ_apply', stepFn] using hspec.2
  have hv0_eq : vert 0 = v₀ := rfl
  -- Step 3: Analyze edge labels `elbl t := lbl s(vert t, vert (t + 1))`.
  let elbl : ℕ → Fin N := fun t ↦ lbl s(vert t, vert (t + 1))
  have helbl_step : ∀ t, elbl (t + 1) = shiftDownPerm N (elbl t) ∨
      elbl (t + 1) = shiftUpPerm N (elbl t) := by
    intro t
    have hadj1 : H.Adj (vert (t + 1)) (vert (t + 2)) := hvert_adj (t + 1)
    have hadj2 : H.Adj (vert (t + 1)) (vert t) := (hvert_adj t).symm
    have hsym : s(vert (t + 1), vert t) = s(vert t, vert (t + 1)) := Sym2.eq_swap
    simpa [elbl, hsym] using
      hlbl_adj (vert (t + 1)) (hvert_S (t + 1)) (vert (t + 2)) (vert t)
        hadj1 hadj2 (hnonback t)
  have hedge_in_S : ∀ t, ∀ x ∈ (s(vert t, vert (t + 1)) : Sym2 V), x ∈ S := by
    intro t x hx
    simp only [Sym2.mem_iff] at hx
    rcases hx with rfl | rfl
    · exact hvert_S t
    · exact hvert_S (t + 1)
  have helbl_two_ne : ∀ t, elbl (t + 2) ≠ elbl t := by
    intro t heq
    have hsym := hlbl_inj s(vert (t + 2), vert (t + 3)) s(vert t, vert (t + 1))
      (hvert_adj (t + 2)) (hvert_adj t) (hedge_in_S (t + 2)) (hedge_in_S t) heq
    rw [Sym2.eq_iff] at hsym
    rcases hsym with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact hnonback t h1
    · exact (hvert_adj (t + 1)).ne h1.symm
  -- Step 4: Constant direction of `elbl`: either always `+1` or always `-1`.
  have helbl_dir :
      (∀ t, elbl t = ((shiftDownPerm N) ^ t) (elbl 0)) ∨
        (∀ t, elbl t = ((shiftUpPerm N) ^ t) (elbl 0)) := by
    rcases helbl_step 0 with h0 | h0
    · left
      have hsucc : ∀ t, elbl (t + 1) = shiftDownPerm N (elbl t) := by
        intro t
        induction t with
        | zero => exact h0
        | succ t ih =>
          rcases helbl_step (t + 1) with hpos | hneg
          · exact hpos
          · exfalso
            apply helbl_two_ne t
            rw [hneg, ih, shiftUpPerm_shiftDownPerm]
      intro t
      induction t with
      | zero => simp
      | succ t ih =>
        rw [hsucc t, ih, pow_succ', Equiv.Perm.mul_apply]
    · right
      have hsucc : ∀ t, elbl (t + 1) = shiftUpPerm N (elbl t) := by
        intro t
        induction t with
        | zero => exact h0
        | succ t ih =>
          rcases helbl_step (t + 1) with hpos | hneg
          · exfalso
            apply helbl_two_ne t
            rw [hpos, ih, shiftDownPerm_shiftUpPerm]
          · exact hneg
      intro t
      induction t with
      | zero => simp
      | succ t ih =>
        rw [hsucc t, ih, pow_succ', Equiv.Perm.mul_apply]
  -- Step 5: Distinct labels on `0 ≤ i < j < N`, and periodicity at `N`.
  have helbl_inj_lt : ∀ i j, i < N → j < N → elbl i = elbl j → i = j := by
    intro i j hi hj heq
    suffices ∀ a b, a < b → b < N → elbl a ≠ elbl b by
      rcases lt_trichotomy i j with hlt | rfl | hgt
      · exact (this i j hlt hj heq).elim
      · rfl
      · exact (this j i hgt hi heq.symm).elim
    intro a b hab hb heqab
    rcases helbl_dir with hdown | hup
    · rw [hdown a, hdown b] at heqab
      have hdiff : ((shiftDownPerm N) ^ (b - a)) (elbl 0) = elbl 0 := by
        have hba : a + (b - a) = b := by omega
        have h1 : ((shiftDownPerm N) ^ a) (((shiftDownPerm N) ^ (b - a)) (elbl 0)) =
            ((shiftDownPerm N) ^ a) (elbl 0) := by
          rw [← Equiv.Perm.mul_apply, ← pow_add, hba]
          exact heqab.symm
        exact ((shiftDownPerm N) ^ a).injective h1
      have hdvd : N ∣ (b - a) := (shiftDownPerm_pow_eq_self_iff (b - a) (elbl 0)).mp hdiff
      have := Nat.le_of_dvd (by omega) hdvd
      omega
    · rw [hup a, hup b] at heqab
      have hdiff : ((shiftDownPerm N) ^ (b - a)) (elbl 0) = elbl 0 := by
        have hba : a + (b - a) = b := by omega
        have h1 : ((shiftUpPerm N) ^ a) (((shiftUpPerm N) ^ (b - a)) (elbl 0)) =
            ((shiftUpPerm N) ^ a) (elbl 0) := by
          rw [← Equiv.Perm.mul_apply, ← pow_add, hba]
          exact heqab.symm
        have h2 : ((shiftUpPerm N) ^ (b - a)) (elbl 0) = elbl 0 :=
          ((shiftUpPerm N) ^ a).injective h1
        have h3 := congrArg ((shiftDownPerm N) ^ (b - a)) h2
        have hinv : (shiftDownPerm N) ^ (b - a) * (shiftUpPerm N) ^ (b - a) = 1 := by
          change (shiftDownPerm N) ^ (b - a) * ((shiftDownPerm N)⁻¹) ^ (b - a) = 1
          rw [inv_pow, mul_inv_cancel]
        rw [← Equiv.Perm.mul_apply, hinv, Equiv.Perm.coe_one, id_eq] at h3
        exact h3.symm
      have hdvd : N ∣ (b - a) := (shiftDownPerm_pow_eq_self_iff (b - a) (elbl 0)).mp hdiff
      have := Nat.le_of_dvd (by omega) hdvd
      omega
  have helbl_N : elbl N = elbl 0 := by
    rcases helbl_dir with hdown | hup
    · rw [hdown N, hdown 0, shiftDownPerm_pow_self]; simp
    · rw [hup N, hup 0, shiftUpPerm_pow_self]; simp
  have hedge_inj_lt : ∀ i j, i < N → j < N →
      s(vert i, vert (i + 1)) = s(vert j, vert (j + 1)) → i = j := by
    intro i j hi hj heq
    exact helbl_inj_lt i j hi hj (congrArg lbl heq)
  -- Step 6: Vertices `vert 0, ..., vert (N - 1)` are pairwise distinct.
  have hvert_inj_lt : ∀ i j, i < N → j < N → vert i = vert j → i = j := by
    suffices ∀ i j, i < j → j < N → vert i ≠ vert j by
      intro i j hi hj heq
      rcases lt_trichotomy i j with hlt | rfl | hgt
      · exact (this i j hlt hj heq).elim
      · rfl
      · exact (this j i hgt hi heq.symm).elim
    intro i j hij hj heq
    have hdegj : H.degree (vert j) = 2 := hS_deg (vert j) (hvert_S j)
    have hadj_jm1 : H.Adj (vert j) (vert (j - 1)) := by
      have hj1 : j - 1 + 1 = j := by omega
      have h := (hvert_adj (j - 1)).symm
      rwa [hj1] at h
    have hadj_jp1 : H.Adj (vert j) (vert (j + 1)) := hvert_adj j
    have hne_j : vert (j - 1) ≠ vert (j + 1) := by
      have hj2 : j - 1 + 2 = j + 1 := by omega
      have h := hnonback (j - 1)
      rw [hj2] at h
      exact h.symm
    have hadj_ip1 : H.Adj (vert j) (vert (i + 1)) := heq ▸ hvert_adj i
    rcases eq_of_degree_two hdegj hadj_jm1 hadj_jp1 hadj_ip1 hne_j with hcase1 | hcase2
    · have hedge : s(vert i, vert (i + 1)) = s(vert (j - 1), vert j) := by
        rw [heq, hcase1, Sym2.eq_swap]
      have hj1 : j - 1 + 1 = j := by omega
      rw [← hj1] at hedge
      have hi_eq : i = j - 1 := hedge_inj_lt i (j - 1) (by omega) (by omega) hedge
      have hji : j = i + 1 := by omega
      rw [hji] at heq
      exact (hvert_adj i).ne heq
    · have hedge : s(vert i, vert (i + 1)) = s(vert j, vert (j + 1)) := by
        rw [heq, hcase2]
      have hi_eq : i = j := hedge_inj_lt i j (by omega) hj hedge
      omega
  -- Step 7: `vert N = vert 0`.
  have hvert_N : vert N = vert 0 := by
    have hedgeN : s(vert N, vert (N + 1)) = s(vert 0, vert 1) :=
      hlbl_inj _ _ (hvert_adj N) (hvert_adj 0) (hedge_in_S N) (hedge_in_S 0) helbl_N
    rw [Sym2.eq_iff] at hedgeN
    rcases hedgeN with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact h1
    · exfalso
      have hdeg1 : H.degree (vert 1) = 2 := hS_deg (vert 1) (hvert_S 1)
      have hadj0 : H.Adj (vert 1) (vert 0) := (hvert_adj 0).symm
      have hadj2 : H.Adj (vert 1) (vert 2) := hvert_adj 1
      have hne02 : vert 0 ≠ vert 2 := (hnonback 0).symm
      have hadjNm1 : H.Adj (vert 1) (vert (N - 1)) := by
        have hN1 : N - 1 + 1 = N := by omega
        have h := (hvert_adj (N - 1)).symm
        rw [hN1, h1] at h
        exact h
      rcases eq_of_degree_two hdeg1 hadj0 hadj2 hadjNm1 hne02 with h0 | h2
      · have := hvert_inj_lt (N - 1) 0 (by omega) (by omega) h0
        omega
      · have hN1 : N - 1 + 1 = N := by omega
        have hedge : s(vert (N - 1), vert (N - 1 + 1)) = s(vert 1, vert 2) := by
          rw [hN1, h2, h1, Sym2.eq_swap]
        have := hedge_inj_lt (N - 1) 1 (by omega) (by omega) hedge
        omega
  -- Step 8: Build the `H.Walk` from `vert 0` to `vert N = vert 0`.
  let w : H.Walk (vert 0) (vert (0 + N)) := walkFromSeq vert hvert_adj 0 N
  let p : H.Walk v₀ v₀ := w.copy hv0_eq (by simpa only [Nat.zero_add] using hvert_N.trans hv0_eq)
  have hp_len : p.length = N := by
    simp [p, w, walkFromSeq_length]
  have hne : ¬ p.Nil := by
    rw [← Walk.length_eq_zero_iff, hp_len]; omega
  have hp_tail_path : p.tail.IsPath := by
    rw [Walk.isPath_iff_injective_get_support]
    intro ⟨i, hi⟩ ⟨j, hj⟩ hij
    have htail_len : p.tail.length = N - 1 := by
      have := Walk.length_tail_add_one hne
      omega
    have hget_tail : ∀ m (hm : m < p.tail.support.length),
        p.tail.support.get ⟨m, hm⟩ = vert (m + 1) := by
      intro m hm
      rw [← Walk.getVert_comp_val_eq_get_support]
      change p.tail.getVert m = vert (m + 1)
      rw [Walk.getVert_tail]
      have hcopy : p.getVert (m + 1) = w.getVert (m + 1) := by simp [p]
      rw [Walk.length_support, htail_len] at hm
      rw [hcopy]
      simpa only [Nat.zero_add] using walkFromSeq_getVert vert hvert_adj 0 N (m + 1) (by omega)
    have hvi : vert (i + 1) = vert (j + 1) := by
      rw [← hget_tail i hi, ← hget_tail j hj]
      exact hij
    rw [Walk.length_support, htail_len] at hi hj
    have hi' : i + 1 ≤ N := by omega
    have hj' : j + 1 ≤ N := by omega
    have hmod_inj : ∀ a b, 1 ≤ a → a ≤ N → 1 ≤ b → b ≤ N → vert a = vert b → a = b := by
      intro a b ha1 haN hb1 hbN hab
      by_cases ha : a = N
      · by_cases hb : b = N
        · rw [ha, hb]
        · subst ha
          rw [hvert_N] at hab
          have := hvert_inj_lt 0 b (by omega) (by omega) hab
          omega
      · by_cases hb : b = N
        · subst hb
          rw [hvert_N] at hab
          have := hvert_inj_lt a 0 (by omega) (by omega) hab
          omega
        · exact hvert_inj_lt a b (by omega) (by omega) hab
    have hij_eq := hmod_inj (i + 1) (j + 1) (by omega) hi' (by omega) hj' hvi
    exact Fin.ext (Nat.succ.inj hij_eq)
  refine ⟨p, ?_, hp_len, ?_⟩
  · rw [Walk.isCycle_iff_isPath_tail_and_le_length]
    exact ⟨hp_tail_path, by omega⟩
  · intro u hu
    have hu' : u ∈ w.support := by simpa [p] using hu
    obtain ⟨i, hgetu, hi⟩ := Walk.mem_support_iff_exists_getVert.mp hu'
    rw [walkFromSeq_length] at hi
    rw [walkFromSeq_getVert vert hvert_adj 0 N i hi] at hgetu
    rw [← hgetu]
    exact hvert_S (0 + i)

end Papers.arxiv_2202_04113
