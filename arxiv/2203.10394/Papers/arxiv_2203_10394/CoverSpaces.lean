module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mauricio Achigar, "Abstract entropy and
   expansiveness", arXiv:2203.10394, https://arxiv.org/abs/2203.10394, DOI:
   https://doi.org/10.1016/j.bulsci.2026.103933. Original paper copyright (c) 2027 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Abstract Cover Spaces, Entropy Functions, Morphisms, and Connections

Formalization of Mauricio Achigar's *Abstract entropy and expansiveness* (`arXiv:2203.10394`):
Sections 2.1 (cover spaces, meet/unital spaces, unit adjunction, partial-order quotients, lattice
covers, entropy functions), 2.2 (morphisms, isomorphisms, bi-monotone duality, categories, powers),
2.3 (cofinality), and 2.4.

## Main declarations

All declarations live in `namespace Papers.arxiv_2203_10394`:

- `CoverMeet`, `CoverOne`, `IsCoverSpace`, `coverEquiv`, `IsCommCoverSpace`, `IsMeetCoverSpace`,
  `iterMeet`, `IsUnitalCoverSpace`, `HasIdemCoverOne`, `AdjoinOne`, `CoverQuotient`,
  `LatticeCover`.
- `IsEntropyFn`, `IsFiniteEntropy`, `IsUnitalEntropyFn`, `zeroAtOne`, `adjoinOneEntropy`,
  `quotientEntropy`, `latticeCoverEntropy`.
- `IsCoverMorphism`, `IsLowerMap`, `IsUpperMap`, `IsLowerMorphism`, `IsUpperMorphism`,
  `IsEntropyHom`, `IsEntropyIso`, `IsUnitalCoverMap`, `IsBiMonotone`, `IsCofinalSet`,
  `IsCofinalMap`, `IsLowerConnection`, `IsUpperConnection`, `IsConnection`, `IsConjugation`,
  `AreConjugate`.

## Source correspondence

Corresponds to `main.tex`: ,
, , ,
, ,
, , ,
, , , ,
, , .

## Formalization Notes

1. : zeroing $h$ only at $\mathbf{1}$ on a non-antisymmetric preorder
   can violate antitonicity (`not_isEntropyFn_update_coverOne_of_preorder`); zeroing on
   $\{\alpha \mid \mathbf{1} \le \alpha\}$ (`zeroAtOne`) agrees on partial orders and holds in
   general.
-/

@[expose] public section

open ENNReal Function Set

namespace Papers.arxiv_2203_10394

section CoverSpaces

/-- Binary meet operation $\alpha \wedge \beta$ on a cover space. -/
class CoverMeet (C : Type*) where
  /-- Meet operation $\alpha \wedge \beta$. -/
  coverMeet : C → C → C

/-- Meet notation on cover spaces. -/
scoped infixl:70 " ⊓ᶜ " => CoverMeet.coverMeet

/-- Distinguished unit cover $\mathbf{1}$ on a unital cover space. -/
class CoverOne (C : Type*) where
  /-- Unit cover $\mathbf{1}$. -/
  coverOne : C

/-- Unit cover notation on unital cover spaces. -/
scoped notation "𝟙ᶜ" => CoverOne.coverOne

/-- Cover space: a nonempty preorder with an associative meet satisfying `[c1]` and `[c2]`. -/
class IsCoverSpace (C : Type*) [Preorder C] [CoverMeet C] : Prop where
  /-- Nonemptiness of the cover space. -/
  nonempty : Nonempty C
  /-- Associativity of the cover meet. -/
  meet_assoc : ∀ α β γ : C, (α ⊓ᶜ β) ⊓ᶜ γ = α ⊓ᶜ (β ⊓ᶜ γ)
  /-- Left refinement `[c1]`: `α ⊓ᶜ β ≤ α`. -/
  meet_le_left : ∀ α β : C, α ⊓ᶜ β ≤ α
  /-- Right refinement `[c1]`: `α ⊓ᶜ β ≤ β`. -/
  meet_le_right : ∀ α β : C, α ⊓ᶜ β ≤ β
  /-- Monotonicity `[c2]`: `α ≤ α' → β ≤ β' → α ⊓ᶜ β ≤ α' ⊓ᶜ β'`. -/
  meet_mono : ∀ {α α' β β' : C}, α ≤ α' → β ≤ β' → α ⊓ᶜ β ≤ α' ⊓ᶜ β'

/-- Cover equivalence $\alpha \sim \beta$ defined by mutual refinement. -/
def coverEquiv {C : Type*} [LE C] (α β : C) : Prop := α ≤ β ∧ β ≤ α

/-- Cover equivalence notation on cover spaces. -/
scoped infix:50 " ≈ᶜ " => coverEquiv

/-- Commutative cover space: $\alpha \wedge \beta \sim \beta \wedge \alpha$. -/
class IsCommCoverSpace (C : Type*) [Preorder C] [CoverMeet C] : Prop where
  /-- Commutativity of the cover meet up to cover equivalence. -/
  meet_comm : ∀ α β : C, α ⊓ᶜ β ≈ᶜ β ⊓ᶜ α

/-- Meet cover space: $\alpha \wedge \beta$ is a greatest lower bound for $\{\alpha, \beta\}$. -/
class IsMeetCoverSpace (C : Type*) [Preorder C] [CoverMeet C] : Prop where
  /-- Universal lower bound property of `α ⊓ᶜ β`. -/
  le_meet : ∀ {γ α β : C}, γ ≤ α → γ ≤ β → γ ≤ α ⊓ᶜ β

section BasicCoverSpace

section EquivRel

theorem coverEquiv_def {C : Type*} [LE C] (α β : C) :
    coverEquiv α β = (α ≤ β ∧ β ≤ α) := rfl
@[simp, grind =] theorem coverEquiv_iff {C : Type*} [LE C] {α β : C} :
    α ≈ᶜ β ↔ α ≤ β ∧ β ≤ α := Iff.rfl
theorem coverEquiv_iff_antisymmRel {C : Type*} [LE C] {α β : C} :
    α ≈ᶜ β ↔ AntisymmRel (· ≤ ·) α β :=
  ⟨fun h ↦ ⟨h.1, h.2⟩, fun h ↦ ⟨h.1, h.2⟩⟩
theorem coverEquiv.le {C : Type*} [LE C] {α β : C} (h : α ≈ᶜ β) : α ≤ β := h.1
theorem coverEquiv.ge {C : Type*} [LE C] {α β : C} (h : α ≈ᶜ β) : β ≤ α := h.2

section PreorderEquiv
variable {C : Type*} [Preorder C]
@[refl] theorem coverEquiv_refl (α : C) : α ≈ᶜ α := ⟨le_rfl, le_rfl⟩
theorem coverEquiv_rfl {α : C} : α ≈ᶜ α := coverEquiv_refl α
@[symm] theorem coverEquiv.symm {α β : C} (h : α ≈ᶜ β) : β ≈ᶜ α := ⟨h.2, h.1⟩
@[trans] theorem coverEquiv.trans {α β γ : C}
    (h₁ : α ≈ᶜ β) (h₂ : β ≈ᶜ γ) : α ≈ᶜ γ := ⟨h₁.1.trans h₂.1, h₂.2.trans h₁.2⟩
instance : @Trans C C C (· ≤ ·) (· ≈ᶜ ·) (· ≤ ·) := ⟨fun h₁ h₂ ↦ h₁.trans h₂.1⟩
instance : @Trans C C C (· ≈ᶜ ·) (· ≤ ·) (· ≤ ·) := ⟨fun h₁ h₂ ↦ h₁.1.trans h₂⟩
instance : @Trans C C C (· ≈ᶜ ·) (· ≈ᶜ ·) (· ≈ᶜ ·) := ⟨fun h₁ h₂ ↦ h₁.trans h₂⟩
end PreorderEquiv

/-- `coverEquiv` is an equivalence relation on any preorder. -/
theorem coverEquiv_equivalence (C : Type*) [Preorder C] : Equivalence (coverEquiv (C := C)) :=
  ⟨coverEquiv_refl, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

/-- Setoid of cover equivalence on a preorder. -/
def coverEquivSetoid (C : Type*) [Preorder C] : Setoid C :=
  ⟨coverEquiv, coverEquiv_equivalence C⟩

theorem coverEquiv_iff_eq {C : Type*} [PartialOrder C] {α β : C} : α ≈ᶜ β ↔ α = β :=
  ⟨fun h ↦ le_antisymm h.1 h.2, fun h ↦ h ▸ coverEquiv_rfl⟩

end EquivRel

variable {C : Type*} [Preorder C] [CoverMeet C]

/-- Left and right monotonicity and equivalence congruence of the cover meet. -/
theorem IsCoverSpace.meet_mono_left [IsCoverSpace C] {α α' β : C} (h : α ≤ α') :
    α ⊓ᶜ β ≤ α' ⊓ᶜ β := IsCoverSpace.meet_mono h le_rfl
theorem IsCoverSpace.meet_mono_right [IsCoverSpace C] {α β β' : C} (h : β ≤ β') :
    α ⊓ᶜ β ≤ α ⊓ᶜ β' := IsCoverSpace.meet_mono le_rfl h
theorem IsCoverSpace.coverEquiv_meet [IsCoverSpace C] {α α' β β' : C}
    (h₁ : α ≈ᶜ α') (h₂ : β ≈ᶜ β') : α ⊓ᶜ β ≈ᶜ α' ⊓ᶜ β' :=
  ⟨IsCoverSpace.meet_mono h₁.1 h₂.1, IsCoverSpace.meet_mono h₁.2 h₂.2⟩

/-- Inserting an intermediate factor refines a binary meet. -/
theorem IsCoverSpace.meet_insert_mid_le [IsCoverSpace C] (α₁ β α₂ : C) :
    (α₁ ⊓ᶜ β) ⊓ᶜ α₂ ≤ α₁ ⊓ᶜ α₂ :=
  IsCoverSpace.meet_mono (IsCoverSpace.meet_le_left α₁ β) le_rfl

/-- Idempotence and refinement characterizations in a meet cover space. -/
theorem IsMeetCoverSpace.meet_idem [IsCoverSpace C] [IsMeetCoverSpace C] (α : C) :
    α ⊓ᶜ α ≈ᶜ α := ⟨IsCoverSpace.meet_le_left α α, IsMeetCoverSpace.le_meet le_rfl le_rfl⟩
theorem IsMeetCoverSpace.meet_equiv_of_le [IsCoverSpace C] [IsMeetCoverSpace C] {α β : C}
    (h : α ≤ β) : α ≈ᶜ α ⊓ᶜ β :=
  ⟨IsMeetCoverSpace.le_meet le_rfl h, IsCoverSpace.meet_le_left α β⟩

/-- A cover space is a meet cover space iff `α ⊓ᶜ α ≈ᶜ α` for all `α`. -/
theorem isMeetCoverSpace_iff_meet_idem [IsCoverSpace C] :
    IsMeetCoverSpace C ↔ ∀ α : C, α ⊓ᶜ α ≈ᶜ α :=
  ⟨fun _ ↦ IsMeetCoverSpace.meet_idem, fun hid ↦ ⟨fun hα hβ ↦
    (hid _).ge.trans (IsCoverSpace.meet_mono hα hβ)⟩⟩

/-- A cover space is a meet cover space iff `α ≤ β → α ≈ᶜ α ⊓ᶜ β`. -/
theorem isMeetCoverSpace_iff_le_imp_meet_equiv [IsCoverSpace C] :
    IsMeetCoverSpace C ↔ ∀ α β : C, α ≤ β → α ≈ᶜ α ⊓ᶜ β :=
  ⟨fun _ _ _ h ↦ IsMeetCoverSpace.meet_equiv_of_le h, fun h ↦
    isMeetCoverSpace_iff_meet_idem.mpr fun α ↦ (h α α le_rfl).symm⟩

/-- Every meet cover space is commutative. -/
instance IsMeetCoverSpace.toIsCommCoverSpace [IsCoverSpace C] [IsMeetCoverSpace C] :
    IsCommCoverSpace C where
  meet_comm α β :=
    ⟨IsMeetCoverSpace.le_meet (IsCoverSpace.meet_le_right α β) (IsCoverSpace.meet_le_left α β),
     IsMeetCoverSpace.le_meet (IsCoverSpace.meet_le_right β α) (IsCoverSpace.meet_le_left β α)⟩

/-- Factor cancellation laws in a meet cover space. -/
theorem IsMeetCoverSpace.meet_cancel_right_of_le [IsCoverSpace C] [IsMeetCoverSpace C]
    {α β : C} (h : α ≤ β) : α ⊓ᶜ β ≈ᶜ α := (IsMeetCoverSpace.meet_equiv_of_le h).symm
theorem IsMeetCoverSpace.meet_cancel_left_of_le [IsCoverSpace C] [IsMeetCoverSpace C]
    {α β : C} (h : β ≤ α) : α ⊓ᶜ β ≈ᶜ β :=
  (IsCommCoverSpace.meet_comm α β).trans (IsMeetCoverSpace.meet_cancel_right_of_le h)
theorem IsMeetCoverSpace.meet_four_cancel_ex [IsCoverSpace C] [IsMeetCoverSpace C]
    {α β γ : C} (h : β ≤ γ) : ((α ⊓ᶜ β) ⊓ᶜ α) ⊓ᶜ γ ≈ᶜ α ⊓ᶜ β :=
  (IsCoverSpace.coverEquiv_meet (IsMeetCoverSpace.meet_cancel_right_of_le
    (IsCoverSpace.meet_le_left α β)) coverEquiv_rfl).trans
    (IsMeetCoverSpace.meet_cancel_right_of_le ((IsCoverSpace.meet_le_right α β).trans h))

end BasicCoverSpace

/-! ### Iterated Finite Meets -/

section IterMeet

variable {C : Type*} [CoverMeet C]

/-- Auxiliary finite meet `f n ⊓ᶜ ... ⊓ᶜ f (n + k)` for `k + 1` factors. -/
def iterMeetAux (f : ℕ → C) (n : ℕ) : ℕ → C
  | 0 => f n
  | k + 1 => iterMeetAux f n k ⊓ᶜ f (n + k + 1)

/-- Iterated finite meet $\bigwedge_{k=n}^m f(k)$ for `n ≤ m` (equal to `f n` when `m ≤ n`). -/
def iterMeet (f : ℕ → C) (n m : ℕ) : C := iterMeetAux f n (m - n)

theorem iterMeet_def (f : ℕ → C) (n m : ℕ) : iterMeet f n m = iterMeetAux f n (m - n) := rfl
@[simp] theorem iterMeet_self (f : ℕ → C) (n : ℕ) : iterMeet f n n = f n := by
  simp [iterMeet, iterMeetAux]
theorem iterMeet_of_le (f : ℕ → C) {n m : ℕ} (h : m ≤ n) : iterMeet f n m = f n := by
  simp [iterMeet, Nat.sub_eq_zero_of_le h, iterMeetAux]

/-- Right-hand step identity for `iterMeet`. -/
theorem iterMeet_succ_right (f : ℕ → C) {n m : ℕ} (h : n ≤ m) :
    iterMeet f n (m + 1) = iterMeet f n m ⊓ᶜ f (m + 1) := by
  have hsub : m + 1 - n = (m - n) + 1 := by omega
  have hadd : n + (m - n) + 1 = m + 1 := by omega
  simp [iterMeet, hsub, iterMeetAux, hadd]

/-- Index shift invariance for `iterMeet`. -/
theorem iterMeet_shift (f : ℕ → C) (n m d : ℕ) :
    iterMeet (fun k ↦ f (k + d)) n m = iterMeet f (n + d) (m + d) := by
  by_cases h : n ≤ m
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show n + (k + 1) = (n + k) + 1 by omega, iterMeet_succ_right _ (by omega),
        show n + k + 1 + d = (n + k + d) + 1 by omega, iterMeet_succ_right f (by omega),
        ih (Nat.le_add_right n k)]
  · rw [iterMeet_of_le _ (le_of_not_ge h), iterMeet_of_le _ (by omega)]

variable [Preorder C]

/-- Left-hand step identity for `iterMeet` in a cover space. -/
theorem iterMeet_succ_left [IsCoverSpace C] (f : ℕ → C) {n m : ℕ} (h : n ≤ m) :
    iterMeet f n (m + 1) = f n ⊓ᶜ iterMeet f (n + 1) (m + 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  induction k with
  | zero => simp [iterMeet_succ_right]
  | succ k ih =>
    rw [show n + (k + 1) + 1 = (n + k + 1) + 1 by omega, iterMeet_succ_right f (by omega),
      ih (Nat.le_add_right n k), IsCoverSpace.meet_assoc, ← iterMeet_succ_right f (by omega)]

/-- Splitting `iterMeet f n m` at an intermediate index `k`. -/
theorem iterMeet_split [IsCoverSpace C] (f : ℕ → C) {n k m : ℕ} (hnk : n ≤ k) (hkm : k < m) :
    iterMeet f n m = iterMeet f n k ⊓ᶜ iterMeet f (k + 1) m := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hkm)
  induction d with
  | zero => simp [iterMeet_succ_right f hnk]
  | succ d ih =>
    rw [show k + 1 + (d + 1) = (k + 1 + d) + 1 by omega, iterMeet_succ_right f (by omega),
      ih (by omega), IsCoverSpace.meet_assoc, ← iterMeet_succ_right f (by omega)]

/-- Every factor `f k` with `n ≤ k ≤ m` is refined by `iterMeet f n m`. -/
theorem iterMeet_le_of_mem [IsCoverSpace C] (f : ℕ → C) {n k m : ℕ} (hnk : n ≤ k) (hkm : k ≤ m) :
    iterMeet f n m ≤ f k := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkm
  induction d with
  | zero =>
    rw [Nat.add_zero]
    obtain rfl | hlt := hnk.eq_or_lt
    · simp
    · rw [iterMeet_split f (n := n) (k := k - 1) (m := k) (by omega) (by omega),
        Nat.sub_add_cancel (by omega), iterMeet_self]
      exact IsCoverSpace.meet_le_right _ _
  | succ d ih =>
    rw [show k + (d + 1) = (k + d) + 1 by omega, iterMeet_succ_right f (by omega)]
    exact (IsCoverSpace.meet_le_left _ _).trans (ih (by omega))

/-- Subinterval monotonicity: widening `[n, m]` to `[n', m']` yields a finer cover. -/
theorem iterMeet_le_iterMeet [IsCoverSpace C] (f : ℕ → C) {n' n m m' : ℕ}
    (hn : n' ≤ n) (hm : m ≤ m') (hnm : n ≤ m) : iterMeet f n' m' ≤ iterMeet f n m := by
  have hL : iterMeet f n' m' ≤ iterMeet f n m' := by
    obtain rfl | hlt := hn.eq_or_lt
    · exact le_rfl
    · rw [iterMeet_split f (n := n') (k := n - 1) (m := m') (by omega) (by omega),
        Nat.sub_add_cancel (by omega)]
      exact IsCoverSpace.meet_le_right _ _
  have hR : iterMeet f n m' ≤ iterMeet f n m := by
    obtain rfl | hlt := hm.eq_or_lt
    · exact le_rfl
    · rw [iterMeet_split f hnm hlt]; exact IsCoverSpace.meet_le_left _ _
  exact hL.trans hR

/-- Pointwise monotonicity of `iterMeet`. -/
theorem iterMeet_mono [IsCoverSpace C] {f g : ℕ → C} {n m : ℕ} (hnm : n ≤ m)
    (h : ∀ k, n ≤ k → k ≤ m → f k ≤ g k) : iterMeet f n m ≤ iterMeet g n m := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hnm
  induction d with
  | zero => simpa using h n le_rfl le_rfl
  | succ d ih =>
    rw [show n + (d + 1) = (n + d) + 1 by omega, iterMeet_succ_right f (by omega),
      iterMeet_succ_right g (by omega)]
    exact IsCoverSpace.meet_mono (ih (Nat.le_add_right n d) fun k hk1 hk2 ↦ h k hk1 (by omega))
      (h (n + d + 1) (by omega) le_rfl)

/-- Adding factors via a strictly monotone index embedding yields a finer meet. -/
theorem iterMeet_comp_le_of_strictMono [IsCoverSpace C] (f : ℕ → C) {ι : ℕ → ℕ}
    (hι : StrictMono ι) {n' n m m' : ℕ} (hnm : n ≤ m) (hn : n' ≤ ι n) (hm : ι m ≤ m') :
    iterMeet f n' m' ≤ iterMeet (f ∘ ι) n m := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hnm
  induction d generalizing m' with
  | zero => simpa using iterMeet_le_of_mem f hn hm
  | succ d ih =>
    have hlt : ι (n + d) < ι (n + d + 1) := hι (by omega)
    rw [show n + (d + 1) = (n + d) + 1 by omega] at hm ⊢
    have hlt' : ι (n + d) < m' := lt_of_lt_of_le hlt hm
    rw [iterMeet_succ_right (f ∘ ι) (by omega),
      iterMeet_split f (n := n') (k := ι (n + d)) (m := m')
        (hn.trans (hι.monotone (by omega))) hlt']
    exact IsCoverSpace.meet_mono (ih (Nat.le_add_right n d) le_rfl)
      (iterMeet_le_of_mem f (Nat.succ_le_of_lt hlt) hm)

/-- In a commutative cover space, `iterMeet` commutes with pointwise binary meet up to `≈ᶜ`. -/
theorem IsCommCoverSpace.iterMeet_meet [IsCoverSpace C] [IsCommCoverSpace C]
    (f g : ℕ → C) {n m : ℕ} (hnm : n ≤ m) :
    iterMeet f n m ⊓ᶜ iterMeet g n m ≈ᶜ iterMeet (fun k ↦ f k ⊓ᶜ g k) n m := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hnm
  induction d with
  | zero => simp
  | succ d ih =>
    rw [show n + (d + 1) = (n + d) + 1 by omega, iterMeet_succ_right f (by omega),
      iterMeet_succ_right g (by omega), iterMeet_succ_right (fun k ↦ f k ⊓ᶜ g k) (by omega)]
    have hswap : (iterMeet f n (n + d) ⊓ᶜ f (n + d + 1)) ⊓ᶜ
        (iterMeet g n (n + d) ⊓ᶜ g (n + d + 1)) ≈ᶜ
        (iterMeet f n (n + d) ⊓ᶜ iterMeet g n (n + d)) ⊓ᶜ (f (n + d + 1) ⊓ᶜ g (n + d + 1)) := by
      rw [← IsCoverSpace.meet_assoc, IsCoverSpace.meet_assoc (iterMeet f n (n + d)),
        ← IsCoverSpace.meet_assoc (iterMeet f n (n + d))]
      have hc := IsCoverSpace.coverEquiv_meet (α := iterMeet f n (n + d))
        coverEquiv_rfl (IsCommCoverSpace.meet_comm (f (n + d + 1)) (iterMeet g n (n + d)))
      simpa only [IsCoverSpace.meet_assoc] using IsCoverSpace.coverEquiv_meet hc coverEquiv_rfl
    exact hswap.trans (IsCoverSpace.coverEquiv_meet (ih (Nat.le_add_right n d)) coverEquiv_rfl)

/-- In a meet cover space, `γ ≤ iterMeet f n m` iff `γ ≤ f k` for all `n ≤ k ≤ m`. -/
theorem IsMeetCoverSpace.le_iterMeet_iff [IsCoverSpace C] [IsMeetCoverSpace C]
    {γ : C} {f : ℕ → C} {n m : ℕ} (hnm : n ≤ m) :
    γ ≤ iterMeet f n m ↔ ∀ k, n ≤ k → k ≤ m → γ ≤ f k := by
  refine ⟨fun h k hnk hkm ↦ h.trans (iterMeet_le_of_mem f hnk hkm), fun h ↦ ?_⟩
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hnm
  induction d with
  | zero => simpa using h n le_rfl le_rfl
  | succ d ih =>
    rw [show n + (d + 1) = (n + d) + 1 by omega, iterMeet_succ_right f (by omega)]
    exact IsMeetCoverSpace.le_meet
      (ih (Nat.le_add_right n d) fun k hk1 hk2 ↦ h k hk1 (by omega))
      (h (n + d + 1) (by omega) le_rfl)

/-- In a meet cover space, an iterated meet refines another if every factor of the latter is
refined by some factor of the former. -/
theorem IsMeetCoverSpace.iterMeet_le_of_forall_exists_le [IsCoverSpace C] [IsMeetCoverSpace C]
    {f g : ℕ → C} {n₁ m₁ n₂ m₂ : ℕ} (h₂ : n₂ ≤ m₂)
    (h : ∀ k, n₂ ≤ k → k ≤ m₂ → ∃ j, n₁ ≤ j ∧ j ≤ m₁ ∧ f j ≤ g k) :
    iterMeet f n₁ m₁ ≤ iterMeet g n₂ m₂ :=
  (IsMeetCoverSpace.le_iterMeet_iff h₂).mpr fun k hk1 hk2 ↦
    let ⟨_, hj1, hj2, hjle⟩ := h k hk1 hk2; (iterMeet_le_of_mem f hj1 hj2).trans hjle

end IterMeet

/-! ### Unital Cover Spaces, Unit Adjunction, and Partial-Order Quotient -/

section UnitalCoverSpace

/-- Unital cover space: a cover space with unit $\mathbf{1}$ satisfying unit laws up to `≈ᶜ`. -/
class IsUnitalCoverSpace (C : Type*) [Preorder C] [CoverMeet C] [CoverOne C] : Prop where
  /-- Left unit law up to cover equivalence. -/
  one_meet : ∀ α : C, 𝟙ᶜ ⊓ᶜ α ≈ᶜ α
  /-- Right unit law up to cover equivalence. -/
  meet_one : ∀ α : C, α ⊓ᶜ 𝟙ᶜ ≈ᶜ α

/-- Strict idempotence `𝟙ᶜ ⊓ᶜ 𝟙ᶜ = 𝟙ᶜ`, used for infinite coproducts. -/
class HasIdemCoverOne (C : Type*) [CoverMeet C] [CoverOne C] : Prop where
  /-- Strict unit idempotence `𝟙ᶜ ⊓ᶜ 𝟙ᶜ = 𝟙ᶜ`. -/
  one_meet_one : (𝟙ᶜ : C) ⊓ᶜ 𝟙ᶜ = 𝟙ᶜ

instance HasIdemCoverOne.of_partialOrder {C : Type*} [PartialOrder C] [CoverMeet C] [CoverOne C]
    [IsUnitalCoverSpace C] : HasIdemCoverOne C where
  one_meet_one := coverEquiv_iff_eq.mp (IsUnitalCoverSpace.one_meet (𝟙ᶜ : C))

/-- Every cover in a unital cover space refines $\mathbf{1}$. -/
theorem IsUnitalCoverSpace.le_one {C : Type*} [Preorder C] [CoverMeet C] [CoverOne C]
    [IsCoverSpace C] [IsUnitalCoverSpace C] (α : C) : α ≤ 𝟙ᶜ :=
  (IsUnitalCoverSpace.meet_one α).2.trans (IsCoverSpace.meet_le_right α 𝟙ᶜ)

/-- Replacing `[c1]` by `∀ α, α ≤ 𝟙ᶜ` in unital cover spaces. -/
theorem isCoverSpace_of_unital_le_one {C : Type*} [Preorder C] [CoverMeet C] [CoverOne C]
    [IsUnitalCoverSpace C] (hass : ∀ α β γ : C, (α ⊓ᶜ β) ⊓ᶜ γ = α ⊓ᶜ (β ⊓ᶜ γ))
    (hmono : ∀ {α α' β β' : C}, α ≤ α' → β ≤ β' → α ⊓ᶜ β ≤ α' ⊓ᶜ β')
    (hle : ∀ α : C, α ≤ 𝟙ᶜ) : IsCoverSpace C where
  nonempty := ⟨𝟙ᶜ⟩
  meet_assoc := hass
  meet_le_left α β := (hmono le_rfl (hle β)).trans (IsUnitalCoverSpace.meet_one α).1
  meet_le_right α β := (hmono (hle α) le_rfl).trans (IsUnitalCoverSpace.one_meet β).1
  meet_mono := hmono

theorem isCoverSpace_iff_forall_le_one {C : Type*} [Preorder C] [CoverMeet C] [CoverOne C]
    [IsUnitalCoverSpace C] (hass : ∀ α β γ : C, (α ⊓ᶜ β) ⊓ᶜ γ = α ⊓ᶜ (β ⊓ᶜ γ))
    (hmono : ∀ {α α' β β' : C}, α ≤ α' → β ≤ β' → α ⊓ᶜ β ≤ α' ⊓ᶜ β') :
    IsCoverSpace C ↔ ∀ α : C, α ≤ 𝟙ᶜ :=
  ⟨fun _ ↦ IsUnitalCoverSpace.le_one, isCoverSpace_of_unital_le_one hass hmono⟩

/-- Adjoining a fresh unit $\mathbf{1}$ (`none`) to a cover space. -/
def AdjoinOne (C : Type*) : Type _ := Option C

namespace AdjoinOne

/-- Adjoined unit element `none` and canonical embedding `C → AdjoinOne C`. -/
abbrev one {C : Type*} : AdjoinOne C := Option.none
/-- Canonical embedding `C → AdjoinOne C`. -/
abbrev some {C : Type*} (α : C) : AdjoinOne C := Option.some α

/-- Eliminator for `AdjoinOne C` into `one` and `some α`. -/
@[elab_as_elim]
protected def cases {C : Type*} {motive : AdjoinOne C → Sort*}
    (hone : motive one) (hsome : ∀ α : C, motive (some α)) : ∀ a : AdjoinOne C, motive a
  | Option.none => hone | Option.some α => hsome α

instance {C : Type*} [LE C] : LE (AdjoinOne C) where
  le a b := match a, b with
    | Option.none, Option.none => True | Option.some _, Option.none => True
    | Option.none, Option.some _ => False | Option.some α, Option.some β => α ≤ β

theorem le_one {C : Type*} [LE C] (a : AdjoinOne C) : a ≤ (one : AdjoinOne C) := by
  induction a using AdjoinOne.cases <;> trivial
theorem not_one_le_some {C : Type*} [LE C] (α : C) :
    ¬ ((one : AdjoinOne C) ≤ AdjoinOne.some α) := id
@[simp] theorem some_le_some_iff {C : Type*} [LE C] {α β : C} :
    AdjoinOne.some α ≤ AdjoinOne.some β ↔ α ≤ β := Iff.rfl

instance {C : Type*} [Preorder C] : Preorder (AdjoinOne C) where
  le := (· ≤ ·)
  le_refl a := by induction a using AdjoinOne.cases <;> simp only [LE.le]; exact le_rfl
  le_trans a b c hab hbc := by
    induction a using AdjoinOne.cases <;> induction b using AdjoinOne.cases <;>
      induction c using AdjoinOne.cases <;> simp only [LE.le] at hab hbc ⊢
    exact le_trans hab hbc

instance {C : Type*} [CoverMeet C] : CoverMeet (AdjoinOne C) where
  coverMeet a b := match a, b with
    | Option.none, b => b | a, Option.none => a
    | Option.some α, Option.some β => Option.some (α ⊓ᶜ β)

instance {C : Type*} : CoverOne (AdjoinOne C) where coverOne := one

@[simp] theorem one_eq_coverOne {C : Type*} : (one : AdjoinOne C) = 𝟙ᶜ := rfl
@[simp] theorem some_meet_some {C : Type*} [CoverMeet C] (α β : C) :
    AdjoinOne.some α ⊓ᶜ AdjoinOne.some β = AdjoinOne.some (α ⊓ᶜ β) := rfl
@[simp] theorem one_meet_eq {C : Type*} [CoverMeet C] (a : AdjoinOne C) : 𝟙ᶜ ⊓ᶜ a = a := rfl
@[simp] theorem meet_one_eq {C : Type*} [CoverMeet C] (a : AdjoinOne C) : a ⊓ᶜ 𝟙ᶜ = a := by
  induction a using AdjoinOne.cases <;> rfl
@[simp] theorem le_coverOne {C : Type*} [LE C] (a : AdjoinOne C) : a ≤ (𝟙ᶜ : AdjoinOne C) :=
  le_one a
@[simp] theorem not_coverOne_le_some {C : Type*} [LE C] (α : C) :
    ¬ ((𝟙ᶜ : AdjoinOne C) ≤ AdjoinOne.some α) := id

instance {C : Type*} [Preorder C] [CoverMeet C] [IsCoverSpace C] :
    IsCoverSpace (AdjoinOne C) where
  nonempty := ⟨𝟙ᶜ⟩
  meet_assoc a b c := by
    induction a using AdjoinOne.cases <;> induction b using AdjoinOne.cases <;>
      induction c using AdjoinOne.cases <;>
      simp only [one_eq_coverOne, one_meet_eq, meet_one_eq, some_meet_some, IsCoverSpace.meet_assoc]
  meet_le_left a b := by
    induction a using AdjoinOne.cases <;> induction b using AdjoinOne.cases <;>
      simp only [one_eq_coverOne, one_meet_eq, meet_one_eq, some_meet_some, le_coverOne,
        some_le_some_iff, le_rfl]
    exact IsCoverSpace.meet_le_left _ _
  meet_le_right a b := by
    induction a using AdjoinOne.cases <;> induction b using AdjoinOne.cases <;>
      simp only [one_eq_coverOne, one_meet_eq, meet_one_eq, some_meet_some, le_coverOne,
        some_le_some_iff, le_rfl]
    exact IsCoverSpace.meet_le_right _ _
  meet_mono {a a' b b'} ha hb := by
    induction a using AdjoinOne.cases <;> induction a' using AdjoinOne.cases <;>
      induction b using AdjoinOne.cases <;> induction b' using AdjoinOne.cases <;>
      simp only [one_eq_coverOne, one_meet_eq, meet_one_eq, some_meet_some, le_coverOne,
        some_le_some_iff] at ha hb ⊢ <;>
      first | trivial | exact (IsCoverSpace.meet_le_left _ _).trans ha |
        exact (IsCoverSpace.meet_le_right _ _).trans hb | exact IsCoverSpace.meet_mono ha hb

instance {C : Type*} [Preorder C] [CoverMeet C] : IsUnitalCoverSpace (AdjoinOne C) where
  one_meet _ := coverEquiv_rfl
  meet_one a := by rw [meet_one_eq]

instance {C : Type*} [CoverMeet C] : HasIdemCoverOne (AdjoinOne C) where one_meet_one := rfl

instance {C : Type*} [Preorder C] [CoverMeet C] [IsCommCoverSpace C] :
    IsCommCoverSpace (AdjoinOne C) where
  meet_comm a b := by
    induction a using AdjoinOne.cases <;> induction b using AdjoinOne.cases <;>
      simp only [one_eq_coverOne, one_meet_eq, meet_one_eq, some_meet_some, coverEquiv_iff,
        some_le_some_iff, le_rfl, and_self]
    exact IsCommCoverSpace.meet_comm _ _

instance {C : Type*} [Preorder C] [CoverMeet C] [IsMeetCoverSpace C] :
    IsMeetCoverSpace (AdjoinOne C) where
  le_meet {c a b} hca hcb := by
    induction c using AdjoinOne.cases <;> induction a using AdjoinOne.cases <;>
      induction b using AdjoinOne.cases <;>
      simp only [one_eq_coverOne, one_meet_eq, meet_one_eq, some_meet_some, le_coverOne,
        some_le_some_iff] at hca hcb ⊢ <;>
      first | trivial | exact IsMeetCoverSpace.le_meet hca hcb

end AdjoinOne

/-- Partial-order quotient $\mathscr{C}/{\sim}$. -/
def CoverQuotient (C : Type*) [Preorder C] : Type _ := Antisymmetrization C (· ≤ ·)

namespace CoverQuotient

/-- Quotient map from `C` to `CoverQuotient C`. -/
def mk {C : Type*} [Preorder C] (α : C) : CoverQuotient C := toAntisymmetrization (· ≤ ·) α
theorem mk_def {C : Type*} [Preorder C] (α : C) :
    mk α = (toAntisymmetrization (· ≤ ·) α : CoverQuotient C) := rfl

@[elab_as_elim]
protected theorem ind {C : Type*} [Preorder C] {p : CoverQuotient C → Prop}
    (h : ∀ α : C, p (mk α)) (q : CoverQuotient C) : p q :=
  @Antisymmetrization.ind C (· ≤ ·) inferInstance p h q

instance {C : Type*} [Preorder C] : PartialOrder (CoverQuotient C) :=
  inferInstanceAs (PartialOrder (Antisymmetrization C (· ≤ ·)))

@[simp] theorem mk_le_mk_iff {C : Type*} [Preorder C] {α β : C} : mk α ≤ mk β ↔ α ≤ β := Iff.rfl
@[simp] theorem mk_eq_mk_iff {C : Type*} [Preorder C] {α β : C} : mk α = mk β ↔ α ≈ᶜ β :=
  Quotient.eq

instance {C : Type*} [Preorder C] [CoverMeet C] [IsCoverSpace C] :
    CoverMeet (CoverQuotient C) where
  coverMeet := Quotient.lift₂ (fun α β ↦ mk (α ⊓ᶜ β)) fun _ _ _ _ h₁ h₂ ↦
    Quotient.sound (IsCoverSpace.coverEquiv_meet h₁ h₂)

@[simp] theorem mk_meet {C : Type*} [Preorder C] [CoverMeet C] [IsCoverSpace C] (α β : C) :
    mk α ⊓ᶜ mk β = mk (α ⊓ᶜ β) := rfl

instance {C : Type*} [Preorder C] [CoverMeet C] [IsCoverSpace C] :
    IsCoverSpace (CoverQuotient C) where
  nonempty := let ⟨α⟩ := IsCoverSpace.nonempty (C := C); ⟨mk α⟩
  meet_assoc a b c := CoverQuotient.ind (fun α ↦ CoverQuotient.ind (fun β ↦ CoverQuotient.ind
    (fun γ ↦ congr_arg mk (IsCoverSpace.meet_assoc α β γ)) c) b) a
  meet_le_left a b := CoverQuotient.ind (fun α ↦ CoverQuotient.ind
    (fun β ↦ IsCoverSpace.meet_le_left α β) b) a
  meet_le_right a b := CoverQuotient.ind (fun α ↦ CoverQuotient.ind
    (fun β ↦ IsCoverSpace.meet_le_right α β) b) a
  meet_mono {a a' b b'} := CoverQuotient.ind (fun _ ↦ CoverQuotient.ind (fun _ ↦
    CoverQuotient.ind (fun _ ↦ CoverQuotient.ind (fun _ ha hb ↦
      IsCoverSpace.meet_mono (C := C) ha hb) b') b) a') a

instance {C : Type*} [Preorder C] [CoverMeet C] [IsCoverSpace C] [IsCommCoverSpace C] :
    IsCommCoverSpace (CoverQuotient C) where
  meet_comm a b := CoverQuotient.ind (fun α ↦ CoverQuotient.ind (fun β ↦
    ⟨(IsCommCoverSpace.meet_comm α β).1, (IsCommCoverSpace.meet_comm α β).2⟩) b) a

instance {C : Type*} [Preorder C] [CoverMeet C] [IsCoverSpace C] [IsMeetCoverSpace C] :
    IsMeetCoverSpace (CoverQuotient C) where
  le_meet {c a b} := CoverQuotient.ind (fun _ ↦ CoverQuotient.ind (fun _ ↦ CoverQuotient.ind
    (fun _ h1 h2 ↦ IsMeetCoverSpace.le_meet (C := C) h1 h2) b) a) c

instance {C : Type*} [Preorder C] [CoverOne C] : CoverOne (CoverQuotient C) where coverOne := mk 𝟙ᶜ
@[simp] theorem mk_one {C : Type*} [Preorder C] [CoverOne C] : (𝟙ᶜ : CoverQuotient C) = mk 𝟙ᶜ := rfl

instance {C : Type*} [Preorder C] [CoverMeet C] [CoverOne C] [IsCoverSpace C]
    [IsUnitalCoverSpace C] : IsUnitalCoverSpace (CoverQuotient C) where
  one_meet a := CoverQuotient.ind (fun α ↦
    ⟨(IsUnitalCoverSpace.one_meet α).1, (IsUnitalCoverSpace.one_meet α).2⟩) a
  meet_one a := CoverQuotient.ind (fun α ↦
    ⟨(IsUnitalCoverSpace.meet_one α).1, (IsUnitalCoverSpace.meet_one α).2⟩) a

end CoverQuotient

end UnitalCoverSpace

/-! ### Bounded Distributive Lattice Covers -/

section LatticeCovers

/-- Finite covers in a bounded distributive lattice. -/
def LatticeCover (L : Type*) [SemilatticeSup L] [OrderBot L] [Top L] : Type _ :=
  { s : Finset L // s.sup id = ⊤ }

namespace LatticeCover

@[ext] theorem ext {L : Type*} [SemilatticeSup L] [OrderBot L] [Top L] {s t : LatticeCover L}
    (h : s.1 = t.1) : s = t := Subtype.ext h

instance {L : Type*} [SemilatticeSup L] [OrderBot L] [Top L] : Preorder (LatticeCover L) where
  le s t := ∀ a ∈ s.1, ∃ b ∈ t.1, a ≤ b
  le_refl _ a ha := ⟨a, ha, le_rfl⟩
  le_trans _ _ _ hst htu a ha :=
    let ⟨b, hb, hab⟩ := hst a ha; let ⟨c, hc, hbc⟩ := htu b hb; ⟨c, hc, hab.trans hbc⟩

theorem le_iff {L : Type*} [SemilatticeSup L] [OrderBot L] [Top L] {s t : LatticeCover L} :
    s ≤ t ↔ ∀ a ∈ s.1, ∃ b ∈ t.1, a ≤ b := Iff.rfl

/-- Product infimum distributes over finset suprema in a bounded distributive lattice. -/
theorem finset_sup_inf_eq {L : Type*} [DistribLattice L] [BoundedOrder L] (s t : Finset L) :
    (s ×ˢ t).sup (fun p : L × L ↦ p.1 ⊓ p.2) = s.sup id ⊓ t.sup id := by
  apply le_antisymm
  · exact Finset.sup_le fun p hp ↦ inf_le_inf
      (Finset.le_sup (f := id) (Finset.mem_product.mp hp).1)
      (Finset.le_sup (f := id) (Finset.mem_product.mp hp).2)
  · rw [Finset.apply_sup_eq_sup_comp (· ⊓ t.sup id) (fun x y ↦ inf_sup_right x y _)
        (bot_inf_eq _)]
    refine Finset.sup_le fun a ha ↦ ?_
    dsimp only [Function.comp_apply, id_eq]
    rw [Finset.apply_sup_eq_sup_comp (a ⊓ ·) (inf_sup_left a) (inf_bot_eq a)]
    refine Finset.sup_le fun b hb ↦ ?_
    dsimp only [Function.comp_apply, id_eq]
    exact Finset.le_sup (f := fun p : L × L ↦ p.1 ⊓ p.2)
      (Finset.mem_product.mpr ⟨ha, hb⟩ : (a, b) ∈ s ×ˢ t)

noncomputable instance {L : Type*} [DistribLattice L] [BoundedOrder L] :
    CoverMeet (LatticeCover L) where
  coverMeet s t := by
    classical
    refine ⟨(s.1 ×ˢ t.1).image (fun p : L × L ↦ p.1 ⊓ p.2), ?_⟩
    rw [Finset.sup_image, Function.id_comp, finset_sup_inf_eq, s.2, t.2, top_inf_eq]

@[simp] theorem mem_coverMeet {L : Type*} [DistribLattice L] [BoundedOrder L]
    {s t : LatticeCover L} {x : L} : x ∈ (s ⊓ᶜ t).1 ↔ ∃ a ∈ s.1, ∃ b ∈ t.1, a ⊓ b = x := by
  classical
  change x ∈ (s.1 ×ˢ t.1).image (fun p : L × L ↦ p.1 ⊓ p.2) ↔ _
  simp only [Finset.mem_image, Finset.mem_product, Prod.exists]
  exact ⟨fun ⟨a, b, ⟨ha, hb⟩, h⟩ ↦ ⟨a, ha, b, hb, h⟩,
    fun ⟨a, ha, b, hb, h⟩ ↦ ⟨a, b, ⟨ha, hb⟩, h⟩⟩

instance {L : Type*} [SemilatticeSup L] [OrderBot L] [Top L] : CoverOne (LatticeCover L) where
  coverOne := ⟨{⊤}, Finset.sup_singleton⟩

@[simp] theorem val_coverOne {L : Type*} [SemilatticeSup L] [OrderBot L] [Top L] :
    (𝟙ᶜ : LatticeCover L).1 = {⊤} := rfl

instance {L : Type*} [DistribLattice L] [BoundedOrder L] : IsCoverSpace (LatticeCover L) where
  nonempty := ⟨𝟙ᶜ⟩
  meet_assoc s t u := by
    ext x; simp only [mem_coverMeet]; constructor
    · rintro ⟨_, ⟨a, ha, b, hb, rfl⟩, c, hc, rfl⟩
      exact ⟨a, ha, b ⊓ c, ⟨b, hb, c, hc, rfl⟩, (inf_assoc a b c).symm⟩
    · rintro ⟨a, ha, _, ⟨b, hb, c, hc, rfl⟩, rfl⟩
      exact ⟨a ⊓ b, ⟨a, ha, b, hb, rfl⟩, c, hc, inf_assoc a b c⟩
  meet_le_left _ _ _ hx :=
    let ⟨a, ha, _, _, h⟩ := mem_coverMeet.mp hx; ⟨a, ha, h ▸ inf_le_left⟩
  meet_le_right _ _ _ hx :=
    let ⟨_, _, b, hb, h⟩ := mem_coverMeet.mp hx; ⟨b, hb, h ▸ inf_le_right⟩
  meet_mono {s s' t t'} hs ht _ hx := by
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_coverMeet.mp hx
    obtain ⟨a', ha', haa'⟩ := hs a ha; obtain ⟨b', hb', hbb'⟩ := ht b hb
    exact ⟨a' ⊓ b', mem_coverMeet.mpr ⟨a', ha', b', hb', rfl⟩, inf_le_inf haa' hbb'⟩

instance {L : Type*} [DistribLattice L] [BoundedOrder L] :
    IsMeetCoverSpace (LatticeCover L) where
  le_meet {u s t} hus hut c hc := by
    obtain ⟨a, ha, hca⟩ := hus c hc; obtain ⟨b, hb, hcb⟩ := hut c hc
    exact ⟨a ⊓ b, mem_coverMeet.mpr ⟨a, ha, b, hb, rfl⟩, le_inf hca hcb⟩

instance {L : Type*} [DistribLattice L] [BoundedOrder L] :
    IsUnitalCoverSpace (LatticeCover L) where
  one_meet s := ⟨fun _ hx ↦ by
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_coverMeet.mp hx
    rw [val_coverOne, Finset.mem_singleton] at ha; exact ⟨b, hb, ha ▸ (top_inf_eq b).le⟩,
    fun b hb ↦ ⟨b, mem_coverMeet.mpr ⟨⊤, by simp, b, hb, top_inf_eq b⟩, le_rfl⟩⟩
  meet_one s := ⟨fun _ hx ↦ by
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_coverMeet.mp hx
    rw [val_coverOne, Finset.mem_singleton] at hb; exact ⟨a, ha, hb ▸ (inf_top_eq a).le⟩,
    fun a ha ↦ ⟨a, mem_coverMeet.mpr ⟨a, ha, ⊤, by simp, inf_top_eq a⟩, le_rfl⟩⟩

instance {L : Type*} [DistribLattice L] [BoundedOrder L] :
    HasIdemCoverOne (LatticeCover L) where one_meet_one := by ext x; simp [eq_comm]

end LatticeCover

end LatticeCovers

end CoverSpaces

/-! ### Entropy Functions and Entropy Spaces -/

section EntropyFunctions

variable {C : Type*} [Preorder C] [CoverMeet C]

/-- Entropy function on a cover space: antitone and subadditive. -/
class IsEntropyFn (h : C → ℝ≥0∞) : Prop where
  /-- Antitonicity `[h1]`: finer covers have greater or equal entropy. -/
  anti : ∀ {α β : C}, α ≤ β → h β ≤ h α
  /-- Subadditivity `[h2]`: `h (α ⊓ᶜ β) ≤ h α + h β`. -/
  meet_add_le : ∀ α β : C, h (α ⊓ᶜ β) ≤ h α + h β

/-- Finiteness of an entropy function. -/
def IsFiniteEntropy {C : Type*} (h : C → ℝ≥0∞) : Prop := ∀ α : C, h α < ⊤
@[simp, grind =] theorem isFiniteEntropy_iff {C : Type*} {h : C → ℝ≥0∞} :
    IsFiniteEntropy h ↔ ∀ α : C, h α < ⊤ := Iff.rfl

/-- Unital entropy function. -/
def IsUnitalEntropyFn [CoverOne C] (h : C → ℝ≥0∞) : Prop := IsEntropyFn h ∧ h 𝟙ᶜ = 0
@[simp, grind =] theorem isUnitalEntropyFn_iff [CoverOne C] {h : C → ℝ≥0∞} :
    IsUnitalEntropyFn h ↔ IsEntropyFn h ∧ h 𝟙ᶜ = 0 := Iff.rfl

/-- Maximum lower bound and two-sided estimate for binary meets. -/
theorem IsEntropyFn.max_le_meet [IsCoverSpace C] {h : C → ℝ≥0∞} [IsEntropyFn h] (α β : C) :
    max (h α) (h β) ≤ h (α ⊓ᶜ β) :=
  max_le (IsEntropyFn.anti (IsCoverSpace.meet_le_left α β))
    (IsEntropyFn.anti (IsCoverSpace.meet_le_right α β))
theorem IsEntropyFn.meet_sandwich [IsCoverSpace C] {h : C → ℝ≥0∞} [IsEntropyFn h] (α β : C) :
    max (h α) (h β) ≤ h (α ⊓ᶜ β) ∧ h (α ⊓ᶜ β) ≤ h α + h β :=
  ⟨IsEntropyFn.max_le_meet α β, IsEntropyFn.meet_add_le α β⟩

/-- Cover-equivalent elements have equal entropy. -/
theorem IsEntropyFn.eq_of_coverEquiv {h : C → ℝ≥0∞} [IsEntropyFn h] {α β : C} (hab : α ≈ᶜ β) :
    h α = h β := le_antisymm (IsEntropyFn.anti hab.2) (IsEntropyFn.anti hab.1)

/-- Subadditivity of an entropy function over an iterated meet (`n ≤ m`). -/
theorem IsEntropyFn.iterMeet_le_sum {h : C → ℝ≥0∞} [IsEntropyFn h]
    (f : ℕ → C) {n m : ℕ} (hnm : n ≤ m) :
    h (iterMeet f n m) ≤ ∑ k ∈ Finset.Icc n m, h (f k) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hnm
  induction d with
  | zero => simp
  | succ d ih =>
    rw [show n + (d + 1) = (n + d) + 1 by omega, iterMeet_succ_right f (by omega),
      Finset.sum_Icc_succ_top (by omega)]
    exact (IsEntropyFn.meet_add_le _ _).trans
      (add_le_add_left (ih (Nat.le_add_right n d)) (h (f (n + d + 1))))

omit [CoverMeet C] in
/-- Zeroing a function on all covers equivalent to $\mathbf{1}$. -/
noncomputable def zeroAtOne [CoverOne C] (h : C → ℝ≥0∞) (α : C) : ℝ≥0∞ :=
  by classical exact if (𝟙ᶜ : C) ≤ α then 0 else h α
omit [CoverMeet C] in
theorem zeroAtOne_def [CoverOne C] (h : C → ℝ≥0∞) (α : C) :
    zeroAtOne h α = @ite _ ((𝟙ᶜ : C) ≤ α) (Classical.propDecidable _) 0 (h α) := rfl
omit [CoverMeet C] in
@[simp] theorem zeroAtOne_one [CoverOne C] (h : C → ℝ≥0∞) : zeroAtOne h 𝟙ᶜ = 0 := by
  classical simp [zeroAtOne]

end EntropyFunctions

/-- On a partial order, `zeroAtOne h` agrees with updating `h` to `0` at `𝟙ᶜ`. -/
theorem zeroAtOne_eq_update {C : Type*} [PartialOrder C] [CoverMeet C] [CoverOne C]
    [IsCoverSpace C] [IsUnitalCoverSpace C] (h : C → ℝ≥0∞) [DecidableEq C] :
    zeroAtOne h = Function.update h 𝟙ᶜ 0 := by
  classical ext α; simp only [zeroAtOne, Function.update_apply]
  by_cases h1 : (𝟙ᶜ : C) ≤ α
  · have heq : α = 𝟙ᶜ := le_antisymm (IsUnitalCoverSpace.le_one α) h1; simp [heq]
  · have hne : α ≠ 𝟙ᶜ := fun heq ↦ h1 (heq ▸ le_rfl); simp [h1, hne]

section EntropyFunctionsZero

variable {C : Type*} [Preorder C] [CoverMeet C]

/-- Zeroing `h` on the $\mathbf{1}$-equivalence class yields a unital entropy function. -/
theorem IsEntropyFn.zeroAtOne [CoverOne C] [IsCoverSpace C] [IsUnitalCoverSpace C]
    {h : C → ℝ≥0∞} [IsEntropyFn h] : IsUnitalEntropyFn (zeroAtOne h) := by
  classical
  refine ⟨⟨fun {α β} hab ↦ ?_, fun α β ↦ ?_⟩, zeroAtOne_one h⟩
  · simp only [zeroAtOne_def]
    by_cases hβ : (𝟙ᶜ : C) ≤ β <;> by_cases hα : (𝟙ᶜ : C) ≤ α
    · simp [hβ]
    · simp [hβ]
    · exact False.elim (hβ (hα.trans hab))
    · simp only [hβ, hα, ↓reduceIte]; exact IsEntropyFn.anti hab
  · simp only [zeroAtOne_def]
    by_cases h12 : (𝟙ᶜ : C) ≤ α ⊓ᶜ β
    · simp [h12]
    · by_cases h1 : (𝟙ᶜ : C) ≤ α <;> by_cases h2 : (𝟙ᶜ : C) ≤ β
      · exact False.elim (h12 ((IsUnitalCoverSpace.one_meet 𝟙ᶜ).2.trans
          (IsCoverSpace.meet_mono h1 h2)))
      · simp only [h12, h1, h2, ↓reduceIte, zero_add]
        exact IsEntropyFn.anti ((IsUnitalCoverSpace.one_meet β).2.trans
          (IsCoverSpace.meet_mono_left h1))
      · simp only [h12, h1, h2, ↓reduceIte, add_zero]
        exact IsEntropyFn.anti ((IsUnitalCoverSpace.meet_one α).2.trans
          (IsCoverSpace.meet_mono_right h2))
      · simp only [h12, h1, h2, ↓reduceIte]; exact IsEntropyFn.meet_add_le α β

/-- Single-point updating at `𝟙ᶜ` need not yield an `IsEntropyFn` on a non-antisymmetric
preorder. -/
theorem not_isEntropyFn_update_coverOne_of_preorder :
    ∃ (C : Type) (_ : Preorder C) (_ : CoverMeet C) (_ : CoverOne C)
      (_ : IsCoverSpace C) (_ : IsUnitalCoverSpace C) (h : C → ℝ≥0∞)
      (_ : IsEntropyFn h) (dec : DecidableEq C),
      ¬ @IsEntropyFn C _ _ (@Function.update C (fun _ ↦ ℝ≥0∞) dec h 𝟙ᶜ 0) := by
  let _instP : Preorder Bool :=
    { le := fun _ _ ↦ True, lt := fun _ _ ↦ False, le_refl := fun _ ↦ trivial,
      le_trans := fun _ _ _ _ _ ↦ trivial, lt_iff_le_not_ge := fun _ _ ↦ by simp }
  let _instM : CoverMeet Bool := ⟨fun _ _ ↦ false⟩
  let _instO : CoverOne Bool := ⟨true⟩
  have _instCS : IsCoverSpace Bool :=
    ⟨⟨true⟩, fun _ _ _ ↦ rfl, fun _ _ ↦ trivial, fun _ _ ↦ trivial, fun _ _ ↦ trivial⟩
  have _instU : IsUnitalCoverSpace Bool := ⟨fun _ ↦ ⟨trivial, trivial⟩, fun _ ↦ ⟨trivial, trivial⟩⟩
  let h : Bool → ℝ≥0∞ := fun _ ↦ 1
  have _instH : IsEntropyFn h := ⟨fun _ ↦ le_rfl, fun _ _ ↦ by norm_num [h]⟩
  refine ⟨Bool, _instP, _instM, _instO, _instCS, _instU, h, _instH, inferInstance, fun hbad ↦ ?_⟩
  have hle := @IsEntropyFn.anti Bool _ _ _ hbad true false trivial
  change h false ≤ Function.update h true 0 true at hle
  rw [Function.update_self] at hle; simp [h] at hle

/-- Entropy function induced on `AdjoinOne C` by setting `h 𝟙ᶜ = 0`. -/
def adjoinOneEntropy {C : Type*} (h : C → ℝ≥0∞) : AdjoinOne C → ℝ≥0∞
  | Option.none => 0
  | Option.some α => h α
@[simp] theorem adjoinOneEntropy_one {C : Type*} (h : C → ℝ≥0∞) :
    adjoinOneEntropy h 𝟙ᶜ = 0 := rfl
@[simp] theorem adjoinOneEntropy_some {C : Type*} (h : C → ℝ≥0∞) (α : C) :
    adjoinOneEntropy h (AdjoinOne.some α) = h α := rfl

/-- `adjoinOneEntropy h` is a unital entropy function when `h` is an entropy function. -/
theorem IsEntropyFn.adjoinOneEntropy {h : C → ℝ≥0∞} [IsEntropyFn h] :
    IsUnitalEntropyFn (adjoinOneEntropy h) := by
  refine ⟨⟨fun {a b} hab ↦ ?_, fun a b ↦ ?_⟩, rfl⟩
  · induction a using AdjoinOne.cases <;> induction b using AdjoinOne.cases
    · exact le_rfl
    · exact False.elim (AdjoinOne.not_one_le_some _ hab)
    · exact bot_le
    · exact IsEntropyFn.anti (h := h) (AdjoinOne.some_le_some_iff.mp hab)
  · induction a using AdjoinOne.cases <;> induction b using AdjoinOne.cases <;>
      simp only [AdjoinOne.one_eq_coverOne, AdjoinOne.one_meet_eq, AdjoinOne.meet_one_eq,
        AdjoinOne.some_meet_some, adjoinOneEntropy_one, adjoinOneEntropy_some, zero_add, add_zero,
        le_rfl]
    exact IsEntropyFn.meet_add_le (h := h) _ _

/-- Entropy function induced on `CoverQuotient C`. -/
def quotientEntropy (h : C → ℝ≥0∞) [IsEntropyFn h] : CoverQuotient C → ℝ≥0∞ :=
  Quotient.lift h fun _ _ hab ↦ IsEntropyFn.eq_of_coverEquiv hab
@[simp] theorem quotientEntropy_mk (h : C → ℝ≥0∞) [IsEntropyFn h] (α : C) :
    quotientEntropy h (CoverQuotient.mk α) = h α := rfl

/-- `quotientEntropy h` is an entropy function. -/
instance isEntropyFn_quotientEntropy [IsCoverSpace C] (h : C → ℝ≥0∞) [IsEntropyFn h] :
    IsEntropyFn (quotientEntropy h) where
  anti {a b} := CoverQuotient.ind (fun _ ↦ CoverQuotient.ind (fun _ hab ↦
    IsEntropyFn.anti (h := h) hab) b) a
  meet_add_le a b := CoverQuotient.ind (fun _ ↦ CoverQuotient.ind (fun _ ↦
    IsEntropyFn.meet_add_le (h := h) _ _) b) a

/-- `quotientEntropy h` is unital when `h` is unital. -/
theorem isUnitalEntropyFn_quotientEntropy [CoverOne C] [IsCoverSpace C]
    {h : C → ℝ≥0∞} [IsEntropyFn h] (h_one : h 𝟙ᶜ = 0) :
    IsUnitalEntropyFn (quotientEntropy h) := ⟨inferInstance, h_one⟩

/-! ### Minimal Subcover Entropy on Lattice Covers -/

section LatticeCoverEntropy

/-- Finset of subcovers of a lattice cover `s : LatticeCover L`. -/
noncomputable def latticeCoverSubcovers {L : Type*} [SemilatticeSup L] [OrderBot L] [Top L]
    (s : LatticeCover L) : Finset (Finset L) := by
  classical exact s.1.powerset.filter (fun t ↦ t.sup id = ⊤)

lemma mem_latticeCoverSubcovers {L : Type*} [SemilatticeSup L] [OrderBot L] [Top L]
    (s : LatticeCover L) : s.1 ∈ latticeCoverSubcovers s := by
  classical exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Subset.rfl, s.2⟩

/-- Minimal cardinality of a subcover of a lattice cover `s : LatticeCover L`. -/
noncomputable def latticeCoverMinCard {L : Type*} [SemilatticeSup L] [OrderBot L] [Top L]
    (s : LatticeCover L) : ℕ := by
  classical
  exact ((latticeCoverSubcovers s).image Finset.card).min'
    (Finset.image_nonempty.mpr ⟨s.1, mem_latticeCoverSubcovers s⟩)

private lemma latticeCoverMinCard_le_card {L : Type*} [SemilatticeSup L] [OrderBot L] [Top L]
    (s : LatticeCover L) {t : Finset L} (hts : t ⊆ s.1) (htop : t.sup id = ⊤) :
    latticeCoverMinCard s ≤ t.card := by
  classical
  exact Finset.min'_le _ t.card (Finset.mem_image.mpr
    ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hts, htop⟩, rfl⟩)

private lemma exists_minCard_subcover {L : Type*} [SemilatticeSup L] [OrderBot L] [Top L]
    (s : LatticeCover L) :
    ∃ t : Finset L, t ⊆ s.1 ∧ t.sup id = ⊤ ∧ t.card = latticeCoverMinCard s := by
  classical
  have hm := Finset.min'_mem ((latticeCoverSubcovers s).image Finset.card)
    (Finset.image_nonempty.mpr ⟨s.1, mem_latticeCoverSubcovers s⟩)
  obtain ⟨t, ht, hcard⟩ := Finset.mem_image.mp hm
  have ht' := Finset.mem_filter.mp ht
  exact ⟨t, Finset.mem_powerset.mp ht'.1, ht'.2, hcard⟩

/-- Logarithmic minimal-subcover entropy function on `LatticeCover L`. -/
noncomputable def latticeCoverEntropy {L : Type*} [SemilatticeSup L] [OrderBot L] [Top L]
    (s : LatticeCover L) : ℝ≥0∞ := ENNReal.ofReal (Real.log (latticeCoverMinCard s : ℝ))
theorem latticeCoverEntropy_def {L : Type*} [SemilatticeSup L] [OrderBot L] [Top L]
    (s : LatticeCover L) :
    latticeCoverEntropy s = ENNReal.ofReal (Real.log (latticeCoverMinCard s : ℝ)) := rfl

private lemma latticeCoverMinCard_anti {L : Type*} [SemilatticeSup L] [OrderBot L] [OrderTop L]
    {s₁ s₂ : LatticeCover L} (h : s₁ ≤ s₂) :
    latticeCoverMinCard s₂ ≤ latticeCoverMinCard s₁ := by
  classical
  obtain ⟨t, hts₁, htop, hcard⟩ := exists_minCard_subcover s₁
  choose! g hg_mem hg_le using fun a (ha : a ∈ s₁.1) ↦ h a ha
  refine (latticeCoverMinCard_le_card s₂ (t := t.image g) ?_ ?_).trans
    (Finset.card_image_le.trans_eq hcard)
  · intro b hb; obtain ⟨a, hat, rfl⟩ := Finset.mem_image.mp hb; exact hg_mem a (hts₁ hat)
  · refine le_antisymm le_top (htop.symm.trans_le ?_)
    rw [Finset.sup_image]; exact Finset.sup_mono_fun fun a ha ↦ hg_le a (hts₁ ha)

/-- `latticeCoverMinCard` is at least `1` when `⊤ ≠ ⊥`. -/
theorem latticeCoverMinCard_pos_of_top_ne_bot {L : Type*} [SemilatticeSup L] [OrderBot L] [Top L]
    (htop : (⊤ : L) ≠ ⊥) (s : LatticeCover L) : 1 ≤ latticeCoverMinCard s := by
  obtain ⟨t, _, ht, hcard⟩ := exists_minCard_subcover s
  rw [← hcard, Nat.succ_le_iff, Finset.card_pos]
  by_contra hne; rw [Finset.not_nonempty_iff_eq_empty] at hne
  subst hne; simp at ht; exact htop ht.symm

private lemma latticeCoverMinCard_meet_le {L : Type*} [DistribLattice L] [BoundedOrder L]
    (s₁ s₂ : LatticeCover L) :
    latticeCoverMinCard (s₁ ⊓ᶜ s₂) ≤ latticeCoverMinCard s₁ * latticeCoverMinCard s₂ := by
  classical
  obtain ⟨t₁, ht₁_sub, ht₁_top, hc₁⟩ := exists_minCard_subcover s₁
  obtain ⟨t₂, ht₂_sub, ht₂_top, hc₂⟩ := exists_minCard_subcover s₂
  let t : Finset L := (t₁ ×ˢ t₂).image (fun p : L × L ↦ p.1 ⊓ p.2)
  have hts : t ⊆ (s₁ ⊓ᶜ s₂).1 := fun x hx ↦ by
    obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp hx
    rw [Finset.mem_product] at hab
    exact LatticeCover.mem_coverMeet.mpr ⟨a, ht₁_sub hab.1, b, ht₂_sub hab.2, rfl⟩
  have htop : t.sup id = ⊤ := by
    dsimp [t]; rw [Finset.sup_image, Function.id_comp, LatticeCover.finset_sup_inf_eq,
      ht₁_top, ht₂_top, top_inf_eq]
  calc latticeCoverMinCard (s₁ ⊓ᶜ s₂) ≤ t.card := latticeCoverMinCard_le_card (s₁ ⊓ᶜ s₂) hts htop
    _ ≤ (t₁ ×ˢ t₂).card := Finset.card_image_le
    _ = latticeCoverMinCard s₁ * latticeCoverMinCard s₂ := by rw [Finset.card_product, hc₁, hc₂]

/-- `latticeCoverEntropy` is a finite unital entropy function on `LatticeCover L`. -/
theorem isUnitalEntropyFn_latticeCoverEntropy {L : Type*} [DistribLattice L] [BoundedOrder L] :
    IsUnitalEntropyFn (latticeCoverEntropy (L := L)) := by
  have hent : IsEntropyFn (latticeCoverEntropy (L := L)) := by
    refine ⟨fun {s₁ s₂} hs ↦ ?_, fun s₁ s₂ ↦ ?_⟩
    · by_cases htop : (⊤ : L) = ⊥
      · have h0 : latticeCoverMinCard s₂ = 0 := Nat.eq_zero_of_le_zero
          (latticeCoverMinCard_le_card s₂ (Finset.empty_subset _) (by simp [htop]))
        simp [latticeCoverEntropy, h0]
      · exact ENNReal.ofReal_le_ofReal (Real.log_le_log
          (Nat.cast_pos.mpr (latticeCoverMinCard_pos_of_top_ne_bot htop s₂))
          (Nat.cast_le.mpr (latticeCoverMinCard_anti hs)))
    · by_cases htop : (⊤ : L) = ⊥
      · have h0 : latticeCoverMinCard (s₁ ⊓ᶜ s₂) = 0 := Nat.eq_zero_of_le_zero
          (latticeCoverMinCard_le_card (s₁ ⊓ᶜ s₂) (Finset.empty_subset _) (by simp [htop]))
        simp [latticeCoverEntropy, h0]
      · have hm1 : (0 : ℝ) < latticeCoverMinCard s₁ :=
          Nat.cast_pos.mpr (latticeCoverMinCard_pos_of_top_ne_bot htop s₁)
        have hm2 : (0 : ℝ) < latticeCoverMinCard s₂ :=
          Nat.cast_pos.mpr (latticeCoverMinCard_pos_of_top_ne_bot htop s₂)
        have hm12 : (0 : ℝ) < latticeCoverMinCard (s₁ ⊓ᶜ s₂) :=
          Nat.cast_pos.mpr (latticeCoverMinCard_pos_of_top_ne_bot htop (s₁ ⊓ᶜ s₂))
        have hlog : Real.log (latticeCoverMinCard (s₁ ⊓ᶜ s₂) : ℝ) ≤
            Real.log (latticeCoverMinCard s₁ : ℝ) + Real.log (latticeCoverMinCard s₂ : ℝ) := by
          rw [← Real.log_mul hm1.ne' hm2.ne']
          exact Real.log_le_log hm12 (by exact_mod_cast latticeCoverMinCard_meet_le s₁ s₂)
        exact (ENNReal.ofReal_le_ofReal hlog).trans_eq
          (ENNReal.ofReal_add (Real.log_natCast_nonneg _) (Real.log_natCast_nonneg _))
  refine ⟨hent, ?_⟩
  have hle1 : latticeCoverMinCard (𝟙ᶜ : LatticeCover L) ≤ 1 :=
    latticeCoverMinCard_le_card (𝟙ᶜ : LatticeCover L) Subset.rfl Finset.sup_singleton
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle1 with h0 | h1
  · simp [latticeCoverEntropy, h0]
  · simp [latticeCoverEntropy, h1]

instance {L : Type*} [DistribLattice L] [BoundedOrder L] :
    IsEntropyFn (latticeCoverEntropy (L := L)) := isUnitalEntropyFn_latticeCoverEntropy.1

/-- `latticeCoverEntropy` is always finite (`< ⊤`). -/
theorem isFiniteEntropy_latticeCoverEntropy {L : Type*} [DistribLattice L] [BoundedOrder L] :
    IsFiniteEntropy (latticeCoverEntropy (L := L)) := fun _ ↦ ENNReal.ofReal_lt_top

end LatticeCoverEntropy

end EntropyFunctionsZero

/-! ### Morphisms, Isomorphisms, Cofinality, and Connections -/

section MorphismsAndConnections

section Morphisms

variable {C₁ C₂ C₃ : Type*} [Preorder C₁] [CoverMeet C₁] [Preorder C₂] [CoverMeet C₂]
  [Preorder C₃] [CoverMeet C₃]

/-- Cover-space morphism `[m1]`: monotone and preserving meet up to `≈ᶜ`. -/
def IsCoverMorphism (f : C₁ → C₂) : Prop :=
  Monotone f ∧ ∀ α β : C₁, f (α ⊓ᶜ β) ≈ᶜ f α ⊓ᶜ f β

/-- Lower map (`l-map`): monotone, `[l1]` `f (α ⊓ᶜ β) ≤ f α ⊓ᶜ f β`, and `[l2]` `h₂ (f α) ≤ h₁
α`. -/
def IsLowerMap (h₁ : C₁ → ℝ≥0∞) (h₂ : C₂ → ℝ≥0∞) (f : C₁ → C₂) : Prop :=
  Monotone f ∧ (∀ α β : C₁, f (α ⊓ᶜ β) ≤ f α ⊓ᶜ f β) ∧ (∀ α : C₁, h₂ (f α) ≤ h₁ α)

/-- Upper map (`u-map`): monotone, `[u1]` `f α ⊓ᶜ f β ≤ f (α ⊓ᶜ β)`, and `[u2]` `h₁ α ≤ h₂ (f
α)`. -/
def IsUpperMap (h₁ : C₁ → ℝ≥0∞) (h₂ : C₂ → ℝ≥0∞) (f : C₁ → C₂) : Prop :=
  Monotone f ∧ (∀ α β : C₁, f α ⊓ᶜ f β ≤ f (α ⊓ᶜ β)) ∧ (∀ α : C₁, h₁ α ≤ h₂ (f α))

/-- Lower morphism (`l-morphism`): cover morphism satisfying `[l2]`. -/
def IsLowerMorphism (h₁ : C₁ → ℝ≥0∞) (h₂ : C₂ → ℝ≥0∞) (f : C₁ → C₂) : Prop :=
  Monotone f ∧ (∀ α β : C₁, f (α ⊓ᶜ β) ≈ᶜ f α ⊓ᶜ f β) ∧ (∀ α : C₁, h₂ (f α) ≤ h₁ α)

/-- Upper morphism (`u-morphism`): cover morphism satisfying `[u2]`. -/
def IsUpperMorphism (h₁ : C₁ → ℝ≥0∞) (h₂ : C₂ → ℝ≥0∞) (f : C₁ → C₂) : Prop :=
  Monotone f ∧ (∀ α β : C₁, f (α ⊓ᶜ β) ≈ᶜ f α ⊓ᶜ f β) ∧ (∀ α : C₁, h₁ α ≤ h₂ (f α))

/-- Entropy homomorphism: cover morphism preserving entropy `[m2]`. -/
def IsEntropyHom (h₁ : C₁ → ℝ≥0∞) (h₂ : C₂ → ℝ≥0∞) (f : C₁ → C₂) : Prop :=
  Monotone f ∧ (∀ α β : C₁, f (α ⊓ᶜ β) ≈ᶜ f α ⊓ᶜ f β) ∧ (∀ α : C₁, h₂ (f α) = h₁ α)

/-- Entropy isomorphism: equivalence `e : C₁ ≃ C₂` whose forward and inverse maps are
homomorphisms. -/
def IsEntropyIso (h₁ : C₁ → ℝ≥0∞) (h₂ : C₂ → ℝ≥0∞) (e : C₁ ≃ C₂) : Prop :=
  IsEntropyHom h₁ h₂ e ∧ IsEntropyHom h₂ h₁ e.symm

omit [CoverMeet C₁] [CoverMeet C₂] in
/-- Bi-monotone equivalence: both `e` and `e.symm` are monotone. -/
def IsBiMonotone (e : C₁ ≃ C₂) : Prop := Monotone e ∧ Monotone e.symm

omit [CoverMeet C₁] [CoverMeet C₂] in
/-- Unital map: `f 𝟙ᶜ = 𝟙ᶜ`. -/
def IsUnitalCoverMap {C₁ C₂ : Type*} [CoverOne C₁] [CoverOne C₂] (f : C₁ → C₂) : Prop :=
  f 𝟙ᶜ = 𝟙ᶜ

@[simp, grind =] theorem isCoverMorphism_iff {f : C₁ → C₂} :
    IsCoverMorphism f ↔ Monotone f ∧ ∀ α β : C₁, f (α ⊓ᶜ β) ≈ᶜ f α ⊓ᶜ f β := Iff.rfl
@[simp, grind =] theorem isLowerMap_iff {h₁ : C₁ → ℝ≥0∞} {h₂ : C₂ → ℝ≥0∞} {f : C₁ → C₂} :
    IsLowerMap h₁ h₂ f ↔
      Monotone f ∧ (∀ α β : C₁, f (α ⊓ᶜ β) ≤ f α ⊓ᶜ f β) ∧ (∀ α : C₁, h₂ (f α) ≤ h₁ α) :=
  Iff.rfl
@[simp, grind =] theorem isUpperMap_iff {h₁ : C₁ → ℝ≥0∞} {h₂ : C₂ → ℝ≥0∞} {f : C₁ → C₂} :
    IsUpperMap h₁ h₂ f ↔
      Monotone f ∧ (∀ α β : C₁, f α ⊓ᶜ f β ≤ f (α ⊓ᶜ β)) ∧ (∀ α : C₁, h₁ α ≤ h₂ (f α)) :=
  Iff.rfl
@[simp, grind =] theorem isLowerMorphism_iff {h₁ : C₁ → ℝ≥0∞} {h₂ : C₂ → ℝ≥0∞} {f : C₁ → C₂} :
    IsLowerMorphism h₁ h₂ f ↔
      Monotone f ∧ (∀ α β : C₁, f (α ⊓ᶜ β) ≈ᶜ f α ⊓ᶜ f β) ∧ (∀ α : C₁, h₂ (f α) ≤ h₁ α) :=
  Iff.rfl
@[simp, grind =] theorem isUpperMorphism_iff {h₁ : C₁ → ℝ≥0∞} {h₂ : C₂ → ℝ≥0∞} {f : C₁ → C₂} :
    IsUpperMorphism h₁ h₂ f ↔
      Monotone f ∧ (∀ α β : C₁, f (α ⊓ᶜ β) ≈ᶜ f α ⊓ᶜ f β) ∧ (∀ α : C₁, h₁ α ≤ h₂ (f α)) :=
  Iff.rfl
@[simp, grind =] theorem isEntropyHom_iff {h₁ : C₁ → ℝ≥0∞} {h₂ : C₂ → ℝ≥0∞} {f : C₁ → C₂} :
    IsEntropyHom h₁ h₂ f ↔
      Monotone f ∧ (∀ α β : C₁, f (α ⊓ᶜ β) ≈ᶜ f α ⊓ᶜ f β) ∧ (∀ α : C₁, h₂ (f α) = h₁ α) :=
  Iff.rfl
@[simp, grind =] theorem isEntropyIso_iff {h₁ : C₁ → ℝ≥0∞} {h₂ : C₂ → ℝ≥0∞} {e : C₁ ≃ C₂} :
    IsEntropyIso h₁ h₂ e ↔ IsEntropyHom h₁ h₂ e ∧ IsEntropyHom h₂ h₁ e.symm := Iff.rfl
omit [CoverMeet C₁] [CoverMeet C₂] in
@[simp, grind =] theorem isBiMonotone_iff {e : C₁ ≃ C₂} :
    IsBiMonotone e ↔ Monotone e ∧ Monotone e.symm := Iff.rfl
omit [CoverMeet C₁] [CoverMeet C₂] in
@[simp, grind =] theorem isUnitalCoverMap_iff {C₁ C₂ : Type*} [CoverOne C₁] [CoverOne C₂]
    {f : C₁ → C₂} : IsUnitalCoverMap f ↔ f 𝟙ᶜ = 𝟙ᶜ := Iff.rfl

/-- Diagram implications between morphism classes. -/
theorem IsEntropyHom.toIsLowerMorphism {h₁ : C₁ → ℝ≥0∞} {h₂ : C₂ → ℝ≥0∞} {f : C₁ → C₂}
    (hf : IsEntropyHom h₁ h₂ f) : IsLowerMorphism h₁ h₂ f := ⟨hf.1, hf.2.1, fun α ↦ (hf.2.2 α).le⟩
theorem IsEntropyHom.toIsUpperMorphism {h₁ : C₁ → ℝ≥0∞} {h₂ : C₂ → ℝ≥0∞} {f : C₁ → C₂}
    (hf : IsEntropyHom h₁ h₂ f) : IsUpperMorphism h₁ h₂ f := ⟨hf.1, hf.2.1, fun α ↦ (hf.2.2 α).ge⟩
theorem IsLowerMorphism.toIsLowerMap {h₁ : C₁ → ℝ≥0∞} {h₂ : C₂ → ℝ≥0∞} {f : C₁ → C₂}
    (hf : IsLowerMorphism h₁ h₂ f) : IsLowerMap h₁ h₂ f :=
  ⟨hf.1, fun α β ↦ (hf.2.1 α β).1, hf.2.2⟩
theorem IsLowerMorphism.toIsCoverMorphism {h₁ : C₁ → ℝ≥0∞} {h₂ : C₂ → ℝ≥0∞} {f : C₁ → C₂}
    (hf : IsLowerMorphism h₁ h₂ f) : IsCoverMorphism f := ⟨hf.1, hf.2.1⟩
theorem IsUpperMorphism.toIsUpperMap {h₁ : C₁ → ℝ≥0∞} {h₂ : C₂ → ℝ≥0∞} {f : C₁ → C₂}
    (hf : IsUpperMorphism h₁ h₂ f) : IsUpperMap h₁ h₂ f :=
  ⟨hf.1, fun α β ↦ (hf.2.1 α β).2, hf.2.2⟩
theorem IsUpperMorphism.toIsCoverMorphism {h₁ : C₁ → ℝ≥0∞} {h₂ : C₂ → ℝ≥0∞} {f : C₁ → C₂}
    (hf : IsUpperMorphism h₁ h₂ f) : IsCoverMorphism f := ⟨hf.1, hf.2.1⟩
theorem IsEntropyHom.toIsCoverMorphism {h₁ : C₁ → ℝ≥0∞} {h₂ : C₂ → ℝ≥0∞} {f : C₁ → C₂}
    (hf : IsEntropyHom h₁ h₂ f) : IsCoverMorphism f := ⟨hf.1, hf.2.1⟩

theorem isEntropyHom_iff_isLowerMap_and_isUpperMap {h₁ : C₁ → ℝ≥0∞} {h₂ : C₂ → ℝ≥0∞}
    {f : C₁ → C₂} :
    IsEntropyHom h₁ h₂ f ↔ IsLowerMap h₁ h₂ f ∧ IsUpperMap h₁ h₂ f :=
  ⟨fun hf ↦ ⟨hf.toIsLowerMorphism.toIsLowerMap, hf.toIsUpperMorphism.toIsUpperMap⟩,
    fun ⟨hl, hu⟩ ↦ ⟨hl.1, fun α β ↦ ⟨hl.2.1 α β, hu.2.1 α β⟩,
      fun α ↦ le_antisymm (hl.2.2 α) (hu.2.2 α)⟩⟩

/-- Generalization of `[l1]` to iterated meets. -/
theorem IsLowerMap.map_iterMeet_le [IsCoverSpace C₂] {h₁ : C₁ → ℝ≥0∞} {h₂ : C₂ → ℝ≥0∞}
    {f : C₁ → C₂} (hf : IsLowerMap h₁ h₂ f) (α : ℕ → C₁) {n m : ℕ} (hnm : n ≤ m) :
    f (iterMeet α n m) ≤ iterMeet (f ∘ α) n m := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hnm
  induction d with
  | zero => simp
  | succ d ih =>
    rw [show n + (d + 1) = (n + d) + 1 by omega, iterMeet_succ_right α (by omega),
      iterMeet_succ_right (f ∘ α) (by omega)]
    exact (hf.2.1 _ _).trans (IsCoverSpace.meet_mono_left (ih (Nat.le_add_right n d)))

/-- Generalization of `[u1]` to iterated meets. -/
theorem IsUpperMap.le_map_iterMeet [IsCoverSpace C₂] {h₁ : C₁ → ℝ≥0∞} {h₂ : C₂ → ℝ≥0∞}
    {f : C₁ → C₂} (hf : IsUpperMap h₁ h₂ f) (α : ℕ → C₁) {n m : ℕ} (hnm : n ≤ m) :
    iterMeet (f ∘ α) n m ≤ f (iterMeet α n m) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hnm
  induction d with
  | zero => simp
  | succ d ih =>
    rw [show n + (d + 1) = (n + d) + 1 by omega, iterMeet_succ_right α (by omega),
      iterMeet_succ_right (f ∘ α) (by omega)]
    exact (IsCoverSpace.meet_mono_left (ih (Nat.le_add_right n d))).trans (hf.2.1 _ _)

/-- Generalization of `[m1]` to iterated meets. -/
theorem IsCoverMorphism.map_iterMeet [IsCoverSpace C₂] {f : C₁ → C₂} (hf : IsCoverMorphism f)
    (α : ℕ → C₁) {n m : ℕ} (hnm : n ≤ m) : f (iterMeet α n m) ≈ᶜ iterMeet (f ∘ α) n m :=
  ⟨IsLowerMap.map_iterMeet_le (h₁ := fun _ ↦ 0) (h₂ := fun _ ↦ 0)
    ⟨hf.1, fun x y ↦ (hf.2 x y).1, fun _ ↦ le_rfl⟩ α hnm,
   IsUpperMap.le_map_iterMeet (h₁ := fun _ ↦ 0) (h₂ := fun _ ↦ 0)
    ⟨hf.1, fun x y ↦ (hf.2 x y).2, fun _ ↦ le_rfl⟩ α hnm⟩

/-- Bi-monotone duality: `e` is a lower map iff `e.symm` is an upper
map. -/
theorem isLowerMap_iff_upperMap_symm {h₁ : C₁ → ℝ≥0∞} {h₂ : C₂ → ℝ≥0∞} {e : C₁ ≃ C₂}
    (he : IsBiMonotone e) : IsLowerMap h₁ h₂ e ↔ IsUpperMap h₂ h₁ e.symm := by
  refine ⟨fun h ↦ ⟨he.2, fun γ δ ↦ ?_, fun γ ↦ ?_⟩, fun h ↦ ⟨he.1, fun α β ↦ ?_, fun α ↦ ?_⟩⟩
  · simpa using he.2 ((h.2.1 (e.symm γ) (e.symm δ)).trans_eq (by simp))
  · simpa using h.2.2 (e.symm γ)
  · simpa using he.1 ((h.2.1 (e α) (e β)).trans' (by simp))
  · simpa using h.2.2 (e α)

/-- Bi-monotone duality for morphisms. -/
theorem isCoverMorphism_iff_symm {e : C₁ ≃ C₂} (he : IsBiMonotone e) :
    IsCoverMorphism e ↔ IsCoverMorphism e.symm := by
  refine ⟨fun h ↦ ⟨he.2, fun γ δ ↦ ?_⟩, fun h ↦ ⟨he.1, fun α β ↦ ?_⟩⟩
  · have h' := h.2 (e.symm γ) (e.symm δ)
    refine ⟨?_, ?_⟩
    · simpa using he.2 h'.2
    · simpa using he.2 h'.1
  · have h' := h.2 (e α) (e β)
    refine ⟨?_, ?_⟩
    · simpa using he.1 h'.2
    · simpa using he.1 h'.1

/-- Bi-monotone characterization of entropy isomorphisms. -/
theorem isEntropyIso_iff_biMonotone_hom {h₁ : C₁ → ℝ≥0∞} {h₂ : C₂ → ℝ≥0∞} {e : C₁ ≃ C₂} :
    IsEntropyIso h₁ h₂ e ↔ IsBiMonotone e ∧ IsEntropyHom h₁ h₂ e := by
  refine ⟨fun h ↦ ⟨⟨h.1.1, h.2.1⟩, h.1⟩, fun ⟨he, h⟩ ↦ ⟨h, ?_⟩⟩
  exact ⟨he.2, ((isCoverMorphism_iff_symm he).mp h.toIsCoverMorphism).2,
    fun γ ↦ by simpa using (h.2.2 (e.symm γ)).symm⟩

/-- Category-isomorphism characterization. -/
theorem isEntropyIso_iff_both_isLowerMap {h₁ : C₁ → ℝ≥0∞} {h₂ : C₂ → ℝ≥0∞} {e : C₁ ≃ C₂} :
    IsEntropyIso h₁ h₂ e ↔ IsLowerMap h₁ h₂ e ∧ IsLowerMap h₂ h₁ e.symm := by
  refine ⟨fun h ↦ ⟨h.1.toIsLowerMorphism.toIsLowerMap, h.2.toIsLowerMorphism.toIsLowerMap⟩,
    fun ⟨h₁₂, h₂₁⟩ ↦ ?_⟩
  have hbi : IsBiMonotone e := ⟨h₁₂.1, h₂₁.1⟩
  have hbis : IsBiMonotone e.symm := ⟨h₂₁.1, h₁₂.1⟩
  have hu₁₂ : IsUpperMap h₁ h₂ e := by
    have htmp := (isLowerMap_iff_upperMap_symm hbis).mp h₂₁
    exact ⟨htmp.1, htmp.2.1, htmp.2.2⟩
  exact isEntropyIso_iff_biMonotone_hom.mpr
    ⟨hbi, isEntropyHom_iff_isLowerMap_and_isUpperMap.mpr ⟨h₁₂, hu₁₂⟩⟩

/-- Identity and composition closures. -/
theorem isCoverMorphism_id : IsCoverMorphism (id : C₁ → C₁) :=
  ⟨monotone_id, fun _ _ ↦ coverEquiv_rfl⟩
theorem isCoverMorphism_comp {g : C₂ → C₃} {f : C₁ → C₂}
    (hg : IsCoverMorphism g) (hf : IsCoverMorphism f) : IsCoverMorphism (g ∘ f) :=
  ⟨hg.1.comp hf.1, fun α β ↦ ⟨(hg.1 (hf.2 α β).1).trans (hg.2 _ _).1,
    (hg.2 _ _).2.trans (hg.1 (hf.2 α β).2)⟩⟩

theorem isLowerMap_id (h : C₁ → ℝ≥0∞) : IsLowerMap h h id :=
  ⟨monotone_id, fun _ _ ↦ le_rfl, fun _ ↦ le_rfl⟩
theorem isLowerMap_comp {h₁ : C₁ → ℝ≥0∞} {h₂ : C₂ → ℝ≥0∞} {h₃ : C₃ → ℝ≥0∞}
    {g : C₂ → C₃} {f : C₁ → C₂} (hg : IsLowerMap h₂ h₃ g) (hf : IsLowerMap h₁ h₂ f) :
    IsLowerMap h₁ h₃ (g ∘ f) :=
  ⟨hg.1.comp hf.1, fun α β ↦ (hg.1 (hf.2.1 α β)).trans (hg.2.1 _ _),
    fun α ↦ (hg.2.2 _).trans (hf.2.2 α)⟩

theorem isUpperMap_id (h : C₁ → ℝ≥0∞) : IsUpperMap h h id :=
  ⟨monotone_id, fun _ _ ↦ le_rfl, fun _ ↦ le_rfl⟩
theorem isUpperMap_comp {h₁ : C₁ → ℝ≥0∞} {h₂ : C₂ → ℝ≥0∞} {h₃ : C₃ → ℝ≥0∞}
    {g : C₂ → C₃} {f : C₁ → C₂} (hg : IsUpperMap h₂ h₃ g) (hf : IsUpperMap h₁ h₂ f) :
    IsUpperMap h₁ h₃ (g ∘ f) :=
  ⟨hg.1.comp hf.1, fun α β ↦ (hg.2.1 _ _).trans (hg.1 (hf.2.1 α β)),
    fun α ↦ (hf.2.2 α).trans (hg.2.2 _)⟩

theorem isLowerMorphism_id (h : C₁ → ℝ≥0∞) : IsLowerMorphism h h id :=
  ⟨monotone_id, fun _ _ ↦ coverEquiv_rfl, fun _ ↦ le_rfl⟩
theorem isLowerMorphism_comp {h₁ : C₁ → ℝ≥0∞} {h₂ : C₂ → ℝ≥0∞} {h₃ : C₃ → ℝ≥0∞}
    {g : C₂ → C₃} {f : C₁ → C₂} (hg : IsLowerMorphism h₂ h₃ g) (hf : IsLowerMorphism h₁ h₂ f) :
    IsLowerMorphism h₁ h₃ (g ∘ f) :=
  let hc := isCoverMorphism_comp hg.toIsCoverMorphism hf.toIsCoverMorphism
  ⟨hc.1, hc.2, fun α ↦ (hg.2.2 _).trans (hf.2.2 α)⟩

theorem isUpperMorphism_id (h : C₁ → ℝ≥0∞) : IsUpperMorphism h h id :=
  ⟨monotone_id, fun _ _ ↦ coverEquiv_rfl, fun _ ↦ le_rfl⟩
theorem isUpperMorphism_comp {h₁ : C₁ → ℝ≥0∞} {h₂ : C₂ → ℝ≥0∞} {h₃ : C₃ → ℝ≥0∞}
    {g : C₂ → C₃} {f : C₁ → C₂} (hg : IsUpperMorphism h₂ h₃ g) (hf : IsUpperMorphism h₁ h₂ f) :
    IsUpperMorphism h₁ h₃ (g ∘ f) :=
  let hc := isCoverMorphism_comp hg.toIsCoverMorphism hf.toIsCoverMorphism
  ⟨hc.1, hc.2, fun α ↦ (hf.2.2 α).trans (hg.2.2 _)⟩

theorem isEntropyHom_id (h : C₁ → ℝ≥0∞) : IsEntropyHom h h id :=
  ⟨monotone_id, fun _ _ ↦ coverEquiv_rfl, fun _ ↦ rfl⟩
theorem isEntropyHom_comp {h₁ : C₁ → ℝ≥0∞} {h₂ : C₂ → ℝ≥0∞} {h₃ : C₃ → ℝ≥0∞}
    {g : C₂ → C₃} {f : C₁ → C₂} (hg : IsEntropyHom h₂ h₃ g) (hf : IsEntropyHom h₁ h₂ f) :
    IsEntropyHom h₁ h₃ (g ∘ f) :=
  let hc := isCoverMorphism_comp hg.toIsCoverMorphism hf.toIsCoverMorphism
  ⟨hc.1, hc.2, fun α ↦ (hg.2.2 _).trans (hf.2.2 α)⟩

theorem IsEntropyIso.refl (h : C₁ → ℝ≥0∞) : IsEntropyIso h h (Equiv.refl C₁) :=
  ⟨isEntropyHom_id h, isEntropyHom_id h⟩
theorem IsEntropyIso.symm {h₁ : C₁ → ℝ≥0∞} {h₂ : C₂ → ℝ≥0∞} {e : C₁ ≃ C₂}
    (he : IsEntropyIso h₁ h₂ e) : IsEntropyIso h₂ h₁ e.symm := ⟨he.2, he.1⟩
theorem IsEntropyIso.trans {h₁ : C₁ → ℝ≥0∞} {h₂ : C₂ → ℝ≥0∞} {h₃ : C₃ → ℝ≥0∞}
    {e₁ : C₁ ≃ C₂} {e₂ : C₂ ≃ C₃} (h₁₂ : IsEntropyIso h₁ h₂ e₁) (h₂₃ : IsEntropyIso h₂ h₃ e₂) :
    IsEntropyIso h₁ h₃ (e₁.trans e₂) :=
  ⟨isEntropyHom_comp (f := e₁) (g := e₂) h₂₃.1 h₁₂.1,
   isEntropyHom_comp (f := e₂.symm) (g := e₁.symm) h₁₂.2 h₂₃.2⟩

/-- Iterate closures. -/
theorem IsCoverMorphism.iterate {f : C₁ → C₁} (hf : IsCoverMorphism f) :
    ∀ n : ℕ, IsCoverMorphism (f^[n])
  | 0 => isCoverMorphism_id
  | n + 1 => isCoverMorphism_comp (hf.iterate n) hf

theorem IsLowerMap.iterate {h : C₁ → ℝ≥0∞} {f : C₁ → C₁} (hf : IsLowerMap h h f) :
    ∀ n : ℕ, IsLowerMap h h (f^[n])
  | 0 => isLowerMap_id h
  | n + 1 => isLowerMap_comp (hf.iterate n) hf

theorem IsUpperMap.iterate {h : C₁ → ℝ≥0∞} {f : C₁ → C₁} (hf : IsUpperMap h h f) :
    ∀ n : ℕ, IsUpperMap h h (f^[n])
  | 0 => isUpperMap_id h
  | n + 1 => isUpperMap_comp (hf.iterate n) hf

theorem IsLowerMorphism.iterate {h : C₁ → ℝ≥0∞} {f : C₁ → C₁} (hf : IsLowerMorphism h h f) :
    ∀ n : ℕ, IsLowerMorphism h h (f^[n])
  | 0 => isLowerMorphism_id h
  | n + 1 => isLowerMorphism_comp (hf.iterate n) hf

theorem IsUpperMorphism.iterate {h : C₁ → ℝ≥0∞} {f : C₁ → C₁} (hf : IsUpperMorphism h h f) :
    ∀ n : ℕ, IsUpperMorphism h h (f^[n])
  | 0 => isUpperMorphism_id h
  | n + 1 => isUpperMorphism_comp (hf.iterate n) hf

theorem IsEntropyHom.iterate {h : C₁ → ℝ≥0∞} {f : C₁ → C₁} (hf : IsEntropyHom h h f) :
    ∀ n : ℕ, IsEntropyHom h h (f^[n])
  | 0 => isEntropyHom_id h
  | n + 1 => isEntropyHom_comp (hf.iterate n) hf

/-- Integer powers (`zpow`) of an entropy automorphism remain entropy isomorphisms. -/
theorem IsEntropyIso.zpow {h : C₁ → ℝ≥0∞} {e : Equiv.Perm C₁} (he : IsEntropyIso h h e) :
    ∀ n : ℤ, IsEntropyIso h h (e ^ n)
  | Int.ofNat k => by
    change IsEntropyIso h h (e ^ k)
    refine ⟨?_, ?_⟩
    · simpa [Equiv.Perm.coe_pow] using he.1.iterate k
    · have hs : ((e ^ k).symm : C₁ → C₁) = (e.symm)^[k] := by
        change ⇑((e ^ k)⁻¹) = _; rw [← inv_pow]; exact Equiv.Perm.coe_pow e⁻¹ k
      rw [isEntropyHom_iff] at *; simpa [hs] using he.2.iterate k
  | Int.negSucc k => by
    rw [zpow_negSucc]; refine IsEntropyIso.symm ?_
    change IsEntropyIso h h (e ^ (k + 1))
    refine ⟨?_, ?_⟩
    · simpa [Equiv.Perm.coe_pow] using he.1.iterate (k + 1)
    · have hs : ((e ^ (k + 1)).symm : C₁ → C₁) = (e.symm)^[k + 1] := by
        change ⇑((e ^ (k + 1))⁻¹) = _; rw [← inv_pow]; exact Equiv.Perm.coe_pow e⁻¹ (k + 1)
      rw [isEntropyHom_iff] at *; simpa [hs] using he.2.iterate (k + 1)

/-- Canonical quotient map `CoverQuotient.mk` and embedding `AdjoinOne.some` are homs. -/
theorem isEntropyHom_coverQuotient_mk [IsCoverSpace C₁] (h : C₁ → ℝ≥0∞) [IsEntropyFn h] :
    IsEntropyHom h (quotientEntropy h) CoverQuotient.mk :=
  ⟨fun _ _ hle ↦ hle, fun _ _ ↦ coverEquiv_rfl, fun _ ↦ rfl⟩

theorem isEntropyHom_adjoinOne_some (h : C₁ → ℝ≥0∞) :
    IsEntropyHom h (adjoinOneEntropy h) AdjoinOne.some :=
  ⟨fun _ _ hle ↦ hle, fun _ _ ↦ coverEquiv_rfl, fun _ ↦ rfl⟩

end Morphisms

section CofinalityAndConnections

/-- Cofinal subset of a preorder. -/
def IsCofinalSet {C : Type*} [LE C] (S : Set C) : Prop := ∀ α : C, ∃ β ∈ S, β ≤ α

/-- Cofinal map into a preorder: every cover is refined by the image of
some element. -/
def IsCofinalMap {C₁ C₂ : Type*} [LE C₂] (f : C₁ → C₂) : Prop := ∀ β : C₂, ∃ α : C₁, f α ≤ β

@[simp, grind =] theorem isCofinalSet_iff {C : Type*} [LE C] {S : Set C} :
    IsCofinalSet S ↔ ∀ α : C, ∃ β ∈ S, β ≤ α := Iff.rfl
@[simp, grind =] theorem isCofinalMap_iff {C₁ C₂ : Type*} [LE C₂] {f : C₁ → C₂} :
    IsCofinalMap f ↔ ∀ β : C₂, ∃ α : C₁, f α ≤ β := Iff.rfl

theorem isCofinalMap_iff_isCofinalSet_range {C₁ C₂ : Type*} [LE C₂] {f : C₁ → C₂} :
    IsCofinalMap f ↔ IsCofinalSet (Set.range f) :=
  ⟨fun h β ↦ let ⟨α, hα⟩ := h β; ⟨f α, ⟨α, rfl⟩, hα⟩,
   fun h β ↦ let ⟨_, ⟨α, rfl⟩, hα⟩ := h β; ⟨α, hα⟩⟩

theorem isCofinalMap_of_surjective {C₁ C₂ : Type*} [Preorder C₂] {f : C₁ → C₂}
    (hf : Function.Surjective f) : IsCofinalMap f := fun β ↦ let ⟨α, hα⟩ := hf β; ⟨α, hα.le⟩

theorem isCofinalMap_id {C : Type*} [Preorder C] : IsCofinalMap (id : C → C) :=
  fun α ↦ ⟨α, le_rfl⟩

theorem isCofinalMap_comp {C₁ C₂ C₃ : Type*} [Preorder C₂] [Preorder C₃]
    {g : C₂ → C₃} {f : C₁ → C₂} (hg : IsCofinalMap g) (hf : IsCofinalMap f)
    (hmono : Monotone g) : IsCofinalMap (g ∘ f) :=
  fun γ ↦ let ⟨β, hβ⟩ := hg γ; let ⟨α, hα⟩ := hf β; ⟨α, (hmono hα).trans hβ⟩

variable {C₁ C₂ C₃ : Type*} [Preorder C₁] [CoverMeet C₁] [Preorder C₂] [CoverMeet C₂]
  [Preorder C₃] [CoverMeet C₃]

/-- Lower connection `μ : lam₁ → lam₂`: lower map with `[l3]`. -/
def IsLowerConnection (h₁ : C₁ → ℝ≥0∞) (h₂ : C₂ → ℝ≥0∞) (lam₁ : C₁ → C₁) (lam₂ : C₂ → C₂)
    (μ : C₁ → C₂) : Prop :=
  IsLowerMap h₁ h₂ μ ∧ ∀ α : C₁, μ (lam₁ α) ≤ lam₂ (μ α)

/-- Upper connection `μ : lam₁ → lam₂`: upper map with `[u3]`. -/
def IsUpperConnection (h₁ : C₁ → ℝ≥0∞) (h₂ : C₂ → ℝ≥0∞) (lam₁ : C₁ → C₁) (lam₂ : C₂ → C₂)
    (μ : C₁ → C₂) : Prop :=
  IsUpperMap h₁ h₂ μ ∧ ∀ α : C₁, lam₂ (μ α) ≤ μ (lam₁ α)

/-- Connection `μ : lam₁ → lam₂`: homomorphism with `[m3]`. -/
def IsConnection (h₁ : C₁ → ℝ≥0∞) (h₂ : C₂ → ℝ≥0∞) (lam₁ : C₁ → C₁) (lam₂ : C₂ → C₂)
    (μ : C₁ → C₂) : Prop :=
  IsEntropyHom h₁ h₂ μ ∧ ∀ α : C₁, μ (lam₁ α) ≈ᶜ lam₂ (μ α)

/-- Conjugation `e : lam₁ → lam₂`: isomorphism with `[m3]`. -/
def IsConjugation (h₁ : C₁ → ℝ≥0∞) (h₂ : C₂ → ℝ≥0∞) (lam₁ : C₁ → C₁) (lam₂ : C₂ → C₂)
    (e : C₁ ≃ C₂) : Prop :=
  IsEntropyIso h₁ h₂ e ∧ ∀ α : C₁, e (lam₁ α) ≈ᶜ lam₂ (e α)

/-- Existence of a conjugation between `lam₁` and `lam₂`. -/
def AreConjugate (h₁ : C₁ → ℝ≥0∞) (h₂ : C₂ → ℝ≥0∞) (lam₁ : C₁ → C₁) (lam₂ : C₂ → C₂) : Prop :=
  ∃ e : C₁ ≃ C₂, IsConjugation h₁ h₂ lam₁ lam₂ e

@[simp, grind =] theorem isLowerConnection_iff {h₁ : C₁ → ℝ≥0∞} {h₂ : C₂ → ℝ≥0∞}
    {lam₁ : C₁ → C₁} {lam₂ : C₂ → C₂} {μ : C₁ → C₂} :
    IsLowerConnection h₁ h₂ lam₁ lam₂ μ ↔
      IsLowerMap h₁ h₂ μ ∧ ∀ α : C₁, μ (lam₁ α) ≤ lam₂ (μ α) := Iff.rfl
@[simp, grind =] theorem isUpperConnection_iff {h₁ : C₁ → ℝ≥0∞} {h₂ : C₂ → ℝ≥0∞}
    {lam₁ : C₁ → C₁} {lam₂ : C₂ → C₂} {μ : C₁ → C₂} :
    IsUpperConnection h₁ h₂ lam₁ lam₂ μ ↔
      IsUpperMap h₁ h₂ μ ∧ ∀ α : C₁, lam₂ (μ α) ≤ μ (lam₁ α) := Iff.rfl
@[simp, grind =] theorem isConnection_iff {h₁ : C₁ → ℝ≥0∞} {h₂ : C₂ → ℝ≥0∞}
    {lam₁ : C₁ → C₁} {lam₂ : C₂ → C₂} {μ : C₁ → C₂} :
    IsConnection h₁ h₂ lam₁ lam₂ μ ↔
      IsEntropyHom h₁ h₂ μ ∧ ∀ α : C₁, μ (lam₁ α) ≈ᶜ lam₂ (μ α) := Iff.rfl
@[simp, grind =] theorem isConjugation_iff {h₁ : C₁ → ℝ≥0∞} {h₂ : C₂ → ℝ≥0∞}
    {lam₁ : C₁ → C₁} {lam₂ : C₂ → C₂} {e : C₁ ≃ C₂} :
    IsConjugation h₁ h₂ lam₁ lam₂ e ↔
      IsEntropyIso h₁ h₂ e ∧ ∀ α : C₁, e (lam₁ α) ≈ᶜ lam₂ (e α) := Iff.rfl

theorem isConnection_iff_lower_and_upper {h₁ : C₁ → ℝ≥0∞} {h₂ : C₂ → ℝ≥0∞}
    {lam₁ : C₁ → C₁} {lam₂ : C₂ → C₂} {μ : C₁ → C₂} :
    IsConnection h₁ h₂ lam₁ lam₂ μ ↔
      IsLowerConnection h₁ h₂ lam₁ lam₂ μ ∧ IsUpperConnection h₁ h₂ lam₁ lam₂ μ :=
  ⟨fun h ↦ ⟨⟨h.1.toIsLowerMorphism.toIsLowerMap, fun α ↦ (h.2 α).1⟩,
    ⟨h.1.toIsUpperMorphism.toIsUpperMap, fun α ↦ (h.2 α).2⟩⟩,
   fun ⟨hl, hu⟩ ↦ ⟨isEntropyHom_iff_isLowerMap_and_isUpperMap.mpr ⟨hl.1, hu.1⟩,
     fun α ↦ ⟨hl.2 α, hu.2 α⟩⟩⟩

/-- Composition and identity for connections (`(1)`). -/
theorem isLowerConnection_id (h : C₁ → ℝ≥0∞) (lam₁ : C₁ → C₁) :
    IsLowerConnection h h lam₁ lam₁ id := ⟨isLowerMap_id h, fun _ ↦ le_rfl⟩
theorem isLowerConnection_comp {h₁ : C₁ → ℝ≥0∞} {h₂ : C₂ → ℝ≥0∞} {h₃ : C₃ → ℝ≥0∞}
    {lam₁ : C₁ → C₁} {lam₂ : C₂ → C₂} {lam₃ : C₃ → C₃} {μ₁ : C₁ → C₂} {μ₂ : C₂ → C₃}
    (h₂₃ : IsLowerConnection h₂ h₃ lam₂ lam₃ μ₂) (h₁₂ : IsLowerConnection h₁ h₂ lam₁ lam₂ μ₁) :
    IsLowerConnection h₁ h₃ lam₁ lam₃ (μ₂ ∘ μ₁) :=
  ⟨isLowerMap_comp h₂₃.1 h₁₂.1, fun α ↦ (h₂₃.1.1 (h₁₂.2 α)).trans (h₂₃.2 (μ₁ α))⟩

theorem isUpperConnection_id (h : C₁ → ℝ≥0∞) (lam₁ : C₁ → C₁) :
    IsUpperConnection h h lam₁ lam₁ id := ⟨isUpperMap_id h, fun _ ↦ le_rfl⟩
theorem isUpperConnection_comp {h₁ : C₁ → ℝ≥0∞} {h₂ : C₂ → ℝ≥0∞} {h₃ : C₃ → ℝ≥0∞}
    {lam₁ : C₁ → C₁} {lam₂ : C₂ → C₂} {lam₃ : C₃ → C₃} {μ₁ : C₁ → C₂} {μ₂ : C₂ → C₃}
    (h₂₃ : IsUpperConnection h₂ h₃ lam₂ lam₃ μ₂) (h₁₂ : IsUpperConnection h₁ h₂ lam₁ lam₂ μ₁) :
    IsUpperConnection h₁ h₃ lam₁ lam₃ (μ₂ ∘ μ₁) :=
  ⟨isUpperMap_comp h₂₃.1 h₁₂.1, fun α ↦ (h₂₃.2 (μ₁ α)).trans (h₂₃.1.1 (h₁₂.2 α))⟩

theorem isConnection_id (h : C₁ → ℝ≥0∞) (lam₁ : C₁ → C₁) :
    IsConnection h h lam₁ lam₁ id := ⟨isEntropyHom_id h, fun _ ↦ coverEquiv_rfl⟩
theorem isConnection_comp {h₁ : C₁ → ℝ≥0∞} {h₂ : C₂ → ℝ≥0∞} {h₃ : C₃ → ℝ≥0∞}
    {lam₁ : C₁ → C₁} {lam₂ : C₂ → C₂} {lam₃ : C₃ → C₃} {μ₁ : C₁ → C₂} {μ₂ : C₂ → C₃}
    (h₂₃ : IsConnection h₂ h₃ lam₂ lam₃ μ₂) (h₁₂ : IsConnection h₁ h₂ lam₁ lam₂ μ₁) :
    IsConnection h₁ h₃ lam₁ lam₃ (μ₂ ∘ μ₁) :=
  ⟨isEntropyHom_comp h₂₃.1 h₁₂.1, fun α ↦
    ⟨(h₂₃.1.1 (h₁₂.2 α).1).trans (h₂₃.2 (μ₁ α)).1,
     (h₂₃.2 (μ₁ α)).2.trans (h₂₃.1.1 (h₁₂.2 α).2)⟩⟩

/-- Bi-monotone inversion of connections (`(2)`). -/
theorem isLowerConnection_iff_upperConnection_symm {h₁ : C₁ → ℝ≥0∞} {h₂ : C₂ → ℝ≥0∞}
    {lam₁ : C₁ → C₁} {lam₂ : C₂ → C₂} {e : C₁ ≃ C₂} (he : IsBiMonotone e) :
    IsLowerConnection h₁ h₂ lam₁ lam₂ e ↔ IsUpperConnection h₂ h₁ lam₂ lam₁ e.symm := by
  refine ⟨fun h ↦ ⟨(isLowerMap_iff_upperMap_symm he).mp h.1, fun β ↦ ?_⟩,
    fun h ↦ ⟨(isLowerMap_iff_upperMap_symm he).mpr h.1, fun α ↦ ?_⟩⟩
  · simpa using he.2 (h.2 (e.symm β))
  · simpa using he.1 (h.2 (e α))

theorem isConnection_iff_isConjugation_of_biMonotone {h₁ : C₁ → ℝ≥0∞} {h₂ : C₂ → ℝ≥0∞}
    {lam₁ : C₁ → C₁} {lam₂ : C₂ → C₂} {e : C₁ ≃ C₂} (he : IsBiMonotone e) :
    IsConnection h₁ h₂ lam₁ lam₂ e ↔ IsConjugation h₁ h₂ lam₁ lam₂ e :=
  ⟨fun h ↦ ⟨isEntropyIso_iff_biMonotone_hom.mpr ⟨he, h.1⟩, h.2⟩, fun h ↦ ⟨h.1.1, h.2⟩⟩

theorem IsConjugation.symm {h₁ : C₁ → ℝ≥0∞} {h₂ : C₂ → ℝ≥0∞}
    {lam₁ : C₁ → C₁} {lam₂ : C₂ → C₂} {e : C₁ ≃ C₂} (he : IsConjugation h₁ h₂ lam₁ lam₂ e) :
    IsConjugation h₂ h₁ lam₂ lam₁ e.symm := by
  refine ⟨he.1.symm, fun β ↦ ⟨?_, ?_⟩⟩
  · simpa using he.1.2.1 (he.2 (e.symm β)).2
  · simpa using he.1.2.1 (he.2 (e.symm β)).1

theorem AreConjugate.refl (h : C₁ → ℝ≥0∞) (lam₁ : C₁ → C₁) : AreConjugate h h lam₁ lam₁ :=
  ⟨Equiv.refl C₁, IsEntropyIso.refl h, fun _ ↦ coverEquiv_rfl⟩
theorem AreConjugate.symm {h₁ : C₁ → ℝ≥0∞} {h₂ : C₂ → ℝ≥0∞} {lam₁ : C₁ → C₁} {lam₂ : C₂ → C₂}
    (h : AreConjugate h₁ h₂ lam₁ lam₂) : AreConjugate h₂ h₁ lam₂ lam₁ :=
  let ⟨e, he⟩ := h; ⟨e.symm, he.symm⟩
theorem AreConjugate.trans {h₁ : C₁ → ℝ≥0∞} {h₂ : C₂ → ℝ≥0∞} {h₃ : C₃ → ℝ≥0∞}
    {lam₁ : C₁ → C₁} {lam₂ : C₂ → C₂} {lam₃ : C₃ → C₃}
    (h₁₂ : AreConjugate h₁ h₂ lam₁ lam₂) (h₂₃ : AreConjugate h₂ h₃ lam₂ lam₃) :
    AreConjugate h₁ h₃ lam₁ lam₃ :=
  let ⟨e₁, he₁⟩ := h₁₂; let ⟨e₂, he₂⟩ := h₂₃
  ⟨e₁.trans e₂, he₁.1.trans he₂.1,
    (isConnection_comp ⟨he₂.1.1, he₂.2⟩ ⟨he₁.1.1, he₁.2⟩).2⟩

/-- Iteration compatibility of connections (`(3)`). -/
theorem IsLowerConnection.iterate {h₁ : C₁ → ℝ≥0∞} {h₂ : C₂ → ℝ≥0∞}
    {lam₁ : C₁ → C₁} {lam₂ : C₂ → C₂} {μ : C₁ → C₂}
    (hμ : IsLowerConnection h₁ h₂ lam₁ lam₂ μ) (hlam₂ : Monotone lam₂) :
    ∀ k : ℕ, IsLowerConnection h₁ h₂ (lam₁^[k]) (lam₂^[k]) μ
  | 0 => ⟨hμ.1, fun _ ↦ le_rfl⟩
  | k + 1 => ⟨hμ.1, fun α ↦ by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact (hμ.2 _).trans (hlam₂ ((hμ.iterate hlam₂ k).2 α))⟩

theorem IsUpperConnection.iterate {h₁ : C₁ → ℝ≥0∞} {h₂ : C₂ → ℝ≥0∞}
    {lam₁ : C₁ → C₁} {lam₂ : C₂ → C₂} {μ : C₁ → C₂}
    (hμ : IsUpperConnection h₁ h₂ lam₁ lam₂ μ) (hlam₂ : Monotone lam₂) :
    ∀ k : ℕ, IsUpperConnection h₁ h₂ (lam₁^[k]) (lam₂^[k]) μ
  | 0 => ⟨hμ.1, fun _ ↦ le_rfl⟩
  | k + 1 => ⟨hμ.1, fun α ↦ by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact (hlam₂ ((hμ.iterate hlam₂ k).2 α)).trans (hμ.2 _)⟩

theorem IsConnection.iterate {h₁ : C₁ → ℝ≥0∞} {h₂ : C₂ → ℝ≥0∞}
    {lam₁ : C₁ → C₁} {lam₂ : C₂ → C₂} {μ : C₁ → C₂}
    (hμ : IsConnection h₁ h₂ lam₁ lam₂ μ) (hlam₂ : Monotone lam₂) (k : ℕ) :
    IsConnection h₁ h₂ (lam₁^[k]) (lam₂^[k]) μ :=
  let hi := isConnection_iff_lower_and_upper.mp hμ
  isConnection_iff_lower_and_upper.mpr ⟨hi.1.iterate hlam₂ k, hi.2.iterate hlam₂ k⟩

end CofinalityAndConnections

end MorphismsAndConnections

end Papers.arxiv_2203_10394
