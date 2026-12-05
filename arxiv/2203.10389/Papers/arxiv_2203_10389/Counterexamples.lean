module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Susmita Mallick, "On m-quasi-ideals in
   m-regular ordered semigroups", arXiv:2203.10389v1, https://arxiv.org/abs/2203.10389. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_10389.MRegularIdeals

/-!
# Counterexamples to Erroneous Claims in the Paper

Compiling counterexamples and structural collapse theorems on canonical carriers refuting the
unrepaired forms of the remaining erroneous claims in Susmita Mallick, *"On m-quasi-ideals in
m-regular ordered semigroups"* (`arXiv:2203.10389v1`):
- **`Alt4`** (9-element discrete ordered semigroup of alternating words of length `≤ 4` over
  `{a, b}`): refutes Proposition 3.4 (`Alt4.counterexample_prop_3_4`, for all `2 ≤ m₁, m₂`) and
  Proposition 3.5 (`Alt4.counterexample_prop_3_5`, for all `2 ≤ m`), while
  `prop_3_5_empty_counterexample` refutes Proposition 3.5 at `X = ∅` in any ordered semigroup.
- **`DiscretePNat`** (`(ℕ+, +)` written multiplicatively with the discrete partial order):
  - `DiscretePNat.cor_2_5_counterexample` refutes Corollary 2.5 (`(x)_{m-l} = (x ∪ A^m x]`,
    `(x)_{m-r} = (x ∪ x A^m]`) for all `2 ≤ m`;
  - `DiscretePNat.cor_4_10_counterexample` refutes Corollary 4.10
    (`Q(x) = (x ∪ A^m x] ∩ (x ∪ x A^m]`) for all `2 ≤ m`;
  - `DiscretePNat.infinite_varying_inter_counterexample` refutes the infinite varying-index
    intersection claims of Proposition 2.2(3)–(4), Theorem 3.6, and Theorem 4.5.
- **Standing monoid collapse (`monoid_ideal_collapse`, `monoid_simple_and_regular_collapse`,
  `monoid_isRegularOrderedSemigroup_collapse`)**: refutes the standing assumption `main.tex:62-63`
  ("ordered semigroup `A` with `{1}`") against `main.tex:75-76`, Examples 2.3 and 3.3, and
  line 517.
- **`m`-regularity vs classical regularity (`not_exists_mRegular_not_regular`,
  `not_exists_mRegular_not_regularOrderedSemigroup`)** and `A^2 = A` refutation
  (`regular_not_sq_univ_counterexample`): refutes the remark after Definition 4.13
  (`main.tex:711-712`) and the claim `A^2 = A` in the proof of Theorem 4.15 (`main.tex:856`).

## Source correspondence

- `main.tex` (`arXiv:2203.10389v1`):
  - Standing `{1}` assumption (`main.tex:62-63`) vs `main.tex:75-76`: `monoid_ideal_collapse`,
    `monoid_simple_and_regular_collapse`, `monoid_isRegularOrderedSemigroup_collapse`.
  - Proposition 2.2(3)–(4), Theorem 3.6, Theorem 4.5:
    `DiscretePNat.infinite_varying_inter_counterexample`.
  - Corollary 2.5 (`main.tex:249-253`): `DiscretePNat.cor_2_5_counterexample`.
  - Proposition 3.4 (`main.tex:391-397`): `Alt4.counterexample_prop_3_4`.
  - Proposition 3.5 (`main.tex:419-435`): `Alt4.counterexample_prop_3_5`,
    `prop_3_5_empty_counterexample`.
  - Corollary 4.10 (`main.tex:628-640`): `DiscretePNat.cor_4_10_counterexample`.
  - Remark after Definition 4.13 (`main.tex:711-712`): `not_exists_mRegular_not_regular`,
    `not_exists_mRegular_not_regularOrderedSemigroup`.
  - Proof of Theorem 4.15 `(3) ⇒ (4)` (`main.tex:856`): `regular_not_sq_univ_counterexample`.
-/

public section

namespace Papers.arxiv_2203_10389

open PaperLib.OrderedSemigroup
open scoped Pointwise PaperLib.OrderedSemigroup

/-! ### `Alt4`: Counterexamples to Propositions 3.4 and 3.5 -/

/-- Nine-element discrete ordered semigroup of alternating words of length `≤ 4` over `{a, b}`
(`0: 0`, `1: a`, `2: b`, `3: ab`, `4: ba`, `5: aba`, `6: bab`, `7: abab`, `8: baba`), providing
counterexamples to Propositions 3.4 and 3.5 for arbitrary `m₁, m₂ ≥ 2`. -/
@[ext] structure Alt4 where
  /-- Carrier index in `Fin 9`. -/
  val : Fin 9
  deriving DecidableEq

namespace Alt4

/-- Raw multiplication table of alternating words of length `≤ 4` on `Fin 9`. -/
def mulRaw : Fin 9 → Fin 9 → Fin 9
  | 1, 2 => 3
  | 1, 4 => 5
  | 1, 6 => 7
  | 2, 1 => 4
  | 2, 3 => 6
  | 2, 5 => 8
  | 3, 1 => 5
  | 3, 3 => 7
  | 4, 2 => 6
  | 4, 4 => 8
  | 5, 2 => 7
  | 6, 1 => 8
  | _, _ => 0

private def toOpt : Fin 9 → Option (List Bool)
  | 0 => none
  | 1 => some [false]
  | 2 => some [true]
  | 3 => some [false, true]
  | 4 => some [true, false]
  | 5 => some [false, true, false]
  | 6 => some [true, false, true]
  | 7 => some [false, true, false, true]
  | 8 => some [true, false, true, false]

private def validMul : Option (List Bool) → Option (List Bool) → Option (List Bool)
  | some l₁, some l₂ =>
    if l₁.length + l₂.length ≤ 4 ∧ l₁.getLast? ≠ l₂.head? then some (l₁ ++ l₂) else none
  | _, _ => none

private theorem toOpt_injective : ∀ x y : Fin 9, toOpt x = toOpt y → x = y := by
  decide

private theorem toOpt_ne_nil : ∀ x : Fin 9, ∀ l : List Bool, toOpt x = some l → l ≠ [] := by
  decide

private theorem toOpt_mulRaw :
    ∀ x y : Fin 9, toOpt (mulRaw x y) = validMul (toOpt x) (toOpt y) := by
  decide

private theorem validMul_some_pos {l₁ l₂ : List Bool}
    (hlen : l₁.length + l₂.length ≤ 4) (hneq : l₁.getLast? ≠ l₂.head?) :
    validMul (some l₁) (some l₂) = some (l₁ ++ l₂) := by
  simp [validMul, hlen, hneq]

private theorem validMul_some_neg {l₁ l₂ : List Bool}
    (h : ¬ (l₁.length + l₂.length ≤ 4 ∧ l₁.getLast? ≠ l₂.head?)) :
    validMul (some l₁) (some l₂) = none := by
  simp [validMul, h]

private theorem validMul_assoc {a b c : Option (List Bool)}
    (hb : ∀ l, b = some l → l ≠ []) :
    validMul (validMul a b) c = validMul a (validMul b c) := by
  rcases a with _ | l₁
  · simp [validMul]
  rcases b with _ | l₂
  · simp [validMul]
  rcases c with _ | l₃
  · simp [validMul]
  have hl₂ : l₂ ≠ [] := hb l₂ rfl
  by_cases hL : l₁.length + l₂.length + l₃.length ≤ 4
  · have hL12 : l₁.length + l₂.length ≤ 4 := by omega
    have hL23 : l₂.length + l₃.length ≤ 4 := by omega
    by_cases hA : l₁.getLast? ≠ l₂.head?
    · by_cases hB : l₂.getLast? ≠ l₃.head?
      · rw [validMul_some_pos hL12 hA, validMul_some_pos hL23 hB]
        rw [validMul_some_pos (by simp [List.length_append]; omega)
          (by simpa [List.getLast?_append_of_ne_nil _ hl₂] using hB)]
        rw [validMul_some_pos (by simp [List.length_append]; omega)
          (by simpa [List.head?_append_of_ne_nil _ hl₂] using hA), List.append_assoc]
      · rw [validMul_some_pos hL12 hA, validMul_some_neg (fun h ↦ hB h.2)]
        rw [validMul_some_neg (fun h ↦ hB (by
          simpa [List.getLast?_append_of_ne_nil _ hl₂] using h.2))]
        rfl
    · rw [validMul_some_neg (fun h ↦ hA h.2)]
      by_cases hB : l₂.length + l₃.length ≤ 4 ∧ l₂.getLast? ≠ l₃.head?
      · rw [validMul_some_pos hB.1 hB.2, validMul_some_neg (fun h ↦ hA (by
          simpa [List.head?_append_of_ne_nil _ hl₂] using h.2))]
        rfl
      · rw [validMul_some_neg hB]; rfl
  · have hfailL : validMul (validMul (some l₁) (some l₂)) (some l₃) = none := by
      by_cases h12 : l₁.length + l₂.length ≤ 4 ∧ l₁.getLast? ≠ l₂.head?
      · rw [validMul_some_pos h12.1 h12.2]
        exact validMul_some_neg (fun h ↦ hL (by rw [List.length_append] at h; omega))
      · rw [validMul_some_neg h12]; rfl
    have hfailR : validMul (some l₁) (validMul (some l₂) (some l₃)) = none := by
      by_cases h23 : l₂.length + l₃.length ≤ 4 ∧ l₂.getLast? ≠ l₃.head?
      · rw [validMul_some_pos h23.1 h23.2]
        exact validMul_some_neg (fun h ↦ hL (by rw [List.length_append] at h; omega))
      · rw [validMul_some_neg h23]; rfl
    exact hfailL.trans hfailR.symm

instance : Semigroup Alt4 where
  mul x y := ⟨mulRaw x.val y.val⟩
  mul_assoc x y z := by
    apply Alt4.ext
    apply toOpt_injective
    change toOpt (mulRaw (mulRaw x.val y.val) z.val) = toOpt (mulRaw x.val (mulRaw y.val z.val))
    rw [toOpt_mulRaw, toOpt_mulRaw, toOpt_mulRaw, toOpt_mulRaw]
    exact validMul_assoc (toOpt_ne_nil y.val)

instance : PartialOrder Alt4 where
  le x y := x = y
  le_refl _ := rfl
  le_trans _ _ _ h₁ h₂ := h₁.trans h₂
  le_antisymm _ _ h _ := h

instance : MulLeftMono Alt4 := ⟨fun _ _ _ h ↦ h ▸ le_rfl⟩

instance : MulRightMono Alt4 := ⟨fun _ _ _ h ↦ h ▸ le_rfl⟩

/-- The two-element subset `B₁ = {0, a}` of `Alt4`. -/
def B₁ : Set Alt4 := {x | x.val = 0 ∨ x.val = 1}

/-- The two-element subset `B₂ = {0, b}` of `Alt4`. -/
def B₂ : Set Alt4 := {x | x.val = 0 ∨ x.val = 2}

private theorem mulRaw_zero_left (x : Fin 9) : mulRaw 0 x = 0 := by
  revert x; decide

private theorem mulRaw_zero_right (x : Fin 9) : mulRaw x 0 = 0 := by
  revert x; decide

private def isLenGeTwo (x : Fin 9) : Bool :=
  decide (x = 0 ∨ 3 ≤ x.val)

private theorem isLenGeTwo_mulRaw (x y : Fin 9) : isLenGeTwo (mulRaw x y) = true := by
  revert x y; decide

private theorem mulRaw_one_mid_one (u : Fin 9) (hu : isLenGeTwo u = true) :
    mulRaw (mulRaw 1 u) 1 = 0 := by
  revert u hu; decide

private theorem mulRaw_two_mid_two (u : Fin 9) (hu : isLenGeTwo u = true) :
    mulRaw (mulRaw 2 u) 2 = 0 := by
  revert u hu; decide

private theorem setPow_univ_two_isLenGeTwo {u : Alt4}
    (hu : u ∈ setPow (Set.univ : Set Alt4) 2) : isLenGeTwo u.val = true := by
  obtain ⟨x, -, y, -, rfl⟩ := Set.mem_mul.mp hu
  exact isLenGeTwo_mulRaw x.val y.val

/-- `B₁ = {0, a}` is a `2`-bi-ideal of `Alt4`. -/
theorem B₁_isMBiIdeal_two : IsMBiIdeal 2 B₁ := by
  refine ⟨⟨⟨⟨0⟩, Or.inl rfl⟩, ?_⟩, fun _ _ h h' ↦ h ▸ h', ?_⟩
  · rintro _ ⟨⟨x⟩, hx, ⟨y⟩, hy, rfl⟩
    change mulRaw x y = 0 ∨ mulRaw x y = 1
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> left <;> rfl
  · rintro _ ⟨_, ⟨⟨x⟩, hx, u, hu, rfl⟩, ⟨y⟩, hy, rfl⟩
    have hu' := setPow_univ_two_isLenGeTwo hu
    change mulRaw (mulRaw x u.val) y = 0 ∨ mulRaw (mulRaw x u.val) y = 1
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · left; rw [mulRaw_zero_left]; rfl
    · left; rw [mulRaw_zero_left, mulRaw_zero_left]
    · left; exact mulRaw_zero_right _
    · left; exact mulRaw_one_mid_one u.val hu'

/-- `B₁ = {0, a}` is an `m`-bi-ideal of `Alt4` for every `m ≥ 2`. -/
theorem B₁_isMBiIdeal_of_two_le {m : ℕ} (hm : 2 ≤ m) : IsMBiIdeal m B₁ :=
  B₁_isMBiIdeal_two.of_le (by decide) hm

/-- `B₂ = {0, b}` is a `2`-bi-ideal of `Alt4`. -/
theorem B₂_isMBiIdeal_two : IsMBiIdeal 2 B₂ := by
  refine ⟨⟨⟨⟨0⟩, Or.inl rfl⟩, ?_⟩, fun _ _ h h' ↦ h ▸ h', ?_⟩
  · rintro _ ⟨⟨x⟩, hx, ⟨y⟩, hy, rfl⟩
    change mulRaw x y = 0 ∨ mulRaw x y = 2
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> left <;> rfl
  · rintro _ ⟨_, ⟨⟨x⟩, hx, u, hu, rfl⟩, ⟨y⟩, hy, rfl⟩
    have hu' := setPow_univ_two_isLenGeTwo hu
    change mulRaw (mulRaw x u.val) y = 0 ∨ mulRaw (mulRaw x u.val) y = 2
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · left; rw [mulRaw_zero_left]; rfl
    · left; rw [mulRaw_zero_left, mulRaw_zero_left]
    · left; exact mulRaw_zero_right _
    · left; exact mulRaw_two_mid_two u.val hu'

/-- `B₂ = {0, b}` is an `m`-bi-ideal of `Alt4` for every `m ≥ 2`. -/
theorem B₂_isMBiIdeal_of_two_le {m : ℕ} (hm : 2 ≤ m) : IsMBiIdeal m B₂ :=
  B₂_isMBiIdeal_two.of_le (by decide) hm

/-- Counterexample to Proposition 3.4 for arbitrary `m₁, m₂ ≥ 2`: `B₁` is an `m₁`-bi-ideal and
`B₂` is an `m₂`-bi-ideal of `Alt4`, yet `lowerMul B₁ B₂ = downClosure (B₁ * B₂)` is not closed
under multiplication (`abab = (ab)(ab)` lies in `lowerMul B₁ B₂ * lowerMul B₁ B₂` but not in
`lowerMul B₁ B₂`), hence not a `max m₁ m₂`-bi-ideal. -/
theorem counterexample_prop_3_4 {m₁ m₂ : ℕ} (hm₁ : 2 ≤ m₁) (hm₂ : 2 ≤ m₂) :
    IsMBiIdeal m₁ B₁ ∧ IsMBiIdeal m₂ B₂ ∧ ¬ IsMBiIdeal (max m₁ m₂) (lowerMul B₁ B₂) := by
  refine ⟨B₁_isMBiIdeal_of_two_le hm₁, B₂_isMBiIdeal_of_two_le hm₂, fun h ↦ ?_⟩
  have h12 : (⟨1⟩ : Alt4) * ⟨2⟩ = ⟨3⟩ := rfl
  have h3mem : (⟨3⟩ : Alt4) ∈ lowerMul B₁ B₂ :=
    subset_downClosure _ (h12 ▸ Set.mul_mem_mul (Or.inr rfl) (Or.inr rfl))
  have h33 : (⟨3⟩ : Alt4) * ⟨3⟩ = ⟨7⟩ := rfl
  have h7mem : (⟨7⟩ : Alt4) ∈ lowerMul B₁ B₂ :=
    h33 ▸ h.isSubsemigroupSet.mul_mem h3mem h3mem
  obtain ⟨w, hw, h7w⟩ := h7mem
  obtain ⟨⟨x⟩, hx, ⟨y⟩, hy, rfl⟩ := Set.mem_mul.mp hw
  have h7eq : (⟨7⟩ : Alt4) = ⟨mulRaw x y⟩ := h7w
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> cases h7eq

/-- Counterexample to Proposition 3.5 for arbitrary `m ≥ 2` and nonempty `X = {b}`: `B₁` is an
`m`-bi-ideal of `Alt4`, yet neither `downClosure (B₁ * {b})` nor `downClosure ({b} * B₁)` is a
subsemigroup (`abab = (ab)(ab) ∉ (B₁ * {b}]` and `baba = (ba)(ba) ∉ ({b} * B₁]`), hence neither
is an `m`-bi-ideal. -/
theorem counterexample_prop_3_5 {m : ℕ} (hm : 2 ≤ m) :
    IsMBiIdeal m B₁ ∧
      ¬ IsMBiIdeal m (downClosure (B₁ * ({⟨2⟩} : Set Alt4))) ∧
      ¬ IsMBiIdeal m (downClosure (({⟨2⟩} : Set Alt4) * B₁)) := by
  refine ⟨B₁_isMBiIdeal_of_two_le hm, fun h ↦ ?_, fun h ↦ ?_⟩
  · have h12 : (⟨1⟩ : Alt4) * ⟨2⟩ = ⟨3⟩ := rfl
    have h3mem : (⟨3⟩ : Alt4) ∈ downClosure (B₁ * ({⟨2⟩} : Set Alt4)) :=
      subset_downClosure _ (h12 ▸ Set.mul_mem_mul (Or.inr rfl) (Set.mem_singleton (⟨2⟩ : Alt4)))
    have h33 : (⟨3⟩ : Alt4) * ⟨3⟩ = ⟨7⟩ := rfl
    have h7mem : (⟨7⟩ : Alt4) ∈ downClosure (B₁ * ({⟨2⟩} : Set Alt4)) :=
      h33 ▸ h.isSubsemigroupSet.mul_mem h3mem h3mem
    obtain ⟨w, hw, h7w⟩ := h7mem
    obtain ⟨⟨x⟩, hx, y, hy, rfl⟩ := Set.mem_mul.mp hw
    rw [Set.mem_singleton_iff.mp hy] at h7w
    have h7eq : (⟨7⟩ : Alt4) = ⟨mulRaw x 2⟩ := h7w
    rcases hx with rfl | rfl <;> cases h7eq
  · have h21 : (⟨2⟩ : Alt4) * ⟨1⟩ = ⟨4⟩ := rfl
    have h4mem : (⟨4⟩ : Alt4) ∈ downClosure (({⟨2⟩} : Set Alt4) * B₁) :=
      subset_downClosure _ (h21 ▸ Set.mul_mem_mul (Set.mem_singleton (⟨2⟩ : Alt4)) (Or.inr rfl))
    have h44 : (⟨4⟩ : Alt4) * ⟨4⟩ = ⟨8⟩ := rfl
    have h8mem : (⟨8⟩ : Alt4) ∈ downClosure (({⟨2⟩} : Set Alt4) * B₁) :=
      h44 ▸ h.isSubsemigroupSet.mul_mem h4mem h4mem
    obtain ⟨w, hw, h8w⟩ := h8mem
    obtain ⟨x, hx, ⟨y⟩, hy, rfl⟩ := Set.mem_mul.mp hw
    rw [Set.mem_singleton_iff.mp hx] at h8w
    have h8eq : (⟨8⟩ : Alt4) = ⟨mulRaw 2 y⟩ := h8w
    rcases hy with rfl | rfl <;> cases h8eq

end Alt4

/-- Counterexample to Proposition 3.5 at `X = ∅` (even in an ordered monoid): `(B * ∅] = ∅` and
`(∅ * B] = ∅` are empty, hence never `m`-bi-ideals. -/
theorem prop_3_5_empty_counterexample {A : Type*} [Semigroup A] [Preorder A] (m : ℕ)
    (B : Set A) :
    ¬ IsMBiIdeal m (downClosure (B * (∅ : Set A))) ∧
      ¬ IsMBiIdeal m (downClosure ((∅ : Set A) * B)) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨x, w, hw, -⟩ := h.nonempty
    rw [Set.mul_empty] at hw
    exact hw
  · obtain ⟨x, w, hw, -⟩ := h.nonempty
    rw [Set.empty_mul] at hw
    exact hw

/-! ### `DiscretePNat`: Counterexamples to Corollaries 2.5 & 4.10 and Infinite Intersections -/

/-- Additive positive integers `(ℕ+, +)` written multiplicatively with the discrete partial order
(`x ≤ y ↔ x = y`), forming a commutative non-monoid ordered semigroup in which every subset is
downward-closed. -/
@[ext] structure DiscretePNat where
  /-- Underlying additive positive integer in `ℕ+`. -/
  toAdd : ℕ+
  deriving DecidableEq

namespace DiscretePNat

instance : CommSemigroup DiscretePNat where
  mul x y := ⟨x.toAdd + y.toAdd⟩
  mul_assoc x y z := DiscretePNat.ext (add_assoc x.toAdd y.toAdd z.toAdd)
  mul_comm x y := DiscretePNat.ext (add_comm x.toAdd y.toAdd)

instance : PartialOrder DiscretePNat where
  le x y := x = y
  le_refl _ := rfl
  le_trans _ _ _ h₁ h₂ := h₁.trans h₂
  le_antisymm _ _ h _ := h

instance : MulLeftMono DiscretePNat := ⟨fun _ _ _ h ↦ h ▸ le_rfl⟩

instance : MulRightMono DiscretePNat := ⟨fun _ _ _ h ↦ h ▸ le_rfl⟩

private theorem toAdd_mul (x y : DiscretePNat) :
    ((x * y).toAdd : ℕ) = (x.toAdd : ℕ) + (y.toAdd : ℕ) :=
  rfl

/-- Characterization of global powers `DiscretePNat^m` (`1 ≤ m`): `x ∈ A^m ↔ m ≤ x.toAdd`. -/
theorem mem_setPow_univ_iff {m : ℕ} (hm : 1 ≤ m) {x : DiscretePNat} :
    x ∈ setPow (Set.univ : Set DiscretePNat) m ↔ m ≤ (x.toAdd : ℕ) := by
  constructor
  · intro hx
    induction m, hm using Nat.le_induction generalizing x with
    | base => exact x.toAdd.2
    | succ r hr ih =>
      rw [setPow_succ Set.univ hr] at hx
      obtain ⟨u, hu, v, -, rfl⟩ := Set.mem_mul.mp hx
      have hu' : r ≤ (u.toAdd : ℕ) := ih hu
      have hv' : 1 ≤ (v.toAdd : ℕ) := v.toAdd.2
      rw [toAdd_mul]
      omega
  · intro hx
    induction m, hm using Nat.le_induction generalizing x with
    | base => exact Set.mem_univ x
    | succ r hr ih =>
      have hx' : 2 ≤ (x.toAdd : ℕ) := by omega
      let u : DiscretePNat := ⟨⟨(x.toAdd : ℕ) - 1, by omega⟩⟩
      let v : DiscretePNat := ⟨(1 : ℕ+)⟩
      have hu : u ∈ setPow (Set.univ : Set DiscretePNat) r :=
        ih (by change r ≤ (x.toAdd : ℕ) - 1; omega)
      have huv : u * v = x := by
        apply DiscretePNat.ext
        apply PNat.coe_inj.mp
        rw [toAdd_mul]
        change ((x.toAdd : ℕ) - 1) + 1 = (x.toAdd : ℕ)
        omega
      rw [setPow_succ Set.univ hr, ← huv]
      exact Set.mul_mem_mul hu (Set.mem_univ v)

/-- Counterexample to Corollary 2.5 for every `m ≥ 2`: in `DiscretePNat`, `2 = 1 * 1` lies in
`mLeftIdealGen m {1}` and `mRightIdealGen m {1}`, yet not in
`downClosure ({1} ∪ A^m * {1})` or `downClosure ({1} ∪ {1} * A^m)`. -/
theorem cor_2_5_counterexample {m : ℕ} (hm : 2 ≤ m) :
    let x₁ : DiscretePNat := ⟨(1 : ℕ+)⟩
    mLeftIdealGen m ({x₁} : Set DiscretePNat) ≠
        downClosure ({x₁} ∪ setPow (Set.univ : Set DiscretePNat) m * {x₁}) ∧
      mRightIdealGen m ({x₁} : Set DiscretePNat) ≠
        downClosure ({x₁} ∪ {x₁} * setPow (Set.univ : Set DiscretePNat) m) := by
  intro x₁
  let x₂ : DiscretePNat := ⟨(2 : ℕ+)⟩
  have hx₂_eq : x₁ * x₁ = x₂ := rfl
  have hm1 : 1 ≤ m := by omega
  constructor
  · intro heq
    have hx₂_mem : x₂ ∈ mLeftIdealGen m ({x₁} : Set DiscretePNat) := by
      have hL := isMLeftIdeal_mLeftIdealGen (Set.singleton_nonempty x₁) (m := m)
      have h1 : x₁ ∈ mLeftIdealGen m ({x₁} : Set DiscretePNat) :=
        subset_mLeftIdealGen m {x₁} (Set.mem_singleton x₁)
      exact hx₂_eq ▸ hL.isSubsemigroupSet.mul_mem h1 h1
    rw [heq] at hx₂_mem
    obtain ⟨w, hw, h2w⟩ := hx₂_mem
    have h2eq : x₂ = w := h2w
    subst h2eq
    rcases hw with h1 | ⟨u, hu, y, hy, hyu⟩
    · have h12 := congrArg (fun z : DiscretePNat ↦ (z.toAdd : ℕ)) (Set.mem_singleton_iff.mp h1)
      simp [x₁, x₂] at h12
    · rw [Set.mem_singleton_iff.mp hy] at hyu
      have hum : m ≤ (u.toAdd : ℕ) := (mem_setPow_univ_iff hm1).mp hu
      have hval := congrArg (fun z : DiscretePNat ↦ (z.toAdd : ℕ)) hyu
      rw [toAdd_mul] at hval
      have h1val : (x₁.toAdd : ℕ) = 1 := rfl
      have h2val : (x₂.toAdd : ℕ) = 2 := rfl
      omega
  · intro heq
    have hx₂_mem : x₂ ∈ mRightIdealGen m ({x₁} : Set DiscretePNat) := by
      have hR := isMRightIdeal_mRightIdealGen (Set.singleton_nonempty x₁) (m := m)
      have h1 : x₁ ∈ mRightIdealGen m ({x₁} : Set DiscretePNat) :=
        subset_mRightIdealGen m {x₁} (Set.mem_singleton x₁)
      exact hx₂_eq ▸ hR.isSubsemigroupSet.mul_mem h1 h1
    rw [heq] at hx₂_mem
    obtain ⟨w, hw, h2w⟩ := hx₂_mem
    have h2eq : x₂ = w := h2w
    subst h2eq
    rcases hw with h1 | ⟨y, hy, u, hu, hyu⟩
    · have h12 := congrArg (fun z : DiscretePNat ↦ (z.toAdd : ℕ)) (Set.mem_singleton_iff.mp h1)
      simp [x₁, x₂] at h12
    · rw [Set.mem_singleton_iff.mp hy] at hyu
      have hum : m ≤ (u.toAdd : ℕ) := (mem_setPow_univ_iff hm1).mp hu
      have hval := congrArg (fun z : DiscretePNat ↦ (z.toAdd : ℕ)) hyu
      rw [toAdd_mul] at hval
      have h1val : (x₁.toAdd : ℕ) = 1 := rfl
      have h2val : (x₂.toAdd : ℕ) = 2 := rfl
      omega

/-- Counterexample to Corollary 4.10(1) and (2) for every `m ≥ 2`: in `DiscretePNat`, `2 = 1 * 1`
lies in `mQuasiIdealGen m {1}`, yet not in
`downClosure ({1} ∪ A^m * {1}) ∩ downClosure ({1} ∪ {1} * A^m)`. -/
theorem cor_4_10_counterexample {m : ℕ} (hm : 2 ≤ m) :
    let x₁ : DiscretePNat := ⟨(1 : ℕ+)⟩
    mQuasiIdealGen m ({x₁} : Set DiscretePNat) ≠
      downClosure ({x₁} ∪ setPow (Set.univ : Set DiscretePNat) m * {x₁}) ∩
      downClosure ({x₁} ∪ {x₁} * setPow (Set.univ : Set DiscretePNat) m) := by
  intro x₁ heq
  let x₂ : DiscretePNat := ⟨(2 : ℕ+)⟩
  have hx₂_eq : x₁ * x₁ = x₂ := rfl
  have hm1 : 1 ≤ m := by omega
  have hx₂_mem : x₂ ∈ mQuasiIdealGen m ({x₁} : Set DiscretePNat) := by
    have hQ := isMQuasiIdeal_mQuasiIdealGen (Set.singleton_nonempty x₁) (m := m)
    have h1 : x₁ ∈ mQuasiIdealGen m ({x₁} : Set DiscretePNat) :=
      subset_mQuasiIdealGen m {x₁} (Set.mem_singleton x₁)
    exact hx₂_eq ▸ hQ.isSubsemigroupSet.mul_mem h1 h1
  rw [heq] at hx₂_mem
  obtain ⟨w, hw, h2w⟩ := hx₂_mem.1
  have h2eq : x₂ = w := h2w
  subst h2eq
  rcases hw with h1 | ⟨u, hu, y, hy, hyu⟩
  · have h12 := congrArg (fun z : DiscretePNat ↦ (z.toAdd : ℕ)) (Set.mem_singleton_iff.mp h1)
    simp [x₁, x₂] at h12
  · rw [Set.mem_singleton_iff.mp hy] at hyu
    have hum : m ≤ (u.toAdd : ℕ) := (mem_setPow_univ_iff hm1).mp hu
    have hval := congrArg (fun z : DiscretePNat ↦ (z.toAdd : ℕ)) hyu
    rw [toAdd_mul] at hval
    have h1val : (x₁.toAdd : ℕ) = 1 := rfl
    have h2val : (x₂.toAdd : ℕ) = 2 := rfl
    omega

/-- The family `B k = {n : ℕ+ | Even n ∨ k + 2 ≤ n}` of `(k + 1)`-two-sided ideals in
`DiscretePNat`. -/
def evenOrTail (k : ℕ) : Set DiscretePNat :=
  {n | Even (n.toAdd : ℕ) ∨ k + 2 ≤ (n.toAdd : ℕ)}

/-- Counterexample to the missing-finiteness varying-index intersection claims of Proposition
2.2(3)–(4), Theorem 3.6, and Theorem 4.5: each `evenOrTail k` is a `(k + 1)`-two-sided ideal
(hence `(k + 1)`-left/right/quasi/bi-ideal), their intersection `⋂ k, evenOrTail k = {n | Even n}`
is nonempty, yet for every `1 ≤ m`, `⋂ k, evenOrTail k` fails to be an `m`-bi-ideal,
`m`-quasi-ideal, `m`-left ideal, `m`-right ideal, or `m`-two-sided ideal. -/
theorem infinite_varying_inter_counterexample :
    (∀ k : ℕ, IsMTwoSidedIdeal (k + 1) (evenOrTail k)) ∧
    (⋂ k : ℕ, evenOrTail k).Nonempty ∧
    ∀ m : ℕ, 1 ≤ m →
      ¬ IsMBiIdeal m (⋂ k : ℕ, evenOrTail k) ∧
      ¬ IsMQuasiIdeal m (⋂ k : ℕ, evenOrTail k) ∧
      ¬ IsMLeftIdeal m (⋂ k : ℕ, evenOrTail k) ∧
      ¬ IsMRightIdeal m (⋂ k : ℕ, evenOrTail k) ∧
      ¬ IsMTwoSidedIdeal m (⋂ k : ℕ, evenOrTail k) := by
  have htwo : ∀ k : ℕ, IsMTwoSidedIdeal (k + 1) (evenOrTail k) := by
    intro k
    have hsub : IsSubsemigroupSet (evenOrTail k) := by
      refine ⟨⟨⟨(2 : ℕ+)⟩, Or.inl (by decide)⟩, ?_⟩
      rintro _ ⟨x, hx, y, hy, rfl⟩
      change Even (((x * y).toAdd : ℕ)) ∨ k + 2 ≤ ((x * y).toAdd : ℕ)
      rw [toAdd_mul]
      have hx1 : 1 ≤ (x.toAdd : ℕ) := x.toAdd.2
      have hy1 : 1 ≤ (y.toAdd : ℕ) := y.toAdd.2
      rcases hx with hxe | hxk <;> rcases hy with hye | hyk
      · exact Or.inl (Even.add hxe hye)
      · exact Or.inr (by omega)
      · exact Or.inr (by omega)
      · exact Or.inr (by omega)
    have hlow : IsLowerSet (evenOrTail k) := fun _ _ h h' ↦ h ▸ h'
    have hL : setPow (Set.univ : Set DiscretePNat) (k + 1) * evenOrTail k ⊆ evenOrTail k := by
      rintro _ ⟨u, hu, b, _, rfl⟩
      have huk : k + 1 ≤ (u.toAdd : ℕ) := (mem_setPow_univ_iff (Nat.succ_pos k)).mp hu
      have hb1 : 1 ≤ (b.toAdd : ℕ) := b.toAdd.2
      refine Or.inr ?_
      rw [toAdd_mul]
      omega
    have hR : evenOrTail k * setPow (Set.univ : Set DiscretePNat) (k + 1) ⊆ evenOrTail k := by
      rintro _ ⟨b, _, u, hu, rfl⟩
      have huk : k + 1 ≤ (u.toAdd : ℕ) := (mem_setPow_univ_iff (Nat.succ_pos k)).mp hu
      have hb1 : 1 ≤ (b.toAdd : ℕ) := b.toAdd.2
      refine Or.inr ?_
      rw [toAdd_mul]
      omega
    exact ⟨⟨hsub, hlow, hL⟩, ⟨hsub, hlow, hR⟩⟩
  have hne : (⋂ k : ℕ, evenOrTail k).Nonempty :=
    ⟨⟨(2 : ℕ+)⟩, Set.mem_iInter.mpr fun _ ↦ Or.inl (by decide)⟩
  refine ⟨htwo, hne, fun m hm ↦ ?_⟩
  have hnotB : ¬ IsMBiIdeal m (⋂ k : ℕ, evenOrTail k) := by
    intro hB
    let b₂ : DiscretePNat := ⟨(2 : ℕ+)⟩
    let u : DiscretePNat := ⟨⟨2 * m + 1, by omega⟩⟩
    have hb₂ : b₂ ∈ ⋂ k : ℕ, evenOrTail k := Set.mem_iInter.mpr fun _ ↦ Or.inl (by decide)
    have hu : u ∈ setPow (Set.univ : Set DiscretePNat) m :=
      (mem_setPow_univ_iff hm).mpr (by change m ≤ 2 * m + 1; omega)
    have hmem : b₂ * u * b₂ ∈ ⋂ k : ℕ, evenOrTail k :=
      hB.mul_subset (Set.mul_mem_mul (Set.mul_mem_mul hb₂ hu) hb₂)
    have htail := Set.mem_iInter.mp hmem (2 * m + 5)
    have hval : ((b₂ * u * b₂).toAdd : ℕ) = 2 * m + 5 := by
      rw [toAdd_mul, toAdd_mul]
      change 2 + (2 * m + 1) + 2 = 2 * m + 5
      omega
    change Even ((b₂ * u * b₂).toAdd : ℕ) ∨ 2 * m + 5 + 2 ≤ ((b₂ * u * b₂).toAdd : ℕ) at htail
    rw [hval] at htail
    rcases htail with hev | hle
    · obtain ⟨t, ht⟩ := hev
      omega
    · omega
  refine ⟨hnotB, fun hQ ↦ hnotB (hQ.isMBiIdeal hm),
    fun hL ↦ hnotB (hL.isMQuasiIdeal.isMBiIdeal hm),
    fun hR ↦ hnotB (hR.isMQuasiIdeal.isMBiIdeal hm),
    fun hI ↦ hnotB (hI.isMQuasiIdeal.isMBiIdeal hm)⟩

end DiscretePNat

/-! ### Standing Monoid Collapse, Regularity Collapse, and `A^2 = A` -/

/-- Under the standing assumption `"ordered semigroup A with {1}"` (`Monoid A`, `main.tex:62-63`),
all five `m`-ideal notions (`1 ≤ m`) collapse identically to classical `1`-ideals, contradicting
`main.tex:75-76`, Examples 2.3 and 3.3, and line 517. -/
theorem monoid_ideal_collapse {A : Type*} [Monoid A] [Preorder A] {m : ℕ} (hm : 1 ≤ m)
    (S : Set A) :
    (IsMLeftIdeal m S ↔ IsLeftSemigroupIdeal S) ∧
    (IsMRightIdeal m S ↔ IsRightSemigroupIdeal S) ∧
    (IsMTwoSidedIdeal m S ↔ IsSemigroupIdeal S) ∧
    (IsMBiIdeal m S ↔ IsBiIdeal S) ∧
    (IsMQuasiIdeal m S ↔ IsQuasiIdeal S) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨fun h ↦ isLeftSemigroupIdeal_iff_mul_subset.mpr
        ⟨h.nonempty, h.isLowerSet, by simpa [setPow_univ_eq_univ hm] using h.mul_subset⟩,
      fun h ↦ isLeftSemigroupIdeal_isMLeftIdeal h hm⟩
  · exact ⟨fun h ↦ isRightSemigroupIdeal_iff_mul_subset.mpr
        ⟨h.nonempty, h.isLowerSet, by simpa [setPow_univ_eq_univ hm] using h.mul_subset⟩,
      fun h ↦ isRightSemigroupIdeal_isMRightIdeal h hm⟩
  · exact ⟨fun h ↦ isSemigroupIdeal_iff_mul_subset.mpr
        ⟨h.nonempty, h.isLowerSet,
          by simpa [setPow_univ_eq_univ hm] using h.1.mul_subset,
          by simpa [setPow_univ_eq_univ hm] using h.2.mul_subset⟩,
      fun h ↦ isSemigroupIdeal_isMTwoSidedIdeal h hm⟩
  · exact ⟨fun h ↦ ⟨h.nonempty, h.isLowerSet, h.isSubsemigroupSet.mul_subset,
        by simpa [setPow_univ_eq_univ hm] using h.mul_subset⟩,
      fun h ↦ IsBiIdeal.isMBiIdeal h hm⟩
  · exact ⟨fun h ↦ ⟨h.nonempty, h.isLowerSet,
        by simpa [setPow_univ_eq_univ hm, Set.inter_comm] using h.inter_subset⟩,
      fun h ↦ IsQuasiIdeal.isMQuasiIdeal h hm⟩

/-- Under `[Monoid A]`, `m`-left simplicity, `m`-right simplicity, and `m`-regularity (`1 ≤ m`)
likewise collapse to classical `1`-simplicity and elementwise ordered regularity. -/
theorem monoid_simple_and_regular_collapse (A : Type*) [Monoid A] [Preorder A] {m : ℕ}
    (hm : 1 ≤ m) :
    (IsMLeftSimple m A ↔ IsLeftSimple A) ∧
    (IsMRightSimple m A ↔ IsRightSimple A) ∧
    (IsMRegularOrderedSemigroup m A ↔ ∀ a : A, IsOrderedRegular a) := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨fun h L hL ↦ h L (isLeftSemigroupIdeal_isMLeftIdeal hL hm),
      fun h L hL ↦ h L ((monoid_ideal_collapse hm L).1.mp hL)⟩
  · exact ⟨fun h R hR ↦ h R (isRightSemigroupIdeal_isMRightIdeal hR hm),
      fun h R hR ↦ h R ((monoid_ideal_collapse hm R).2.1.mp hR)⟩
  · exact ⟨fun h ↦ h.forall_isOrderedRegular,
      fun h a ↦ let ⟨x, hax⟩ := h a
        ⟨x, (setPow_univ_eq_univ (A := A) hm).symm ▸ Set.mem_univ x, hax⟩⟩

/-- Bundled regular ordered semigroup collapse under `[Monoid A]`. -/
theorem monoid_isRegularOrderedSemigroup_collapse (A : Type*) [Monoid A] [PartialOrder A]
    [MulLeftMono A] [MulRightMono A] {m : ℕ} (hm : 1 ≤ m) :
    IsMRegularOrderedSemigroup m A ↔ IsRegularOrderedSemigroup A :=
  ((monoid_simple_and_regular_collapse A hm).2.2).trans
    isRegularOrderedSemigroup_iff_forall_isOrderedRegular.symm

/-- Refutation of the remark after Definition 4.13 (`main.tex:711-712`): no ordered semigroup `A`
can be `m`-regular without every element already being classically ordered regular. -/
theorem not_exists_mRegular_not_regular.{u} :
    ¬ ∃ (m : ℕ) (A : Type u) (_ : Semigroup A) (_ : Preorder A),
      1 ≤ m ∧ IsMRegularOrderedSemigroup m A ∧ ¬ ∀ a : A, IsOrderedRegular a := by
  rintro ⟨_, _, _, _, _, hreg, hnot⟩
  exact hnot hreg.forall_isOrderedRegular

/-- Bundled-class form of `not_exists_mRegular_not_regular` against
`_root_.IsRegularOrderedSemigroup`. -/
theorem not_exists_mRegular_not_regularOrderedSemigroup.{u} :
    ¬ ∃ (m : ℕ) (A : Type u) (_ : Semigroup A) (_ : PartialOrder A)
      (_ : MulLeftMono A) (_ : MulRightMono A),
      1 ≤ m ∧ IsMRegularOrderedSemigroup m A ∧ ¬ IsRegularOrderedSemigroup A := by
  rintro ⟨_, _, _, _, _, _, hm, hreg, hnot⟩
  exact hnot ((isMRegularOrderedSemigroup_iff_isRegularOrderedSemigroup hm).mp hreg)

/-- Refutation of the claim `A^2 = A` inside the proof of Theorem 4.15 `(3) ⇒ (4)`
(`main.tex:856`): `Multiplicative ℕ+` is `m`-regular for every `1 ≤ m`, yet `A^2 ≠ A`. -/
theorem regular_not_sq_univ_counterexample {m : ℕ} (hm : 1 ≤ m) :
    IsMRegularOrderedSemigroup m (Multiplicative ℕ+) ∧
      setPow (Set.univ : Set (Multiplicative ℕ+)) 2 ≠ Set.univ :=
  ⟨(isMRegularOrderedSemigroup_iff_isRegularOrderedSemigroup hm).mpr
    isRegularOrderedSemigroup_multiplicative_pnat,
   setPow_univ_two_strictSubset_one_multiplicative_pnat.ne⟩

end Papers.arxiv_2203_10389
