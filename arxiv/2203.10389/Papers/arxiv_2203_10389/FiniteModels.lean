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

public import Papers.arxiv_2203_10389.MBiAndMQuasiIdeals

/-!
# Finite Separating Models and Disproofs of Examples 2.3 and 3.3

Formalization of finite separating ordered semigroups and compiling disproofs for the literal
finite examples in Susmita Mallick, *"On m-quasi-ideals in m-regular ordered semigroups"*
(`arXiv:2203.10389v1`):
- **Disproof of literal Example 2.3 (, `main.tex:164-193`)**:
  `ex23Rel_not_transitive` shows the stated relation on `{x, y, z, w}` fails transitivity
  (`w ≤ x ≤ y` without `w ≤ y`), and `ex23_no_mulLeftMono_preorder_with_lowerSet_xw` proves that
  no `MulLeftMono` preorder extending `{w ≤ x, x ≤ y}` can keep `{x, w}` downward closed.
- **Valid `Nil4` witness (`Nil4`)**: 4-element commutative ordered semigroup `{0, a, c, b}` with
  flat partial order `u ≤ v ↔ u = 0 ∨ u = v` and `a * b = b * a = c`, where `{0, a}` is an
  `m`-two-sided ideal, `m`-quasi-ideal, and `m`-bi-ideal for every `m ≥ 2`
  (`Nil4.sub01_isMTwoSidedIdeal_of_two_le`), yet not a `1`-left, `1`-right, or `1`-quasi-ideal
  (`Nil4.sub01_not_isQuasiIdeal_one`).
- **Disproof of literal Example 3.3 (`main.tex:359-388`)**:
  `ex33_not_assoc` (`(y * w) * w = y ≠ x = y * (w * w)`), `ex33_not_mulLeftMono`,
  `ex33_not_mulRightMono`, and `ex33_sub_xw_not_bi_ideal_2` (`w * (w * z) * w = y ∉ {x, w}`).
- **Valid `Nil6` witness (`Nil6`)**: 6-element ordered semigroup with flat partial order
  `u ≤ v ↔ u = 0 ∨ u = v`, where `{0, a}` is an `m`-bi-ideal for every `m ≥ 2`
  (`Nil6.sub01_isMBiIdeal_of_two_le`), yet neither a classical `1`-bi-ideal
  (`Nil6.sub01_not_isBiIdeal_one`) nor a `2`-quasi-ideal (`Nil6.sub01_not_isMQuasiIdeal_two`).

## Source correspondence

- `main.tex` (`arXiv:2203.10389v1`):
  - Example 2.3 (, `main.tex:164-193`) and line 517: `ex23Rel_not_transitive`,
    `ex23_no_mulLeftMono_preorder_with_lowerSet_xw`, `Nil4.sub01_isMTwoSidedIdeal_of_two_le`,
    `Nil4.sub01_not_isQuasiIdeal_one`.
  - Example 3.3 (`main.tex:359-388`): `ex33_not_assoc`, `ex33_not_mulLeftMono`,
    `ex33_not_mulRightMono`, `ex33_sub_xw_not_bi_ideal_2`, `Nil6.sub01_isMBiIdeal_of_two_le`,
    `Nil6.sub01_not_isBiIdeal_one`, `Nil6.sub01_not_isMQuasiIdeal_two`.
-/

public section

namespace Papers.arxiv_2203_10389

open PaperLib.OrderedSemigroup
open scoped Pointwise PaperLib.OrderedSemigroup

/-! ### Disproof of Literal Example 2.3 (, `main.tex:164-193`) -/

section LiteralExample23

/-- Literal multiplication table of Example 2.3 on `Fin 4` (`0 ↦ x`, `1 ↦ y`, `2 ↦ z`, `3 ↦ w`):
`x * y = y * x = z`, all other products equal `w`. -/
def ex23MulRaw : Fin 4 → Fin 4 → Fin 4
  | 0, 1 => 2
  | 1, 0 => 2
  | _, _ => 3

/-- Carrier for literal Example 2.3 with the paper's multiplication table (`ex23MulRaw`). -/
@[ext] structure Ex23Elem where
  /-- Carrier index in `Fin 4` (`0 ↦ x`, `1 ↦ y`, `2 ↦ z`, `3 ↦ w`). -/
  val : Fin 4
  deriving DecidableEq

instance : Mul Ex23Elem := ⟨fun x y ↦ ⟨ex23MulRaw x.val y.val⟩⟩

/-- Literal relation `≤` of Example 2.3 (`(x,x),(y,y),(z,z),(w,x),(x,y),(x,z),(w,w)`). -/
def ex23Rel (a b : Fin 4) : Prop :=
  a = b ∨ (a = 3 ∧ b = 0) ∨ (a = 0 ∧ b = 1) ∨ (a = 0 ∧ b = 2)

instance : DecidableRel ex23Rel := fun a b ↦
  inferInstanceAs (Decidable (a = b ∨ (a = 3 ∧ b = 0) ∨ (a = 0 ∧ b = 1) ∨ (a = 0 ∧ b = 2)))

/-- Literal Example 2.3's relation `≤` fails transitivity: `w ≤ x` and `x ≤ y`, yet `w ≰ y`. -/
theorem ex23Rel_not_transitive :
    ex23Rel 3 0 ∧ ex23Rel 0 1 ∧ ¬ ex23Rel 3 1 := by
  decide

/-- Literal Example 2.3's table also fails `MulLeftMono` under any preorder extending `w ≤ x` and
`x ≤ y` that keeps `{x, w}` lower-closed (`y * x = z ≤ w = y * y ≤ x`, forcing `z ∈ {x, w}`). -/
theorem ex23_no_mulLeftMono_preorder_with_lowerSet_xw (inst : Preorder Ex23Elem)
    (hmono : @MulLeftMono Ex23Elem _ inst.toLE)
    (hwx : inst.le ⟨3⟩ ⟨0⟩) (hxy : inst.le ⟨0⟩ ⟨1⟩) :
    ¬ @IsLowerSet Ex23Elem inst.toLE ({a : Ex23Elem | a = ⟨0⟩ ∨ a = ⟨3⟩}) := by
  intro hlow
  have hzw : inst.le ⟨2⟩ ⟨3⟩ := hmono.elim (⟨1⟩ : Ex23Elem) hxy
  have hzx : inst.le ⟨2⟩ ⟨0⟩ := inst.le_trans _ _ _ hzw hwx
  rcases hlow hzx (Or.inl rfl) with h | h <;> cases h

end LiteralExample23

/-! ### Valid Replacement `Nil4` for Examples 2.3 and Line 517 -/

/-- Four-element commutative ordered semigroup `{0, a, c, b}` with flat partial order
`u ≤ v ↔ u = 0 ∨ u = v` and `a * b = b * a = c` (all other products `= 0`), separating `m`-ideals
(`m ≥ 2`) from classical `1`-ideals. -/
@[ext] structure Nil4 where
  /-- Carrier index in `Fin 4` (`0 ↦ 0`, `1 ↦ a`, `2 ↦ c`, `3 ↦ b`). -/
  val : Fin 4
  deriving DecidableEq

namespace Nil4

/-- Raw multiplication table on `Fin 4` (`1 * 3 = 3 * 1 = 2`, all other products `= 0`). -/
def mulRaw : Fin 4 → Fin 4 → Fin 4
  | 1, 3 => 2
  | 3, 1 => 2
  | _, _ => 0

instance : CommSemigroup Nil4 where
  mul x y := ⟨mulRaw x.val y.val⟩
  mul_assoc x y z := by
    cases x with | mk x => cases y with | mk y => cases z with | mk z => revert x y z; decide
  mul_comm x y := by
    cases x with | mk x => cases y with | mk y => revert x y; decide

instance : PartialOrder Nil4 where
  le x y := x.val = 0 ∨ x = y
  le_refl _ := Or.inr rfl
  le_trans _ _ _ h₁ h₂ := by
    rcases h₁ with h | rfl
    · exact Or.inl h
    · exact h₂
  le_antisymm x y h₁ h₂ := by
    rcases h₁ with hx | rfl
    · rcases h₂ with hy | rfl
      · exact Nil4.ext (hx.trans hy.symm)
      · rfl
    · rfl

private theorem mulRaw_zero_right (a : Fin 4) : mulRaw a 0 = 0 := by
  revert a; decide

private theorem mulRaw_zero_left (a : Fin 4) : mulRaw 0 a = 0 := by
  revert a; decide

instance : MulLeftMono Nil4 where
  elim x y z h := by
    rcases h with hy | rfl
    · left; change mulRaw x.val y.val = 0; rw [hy]; exact mulRaw_zero_right x.val
    · exact Or.inr rfl

instance : MulRightMono Nil4 where
  elim x y z h := by
    rcases h with hy | rfl
    · left; change mulRaw y.val x.val = 0; rw [hy]; exact mulRaw_zero_left x.val
    · exact Or.inr rfl

/-- The subset `{0, a}` of `Nil4`. -/
def sub01 : Set Nil4 := {x | x.val = 0 ∨ x.val = 1}

/-- `{0, a}` is a `2`-two-sided ideal, `2`-quasi-ideal, and `2`-bi-ideal of `Nil4`. -/
theorem sub01_isMTwoSidedIdeal_two :
    IsMTwoSidedIdeal 2 sub01 ∧ IsMQuasiIdeal 2 sub01 ∧ IsMBiIdeal 2 sub01 := by
  have hsub : IsSubsemigroupSet sub01 := ⟨⟨⟨0⟩, Or.inl rfl⟩, by
    rintro _ ⟨⟨x⟩, hx, ⟨y⟩, hy, rfl⟩
    change mulRaw x y = 0 ∨ mulRaw x y = 1
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp [mulRaw]⟩
  have hlow : IsLowerSet sub01 := by
    rintro _ _ (hx0 | rfl) hx
    · exact Or.inl hx0
    · exact hx
  have hA2 : setPow (Set.univ : Set Nil4) 2 ⊆ {x : Nil4 | x.val = 0 ∨ x.val = 2} := by
    rintro _ ⟨⟨x⟩, -, ⟨y⟩, -, rfl⟩
    change mulRaw x y = 0 ∨ mulRaw x y = 2
    revert x y; decide
  have hL : IsMLeftIdeal 2 sub01 := by
    refine ⟨hsub, hlow, ?_⟩
    rintro _ ⟨u, hu, ⟨y⟩, hy, rfl⟩
    have hu' := hA2 hu
    change mulRaw u.val y = 0 ∨ mulRaw u.val y = 1
    rcases hu' with hu0 | hu2 <;> rcases hy with rfl | rfl
    · left; rw [hu0]; rfl
    · left; rw [hu0]; rfl
    · left; rw [hu2]; rfl
    · left; rw [hu2]; rfl
  have hR : IsMRightIdeal 2 sub01 := by
    refine ⟨hsub, hlow, ?_⟩
    rintro _ ⟨⟨y⟩, hy, u, hu, rfl⟩
    have hu' := hA2 hu
    change mulRaw y u.val = 0 ∨ mulRaw y u.val = 1
    rcases hy with rfl | rfl <;> rcases hu' with hu0 | hu2
    · left; rw [hu0]; rfl
    · left; rw [hu2]; rfl
    · left; rw [hu0]; rfl
    · left; rw [hu2]; rfl
  have hI : IsMTwoSidedIdeal 2 sub01 := ⟨hL, hR⟩
  exact ⟨hI, hI.isMQuasiIdeal, hI.isMQuasiIdeal.isMBiIdeal (by decide)⟩

/-- `{0, a}` is an `m`-two-sided ideal, `m`-quasi-ideal, and `m`-bi-ideal of `Nil4` for every
`m ≥ 2`. -/
theorem sub01_isMTwoSidedIdeal_of_two_le {m : ℕ} (hm : 2 ≤ m) :
    IsMTwoSidedIdeal m sub01 ∧ IsMQuasiIdeal m sub01 ∧ IsMBiIdeal m sub01 :=
  let ⟨hI, hQ, hB⟩ := sub01_isMTwoSidedIdeal_two
  ⟨hI.of_le (by decide) hm, hQ.of_le (by decide) hm, hB.of_le (by decide) hm⟩

/-- `{0, a}` is NOT a classical (`1`-)left ideal, `1`-right ideal, or `1`-quasi-ideal of `Nil4`,
because `b * a = a * b = c ∉ {0, a}`. -/
theorem sub01_not_isQuasiIdeal_one :
    ¬ IsLeftSemigroupIdeal sub01 ∧ ¬ IsRightSemigroupIdeal sub01 ∧ ¬ IsQuasiIdeal sub01 := by
  have hnot : (⟨2⟩ : Nil4) ∉ sub01 := by simp [sub01]
  have hba : (⟨3⟩ : Nil4) * ⟨1⟩ = ⟨2⟩ := rfl
  have hab : (⟨1⟩ : Nil4) * ⟨3⟩ = ⟨2⟩ := rfl
  have hL : ¬ IsLeftSemigroupIdeal sub01 := fun h ↦ hnot ((isLeftSemigroupIdeal_mul_subset h)
    (hba ▸ Set.mul_mem_mul (Set.mem_univ (⟨3⟩ : Nil4)) (Or.inr rfl)))
  have hR : ¬ IsRightSemigroupIdeal sub01 := fun h ↦ hnot ((isRightSemigroupIdeal_mul_subset h)
    (hab ▸ Set.mul_mem_mul (Or.inr rfl) (Set.mem_univ (⟨3⟩ : Nil4))))
  have hQ : ¬ IsQuasiIdeal sub01 := fun h ↦ hnot (h.2.2
    ⟨subset_downClosure _ (hab ▸ Set.mul_mem_mul (Or.inr rfl) (Set.mem_univ (⟨3⟩ : Nil4))),
     subset_downClosure _ (hba ▸ Set.mul_mem_mul (Set.mem_univ (⟨3⟩ : Nil4)) (Or.inr rfl))⟩)
  exact ⟨hL, hR, hQ⟩

end Nil4

/-! ### Disproof of Literal Example 3.3 (`main.tex:359-388`) -/

section LiteralExample33

/-- Literal multiplication table of Example 3.3 on `Fin 4` (`0 ↦ x`, `1 ↦ y`, `2 ↦ z`, `3 ↦ w`).
-/
def ex33MulRaw : Fin 4 → Fin 4 → Fin 4
  | 1, 3 => 2
  | 2, 3 => 1
  | 3, 1 => 2
  | 3, 2 => 1
  | _, _ => 0

/-- Literal order relation of Example 3.3 (`{(x,x), (x,y), (y,y), (z,z), (w,w)}`). -/
def ex33Rel (a b : Fin 4) : Prop :=
  a = b ∨ (a = 0 ∧ b = 1)

instance : DecidableRel ex33Rel := fun a b ↦
  inferInstanceAs (Decidable (a = b ∨ (a = 0 ∧ b = 1)))

/-- Literal Example 3.3 fails associativity: `(y * w) * w = z * w = y ≠ x = y * x = y * (w * w)`.
-/
theorem ex33_not_assoc :
    ex33MulRaw (ex33MulRaw 1 3) 3 ≠ ex33MulRaw 1 (ex33MulRaw 3 3) := by
  decide

/-- Literal Example 3.3 violates `MulLeftMono` at `w`: `x ≤ y`, yet `w * x = x` and `w * y = z`
with `x ≰ z`. -/
theorem ex33_not_mulLeftMono :
    ex33Rel 0 1 ∧ ¬ ex33Rel (ex33MulRaw 3 0) (ex33MulRaw 3 1) := by
  decide

/-- Literal Example 3.3 violates `MulRightMono` at `w`: `x ≤ y`, yet `x * w = x` and `y * w = z`
with `x ≰ z`. -/
theorem ex33_not_mulRightMono :
    ex33Rel 0 1 ∧ ¬ ex33Rel (ex33MulRaw 0 3) (ex33MulRaw 1 3) := by
  decide

/-- In literal Example 3.3, `{x, w}` is not even closed under `B * A^2 * B`: taking `w ∈ {x, w}`
and `y = w * z ∈ A^2` yields `(w * y) * w = y ∉ {x, w}`. -/
theorem ex33_sub_xw_not_bi_ideal_2 :
    ex33MulRaw (ex33MulRaw 3 (ex33MulRaw 3 2)) 3 = 1 := by
  decide

end LiteralExample33

/-! ### Valid Replacement `Nil6` for Example 3.3 and `2`-Bi vs `2`-Quasi Separation -/

/-- Six-element ordered semigroup on `Fin 6` with flat partial order `u ≤ v ↔ u = 0 ∨ u = v` and
non-zero products `1 * 2 = 3`, `2 * 1 = 4`, `1 * 4 = 5`, `3 * 1 = 5` (all other products `= 0`),
where `{0, 1}` is an `m`-bi-ideal for all `m ≥ 2` yet neither a `1`-bi-ideal nor a `2`-quasi-ideal.
-/
@[ext] structure Nil6 where
  /-- Carrier index in `Fin 6`. -/
  val : Fin 6
  deriving DecidableEq

namespace Nil6

/-- Raw multiplication table on `Fin 6` (`1*2=3`, `2*1=4`, `1*4=5`, `3*1=5`, else `0`). -/
def mulRaw : Fin 6 → Fin 6 → Fin 6
  | 1, 2 => 3
  | 2, 1 => 4
  | 1, 4 => 5
  | 3, 1 => 5
  | _, _ => 0

instance : Semigroup Nil6 where
  mul x y := ⟨mulRaw x.val y.val⟩
  mul_assoc x y z := by
    cases x with | mk x => cases y with | mk y => cases z with | mk z => revert x y z; decide

instance : PartialOrder Nil6 where
  le x y := x.val = 0 ∨ x = y
  le_refl _ := Or.inr rfl
  le_trans _ _ _ h₁ h₂ := by
    rcases h₁ with h | rfl
    · exact Or.inl h
    · exact h₂
  le_antisymm x y h₁ h₂ := by
    rcases h₁ with hx | rfl
    · rcases h₂ with hy | rfl
      · exact Nil6.ext (hx.trans hy.symm)
      · rfl
    · rfl

private theorem mulRaw_zero_right (a : Fin 6) : mulRaw a 0 = 0 := by
  revert a; decide

private theorem mulRaw_zero_left (a : Fin 6) : mulRaw 0 a = 0 := by
  revert a; decide

instance : MulLeftMono Nil6 where
  elim x y z h := by
    rcases h with hy | rfl
    · left; change mulRaw x.val y.val = 0; rw [hy]; exact mulRaw_zero_right x.val
    · exact Or.inr rfl

instance : MulRightMono Nil6 where
  elim x y z h := by
    rcases h with hy | rfl
    · left; change mulRaw y.val x.val = 0; rw [hy]; exact mulRaw_zero_left x.val
    · exact Or.inr rfl

/-- The subset `{0, 1}` of `Nil6`. -/
def sub01 : Set Nil6 := {x | x.val = 0 ∨ x.val = 1}

/-- `{0, 1}` is a `2`-bi-ideal of `Nil6`. -/
theorem sub01_isMBiIdeal_two : IsMBiIdeal 2 sub01 := by
  have hsub : IsSubsemigroupSet sub01 := ⟨⟨⟨0⟩, Or.inl rfl⟩, by
    rintro _ ⟨⟨x⟩, hx, ⟨y⟩, hy, rfl⟩
    change mulRaw x y = 0 ∨ mulRaw x y = 1
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp [mulRaw]⟩
  have hlow : IsLowerSet sub01 := by
    rintro _ _ (hx0 | rfl) hx
    · exact Or.inl hx0
    · exact hx
  have hA2 : setPow (Set.univ : Set Nil6) 2 ⊆
      {u : Nil6 | u.val = 0 ∨ u.val = 3 ∨ u.val = 4 ∨ u.val = 5} := by
    rintro _ ⟨⟨x⟩, -, ⟨y⟩, -, rfl⟩
    change mulRaw x y = 0 ∨ mulRaw x y = 3 ∨ mulRaw x y = 4 ∨ mulRaw x y = 5
    revert x y; decide
  refine ⟨hsub, hlow, ?_⟩
  rintro _ ⟨_, ⟨⟨b₁⟩, hb₁, u, hu, rfl⟩, ⟨b₂⟩, hb₂, rfl⟩
  have hu' := hA2 hu
  change mulRaw (mulRaw b₁ u.val) b₂ = 0 ∨ mulRaw (mulRaw b₁ u.val) b₂ = 1
  rcases hb₁ with rfl | rfl <;> rcases hb₂ with rfl | rfl
  · left; rfl
  · left; rfl
  · left; exact mulRaw_zero_right _
  · rcases hu' with h | h | h | h <;> rw [h] <;> left <;> rfl

/-- `{0, 1}` is an `m`-bi-ideal of `Nil6` for every `m ≥ 2`. -/
theorem sub01_isMBiIdeal_of_two_le {m : ℕ} (hm : 2 ≤ m) : IsMBiIdeal m sub01 :=
  sub01_isMBiIdeal_two.of_le (by decide) hm

/-- `{0, 1}` is NOT a classical (`1`-)bi-ideal of `Nil6`, since `1 * 2 * 1 = 5 ∉ {0, 1}`. -/
theorem sub01_not_isBiIdeal_one : ¬ IsBiIdeal sub01 := by
  intro h
  have h121 : (⟨1⟩ : Nil6) * ⟨2⟩ * ⟨1⟩ = ⟨5⟩ := rfl
  have hmem : (⟨5⟩ : Nil6) ∈ sub01 := h121 ▸ h.2.2.2
    (Set.mul_mem_mul (Set.mul_mem_mul (Or.inr rfl) (Set.mem_univ (⟨2⟩ : Nil6))) (Or.inr rfl))
  rcases hmem with h | h <;> exact absurd h (by decide)

/-- `{0, 1}` is NOT a `2`-quasi-ideal of `Nil6` (separating `m`-bi-ideals from `m`-quasi-ideals
in non-`m`-regular ordered semigroups): `5 = 3 * 1 = (1 * 2) * 1 ∈ A^2 * sub01` and
`5 = 1 * 4 = 1 * (2 * 1) ∈ sub01 * A^2`, yet `5 ∉ sub01`. -/
theorem sub01_not_isMQuasiIdeal_two : ¬ IsMQuasiIdeal 2 sub01 := by
  intro h
  have h3 : (⟨3⟩ : Nil6) ∈ setPow (Set.univ : Set Nil6) 2 :=
    ⟨⟨1⟩, Set.mem_univ _, ⟨2⟩, Set.mem_univ _, rfl⟩
  have h4 : (⟨4⟩ : Nil6) ∈ setPow (Set.univ : Set Nil6) 2 :=
    ⟨⟨2⟩, Set.mem_univ _, ⟨1⟩, Set.mem_univ _, rfl⟩
  have h5a : (⟨3⟩ : Nil6) * ⟨1⟩ = ⟨5⟩ := rfl
  have h5b : (⟨1⟩ : Nil6) * ⟨4⟩ = ⟨5⟩ := rfl
  have h5L : (⟨5⟩ : Nil6) ∈ downClosure (setPow (Set.univ : Set Nil6) 2 * sub01) :=
    subset_downClosure _ (h5a ▸ Set.mul_mem_mul h3 (Or.inr rfl))
  have h5R : (⟨5⟩ : Nil6) ∈ downClosure (sub01 * setPow (Set.univ : Set Nil6) 2) :=
    subset_downClosure _ (h5b ▸ Set.mul_mem_mul (Or.inr rfl) h4)
  have hmem : (⟨5⟩ : Nil6) ∈ sub01 := h.inter_subset ⟨h5L, h5R⟩
  rcases hmem with h | h <;> exact absurd h (by decide)

end Nil6

end Papers.arxiv_2203_10389
