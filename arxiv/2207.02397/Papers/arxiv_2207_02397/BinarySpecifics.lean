module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fahim Rahim, Nicholas J. Cavenagh,
   "Row-column factorial designs with strength at least 2", arXiv:2207.02397,
   https://arxiv.org/abs/2207.02397, DOI: https://doi.org/10.1016/j.laa.2023.02.018. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_02397.Defs
public import Papers.arxiv_2207_02397.Abelian

import Mathlib.Algebra.Field.ZMod

/-!
# Specific Small-Parameter Binary Row-Column Factorial Designs

Explicit columnwise-rearranged abelian constructions witnessing the binary strength-$2$ row-column
factorial designs $I_5(12, 8, 2, 2)$, $I_4(12, 12, 2, 2)$, and $I_6(12, 16, 2, 2)$ for Fahim Rahim
and Nicholas J. Cavenagh, *Row-column factorial designs with strength at least $2$*
(`arXiv:2207.02397`), formalized under standard Lean axioms.

## Main declarations

Under `namespace Papers.arxiv_2207_02397`:
- `RowColFactorialDesign.table3C`, `RowColFactorialDesign.table3R`,
  `RowColFactorialDesign.table3Perm`, `RowColFactorialDesign.table3Design`,
  `isRCFD_table3Design`, `existsRCFD_five_twelve_eight_two_two`.
- `RowColFactorialDesign.table4C`, `RowColFactorialDesign.table4RBase`,
  `RowColFactorialDesign.table4R`, `RowColFactorialDesign.table4Perm`,
  `RowColFactorialDesign.table5Design`, `isRowColFactorialDesign_table4Block`,
  `isRCFD_table5Design`, `existsRCFD_four_twelve_twelve_two_two`.
- `RowColFactorialDesign.appendix6C`, `RowColFactorialDesign.appendix6R`,
  `RowColFactorialDesign.appendix6Perm`, `RowColFactorialDesign.appendix6Design`,
  `isRCFD_appendix6Design`, `existsRCFD_six_twelve_sixteen_two_two`.
- `existsRCFD_specifics`.

## Source correspondence

`main.tex` (`lines 1254–1369, 1715–1746`):
- Lemma 17 (, `lines 1254–1369`):
  - Table 3 (, `lines 1261–1295`): `RowColFactorialDesign.table3C`,
    `RowColFactorialDesign.table3R`, `RowColFactorialDesign.table3Perm`,
    `RowColFactorialDesign.table3Design`, `isRCFD_table3Design`,
    `existsRCFD_five_twelve_eight_two_two`.
  - Tables 4 & 5 (, , `lines 1297–1364`):
    `RowColFactorialDesign.table4C`, `RowColFactorialDesign.table4RBase`,
    `RowColFactorialDesign.table4R`, `RowColFactorialDesign.table4Perm`,
    `RowColFactorialDesign.table5Design`, `isRowColFactorialDesign_table4Block`,
    `isRCFD_table5Design`, `existsRCFD_four_twelve_twelve_two_two`.
  - Combined Lemma 17: `existsRCFD_specifics`.
- Appendix (`lines 1715–1746`): `RowColFactorialDesign.appendix6C`,
  `RowColFactorialDesign.appendix6R`, `RowColFactorialDesign.appendix6Perm`,
  `RowColFactorialDesign.appendix6Design`, `isRCFD_appendix6Design`,
  `existsRCFD_six_twelve_sixteen_two_two`.
-/

public section

namespace Papers.arxiv_2207_02397

open OrthogonalArray Matrix RowColFactorialDesign

/-! ### Finite verification helpers with bounded decidable domains -/

private lemma bijective_of_card_image_eq {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    {f : α → β} (hcard : Fintype.card α = Fintype.card β)
    (himg : (Finset.univ.image f).card = Fintype.card β) : Function.Bijective f := by
  have hsurj : Function.Surjective f := fun b ↦ by
    have heq : Finset.univ.image f = Finset.univ :=
      Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by simp [himg])
    have hb : b ∈ Finset.univ.image f := heq ▸ Finset.mem_univ b
    exact Finset.mem_image.mp hb |>.imp fun _ h ↦ h.2
  exact (Fintype.bijective_iff_surjective_and_card f).mpr ⟨hsurj, hcard⟩

private def invFin {m : ℕ} [NeZero m] (f : Fin m → Fin m) (y : Fin m) : Fin m :=
  ((List.finRange m).find? (fun x ↦ f x == y)).getD 0

private def mkPermFin {m : ℕ} [NeZero m] (f : Fin m → Fin m)
    (hl : ∀ x : Fin m, invFin f (f x) = x)
    (hr : ∀ y : Fin m, f (invFin f y) = y) : Equiv.Perm (Fin m) where
  toFun := f
  invFun := invFin f
  left_inv := hl
  right_inv := hr

private lemma isRowColFactorialDesign_comp_col_equiv {R C C' α : Type*}
    [Fintype R] [Fintype C] [Fintype C'] [Fintype α] {k : ℕ}
    (D : R → C → (Fin k → α)) (σC : C' ≃ C) :
    IsRowColFactorialDesign (fun i j' ↦ D i (σC j')) ↔ IsRowColFactorialDesign D := by
  simp [isRowColFactorialDesign_iff, Fintype.card_congr σC]

private lemma isStrengthOA_two_zmod_two_of_lt {N k : ℕ} {M : Fin N → Fin k → ZMod 2}
    (hN : 0 < N) (hk : 2 ≤ k)
    (hpair : ∀ c₁ c₂ : Fin k, c₁ < c₂ → ∀ s₁ s₂ : ZMod 2,
      (Finset.univ.filter (fun i : Fin N ↦ M i c₁ = s₁ ∧ M i c₂ = s₂)).card * 4 = N) :
    IsStrengthOA 2 M := by
  refine isStrengthOA_iff.mpr ⟨by simpa using hN, by simp, by simpa using hk, fun e w ↦ ?_⟩
  rw [subtupleFiberCount_eq_card_filter, ZMod.card 2, Fintype.card_fin]
  have hfin : (Finset.univ.filter (fun i : Fin N ↦ ∀ j : Fin 2, M i (e j) = w j)).card =
      (Finset.univ.filter (fun i : Fin N ↦ M i (e 0) = w 0 ∧ M i (e 1) = w 1)).card := by
    congr 1; ext i; simp [Fin.forall_fin_two]
  rw [hfin]
  have hne : e 0 ≠ e 1 := e.injective.ne (by decide)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hpair (e 0) (e 1) hlt (w 0) (w 1)
  · have hswap : (Finset.univ.filter (fun i : Fin N ↦ M i (e 0) = w 0 ∧ M i (e 1) = w 1)).card =
        (Finset.univ.filter (fun i : Fin N ↦ M i (e 1) = w 1 ∧ M i (e 0) = w 0)).card := by
      congr 1; ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact and_comm
    rw [hswap]
    exact hpair (e 1) (e 0) hgt (w 1) (w 0)

/-! ### Construction of $I_5(12, 8, 2, 2)$ -/

namespace RowColFactorialDesign

/-- Explicit `12 × 5` binary orthogonal array `C` of strength `2` for $I_5(12, 8, 2, 2)$. -/
def table3C (i : Fin 12) : Fin 5 → ZMod 2 :=
  match i.val with
  | 0 => ![0, 0, 0, 0, 0] | 1 => ![0, 0, 0, 0, 1] | 2 => ![0, 0, 1, 1, 0]
  | 3 => ![0, 1, 0, 1, 1] | 4 => ![0, 1, 1, 0, 0] | 5 => ![0, 1, 1, 1, 1]
  | 6 => ![1, 1, 0, 0, 1] | 7 => ![1, 1, 0, 1, 0] | 8 => ![1, 0, 0, 1, 0]
  | 9 => ![1, 0, 1, 0, 1] | 10 => ![1, 0, 1, 1, 1] | _ => ![1, 1, 1, 0, 0]

lemma table3C_def : table3C = fun i ↦
    match i.val with
    | 0 => ![0, 0, 0, 0, 0] | 1 => ![0, 0, 0, 0, 1] | 2 => ![0, 0, 1, 1, 0]
    | 3 => ![0, 1, 0, 1, 1] | 4 => ![0, 1, 1, 0, 0] | 5 => ![0, 1, 1, 1, 1]
    | 6 => ![1, 1, 0, 0, 1] | 7 => ![1, 1, 0, 1, 0] | 8 => ![1, 0, 0, 1, 0]
    | 9 => ![1, 0, 1, 0, 1] | 10 => ![1, 0, 1, 1, 1] | _ => ![1, 1, 1, 0, 0] := by rfl

/-- Explicit `8 × 5` rowspace array `R` of `[I_3 | 0]` for $I_5(12, 8, 2, 2)$. -/
def table3R (j : Fin 8) : Fin 5 → ZMod 2 :=
  match j.val with
  | 0 => ![0, 0, 0, 0, 0] | 1 => ![1, 0, 0, 0, 0] | 2 => ![0, 1, 0, 0, 0] | 3 => ![1, 1, 0, 0, 0]
  | 4 => ![0, 0, 1, 0, 0] | 5 => ![1, 0, 1, 0, 0] | 6 => ![0, 1, 1, 0, 0] | _ => ![1, 1, 1, 0, 0]

lemma table3R_def : table3R = fun j ↦
    match j.val with
    | 0 => ![0, 0, 0, 0, 0] | 1 => ![1, 0, 0, 0, 0] | 2 => ![0, 1, 0, 0, 0]
    | 3 => ![1, 1, 0, 0, 0] | 4 => ![0, 0, 1, 0, 0] | 5 => ![1, 0, 1, 0, 0]
    | 6 => ![0, 1, 1, 0, 0] | _ => ![1, 1, 1, 0, 0] := by rfl

private def table3RawPerm (j : Fin 8) : Fin 12 → Fin 12 :=
  match j.val with
  | 0 => ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]
  | 1 => ![2, 3, 0, 1, 6, 7, 4, 5, 10, 11, 8, 9]
  | 2 => ![3, 2, 1, 0, 5, 4, 7, 6, 9, 8, 11, 10]
  | 3 => ![1, 0, 3, 2, 7, 6, 5, 4, 11, 10, 9, 8]
  | 4 => ![3, 2, 1, 0, 7, 6, 5, 4, 9, 8, 11, 10]
  | 5 => ![1, 0, 3, 2, 5, 4, 7, 6, 11, 10, 9, 8]
  | 6 => ![0, 1, 2, 3, 6, 7, 4, 5, 8, 9, 10, 11]
  | _ => ![2, 3, 0, 1, 4, 5, 6, 7, 10, 11, 8, 9]

private lemma table3RawPerm_left_inv (j : Fin 8) :
    ∀ x : Fin 12, invFin (table3RawPerm j) (table3RawPerm j x) = x := by
  fin_cases j <;> decide

private lemma table3RawPerm_right_inv (j : Fin 8) :
    ∀ y : Fin 12, table3RawPerm j (invFin (table3RawPerm j) y) = y := by
  fin_cases j <;> decide

/-- Column permutations rearranging `boxplus table3C table3R` into $I_5(12, 8, 2, 2)$. -/
def table3Perm (j : Fin 8) : Equiv.Perm (Fin 12) :=
  mkPermFin (table3RawPerm j) (table3RawPerm_left_inv j) (table3RawPerm_right_inv j)

/-- Action of `table3Perm j` on row index `i : Fin 12`. -/
@[simp, grind =] lemma table3Perm_apply (j : Fin 8) (i : Fin 12) :
    table3Perm j i =
      (match j.val with
       | 0 => ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]
       | 1 => ![2, 3, 0, 1, 6, 7, 4, 5, 10, 11, 8, 9]
       | 2 => ![3, 2, 1, 0, 5, 4, 7, 6, 9, 8, 11, 10]
       | 3 => ![1, 0, 3, 2, 7, 6, 5, 4, 11, 10, 9, 8]
       | 4 => ![3, 2, 1, 0, 7, 6, 5, 4, 9, 8, 11, 10]
       | 5 => ![1, 0, 3, 2, 5, 4, 7, 6, 11, 10, 9, 8]
       | 6 => ![0, 1, 2, 3, 6, 7, 4, 5, 8, 9, 10, 11]
       | _ => (![2, 3, 0, 1, 4, 5, 6, 7, 10, 11, 8, 9] : Fin 12 → Fin 12)) i := by rfl

/-- Rearranged `12 × 8` binary design of type $I_5(12, 8, 2, 2)$. -/
def table3Design : Fin 12 → Fin 8 → Fin 5 → ZMod 2 :=
  rearrangeCols (boxplus table3C table3R) table3Perm

lemma table3Design_def :
    table3Design = rearrangeCols (boxplus table3C table3R) table3Perm := by rfl

@[simp, grind =] lemma table3Design_apply (i : Fin 12) (j : Fin 8) (c : Fin 5) :
    table3Design i j c = table3C (table3Perm j i) c + table3R j c := by
  rw [table3Design_def, rearrangeCols_apply, boxplus_apply]

end RowColFactorialDesign

private lemma isStrengthOA_table3C : IsStrengthOA 2 table3C := by
  refine isStrengthOA_two_zmod_two_of_lt (by decide) (by decide) fun c₁ c₂ hlt s₁ s₂ ↦ ?_
  fin_cases c₁ <;> fin_cases c₂ <;> first | exact absurd hlt (by decide) | (revert s₁ s₂; decide)

private lemma isRowColFactorialDesign_boxplus_table3 :
    IsRowColFactorialDesign (boxplus table3C table3R) := by
  let f : Fin 8 → (Fin 3 → ZMod 2) := fun j r ↦ table3R j (Fin.castLE (by decide) r)
  have hf_bij : Function.Bijective f :=
    bijective_of_card_image_eq (by simp [ZMod.card 2]) (by decide)
  let e₃ : Fin 8 ≃ (Fin 3 → ZMod 2) := Equiv.ofBijective f hf_bij
  have hR_eq : ∀ (j : Fin 8) (c : Fin 5),
      table3R j c =
        (sysMatrix (by decide : 3 ≤ 5) (0 : Matrix (Fin 3) (Fin 2) (ZMod 2))).rowspaceEval
          (e₃ j) c := by
    intro j c
    rw [rowspaceEval_sysMatrix_zero_apply]
    change table3R j c = if hc : c.val < 3 then f j ⟨c.val, hc⟩ else 0
    dsimp only [f]
    fin_cases j <;> revert c <;> decide
  have hBox : boxplus table3C table3R = fun i j ↦
      boxplus (fun i' c' ↦ (Matrix.of table3C) i' c')
        (sysMatrix (by decide : 3 ≤ 5) (0 : Matrix (Fin 3) (Fin 2) (ZMod 2))).rowspaceEval
          i (e₃ j) := by
    ext i j c; rw [boxplus_apply, boxplus_apply, Matrix.of_apply, hR_eq j c]
  rw [hBox, isRowColFactorialDesign_comp_col_equiv _ e₃]
  have hiff := isRowColFactorialDesign_boxplus_sysMatrix_iff (Matrix.of table3C)
    (by decide : 3 ≤ 5) (0 : Matrix (Fin 3) (Fin 2) (ZMod 2))
  refine hiff.mpr ?_
  have hlast : (fun i (j : Fin 2) ↦
      (Matrix.of table3C * sysNullMatrix (by decide : 3 ≤ 5)
        (0 : Matrix (Fin 3) (Fin 2) (ZMod 2))) i j) =
      fun i (j : Fin 2) ↦ table3C i ⟨3 + j.val, by omega⟩ := by
    ext i j
    rw [mul_sysNullMatrix_zero_apply, Matrix.of_apply]
  change IsStrengthOA 2 (fun i (j : Fin 2) ↦
    (Matrix.of table3C * sysNullMatrix (by decide : 3 ≤ 5)
      (0 : Matrix (Fin 3) (Fin 2) (ZMod 2))) i j)
  rw [hlast]
  exact isStrengthOA_table3C.comp_col
    ⟨fun j : Fin 2 ↦ ⟨3 + j.val, by omega⟩, fun j₁ j₂ h ↦ by ext; simpa using Fin.mk.inj h⟩
    (by decide)

/-- `table3Design` is a binary row-column factorial design of strength `2` ($I_5(12, 8, 2, 2)$). -/
theorem isRCFD_table3Design : IsRCFD 2 table3Design := by
  have hrow : ∀ i : Fin 12, IsStrengthOA 2 (table3Design i) := fun i ↦ by
    fin_cases i <;>
      (refine isStrengthOA_two_zmod_two_of_lt (by decide) (by decide)
         fun c₁ c₂ hlt s₁ s₂ ↦ ?_;
       simp only [table3Design_apply, table3Perm_apply];
       fin_cases c₁ <;> fin_cases c₂ <;>
         first | exact absurd hlt (by decide) | (revert s₁ s₂; decide))
  rw [table3Design_def] at hrow ⊢
  exact IsRowColFactorialDesign.isRCFD_rearrangeCols isRowColFactorialDesign_boxplus_table3
    (isStrengthOA_col_boxplus isStrengthOA_table3C table3R) hrow

/-- Existence of a binary row-column factorial design of type $I_5(12, 8, 2, 2)$. -/
theorem existsRCFD_five_twelve_eight_two_two : ExistsRCFD 5 12 8 2 2 :=
  isRCFD_table3Design.existsRCFD_of_card_eq (by simp) (by simp) (ZMod.card 2)

/-! ### Construction of $I_4(12, 12, 2, 2)$ -/

namespace RowColFactorialDesign

/-- Explicit `12 × 4` binary orthogonal array `C` of strength `2` for $I_4(12, 12, 2, 2)$. -/
def table4C (i : Fin 12) : Fin 4 → ZMod 2 :=
  match i.val with
  | 0 => ![0, 0, 0, 0] | 1 => ![0, 1, 1, 0] | 2 => ![1, 0, 1, 1] | 3 => ![1, 1, 0, 1]
  | 4 => ![0, 0, 0, 0] | 5 => ![0, 1, 1, 1] | 6 => ![0, 0, 1, 1] | 7 => ![0, 1, 0, 1]
  | 8 => ![1, 0, 0, 1] | 9 => ![1, 1, 1, 0] | 10 => ![1, 0, 1, 0] | _ => ![1, 1, 0, 0]

lemma table4C_def : table4C = fun i ↦
    match i.val with
    | 0 => ![0, 0, 0, 0] | 1 => ![0, 1, 1, 0] | 2 => ![1, 0, 1, 1] | 3 => ![1, 1, 0, 1]
    | 4 => ![0, 0, 0, 0] | 5 => ![0, 1, 1, 1] | 6 => ![0, 0, 1, 1] | 7 => ![0, 1, 0, 1]
    | 8 => ![1, 0, 0, 1] | 9 => ![1, 1, 1, 0] | 10 => ![1, 0, 1, 0] | _ => ![1, 1, 0, 0] := by rfl

/-- Base `4 × 4` two-dimensional binary rowspace array for the `12 × 4` block of
$I_4(12, 12, 2, 2)$. -/
def table4RBase (j : Fin 4) : Fin 4 → ZMod 2 :=
  match j.val with
  | 0 => ![0, 0, 0, 0] | 1 => ![0, 0, 0, 1] | 2 => ![1, 1, 1, 1] | _ => ![1, 1, 1, 0]

lemma table4RBase_def : table4RBase = fun j ↦
    match j.val with
    | 0 => ![0, 0, 0, 0] | 1 => ![0, 0, 0, 1] | 2 => ![1, 1, 1, 1] | _ => ![1, 1, 1, 0] := by rfl

/-- Three-fold horizontal repetition `12 × 4` array `R` for $I_4(12, 12, 2, 2)$. -/
def table4R (j : Fin 12) : Fin 4 → ZMod 2 :=
  table4RBase ⟨j.val % 4, Nat.mod_lt _ (by decide)⟩

lemma table4R_def : table4R = fun j ↦
    table4RBase ⟨j.val % 4, Nat.mod_lt _ (by decide)⟩ := by rfl

@[simp, grind =] lemma table4R_apply (j : Fin 12) (c : Fin 4) :
    table4R j c = table4RBase ⟨j.val % 4, Nat.mod_lt _ (by decide)⟩ c := by rfl

private def table4RawPerm (j : Fin 12) : Fin 12 → Fin 12 :=
  match j.val with
  | 0 => ![0, 2, 6, 3, 9, 11, 10, 5, 7, 1, 8, 4]
  | 1 => ![2, 0, 3, 6, 11, 9, 5, 10, 1, 7, 4, 8]
  | 2 => ![1, 3, 0, 2, 8, 9, 5, 11, 6, 7, 4, 10]
  | 3 => ![3, 1, 2, 0, 9, 8, 11, 5, 7, 6, 10, 4]
  | 4 => ![7, 1, 8, 4, 0, 2, 6, 3, 9, 11, 10, 5]
  | 5 => ![1, 7, 4, 8, 2, 0, 3, 6, 11, 9, 5, 10]
  | 6 => ![6, 7, 4, 10, 1, 3, 0, 2, 8, 9, 5, 11]
  | 7 => ![7, 6, 10, 4, 3, 1, 2, 0, 9, 8, 11, 5]
  | 8 => ![9, 11, 10, 5, 7, 1, 8, 4, 0, 2, 6, 3]
  | 9 => ![11, 9, 5, 10, 1, 7, 4, 8, 2, 0, 3, 6]
  | 10 => ![8, 9, 5, 11, 6, 7, 4, 10, 1, 3, 0, 2]
  | _ => ![9, 8, 11, 5, 7, 6, 10, 4, 3, 1, 2, 0]

private lemma table4RawPerm_left_inv (j : Fin 12) :
    ∀ x : Fin 12, invFin (table4RawPerm j) (table4RawPerm j x) = x := by
  fin_cases j <;> decide

private lemma table4RawPerm_right_inv (j : Fin 12) :
    ∀ y : Fin 12, table4RawPerm j (invFin (table4RawPerm j) y) = y := by
  fin_cases j <;> decide

/-- Column permutations rearranging `boxplus table4C table4R` into $I_4(12, 12, 2, 2)$. -/
def table4Perm (j : Fin 12) : Equiv.Perm (Fin 12) :=
  mkPermFin (table4RawPerm j) (table4RawPerm_left_inv j) (table4RawPerm_right_inv j)

/-- Action of `table4Perm j` on row index `i : Fin 12`. -/
@[simp, grind =] lemma table4Perm_apply (j i : Fin 12) :
    table4Perm j i =
      (match j.val with
       | 0 => ![0, 2, 6, 3, 9, 11, 10, 5, 7, 1, 8, 4]
       | 1 => ![2, 0, 3, 6, 11, 9, 5, 10, 1, 7, 4, 8]
       | 2 => ![1, 3, 0, 2, 8, 9, 5, 11, 6, 7, 4, 10]
       | 3 => ![3, 1, 2, 0, 9, 8, 11, 5, 7, 6, 10, 4]
       | 4 => ![7, 1, 8, 4, 0, 2, 6, 3, 9, 11, 10, 5]
       | 5 => ![1, 7, 4, 8, 2, 0, 3, 6, 11, 9, 5, 10]
       | 6 => ![6, 7, 4, 10, 1, 3, 0, 2, 8, 9, 5, 11]
       | 7 => ![7, 6, 10, 4, 3, 1, 2, 0, 9, 8, 11, 5]
       | 8 => ![9, 11, 10, 5, 7, 1, 8, 4, 0, 2, 6, 3]
       | 9 => ![11, 9, 5, 10, 1, 7, 4, 8, 2, 0, 3, 6]
       | 10 => ![8, 9, 5, 11, 6, 7, 4, 10, 1, 3, 0, 2]
       | _ => (![9, 8, 11, 5, 7, 6, 10, 4, 3, 1, 2, 0] : Fin 12 → Fin 12)) i := by rfl

/-- Rearranged `12 × 12` binary design of type $I_4(12, 12, 2, 2)$. -/
def table5Design : Fin 12 → Fin 12 → Fin 4 → ZMod 2 :=
  rearrangeCols (boxplus table4C table4R) table4Perm

lemma table5Design_def :
    table5Design = rearrangeCols (boxplus table4C table4R) table4Perm := by rfl

@[simp, grind =] lemma table5Design_apply (i j : Fin 12) (c : Fin 4) :
    table5Design i j c = table4C (table4Perm j i) c + table4R j c := by
  rw [table5Design_def, rearrangeCols_apply, boxplus_apply]

end RowColFactorialDesign

private lemma isStrengthOA_table4C : IsStrengthOA 2 table4C := by
  refine isStrengthOA_two_zmod_two_of_lt (by decide) (by decide) fun c₁ c₂ hlt s₁ s₂ ↦ ?_
  fin_cases c₁ <;> fin_cases c₂ <;> first | exact absurd hlt (by decide) | (revert s₁ s₂; decide)

/-- The `12 × 4` base block `boxplus table4C table4RBase` is a row-column full-factorial design. -/
theorem isRowColFactorialDesign_table4Block :
    IsRowColFactorialDesign (boxplus table4C table4RBase) := by
  refine isRowColFactorialDesign_iff.mpr ⟨by simp, by simp, by simp, fun v ↦ ?_⟩
  rw [cellFiberCount_eq_card_filter, ZMod.card 2, Fintype.card_fin, Fintype.card_fin]
  have hcongr : (Finset.univ.filter (fun p : Fin 12 × Fin 4 ↦
      boxplus table4C table4RBase p.1 p.2 = v)).card =
      (Finset.univ.filter (fun p : Fin 12 × Fin 4 ↦
        table4C p.1 0 + table4RBase p.2 0 = v 0 ∧
        table4C p.1 1 + table4RBase p.2 1 = v 1 ∧
        table4C p.1 2 + table4RBase p.2 2 = v 2 ∧
        table4C p.1 3 + table4RBase p.2 3 = v 3)).card := by
    congr 1; ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, funext_iff, Fin.forall_fin_succ,
      Fin.isValue, IsEmpty.forall_iff, and_true, boxplus_apply]
    tauto
  rw [hcongr]
  generalize v 0 = v0, v 1 = v1, v 2 = v2, v 3 = v3
  fin_cases v0 <;> fin_cases v1 <;> fin_cases v2 <;> fin_cases v3 <;> decide

private lemma isRowColFactorialDesign_boxplus_table4 :
    IsRowColFactorialDesign (boxplus table4C table4R) := by
  refine isRowColFactorialDesign_iff.mpr ⟨by simp, by simp, by simp, fun v ↦ ?_⟩
  let eCol : Fin 3 × Fin 4 ≃ Fin 12 :=
    { toFun := fun p ↦ ⟨p.1.val * 4 + p.2.val, by omega⟩
      invFun := fun j ↦ (⟨j.val / 4, by omega⟩, ⟨j.val % 4, Nat.mod_lt _ (by decide)⟩)
      left_inv := fun ⟨a, b⟩ ↦ Prod.ext (by ext; dsimp; omega) (by ext; dsimp; omega)
      right_inv := fun j ↦ by ext; dsimp; omega }
  have hpull : cellFiberCount (boxplus table4C table4R) v =
      cellFiberCount (fun (i : Fin 12) (p : Fin 3 × Fin 4) ↦
        boxplus table4C table4RBase i p.2) v := by
    rw [← cellFiberCount_comp_col_equiv (boxplus table4C table4R) eCol]
    refine cellFiberCount_congr (fun i p ↦ ?_) rfl
    ext c
    simp only [boxplus_apply, table4R_apply, eCol, Equiv.coe_fn_mk]
    have hmod : (p.1.val * 4 + p.2.val) % 4 = p.2.val := by omega
    congr 2; ext; exact hmod
  have hmul : cellFiberCount (fun (i : Fin 12) (p : Fin 3 × Fin 4) ↦
      boxplus table4C table4RBase i p.2) v =
      3 * cellFiberCount (boxplus table4C table4RBase) v := by
    rw [cellFiberCount_def, cellFiberCount_def]
    let eTot : {q : Fin 12 × (Fin 3 × Fin 4) //
        boxplus table4C table4RBase q.1 q.2.2 = v} ≃
        Fin 3 × {r : Fin 12 × Fin 4 // boxplus table4C table4RBase r.1 r.2 = v} :=
      { toFun := fun ⟨⟨i, ⟨t, r⟩⟩, hq⟩ ↦ (t, ⟨(i, r), hq⟩)
        invFun := fun ⟨t, ⟨⟨i, r⟩, hq⟩⟩ ↦ ⟨(i, (t, r)), hq⟩
        left_inv := fun ⟨⟨_, ⟨_, _⟩⟩, _⟩ ↦ rfl
        right_inv := fun ⟨_, ⟨⟨_, _⟩, _⟩⟩ ↦ rfl }
    rw [Nat.card_congr eTot, Nat.card_prod, Nat.card_fin]
  have hbase := isRowColFactorialDesign_table4Block.cellFiberCount_mul_pow v
  simp only [ZMod.card 2, Fintype.card_fin] at hbase ⊢
  rw [hpull, hmul]; omega

/-- `table5Design` is a binary row-column factorial design of strength `2` ($I_4(12, 12, 2, 2)$). -/
theorem isRCFD_table5Design : IsRCFD 2 table5Design := by
  have hrow : ∀ i : Fin 12, IsStrengthOA 2 (table5Design i) := fun i ↦ by
    fin_cases i <;>
      (refine isStrengthOA_two_zmod_two_of_lt (by decide) (by decide)
         fun c₁ c₂ hlt s₁ s₂ ↦ ?_;
       simp only [table5Design_apply, table4Perm_apply, table4R_apply];
       fin_cases c₁ <;> fin_cases c₂ <;>
         first | exact absurd hlt (by decide) | (revert s₁ s₂; decide))
  rw [table5Design_def] at hrow ⊢
  exact IsRowColFactorialDesign.isRCFD_rearrangeCols isRowColFactorialDesign_boxplus_table4
    (isStrengthOA_col_boxplus isStrengthOA_table4C table4R) hrow

/-- Existence of a binary row-column factorial design of type $I_4(12, 12, 2, 2)$. -/
theorem existsRCFD_four_twelve_twelve_two_two : ExistsRCFD 4 12 12 2 2 :=
  isRCFD_table5Design.existsRCFD_of_card_eq (by simp) (by simp) (ZMod.card 2)

/-! ### Construction of $I_6(12, 16, 2, 2)$ -/

namespace RowColFactorialDesign

/-- Explicit `12 × 6` binary orthogonal array `C` of strength `2` for $I_6(12, 16, 2, 2)$. -/
def appendix6C (i : Fin 12) : Fin 6 → ZMod 2 :=
  match i.val with
  | 0 => ![0, 0, 0, 0, 0, 0] | 1 => ![1, 1, 0, 1, 0, 1] | 2 => ![1, 1, 0, 0, 1, 0]
  | 3 => ![0, 0, 0, 0, 1, 1] | 4 => ![0, 0, 1, 1, 0, 0] | 5 => ![0, 1, 0, 1, 0, 1]
  | 6 => ![0, 1, 1, 1, 1, 0] | 7 => ![0, 1, 1, 0, 1, 1] | 8 => ![1, 1, 1, 0, 0, 0]
  | 9 => ![1, 0, 1, 0, 0, 1] | 10 => ![1, 0, 0, 1, 1, 0] | _ => ![1, 0, 1, 1, 1, 1]

lemma appendix6C_def : appendix6C = fun i ↦
    match i.val with
    | 0 => ![0, 0, 0, 0, 0, 0] | 1 => ![1, 1, 0, 1, 0, 1] | 2 => ![1, 1, 0, 0, 1, 0]
    | 3 => ![0, 0, 0, 0, 1, 1] | 4 => ![0, 0, 1, 1, 0, 0] | 5 => ![0, 1, 0, 1, 0, 1]
    | 6 => ![0, 1, 1, 1, 1, 0] | 7 => ![0, 1, 1, 0, 1, 1] | 8 => ![1, 1, 1, 0, 0, 0]
    | 9 => ![1, 0, 1, 0, 0, 1] | 10 => ![1, 0, 0, 1, 1, 0] | _ => ![1, 0, 1, 1, 1, 1] := by
  rfl

/-- Explicit `16 × 6` rowspace array `R` of `[I_4 | 0]` for $I_6(12, 16, 2, 2)$. -/
def appendix6R (j : Fin 16) : Fin 6 → ZMod 2 :=
  match j.val with
  | 0 => ![0, 0, 0, 0, 0, 0] | 1 => ![1, 0, 0, 0, 0, 0] | 2 => ![0, 1, 0, 0, 0, 0]
  | 3 => ![0, 0, 1, 0, 0, 0] | 4 => ![0, 0, 0, 1, 0, 0] | 5 => ![0, 0, 1, 1, 0, 0]
  | 6 => ![0, 1, 0, 1, 0, 0] | 7 => ![0, 1, 1, 0, 0, 0] | 8 => ![1, 0, 1, 0, 0, 0]
  | 9 => ![1, 0, 0, 1, 0, 0] | 10 => ![1, 1, 0, 0, 0, 0] | 11 => ![0, 1, 1, 1, 0, 0]
  | 12 => ![1, 0, 1, 1, 0, 0] | 13 => ![1, 1, 0, 1, 0, 0] | 14 => ![1, 1, 1, 0, 0, 0]
  | _ => ![1, 1, 1, 1, 0, 0]

lemma appendix6R_def : appendix6R = fun j ↦
    match j.val with
    | 0 => ![0, 0, 0, 0, 0, 0] | 1 => ![1, 0, 0, 0, 0, 0] | 2 => ![0, 1, 0, 0, 0, 0]
    | 3 => ![0, 0, 1, 0, 0, 0] | 4 => ![0, 0, 0, 1, 0, 0] | 5 => ![0, 0, 1, 1, 0, 0]
    | 6 => ![0, 1, 0, 1, 0, 0] | 7 => ![0, 1, 1, 0, 0, 0] | 8 => ![1, 0, 1, 0, 0, 0]
    | 9 => ![1, 0, 0, 1, 0, 0] | 10 => ![1, 1, 0, 0, 0, 0] | 11 => ![0, 1, 1, 1, 0, 0]
    | 12 => ![1, 0, 1, 1, 0, 0] | 13 => ![1, 1, 0, 1, 0, 0] | 14 => ![1, 1, 1, 0, 0, 0]
    | _ => ![1, 1, 1, 1, 0, 0] := by rfl

private def appendix6RawPerm (j : Fin 16) : Fin 12 → Fin 12 :=
  match j.val with
  | 0 => ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]
  | 1 => ![1, 0, 3, 2, 4, 6, 7, 5, 9, 8, 11, 10]
  | 2 => ![2, 3, 0, 1, 5, 7, 6, 4, 9, 11, 8, 10]
  | 3 => ![3, 2, 1, 0, 5, 4, 7, 6, 10, 8, 11, 9]
  | 4 => ![0, 1, 2, 3, 6, 7, 4, 5, 10, 11, 8, 9]
  | 5 => ![3, 2, 1, 0, 7, 6, 5, 4, 11, 9, 10, 8]
  | 6 => ![2, 3, 0, 1, 6, 4, 5, 7, 8, 10, 9, 11]
  | 7 => ![1, 0, 3, 2, 7, 5, 4, 6, 11, 10, 9, 8]
  | 8 => ![2, 3, 0, 1, 6, 4, 5, 7, 8, 10, 9, 11]
  | 9 => ![1, 0, 3, 2, 7, 5, 4, 6, 11, 10, 9, 8]
  | 10 => ![3, 2, 1, 0, 7, 6, 5, 4, 11, 9, 10, 8]
  | 11 => ![1, 0, 3, 2, 4, 6, 7, 5, 9, 8, 11, 10]
  | 12 => ![2, 3, 0, 1, 5, 7, 6, 4, 9, 11, 8, 10]
  | 13 => ![3, 2, 1, 0, 5, 4, 7, 6, 10, 8, 11, 9]
  | 14 => ![0, 1, 2, 3, 6, 7, 4, 5, 10, 11, 8, 9]
  | _ => ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]

private lemma appendix6RawPerm_left_inv (j : Fin 16) :
    ∀ x : Fin 12, invFin (appendix6RawPerm j) (appendix6RawPerm j x) = x := by
  fin_cases j <;> decide

private lemma appendix6RawPerm_right_inv (j : Fin 16) :
    ∀ y : Fin 12, appendix6RawPerm j (invFin (appendix6RawPerm j) y) = y := by
  fin_cases j <;> decide

/-- Column permutations rearranging `boxplus appendix6C appendix6R` into $I_6(12, 16, 2, 2)$. -/
def appendix6Perm (j : Fin 16) : Equiv.Perm (Fin 12) :=
  mkPermFin (appendix6RawPerm j) (appendix6RawPerm_left_inv j) (appendix6RawPerm_right_inv j)

/-- Action of `appendix6Perm j` on row index `i : Fin 12`. -/
@[simp, grind =] lemma appendix6Perm_apply (j : Fin 16) (i : Fin 12) :
    appendix6Perm j i =
      (match j.val with
       | 0 => ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]
       | 1 => ![1, 0, 3, 2, 4, 6, 7, 5, 9, 8, 11, 10]
       | 2 => ![2, 3, 0, 1, 5, 7, 6, 4, 9, 11, 8, 10]
       | 3 => ![3, 2, 1, 0, 5, 4, 7, 6, 10, 8, 11, 9]
       | 4 => ![0, 1, 2, 3, 6, 7, 4, 5, 10, 11, 8, 9]
       | 5 => ![3, 2, 1, 0, 7, 6, 5, 4, 11, 9, 10, 8]
       | 6 => ![2, 3, 0, 1, 6, 4, 5, 7, 8, 10, 9, 11]
       | 7 => ![1, 0, 3, 2, 7, 5, 4, 6, 11, 10, 9, 8]
       | 8 => ![2, 3, 0, 1, 6, 4, 5, 7, 8, 10, 9, 11]
       | 9 => ![1, 0, 3, 2, 7, 5, 4, 6, 11, 10, 9, 8]
       | 10 => ![3, 2, 1, 0, 7, 6, 5, 4, 11, 9, 10, 8]
       | 11 => ![1, 0, 3, 2, 4, 6, 7, 5, 9, 8, 11, 10]
       | 12 => ![2, 3, 0, 1, 5, 7, 6, 4, 9, 11, 8, 10]
       | 13 => ![3, 2, 1, 0, 5, 4, 7, 6, 10, 8, 11, 9]
       | 14 => ![0, 1, 2, 3, 6, 7, 4, 5, 10, 11, 8, 9]
       | _ => (![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11] : Fin 12 → Fin 12)) i := by rfl

/-- Rearranged `12 × 16` binary design of type $I_6(12, 16, 2, 2)$. -/
def appendix6Design : Fin 12 → Fin 16 → Fin 6 → ZMod 2 :=
  rearrangeCols (boxplus appendix6C appendix6R) appendix6Perm

lemma appendix6Design_def :
    appendix6Design = rearrangeCols (boxplus appendix6C appendix6R) appendix6Perm := by rfl

@[simp, grind =] lemma appendix6Design_apply (i : Fin 12) (j : Fin 16) (c : Fin 6) :
    appendix6Design i j c = appendix6C (appendix6Perm j i) c + appendix6R j c := by
  rw [appendix6Design_def, rearrangeCols_apply, boxplus_apply]

end RowColFactorialDesign

private lemma isStrengthOA_appendix6C : IsStrengthOA 2 appendix6C := by
  refine isStrengthOA_two_zmod_two_of_lt (by decide) (by decide) fun c₁ c₂ hlt s₁ s₂ ↦ ?_
  fin_cases c₁ <;> fin_cases c₂ <;> first | exact absurd hlt (by decide) | (revert s₁ s₂; decide)

private lemma isRowColFactorialDesign_boxplus_appendix6 :
    IsRowColFactorialDesign (boxplus appendix6C appendix6R) := by
  let f : Fin 16 → (Fin 4 → ZMod 2) := fun j r ↦ appendix6R j (Fin.castLE (by decide) r)
  have hf_bij : Function.Bijective f :=
    bijective_of_card_image_eq (by simp [ZMod.card 2]) (by decide)
  let e₄ : Fin 16 ≃ (Fin 4 → ZMod 2) := Equiv.ofBijective f hf_bij
  have hR_eq : ∀ (j : Fin 16) (c : Fin 6),
      appendix6R j c =
        (sysMatrix (by decide : 4 ≤ 6) (0 : Matrix (Fin 4) (Fin 2) (ZMod 2))).rowspaceEval
          (e₄ j) c := by
    intro j c
    rw [rowspaceEval_sysMatrix_zero_apply]
    change appendix6R j c = if hc : c.val < 4 then f j ⟨c.val, hc⟩ else 0
    dsimp only [f]
    fin_cases j <;> revert c <;> decide
  have hBox : boxplus appendix6C appendix6R = fun i j ↦
      boxplus (fun i' c' ↦ (Matrix.of appendix6C) i' c')
        (sysMatrix (by decide : 4 ≤ 6) (0 : Matrix (Fin 4) (Fin 2) (ZMod 2))).rowspaceEval
          i (e₄ j) := by
    ext i j c; rw [boxplus_apply, boxplus_apply, Matrix.of_apply, hR_eq j c]
  rw [hBox, isRowColFactorialDesign_comp_col_equiv _ e₄]
  have hiff := isRowColFactorialDesign_boxplus_sysMatrix_iff (Matrix.of appendix6C)
    (by decide : 4 ≤ 6) (0 : Matrix (Fin 4) (Fin 2) (ZMod 2))
  refine hiff.mpr ?_
  have hlast : (fun i (j : Fin 2) ↦
      (Matrix.of appendix6C * sysNullMatrix (by decide : 4 ≤ 6)
        (0 : Matrix (Fin 4) (Fin 2) (ZMod 2))) i j) =
      fun i (j : Fin 2) ↦ appendix6C i ⟨4 + j.val, by omega⟩ := by
    ext i j
    rw [mul_sysNullMatrix_zero_apply, Matrix.of_apply]
  change IsStrengthOA 2 (fun i (j : Fin 2) ↦
    (Matrix.of appendix6C * sysNullMatrix (by decide : 4 ≤ 6)
      (0 : Matrix (Fin 4) (Fin 2) (ZMod 2))) i j)
  rw [hlast]
  exact isStrengthOA_appendix6C.comp_col
    ⟨fun j : Fin 2 ↦ ⟨4 + j.val, by omega⟩, fun j₁ j₂ h ↦ by ext; simpa using Fin.mk.inj h⟩
    (by decide)

/-- `appendix6Design` is a binary row-column factorial design of strength `2`
($I_6(12, 16, 2, 2)$). -/
theorem isRCFD_appendix6Design : IsRCFD 2 appendix6Design := by
  have hrow : ∀ i : Fin 12, IsStrengthOA 2 (appendix6Design i) := fun i ↦ by
    fin_cases i <;>
      (refine isStrengthOA_two_zmod_two_of_lt (by decide) (by decide)
         fun c₁ c₂ hlt s₁ s₂ ↦ ?_;
       simp only [appendix6Design_apply, appendix6Perm_apply];
       fin_cases c₁ <;> fin_cases c₂ <;>
         first | exact absurd hlt (by decide) | (revert s₁ s₂; decide))
  rw [appendix6Design_def] at hrow ⊢
  exact IsRowColFactorialDesign.isRCFD_rearrangeCols isRowColFactorialDesign_boxplus_appendix6
    (isStrengthOA_col_boxplus isStrengthOA_appendix6C appendix6R) hrow

/-- Existence of a binary row-column factorial design of type $I_6(12, 16, 2, 2)$. -/
theorem existsRCFD_six_twelve_sixteen_two_two : ExistsRCFD 6 12 16 2 2 :=
  isRCFD_appendix6Design.existsRCFD_of_card_eq (by simp) (by simp) (ZMod.card 2)

/-- Combined existence of the three specific small-parameter binary designs $I_5(12, 8, 2, 2)$,
$I_6(12, 16, 2, 2)$, and $I_4(12, 12, 2, 2)$. -/
theorem existsRCFD_specifics :
    ExistsRCFD 5 12 8 2 2 ∧ ExistsRCFD 6 12 16 2 2 ∧ ExistsRCFD 4 12 12 2 2 :=
  ⟨existsRCFD_five_twelve_eight_two_two,
   existsRCFD_six_twelve_sixteen_two_two,
   existsRCFD_four_twelve_twelve_two_two⟩

end Papers.arxiv_2207_02397
