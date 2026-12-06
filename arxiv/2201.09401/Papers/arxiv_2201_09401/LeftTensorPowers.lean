module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Magnus Hellstrøm-Finnsen, "Hochschild
   Cohomology, Monoid Objects and Monoidal Categories", arXiv:2201.09401v1,
   https://arxiv.org/abs/2201.09401, DOI: https://doi.org/10.1007/s41980-020-00443-0. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.CategoryTheory.Monoidal.Mon
public import TauCeti.CategoryTheory.Monoidal.TensorPow.Basic

/-!
# Left-Associated Tensor Powers, Adjacent Multiplications, and Unit Insertions

For an object `M` in a monoidal category `C`, this module formalizes the left-associated `k`-fold
tensor power `leftTensorPow M k`, its comparison isomorphism with the right-associated tensor power
`TauCeti.tensorPow M k`, the left-factor-splitting isomorphism `splitLeftAssoc M n`, the adjacent
multiplication maps `leftMulFin M k r`, and the unit-insertion maps `insertUnitFin M k r`,
together with all monoidal coherence and simplicial-style identities needed downstream.

All declarations reside in `namespace Papers.arxiv_2201_09401`.

## Main declarations

* `Papers.arxiv_2201_09401.leftTensorPow`: left-associated `k`-fold tensor power of `M`.
* `Papers.arxiv_2201_09401.leftTensorPowIsoRight`: comparison isomorphism
  `leftTensorPow M n ≅ TauCeti.tensorPow M n`.
* `Papers.arxiv_2201_09401.rightTensorPow` and `Papers.arxiv_2201_09401.whiskerRightPow`:
  iterated right-tensoring and right-whiskering `(- ▷ M)^[m]`.
* `Papers.arxiv_2201_09401.splitLeftAssoc`: left-factor-splitting morphism
  `leftTensorPow M (n + 2) ⟶ M ⊗ leftTensorPow M (n + 1)` and its iterated associator form
  `splitLeftAssocIter`.
* `Papers.arxiv_2201_09401.leftMulFin`: adjacent multiplication maps on `leftTensorPow`.
* `Papers.arxiv_2201_09401.insertUnitFin`: unit-insertion maps on `leftTensorPow`.
* Simplicial and coherence identities: `leftMulFin_comp_leftMulFin`,
  `leftMulFin_zero_comp_splitLeftAssoc`, `leftMulFin_succ_comp_splitLeftAssoc`,
  `insertUnitFin_comp_insertUnitFin`, `insertUnitFin_comp_leftMulFin_of_le`,
  `insertUnitFin_comp_leftMulFin_self`, `insertUnitFin_comp_leftMulFin_succ`,
  `insertUnitFin_comp_leftMulFin_of_gt`, `insertUnitFin_zero_comp_splitLeftAssoc`,
  `insertUnitFin_succ_comp_splitLeftAssoc`, and
  `insertUnitFin_last_comp_whiskerRight_assoc`.

## Source correspondence

Source: `hochschild_bims_jul_rev_submission.tex`
(`arXiv:2201.09401v1`):
* Convention 2.4 (lines 1272–1279): `leftTensorPow`, `leftTensorPow_zero`,
  `leftTensorPow_one`, `leftTensorPow_succ_succ`, `leftTensorPow_add_one`,
  `leftTensorPowIsoRight`.
* Front-pair and inner-pair adjacent multiplication (lines 1298–1333, 1384–1402):
  `leftMulFin`, `leftMulFin_zero`, `leftMulFin_succ_castSucc`, `leftMulFin_succ_last`,
  `leftMulFin_succ_zero`, `leftMulFin_zero_eq_whiskerRightPow`,
  `leftMulFin_succ_eq_whiskerRightPow`.
* Left-factor splitting `\alpha^1_{M^{\otimes k}}` (lines 1335–1364): `rightTensorPow`,
  `whiskerRightPow`, `splitLeftAssoc`, `splitLeftAssoc_zero`, `splitLeftAssoc_succ`,
  `instIsIsoSplitLeftAssoc`, `splitLeftAssocIter`, `splitLeftAssoc_eq_splitLeftAssocIter`.
* Unit-insertion / codegeneracy maps (lines 1601–1643): `insertUnitFin`,
  `insertUnitFin_zero_zero`, `insertUnitFin_zero_one`, `insertUnitFin_succ_castSucc`,
  `insertUnitFin_succ_last`, `insertUnitFin_succ_zero`, `insertUnitFin_succ_last_castSucc`,
  `insertUnitFin_zero_eq_whiskerRightPow`, `insertUnitFin_inner_eq_whiskerRightPow`.
-/

public section

universe v u

namespace Papers.arxiv_2201_09401

open CategoryTheory CategoryTheory.MonoidalCategory MonObj
open scoped MonObj

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-! ### Left-associated tensor powers -/

/-- The left-associated `n`-fold tensor power of an object `M` in a monoidal category:
`leftTensorPow M 0 = 𝟙_ C`, `leftTensorPow M 1 = M`, and
`leftTensorPow M (n + 2) = leftTensorPow M (n + 1) ⊗ M`. -/
@[expose, nolint defsWithUnderscore] def leftTensorPow (M : C) : ℕ → C
  | 0 => 𝟙_ C
  | 1 => M
  | n + 2 => leftTensorPow M (n + 1) ⊗ M

@[simp]
theorem leftTensorPow_zero (M : C) : leftTensorPow M 0 = 𝟙_ C := rfl

@[simp]
theorem leftTensorPow_one (M : C) : leftTensorPow M 1 = M := rfl

@[simp]
theorem leftTensorPow_succ_succ (M : C) (n : ℕ) :
    leftTensorPow M (n + 2) = leftTensorPow M (n + 1) ⊗ M := rfl

/-- Alternative successor form `leftTensorPow M (n + 1 + 1) = leftTensorPow M (n + 1) ⊗ M`. -/
theorem leftTensorPow_add_one (M : C) (n : ℕ) :
    leftTensorPow M (n + 1 + 1) = leftTensorPow M (n + 1) ⊗ M := rfl

/-- Canonical isomorphism between the left-associated tensor power `leftTensorPow M n` and
the right-associated tensor power `TauCeti.tensorPow M n`. -/
@[expose, nolint defsWithUnderscore] def leftTensorPowIsoRight (M : C) :
    (n : ℕ) → leftTensorPow M n ≅ TauCeti.tensorPow M n
  | 0 => Iso.refl (𝟙_ C)
  | 1 => (ρ_ M).symm
  | n + 2 =>
      whiskerRightIso (leftTensorPowIsoRight M (n + 1)) M ≪≫
        TauCeti.tensorPowSuccIso M (n + 1)

@[simp]
theorem leftTensorPowIsoRight_zero (M : C) : leftTensorPowIsoRight M 0 = Iso.refl (𝟙_ C) := rfl

@[simp]
theorem leftTensorPowIsoRight_one (M : C) : leftTensorPowIsoRight M 1 = (ρ_ M).symm := rfl

@[simp]
theorem leftTensorPowIsoRight_succ_succ (M : C) (n : ℕ) :
    leftTensorPowIsoRight M (n + 2) =
      whiskerRightIso (leftTensorPowIsoRight M (n + 1)) M ≪≫
        TauCeti.tensorPowSuccIso M (n + 1) := rfl

/-! ### Iterated right-whiskering and left-factor splitting -/

/-- Tail-recursive `m`-fold right-tensoring of `X` by `M`:
`rightTensorPow M X 0 = X` and `rightTensorPow M X (m + 1) = rightTensorPow M (X ⊗ M) m`. -/
@[expose, nolint defsWithUnderscore] def rightTensorPow (M X : C) : ℕ → C
  | 0 => X
  | m + 1 => rightTensorPow M (X ⊗ M) m

@[simp]
theorem rightTensorPow_zero (M X : C) : rightTensorPow M X 0 = X :=
  rfl

@[simp]
theorem rightTensorPow_succ (M X : C) (m : ℕ) :
    rightTensorPow M X (m + 1) = rightTensorPow M (X ⊗ M) m :=
  rfl

/-- Appending `M` on the outside commutes with `rightTensorPow`. -/
theorem rightTensorPow_tensor_right (M X : C) (m : ℕ) :
    rightTensorPow M X m ⊗ M = rightTensorPow M X (m + 1) := by
  induction m generalizing X with
  | zero => rfl
  | succ m ih => exact ih (X ⊗ M)

/-- Relating `rightTensorPow` on `leftTensorPow M (a + 1)` to `leftTensorPow M n`. -/
theorem rightTensorPow_leftTensorPow (M : C) {a m n : ℕ} (h : a + m + 1 = n) :
    rightTensorPow M (leftTensorPow M (a + 1)) m = leftTensorPow M n := by
  induction m generalizing a with
  | zero =>
    subst h
    rfl
  | succ m ih =>
    simpa [rightTensorPow_succ] using ih (a := a + 1) (by omega)

/-- Tail-recursive `m`-fold right-whiskering of a morphism `f : X ⟶ Y` by `M`:
`whiskerRightPow M f 0 = f` and `whiskerRightPow M f (m + 1) = whiskerRightPow M (f ▷ M) m`. -/
@[expose, nolint defsWithUnderscore] def whiskerRightPow (M : C) :
    {X Y : C} → (X ⟶ Y) → (m : ℕ) → (rightTensorPow M X m ⟶ rightTensorPow M Y m)
  | _, _, f, 0 => f
  | _, _, f, m + 1 => whiskerRightPow M (f ▷ M) m

@[simp]
theorem whiskerRightPow_zero (M : C) {X Y : C} (f : X ⟶ Y) :
    whiskerRightPow M f 0 = f :=
  rfl

@[simp]
theorem whiskerRightPow_succ (M : C) {X Y : C} (f : X ⟶ Y) (m : ℕ) :
    whiskerRightPow M f (m + 1) = whiskerRightPow M (f ▷ M) m :=
  rfl

@[simp]
theorem whiskerRightPow_id (M X : C) (m : ℕ) :
    whiskerRightPow M (𝟙 X) m = 𝟙 (rightTensorPow M X m) := by
  induction m generalizing X with
  | zero => rfl
  | succ m ih => simp [ih]

@[simp, reassoc]
theorem whiskerRightPow_comp (M : C) {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) (m : ℕ) :
    whiskerRightPow M (f ≫ g) m = whiskerRightPow M f m ≫ whiskerRightPow M g m := by
  induction m generalizing X Y Z with
  | zero => rfl
  | succ m ih => simp [ih]

/-- Iterated right-whiskering of an isomorphism is an isomorphism. -/
instance instIsIsoWhiskerRightPow (M : C) {X Y : C} (f : X ⟶ Y) [IsIso f] (m : ℕ) :
    IsIso (whiskerRightPow M f m) := by
  induction m generalizing X Y with
  | zero => simpa using ‹IsIso f›
  | succ m ih =>
    simp only [whiskerRightPow_succ]
    exact ih (f ▷ M)

omit [MonoidalCategory C] in
private lemma eq_eqToHom_comp_eqToHom {A B : C} (f g : A ⟶ B)
    (p₁ : A = A) (p₂ : B = B) (hfg : f = g) :
    f = eqToHom p₁ ≫ g ≫ eqToHom p₂ := by
  rw [eqToHom_refl, eqToHom_refl, Category.comp_id, Category.id_comp, hfg]

omit [MonoidalCategory C] in
private lemma comp_eqToHom_eq_eqToHom_comp {A B : C} (f : A ⟶ B)
    (p₁ : A = A) (p₂ : B = B) :
    f ≫ eqToHom p₂ = eqToHom p₁ ≫ f := by
  rw [eqToHom_refl, eqToHom_refl, Category.comp_id, Category.id_comp]

/-- Pulls one outer `(- ▷ M)` into `whiskerRightPow` up to `eqToHom`. -/
@[reassoc]
theorem whiskerRightPow_whiskerRight (M : C) {X Y : C} (f : X ⟶ Y) (m : ℕ) :
    whiskerRightPow M f m ▷ M ≫ eqToHom (rightTensorPow_tensor_right M Y m) =
      eqToHom (rightTensorPow_tensor_right M X m) ≫ whiskerRightPow M f (m + 1) := by
  induction m generalizing X Y with
  | zero => exact comp_eqToHom_eq_eqToHom_comp (f ▷ M) _ _
  | succ m ih =>
    simpa [rightTensorPow_succ, whiskerRightPow_succ] using ih (f ▷ M)

private lemma whiskerRight_eqToHom_whiskerRightPow {X Y A B : C} (M : C) (f : X ⟶ Y) (m : ℕ)
    (hX : rightTensorPow M X m = A) (hY : rightTensorPow M Y m = B)
    (hX' : rightTensorPow M X (m + 1) = A ⊗ M)
    (hY' : rightTensorPow M Y (m + 1) = B ⊗ M) :
    (eqToHom hX.symm ≫ whiskerRightPow M f m ≫ eqToHom hY) ▷ M =
      eqToHom hX'.symm ≫ whiskerRightPow M f (m + 1) ≫ eqToHom hY' := by
  have h1 : eqToHom hX.symm ▷ M ≫ eqToHom (rightTensorPow_tensor_right M X m) =
      eqToHom hX'.symm := by rw [eqToHom_whiskerRight, eqToHom_trans]
  have h2 : eqToHom (rightTensorPow_tensor_right M Y m).symm ≫ eqToHom hY ▷ M =
      eqToHom hY' := by rw [eqToHom_whiskerRight, eqToHom_trans]
  have hmid : whiskerRightPow M f m ▷ M = eqToHom (rightTensorPow_tensor_right M X m) ≫
      whiskerRightPow M f (m + 1) ≫ eqToHom (rightTensorPow_tensor_right M Y m).symm := by
    rw [← whiskerRightPow_whiskerRight_assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
  rw [comp_whiskerRight, comp_whiskerRight, hmid, Category.assoc, Category.assoc,
    ← Category.assoc (eqToHom hX.symm ▷ M), h1, h2]

/-- Left-factor-splitting morphism `leftTensorPow M (n + 2) ⟶ M ⊗ leftTensorPow M (n + 1)`,
corresponding to `\alpha^1_{M^{\otimes (n + 2)}}`. -/
@[expose, nolint defsWithUnderscore] def splitLeftAssoc (M : C) :
    (n : ℕ) → leftTensorPow M (n + 2) ⟶ M ⊗ leftTensorPow M (n + 1)
  | 0 => 𝟙 (M ⊗ M)
  | n + 1 => (splitLeftAssoc M n ▷ M) ≫ (α_ M (leftTensorPow M (n + 1)) M).hom

@[simp]
theorem splitLeftAssoc_zero (M : C) :
    splitLeftAssoc M 0 = 𝟙 (M ⊗ M) :=
  rfl

@[simp]
theorem splitLeftAssoc_succ (M : C) (n : ℕ) :
    splitLeftAssoc M (n + 1) =
      (splitLeftAssoc M n ▷ M) ≫ (α_ M (leftTensorPow M (n + 1)) M).hom :=
  rfl

/-- `splitLeftAssoc M n` is an isomorphism for every `n`. -/
instance instIsIsoSplitLeftAssoc (M : C) (n : ℕ) : IsIso (splitLeftAssoc M n) := by
  induction n with
  | zero =>
    rw [splitLeftAssoc_zero]
    exact IsIso.id (M ⊗ M)
  | succ n ih =>
    rw [splitLeftAssoc_succ]
    exact @IsIso.comp_isIso _ _ _ _ _ _ _ (@whiskerRight_isIso _ _ _ _ _ _ M ih)
      (Iso.isIso_hom _)

/-- Iterated associator composition defining `\alpha^1` inside `m` outer `(- ▷ M)` whiskerings. -/
@[expose, nolint defsWithUnderscore] def splitLeftAssocIter (M : C) : (n m : ℕ) →
    rightTensorPow M (leftTensorPow M (n + 2)) m ⟶
      rightTensorPow M (M ⊗ leftTensorPow M (n + 1)) m
  | 0, m => 𝟙 (rightTensorPow M (leftTensorPow M 2) m)
  | n + 1, m =>
      splitLeftAssocIter M n (m + 1) ≫
        whiskerRightPow M (α_ M (leftTensorPow M (n + 1)) M).hom m

@[simp]
theorem splitLeftAssocIter_zero (M : C) (m : ℕ) :
    splitLeftAssocIter M 0 m = 𝟙 (rightTensorPow M (M ⊗ M) m) :=
  rfl

@[simp]
theorem splitLeftAssocIter_succ (M : C) (n m : ℕ) :
    splitLeftAssocIter M (n + 1) m =
      splitLeftAssocIter M n (m + 1) ≫
        whiskerRightPow M (α_ M (leftTensorPow M (n + 1)) M).hom m :=
  rfl

/-- `splitLeftAssocIter M n m` equals `whiskerRightPow M (splitLeftAssoc M n) m`. -/
theorem splitLeftAssocIter_eq (M : C) (n m : ℕ) :
    splitLeftAssocIter M n m = whiskerRightPow M (splitLeftAssoc M n) m := by
  induction n generalizing m with
  | zero => simp
  | succ n ih =>
    rw [splitLeftAssocIter_succ, ih (m + 1), whiskerRightPow_succ]
    exact (whiskerRightPow_comp M (splitLeftAssoc M n ▷ M)
      (α_ M (leftTensorPow M (n + 1)) M).hom m).symm

/-- `splitLeftAssoc M n` equals the explicit iterated composition of whiskered associators. -/
theorem splitLeftAssoc_eq_splitLeftAssocIter (M : C) (n : ℕ) :
    splitLeftAssoc M n = splitLeftAssocIter M n 0 :=
  (splitLeftAssocIter_eq M n 0).symm

/-! ### Adjacent multiplication and unit-insertion maps -/

/-- Multiplying the `(r + 1)`-th and `(r + 2)`-th factors of `leftTensorPow M (k + 2)`. -/
@[expose, nolint defsWithUnderscore] def leftMulFin (M : C) [MonObj M] :
    (k : ℕ) → Fin (k + 1) → (leftTensorPow M (k + 2) ⟶ leftTensorPow M (k + 1))
  | 0, _ => μ[M]
  | k + 1, r =>
      Fin.lastCases
        ((α_ (leftTensorPow M (k + 1)) M M).hom ≫ (leftTensorPow M (k + 1) ◁ μ[M]))
        (fun i ↦ leftMulFin M k i ▷ M) r

@[simp]
theorem leftMulFin_zero (M : C) [MonObj M] (r : Fin 1) :
    leftMulFin M 0 r = μ[M] :=
  rfl

@[simp]
theorem leftMulFin_succ_castSucc (M : C) [MonObj M] (k : ℕ) (i : Fin (k + 1)) :
    leftMulFin M (k + 1) i.castSucc = leftMulFin M k i ▷ M :=
  Fin.lastCases_castSucc i

@[simp]
theorem leftMulFin_succ_last (M : C) [MonObj M] (k : ℕ) :
    leftMulFin M (k + 1) (Fin.last (k + 1)) =
      (α_ (leftTensorPow M (k + 1)) M M).hom ≫ (leftTensorPow M (k + 1) ◁ μ[M]) :=
  Fin.lastCases_last

@[simp]
theorem leftMulFin_succ_zero (M : C) [MonObj M] (k : ℕ) :
    leftMulFin M (k + 1) 0 = leftMulFin M k 0 ▷ M :=
  leftMulFin_succ_castSucc M k 0

/-- Front-pair multiplication `leftMulFin M k 0` equals the `k`-fold right-whiskering of `μ[M]`
up to `eqToHom`. -/
theorem leftMulFin_zero_eq_whiskerRightPow (M : C) [MonObj M] (k : ℕ) :
    leftMulFin M k 0 =
      eqToHom (rightTensorPow_leftTensorPow M (a := 1) (m := k) (n := k + 2) (by omega)).symm ≫
        whiskerRightPow M μ[M] k ≫
        eqToHom (rightTensorPow_leftTensorPow M (a := 0) (m := k) (n := k + 1) (by omega)) := by
  induction k with
  | zero => exact eq_eqToHom_comp_eqToHom _ _ _ _ rfl
  | succ k ih =>
    rw [leftMulFin_succ_zero, ih]
    exact whiskerRight_eqToHom_whiskerRightPow M μ[M] k
      (rightTensorPow_leftTensorPow M (a := 1) (m := k) (n := k + 2) (by omega))
      (rightTensorPow_leftTensorPow M (a := 0) (m := k) (n := k + 1) (by omega))
      (rightTensorPow_leftTensorPow M (a := 1) (m := k + 1) (n := k + 3) (by omega))
      (rightTensorPow_leftTensorPow M (a := 0) (m := k + 1) (n := k + 2) (by omega))

/-- Inner-pair multiplication `leftMulFin M (i + m + 1) ⟨i + 1, ...⟩` equals the `m`-fold
right-whiskering of `(α_ (leftTensorPow M (i + 1)) M M).hom ≫ (leftTensorPow M (i + 1) ◁ μ[M])`
up to `eqToHom`. -/
theorem leftMulFin_succ_eq_whiskerRightPow (M : C) [MonObj M] (i m : ℕ) :
    leftMulFin M (i + m + 1) ⟨i + 1, by omega⟩ =
      eqToHom (rightTensorPow_leftTensorPow M (a := i + 2) (m := m) (n := i + m + 3)
        (by omega)).symm ≫
        whiskerRightPow M
          ((α_ (leftTensorPow M (i + 1)) M M).hom ≫ (leftTensorPow M (i + 1) ◁ μ[M])) m ≫
        eqToHom (rightTensorPow_leftTensorPow M (a := i + 1) (m := m) (n := i + m + 2)
          (by omega)) := by
  induction m with
  | zero =>
    have hidx : (⟨i + 1, by omega⟩ : Fin (i + 0 + 1 + 1)) = Fin.last (i + 1) := by
      ext; simp
    simp only [Nat.add_zero] at hidx ⊢
    exact eq_eqToHom_comp_eqToHom _ _ _ _ (by rw [hidx, leftMulFin_succ_last]; rfl)
  | succ m ih =>
    have hcast : (⟨i + 1, by omega⟩ : Fin (i + (m + 1) + 2)) =
        (⟨i + 1, by omega⟩ : Fin (i + m + 2)).castSucc := by
      ext; rfl
    have hstep : leftMulFin M (i + (m + 1) + 1) (⟨i + 1, by omega⟩ : Fin (i + (m + 1) + 2)) =
        leftMulFin M (i + m + 1) ⟨i + 1, by omega⟩ ▷ M := by
      rw [hcast]
      exact leftMulFin_succ_castSucc M (i + m + 1) ⟨i + 1, by omega⟩
    rw [hstep, ih]
    exact whiskerRight_eqToHom_whiskerRightPow M _ m
      (rightTensorPow_leftTensorPow M (a := i + 2) (m := m) (n := i + m + 3) (by omega))
      (rightTensorPow_leftTensorPow M (a := i + 1) (m := m) (n := i + m + 2) (by omega))
      (rightTensorPow_leftTensorPow M (a := i + 2) (m := m + 1) (n := i + (m + 1) + 3) (by omega))
      (rightTensorPow_leftTensorPow M (a := i + 1) (m := m + 1) (n := i + (m + 1) + 2) (by omega))

/-- Inserting the monoidal unit `η[M]` at slot `r : Fin (k + 2)` in `leftTensorPow M (k + 1)`. -/
@[expose, nolint defsWithUnderscore] def insertUnitFin (M : C) [MonObj M] :
    (k : ℕ) → Fin (k + 2) → (leftTensorPow M (k + 1) ⟶ leftTensorPow M (k + 2))
  | 0, r =>
      Fin.lastCases ((ρ_ M).inv ≫ (M ◁ η[M])) (fun _ ↦ (λ_ M).inv ≫ (η[M] ▷ M)) r
  | k + 1, r =>
      Fin.lastCases
        ((leftTensorPow M (k + 1) ◁ ((ρ_ M).inv ≫ (M ◁ η[M]))) ≫
          (α_ (leftTensorPow M (k + 1)) M M).inv)
        (fun i ↦ insertUnitFin M k i ▷ M) r

@[simp]
theorem insertUnitFin_zero_zero (M : C) [MonObj M] :
    insertUnitFin M 0 0 = (λ_ M).inv ≫ (η[M] ▷ M) :=
  rfl

@[simp]
theorem insertUnitFin_zero_one (M : C) [MonObj M] :
    insertUnitFin M 0 1 = (ρ_ M).inv ≫ (M ◁ η[M]) :=
  rfl

@[simp]
theorem insertUnitFin_succ_castSucc (M : C) [MonObj M] (k : ℕ) (i : Fin (k + 2)) :
    insertUnitFin M (k + 1) i.castSucc = insertUnitFin M k i ▷ M :=
  Fin.lastCases_castSucc i

@[simp]
theorem insertUnitFin_succ_last (M : C) [MonObj M] (k : ℕ) :
    insertUnitFin M (k + 1) (Fin.last (k + 2)) =
      (leftTensorPow M (k + 1) ◁ ((ρ_ M).inv ≫ (M ◁ η[M]))) ≫
        (α_ (leftTensorPow M (k + 1)) M M).inv :=
  Fin.lastCases_last

@[simp]
theorem insertUnitFin_succ_zero (M : C) [MonObj M] (k : ℕ) :
    insertUnitFin M (k + 1) 0 = insertUnitFin M k 0 ▷ M :=
  insertUnitFin_succ_castSucc M k 0

/-- Inserting at the last slot simplifies directly to right-unitor inversion followed by
left-whiskered unit insertion. -/
theorem insertUnitFin_last (M : C) [MonObj M] (k : ℕ) :
    insertUnitFin M k (Fin.last (k + 1)) =
      (ρ_ (leftTensorPow M (k + 1))).inv ≫ (leftTensorPow M (k + 1) ◁ η[M]) := by
  cases k with
  | zero => rfl
  | succ k =>
    rw [insertUnitFin_succ_last]
    change (leftTensorPow M (k + 1) ◁ ((ρ_ M).inv ≫ (M ◁ η[M]))) ≫
        (α_ (leftTensorPow M (k + 1)) M M).inv =
      (ρ_ (leftTensorPow M (k + 1) ⊗ M)).inv ≫ ((leftTensorPow M (k + 1) ⊗ M) ◁ η[M])
    monoidal

/-- One step before the last slot agrees with the left-unitor unit-insertion formula. -/
theorem insertUnitFin_succ_last_castSucc (M : C) [MonObj M] (k : ℕ) :
    insertUnitFin M (k + 1) (Fin.last (k + 1)).castSucc =
      (leftTensorPow M (k + 1) ◁ ((λ_ M).inv ≫ (η[M] ▷ M))) ≫
        (α_ (leftTensorPow M (k + 1)) M M).inv := by
  rw [insertUnitFin_succ_castSucc, insertUnitFin_last]
  monoidal

/-- Front unit insertion `insertUnitFin M k 0` equals the `k`-fold right-whiskering of
`(λ_ M).inv ≫ (η[M] ▷ M)` up to `eqToHom`. -/
theorem insertUnitFin_zero_eq_whiskerRightPow (M : C) [MonObj M] (k : ℕ) :
    insertUnitFin M k 0 =
      eqToHom (rightTensorPow_leftTensorPow M (a := 0) (m := k) (n := k + 1) (by omega)).symm ≫
        whiskerRightPow M ((λ_ M).inv ≫ (η[M] ▷ M)) k ≫
        eqToHom (rightTensorPow_leftTensorPow M (a := 1) (m := k) (n := k + 2) (by omega)) := by
  induction k with
  | zero => exact eq_eqToHom_comp_eqToHom _ _ _ _ rfl
  | succ k ih =>
    rw [insertUnitFin_succ_zero, ih]
    exact whiskerRight_eqToHom_whiskerRightPow M _ k
      (rightTensorPow_leftTensorPow M (a := 0) (m := k) (n := k + 1) (by omega))
      (rightTensorPow_leftTensorPow M (a := 1) (m := k) (n := k + 2) (by omega))
      (rightTensorPow_leftTensorPow M (a := 0) (m := k + 1) (n := k + 2) (by omega))
      (rightTensorPow_leftTensorPow M (a := 1) (m := k + 1) (n := k + 3) (by omega))

/-- Inner unit insertion `insertUnitFin M (i + m + 1) ⟨i + 1, ...⟩` equals the `m`-fold
right-whiskering of the paper's `λ_M⁻¹` intermediate formula up to `eqToHom`. -/
theorem insertUnitFin_inner_eq_whiskerRightPow (M : C) [MonObj M] (i m : ℕ) :
    insertUnitFin M (i + m + 1) ⟨i + 1, by omega⟩ =
      eqToHom (rightTensorPow_leftTensorPow M (a := i + 1) (m := m) (n := i + m + 2)
        (by omega)).symm ≫
        whiskerRightPow M
          ((leftTensorPow M (i + 1) ◁ ((λ_ M).inv ≫ (η[M] ▷ M))) ≫
            (α_ (leftTensorPow M (i + 1)) M M).inv) m ≫
        eqToHom (rightTensorPow_leftTensorPow M (a := i + 2) (m := m) (n := i + m + 3)
          (by omega)) := by
  induction m with
  | zero =>
    have hidx : (⟨i + 1, by omega⟩ : Fin (i + 0 + 1 + 2)) = (Fin.last (i + 1)).castSucc := by
      ext; simp
    simp only [Nat.add_zero] at hidx ⊢
    exact eq_eqToHom_comp_eqToHom _ _ _ _ (by rw [hidx, insertUnitFin_succ_last_castSucc]; rfl)
  | succ m ih =>
    have hcast : (⟨i + 1, by omega⟩ : Fin (i + (m + 1) + 3)) =
        (⟨i + 1, by omega⟩ : Fin (i + m + 3)).castSucc := by
      ext; rfl
    have hstep : insertUnitFin M (i + (m + 1) + 1) (⟨i + 1, by omega⟩ : Fin (i + (m + 1) + 3)) =
        insertUnitFin M (i + m + 1) ⟨i + 1, by omega⟩ ▷ M := by
      rw [hcast]
      exact insertUnitFin_succ_castSucc M (i + m + 1) ⟨i + 1, by omega⟩
    rw [hstep, ih]
    exact whiskerRight_eqToHom_whiskerRightPow M _ m
      (rightTensorPow_leftTensorPow M (a := i + 1) (m := m) (n := i + m + 2) (by omega))
      (rightTensorPow_leftTensorPow M (a := i + 2) (m := m) (n := i + m + 3) (by omega))
      (rightTensorPow_leftTensorPow M (a := i + 1) (m := m + 1) (n := i + (m + 1) + 2) (by omega))
      (rightTensorPow_leftTensorPow M (a := i + 2) (m := m + 1) (n := i + (m + 1) + 3) (by omega))

/-! ### Monoidal coherence and simplicial-style identities -/

omit [Category.{v} C] [MonoidalCategory C] in
private lemma fin_eq_last_or_castSucc {n : ℕ} (i : Fin (n + 1)) :
    i = Fin.last n ∨ ∃ j : Fin n, i = j.castSucc := by
  by_cases h : (i : ℕ) = n
  · exact Or.inl (Fin.ext h)
  · exact Or.inr ⟨⟨i, Nat.lt_of_le_of_ne (Nat.lt_succ_iff.1 i.isLt) h⟩, rfl⟩

private lemma whiskerRight_comp_step {A B D : C} (M : C)
    (f₁ : A ⊗ M ⟶ B ⊗ M) (g₁ : B ⊗ M ⟶ D ⊗ M) (f₂ : A ⟶ B) (g₂ : B ⟶ D)
    (hf : f₁ = f₂ ▷ M) (hg : g₁ = g₂ ▷ M) :
    f₁ ≫ g₁ = (f₂ ≫ g₂) ▷ M := by
  rw [hf, hg, ← comp_whiskerRight]

private lemma whiskerRight_comm_step {A B D E : C} (M : C)
    (f₁ : A ⊗ M ⟶ B ⊗ M) (g₁ : B ⊗ M ⟶ E ⊗ M)
    (f₂ : A ⊗ M ⟶ D ⊗ M) (g₂ : D ⊗ M ⟶ E ⊗ M)
    (f₁' : A ⟶ B) (g₁' : B ⟶ E) (f₂' : A ⟶ D) (g₂' : D ⟶ E)
    (hf₁ : f₁ = f₁' ▷ M) (hg₁ : g₁ = g₁' ▷ M)
    (hf₂ : f₂ = f₂' ▷ M) (hg₂ : g₂ = g₂' ▷ M)
    (hih : f₁' ≫ g₁' = f₂' ≫ g₂') :
    f₁ ≫ g₁ = f₂ ≫ g₂ := by
  rw [hf₁, hg₁, hf₂, hg₂, ← comp_whiskerRight, hih, comp_whiskerRight]

private lemma splitLeftAssoc_whiskerRight_step {W X Y Z : C} (M : C)
    {f₁ : Z ⊗ M ⟶ Y ⊗ M} {g₁ : Z ⟶ Y} (hf₁ : f₁ = g₁ ▷ M)
    {s₂ : Z ⊗ M ⟶ M ⊗ (X ⊗ M)} {s₁ : Z ⟶ M ⊗ X} (hs₂ : s₂ = (s₁ ▷ M) ≫ (α_ M X M).hom)
    {s₁' : Y ⊗ M ⟶ M ⊗ (W ⊗ M)} {s₀ : Y ⟶ M ⊗ W} (hs₁' : s₁' = (s₀ ▷ M) ≫ (α_ M W M).hom)
    {f₀ : X ⊗ M ⟶ W ⊗ M} {g₀ : X ⟶ W} (hf₀ : f₀ = g₀ ▷ M)
    (hih : g₁ ≫ s₀ = s₁ ≫ (M ◁ g₀)) :
    f₁ ≫ s₁' = s₂ ≫ (M ◁ f₀) := by
  rw [hf₁, hs₂, hs₁', hf₀, ← comp_whiskerRight_assoc, hih, comp_whiskerRight_assoc,
    Category.assoc, associator_naturality_middle]

private lemma insertUnit_zero_zero_comm (M : C) [MonObj M] :
    ((λ_ M).inv ≫ (η[M] ▷ M)) ≫ (((λ_ M).inv ≫ (η[M] ▷ M)) ▷ M) =
      ((λ_ M).inv ≫ (η[M] ▷ M)) ≫ (((ρ_ M).inv ≫ (M ◁ η[M])) ▷ M) := by
  simp only [comp_whiskerRight, Category.assoc]
  congr 1
  rw [← comp_whiskerRight_assoc η[M] (λ_ M).inv, leftUnitor_inv_naturality,
    ← comp_whiskerRight_assoc η[M] (ρ_ M).inv, rightUnitor_inv_naturality, unitors_inv_equal,
    comp_whiskerRight_assoc, comp_whiskerRight_assoc]
  congr 1
  rw [← comp_whiskerRight, ← comp_whiskerRight, whisker_exchange]

private lemma insertUnit_zero_one_comm (M : C) [MonObj M] :
    ((ρ_ M).inv ≫ (M ◁ η[M])) ≫ (((λ_ M).inv ≫ (η[M] ▷ M)) ▷ M) =
      ((λ_ M).inv ≫ (η[M] ▷ M)) ≫ (M ◁ ((ρ_ M).inv ≫ (M ◁ η[M]))) ≫ (α_ M M M).inv := by
  have hp : (ρ_ M).inv ≫ (λ_ (M ⊗ 𝟙_ C)).inv ≫ (α_ (𝟙_ C) M (𝟙_ C)).inv =
      (λ_ M).inv ≫ (ρ_ (𝟙_ C ⊗ M)).inv := by
    rw [← leftUnitor_inv_whiskerRight, ← rightUnitor_inv_naturality]
  rw [comp_whiskerRight, leftUnitor_inv_whiskerRight, Category.assoc, Category.assoc,
    leftUnitor_inv_naturality_assoc, associator_inv_naturality_right_assoc, whisker_exchange]
  simp only [Category.assoc]
  rw [← Category.assoc (λ_ (M ⊗ 𝟙_ C)).inv, ← Category.assoc (ρ_ M).inv, hp, whiskerLeft_comp,
    Category.assoc, Category.assoc, associator_inv_naturality_right,
    whiskerLeft_rightUnitor_inv_assoc, ← rightUnitor_inv_naturality_assoc, Iso.hom_inv_id_assoc]

private lemma insertUnit_last_comp_whiskerRight (M : C) [MonObj M] :
    ((ρ_ M).inv ≫ (M ◁ η[M])) ≫ (((ρ_ M).inv ≫ (M ◁ η[M])) ▷ M) =
      ((ρ_ M).inv ≫ (M ◁ η[M])) ≫ (M ◁ ((ρ_ M).inv ≫ (M ◁ η[M]))) ≫ (α_ M M M).inv := by
  have h1 : (M ◁ η[M]) ≫ ((ρ_ M).inv ▷ M) = (M ◁ (λ_ (𝟙_ C)).inv) ≫
      (M ◁ (𝟙_ C ◁ η[M])) ≫ (α_ M (𝟙_ C) M).inv := by
    rw [← triangle_assoc_comp_left_inv, ← whiskerLeft_comp_assoc, leftUnitor_inv_naturality,
      whiskerLeft_comp, Category.assoc]
  have h2 : (M ◁ η[M]) ≫ (M ◁ (ρ_ M).inv) = (M ◁ (ρ_ (𝟙_ C)).inv) ≫ (M ◁ (η[M] ▷ 𝟙_ C)) := by
    rw [← whiskerLeft_comp, ← whiskerLeft_comp, rightUnitor_inv_naturality]
  have h3 : (M ◁ (𝟙_ C ◁ η[M])) ≫ (α_ M (𝟙_ C) M).inv ≫ ((M ◁ η[M]) ▷ M) =
      (M ◁ (η[M] ▷ 𝟙_ C)) ≫ (M ◁ (M ◁ η[M])) ≫ (α_ M M M).inv := by
    rw [← associator_inv_naturality_middle, ← whiskerLeft_comp_assoc,
      ← whiskerLeft_comp_assoc, whisker_exchange, whiskerLeft_comp, Category.assoc]
  rw [comp_whiskerRight, Category.assoc, ← Category.assoc (M ◁ η[M]), h1, Category.assoc,
    Category.assoc, Category.assoc, h3, unitors_inv_equal, ← Category.assoc (M ◁ (ρ_ (𝟙_ C)).inv),
    ← h2]
  simp only [whiskerLeft_comp, Category.assoc]

private lemma insertUnit_last_comp_mul_self (M : C) [MonObj M] :
    (M ◁ ((ρ_ M).inv ≫ (M ◁ η[M]))) ≫ (α_ M M M).inv ≫ (μ[M] ▷ M) =
      μ[M] ≫ (ρ_ M).inv ≫ (M ◁ η[M]) := by
  rw [whiskerLeft_comp, Category.assoc, associator_inv_naturality_right_assoc,
    whisker_exchange, ← rightUnitor_tensor_inv_assoc, rightUnitor_inv_naturality_assoc]

private lemma mul_last_self (M : C) [MonObj M] (X : C) :
    (((α_ X M M).hom ≫ (X ◁ μ[M])) ▷ M) ≫ (α_ X M M).hom ≫ (X ◁ μ[M]) =
      ((α_ (X ⊗ M) M M).hom ≫ ((X ⊗ M) ◁ μ[M])) ≫ (α_ X M M).hom ≫ (X ◁ μ[M]) := by
  have hp : (α_ X M M).hom ▷ M ≫ (α_ X (M ⊗ M) M).hom ≫ X ◁ (α_ M M M).hom =
      (α_ (X ⊗ M) M M).hom ≫ (α_ X M (M ⊗ M)).hom := by monoidal
  rw [comp_whiskerRight_assoc, whisker_assoc_assoc, Iso.inv_hom_id_assoc, ← whiskerLeft_comp,
    MonObj.mul_assoc, whiskerLeft_comp, whiskerLeft_comp]
  simp only [Category.assoc]
  rw [← Category.assoc _ (X ◁ (α_ M M M).hom), ← Category.assoc ((α_ X M M).hom ▷ M), hp,
    Category.assoc, ← associator_naturality_right_assoc]

private lemma whiskerRight_mul_last_comm (M : C) [MonObj M] {X Y : C} (f : X ⟶ Y) :
    ((f ▷ M) ▷ M) ≫ (α_ Y M M).hom ≫ (Y ◁ μ[M]) =
      ((α_ X M M).hom ≫ (X ◁ μ[M])) ≫ (f ▷ M) := by
  rw [Category.assoc, associator_naturality_left_assoc, whisker_exchange]

private lemma insertUnit_last_whiskerRight_comm (M : C) [MonObj M] {X Y : C} (f : X ⟶ Y) :
    ((X ◁ ((ρ_ M).inv ≫ (M ◁ η[M]))) ≫ (α_ X M M).inv) ≫ ((f ▷ M) ▷ M) =
      (f ▷ M) ≫ (Y ◁ ((ρ_ M).inv ≫ (M ◁ η[M]))) ≫ (α_ Y M M).inv := by
  rw [Category.assoc, ← associator_inv_naturality_left, whisker_exchange_assoc]

private lemma insertUnit_last_self (M : C) [MonObj M] (X : C) :
    ((X ◁ ((ρ_ M).inv ≫ (M ◁ η[M]))) ≫ (α_ X M M).inv) ≫
        (((X ◁ ((ρ_ M).inv ≫ (M ◁ η[M]))) ≫ (α_ X M M).inv) ▷ M) =
      ((X ◁ ((ρ_ M).inv ≫ (M ◁ η[M]))) ≫ (α_ X M M).inv) ≫
        ((X ⊗ M) ◁ ((ρ_ M).inv ≫ (M ◁ η[M]))) ≫ (α_ (X ⊗ M) M M).inv := by
  have hpent : (X ◁ (α_ M M M).inv ≫ (α_ X (M ⊗ M) M).inv) ≫ (α_ X M M).inv ▷ M =
      (α_ X M (M ⊗ M)).inv ≫ (α_ (X ⊗ M) M M).inv := by monoidal
  rw [comp_whiskerRight, Category.assoc, ← associator_inv_naturality_middle_assoc,
    ← whiskerLeft_comp_assoc, insertUnit_last_comp_whiskerRight, whiskerLeft_comp,
    Category.assoc, Category.assoc]
  congr 1
  rw [whiskerLeft_comp, Category.assoc, ← Category.assoc (X ◁ (α_ M M M).inv), hpent,
    ← associator_inv_naturality_right_assoc]

private lemma insertUnit_last_comp_mul_last (M : C) [MonObj M] (X : C) :
    (((X ⊗ M) ◁ ((ρ_ M).inv ≫ (M ◁ η[M]))) ≫ (α_ (X ⊗ M) M M).inv) ≫
        (((α_ X M M).hom ≫ (X ◁ μ[M])) ▷ M) =
      ((α_ X M M).hom ≫ (X ◁ μ[M])) ≫
        (X ◁ ((ρ_ M).inv ≫ (M ◁ η[M]))) ≫ (α_ X M M).inv := by
  have hp : (α_ (X ⊗ M) M M).inv ≫ ((α_ X M M).hom ▷ M) =
      (α_ X M (M ⊗ M)).hom ≫ (X ◁ (α_ M M M).inv) ≫ (α_ X (M ⊗ M) M).inv := by monoidal
  have hm : X ◁ ((M ◁ ((ρ_ M).inv ≫ (M ◁ η[M])) ≫ (α_ M M M).inv) ≫ (μ[M] ▷ M)) =
      X ◁ (μ[M] ≫ (ρ_ M).inv ≫ (M ◁ η[M])) :=
    congrArg (X ◁ ·) (by rw [Category.assoc]; exact insertUnit_last_comp_mul_self M)
  rw [Category.assoc, comp_whiskerRight, Category.assoc, ← Category.assoc (α_ (X ⊗ M) M M).inv, hp,
    Category.assoc, Category.assoc, associator_naturality_right_assoc, ← whiskerLeft_comp_assoc,
    ← associator_inv_naturality_middle, ← whiskerLeft_comp_assoc, ← whiskerLeft_comp_assoc, hm]

/-- Simplicial identity for adjacent multiplications `leftMulFin` when `i ≤ j`. -/
@[reassoc]
theorem leftMulFin_comp_leftMulFin (M : C) [MonObj M] {k : ℕ} {i j : Fin (k + 1)}
    (hij : i ≤ j) :
    leftMulFin M (k + 1) i.castSucc ≫ leftMulFin M k j =
      leftMulFin M (k + 1) j.succ ≫ leftMulFin M k i := by
  induction k with
  | zero =>
    obtain rfl : i = 0 := Fin.ext (Nat.lt_one_iff.1 i.isLt)
    obtain rfl : j = 0 := Fin.ext (Nat.lt_one_iff.1 j.isLt)
    have h1 : (0 : Fin 1).succ = Fin.last 1 := rfl
    rw [Fin.castSucc_zero, leftMulFin_succ_zero, h1, leftMulFin_succ_last, leftMulFin_zero]
    change (μ[M] ▷ M) ≫ μ[M] = ((α_ M M M).hom ≫ (M ◁ μ[M])) ≫ μ[M]
    rw [Category.assoc, MonObj.mul_assoc]
  | succ k ih =>
    rcases fin_eq_last_or_castSucc j with rfl | ⟨j', rfl⟩
    · have hs : (Fin.last (k + 1)).succ = Fin.last (k + 1 + 1) := rfl
      rcases fin_eq_last_or_castSucc i with rfl | ⟨i', rfl⟩
      · rw [hs, leftMulFin_succ_castSucc, leftMulFin_succ_last, leftMulFin_succ_last]
        exact mul_last_self M (leftTensorPow M (k + 1))
      · rw [hs, leftMulFin_succ_castSucc, leftMulFin_succ_castSucc, leftMulFin_succ_last,
          leftMulFin_succ_last]
        exact whiskerRight_mul_last_comm M (leftMulFin M k i')
    · obtain ⟨i', rfl⟩ : ∃ i' : Fin (k + 1), i = i'.castSucc :=
        ⟨⟨i, Nat.lt_of_le_of_lt hij j'.isLt⟩, rfl⟩
      have hij' : i' ≤ j' := hij
      rw [Fin.succ_castSucc]
      exact whiskerRight_comm_step M _ _ _ _ _ _ _ _
        (leftMulFin_succ_castSucc M (k + 1) i'.castSucc)
        (leftMulFin_succ_castSucc M k j')
        (leftMulFin_succ_castSucc M (k + 1) j'.succ)
        (leftMulFin_succ_castSucc M k i')
        (ih hij')

private lemma leftMulFin_zero_split_step (M : C) [MonObj M] {X Y Z : C}
    (g : Y ⟶ Z) (s : Z ⟶ M ⊗ X) (s' : Y ⟶ M ⊗ Z)
    (hih : g ≫ s = s' ≫ (M ◁ s) ≫ (α_ M M X).inv ≫ (μ[M] ▷ X)) :
    (g ▷ M) ≫ (s ▷ M) ≫ (α_ M X M).hom =
      ((s' ▷ M) ≫ (α_ M Z M).hom) ≫ (M ◁ ((s ▷ M) ≫ (α_ M X M).hom)) ≫
        (α_ M M (X ⊗ M)).inv ≫ (μ[M] ▷ (X ⊗ M)) := by
  rw [← comp_whiskerRight_assoc, hih]
  simp only [comp_whiskerRight, whiskerLeft_comp, Category.assoc]
  rw [whisker_assoc_assoc]
  congr 1
  have hα : (α_ M (M ⊗ X) M).inv ≫ ((α_ M M X).inv ▷ M) ≫ ((μ[M] ▷ X) ▷ M) ≫ (α_ M X M).hom =
      (M ◁ (α_ M X M).hom) ≫ (α_ M M (X ⊗ M)).inv ≫ (μ[M] ▷ (X ⊗ M)) := by
    rw [associator_naturality_left, ← Category.assoc _ (α_ (M ⊗ M) X M).hom]
    have hp : (α_ M (M ⊗ X) M).inv ≫ ((α_ M M X).inv ▷ M) ≫ (α_ (M ⊗ M) X M).hom =
        (M ◁ (α_ M X M).hom) ≫ (α_ M M (X ⊗ M)).inv := by monoidal
    rw [← Category.assoc (α_ M (M ⊗ X) M).inv, hp, Category.assoc]
  rw [hα]

/-- Compatibility of front-pair multiplication `leftMulFin M (k + 1) 0` with `splitLeftAssoc`. -/
@[reassoc]
theorem leftMulFin_zero_comp_splitLeftAssoc (M : C) [MonObj M] (k : ℕ) :
    leftMulFin M (k + 1) 0 ≫ splitLeftAssoc M k =
      splitLeftAssoc M (k + 1) ≫ (M ◁ splitLeftAssoc M k) ≫
        (α_ M M (leftTensorPow M (k + 1))).inv ≫ (μ[M] ▷ leftTensorPow M (k + 1)) := by
  induction k with
  | zero =>
    simp [leftMulFin_succ_zero, leftMulFin_zero, splitLeftAssoc_zero, splitLeftAssoc_succ]
  | succ k ih =>
    rw [leftMulFin_succ_zero, splitLeftAssoc_succ, splitLeftAssoc_succ]
    exact leftMulFin_zero_split_step M (leftMulFin M (k + 1) 0)
      (splitLeftAssoc M k) (splitLeftAssoc M (k + 1)) ih

private lemma leftMulFin_succ_last_split (M : C) [MonObj M] {X Y : C} (s : Y ⟶ M ⊗ X) :
    ((α_ Y M M).hom ≫ (Y ◁ μ[M])) ≫ ((s ▷ M) ≫ (α_ M X M).hom) =
      (((s ▷ M) ≫ (α_ M X M).hom) ▷ M ≫ (α_ M (X ⊗ M) M).hom) ≫
        (M ◁ ((α_ X M M).hom ≫ (X ◁ μ[M]))) := by
  have hp : (α_ (M ⊗ X) M M).hom ≫ (α_ M X (M ⊗ M)).hom =
      ((α_ M X M).hom ▷ M) ≫ (α_ M (X ⊗ M) M).hom ≫ (M ◁ (α_ X M M).hom) := by monoidal
  simp only [Category.assoc, comp_whiskerRight_assoc, whiskerLeft_comp]
  rw [whisker_exchange_assoc, ← associator_naturality_left_assoc, associator_naturality_right,
    ← Category.assoc (α_ (M ⊗ X) M M).hom, hp]
  simp only [Category.assoc]

/-- Compatibility of `leftMulFin M (k + 1) r.succ` with `splitLeftAssoc`. -/
@[reassoc]
theorem leftMulFin_succ_comp_splitLeftAssoc (M : C) [MonObj M] {k : ℕ} (r : Fin (k + 1)) :
    leftMulFin M (k + 1) r.succ ≫ splitLeftAssoc M k =
      splitLeftAssoc M (k + 1) ≫ (M ◁ leftMulFin M k r) := by
  induction k with
  | zero =>
    obtain rfl : r = 0 := Fin.ext (Nat.lt_one_iff.1 r.isLt)
    have h1 : (0 : Fin 1).succ = Fin.last 1 := rfl
    rw [h1, leftMulFin_succ_last, splitLeftAssoc_zero, splitLeftAssoc_succ, leftMulFin_zero]
    change ((α_ M M M).hom ≫ (M ◁ μ[M])) ≫ 𝟙 (M ⊗ M) =
      (𝟙 (M ⊗ M) ▷ M ≫ (α_ M M M).hom) ≫ (M ◁ μ[M])
    rw [id_whiskerRight, Category.id_comp, Category.comp_id]
  | succ k ih =>
    rcases fin_eq_last_or_castSucc r with rfl | ⟨r', rfl⟩
    · have hs : (Fin.last (k + 1)).succ = Fin.last (k + 1 + 1) := rfl
      rw [hs, leftMulFin_succ_last, leftMulFin_succ_last, splitLeftAssoc_succ,
        splitLeftAssoc_succ, splitLeftAssoc_succ]
      exact leftMulFin_succ_last_split M (splitLeftAssoc M k)
    · rw [Fin.succ_castSucc]
      exact splitLeftAssoc_whiskerRight_step M
        (leftMulFin_succ_castSucc M (k + 1) r'.succ)
        (splitLeftAssoc_succ M (k + 1))
        (splitLeftAssoc_succ M k)
        (leftMulFin_succ_castSucc M k r')
        (ih r')

/-- Cosimplicial identity for unit insertions `insertUnitFin` when `i ≤ j`. -/
@[reassoc]
theorem insertUnitFin_comp_insertUnitFin (M : C) [MonObj M] {k : ℕ} {i j : Fin (k + 2)}
    (hij : i ≤ j) :
    insertUnitFin M k j ≫ insertUnitFin M (k + 1) i.castSucc =
      insertUnitFin M k i ≫ insertUnitFin M (k + 1) j.succ := by
  induction k with
  | zero =>
    rcases i with ⟨_ | _ | i, hi⟩ <;> rcases j with ⟨_ | _ | j, hj⟩
    · change insertUnitFin M 0 0 ≫ insertUnitFin M 1 (0 : Fin 2).castSucc =
        insertUnitFin M 0 0 ≫ insertUnitFin M 1 (0 : Fin 2).succ
      have hsucc : (0 : Fin 2).succ = (1 : Fin 2).castSucc := rfl
      rw [hsucc, insertUnitFin_zero_zero, insertUnitFin_succ_castSucc,
        insertUnitFin_succ_castSucc, insertUnitFin_zero_zero, insertUnitFin_zero_one]
      exact insertUnit_zero_zero_comm M
    · change insertUnitFin M 0 1 ≫ insertUnitFin M 1 (0 : Fin 2).castSucc =
        insertUnitFin M 0 0 ≫ insertUnitFin M 1 (1 : Fin 2).succ
      have h2 : (1 : Fin 2).succ = Fin.last 2 := rfl
      rw [h2, insertUnitFin_zero_one, insertUnitFin_succ_castSucc, insertUnitFin_zero_zero,
        insertUnitFin_succ_last]
      exact insertUnit_zero_one_comm M
    · exact absurd hj (by omega)
    · exact absurd hij (by simp [Fin.le_def])
    · change insertUnitFin M 0 1 ≫ insertUnitFin M 1 (1 : Fin 2).castSucc =
        insertUnitFin M 0 1 ≫ insertUnitFin M 1 (1 : Fin 2).succ
      have h1c : (1 : Fin 2).castSucc = (Fin.last 1).castSucc := rfl
      have h1s : (1 : Fin 2).succ = Fin.last 2 := rfl
      rw [h1c, h1s, insertUnitFin_zero_one, insertUnitFin_succ_castSucc,
        insertUnitFin_succ_last]
      exact insertUnit_last_comp_whiskerRight M
    · exact absurd hj (by omega)
    · exact absurd hi (by omega)
    · exact absurd hi (by omega)
    · exact absurd hi (by omega)
  | succ k ih =>
    rcases fin_eq_last_or_castSucc j with rfl | ⟨j', rfl⟩
    · have hs : (Fin.last (k + 2)).succ = Fin.last (k + 1 + 2) := rfl
      rcases fin_eq_last_or_castSucc i with rfl | ⟨i', rfl⟩
      · rw [hs, insertUnitFin_succ_castSucc, insertUnitFin_succ_last, insertUnitFin_succ_last]
        exact insertUnit_last_self M (leftTensorPow M (k + 1))
      · rw [hs, insertUnitFin_succ_castSucc, insertUnitFin_succ_castSucc, insertUnitFin_succ_last,
          insertUnitFin_succ_last]
        exact insertUnit_last_whiskerRight_comm M (insertUnitFin M k i')
    · obtain ⟨i', rfl⟩ : ∃ i' : Fin (k + 2), i = i'.castSucc :=
        ⟨⟨i, Nat.lt_of_le_of_lt hij j'.isLt⟩, rfl⟩
      have hij' : i' ≤ j' := hij
      rw [Fin.succ_castSucc]
      exact whiskerRight_comm_step M _ _ _ _ _ _ _ _
        (insertUnitFin_succ_castSucc M k j')
        (insertUnitFin_succ_castSucc M (k + 1) i'.castSucc)
        (insertUnitFin_succ_castSucc M k i')
        (insertUnitFin_succ_castSucc M (k + 1) j'.succ)
        (ih hij')

/-- Commutation of unit insertion and multiplication when `i ≤ j.castSucc`. -/
@[reassoc]
theorem insertUnitFin_comp_leftMulFin_of_le (M : C) [MonObj M] {k : ℕ}
    {i : Fin (k + 2)} {j : Fin (k + 1)} (hij : i ≤ j.castSucc) :
    insertUnitFin M (k + 1) i.castSucc ≫ leftMulFin M (k + 1) j.succ =
      leftMulFin M k j ≫ insertUnitFin M k i := by
  induction k with
  | zero =>
    obtain rfl : j = 0 := Fin.ext (Nat.lt_one_iff.1 j.isLt)
    obtain rfl : i = 0 := Fin.ext (Nat.le_zero.1 (by simpa using hij))
    have hsucc : (0 : Fin 1).succ = Fin.last 1 := rfl
    rw [Fin.castSucc_zero, hsucc, insertUnitFin_succ_zero, insertUnitFin_zero_zero,
      leftMulFin_succ_last, leftMulFin_zero]
    change (((λ_ M).inv ≫ (η[M] ▷ M)) ▷ M) ≫ (α_ M M M).hom ≫ (M ◁ μ[M]) =
      μ[M] ≫ (λ_ M).inv ≫ (η[M] ▷ M)
    rw [comp_whiskerRight, Category.assoc, associator_naturality_left_assoc, ← whisker_exchange,
      ← leftUnitor_tensor_inv_assoc, ← leftUnitor_inv_naturality_assoc]
  | succ k ih =>
    rcases fin_eq_last_or_castSucc j with rfl | ⟨j', rfl⟩
    · have hs : (Fin.last (k + 1)).succ = Fin.last (k + 1 + 1) := rfl
      obtain ⟨i', rfl⟩ : ∃ i' : Fin (k + 2), i = i'.castSucc :=
        ⟨⟨i, Nat.lt_of_le_of_lt hij (Fin.last (k + 1)).isLt⟩, rfl⟩
      rw [hs, insertUnitFin_succ_castSucc, insertUnitFin_succ_castSucc,
        leftMulFin_succ_last, leftMulFin_succ_last]
      exact whiskerRight_mul_last_comm M (insertUnitFin M k i')
    · obtain ⟨i', rfl⟩ : ∃ i' : Fin (k + 2), i = i'.castSucc :=
        ⟨⟨i, Nat.lt_of_le_of_lt hij (Nat.lt_succ_of_lt j'.isLt)⟩, rfl⟩
      have hij' : i' ≤ j'.castSucc := hij
      rw [Fin.succ_castSucc]
      exact whiskerRight_comm_step M _ _ _ _ _ _ _ _
        (insertUnitFin_succ_castSucc M (k + 1) i'.castSucc)
        (leftMulFin_succ_castSucc M (k + 1) j'.succ)
        (leftMulFin_succ_castSucc M k j')
        (insertUnitFin_succ_castSucc M k i')
        (ih hij')

/-- Inserting a unit at slot `i.castSucc` and multiplying at `i` is the identity. -/
@[reassoc]
theorem insertUnitFin_comp_leftMulFin_self (M : C) [MonObj M] {k : ℕ} (i : Fin (k + 1)) :
    insertUnitFin M k i.castSucc ≫ leftMulFin M k i = 𝟙 (leftTensorPow M (k + 1)) := by
  induction k with
  | zero =>
    obtain rfl : i = 0 := Fin.ext (Nat.lt_one_iff.1 i.isLt)
    simp
  | succ k ih =>
    rcases fin_eq_last_or_castSucc i with rfl | ⟨i', rfl⟩
    · rw [insertUnitFin_succ_last_castSucc, leftMulFin_succ_last]
      change ((leftTensorPow M (k + 1) ◁ ((λ_ M).inv ≫ (η[M] ▷ M))) ≫
          (α_ (leftTensorPow M (k + 1)) M M).inv) ≫
          (α_ (leftTensorPow M (k + 1)) M M).hom ≫ (leftTensorPow M (k + 1) ◁ μ[M]) =
        𝟙 (leftTensorPow M (k + 1) ⊗ M)
      rw [Category.assoc, Iso.inv_hom_id_assoc, ← whiskerLeft_comp, Category.assoc, MonObj.one_mul,
        Iso.inv_hom_id, whiskerLeft_id]
    · exact (whiskerRight_comp_step M _ _ _ _
        (insertUnitFin_succ_castSucc M k i'.castSucc)
        (leftMulFin_succ_castSucc M k i')).trans (by rw [ih i', id_whiskerRight]; rfl)

/-- Inserting a unit at slot `i.succ` and multiplying at `i` is the identity. -/
@[reassoc]
theorem insertUnitFin_comp_leftMulFin_succ (M : C) [MonObj M] {k : ℕ} (i : Fin (k + 1)) :
    insertUnitFin M k i.succ ≫ leftMulFin M k i = 𝟙 (leftTensorPow M (k + 1)) := by
  induction k with
  | zero =>
    obtain rfl : i = 0 := Fin.ext (Nat.lt_one_iff.1 i.isLt)
    simp
  | succ k ih =>
    rcases fin_eq_last_or_castSucc i with rfl | ⟨i', rfl⟩
    · have hs : (Fin.last (k + 1)).succ = Fin.last (k + 1 + 1) := rfl
      rw [hs, insertUnitFin_succ_last, leftMulFin_succ_last]
      change ((leftTensorPow M (k + 1) ◁ ((ρ_ M).inv ≫ (M ◁ η[M]))) ≫
          (α_ (leftTensorPow M (k + 1)) M M).inv) ≫
          (α_ (leftTensorPow M (k + 1)) M M).hom ≫ (leftTensorPow M (k + 1) ◁ μ[M]) =
        𝟙 (leftTensorPow M (k + 1) ⊗ M)
      rw [Category.assoc, Iso.inv_hom_id_assoc, ← whiskerLeft_comp, Category.assoc, MonObj.mul_one,
        Iso.inv_hom_id, whiskerLeft_id]
    · rw [Fin.succ_castSucc]
      exact (whiskerRight_comp_step M _ _ _ _
        (insertUnitFin_succ_castSucc M k i'.succ)
        (leftMulFin_succ_castSucc M k i')).trans (by rw [ih i', id_whiskerRight]; rfl)

/-- Commutation of unit insertion and multiplication when `j.castSucc < i`. -/
@[reassoc]
theorem insertUnitFin_comp_leftMulFin_of_gt (M : C) [MonObj M] {k : ℕ}
    {i : Fin (k + 2)} {j : Fin (k + 1)} (hij : j.castSucc < i) :
    insertUnitFin M (k + 1) i.succ ≫ leftMulFin M (k + 1) j.castSucc =
      leftMulFin M k j ≫ insertUnitFin M k i := by
  induction k with
  | zero =>
    obtain rfl : j = 0 := Fin.ext (Nat.lt_one_iff.1 j.isLt)
    obtain rfl : i = 1 := by
      rcases i with ⟨_ | _ | i, hi⟩
      · exact absurd hij (by simp)
      · rfl
      · exact absurd hi (by omega)
    have h2 : (1 : Fin 2).succ = Fin.last 2 := rfl
    rw [h2, insertUnitFin_succ_last, Fin.castSucc_zero, leftMulFin_succ_zero, leftMulFin_zero,
      insertUnitFin_zero_one]
    change ((M ◁ ((ρ_ M).inv ≫ (M ◁ η[M]))) ≫ (α_ M M M).inv) ≫ (μ[M] ▷ M) =
      μ[M] ≫ (ρ_ M).inv ≫ (M ◁ η[M])
    rw [Category.assoc]
    exact insertUnit_last_comp_mul_self M
  | succ k ih =>
    rcases fin_eq_last_or_castSucc i with rfl | ⟨i', rfl⟩
    · have hs : (Fin.last (k + 2)).succ = Fin.last (k + 1 + 2) := rfl
      rcases fin_eq_last_or_castSucc j with rfl | ⟨j', rfl⟩
      · rw [hs, insertUnitFin_succ_last, insertUnitFin_succ_last, leftMulFin_succ_castSucc,
          leftMulFin_succ_last]
        exact insertUnit_last_comp_mul_last M (leftTensorPow M (k + 1))
      · rw [hs, insertUnitFin_succ_last, insertUnitFin_succ_last, leftMulFin_succ_castSucc,
          leftMulFin_succ_castSucc]
        exact insertUnit_last_whiskerRight_comm M (leftMulFin M k j')
    · obtain ⟨j', rfl⟩ : ∃ j' : Fin (k + 1), j = j'.castSucc :=
        ⟨⟨j, Nat.lt_of_lt_of_le hij (Nat.le_of_lt_succ i'.isLt)⟩, rfl⟩
      have hij' : j'.castSucc < i' := hij
      rw [Fin.succ_castSucc]
      exact whiskerRight_comm_step M _ _ _ _ _ _ _ _
        (insertUnitFin_succ_castSucc M (k + 1) i'.succ)
        (leftMulFin_succ_castSucc M (k + 1) j'.castSucc)
        (leftMulFin_succ_castSucc M k j')
        (insertUnitFin_succ_castSucc M k i')
        (ih hij')

private lemma insertUnit_zero_split_step (M : C) [MonObj M] {X Y : C}
    {f₁ : X ⊗ M ⟶ Y ⊗ M} {f₀ : X ⟶ Y} (hf : f₁ = f₀ ▷ M)
    {s₁ : Y ⊗ M ⟶ M ⊗ (X ⊗ M)} {s₀ : Y ⟶ M ⊗ X} (hs : s₁ = (s₀ ▷ M) ≫ (α_ M X M).hom)
    (hih : f₀ ≫ s₀ = (λ_ X).inv ≫ (η[M] ▷ X)) :
    f₁ ≫ s₁ = (λ_ (X ⊗ M)).inv ≫ (η[M] ▷ (X ⊗ M)) := by
  rw [hf, hs, ← comp_whiskerRight_assoc, hih, comp_whiskerRight, Category.assoc,
    associator_naturality_left, ← leftUnitor_tensor_inv_assoc]

/-- Compatibility of front unit insertion `insertUnitFin M k 0` with `splitLeftAssoc`. -/
@[reassoc]
theorem insertUnitFin_zero_comp_splitLeftAssoc (M : C) [MonObj M] (k : ℕ) :
    insertUnitFin M k 0 ≫ splitLeftAssoc M k =
      (λ_ (leftTensorPow M (k + 1))).inv ≫ (η[M] ▷ leftTensorPow M (k + 1)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    exact insertUnit_zero_split_step M
      (insertUnitFin_succ_zero M k) (splitLeftAssoc_succ M k) ih

private lemma insertUnit_last_split_step (M : C) [MonObj M] {Y : C} (s : Y ⊗ M ⟶ M ⊗ Y) :
    (((Y ⊗ M) ◁ ((ρ_ M).inv ≫ (M ◁ η[M]))) ≫ (α_ (Y ⊗ M) M M).inv) ≫
        (((s ▷ M) ≫ (α_ M Y M).hom) ▷ M ≫ (α_ M (Y ⊗ M) M).hom) =
      ((s ▷ M) ≫ (α_ M Y M).hom) ≫
        (M ◁ ((Y ◁ ((ρ_ M).inv ≫ (M ◁ η[M]))) ≫ (α_ Y M M).inv)) := by
  simp only [Category.assoc]
  rw [comp_whiskerRight_assoc, ← associator_inv_naturality_left_assoc,
    whisker_exchange_assoc]
  congr 1
  rw [whiskerLeft_comp M (Y ◁ _), ← associator_naturality_right_assoc]
  congr 1
  monoidal

/-- Compatibility of `insertUnitFin M (k + 1) i.succ` with `splitLeftAssoc`. -/
@[reassoc]
theorem insertUnitFin_succ_comp_splitLeftAssoc (M : C) [MonObj M] {k : ℕ} (i : Fin (k + 2)) :
    insertUnitFin M (k + 1) i.succ ≫ splitLeftAssoc M (k + 1) =
      splitLeftAssoc M k ≫ (M ◁ insertUnitFin M k i) := by
  induction k with
  | zero =>
    rcases i with ⟨_ | _ | i, hi⟩
    · change insertUnitFin M 1 (0 : Fin 2).succ ≫ splitLeftAssoc M 1 =
        splitLeftAssoc M 0 ≫ (M ◁ insertUnitFin M 0 0)
      have h1 : (0 : Fin 2).succ = (1 : Fin 2).castSucc := rfl
      rw [h1, insertUnitFin_succ_castSucc, insertUnitFin_zero_one, splitLeftAssoc_succ,
        splitLeftAssoc_zero]
      change (((ρ_ M).inv ≫ (M ◁ η[M])) ▷ M) ≫ (𝟙 (M ⊗ M) ▷ M) ≫ (α_ M M M).hom =
        𝟙 (M ⊗ M) ≫ (M ◁ ((λ_ M).inv ≫ (η[M] ▷ M)))
      rw [id_whiskerRight, Category.id_comp, Category.id_comp, comp_whiskerRight, Category.assoc,
        ← triangle_assoc_comp_left_inv_assoc, associator_naturality_middle,
        ← Category.assoc (α_ M (𝟙_ C) M).inv, Iso.inv_hom_id, Category.id_comp,
        ← whiskerLeft_comp]
    · change insertUnitFin M 1 (1 : Fin 2).succ ≫ splitLeftAssoc M 1 =
        splitLeftAssoc M 0 ≫ (M ◁ insertUnitFin M 0 1)
      have h2 : (1 : Fin 2).succ = Fin.last 2 := rfl
      rw [h2, insertUnitFin_succ_last, splitLeftAssoc_succ, splitLeftAssoc_zero,
        insertUnitFin_zero_one]
      change ((M ◁ ((ρ_ M).inv ≫ (M ◁ η[M]))) ≫ (α_ M M M).inv) ≫
          (𝟙 (M ⊗ M) ▷ M) ≫ (α_ M M M).hom =
        𝟙 (M ⊗ M) ≫ (M ◁ ((ρ_ M).inv ≫ (M ◁ η[M])))
      rw [id_whiskerRight, Category.id_comp, Category.id_comp, Category.assoc, Iso.inv_hom_id,
        Category.comp_id]
    · exact absurd hi (by omega)
  | succ k ih =>
    rcases fin_eq_last_or_castSucc i with rfl | ⟨i', rfl⟩
    · have hs : (Fin.last (k + 2)).succ = Fin.last (k + 1 + 2) := rfl
      rw [hs, insertUnitFin_succ_last, insertUnitFin_succ_last, splitLeftAssoc_succ,
        splitLeftAssoc_succ]
      exact insertUnit_last_split_step M (splitLeftAssoc M k)
    · rw [Fin.succ_castSucc]
      exact splitLeftAssoc_whiskerRight_step M
        (insertUnitFin_succ_castSucc M (k + 1) i'.succ)
        (splitLeftAssoc_succ M k)
        (splitLeftAssoc_succ M (k + 1))
        (insertUnitFin_succ_castSucc M k i')
        (ih i')

/-- Absorbing the last unit-insertion slot into a right `M`-module action `ω`. -/
theorem insertUnitFin_last_comp_whiskerRight_assoc (M : C) [MonObj M] {k : ℕ} {X : C}
    (f : leftTensorPow M (k + 1) ⟶ X) (ω : X ⊗ M ⟶ X)
    (hω : (X ◁ η[M]) ≫ ω = (ρ_ X).hom) :
    insertUnitFin M k (Fin.last (k + 1)) ≫ (f ▷ M) ≫ ω = f := by
  have hlast : insertUnitFin M k (Fin.last (k + 1)) ≫ (f ▷ M) ≫ ω =
      ((ρ_ (leftTensorPow M (k + 1))).inv ≫ (leftTensorPow M (k + 1) ◁ η[M])) ≫
        (f ▷ M) ≫ ω := by rw [insertUnitFin_last]; rfl
  rw [hlast, Category.assoc, whisker_exchange_assoc, ← rightUnitor_inv_naturality_assoc, hω,
    Iso.inv_hom_id, Category.comp_id]

end Papers.arxiv_2201_09401

