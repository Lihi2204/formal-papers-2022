module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yizheng Li, Dingguo Wang, "Cohomology and
   Deformation theory of Modified Rota-Baxter Leibniz algebras", arXiv:2211.09991v1,
   https://arxiv.org/abs/2211.09991v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.NonAssociative.Leibniz.Cohomology
public import Mathlib.LinearAlgebra.Multilinear.Basic
public import Mathlib.Order.Interval.Finset.Fin
public import Papers.arxiv_2211_09991.ModifiedLeibniz

/-!
# All-Degree Loday–Pirashvili and Operator Cochain Complexes

This module develops the all-degree Loday–Pirashvili cochain complex `C^•_Leib(L, V)` for a left
Leibniz algebra `L` with coefficients in a `LeibnizBimodule R L V`, establishes `δ^{n+1} ∘ δ^n = 0`
in every degree `n : ℕ`, provides explicit `R`-linear equivalences identifying degrees `0, 1, 2`
with the low-degree differentials `LeibnizBimodule.d0`, `d1`, `d2`, and defines the cochain complex
`C^•_MO(L, V)` of a modified Rota–Baxter operator `K`.

## Main declarations

- `LeibnizCochain`: `n`-cochains `MultilinearMap R (fun _ : Fin n ↦ L) V`.
- `cochain0Equiv`, `cochain1Equiv`, `cochain2Equiv`: `R`-linear equivalences in degrees `0, 1, 2`.
- `leibnizCoboundary`, `leibnizCoboundary_apply`, `leibnizCoboundary_comp_self`: all-degree
  Loday–Pirashvili coboundary operator `δ^n` and proof that `δ^{n+1} ∘ δ^n = 0`.
- `LeibnizCocycle`, `LeibnizCoboundarySubmodule`, `LeibnizCohomology`, `mkLeibnizCohomology`:
  all-degree Loday–Pirashvili cocycles, coboundaries, and cohomology `R`-modules `H^n_Leib(L, V)`.
- `OpCochain`, `opCoboundary`, `opCoboundary_comp_self`, `OpCohomology`: cochain complex
  `C^•_MO(L, V)` and cohomology `H^•_MO(L, V)` of a modified Rota–Baxter operator `K`.

## Source correspondence

- Section 1 (Loday–Pirashvili cochain complex):
  `LeibnizCochain`, `leibnizCoboundary`, `leibnizCoboundary_comp_self`, `LeibnizCohomology`.
- Section 3.1, Definition 3.1: `OpCochain`,
  `opCoboundary`, `opCoboundary_comp_self`, `OpCohomology`.
-/

@[expose] public section

namespace Papers.arxiv_2211_09991

universe u v w

/-! ### All-degree Loday–Pirashvili cochains and low-degree equivalences -/

section Cochains

variable (R : Type u) (L : Type v) (V : Type w) [CommRing R] [AddCommGroup L] [Module R L]
variable [AddCommGroup V] [Module R V]

/-- The `R`-module `C^n_Leib(L, V) = MultilinearMap R (fun _ : Fin n ↦ L) V` of `n`-cochains on
`L` with values in `V`. -/
abbrev LeibnizCochain (n : ℕ) : Type (max v w) :=
  MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ L) V

/-- Canonical `R`-linear equivalence `C^0_Leib(L, V) ≃ₗ[R] V`. -/
def cochain0Equiv : LeibnizCochain R L V 0 ≃ₗ[R] V where
  toFun f := f 0
  invFun v :=
    { toFun := fun _ ↦ v
      map_update_add' := fun _ i _ _ ↦ Fin.elim0 i
      map_update_smul' := fun _ i _ _ ↦ Fin.elim0 i }
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv f := MultilinearMap.ext fun x ↦ congrArg f (Subsingleton.elim _ x)
  right_inv _ := rfl

/-- Evaluation of `cochain0Equiv`. -/
@[simp] theorem cochain0Equiv_apply (f : LeibnizCochain R L V 0) :
    cochain0Equiv R L V f = f 0 := rfl

/-- Evaluation of `(cochain0Equiv R L V).symm`. -/
@[simp] theorem cochain0Equiv_symm_apply (v : V) (x : Fin 0 → L) :
    (cochain0Equiv R L V).symm v x = v := rfl

/-- Canonical `R`-linear equivalence `C^1_Leib(L, V) ≃ₗ[R] (L →ₗ[R] V)`. -/
def cochain1Equiv : LeibnizCochain R L V 1 ≃ₗ[R] (L →ₗ[R] V) where
  toFun f :=
    { toFun := fun x ↦ f (fun _ ↦ x)
      map_add' := fun x y ↦ by
        have h := f.map_update_add (fun _ : Fin 1 ↦ (0 : L)) 0 x y
        have hu1 : Function.update (fun _ : Fin 1 ↦ (0 : L)) 0 (x + y) = fun _ ↦ x + y := by
          ext i; fin_cases i; rfl
        have hu2 : Function.update (fun _ : Fin 1 ↦ (0 : L)) 0 x = fun _ ↦ x := by
          ext i; fin_cases i; rfl
        have hu3 : Function.update (fun _ : Fin 1 ↦ (0 : L)) 0 y = fun _ ↦ y := by
          ext i; fin_cases i; rfl
        rwa [hu1, hu2, hu3] at h
      map_smul' := fun r x ↦ by
        have h := f.map_update_smul (fun _ : Fin 1 ↦ (0 : L)) 0 r x
        have hu1 : Function.update (fun _ : Fin 1 ↦ (0 : L)) 0 (r • x) = fun _ ↦ r • x := by
          ext i; fin_cases i; rfl
        have hu2 : Function.update (fun _ : Fin 1 ↦ (0 : L)) 0 x = fun _ ↦ x := by
          ext i; fin_cases i; rfl
        rwa [hu1, hu2] at h }
  invFun f :=
    { toFun := fun x ↦ f (x 0)
      map_update_add' := fun m i a b ↦ by
        fin_cases i; simp [Function.update_self, map_add]
      map_update_smul' := fun m i r a ↦ by
        fin_cases i; simp [Function.update_self, map_smul] }
  map_add' _ _ := LinearMap.ext fun _ ↦ rfl
  map_smul' _ _ := LinearMap.ext fun _ ↦ rfl
  left_inv f := MultilinearMap.ext fun x ↦ congrArg f (funext fun i ↦ by fin_cases i; rfl)
  right_inv _ := LinearMap.ext fun _ ↦ rfl

/-- Evaluation of `cochain1Equiv`. -/
@[simp] theorem cochain1Equiv_apply (f : LeibnizCochain R L V 1) (x : L) :
    cochain1Equiv R L V f x = f (fun _ ↦ x) := rfl

/-- Evaluation of `(cochain1Equiv R L V).symm`. -/
@[simp] theorem cochain1Equiv_symm_apply (f : L →ₗ[R] V) (x : Fin 1 → L) :
    (cochain1Equiv R L V).symm f x = f (x 0) := rfl

/-- Canonical `R`-linear equivalence `C^2_Leib(L, V) ≃ₗ[R] (L →ₗ[R] L →ₗ[R] V)`. -/
def cochain2Equiv : LeibnizCochain R L V 2 ≃ₗ[R] (L →ₗ[R] L →ₗ[R] V) where
  toFun f :=
    LinearMap.mk₂ R (fun x y ↦ f ![x, y])
      (fun x₁ x₂ y ↦ by
        have h := f.map_update_add ![x₁, y] 0 x₁ x₂
        have hu1 : Function.update ![x₁, y] 0 (x₁ + x₂) = ![x₁ + x₂, y] := by
          ext i; fin_cases i <;> rfl
        have hu2 : Function.update ![x₁, y] 0 x₁ = ![x₁, y] := by
          ext i; fin_cases i <;> rfl
        have hu3 : Function.update ![x₁, y] 0 x₂ = ![x₂, y] := by
          ext i; fin_cases i <;> rfl
        rwa [hu1, hu2, hu3] at h)
      (fun r x y ↦ by
        have h := f.map_update_smul ![x, y] 0 r x
        have hu1 : Function.update ![x, y] 0 (r • x) = ![r • x, y] := by
          ext i; fin_cases i <;> rfl
        have hu2 : Function.update ![x, y] 0 x = ![x, y] := by
          ext i; fin_cases i <;> rfl
        rwa [hu1, hu2] at h)
      (fun x y₁ y₂ ↦ by
        have h := f.map_update_add ![x, y₁] 1 y₁ y₂
        have hu1 : Function.update ![x, y₁] 1 (y₁ + y₂) = ![x, y₁ + y₂] := by
          ext i; fin_cases i <;> rfl
        have hu2 : Function.update ![x, y₁] 1 y₁ = ![x, y₁] := by
          ext i; fin_cases i <;> rfl
        have hu3 : Function.update ![x, y₁] 1 y₂ = ![x, y₂] := by
          ext i; fin_cases i <;> rfl
        rwa [hu1, hu2, hu3] at h)
      (fun r x y ↦ by
        have h := f.map_update_smul ![x, y] 1 r y
        have hu1 : Function.update ![x, y] 1 (r • y) = ![x, r • y] := by
          ext i; fin_cases i <;> rfl
        have hu2 : Function.update ![x, y] 1 y = ![x, y] := by
          ext i; fin_cases i <;> rfl
        rwa [hu1, hu2] at h)
  invFun ω :=
    { toFun := fun x ↦ ω (x 0) (x 1)
      map_update_add' := fun m i a b ↦ by
        fin_cases i
        · simp [Function.update_self, Function.update_of_ne]
        · simp [Function.update_self, Function.update_of_ne]
      map_update_smul' := fun m i r a ↦ by
        fin_cases i
        · simp [Function.update_self, Function.update_of_ne]
        · simp [Function.update_self, Function.update_of_ne] }
  map_add' _ _ := LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ rfl
  map_smul' _ _ := LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ rfl
  left_inv f := MultilinearMap.ext fun x ↦ by
    have hx : ![x 0, x 1] = x := by
      ext i; fin_cases i <;> rfl
    exact congrArg f hx
  right_inv _ := LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ rfl

/-- Evaluation of `cochain2Equiv`. -/
@[simp] theorem cochain2Equiv_apply (f : LeibnizCochain R L V 2) (x y : L) :
    cochain2Equiv R L V f x y = f ![x, y] := rfl

/-- Evaluation of `(cochain2Equiv R L V).symm`. -/
@[simp] theorem cochain2Equiv_symm_apply (ω : L →ₗ[R] L →ₗ[R] V) (x : Fin 2 → L) :
    (cochain2Equiv R L V).symm ω x = ω (x 0) (x 1) := rfl

end Cochains

/-! ### All-degree Loday–Pirashvili coboundary operator -/

section Coboundary

variable {R : Type u} {L : Type v} {V : Type w} [CommRing R]
variable [LeftLeibnizRing L] [LeftLeibnizAlgebra R L] [AddCommGroup V] [Module R V]

/-- Helper inserting `⁅x i, x j⁆` at position `j - 1` of `i.removeNth x` for `i < j` in
`Fin (n + 1)`. -/
def bracketContract {n : ℕ} (x : Fin (n + 1) → L) {i j : Fin (n + 1)} (hij : i < j) :
    Fin n → L :=
  Function.update (i.removeNth x) (j.pred (Fin.ne_zero_of_lt hij)) ⁅x i, x j⁆

@[simp] theorem bracketContract_apply_pred {n : ℕ} (x : Fin (n + 1) → L)
    {i j : Fin (n + 1)} (hij : i < j) :
    bracketContract x hij (j.pred (Fin.ne_zero_of_lt hij)) = ⁅x i, x j⁆ :=
  Function.update_self _ _ _

theorem bracketContract_apply_of_ne {n : ℕ} (x : Fin (n + 1) → L)
    {i j : Fin (n + 1)} (hij : i < j) {m : Fin n}
    (hm : m ≠ j.pred (Fin.ne_zero_of_lt hij)) :
    bracketContract x hij m = x (i.succAbove m) := by
  simp [bracketContract, Function.update_of_ne hm, Fin.removeNth_apply]

private def removeIdx {n : ℕ} (i r : Fin (n + 1)) (hri : r ≠ i) : Fin n :=
  ⟨if r < i then r.val else r.val - 1, by
    have hr_lt : r.val < n + 1 := r.isLt
    have hne : r.val ≠ i.val := Fin.val_ne_of_ne hri
    split_ifs <;> omega⟩

private theorem succAbove_removeIdx {n : ℕ} (i r : Fin (n + 1)) (hri : r ≠ i) :
    i.succAbove (removeIdx i r hri) = r := by
  apply Fin.ext
  simp only [Fin.succAbove, removeIdx, Fin.lt_def, Fin.val_castSucc]
  have hne : r.val ≠ i.val := Fin.val_ne_of_ne hri
  split_ifs <;> simp_all <;> omega

private theorem removeIdx_succAbove {n : ℕ} (p : Fin (n + 1)) (r : Fin n) :
    removeIdx p (p.succAbove r) (Fin.succAbove_ne p r) = r :=
  Fin.succAbove_right_injective (p := p) (succAbove_removeIdx p (p.succAbove r) _)

private theorem succAbove_pred_of_lt {n : ℕ} {i j : Fin (n + 1)} (hij : i < j) :
    i.succAbove (j.pred (Fin.ne_zero_of_lt hij)) = j := by
  apply Fin.ext
  have hle : (i : ℕ) ≤ (j.pred (Fin.ne_zero_of_lt hij) : ℕ) := by
    simp only [Fin.val_pred]
    omega
  rw [Fin.succAbove_of_le_castSucc _ _ (Fin.le_iff_val_le_val.mpr hle)]
  simp

private theorem bracketContract_update_eq {n : ℕ} (x : Fin (n + 1) → L)
    {i j : Fin (n + 1)} (hij : i < j) (a : L) :
    bracketContract (Function.update x i a) hij =
      Function.update (bracketContract x hij) (j.pred (Fin.ne_zero_of_lt hij)) ⁅a, x j⁆ := by
  ext m
  by_cases hm : m = j.pred (Fin.ne_zero_of_lt hij)
  · subst hm
    have hij_ne : i ≠ j := ne_of_lt hij
    simp [bracketContract_apply_pred, Function.update_self, Function.update_of_ne hij_ne.symm]
  · rw [bracketContract_apply_of_ne _ hij hm, Function.update_of_ne hm,
      bracketContract_apply_of_ne x hij hm]
    have hmi : i.succAbove m ≠ i := Fin.succAbove_ne i m
    rw [Function.update_of_ne hmi]

private theorem bracketContract_update_right {n : ℕ} (x : Fin (n + 1) → L)
    {i j : Fin (n + 1)} (hij : i < j) (b : L) :
    bracketContract (Function.update x j b) hij =
      Function.update (bracketContract x hij) (j.pred (Fin.ne_zero_of_lt hij)) ⁅x i, b⁆ := by
  ext m
  by_cases hm : m = j.pred (Fin.ne_zero_of_lt hij)
  · subst hm
    have hij_ne : i ≠ j := ne_of_lt hij
    simp [bracketContract_apply_pred, Function.update_self, Function.update_of_ne hij_ne]
  · rw [bracketContract_apply_of_ne _ hij hm, Function.update_of_ne hm,
      bracketContract_apply_of_ne x hij hm]
    have hmj : i.succAbove m ≠ j := by
      intro h
      apply hm
      apply Fin.succAbove_right_injective (p := i)
      rw [h, succAbove_pred_of_lt hij]
    rw [Function.update_of_ne hmj]

private theorem bracketContract_update_other {n : ℕ} (x : Fin (n + 1) → L)
    {i j r : Fin (n + 1)} (hij : i < j) (hri : r ≠ i) (hrj : r ≠ j) (c : L) :
    bracketContract (Function.update x r c) hij =
      Function.update (bracketContract x hij) (removeIdx i r hri) c := by
  ext m
  have hp_ne : removeIdx i r hri ≠ j.pred (Fin.ne_zero_of_lt hij) := by
    intro h
    apply hrj
    have h1 := congrArg i.succAbove h
    rw [succAbove_removeIdx i r hri, succAbove_pred_of_lt hij] at h1
    exact h1
  by_cases hm : m = j.pred (Fin.ne_zero_of_lt hij)
  · subst hm
    rw [bracketContract_apply_pred, Function.update_of_ne hp_ne.symm,
      bracketContract_apply_pred, Function.update_of_ne hri.symm, Function.update_of_ne hrj.symm]
  · rw [bracketContract_apply_of_ne _ hij hm]
    by_cases hmr : m = removeIdx i r hri
    · subst hmr
      rw [Function.update_self, succAbove_removeIdx i r hri, Function.update_self]
    · rw [Function.update_of_ne hmr, bracketContract_apply_of_ne x hij hm]
      have hne : i.succAbove m ≠ r := by
        intro h
        apply hmr
        apply Fin.succAbove_right_injective (p := i)
        rw [h, succAbove_removeIdx i r hri]
      rw [Function.update_of_ne hne]

omit [LeftLeibnizRing L] [LeftLeibnizAlgebra R L] in
private theorem removeNth_update_self {n : ℕ} (p : Fin (n + 1)) (x : Fin (n + 1) → L) (v : L) :
    p.removeNth (Function.update x p v) = p.removeNth x := by
  funext m
  simp only [Fin.removeNth_apply, Function.update_of_ne (Fin.succAbove_ne p m)]

omit [LeftLeibnizRing L] [LeftLeibnizAlgebra R L] in
private theorem removeNth_update_of_ne {n : ℕ} (x : Fin (n + 1) → L)
    {p r : Fin (n + 1)} (hrp : r ≠ p) (c : L) :
    p.removeNth (Function.update x r c) =
      Function.update (p.removeNth x) (removeIdx p r hrp) c := by
  ext m
  simp only [Fin.removeNth_apply, Function.update_apply]
  by_cases hmr : m = removeIdx p r hrp
  · subst hmr
    simp [succAbove_removeIdx p r hrp]
  · have hne : p.succAbove m ≠ r := by
      intro h
      apply hmr
      apply Fin.succAbove_right_injective (p := p)
      rw [h, succAbove_removeIdx p r hrp]
    simp only [hmr, hne, ↓reduceIte]

/-- Left-action slot map `C^n_Leib(L, V) → C^{n+1}_Leib(L, V)` for index `i : Fin n`. -/
def lactSlotMultilinear (B : LeibnizBimodule R L V) {n : ℕ}
    (f : LeibnizCochain R L V n) (i : Fin n) :
    LeibnizCochain R L V (n + 1) where
  toFun x := B.lact (x i.castSucc) (f (i.castSucc.removeNth x))
  map_update_add' x r a b := by
    obtain rfl : (‹DecidableEq (Fin (n + 1))› : DecidableEq (Fin (n + 1))) = instDecidableEqFin _ :=
      Subsingleton.elim _ _
    by_cases hr : r = i.castSucc
    · subst hr
      rw [Function.update_self, Function.update_self, Function.update_self,
        removeNth_update_self, removeNth_update_self, removeNth_update_self, map_add]
      rfl
    · rw [Function.update_of_ne (Ne.symm hr), Function.update_of_ne (Ne.symm hr),
        Function.update_of_ne (Ne.symm hr), removeNth_update_of_ne x hr,
        removeNth_update_of_ne x hr, removeNth_update_of_ne x hr, f.map_update_add, map_add]
  map_update_smul' x r c a := by
    obtain rfl : (‹DecidableEq (Fin (n + 1))› : DecidableEq (Fin (n + 1))) = instDecidableEqFin _ :=
      Subsingleton.elim _ _
    by_cases hr : r = i.castSucc
    · subst hr
      rw [Function.update_self, Function.update_self, removeNth_update_self,
        removeNth_update_self, map_smul]
      rfl
    · rw [Function.update_of_ne (Ne.symm hr), Function.update_of_ne (Ne.symm hr),
        removeNth_update_of_ne x hr, removeNth_update_of_ne x hr, f.map_update_smul, map_smul]

@[simp] theorem lactSlotMultilinear_apply (B : LeibnizBimodule R L V) {n : ℕ}
    (f : LeibnizCochain R L V n) (i : Fin n) (x : Fin (n + 1) → L) :
    lactSlotMultilinear B f i x = B.lact (x i.castSucc) (f (i.castSucc.removeNth x)) :=
  rfl

/-- Right-action slot map `C^n_Leib(L, V) → C^{n+1}_Leib(L, V)`. -/
def ractSlotMultilinear (B : LeibnizBimodule R L V) {n : ℕ}
    (f : LeibnizCochain R L V n) :
    LeibnizCochain R L V (n + 1) where
  toFun x := B.ract (f ((Fin.last n).removeNth x)) (x (Fin.last n))
  map_update_add' x r a b := by
    obtain rfl : (‹DecidableEq (Fin (n + 1))› : DecidableEq (Fin (n + 1))) = instDecidableEqFin _ :=
      Subsingleton.elim _ _
    by_cases hr : r = Fin.last n
    · subst hr
      rw [Function.update_self, Function.update_self, Function.update_self,
        removeNth_update_self, removeNth_update_self, removeNth_update_self, map_add]
    · rw [Function.update_of_ne (Ne.symm hr), Function.update_of_ne (Ne.symm hr),
        Function.update_of_ne (Ne.symm hr), removeNth_update_of_ne x hr,
        removeNth_update_of_ne x hr, removeNth_update_of_ne x hr, f.map_update_add, map_add]
      rfl
  map_update_smul' x r c a := by
    obtain rfl : (‹DecidableEq (Fin (n + 1))› : DecidableEq (Fin (n + 1))) = instDecidableEqFin _ :=
      Subsingleton.elim _ _
    by_cases hr : r = Fin.last n
    · subst hr
      rw [Function.update_self, Function.update_self, removeNth_update_self,
        removeNth_update_self, map_smul]
      rfl
    · rw [Function.update_of_ne (Ne.symm hr), Function.update_of_ne (Ne.symm hr),
        removeNth_update_of_ne x hr, removeNth_update_of_ne x hr, f.map_update_smul, map_smul]
      rfl

@[simp] theorem ractSlotMultilinear_apply (B : LeibnizBimodule R L V) {n : ℕ}
    (f : LeibnizCochain R L V n) (x : Fin (n + 1) → L) :
    ractSlotMultilinear B f x = B.ract (f ((Fin.last n).removeNth x)) (x (Fin.last n)) :=
  rfl

/-- Bracket-contraction slot map `C^n_Leib(L, V) → C^{n+1}_Leib(L, V)` for `i < j`. -/
def bracketContractSlotMultilinear {n : ℕ}
    (f : LeibnizCochain R L V n) {i j : Fin (n + 1)} (hij : i < j) :
    LeibnizCochain R L V (n + 1) where
  toFun x := f (bracketContract x hij)
  map_update_add' x r a b := by
    obtain rfl : (‹DecidableEq (Fin (n + 1))› : DecidableEq (Fin (n + 1))) = instDecidableEqFin _ :=
      Subsingleton.elim _ _
    by_cases hri : r = i
    · subst hri
      rw [bracketContract_update_eq, bracketContract_update_eq, bracketContract_update_eq,
        LeftLeibnizRing.add_lie, f.map_update_add]
    · by_cases hrj : r = j
      · subst hrj
        rw [bracketContract_update_right, bracketContract_update_right,
          bracketContract_update_right, LeftLeibnizRing.lie_add, f.map_update_add]
      · rw [bracketContract_update_other x hij hri hrj (a + b),
          bracketContract_update_other x hij hri hrj a,
          bracketContract_update_other x hij hri hrj b, f.map_update_add]
  map_update_smul' x r c a := by
    obtain rfl : (‹DecidableEq (Fin (n + 1))› : DecidableEq (Fin (n + 1))) = instDecidableEqFin _ :=
      Subsingleton.elim _ _
    by_cases hri : r = i
    · subst hri
      rw [bracketContract_update_eq, bracketContract_update_eq, LeftLeibnizAlgebra.smul_lie,
        f.map_update_smul]
    · by_cases hrj : r = j
      · subst hrj
        rw [bracketContract_update_right, bracketContract_update_right,
          LeftLeibnizAlgebra.lie_smul, f.map_update_smul]
      · rw [bracketContract_update_other x hij hri hrj (c • a),
          bracketContract_update_other x hij hri hrj a, f.map_update_smul]

@[simp] theorem bracketContractSlotMultilinear_apply {n : ℕ}
    (f : LeibnizCochain R L V n) {i j : Fin (n + 1)} (hij : i < j) (x : Fin (n + 1) → L) :
    bracketContractSlotMultilinear f hij x = f (bracketContract x hij) :=
  rfl

/-- The Loday–Pirashvili coboundary operator `δ^n : C^n_Leib(L, V) →ₗ[R] C^{n+1}_Leib(L, V)` in
arbitrary degree `n : ℕ`. -/
def leibnizCoboundary (B : LeibnizBimodule R L V) (n : ℕ) :
    LeibnizCochain R L V n →ₗ[R] LeibnizCochain R L V (n + 1) where
  toFun f :=
    (∑ i : Fin n, (-1 : ℤ) ^ (i : ℕ) • lactSlotMultilinear B f i) +
      (-1 : ℤ) ^ (n + 1) • ractSlotMultilinear B f +
      ∑ i : Fin (n + 1), ∑ j ∈ (Finset.Ioi i).attach,
        (-1 : ℤ) ^ ((i : ℕ) + 1) • bracketContractSlotMultilinear f (Finset.mem_Ioi.mp j.2)
  map_add' f g := by
    ext x
    simp only [add_apply, sum_apply, smul_apply, lactSlotMultilinear_apply,
      ractSlotMultilinear_apply, bracketContractSlotMultilinear_apply, map_add,
      LinearMap.add_apply, smul_add, Finset.sum_add_distrib]
    abel
  map_smul' r f := by
    ext x
    simp only [smul_apply, add_apply, sum_apply, RingHom.id_apply, lactSlotMultilinear_apply,
      ractSlotMultilinear_apply, bracketContractSlotMultilinear_apply, map_smul,
      LinearMap.smul_apply, smul_add, Finset.smul_sum, smul_comm r]

/-- Pointwise evaluation formula for `leibnizCoboundary B n f x`. -/
theorem leibnizCoboundary_apply (B : LeibnizBimodule R L V) (n : ℕ)
    (f : LeibnizCochain R L V n) (x : Fin (n + 1) → L) :
    leibnizCoboundary B n f x =
      (∑ i : Fin n, (-1 : ℤ) ^ (i : ℕ) • B.lact (x i.castSucc) (f (i.castSucc.removeNth x))) +
        (-1 : ℤ) ^ (n + 1) • B.ract (f ((Fin.last n).removeNth x)) (x (Fin.last n)) +
        ∑ i : Fin (n + 1), ∑ j ∈ (Finset.Ioi i).attach,
          (-1 : ℤ) ^ ((i : ℕ) + 1) • f (bracketContract x (Finset.mem_Ioi.mp j.2)) := by
  simp only [leibnizCoboundary, LinearMap.coe_mk, AddHom.coe_mk, add_apply, sum_apply, smul_apply,
    lactSlotMultilinear_apply, ractSlotMultilinear_apply, bracketContractSlotMultilinear_apply]

/-- In degree `0`, `leibnizCoboundary B 0` agrees with `B.d0` under `cochain0Equiv` and
`cochain1Equiv`. -/
theorem cochain1Equiv_leibnizCoboundary_zero (B : LeibnizBimodule R L V)
    (f : LeibnizCochain R L V 0) :
    cochain1Equiv R L V (leibnizCoboundary B 0 f) = B.d0 (cochain0Equiv R L V f) := by
  ext x
  have hattach0 : (Finset.Ioi (0 : Fin 1)).attach = ∅ := by decide
  simp only [cochain1Equiv_apply, leibnizCoboundary_apply, Finset.univ_eq_empty,
    Finset.sum_empty, zero_add, pow_one, neg_smul, one_smul, LeibnizBimodule.d0_apply,
    cochain0Equiv_apply]
  rw [Fin.sum_univ_one, hattach0, Finset.sum_empty, add_zero]
  congr 1
  exact congrArg (B.ract · x) (congrArg f (Subsingleton.elim _ _))

/-- In degree `1`, `leibnizCoboundary B 1` agrees with `B.d1` under `cochain1Equiv` and
`cochain2Equiv`. -/
theorem cochain2Equiv_leibnizCoboundary_one (B : LeibnizBimodule R L V)
    (f : LeibnizCochain R L V 1) :
    cochain2Equiv R L V (leibnizCoboundary B 1 f) = B.d1 (cochain1Equiv R L V f) := by
  ext x y
  have h01 : (0 : Fin 2) < 1 := by decide
  have hr0 : (0 : Fin 2).removeNth ![x, y] = fun _ ↦ y := by
    funext i; fin_cases i; rfl
  have hr1 : (Fin.last 1).removeNth ![x, y] = fun _ ↦ x := by
    funext i; fin_cases i; rfl
  have hb01 : bracketContract ![x, y] h01 = fun _ ↦ ⁅x, y⁆ := by
    funext i; fin_cases i
    simp [bracketContract, Function.update_self]
  have hs0 : (∑ j ∈ (Finset.Ioi (0 : Fin 2)).attach,
      (-1 : ℤ) ^ (((0 : Fin 2) : ℕ) + 1) •
        f (bracketContract ![x, y] (Finset.mem_Ioi.mp j.2))) = -f (fun _ ↦ ⁅x, y⁆) := by
    have hattach0 : (Finset.Ioi (0 : Fin 2)).attach = {⟨1, by decide⟩} := by decide
    rw [hattach0, Finset.sum_singleton]
    simp [hb01]
  have hs1 : (∑ j ∈ (Finset.Ioi (1 : Fin 2)).attach,
      (-1 : ℤ) ^ (((1 : Fin 2) : ℕ) + 1) •
        f (bracketContract ![x, y] (Finset.mem_Ioi.mp j.2))) = 0 := by
    have hattach1 : (Finset.Ioi (1 : Fin 2)).attach = ∅ := by decide
    rw [hattach1, Finset.sum_empty]
  simp only [cochain2Equiv_apply, leibnizCoboundary_apply, Fin.sum_univ_one, Fin.val_zero,
    pow_zero, one_zsmul, Fin.castSucc_zero, hr0, hr1, LeibnizBimodule.d1_apply, cochain1Equiv_apply,
    Matrix.cons_val_zero]
  rw [Fin.sum_univ_two, hs0, hs1]
  have hm2 : (-1 : ℤ) ^ (2 : ℕ) = 1 := rfl
  rw [hm2, one_zsmul, add_zero, ← sub_eq_add_neg]
  rfl

/-! ### Cartan formula and `δ^{n+1} ∘ δ^n = 0` -/

private def interiorProd (x : L) {n : ℕ} (f : LeibnizCochain R L V (n + 1)) :
    LeibnizCochain R L V n where
  toFun y := f (Fin.cons x y)
  map_update_add' y r a b := by
    obtain rfl : (‹DecidableEq (Fin n)› : DecidableEq (Fin n)) = instDecidableEqFin _ :=
      Subsingleton.elim _ _
    have hu : ∀ v : L, (Fin.cons x (Function.update y r v) : Fin (n + 1) → L) =
        Function.update (Fin.cons x y : Fin (n + 1) → L) r.succ v := by
      intro v; funext m
      refine Fin.cases ?_ ?_ m
      · simp [Function.update_of_ne (Fin.succ_ne_zero r).symm]
      · intro i; simp [Function.update_apply]
    rw [hu, hu, hu]
    exact f.map_update_add (Fin.cons x y) r.succ a b
  map_update_smul' y r c a := by
    obtain rfl : (‹DecidableEq (Fin n)› : DecidableEq (Fin n)) = instDecidableEqFin _ :=
      Subsingleton.elim _ _
    have hu : ∀ v : L, (Fin.cons x (Function.update y r v) : Fin (n + 1) → L) =
        Function.update (Fin.cons x y : Fin (n + 1) → L) r.succ v := by
      intro v; funext m
      refine Fin.cases ?_ ?_ m
      · simp [Function.update_of_ne (Fin.succ_ne_zero r).symm]
      · intro i; simp [Function.update_apply]
    rw [hu, hu]
    exact f.map_update_smul (Fin.cons x y) r.succ c a

private def lieDeriv (B : LeibnizBimodule R L V) (x : L) {n : ℕ}
    (f : LeibnizCochain R L V n) :
    LeibnizCochain R L V n where
  toFun y := B.lact x (f y) - ∑ k : Fin n, f (Function.update y k ⁅x, y k⁆)
  map_update_add' y r a b := by
    obtain rfl : (‹DecidableEq (Fin n)› : DecidableEq (Fin n)) = instDecidableEqFin _ :=
      Subsingleton.elim _ _
    simp only [f.map_update_add, map_add]
    have hsum : (∑ k : Fin n, f (Function.update (Function.update y r (a + b)) k
        ⁅x, Function.update y r (a + b) k⁆)) =
      (∑ k : Fin n, f (Function.update (Function.update y r a) k
        ⁅x, Function.update y r a k⁆)) +
      (∑ k : Fin n, f (Function.update (Function.update y r b) k
        ⁅x, Function.update y r b k⁆)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      by_cases hrk : r = k
      · subst hrk
        simp only [Function.update_self, Function.update_idem, LeftLeibnizRing.lie_add,
          f.map_update_add]
      · have hcomm : ∀ v w : L, Function.update (Function.update y r v) k w =
            Function.update (Function.update y k w) r v := by
          intro v w; funext m
          simp only [Function.update_apply]
          split_ifs <;> simp_all
        simp only [Function.update_of_ne (Ne.symm hrk)]
        rw [hcomm (a + b), hcomm a, hcomm b, f.map_update_add]
    rw [sub_add_sub_comm]
    congr 1
  map_update_smul' y r c a := by
    obtain rfl : (‹DecidableEq (Fin n)› : DecidableEq (Fin n)) = instDecidableEqFin _ :=
      Subsingleton.elim _ _
    simp only [f.map_update_smul, map_smul, RingHom.id_apply]
    have hsum : (∑ k : Fin n, f (Function.update (Function.update y r (c • a)) k
        ⁅x, Function.update y r (c • a) k⁆)) =
      c • (∑ k : Fin n, f (Function.update (Function.update y r a) k
        ⁅x, Function.update y r a k⁆)) := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      by_cases hrk : r = k
      · subst hrk
        simp only [Function.update_self, Function.update_idem, LeftLeibnizAlgebra.lie_smul,
          f.map_update_smul, RingHom.id_apply]
      · have hcomm : ∀ v w : L, Function.update (Function.update y r v) k w =
            Function.update (Function.update y k w) r v := by
          intro v w; funext m
          simp only [Function.update_apply]
          split_ifs <;> simp_all
        simp only [Function.update_of_ne (Ne.symm hrk)]
        rw [hcomm (c • a), hcomm a, f.map_update_smul, RingHom.id_apply]
    rw [smul_sub, hsum]

private theorem bracketContract_cons_zero {n : ℕ} (x : L) (y : Fin (n + 1) → L)
    (k : Fin (n + 1)) :
    bracketContract (Fin.cons x y : Fin (n + 2) → L) (Fin.succ_pos k) =
      Function.update y k ⁅x, y k⁆ := by
  funext m
  simp only [bracketContract, Function.update_apply, Fin.removeNth_apply, Fin.succAbove_zero,
    Fin.cons_zero, Fin.cons_succ, Fin.pred_succ]

private theorem succAbove_succ_zero {n : ℕ} (a : Fin (n + 1)) :
    a.succ.succAbove 0 = 0 := by
  apply Fin.ext
  simp [Fin.succAbove]

private theorem succAbove_succ_succ {n : ℕ} (a : Fin (n + 1)) (r : Fin n) :
    a.succ.succAbove r.succ = (a.succAbove r).succ := by
  apply Fin.ext
  simp only [Fin.succAbove, Fin.lt_def, Fin.val_succ, Fin.val_castSucc]
  split_ifs <;> simp only [Fin.val_castSucc, Fin.val_succ] <;> omega

private theorem bracketContract_cons_succ {n : ℕ} (x : L) (y : Fin (n + 1) → L)
    {a b : Fin (n + 1)} (hab : a < b) :
    bracketContract (Fin.cons x y : Fin (n + 2) → L) (Fin.succ_lt_succ_iff.mpr hab) =
      Fin.cons x (bracketContract y hab) := by
  funext m
  refine Fin.cases ?_ ?_ m
  · have hp : (b.succ).pred (Fin.ne_zero_of_lt (Fin.succ_lt_succ_iff.mpr hab)) ≠ 0 := by
      intro h
      have hv := congrArg Fin.val h
      simp only [Fin.val_pred, Fin.val_succ, Fin.val_zero] at hv
      have hb : 0 < (b : ℕ) := Fin.pos_of_ne_zero (Fin.ne_zero_of_lt hab)
      omega
    simp only [bracketContract, Function.update_of_ne hp.symm, Fin.removeNth_apply,
      succAbove_succ_zero, Fin.cons_zero]
  · intro r
    have hb : 0 < (b : ℕ) := Fin.pos_of_ne_zero (Fin.ne_zero_of_lt hab)
    have hr_eq : (r.succ = (b.succ).pred (Fin.ne_zero_of_lt (Fin.succ_lt_succ_iff.mpr hab))) ↔
        (r = b.pred (Fin.ne_zero_of_lt hab)) := by
      rw [Fin.ext_iff, Fin.ext_iff]
      simp only [Fin.val_succ, Fin.val_pred]
      omega
    simp only [bracketContract, Function.update_apply, Fin.removeNth_apply, succAbove_succ_succ,
      Fin.cons_succ, hr_eq]

private theorem neg_one_pow_succ_zsmul {M : Type*} [AddCommGroup M] (k : ℕ) (m : M) :
    (-1 : ℤ) ^ (k + 1) • m = -((-1 : ℤ) ^ k • m) := by
  rw [pow_succ', mul_smul, neg_one_zsmul]

private theorem cartan_identity (B : LeibnizBimodule R L V) (x : L) {n : ℕ}
    (g : LeibnizCochain R L V (n + 1)) :
    interiorProd x (leibnizCoboundary B (n + 1) g) +
      leibnizCoboundary B n (interiorProd x g) = lieDeriv B x g := by
  ext y
  let z : Fin (n + 2) → L := Fin.cons x y
  have hz0 : z 0 = x := rfl
  have hzsucc : ∀ k : Fin (n + 1), z k.succ = y k := fun _ ↦ rfl
  simp only [add_apply, interiorProd, MultilinearMap.coe_mk, leibnizCoboundary_apply, lieDeriv]
  change (∑ i : Fin (n + 1), (-1 : ℤ) ^ (i : ℕ) •
        B.lact (z i.castSucc) (g (i.castSucc.removeNth z))) +
      (-1 : ℤ) ^ (n + 1 + 1) • B.ract (g ((Fin.last (n + 1)).removeNth z)) (z (Fin.last (n + 1))) +
      (∑ i : Fin (n + 2), ∑ j ∈ (Finset.Ioi i).attach,
        (-1 : ℤ) ^ ((i : ℕ) + 1) • g (bracketContract z (Finset.mem_Ioi.mp j.2))) +
      ((∑ i : Fin n, (-1 : ℤ) ^ (i : ℕ) •
        B.lact (y i.castSucc) (g (Fin.cons x (i.castSucc.removeNth y)))) +
      (-1 : ℤ) ^ (n + 1) • B.ract (g (Fin.cons x ((Fin.last n).removeNth y))) (y (Fin.last n)) +
      ∑ i : Fin (n + 1), ∑ j ∈ (Finset.Ioi i).attach,
        (-1 : ℤ) ^ ((i : ℕ) + 1) • g (Fin.cons x (bracketContract y (Finset.mem_Ioi.mp j.2)))) =
      B.lact x (g y) - ∑ k : Fin (n + 1), g (Function.update y k ⁅x, y k⁆)
  rw [Fin.sum_univ_succ]
  have hl0 : (-1 : ℤ) ^ ((0 : Fin (n + 1)) : ℕ) •
      B.lact (z (0 : Fin (n + 1)).castSucc)
        (g ((0 : Fin (n + 1)).castSucc.removeNth z)) = B.lact x (g y) := by
    have hr0 : (0 : Fin (n + 2)).removeNth z = y := by
      funext m; rfl
    rw [Fin.val_zero, pow_zero, one_zsmul, Fin.castSucc_zero, hz0, hr0]
  have hl_tail : (∑ i : Fin n, (-1 : ℤ) ^ ((i.succ : Fin (n + 1)) : ℕ) •
      B.lact (z i.succ.castSucc) (g (i.succ.castSucc.removeNth z))) =
      -(∑ i : Fin n, (-1 : ℤ) ^ (i : ℕ) •
        B.lact (y i.castSucc) (g (Fin.cons x (i.castSucc.removeNth y)))) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hr : i.succ.castSucc.removeNth z =
        Fin.cons x (i.castSucc.removeNth y) := by
      funext m
      refine Fin.cases ?_ ?_ m
      · simp only [z, Fin.removeNth_apply, Fin.castSucc_succ, succAbove_succ_zero,
          Fin.cons_zero]
      · intro r
        simp only [z, Fin.removeNth_apply, Fin.castSucc_succ, succAbove_succ_succ,
          Fin.cons_succ]
    rw [hr, Fin.val_succ, neg_one_pow_succ_zsmul, Fin.castSucc_succ, hzsucc]
  have hr_term : (-1 : ℤ) ^ (n + 1 + 1) •
      B.ract (g ((Fin.last (n + 1)).removeNth z)) (z (Fin.last (n + 1))) =
      -((-1 : ℤ) ^ (n + 1) •
        B.ract (g (Fin.cons x ((Fin.last n).removeNth y))) (y (Fin.last n))) := by
    have hfl : Fin.last (n + 1) = (Fin.last n).succ := rfl
    have hr : (Fin.last (n + 1)).removeNth z =
        Fin.cons x ((Fin.last n).removeNth y) := by
      funext m
      refine Fin.cases ?_ ?_ m
      · simp only [z, Fin.removeNth_apply, hfl, succAbove_succ_zero, Fin.cons_zero]
      · intro r
        simp only [z, Fin.removeNth_apply, hfl, succAbove_succ_succ, Fin.cons_succ]
    rw [hr, hfl, hzsucc, neg_one_pow_succ_zsmul]
  rw [Fin.sum_univ_succ]
  have hb0 : (∑ j ∈ (Finset.Ioi (0 : Fin (n + 2))).attach,
      (-1 : ℤ) ^ (((0 : Fin (n + 2)) : ℕ) + 1) •
        g (bracketContract z (Finset.mem_Ioi.mp j.2))) =
      -(∑ k : Fin (n + 1), g (Function.update y k ⁅x, y k⁆)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_bij (fun j _ ↦ j.1.pred (Fin.ne_zero_of_lt (Finset.mem_Ioi.mp j.2)))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun j₁ _ j₂ _ h ↦ Subtype.ext (by
        have := congrArg Fin.succ h
        simpa using this))
      (fun k _ ↦ ⟨⟨k.succ, Finset.mem_Ioi.mpr (Fin.succ_pos k)⟩,
        Finset.mem_attach _ _, by simp⟩)
      (fun j _ ↦ ?_)
    have hj : j.1 = (j.1.pred (Fin.ne_zero_of_lt (Finset.mem_Ioi.mp j.2))).succ := by simp
    simp only [Fin.val_zero, zero_add, pow_one, neg_smul, one_smul]
    congr 2
    have hbc : bracketContract z (Finset.mem_Ioi.mp j.2) =
        bracketContract (Fin.cons x y : Fin (n + 2) → L)
          (Fin.succ_pos (j.1.pred (Fin.ne_zero_of_lt (Finset.mem_Ioi.mp j.2)))) := by
      congr 1
    rw [hbc, bracketContract_cons_zero]
  have hb_tail : (∑ a : Fin (n + 1), ∑ j ∈ (Finset.Ioi a.succ).attach,
      (-1 : ℤ) ^ ((a.succ : ℕ) + 1) •
        g (bracketContract z (Finset.mem_Ioi.mp j.2))) =
      -(∑ a : Fin (n + 1), ∑ b ∈ (Finset.Ioi a).attach,
        (-1 : ℤ) ^ ((a : ℕ) + 1) • g (Fin.cons x (bracketContract y (Finset.mem_Ioi.mp b.2)))) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_bij
      (fun j _ ↦ ⟨j.1.pred (Fin.ne_zero_of_lt (lt_trans (Fin.succ_pos a)
          (Finset.mem_Ioi.mp j.2))),
        Finset.mem_Ioi.mpr (by
          have hlt := Finset.mem_Ioi.mp j.2
          rw [← Fin.succ_lt_succ_iff]
          simpa using hlt)⟩)
      (fun _ _ ↦ Finset.mem_attach _ _)
      (fun j₁ _ j₂ _ h ↦ Subtype.ext (by
        have := congrArg (fun u : Finset.Ioi a ↦ u.1.succ) h
        simpa using this))
      (fun b _ ↦ ⟨⟨b.1.succ, Finset.mem_Ioi.mpr (Fin.succ_lt_succ_iff.mpr (Finset.mem_Ioi.mp b.2))⟩,
        Finset.mem_attach _ _, Subtype.ext (by simp)⟩)
      (fun j _ ↦ ?_)
    have hj : j.1 = (j.1.pred (Fin.ne_zero_of_lt (lt_trans (Fin.succ_pos a)
        (Finset.mem_Ioi.mp j.2)))).succ := by simp
    have hlt' : a < j.1.pred (Fin.ne_zero_of_lt (lt_trans (Fin.succ_pos a)
        (Finset.mem_Ioi.mp j.2))) := by
      rw [← Fin.succ_lt_succ_iff, ← hj]
      exact Finset.mem_Ioi.mp j.2
    rw [Fin.val_succ, neg_one_pow_succ_zsmul]
    congr 2
    have hbc : bracketContract z (Finset.mem_Ioi.mp j.2) =
        bracketContract (Fin.cons x y : Fin (n + 2) → L) (Fin.succ_lt_succ_iff.mpr hlt') := by
      congr 1
    rw [hbc, bracketContract_cons_succ]
  rw [hl0, hl_tail, hr_term, hb0, hb_tail]
  abel

private theorem lieDeriv_comm_coboundary (B : LeibnizBimodule R L V) (x : L) {n : ℕ}
    (f : LeibnizCochain R L V n) :
    lieDeriv B x (leibnizCoboundary B n f) = leibnizCoboundary B n (lieDeriv B x f) := by
  ext y
  simp only [lieDeriv, MultilinearMap.coe_mk, leibnizCoboundary_apply]
  have hL : B.lact x (∑ i : Fin n, (-1 : ℤ) ^ (i : ℕ) •
        B.lact (y i.castSucc) (f (i.castSucc.removeNth y))) -
      (∑ k : Fin (n + 1), ∑ i : Fin n, (-1 : ℤ) ^ (i : ℕ) •
        B.lact (Function.update y k ⁅x, y k⁆ i.castSucc)
          (f (i.castSucc.removeNth (Function.update y k ⁅x, y k⁆)))) =
      ∑ i : Fin n, (-1 : ℤ) ^ (i : ℕ) •
        B.lact (y i.castSucc) ((lieDeriv B x f) (i.castSucc.removeNth y)) := by
    rw [map_sum, Finset.sum_comm, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Fin.sum_univ_succAbove _ i.castSucc]
    simp only [Function.update_self, removeNth_update_self]
    have htail : (∑ r : Fin n, (-1 : ℤ) ^ (i : ℕ) •
        B.lact (Function.update y (i.castSucc.succAbove r)
            ⁅x, y (i.castSucc.succAbove r)⁆ i.castSucc)
          (f (i.castSucc.removeNth (Function.update y (i.castSucc.succAbove r)
            ⁅x, y (i.castSucc.succAbove r)⁆)))) =
        (-1 : ℤ) ^ (i : ℕ) • B.lact (y i.castSucc)
          (∑ r : Fin n, f (Function.update (i.castSucc.removeNth y) r
            ⁅x, (i.castSucc.removeNth y) r⁆)) := by
      rw [map_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      have hne : i.castSucc.succAbove r ≠ i.castSucc := Fin.succAbove_ne _ _
      rw [Function.update_of_ne hne.symm, removeNth_update_of_ne y hne, removeIdx_succAbove]
      rfl
    rw [htail, map_zsmul]
    dsimp only [lieDeriv, MultilinearMap.coe_mk]
    rw [B.lact_lact x (y i.castSucc), map_sub]
    simp only [smul_add, smul_sub]
    abel
  have hR : B.lact x ((-1 : ℤ) ^ (n + 1) •
        B.ract (f ((Fin.last n).removeNth y)) (y (Fin.last n))) -
      (∑ k : Fin (n + 1), (-1 : ℤ) ^ (n + 1) •
        B.ract (f ((Fin.last n).removeNth (Function.update y k ⁅x, y k⁆)))
          (Function.update y k ⁅x, y k⁆ (Fin.last n))) =
      (-1 : ℤ) ^ (n + 1) •
        B.ract ((lieDeriv B x f) ((Fin.last n).removeNth y)) (y (Fin.last n)) := by
    rw [Fin.sum_univ_succAbove _ (Fin.last n)]
    simp only [Function.update_self, removeNth_update_self]
    have htail : (∑ r : Fin n, (-1 : ℤ) ^ (n + 1) •
        B.ract (f ((Fin.last n).removeNth (Function.update y ((Fin.last n).succAbove r)
            ⁅x, y ((Fin.last n).succAbove r)⁆)))
          (Function.update y ((Fin.last n).succAbove r)
            ⁅x, y ((Fin.last n).succAbove r)⁆ (Fin.last n))) =
        (-1 : ℤ) ^ (n + 1) • B.ract
          (∑ r : Fin n, f (Function.update ((Fin.last n).removeNth y) r
            ⁅x, ((Fin.last n).removeNth y) r⁆)) (y (Fin.last n)) := by
      rw [map_sum, LinearMap.sum_apply, Finset.smul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      have hne : (Fin.last n).succAbove r ≠ Fin.last n := Fin.succAbove_ne _ _
      rw [Function.update_of_ne hne.symm, removeNth_update_of_ne y hne, removeIdx_succAbove]
      rfl
    rw [htail, map_zsmul]
    dsimp only [lieDeriv, MultilinearMap.coe_mk]
    rw [B.lact_ract, map_sub]
    simp only [LinearMap.sub_apply, smul_add, smul_sub]
    abel
  have hB : B.lact x (∑ i : Fin (n + 1), ∑ j ∈ (Finset.Ioi i).attach,
        (-1 : ℤ) ^ ((i : ℕ) + 1) • f (bracketContract y (Finset.mem_Ioi.mp j.2))) -
      (∑ k : Fin (n + 1), ∑ i : Fin (n + 1), ∑ j ∈ (Finset.Ioi i).attach,
        (-1 : ℤ) ^ ((i : ℕ) + 1) •
          f (bracketContract (Function.update y k ⁅x, y k⁆) (Finset.mem_Ioi.mp j.2))) =
      ∑ i : Fin (n + 1), ∑ j ∈ (Finset.Ioi i).attach,
        (-1 : ℤ) ^ ((i : ℕ) + 1) •
          (lieDeriv B x f) (bracketContract y (Finset.mem_Ioi.mp j.2)) := by
    rw [map_sum, Finset.sum_comm, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_sum, Finset.sum_comm, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hij : i < j.1 := Finset.mem_Ioi.mp j.2
    have hn_ne : n ≠ 0 := by
      have h1 : (i : ℕ) < (j.1 : ℕ) := hij
      have h2 : (j.1 : ℕ) < n + 1 := j.1.isLt
      omega
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn_ne
    let p : Fin (m + 1) := j.1.pred (Fin.ne_zero_of_lt hij)
    have hsplit : (∑ k : Fin (m + 2),
        f (bracketContract (Function.update y k ⁅x, y k⁆) hij)) =
        ∑ r : Fin (m + 1), f (Function.update (bracketContract y hij) r
          ⁅x, bracketContract y hij r⁆) := by
      rw [Fin.sum_univ_succAbove _ i,
        Fin.sum_univ_succAbove (fun r : Fin (m + 1) ↦
          f (bracketContract (Function.update y (i.succAbove r)
            ⁅x, y (i.succAbove r)⁆) hij)) p,
        Fin.sum_univ_succAbove _ p]
      have hi_term : f (bracketContract (Function.update y i ⁅x, y i⁆) hij) =
          f (Function.update (bracketContract y hij) p ⁅⁅x, y i⁆, y j.1⁆) := by
        rw [bracketContract_update_eq]
      have hj_term : f (bracketContract (Function.update y (i.succAbove p)
          ⁅x, y (i.succAbove p)⁆) hij) =
          f (Function.update (bracketContract y hij) p ⁅y i, ⁅x, y j.1⁆⁆) := by
        have hsp : i.succAbove p = j.1 := succAbove_pred_of_lt hij
        rw [hsp, bracketContract_update_right]
      have hp_rhs : f (Function.update (bracketContract y hij) p
          ⁅x, bracketContract y hij p⁆) =
          f (Function.update (bracketContract y hij) p ⁅x, ⁅y i, y j.1⁆⁆) := by
        rw [bracketContract_apply_pred]
      have hother : (∑ q : Fin m,
          f (bracketContract (Function.update y (i.succAbove (p.succAbove q))
            ⁅x, y (i.succAbove (p.succAbove q))⁆) hij)) =
          ∑ q : Fin m,
            f (Function.update (bracketContract y hij) (p.succAbove q)
              ⁅x, bracketContract y hij (p.succAbove q)⁆) := by
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        have hne_i : i.succAbove (p.succAbove q) ≠ i := Fin.succAbove_ne _ _
        have hne_j : i.succAbove (p.succAbove q) ≠ j.1 := by
          intro h
          have h1 : p.succAbove q = p := by
            apply Fin.succAbove_right_injective (p := i)
            rw [h, succAbove_pred_of_lt hij]
          exact Fin.succAbove_ne p q h1
        rw [bracketContract_update_other y hij hne_i hne_j, removeIdx_succAbove,
          bracketContract_apply_of_ne y hij (Fin.succAbove_ne p q)]
      rw [hi_term, hj_term, hp_rhs, hother, ← add_assoc, ← f.map_update_add, ← leibniz_lie]
    have hsum_smul : (∑ k : Fin (m + 2), (-1 : ℤ) ^ ((i : ℕ) + 1) •
        f (bracketContract (Function.update y k ⁅x, y k⁆) hij)) =
        (-1 : ℤ) ^ ((i : ℕ) + 1) • ∑ r : Fin (m + 1),
          f (Function.update (bracketContract y hij) r ⁅x, bracketContract y hij r⁆) := by
      rw [← Finset.smul_sum, hsplit]
    rw [hsum_smul, map_zsmul]
    simp only [lieDeriv, MultilinearMap.coe_mk, smul_sub]
  calc
    B.lact x ((∑ i : Fin n, (-1 : ℤ) ^ (i : ℕ) •
          B.lact (y i.castSucc) (f (i.castSucc.removeNth y))) +
        (-1 : ℤ) ^ (n + 1) • B.ract (f ((Fin.last n).removeNth y)) (y (Fin.last n)) +
        ∑ i : Fin (n + 1), ∑ j ∈ (Finset.Ioi i).attach,
          (-1 : ℤ) ^ ((i : ℕ) + 1) • f (bracketContract y (Finset.mem_Ioi.mp j.2))) -
      ∑ k : Fin (n + 1), ((∑ i : Fin n, (-1 : ℤ) ^ (i : ℕ) •
          B.lact (Function.update y k ⁅x, y k⁆ i.castSucc)
            (f (i.castSucc.removeNth (Function.update y k ⁅x, y k⁆)))) +
        (-1 : ℤ) ^ (n + 1) •
          B.ract (f ((Fin.last n).removeNth (Function.update y k ⁅x, y k⁆)))
            (Function.update y k ⁅x, y k⁆ (Fin.last n)) +
        ∑ i : Fin (n + 1), ∑ j ∈ (Finset.Ioi i).attach,
          (-1 : ℤ) ^ ((i : ℕ) + 1) •
            f (bracketContract (Function.update y k ⁅x, y k⁆) (Finset.mem_Ioi.mp j.2)))
      = (B.lact x (∑ i : Fin n, (-1 : ℤ) ^ (i : ℕ) •
            B.lact (y i.castSucc) (f (i.castSucc.removeNth y))) -
          ∑ k : Fin (n + 1), ∑ i : Fin n, (-1 : ℤ) ^ (i : ℕ) •
            B.lact (Function.update y k ⁅x, y k⁆ i.castSucc)
              (f (i.castSucc.removeNth (Function.update y k ⁅x, y k⁆)))) +
        (B.lact x ((-1 : ℤ) ^ (n + 1) •
            B.ract (f ((Fin.last n).removeNth y)) (y (Fin.last n))) -
          ∑ k : Fin (n + 1), (-1 : ℤ) ^ (n + 1) •
            B.ract (f ((Fin.last n).removeNth (Function.update y k ⁅x, y k⁆)))
              (Function.update y k ⁅x, y k⁆ (Fin.last n))) +
        (B.lact x (∑ i : Fin (n + 1), ∑ j ∈ (Finset.Ioi i).attach,
            (-1 : ℤ) ^ ((i : ℕ) + 1) • f (bracketContract y (Finset.mem_Ioi.mp j.2))) -
          ∑ k : Fin (n + 1), ∑ i : Fin (n + 1), ∑ j ∈ (Finset.Ioi i).attach,
            (-1 : ℤ) ^ ((i : ℕ) + 1) •
              f (bracketContract (Function.update y k ⁅x, y k⁆) (Finset.mem_Ioi.mp j.2))) := by
        simp only [map_add, Finset.sum_add_distrib]
        abel
    _ = _ := by
        rw [hL, hR, hB]
        simp only [lieDeriv, MultilinearMap.coe_mk]

/-- The Loday–Pirashvili coboundary satisfies `δ^{n+1} ∘ δ^n = 0` in every degree `n : ℕ`. -/
theorem leibnizCoboundary_comp_self (B : LeibnizBimodule R L V) (n : ℕ) :
    (leibnizCoboundary B (n + 1)).comp (leibnizCoboundary B n) = 0 := by
  induction n with
  | zero =>
    refine LinearMap.ext fun f ↦ ?_
    apply (cochain2Equiv R L V).injective
    rw [LinearMap.comp_apply, cochain2Equiv_leibnizCoboundary_one,
      cochain1Equiv_leibnizCoboundary_zero, ← LinearMap.comp_apply, B.d1_d0]
    simp
  | succ m ih =>
    ext f z
    simp only [LinearMap.comp_apply, LinearMap.zero_apply, zero_apply]
    have hz : z = Fin.cons (z 0) (Fin.tail z) := (Fin.cons_self_tail z).symm
    have hc1 : interiorProd (z 0) (leibnizCoboundary B (m + 2) (leibnizCoboundary B (m + 1) f)) =
        lieDeriv B (z 0) (leibnizCoboundary B (m + 1) f) -
          leibnizCoboundary B (m + 1) (interiorProd (z 0) (leibnizCoboundary B (m + 1) f)) :=
      eq_sub_of_add_eq (cartan_identity B (z 0) (leibnizCoboundary B (m + 1) f))
    have hc2 : interiorProd (z 0) (leibnizCoboundary B (m + 1) f) =
        lieDeriv B (z 0) f - leibnizCoboundary B m (interiorProd (z 0) f) :=
      eq_sub_of_add_eq (cartan_identity B (z 0) f)
    have h_eq : interiorProd (z 0) (leibnizCoboundary B (m + 2) (leibnizCoboundary B (m + 1) f)) =
        leibnizCoboundary B (m + 1) (leibnizCoboundary B m (interiorProd (z 0) f)) := by
      rw [hc1, lieDeriv_comm_coboundary, hc2, map_sub, sub_sub_cancel]
    calc
      leibnizCoboundary B (m + 2) (leibnizCoboundary B (m + 1) f) z
        = interiorProd (z 0) (leibnizCoboundary B (m + 2) (leibnizCoboundary B (m + 1) f))
            (Fin.tail z) := by
          conv_lhs => rw [hz]
          rfl
      _ = leibnizCoboundary B (m + 1) (leibnizCoboundary B m (interiorProd (z 0) f))
            (Fin.tail z) := by rw [h_eq]
      _ = ((leibnizCoboundary B (m + 1)).comp (leibnizCoboundary B m))
            (interiorProd (z 0) f) (Fin.tail z) := rfl
      _ = 0 := by rw [ih]; rfl

/-- Evaluation of `(leibnizCoboundary B (n + 1)) (leibnizCoboundary B n f)` is zero. -/
@[simp] theorem leibnizCoboundary_leibnizCoboundary (B : LeibnizBimodule R L V) (n : ℕ)
    (f : LeibnizCochain R L V n) :
    leibnizCoboundary B (n + 1) (leibnizCoboundary B n f) = 0 :=
  LinearMap.congr_fun (leibnizCoboundary_comp_self B n) f

/-- The `R`-submodule of `n`-cocycles `Z^n_Leib(L, V) = ker(δ^n)`. -/
def LeibnizCocycle (B : LeibnizBimodule R L V) (n : ℕ) :
    Submodule R (LeibnizCochain R L V n) :=
  LinearMap.ker (leibnizCoboundary B n)

/-- The `R`-submodule of `(n + 1)`-coboundaries `B^{n+1}_Leib(L, V) = range(δ^n)`. -/
def LeibnizCoboundarySubmodule (B : LeibnizBimodule R L V) (n : ℕ) :
    Submodule R (LeibnizCochain R L V (n + 1)) :=
  LinearMap.range (leibnizCoboundary B n)

/-- Every `(n + 1)`-coboundary is an `(n + 1)`-cocycle. -/
theorem leibnizCoboundarySubmodule_le_cocycle (B : LeibnizBimodule R L V) (n : ℕ) :
    LeibnizCoboundarySubmodule B n ≤ LeibnizCocycle B (n + 1) := by
  rintro _ ⟨f, rfl⟩
  simp [LeibnizCocycle]

/-- All-degree Loday–Pirashvili cohomology `H^{n+1}_Leib(L, V)`. -/
abbrev LeibnizCohomology (B : LeibnizBimodule R L V) (n : ℕ) : Type (max v w) :=
  LeibnizCocycle B (n + 1) ⧸
    (LeibnizCoboundarySubmodule B n).comap (LeibnizCocycle B (n + 1)).subtype

/-- Quotient map from `(n + 1)`-cocycles to `LeibnizCohomology B n`. -/
def mkLeibnizCohomology (B : LeibnizBimodule R L V) (n : ℕ)
    (f : LeibnizCocycle B (n + 1)) : LeibnizCohomology B n :=
  Submodule.Quotient.mk f

/-- Two `(n + 1)`-cocycles define the same class in `LeibnizCohomology B n` iff their difference is
a coboundary. -/
theorem mkLeibnizCohomology_eq_iff (B : LeibnizBimodule R L V) (n : ℕ)
    (f g : LeibnizCocycle B (n + 1)) :
    mkLeibnizCohomology B n f = mkLeibnizCohomology B n g ↔
      ∃ h : LeibnizCochain R L V n,
        leibnizCoboundary B n h = (f : LeibnizCochain R L V (n + 1)) - g := by
  rw [mkLeibnizCohomology, mkLeibnizCohomology, Submodule.Quotient.eq, Submodule.mem_comap,
    Submodule.coe_subtype, Submodule.coe_sub, LeibnizCoboundarySubmodule, LinearMap.mem_range]

end Coboundary

/-! ### Section 3.1: Cochain complex and cohomology of a modified Rota–Baxter operator -/

section OperatorCohomology

/-- Definition 3.1: The `n`-cochains `C^n_MO(L, V) = C^n_Leib(L_K, V)` of a modified Rota–Baxter
operator `K` on `L` with coefficients in a representation `(V, K_V)`. -/
abbrev OpCochain (R : Type u) (L : Type v) (V : Type w) [CommRing R]
    [AddCommGroup L] [Module R L] [AddCommGroup V] [Module R V] (n : ℕ) : Type (max v w) :=
  LeibnizCochain R L V n

variable {R : Type u} {L : Type v} {V : Type w} [CommRing R]
variable [LeftLeibnizRing L] [LeftLeibnizAlgebra R L] [AddCommGroup V] [Module R V]

/-- Canonical `R`-linear equivalence identifying `OpCochain R L V n` with
`LeibnizCochain R (TwistedLeibniz hK) V n`. -/
def twistedCochainEquiv {wt : R} {K : L →ₗ[R] L} (hK : IsModifiedRotaBaxterOp wt K)
    (n : ℕ) : OpCochain R L V n ≃ₗ[R] LeibnizCochain R (TwistedLeibniz hK) V n where
  toFun f :=
    { toFun := fun x ↦ f (fun i ↦ TwistedLeibniz.toTwisted hK (x i))
      map_update_add' := fun _ r _ _ ↦ f.map_update_add _ r _ _
      map_update_smul' := fun _ r _ _ ↦ f.map_update_smul _ r _ _ }
  invFun g :=
    { toFun := fun x ↦ g (fun i ↦ TwistedLeibniz.ofTwisted hK (x i))
      map_update_add' := fun _ r _ _ ↦ g.map_update_add _ r _ _
      map_update_smul' := fun _ r _ _ ↦ g.map_update_smul _ r _ _ }
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

/-- Evaluation of `twistedCochainEquiv`. -/
@[simp] theorem twistedCochainEquiv_apply {wt : R} {K : L →ₗ[R] L}
    (hK : IsModifiedRotaBaxterOp wt K) (n : ℕ) (f : OpCochain R L V n)
    (x : Fin n → TwistedLeibniz hK) :
    twistedCochainEquiv hK n f x = f (fun i ↦ TwistedLeibniz.toTwisted hK (x i)) := rfl

/-- Evaluation of `(twistedCochainEquiv hK n).symm`. -/
@[simp] theorem twistedCochainEquiv_symm_apply {wt : R} {K : L →ₗ[R] L}
    (hK : IsModifiedRotaBaxterOp wt K) (n : ℕ)
    (g : LeibnizCochain R (TwistedLeibniz hK) V n) (x : Fin n → L) :
    (twistedCochainEquiv hK n).symm g x = g (fun i ↦ TwistedLeibniz.ofTwisted hK (x i)) := rfl

/-- Helper inserting `⁅x i, x j⁆_K = ⁅K (x i), x j⁆ + ⁅x i, K (x j)⁆` at position `j - 1` of
`i.removeNth x` for `i < j` in `Fin (n + 1)`. -/
def twistedBracketContract {wt : R} (K : L →ₗ[R] L) (_hK : IsModifiedRotaBaxterOp wt K)
    {n : ℕ} (x : Fin (n + 1) → L) {i j : Fin (n + 1)} (hij : i < j) : Fin n → L :=
  Function.update (i.removeNth x) (j.pred (Fin.ne_zero_of_lt hij))
    (⁅K (x i), x j⁆ + ⁅x i, K (x j)⁆)

/-- Definitional unfolding of `twistedBracketContract`. -/
theorem twistedBracketContract_def {wt : R} (K : L →ₗ[R] L) (hK : IsModifiedRotaBaxterOp wt K)
    {n : ℕ} (x : Fin (n + 1) → L) {i j : Fin (n + 1)} (hij : i < j) :
    twistedBracketContract K hK x hij =
      Function.update (i.removeNth x) (j.pred (Fin.ne_zero_of_lt hij))
        (⁅K (x i), x j⁆ + ⁅x i, K (x j)⁆) := rfl

/-- Definition 3.1: The differential `∂^n : C^n_MO(L, V) →ₗ[R] C^{n+1}_MO(L, V)` defined as the
Loday–Pirashvili coboundary of the twisted Leibniz algebra `(L_K, [·, ·]_K)` with coefficients in
the twisted representation `(V, ρ_K^L, ρ_K^R, K_V)`. -/
def opCoboundary {wt : R} {K : L →ₗ[R] L} (hK : IsModifiedRotaBaxterOp wt K)
    (rep : ModifiedRotaBaxterRep R V wt K) (n : ℕ) :
    OpCochain R L V n →ₗ[R] OpCochain R L V (n + 1) :=
  (twistedCochainEquiv hK (n + 1)).symm.toLinearMap.comp
    ((leibnizCoboundary (rep.twisted hK).toLeibnizBimodule n).comp
      (twistedCochainEquiv hK n).toLinearMap)

/-- Pointwise evaluation formula for `opCoboundary` in terms of `rep.lact`, `rep.ract`, `rep.opV`,
and `K`. -/
theorem opCoboundary_apply {wt : R} {K : L →ₗ[R] L} (hK : IsModifiedRotaBaxterOp wt K)
    (rep : ModifiedRotaBaxterRep R V wt K) (n : ℕ)
    (f : OpCochain R L V n) (x : Fin (n + 1) → L) :
    opCoboundary hK rep n f x =
      (∑ i : Fin n, (-1 : ℤ) ^ (i : ℕ) •
        (rep.lact (K (x i.castSucc)) (f (i.castSucc.removeNth x)) -
          rep.opV (rep.lact (x i.castSucc) (f (i.castSucc.removeNth x))))) +
        (-1 : ℤ) ^ (n + 1) •
          (rep.ract (f ((Fin.last n).removeNth x)) (K (x (Fin.last n))) -
            rep.opV (rep.ract (f ((Fin.last n).removeNth x)) (x (Fin.last n)))) +
        ∑ i : Fin (n + 1), ∑ j ∈ (Finset.Ioi i).attach,
          (-1 : ℤ) ^ ((i : ℕ) + 1) •
            f (twistedBracketContract K hK x (Finset.mem_Ioi.mp j.2)) := by
  simp only [opCoboundary, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    twistedCochainEquiv_symm_apply]
  rw [leibnizCoboundary_apply (B := (rep.twisted hK).toLeibnizBimodule)]
  simp only [twistedCochainEquiv_apply, ModifiedRotaBaxterRep.twisted_lact_apply,
    ModifiedRotaBaxterRep.twisted_ract_apply]
  rfl

/-- Definition 3.1: `∂^{n+1} ∘ ∂^n = 0` for the operator cochain complex `C^•_MO(L, V)`. -/
theorem opCoboundary_comp_self {wt : R} {K : L →ₗ[R] L} (hK : IsModifiedRotaBaxterOp wt K)
    (rep : ModifiedRotaBaxterRep R V wt K) (n : ℕ) :
    (opCoboundary hK rep (n + 1)).comp (opCoboundary hK rep n) = 0 := by
  refine LinearMap.ext fun f ↦ ?_
  simp only [opCoboundary, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.apply_symm_apply, leibnizCoboundary_leibnizCoboundary, map_zero,
    LinearMap.zero_apply]

/-- Evaluation of `∂^{n+1} (∂^n f)` is zero. -/
@[simp] theorem opCoboundary_opCoboundary {wt : R} {K : L →ₗ[R] L}
    (hK : IsModifiedRotaBaxterOp wt K) (rep : ModifiedRotaBaxterRep R V wt K) (n : ℕ)
    (f : OpCochain R L V n) :
    opCoboundary hK rep (n + 1) (opCoboundary hK rep n f) = 0 :=
  LinearMap.congr_fun (opCoboundary_comp_self hK rep n) f

/-- The `R`-submodule of `n`-cocycles `Z^n_MO(L, V) = ker(∂^n)`. -/
noncomputable def OpCocycle {wt : R} {K : L →ₗ[R] L} (hK : IsModifiedRotaBaxterOp wt K)
    (rep : ModifiedRotaBaxterRep R V wt K) (n : ℕ) :
    Submodule R (OpCochain R L V n) :=
  LinearMap.ker (opCoboundary hK rep n)

/-- Membership in `OpCocycle` is vanishing under `opCoboundary`. -/
@[simp] theorem mem_OpCocycle_iff {wt : R} {K : L →ₗ[R] L} (hK : IsModifiedRotaBaxterOp wt K)
    (rep : ModifiedRotaBaxterRep R V wt K) (n : ℕ) (f : OpCochain R L V n) :
    f ∈ OpCocycle hK rep n ↔ opCoboundary hK rep n f = 0 :=
  Iff.rfl

/-- The `R`-submodule of `(n + 1)`-coboundaries `B^{n+1}_MO(L, V) = range(∂^n)`. -/
noncomputable def OpCoboundarySubmodule {wt : R} {K : L →ₗ[R] L} (hK : IsModifiedRotaBaxterOp wt K)
    (rep : ModifiedRotaBaxterRep R V wt K) (n : ℕ) :
    Submodule R (OpCochain R L V (n + 1)) :=
  LinearMap.range (opCoboundary hK rep n)

/-- Membership in `OpCoboundarySubmodule` is lying in the image of `opCoboundary`. -/
@[simp] theorem mem_OpCoboundarySubmodule_iff {wt : R} {K : L →ₗ[R] L}
    (hK : IsModifiedRotaBaxterOp wt K) (rep : ModifiedRotaBaxterRep R V wt K) (n : ℕ)
    (f : OpCochain R L V (n + 1)) :
    f ∈ OpCoboundarySubmodule hK rep n ↔
      ∃ g : OpCochain R L V n, opCoboundary hK rep n g = f :=
  Iff.rfl

/-- Membership in `LeibnizCoboundarySubmodule` is lying in the image of `leibnizCoboundary`. -/
@[simp] theorem mem_LeibnizCoboundarySubmodule_iff (B : LeibnizBimodule R L V) (n : ℕ)
    (f : LeibnizCochain R L V (n + 1)) :
    f ∈ LeibnizCoboundarySubmodule B n ↔
      ∃ g : LeibnizCochain R L V n, leibnizCoboundary B n g = f :=
  Iff.rfl

/-- Definition 3.1: The cohomology `H^{n+1}_MO(L, V)` of a modified Rota–Baxter operator `K`. -/
abbrev OpCohomology {wt : R} {K : L →ₗ[R] L} (hK : IsModifiedRotaBaxterOp wt K)
    (rep : ModifiedRotaBaxterRep R V wt K) (n : ℕ) : Type (max v w) :=
  OpCocycle hK rep (n + 1) ⧸
    (OpCoboundarySubmodule hK rep n).comap (OpCocycle hK rep (n + 1)).subtype

/-- Quotient map from `(n + 1)`-cocycles to `OpCohomology`. -/
noncomputable def mkOpCohomology {wt : R} {K : L →ₗ[R] L} (hK : IsModifiedRotaBaxterOp wt K)
    (rep : ModifiedRotaBaxterRep R V wt K) (n : ℕ)
    (f : OpCocycle hK rep (n + 1)) : OpCohomology hK rep n :=
  Submodule.Quotient.mk f

/-- Two `(n + 1)`-cocycles represent the same class in `OpCohomology` iff their difference lies in
the image of `∂^n`. -/
theorem mkOpCohomology_eq_iff {wt : R} {K : L →ₗ[R] L} (hK : IsModifiedRotaBaxterOp wt K)
    (rep : ModifiedRotaBaxterRep R V wt K) (n : ℕ)
    (x y : OpCocycle hK rep (n + 1)) :
    mkOpCohomology hK rep n x = mkOpCohomology hK rep n y ↔
      ∃ z : OpCochain R L V n,
        opCoboundary hK rep n z = (x : OpCochain R L V (n + 1)) - y := by
  rw [mkOpCohomology, mkOpCohomology, Submodule.Quotient.eq, Submodule.mem_comap,
    Submodule.coe_subtype, Submodule.coe_sub, OpCoboundarySubmodule, LinearMap.mem_range]

end OperatorCohomology

end Papers.arxiv_2211_09991
