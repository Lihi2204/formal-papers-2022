module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. Mahesh Krishna, "Algebraic And\^o
   Dilation", arXiv:2210.11310, https://arxiv.org/abs/2210.11310 (DOI:
   10.2298/FIL2322401M). Original paper copyright (c) 2022 K. Mahesh Krishna, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original author is implied. See README.md.
-/

public import Mathlib.Algebra.DirectSum.Module
public import Papers.arxiv_2210_11310.Defs

/-!
# Algebraic Sz.-Nagy Dilation (Bhat–De–Rakshit Dilation)

This module formalizes the Bhat–De–Rakshit algebraic Sz.-Nagy dilation theorem over general
left modules `[Ring R] [AddCommGroup V] [Module R V]`, constructing the injective shift operator
`bhatShift` on the countable direct sum `⨁ _ : ℕ, V` and establishing the algebraic dilation
equation for all powers `n : ℕ`, together with a concrete witness on `Fin 2 → ℚ`.

## Main declarations

* `Papers.arxiv_2210_11310.bhatShift`, `Papers.arxiv_2210_11310.bhatShift_def`,
  `Papers.arxiv_2210_11310.bhatShift_lof_zero`, `Papers.arxiv_2210_11310.bhatShift_lof_succ`:
  the Bhat–De–Rakshit shift operator on `⨁ _ : ℕ, V` and its action on direct-sum generators.
* `Papers.arxiv_2210_11310.bhatShift_apply_eq`, `Papers.arxiv_2210_11310.bhatShift_apply_zero`,
  `Papers.arxiv_2210_11310.bhatShift_apply_one`,
  `Papers.arxiv_2210_11310.bhatShift_apply_add_two`,
  `Papers.arxiv_2210_11310.bhatShift_pow_apply_zero`: coordinatewise evaluation and
  power-compression formulas.
* `Papers.arxiv_2210_11310.bhatShift_injective`: injectivity of `bhatShift T`.
* `Papers.arxiv_2210_11310.isAlgebraicDilation_bhatShift`,
  `Papers.arxiv_2210_11310.algebraic_szNagy_dilation`: the algebraic Sz.-Nagy /
  Bhat–De–Rakshit dilation theorem over an arbitrary ring `R`.
* `Papers.arxiv_2210_11310.algebraic_szNagy_dilation_witness_fin2_rat`: concrete witness on
  `Fin 2 → ℚ` dilating a nonzero, non-injective nilpotent shift to an injective operator.

## Source correspondence

* `ANDO.tex` (`arXiv:2210.11310`):
  - Section 2: `bhatShift`, `bhatShift_injective`,
    `isAlgebraicDilation_bhatShift`, and `algebraic_szNagy_dilation`
    (generalized from vector spaces over a field to modules over an arbitrary ring `[Ring R]`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2210_11310

open scoped DirectSum

universe u v

section AlgebraicBhat

variable {R : Type v} {V : Type u} [Ring R] [AddCommGroup V] [Module R V]

/-- The Bhat–De–Rakshit injective shift operator on `⨁ _ : ℕ, V` associated to an `R`-linear
endomorphism `T : V →ₗ[R] V`, sending coordinate `0` to `(T (x 0), x 0 - T (x 0))` in coordinates
`0` and `1` and shifting each coordinate `n + 1` to `n + 2`. -/
def bhatShift (T : V →ₗ[R] V) : (⨁ _ : ℕ, V) →ₗ[R] (⨁ _ : ℕ, V) :=
  DirectSum.toModule R ℕ (⨁ _ : ℕ, V)
    (fun
      | 0 => DirectSum.lof R ℕ (fun _ ↦ V) 0 ∘ₗ T +
          DirectSum.lof R ℕ (fun _ ↦ V) 1 ∘ₗ (LinearMap.id - T)
      | n + 1 => DirectSum.lof R ℕ (fun _ ↦ V) (n + 2) :
      ℕ → V →ₗ[R] ⨁ _ : ℕ, V)

/-- Definitional expansion of `bhatShift`. -/
theorem bhatShift_def (T : V →ₗ[R] V) :
    bhatShift T = DirectSum.toModule R ℕ (⨁ _ : ℕ, V)
      (fun
        | 0 => DirectSum.lof R ℕ (fun _ ↦ V) 0 ∘ₗ T +
            DirectSum.lof R ℕ (fun _ ↦ V) 1 ∘ₗ (LinearMap.id - T)
        | n + 1 => DirectSum.lof R ℕ (fun _ ↦ V) (n + 2) :
        ℕ → V →ₗ[R] ⨁ _ : ℕ, V) :=
  rfl

/-- Action of `bhatShift T` on the `0`-th coordinate inclusion. -/
@[simp]
theorem bhatShift_lof_zero (T : V →ₗ[R] V) (x : V) :
    bhatShift T (DirectSum.lof R ℕ (fun _ ↦ V) 0 x) =
      DirectSum.lof R ℕ (fun _ ↦ V) 0 (T x) +
        DirectSum.lof R ℕ (fun _ ↦ V) 1 (x - T x) := by
  rw [bhatShift_def, DirectSum.toModule_lof]
  rfl

/-- Action of `bhatShift T` on the `(n + 1)`-th coordinate inclusion. -/
@[simp]
theorem bhatShift_lof_succ (T : V →ₗ[R] V) (n : ℕ) (x : V) :
    bhatShift T (DirectSum.lof R ℕ (fun _ ↦ V) (n + 1) x) =
      DirectSum.lof R ℕ (fun _ ↦ V) (n + 2) x := by
  rw [bhatShift_def, DirectSum.toModule_lof]

/-- Coordinatewise evaluation formula for `bhatShift T y` at index `k : ℕ`. -/
theorem bhatShift_apply_eq (T : V →ₗ[R] V) (y : ⨁ _ : ℕ, V) (k : ℕ) :
    (bhatShift T y) k = match k with
      | 0 => T (y 0)
      | 1 => y 0 - T (y 0)
      | n + 2 => y (n + 1) := by
  induction y using DirectSum.induction_on with
  | zero => rcases k with _ | _ | k <;> simp
  | of i x =>
    cases i with
    | zero =>
      rw [← DirectSum.lof_eq_of R, bhatShift_lof_zero]
      rcases k with _ | _ | k <;> simp [DirectSum.lof_eq_of, DirectSum.of_apply]
    | succ m =>
      rw [← DirectSum.lof_eq_of R, bhatShift_lof_succ]
      rcases k with _ | _ | k <;> simp [DirectSum.lof_eq_of, DirectSum.of_apply]
  | add a b ha hb =>
    simp only [map_add, DirectSum.add_apply, ha, hb]
    rcases k with _ | _ | k <;> simp [sub_add_sub_comm]

/-- Coordinate `0` of `bhatShift T y` equals `T (y 0)`. -/
@[simp]
theorem bhatShift_apply_zero (T : V →ₗ[R] V) (y : ⨁ _ : ℕ, V) :
    (bhatShift T y) 0 = T (y 0) :=
  bhatShift_apply_eq T y 0

/-- Coordinate `1` of `bhatShift T y` equals `y 0 - T (y 0)`. -/
@[simp]
theorem bhatShift_apply_one (T : V →ₗ[R] V) (y : ⨁ _ : ℕ, V) :
    (bhatShift T y) 1 = y 0 - T (y 0) :=
  bhatShift_apply_eq T y 1

/-- Coordinate `n + 2` of `bhatShift T y` equals `y (n + 1)`. -/
@[simp]
theorem bhatShift_apply_add_two (T : V →ₗ[R] V) (y : ⨁ _ : ℕ, V) (n : ℕ) :
    (bhatShift T y) (n + 2) = y (n + 1) :=
  bhatShift_apply_eq T y (n + 2)

/-- For any `n : ℕ` and `y : ⨁ _ : ℕ, V`, coordinate `0` of `(bhatShift T ^ n) y`
equals `(T ^ n) (y 0)`. -/
@[simp]
theorem bhatShift_pow_apply_zero (T : V →ₗ[R] V) (n : ℕ) (y : ⨁ _ : ℕ, V) :
    ((bhatShift T ^ n) y) 0 = (T ^ n) (y 0) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Module.End.mul_eq_comp, LinearMap.comp_apply, bhatShift_apply_zero, ih,
      ← LinearMap.comp_apply, ← Module.End.mul_eq_comp, ← pow_succ']

/-- For every `R`-linear endomorphism `T : V →ₗ[R] V`, `bhatShift T` is injective. -/
theorem bhatShift_injective (T : V →ₗ[R] V) : Function.Injective (bhatShift T) := by
  rw [injective_iff_map_eq_zero]
  intro y hy
  refine DirectSum.ext_component R fun k ↦ ?_
  cases k with
  | zero =>
    have h0 : T (y 0) = 0 := by
      simpa using congrArg (fun f : ⨁ _ : ℕ, V ↦ f 0) hy
    have h1 : y 0 - T (y 0) = 0 := by
      simpa using congrArg (fun f : ⨁ _ : ℕ, V ↦ f 1) hy
    change y 0 = 0
    exact (sub_eq_zero.mp h1).trans h0
  | succ m =>
    have hm : (bhatShift T y) (m + 2) = 0 := by
      simpa using congrArg (fun f : ⨁ _ : ℕ, V ↦ f (m + 2)) hy
    rw [bhatShift_apply_add_two] at hm
    simpa [← DirectSum.apply_eq_component] using hm

/-- `bhatShift T` on `⨁ _ : ℕ, V`, together with the coordinate-`0` inclusion and
projection, forms an algebraic dilation of `T : V →ₗ[R] V`. -/
theorem isAlgebraicDilation_bhatShift (T : V →ₗ[R] V) :
    IsAlgebraicDilation T (DirectSum.lof R ℕ (fun _ ↦ V) 0)
      (DirectSum.component R ℕ (fun _ ↦ V) 0) (bhatShift T) := by
  refine isAlgebraicDilation_iff.mpr ⟨DirectSum.of_injective 0,
    DirectSum.component_comp_lof_same R 0, bhatShift_injective T, fun n ↦ ?_⟩
  ext x
  simp [← DirectSum.apply_eq_component]

/-- **Algebraic Sz.-Nagy dilation (Bhat–De–Rakshit dilation).** Any `R`-linear endomorphism
`T : V →ₗ[R] V` of a left `R`-module `V : Type u` admits an algebraic dilation `(W, I, P, U)`
on an `R`-module `W : Type u`. -/
theorem algebraic_szNagy_dilation (T : V →ₗ[R] V) :
    ∃ (W : Type u) (_ : AddCommGroup W) (_ : Module R W)
      (I : V →ₗ[R] W) (P : W →ₗ[R] V) (U : W →ₗ[R] W),
      IsAlgebraicDilation T I P U :=
  ⟨⨁ _ : ℕ, V, inferInstance, inferInstance,
    DirectSum.lof R ℕ (fun _ ↦ V) 0,
    DirectSum.component R ℕ (fun _ ↦ V) 0,
    bhatShift T,
    isAlgebraicDilation_bhatShift T⟩

end AlgebraicBhat

section Witness

/-- Concrete non-vacuous witness of `isAlgebraicDilation_bhatShift` on `Fin 2 → ℚ`
for the nonzero, non-injective nilpotent shift `v ↦ ![v 1, 0]`, showing that
`bhatShift T` dilates a non-injective endomorphism to an injective operator. -/
theorem algebraic_szNagy_dilation_witness_fin2_rat :
    let T : (Fin 2 → ℚ) →ₗ[ℚ] (Fin 2 → ℚ) :=
      { toFun := fun v ↦ ![v 1, 0]
        map_add' := fun _ _ ↦ funext (Fin.forall_fin_two.2 ⟨rfl, (add_zero (0 : ℚ)).symm⟩)
        map_smul' := fun c _ ↦ funext (Fin.forall_fin_two.2 ⟨rfl, (smul_zero c).symm⟩) }
    T ≠ 0 ∧ T ^ 2 = 0 ∧ ¬ Function.Injective T ∧
      IsAlgebraicDilation T (DirectSum.lof ℚ ℕ (fun _ ↦ Fin 2 → ℚ) 0)
        (DirectSum.component ℚ ℕ (fun _ ↦ Fin 2 → ℚ) 0) (bhatShift T) := by
  intro T
  refine ⟨?_, ?_, ?_, isAlgebraicDilation_bhatShift T⟩
  · intro hT
    have h0 : T ![0, 1] 0 = 0 := by
      simp [hT]
    simp [T] at h0
  · ext v i
    match i with
    | ⟨0, _⟩ => simp [T, pow_two]
    | ⟨1, _⟩ => simp [T, pow_two]
  · intro hinj
    have hEq : T ![1, 0] = T 0 := by
      ext i
      match i with
      | ⟨0, _⟩ => simp [T]
      | ⟨1, _⟩ => simp [T]
    have hArg := congrArg (fun v : Fin 2 → ℚ ↦ v 0) (hinj hEq)
    simp at hArg

end Witness

end Papers.arxiv_2210_11310
