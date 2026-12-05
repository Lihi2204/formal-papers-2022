module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert R. Bruner, Daniel C. Isaksen, "Jeff
   Smith's Theory of Ideals", arXiv:2208.07941 (v1), https://arxiv.org/abs/2208.07941. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.TrivSqZeroExt.Basic
public import Mathlib.CategoryTheory.Monoidal.Internal.Module
public import Papers.arxiv_2208_07941.EnrichedIdeal
public import TauCeti.Algebra.Homology.DG.Algebra.Defs

/-!
# Square-Zero DG Extension Characterization of Smith-Centrality

This module formalizes Section 4, Item 7 of Bruner and Isaksen's *Jeff Smith's Theory of Ideals*
(`arXiv:2208.07941v1`) under standard Lean axioms.

Given a `k`-algebra `A`, an `(A, A)`-bimodule `M`, and a `k`-linear map `j : M →ₗ[k] A`, the
trivial square-zero extension `A ⊕ M` carries a two-term `ℤ`-grading placing `A` in degree `0`
and `M` in degree `-1`, together with the degree-`+1` linear map `(a, m) ↦ (j m, 0)`. This map is
a differential graded algebra derivation if and only if `j` is an `(A, A)`-bimodule homomorphism
satisfying the Smith-centrality identity `j(x) y - x j(y) = 0`. Transporting across the monoidal
category `ModuleCat.{u} k` yields an equivalence between `TauCeti.IsDGAlgebra` on the square-zero
extension of `MonAlgCarrier R` by `BimodModCarrier I` and `IsSmithCentral j` for any
`R : Mon (ModuleCat.{u} k)`, `I : Bimod R R`, and `j : I ⟶ Bimod.regular R`.

## Main declarations

* `Papers.arxiv_2208_07941.sqZeroGrading`: two-term `ℤ`-grading on `TrivSqZeroExt A M` with `A`
  in degree `0` and `M` in degree `-1`.
* `Papers.arxiv_2208_07941.sqZeroDiff`: degree-`+1` linear differential candidate
  `(a, m) ↦ (j m, 0)` on `TrivSqZeroExt A M`.
* `Papers.arxiv_2208_07941.isDGAlgebra_sqZeroDiff_iff`: equivalence between
  `TauCeti.IsDGAlgebra` for `sqZeroDiff j` and `j` being a Smith-central bimodule map.
* `Papers.arxiv_2208_07941.isDGAlgebra_sqZeroDiff_two_int` and
  `Papers.arxiv_2208_07941.not_isDGAlgebra_sqZeroDiff_fst_int`: non-vacuity and sharpness
  witnesses over `ℤ`.
* `Papers.arxiv_2208_07941.MonAlgCarrier` and `Papers.arxiv_2208_07941.BimodModCarrier`:
  diamond-free algebra and bimodule carrier wrappers for monoid and bimodule objects in
  `ModuleCat.{u} k`.
* `Papers.arxiv_2208_07941.isDGAlgebra_sqZeroDiff_iff_isSmithCentral`: categorical equivalence
  between the square-zero DGA condition and `IsSmithCentral j` in `ModuleCat.{u} k`.

## Source correspondence

* Section 4, Item 7 (square-zero extensions in the differential graded algebra setting):
  `sqZeroGrading`, `sqZeroDiff`, `isDGAlgebra_sqZeroDiff_iff`,
  `isDGAlgebra_sqZeroDiff_two_int`, `not_isDGAlgebra_sqZeroDiff_fst_int`, `MonAlgCarrier`,
  `BimodModCarrier`, `isDGAlgebra_sqZeroDiff_iff_isSmithCentral`.
-/

@[expose] public section

namespace Papers.arxiv_2208_07941

open CategoryTheory MonoidalCategory
open scoped MonObj TensorProduct

universe u

section SquareZeroLinMaps

variable (k A M : Type*) [CommRing k] [Ring A] [Algebra k A]
  [AddCommGroup M] [Module k M] [Module A M] [IsScalarTower k A M]

/-- Canonical `k`-linear inclusion `M →ₗ[k] TrivSqZeroExt A M` into degree `-1`. -/
def sqZeroInrLinear : M →ₗ[k] TrivSqZeroExt A M := (TrivSqZeroExt.inrHom A M).restrictScalars k
/-- Canonical `k`-linear projection `TrivSqZeroExt A M →ₗ[k] M`. -/
def sqZeroSndLinear : TrivSqZeroExt A M →ₗ[k] M := (TrivSqZeroExt.sndHom A M).restrictScalars k
@[simp, grind =] theorem sqZeroInrLinear_apply (m : M) :
    sqZeroInrLinear k A M m = TrivSqZeroExt.inr m := rfl
@[simp, grind =] theorem sqZeroSndLinear_apply (x : TrivSqZeroExt A M) :
    sqZeroSndLinear k A M x = x.snd := rfl

end SquareZeroLinMaps

section SquareZeroDGA

variable (k A M : Type*) [CommRing k] [Ring A] [Algebra k A]
  [AddCommGroup M] [Module k M] [Module A M] [Module Aᵐᵒᵖ M]
  [SMulCommClass A Aᵐᵒᵖ M] [IsScalarTower k A M] [IsScalarTower k Aᵐᵒᵖ M]

/-- Canonical `k`-linear inclusion `A →ₗ[k] TrivSqZeroExt A M` into degree `0`. -/
def sqZeroInlLinear : A →ₗ[k] TrivSqZeroExt A M := (TrivSqZeroExt.inlAlgHom k A M).toLinearMap
/-- Canonical `k`-linear projection `TrivSqZeroExt A M →ₗ[k] A`. -/
def sqZeroFstLinear : TrivSqZeroExt A M →ₗ[k] A := (TrivSqZeroExt.fstHom k A M).toLinearMap
@[simp, grind =] theorem sqZeroInlLinear_apply (a : A) :
    sqZeroInlLinear k A M a = TrivSqZeroExt.inl a := rfl
@[simp, grind =] theorem sqZeroFstLinear_apply (x : TrivSqZeroExt A M) :
    sqZeroFstLinear k A M x = x.fst := rfl

/-- Two-term cohomological grading on `TrivSqZeroExt A M` placing `A` in degree `0`, `M` in degree
`-1`, and `⊥` in all other degrees. -/
def sqZeroGrading (n : ℤ) : Submodule k (TrivSqZeroExt A M) :=
  if n = 0 then LinearMap.range (sqZeroInlLinear k A M)
  else if n = -1 then LinearMap.range (sqZeroInrLinear k A M) else ⊥

theorem sqZeroGrading_def (n : ℤ) :
    sqZeroGrading k A M n = if n = 0 then LinearMap.range (sqZeroInlLinear k A M)
      else if n = -1 then LinearMap.range (sqZeroInrLinear k A M) else ⊥ := rfl
@[simp, grind =] theorem sqZeroGrading_zero :
    sqZeroGrading k A M 0 = LinearMap.range (sqZeroInlLinear k A M) := rfl
@[simp, grind =] theorem sqZeroGrading_neg_one :
    sqZeroGrading k A M (-1) = LinearMap.range (sqZeroInrLinear k A M) := rfl

theorem sqZeroGrading_of_ne {n : ℤ} (h0 : n ≠ 0) (h1 : n ≠ -1) : sqZeroGrading k A M n = ⊥ := by
  rw [sqZeroGrading_def]; split_ifs <;> first | contradiction | rfl

@[grind =] theorem mem_sqZeroGrading_zero_iff (x : TrivSqZeroExt A M) :
    x ∈ sqZeroGrading k A M 0 ↔ x.snd = 0 := by
  rw [sqZeroGrading_zero, LinearMap.mem_range]
  exact ⟨fun ⟨a, ha⟩ ↦ by rw [← ha]; rfl, fun hx ↦ ⟨x.fst, TrivSqZeroExt.ext rfl hx.symm⟩⟩

@[grind =] theorem mem_sqZeroGrading_neg_one_iff (x : TrivSqZeroExt A M) :
    x ∈ sqZeroGrading k A M (-1) ↔ x.fst = 0 := by
  rw [sqZeroGrading_neg_one, LinearMap.mem_range]
  exact ⟨fun ⟨m, hm⟩ ↦ by rw [← hm]; rfl, fun hx ↦ ⟨x.snd, TrivSqZeroExt.ext hx.symm rfl⟩⟩

instance instGradedMonoidSqZeroGrading : SetLike.GradedMonoid (sqZeroGrading k A M) where
  one_mem := ⟨1, TrivSqZeroExt.inl_one M⟩
  mul_mem := by
    intro i j x y hx hy; by_cases hi0 : i = 0
    · subst hi0; rw [zero_add]; rw [mem_sqZeroGrading_zero_iff] at hx; by_cases hj0 : j = 0
      · subst hj0; rw [mem_sqZeroGrading_zero_iff] at hy ⊢; simp [hx, hy]
      · by_cases hj1 : j = -1
        · subst hj1; rw [mem_sqZeroGrading_neg_one_iff] at hy ⊢; simp [hy]
        · rw [sqZeroGrading_of_ne k A M hj0 hj1, Submodule.mem_bot] at hy ⊢; rw [hy, mul_zero]
    · by_cases hi1 : i = -1
      · subst hi1; rw [mem_sqZeroGrading_neg_one_iff] at hx; by_cases hj0 : j = 0
        · subst hj0; rw [add_zero, mem_sqZeroGrading_neg_one_iff]; simp [hx]
        · by_cases hj1 : j = -1
          · subst hj1; rw [sqZeroGrading_of_ne k A M (by omega) (by omega), Submodule.mem_bot]
            rw [mem_sqZeroGrading_neg_one_iff] at hy
            have hx' : x = TrivSqZeroExt.inr x.snd := TrivSqZeroExt.ext hx rfl
            have hy' : y = TrivSqZeroExt.inr y.snd := TrivSqZeroExt.ext hy rfl
            rw [hx', hy', TrivSqZeroExt.inr_mul_inr]
          · rw [sqZeroGrading_of_ne k A M hj0 hj1, Submodule.mem_bot] at hy
            rw [hy, mul_zero]; exact zero_mem _
      · rw [sqZeroGrading_of_ne k A M hi0 hi1, Submodule.mem_bot] at hx
        rw [hx, zero_mul]; exact zero_mem _

/-- Linear decomposition of `TrivSqZeroExt A M` into its degree `0` and `-1` summands. -/
def sqZeroDecomposeLinear :
    TrivSqZeroExt A M →ₗ[k] DirectSum ℤ (fun n ↦ sqZeroGrading k A M n) :=
  DirectSum.lof k ℤ (fun n ↦ sqZeroGrading k A M n) 0 ∘ₗ
      (LinearMap.codRestrict (sqZeroGrading k A M 0)
        (sqZeroInlLinear k A M ∘ₗ sqZeroFstLinear k A M) (by intro x; exact ⟨x.fst, rfl⟩)) +
    DirectSum.lof k ℤ (fun n ↦ sqZeroGrading k A M n) (-1) ∘ₗ
      (LinearMap.codRestrict (sqZeroGrading k A M (-1))
        (sqZeroInrLinear k A M ∘ₗ sqZeroSndLinear k A M) (by intro x; exact ⟨x.snd, rfl⟩))

instance instDecompositionSqZeroGrading : DirectSum.Decomposition (sqZeroGrading k A M) :=
  DirectSum.Decomposition.ofAddHom (sqZeroGrading k A M)
    (sqZeroDecomposeLinear k A M).toAddMonoidHom
    (by
      refine AddMonoidHom.ext fun x ↦ ?_
      simp only [AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe, sqZeroDecomposeLinear,
        LinearMap.add_apply, LinearMap.comp_apply, map_add, DirectSum.lof_eq_of,
        DirectSum.coeAddMonoidHom_of]
      exact x.inl_fst_add_inr_snd_eq)
    (by
      refine DirectSum.addHom_ext fun n y ↦ ?_
      simp only [AddMonoidHom.comp_apply, DirectSum.coeAddMonoidHom_of,
        LinearMap.toAddMonoidHom_coe, sqZeroDecomposeLinear, LinearMap.add_apply,
        LinearMap.comp_apply, AddMonoidHom.id_apply]
      by_cases hn0 : n = 0
      · subst hn0; have hy : y.1.snd = 0 := (mem_sqZeroGrading_zero_iff k A M y.1).mp y.2
        have h1 : (⟨TrivSqZeroExt.inl y.1.fst, ⟨y.1.fst, rfl⟩⟩ : sqZeroGrading k A M 0) = y :=
          Subtype.ext (TrivSqZeroExt.ext rfl hy.symm)
        have h2 : (⟨TrivSqZeroExt.inr y.1.snd, ⟨y.1.snd, rfl⟩⟩ : sqZeroGrading k A M (-1)) = 0 :=
          Subtype.ext (TrivSqZeroExt.ext rfl hy)
        change DirectSum.lof k ℤ (fun i ↦ sqZeroGrading k A M i) 0
            ⟨TrivSqZeroExt.inl y.1.fst, ⟨y.1.fst, rfl⟩⟩ +
          DirectSum.lof k ℤ (fun i ↦ sqZeroGrading k A M i) (-1)
            ⟨TrivSqZeroExt.inr y.1.snd, ⟨y.1.snd, rfl⟩⟩ =
          DirectSum.of (fun i ↦ sqZeroGrading k A M i) 0 y
        rw [h1, h2, map_zero, add_zero, DirectSum.lof_eq_of]
      · by_cases hn1 : n = -1
        · subst hn1; have hy : y.1.fst = 0 := (mem_sqZeroGrading_neg_one_iff k A M y.1).mp y.2
          have h1 : (⟨TrivSqZeroExt.inl y.1.fst, ⟨y.1.fst, rfl⟩⟩ : sqZeroGrading k A M 0) = 0 :=
            Subtype.ext (TrivSqZeroExt.ext hy rfl)
          have h2 : (⟨TrivSqZeroExt.inr y.1.snd, ⟨y.1.snd, rfl⟩⟩ : sqZeroGrading k A M (-1)) = y :=
            Subtype.ext (TrivSqZeroExt.ext hy.symm rfl)
          change DirectSum.lof k ℤ (fun i ↦ sqZeroGrading k A M i) 0
              ⟨TrivSqZeroExt.inl y.1.fst, ⟨y.1.fst, rfl⟩⟩ +
            DirectSum.lof k ℤ (fun i ↦ sqZeroGrading k A M i) (-1)
              ⟨TrivSqZeroExt.inr y.1.snd, ⟨y.1.snd, rfl⟩⟩ =
            DirectSum.of (fun i ↦ sqZeroGrading k A M i) (-1) y
          rw [h1, h2, map_zero, zero_add, DirectSum.lof_eq_of]
        · have hm : y.1 ∈ (⊥ : Submodule k (TrivSqZeroExt A M)) :=
            sqZeroGrading_of_ne k A M hn0 hn1 ▸ y.2
          have hy0 : y = 0 := Subtype.ext ((Submodule.mem_bot (R := k)).mp hm)
          subst hy0
          simp only [Submodule.coe_zero, map_zero, add_zero])

/-- Two-term internally `ℤ`-graded `k`-algebra instance on `TrivSqZeroExt A M`. -/
instance instGradedAlgebraSqZeroGrading : GradedAlgebra (sqZeroGrading k A M) where

variable {k A M}

/-- Linear candidate differential `(a, m) ↦ (j m, 0)` on `TrivSqZeroExt A M` associated to
`j : M →ₗ[k] A`. -/
def sqZeroDiff (j : M →ₗ[k] A) : TrivSqZeroExt A M →ₗ[k] TrivSqZeroExt A M :=
  sqZeroInlLinear k A M ∘ₗ j ∘ₗ sqZeroSndLinear k A M
theorem sqZeroDiff_def (j : M →ₗ[k] A) (x : TrivSqZeroExt A M) :
    sqZeroDiff j x = TrivSqZeroExt.inl (j x.snd) := rfl
@[simp, grind =] theorem fst_sqZeroDiff (j : M →ₗ[k] A) (x : TrivSqZeroExt A M) :
    (sqZeroDiff j x).fst = j x.snd := rfl
@[simp, grind =] theorem snd_sqZeroDiff (j : M →ₗ[k] A) (x : TrivSqZeroExt A M) :
    (sqZeroDiff j x).snd = 0 := rfl
@[simp, grind =] theorem sqZeroDiff_inl (j : M →ₗ[k] A) (a : A) :
    sqZeroDiff j (TrivSqZeroExt.inl a) = 0 := by ext <;> simp
@[simp, grind =] theorem sqZeroDiff_inr (j : M →ₗ[k] A) (m : M) :
    sqZeroDiff j (TrivSqZeroExt.inr m) = TrivSqZeroExt.inl (j m) := by ext <;> simp

/-- **Square-zero DGA characterization of Smith-centrality**: `sqZeroDiff j` makes
`TrivSqZeroExt A M` a differential graded algebra if and only if `j` is left `A`-linear, right
`A`-linear, and satisfies `j m₁ • m₂ = MulOpposite.op (j m₂) • m₁`. -/
theorem isDGAlgebra_sqZeroDiff_iff (j : M →ₗ[k] A) :
    TauCeti.IsDGAlgebra (sqZeroGrading k A M) (sqZeroDiff j) ↔
      (∀ (a : A) (m : M), j (a • m) = a * j m) ∧
        (∀ (m : M) (a : A), j (MulOpposite.op a • m) = j m * a) ∧
        (∀ m₁ m₂ : M, j m₁ • m₂ = MulOpposite.op (j m₂) • m₁) := by
  refine ⟨fun hDG ↦ ⟨?_, ?_, ?_⟩, fun ⟨hL, hR, hC⟩ ↦ ?_⟩
  · intro a m
    have hmem : (TrivSqZeroExt.inl a : TrivSqZeroExt A M) ∈ sqZeroGrading k A M 0 := ⟨a, rfl⟩
    simpa [TrivSqZeroExt.inl_mul_inr] using
      congr_arg TrivSqZeroExt.fst (hDG.leibniz hmem (TrivSqZeroExt.inr m))
  · intro m a
    have hmem : (TrivSqZeroExt.inr m : TrivSqZeroExt A M) ∈ sqZeroGrading k A M (-1) := ⟨m, rfl⟩
    simpa [TrivSqZeroExt.inr_mul_inl] using
      congr_arg TrivSqZeroExt.fst (hDG.leibniz hmem (TrivSqZeroExt.inl a))
  · intro m₁ m₂
    have hmem : (TrivSqZeroExt.inr m₁ : TrivSqZeroExt A M) ∈ sqZeroGrading k A M (-1) := ⟨m₁, rfl⟩
    have hsnd := congr_arg TrivSqZeroExt.snd (hDG.leibniz hmem (TrivSqZeroExt.inr m₂))
    have hneg : (-1 : ℤ).negOnePow = -1 := by decide
    rw [TrivSqZeroExt.inr_mul_inr, map_zero, TrivSqZeroExt.snd_zero, sqZeroDiff_inr,
      sqZeroDiff_inr, TrivSqZeroExt.inl_mul_inr, TrivSqZeroExt.inr_mul_inl, hneg,
      Units.neg_smul, one_smul, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_neg,
      TrivSqZeroExt.snd_inr, TrivSqZeroExt.snd_inr] at hsnd
    exact add_neg_eq_zero.mp hsnd.symm
  · refine { map_mem := fun {p x} hx ↦ ?_, sq_zero := fun _ ↦ by ext <;> simp
             leibniz := fun {p x} hx y ↦ ?_ }
    · by_cases hp0 : p = 0
      · subst hp0; have hs : x.snd = 0 := (mem_sqZeroGrading_zero_iff k A M x).mp hx
        have hdx : sqZeroDiff j x = 0 := by ext <;> simp [hs]
        rw [hdx]; exact zero_mem _
      · by_cases hp1 : p = -1
        · subst hp1; change sqZeroDiff j x ∈ sqZeroGrading k A M (-1 + 1); exact ⟨j x.snd, rfl⟩
        · rw [sqZeroGrading_of_ne k A M hp0 hp1, Submodule.mem_bot] at hx
          rw [hx, map_zero]; exact zero_mem _
    · by_cases hp0 : p = 0
      · subst hp0; have hs : x.snd = 0 := (mem_sqZeroGrading_zero_iff k A M x).mp hx
        ext <;> simp [hs, hL]
      · by_cases hp1 : p = -1
        · subst hp1; have hf : x.fst = 0 := (mem_sqZeroGrading_neg_one_iff k A M x).mp hx
          have hneg : (-1 : ℤ).negOnePow = -1 := by decide
          ext <;> simp [hf, hneg, hR, hC x.snd y.snd]
        · rw [sqZeroGrading_of_ne k A M hp0 hp1, Submodule.mem_bot] at hx; subst hx; simp

/-- Non-vacuity witness: multiplication by `2 : ℤ →ₗ[ℤ] ℤ` induces a valid differential graded
algebra structure on `TrivSqZeroExt ℤ ℤ`. -/
theorem isDGAlgebra_sqZeroDiff_two_int :
    TauCeti.IsDGAlgebra (sqZeroGrading ℤ ℤ ℤ) (sqZeroDiff ((2 : ℤ) • LinearMap.id)) := by
  rw [isDGAlgebra_sqZeroDiff_iff]
  refine ⟨fun a m ↦ ?_, fun m a ↦ ?_, fun m₁ m₂ ↦ ?_⟩ <;> simp <;> ring

/-- Hypothesis-sharpness witness: `LinearMap.fst ℤ ℤ ℤ : ℤ × ℤ →ₗ[ℤ] ℤ` is a left- and
right-`ℤ`-linear bimodule homomorphism whose square-zero differential fails the graded Leibniz
law because Smith-centrality fails. -/
theorem not_isDGAlgebra_sqZeroDiff_fst_int :
    ¬ TauCeti.IsDGAlgebra (sqZeroGrading ℤ ℤ (ℤ × ℤ)) (sqZeroDiff (LinearMap.fst ℤ ℤ ℤ)) := by
  rw [isDGAlgebra_sqZeroDiff_iff]
  rintro ⟨_, _, hC⟩; exact one_ne_zero (congr_arg Prod.snd (hC (1, 0) (0, 1)))

end SquareZeroDGA

/-! #### Bridge from `Bimod R R` in `ModuleCat.{u} k` to Square-Zero DG Algebras -/

section BimodSquareZeroBridge

variable {k : Type u} [CommRing k]

private theorem mod_congr {M N : ModuleCat.{u} k} {f g : M ⟶ N} (h : f = g) (x : M) :
    f x = g x := DFunLike.congr_fun (ModuleCat.hom_ext_iff.mp h) x
private theorem monObj_one_mul_apply (R : Mon (ModuleCat.{u} k)) (r : k) (x : R.X) :
    μ[R.X] (η[R.X] r ⊗ₜ[k] x) = r • x :=
  (mod_congr (MonObj.one_mul R.X) (r ⊗ₜ[k] x)).trans (TensorProduct.lid_tmul x r)
private theorem monObj_mul_one_apply (R : Mon (ModuleCat.{u} k)) (x : R.X) (r : k) :
    μ[R.X] (x ⊗ₜ[k] η[R.X] r) = r • x :=
  (mod_congr (MonObj.mul_one R.X) (x ⊗ₜ[k] r)).trans (TensorProduct.rid_tmul x r)
private theorem monObj_mul_assoc_apply (R : Mon (ModuleCat.{u} k)) (x y z : R.X) :
    μ[R.X] (μ[R.X] (x ⊗ₜ[k] y) ⊗ₜ[k] z) = μ[R.X] (x ⊗ₜ[k] μ[R.X] (y ⊗ₜ[k] z)) :=
  mod_congr (MonObj.mul_assoc R.X) ((x ⊗ₜ[k] y) ⊗ₜ[k] z)

/-- Carrier wrapper equipping `R : Mon (ModuleCat.{u} k)` with a diamond-free `k`-algebra
structure. -/
@[ext]
structure MonAlgCarrier (R : Mon (ModuleCat.{u} k)) where
  /-- Underlying element of `R.X`. -/
  val : R.X

namespace MonAlgCarrier

variable {R : Mon (ModuleCat.{u} k)}

instance instAddCommGroup : AddCommGroup (MonAlgCarrier R) where
  zero := ⟨0⟩; add x y := ⟨x.val + y.val⟩; neg x := ⟨-x.val⟩; sub x y := ⟨x.val - y.val⟩
  nsmul n x := ⟨n • x.val⟩; zsmul n x := ⟨n • x.val⟩
  add_assoc _ _ _ := by exact MonAlgCarrier.ext (_root_.add_assoc _ _ _)
  zero_add _ := by exact MonAlgCarrier.ext (_root_.zero_add _)
  add_zero _ := by exact MonAlgCarrier.ext (_root_.add_zero _)
  neg_add_cancel _ := by exact MonAlgCarrier.ext (_root_.neg_add_cancel _)
  sub_eq_add_neg _ _ := by exact MonAlgCarrier.ext (_root_.sub_eq_add_neg _ _)
  nsmul_zero _ := by exact MonAlgCarrier.ext (zero_smul ℕ _)
  nsmul_succ n x := by exact MonAlgCarrier.ext (succ_nsmul x.val n)
  zsmul_zero' _ := by exact MonAlgCarrier.ext (zero_smul ℤ _)
  zsmul_succ' n x := by exact MonAlgCarrier.ext (SubNegMonoid.zsmul_succ' n x.val)
  zsmul_neg' n x := by exact MonAlgCarrier.ext (SubNegMonoid.zsmul_neg' n x.val)
  add_comm _ _ := by exact MonAlgCarrier.ext (_root_.add_comm _ _)

instance instRing : Ring (MonAlgCarrier R) where
  __ := instAddCommGroup
  one := ⟨η[R.X] (1 : k)⟩; mul x y := ⟨μ[R.X] (x.val ⊗ₜ[k] y.val)⟩
  one_mul x := by
    refine MonAlgCarrier.ext ?_; change μ[R.X] (η[R.X] (1 : k) ⊗ₜ[k] x.val) = x.val
    rw [monObj_one_mul_apply R 1 x.val, one_smul]
  mul_one x := by
    refine MonAlgCarrier.ext ?_; change μ[R.X] (x.val ⊗ₜ[k] η[R.X] (1 : k)) = x.val
    rw [monObj_mul_one_apply R x.val 1, one_smul]
  mul_assoc x y z := by exact MonAlgCarrier.ext (monObj_mul_assoc_apply R x.val y.val z.val)
  left_distrib x y z := by
    refine MonAlgCarrier.ext ?_; change μ[R.X] (x.val ⊗ₜ[k] (y.val + z.val)) = _
    rw [TensorProduct.tmul_add, map_add]; rfl
  right_distrib x y z := by
    refine MonAlgCarrier.ext ?_; change μ[R.X] ((x.val + y.val) ⊗ₜ[k] z.val) = _
    rw [TensorProduct.add_tmul, map_add]; rfl
  zero_mul x := by refine MonAlgCarrier.ext ?_; change μ[R.X] (0 ⊗ₜ[k] x.val) = 0; simp
  mul_zero x := by refine MonAlgCarrier.ext ?_; change μ[R.X] (x.val ⊗ₜ[k] 0) = 0; simp

instance instAlgebra : Algebra k (MonAlgCarrier R) where
  smul r x := ⟨r • x.val⟩
  algebraMap :=
    { toFun := fun r ↦ ⟨η[R.X] r⟩, map_one' := rfl
      map_mul' := by
        intro r s; refine MonAlgCarrier.ext ?_
        change η[R.X] (r * s) = μ[R.X] (η[R.X] r ⊗ₜ[k] η[R.X] s)
        rw [monObj_one_mul_apply R r (η[R.X] s), ← map_smul, smul_eq_mul]
      map_zero' := by exact MonAlgCarrier.ext (map_zero η[R.X].hom)
      map_add' := by intro r s; exact MonAlgCarrier.ext (map_add η[R.X].hom r s) }
  commutes' := by
    intro r x; refine MonAlgCarrier.ext ?_
    change μ[R.X] (η[R.X] r ⊗ₜ[k] x.val) = μ[R.X] (x.val ⊗ₜ[k] η[R.X] r)
    rw [monObj_one_mul_apply, monObj_mul_one_apply]
  smul_def' := by intro r x; exact MonAlgCarrier.ext (monObj_one_mul_apply R r x.val).symm

end MonAlgCarrier

/-- Carrier wrapper equipping `I : Bimod R R` in `ModuleCat.{u} k` with its diamond-free
`(MonAlgCarrier R, MonAlgCarrier R)`-bimodule structure over `k`. -/
@[ext]
structure BimodModCarrier {R : Mon (ModuleCat.{u} k)} (I : Bimod R R) where
  /-- Underlying element of `I.X`. -/
  val : I.X

namespace BimodModCarrier

variable {R : Mon (ModuleCat.{u} k)} {I : Bimod R R}

instance instAddCommGroup : AddCommGroup (BimodModCarrier I) where
  zero := ⟨0⟩; add x y := ⟨x.val + y.val⟩; neg x := ⟨-x.val⟩; sub x y := ⟨x.val - y.val⟩
  nsmul n x := ⟨n • x.val⟩; zsmul n x := ⟨n • x.val⟩
  add_assoc _ _ _ := by exact BimodModCarrier.ext (_root_.add_assoc _ _ _)
  zero_add _ := by exact BimodModCarrier.ext (_root_.zero_add _)
  add_zero _ := by exact BimodModCarrier.ext (_root_.add_zero _)
  neg_add_cancel _ := by exact BimodModCarrier.ext (_root_.neg_add_cancel _)
  sub_eq_add_neg _ _ := by exact BimodModCarrier.ext (_root_.sub_eq_add_neg _ _)
  nsmul_zero _ := by exact BimodModCarrier.ext (zero_smul ℕ _)
  nsmul_succ n x := by exact BimodModCarrier.ext (succ_nsmul x.val n)
  zsmul_zero' _ := by exact BimodModCarrier.ext (zero_smul ℤ _)
  zsmul_succ' n x := by exact BimodModCarrier.ext (SubNegMonoid.zsmul_succ' n x.val)
  zsmul_neg' n x := by exact BimodModCarrier.ext (SubNegMonoid.zsmul_neg' n x.val)
  add_comm _ _ := by exact BimodModCarrier.ext (_root_.add_comm _ _)

instance instModuleBase : Module k (BimodModCarrier I) where
  smul r x := ⟨r • x.val⟩
  one_smul x := by exact BimodModCarrier.ext (one_smul k x.val)
  mul_smul r s x := by exact BimodModCarrier.ext (mul_smul r s x.val)
  smul_zero r := by refine BimodModCarrier.ext ?_; exact smul_zero r
  smul_add r x y := by refine BimodModCarrier.ext ?_; exact smul_add r x.val y.val
  add_smul r s x := by refine BimodModCarrier.ext ?_; exact add_smul r s x.val
  zero_smul x := by refine BimodModCarrier.ext ?_; exact zero_smul k x.val

instance instModuleLeft : Module (MonAlgCarrier R) (BimodModCarrier I) where
  smul a x := ⟨I.actLeft (a.val ⊗ₜ[k] x.val)⟩
  one_smul x := by
    refine BimodModCarrier.ext ((mod_congr I.one_actLeft ((1 : k) ⊗ₜ[k] x.val)).trans ?_)
    exact (TensorProduct.lid_tmul x.val (1 : k)).trans (one_smul k x.val)
  mul_smul a b x := by
    exact BimodModCarrier.ext (mod_congr I.left_assoc ((a.val ⊗ₜ[k] b.val) ⊗ₜ[k] x.val))
  smul_zero a := by refine BimodModCarrier.ext ?_; change I.actLeft (a.val ⊗ₜ[k] 0) = 0; simp
  smul_add a x y := by
    refine BimodModCarrier.ext ?_; change I.actLeft (a.val ⊗ₜ[k] (x.val + y.val)) = _
    rw [TensorProduct.tmul_add, map_add]; rfl
  add_smul a b x := by
    refine BimodModCarrier.ext ?_; change I.actLeft ((a.val + b.val) ⊗ₜ[k] x.val) = _
    rw [TensorProduct.add_tmul, map_add]; rfl
  zero_smul x := by refine BimodModCarrier.ext ?_; change I.actLeft (0 ⊗ₜ[k] x.val) = 0; simp

instance instModuleRight : Module (MonAlgCarrier R)ᵐᵒᵖ (BimodModCarrier I) where
  smul a x := ⟨I.actRight (x.val ⊗ₜ[k] a.unop.val)⟩
  one_smul x := by
    refine BimodModCarrier.ext ((mod_congr I.actRight_one (x.val ⊗ₜ[k] (1 : k))).trans ?_)
    exact (TensorProduct.rid_tmul x.val (1 : k)).trans (one_smul k x.val)
  mul_smul a b x := by
    exact BimodModCarrier.ext
      (mod_congr I.right_assoc (x.val ⊗ₜ[k] (b.unop.val ⊗ₜ[k] a.unop.val)))
  smul_zero a := by refine BimodModCarrier.ext ?_; change I.actRight (0 ⊗ₜ[k] a.unop.val) = 0; simp
  smul_add a x y := by
    refine BimodModCarrier.ext ?_; change I.actRight ((x.val + y.val) ⊗ₜ[k] a.unop.val) = _
    rw [TensorProduct.add_tmul, map_add]; rfl
  add_smul a b x := by
    refine BimodModCarrier.ext ?_; change I.actRight (x.val ⊗ₜ[k] (a.unop.val + b.unop.val)) = _
    rw [TensorProduct.tmul_add, map_add]; rfl
  zero_smul x := by refine BimodModCarrier.ext ?_; change I.actRight (x.val ⊗ₜ[k] 0) = 0; simp

instance instSMulCommClass :
    SMulCommClass (MonAlgCarrier R) (MonAlgCarrier R)ᵐᵒᵖ (BimodModCarrier I) where
  smul_comm a b x := by
    exact BimodModCarrier.ext (mod_congr I.middle_assoc ((a.val ⊗ₜ[k] x.val) ⊗ₜ[k] b.unop.val)).symm

instance instIsScalarTowerLeft : IsScalarTower k (MonAlgCarrier R) (BimodModCarrier I) where
  smul_assoc r a x := by
    refine BimodModCarrier.ext ?_
    change I.actLeft ((r • a.val) ⊗ₜ[k] x.val) = r • I.actLeft (a.val ⊗ₜ[k] x.val)
    rw [TensorProduct.smul_tmul, TensorProduct.tmul_smul, map_smul]

instance instIsScalarTowerRight : IsScalarTower k (MonAlgCarrier R)ᵐᵒᵖ (BimodModCarrier I) where
  smul_assoc r a x := by
    refine BimodModCarrier.ext ?_
    change I.actRight (x.val ⊗ₜ[k] (r • a.unop.val)) = r • I.actRight (x.val ⊗ₜ[k] a.unop.val)
    rw [TensorProduct.tmul_smul, map_smul]

end BimodModCarrier

/-- Linear map `BimodModCarrier I →ₗ[k] MonAlgCarrier R` induced by a bimodule morphism
`j : I ⟶ Bimod.regular R`. -/
def bimodHomToSqZeroLin {R : Mon (ModuleCat.{u} k)} {I : Bimod R R}
    (j : I ⟶ Bimod.regular R) : BimodModCarrier I →ₗ[k] MonAlgCarrier R where
  toFun m := ⟨(j.hom : I.X ⟶ R.X) m.val⟩
  map_add' m₁ m₂ := by exact MonAlgCarrier.ext (map_add (j.hom : I.X ⟶ R.X).hom m₁.val m₂.val)
  map_smul' r m := by exact MonAlgCarrier.ext (map_smul (j.hom : I.X ⟶ R.X).hom r m.val)

/-- **Categorical bridge to `IsSmithCentral`**: for any `R : Mon (ModuleCat.{u} k)`,
`I : Bimod R R`, and `j : I ⟶ Bimod.regular R`, the square-zero extension
`TrivSqZeroExt (MonAlgCarrier R) (BimodModCarrier I)` with differential `sqZeroDiff` is a
differential graded algebra if and only if `j` is Smith-central. -/
theorem isDGAlgebra_sqZeroDiff_iff_isSmithCentral {R : Mon (ModuleCat.{u} k)} {I : Bimod R R}
    (j : I ⟶ Bimod.regular R) :
    TauCeti.IsDGAlgebra (sqZeroGrading k (MonAlgCarrier R) (BimodModCarrier I))
      (sqZeroDiff (bimodHomToSqZeroLin j)) ↔ IsSmithCentral j := by
  let j0 : I.X ⟶ R.X := j.hom
  have hjL : I.actLeft ≫ j0 = (R.X ◁ j0) ≫ μ[R.X] := j.left_act_hom
  have hjR : I.actRight ≫ j0 = (j0 ▷ R.X) ≫ μ[R.X] := j.right_act_hom
  rw [isDGAlgebra_sqZeroDiff_iff, isSmithCentral_iff]
  change (_ ∧ _ ∧ _) ↔ (I.X ◁ j0) ≫ I.actRight = (j0 ▷ I.X) ≫ I.actLeft
  refine ⟨fun ⟨_, _, hC⟩ ↦ ModuleCat.MonoidalCategory.tensor_ext fun m₁ m₂ ↦ ?_,
    fun hcent ↦ ⟨?_, ?_, ?_⟩⟩
  · change I.actRight (m₁ ⊗ₜ[k] j0 m₂) = I.actLeft (j0 m₁ ⊗ₜ[k] m₂)
    exact (congr_arg BimodModCarrier.val (hC ⟨m₁⟩ ⟨m₂⟩)).symm
  · exact fun a m ↦ MonAlgCarrier.ext (mod_congr hjL (a.val ⊗ₜ[k] m.val))
  · exact fun m a ↦ MonAlgCarrier.ext (mod_congr hjR (m.val ⊗ₜ[k] a.val))
  · exact fun m₁ m₂ ↦ BimodModCarrier.ext (mod_congr hcent (m₁.val ⊗ₜ[k] m₂.val)).symm

end BimodSquareZeroBridge

end Papers.arxiv_2208_07941
