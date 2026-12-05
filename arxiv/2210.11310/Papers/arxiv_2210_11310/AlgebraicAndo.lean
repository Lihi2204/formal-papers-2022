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

public import Papers.arxiv_2210_11310.Defs
public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.LinearAlgebra.Isomorphisms
public import Mathlib.RingTheory.Finiteness.Defs

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Algebraic And\^o Dilation (`arXiv:2210.11310`)

This module formalizes Krishna's algebraic And\^o dilation theorem over an arbitrary division ring
`K` and `K`-module `V`, constructing commuting injective linear dilations `(U, Vop)` on
`⨁ _ : ℕ, V` for any commuting pair of `K`-linear endomorphisms `(T, S)` on `V`. Both the
finite-dimensional and infinite-dimensional cases of the block-automorphism extension step are
carried out explicitly, together with concrete non-vacuous witnesses on `Fin 2 → ℚ` and
`⨁ _ : ℕ, ℚ`.

## Main declarations

* **Shift operator**: `Papers.arxiv_2210_11310.andoShift`,
  `Papers.arxiv_2210_11310.andoShift_def`,
  `Papers.arxiv_2210_11310.andoShift_lof_zero`, `Papers.arxiv_2210_11310.andoShift_lof_succ`,
  `Papers.arxiv_2210_11310.andoShift_apply_zero`,
  `Papers.arxiv_2210_11310.andoShift_apply_one`,
  `Papers.arxiv_2210_11310.andoShift_apply_two`,
  `Papers.arxiv_2210_11310.andoShift_apply_add_three`,
  `Papers.arxiv_2210_11310.andoShift_injective`.
* **Four-fold subspace isomorphism**: `Papers.arxiv_2210_11310.andoQuadMap`,
  `Papers.arxiv_2210_11310.andoQuadMap_def`, `Papers.arxiv_2210_11310.andoQuadMap_apply`,
  `Papers.arxiv_2210_11310.ker_andoQuadMap_eq_swap`,
  `Papers.arxiv_2210_11310.andoSubspaceEquiv`,
  `Papers.arxiv_2210_11310.andoSubspaceEquiv_apply`.
* **Complementation and four-fold automorphism extension**:
  `Papers.arxiv_2210_11310.secondCoordSubspace`,
  `Papers.arxiv_2210_11310.secondCoordSubspace_def`,
  `Papers.arxiv_2210_11310.disjoint_range_andoQuadMap_secondCoordSubspace`,
  `Papers.arxiv_2210_11310.exists_isCompl_of_disjoint`,
  `Papers.arxiv_2210_11310.exists_linearEquiv_extend_of_disjoint`,
  `Papers.arxiv_2210_11310.andoFourEquiv`,
  `Papers.arxiv_2210_11310.andoFourEquiv_apply_quadMap`,
  `Papers.arxiv_2210_11310.andoFourEquiv_symm_apply_quadMap`.
* **Block isomorphism and commuting dilations**: `Papers.arxiv_2210_11310.natQuadBlockEquiv`,
  `Papers.arxiv_2210_11310.natQuadBlockEquiv_apply_fst`,
  `Papers.arxiv_2210_11310.natQuadBlockEquiv_apply_snd_apply`,
  `Papers.arxiv_2210_11310.natQuadBlockEquiv_symm_apply_zero`,
  `Papers.arxiv_2210_11310.natQuadBlockEquiv_symm_apply_block`,
  `Papers.arxiv_2210_11310.andoBlockPerm`, `Papers.arxiv_2210_11310.andoBlockPerm_def`,
  `Papers.arxiv_2210_11310.andoBlockPerm_symm`,
  `Papers.arxiv_2210_11310.andoBlockPerm_apply_zero`,
  `Papers.arxiv_2210_11310.andoBlockPerm_apply_block`, `Papers.arxiv_2210_11310.andoU`,
  `Papers.arxiv_2210_11310.andoU_def`, `Papers.arxiv_2210_11310.andoV`,
  `Papers.arxiv_2210_11310.andoV_def`, `Papers.arxiv_2210_11310.andoU_injective`,
  `Papers.arxiv_2210_11310.andoV_injective`, `Papers.arxiv_2210_11310.andoU_apply_zero`,
  `Papers.arxiv_2210_11310.andoV_apply_zero`, `Papers.arxiv_2210_11310.andoU_comp_andoV`,
  `Papers.arxiv_2210_11310.isAlgebraicAndoDilation_andoU_andoV`,
  `Papers.arxiv_2210_11310.algebraic_ando_dilation`.
* **Non-vacuous finite- and infinite-dimensional witnesses**:
  `Papers.arxiv_2210_11310.algebraic_ando_dilation_witness_fin2_rat`,
  `Papers.arxiv_2210_11310.algebraic_ando_dilation_witness_inf_rat`.

## Source correspondence

Corresponds to `ANDO.tex`:
* `\label{ALGEBRAICANDOTHEOREM}`:
  `Papers.arxiv_2210_11310.isAlgebraicAndoDilation_andoU_andoV`,
  `Papers.arxiv_2210_11310.algebraic_ando_dilation`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2210_11310

open scoped DirectSum

universe u v w

section Shift

variable {K : Type v} {V : Type u} [Ring K] [AddCommGroup V] [Module K V]

/-- Shift operator `W₁` on `⨁ _ : ℕ, V` sending `(x₀, x₁, x₂, ...)` to
`(T x₀, (id - T) x₀, 0, x₁, x₂, ...)`. -/
def andoShift (T : V →ₗ[K] V) : (⨁ _ : ℕ, V) →ₗ[K] (⨁ _ : ℕ, V) :=
  DirectSum.toModule K ℕ (⨁ _ : ℕ, V) fun n ↦
    match n with
    | 0 => DirectSum.lof K ℕ (fun _ ↦ V) 0 ∘ₗ T +
        DirectSum.lof K ℕ (fun _ ↦ V) 1 ∘ₗ ((LinearMap.id : V →ₗ[K] V) - T)
    | n + 1 => DirectSum.lof K ℕ (fun _ ↦ V) (n + 3)

/-- Definitional expansion of `andoShift`. -/
theorem andoShift_def (T : V →ₗ[K] V) :
    andoShift T = DirectSum.toModule K ℕ (⨁ _ : ℕ, V) (fun n ↦
      match n with
      | 0 => DirectSum.lof K ℕ (fun _ ↦ V) 0 ∘ₗ T +
          DirectSum.lof K ℕ (fun _ ↦ V) 1 ∘ₗ ((LinearMap.id : V →ₗ[K] V) - T)
      | n + 1 => DirectSum.lof K ℕ (fun _ ↦ V) (n + 3)) :=
  rfl

/-- Action of `andoShift T` on the `0`-th summand `DirectSum.lof K ℕ _ 0 x`. -/
@[simp]
theorem andoShift_lof_zero (T : V →ₗ[K] V) (x : V) :
    andoShift T (DirectSum.lof K ℕ (fun _ ↦ V) 0 x) =
      DirectSum.lof K ℕ (fun _ ↦ V) 0 (T x) + DirectSum.lof K ℕ (fun _ ↦ V) 1 (x - T x) := by
  rw [andoShift, DirectSum.toModule_lof]
  rfl

/-- Action of `andoShift T` on the `(n + 1)`-th summand
`DirectSum.lof K ℕ _ (n + 1) x`. -/
@[simp]
theorem andoShift_lof_succ (T : V →ₗ[K] V) (n : ℕ) (x : V) :
    andoShift T (DirectSum.lof K ℕ (fun _ ↦ V) (n + 1) x) =
      DirectSum.lof K ℕ (fun _ ↦ V) (n + 3) x := by
  rw [andoShift, DirectSum.toModule_lof]

private lemma directSum_apply_of_ne {ι : Type*} [DecidableEq ι] {M : ι → Type*}
    [∀ i, AddCommMonoid (M i)] [∀ i, Module K (M i)] {i j : ι} (h : j ≠ i) (x : M j) :
    (DirectSum.lof K ι M j x) i = 0 :=
  DirectSum.of_eq_of_ne j i x h.symm

/-- Coordinate `0` of `andoShift T y` equals `T (y 0)`. -/
@[simp]
theorem andoShift_apply_zero (T : V →ₗ[K] V) (y : ⨁ _ : ℕ, V) :
    (andoShift T y) 0 = T (y 0) := by
  have h := DirectSum.linearMap_ext K
    (ψ := DirectSum.component K ℕ (fun _ ↦ V) 0 ∘ₗ andoShift T)
    (ψ' := T ∘ₗ DirectSum.component K ℕ (fun _ ↦ V) 0) fun k ↦
      LinearMap.ext fun x ↦ by
        simp only [LinearMap.comp_apply, ← DirectSum.apply_eq_component K]
        cases k with
        | zero =>
          rw [andoShift_lof_zero, DirectSum.add_apply, DirectSum.lof_apply,
            directSum_apply_of_ne (K := K) (by decide : (1 : ℕ) ≠ 0), add_zero,
            DirectSum.lof_apply]
        | succ m =>
          rw [andoShift_lof_succ, directSum_apply_of_ne (K := K) (by omega : m + 3 ≠ 0),
            directSum_apply_of_ne (K := K) (by omega : m + 1 ≠ 0), map_zero]
  simpa [LinearMap.comp_apply, ← DirectSum.apply_eq_component K] using
    DFunLike.congr_fun h y

/-- Coordinate `1` of `andoShift T y` equals `y 0 - T (y 0)`. -/
@[simp]
theorem andoShift_apply_one (T : V →ₗ[K] V) (y : ⨁ _ : ℕ, V) :
    (andoShift T y) 1 = y 0 - T (y 0) := by
  have h := DirectSum.linearMap_ext K
    (ψ := DirectSum.component K ℕ (fun _ ↦ V) 1 ∘ₗ andoShift T)
    (ψ' := ((LinearMap.id : V →ₗ[K] V) - T) ∘ₗ DirectSum.component K ℕ (fun _ ↦ V) 0) fun k ↦
      LinearMap.ext fun x ↦ by
        simp only [LinearMap.comp_apply, ← DirectSum.apply_eq_component K]
        cases k with
        | zero =>
          rw [andoShift_lof_zero, DirectSum.add_apply,
            directSum_apply_of_ne (K := K) (by decide : (0 : ℕ) ≠ 1), zero_add,
            DirectSum.lof_apply, DirectSum.lof_apply]
          rfl
        | succ m =>
          rw [andoShift_lof_succ, directSum_apply_of_ne (K := K) (by omega : m + 3 ≠ 1),
            directSum_apply_of_ne (K := K) (by omega : m + 1 ≠ 0), map_zero]
  simpa [LinearMap.comp_apply, ← DirectSum.apply_eq_component K] using
    DFunLike.congr_fun h y

/-- Coordinate `2` of `andoShift T y` is always `0`. -/
@[simp]
theorem andoShift_apply_two (T : V →ₗ[K] V) (y : ⨁ _ : ℕ, V) :
    (andoShift T y) 2 = 0 := by
  have h := DirectSum.linearMap_ext K
    (ψ := DirectSum.component K ℕ (fun _ ↦ V) 2 ∘ₗ andoShift T) (ψ' := 0) fun k ↦
      LinearMap.ext fun x ↦ by
        simp only [LinearMap.comp_apply, LinearMap.zero_apply, ← DirectSum.apply_eq_component K]
        cases k with
        | zero =>
          rw [andoShift_lof_zero, DirectSum.add_apply,
            directSum_apply_of_ne (K := K) (by decide : (0 : ℕ) ≠ 2),
            directSum_apply_of_ne (K := K) (by decide : (1 : ℕ) ≠ 2), add_zero]
        | succ m =>
          rw [andoShift_lof_succ, directSum_apply_of_ne (K := K) (by omega : m + 3 ≠ 2)]
  simpa [LinearMap.comp_apply, ← DirectSum.apply_eq_component K] using
    DFunLike.congr_fun h y

/-- Coordinate `n + 3` of `andoShift T y` equals `y (n + 1)`. -/
@[simp]
theorem andoShift_apply_add_three (T : V →ₗ[K] V) (y : ⨁ _ : ℕ, V) (n : ℕ) :
    (andoShift T y) (n + 3) = y (n + 1) := by
  have h := DirectSum.linearMap_ext K
    (ψ := DirectSum.component K ℕ (fun _ ↦ V) (n + 3) ∘ₗ andoShift T)
    (ψ' := DirectSum.component K ℕ (fun _ ↦ V) (n + 1)) fun k ↦
      LinearMap.ext fun x ↦ by
        simp only [LinearMap.comp_apply, ← DirectSum.apply_eq_component K]
        cases k with
        | zero =>
          rw [andoShift_lof_zero, DirectSum.add_apply,
            directSum_apply_of_ne (K := K) (by omega : (0 : ℕ) ≠ n + 3),
            directSum_apply_of_ne (K := K) (by omega : (1 : ℕ) ≠ n + 3),
            directSum_apply_of_ne (K := K) (by omega : (0 : ℕ) ≠ n + 1), add_zero]
        | succ m =>
          rw [andoShift_lof_succ]
          by_cases hmn : m = n
          · subst hmn
            rw [DirectSum.lof_apply, DirectSum.lof_apply]
          · rw [directSum_apply_of_ne (K := K) (by omega : m + 3 ≠ n + 3),
              directSum_apply_of_ne (K := K) (by omega : m + 1 ≠ n + 1)]
  simpa [LinearMap.comp_apply, ← DirectSum.apply_eq_component K] using
    DFunLike.congr_fun h y

/-- The shift operator `andoShift T` is injective for every `T : V →ₗ[K] V`. -/
theorem andoShift_injective (T : V →ₗ[K] V) : Function.Injective (andoShift T) := by
  rw [injective_iff_map_eq_zero]
  intro y hy
  have h0 : T (y 0) = 0 := by
    simpa using congrArg (fun z : ⨁ _ : ℕ, V ↦ z 0) hy
  have h1 : y 0 - T (y 0) = 0 := by
    simpa using congrArg (fun z : ⨁ _ : ℕ, V ↦ z 1) hy
  have hy0 : y 0 = 0 := by
    rw [sub_eq_zero.mp h1, h0]
  refine DirectSum.ext_component K fun k ↦ ?_
  rw [← DirectSum.apply_eq_component K, ← DirectSum.apply_eq_component K]
  cases k with
  | zero => exact hy0
  | succ n =>
    change y (n + 1) = 0
    simpa using congrArg (fun z : ⨁ _ : ℕ, V ↦ z (n + 3)) hy

end Shift

section SubspaceIso

variable {K : Type v} {V : Type u} [Ring K] [AddCommGroup V] [Module K V]

/-- Four-fold linear map `x ↦ ((id - T) (S x), 0, (id - S) x, 0)` into `Fin 4 → V`. -/
def andoQuadMap (T S : V →ₗ[K] V) : V →ₗ[K] (Fin 4 → V) where
  toFun x :=
    ![((LinearMap.id : V →ₗ[K] V) - T) (S x), 0, ((LinearMap.id : V →ₗ[K] V) - S) x, 0]
  map_add' x y := by
    ext i
    fin_cases i <;> simp [map_add]
  map_smul' c x := by
    ext i
    fin_cases i <;> simp [map_smul]

/-- Definitional expansion of `andoQuadMap`. -/
theorem andoQuadMap_def (T S : V →ₗ[K] V) (x : V) :
    andoQuadMap T S x =
      ![((LinearMap.id : V →ₗ[K] V) - T) (S x), 0, ((LinearMap.id : V →ₗ[K] V) - S) x, 0] :=
  rfl

/-- Evaluation of `andoQuadMap T S` at `x : V`. -/
@[simp]
theorem andoQuadMap_apply (T S : V →ₗ[K] V) (x : V) :
    andoQuadMap T S x =
      ![((LinearMap.id : V →ₗ[K] V) - T) (S x), 0, ((LinearMap.id : V →ₗ[K] V) - S) x, 0] :=
  rfl

private lemma ker_andoQuadMap_le_swap (T S : V →ₗ[K] V) (hcomm : T ∘ₗ S = S ∘ₗ T) :
    LinearMap.ker (andoQuadMap T S) ≤ LinearMap.ker (andoQuadMap S T) := by
  intro x hx
  rw [LinearMap.mem_ker, andoQuadMap_apply] at hx ⊢
  have hTSx : ((LinearMap.id : V →ₗ[K] V) - T) (S x) = 0 := congrFun hx 0
  have hSx : ((LinearMap.id : V →ₗ[K] V) - S) x = 0 := congrFun hx 2
  have hSxeq : S x = x := (sub_eq_zero.mp hSx).symm
  have h1 : ((LinearMap.id : V →ₗ[K] V) - S) (T x) = 0 := by
    have hcommx : T (S x) = S (T x) := DFunLike.congr_fun hcomm x
    calc
      ((LinearMap.id : V →ₗ[K] V) - S) (T x) = T x - S (T x) := rfl
      _ = T x - T (S x) := by rw [hcommx]
      _ = T (x - S x) := by rw [map_sub]
      _ = T (((LinearMap.id : V →ₗ[K] V) - S) x) := rfl
      _ = 0 := by rw [hSx, map_zero]
  have h2 : ((LinearMap.id : V →ₗ[K] V) - T) x = 0 := by
    calc
      ((LinearMap.id : V →ₗ[K] V) - T) x = ((LinearMap.id : V →ₗ[K] V) - T) (S x) := by
        rw [hSxeq]
      _ = 0 := hTSx
  ext i
  fin_cases i <;> simp [h1, h2]

/-- When `T` and `S` commute, `andoQuadMap T S` and `andoQuadMap S T` have the same kernel. -/
theorem ker_andoQuadMap_eq_swap (T S : V →ₗ[K] V) (hcomm : T ∘ₗ S = S ∘ₗ T) :
    LinearMap.ker (andoQuadMap T S) = LinearMap.ker (andoQuadMap S T) :=
  le_antisymm (ker_andoQuadMap_le_swap T S hcomm) (ker_andoQuadMap_le_swap S T hcomm.symm)

/-- Linear isomorphism between the ranges of `andoQuadMap T S` and `andoQuadMap S T` when `T` and
`S` commute, mapping `andoQuadMap T S x` to `andoQuadMap S T x`. -/
noncomputable def andoSubspaceEquiv (T S : V →ₗ[K] V) (hcomm : T ∘ₗ S = S ∘ₗ T) :
    LinearMap.range (andoQuadMap T S) ≃ₗ[K] LinearMap.range (andoQuadMap S T) :=
  (andoQuadMap T S).quotKerEquivRange.symm ≪≫ₗ
    Submodule.quotEquivOfEq _ _ (ker_andoQuadMap_eq_swap T S hcomm) ≪≫ₗ
    (andoQuadMap S T).quotKerEquivRange

/-- Action of `andoSubspaceEquiv` on elements of
`LinearMap.range (andoQuadMap T S)`. -/
theorem andoSubspaceEquiv_apply (T S : V →ₗ[K] V) (hcomm : T ∘ₗ S = S ∘ₗ T) (x : V) :
    andoSubspaceEquiv T S hcomm ⟨andoQuadMap T S x, ⟨x, rfl⟩⟩ = ⟨andoQuadMap S T x, ⟨x, rfl⟩⟩ := by
  have hmem : andoQuadMap T S x ∈ LinearMap.range (andoQuadMap T S) := ⟨x, rfl⟩
  have h1 := LinearMap.quotKerEquivRange_symm_apply_image (andoQuadMap T S) x hmem
  change (andoQuadMap S T).quotKerEquivRange
    (Submodule.quotEquivOfEq _ _ (ker_andoQuadMap_eq_swap T S hcomm)
      ((andoQuadMap T S).quotKerEquivRange.symm ⟨andoQuadMap T S x, hmem⟩)) =
    ⟨andoQuadMap S T x, ⟨x, rfl⟩⟩
  rw [h1]
  change (andoQuadMap S T).quotKerEquivRange
    (Submodule.quotEquivOfEq _ _ (ker_andoQuadMap_eq_swap T S hcomm)
      (Submodule.Quotient.mk x)) = ⟨andoQuadMap S T x, ⟨x, rfl⟩⟩
  rw [Submodule.quotEquivOfEq_mk]
  exact Subtype.ext (LinearMap.quotKerEquivRange_apply_mk (andoQuadMap S T) x)

end SubspaceIso

section Extension

variable (K : Type v) (V : Type u) [Ring K] [AddCommGroup V] [Module K V]

/-- Subspace `{(0, x, 0, 0) : x ∈ V}` of `Fin 4 → V`, realized as the range of `LinearMap.single`
at coordinate `1`. -/
def secondCoordSubspace : Submodule K (Fin 4 → V) :=
  LinearMap.range (LinearMap.single K (fun _ : Fin 4 ↦ V) 1)

/-- Definitional expansion of `secondCoordSubspace`. -/
theorem secondCoordSubspace_def :
    secondCoordSubspace K V = LinearMap.range (LinearMap.single K (fun _ : Fin 4 ↦ V) 1) :=
  rfl

variable {K V}

/-- The range of `andoQuadMap T S` is disjoint from
`secondCoordSubspace K V`. -/
theorem disjoint_range_andoQuadMap_secondCoordSubspace (T S : V →ₗ[K] V) :
    Disjoint (LinearMap.range (andoQuadMap T S)) (secondCoordSubspace K V) := by
  rw [Submodule.disjoint_def]
  rintro y ⟨x, rfl⟩ ⟨z, hz⟩
  have h1 : (andoQuadMap T S x) 1 = 0 := by simp
  have hz1 : (LinearMap.single K (fun _ : Fin 4 ↦ V) 1 z) 1 = z := by simp
  have hz0 : z = 0 := by
    rw [← hz1, hz, h1]
  rw [← hz, hz0, map_zero]

end Extension

section DivisionRingExtension

open Cardinal

variable {K : Type v} {V : Type u} [DivisionRing K] [AddCommGroup V] [Module K V]

/-- Given two disjoint submodules `P` and `Q` of a vector space `E` over a division ring `K`,
there exists a complement `Y` of `P` containing `Q`. -/
theorem exists_isCompl_of_disjoint {E : Type w} [AddCommGroup E] [Module K E]
    (P Q : Submodule K E) (hPQ : Disjoint P Q) :
    ∃ Y : Submodule K E, IsCompl P Y ∧ Q ≤ Y := by
  obtain ⟨R, hR⟩ := Submodule.exists_isCompl (P ⊔ Q)
  refine ⟨Q ⊔ R, ⟨?_, ?_⟩, le_sup_left⟩
  · rw [Submodule.disjoint_def]
    intro x hxP hxQR
    rcases Submodule.mem_sup.mp hxQR with ⟨q, hqQ, r, hrR, rfl⟩
    have hrPQ : r ∈ P ⊔ Q := by
      have hadd : (q + r) - q ∈ P ⊔ Q :=
        Submodule.sub_mem _ (Submodule.mem_sup_left hxP) (Submodule.mem_sup_right hqQ)
      simpa using hadd
    have hr0 : r = 0 := (Submodule.disjoint_def.mp hR.disjoint) r hrPQ hrR
    subst hr0
    rw [add_zero] at hxP ⊢
    exact (Submodule.disjoint_def.mp hPQ) q hxP hqQ
  · rw [codisjoint_iff_le_sup, ← sup_assoc, hR.codisjoint.eq_top]

private def finFourEquivProdProd :
    (Fin 4 → V) ≃ₗ[K] (V × V) × (V × V) where
  toFun f := ((f 0, f 1), (f 2, f 3))
  invFun p := ![p.1.1, p.1.2, p.2.1, p.2.2]
  map_add' f g := rfl
  map_smul' c f := rfl
  left_inv f := by
    ext i
    fin_cases i <;> rfl
  right_inv p := by
    rcases p with ⟨⟨a, b⟩, ⟨c, d⟩⟩
    rfl

private lemma rank_finFour_eq_of_infinite (hinf : ℵ₀ ≤ Module.rank K V) :
    Module.rank K (Fin 4 → V) = Module.rank K V := by
  have h1 : Module.rank K (Fin 4 → V) = Module.rank K ((V × V) × (V × V)) :=
    (finFourEquivProdProd (K := K) (V := V)).rank_eq
  rw [h1, rank_prod', rank_prod', Cardinal.add_eq_self hinf, Cardinal.add_eq_self hinf]

private lemma rank_secondCoordSubspace_eq :
    Module.rank K (secondCoordSubspace K V) = Module.rank K V := by
  have hinj : Function.Injective (LinearMap.single K (fun _ : Fin 4 ↦ V) 1) := by
    intro x y h
    simpa using congrArg (fun f : Fin 4 → V ↦ f 1) h
  exact (LinearEquiv.ofInjective _ hinj).symm.rank_eq

private noncomputable def glueLinearEquivOfIsCompl {E : Type w} [AddCommGroup E] [Module K E]
    {M₁ M₂ Y Z : Submodule K E} (hY : IsCompl M₁ Y) (hZ : IsCompl M₂ Z)
    (e : M₁ ≃ₗ[K] M₂) (eYZ : Y ≃ₗ[K] Z) : E ≃ₗ[K] E :=
  (Submodule.prodEquivOfIsCompl M₁ Y hY).symm ≪≫ₗ
    (e.prodCongr eYZ) ≪≫ₗ
    (Submodule.prodEquivOfIsCompl M₂ Z hZ)

private lemma glueLinearEquivOfIsCompl_apply {E : Type w} [AddCommGroup E] [Module K E]
    {M₁ M₂ Y Z : Submodule K E} (hY : IsCompl M₁ Y) (hZ : IsCompl M₂ Z)
    (e : M₁ ≃ₗ[K] M₂) (eYZ : Y ≃ₗ[K] Z) (m : M₁) :
    glueLinearEquivOfIsCompl hY hZ e eYZ (m : E) = (e m : E) := by
  dsimp [glueLinearEquivOfIsCompl]
  rw [Submodule.prodEquivOfIsCompl_symm_apply_left]
  simp

/-- Any `K`-linear isomorphism `e : M₁ ≃ₗ[K] M₂` between subspaces of `Fin 4 → V` that are both
disjoint from `secondCoordSubspace K V` extends to a `K`-linear automorphism of
`Fin 4 → V`. Handles both the finite-dimensional and infinite-dimensional cases. -/
theorem exists_linearEquiv_extend_of_disjoint
    (M₁ M₂ : Submodule K (Fin 4 → V)) (e : M₁ ≃ₗ[K] M₂)
    (hM₁ : Disjoint M₁ (secondCoordSubspace K V))
    (hM₂ : Disjoint M₂ (secondCoordSubspace K V)) :
    ∃ v : (Fin 4 → V) ≃ₗ[K] (Fin 4 → V), ∀ m : M₁, v (m : Fin 4 → V) = (e m : Fin 4 → V) := by
  by_cases hfin : Module.Finite K V
  · have : Module.Finite K V := hfin
    have : Module.Finite K (Fin 4 → V) := Module.Finite.pi
    obtain ⟨Y, hY⟩ := Submodule.exists_isCompl M₁
    obtain ⟨Z, hZ⟩ := Submodule.exists_isCompl M₂
    have hdimY : Module.finrank K M₁ + Module.finrank K Y = Module.finrank K (Fin 4 → V) :=
      Submodule.finrank_add_eq_of_isCompl hY
    have hdimZ : Module.finrank K M₂ + Module.finrank K Z = Module.finrank K (Fin 4 → V) :=
      Submodule.finrank_add_eq_of_isCompl hZ
    have hdimYZ : Module.finrank K Y = Module.finrank K Z := by
      have he : Module.finrank K M₁ = Module.finrank K M₂ := e.finrank_eq
      omega
    exact ⟨glueLinearEquivOfIsCompl hY hZ e (LinearEquiv.ofFinrankEq Y Z hdimYZ),
      glueLinearEquivOfIsCompl_apply hY hZ e _⟩
  · have hinf : ℵ₀ ≤ Module.rank K V := by
      rwa [← not_lt, Module.rank_lt_aleph0_iff]
    obtain ⟨Y, hY, hsubY⟩ := exists_isCompl_of_disjoint M₁ (secondCoordSubspace K V) hM₁
    obtain ⟨Z, hZ, hsubZ⟩ := exists_isCompl_of_disjoint M₂ (secondCoordSubspace K V) hM₂
    have hrk_all : Module.rank K (Fin 4 → V) = Module.rank K V :=
      rank_finFour_eq_of_infinite hinf
    have hrk_sub : Module.rank K V = Module.rank K (secondCoordSubspace K V) :=
      rank_secondCoordSubspace_eq.symm
    have hrkY : Module.rank K Y = Module.rank K V := by
      refine le_antisymm ?_ ?_
      · exact (Submodule.rank_le Y).trans_eq hrk_all
      · exact hrk_sub.trans_le (Submodule.rank_mono hsubY)
    have hrkZ : Module.rank K Z = Module.rank K V := by
      refine le_antisymm ?_ ?_
      · exact (Submodule.rank_le Z).trans_eq hrk_all
      · exact hrk_sub.trans_le (Submodule.rank_mono hsubZ)
    have hrkYZ : Module.rank K Y = Module.rank K Z := hrkY.trans hrkZ.symm
    exact ⟨glueLinearEquivOfIsCompl hY hZ e (LinearEquiv.ofRankEq Y Z hrkYZ),
      glueLinearEquivOfIsCompl_apply hY hZ e _⟩

/-- Automorphism `v` of `Fin 4 → V` extending `andoSubspaceEquiv T S hcomm` whenever
`T` and `S` commute. -/
noncomputable def andoFourEquiv (T S : V →ₗ[K] V) (hcomm : T ∘ₗ S = S ∘ₗ T) :
    (Fin 4 → V) ≃ₗ[K] (Fin 4 → V) :=
  Classical.choose <|
    exists_linearEquiv_extend_of_disjoint
      (LinearMap.range (andoQuadMap T S)) (LinearMap.range (andoQuadMap S T))
      (andoSubspaceEquiv T S hcomm)
      (disjoint_range_andoQuadMap_secondCoordSubspace T S)
      (disjoint_range_andoQuadMap_secondCoordSubspace S T)

/-- Action of `andoFourEquiv T S hcomm` on `andoQuadMap T S x`. -/
theorem andoFourEquiv_apply_quadMap (T S : V →ₗ[K] V) (hcomm : T ∘ₗ S = S ∘ₗ T) (x : V) :
    andoFourEquiv T S hcomm (andoQuadMap T S x) = andoQuadMap S T x := by
  have hspec := Classical.choose_spec <|
    exists_linearEquiv_extend_of_disjoint
      (LinearMap.range (andoQuadMap T S)) (LinearMap.range (andoQuadMap S T))
      (andoSubspaceEquiv T S hcomm)
      (disjoint_range_andoQuadMap_secondCoordSubspace T S)
      (disjoint_range_andoQuadMap_secondCoordSubspace S T)
  have hx := hspec ⟨andoQuadMap T S x, ⟨x, rfl⟩⟩
  change andoFourEquiv T S hcomm (andoQuadMap T S x) =
    ((andoSubspaceEquiv T S hcomm ⟨andoQuadMap T S x, ⟨x, rfl⟩⟩ :
      LinearMap.range (andoQuadMap S T)) : Fin 4 → V) at hx
  rw [andoSubspaceEquiv_apply] at hx
  exact hx

/-- Action of `(andoFourEquiv T S hcomm).symm` on `andoQuadMap S T x`. -/
theorem andoFourEquiv_symm_apply_quadMap (T S : V →ₗ[K] V) (hcomm : T ∘ₗ S = S ∘ₗ T) (x : V) :
    (andoFourEquiv T S hcomm).symm (andoQuadMap S T x) = andoQuadMap T S x :=
  (andoFourEquiv T S hcomm).symm_apply_eq.mpr (andoFourEquiv_apply_quadMap T S hcomm x).symm

end DivisionRingExtension

section BlockPerm

variable {K : Type v} {V : Type u} [Ring K] [AddCommGroup V] [Module K V]

/-- Block-grouping linear isomorphism identifying `⨁ _ : ℕ, V` with
`V × (⨁ _ : ℕ, (Fin 4 → V))` via
`(x₀, x₁, x₂, x₃, x₄, ...) ↔ (x₀, (x₁, x₂, x₃, x₄), ...)`. -/
def natQuadBlockEquiv : (⨁ _ : ℕ, V) ≃ₗ[K] V × (⨁ _ : ℕ, (Fin 4 → V)) :=
  let toFun : (⨁ _ : ℕ, V) →ₗ[K] V × (⨁ _ : ℕ, (Fin 4 → V)) :=
    DirectSum.toModule K ℕ (V × (⨁ _ : ℕ, (Fin 4 → V))) fun n ↦
      match n with
      | 0 => LinearMap.inl K V (⨁ _ : ℕ, (Fin 4 → V))
      | n + 1 =>
        LinearMap.inr K V (⨁ _ : ℕ, (Fin 4 → V)) ∘ₗ
          DirectSum.lof K ℕ (fun _ ↦ Fin 4 → V) (n / 4) ∘ₗ
          LinearMap.single K (fun _ : Fin 4 ↦ V) ⟨n % 4, Nat.mod_lt n (by decide)⟩
  let invFun : V × (⨁ _ : ℕ, (Fin 4 → V)) →ₗ[K] (⨁ _ : ℕ, V) :=
    LinearMap.coprod (DirectSum.lof K ℕ (fun _ ↦ V) 0) <|
      DirectSum.toModule K ℕ (⨁ _ : ℕ, V) fun k ↦
        ∑ r : Fin 4,
          DirectSum.lof K ℕ (fun _ ↦ V) (4 * k + r.1 + 1) ∘ₗ
            LinearMap.proj (R := K) (φ := fun _ : Fin 4 ↦ V) r
  LinearEquiv.ofLinearMap toFun invFun
    (by
      refine LinearMap.ext fun p ↦ ?_
      rcases p with ⟨x₀, w⟩
      have h0 : toFun (invFun (x₀, 0)) = (x₀, 0) := by
        simp [toFun, invFun]
      have hw_lin : (toFun ∘ₗ invFun ∘ₗ LinearMap.inr K V (⨁ _ : ℕ, (Fin 4 → V))) =
          LinearMap.inr K V (⨁ _ : ℕ, (Fin 4 → V)) := by
        refine DirectSum.linearMap_ext K fun k ↦ LinearMap.ext fun f ↦ ?_
        simp only [LinearMap.comp_apply, LinearMap.coe_inr, invFun, LinearMap.coprod_apply,
          map_zero, zero_add, DirectSum.toModule_lof, LinearMap.coe_sum, Finset.sum_apply,
          LinearMap.proj_apply, map_sum]
        have hterm : ∀ r : Fin 4,
            toFun (DirectSum.lof K ℕ (fun _ ↦ V) (4 * k + r.1 + 1) (f r)) =
              (0, DirectSum.lof K ℕ (fun _ ↦ Fin 4 → V) k (Pi.single r (f r))) := by
          intro r
          have hdiv : (4 * k + r.1) / 4 = k := by omega
          have hmod : (4 * k + r.1) % 4 = r.1 := by omega
          have hfin : (⟨(4 * k + r.1) % 4, Nat.mod_lt _ (by decide)⟩ : Fin 4) = r :=
            Fin.ext hmod
          dsimp only [toFun]
          rw [DirectSum.toModule_lof]
          simp only [LinearMap.comp_apply, LinearMap.coe_inr, LinearMap.coe_single]
          rw [hdiv, hfin]
        simp_rw [hterm]
        refine Prod.ext ?_ ?_
        · rw [Prod.fst_sum]
          simp
        · rw [Prod.snd_sum, ← map_sum]
          congr 1
          exact LinearMap.sum_single_apply (fun _ : Fin 4 ↦ V) f
      have hw : toFun (invFun (0, w)) = (0, w) := by
        simpa [LinearMap.comp_apply] using DFunLike.congr_fun hw_lin w
      have hsplit : ((x₀, w) : V × (⨁ _ : ℕ, (Fin 4 → V))) = (x₀, 0) + (0, w) := by simp
      change toFun (invFun (x₀, w)) = (x₀, w)
      rw [hsplit, map_add, map_add, h0, hw])
    (by
      refine DirectSum.linearMap_ext K fun m ↦ LinearMap.ext fun x ↦ ?_
      cases m with
      | zero => simp [toFun, invFun]
      | succ n =>
        simp only [LinearMap.comp_apply, LinearMap.id_apply, toFun, DirectSum.toModule_lof,
          LinearMap.coe_inr, invFun, LinearMap.coprod_apply, map_zero, zero_add,
          LinearMap.coe_sum, Finset.sum_apply, LinearMap.proj_apply]
        let r₀ : Fin 4 := ⟨n % 4, Nat.mod_lt n (by decide)⟩
        rw [Finset.sum_eq_single r₀]
        · have hidx : 4 * (n / 4) + r₀.1 + 1 = n + 1 := by
            dsimp [r₀]
            omega
          simp [r₀, hidx]
        · intro r _ hr
          rw [LinearMap.coe_single, Pi.single_eq_of_ne hr, map_zero]
        · intro hr0
          exact absurd (Finset.mem_univ r₀) hr0)

/-- Coordinate `0` of `natQuadBlockEquiv y` equals `y 0`. -/
@[simp]
theorem natQuadBlockEquiv_apply_fst (y : ⨁ _ : ℕ, V) :
    (natQuadBlockEquiv (K := K) y).1 = y 0 := by
  have h := DirectSum.linearMap_ext K
    (ψ := LinearMap.fst K V (⨁ _ : ℕ, (Fin 4 → V)) ∘ₗ
      (natQuadBlockEquiv (K := K)).toLinearMap)
    (ψ' := DirectSum.component K ℕ (fun _ ↦ V) 0) fun m ↦
      LinearMap.ext fun x ↦ by
        simp only [LinearMap.comp_apply, LinearMap.fst_apply, LinearEquiv.coe_toLinearMap,
          ← DirectSum.apply_eq_component K]
        cases m with
        | zero =>
          dsimp [natQuadBlockEquiv]
          rw [DirectSum.toModule_lof]
          simp [DirectSum.lof_apply]
        | succ n =>
          dsimp [natQuadBlockEquiv]
          rw [DirectSum.toModule_lof]
          simp [directSum_apply_of_ne (K := K) (by omega : n + 1 ≠ 0)]
  simpa [LinearMap.comp_apply, ← DirectSum.apply_eq_component K] using
    DFunLike.congr_fun h y

/-- Coordinate `r` of the `k`-th block of `(natQuadBlockEquiv y).2` equals
`y (4 * k + r.1 + 1)`. -/
@[simp]
theorem natQuadBlockEquiv_apply_snd_apply (y : ⨁ _ : ℕ, V) (k : ℕ) (r : Fin 4) :
    (natQuadBlockEquiv (K := K) y).2 k r = y (4 * k + r.1 + 1) := by
  have h := DirectSum.linearMap_ext K
    (ψ := LinearMap.proj (R := K) (φ := fun _ : Fin 4 ↦ V) r ∘ₗ
      DirectSum.component K ℕ (fun _ ↦ Fin 4 → V) k ∘ₗ
      LinearMap.snd K V (⨁ _ : ℕ, (Fin 4 → V)) ∘ₗ
      (natQuadBlockEquiv (K := K)).toLinearMap)
    (ψ' := DirectSum.component K ℕ (fun _ ↦ V) (4 * k + r.1 + 1)) fun m ↦
      LinearMap.ext fun x ↦ by
        simp only [LinearMap.comp_apply, LinearMap.proj_apply, LinearMap.snd_apply,
          LinearEquiv.coe_toLinearMap, ← DirectSum.apply_eq_component K]
        cases m with
        | zero =>
          dsimp [natQuadBlockEquiv]
          rw [DirectSum.toModule_lof]
          simp [directSum_apply_of_ne (K := K) (by omega : (0 : ℕ) ≠ 4 * k + r.1 + 1)]
        | succ n =>
          dsimp [natQuadBlockEquiv]
          rw [DirectSum.toModule_lof]
          simp only [LinearMap.comp_apply, LinearMap.coe_inr, LinearMap.coe_single]
          by_cases hkn : n / 4 = k
          · subst hkn
            by_cases hrn : (⟨n % 4, Nat.mod_lt n (by decide)⟩ : Fin 4) = r
            · have hidx : 4 * (n / 4) + r.1 + 1 = n + 1 := by
                have := congrArg Fin.val hrn
                dsimp at this
                omega
              simp [hrn, hidx]
            · have hne : n + 1 ≠ 4 * (n / 4) + r.1 + 1 := by
                intro heq
                apply hrn
                ext
                dsimp
                omega
              rw [DirectSum.lof_apply, Pi.single_eq_of_ne (Ne.symm hrn),
                directSum_apply_of_ne (K := K) hne]
          · have hne : n + 1 ≠ 4 * k + r.1 + 1 := by omega
            rw [directSum_apply_of_ne (K := K) hkn, directSum_apply_of_ne (K := K) hne]
            rfl
  simpa [LinearMap.comp_apply, ← DirectSum.apply_eq_component K] using
    DFunLike.congr_fun h y

/-- Coordinate `0` of `natQuadBlockEquiv.symm (x₀, w)` equals `x₀`. -/
@[simp]
theorem natQuadBlockEquiv_symm_apply_zero (x₀ : V) (w : ⨁ _ : ℕ, (Fin 4 → V)) :
    (natQuadBlockEquiv (K := K)).symm (x₀, w) 0 = x₀ := by
  have h := natQuadBlockEquiv_apply_fst (K := K) ((natQuadBlockEquiv (K := K)).symm (x₀, w))
  simpa using h.symm

/-- Coordinate `4 * k + r.1 + 1` of `natQuadBlockEquiv.symm (x₀, w)` equals `w k r`. -/
@[simp]
theorem natQuadBlockEquiv_symm_apply_block (x₀ : V) (w : ⨁ _ : ℕ, (Fin 4 → V))
    (k : ℕ) (r : Fin 4) :
    (natQuadBlockEquiv (K := K)).symm (x₀, w) (4 * k + r.1 + 1) = w k r := by
  have h := natQuadBlockEquiv_apply_snd_apply (K := K)
    ((natQuadBlockEquiv (K := K)).symm (x₀, w)) k r
  simpa using h.symm

/-- Block-diagonal automorphism `W` of `⨁ _ : ℕ, V` induced by `v : (Fin 4 → V) ≃ₗ[K] (Fin 4 → V)`,
fixing coordinate `0` and acting by `v` on each consecutive `4`-tuple block
`(x_{4k+1}, ..., x_{4k+4})`. -/
def andoBlockPerm (v : (Fin 4 → V) ≃ₗ[K] (Fin 4 → V)) :
    (⨁ _ : ℕ, V) ≃ₗ[K] (⨁ _ : ℕ, V) :=
  (natQuadBlockEquiv).trans
    (((LinearEquiv.refl K V).prodCongr
      (DFinsupp.mapRange.linearEquiv (fun _ : ℕ ↦ v))).trans natQuadBlockEquiv.symm)

/-- Definitional expansion of `andoBlockPerm`. -/
theorem andoBlockPerm_def (v : (Fin 4 → V) ≃ₗ[K] (Fin 4 → V)) :
    andoBlockPerm v = (natQuadBlockEquiv).trans
      (((LinearEquiv.refl K V).prodCongr
        (DFinsupp.mapRange.linearEquiv (fun _ : ℕ ↦ v))).trans natQuadBlockEquiv.symm) :=
  rfl

/-- Inverse of `andoBlockPerm v` equals `andoBlockPerm v.symm`. -/
@[simp]
theorem andoBlockPerm_symm (v : (Fin 4 → V) ≃ₗ[K] (Fin 4 → V)) :
    (andoBlockPerm v).symm = andoBlockPerm v.symm := by
  refine LinearEquiv.ext fun y ↦ (andoBlockPerm v).symm_apply_eq.mpr ?_
  dsimp [andoBlockPerm]
  simp only [LinearEquiv.apply_symm_apply]
  rw [← DFinsupp.mapRange.linearEquiv_symm, LinearEquiv.apply_symm_apply, Prod.mk.eta,
    LinearEquiv.symm_apply_apply]

/-- `andoBlockPerm v` fixes coordinate `0`. -/
@[simp]
theorem andoBlockPerm_apply_zero (v : (Fin 4 → V) ≃ₗ[K] (Fin 4 → V)) (y : ⨁ _ : ℕ, V) :
    (andoBlockPerm v y) 0 = y 0 := by
  dsimp [andoBlockPerm]
  rw [natQuadBlockEquiv_symm_apply_zero, natQuadBlockEquiv_apply_fst]

/-- `andoBlockPerm v` applies `v` to each `4`-tuple block
`(4 * k + 1, ..., 4 * k + 4)`. -/
@[simp]
theorem andoBlockPerm_apply_block (v : (Fin 4 → V) ≃ₗ[K] (Fin 4 → V)) (y : ⨁ _ : ℕ, V)
    (k : ℕ) (r : Fin 4) :
    (andoBlockPerm v y) (4 * k + r.1 + 1) = v (fun j ↦ y (4 * k + j.1 + 1)) r := by
  dsimp [andoBlockPerm]
  rw [natQuadBlockEquiv_symm_apply_block, DFinsupp.mapRange.linearEquiv_apply,
    DFinsupp.mapRange_apply]
  exact congrArg (fun f : Fin 4 → V ↦ v f r)
    (funext fun j ↦ natQuadBlockEquiv_apply_snd_apply (K := K) y k j)

end BlockPerm

section AndoDilation

variable {K : Type v} {V : Type u} [DivisionRing K] [AddCommGroup V] [Module K V]

/-- First dilated operator `U := W ∘ₗ W₁` on `⨁ _ : ℕ, V` in Krishna's algebraic And\^o dilation
construction. -/
noncomputable def andoU (T S : V →ₗ[K] V) (hcomm : T ∘ₗ S = S ∘ₗ T) :
    (⨁ _ : ℕ, V) →ₗ[K] (⨁ _ : ℕ, V) :=
  (andoBlockPerm (andoFourEquiv T S hcomm)).toLinearMap ∘ₗ andoShift T

/-- Definitional expansion of `andoU`. -/
theorem andoU_def (T S : V →ₗ[K] V) (hcomm : T ∘ₗ S = S ∘ₗ T) :
    andoU T S hcomm = (andoBlockPerm (andoFourEquiv T S hcomm)).toLinearMap ∘ₗ andoShift T :=
  rfl

/-- Second dilated operator `V := W₂ ∘ₗ W⁻¹` on `⨁ _ : ℕ, V` in Krishna's algebraic And\^o dilation
construction. -/
noncomputable def andoV (T S : V →ₗ[K] V) (hcomm : T ∘ₗ S = S ∘ₗ T) :
    (⨁ _ : ℕ, V) →ₗ[K] (⨁ _ : ℕ, V) :=
  andoShift S ∘ₗ (andoBlockPerm (andoFourEquiv T S hcomm)).symm.toLinearMap

/-- Definitional expansion of `andoV`. -/
theorem andoV_def (T S : V →ₗ[K] V) (hcomm : T ∘ₗ S = S ∘ₗ T) :
    andoV T S hcomm =
      andoShift S ∘ₗ (andoBlockPerm (andoFourEquiv T S hcomm)).symm.toLinearMap :=
  rfl

/-- Injectivity of the first dilated operator `andoU T S hcomm`. -/
theorem andoU_injective (T S : V →ₗ[K] V) (hcomm : T ∘ₗ S = S ∘ₗ T) :
    Function.Injective (andoU T S hcomm) :=
  (andoBlockPerm (andoFourEquiv T S hcomm)).injective.comp (andoShift_injective T)

/-- Injectivity of the second dilated operator `andoV T S hcomm`. -/
theorem andoV_injective (T S : V →ₗ[K] V) (hcomm : T ∘ₗ S = S ∘ₗ T) :
    Function.Injective (andoV T S hcomm) :=
  (andoShift_injective S).comp (andoBlockPerm (andoFourEquiv T S hcomm)).symm.injective

/-- Coordinate `0` of `andoU T S hcomm y` equals `T (y 0)`. -/
@[simp]
theorem andoU_apply_zero (T S : V →ₗ[K] V) (hcomm : T ∘ₗ S = S ∘ₗ T) (y : ⨁ _ : ℕ, V) :
    (andoU T S hcomm y) 0 = T (y 0) := by
  simp [andoU]

/-- Coordinate `0` of `andoV T S hcomm y` equals `S (y 0)`. -/
@[simp]
theorem andoV_apply_zero (T S : V →ₗ[K] V) (hcomm : T ∘ₗ S = S ∘ₗ T) (y : ⨁ _ : ℕ, V) :
    (andoV T S hcomm y) 0 = S (y 0) := by
  simp [andoV]

private lemma andoShift_comp_andoShift_block0 (T S : V →ₗ[K] V) (z : ⨁ _ : ℕ, V) :
    (fun j : Fin 4 ↦ (andoShift T (andoShift S z)) (j.1 + 1)) = andoQuadMap T S (z 0) := by
  ext j
  fin_cases j
  · simp [andoQuadMap_apply]
  · simp [andoQuadMap_apply]
  · change (andoShift T (andoShift S z)) (0 + 3) = ((LinearMap.id : V →ₗ[K] V) - S) (z 0)
    rw [andoShift_apply_add_three, andoShift_apply_one]
    rfl
  · change (andoShift T (andoShift S z)) (1 + 3) = 0
    rw [andoShift_apply_add_three, andoShift_apply_two]

/-- Commutativity `U ∘ₗ V = V ∘ₗ U` of the dilated operators `andoU` and
`andoV` when `T ∘ₗ S = S ∘ₗ T`. -/
theorem andoU_comp_andoV (T S : V →ₗ[K] V) (hcomm : T ∘ₗ S = S ∘ₗ T) :
    andoU T S hcomm ∘ₗ andoV T S hcomm = andoV T S hcomm ∘ₗ andoU T S hcomm := by
  refine LinearMap.ext fun y ↦ DirectSum.ext_component K fun n ↦ ?_
  simp only [LinearMap.comp_apply, ← DirectSum.apply_eq_component K]
  dsimp [andoU, andoV]
  have hright : (andoBlockPerm (andoFourEquiv T S hcomm)).symm
      (andoBlockPerm (andoFourEquiv T S hcomm) (andoShift T y)) = andoShift T y :=
    (andoBlockPerm (andoFourEquiv T S hcomm)).symm_apply_apply (andoShift T y)
  rw [hright]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simpa using DFunLike.congr_fun hcomm (y 0)
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    let r : Fin 4 := ⟨m % 4, Nat.mod_lt m (by decide)⟩
    have hidx : m.succ = 4 * (m / 4) + r.1 + 1 := by
      dsimp [r]
      omega
    rw [hidx]
    cases hk : m / 4 with
    | zero =>
      rw [andoBlockPerm_apply_block]
      simp only [mul_zero, zero_add]
      have hquad := andoShift_comp_andoShift_block0 T S
        ((andoBlockPerm (andoFourEquiv T S hcomm)).symm y)
      rw [hquad, andoBlockPerm_symm, andoBlockPerm_apply_zero, andoFourEquiv_apply_quadMap]
      exact (congrFun (andoShift_comp_andoShift_block0 S T y) r).symm
    | succ k =>
      rw [andoBlockPerm_apply_block]
      have hL : (fun j : Fin 4 ↦
          andoShift T (andoShift S ((andoBlockPerm (andoFourEquiv T S hcomm)).symm y))
            (4 * (k + 1) + j.1 + 1)) =
          fun j : Fin 4 ↦
            (andoBlockPerm (andoFourEquiv T S hcomm)).symm y (4 * k + j.1 + 1) := by
        ext j
        have h1 : 4 * (k + 1) + j.1 + 1 = (4 * k + j.1 + 2) + 3 := by omega
        have h2 : 4 * k + j.1 + 3 = (4 * k + j.1) + 3 := by omega
        rw [h1, andoShift_apply_add_three, h2, andoShift_apply_add_three]
      rw [hL]
      have hL2 : (fun j : Fin 4 ↦
          (andoBlockPerm (andoFourEquiv T S hcomm)).symm y (4 * k + j.1 + 1)) =
          (andoFourEquiv T S hcomm).symm (fun i ↦ y (4 * k + i.1 + 1)) := by
        ext j
        rw [andoBlockPerm_symm, andoBlockPerm_apply_block]
      rw [hL2]
      change andoFourEquiv T S hcomm
        ((andoFourEquiv T S hcomm).symm (fun i ↦ y (4 * k + i.1 + 1))) r =
        andoShift S (andoShift T y) (4 * (k + 1) + r.1 + 1)
      rw [LinearEquiv.apply_symm_apply]
      have h1 : 4 * (k + 1) + r.1 + 1 = (4 * k + r.1 + 2) + 3 := by omega
      have h2 : 4 * k + r.1 + 3 = (4 * k + r.1) + 3 := by omega
      rw [h1, andoShift_apply_add_three, h2, andoShift_apply_add_three]

private lemma component_zero_comp_andoU_pow (T S : V →ₗ[K] V) (hcomm : T ∘ₗ S = S ∘ₗ T)
    (n : ℕ) (y : ⨁ _ : ℕ, V) :
    ((andoU T S hcomm ^ n) y) 0 = (T ^ n) (y 0) := by
  induction n generalizing y with
  | zero =>
    rw [pow_zero, pow_zero, Module.End.one_eq_id, Module.End.one_eq_id,
      LinearMap.id_apply, LinearMap.id_apply]
  | succ n ih =>
    rw [Module.End.iterate_succ, LinearMap.comp_apply, ih, andoU_apply_zero,
      Module.End.iterate_succ, LinearMap.comp_apply]

private lemma component_zero_comp_andoV_pow (T S : V →ₗ[K] V) (hcomm : T ∘ₗ S = S ∘ₗ T)
    (m : ℕ) (y : ⨁ _ : ℕ, V) :
    ((andoV T S hcomm ^ m) y) 0 = (S ^ m) (y 0) := by
  induction m generalizing y with
  | zero =>
    rw [pow_zero, pow_zero, Module.End.one_eq_id, Module.End.one_eq_id,
      LinearMap.id_apply, LinearMap.id_apply]
  | succ m ih =>
    rw [Module.End.iterate_succ, LinearMap.comp_apply, ih, andoV_apply_zero,
      Module.End.iterate_succ, LinearMap.comp_apply]

/-- Explicit algebraic And\^o dilation on `⨁ _ : ℕ, V` via `andoU` and
`andoV` with canonical inclusion `DirectSum.lof K ℕ (fun _ ↦ V) 0` and coordinate
projection `DirectSum.component K ℕ (fun _ ↦ V) 0`. -/
theorem isAlgebraicAndoDilation_andoU_andoV (T S : V →ₗ[K] V) (hcomm : T ∘ₗ S = S ∘ₗ T) :
    IsAlgebraicAndoDilation T S (DirectSum.lof K ℕ (fun _ ↦ V) 0)
      (DirectSum.component K ℕ (fun _ ↦ V) 0) (andoU T S hcomm) (andoV T S hcomm) := by
  refine ⟨?_, DirectSum.component_comp_lof_same K 0, andoU_injective T S hcomm,
    andoV_injective T S hcomm, andoU_comp_andoV T S hcomm, fun n m ↦ ?_⟩
  · exact fun x y h ↦ by
      simpa using congrArg (DirectSum.component K ℕ (fun _ ↦ V) 0) h
  · refine LinearMap.ext fun x ↦ ?_
    simp only [LinearMap.comp_apply, ← DirectSum.apply_eq_component K]
    rw [component_zero_comp_andoU_pow, component_zero_comp_andoV_pow, DirectSum.lof_apply]

/-- **Algebraic And\^o dilation theorem**: for any vector space `V` over a division ring `K` and
any commuting `K`-linear endomorphisms `T, S : V →ₗ[K] V`, there exist a vector space `W` over `K`,
a `K`-linear inclusion `I : V →ₗ[K] W`, a `K`-linear projection `P : W →ₗ[K] V`, and commuting
injective `K`-linear endomorphisms `U, Vop : W →ₗ[K] W` forming an algebraic And\^o dilation of
`(T, S)`. -/
theorem algebraic_ando_dilation (T S : V →ₗ[K] V) (hcomm : T ∘ₗ S = S ∘ₗ T) :
    ∃ (W : Type u) (_ : AddCommGroup W) (_ : Module K W)
      (I : V →ₗ[K] W) (P : W →ₗ[K] V) (U Vop : W →ₗ[K] W),
      IsAlgebraicAndoDilation T S I P U Vop :=
  ⟨⨁ _ : ℕ, V, inferInstance, inferInstance, DirectSum.lof K ℕ (fun _ ↦ V) 0,
    DirectSum.component K ℕ (fun _ ↦ V) 0, andoU T S hcomm, andoV T S hcomm,
    isAlgebraicAndoDilation_andoU_andoV T S hcomm⟩

end AndoDilation

section Witnesses

/-- Finite-dimensional non-vacuous witness of `algebraic_ando_dilation` on
`Fin 2 → ℚ` using the non-scalar commuting pair `T : v ↦ ![v 1, 0]` (non-invertible) and
`S : v ↦ ![2 * v 0 + v 1, 2 * v 1]`. -/
theorem algebraic_ando_dilation_witness_fin2_rat :
    let T : (Fin 2 → ℚ) →ₗ[ℚ] (Fin 2 → ℚ) :=
      { toFun := fun v ↦ ![v 1, 0]
        map_add' := fun u v ↦ by ext i; fin_cases i <;> simp
        map_smul' := fun c v ↦ by ext i; fin_cases i <;> simp }
    let S : (Fin 2 → ℚ) →ₗ[ℚ] (Fin 2 → ℚ) :=
      { toFun := fun v ↦ ![2 * v 0 + v 1, 2 * v 1]
        map_add' := fun u v ↦ by ext i; fin_cases i <;> simp <;> ring
        map_smul' := fun c v ↦ by ext i; fin_cases i <;> simp <;> ring }
    Module.Finite ℚ (Fin 2 → ℚ) ∧
      (¬ ∃ c : ℚ, T = c • LinearMap.id) ∧ (¬ ∃ c : ℚ, S = c • LinearMap.id) ∧
      (¬ Function.Injective T) ∧
      ∃ (hcomm : T ∘ₗ S = S ∘ₗ T),
        IsAlgebraicAndoDilation T S
          (DirectSum.lof ℚ ℕ (fun _ ↦ Fin 2 → ℚ) 0)
          (DirectSum.component ℚ ℕ (fun _ ↦ Fin 2 → ℚ) 0)
          (andoU T S hcomm) (andoV T S hcomm) ∧
        ∃ (W : Type) (_ : AddCommGroup W) (_ : Module ℚ W)
          (I : (Fin 2 → ℚ) →ₗ[ℚ] W) (P : W →ₗ[ℚ] (Fin 2 → ℚ)) (U Vop : W →ₗ[ℚ] W),
          IsAlgebraicAndoDilation T S I P U Vop := by
  intro T S
  have hTns : ¬ ∃ c : ℚ, T = c • LinearMap.id := by
    rintro ⟨c, hc⟩
    have h0 := congrArg (fun f : (Fin 2 → ℚ) →ₗ[ℚ] (Fin 2 → ℚ) ↦ f ![0, 1] 0) hc
    simp [T] at h0
  have hSns : ¬ ∃ c : ℚ, S = c • LinearMap.id := by
    rintro ⟨c, hc⟩
    have h0 := congrArg (fun f : (Fin 2 → ℚ) →ₗ[ℚ] (Fin 2 → ℚ) ↦ f ![0, 1] 0) hc
    simp [S] at h0
  have hTni : ¬ Function.Injective T := by
    intro hinj
    have hEq : T ![1, 0] = T 0 := by ext i; fin_cases i <;> simp [T]
    have hv := congrArg (fun v : Fin 2 → ℚ ↦ v 0) (hinj hEq)
    simp at hv
  have hcomm : T ∘ₗ S = S ∘ₗ T := by
    ext v i
    fin_cases i <;> simp [T, S]
  exact ⟨inferInstance, hTns, hSns, hTni, hcomm,
    isAlgebraicAndoDilation_andoU_andoV T S hcomm, algebraic_ando_dilation T S hcomm⟩

/-- Infinite-dimensional non-vacuous witness of `isAlgebraicAndoDilation_andoU_andoV` and
`algebraic_ando_dilation` on `⨁ _ : ℕ, ℚ` (proving `¬ Module.Finite ℚ (⨁ _ : ℕ, ℚ)`)
using the right shift `R` and `R ^ 2`. -/
theorem algebraic_ando_dilation_witness_inf_rat :
    let V := ⨁ _ : ℕ, ℚ
    let R : V →ₗ[ℚ] V :=
      DirectSum.toModule ℚ ℕ V fun n ↦ DirectSum.lof ℚ ℕ (fun _ ↦ ℚ) (n + 1)
    (¬ Module.Finite ℚ V) ∧
      (¬ ∃ c : ℚ, R = c • LinearMap.id) ∧ (¬ ∃ c : ℚ, R ^ 2 = c • LinearMap.id) ∧
      (¬ Function.Surjective R) ∧
      ∃ (hcomm : R ∘ₗ (R ^ 2) = (R ^ 2) ∘ₗ R),
        IsAlgebraicAndoDilation R (R ^ 2)
          (DirectSum.lof ℚ ℕ (fun _ ↦ V) 0)
          (DirectSum.component ℚ ℕ (fun _ ↦ V) 0)
          (andoU R (R ^ 2) hcomm) (andoV R (R ^ 2) hcomm) ∧
        ∃ (W : Type) (_ : AddCommGroup W) (_ : Module ℚ W)
          (I : V →ₗ[ℚ] W) (P : W →ₗ[ℚ] V) (U Vop : W →ₗ[ℚ] W),
          IsAlgebraicAndoDilation R (R ^ 2) I P U Vop := by
  intro V R
  have hnotfin : ¬ Module.Finite ℚ V := by
    intro hfin
    let b : ℕ → V := fun n ↦ DirectSum.lof ℚ ℕ (fun _ ↦ ℚ) n (1 : ℚ)
    have hli : LinearIndependent ℚ b := by
      rw [linearIndependent_iff']
      intro s c hc i hi
      have hcoord : DirectSum.component ℚ ℕ (fun _ ↦ ℚ) i (∑ j ∈ s, c j • b j) = 0 := by
        rw [hc, map_zero]
      rw [map_sum, Finset.sum_eq_single i] at hcoord
      · simp only [map_smul, smul_eq_mul, b, DirectSum.component.lof_self, mul_one] at hcoord
        exact hcoord
      · intro j _ hj
        rw [LinearMap.map_smul, smul_eq_mul, ← DirectSum.apply_eq_component ℚ]
        dsimp only [b]
        rw [directSum_apply_of_ne (K := ℚ) hj, mul_zero]
      · intro hni
        exact absurd hi hni
    exact Module.Finite.not_linearIndependent_of_infinite b hli
  have hR_zero : ∀ y : V, (R y) 0 = 0 := by
    have h := DirectSum.linearMap_ext ℚ
      (ψ := DirectSum.component ℚ ℕ (fun _ ↦ ℚ) 0 ∘ₗ R) (ψ' := 0) fun n ↦
        LinearMap.ext fun q ↦ by
          dsimp only [V, R]
          simp only [LinearMap.comp_apply, LinearMap.zero_apply, DirectSum.toModule_lof,
            ← DirectSum.apply_eq_component ℚ]
          exact directSum_apply_of_ne (K := ℚ) (Nat.succ_ne_zero n) q
    intro y
    simpa [LinearMap.comp_apply, ← DirectSum.apply_eq_component ℚ] using
      DFunLike.congr_fun h y
  have hRns : ¬ ∃ c : ℚ, R = c • LinearMap.id := by
    rintro ⟨c, hc⟩
    have h1 := congrArg (fun f : V →ₗ[ℚ] V ↦ f (DirectSum.lof ℚ ℕ (fun _ ↦ ℚ) 0 1) 1) hc
    dsimp only [V, R] at h1
    rw [DirectSum.toModule_lof, DirectSum.lof_apply, LinearMap.smul_apply, LinearMap.id_apply,
      DirectSum.smul_apply, directSum_apply_of_ne (K := ℚ) (by decide : (0 : ℕ) ≠ 1),
      smul_zero] at h1
    exact one_ne_zero h1
  have hR2ns : ¬ ∃ c : ℚ, R ^ 2 = c • LinearMap.id := by
    rintro ⟨c, hc⟩
    have h2 := congrArg (fun f : V →ₗ[ℚ] V ↦ f (DirectSum.lof ℚ ℕ (fun _ ↦ ℚ) 0 1) 2) hc
    change ((R (R (DirectSum.lof ℚ ℕ (fun _ ↦ ℚ) 0 1))) 2) =
      (c • DirectSum.lof ℚ ℕ (fun _ ↦ ℚ) 0 1) 2 at h2
    dsimp only [V, R] at h2
    rw [DirectSum.toModule_lof, DirectSum.toModule_lof, DirectSum.lof_apply,
      DirectSum.smul_apply, directSum_apply_of_ne (K := ℚ) (by decide : (0 : ℕ) ≠ 2),
      smul_zero] at h2
    exact one_ne_zero h2
  have hRnsurj : ¬ Function.Surjective R := by
    intro hsurj
    obtain ⟨y, hy⟩ := hsurj (DirectSum.lof ℚ ℕ (fun _ ↦ ℚ) 0 1)
    have h0 := congrArg (fun v : V ↦ v 0) hy
    rw [hR_zero y, DirectSum.lof_apply] at h0
    exact one_ne_zero h0.symm
  have hcomm : R ∘ₗ (R ^ 2) = (R ^ 2) ∘ₗ R := by
    change R * R ^ 2 = R ^ 2 * R
    rw [← pow_succ', ← pow_succ]
  exact ⟨hnotfin, hRns, hR2ns, hRnsurj, hcomm,
    isAlgebraicAndoDilation_andoU_andoV R (R ^ 2) hcomm, algebraic_ando_dilation R (R ^ 2) hcomm⟩

end Witnesses

end Papers.arxiv_2210_11310
