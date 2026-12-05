module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rudra Narayan Padhan, Ibrahem Yakzan Hasan,
   Sushree Sangeeta Pradhan, "On the dimension of non-abelian tensor square of Lie
   superalgebras", arXiv:2209.09514 (v1), https://arxiv.org/abs/2209.09514v1. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2209_09514.BilinearForms
public import Papers.arxiv_2209_09514.HeisenbergModels

import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Span.Basic

/-!
# Classification of Heisenberg Lie Superalgebras

This module proves the classification theorems for finite-dimensional Heisenberg Lie superalgebras
(Section 2) and the `(1 | 2)` real counterexample showing the necessity of algebraic closure for
normalizing even-center forms to `H(m, n)`, from Padhan, Hasan, and Pradhan, *On the dimension of
non-abelian tensor square of Lie superalgebras* (`arXiv:2209.09514v1`), in Lean with standard
axioms.

## Main declarations

- `Papers.arxiv_2209_09514.classify_isEvenHeisenberg_diag`: over a field of characteristic `≠ 2`,
  every finite-dimensional even-center Heisenberg Lie superalgebra is isomorphic to
  `DiagEvenHeisenberg F m n c` (`H_c(m, n)`) for some `m, n` with `1 ≤ m + n` and `c : Fin n → Fˣ`.
- `Papers.arxiv_2209_09514.classify_isEvenHeisenberg_algClosed`: over an algebraically closed
  field of characteristic `≠ 2`, every finite-dimensional even-center Heisenberg Lie superalgebra is
  isomorphic to `EvenHeisenberg F m n` (`H(m, n)`) for some `m, n` with `1 ≤ m + n`.
- `Papers.arxiv_2209_09514.classify_isOddHeisenberg`: over any field, every finite-dimensional
  odd-center Heisenberg Lie superalgebra is isomorphic to `OddHeisenberg F m` (`H_m`) for some
  `m ≥ 1`.
- `Papers.arxiv_2209_09514.realSplitCoeffs`,
  `Papers.arxiv_2209_09514.RealSplitEvenHeisenberg`,
  `Papers.arxiv_2209_09514.not_nonempty_equiv_realSplitEvenHeisenberg_evenHeisenberg`: explicit
  `(1 | 2)` real counterexample `H_{(1, -1)}(0, 2) ≄ H(0, 2)` witnessing the erratum in Theorem 2.1.

## Source correspondence

- Section 2, lines 149–191 of
  `main.tex` (`arXiv:2209.09514v1`).

## Formalization Notes

In `main.tex` (`arXiv:2209.09514v1`), Theorem 2.1 (`\label{th3.4}`,
lines 158–172) states over a field of characteristic `≠ 2, 3` (Section 2, line 123) that every
finite-dimensional even-center Heisenberg Lie superalgebra is isomorphic to `H(m, n)`, omitting the
hypothesis from `[Nayak2018]` that the base field is algebraically closed. Over any field of
characteristic `≠ 2`, an arbitrary finite-dimensional even-center Heisenberg Lie superalgebra
classifies into a diagonal form `H_c(m, n)` (`DiagEvenHeisenberg F m n c`) with nonzero diagonal
weights `c : Fin n → Fˣ`; over `ℝ`, the `(1 | 2)`-dimensional split form `H_{(1, -1)}(0, 2)` is
an even-center Heisenberg Lie superalgebra that is not isomorphic to `H(0, 2)`. Over an
algebraically closed field of characteristic `≠ 2`, `H_c(m, n) ≃ H(m, n)` holds as stated.
-/

@[expose] public section

namespace Papers.arxiv_2209_09514

section ClassificationHelpers

private lemma span_singleton_eq_of_le_finrank_one {F M : Type*} [Field F] [AddCommGroup M]
    [Module F M] (S : Submodule F M) {z : M} (hzS : z ∈ S) (hz0 : z ≠ 0)
    (hdim : Module.finrank F ↥S = 1) : Submodule.span F {z} = S := by
  have : FiniteDimensional F ↥S := Module.finite_of_finrank_pos (by omega)
  have hle : Submodule.span F {z} ≤ S := Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hzS)
  have hzS' : (⟨z, hzS⟩ : S) ≠ 0 := fun h ↦ hz0 (congrArg Subtype.val h)
  have htop : Submodule.span F {(⟨z, hzS⟩ : S)} = ⊤ :=
    Submodule.eq_top_of_finrank_eq ((finrank_span_singleton hzS').trans hdim.symm)
  refine le_antisymm hle fun x hx ↦ ?_
  have hx' : (⟨x, hx⟩ : S) ∈ Submodule.span F {(⟨z, hzS⟩ : S)} := htop ▸ Submodule.mem_top
  rcases Submodule.mem_span_singleton.mp hx' with ⟨r, hr⟩
  exact Submodule.mem_span_singleton.mpr ⟨r, congrArg Subtype.val hr⟩

private lemma exists_nonzero_mem_of_finrank_one {F M : Type*} [Field F] [AddCommGroup M]
    [Module F M] (S : Submodule F M) (hdim : Module.finrank F ↥S = 1) :
    ∃ z ∈ S, z ≠ 0 := by
  have : Nontrivial ↥S := Module.nontrivial_of_finrank_eq_succ hdim
  obtain ⟨⟨z, hzS⟩, hz0⟩ := exists_ne (0 : ↥S)
  exact ⟨z, hzS, fun h ↦ hz0 (Subtype.ext h)⟩

private noncomputable def bracketCoord {F L : Type*} [Field F] [AddCommGroup L]
    [Module F L] (ℒ : ZMod 2 → Submodule F L) [DirectSum.Decomposition ℒ] [LieSuperalgebra F ℒ]
    {z : L} (hz0 : z ≠ 0)
    (hbr : ∀ u v : L, LieSuperalgebra.bracket ℒ u v ∈ Submodule.span F {z}) :
    L →ₗ[F] L →ₗ[F] F :=
  let φ := LinearEquiv.coord F L z hz0
  let cod (u v : L) : Submodule.span F {z} := ⟨LieSuperalgebra.bracket ℒ u v, hbr u v⟩
  LinearMap.mk₂ F (fun u v ↦ φ (cod u v))
    (fun u₁ u₂ v ↦ by
      have h : cod (u₁ + u₂) v = cod u₁ v + cod u₂ v := Subtype.ext (by simp [cod])
      rw [h, map_add])
    (fun r u v ↦ by
      have h : cod (r • u) v = r • cod u v := Subtype.ext (by simp [cod])
      rw [h, map_smul, smul_eq_mul])
    (fun u v₁ v₂ ↦ by
      have h : cod u (v₁ + v₂) = cod u v₁ + cod u v₂ := Subtype.ext (by simp [cod])
      rw [h, map_add])
    (fun r u v ↦ by
      have h : cod u (r • v) = r • cod u v := Subtype.ext (by simp [cod])
      rw [h, map_smul, smul_eq_mul])

private lemma bracketCoord_smul_eq {F L : Type*} [Field F] [AddCommGroup L]
    [Module F L] (ℒ : ZMod 2 → Submodule F L) [DirectSum.Decomposition ℒ] [LieSuperalgebra F ℒ]
    {z : L} (hz0 : z ≠ 0)
    (hbr : ∀ u v : L, LieSuperalgebra.bracket ℒ u v ∈ Submodule.span F {z}) (u v : L) :
    bracketCoord ℒ hz0 hbr u v • z = LieSuperalgebra.bracket ℒ u v :=
  LinearEquiv.toSpanNonzeroSingleton_symm_apply_smul F L z hz0
    ⟨LieSuperalgebra.bracket ℒ u v, hbr u v⟩

private lemma bracketCoord_eq_iff {F L : Type*} [Field F] [AddCommGroup L]
    [Module F L] (ℒ : ZMod 2 → Submodule F L) [DirectSum.Decomposition ℒ] [LieSuperalgebra F ℒ]
    {z : L} (hz0 : z ≠ 0)
    (hbr : ∀ u v : L, LieSuperalgebra.bracket ℒ u v ∈ Submodule.span F {z}) (u v : L) (c : F) :
    bracketCoord ℒ hz0 hbr u v = c ↔ LieSuperalgebra.bracket ℒ u v = c • z := by
  constructor
  · intro h; rw [← h, bracketCoord_smul_eq]
  · intro h; exact smul_left_injective F hz0 ((bracketCoord_smul_eq ℒ hz0 hbr u v).trans h)

private lemma bracketCoord_eq_zero_iff {F L : Type*} [Field F] [AddCommGroup L]
    [Module F L] (ℒ : ZMod 2 → Submodule F L) [DirectSum.Decomposition ℒ] [LieSuperalgebra F ℒ]
    {z : L} (hz0 : z ≠ 0)
    (hbr : ∀ u v : L, LieSuperalgebra.bracket ℒ u v ∈ Submodule.span F {z}) (u v : L) :
    bracketCoord ℒ hz0 hbr u v = 0 ↔ LieSuperalgebra.bracket ℒ u v = 0 := by
  rw [bracketCoord_eq_iff, zero_smul]

private lemma bracket_mem_center_right_of {F L : Type*} [Field F] [AddCommGroup L]
    [Module F L] (ℒ : ZMod 2 → Submodule F L) [DirectSum.Decomposition ℒ] [LieSuperalgebra F ℒ]
    (u : L) {z : L} (hz : z ∈ LieSuperalgebra.centerSubmodule ℒ) :
    LieSuperalgebra.bracket ℒ u z = 0 := by
  rw [← Superalgebra.proj_zero_add_proj_one ℒ u, map_add, LinearMap.add_apply]
  have h1 := Superalgebra.proj_mem ℒ 0 u
  have h2 := Superalgebra.proj_mem ℒ 1 u
  have hz0 : Superalgebra.proj ℒ 0 z ∈ LieSuperalgebra.centerSubmodule ℒ :=
    (LieSuperalgebra.isGradedSubmodule_centerSubmodule ℒ) 0 z hz
  have hz1 : Superalgebra.proj ℒ 1 z ∈ LieSuperalgebra.centerSubmodule ℒ :=
    (LieSuperalgebra.isGradedSubmodule_centerSubmodule ℒ) 1 z hz
  have aux : ∀ {i j : ZMod 2} {a b : L}, a ∈ ℒ i → b ∈ ℒ j →
      b ∈ LieSuperalgebra.centerSubmodule ℒ → LieSuperalgebra.bracket ℒ a b = 0 := by
    intro i j a b ha hb hbZ
    rw [LieSuperalgebra.bracket_skew ha hb,
      (LieSuperalgebra.mem_centerSubmodule_iff ℒ).mp hbZ a, smul_zero, neg_zero]
  rw [← Superalgebra.proj_zero_add_proj_one ℒ z, map_add, map_add]
  simp only [aux h1 (Superalgebra.proj_mem ℒ 0 z) hz0,
    aux h1 (Superalgebra.proj_mem ℒ 1 z) hz1,
    aux h2 (Superalgebra.proj_mem ℒ 0 z) hz0,
    aux h2 (Superalgebra.proj_mem ℒ 1 z) hz1, add_zero]

end ClassificationHelpers

section EvenClassification

/-- Every finite-dimensional even-center Heisenberg Lie superalgebra over a field `F` with `2 ≠ 0`
is isomorphic to `DiagEvenHeisenberg F m n c` for some `m, n` with `1 ≤ m + n` and
`c : Fin n → Fˣ`. -/
theorem classify_isEvenHeisenberg_diag {F L : Type*} [Field F] [NeZero (2 : F)]
    [AddCommGroup L] [Module F L] [FiniteDimensional F L]
    (ℒ : ZMod 2 → Submodule F L) [DirectSum.Decomposition ℒ] [LieSuperalgebra F ℒ]
    (hHeis : IsEvenHeisenberg F ℒ) :
    ∃ (m n : ℕ) (_hmn : 1 ≤ m + n) (c : Fin n → Fˣ),
      Nonempty (Equiv ℒ (diagEvenHeisenbergGrading F m n (fun j ↦ (c j : F)))) := by
  have hZeq := hHeis.1.1
  have hZdim := hHeis.1.2
  let Z := LieSuperalgebra.centerSubmodule ℒ
  let _ := Superalgebra.decompositionSubGrading ℒ
    (LieSuperalgebra.isGradedSubmodule_centerSubmodule ℒ)
  obtain ⟨⟨z, hzZ⟩, hz_sub, hz0'⟩ := exists_nonzero_mem_of_finrank_one
    (Superalgebra.subGrading ℒ Z 0) hHeis.2.1
  have hz0 : z ≠ 0 := fun h ↦ hz0' (Subtype.ext h)
  have hzL0 : z ∈ ℒ 0 := Superalgebra.mem_subGrading_iff.mp hz_sub
  have hzZ_mem : z ∈ Z := hzZ
  have hZ_span : Submodule.span F {z} = Z :=
    span_singleton_eq_of_le_finrank_one Z hzZ_mem hz0 hZdim
  have hbr : ∀ u v : L, LieSuperalgebra.bracket ℒ u v ∈ Submodule.span F {z} := by
    intro u v
    rw [hZ_span]
    change LieSuperalgebra.bracket ℒ u v ∈ LieSuperalgebra.centerSubmodule ℒ
    rw [hZeq]
    exact LieSuperalgebra.bracket_mem_derivedSubmodule ℒ u v
  let B := bracketCoord ℒ hz0 hbr
  have hB_skew_00 : ∀ u v : L, u ∈ ℒ 0 → v ∈ ℒ 0 → B u v = -B v u := by
    intro u v hu hv
    rw [bracketCoord_eq_iff, LieSuperalgebra.bracket_skew hu hv,
      Superalgebra.koszulSign_zero_left, one_smul, ← bracketCoord_smul_eq ℒ hz0 hbr v u, neg_smul]
  have hB_symm_11 : ∀ u v : L, u ∈ ℒ 1 → v ∈ ℒ 1 → B u v = B v u := by
    intro u v hu hv
    rw [bracketCoord_eq_iff, LieSuperalgebra.bracket_skew hu hv,
      Superalgebra.koszulSign_one_one, Units.neg_smul, one_smul, neg_neg,
      ← bracketCoord_smul_eq ℒ hz0 hbr v u]
  have hB_01_zero : ∀ u v : L, u ∈ ℒ 0 → v ∈ ℒ 1 → B u v = 0 := by
    intro u v hu hv
    rw [bracketCoord_eq_zero_iff]
    have hmem1 : LieSuperalgebra.bracket ℒ u v ∈ ℒ 1 := by
      have h := LieSuperalgebra.bracket_mem_grading hu hv
      rwa [zero_add] at h
    have hmemZ : LieSuperalgebra.bracket ℒ u v ∈ Z := by
      rw [← hZ_span]; exact hbr u v
    rcases Submodule.mem_span_singleton.mp (hZ_span ▸ hmemZ) with ⟨r, hr⟩
    have hproj : Superalgebra.proj ℒ 0 (LieSuperalgebra.bracket ℒ u v) = 0 :=
      Superalgebra.proj_of_mem_ne ℒ hmem1 (by decide)
    rw [← hr, Superalgebra.proj_of_mem_same ℒ (Submodule.smul_mem (ℒ 0) r hzL0)] at hproj
    rw [← hr, hproj]
  have hB_10_zero : ∀ u v : L, u ∈ ℒ 1 → v ∈ ℒ 0 → B u v = 0 := by
    intro u v hu hv
    rw [bracketCoord_eq_zero_iff, LieSuperalgebra.bracket_skew hu hv,
      Superalgebra.koszulSign_zero_right, one_smul,
      (bracketCoord_eq_zero_iff ℒ hz0 hbr v u).mp (hB_01_zero v u hv hu), neg_zero]
  let Z0 : Submodule F ↥(ℒ 0) :=
    { carrier := {x | x.1 ∈ Z}
      zero_mem' := Z.zero_mem
      add_mem' := fun hx hy ↦ Z.add_mem hx hy
      smul_mem' := fun r _ hx ↦ Z.smul_mem r hx }
  have hz_Z0 : (⟨z, hzL0⟩ : ↥(ℒ 0)) ∈ Z0 := hzZ_mem
  have hZ0_span : Z0 = Submodule.span F {⟨z, hzL0⟩} := by
    refine le_antisymm ?_ (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hz_Z0))
    rintro ⟨x, hx0⟩ hxZ
    have hxspan : x ∈ Submodule.span F {z} := hZ_span ▸ hxZ
    rcases Submodule.mem_span_singleton.mp hxspan with ⟨r, rfl⟩
    exact Submodule.mem_span_singleton.mpr ⟨r, Subtype.ext rfl⟩
  have hZ1_bot : ∀ w ∈ ℒ 1, w ∈ Z → w = 0 := by
    intro w hw1 hwZ
    have hw_sub : (⟨w, hwZ⟩ : Z) ∈ Superalgebra.subGrading ℒ Z 1 := hw1
    have hbot : Superalgebra.subGrading ℒ Z 1 = ⊥ :=
      (Submodule.finrank_eq_zero).mp hHeis.2.2
    rw [hbot, Submodule.mem_bot] at hw_sub
    exact congrArg Subtype.val hw_sub
  obtain ⟨V0, hCompl0⟩ := Submodule.exists_isCompl Z0
  let ι0 : ↥V0 →ₗ[F] L := (ℒ 0).subtype.comp V0.subtype
  let ι1 : ↥(ℒ 1) →ₗ[F] L := (ℒ 1).subtype
  let B0 : LinearMap.BilinForm F ↥V0 := B.compl₁₂ ι0 ι0
  let B1 : LinearMap.BilinForm F ↥(ℒ 1) := B.compl₁₂ ι1 ι1
  have hB0_alt : B0.IsAlt := by
    intro x
    have h := hB_skew_00 (ι0 x) (ι0 x) x.1.2 x.1.2
    have h2 : B (ι0 x) (ι0 x) + B (ι0 x) (ι0 x) = 0 := by
      rw [← eq_neg_iff_add_eq_zero]; exact h
    rw [← two_mul] at h2
    exact (mul_eq_zero.mp h2).resolve_left (NeZero.ne (2 : F))
  have hB0_nd : B0.Nondegenerate := by
    rw [LinearMap.BilinForm.nondegenerate_iff_ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    have hx' : ∀ y : ↥V0, B0 x y = 0 := fun y ↦ congrArg (· y) hx
    have hxZ : ι0 x ∈ Z := by
      rw [LieSuperalgebra.mem_centerSubmodule_iff]
      intro y
      rw [← Superalgebra.proj_zero_add_proj_one ℒ y, map_add]
      have hy0_mem : (⟨Superalgebra.proj ℒ 0 y, Superalgebra.proj_mem ℒ 0 y⟩ : ↥(ℒ 0)) ∈
          Z0 ⊔ V0 := hCompl0.sup_eq_top ▸ Submodule.mem_top
      rcases Submodule.mem_sup.mp hy0_mem with ⟨a, haZ0, b, hbV0, hab⟩
      have hy0_eq : Superalgebra.proj ℒ 0 y = a.1 + b.1 := congrArg Subtype.val hab.symm
      have ha_cen : LieSuperalgebra.bracket ℒ (ι0 x) a.1 = 0 :=
        bracket_mem_center_right_of ℒ _ haZ0
      have hb_cen : LieSuperalgebra.bracket ℒ (ι0 x) (ι0 ⟨b, hbV0⟩) = 0 :=
        (bracketCoord_eq_zero_iff ℒ hz0 hbr (ι0 x) (ι0 ⟨b, hbV0⟩)).mp (hx' ⟨b, hbV0⟩)
      have hbr0 : LieSuperalgebra.bracket ℒ (ι0 x) (Superalgebra.proj ℒ 0 y) = 0 := by
        rw [hy0_eq, map_add, ha_cen, zero_add]; exact hb_cen
      have hbr1 : LieSuperalgebra.bracket ℒ (ι0 x) (Superalgebra.proj ℒ 1 y) = 0 :=
        (bracketCoord_eq_zero_iff ℒ hz0 hbr _ _).mp
          (hB_01_zero (ι0 x) (Superalgebra.proj ℒ 1 y) x.1.2 (Superalgebra.proj_mem ℒ 1 y))
      rw [hbr0, hbr1, zero_add]
    have hx_Z0 : x.1 ∈ Z0 := hxZ
    have hx_bot : x.1 ∈ Z0 ⊓ V0 := ⟨hx_Z0, x.2⟩
    rw [hCompl0.inf_eq_bot, Submodule.mem_bot] at hx_bot
    exact Subtype.ext hx_bot
  have hB1_symm : B1.IsSymm := ⟨fun u v ↦ hB_symm_11 u.1 v.1 u.2 v.2⟩
  have hB1_nd : B1.Nondegenerate := by
    rw [LinearMap.BilinForm.nondegenerate_iff_ker_eq_bot, LinearMap.ker_eq_bot']
    intro u hu
    have hu' : ∀ v : ↥(ℒ 1), B1 u v = 0 := fun v ↦ congrArg (· v) hu
    have huZ : u.1 ∈ Z := by
      rw [LieSuperalgebra.mem_centerSubmodule_iff]
      intro y
      rw [← Superalgebra.proj_zero_add_proj_one ℒ y, map_add]
      have hbr0 : LieSuperalgebra.bracket ℒ u.1 (Superalgebra.proj ℒ 0 y) = 0 :=
        (bracketCoord_eq_zero_iff ℒ hz0 hbr _ _).mp
          (hB_10_zero u.1 (Superalgebra.proj ℒ 0 y) u.2 (Superalgebra.proj_mem ℒ 0 y))
      have hbr1 : LieSuperalgebra.bracket ℒ u.1 (Superalgebra.proj ℒ 1 y) = 0 :=
        (bracketCoord_eq_zero_iff ℒ hz0 hbr u.1 (Superalgebra.proj ℒ 1 y)).mp
          (hu' ⟨Superalgebra.proj ℒ 1 y, Superalgebra.proj_mem ℒ 1 y⟩)
      rw [hbr0, hbr1, zero_add]
    exact Subtype.ext (hZ1_bot u.1 u.2 huZ)
  obtain ⟨m, hm_dim, b0, hb0_symp, hb0_ll, hb0_rr⟩ :=
    symplectic_basis_of_nondegenerate_isAlt B0 hB0_alt hB0_nd
  obtain ⟨b1, c, hc⟩ := orthogonal_basis_of_nondegenerate_isSymm B1 hB1_symm hB1_nd
  let n : ℕ := Module.finrank F ↥(ℒ 1)
  have hmn : 1 ≤ m + n := by
    by_contra hcon
    have hm0 : m = 0 := by omega
    have hn0 : n = 0 := by omega
    have hV0_bot : V0 = ⊥ := Submodule.finrank_eq_zero.mp (by rw [hm_dim, hm0, mul_zero])
    have hL1_bot : ℒ 1 = ⊥ := Submodule.finrank_eq_zero.mp hn0
    have hZ_top : Z = ⊤ := by
      rw [eq_top_iff]
      intro w _
      rw [← Superalgebra.proj_zero_add_proj_one ℒ w]
      have hw1 : Superalgebra.proj ℒ 1 w = 0 := by
        have hm := Superalgebra.proj_mem ℒ 1 w
        rwa [hL1_bot, Submodule.mem_bot] at hm
      rw [hw1, add_zero]
      have hw0 : (⟨Superalgebra.proj ℒ 0 w, Superalgebra.proj_mem ℒ 0 w⟩ : ↥(ℒ 0)) ∈ Z0 ⊔ V0 :=
        hCompl0.sup_eq_top ▸ Submodule.mem_top
      rw [hV0_bot, sup_bot_eq] at hw0
      exact hw0
    have hDer_bot : LieSuperalgebra.derivedSubmodule ℒ = ⊥ := by
      rw [← isAbelian_iff_derivedSubmodule_eq_bot ℒ]
      intro a b
      have haZ : a ∈ Z := hZ_top ▸ Submodule.mem_top
      exact (LieSuperalgebra.mem_centerSubmodule_iff ℒ).mp haZ b
    have hbot1 : Module.finrank F ↥(LieSuperalgebra.centerSubmodule ℒ) = 0 := by
      rw [hZeq, hDer_bot, finrank_bot]
    omega
  refine ⟨m, n, hmn, c, ?_⟩
  let x₁ (i : Fin m) : L := ι0 (b0 (Sum.inl i))
  let x₂ (i : Fin m) : L := ι0 (b0 (Sum.inr i))
  let y (j : Fin n) : L := ι1 (b1 j)
  have hx₁0 : ∀ i, x₁ i ∈ ℒ 0 := fun i ↦ (b0 (Sum.inl i)).1.2
  have hx₂0 : ∀ i, x₂ i ∈ ℒ 0 := fun i ↦ (b0 (Sum.inr i)).1.2
  have hy1 : ∀ j, y j ∈ ℒ 1 := fun j ↦ (b1 j).2
  have hbr_x₁_x₂ : ∀ i j, LieSuperalgebra.bracket ℒ (x₁ i) (x₂ j) = if i = j then z else 0 := by
    intro i j
    rw [← bracketCoord_smul_eq ℒ hz0 hbr]
    change B0 (b0 (Sum.inl i)) (b0 (Sum.inr j)) • z = if i = j then z else 0
    rw [hb0_symp i j]
    split_ifs <;> simp
  have hbr_x₁_x₁ : ∀ i j, LieSuperalgebra.bracket ℒ (x₁ i) (x₁ j) = 0 := fun i j ↦ by
    rw [← bracketCoord_smul_eq ℒ hz0 hbr]
    change B0 (b0 (Sum.inl i)) (b0 (Sum.inl j)) • z = 0
    rw [hb0_ll i j, zero_smul]
  have hbr_x₂_x₂ : ∀ i j, LieSuperalgebra.bracket ℒ (x₂ i) (x₂ j) = 0 := fun i j ↦ by
    rw [← bracketCoord_smul_eq ℒ hz0 hbr]
    change B0 (b0 (Sum.inr i)) (b0 (Sum.inr j)) • z = 0
    rw [hb0_rr i j, zero_smul]
  have hbr_y_y : ∀ i j, LieSuperalgebra.bracket ℒ (y i) (y j) =
      if i = j then (c i : F) • z else 0 := fun i j ↦ by
    rw [← bracketCoord_smul_eq ℒ hz0 hbr]
    change B1 (b1 i) (b1 j) • z = if i = j then (c i : F) • z else 0
    rw [hc i j]
    split_ifs <;> simp
  have hbr_x₁_y : ∀ i j, LieSuperalgebra.bracket ℒ (x₁ i) (y j) = 0 := fun i j ↦
    (bracketCoord_eq_zero_iff ℒ hz0 hbr _ _).mp (hB_01_zero _ _ (hx₁0 i) (hy1 j))
  have hbr_x₂_y : ∀ i j, LieSuperalgebra.bracket ℒ (x₂ i) (y j) = 0 := fun i j ↦
    (bracketCoord_eq_zero_iff ℒ hz0 hbr _ _).mp (hB_01_zero _ _ (hx₂0 i) (hy1 j))
  have hbr_z_l : ∀ w : L, LieSuperalgebra.bracket ℒ z w = 0 := fun w ↦
    (LieSuperalgebra.mem_centerSubmodule_iff ℒ).mp hzZ_mem w
  have hbr_z_r : ∀ w : L, LieSuperalgebra.bracket ℒ w z = 0 := fun w ↦
    bracket_mem_center_right_of ℒ w hzZ_mem
  let toL : DiagEvenHeisenberg F m n (fun j ↦ (c j : F)) →ₗ[F] L :=
    { toFun := fun u ↦
        (∑ i : Fin m, u.x₁ i • x₁ i) + (∑ i : Fin m, u.x₂ i • x₂ i) + u.z • z +
          ∑ j : Fin n, u.y j • y j
      map_add' := fun u v ↦ by
        simp only [diagEven_add_x₁, diagEven_add_x₂, diagEven_add_y, diagEven_add_z, Pi.add_apply,
          add_smul, Finset.sum_add_distrib]
        abel
      map_smul' := fun r u ↦ by
        simp only [diagEven_smul_x₁, diagEven_smul_x₂, diagEven_smul_y, diagEven_smul_z,
          Pi.smul_apply, smul_eq_mul, smul_add, Finset.smul_sum, smul_smul, RingHom.id_apply] }
  have htoL_homog : TauCeti.LinearMap.IsHomogeneous toL
      (diagEvenHeisenbergGrading F m n (fun j ↦ (c j : F))) ℒ 0 := by
    rw [TauCeti.LinearMap.isHomogeneous_def]
    intro i u hu
    rw [add_zero]
    rcases Superalgebra.eq_zero_or_eq_one i with rfl | rfl
    · have huy : u.y = 0 := mem_diagEvenHeisenbergGrading_zero.mp hu
      change (∑ k, u.x₁ k • x₁ k) + (∑ k, u.x₂ k • x₂ k) + u.z • z +
          ∑ j, u.y j • y j ∈ ℒ 0
      rw [huy]
      simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, add_zero]
      exact (ℒ 0).add_mem
        ((ℒ 0).add_mem (Submodule.sum_mem _ fun k _ ↦ (ℒ 0).smul_mem _ (hx₁0 k))
          (Submodule.sum_mem _ fun k _ ↦ (ℒ 0).smul_mem _ (hx₂0 k)))
        ((ℒ 0).smul_mem _ hzL0)
    · have hu1 := mem_diagEvenHeisenbergGrading_one.mp hu
      change (∑ k, u.x₁ k • x₁ k) + (∑ k, u.x₂ k • x₂ k) + u.z • z +
          ∑ j, u.y j • y j ∈ ℒ 1
      rw [hu1.1, hu1.2.1, hu1.2.2]
      simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, add_zero, zero_add]
      exact Submodule.sum_mem _ fun j _ ↦ (ℒ 1).smul_mem _ (hy1 j)
  have htoL_br : ∀ u v : DiagEvenHeisenberg F m n (fun j ↦ (c j : F)),
      toL (LieSuperalgebra.bracket (diagEvenHeisenbergGrading F m n (fun j ↦ (c j : F))) u v) =
        LieSuperalgebra.bracket ℒ (toL u) (toL v) := by
    intro u v
    have hL : ∀ (a : DiagEvenHeisenberg F m n (fun j ↦ (c j : F))),
        toL a = (∑ i, a.x₁ i • x₁ i) + (∑ i, a.x₂ i • x₂ i) + a.z • z + ∑ j, a.y j • y j :=
      fun _ ↦ rfl
    rw [diagEven_bracket_apply]
    have hlhs : toL ⟨0, 0, (∑ i : Fin m, (u.x₁ i * v.x₂ i - u.x₂ i * v.x₁ i)) +
        ∑ j : Fin n, (c j : F) * u.y j * v.y j, 0⟩ =
        ((∑ i : Fin m, (u.x₁ i * v.x₂ i - u.x₂ i * v.x₁ i)) +
          ∑ j : Fin n, (c j : F) * u.y j * v.y j) • z := by
      simp [toL]
    rw [hlhs, hL u, hL v]
    have hbr_x₂_x₁ : ∀ i j, LieSuperalgebra.bracket ℒ (x₂ i) (x₁ j) =
        if i = j then -z else 0 := fun i j ↦ by
      rw [LieSuperalgebra.bracket_skew (hx₂0 i) (hx₁0 j), Superalgebra.koszulSign_zero_left,
        one_smul, hbr_x₁_x₂ j i]
      split_ifs with h1 h2 h2
      · rfl
      · exact False.elim (h2 h1.symm)
      · exact False.elim (h1 h2.symm)
      · rw [neg_zero]
    have hbr_y_x₁ : ∀ j i, LieSuperalgebra.bracket ℒ (y j) (x₁ i) = 0 := fun j i ↦ by
      rw [LieSuperalgebra.bracket_skew (hy1 j) (hx₁0 i), Superalgebra.koszulSign_zero_right,
        one_smul, hbr_x₁_y i j, neg_zero]
    have hbr_y_x₂ : ∀ j i, LieSuperalgebra.bracket ℒ (y j) (x₂ i) = 0 := fun j i ↦ by
      rw [LieSuperalgebra.bracket_skew (hy1 j) (hx₂0 i), Superalgebra.koszulSign_zero_right,
        one_smul, hbr_x₂_y i j, neg_zero]
    simp only [map_add, LinearMap.add_apply, map_sum, LinearMap.coe_sum, Finset.sum_apply,
      map_smul, LinearMap.smul_apply, hbr_x₁_x₁, hbr_x₂_x₂, hbr_x₁_y, hbr_x₂_y,
      hbr_y_x₁, hbr_y_x₂, hbr_z_l, hbr_z_r, smul_zero, Finset.sum_const_zero, add_zero, zero_add]
    simp only [hbr_x₁_x₂, hbr_x₂_x₁, hbr_y_y]
    simp only [smul_ite, smul_zero, Finset.mem_univ, ↓reduceIte,
      Finset.sum_ite_eq', smul_neg, smul_smul]
    simp only [sub_smul, Finset.sum_sub_distrib, add_smul, Finset.sum_smul]
    congr 1
    · rw [sub_eq_add_neg, add_comm (∑ i : Fin m, (u.x₁ i * v.x₂ i) • z), ← Finset.sum_neg_distrib]
      refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
        (Finset.sum_congr rfl fun i _ ↦ ?_)
      · rw [mul_comm]
      · rw [mul_comm]
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [show (c j : F) * u.y j * v.y j = v.y j * (u.y j * (c j : F)) by ring]
  let fHom : Hom (diagEvenHeisenbergGrading F m n (fun j ↦ (c j : F))) ℒ :=
    ⟨toL, htoL_homog, htoL_br⟩
  have hbij : Function.Bijective fHom := by
    have hinj : Function.Injective fHom := by
      change Function.Injective toL
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro u hu
      have hu0 : toL u = 0 := hu
      have hproj0 : Superalgebra.proj ℒ 0 (toL u) = 0 := by rw [hu0, map_zero]
      have hproj1 : Superalgebra.proj ℒ 1 (toL u) = 0 := by rw [hu0, map_zero]
      have hu0_mem : (∑ i, u.x₁ i • x₁ i) + (∑ i, u.x₂ i • x₂ i) + u.z • z ∈ ℒ 0 :=
        (ℒ 0).add_mem ((ℒ 0).add_mem (Submodule.sum_mem _ fun i _ ↦ (ℒ 0).smul_mem _ (hx₁0 i))
          (Submodule.sum_mem _ fun i _ ↦ (ℒ 0).smul_mem _ (hx₂0 i))) ((ℒ 0).smul_mem _ hzL0)
      have hu1_mem : ∑ j, u.y j • y j ∈ ℒ 1 :=
        Submodule.sum_mem _ fun j _ ↦ (ℒ 1).smul_mem _ (hy1 j)
      have hpart0 : (∑ i, u.x₁ i • x₁ i) + (∑ i, u.x₂ i • x₂ i) + u.z • z = 0 := by
        have h' : Superalgebra.proj ℒ 0
            (((∑ i, u.x₁ i • x₁ i) + (∑ i, u.x₂ i • x₂ i) + u.z • z) + ∑ j, u.y j • y j) =
            0 := by
          simpa [toL] using hproj0
        rw [map_add, Superalgebra.proj_of_mem_same ℒ hu0_mem,
          Superalgebra.proj_of_mem_ne ℒ hu1_mem (by decide), add_zero] at h'
        exact h'
      have hpart1 : ∑ j, u.y j • y j = 0 := by
        have h' : Superalgebra.proj ℒ 1
            (((∑ i, u.x₁ i • x₁ i) + (∑ i, u.x₂ i • x₂ i) + u.z • z) + ∑ j, u.y j • y j) =
            0 := by
          simpa [toL] using hproj1
        rw [map_add, Superalgebra.proj_of_mem_ne ℒ hu0_mem (by decide),
          Superalgebra.proj_of_mem_same ℒ hu1_mem, zero_add] at h'
        exact h'
      have huy : u.y = 0 := by
        have hsum1 : ∑ j : Fin n, u.y j • b1 j = 0 := Subtype.ext (by simpa [y, ι1] using hpart1)
        exact funext fun j ↦ (Fintype.linearIndependent_iff.mp b1.linearIndependent) u.y hsum1 j
      let pV0_mem : ↥(ℒ 0) :=
        ⟨(∑ i, u.x₁ i • x₁ i) + (∑ i, u.x₂ i • x₂ i),
          (ℒ 0).add_mem (Submodule.sum_mem _ fun i _ ↦ (ℒ 0).smul_mem _ (hx₁0 i))
            (Submodule.sum_mem _ fun i _ ↦ (ℒ 0).smul_mem _ (hx₂0 i))⟩
      have hpV0 : pV0_mem ∈ V0 := by
        have hsum_mem : (∑ i, u.x₁ i • (b0 (Sum.inl i)).1) +
            (∑ i, u.x₂ i • (b0 (Sum.inr i)).1) ∈ V0 :=
          V0.add_mem (Submodule.sum_mem _ fun i _ ↦ V0.smul_mem _ (b0 (Sum.inl i)).2)
            (Submodule.sum_mem _ fun i _ ↦ V0.smul_mem _ (b0 (Sum.inr i)).2)
        have heq : (∑ i, u.x₁ i • (b0 (Sum.inl i)).1) + (∑ i, u.x₂ i • (b0 (Sum.inr i)).1) =
            pV0_mem := by
          ext; simp [pV0_mem, x₁, x₂, ι0]
        rwa [← heq]
      have hpZ0 : (⟨u.z • z, (ℒ 0).smul_mem _ hzL0⟩ : ↥(ℒ 0)) ∈ Z0 :=
        Z.smul_mem _ hzZ_mem
      have hsum_L0 : pV0_mem + ⟨u.z • z, (ℒ 0).smul_mem _ hzL0⟩ = 0 := Subtype.ext hpart0
      have hpV0_eq : pV0_mem = -⟨u.z • z, (ℒ 0).smul_mem _ hzL0⟩ :=
        eq_neg_of_add_eq_zero_left hsum_L0
      have hpV0_Z0 : pV0_mem ∈ Z0 := hpV0_eq ▸ Z0.neg_mem hpZ0
      have hpV0_0 : pV0_mem = 0 := by
        have hm : pV0_mem ∈ Z0 ⊓ V0 := ⟨hpV0_Z0, hpV0⟩
        rwa [hCompl0.inf_eq_bot, Submodule.mem_bot] at hm
      have huz_0 : u.z • z = 0 := by
        have h := congrArg Subtype.val hsum_L0
        rw [hpV0_0, ZeroMemClass.coe_zero, zero_add] at h
        exact h
      have huz : u.z = 0 := (smul_eq_zero.mp huz_0).resolve_right hz0
      have hb0_sum : ∑ s : Fin m ⊕ Fin m, Sum.elim u.x₁ u.x₂ s • b0 s = 0 := by
        apply Subtype.ext; apply Subtype.ext
        rw [Fintype.sum_sum_type]
        have h0 := congrArg Subtype.val hpV0_0
        simpa [pV0_mem, x₁, x₂, ι0] using h0
      have hcoord0 := Fintype.linearIndependent_iff.mp b0.linearIndependent _ hb0_sum
      have hux1 : u.x₁ = 0 := funext fun i ↦ hcoord0 (Sum.inl i)
      have hux2 : u.x₂ = 0 := funext fun i ↦ hcoord0 (Sum.inr i)
      ext <;> simp [hux1, hux2, huz, huy]
    have hsurj : Function.Surjective fHom := by
      intro w
      have hw0 : (⟨Superalgebra.proj ℒ 0 w, Superalgebra.proj_mem ℒ 0 w⟩ : ↥(ℒ 0)) ∈ Z0 ⊔ V0 :=
        hCompl0.sup_eq_top ▸ Submodule.mem_top
      rcases Submodule.mem_sup.mp hw0 with ⟨a, haZ0, b, hbV0, hab⟩
      have ha_span : a ∈ Submodule.span F {(⟨z, hzL0⟩ : ↥(ℒ 0))} := hZ0_span ▸ haZ0
      rcases Submodule.mem_span_singleton.mp ha_span with ⟨rz, hrz⟩
      have hb_sum := b0.sum_repr ⟨b, hbV0⟩
      let cx1 : Fin m → F := fun i ↦ b0.repr ⟨b, hbV0⟩ (Sum.inl i)
      let cx2 : Fin m → F := fun i ↦ b0.repr ⟨b, hbV0⟩ (Sum.inr i)
      let cy : Fin n → F := fun j ↦
        b1.repr ⟨Superalgebra.proj ℒ 1 w, Superalgebra.proj_mem ℒ 1 w⟩ j
      refine ⟨⟨cx1, cx2, rz, cy⟩, ?_⟩
      change (∑ i, cx1 i • x₁ i) + (∑ i, cx2 i • x₂ i) + rz • z + ∑ j, cy j • y j = w
      have h1 : (∑ i, cx1 i • x₁ i) + (∑ i, cx2 i • x₂ i) = b.1 := by
        have h := congrArg (fun t : ↥V0 ↦ (t.1.1 : L)) hb_sum
        rw [Fintype.sum_sum_type] at h
        simpa [cx1, cx2, x₁, x₂, ι0] using h
      have h2 : rz • z = a.1 := congrArg (fun t : ↥(ℒ 0) ↦ t.1) hrz
      have h3 : ∑ j, cy j • y j = Superalgebra.proj ℒ 1 w := by
        have h := b1.sum_repr ⟨Superalgebra.proj ℒ 1 w, Superalgebra.proj_mem ℒ 1 w⟩
        have h' := congrArg (fun t : ↥(ℒ 1) ↦ t.1) h
        simpa [cy, y, ι1, -Module.Basis.sum_repr] using h'
      have hab' : a.1 + b.1 = Superalgebra.proj ℒ 0 w := congrArg Subtype.val hab
      rw [h1, h2, h3, add_comm b.1 a.1, hab', Superalgebra.proj_zero_add_proj_one ℒ w]
    exact ⟨hinj, hsurj⟩
  exact ⟨(Equiv.ofBijective fHom hbij).symm⟩

/-- Over an algebraically closed field `F` with `2 ≠ 0`, every diagonal even-center Heisenberg
Lie superalgebra `DiagEvenHeisenberg F m n (fun j ↦ (c j : F))` (`c : Fin n → Fˣ`) is
isomorphic to `EvenHeisenberg F m n`. -/
noncomputable def diagEvenEquivEvenOfIsAlgClosed (F : Type*) [Field F] [IsAlgClosed F]
    (m n : ℕ) (c : Fin n → Fˣ) :
    Equiv (diagEvenHeisenbergGrading F m n (fun j ↦ (c j : F))) (evenHeisenbergGrading F m n) := by
  have hsq : ∀ j : Fin n, ∃ r : Fˣ, (r : F) * (r : F) = (c j : F) := fun j ↦ by
    obtain ⟨r, hr⟩ := IsAlgClosed.isSquare (c j : F)
    have hr0 : r ≠ 0 := by intro h0; rw [h0, mul_zero] at hr; exact (c j).ne_zero hr
    exact ⟨Units.mk0 r hr0, hr.symm⟩
  let r : Fin n → Fˣ := fun j ↦ (hsq j).choose
  have hr : ∀ j : Fin n, (r j : F) * (r j : F) = (c j : F) := fun j ↦ (hsq j).choose_spec
  let toLin : DiagEvenHeisenberg F m n (fun j ↦ (c j : F)) →ₗ[F] EvenHeisenberg F m n :=
    { toFun := fun u ↦ ⟨u.x₁, u.x₂, u.z, fun j ↦ (r j : F) * u.y j⟩
      map_add' := fun u v ↦ by
        ext k <;> simp [mul_add]
      map_smul' := fun s u ↦ by
        ext k <;> simp [mul_left_comm] }
  let invLin : EvenHeisenberg F m n →ₗ[F] DiagEvenHeisenberg F m n (fun j ↦ (c j : F)) :=
    { toFun := fun u ↦ ⟨u.x₁, u.x₂, u.z, fun j ↦ (r j : F)⁻¹ * u.y j⟩
      map_add' := fun u v ↦ by
        ext k <;> simp [mul_add]
      map_smul' := fun s u ↦ by
        ext k <;> simp [mul_left_comm] }
  let leq : DiagEvenHeisenberg F m n (fun j ↦ (c j : F)) ≃ₗ[F] EvenHeisenberg F m n :=
    LinearEquiv.ofLinearMap toLin invLin
      (LinearMap.ext fun u ↦ by
        ext k
        · rfl
        · rfl
        · rfl
        · change (r k : F) * ((r k : F)⁻¹ * u.y k) = u.y k
          rw [← mul_assoc, mul_inv_cancel₀ (r k).ne_zero, one_mul])
      (LinearMap.ext fun u ↦ by
        ext k
        · rfl
        · rfl
        · rfl
        · change (r k : F)⁻¹ * ((r k : F) * u.y k) = u.y k
          rw [← mul_assoc, inv_mul_cancel₀ (r k).ne_zero, one_mul])
  refine ⟨leq, TauCeti.LinearMap.isHomogeneous_def.mpr fun i u hu ↦ ?_, fun u v ↦ ?_⟩
  · rw [add_zero]
    rcases Superalgebra.eq_zero_or_eq_one i with rfl | rfl
    · have huy : u.y = 0 := mem_diagEvenHeisenbergGrading_zero.mp hu
      exact mem_diagEvenHeisenbergGrading_zero.mpr (funext fun j ↦ by simp [leq, toLin, huy])
    · have hu1 := mem_diagEvenHeisenbergGrading_one.mp hu
      exact mem_diagEvenHeisenbergGrading_one.mpr ⟨hu1.1, hu1.2.1, hu1.2.2⟩
  · change toLin (LieSuperalgebra.bracket _ u v) =
      LieSuperalgebra.bracket (evenHeisenbergGrading F m n) (toLin u) (toLin v)
    rw [diagEven_bracket_apply, diagEven_bracket_apply]
    ext k
    · rfl
    · rfl
    · simp only [toLin, LinearMap.coe_mk, AddHom.coe_mk, one_mul]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      calc (c j : F) * u.y j * v.y j
          = ((r j : F) * (r j : F)) * u.y j * v.y j := by rw [hr j]
        _ = ((r j : F) * u.y j) * ((r j : F) * v.y j) := by ring
    · simp [toLin]

/-- Over an algebraically closed field `F` with `2 ≠ 0`, every finite-dimensional even-center
Heisenberg Lie superalgebra is isomorphic to `EvenHeisenberg F m n` for some `m, n` with
`1 ≤ m + n`. -/
theorem classify_isEvenHeisenberg_algClosed (F : Type*) {L : Type*} [Field F] [IsAlgClosed F]
    [NeZero (2 : F)] [AddCommGroup L] [Module F L] [FiniteDimensional F L]
    (ℒ : ZMod 2 → Submodule F L) [DirectSum.Decomposition ℒ] [LieSuperalgebra F ℒ]
    (hHeis : IsEvenHeisenberg F ℒ) :
    ∃ (m n : ℕ) (_hmn : 1 ≤ m + n), Nonempty (Equiv ℒ (evenHeisenbergGrading F m n)) := by
  obtain ⟨m, n, hmn, c, ⟨e⟩⟩ := classify_isEvenHeisenberg_diag ℒ hHeis
  exact ⟨m, n, hmn, ⟨e.trans (diagEvenEquivEvenOfIsAlgClosed F m n c)⟩⟩

end EvenClassification

section RealCounterexample

/-- Split diagonal weights `(1, -1)` on `Fin 2 → ℝ`. -/
def realSplitCoeffs : Fin 2 → ℝ := ![1, -1]

@[simp] theorem realSplitCoeffs_zero : realSplitCoeffs 0 = 1 := rfl
@[simp] theorem realSplitCoeffs_one : realSplitCoeffs 1 = -1 := rfl

/-- The `(1 | 2)`-dimensional split real even-center Heisenberg Lie superalgebra
`H_{(1, -1)}(0, 2)`. -/
abbrev RealSplitEvenHeisenberg : Type := DiagEvenHeisenberg ℝ 0 2 realSplitCoeffs

/-- Canonical `ZMod 2`-grading on `RealSplitEvenHeisenberg`. -/
abbrev realSplitEvenHeisenbergGrading : ZMod 2 → Submodule ℝ RealSplitEvenHeisenberg :=
  diagEvenHeisenbergGrading ℝ 0 2 realSplitCoeffs

/-- `RealSplitEvenHeisenberg` is a `(1 | 2)`-dimensional even-center Heisenberg Lie superalgebra
over `ℝ`. -/
theorem isEvenHeisenberg_realSplitEvenHeisenberg :
    IsEvenHeisenberg ℝ realSplitEvenHeisenbergGrading :=
  isEvenHeisenberg_diagEvenHeisenberg (by omega) fun j ↦ by fin_cases j <;> norm_num

/-- `RealSplitEvenHeisenberg` has superdimension `(1 | 2)`. -/
theorem hasSuperdim_realSplitEvenHeisenberg :
    HasSuperdim ℝ realSplitEvenHeisenbergGrading 1 2 := by
  simpa using hasSuperdim_diagEvenHeisenberg ℝ 0 2 realSplitCoeffs

/-- Over `ℝ`, the `(1 | 2)`-dimensional split even-center Heisenberg Lie superalgebra
`H_{(1, -1)}(0, 2)` is NOT isomorphic to `H(0, 2)` (`EvenHeisenberg ℝ 0 2`): any isomorphism sends
nonzero odd elements to nonzero odd elements, whereas `[y, y] = 0` for `y = y₀ + y₁` in
`RealSplitEvenHeisenberg`, while `[w, w] = (w_y(0)² + w_y(1)²) • z ≠ 0` for every nonzero odd
element `w` in `EvenHeisenberg ℝ 0 2`. -/
theorem not_nonempty_equiv_realSplitEvenHeisenberg_evenHeisenberg :
    ¬ Nonempty (Equiv realSplitEvenHeisenbergGrading (evenHeisenbergGrading ℝ 0 2)) := by
  rintro ⟨e⟩
  let u : RealSplitEvenHeisenberg := diagEvenY ℝ 0 + diagEvenY ℝ 1
  have hu1 : u ∈ realSplitEvenHeisenbergGrading 1 :=
    (realSplitEvenHeisenbergGrading 1).add_mem (diagEvenY_mem_one ℝ 0) (diagEvenY_mem_one ℝ 1)
  have hu_ne : u ≠ 0 := by
    intro h0
    have h := congrArg (fun v : RealSplitEvenHeisenberg ↦ v.y 0) h0
    simp [u] at h
  have hbr_u : LieSuperalgebra.bracket realSplitEvenHeisenbergGrading u u = 0 := by
    ext k
    · exact Fin.elim0 k
    · exact Fin.elim0 k
    · change (∑ i : Fin 0, (u.x₁ i * u.x₂ i - u.x₂ i * u.x₁ i)) +
          ∑ j : Fin 2, realSplitCoeffs j * u.y j * u.y j = 0
      simp only [Finset.univ_eq_empty, Finset.sum_empty, zero_add, Fin.sum_univ_two,
        realSplitCoeffs_zero, realSplitCoeffs_one]
      have hy0 : u.y 0 = 1 := by simp [u]
      have hy1 : u.y 1 = 1 := by simp [u]
      rw [hy0, hy1]
      norm_num
    · simp
  let w : EvenHeisenberg ℝ 0 2 := e u
  have hw1 : w ∈ evenHeisenbergGrading ℝ 0 2 1 := by
    have h := e.map_mem hu1
    simpa using h
  have hw_ne : w ≠ 0 := fun h0 ↦ hu_ne (e.toLinearEquiv.injective (h0.trans (map_zero e).symm))
  have hw_parts := mem_diagEvenHeisenbergGrading_one.mp hw1
  have hbr_w : LieSuperalgebra.bracket (evenHeisenbergGrading ℝ 0 2) w w = 0 := by
    change LieSuperalgebra.bracket (evenHeisenbergGrading ℝ 0 2) (e u) (e u) = 0
    rw [← e.map_bracket, hbr_u, map_zero]
  have hsq : w.y 0 * w.y 0 + w.y 1 * w.y 1 = 0 := by
    have hz := congrArg DiagEvenHeisenberg.z hbr_w
    simpa [diagEven_bracket_apply, Fin.sum_univ_two] using hz
  have hy0 : w.y 0 = 0 := by
    have : w.y 0 ^ 2 + w.y 1 ^ 2 = 0 := by simpa [sq] using hsq
    nlinarith [sq_nonneg (w.y 0), sq_nonneg (w.y 1)]
  have hy1 : w.y 1 = 0 := by
    have : w.y 0 ^ 2 + w.y 1 ^ 2 = 0 := by simpa [sq] using hsq
    nlinarith [sq_nonneg (w.y 0), sq_nonneg (w.y 1)]
  have hy_eq : w.y = 0 := funext fun j ↦ by fin_cases j <;> assumption
  exact hw_ne (by ext <;> simp [hw_parts.1, hw_parts.2.1, hw_parts.2.2, hy_eq])

end RealCounterexample

section OddClassification

/-- Every finite-dimensional odd-center Heisenberg Lie superalgebra over any field `F` is
isomorphic to `OddHeisenberg F m` for some `m ≥ 1`. -/
theorem classify_isOddHeisenberg {F L : Type*} [Field F] [AddCommGroup L] [Module F L]
    [FiniteDimensional F L] (ℒ : ZMod 2 → Submodule F L) [DirectSum.Decomposition ℒ]
    [LieSuperalgebra F ℒ] (hHeis : IsOddHeisenberg F ℒ) :
    ∃ (m : ℕ) (_hm : 1 ≤ m), Nonempty (Equiv ℒ (oddHeisenbergGrading F m)) := by
  have hZeq := hHeis.1.1
  have hZdim := hHeis.1.2
  let Z := LieSuperalgebra.centerSubmodule ℒ
  let _ := Superalgebra.decompositionSubGrading ℒ
    (LieSuperalgebra.isGradedSubmodule_centerSubmodule ℒ)
  obtain ⟨⟨z, hzZ⟩, hz_sub, hz0'⟩ := exists_nonzero_mem_of_finrank_one
    (Superalgebra.subGrading ℒ Z 1) hHeis.2.2
  have hz0 : z ≠ 0 := fun h ↦ hz0' (Subtype.ext h)
  have hzL1 : z ∈ ℒ 1 := Superalgebra.mem_subGrading_iff.mp hz_sub
  have hzZ_mem : z ∈ Z := hzZ
  have hZ_span : Submodule.span F {z} = Z :=
    span_singleton_eq_of_le_finrank_one Z hzZ_mem hz0 hZdim
  have hbr : ∀ u v : L, LieSuperalgebra.bracket ℒ u v ∈ Submodule.span F {z} := by
    intro u v
    rw [hZ_span]
    change LieSuperalgebra.bracket ℒ u v ∈ LieSuperalgebra.centerSubmodule ℒ
    rw [hZeq]
    exact LieSuperalgebra.bracket_mem_derivedSubmodule ℒ u v
  let B := bracketCoord ℒ hz0 hbr
  have hB_00_zero : ∀ u v : L, u ∈ ℒ 0 → v ∈ ℒ 0 → B u v = 0 := by
    intro u v hu hv
    rw [bracketCoord_eq_zero_iff]
    have hmem0 : LieSuperalgebra.bracket ℒ u v ∈ ℒ 0 := by
      have h := LieSuperalgebra.bracket_mem_grading hu hv
      rwa [zero_add] at h
    have hmemZ : LieSuperalgebra.bracket ℒ u v ∈ Z := by
      rw [← hZ_span]; exact hbr u v
    rcases Submodule.mem_span_singleton.mp (hZ_span ▸ hmemZ) with ⟨r, hr⟩
    have hproj : Superalgebra.proj ℒ 1 (LieSuperalgebra.bracket ℒ u v) = 0 :=
      Superalgebra.proj_of_mem_ne ℒ hmem0 (by decide)
    rw [← hr, Superalgebra.proj_of_mem_same ℒ (Submodule.smul_mem (ℒ 1) r hzL1)] at hproj
    rw [← hr, hproj]
  have hB_11_zero : ∀ u v : L, u ∈ ℒ 1 → v ∈ ℒ 1 → B u v = 0 := by
    intro u v hu hv
    rw [bracketCoord_eq_zero_iff]
    have hmem0 : LieSuperalgebra.bracket ℒ u v ∈ ℒ 0 := by
      have h := LieSuperalgebra.bracket_mem_grading hu hv
      rwa [show (1 : ZMod 2) + 1 = 0 by decide] at h
    have hmemZ : LieSuperalgebra.bracket ℒ u v ∈ Z := by
      rw [← hZ_span]; exact hbr u v
    rcases Submodule.mem_span_singleton.mp (hZ_span ▸ hmemZ) with ⟨r, hr⟩
    have hproj : Superalgebra.proj ℒ 1 (LieSuperalgebra.bracket ℒ u v) = 0 :=
      Superalgebra.proj_of_mem_ne ℒ hmem0 (by decide)
    rw [← hr, Superalgebra.proj_of_mem_same ℒ (Submodule.smul_mem (ℒ 1) r hzL1)] at hproj
    rw [← hr, hproj]
  have hZ0_bot : ∀ w ∈ ℒ 0, w ∈ Z → w = 0 := by
    intro w hw0 hwZ
    have hw_sub : (⟨w, hwZ⟩ : Z) ∈ Superalgebra.subGrading ℒ Z 0 := hw0
    have hbot : Superalgebra.subGrading ℒ Z 0 = ⊥ :=
      Submodule.finrank_eq_zero.mp hHeis.2.1
    rw [hbot, Submodule.mem_bot] at hw_sub
    exact congrArg Subtype.val hw_sub
  let Z1 : Submodule F ↥(ℒ 1) :=
    { carrier := {y | y.1 ∈ Z}
      zero_mem' := Z.zero_mem
      add_mem' := fun hx hy ↦ Z.add_mem hx hy
      smul_mem' := fun r _ hx ↦ Z.smul_mem r hx }
  have hz_Z1 : (⟨z, hzL1⟩ : ↥(ℒ 1)) ∈ Z1 := hzZ_mem
  have hZ1_span : Z1 = Submodule.span F {⟨z, hzL1⟩} := by
    refine le_antisymm ?_ (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hz_Z1))
    rintro ⟨y, hy1⟩ hyZ
    have hyspan : y ∈ Submodule.span F {z} := hZ_span ▸ hyZ
    rcases Submodule.mem_span_singleton.mp hyspan with ⟨r, rfl⟩
    exact Submodule.mem_span_singleton.mpr ⟨r, Subtype.ext rfl⟩
  obtain ⟨V1, hCompl1⟩ := Submodule.exists_isCompl Z1
  let ι0 : ↥(ℒ 0) →ₗ[F] L := (ℒ 0).subtype
  let ι1 : ↥V1 →ₗ[F] L := (ℒ 1).subtype.comp V1.subtype
  let B01 : ↥(ℒ 0) →ₗ[F] ↥V1 →ₗ[F] F := B.compl₁₂ ι0 ι1
  have hB01_injL : LinearMap.ker B01 = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro u hu
    have hu' : ∀ v : ↥V1, B01 u v = 0 := fun v ↦ congrArg (· v) hu
    have huZ : u.1 ∈ Z := by
      rw [LieSuperalgebra.mem_centerSubmodule_iff]
      intro y
      rw [← Superalgebra.proj_zero_add_proj_one ℒ y, map_add]
      have hbr0 : LieSuperalgebra.bracket ℒ u.1 (Superalgebra.proj ℒ 0 y) = 0 :=
        (bracketCoord_eq_zero_iff ℒ hz0 hbr _ _).mp
          (hB_00_zero u.1 (Superalgebra.proj ℒ 0 y) u.2 (Superalgebra.proj_mem ℒ 0 y))
      have hy1_mem : (⟨Superalgebra.proj ℒ 1 y, Superalgebra.proj_mem ℒ 1 y⟩ : ↥(ℒ 1)) ∈
          Z1 ⊔ V1 := hCompl1.sup_eq_top ▸ Submodule.mem_top
      rcases Submodule.mem_sup.mp hy1_mem with ⟨a, haZ1, b, hbV1, hab⟩
      have hy1_eq : Superalgebra.proj ℒ 1 y = a.1 + b.1 := congrArg Subtype.val hab.symm
      have ha_cen : LieSuperalgebra.bracket ℒ u.1 a.1 = 0 :=
        bracket_mem_center_right_of ℒ _ haZ1
      have hb_cen : LieSuperalgebra.bracket ℒ u.1 (ι1 ⟨b, hbV1⟩) = 0 :=
        (bracketCoord_eq_zero_iff ℒ hz0 hbr u.1 (ι1 ⟨b, hbV1⟩)).mp (hu' ⟨b, hbV1⟩)
      have hbr1 : LieSuperalgebra.bracket ℒ u.1 (Superalgebra.proj ℒ 1 y) = 0 := by
        rw [hy1_eq, map_add, ha_cen, zero_add]; exact hb_cen
      rw [hbr0, hbr1, zero_add]
    exact Subtype.ext (hZ0_bot u.1 u.2 huZ)
  have hB01_injR : LinearMap.ker B01.flip = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro v hv
    have hv' : ∀ u : ↥(ℒ 0), B01 u v = 0 := fun u ↦ congrArg (· u) hv
    have hvZ : ι1 v ∈ Z := by
      rw [LieSuperalgebra.mem_centerSubmodule_iff]
      intro y
      rw [← Superalgebra.proj_zero_add_proj_one ℒ y, map_add]
      have hbr0 : LieSuperalgebra.bracket ℒ (ι1 v) (Superalgebra.proj ℒ 0 y) = 0 := by
        change LieSuperalgebra.bracket ℒ (v.1.1) (Superalgebra.proj ℒ 0 y) = 0
        rw [LieSuperalgebra.bracket_skew v.1.2 (Superalgebra.proj_mem ℒ 0 y),
          Superalgebra.koszulSign_zero_right, one_smul]
        have h0 := (bracketCoord_eq_zero_iff ℒ hz0 hbr _ _).mp
          (hv' ⟨Superalgebra.proj ℒ 0 y, Superalgebra.proj_mem ℒ 0 y⟩)
        change LieSuperalgebra.bracket ℒ (Superalgebra.proj ℒ 0 y) v.1.1 = 0 at h0
        rw [h0, neg_zero]
      have hbr1 : LieSuperalgebra.bracket ℒ (ι1 v) (Superalgebra.proj ℒ 1 y) = 0 :=
        (bracketCoord_eq_zero_iff ℒ hz0 hbr _ _).mp
          (hB_11_zero (ι1 v) (Superalgebra.proj ℒ 1 y) v.1.2 (Superalgebra.proj_mem ℒ 1 y))
      rw [hbr0, hbr1, zero_add]
    have hv_Z1 : v.1 ∈ Z1 := hvZ
    have hv_bot : v.1 ∈ Z1 ⊓ V1 := ⟨hv_Z1, v.2⟩
    rw [hCompl1.inf_eq_bot, Submodule.mem_bot] at hv_bot
    exact Subtype.ext hv_bot
  have hdim_le1 : Module.finrank F ↥(ℒ 0) ≤ Module.finrank F (Module.Dual F ↥V1) :=
    LinearMap.finrank_le_finrank_of_injective (LinearMap.ker_eq_bot.mp hB01_injL)
  have hdim_le2 : Module.finrank F ↥V1 ≤ Module.finrank F (Module.Dual F ↥(ℒ 0)) :=
    LinearMap.finrank_le_finrank_of_injective (LinearMap.ker_eq_bot.mp hB01_injR)
  have hdim_eq : Module.finrank F ↥(ℒ 0) = Module.finrank F ↥V1 := by
    rw [Subspace.dual_finrank_eq] at hdim_le1 hdim_le2
    omega
  let eDual : ↥(ℒ 0) ≃ₗ[F] Module.Dual F ↥V1 :=
    LinearEquiv.ofInjective B01 (LinearMap.ker_eq_bot.mp hB01_injL) |>.trans
      (LinearEquiv.ofTop (LinearMap.range B01)
        (Submodule.eq_top_of_finrank_eq
          (by rw [LinearMap.finrank_range_of_inj (LinearMap.ker_eq_bot.mp hB01_injL),
            Subspace.dual_finrank_eq, hdim_eq])))
  let m : ℕ := Module.finrank F ↥(ℒ 0)
  have hm : 1 ≤ m := by
    by_contra hm0
    have hm_zero : m = 0 := by omega
    have hL0_bot : ℒ 0 = ⊥ := Submodule.finrank_eq_zero.mp hm_zero
    have hV1_bot : V1 = ⊥ := Submodule.finrank_eq_zero.mp (hdim_eq.symm.trans hm_zero)
    have hZ_top : Z = ⊤ := by
      rw [eq_top_iff]; intro w _
      rw [← Superalgebra.proj_zero_add_proj_one ℒ w]
      have hw0 : Superalgebra.proj ℒ 0 w = 0 := by
        have h := Superalgebra.proj_mem ℒ 0 w; rwa [hL0_bot, Submodule.mem_bot] at h
      rw [hw0, zero_add]
      have hw1 : (⟨Superalgebra.proj ℒ 1 w, Superalgebra.proj_mem ℒ 1 w⟩ : ↥(ℒ 1)) ∈ Z1 ⊔ V1 :=
        hCompl1.sup_eq_top ▸ Submodule.mem_top
      rw [hV1_bot, sup_bot_eq] at hw1; exact hw1
    have hDer_bot : LieSuperalgebra.derivedSubmodule ℒ = ⊥ := by
      rw [← isAbelian_iff_derivedSubmodule_eq_bot ℒ]
      intro a b
      have haZ : a ∈ Z := hZ_top ▸ Submodule.mem_top
      exact (LieSuperalgebra.mem_centerSubmodule_iff ℒ).mp haZ b
    have hbot1 : Module.finrank F ↥(LieSuperalgebra.centerSubmodule ℒ) = 0 := by
      rw [hZeq, hDer_bot, finrank_bot]
    omega
  let bV1 : Module.Basis (Fin m) F ↥V1 :=
    (Module.finBasis F ↥V1).reindex (finCongr hdim_eq.symm)
  let b0 : Module.Basis (Fin m) F ↥(ℒ 0) :=
    bV1.dualBasis.map eDual.symm
  have hb0_pair : ∀ i j : Fin m, B01 (b0 i) (bV1 j) = if i = j then 1 else 0 := fun i j ↦ by
    have h : B01 (b0 i) (bV1 j) = eDual (b0 i) (bV1 j) := rfl
    rw [h, show b0 i = eDual.symm (bV1.dualBasis i) from rfl, LinearEquiv.apply_symm_apply,
      Module.Basis.coe_dualBasis, Module.Basis.coord_apply, Module.Basis.repr_self,
      Finsupp.single_apply]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, Ne.symm hij]
  refine ⟨m, hm, ?_⟩
  let x (j : Fin m) : L := ι0 (b0 j)
  let y (j : Fin m) : L := ι1 (bV1 j)
  have hx0 : ∀ j, x j ∈ ℒ 0 := fun j ↦ (b0 j).2
  have hy1 : ∀ j, y j ∈ ℒ 1 := fun j ↦ (bV1 j).1.2
  have hbr_x_y : ∀ i j, LieSuperalgebra.bracket ℒ (x i) (y j) = if i = j then z else 0 := by
    intro i j
    rw [← bracketCoord_smul_eq ℒ hz0 hbr]
    change B01 (b0 i) (bV1 j) • z = if i = j then z else 0
    rw [hb0_pair i j]
    split_ifs <;> simp
  have hbr_y_x : ∀ j i, LieSuperalgebra.bracket ℒ (y j) (x i) = if i = j then -z else 0 := by
    intro j i
    rw [LieSuperalgebra.bracket_skew (hy1 j) (hx0 i), Superalgebra.koszulSign_zero_right,
      one_smul, hbr_x_y i j]
    split_ifs <;> simp
  have hbr_x_x : ∀ i j, LieSuperalgebra.bracket ℒ (x i) (x j) = 0 := fun i j ↦
    (bracketCoord_eq_zero_iff ℒ hz0 hbr _ _).mp (hB_00_zero _ _ (hx0 i) (hx0 j))
  have hbr_y_y : ∀ i j, LieSuperalgebra.bracket ℒ (y i) (y j) = 0 := fun i j ↦
    (bracketCoord_eq_zero_iff ℒ hz0 hbr _ _).mp (hB_11_zero _ _ (hy1 i) (hy1 j))
  have hbr_z_l : ∀ w : L, LieSuperalgebra.bracket ℒ z w = 0 := fun w ↦
    (LieSuperalgebra.mem_centerSubmodule_iff ℒ).mp hzZ_mem w
  have hbr_z_r : ∀ w : L, LieSuperalgebra.bracket ℒ w z = 0 := fun w ↦
    bracket_mem_center_right_of ℒ w hzZ_mem
  let toL : OddHeisenberg F m →ₗ[F] L :=
    { toFun := fun u ↦ (∑ j : Fin m, u.x j • x j) + (∑ j : Fin m, u.y j • y j) + u.z • z
      map_add' := fun u v ↦ by
        simp only [odd_add_x, odd_add_y, odd_add_z, Pi.add_apply, add_smul, Finset.sum_add_distrib]
        abel
      map_smul' := fun r u ↦ by
        simp only [odd_smul_x, odd_smul_y, odd_smul_z, Pi.smul_apply, smul_eq_mul, smul_add,
          Finset.smul_sum, smul_smul, RingHom.id_apply] }
  have htoL_homog : TauCeti.LinearMap.IsHomogeneous toL (oddHeisenbergGrading F m) ℒ 0 := by
    rw [TauCeti.LinearMap.isHomogeneous_def]
    intro i u hu; rw [add_zero]
    rcases Superalgebra.eq_zero_or_eq_one i with rfl | rfl
    · have hu0 := mem_oddHeisenbergGrading_zero.mp hu
      change (∑ j, u.x j • x j) + (∑ j, u.y j • y j) + u.z • z ∈ ℒ 0
      rw [hu0.1, hu0.2]
      simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, add_zero]
      exact Submodule.sum_mem _ fun j _ ↦ (ℒ 0).smul_mem _ (hx0 j)
    · have hu1 := mem_oddHeisenbergGrading_one.mp hu
      change (∑ j, u.x j • x j) + (∑ j, u.y j • y j) + u.z • z ∈ ℒ 1
      rw [hu1]
      simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, zero_add]
      exact (ℒ 1).add_mem (Submodule.sum_mem _ fun j _ ↦ (ℒ 1).smul_mem _ (hy1 j))
        ((ℒ 1).smul_mem _ hzL1)
  have htoL_br : ∀ u v : OddHeisenberg F m,
      toL (LieSuperalgebra.bracket (oddHeisenbergGrading F m) u v) =
        LieSuperalgebra.bracket ℒ (toL u) (toL v) := by
    intro u v
    have hL : ∀ a : OddHeisenberg F m,
        toL a = (∑ j, a.x j • x j) + (∑ j, a.y j • y j) + a.z • z := fun _ ↦ rfl
    rw [odd_bracket_apply]
    have hlhs : toL ⟨0, 0, ∑ j : Fin m, (u.x j * v.y j - v.x j * u.y j)⟩ =
        (∑ j : Fin m, (u.x j * v.y j - v.x j * u.y j)) • z := by
      simp [toL]
    rw [hlhs, hL u, hL v]
    simp only [map_add, LinearMap.add_apply, map_sum, LinearMap.coe_sum, Finset.sum_apply,
      map_smul, LinearMap.smul_apply, hbr_x_x, hbr_y_y, hbr_z_l, hbr_z_r, smul_zero,
      Finset.sum_const_zero, add_zero, zero_add]
    simp only [hbr_x_y, hbr_y_x, smul_ite, smul_zero, Finset.mem_univ, ↓reduceIte,
      Finset.sum_ite_eq', Finset.sum_ite_eq, smul_neg, smul_smul, sub_smul, Finset.sum_sub_distrib,
      Finset.sum_smul]
    rw [sub_eq_add_neg, add_comm (∑ i, (u.x i * v.y i) • z), ← Finset.sum_neg_distrib]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun j _ ↦ ?_) (Finset.sum_congr rfl fun j _ ↦ ?_)
    · rfl
    · rw [mul_comm]
  let fHom : Hom (oddHeisenbergGrading F m) ℒ := ⟨toL, htoL_homog, htoL_br⟩
  have hbij : Function.Bijective fHom := by
    have hinj : Function.Injective fHom := by
      change Function.Injective toL
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro u hu
      have hu0 : toL u = 0 := hu
      have hproj0 : Superalgebra.proj ℒ 0 (toL u) = 0 := by rw [hu0, map_zero]
      have hproj1 : Superalgebra.proj ℒ 1 (toL u) = 0 := by rw [hu0, map_zero]
      have hu0_mem : ∑ j, u.x j • x j ∈ ℒ 0 :=
        Submodule.sum_mem _ fun j _ ↦ (ℒ 0).smul_mem _ (hx0 j)
      have hu1_mem : (∑ j, u.y j • y j) + u.z • z ∈ ℒ 1 :=
        (ℒ 1).add_mem (Submodule.sum_mem _ fun j _ ↦ (ℒ 1).smul_mem _ (hy1 j))
          ((ℒ 1).smul_mem _ hzL1)
      have hpart0 : ∑ j, u.x j • x j = 0 := by
        have h' : Superalgebra.proj ℒ 0 ((∑ j, u.x j • x j) + ((∑ j, u.y j • y j) + u.z • z)) =
            0 := by
          simpa [toL, add_assoc] using hproj0
        rw [map_add, Superalgebra.proj_of_mem_same ℒ hu0_mem,
          Superalgebra.proj_of_mem_ne ℒ hu1_mem (by decide), add_zero] at h'
        exact h'
      have hpart1 : (∑ j, u.y j • y j) + u.z • z = 0 := by
        have h' : Superalgebra.proj ℒ 1 ((∑ j, u.x j • x j) + ((∑ j, u.y j • y j) + u.z • z)) =
            0 := by
          simpa [toL, add_assoc] using hproj1
        rw [map_add, Superalgebra.proj_of_mem_ne ℒ hu0_mem (by decide),
          Superalgebra.proj_of_mem_same ℒ hu1_mem, zero_add] at h'
        exact h'
      have hux : u.x = 0 := by
        have hsum0 : ∑ j : Fin m, u.x j • b0 j = 0 := Subtype.ext (by simpa [x, ι0] using hpart0)
        exact funext fun j ↦ (Fintype.linearIndependent_iff.mp b0.linearIndependent) u.x hsum0 j
      let pV1_mem : ↥(ℒ 1) :=
        ⟨∑ j, u.y j • y j, Submodule.sum_mem _ fun j _ ↦ (ℒ 1).smul_mem _ (hy1 j)⟩
      have hpV1 : pV1_mem ∈ V1 := by
        have hsum_mem : ∑ j, u.y j • (bV1 j).1 ∈ V1 :=
          V1.sum_mem fun j _ ↦ V1.smul_mem _ (bV1 j).2
        have heq : ∑ j, u.y j • (bV1 j).1 = pV1_mem := by
          ext; simp [pV1_mem, y, ι1]
        rwa [← heq]
      have hpZ1 : (⟨u.z • z, (ℒ 1).smul_mem _ hzL1⟩ : ↥(ℒ 1)) ∈ Z1 := Z.smul_mem _ hzZ_mem
      have hsum_L1 : pV1_mem + ⟨u.z • z, (ℒ 1).smul_mem _ hzL1⟩ = 0 := Subtype.ext hpart1
      have hpV1_eq : pV1_mem = -⟨u.z • z, (ℒ 1).smul_mem _ hzL1⟩ :=
        eq_neg_of_add_eq_zero_left hsum_L1
      have hpV1_Z1 : pV1_mem ∈ Z1 := hpV1_eq ▸ Z1.neg_mem hpZ1
      have hpV1_0 : pV1_mem = 0 := by
        have hm' : pV1_mem ∈ Z1 ⊓ V1 := ⟨hpV1_Z1, hpV1⟩
        rwa [hCompl1.inf_eq_bot, Submodule.mem_bot] at hm'
      have huz_0 : u.z • z = 0 := by
        have h := congrArg Subtype.val hsum_L1
        rw [hpV1_0, ZeroMemClass.coe_zero, zero_add] at h; exact h
      have huz : u.z = 0 := (smul_eq_zero.mp huz_0).resolve_right hz0
      have huy : u.y = 0 := by
        have hsum1 : ∑ j : Fin m, u.y j • bV1 j = 0 := by
          apply Subtype.ext; apply Subtype.ext
          have h0 := congrArg Subtype.val hpV1_0
          simpa [pV1_mem, y, ι1] using h0
        exact funext fun j ↦ (Fintype.linearIndependent_iff.mp bV1.linearIndependent) u.y hsum1 j
      ext <;> simp [hux, huy, huz]
    have hsurj : Function.Surjective fHom := by
      intro w
      have hw1 : (⟨Superalgebra.proj ℒ 1 w, Superalgebra.proj_mem ℒ 1 w⟩ : ↥(ℒ 1)) ∈ Z1 ⊔ V1 :=
        hCompl1.sup_eq_top ▸ Submodule.mem_top
      rcases Submodule.mem_sup.mp hw1 with ⟨a, haZ1, b, hbV1, hab⟩
      have ha_span : a ∈ Submodule.span F {(⟨z, hzL1⟩ : ↥(ℒ 1))} := hZ1_span ▸ haZ1
      rcases Submodule.mem_span_singleton.mp ha_span with ⟨rz, hrz⟩
      let cx : Fin m → F := fun j ↦ b0.repr ⟨Superalgebra.proj ℒ 0 w, Superalgebra.proj_mem ℒ 0 w⟩ j
      let cy : Fin m → F := fun j ↦ bV1.repr ⟨b, hbV1⟩ j
      refine ⟨⟨cx, cy, rz⟩, ?_⟩
      change (∑ j, cx j • x j) + (∑ j, cy j • y j) + rz • z = w
      have h1 : ∑ j, cx j • x j = Superalgebra.proj ℒ 0 w := by
        have h := b0.sum_repr ⟨Superalgebra.proj ℒ 0 w, Superalgebra.proj_mem ℒ 0 w⟩
        have h' := congrArg (fun t : ↥(ℒ 0) ↦ t.1) h
        simpa [cx, x, ι0, -Module.Basis.sum_repr] using h'
      have h2 : ∑ j, cy j • y j = b.1 := by
        have h := bV1.sum_repr ⟨b, hbV1⟩
        have h' := congrArg (fun t : ↥V1 ↦ (t.1.1 : L)) h
        simpa [cy, y, ι1, -Module.Basis.sum_repr] using h'
      have h3 : rz • z = a.1 := congrArg (fun t : ↥(ℒ 1) ↦ t.1) hrz
      have hab' : a.1 + b.1 = Superalgebra.proj ℒ 1 w := congrArg Subtype.val hab
      rw [h1, h2, h3, add_assoc, add_comm b.1 a.1, hab', Superalgebra.proj_zero_add_proj_one ℒ w]
    exact ⟨hinj, hsurj⟩
  exact ⟨(Equiv.ofBijective fHom hbij).symm⟩

end OddClassification

end Papers.arxiv_2209_09514
