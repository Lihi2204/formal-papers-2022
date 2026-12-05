module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chase Bender, Debraj Chakrabarti,
   "Polarization identities", arXiv:2204.12014, https://arxiv.org/abs/2204.12014, DOI:
   https://doi.org/10.1016/j.laa.2023.02.006. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2204_12014.MainTheorems
public import Mathlib.LinearAlgebra.UnitaryGroup
public import TauCeti.RepresentationTheory.Irreducible

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.RingTheory.SimpleRing.Congr
import Mathlib.RingTheory.SimpleRing.Matrix
import TauCeti.LinearAlgebra.Matrix.SpecialOrthogonalGroup.CoordinateRotation
import TauCeti.Topology.Algebra.OrthogonalGroup
import TauCeti.Topology.Algebra.UnitaryGroup

/-!
# Polarizing Subgroups of Real and Complex Matrix Algebras

This module formalizes Section 5.3.1 (Matrix algebras) of Chase Bender and Debraj Chakrabarti,
*Polarization identities* (`arXiv:2204.12014`):

1. **Proposition 5.6 (`\ref{prop-MnRpolarG}`)**: Burnside-theorem characterizations of compact
   polarizing subgroups of `O(n)` in `M_n(ℝ)` (`isPolarizing_realMatrix_iff`) and of `U(n)` in
   `M_n(ℂ)` (`isPolarizing_complexMatrix_iff`).
2. **Proposition 5.7**: characterization of when `SO(n)` in `M_n(ℝ)` (`isPolarizing_soSubgroup_iff`)
   and `SU(n)` in `M_n(ℂ)` (`isPolarizing_suSubgroup_iff`) are polarizing (`n ≥ 3`).

## Main declarations

* `Papers.arxiv_2204_12014.realMatrixComplexRep`
* `Papers.arxiv_2204_12014.complexMatrixComplexRep`
* `Papers.arxiv_2204_12014.isPolarizing_realMatrix_iff`
* `Papers.arxiv_2204_12014.isPolarizing_complexMatrix_iff`
* `Papers.arxiv_2204_12014.soSubgroup`, `Papers.arxiv_2204_12014.suSubgroup`
* `Papers.arxiv_2204_12014.compactSpace_soSubgroup`,
  `Papers.arxiv_2204_12014.compactSpace_suSubgroup`
* `Papers.arxiv_2204_12014.isIrreducible_soSubgroup`,
  `Papers.arxiv_2204_12014.isIrreducible_suSubgroup`
* `Papers.arxiv_2204_12014.i_smul_one_mem_span_suSubgroup`
* `Papers.arxiv_2204_12014.isPolarizing_soSubgroup_iff`
* `Papers.arxiv_2204_12014.isPolarizing_suSubgroup_iff`

## Source correspondence

* `polarization.tex` (`arXiv:2204.12014`, Section 5.3.1,
  lines 1585–1631):
  - Proposition 5.6 (`\label{prop-MnRpolarG}`, lines 1592–1614):
    `isPolarizing_realMatrix_iff`, `isPolarizing_complexMatrix_iff`.
  - Proposition 5.7 (lines 1618–1630): `soSubgroup`, `suSubgroup`, `isIrreducible_soSubgroup`,
    `isIrreducible_suSubgroup`, `i_smul_one_mem_span_suSubgroup`, `isPolarizing_soSubgroup_iff`,
    `isPolarizing_suSubgroup_iff`.

## Formalization Notes

None.
-/

public section

open scoped Matrix MonoidAlgebra

namespace Papers.arxiv_2204_12014

/-! ### 1. Natural complex representations of matrix unitary subgroups -/

section NaturalRepresentations

/-- Natural complex matrix-multiplication representation of a subgroup
`G ≤ unitary (Matrix (Fin n) (Fin n) ℝ)` on `Fin n → ℂ`. -/
def realMatrixComplexRep {n : ℕ}
    (G : Subgroup (unitary (Matrix (Fin n) (Fin n) ℝ))) :
    Representation ℂ G (Fin n → ℂ) where
  toFun g := Matrix.toLinAlgEquiv' ((g.1 : Matrix (Fin n) (Fin n) ℝ).map Complex.ofReal)
  map_one' := by
    change Matrix.toLinAlgEquiv' ((1 : Matrix (Fin n) (Fin n) ℝ).map Complex.ofReal) = 1
    rw [show (1 : Matrix (Fin n) (Fin n) ℝ).map Complex.ofReal = 1 from
      map_one (Complex.ofRealHom.mapMatrix (m := Fin n)), map_one]
  map_mul' g h := by
    change Matrix.toLinAlgEquiv'
      (((g.1 : Matrix (Fin n) (Fin n) ℝ) * (h.1 : Matrix (Fin n) (Fin n) ℝ)).map Complex.ofReal) =
      Matrix.toLinAlgEquiv' ((g.1 : Matrix (Fin n) (Fin n) ℝ).map Complex.ofReal) *
      Matrix.toLinAlgEquiv' ((h.1 : Matrix (Fin n) (Fin n) ℝ).map Complex.ofReal)
    rw [show ((g.1 : Matrix (Fin n) (Fin n) ℝ) * (h.1 : Matrix (Fin n) (Fin n) ℝ)).map
        Complex.ofReal =
        (g.1 : Matrix (Fin n) (Fin n) ℝ).map Complex.ofReal *
          (h.1 : Matrix (Fin n) (Fin n) ℝ).map Complex.ofReal from
      map_mul (Complex.ofRealHom.mapMatrix (m := Fin n)) _ _, map_mul]

@[simp]
theorem realMatrixComplexRep_apply {n : ℕ}
    (G : Subgroup (unitary (Matrix (Fin n) (Fin n) ℝ))) (g : G) (v : Fin n → ℂ) :
    realMatrixComplexRep G g v =
      ((g.1 : Matrix (Fin n) (Fin n) ℝ).map Complex.ofReal) *ᵥ v :=
  Matrix.toLinAlgEquiv'_apply _ v

/-- Natural complex matrix-multiplication representation of a subgroup
`G ≤ unitary (Matrix (Fin n) (Fin n) ℂ)` on `Fin n → ℂ`. -/
def complexMatrixComplexRep {n : ℕ}
    (G : Subgroup (unitary (Matrix (Fin n) (Fin n) ℂ))) :
    Representation ℂ G (Fin n → ℂ) where
  toFun g := Matrix.toLinAlgEquiv' (g.1 : Matrix (Fin n) (Fin n) ℂ)
  map_one' := map_one (Matrix.toLinAlgEquiv' (n := Fin n) (R := ℂ))
  map_mul' g h := map_mul (Matrix.toLinAlgEquiv' (n := Fin n) (R := ℂ)) g.1.1 h.1.1

@[simp]
theorem complexMatrixComplexRep_apply {n : ℕ}
    (G : Subgroup (unitary (Matrix (Fin n) (Fin n) ℂ))) (g : G) (v : Fin n → ℂ) :
    complexMatrixComplexRep G g v = (g.1 : Matrix (Fin n) (Fin n) ℂ) *ᵥ v :=
  Matrix.toLinAlgEquiv'_apply _ v

end NaturalRepresentations

/-! ### 2. Proposition 5.6: Burnside characterization of matrix polarizing subgroups -/

section Proposition56

private lemma ne_bot_of_isPolarizing {A : Type*} [Ring A] [StarRing A] [Algebra ℝ A]
    [StarModule ℝ A] [FiniteDimensional ℝ A] [TopologicalSpace A] [IsModuleTopology ℝ A]
    [Nontrivial A] {G : Subgroup (unitary A)} (hG : IsPolarizing G) : G ≠ ⊥ := by
  intro hbot
  rw [isPolarizing_iff] at hG
  rcases hG with ⟨hcomp, -, hint⟩
  have _ : CompactSpace G := hcomp
  have _ : IsTopologicalGroup (unitary A) := isTopologicalGroup_unitary A
  have hfun : (fun g : G ↦ (g.1 : A)) = fun _ ↦ (1 : A) := by
    funext g
    have hg : g.1 = 1 := Subgroup.mem_bot.mp (hbot ▸ g.2)
    simp [hg]
  rw [hfun, haarIntegral_const] at hint
  exact one_ne_zero hint

private lemma asAlgebraHom_surjective_iff_span_eq_top {n : ℕ} {G : Type*} [Monoid G]
    (ρ : Representation ℂ G (Fin n → ℂ)) (f : G → Matrix (Fin n) (Fin n) ℂ)
    (hf : ∀ g : G, ρ g = Matrix.toLinAlgEquiv' (f g)) :
    Function.Surjective ρ.asAlgebraHom ↔ Submodule.span ℂ (Set.range f) = ⊤ := by
  let e : Matrix (Fin n) (Fin n) ℂ ≃ₗ[ℂ] Module.End ℂ (Fin n → ℂ) :=
    (Matrix.toLinAlgEquiv' (n := Fin n) (R := ℂ)).toLinearEquiv
  have hrange : LinearMap.range ρ.asAlgebraHom.toLinearMap =
      (Submodule.span ℂ (Set.range f)).map e.toLinearMap := by
    rw [Submodule.map_span]
    have himg : e.toLinearMap '' Set.range f = Set.range (fun g : G ↦ ρ g) := by
      ext T
      simp only [Set.mem_image, Set.mem_range]
      constructor
      · rintro ⟨_, ⟨g, rfl⟩, rfl⟩
        exact ⟨g, hf g⟩
      · rintro ⟨g, rfl⟩
        exact ⟨f g, ⟨g, rfl⟩, (hf g).symm⟩
    rw [himg]
    refine le_antisymm ?_ (Submodule.span_le.mpr ?_)
    · rintro _ ⟨a, rfl⟩
      induction a using MonoidAlgebra.induction_linear with
      | zero => simp
      | add x y hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
      | single g c =>
        change ρ.asAlgebraHom (MonoidAlgebra.single g c) ∈ _
        have hsingle : MonoidAlgebra.single g c = c • MonoidAlgebra.single g (1 : ℂ) := by
          rw [MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
        rw [hsingle, map_smul]
        refine Submodule.smul_mem _ c (Submodule.subset_span ⟨g, ?_⟩)
        simp
    · rintro _ ⟨g, rfl⟩
      exact ⟨MonoidAlgebra.single g 1, by simp⟩
  constructor
  · intro hsurj
    have htop : (Submodule.span ℂ (Set.range f)).map e.toLinearMap = ⊤ := by
      rw [← hrange, LinearMap.range_eq_top]
      exact hsurj
    refine eq_top_iff.mpr fun M _ ↦ ?_
    have hM : e M ∈ (Submodule.span ℂ (Set.range f)).map e.toLinearMap := by rw [htop]; trivial
    rcases hM with ⟨N, hN, hNM⟩
    exact e.injective hNM ▸ hN
  · intro htop T
    have hT : T ∈ (Submodule.span ℂ (Set.range f)).map e.toLinearMap := by
      rw [htop]
      exact ⟨e.symm T, trivial, e.apply_symm_apply T⟩
    rw [← hrange] at hT
    exact hT

private lemma realMatrixComplexRep_isIrreducible_iff {n : ℕ} [NeZero n]
    (G : Subgroup (unitary (Matrix (Fin n) (Fin n) ℝ))) :
    (realMatrixComplexRep G).IsIrreducible ↔
      Submodule.span ℂ
        (Set.range fun g : G ↦ (g.1 : Matrix (Fin n) (Fin n) ℝ).map Complex.ofReal) = ⊤ := by
  have _ : Nontrivial (Fin n → ℂ) := Function.nontrivial
  rw [← asAlgebraHom_surjective_iff_span_eq_top (realMatrixComplexRep G)
    (fun g : G ↦ (g.1 : Matrix (Fin n) (Fin n) ℝ).map Complex.ofReal) (fun _ ↦ rfl)]
  exact ⟨Representation.asAlgebraHom_surjective_of_isIrreducible _,
    Representation.isIrreducible_of_asAlgebraHom_surjective _⟩

private lemma complexMatrixComplexRep_isIrreducible_iff {n : ℕ} [NeZero n]
    (G : Subgroup (unitary (Matrix (Fin n) (Fin n) ℂ))) :
    (complexMatrixComplexRep G).IsIrreducible ↔
      Submodule.span ℂ (Set.range fun g : G ↦ (g.1 : Matrix (Fin n) (Fin n) ℂ)) = ⊤ := by
  have _ : Nontrivial (Fin n → ℂ) := Function.nontrivial
  rw [← asAlgebraHom_surjective_iff_span_eq_top (complexMatrixComplexRep G)
    (fun g : G ↦ (g.1 : Matrix (Fin n) (Fin n) ℂ)) (fun _ ↦ rfl)]
  exact ⟨Representation.asAlgebraHom_surjective_of_isIrreducible _,
    Representation.isIrreducible_of_asAlgebraHom_surjective _⟩

private lemma range_val_eq_image_val {A : Type*} [Ring A] [StarRing A]
    (G : Subgroup (unitary A)) :
    (Set.range fun g : G ↦ (g.1 : A)) = Subtype.val '' (G : Set (unitary A)) := by
  ext x
  simp only [Set.mem_range, Set.mem_image, SetLike.mem_coe]
  exact ⟨fun ⟨g, hg⟩ ↦ ⟨g.1, g.2, hg⟩, fun ⟨u, hu, h⟩ ↦ ⟨⟨u, hu⟩, h⟩⟩

private lemma isSimpleRing_adjoin_of_eq_top {A : Type*} [Ring A] [Algebra ℝ A]
    [IsSimpleRing A] {s : Set A} (hs : Algebra.adjoin ℝ s = ⊤) :
    IsSimpleRing (Algebra.adjoin ℝ s) := by
  let e : Algebra.adjoin ℝ s ≃+* A :=
    (Subalgebra.equivOfEq _ _ hs).toRingEquiv.trans Subalgebra.topEquiv.toRingEquiv
  exact IsSimpleRing.of_ringEquiv e.symm inferInstance

private lemma mul_mem_span_unitary {A : Type*} [Ring A] [StarRing A] [Algebra ℝ A]
    (G : Subgroup (unitary A)) {x y : A}
    (hx : x ∈ Submodule.span ℝ (Subtype.val '' (G : Set (unitary A))))
    (hy : y ∈ Submodule.span ℝ (Subtype.val '' (G : Set (unitary A)))) :
    x * y ∈ Submodule.span ℝ (Subtype.val '' (G : Set (unitary A))) := by
  let S := Submodule.span ℝ (Subtype.val '' (G : Set (unitary A)))
  refine Submodule.span_induction (p := fun a _ ↦ a * y ∈ S) ?_
    (by simp) (fun a₁ a₂ _ _ h₁ h₂ ↦ by rw [right_distrib]; exact S.add_mem h₁ h₂)
    (fun r a _ ha ↦ by rw [smul_mul_assoc]; exact S.smul_mem r ha) hx
  rintro _ ⟨g₁, hg₁, rfl⟩
  refine Submodule.span_induction (p := fun b _ ↦ (g₁ : A) * b ∈ S) ?_
    (by simp) (fun b₁ b₂ _ _ h₁ h₂ ↦ by rw [left_distrib]; exact S.add_mem h₁ h₂)
    (fun r b _ hb ↦ by rw [mul_smul_comm]; exact S.smul_mem r hb) hy
  rintro _ ⟨g₂, hg₂, rfl⟩
  exact Submodule.subset_span ⟨g₁ * g₂, G.mul_mem hg₁ hg₂, rfl⟩

/-- **Proposition 5.6 (`\ref{prop-MnRpolarG}`), part 1**: a compact subgroup `G ≤ O(n)` is
polarizing in `M_n(ℝ)` (`n ≥ 1`) if and only if `G` is nontrivial and the natural representation
of `G` on `ℂ^n` is irreducible. -/
theorem isPolarizing_realMatrix_iff {n : ℕ} [NeZero n]
    (G : Subgroup (unitary (Matrix (Fin n) (Fin n) ℝ))) [CompactSpace G] :
    IsPolarizing G ↔ G ≠ ⊥ ∧ (realMatrixComplexRep G).IsIrreducible := by
  have _ : Nontrivial (Matrix (Fin n) (Fin n) ℝ) :=
    (isSimpleRing_iff_isTwoSided_imp.mp (IsSimpleRing.matrix (Fin n) ℝ)).1
  constructor
  · intro hG
    refine ⟨ne_bot_of_isPolarizing hG, ?_⟩
    rw [realMatrixComplexRep_isIrreducible_iff]
    have hspanR : Submodule.span ℝ (Subtype.val '' (G : Set (unitary (Matrix (Fin n) (Fin n) ℝ)))) =
        ⊤ := ((isPolarizing_iff G).mp hG).2.1
    let ofRealLM : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin n) (Fin n) ℂ :=
      { toFun := fun M ↦ M.map Complex.ofReal
        map_add' := fun A B ↦ by ext i j; simp
        map_smul' := fun r A ↦ by ext i j; simp [Complex.real_smul] }
    let T : Submodule ℂ (Matrix (Fin n) (Fin n) ℂ) :=
      Submodule.span ℂ
        (Set.range fun g : G ↦ (g.1 : Matrix (Fin n) (Fin n) ℝ).map Complex.ofReal)
    have hmem_ofReal : ∀ A : Matrix (Fin n) (Fin n) ℝ, A.map Complex.ofReal ∈ T := by
      intro A
      have hA : A ∈ Submodule.span ℝ
          (Subtype.val '' (G : Set (unitary (Matrix (Fin n) (Fin n) ℝ)))) := by
        rw [hspanR]; trivial
      refine Submodule.span_induction (p := fun B _ ↦ B.map Complex.ofReal ∈ T) ?_ ?_ ?_ ?_ hA
      · rintro _ ⟨u, hu, rfl⟩
        exact Submodule.subset_span ⟨⟨u, hu⟩, rfl⟩
      · change ofRealLM 0 ∈ T; rw [map_zero]; exact T.zero_mem
      · intro x y _ _ hx hy
        change ofRealLM (x + y) ∈ T; rw [map_add]; exact T.add_mem hx hy
      · intro r x _ hx
        change ofRealLM (r • x) ∈ T
        rw [map_smul, show r • ofRealLM x = (r : ℂ) • ofRealLM x by
          ext i j; simp [Complex.real_smul]]
        exact T.smul_mem (r : ℂ) hx
    refine eq_top_iff.mpr fun M _ ↦ ?_
    have hdecomp : M = (M.map Complex.re).map Complex.ofReal +
        Complex.I • (M.map Complex.im).map Complex.ofReal := by
      ext i j
      simp only [Matrix.add_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul]
      rw [mul_comm Complex.I, Complex.re_add_im]
    rw [hdecomp]
    exact Submodule.add_mem _ (hmem_ofReal _) (Submodule.smul_mem _ Complex.I (hmem_ofReal _))
  · rintro ⟨hGne, hirr⟩
    rw [realMatrixComplexRep_isIrreducible_iff] at hirr
    let S : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ) :=
      Submodule.span ℝ (Subtype.val '' (G : Set (unitary (Matrix (Fin n) (Fin n) ℝ))))
    have hre_im : ∀ M : Matrix (Fin n) (Fin n) ℂ,
        M.map Complex.re ∈ S ∧ M.map Complex.im ∈ S := by
      intro M
      have hM : M ∈ Submodule.span ℂ
          (Set.range fun g : G ↦ (g.1 : Matrix (Fin n) (Fin n) ℝ).map Complex.ofReal) := by
        rw [hirr]; trivial
      refine Submodule.span_induction
        (p := fun N _ ↦ N.map Complex.re ∈ S ∧ N.map Complex.im ∈ S) ?_ ?_ ?_ ?_ hM
      · rintro _ ⟨g, rfl⟩
        refine ⟨?_, ?_⟩
        · have hre : ((g.1 : Matrix (Fin n) (Fin n) ℝ).map Complex.ofReal).map Complex.re =
              (g.1 : Matrix (Fin n) (Fin n) ℝ) := by ext i j; simp
          rw [hre]; exact Submodule.subset_span ⟨g.1, g.2, rfl⟩
        · have him : ((g.1 : Matrix (Fin n) (Fin n) ℝ).map Complex.ofReal).map Complex.im = 0 := by
            ext i j; simp
          rw [him]; exact S.zero_mem
      · exact ⟨by convert S.zero_mem; ext i j; simp, by convert S.zero_mem; ext i j; simp⟩
      · intro x y _ _ hx hy
        refine ⟨?_, ?_⟩
        · rw [show (x + y).map Complex.re = x.map Complex.re + y.map Complex.re by ext i j; simp]
          exact S.add_mem hx.1 hy.1
        · rw [show (x + y).map Complex.im = x.map Complex.im + y.map Complex.im by ext i j; simp]
          exact S.add_mem hx.2 hy.2
      · intro c x _ hx
        refine ⟨?_, ?_⟩
        · rw [show (c • x).map Complex.re =
            c.re • x.map Complex.re - c.im • x.map Complex.im by ext i j; simp [Complex.mul_re]]
          exact S.sub_mem (S.smul_mem c.re hx.1) (S.smul_mem c.im hx.2)
        · rw [show (c • x).map Complex.im =
            c.re • x.map Complex.im + c.im • x.map Complex.re by ext i j; simp [Complex.mul_im]]
          exact S.add_mem (S.smul_mem c.re hx.2) (S.smul_mem c.im hx.1)
    have hspanR : S = ⊤ := eq_top_iff.mpr fun A _ ↦ by
      rw [show A = (A.map Complex.ofReal).map Complex.re by ext i j; simp]
      exact (hre_im (A.map Complex.ofReal)).1
    have hadj : Algebra.adjoin ℝ
        (Subtype.val '' (G : Set (unitary (Matrix (Fin n) (Fin n) ℝ)))) = ⊤ :=
      (generatesStarAlgebra_iff_adjoin_eq_top G).mp
        ((generatesStarAlgebra_iff_span_eq_top G).mpr hspanR)
    have hmu1 : unitaryMoment G 1 = 0 :=
      unitaryMoment_one_eq_zero_of_isSimpleRing G hGne (isSimpleRing_adjoin_of_eq_top hadj)
    rw [unitaryMoment_def] at hmu1
    exact (isPolarizing_iff G).mpr ⟨inferInstance, hspanR, by simpa using hmu1⟩

/-- **Proposition 5.6 (`\ref{prop-MnRpolarG}`), part 2**: a compact subgroup `G ≤ U(n)` is
polarizing in `M_n(ℂ)` (`n ≥ 1`) if and only if `G` is nontrivial, the natural representation of
`G` on `ℂ^n` is irreducible, and `i • I_n ∈ span_ℝ G`. -/
theorem isPolarizing_complexMatrix_iff {n : ℕ} [NeZero n]
    (G : Subgroup (unitary (Matrix (Fin n) (Fin n) ℂ))) [CompactSpace G] :
    IsPolarizing G ↔
      G ≠ ⊥ ∧ (complexMatrixComplexRep G).IsIrreducible ∧
        (Complex.I • (1 : Matrix (Fin n) (Fin n) ℂ)) ∈
          Submodule.span ℝ (Subtype.val '' (G : Set (unitary (Matrix (Fin n) (Fin n) ℂ)))) := by
  have _ : Nontrivial (Matrix (Fin n) (Fin n) ℂ) :=
    (isSimpleRing_iff_isTwoSided_imp.mp (IsSimpleRing.matrix (Fin n) ℂ)).1
  constructor
  · intro hG
    have hspanR : Submodule.span ℝ (Subtype.val '' (G : Set (unitary (Matrix (Fin n) (Fin n) ℂ)))) =
        ⊤ := ((isPolarizing_iff G).mp hG).2.1
    refine ⟨ne_bot_of_isPolarizing hG, ?_, by rw [hspanR]; trivial⟩
    rw [complexMatrixComplexRep_isIrreducible_iff, range_val_eq_image_val]
    refine eq_top_iff.mpr fun M _ ↦ ?_
    exact Submodule.span_subset_span ℝ ℂ _ (by rw [hspanR]; trivial)
  · rintro ⟨hGne, hirr, hI⟩
    rw [complexMatrixComplexRep_isIrreducible_iff, range_val_eq_image_val] at hirr
    let S : Submodule ℝ (Matrix (Fin n) (Fin n) ℂ) :=
      Submodule.span ℝ (Subtype.val '' (G : Set (unitary (Matrix (Fin n) (Fin n) ℂ))))
    have hsmulC : ∀ (c : ℂ) {M : Matrix (Fin n) (Fin n) ℂ}, M ∈ S → c • M ∈ S := by
      intro c M hM
      have hIM : Complex.I • M ∈ S := by
        rw [show Complex.I • M = (Complex.I • (1 : Matrix (Fin n) (Fin n) ℂ)) * M by
          rw [smul_mul_assoc, one_mul]]
        exact mul_mem_span_unitary G hI hM
      have hdecomp : c • M = c.re • M + c.im • (Complex.I • M) := by
        ext i j
        simp only [Matrix.smul_apply, Matrix.add_apply, Complex.real_smul, smul_eq_mul]
        calc c * M i j = (↑c.re + ↑c.im * Complex.I) * M i j := by rw [Complex.re_add_im]
          _ = ↑c.re * M i j + ↑c.im * (Complex.I * M i j) := by ring
      rw [hdecomp]
      exact S.add_mem (S.smul_mem c.re hM) (S.smul_mem c.im hIM)
    have hspanR : S = ⊤ := eq_top_iff.mpr fun M _ ↦ by
      have hM : M ∈ Submodule.span ℂ
          (Subtype.val '' (G : Set (unitary (Matrix (Fin n) (Fin n) ℂ)))) := by
        rw [hirr]; trivial
      exact Submodule.span_induction (p := fun N _ ↦ N ∈ S)
        (fun _ hx ↦ Submodule.subset_span hx) S.zero_mem
        (fun _ _ _ _ hx hy ↦ S.add_mem hx hy) (fun c _ _ hx ↦ hsmulC c hx) hM
    have hadj : Algebra.adjoin ℝ
        (Subtype.val '' (G : Set (unitary (Matrix (Fin n) (Fin n) ℂ)))) = ⊤ :=
      (generatesStarAlgebra_iff_adjoin_eq_top G).mp
        ((generatesStarAlgebra_iff_span_eq_top G).mpr hspanR)
    have hmu1 : unitaryMoment G 1 = 0 :=
      unitaryMoment_one_eq_zero_of_isSimpleRing G hGne (isSimpleRing_adjoin_of_eq_top hadj)
    rw [unitaryMoment_def] at hmu1
    exact (isPolarizing_iff G).mpr ⟨inferInstance, hspanR, by simpa using hmu1⟩

end Proposition56

/-! ### 3. Proposition 5.7: `SO(n)` and `SU(n)` as polarizing subgroups -/

section Proposition57

/-- The special orthogonal group `SO(n)` viewed as a subgroup of
`unitary (Matrix (Fin n) (Fin n) ℝ)`. -/
def soSubgroup (n : ℕ) : Subgroup (unitary (Matrix (Fin n) (Fin n) ℝ)) where
  carrier := {u | (u : Matrix (Fin n) (Fin n) ℝ).det = 1}
  one_mem' := Matrix.det_one
  mul_mem' {u v} hu hv := by
    change ((u : Matrix (Fin n) (Fin n) ℝ) * (v : Matrix (Fin n) (Fin n) ℝ)).det = 1
    rw [Matrix.det_mul, hu, hv, mul_one]
  inv_mem' {u} hu := by
    change (((u⁻¹ : unitary (Matrix (Fin n) (Fin n) ℝ)) : Matrix (Fin n) (Fin n) ℝ)).det = 1
    rw [← Unitary.star_eq_inv, Unitary.coe_star, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.det_transpose, hu]

@[simp]
theorem mem_soSubgroup_iff {n : ℕ} (u : unitary (Matrix (Fin n) (Fin n) ℝ)) :
    u ∈ soSubgroup n ↔ (u : Matrix (Fin n) (Fin n) ℝ).det = 1 :=
  Iff.rfl

/-- The special unitary group `SU(n)` viewed as a subgroup of
`unitary (Matrix (Fin n) (Fin n) ℂ)`. -/
def suSubgroup (n : ℕ) : Subgroup (unitary (Matrix (Fin n) (Fin n) ℂ)) where
  carrier := {u | (u : Matrix (Fin n) (Fin n) ℂ).det = 1}
  one_mem' := Matrix.det_one
  mul_mem' {u v} hu hv := by
    change ((u : Matrix (Fin n) (Fin n) ℂ) * (v : Matrix (Fin n) (Fin n) ℂ)).det = 1
    rw [Matrix.det_mul, hu, hv, mul_one]
  inv_mem' {u} hu := by
    change (((u⁻¹ : unitary (Matrix (Fin n) (Fin n) ℂ)) : Matrix (Fin n) (Fin n) ℂ)).det = 1
    rw [← Unitary.star_eq_inv, Unitary.coe_star, Matrix.star_eq_conjTranspose,
      Matrix.det_conjTranspose, hu, star_one]

@[simp]
theorem mem_suSubgroup_iff {n : ℕ} (u : unitary (Matrix (Fin n) (Fin n) ℂ)) :
    u ∈ suSubgroup n ↔ (u : Matrix (Fin n) (Fin n) ℂ).det = 1 :=
  Iff.rfl

/-- `soSubgroup n` is compact as a closed subgroup of the compact orthogonal group `O(n)`. -/
theorem compactSpace_soSubgroup (n : ℕ) : CompactSpace (soSubgroup n) := by
  have hclosed : IsClosed (soSubgroup n : Set (unitary (Matrix (Fin n) (Fin n) ℝ))) :=
    isClosed_singleton.preimage (Continuous.matrix_det continuous_subtype_val)
  have _ : CompactSpace (unitary (Matrix (Fin n) (Fin n) ℝ)) :=
    inferInstanceAs (CompactSpace (Matrix.unitaryGroup (Fin n) ℝ))
  exact isCompact_iff_compactSpace.mp hclosed.isCompact

/-- `suSubgroup n` is compact as a closed subgroup of the compact unitary group `U(n)`. -/
theorem compactSpace_suSubgroup (n : ℕ) : CompactSpace (suSubgroup n) := by
  have hclosed : IsClosed (suSubgroup n : Set (unitary (Matrix (Fin n) (Fin n) ℂ))) :=
    isClosed_singleton.preimage (Continuous.matrix_det continuous_subtype_val)
  have _ : CompactSpace (unitary (Matrix (Fin n) (Fin n) ℂ)) :=
    inferInstanceAs (CompactSpace (Matrix.unitaryGroup (Fin n) ℂ))
  exact isCompact_iff_compactSpace.mp hclosed.isCompact

private def ofSO {n : ℕ} (g : Matrix.specialOrthogonalGroup (Fin n) ℝ) : soSubgroup n :=
  ⟨⟨(g : Matrix (Fin n) (Fin n) ℝ), by
      have hg := (Matrix.mem_specialOrthogonalGroup_iff.mp g.2).1
      rw [Matrix.mem_orthogonalGroup_iff'] at hg
      exact (mem_unitary_iff_star_mul_eq_one (A := Matrix (Fin n) (Fin n) ℝ)).mpr (by
        simpa [Matrix.star_eq_conjTranspose,
          Matrix.conjTranspose_eq_transpose_of_trivial] using hg)⟩,
    (Matrix.mem_specialOrthogonalGroup_iff.mp g.2).2⟩

private def soToSU {n : ℕ} (g : soSubgroup n) : suSubgroup n :=
  let M : Matrix (Fin n) (Fin n) ℂ := (g.1 : Matrix (Fin n) (Fin n) ℝ).map Complex.ofReal
  ⟨⟨M, (mem_unitary_iff_star_mul_eq_one (A := Matrix (Fin n) (Fin n) ℂ)).mpr (by
      have hstar : star M = (g.1 : Matrix (Fin n) (Fin n) ℝ)ᵀ.map Complex.ofReal := by
        ext i j; simp [M]
      have h1 : (g.1 : Matrix (Fin n) (Fin n) ℝ)ᵀ * (g.1 : Matrix (Fin n) (Fin n) ℝ) = 1 := by
        simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
          Unitary.coe_star_mul_self g.1
      rw [hstar]
      change Complex.ofRealHom.mapMatrix (g.1 : Matrix (Fin n) (Fin n) ℝ)ᵀ *
        Complex.ofRealHom.mapMatrix (g.1 : Matrix (Fin n) (Fin n) ℝ) = 1
      rw [← map_mul, h1, map_one])⟩,
   by
     change (Complex.ofRealHom.mapMatrix (g.1 : Matrix (Fin n) (Fin n) ℝ)).det = 1
     rw [← RingHom.map_det Complex.ofRealHom, (mem_soSubgroup_iff g.1).mp g.2, map_one]⟩

private lemma map_ofReal_coordinateRotation {n : ℕ} (i j : Fin n) (hij : i ≠ j) :
    ((TauCeti.Matrix.SpecialOrthogonalGroup.coordinateRotation (R := ℝ) i j hij :
        Matrix (Fin n) (Fin n) ℝ).map Complex.ofReal) =
      (TauCeti.Matrix.SpecialOrthogonalGroup.coordinateRotation (R := ℂ) i j hij :
        Matrix (Fin n) (Fin n) ℂ) := by
  ext a b
  have hR : ((TauCeti.Matrix.SpecialOrthogonalGroup.coordinateRotation (R := ℝ) i j hij :
      Matrix (Fin n) (Fin n) ℝ) *ᵥ Pi.single b (1 : ℝ)) a =
      (TauCeti.Matrix.SpecialOrthogonalGroup.coordinateRotation (R := ℝ) i j hij :
        Matrix (Fin n) (Fin n) ℝ) a b :=
    congrFun (Matrix.mulVec_single_one _ b) a
  have hC : ((TauCeti.Matrix.SpecialOrthogonalGroup.coordinateRotation (R := ℂ) i j hij :
      Matrix (Fin n) (Fin n) ℂ) *ᵥ Pi.single b (1 : ℂ)) a =
      (TauCeti.Matrix.SpecialOrthogonalGroup.coordinateRotation (R := ℂ) i j hij :
        Matrix (Fin n) (Fin n) ℂ) a b :=
    congrFun (Matrix.mulVec_single_one _ b) a
  rw [Matrix.map_apply, ← hR, ← hC,
    TauCeti.Matrix.SpecialOrthogonalGroup.coordinateRotation_mulVec,
    TauCeti.Matrix.SpecialOrthogonalGroup.coordinateRotation_mulVec]
  split_ifs <;> simp [Pi.single_apply, apply_ite]

private lemma map_ofReal_coordinateHalfTurn {n : ℕ} (i j : Fin n) (hij : i ≠ j) :
    ((TauCeti.Matrix.SpecialOrthogonalGroup.coordinateHalfTurn (R := ℝ) i j hij :
        Matrix (Fin n) (Fin n) ℝ).map Complex.ofReal) =
      (TauCeti.Matrix.SpecialOrthogonalGroup.coordinateHalfTurn (R := ℂ) i j hij :
        Matrix (Fin n) (Fin n) ℂ) := by
  ext a b
  have hR : ((TauCeti.Matrix.SpecialOrthogonalGroup.coordinateHalfTurn (R := ℝ) i j hij :
      Matrix (Fin n) (Fin n) ℝ) *ᵥ Pi.single b (1 : ℝ)) a =
      (TauCeti.Matrix.SpecialOrthogonalGroup.coordinateHalfTurn (R := ℝ) i j hij :
        Matrix (Fin n) (Fin n) ℝ) a b :=
    congrFun (Matrix.mulVec_single_one _ b) a
  have hC : ((TauCeti.Matrix.SpecialOrthogonalGroup.coordinateHalfTurn (R := ℂ) i j hij :
      Matrix (Fin n) (Fin n) ℂ) *ᵥ Pi.single b (1 : ℂ)) a =
      (TauCeti.Matrix.SpecialOrthogonalGroup.coordinateHalfTurn (R := ℂ) i j hij :
        Matrix (Fin n) (Fin n) ℂ) a b :=
    congrFun (Matrix.mulVec_single_one _ b) a
  rw [Matrix.map_apply, ← hR, ← hC,
    TauCeti.Matrix.SpecialOrthogonalGroup.coordinateHalfTurn_mulVec,
    TauCeti.Matrix.SpecialOrthogonalGroup.coordinateHalfTurn_mulVec]
  split_ifs <;> simp [Pi.single_apply, apply_ite]

/-- The natural complex representation of `SO(n)` on `ℂ^n` is irreducible for `n ≥ 3`. -/
theorem isIrreducible_soSubgroup {n : ℕ} (hn : 3 ≤ n) :
    (realMatrixComplexRep (soSubgroup n)).IsIrreducible := by
  have _ : NeZero n := ⟨by omega⟩
  refine ⟨fun W ↦ ?_⟩
  by_cases hW : W = ⊥
  · exact Or.inl hW
  · right
    have hWne : W.toSubmodule ≠ ⊥ := fun hbot ↦ hW (Subrepresentation.ext (by simpa using hbot))
    obtain ⟨v, hvW, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hWne
    obtain ⟨i, hvi⟩ := Function.ne_iff.mp hv0
    have hi : i.1 < n := i.isLt
    let j : Fin n := ⟨(i.1 + 1) % n, Nat.mod_lt _ (by omega)⟩
    let k : Fin n := ⟨(i.1 + 2) % n, Nat.mod_lt _ (by omega)⟩
    have hj_val : j.1 = if i.1 + 1 < n then i.1 + 1 else 0 := by
      dsimp only [j]
      split_ifs with hlt
      · exact Nat.mod_eq_of_lt hlt
      · rw [show i.1 + 1 = n by omega, Nat.mod_self]
    have hk_val : k.1 = if i.1 + 2 < n then i.1 + 2 else i.1 + 2 - n := by
      dsimp only [k]
      split_ifs with hlt
      · exact Nat.mod_eq_of_lt hlt
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    have hij : i ≠ j := fun h ↦ by
      have hv := congrArg Fin.val h; rw [hj_val] at hv; split_ifs at hv <;> omega
    have hjk : j ≠ k := fun h ↦ by
      have hv := congrArg Fin.val h; rw [hj_val, hk_val] at hv; split_ifs at hv <;> omega
    have hik : i ≠ k := fun h ↦ by
      have hv := congrArg Fin.val h; rw [hk_val] at hv; split_ifs at hv <;> omega
    let hijG : soSubgroup n :=
      ofSO (TauCeti.Matrix.SpecialOrthogonalGroup.coordinateHalfTurn (R := ℝ) i j hij)
    let hjkG : soSubgroup n :=
      ofSO (TauCeti.Matrix.SpecialOrthogonalGroup.coordinateHalfTurn (R := ℝ) j k hjk)
    let w₁ : Fin n → ℂ := (2 : ℂ)⁻¹ • (v - realMatrixComplexRep (soSubgroup n) hijG v)
    have hw₁W : w₁ ∈ W.toSubmodule :=
      W.toSubmodule.smul_mem _ (W.toSubmodule.sub_mem hvW (W.apply_mem_toSubmodule hijG hvW))
    have hw₁_apply : ∀ a : Fin n, w₁ a = if a = i ∨ a = j then v a else 0 := fun a ↦ by
      simp only [w₁, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, realMatrixComplexRep_apply,
        hijG, ofSO, map_ofReal_coordinateHalfTurn,
        TauCeti.Matrix.SpecialOrthogonalGroup.coordinateHalfTurn_mulVec]
      split_ifs <;> ring
    let w₂ : Fin n → ℂ := (2 : ℂ)⁻¹ • (w₁ + realMatrixComplexRep (soSubgroup n) hjkG w₁)
    have hw₂W : w₂ ∈ W.toSubmodule :=
      W.toSubmodule.smul_mem _ (W.toSubmodule.add_mem hw₁W (W.apply_mem_toSubmodule hjkG hw₁W))
    have hw₂_eq : w₂ = Pi.single i (v i) := by
      ext a
      simp only [w₂, Pi.smul_apply, Pi.add_apply, smul_eq_mul, realMatrixComplexRep_apply,
        hjkG, ofSO, map_ofReal_coordinateHalfTurn,
        TauCeti.Matrix.SpecialOrthogonalGroup.coordinateHalfTurn_mulVec, hw₁_apply,
        Pi.single_apply]
      by_cases hai : a = i
      · subst hai
        simp only [true_or, ↓reduceIte, hij, hik, or_self]
        ring
      · by_cases haj : a = j
        · subst haj
          simp only [or_true, ↓reduceIte, true_or, hai]
          ring
        · simp only [hai, haj, or_self, ↓reduceIte]
          split_ifs <;> ring
    have hei : Pi.single i (1 : ℂ) ∈ W.toSubmodule := by
      have hsingle : Pi.single i (1 : ℂ) = (v i)⁻¹ • w₂ := by
        rw [hw₂_eq]; ext a; by_cases hai : a = i <;> simp [hai, inv_mul_cancel₀ hvi]
      rw [hsingle]
      exact W.toSubmodule.smul_mem _ hw₂W
    have hall : ∀ m : Fin n, Pi.single m (1 : ℂ) ∈ W.toSubmodule := fun m ↦ by
      by_cases hmi : i = m
      · exact hmi ▸ hei
      · let rG : soSubgroup n :=
          ofSO (TauCeti.Matrix.SpecialOrthogonalGroup.coordinateRotation (R := ℝ) i m hmi)
        have hrot : realMatrixComplexRep (soSubgroup n) rG (Pi.single i (1 : ℂ)) =
            Pi.single m (1 : ℂ) := by
          ext a
          simp only [realMatrixComplexRep_apply, rG, ofSO, map_ofReal_coordinateRotation,
            TauCeti.Matrix.SpecialOrthogonalGroup.coordinateRotation_mulVec, Pi.single_apply]
          by_cases hai : a = i
          · subst hai; simp [hmi, Ne.symm hmi]
          · by_cases ham : a = m
            · subst ham; simp [hai]
            · simp [hai, ham]
        rw [← hrot]
        exact W.apply_mem_toSubmodule rG hei
    refine Subrepresentation.ext (eq_top_iff.mpr fun x _ ↦ ?_)
    rw [show x = ∑ m : Fin n, x m • Pi.single m (1 : ℂ) by
      ext a; simp [Finset.sum_apply, Pi.single_apply]]
    exact W.toSubmodule.sum_mem fun m _ ↦ W.toSubmodule.smul_mem (x m) (hall m)

/-- The natural complex representation of `SU(n)` on `ℂ^n` is irreducible for `n ≥ 3`. -/
theorem isIrreducible_suSubgroup {n : ℕ} (hn : 3 ≤ n) :
    (complexMatrixComplexRep (suSubgroup n)).IsIrreducible := by
  have _ : NeZero n := ⟨by omega⟩
  have hSO :=
    (realMatrixComplexRep_isIrreducible_iff (soSubgroup n)).mp (isIrreducible_soSubgroup hn)
  rw [complexMatrixComplexRep_isIrreducible_iff]
  refine eq_top_iff.mpr (hSO ▸ Submodule.span_mono ?_)
  rintro _ ⟨g, rfl⟩
  exact ⟨soToSU g, rfl⟩

private lemma diag_mem_span_suSubgroup {n : ℕ} (d : Fin n → ℂ)
    (hu : ∀ a : Fin n, d a * star (d a) = 1) (hdet : ∏ a : Fin n, d a = 1) :
    Matrix.diagonal d ∈
      Submodule.span ℝ (Subtype.val '' (suSubgroup n : Set (unitary (Matrix (Fin n) (Fin n) ℂ)))) :=
  by
  let U : unitary (Matrix (Fin n) (Fin n) ℂ) :=
    ⟨Matrix.diagonal d, (mem_unitary_iff_mul_star_eq_one (A := Matrix (Fin n) (Fin n) ℂ)).mpr (by
      rw [Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
      ext i j
      by_cases hij : i = j
      · subst hij
        simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
        exact hu i
      · simp [hij])⟩
  exact Submodule.subset_span ⟨U, by change (Matrix.diagonal d).det = 1; rwa [Matrix.det_diagonal],
    rfl⟩

private lemma diag_sub_star_mem_span_suSubgroup {n : ℕ} (d : Fin n → ℂ)
    (hu : ∀ a : Fin n, d a * star (d a) = 1) (hdet : ∏ a : Fin n, d a = 1) :
    Matrix.diagonal (fun a ↦ d a - star (d a)) ∈
      Submodule.span ℝ (Subtype.val '' (suSubgroup n : Set (unitary (Matrix (Fin n) (Fin n) ℂ)))) :=
  by
  have h1 := diag_mem_span_suSubgroup d hu hdet
  have h2 := diag_mem_span_suSubgroup (fun a ↦ star (d a))
    (fun a ↦ by rw [star_star, mul_comm]; exact hu a)
    (by change ∏ a : Fin n, starRingEnd ℂ (d a) = 1; rw [← map_prod, hdet, map_one])
  rw [show Matrix.diagonal (fun a ↦ d a - star (d a)) =
      Matrix.diagonal d - Matrix.diagonal (fun a ↦ star (d a)) by
    ext i j; by_cases hij : i = j <;> simp [hij]]
  exact Submodule.sub_mem _ h1 h2

private lemma cI_pow_four_mul (k : ℕ) : Complex.I ^ (4 * k) = 1 := by
  rw [pow_mul, Complex.I_pow_four, one_pow]

private lemma i_smul_one_mem_of_single_diag {n : ℕ} (hn : 2 ≤ n) (c : ℂ) (hcstar : star c = c)
    (hcu : c * star c = 1) (hcdet : c * Complex.I ^ (n - 1) = 1) :
    (Complex.I • (1 : Matrix (Fin n) (Fin n) ℂ)) ∈
      Submodule.span ℝ (Subtype.val '' (suSubgroup n : Set (unitary (Matrix (Fin n) (Fin n) ℂ)))) :=
  by
  let S :=
    Submodule.span ℝ (Subtype.val '' (suSubgroup n : Set (unitary (Matrix (Fin n) (Fin n) ℂ))))
  have hmem : ∀ l : Fin n,
      Matrix.diagonal (fun a : Fin n ↦ if a = l then (0 : ℂ) else 2 * Complex.I) ∈ S := by
    intro l
    let d : Fin n → ℂ := fun a ↦ if a = l then c else Complex.I
    have hu : ∀ a : Fin n, d a * star (d a) = 1 := fun a ↦ by
      dsimp only [d]
      split_ifs
      · exact hcu
      · simp
    have hdet : ∏ a : Fin n, d a = 1 := by
      rw [← Finset.mul_prod_erase Finset.univ d (Finset.mem_univ l)]
      have hrest : ∏ a ∈ Finset.univ.erase l, d a = Complex.I ^ (n - 1) := by
        rw [Finset.prod_congr rfl (g := fun _ ↦ Complex.I) fun a ha ↦ by
              simp [d, Finset.ne_of_mem_erase ha],
          Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ l), Finset.card_univ,
          Fintype.card_fin]
      rw [hrest, show d l = c by simp [d], hcdet]
    have hsub := diag_sub_star_mem_span_suSubgroup d hu hdet
    convert hsub using 2
    ext a; dsimp only [d]
    split_ifs
    · simp [hcstar]
    · simp [two_mul]
  have hsum : ∑ l : Fin n,
      Matrix.diagonal (fun a : Fin n ↦ if a = l then (0 : ℂ) else 2 * Complex.I) =
      ((2 * (n - 1) : ℕ) : ℝ) • (Complex.I • (1 : Matrix (Fin n) (Fin n) ℂ)) := by
    ext i j
    simp only [Matrix.sum_apply, Matrix.diagonal_apply, Matrix.smul_apply, Matrix.one_apply,
      Complex.real_smul, smul_eq_mul]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, mul_one]
      rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul]
      have hfilt : (Finset.univ.filter fun l : Fin n ↦ ¬i = l) = Finset.univ.erase i := by
        ext l; simp [eq_comm]
      rw [hfilt, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
      push_cast; ring
    · simp [hij]
  have hne : ((2 * (n - 1) : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (show 2 * (n - 1) ≠ 0 by omega)
  have hsmul := S.smul_mem ((2 * (n - 1) : ℕ) : ℝ)⁻¹ (hsum ▸ S.sum_mem fun l _ ↦ hmem l)
  rwa [smul_smul, inv_mul_cancel₀ hne, one_smul] at hsmul

/-- **Proposition 5.7 (span condition)**: for every `n ≥ 3`,
`i • I_n ∈ span_ℝ (SU(n))`, proved by the four congruence classes of `n mod 4`. -/
theorem i_smul_one_mem_span_suSubgroup {n : ℕ} (hn : 3 ≤ n) :
    (Complex.I • (1 : Matrix (Fin n) (Fin n) ℂ)) ∈
      Submodule.span ℝ (Subtype.val '' (suSubgroup n : Set (unitary (Matrix (Fin n) (Fin n) ℂ)))) :=
  by
  let S :=
    Submodule.span ℝ (Subtype.val '' (suSubgroup n : Set (unitary (Matrix (Fin n) (Fin n) ℂ))))
  have hmod : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
  rcases hmod with h0 | h1 | h2 | h3
  · have hdet : ∏ _ : Fin n, Complex.I = 1 := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        show n = 4 * (n / 4) by omega, cI_pow_four_mul]
    rw [show Complex.I • (1 : Matrix (Fin n) (Fin n) ℂ) = Matrix.diagonal (fun _ ↦ Complex.I) by
      ext i j; by_cases hij : i = j <;> simp [hij]]
    exact diag_mem_span_suSubgroup (fun _ ↦ Complex.I) (fun _ ↦ by simp) hdet
  · exact i_smul_one_mem_of_single_diag (by omega) 1 (star_one ℂ) (by simp) (by
      rw [one_mul, show n - 1 = 4 * (n / 4) by omega, cI_pow_four_mul])
  · let T : Finset (Fin n × Fin n) := Finset.univ.filter fun p ↦ p.1 < p.2
    have hmem : ∀ p ∈ T,
        Matrix.diagonal (fun a : Fin n ↦ if a = p.1 ∨ a = p.2 then (0 : ℂ) else 2 * Complex.I) ∈
          S := by
      intro p hp
      have hp_ne : p.1 ≠ p.2 := ne_of_lt (Finset.mem_filter.mp hp).2
      let d : Fin n → ℂ := fun a ↦ if a = p.1 ∨ a = p.2 then 1 else Complex.I
      have hu : ∀ a : Fin n, d a * star (d a) = 1 := fun a ↦ by
        dsimp only [d]; split_ifs <;> simp
      have hdet : ∏ a : Fin n, d a = 1 := by
        rw [← Finset.mul_prod_erase Finset.univ d (Finset.mem_univ p.1),
          ← Finset.mul_prod_erase (Finset.univ.erase p.1) d
            (Finset.mem_erase.mpr ⟨hp_ne.symm, Finset.mem_univ p.2⟩)]
        have hrest : ∏ a ∈ (Finset.univ.erase p.1).erase p.2, d a = Complex.I ^ (n - 2) := by
          rw [Finset.prod_congr rfl (g := fun _ ↦ Complex.I) fun a ha ↦ by
                have ha2 : a ≠ p.2 := Finset.ne_of_mem_erase ha
                have ha1 : a ≠ p.1 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase ha)
                simp [d, ha1, ha2],
            Finset.prod_const,
            Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hp_ne.symm, Finset.mem_univ p.2⟩),
            Finset.card_erase_of_mem (Finset.mem_univ p.1), Finset.card_univ, Fintype.card_fin]
          congr 1
        rw [hrest, show d p.1 = 1 by simp [d], show d p.2 = 1 by simp [d], one_mul, one_mul,
          show n - 2 = 4 * (n / 4) by omega, cI_pow_four_mul]
      have hsub := diag_sub_star_mem_span_suSubgroup d hu hdet
      convert hsub using 2
      ext a; dsimp only [d]; split_ifs <;> simp [two_mul]
    have hcard_avoid : ∀ i : Fin n,
        2 * (T.filter fun p ↦ ¬(i = p.1 ∨ i = p.2)).card = (n - 1) * (n - 2) := by
      intro i
      let U := (Finset.univ.erase i).offDiag
      let A := T.filter fun p ↦ ¬(i = p.1 ∨ i = p.2)
      let B := U.filter fun p ↦ p.2 < p.1
      have hA_eq : A = U.filter fun p ↦ p.1 < p.2 := by
        ext ⟨a, b⟩
        simp only [A, T, U, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_offDiag,
          Finset.mem_erase]
        constructor
        · rintro ⟨hab, hnot⟩
          push Not at hnot
          exact ⟨⟨⟨hnot.1.symm, trivial⟩, ⟨hnot.2.symm, trivial⟩, ne_of_lt hab⟩, hab⟩
        · rintro ⟨⟨⟨ha, -⟩, ⟨hb, -⟩, -⟩, hab⟩
          exact ⟨hab, fun h ↦ h.elim (fun h' ↦ ha h'.symm) (fun h' ↦ hb h'.symm)⟩
      have hdisj : Disjoint A B := Finset.disjoint_left.mpr fun p hpA hpB ↦ by
        rw [hA_eq] at hpA
        exact lt_asymm (Finset.mem_filter.mp hpA).2 (Finset.mem_filter.mp hpB).2
      have hunion : A ∪ B = U := by
        ext p; rw [hA_eq]; simp only [B, Finset.mem_union, Finset.mem_filter]
        refine ⟨fun h ↦ h.elim And.left And.left, fun hp ↦ ?_⟩
        rcases lt_or_gt_of_ne (Finset.mem_offDiag.mp hp).2.2 with hlt | hgt
        · exact Or.inl ⟨hp, hlt⟩
        · exact Or.inr ⟨hp, hgt⟩
      have hcardAB : A.card = B.card := by
        refine Finset.card_bij (fun p _ ↦ p.swap) ?_ (fun _ _ _ _ h ↦ Prod.swap_injective h) ?_
        · intro p hp; rw [hA_eq] at hp
          rcases Finset.mem_filter.mp hp with ⟨hpU, hlt⟩
          rcases Finset.mem_offDiag.mp hpU with ⟨hp1, hp2, hne⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_offDiag.mpr ⟨hp2, hp1, hne.symm⟩, hlt⟩
        · intro p hp
          rcases Finset.mem_filter.mp hp with ⟨hpU, hlt⟩
          rcases Finset.mem_offDiag.mp hpU with ⟨hp1, hp2, hne⟩
          refine ⟨p.swap, ?_, Prod.swap_swap p⟩
          rw [hA_eq]
          exact Finset.mem_filter.mpr ⟨Finset.mem_offDiag.mpr ⟨hp2, hp1, hne.symm⟩, hlt⟩
      have hUcard : U.card = (n - 1) * (n - 2) := by
        rw [Finset.offDiag_card, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
          Fintype.card_fin]
        zify [show 1 ≤ n by omega, show 2 ≤ n by omega,
          show n - 1 ≤ (n - 1) * (n - 1) by nlinarith]
        ring
      rw [← hUcard, ← hunion, Finset.card_union_of_disjoint hdisj, ← hcardAB, two_mul]
    have hsum : ∑ p ∈ T,
        Matrix.diagonal (fun a : Fin n ↦ if a = p.1 ∨ a = p.2 then (0 : ℂ) else 2 * Complex.I) =
        (((n - 1) * (n - 2) : ℕ) : ℝ) • (Complex.I • (1 : Matrix (Fin n) (Fin n) ℂ)) := by
      ext i j
      simp only [Matrix.sum_apply, Matrix.diagonal_apply, Matrix.smul_apply, Matrix.one_apply,
        Complex.real_smul, smul_eq_mul]
      by_cases hij : i = j
      · subst hij
        simp only [↓reduceIte, mul_one]
        rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul]
        have hc := congrArg (fun m : ℕ ↦ (m : ℂ)) (hcard_avoid i)
        push_cast at hc ⊢
        calc ((T.filter fun p ↦ ¬(i = p.1 ∨ i = p.2)).card : ℂ) * (2 * Complex.I)
            = (2 * ((T.filter fun p ↦ ¬(i = p.1 ∨ i = p.2)).card : ℂ)) * Complex.I := by ring
          _ = (((n - 1 : ℕ) : ℂ) * ((n - 2 : ℕ) : ℂ)) * Complex.I := by rw [hc]
      · simp [hij]
    have hc : (((n - 1) * (n - 2) : ℕ) : ℝ) ≠ 0 := by
      exact_mod_cast (show (n - 1) * (n - 2) ≠ 0 by
        have h1' : 1 ≤ n - 1 := by omega
        have h2' : 1 ≤ n - 2 := by omega
        nlinarith)
    have hsmul := S.smul_mem (((n - 1) * (n - 2) : ℕ) : ℝ)⁻¹ (hsum ▸ S.sum_mem fun p hp ↦ hmem p hp)
    rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at hsmul
  · exact i_smul_one_mem_of_single_diag (by omega) (-1) (by simp) (by simp) (by
      rw [show n - 1 = 4 * (n / 4) + 2 by omega, pow_add, cI_pow_four_mul, one_mul, Complex.I_sq]
      norm_num)

private lemma soSubgroup_ne_bot {n : ℕ} (hn : 2 ≤ n) : soSubgroup n ≠ ⊥ := by
  let i : Fin n := ⟨0, by omega⟩
  let j : Fin n := ⟨1, by omega⟩
  have hij : i ≠ j := by simp [i, j]
  let g : soSubgroup n :=
    ofSO (TauCeti.Matrix.SpecialOrthogonalGroup.coordinateHalfTurn (R := ℝ) i j hij)
  refine Subgroup.ne_bot_iff_exists_ne_one.mpr ⟨g, fun hg ↦ ?_⟩
  have hval := congrArg (fun x : soSubgroup n ↦ ((x.1 : Matrix (Fin n) (Fin n) ℝ) *ᵥ
    Pi.single i (1 : ℝ)) i) hg
  simp only [g, ofSO, TauCeti.Matrix.SpecialOrthogonalGroup.coordinateHalfTurn_mulVec,
    true_or, ↓reduceIte, Pi.single_eq_same, OneMemClass.coe_one, Matrix.one_mulVec] at hval
  norm_num at hval

private lemma suSubgroup_ne_bot {n : ℕ} (hn : 2 ≤ n) : suSubgroup n ≠ ⊥ := by
  obtain ⟨g, hg⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp (soSubgroup_ne_bot hn)
  refine Subgroup.ne_bot_iff_exists_ne_one.mpr ⟨soToSU g, fun h ↦ hg ?_⟩
  apply Subtype.ext; apply Subtype.ext; ext a b
  have hab := congrArg (fun x : suSubgroup n ↦ (x.1 : Matrix (Fin n) (Fin n) ℂ) a b) h
  simp only [soToSU, Matrix.map_apply, OneMemClass.coe_one, Matrix.one_apply] at hab ⊢
  split_ifs at hab ⊢ <;> exact_mod_cast hab

private lemma not_isPolarizing_soSubgroup_one : ¬ IsPolarizing (soSubgroup 1) := by
  have _ : CompactSpace (soSubgroup 1) := compactSpace_soSubgroup 1
  intro hpol
  apply ((isPolarizing_realMatrix_iff (soSubgroup 1)).mp hpol).1
  rw [eq_bot_iff]
  intro u hu
  rw [Subgroup.mem_bot]
  apply Subtype.ext; ext i j; fin_cases i; fin_cases j
  simpa [Matrix.det_fin_one] using (mem_soSubgroup_iff u).mp hu

private lemma not_isPolarizing_suSubgroup_one : ¬ IsPolarizing (suSubgroup 1) := by
  have _ : CompactSpace (suSubgroup 1) := compactSpace_suSubgroup 1
  intro hpol
  apply ((isPolarizing_complexMatrix_iff (suSubgroup 1)).mp hpol).1
  rw [eq_bot_iff]
  intro u hu
  rw [Subgroup.mem_bot]
  apply Subtype.ext; ext i j; fin_cases i; fin_cases j
  simpa [Matrix.det_fin_one] using (mem_suSubgroup_iff u).mp hu

private lemma not_isPolarizing_soSubgroup_two : ¬ IsPolarizing (soSubgroup 2) := by
  intro hpol
  have hspan : Submodule.span ℝ
      (Subtype.val '' (soSubgroup 2 : Set (unitary (Matrix (Fin 2) (Fin 2) ℝ)))) = ⊤ :=
    ((isPolarizing_iff (soSubgroup 2)).mp hpol).2.1
  let φ : Matrix (Fin 2) (Fin 2) ℝ →ₗ[ℝ] ℝ :=
    { toFun := fun M ↦ M 0 0 - M 1 1
      map_add' := fun A B ↦ by simp; ring
      map_smul' := fun r A ↦ by simp; ring }
  have hφ_zero : ∀ M ∈ Submodule.span ℝ
      (Subtype.val '' (soSubgroup 2 : Set (unitary (Matrix (Fin 2) (Fin 2) ℝ)))), φ M = 0 := by
    intro M hM
    refine Submodule.span_induction (p := fun N _ ↦ φ N = 0) ?_ (map_zero φ)
      (fun _ _ _ _ hx hy ↦ by rw [map_add, hx, hy, add_zero])
      (fun r _ _ hx ↦ by rw [map_smul, hx, smul_zero]) hM
    rintro _ ⟨u, hu, rfl⟩
    have hstar : (u : Matrix (Fin 2) (Fin 2) ℝ)ᵀ * (u : Matrix (Fin 2) (Fin 2) ℝ) = 1 := by
      simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
        Unitary.coe_star_mul_self u
    have hadj : (u : Matrix (Fin 2) (Fin 2) ℝ) * Matrix.adjugate (u : Matrix (Fin 2) (Fin 2) ℝ) =
        1 := by
      rw [Matrix.mul_adjugate, (mem_soSubgroup_iff u).mp hu, one_smul]
    have heq : (u : Matrix (Fin 2) (Fin 2) ℝ)ᵀ =
        Matrix.adjugate (u : Matrix (Fin 2) (Fin 2) ℝ) := by
      calc (u : Matrix (Fin 2) (Fin 2) ℝ)ᵀ
          = (u : Matrix (Fin 2) (Fin 2) ℝ)ᵀ *
              ((u : Matrix (Fin 2) (Fin 2) ℝ) *
                Matrix.adjugate (u : Matrix (Fin 2) (Fin 2) ℝ)) := by rw [hadj, mul_one]
        _ = ((u : Matrix (Fin 2) (Fin 2) ℝ)ᵀ * (u : Matrix (Fin 2) (Fin 2) ℝ)) *
              Matrix.adjugate (u : Matrix (Fin 2) (Fin 2) ℝ) := by rw [mul_assoc]
        _ = Matrix.adjugate (u : Matrix (Fin 2) (Fin 2) ℝ) := by rw [hstar, one_mul]
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) heq
    rw [Matrix.transpose_apply, Matrix.adjugate_fin_two] at h00
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero] at h00
    exact sub_eq_zero.mpr h00
  have hE := hφ_zero (Matrix.single 0 0 (1 : ℝ)) (by rw [hspan]; trivial)
  simp [φ, Matrix.single] at hE

private lemma not_isPolarizing_suSubgroup_two : ¬ IsPolarizing (suSubgroup 2) := by
  intro hpol
  have hspan : Submodule.span ℝ
      (Subtype.val '' (suSubgroup 2 : Set (unitary (Matrix (Fin 2) (Fin 2) ℂ)))) = ⊤ :=
    ((isPolarizing_iff (suSubgroup 2)).mp hpol).2.1
  let φ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℝ] ℝ :=
    { toFun := fun M ↦ (M 0 0).re - (M 1 1).re
      map_add' := fun A B ↦ by simp; ring
      map_smul' := fun r A ↦ by simp [Complex.real_smul]; ring }
  have hφ_zero : ∀ M ∈ Submodule.span ℝ
      (Subtype.val '' (suSubgroup 2 : Set (unitary (Matrix (Fin 2) (Fin 2) ℂ)))), φ M = 0 := by
    intro M hM
    refine Submodule.span_induction (p := fun N _ ↦ φ N = 0) ?_ (map_zero φ)
      (fun _ _ _ _ hx hy ↦ by rw [map_add, hx, hy, add_zero])
      (fun r _ _ hx ↦ by rw [map_smul, hx, smul_zero]) hM
    rintro _ ⟨u, hu, rfl⟩
    have hstar : (u : Matrix (Fin 2) (Fin 2) ℂ)ᴴ * (u : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self u
    have hadj : (u : Matrix (Fin 2) (Fin 2) ℂ) * Matrix.adjugate (u : Matrix (Fin 2) (Fin 2) ℂ) =
        1 := by
      rw [Matrix.mul_adjugate, (mem_suSubgroup_iff u).mp hu, one_smul]
    have heq : (u : Matrix (Fin 2) (Fin 2) ℂ)ᴴ =
        Matrix.adjugate (u : Matrix (Fin 2) (Fin 2) ℂ) := by
      calc (u : Matrix (Fin 2) (Fin 2) ℂ)ᴴ
          = (u : Matrix (Fin 2) (Fin 2) ℂ)ᴴ *
              ((u : Matrix (Fin 2) (Fin 2) ℂ) *
                Matrix.adjugate (u : Matrix (Fin 2) (Fin 2) ℂ)) := by rw [hadj, mul_one]
        _ = ((u : Matrix (Fin 2) (Fin 2) ℂ)ᴴ * (u : Matrix (Fin 2) (Fin 2) ℂ)) *
              Matrix.adjugate (u : Matrix (Fin 2) (Fin 2) ℂ) := by rw [mul_assoc]
        _ = Matrix.adjugate (u : Matrix (Fin 2) (Fin 2) ℂ) := by rw [hstar, one_mul]
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ (M 0 0).re) heq
    rw [Matrix.conjTranspose_apply, Matrix.adjugate_fin_two] at h00
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, RCLike.star_def,
      Complex.conj_re] at h00
    exact sub_eq_zero.mpr h00
  have hE := hφ_zero (Matrix.single 0 0 (1 : ℂ)) (by rw [hspan]; trivial)
  simp [φ, Matrix.single] at hE

/-- **Proposition 5.7 (real case)**: for `n ≥ 1`, `SO(n)` is polarizing in `M_n(ℝ)` if and only if
`n ≥ 3`. -/
theorem isPolarizing_soSubgroup_iff {n : ℕ} [NeZero n] :
    IsPolarizing (soSubgroup n) ↔ 3 ≤ n := by
  have _ : CompactSpace (soSubgroup n) := compactSpace_soSubgroup n
  constructor
  · intro hpol
    by_contra hlt
    have hn : n = 1 ∨ n = 2 := by have hpos := NeZero.pos n; omega
    rcases hn with rfl | rfl
    · exact not_isPolarizing_soSubgroup_one hpol
    · exact not_isPolarizing_soSubgroup_two hpol
  · intro hn
    exact (isPolarizing_realMatrix_iff (soSubgroup n)).mpr
      ⟨soSubgroup_ne_bot (by omega), isIrreducible_soSubgroup hn⟩

/-- **Proposition 5.7 (complex case)**: for `n ≥ 1`, `SU(n)` is polarizing in `M_n(ℂ)` if and only
if `n ≥ 3`. -/
theorem isPolarizing_suSubgroup_iff {n : ℕ} [NeZero n] :
    IsPolarizing (suSubgroup n) ↔ 3 ≤ n := by
  have _ : CompactSpace (suSubgroup n) := compactSpace_suSubgroup n
  constructor
  · intro hpol
    by_contra hlt
    have hn : n = 1 ∨ n = 2 := by have hpos := NeZero.pos n; omega
    rcases hn with rfl | rfl
    · exact not_isPolarizing_suSubgroup_one hpol
    · exact not_isPolarizing_suSubgroup_two hpol
  · intro hn
    exact (isPolarizing_complexMatrix_iff (suSubgroup n)).mpr
      ⟨suSubgroup_ne_bot (by omega), isIrreducible_suSubgroup hn,
        i_smul_one_mem_span_suSubgroup hn⟩

end Proposition57

end Papers.arxiv_2204_12014
