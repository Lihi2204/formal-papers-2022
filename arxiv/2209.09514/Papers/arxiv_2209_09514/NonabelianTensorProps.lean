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

public import Mathlib.RingTheory.TensorProduct.Finite
public import Papers.arxiv_2209_09514.NonabelianTensor

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Structural Properties, Exact Sequences, and Direct Products of Non-Abelian Tensor Products

This module formalizes the structural identities, exact sequences, trivial-action isomorphisms,
direct-product decompositions, and finite-dimensional rank bounds for universal non-abelian tensor
products of Lie superalgebras from Section 3 (and their dimension corollaries used in Section 4) of
Padhan, Hasan, and Pradhan, *On the dimension of non-abelian tensor square of Lie superalgebras*
(`arXiv:2209.09514v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2209_09514.tmul_bracket_add_swap_eq_zero`,
  `Papers.arxiv_2209_09514.tmul_derived_add_swap_eq_zero`,
  `Papers.arxiv_2209_09514.tmul_ideal_bracket_add_swap_eq_zero`: universal Koszul
  commutator-symmetry identities over arbitrary commutative rings.
- `Papers.arxiv_2209_09514.tmulTensorLift`, `Papers.arxiv_2209_09514.tmulTensorLift_surjective`,
  `Papers.arxiv_2209_09514.instFiniteDimensionalNonabelianTensor`: canonical surjective linear
  map from `TensorProduct R M N` onto `NonabelianTensor actMN actNM` and preservation of module
  finiteness / finite-dimensionality.
- `Papers.arxiv_2209_09514.instLieSuperalgebraTensorProductAbelian`,
  `Papers.arxiv_2209_09514.isAbelian_tensorSuperGrading`,
  `Papers.arxiv_2209_09514.trivialNonabelianTensorEquiv`,
  `Papers.arxiv_2209_09514.abelianNonabelianTensorEquiv`,
  `Papers.arxiv_2209_09514.hasSuperdim_trivialNonabelianTensor`,
  `Papers.arxiv_2209_09514.finrank_trivialNonabelianTensor`: abelian Lie superalgebra structure
  on module tensor products and the isomorphism `M ⊗ N ≃ M^{ab} ⊗_{mod} N^{ab}` for trivial mutual
  actions.
- `Papers.arxiv_2209_09514.inclLeftTensorHom`, `Papers.arxiv_2209_09514.inclRightTensorHom`,
  `Papers.arxiv_2209_09514.quotTensorHom`,
  `Papers.arxiv_2209_09514.exact_central_derived_ideal_tensor`,
  `Papers.arxiv_2209_09514.finrank_nonabelianTensor_le_quot_add`,
  `Papers.arxiv_2209_09514.finrank_nonabelianTensor_le_quot_add_rightTensor`: exactness of
  `N ⊗ L → L ⊗ L → (L/N) ⊗ (L/N) → 0` for `N ≤ [L, L] ⊓ Z(L)` and induced dimension bounds.
- `Papers.arxiv_2209_09514.prodNonabelianTensorSquareEquiv`,
  `Papers.arxiv_2209_09514.hasSuperdim_prodNonabelianTensorSquare`,
  `Papers.arxiv_2209_09514.finrank_prodNonabelianTensorSquare`: direct-product non-abelian tensor
  square decomposition `(L × M) ⊗ (L × M) ≃ ((L ⊗ L) × (L ⊗ M)) × ((M ⊗ L) × (M ⊗ M))` and its
  superdimension and dimension formulas.

## Source correspondence

- Section 3 (`Non-abelian tensor products`, lines 269–290) and Section 4 (lines 623–659) of
  `main.tex` (`arXiv:2209.09514v1`):
  - Proposition 3.1 (`\label{propp3.2}`, lines 271–275) and lines 653–656:
    `inclLeftTensorHom`, `inclRightTensorHom`, `quotTensorHom`,
    `exact_central_derived_ideal_tensor`, `finrank_nonabelianTensor_le_quot_add`,
    `finrank_nonabelianTensor_le_quot_add_rightTensor`.
  - Proposition 3.2 (`\label{pro3333}`, lines 279–282):
    `instLieSuperalgebraTensorProductAbelian`, `trivialNonabelianTensorEquiv`,
    `abelianNonabelianTensorEquiv`, `hasSuperdim_trivialNonabelianTensor`,
    `finrank_trivialNonabelianTensor`.
  - Proposition 3.3 (`\label{prop4a}`, lines 286–289) and lines 623–647:
    `prodNonabelianTensorSquareEquiv`, `hasSuperdim_prodNonabelianTensorSquare`,
    `finrank_prodNonabelianTensorSquare`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2209_09514

open scoped TensorProduct

private lemma hom_map_units_smul {R L M : Type*} [CommRing R] [AddCommGroup L] [Module R L]
    [AddCommGroup M] [Module R M] {ℒ : ZMod 2 → Submodule R L} {ℳ : ZMod 2 → Submodule R M}
    [DirectSum.Decomposition ℒ] [DirectSum.Decomposition ℳ] [LieSuperalgebra R ℒ]
    [LieSuperalgebra R ℳ] (f : Hom ℒ ℳ) (u : ℤˣ) (x : L) : f (u • x) = u • f x := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

private lemma map_units_smul_left_props {R M N P : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [AddCommGroup P] [Module R P] (B : M →ₗ[R] N →ₗ[R] P) (u : ℤˣ)
    (x : M) (y : N) : B (u • x) y = u • B x y := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

private lemma units_smul_mem_props {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    (S : Submodule R M) (u : ℤˣ) {x : M} (hx : x ∈ S) : u • x ∈ S := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> [simpa; simpa using S.neg_mem hx]

private lemma coe_units_smul_props {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]
    {S : Submodule R L} (u : ℤˣ) (z : ↥S) : ((u • z : ↥S) : L) = u • (z : L) := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

private lemma bracket_eq_zero_of_mem_center_right {R L : Type*} [CommRing R] [AddCommGroup L]
    [Module R L] (ℒ : ZMod 2 → Submodule R L) [DirectSum.Decomposition ℒ] [LieSuperalgebra R ℒ]
    (x : L) {z : L} (hz : z ∈ LieSuperalgebra.centerSubmodule ℒ) :
    LieSuperalgebra.bracket ℒ x z = 0 := by
  have hhom : ∀ {i j : ZMod 2} {a b : L}, a ∈ ℒ i → b ∈ ℒ j →
      b ∈ LieSuperalgebra.centerSubmodule ℒ → LieSuperalgebra.bracket ℒ a b = 0 :=
    fun ha hb hbz ↦ by
      rw [LieSuperalgebra.bracket_skew ha hb,
        (LieSuperalgebra.mem_centerSubmodule_iff ℒ).mp hbz _, smul_zero, neg_zero]
  rw [← Superalgebra.proj_zero_add_proj_one ℒ x, ← Superalgebra.proj_zero_add_proj_one ℒ z]
  simp only [map_add, LinearMap.add_apply]
  repeat rw [hhom (Superalgebra.proj_mem ℒ _ _) (Superalgebra.proj_mem ℒ _ _)
    (LieSuperalgebra.isGradedSubmodule_centerSubmodule ℒ _ z hz)]
  simp

/-! ### 1. Universal Commutator-Symmetry Identities and Finiteness -/

section CommutatorSymmetry
variable {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]
variable (ℒ : ZMod 2 → Submodule R L) [DirectSum.Decomposition ℒ] [LieSuperalgebra R ℒ]

/-- Universal Koszul commutator-symmetry identity `[a, b] ⊗ x + (-1)^{(|a|+|b|)|x|} x ⊗ [a, b] = 0`
in `NonabelianTensor (adjointAction ℒ) (adjointAction ℒ)` over any commutative ring `R`. -/
theorem tmul_bracket_add_swap_eq_zero {i j k : ZMod 2} {a b x : L}
    (ha : a ∈ ℒ i) (hb : b ∈ ℒ j) (hx : x ∈ ℒ k) :
    tmul (adjointAction ℒ) (adjointAction ℒ) (LieSuperalgebra.bracket ℒ a b) x +
      Superalgebra.koszulSign (i + j) k •
        tmul (adjointAction ℒ) (adjointAction ℒ) x (LieSuperalgebra.bracket ℒ a b) = 0 := by
  let t := tmul (adjointAction ℒ) (adjointAction ℒ)
  have h1 : t (LieSuperalgebra.bracket ℒ a x) b = t a (LieSuperalgebra.bracket ℒ x b) -
      Superalgebra.koszulSign i k • t x (LieSuperalgebra.bracket ℒ a b) :=
    tmul_bracket_left_of_mem (adjointAction ℒ) (adjointAction ℒ) b ha hx
  have h2 : t a (LieSuperalgebra.bracket ℒ x b) =
      Superalgebra.koszulSign j (i + k) • t (LieSuperalgebra.bracket ℒ b a) x -
        Superalgebra.koszulSign i k • t (LieSuperalgebra.bracket ℒ x a) b :=
    tmul_bracket_right_of_mem (adjointAction ℒ) (adjointAction ℒ) ha hx hb
  rw [LieSuperalgebra.bracket_skew hb ha, LieSuperalgebra.bracket_skew hx ha, map_neg,
    LinearMap.neg_apply, map_units_smul_left_props, smul_neg, smul_smul,
    Superalgebra.koszulSign_add_right, mul_right_comm, Superalgebra.koszulSign_mul_self, one_mul,
    map_neg, LinearMap.neg_apply, map_units_smul_left_props, smul_neg, smul_smul,
    Superalgebra.koszulSign_comm k i, Superalgebra.koszulSign_mul_self, one_smul,
    sub_neg_eq_add] at h2
  rw [h2] at h1
  have hsum : Superalgebra.koszulSign j k • t (LieSuperalgebra.bracket ℒ a b) x +
      Superalgebra.koszulSign i k • t x (LieSuperalgebra.bracket ℒ a b) = 0 := by
    calc Superalgebra.koszulSign j k • t (LieSuperalgebra.bracket ℒ a b) x +
          Superalgebra.koszulSign i k • t x (LieSuperalgebra.bracket ℒ a b)
      _ = t (LieSuperalgebra.bracket ℒ a x) b -
            ((-(Superalgebra.koszulSign j k • t (LieSuperalgebra.bracket ℒ a b) x) +
                t (LieSuperalgebra.bracket ℒ a x) b) -
              Superalgebra.koszulSign i k • t x (LieSuperalgebra.bracket ℒ a b)) := by abel
      _ = t (LieSuperalgebra.bracket ℒ a x) b - t (LieSuperalgebra.bracket ℒ a x) b := by rw [← h1]
      _ = 0 := sub_self _
  simpa only [smul_add, smul_zero, smul_smul, Superalgebra.koszulSign_mul_self, one_smul,
    mul_comm (Superalgebra.koszulSign j k), ← Superalgebra.koszulSign_add_left] using
    congrArg (fun z ↦ Superalgebra.koszulSign j k • z) hsum

/-- Swapping `x` past a homogeneous commutator `[a, b]` in `L ⊗ L`. -/
theorem tmul_bracket_swap {i j k : ZMod 2} {a b x : L}
    (ha : a ∈ ℒ i) (hb : b ∈ ℒ j) (hx : x ∈ ℒ k) :
    tmul (adjointAction ℒ) (adjointAction ℒ) x (LieSuperalgebra.bracket ℒ a b) =
      -(Superalgebra.koszulSign (i + j) k •
        tmul (adjointAction ℒ) (adjointAction ℒ) (LieSuperalgebra.bracket ℒ a b) x) := by
  have h := congrArg (fun z ↦ Superalgebra.koszulSign (i + j) k • z)
    (tmul_bracket_add_swap_eq_zero ℒ ha hb hx)
  simp only [smul_add, smul_zero, smul_smul, Superalgebra.koszulSign_mul_self, one_smul] at h
  exact eq_neg_of_add_eq_zero_right h

/-- Universal Koszul symmetry `w ⊗ x + (-1)^{|w||x|} x ⊗ w = 0` in `L ⊗ L` for any homogeneous
element `w ∈ [L, L]` of parity `p` and homogeneous `x ∈ ℒ k`. -/
theorem tmul_derived_add_swap_eq_zero {p k : ZMod 2} {w x : L}
    (hw_der : w ∈ LieSuperalgebra.derivedSubmodule ℒ) (hw : w ∈ ℒ p) (hx : x ∈ ℒ k) :
    tmul (adjointAction ℒ) (adjointAction ℒ) w x +
      Superalgebra.koszulSign p k • tmul (adjointAction ℒ) (adjointAction ℒ) x w = 0 := by
  let t := tmul (adjointAction ℒ) (adjointAction ℒ)
  let φ : L →ₗ[R] NonabelianTensor (adjointAction ℒ) (adjointAction ℒ) :=
    (t.flip x).comp (Superalgebra.proj ℒ p) +
      Superalgebra.koszulSign p k • (t x).comp (Superalgebra.proj ℒ p)
  have hle : LieSuperalgebra.derivedSubmodule ℒ ≤ LinearMap.ker φ := by
    rw [LieSuperalgebra.derivedSubmodule_le_iff]; intro u v
    have hcell : ∀ {a b : ZMod 2} {u' v' : L}, u' ∈ ℒ a → v' ∈ ℒ b →
        φ (LieSuperalgebra.bracket ℒ u' v') = 0 := fun {a b u' v'} hu' hv' ↦ by
      have hmem := LieSuperalgebra.bracket_mem_grading hu' hv'
      by_cases hab : a + b = p
      · subst hab
        change t (Superalgebra.proj ℒ (a + b) (LieSuperalgebra.bracket ℒ u' v')) x +
          Superalgebra.koszulSign (a + b) k •
            t x (Superalgebra.proj ℒ (a + b) (LieSuperalgebra.bracket ℒ u' v')) = 0
        rw [Superalgebra.proj_of_mem_same ℒ hmem]; exact tmul_bracket_add_swap_eq_zero ℒ hu' hv' hx
      · change t (Superalgebra.proj ℒ p (LieSuperalgebra.bracket ℒ u' v')) x +
          Superalgebra.koszulSign p k •
            t x (Superalgebra.proj ℒ p (LieSuperalgebra.bracket ℒ u' v')) = 0
        rw [Superalgebra.proj_of_mem_ne ℒ hmem hab, map_zero, LinearMap.zero_apply, map_zero,
          smul_zero, add_zero]
    rw [LinearMap.mem_ker, ← Superalgebra.proj_zero_add_proj_one ℒ u,
      ← Superalgebra.proj_zero_add_proj_one ℒ v]
    simp only [map_add, LinearMap.add_apply]
    repeat rw [hcell (Superalgebra.proj_mem ℒ _ _) (Superalgebra.proj_mem ℒ _ _)]
    simp
  have hw_ker : φ w = 0 := LinearMap.mem_ker.mp (hle hw_der)
  change t (Superalgebra.proj ℒ p w) x +
    Superalgebra.koszulSign p k • t x (Superalgebra.proj ℒ p w) = 0 at hw_ker
  rwa [Superalgebra.proj_of_mem_same ℒ hw] at hw_ker

/-- Swapping `x ∈ ℒ k` past a homogeneous derived element `w ∈ [L, L] ∩ ℒ p` in `L ⊗ L`. -/
theorem tmul_derived_swap {p k : ZMod 2} {w x : L}
    (hw_der : w ∈ LieSuperalgebra.derivedSubmodule ℒ) (hw : w ∈ ℒ p) (hx : x ∈ ℒ k) :
    tmul (adjointAction ℒ) (adjointAction ℒ) x w =
      -(Superalgebra.koszulSign p k • tmul (adjointAction ℒ) (adjointAction ℒ) w x) := by
  have h := congrArg (fun z ↦ Superalgebra.koszulSign p k • z)
    (tmul_derived_add_swap_eq_zero ℒ hw_der hw hx)
  simp only [smul_add, smul_zero, smul_smul, Superalgebra.koszulSign_mul_self, one_smul] at h
  exact eq_neg_of_add_eq_zero_right h

/-- Universal Koszul commutator-symmetry identity in `I ⊗ J` for two graded ideals `I, J` of
`(L, ℒ)`: for homogeneous `a ∈ I ∩ ℒ i`, `b ∈ J ∩ ℒ j`, and `y ∈ (I ⊓ J) ∩ ℒ k`,
`[a, b] ⊗ y + (-1)^{(|a|+|b|)|y|} y ⊗ [a, b] = 0`. -/
theorem tmul_ideal_bracket_add_swap_eq_zero {I J : Submodule R L}
    (hI : IsGradedIdeal ℒ I) (hJ : IsGradedIdeal ℒ J) {i j k : ZMod 2} {a b y : L}
    (haI : a ∈ I) (ha : a ∈ ℒ i) (hbJ : b ∈ J) (hb : b ∈ ℒ j) (hy : y ∈ I ⊓ J) (hyk : y ∈ ℒ k) :
    let _ := idealDecomposition ℒ hI; let _ := idealDecomposition ℒ hJ
    let _ := idealLieSuperalgebra ℒ hI; let _ := idealLieSuperalgebra ℒ hJ
    tmul (idealAction ℒ hI hJ) (idealAction ℒ hJ hI)
        (⟨LieSuperalgebra.bracket ℒ a b, IsGradedIdeal.bracket_mem_left ℒ hI haI b⟩ : ↥I)
        (⟨y, hy.2⟩ : ↥J) +
      Superalgebra.koszulSign (i + j) k •
        tmul (idealAction ℒ hI hJ) (idealAction ℒ hJ hI) (⟨y, hy.1⟩ : ↥I)
          (⟨LieSuperalgebra.bracket ℒ a b, IsGradedIdeal.bracket_mem_right ℒ hJ a hbJ⟩ : ↥J) =
      0 := by
  let _ := idealDecomposition ℒ hI; let _ := idealDecomposition ℒ hJ
  let _ := idealLieSuperalgebra ℒ hI; let _ := idealLieSuperalgebra ℒ hJ
  dsimp only
  let actIJ := idealAction ℒ hI hJ; let actJI := idealAction ℒ hJ hI; let t := tmul actIJ actJI
  let aI : ↥I := ⟨a, haI⟩; let bJ : ↥J := ⟨b, hbJ⟩
  let yI : ↥I := ⟨y, hy.1⟩; let yJ : ↥J := ⟨y, hy.2⟩
  let abI : ↥I := ⟨LieSuperalgebra.bracket ℒ a b, IsGradedIdeal.bracket_mem_left ℒ hI haI b⟩
  let abJ : ↥J := ⟨LieSuperalgebra.bracket ℒ a b, IsGradedIdeal.bracket_mem_right ℒ hJ a hbJ⟩
  have h1 := tmul_bracket_left_of_mem actIJ actJI bJ
    (Superalgebra.mem_subGrading_iff.mpr ha : aI ∈ Superalgebra.subGrading ℒ I i)
    (Superalgebra.mem_subGrading_iff.mpr hyk : yI ∈ Superalgebra.subGrading ℒ I k)
  have h2 := tmul_bracket_right_of_mem actIJ actJI
    (Superalgebra.mem_subGrading_iff.mpr ha : aI ∈ Superalgebra.subGrading ℒ I i)
    (Superalgebra.mem_subGrading_iff.mpr hyk : yJ ∈ Superalgebra.subGrading ℒ J k)
    (Superalgebra.mem_subGrading_iff.mpr hb : bJ ∈ Superalgebra.subGrading ℒ J j)
  have hba : actJI bJ aI = -(Superalgebra.koszulSign j i • abI) := Subtype.ext <| by
    change LieSuperalgebra.bracket ℒ b a = -((Superalgebra.koszulSign j i • abI : ↥I) : L)
    rw [coe_units_smul_props]; exact LieSuperalgebra.bracket_skew hb ha
  have hya : actJI yJ aI =
      -(Superalgebra.koszulSign k i •
        LieSuperalgebra.bracket (Superalgebra.subGrading ℒ I) aI yI) := Subtype.ext <| by
    change LieSuperalgebra.bracket ℒ y a =
      -((Superalgebra.koszulSign k i •
          LieSuperalgebra.bracket (Superalgebra.subGrading ℒ I) aI yI : ↥I) : L)
    rw [coe_units_smul_props]; exact LieSuperalgebra.bracket_skew hyk ha
  change t (LieSuperalgebra.bracket (Superalgebra.subGrading ℒ I) aI yI) bJ =
    t aI (LieSuperalgebra.bracket (Superalgebra.subGrading ℒ J) yJ bJ) -
      Superalgebra.koszulSign i k • t yI abJ at h1
  change t aI (LieSuperalgebra.bracket (Superalgebra.subGrading ℒ J) yJ bJ) =
    Superalgebra.koszulSign j (i + k) • t (actJI bJ aI) yJ -
      Superalgebra.koszulSign i k • t (actJI yJ aI) bJ at h2
  rw [hba, hya, map_neg, LinearMap.neg_apply, map_units_smul_left_props, smul_neg, smul_smul,
    Superalgebra.koszulSign_add_right, mul_right_comm, Superalgebra.koszulSign_mul_self, one_mul,
    map_neg, LinearMap.neg_apply, map_units_smul_left_props, smul_neg, smul_smul,
    Superalgebra.koszulSign_comm k i, Superalgebra.koszulSign_mul_self, one_smul,
    sub_neg_eq_add] at h2
  rw [h2] at h1
  have hsum : Superalgebra.koszulSign j k • t abI yJ +
      Superalgebra.koszulSign i k • t yI abJ = 0 := by
    calc Superalgebra.koszulSign j k • t abI yJ + Superalgebra.koszulSign i k • t yI abJ
      _ = t (LieSuperalgebra.bracket (Superalgebra.subGrading ℒ I) aI yI) bJ -
            ((-(Superalgebra.koszulSign j k • t abI yJ) +
                t (LieSuperalgebra.bracket (Superalgebra.subGrading ℒ I) aI yI) bJ) -
              Superalgebra.koszulSign i k • t yI abJ) := by abel
      _ = t (LieSuperalgebra.bracket (Superalgebra.subGrading ℒ I) aI yI) bJ -
            t (LieSuperalgebra.bracket (Superalgebra.subGrading ℒ I) aI yI) bJ := by rw [← h1]
      _ = 0 := sub_self _
  simpa only [smul_add, smul_zero, smul_smul, Superalgebra.koszulSign_mul_self, one_smul,
    mul_comm (Superalgebra.koszulSign j k), ← Superalgebra.koszulSign_add_left] using
    congrArg (fun z ↦ Superalgebra.koszulSign j k • z) hsum

end CommutatorSymmetry

section NonabelianTensorFiniteness
variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
variable {ℳ : ZMod 2 → Submodule R M} {𝒩 : ZMod 2 → Submodule R N}
variable [DirectSum.Decomposition ℳ] [DirectSum.Decomposition 𝒩]
variable [LieSuperalgebra R ℳ] [LieSuperalgebra R 𝒩]

/-- Canonical `R`-linear map `TensorProduct R M N →ₗ[R] NonabelianTensor actMN actNM` induced by
`tmul actMN actNM`. -/
noncomputable def tmulTensorLift (actMN : Action ℳ 𝒩) (actNM : Action 𝒩 ℳ) :
    TensorProduct R M N →ₗ[R] NonabelianTensor actMN actNM := TensorProduct.lift (tmul actMN actNM)
theorem tmulTensorLift_def (actMN : Action ℳ 𝒩) (actNM : Action 𝒩 ℳ) :
    tmulTensorLift actMN actNM = TensorProduct.lift (tmul actMN actNM) := rfl
@[simp, grind =] theorem tmulTensorLift_tmul (actMN : Action ℳ 𝒩) (actNM : Action 𝒩 ℳ)
    (m : M) (n : N) : tmulTensorLift actMN actNM (m ⊗ₜ[R] n) = tmul actMN actNM m n := rfl

/-- `tmulTensorLift actMN actNM` is surjective onto `NonabelianTensor actMN actNM`. -/
theorem tmulTensorLift_surjective (actMN : Action ℳ 𝒩) (actNM : Action 𝒩 ℳ) :
    Function.Surjective (tmulTensorLift actMN actNM) := by
  rw [← LinearMap.range_eq_top, eq_top_iff, ← nonabelianTensor_span_tmul actMN actNM,
    Submodule.span_le]
  rintro _ ⟨m, n, rfl⟩; exact ⟨m ⊗ₜ[R] n, rfl⟩

/-- Finitely generated Lie superalgebras (in particular finite-dimensional Lie superalgebras over a
field) have finitely generated / finite-dimensional non-abelian tensor products. -/
instance instFiniteDimensionalNonabelianTensor [Module.Finite R M] [Module.Finite R N]
    (actMN : Action ℳ 𝒩) (actNM : Action 𝒩 ℳ) : Module.Finite R (NonabelianTensor actMN actNM) :=
  Module.Finite.of_surjective (tmulTensorLift actMN actNM) (tmulTensorLift_surjective actMN actNM)

end NonabelianTensorFiniteness

/-- Over a field `F`, `finrank F (M ⊗ N) ≤ finrank F M * finrank F N`. -/
theorem finrank_nonabelianTensor_le_mul {F M N : Type*} [Field F] [AddCommGroup M] [Module F M]
    [AddCommGroup N] [Module F N] {ℳ : ZMod 2 → Submodule F M} {𝒩 : ZMod 2 → Submodule F N}
    [DirectSum.Decomposition ℳ] [DirectSum.Decomposition 𝒩] [LieSuperalgebra F ℳ]
    [LieSuperalgebra F 𝒩] [FiniteDimensional F M] [FiniteDimensional F N]
    (actMN : Action ℳ 𝒩) (actNM : Action 𝒩 ℳ) :
    Module.finrank F (NonabelianTensor actMN actNM) ≤ Module.finrank F M * Module.finrank F N := by
  have hrng := LinearMap.range_eq_top.mpr (tmulTensorLift_surjective actMN actNM)
  have hrn := LinearMap.finrank_range_add_finrank_ker (tmulTensorLift actMN actNM)
  rw [hrng, finrank_top, Module.finrank_tensorProduct] at hrn
  exact Nat.le.intro hrn

/-! ### 2. Trivial Mutual Actions and Module Tensor Products -/

section TensorProductAbelianLieSuperalgebra
variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
variable (ℳ : ZMod 2 → Submodule R M) (𝒩 : ZMod 2 → Submodule R N)
variable [DirectSum.Decomposition ℳ] [DirectSum.Decomposition 𝒩]

/-- Canonical abelian (zero-bracket) `LieSuperalgebra` structure on `TensorProduct R M N` equipped
with `tensorSuperGrading ℳ 𝒩`. -/
instance instLieSuperalgebraTensorProductAbelian : LieSuperalgebra R (tensorSuperGrading ℳ 𝒩) where
  bracket := 0
  bracket_mem_grading := fun {_ _ _ _} _ _ ↦ zero_mem _
  bracket_skew := fun {_ _ _ _} _ _ ↦ by simp
  bracket_jacobi := fun {_ _ _ _} _ _ _ ↦ by simp

@[simp, grind =] theorem tensorSuperGrading_bracket_apply (x y : TensorProduct R M N) :
    LieSuperalgebra.bracket (tensorSuperGrading ℳ 𝒩) x y = 0 := rfl

/-- `(TensorProduct R M N, tensorSuperGrading ℳ 𝒩)` is an abelian Lie superalgebra. -/
theorem isAbelian_tensorSuperGrading : IsAbelian (tensorSuperGrading ℳ 𝒩) := fun _ _ ↦ rfl

end TensorProductAbelianLieSuperalgebra

section TensorSuperGradingFunctor
variable {R M N M' N' : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] [AddCommGroup M'] [Module R M'] [AddCommGroup N'] [Module R N']
variable {ℳ : ZMod 2 → Submodule R M} {𝒩 : ZMod 2 → Submodule R N}
  {ℳ' : ZMod 2 → Submodule R M'} {𝒩' : ZMod 2 → Submodule R N'}
variable [DirectSum.Decomposition ℳ] [DirectSum.Decomposition 𝒩]
  [DirectSum.Decomposition ℳ'] [DirectSum.Decomposition 𝒩']
variable [LieSuperalgebra R ℳ] [LieSuperalgebra R 𝒩] [LieSuperalgebra R ℳ'] [LieSuperalgebra R 𝒩']

/-- Functorial Lie superalgebra homomorphism `(M ⊗_R N) → (M' ⊗_R N')` induced by `Hom`s. -/
def tensorSuperGradingHom (f : Hom ℳ ℳ') (g : Hom 𝒩 𝒩') :
    Hom (tensorSuperGrading ℳ 𝒩) (tensorSuperGrading ℳ' 𝒩') where
  toLinearMap := TensorProduct.map f.toLinearMap g.toLinearMap
  isHomogeneous_zero := TauCeti.LinearMap.isHomogeneous_def.mpr fun i z hz ↦ by
    rw [add_zero, Superalgebra.mem_iff_proj_eq_self]
    have hcomm : (Superalgebra.proj (tensorSuperGrading ℳ' 𝒩') i).comp
        (TensorProduct.map f.toLinearMap g.toLinearMap) =
        (TensorProduct.map f.toLinearMap g.toLinearMap).comp
          (Superalgebra.proj (tensorSuperGrading ℳ 𝒩) i) :=
      TensorProduct.ext' fun x y ↦ by
        simp only [LinearMap.comp_apply, TensorProduct.map_tmul, proj_tensorSuperGrading_tmul,
          map_add, Hom.toLinearMap_apply, f.proj_apply, g.proj_apply]
    simpa only [LinearMap.comp_apply, Superalgebra.proj_of_mem_same _ hz] using
      DFunLike.congr_fun hcomm z
  map_bracket' _ _ := by simp
@[simp, grind =] theorem tensorSuperGradingHom_tmul (f : Hom ℳ ℳ') (g : Hom 𝒩 𝒩') (m : M) (n : N) :
    tensorSuperGradingHom f g (m ⊗ₜ[R] n) = f m ⊗ₜ[R] g n := rfl

/-- Functorial Lie superalgebra isomorphism `(M ⊗_R N) ≃ (M' ⊗_R N')` induced by `Equiv`s. -/
def tensorSuperGradingEquiv (eM : Equiv ℳ ℳ') (eN : Equiv 𝒩 𝒩') :
    Equiv (tensorSuperGrading ℳ 𝒩) (tensorSuperGrading ℳ' 𝒩') :=
  let fwd := tensorSuperGradingHom eM.toHom eN.toHom
  let bwd := tensorSuperGradingHom eM.symm.toHom eN.symm.toHom
  ⟨LinearEquiv.ofLinearMap fwd.toLinearMap bwd.toLinearMap
    (TensorProduct.ext' fun m' n' ↦ by change fwd (bwd (m' ⊗ₜ[R] n')) = _; simp [fwd, bwd])
    (TensorProduct.ext' fun m n ↦ by change bwd (fwd (m ⊗ₜ[R] n)) = _; simp [fwd, bwd]),
   fwd.isHomogeneous_zero, fwd.map_bracket⟩
@[simp, grind =] theorem tensorSuperGradingEquiv_tmul (eM : Equiv ℳ ℳ') (eN : Equiv 𝒩 𝒩')
    (m : M) (n : N) : tensorSuperGradingEquiv eM eN (m ⊗ₜ[R] n) = eM m ⊗ₜ[R] eN n := rfl
@[simp, grind =] theorem tensorSuperGradingEquiv_symm_tmul (eM : Equiv ℳ ℳ') (eN : Equiv 𝒩 𝒩')
    (m' : M') (n' : N') :
    (tensorSuperGradingEquiv eM eN).symm (m' ⊗ₜ[R] n') = eM.symm m' ⊗ₜ[R] eN.symm n' := rfl

end TensorSuperGradingFunctor

section TrivialNonabelianTensor
variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
variable (ℳ : ZMod 2 → Submodule R M) (𝒩 : ZMod 2 → Submodule R N)
variable [DirectSum.Decomposition ℳ] [DirectSum.Decomposition 𝒩]
variable [LieSuperalgebra R ℳ] [LieSuperalgebra R 𝒩]

/-- Under trivial mutual actions, `tmul [m, m'] n = 0` for all `m, m' : M` and `n : N`. -/
@[simp, grind =] theorem tmul_bracket_left_trivial (m m' : M) (n : N) :
    tmul (trivialAction ℳ 𝒩) (trivialAction 𝒩 ℳ) (LieSuperalgebra.bracket ℳ m m') n = 0 := by
  have hhom : ∀ {i i' : ZMod 2} {a b : M}, a ∈ ℳ i → b ∈ ℳ i' →
      tmul (trivialAction ℳ 𝒩) (trivialAction 𝒩 ℳ) (LieSuperalgebra.bracket ℳ a b) n = 0 := by
    intro _ _ _ _ ha hb
    rw [tmul_bracket_left_of_mem (trivialAction ℳ 𝒩) (trivialAction 𝒩 ℳ) n ha hb]; simp
  rw [← Superalgebra.proj_zero_add_proj_one ℳ m, ← Superalgebra.proj_zero_add_proj_one ℳ m']
  simp only [map_add, LinearMap.add_apply]
  repeat rw [hhom (Superalgebra.proj_mem ℳ _ _) (Superalgebra.proj_mem ℳ _ _)]
  simp

/-- Under trivial mutual actions, `tmul m [n, n'] = 0` for all `m : M` and `n, n' : N`. -/
@[simp, grind =] theorem tmul_bracket_right_trivial (m : M) (n n' : N) :
    tmul (trivialAction ℳ 𝒩) (trivialAction 𝒩 ℳ) m (LieSuperalgebra.bracket 𝒩 n n') = 0 := by
  have hhom : ∀ {i j j' : ZMod 2} {x : M} {a b : N}, x ∈ ℳ i → a ∈ 𝒩 j → b ∈ 𝒩 j' →
      tmul (trivialAction ℳ 𝒩) (trivialAction 𝒩 ℳ) x (LieSuperalgebra.bracket 𝒩 a b) = 0 := by
    intro _ _ _ _ _ _ hx ha hb
    rw [tmul_bracket_right_of_mem (trivialAction ℳ 𝒩) (trivialAction 𝒩 ℳ) hx ha hb]; simp
  rw [← Superalgebra.proj_zero_add_proj_one ℳ m, ← Superalgebra.proj_zero_add_proj_one 𝒩 n,
    ← Superalgebra.proj_zero_add_proj_one 𝒩 n']
  simp only [map_add, LinearMap.add_apply]
  repeat rw [hhom (Superalgebra.proj_mem ℳ _ _) (Superalgebra.proj_mem 𝒩 _ _)
    (Superalgebra.proj_mem 𝒩 _ _)]
  simp

/-- Bilinear pairing `M →ₗ[R] N →ₗ[R] TensorProduct R M^{ab} N^{ab}` sending
`(m, n) ↦ mkAbelianization m ⊗ₜ mkAbelianization n`. -/
def trivialAbelianizationPairing :
    M →ₗ[R] N →ₗ[R] TensorProduct R (Group.Abelianization ℳ) (Group.Abelianization 𝒩) :=
  LinearMap.mk₂ R (fun m n ↦ mkAbelianization ℳ m ⊗ₜ[R] mkAbelianization 𝒩 n)
    (fun _ _ _ ↦ by rw [map_add, TensorProduct.add_tmul])
    (fun _ _ _ ↦ by rw [map_smul, TensorProduct.smul_tmul'])
    (fun _ _ _ ↦ by rw [map_add, TensorProduct.tmul_add])
    (fun _ _ _ ↦ by rw [map_smul, TensorProduct.tmul_smul])

@[simp, grind =] theorem trivialAbelianizationPairing_apply (m : M) (n : N) :
    trivialAbelianizationPairing ℳ 𝒩 m n = mkAbelianization ℳ m ⊗ₜ[R] mkAbelianization 𝒩 n := rfl

/-- `trivialAbelianizationPairing ℳ 𝒩` is a Lie superpairing for trivial mutual actions. -/
theorem isLieSuperpairing_trivialAbelianization :
    IsLieSuperpairing (trivialAction ℳ 𝒩) (trivialAction 𝒩 ℳ)
      (tensorSuperGrading (abelianizationGrading ℳ) (abelianizationGrading 𝒩))
      (trivialAbelianizationPairing ℳ 𝒩) :=
  ⟨fun {_ _ _ _} hm hn ↦ tmul_mem_tensorSuperGrading (abelianizationGrading ℳ)
      (abelianizationGrading 𝒩) ((mkAbelianization ℳ).map_mem hm) ((mkAbelianization 𝒩).map_mem hn),
   fun {_ _ _ _} _ _ _ ↦ by simp [isAbelian_abelianization ℳ _ _],
   fun {_ _ _ _ _ _} _ _ _ ↦ by simp [isAbelian_abelianization 𝒩 _ _],
   fun {_ _ _ _} _ _ _ _ ↦ by simp⟩

/-- Canonical Lie superalgebra isomorphism `M ⊗ N ≃ M^{ab} ⊗_{mod} N^{ab}` when `(M, ℳ)` and
`(N, 𝒩)` act trivially on each other. -/
noncomputable def trivialNonabelianTensorEquiv :
    Equiv (nonabelianTensorGrading (trivialAction ℳ 𝒩) (trivialAction 𝒩 ℳ))
      (tensorSuperGrading (abelianizationGrading ℳ) (abelianizationGrading 𝒩)) :=
  let fwd := nonabelianTensorLift (isLieSuperpairing_trivialAbelianization ℳ 𝒩)
  let t := tmul (trivialAction ℳ 𝒩) (trivialAction 𝒩 ℳ)
  have hkerN : ∀ m : M, LieSuperalgebra.derivedSubmodule 𝒩 ≤ LinearMap.ker (t m) := fun m ↦ by
    rw [LieSuperalgebra.derivedSubmodule_le_iff]; intro n n'
    exact LinearMap.mem_ker.mpr (tmul_bracket_right_trivial ℳ 𝒩 m n n')
  let liftRight : M →ₗ[R] Group.Abelianization 𝒩 →ₗ[R]
      NonabelianTensor (trivialAction ℳ 𝒩) (trivialAction 𝒩 ℳ) :=
    { toFun := fun m ↦ (LieSuperalgebra.derivedSubmodule 𝒩).liftQ (t m) (hkerN m)
      map_add' := fun m₁ m₂ ↦ LinearMap.ext <| Quotient.ind fun n ↦ by
        change t (m₁ + m₂) n = t m₁ n + t m₂ n; rw [map_add, LinearMap.add_apply]
      map_smul' := fun r m ↦ LinearMap.ext <| Quotient.ind fun n ↦ by
        change t (r • m) n = r • t m n; rw [map_smul, LinearMap.smul_apply] }
  have hkerM : LieSuperalgebra.derivedSubmodule ℳ ≤ LinearMap.ker liftRight := by
    rw [LieSuperalgebra.derivedSubmodule_le_iff]; intro m m'
    rw [LinearMap.mem_ker]; refine LinearMap.ext <| Quotient.ind fun n ↦ ?_
    change t (LieSuperalgebra.bracket ℳ m m') n = 0; exact tmul_bracket_left_trivial ℳ 𝒩 m m' n
  let bwdLin := TensorProduct.lift ((LieSuperalgebra.derivedSubmodule ℳ).liftQ liftRight hkerM)
  ⟨LinearEquiv.ofLinearMap fwd.toLinearMap bwdLin
    (TensorProduct.ext' <| Quotient.ind fun m ↦ Quotient.ind fun n ↦ by
      change fwd (t m n) = mkAbelianization ℳ m ⊗ₜ[R] mkAbelianization 𝒩 n
      exact nonabelianTensorLift_tmul (isLieSuperpairing_trivialAbelianization ℳ 𝒩) m n)
    (nonabelianTensor_linearMap_ext fun m n ↦ by
      change bwdLin (fwd (t m n)) = t m n
      have hfwd : fwd (t m n) = mkAbelianization ℳ m ⊗ₜ[R] mkAbelianization 𝒩 n :=
        nonabelianTensorLift_tmul (isLieSuperpairing_trivialAbelianization ℳ 𝒩) m n
      rw [hfwd]; rfl),
   fwd.isHomogeneous_zero, fwd.map_bracket⟩

@[simp, grind =] theorem trivialNonabelianTensorEquiv_tmul (m : M) (n : N) :
    trivialNonabelianTensorEquiv ℳ 𝒩 (tmul (trivialAction ℳ 𝒩) (trivialAction 𝒩 ℳ) m n) =
      mkAbelianization ℳ m ⊗ₜ[R] mkAbelianization 𝒩 n :=
  nonabelianTensorLift_tmul (isLieSuperpairing_trivialAbelianization ℳ 𝒩) m n
@[grind =] theorem trivialNonabelianTensorEquiv_symm_tmul (m : M) (n : N) :
    (trivialNonabelianTensorEquiv ℳ 𝒩).symm (mkAbelianization ℳ m ⊗ₜ[R] mkAbelianization 𝒩 n) =
      tmul (trivialAction ℳ 𝒩) (trivialAction 𝒩 ℳ) m n := rfl

/-- Under trivial mutual actions, `NonabelianTensor (trivialAction ℳ 𝒩) (trivialAction 𝒩 ℳ)` is
abelian. -/
theorem isAbelian_nonabelianTensor_trivial :
    IsAbelian (nonabelianTensorGrading (trivialAction ℳ 𝒩) (trivialAction 𝒩 ℳ)) :=
  (trivialNonabelianTensorEquiv ℳ 𝒩).isAbelian_iff.mpr
    (isAbelian_tensorSuperGrading (abelianizationGrading ℳ) (abelianizationGrading 𝒩))
@[simp, grind =] theorem bracket_nonabelianTensor_trivial
    (u v : NonabelianTensor (trivialAction ℳ 𝒩) (trivialAction 𝒩 ℳ)) :
    LieSuperalgebra.bracket (nonabelianTensorGrading (trivialAction ℳ 𝒩) (trivialAction 𝒩 ℳ)) u v =
      0 := isAbelian_nonabelianTensor_trivial ℳ 𝒩 u v

end TrivialNonabelianTensor

section AbelianNonabelianTensor
variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
variable {ℳ : ZMod 2 → Submodule R M} {𝒩 : ZMod 2 → Submodule R N}
variable [DirectSum.Decomposition ℳ] [DirectSum.Decomposition 𝒩]
variable [LieSuperalgebra R ℳ] [LieSuperalgebra R 𝒩]

/-- For abelian Lie superalgebras acting trivially on each other, `TensorProduct.mk R M N` is a Lie
superpairing. -/
theorem isLieSuperpairing_abelianMk (hM : IsAbelian ℳ) (hN : IsAbelian 𝒩) :
    IsLieSuperpairing (trivialAction ℳ 𝒩) (trivialAction 𝒩 ℳ)
      (tensorSuperGrading ℳ 𝒩) (TensorProduct.mk R M N) :=
  ⟨fun {_ _ _ _} hm hn ↦ tmul_mem_tensorSuperGrading ℳ 𝒩 hm hn,
   fun {_ _ m m'} _ _ _ ↦ by simp [hM m m'], fun {_ _ _ _ n n'} _ _ _ ↦ by simp [hN n n'],
   fun {_ _ _ _} _ _ _ _ ↦ by simp⟩

/-- Canonical Lie superalgebra isomorphism `M ⊗ N ≃ M ⊗_{mod} N` when `(M, ℳ)` and `(N, 𝒩)` are
abelian and act trivially on each other. -/
noncomputable def abelianNonabelianTensorEquiv (hM : IsAbelian ℳ) (hN : IsAbelian 𝒩) :
    Equiv (nonabelianTensorGrading (trivialAction ℳ 𝒩) (trivialAction 𝒩 ℳ))
      (tensorSuperGrading ℳ 𝒩) :=
  let fwd := nonabelianTensorLift (isLieSuperpairing_abelianMk hM hN)
  let bwdLin := TensorProduct.lift (tmul (trivialAction ℳ 𝒩) (trivialAction 𝒩 ℳ))
  ⟨LinearEquiv.ofLinearMap fwd.toLinearMap bwdLin
    (TensorProduct.ext' fun m n ↦
      nonabelianTensorLift_tmul (isLieSuperpairing_abelianMk hM hN) m n)
    (nonabelianTensor_linearMap_ext fun m n ↦ by
      change bwdLin (fwd (tmul (trivialAction ℳ 𝒩) (trivialAction 𝒩 ℳ) m n)) = _
      have hfwd : fwd (tmul (trivialAction ℳ 𝒩) (trivialAction 𝒩 ℳ) m n) = m ⊗ₜ[R] n :=
        nonabelianTensorLift_tmul (isLieSuperpairing_abelianMk hM hN) m n
      rw [hfwd]; rfl),
   fwd.isHomogeneous_zero, fwd.map_bracket⟩

@[simp, grind =] theorem abelianNonabelianTensorEquiv_tmul (hM : IsAbelian ℳ) (hN : IsAbelian 𝒩)
    (m : M) (n : N) :
    abelianNonabelianTensorEquiv hM hN (tmul (trivialAction ℳ 𝒩) (trivialAction 𝒩 ℳ) m n) =
      m ⊗ₜ[R] n := nonabelianTensorLift_tmul (isLieSuperpairing_abelianMk hM hN) m n
@[simp, grind =] theorem abelianNonabelianTensorEquiv_symm_tmul
    (hM : IsAbelian ℳ) (hN : IsAbelian 𝒩) (m : M) (n : N) :
    (abelianNonabelianTensorEquiv hM hN).symm (m ⊗ₜ[R] n) =
      tmul (trivialAction ℳ 𝒩) (trivialAction 𝒩 ℳ) m n := rfl

/-- For an abelian Lie superalgebra `(M, ℳ)`, the adjoint action equals the trivial action. -/
theorem adjointAction_eq_trivialAction_of_isAbelian (hM : IsAbelian ℳ) :
    adjointAction ℳ = trivialAction ℳ ℳ :=
  Action.ext <| LinearMap.ext fun m ↦ LinearMap.ext fun m' ↦ hM m m'

/-- Canonical Lie superalgebra isomorphism `M ⊗ M ≃ M ⊗_{mod} M` for an abelian Lie superalgebra. -/
noncomputable def abelianNonabelianTensorSquareEquiv (hM : IsAbelian ℳ) :
    Equiv (nonabelianTensorGrading (adjointAction ℳ) (adjointAction ℳ)) (tensorSuperGrading ℳ ℳ) :=
  (nonabelianTensorEquiv (Equiv.refl ℳ) (Equiv.refl ℳ)
    (actMN := adjointAction ℳ) (actNM := adjointAction ℳ)
    (actMN' := trivialAction ℳ ℳ) (actNM' := trivialAction ℳ ℳ)
    (fun m n ↦ by simp [hM m n]) (fun n m ↦ by simp [hM n m])).trans
    (abelianNonabelianTensorEquiv hM hM)
@[simp, grind =] theorem abelianNonabelianTensorSquareEquiv_tmul (hM : IsAbelian ℳ) (m m' : M) :
    abelianNonabelianTensorSquareEquiv hM (tmul (adjointAction ℳ) (adjointAction ℳ) m m') =
      m ⊗ₜ[R] m' := by simp [abelianNonabelianTensorSquareEquiv]

end AbelianNonabelianTensor

section TrivialNonabelianTensorDimension
variable {F M N : Type*} [Field F] [AddCommGroup M] [Module F M] [AddCommGroup N] [Module F N]
variable (ℳ : ZMod 2 → Submodule F M) (𝒩 : ZMod 2 → Submodule F N)
variable [DirectSum.Decomposition ℳ] [DirectSum.Decomposition 𝒩]

/-- Superdimension `(m₁ * m₂ + n₁ * n₂ | m₁ * n₂ + n₁ * m₂)` of `tensorSuperGrading ℳ 𝒩`. -/
theorem hasSuperdim_tensorSuperGrading [FiniteDimensional F M] [FiniteDimensional F N]
    {m₁ n₁ m₂ n₂ : ℕ} (hM : HasSuperdim F ℳ m₁ n₁) (hN : HasSuperdim F 𝒩 m₂ n₂) :
    HasSuperdim F (tensorSuperGrading ℳ 𝒩) (m₁ * m₂ + n₁ * n₂) (m₁ * n₂ + n₁ * m₂) :=
  ⟨finrank_tensorSuperGrading_zero ℳ 𝒩 hM.1 hM.2 hN.1 hN.2,
   finrank_tensorSuperGrading_one ℳ 𝒩 hM.1 hM.2 hN.1 hN.2⟩

variable [LieSuperalgebra F ℳ] [LieSuperalgebra F 𝒩]

/-- Superdimension of `M ⊗ N` under trivial mutual actions in terms of `M^{ab}` and `N^{ab}`. -/
theorem hasSuperdim_trivialNonabelianTensor [FiniteDimensional F M] [FiniteDimensional F N]
    {m₁ n₁ m₂ n₂ : ℕ} (hM : HasSuperdim F (abelianizationGrading ℳ) m₁ n₁)
    (hN : HasSuperdim F (abelianizationGrading 𝒩) m₂ n₂) :
    HasSuperdim F (nonabelianTensorGrading (trivialAction ℳ 𝒩) (trivialAction 𝒩 ℳ))
      (m₁ * m₂ + n₁ * n₂) (m₁ * n₂ + n₁ * m₂) :=
  (trivialNonabelianTensorEquiv ℳ 𝒩).hasSuperdim_iff.mpr
    (hasSuperdim_tensorSuperGrading (abelianizationGrading ℳ) (abelianizationGrading 𝒩) hM hN)

/-- Dimension formula `finrank (M ⊗ N) = finrank M^{ab} * finrank N^{ab}` for trivial actions. -/
theorem finrank_trivialNonabelianTensor :
    Module.finrank F (NonabelianTensor (trivialAction ℳ 𝒩) (trivialAction 𝒩 ℳ)) =
      Module.finrank F (Group.Abelianization ℳ) * Module.finrank F (Group.Abelianization 𝒩) := by
  rw [(trivialNonabelianTensorEquiv ℳ 𝒩).toLinearEquiv.finrank_eq, Module.finrank_tensorProduct]

/-- Superdimension of `M ⊗ N` for abelian Lie superalgebras under trivial mutual actions. -/
theorem hasSuperdim_abelianNonabelianTensor [FiniteDimensional F M] [FiniteDimensional F N]
    {m₁ n₁ m₂ n₂ : ℕ} (hAbM : IsAbelian ℳ) (hAbN : IsAbelian 𝒩)
    (hM : HasSuperdim F ℳ m₁ n₁) (hN : HasSuperdim F 𝒩 m₂ n₂) :
    HasSuperdim F (nonabelianTensorGrading (trivialAction ℳ 𝒩) (trivialAction 𝒩 ℳ))
      (m₁ * m₂ + n₁ * n₂) (m₁ * n₂ + n₁ * m₂) :=
  (abelianNonabelianTensorEquiv hAbM hAbN).hasSuperdim_iff.mpr
    (hasSuperdim_tensorSuperGrading ℳ 𝒩 hM hN)

/-- Dimension formula `finrank (M ⊗ N) = finrank M * finrank N` for abelian Lie superalgebras. -/
theorem finrank_abelianNonabelianTensor
    (hAbM : IsAbelian ℳ) (hAbN : IsAbelian 𝒩) :
    Module.finrank F (NonabelianTensor (trivialAction ℳ 𝒩) (trivialAction 𝒩 ℳ)) =
      Module.finrank F M * Module.finrank F N := by
  rw [(abelianNonabelianTensorEquiv hAbM hAbN).toLinearEquiv.finrank_eq,
    Module.finrank_tensorProduct]

/-- Superdimension `(m^2 + n^2 | 2 * m * n)` of `M ⊗ M` for an `(m | n)`-dimensional abelian `M`. -/
theorem hasSuperdim_abelianNonabelianTensorSquare [FiniteDimensional F M] {m n : ℕ}
    (hAbM : IsAbelian ℳ) (hM : HasSuperdim F ℳ m n) :
    HasSuperdim F (nonabelianTensorGrading (adjointAction ℳ) (adjointAction ℳ))
      (m * m + n * n) (2 * m * n) := by
  have h := (abelianNonabelianTensorSquareEquiv hAbM).hasSuperdim_iff.mpr
    (hasSuperdim_tensorSuperGrading ℳ ℳ hM hM)
  have hmul : m * n + n * m = 2 * m * n := by ring
  rwa [hmul] at h

/-- Dimension formula `finrank (M ⊗ M) = finrank M * finrank M` for an abelian Lie superalgebra. -/
theorem finrank_abelianNonabelianTensorSquare (hAbM : IsAbelian ℳ) :
    Module.finrank F (NonabelianTensor (adjointAction ℳ) (adjointAction ℳ)) =
      Module.finrank F M * Module.finrank F M := by
  rw [(abelianNonabelianTensorSquareEquiv hAbM).toLinearEquiv.finrank_eq,
    Module.finrank_tensorProduct]

end TrivialNonabelianTensorDimension

/-! ### 3. Exact Sequence for `N ≤ [L, L] ⊓ Z(L)` and Quotient Dimension Bounds -/

section CentralDerivedIdealExactSequence
variable {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]
variable (ℒ : ZMod 2 → Submodule R L) [DirectSum.Decomposition ℒ] [LieSuperalgebra R ℒ]

/-- Inclusion Lie superalgebra homomorphism `N ↪ L` of a graded ideal `N` of `(L, ℒ)`. -/
def subInclusionHom {N : Submodule R L} (hN : IsGradedIdeal ℒ N) :
    let _ := idealDecomposition ℒ hN; let _ := idealLieSuperalgebra ℒ hN
    Hom (Superalgebra.subGrading ℒ N) ℒ :=
  let _ := idealDecomposition ℒ hN; let _ := idealLieSuperalgebra ℒ hN
  ⟨N.subtype, TauCeti.LinearMap.isHomogeneous_def.mpr fun _ _ hx ↦ by
      rw [add_zero]; exact Superalgebra.mem_subGrading_iff.mp hx, fun _ _ ↦ rfl⟩
@[simp] theorem subInclusionHom_apply {N : Submodule R L} (hN : IsGradedIdeal ℒ N) (n : ↥N) :
    let _ := idealDecomposition ℒ hN; let _ := idealLieSuperalgebra ℒ hN
    subInclusionHom ℒ hN n = (n : L) := rfl

/-- Canonical Lie superalgebra isomorphism `↥(⊤ : Submodule R L) ≃ L`. -/
def topSubEquiv :
    let _ := idealDecomposition ℒ (isGradedIdeal_top ℒ)
    let _ := idealLieSuperalgebra ℒ (isGradedIdeal_top ℒ)
    Equiv (Superalgebra.subGrading ℒ (⊤ : Submodule R L)) ℒ :=
  let _ := idealDecomposition ℒ (isGradedIdeal_top ℒ)
  let _ := idealLieSuperalgebra ℒ (isGradedIdeal_top ℒ)
  ⟨Submodule.topEquiv, TauCeti.LinearMap.isHomogeneous_def.mpr fun _ _ hx ↦ by
      rw [add_zero]; exact Superalgebra.mem_subGrading_iff.mp hx, fun _ _ ↦ rfl⟩
@[simp] theorem topSubEquiv_apply (x : ↥(⊤ : Submodule R L)) :
    let _ := idealDecomposition ℒ (isGradedIdeal_top ℒ)
    let _ := idealLieSuperalgebra ℒ (isGradedIdeal_top ℒ)
    topSubEquiv ℒ x = (x : L) := rfl
theorem topSubEquiv_symm_apply (x : L) :
    let _ := idealDecomposition ℒ (isGradedIdeal_top ℒ)
    let _ := idealLieSuperalgebra ℒ (isGradedIdeal_top ℒ)
    (topSubEquiv ℒ).symm x = ⟨x, trivial⟩ := rfl

/-- Left ideal-inclusion homomorphism `N ⊗ L → L ⊗ L` sending `n ⊗ x ↦ (n : L) ⊗ (x : L)`. -/
noncomputable def inclLeftTensorHom {N : Submodule R L} (hN : IsGradedIdeal ℒ N) :
    let _ := idealDecomposition ℒ hN; let _ := idealDecomposition ℒ (isGradedIdeal_top ℒ)
    let _ := idealLieSuperalgebra ℒ hN; let _ := idealLieSuperalgebra ℒ (isGradedIdeal_top ℒ)
    Hom (nonabelianTensorGrading (idealAction ℒ hN (isGradedIdeal_top ℒ))
          (idealAction ℒ (isGradedIdeal_top ℒ) hN))
      (nonabelianTensorGrading (adjointAction ℒ) (adjointAction ℒ)) :=
  let _ := idealDecomposition ℒ hN; let _ := idealDecomposition ℒ (isGradedIdeal_top ℒ)
  let _ := idealLieSuperalgebra ℒ hN; let _ := idealLieSuperalgebra ℒ (isGradedIdeal_top ℒ)
  nonabelianTensorMap (subInclusionHom ℒ hN) (topSubEquiv ℒ).toHom (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
@[simp] theorem inclLeftTensorHom_tmul {N : Submodule R L} (hN : IsGradedIdeal ℒ N)
    (n : ↥N) (x : ↥(⊤ : Submodule R L)) :
    let _ := idealDecomposition ℒ hN; let _ := idealDecomposition ℒ (isGradedIdeal_top ℒ)
    let _ := idealLieSuperalgebra ℒ hN; let _ := idealLieSuperalgebra ℒ (isGradedIdeal_top ℒ)
    inclLeftTensorHom ℒ hN (tmul (idealAction ℒ hN (isGradedIdeal_top ℒ))
      (idealAction ℒ (isGradedIdeal_top ℒ) hN) n x) =
      tmul (adjointAction ℒ) (adjointAction ℒ) (n : L) (x : L) := by
  let _ := idealDecomposition ℒ hN; let _ := idealDecomposition ℒ (isGradedIdeal_top ℒ)
  let _ := idealLieSuperalgebra ℒ hN; let _ := idealLieSuperalgebra ℒ (isGradedIdeal_top ℒ)
  dsimp only; exact nonabelianTensorMap_tmul (subInclusionHom ℒ hN) (topSubEquiv ℒ).toHom
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) n x

/-- Right ideal-inclusion homomorphism `L ⊗ N → L ⊗ L` sending `x ⊗ n ↦ (x : L) ⊗ (n : L)`. -/
noncomputable def inclRightTensorHom {N : Submodule R L} (hN : IsGradedIdeal ℒ N) :
    let _ := idealDecomposition ℒ hN; let _ := idealDecomposition ℒ (isGradedIdeal_top ℒ)
    let _ := idealLieSuperalgebra ℒ hN; let _ := idealLieSuperalgebra ℒ (isGradedIdeal_top ℒ)
    Hom (nonabelianTensorGrading (idealAction ℒ (isGradedIdeal_top ℒ) hN)
          (idealAction ℒ hN (isGradedIdeal_top ℒ)))
      (nonabelianTensorGrading (adjointAction ℒ) (adjointAction ℒ)) :=
  let _ := idealDecomposition ℒ hN; let _ := idealDecomposition ℒ (isGradedIdeal_top ℒ)
  let _ := idealLieSuperalgebra ℒ hN; let _ := idealLieSuperalgebra ℒ (isGradedIdeal_top ℒ)
  nonabelianTensorMap (topSubEquiv ℒ).toHom (subInclusionHom ℒ hN) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
@[simp] theorem inclRightTensorHom_tmul {N : Submodule R L} (hN : IsGradedIdeal ℒ N)
    (x : ↥(⊤ : Submodule R L)) (n : ↥N) :
    let _ := idealDecomposition ℒ hN; let _ := idealDecomposition ℒ (isGradedIdeal_top ℒ)
    let _ := idealLieSuperalgebra ℒ hN; let _ := idealLieSuperalgebra ℒ (isGradedIdeal_top ℒ)
    inclRightTensorHom ℒ hN (tmul (idealAction ℒ (isGradedIdeal_top ℒ) hN)
      (idealAction ℒ hN (isGradedIdeal_top ℒ)) x n) =
      tmul (adjointAction ℒ) (adjointAction ℒ) (x : L) (n : L) := by
  let _ := idealDecomposition ℒ hN; let _ := idealDecomposition ℒ (isGradedIdeal_top ℒ)
  let _ := idealLieSuperalgebra ℒ hN; let _ := idealLieSuperalgebra ℒ (isGradedIdeal_top ℒ)
  dsimp only; exact nonabelianTensorMap_tmul (topSubEquiv ℒ).toHom (subInclusionHom ℒ hN)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) x n

/-- Canonical quotient homomorphism `L ⊗ L → (L ⧸ N) ⊗ (L ⧸ N)` for a graded ideal `N`. -/
noncomputable def quotTensorHom {N : Submodule R L} (hN : IsGradedIdeal ℒ N) :
    let _ := decompositionQuotGrading ℒ (IsGradedIdeal.isGradedSubmodule ℒ hN)
    let _ := quotLieSuperalgebra ℒ hN
    Hom (nonabelianTensorGrading (adjointAction ℒ) (adjointAction ℒ))
      (nonabelianTensorGrading (adjointAction (quotGrading ℒ N))
        (adjointAction (quotGrading ℒ N))) :=
  let _ := decompositionQuotGrading ℒ (IsGradedIdeal.isGradedSubmodule ℒ hN)
  let _ := quotLieSuperalgebra ℒ hN
  nonabelianTensorMap (mkQHom ℒ hN) (mkQHom ℒ hN)
    (fun x y ↦ (mkQHom ℒ hN).map_bracket x y) (fun y x ↦ (mkQHom ℒ hN).map_bracket y x)
@[simp] theorem quotTensorHom_tmul {N : Submodule R L} (hN : IsGradedIdeal ℒ N) (x y : L) :
    let _ := decompositionQuotGrading ℒ (IsGradedIdeal.isGradedSubmodule ℒ hN)
    let _ := quotLieSuperalgebra ℒ hN
    quotTensorHom ℒ hN (tmul (adjointAction ℒ) (adjointAction ℒ) x y) =
      tmul (adjointAction (quotGrading ℒ N)) (adjointAction (quotGrading ℒ N))
        (mkQHom ℒ hN x) (mkQHom ℒ hN y) := by
  let _ := decompositionQuotGrading ℒ (IsGradedIdeal.isGradedSubmodule ℒ hN)
  let _ := quotLieSuperalgebra ℒ hN
  dsimp only; exact nonabelianTensorMap_tmul (mkQHom ℒ hN) (mkQHom ℒ hN)
    (fun a b ↦ (mkQHom ℒ hN).map_bracket a b) (fun b a ↦ (mkQHom ℒ hN).map_bracket b a) x y

/-- `quotTensorHom ℒ hN` is surjective for every graded ideal `N` of `(L, ℒ)`. -/
theorem quotTensorHom_surjective {N : Submodule R L} (hN : IsGradedIdeal ℒ N) :
    let _ := decompositionQuotGrading ℒ (IsGradedIdeal.isGradedSubmodule ℒ hN)
    let _ := quotLieSuperalgebra ℒ hN
    Function.Surjective (quotTensorHom ℒ hN) :=
  let _ := decompositionQuotGrading ℒ (IsGradedIdeal.isGradedSubmodule ℒ hN)
  let _ := quotLieSuperalgebra ℒ hN
  nonabelianTensorMap_surjective
    (fun x y ↦ (mkQHom ℒ hN).map_bracket x y) (fun y x ↦ (mkQHom ℒ hN).map_bracket y x)
    (mkQHom_surjective ℒ hN) (mkQHom_surjective ℒ hN)

/-- Every generator `(n : L) ⊗ x` with `n ∈ N` belongs to `(inclLeftTensorHom ℒ hN).range`. -/
theorem tmul_mem_inclLeftTensorHom_range {N : Submodule R L} (hN : IsGradedIdeal ℒ N)
    {n : L} (hn : n ∈ N) (x : L) :
    let _ := idealDecomposition ℒ hN; let _ := idealDecomposition ℒ (isGradedIdeal_top ℒ)
    let _ := idealLieSuperalgebra ℒ hN; let _ := idealLieSuperalgebra ℒ (isGradedIdeal_top ℒ)
    tmul (adjointAction ℒ) (adjointAction ℒ) n x ∈ (inclLeftTensorHom ℒ hN).range :=
  let _ := idealDecomposition ℒ hN; let _ := idealDecomposition ℒ (isGradedIdeal_top ℒ)
  let _ := idealLieSuperalgebra ℒ hN; let _ := idealLieSuperalgebra ℒ (isGradedIdeal_top ℒ)
  ⟨tmul (idealAction ℒ hN (isGradedIdeal_top ℒ)) (idealAction ℒ (isGradedIdeal_top ℒ) hN)
    ⟨n, hn⟩ ⟨x, trivial⟩, inclLeftTensorHom_tmul ℒ hN ⟨n, hn⟩ ⟨x, trivial⟩⟩

/-- Every generator `x ⊗ (n : L)` with `n ∈ N` belongs to `(inclRightTensorHom ℒ hN).range`. -/
theorem tmul_mem_inclRightTensorHom_range {N : Submodule R L} (hN : IsGradedIdeal ℒ N)
    (x : L) {n : L} (hn : n ∈ N) :
    let _ := idealDecomposition ℒ hN; let _ := idealDecomposition ℒ (isGradedIdeal_top ℒ)
    let _ := idealLieSuperalgebra ℒ hN; let _ := idealLieSuperalgebra ℒ (isGradedIdeal_top ℒ)
    tmul (adjointAction ℒ) (adjointAction ℒ) x n ∈ (inclRightTensorHom ℒ hN).range :=
  let _ := idealDecomposition ℒ hN; let _ := idealDecomposition ℒ (isGradedIdeal_top ℒ)
  let _ := idealLieSuperalgebra ℒ hN; let _ := idealLieSuperalgebra ℒ (isGradedIdeal_top ℒ)
  ⟨tmul (idealAction ℒ (isGradedIdeal_top ℒ) hN) (idealAction ℒ hN (isGradedIdeal_top ℒ))
    ⟨x, trivial⟩ ⟨n, hn⟩, inclRightTensorHom_tmul ℒ hN ⟨x, trivial⟩ ⟨n, hn⟩⟩

/-- When `N ≤ Z(L)`, the ideal action of `N` on `⊤` is the trivial action. -/
theorem idealAction_top_right_eq_trivial {N : Submodule R L} (hN : IsGradedIdeal ℒ N)
    (hNZ : N ≤ LieSuperalgebra.centerSubmodule ℒ) :
    let _ := idealDecomposition ℒ hN; let _ := idealDecomposition ℒ (isGradedIdeal_top ℒ)
    let _ := idealLieSuperalgebra ℒ hN; let _ := idealLieSuperalgebra ℒ (isGradedIdeal_top ℒ)
    idealAction ℒ hN (isGradedIdeal_top ℒ) =
      trivialAction (Superalgebra.subGrading ℒ N) (Superalgebra.subGrading ℒ ⊤) := by
  let _ := idealDecomposition ℒ hN; let _ := idealDecomposition ℒ (isGradedIdeal_top ℒ)
  let _ := idealLieSuperalgebra ℒ hN; let _ := idealLieSuperalgebra ℒ (isGradedIdeal_top ℒ)
  refine Action.ext <| LinearMap.ext fun n ↦ LinearMap.ext fun x ↦ Subtype.ext ?_
  exact (LieSuperalgebra.mem_centerSubmodule_iff ℒ).mp (hNZ n.2) x.1

/-- When `N ≤ Z(L)`, the ideal action of `⊤` on `N` is the trivial action. -/
theorem idealAction_top_left_eq_trivial {N : Submodule R L} (hN : IsGradedIdeal ℒ N)
    (hNZ : N ≤ LieSuperalgebra.centerSubmodule ℒ) :
    let _ := idealDecomposition ℒ hN; let _ := idealDecomposition ℒ (isGradedIdeal_top ℒ)
    let _ := idealLieSuperalgebra ℒ hN; let _ := idealLieSuperalgebra ℒ (isGradedIdeal_top ℒ)
    idealAction ℒ (isGradedIdeal_top ℒ) hN =
      trivialAction (Superalgebra.subGrading ℒ ⊤) (Superalgebra.subGrading ℒ N) := by
  let _ := idealDecomposition ℒ hN; let _ := idealDecomposition ℒ (isGradedIdeal_top ℒ)
  let _ := idealLieSuperalgebra ℒ hN; let _ := idealLieSuperalgebra ℒ (isGradedIdeal_top ℒ)
  refine Action.ext <| LinearMap.ext fun x ↦ LinearMap.ext fun n ↦ Subtype.ext ?_
  exact bracket_eq_zero_of_mem_center_right ℒ x.1 (hNZ n.2)

/-- Every central graded ideal `N ≤ Z(L)` is an abelian Lie superalgebra under `subGrading ℒ N`. -/
theorem isAbelian_subGrading_of_le_center {N : Submodule R L} (hN : IsGradedIdeal ℒ N)
    (hNZ : N ≤ LieSuperalgebra.centerSubmodule ℒ) :
    let _ := idealDecomposition ℒ hN; let _ := idealLieSuperalgebra ℒ hN
    IsAbelian (Superalgebra.subGrading ℒ N) :=
  let _ := idealDecomposition ℒ hN; let _ := idealLieSuperalgebra ℒ hN
  fun x y ↦ Subtype.ext ((LieSuperalgebra.mem_centerSubmodule_iff ℒ).mp (hNZ x.2) y.1)

/-- For a central graded ideal `N ≤ Z(L)`, `N ⊗ L` is canonically isomorphic to
`N ⊗_{mod} L^{ab}`. -/
noncomputable def centralIdealLeftTensorEquiv {N : Submodule R L} (hN : IsGradedIdeal ℒ N)
    (hNZ : N ≤ LieSuperalgebra.centerSubmodule ℒ) :
    let _ := idealDecomposition ℒ hN; let _ := idealDecomposition ℒ (isGradedIdeal_top ℒ)
    let _ := idealLieSuperalgebra ℒ hN; let _ := idealLieSuperalgebra ℒ (isGradedIdeal_top ℒ)
    Equiv (nonabelianTensorGrading (idealAction ℒ hN (isGradedIdeal_top ℒ))
          (idealAction ℒ (isGradedIdeal_top ℒ) hN))
      (tensorSuperGrading (Superalgebra.subGrading ℒ N) (abelianizationGrading ℒ)) := by
  let _ := idealDecomposition ℒ hN; let _ := idealDecomposition ℒ (isGradedIdeal_top ℒ)
  let _ := idealLieSuperalgebra ℒ hN; let _ := idealLieSuperalgebra ℒ (isGradedIdeal_top ℒ)
  have h1 := idealAction_top_right_eq_trivial ℒ hN hNZ
  have h2 := idealAction_top_left_eq_trivial ℒ hN hNZ
  refine (nonabelianTensorEquiv (Equiv.refl (Superalgebra.subGrading ℒ N)) (topSubEquiv ℒ)
    (actMN := idealAction ℒ hN (isGradedIdeal_top ℒ))
    (actNM := idealAction ℒ (isGradedIdeal_top ℒ) hN)
    (actMN' := trivialAction (Superalgebra.subGrading ℒ N) ℒ)
    (actNM' := trivialAction ℒ (Superalgebra.subGrading ℒ N))
    (fun n x ↦ by rw [h1]; simp) (fun x n ↦ by rw [h2]; simp)).trans ?_
  exact (trivialNonabelianTensorEquiv (Superalgebra.subGrading ℒ N) ℒ).trans
    (tensorSuperGradingEquiv (abelianizationEquivOfIsAbelian (Superalgebra.subGrading ℒ N)
      (isAbelian_subGrading_of_le_center ℒ hN hNZ)) (Equiv.refl (abelianizationGrading ℒ)))

/-- For a central graded ideal `N ≤ Z(L)`, `L ⊗ N` is canonically isomorphic to
`L^{ab} ⊗_{mod} N`. -/
noncomputable def centralIdealRightTensorEquiv {N : Submodule R L} (hN : IsGradedIdeal ℒ N)
    (hNZ : N ≤ LieSuperalgebra.centerSubmodule ℒ) :
    let _ := idealDecomposition ℒ hN; let _ := idealDecomposition ℒ (isGradedIdeal_top ℒ)
    let _ := idealLieSuperalgebra ℒ hN; let _ := idealLieSuperalgebra ℒ (isGradedIdeal_top ℒ)
    Equiv (nonabelianTensorGrading (idealAction ℒ (isGradedIdeal_top ℒ) hN)
          (idealAction ℒ hN (isGradedIdeal_top ℒ)))
      (tensorSuperGrading (abelianizationGrading ℒ) (Superalgebra.subGrading ℒ N)) := by
  let _ := idealDecomposition ℒ hN; let _ := idealDecomposition ℒ (isGradedIdeal_top ℒ)
  let _ := idealLieSuperalgebra ℒ hN; let _ := idealLieSuperalgebra ℒ (isGradedIdeal_top ℒ)
  have h1 := idealAction_top_right_eq_trivial ℒ hN hNZ
  have h2 := idealAction_top_left_eq_trivial ℒ hN hNZ
  refine (nonabelianTensorEquiv (topSubEquiv ℒ) (Equiv.refl (Superalgebra.subGrading ℒ N))
    (actMN := idealAction ℒ (isGradedIdeal_top ℒ) hN)
    (actNM := idealAction ℒ hN (isGradedIdeal_top ℒ))
    (actMN' := trivialAction ℒ (Superalgebra.subGrading ℒ N))
    (actNM' := trivialAction (Superalgebra.subGrading ℒ N) ℒ)
    (fun x n ↦ by rw [h2]; simp) (fun n x ↦ by rw [h1]; simp)).trans ?_
  exact (trivialNonabelianTensorEquiv ℒ (Superalgebra.subGrading ℒ N)).trans
    (tensorSuperGradingEquiv (Equiv.refl (abelianizationGrading ℒ))
      (abelianizationEquivOfIsAbelian (Superalgebra.subGrading ℒ N)
        (isAbelian_subGrading_of_le_center ℒ hN hNZ)))

/-- When `N ≤ Z(L)`, the image `(inclLeftTensorHom ℒ hN).range` lies in the center of `L ⊗ L`. -/
theorem inclLeftTensorHom_range_le_center {N : Submodule R L} (hN : IsGradedIdeal ℒ N)
    (hNZ : N ≤ LieSuperalgebra.centerSubmodule ℒ) :
    let _ := idealDecomposition ℒ hN; let _ := idealDecomposition ℒ (isGradedIdeal_top ℒ)
    let _ := idealLieSuperalgebra ℒ hN; let _ := idealLieSuperalgebra ℒ (isGradedIdeal_top ℒ)
    (inclLeftTensorHom ℒ hN).range ≤
      LieSuperalgebra.centerSubmodule
        (nonabelianTensorGrading (adjointAction ℒ) (adjointAction ℒ)) := by
  let _ := idealDecomposition ℒ hN; let _ := idealDecomposition ℒ (isGradedIdeal_top ℒ)
  let _ := idealLieSuperalgebra ℒ hN; let _ := idealLieSuperalgebra ℒ (isGradedIdeal_top ℒ)
  let tGrad := nonabelianTensorGrading (adjointAction ℒ) (adjointAction ℒ)
  change LinearMap.range (inclLeftTensorHom ℒ hN).toLinearMap ≤
    LieSuperalgebra.centerSubmodule tGrad
  rw [LinearMap.range_eq_map, ← nonabelianTensor_span_tmul
    (idealAction ℒ hN (isGradedIdeal_top ℒ)) (idealAction ℒ (isGradedIdeal_top ℒ) hN),
    Submodule.map_span_le]
  rintro _ ⟨n, x, rfl⟩; rw [Hom.toLinearMap_apply, inclLeftTensorHom_tmul]
  have hgen : ∀ (y₁ y₂ : L), LieSuperalgebra.bracket tGrad
      (tmul (adjointAction ℒ) (adjointAction ℒ) n.1 x.1)
      (tmul (adjointAction ℒ) (adjointAction ℒ) y₁ y₂) = 0 := fun y₁ y₂ ↦ by
    have hhom : ∀ {i j : ZMod 2} {a b : L}, a ∈ ℒ i → b ∈ ℒ j →
        a ∈ LieSuperalgebra.centerSubmodule ℒ →
        LieSuperalgebra.bracket tGrad (tmul (adjointAction ℒ) (adjointAction ℒ) a b)
          (tmul (adjointAction ℒ) (adjointAction ℒ) y₁ y₂) = 0 := fun {_ _ _ b} ha hb haZ ↦ by
      rw [bracket_tmul_of_mem (adjointAction ℒ) (adjointAction ℒ) y₁ y₂ ha hb, adjointAction_apply,
        bracket_eq_zero_of_mem_center_right ℒ b haZ, map_zero, LinearMap.zero_apply, smul_zero,
        neg_zero]
    rw [← Superalgebra.proj_zero_add_proj_one ℒ n.1, ← Superalgebra.proj_zero_add_proj_one ℒ x.1]
    simp only [map_add, LinearMap.add_apply]
    repeat rw [hhom (Superalgebra.proj_mem ℒ _ _) (Superalgebra.proj_mem ℒ _ _)
      (LieSuperalgebra.isGradedSubmodule_centerSubmodule ℒ _ n.1 (hNZ n.2))]
    simp
  have hmem_cent : tmul (adjointAction ℒ) (adjointAction ℒ) n.1 x.1 ∈
      LieSuperalgebra.centralizerSubmodule tGrad
        (Submodule.span R
          {z | ∃ a b : L, tmul (adjointAction ℒ) (adjointAction ℒ) a b = z} : Set _) := by
    rw [LieSuperalgebra.centralizerSubmodule_span]; rintro _ ⟨y₁, y₂, rfl⟩; exact hgen y₁ y₂
  rwa [nonabelianTensor_span_tmul, Submodule.top_coe, ← LieSuperalgebra.centerSubmodule_def]
    at hmem_cent

/-- When `N ≤ Z(L)`, `(inclLeftTensorHom ℒ hN).range` is a central graded ideal of `L ⊗ L`. -/
theorem isGradedIdeal_inclLeftTensorHom_range {N : Submodule R L} (hN : IsGradedIdeal ℒ N)
    (hNZ : N ≤ LieSuperalgebra.centerSubmodule ℒ) :
    let _ := idealDecomposition ℒ hN; let _ := idealDecomposition ℒ (isGradedIdeal_top ℒ)
    let _ := idealLieSuperalgebra ℒ hN; let _ := idealLieSuperalgebra ℒ (isGradedIdeal_top ℒ)
    IsGradedIdeal (nonabelianTensorGrading (adjointAction ℒ) (adjointAction ℒ))
      (inclLeftTensorHom ℒ hN).range := by
  let _ := idealDecomposition ℒ hN; let _ := idealDecomposition ℒ (isGradedIdeal_top ℒ)
  let _ := idealLieSuperalgebra ℒ hN; let _ := idealLieSuperalgebra ℒ (isGradedIdeal_top ℒ)
  refine ⟨(inclLeftTensorHom ℒ hN).isGradedSubmodule_range, fun u hu v ↦ ?_⟩
  rw [(LieSuperalgebra.mem_centerSubmodule_iff _).mp
    (inclLeftTensorHom_range_le_center ℒ hN hNZ hu) v]
  exact zero_mem _

/-- When `N ≤ [L, L]`, the images of `L ⊗ N → L ⊗ L` and `N ⊗ L → L ⊗ L` coincide. -/
theorem inclRightTensorHom_range_eq_inclLeftTensorHom_range {N : Submodule R L}
    (hN : IsGradedIdeal ℒ N) (hN_der : N ≤ LieSuperalgebra.derivedSubmodule ℒ) :
    let _ := idealDecomposition ℒ hN; let _ := idealDecomposition ℒ (isGradedIdeal_top ℒ)
    let _ := idealLieSuperalgebra ℒ hN; let _ := idealLieSuperalgebra ℒ (isGradedIdeal_top ℒ)
    (inclRightTensorHom ℒ hN).range = (inclLeftTensorHom ℒ hN).range := by
  let _ := idealDecomposition ℒ hN; let _ := idealDecomposition ℒ (isGradedIdeal_top ℒ)
  let _ := idealLieSuperalgebra ℒ hN; let _ := idealLieSuperalgebra ℒ (isGradedIdeal_top ℒ)
  let RL := (inclLeftTensorHom ℒ hN).range; let RR := (inclRightTensorHom ℒ hN).range
  refine le_antisymm ?_ ?_
  · change LinearMap.range (inclRightTensorHom ℒ hN).toLinearMap ≤ RL
    rw [LinearMap.range_eq_map, ← nonabelianTensor_span_tmul
      (idealAction ℒ (isGradedIdeal_top ℒ) hN) (idealAction ℒ hN (isGradedIdeal_top ℒ)),
      Submodule.map_span_le]
    rintro _ ⟨x, n, rfl⟩; rw [Hom.toLinearMap_apply, inclRightTensorHom_tmul]
    have hhom : ∀ {k p : ZMod 2} {a w : L}, a ∈ ℒ k → w ∈ ℒ p → w ∈ N →
        tmul (adjointAction ℒ) (adjointAction ℒ) a w ∈ RL := fun {_ _ a _} ha hwp hwN ↦ by
      rw [tmul_derived_swap ℒ (hN_der hwN) hwp ha]
      exact neg_mem (units_smul_mem_props RL _ (tmul_mem_inclLeftTensorHom_range ℒ hN hwN a))
    rw [← Superalgebra.proj_zero_add_proj_one ℒ x.1, ← Superalgebra.proj_zero_add_proj_one ℒ n.1]
    simp only [map_add, LinearMap.add_apply]
    refine add_mem (add_mem ?_ ?_) (add_mem ?_ ?_) <;>
      exact hhom (Superalgebra.proj_mem ℒ _ _) (Superalgebra.proj_mem ℒ _ _)
        (IsGradedIdeal.isGradedSubmodule ℒ hN _ n.1 n.2)
  · change LinearMap.range (inclLeftTensorHom ℒ hN).toLinearMap ≤ RR
    rw [LinearMap.range_eq_map, ← nonabelianTensor_span_tmul
      (idealAction ℒ hN (isGradedIdeal_top ℒ)) (idealAction ℒ (isGradedIdeal_top ℒ) hN),
      Submodule.map_span_le]
    rintro _ ⟨n, x, rfl⟩; rw [Hom.toLinearMap_apply, inclLeftTensorHom_tmul]
    have hhom : ∀ {p k : ZMod 2} {w a : L}, w ∈ ℒ p → a ∈ ℒ k → w ∈ N →
        tmul (adjointAction ℒ) (adjointAction ℒ) w a ∈ RR := fun {_ _ _ a} hwp ha hwN ↦ by
      rw [eq_neg_of_add_eq_zero_left (tmul_derived_add_swap_eq_zero ℒ (hN_der hwN) hwp ha)]
      exact neg_mem (units_smul_mem_props RR _ (tmul_mem_inclRightTensorHom_range ℒ hN a hwN))
    rw [← Superalgebra.proj_zero_add_proj_one ℒ n.1, ← Superalgebra.proj_zero_add_proj_one ℒ x.1]
    simp only [map_add, LinearMap.add_apply]
    refine add_mem (add_mem ?_ ?_) (add_mem ?_ ?_) <;>
      exact hhom (Superalgebra.proj_mem ℒ _ _) (Superalgebra.proj_mem ℒ _ _)
        (IsGradedIdeal.isGradedSubmodule ℒ hN _ n.1 n.2)

/-- Exactness of `N ⊗ L → L ⊗ L → (L ⧸ N) ⊗ (L ⧸ N) → 0` for any graded ideal
`N ≤ [L, L] ⊓ Z(L)` over any commutative ring `R`. -/
theorem exact_central_derived_ideal_tensor {N : Submodule R L} (hN : IsGradedIdeal ℒ N)
    (hN_sub : N ≤ LieSuperalgebra.derivedSubmodule ℒ ⊓ LieSuperalgebra.centerSubmodule ℒ) :
    let _ := idealDecomposition ℒ hN; let _ := idealDecomposition ℒ (isGradedIdeal_top ℒ)
    let _ := idealLieSuperalgebra ℒ hN; let _ := idealLieSuperalgebra ℒ (isGradedIdeal_top ℒ)
    let _ := decompositionQuotGrading ℒ (IsGradedIdeal.isGradedSubmodule ℒ hN)
    let _ := quotLieSuperalgebra ℒ hN
    Function.Surjective (quotTensorHom ℒ hN) ∧
      (inclLeftTensorHom ℒ hN).range = (quotTensorHom ℒ hN).ker := by
  let _ := idealDecomposition ℒ hN; let _ := idealDecomposition ℒ (isGradedIdeal_top ℒ)
  let _ := idealLieSuperalgebra ℒ hN; let _ := idealLieSuperalgebra ℒ (isGradedIdeal_top ℒ)
  let _ := decompositionQuotGrading ℒ (IsGradedIdeal.isGradedSubmodule ℒ hN)
  let _ := quotLieSuperalgebra ℒ hN
  have hN_der : N ≤ LieSuperalgebra.derivedSubmodule ℒ := hN_sub.trans inf_le_left
  have hNZ : N ≤ LieSuperalgebra.centerSubmodule ℒ := hN_sub.trans inf_le_right
  refine ⟨quotTensorHom_surjective ℒ hN, le_antisymm ?_ ?_⟩
  · change LinearMap.range (inclLeftTensorHom ℒ hN).toLinearMap ≤
      LinearMap.ker (quotTensorHom ℒ hN).toLinearMap
    rw [LinearMap.range_eq_map, ← nonabelianTensor_span_tmul
      (idealAction ℒ hN (isGradedIdeal_top ℒ)) (idealAction ℒ (isGradedIdeal_top ℒ) hN),
      Submodule.map_span_le]
    rintro _ ⟨n, x, rfl⟩
    change quotTensorHom ℒ hN (inclLeftTensorHom ℒ hN (tmul _ _ n x)) = 0
    rw [inclLeftTensorHom_tmul, quotTensorHom_tmul, mkQHom_apply]
    have hn0 : N.mkQ n.1 = 0 := by
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]; exact n.2
    rw [hn0, map_zero, LinearMap.zero_apply]
  · let tGrad := nonabelianTensorGrading (adjointAction ℒ) (adjointAction ℒ)
    let RN := (inclLeftTensorHom ℒ hN).range
    have hRN : IsGradedIdeal tGrad RN := isGradedIdeal_inclLeftTensorHom_range ℒ hN hNZ
    let _ := decompositionQuotGrading tGrad (IsGradedIdeal.isGradedSubmodule tGrad hRN)
    let _ := quotLieSuperalgebra tGrad hRN
    let qGrad := quotGrading tGrad RN; let π := mkQHom tGrad hRN
    have hkerR : ∀ x : L, N ≤ LinearMap.ker
        (π.toLinearMap.comp (tmul (adjointAction ℒ) (adjointAction ℒ) x)) := fun x n hn ↦ by
      rw [LinearMap.mem_ker, LinearMap.comp_apply, Hom.toLinearMap_apply, mkQHom_apply,
        Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      change tmul (adjointAction ℒ) (adjointAction ℒ) x n ∈ (inclLeftTensorHom ℒ hN).range
      rw [← inclRightTensorHom_range_eq_inclLeftTensorHom_range ℒ hN hN_der]
      exact tmul_mem_inclRightTensorHom_range ℒ hN x hn
    let liftR : L →ₗ[R] (L ⧸ N) →ₗ[R] NonabelianTensor (adjointAction ℒ) (adjointAction ℒ) ⧸ RN :=
      { toFun := fun x ↦ N.liftQ
          (π.toLinearMap.comp (tmul (adjointAction ℒ) (adjointAction ℒ) x)) (hkerR x)
        map_add' := fun x₁ x₂ ↦ LinearMap.ext <| Quotient.ind fun y ↦ by
          change π (tmul (adjointAction ℒ) (adjointAction ℒ) (x₁ + x₂) y) =
            π (tmul (adjointAction ℒ) (adjointAction ℒ) x₁ y) +
              π (tmul (adjointAction ℒ) (adjointAction ℒ) x₂ y)
          rw [map_add, LinearMap.add_apply, map_add]
        map_smul' := fun r x ↦ LinearMap.ext <| Quotient.ind fun y ↦ by
          change π (tmul (adjointAction ℒ) (adjointAction ℒ) (r • x) y) =
            r • π (tmul (adjointAction ℒ) (adjointAction ℒ) x y)
          rw [map_smul, LinearMap.smul_apply, map_smul] }
    have hkerL : N ≤ LinearMap.ker liftR := fun n hn ↦ by
      rw [LinearMap.mem_ker]; refine LinearMap.ext <| Quotient.ind fun y ↦ ?_
      change RN.mkQ (tmul (adjointAction ℒ) (adjointAction ℒ) n y) = 0
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact tmul_mem_inclLeftTensorHom_range ℒ hN hn y
    let B := N.liftQ liftR hkerL
    have hB_mkQ : ∀ x y : L, B (N.mkQ x) (N.mkQ y) =
        π (tmul (adjointAction ℒ) (adjointAction ℒ) x y) := fun _ _ ↦ rfl
    have hbr : ∀ a b : L, LieSuperalgebra.bracket (quotGrading ℒ N) (N.mkQ a) (N.mkQ b) =
        N.mkQ (LieSuperalgebra.bracket ℒ a b) := fun _ _ ↦ rfl
    have hB_pair : IsLieSuperpairing (adjointAction (quotGrading ℒ N))
        (adjointAction (quotGrading ℒ N)) qGrad B := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · rintro _ _ _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
        rw [hB_mkQ]; exact π.map_mem (tmul_mem_grading (adjointAction ℒ) (adjointAction ℒ) hx hy)
      · rintro _ _ _ _ q ⟨x, hx, rfl⟩ ⟨x', hx', rfl⟩
        refine Submodule.Quotient.induction_on N q fun y ↦ ?_
        simp only [← Submodule.mkQ_apply, adjointAction_apply, hbr, hB_mkQ]
        rw [tmul_bracket_left_of_mem (adjointAction ℒ) (adjointAction ℒ) y hx hx',
          adjointAction_apply, adjointAction_apply, map_sub, hom_map_units_smul π]
      · rintro _ _ _ _ _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩ ⟨y', hy', rfl⟩
        simp only [adjointAction_apply, hbr, hB_mkQ]
        rw [tmul_bracket_right_of_mem (adjointAction ℒ) (adjointAction ℒ) hx hy hy',
          adjointAction_apply, adjointAction_apply, map_sub, hom_map_units_smul π,
          hom_map_units_smul π]
      · rintro _ _ _ _ q₁ q₂ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
        refine Submodule.Quotient.induction_on N q₁ fun x' ↦
          Submodule.Quotient.induction_on N q₂ fun y' ↦ ?_
        simp only [← Submodule.mkQ_apply, adjointAction_apply, hbr, hB_mkQ]
        have hcomm := (isLieSuperpairing_tmul (adjointAction ℒ) (adjointAction ℒ)).2.2.2 x' y' hx hy
        simp only [adjointAction_apply] at hcomm
        rw [hcomm, map_neg, hom_map_units_smul π, π.map_bracket]
    have hcomp : (nonabelianTensorLift hB_pair).comp (quotTensorHom ℒ hN) = π :=
      nonabelianTensor_hom_ext fun x y ↦ by
        rw [Hom.comp_apply, quotTensorHom_tmul, mkQHom_apply, mkQHom_apply]
        exact nonabelianTensorLift_tmul hB_pair (N.mkQ x) (N.mkQ y)
    intro z hz
    have hπz : π z = 0 := by rw [← hcomp, Hom.comp_apply, Hom.mem_ker.mp hz, map_zero]
    change RN.mkQ z = 0 at hπz; rwa [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hπz

/-- Exactness at `L ⊗ L` using `inclRightTensorHom : L ⊗ N → L ⊗ L` when `N ≤ [L, L] ⊓ Z(L)`. -/
theorem inclRightTensorHom_range_eq_quotTensorHom_ker {N : Submodule R L}
    (hN : IsGradedIdeal ℒ N)
    (hN_sub : N ≤ LieSuperalgebra.derivedSubmodule ℒ ⊓ LieSuperalgebra.centerSubmodule ℒ) :
    let _ := idealDecomposition ℒ hN; let _ := idealDecomposition ℒ (isGradedIdeal_top ℒ)
    let _ := idealLieSuperalgebra ℒ hN; let _ := idealLieSuperalgebra ℒ (isGradedIdeal_top ℒ)
    let _ := decompositionQuotGrading ℒ (IsGradedIdeal.isGradedSubmodule ℒ hN)
    let _ := quotLieSuperalgebra ℒ hN
    (inclRightTensorHom ℒ hN).range = (quotTensorHom ℒ hN).ker := by
  let _ := idealDecomposition ℒ hN; let _ := idealDecomposition ℒ (isGradedIdeal_top ℒ)
  let _ := idealLieSuperalgebra ℒ hN; let _ := idealLieSuperalgebra ℒ (isGradedIdeal_top ℒ)
  let _ := decompositionQuotGrading ℒ (IsGradedIdeal.isGradedSubmodule ℒ hN)
  let _ := quotLieSuperalgebra ℒ hN
  dsimp only
  rw [inclRightTensorHom_range_eq_inclLeftTensorHom_range ℒ hN (hN_sub.trans inf_le_left)]
  exact (exact_central_derived_ideal_tensor ℒ hN hN_sub).2

end CentralDerivedIdealExactSequence

section CentralDerivedIdealDimension
variable {F L : Type*} [Field F] [AddCommGroup L] [Module F L]
variable (ℒ : ZMod 2 → Submodule F L) [DirectSum.Decomposition ℒ] [LieSuperalgebra F ℒ]

/-- For a central graded ideal `N ≤ Z(L)`, `finrank (N ⊗ L) = finrank N * finrank L^{ab}`. -/
theorem finrank_centralIdeal_left_tensor {N : Submodule F L} (hN : IsGradedIdeal ℒ N)
    (hNZ : N ≤ LieSuperalgebra.centerSubmodule ℒ) :
    let _ := idealDecomposition ℒ hN; let _ := idealDecomposition ℒ (isGradedIdeal_top ℒ)
    let _ := idealLieSuperalgebra ℒ hN; let _ := idealLieSuperalgebra ℒ (isGradedIdeal_top ℒ)
    Module.finrank F (NonabelianTensor (idealAction ℒ hN (isGradedIdeal_top ℒ))
      (idealAction ℒ (isGradedIdeal_top ℒ) hN)) =
      Module.finrank F ↥N * Module.finrank F (Group.Abelianization ℒ) := by
  let _ := idealDecomposition ℒ hN; let _ := idealDecomposition ℒ (isGradedIdeal_top ℒ)
  let _ := idealLieSuperalgebra ℒ hN; let _ := idealLieSuperalgebra ℒ (isGradedIdeal_top ℒ)
  dsimp only
  rw [(centralIdealLeftTensorEquiv ℒ hN hNZ).toLinearEquiv.finrank_eq, Module.finrank_tensorProduct]

/-- For a central graded ideal `N ≤ Z(L)`, `finrank (L ⊗ N) = finrank L^{ab} * finrank N`. -/
theorem finrank_centralIdeal_right_tensor {N : Submodule F L} (hN : IsGradedIdeal ℒ N)
    (hNZ : N ≤ LieSuperalgebra.centerSubmodule ℒ) :
    let _ := idealDecomposition ℒ hN; let _ := idealDecomposition ℒ (isGradedIdeal_top ℒ)
    let _ := idealLieSuperalgebra ℒ hN; let _ := idealLieSuperalgebra ℒ (isGradedIdeal_top ℒ)
    Module.finrank F (NonabelianTensor (idealAction ℒ (isGradedIdeal_top ℒ) hN)
      (idealAction ℒ hN (isGradedIdeal_top ℒ))) =
      Module.finrank F (Group.Abelianization ℒ) * Module.finrank F ↥N := by
  let _ := idealDecomposition ℒ hN; let _ := idealDecomposition ℒ (isGradedIdeal_top ℒ)
  let _ := idealLieSuperalgebra ℒ hN; let _ := idealLieSuperalgebra ℒ (isGradedIdeal_top ℒ)
  dsimp only
  rw [(centralIdealRightTensorEquiv ℒ hN hNZ).toLinearEquiv.finrank_eq,
    Module.finrank_tensorProduct]

variable [FiniteDimensional F L]

/-- Dimension bound `finrank (L ⊗ L) ≤ finrank ((L ⧸ N) ⊗ (L ⧸ N)) + finrank (L ⊗ N)` for a graded
ideal `N ≤ [L, L] ⊓ Z(L)`. -/
theorem finrank_nonabelianTensor_le_quot_add_rightTensor {N : Submodule F L}
    (hN : IsGradedIdeal ℒ N)
    (hN_sub : N ≤ LieSuperalgebra.derivedSubmodule ℒ ⊓ LieSuperalgebra.centerSubmodule ℒ) :
    let _ := idealDecomposition ℒ hN; let _ := idealDecomposition ℒ (isGradedIdeal_top ℒ)
    let _ := idealLieSuperalgebra ℒ hN; let _ := idealLieSuperalgebra ℒ (isGradedIdeal_top ℒ)
    let _ := decompositionQuotGrading ℒ (IsGradedIdeal.isGradedSubmodule ℒ hN)
    let _ := quotLieSuperalgebra ℒ hN
    Module.finrank F (NonabelianTensor (adjointAction ℒ) (adjointAction ℒ)) ≤
      Module.finrank F (NonabelianTensor (adjointAction (quotGrading ℒ N))
        (adjointAction (quotGrading ℒ N))) +
      Module.finrank F (NonabelianTensor (idealAction ℒ (isGradedIdeal_top ℒ) hN)
        (idealAction ℒ hN (isGradedIdeal_top ℒ))) := by
  let _ := idealDecomposition ℒ hN; let _ := idealDecomposition ℒ (isGradedIdeal_top ℒ)
  let _ := idealLieSuperalgebra ℒ hN; let _ := idealLieSuperalgebra ℒ (isGradedIdeal_top ℒ)
  let _ := decompositionQuotGrading ℒ (IsGradedIdeal.isGradedSubmodule ℒ hN)
  let _ := quotLieSuperalgebra ℒ hN
  dsimp only
  have hsurj := LinearMap.range_eq_top.mpr (quotTensorHom_surjective ℒ hN)
  have hker : LinearMap.ker (quotTensorHom ℒ hN).toLinearMap =
      LinearMap.range (inclRightTensorHom ℒ hN).toLinearMap :=
    (inclRightTensorHom_range_eq_quotTensorHom_ker ℒ hN hN_sub).symm
  have hrn := LinearMap.finrank_range_add_finrank_ker (quotTensorHom ℒ hN).toLinearMap
  rw [hsurj, finrank_top, hker] at hrn
  have hle := Nat.le.intro
    (LinearMap.finrank_range_add_finrank_ker (inclRightTensorHom ℒ hN).toLinearMap)
  omega

/-- Dimension bound `finrank (L ⊗ L) ≤ finrank ((L ⧸ N) ⊗ (L ⧸ N)) + finrank L^{ab} * finrank N`
for any graded ideal `N ≤ [L, L] ⊓ Z(L)`. -/
theorem finrank_nonabelianTensor_le_quot_add {N : Submodule F L} (hN : IsGradedIdeal ℒ N)
    (hN_sub : N ≤ LieSuperalgebra.derivedSubmodule ℒ ⊓ LieSuperalgebra.centerSubmodule ℒ) :
    let _ := decompositionQuotGrading ℒ (IsGradedIdeal.isGradedSubmodule ℒ hN)
    let _ := quotLieSuperalgebra ℒ hN
    Module.finrank F (NonabelianTensor (adjointAction ℒ) (adjointAction ℒ)) ≤
      Module.finrank F (NonabelianTensor (adjointAction (quotGrading ℒ N))
        (adjointAction (quotGrading ℒ N))) +
      Module.finrank F (Group.Abelianization ℒ) * Module.finrank F ↥N := by
  let _ := idealDecomposition ℒ hN; let _ := idealDecomposition ℒ (isGradedIdeal_top ℒ)
  let _ := idealLieSuperalgebra ℒ hN; let _ := idealLieSuperalgebra ℒ (isGradedIdeal_top ℒ)
  let _ := decompositionQuotGrading ℒ (IsGradedIdeal.isGradedSubmodule ℒ hN)
  let _ := quotLieSuperalgebra ℒ hN
  dsimp only
  rw [← finrank_centralIdeal_right_tensor ℒ hN (hN_sub.trans inf_le_right)]
  exact finrank_nonabelianTensor_le_quot_add_rightTensor ℒ hN hN_sub

end CentralDerivedIdealDimension

/-! ### 4. Direct Product Non-Abelian Tensor Square Decomposition -/

section ProdNonabelianTensorSquare
variable {R L M : Type*} [CommRing R] [AddCommGroup L] [Module R L] [AddCommGroup M] [Module R M]
variable (ℒ : ZMod 2 → Submodule R L) (ℳ : ZMod 2 → Submodule R M)
variable [DirectSum.Decomposition ℒ] [DirectSum.Decomposition ℳ]
variable [LieSuperalgebra R ℒ] [LieSuperalgebra R ℳ]

/-- First-factor inclusion `L ⊗ L → (L × M) ⊗ (L × M)` sending `l ⊗ l' ↦ (l, 0) ⊗ (l', 0)`. -/
noncomputable def prodTensorInlInlHom :
    Hom (nonabelianTensorGrading (adjointAction ℒ) (adjointAction ℒ))
      (nonabelianTensorGrading (adjointAction (prodSuperGrading ℒ ℳ))
        (adjointAction (prodSuperGrading ℒ ℳ))) :=
  nonabelianTensorMap (inlHom ℒ ℳ) (inlHom ℒ ℳ)
    (fun _ _ ↦ Prod.ext rfl (by simp)) (fun _ _ ↦ Prod.ext rfl (by simp))
@[simp, grind =] theorem prodTensorInlInlHom_tmul (l l' : L) :
    prodTensorInlInlHom ℒ ℳ (tmul (adjointAction ℒ) (adjointAction ℒ) l l') =
      tmul (adjointAction (prodSuperGrading ℒ ℳ)) (adjointAction (prodSuperGrading ℒ ℳ))
        (l, 0) (l', 0) := nonabelianTensorMap_tmul _ _ _ _ l l'

/-- Mixed inclusion `(L ⊗_{triv} M) → (L × M) ⊗ (L × M)` sending `l ⊗ m' ↦ (l, 0) ⊗ (0, m')`. -/
noncomputable def prodTensorInlInrHom :
    Hom (nonabelianTensorGrading (trivialAction ℒ ℳ) (trivialAction ℳ ℒ))
      (nonabelianTensorGrading (adjointAction (prodSuperGrading ℒ ℳ))
        (adjointAction (prodSuperGrading ℒ ℳ))) :=
  nonabelianTensorMap (inlHom ℒ ℳ) (inrHom ℒ ℳ)
    (fun _ _ ↦ Prod.ext (by simp) (by simp)) (fun _ _ ↦ Prod.ext (by simp) (by simp))
@[simp, grind =] theorem prodTensorInlInrHom_tmul (l : L) (m' : M) :
    prodTensorInlInrHom ℒ ℳ (tmul (trivialAction ℒ ℳ) (trivialAction ℳ ℒ) l m') =
      tmul (adjointAction (prodSuperGrading ℒ ℳ)) (adjointAction (prodSuperGrading ℒ ℳ))
        (l, 0) (0, m') := nonabelianTensorMap_tmul _ _ _ _ l m'

/-- Mixed inclusion `(M ⊗_{triv} L) → (L × M) ⊗ (L × M)` sending `m ⊗ l' ↦ (0, m) ⊗ (l', 0)`. -/
noncomputable def prodTensorInrInlHom :
    Hom (nonabelianTensorGrading (trivialAction ℳ ℒ) (trivialAction ℒ ℳ))
      (nonabelianTensorGrading (adjointAction (prodSuperGrading ℒ ℳ))
        (adjointAction (prodSuperGrading ℒ ℳ))) :=
  nonabelianTensorMap (inrHom ℒ ℳ) (inlHom ℒ ℳ)
    (fun _ _ ↦ Prod.ext (by simp) (by simp)) (fun _ _ ↦ Prod.ext (by simp) (by simp))
@[simp, grind =] theorem prodTensorInrInlHom_tmul (m : M) (l' : L) :
    prodTensorInrInlHom ℒ ℳ (tmul (trivialAction ℳ ℒ) (trivialAction ℒ ℳ) m l') =
      tmul (adjointAction (prodSuperGrading ℒ ℳ)) (adjointAction (prodSuperGrading ℒ ℳ))
        (0, m) (l', 0) := nonabelianTensorMap_tmul _ _ _ _ m l'

/-- Second-factor inclusion `M ⊗ M → (L × M) ⊗ (L × M)` sending `m ⊗ m' ↦ (0, m) ⊗ (0, m')`. -/
noncomputable def prodTensorInrInrHom :
    Hom (nonabelianTensorGrading (adjointAction ℳ) (adjointAction ℳ))
      (nonabelianTensorGrading (adjointAction (prodSuperGrading ℒ ℳ))
        (adjointAction (prodSuperGrading ℒ ℳ))) :=
  nonabelianTensorMap (inrHom ℒ ℳ) (inrHom ℒ ℳ)
    (fun _ _ ↦ Prod.ext (by simp) rfl) (fun _ _ ↦ Prod.ext (by simp) rfl)
@[simp, grind =] theorem prodTensorInrInrHom_tmul (m m' : M) :
    prodTensorInrInrHom ℒ ℳ (tmul (adjointAction ℳ) (adjointAction ℳ) m m') =
      tmul (adjointAction (prodSuperGrading ℒ ℳ)) (adjointAction (prodSuperGrading ℒ ℳ))
        (0, m) (0, m') := nonabelianTensorMap_tmul _ _ _ _ m m'

/-- Componentwise `R`-bilinear pairing on `(L × M) × (L × M)`. -/
noncomputable def prodNonabelianTensorSquarePairing :
    (L × M) →ₗ[R] (L × M) →ₗ[R]
      (NonabelianTensor (adjointAction ℒ) (adjointAction ℒ) ×
        NonabelianTensor (trivialAction ℒ ℳ) (trivialAction ℳ ℒ)) ×
      (NonabelianTensor (trivialAction ℳ ℒ) (trivialAction ℒ ℳ) ×
        NonabelianTensor (adjointAction ℳ) (adjointAction ℳ)) :=
  LinearMap.mk₂ R
    (fun x y ↦
      ((tmul (adjointAction ℒ) (adjointAction ℒ) x.1 y.1,
        tmul (trivialAction ℒ ℳ) (trivialAction ℳ ℒ) x.1 y.2),
       (tmul (trivialAction ℳ ℒ) (trivialAction ℒ ℳ) x.2 y.1,
        tmul (adjointAction ℳ) (adjointAction ℳ) x.2 y.2)))
    (fun _ _ _ ↦ Prod.ext (Prod.ext (by simp) (by simp)) (Prod.ext (by simp) (by simp)))
    (fun _ _ _ ↦ Prod.ext (Prod.ext (by simp) (by simp)) (Prod.ext (by simp) (by simp)))
    (fun _ _ _ ↦ Prod.ext (Prod.ext (by simp) (by simp)) (Prod.ext (by simp) (by simp)))
    (fun _ _ _ ↦ Prod.ext (Prod.ext (by simp) (by simp)) (Prod.ext (by simp) (by simp)))
@[simp, grind =] theorem prodNonabelianTensorSquarePairing_apply (x y : L × M) :
    prodNonabelianTensorSquarePairing ℒ ℳ x y =
      ((tmul (adjointAction ℒ) (adjointAction ℒ) x.1 y.1,
        tmul (trivialAction ℒ ℳ) (trivialAction ℳ ℒ) x.1 y.2),
       (tmul (trivialAction ℳ ℒ) (trivialAction ℒ ℳ) x.2 y.1,
        tmul (adjointAction ℳ) (adjointAction ℳ) x.2 y.2)) := rfl

/-- `prodNonabelianTensorSquarePairing ℒ ℳ` is a Lie superpairing on `(L × M) × (L × M)`. -/
theorem isLieSuperpairing_prodNonabelianTensorSquarePairing :
    IsLieSuperpairing
      (adjointAction (prodSuperGrading ℒ ℳ)) (adjointAction (prodSuperGrading ℒ ℳ))
      (prodSuperGrading
        (prodSuperGrading (nonabelianTensorGrading (adjointAction ℒ) (adjointAction ℒ))
          (nonabelianTensorGrading (trivialAction ℒ ℳ) (trivialAction ℳ ℒ)))
        (prodSuperGrading (nonabelianTensorGrading (trivialAction ℳ ℒ) (trivialAction ℒ ℳ))
          (nonabelianTensorGrading (adjointAction ℳ) (adjointAction ℳ))))
      (prodNonabelianTensorSquarePairing ℒ ℳ) :=
  ⟨fun {_ _ _ _} hx hy ↦ ⟨⟨tmul_mem_grading _ _ hx.1 hy.1, tmul_mem_grading _ _ hx.1 hy.2⟩,
      ⟨tmul_mem_grading _ _ hx.2 hy.1, tmul_mem_grading _ _ hx.2 hy.2⟩⟩,
   fun {_ _ _ _} y hx hx' ↦ Prod.ext
      (Prod.ext (tmul_bracket_left_of_mem (adjointAction ℒ) (adjointAction ℒ) y.1 hx.1 hx'.1)
        (by simp))
      (Prod.ext (by simp)
        (tmul_bracket_left_of_mem (adjointAction ℳ) (adjointAction ℳ) y.2 hx.2 hx'.2)),
   fun {_ _ _ _ _ _} hx hy hy' ↦ Prod.ext
      (Prod.ext (tmul_bracket_right_of_mem (adjointAction ℒ) (adjointAction ℒ) hx.1 hy.1 hy'.1)
        (by simp))
      (Prod.ext (by simp)
        (tmul_bracket_right_of_mem (adjointAction ℳ) (adjointAction ℳ) hx.2 hy.2 hy'.2)),
   fun {_ _ _ _} x' y' hx hy ↦ Prod.ext
      (Prod.ext ((isLieSuperpairing_tmul (adjointAction ℒ) (adjointAction ℒ)).2.2.2
          x'.1 y'.1 hx.1 hy.1) (by simp))
      (Prod.ext (by simp) ((isLieSuperpairing_tmul (adjointAction ℳ) (adjointAction ℳ)).2.2.2
          x'.2 y'.2 hx.2 hy.2))⟩

/-- Canonical Lie superalgebra isomorphism
`(L × M) ⊗ (L × M) ≃ ((L ⊗ L) × (L ⊗ M)) × ((M ⊗ L) × (M ⊗ M))` over any commutative ring `R`. -/
noncomputable def prodNonabelianTensorSquareEquiv :
    Equiv
      (nonabelianTensorGrading (adjointAction (prodSuperGrading ℒ ℳ))
        (adjointAction (prodSuperGrading ℒ ℳ)))
      (prodSuperGrading
        (prodSuperGrading (nonabelianTensorGrading (adjointAction ℒ) (adjointAction ℒ))
          (nonabelianTensorGrading (trivialAction ℒ ℳ) (trivialAction ℳ ℒ)))
        (prodSuperGrading (nonabelianTensorGrading (trivialAction ℳ ℒ) (trivialAction ℒ ℳ))
          (nonabelianTensorGrading (adjointAction ℳ) (adjointAction ℳ)))) :=
  let fwd := nonabelianTensorLift (isLieSuperpairing_prodNonabelianTensorSquarePairing ℒ ℳ)
  let bwdLin :=
    ((prodTensorInlInlHom ℒ ℳ).toLinearMap.coprod (prodTensorInlInrHom ℒ ℳ).toLinearMap).coprod
      ((prodTensorInrInlHom ℒ ℳ).toLinearMap.coprod (prodTensorInrInrHom ℒ ℳ).toLinearMap)
  have hcomp11 : fwd.toLinearMap.comp (prodTensorInlInlHom ℒ ℳ).toLinearMap =
      (LinearMap.inl R _ _).comp (LinearMap.inl R _ _) :=
    nonabelianTensor_linearMap_ext fun l l' ↦ by
      change fwd (prodTensorInlInlHom ℒ ℳ (tmul _ _ l l')) = ((tmul _ _ l l', 0), (0, 0))
      dsimp only [fwd]; rw [prodTensorInlInlHom_tmul, nonabelianTensorLift_tmul]; simp
  have hcomp12 : fwd.toLinearMap.comp (prodTensorInlInrHom ℒ ℳ).toLinearMap =
      (LinearMap.inl R _ _).comp (LinearMap.inr R _ _) :=
    nonabelianTensor_linearMap_ext fun l m' ↦ by
      change fwd (prodTensorInlInrHom ℒ ℳ (tmul _ _ l m')) = ((0, tmul _ _ l m'), (0, 0))
      dsimp only [fwd]; rw [prodTensorInlInrHom_tmul, nonabelianTensorLift_tmul]; simp
  have hcomp21 : fwd.toLinearMap.comp (prodTensorInrInlHom ℒ ℳ).toLinearMap =
      (LinearMap.inr R _ _).comp (LinearMap.inl R _ _) :=
    nonabelianTensor_linearMap_ext fun m l' ↦ by
      change fwd (prodTensorInrInlHom ℒ ℳ (tmul _ _ m l')) = ((0, 0), (tmul _ _ m l', 0))
      dsimp only [fwd]; rw [prodTensorInrInlHom_tmul, nonabelianTensorLift_tmul]; simp
  have hcomp22 : fwd.toLinearMap.comp (prodTensorInrInrHom ℒ ℳ).toLinearMap =
      (LinearMap.inr R _ _).comp (LinearMap.inr R _ _) :=
    nonabelianTensor_linearMap_ext fun m m' ↦ by
      change fwd (prodTensorInrInrHom ℒ ℳ (tmul _ _ m m')) = ((0, 0), (0, tmul _ _ m m'))
      dsimp only [fwd]; rw [prodTensorInrInrHom_tmul, nonabelianTensorLift_tmul]; simp
  ⟨LinearEquiv.ofLinearMap fwd.toLinearMap bwdLin
    (LinearMap.ext fun ⟨⟨u₁₁, u₁₂⟩, ⟨u₂₁, u₂₂⟩⟩ ↦ by
      change fwd.toLinearMap (prodTensorInlInlHom ℒ ℳ u₁₁ + prodTensorInlInrHom ℒ ℳ u₁₂ +
          (prodTensorInrInlHom ℒ ℳ u₂₁ + prodTensorInrInrHom ℒ ℳ u₂₂)) = ((u₁₁, u₁₂), (u₂₁, u₂₂))
      rw [map_add, map_add, map_add,
        show fwd.toLinearMap (prodTensorInlInlHom ℒ ℳ u₁₁) = ((u₁₁, 0), (0, 0)) from
          DFunLike.congr_fun hcomp11 u₁₁,
        show fwd.toLinearMap (prodTensorInlInrHom ℒ ℳ u₁₂) = ((0, u₁₂), (0, 0)) from
          DFunLike.congr_fun hcomp12 u₁₂,
        show fwd.toLinearMap (prodTensorInrInlHom ℒ ℳ u₂₁) = ((0, 0), (u₂₁, 0)) from
          DFunLike.congr_fun hcomp21 u₂₁,
        show fwd.toLinearMap (prodTensorInrInrHom ℒ ℳ u₂₂) = ((0, 0), (0, u₂₂)) from
          DFunLike.congr_fun hcomp22 u₂₂]
      ext <;> simp)
    (nonabelianTensor_linearMap_ext fun ⟨l, m⟩ ⟨l', m'⟩ ↦ by
      change bwdLin (fwd (tmul _ _ (l, m) (l', m'))) = tmul _ _ (l, m) (l', m')
      have hfwd : fwd (tmul _ _ (l, m) (l', m')) =
          prodNonabelianTensorSquarePairing ℒ ℳ (l, m) (l', m') :=
        nonabelianTensorLift_tmul (isLieSuperpairing_prodNonabelianTensorSquarePairing ℒ ℳ)
          (l, m) (l', m')
      rw [hfwd, prodNonabelianTensorSquarePairing_apply]
      change (prodTensorInlInlHom ℒ ℳ (tmul _ _ l l') + prodTensorInlInrHom ℒ ℳ (tmul _ _ l m')) +
        (prodTensorInrInlHom ℒ ℳ (tmul _ _ m l') + prodTensorInrInrHom ℒ ℳ (tmul _ _ m m')) = _
      rw [prodTensorInlInlHom_tmul, prodTensorInlInrHom_tmul, prodTensorInrInlHom_tmul,
        prodTensorInrInrHom_tmul]
      have hx : (l, (0 : M)) + ((0 : L), m) = (l, m) := Prod.ext (add_zero l) (zero_add m)
      have hy : (l', (0 : M)) + ((0 : L), m') = (l', m') := Prod.ext (add_zero l') (zero_add m')
      conv_rhs => rw [← hx, ← hy]
      simp only [map_add, LinearMap.add_apply]; abel),
   fwd.isHomogeneous_zero, fwd.map_bracket⟩

@[simp, grind =] theorem prodNonabelianTensorSquareEquiv_tmul (x y : L × M) :
    prodNonabelianTensorSquareEquiv ℒ ℳ
      (tmul (adjointAction (prodSuperGrading ℒ ℳ)) (adjointAction (prodSuperGrading ℒ ℳ)) x y) =
      ((tmul (adjointAction ℒ) (adjointAction ℒ) x.1 y.1,
        tmul (trivialAction ℒ ℳ) (trivialAction ℳ ℒ) x.1 y.2),
       (tmul (trivialAction ℳ ℒ) (trivialAction ℒ ℳ) x.2 y.1,
        tmul (adjointAction ℳ) (adjointAction ℳ) x.2 y.2)) :=
  nonabelianTensorLift_tmul (isLieSuperpairing_prodNonabelianTensorSquarePairing ℒ ℳ) x y

@[simp, grind =] theorem prodNonabelianTensorSquareEquiv_symm_apply
    (u₁₁ : NonabelianTensor (adjointAction ℒ) (adjointAction ℒ))
    (u₁₂ : NonabelianTensor (trivialAction ℒ ℳ) (trivialAction ℳ ℒ))
    (u₂₁ : NonabelianTensor (trivialAction ℳ ℒ) (trivialAction ℒ ℳ))
    (u₂₂ : NonabelianTensor (adjointAction ℳ) (adjointAction ℳ)) :
    (prodNonabelianTensorSquareEquiv ℒ ℳ).symm ((u₁₁, u₁₂), (u₂₁, u₂₂)) =
      (prodTensorInlInlHom ℒ ℳ u₁₁ + prodTensorInlInrHom ℒ ℳ u₁₂) +
        (prodTensorInrInlHom ℒ ℳ u₂₁ + prodTensorInrInrHom ℒ ℳ u₂₂) := rfl

/-- Images of `L ⊗ L` and `M ⊗ M` commute inside `(L × M) ⊗ (L × M)`. -/
theorem bracket_prodTensorInlInl_prodTensorInrInr_eq_zero
    (u : NonabelianTensor (adjointAction ℒ) (adjointAction ℒ))
    (v : NonabelianTensor (adjointAction ℳ) (adjointAction ℳ)) :
    LieSuperalgebra.bracket
      (nonabelianTensorGrading (adjointAction (prodSuperGrading ℒ ℳ))
        (adjointAction (prodSuperGrading ℒ ℳ)))
      (prodTensorInlInlHom ℒ ℳ u) (prodTensorInrInrHom ℒ ℳ v) = 0 := by
  have hu : prodTensorInlInlHom ℒ ℳ u =
      (prodNonabelianTensorSquareEquiv ℒ ℳ).symm ((u, 0), (0, 0)) := by simp
  have hv : prodTensorInrInrHom ℒ ℳ v =
      (prodNonabelianTensorSquareEquiv ℒ ℳ).symm ((0, 0), (0, v)) := by simp
  rw [hu, hv, ← (prodNonabelianTensorSquareEquiv ℒ ℳ).symm.map_bracket]; simp

end ProdNonabelianTensorSquare

section ProdNonabelianTensorSquareDimension
variable {F L M : Type*} [Field F] [AddCommGroup L] [Module F L] [AddCommGroup M] [Module F M]
variable (ℒ : ZMod 2 → Submodule F L) (ℳ : ZMod 2 → Submodule F M)
variable [DirectSum.Decomposition ℒ] [DirectSum.Decomposition ℳ]
variable [LieSuperalgebra F ℒ] [LieSuperalgebra F ℳ] [FiniteDimensional F L] [FiniteDimensional F M]

/-- Superdimension formula for `(L × M) ⊗ (L × M)` in terms of `L ⊗ L`, `L^{ab}`, `M^{ab}`, and
`M ⊗ M`. -/
theorem hasSuperdim_prodNonabelianTensorSquare {pL qL aL bL aM bM pM qM : ℕ}
    (hLL : HasSuperdim F (nonabelianTensorGrading (adjointAction ℒ) (adjointAction ℒ)) pL qL)
    (hLab : HasSuperdim F (abelianizationGrading ℒ) aL bL)
    (hMab : HasSuperdim F (abelianizationGrading ℳ) aM bM)
    (hMM : HasSuperdim F (nonabelianTensorGrading (adjointAction ℳ) (adjointAction ℳ)) pM qM) :
    HasSuperdim F
      (nonabelianTensorGrading (adjointAction (prodSuperGrading ℒ ℳ))
        (adjointAction (prodSuperGrading ℒ ℳ)))
      (pL + 2 * (aL * aM + bL * bM) + pM) (qL + 2 * (aL * bM + bL * aM) + qM) := by
  have hprod := (hLL.prod (hasSuperdim_trivialNonabelianTensor ℒ ℳ hLab hMab)).prod
    ((hasSuperdim_trivialNonabelianTensor ℳ ℒ hMab hLab).prod hMM)
  have h1 : (pL + (aL * aM + bL * bM)) + ((aM * aL + bM * bL) + pM) =
      pL + 2 * (aL * aM + bL * bM) + pM := by ring
  have h2 : (qL + (aL * bM + bL * aM)) + ((aM * bL + bM * aL) + qM) =
      qL + 2 * (aL * bM + bL * aM) + qM := by ring
  rw [h1, h2] at hprod
  exact (prodNonabelianTensorSquareEquiv ℒ ℳ).hasSuperdim_iff.mpr hprod

/-- Dimension formula `finrank ((L × M) ⊗ (L × M)) = finrank (L ⊗ L) +
2 * (finrank L^{ab} * finrank M^{ab}) + finrank (M ⊗ M)`. -/
theorem finrank_prodNonabelianTensorSquare :
    Module.finrank F (NonabelianTensor (adjointAction (prodSuperGrading ℒ ℳ))
      (adjointAction (prodSuperGrading ℒ ℳ))) =
      Module.finrank F (NonabelianTensor (adjointAction ℒ) (adjointAction ℒ)) +
        2 * (Module.finrank F (Group.Abelianization ℒ) *
          Module.finrank F (Group.Abelianization ℳ)) +
        Module.finrank F (NonabelianTensor (adjointAction ℳ) (adjointAction ℳ)) := by
  rw [(prodNonabelianTensorSquareEquiv ℒ ℳ).toLinearEquiv.finrank_eq, Module.finrank_prod,
    Module.finrank_prod, Module.finrank_prod, finrank_trivialNonabelianTensor ℒ ℳ,
    finrank_trivialNonabelianTensor ℳ ℒ]
  ring

/-- Specialization of `finrank_prodNonabelianTensorSquare` when `(M, ℳ)` is abelian. -/
theorem finrank_prodNonabelianTensorSquare_of_isAbelian_right (hAbM : IsAbelian ℳ) :
    Module.finrank F (NonabelianTensor (adjointAction (prodSuperGrading ℒ ℳ))
      (adjointAction (prodSuperGrading ℒ ℳ))) =
      Module.finrank F (NonabelianTensor (adjointAction ℒ) (adjointAction ℒ)) +
        2 * (Module.finrank F (Group.Abelianization ℒ) * Module.finrank F M) +
        Module.finrank F M * Module.finrank F M := by
  rw [finrank_prodNonabelianTensorSquare ℒ ℳ,
    (abelianizationEquivOfIsAbelian ℳ hAbM).toLinearEquiv.finrank_eq,
    finrank_abelianNonabelianTensorSquare ℳ hAbM]

end ProdNonabelianTensorSquareDimension

end Papers.arxiv_2209_09514
