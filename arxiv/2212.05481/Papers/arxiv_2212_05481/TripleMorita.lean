module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kevin Aguyar Brix, Pete Gautam, "On strong
   shift equivalence for row-finite graphs and C*-algebras", arXiv:2212.05481v1,
   https://arxiv.org/abs/2212.05481, DOI: https://doi.org/10.2140/involve.2024.17.293. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_05481.Morita

/-!
# Triple Morita Equivalence and Isomorphism Invariance

Formalizes triple Morita equivalence for triples $(A, \alpha, \mathcal{D})$ consisting of a
$C^*$-algebra, a continuous circle action, and a distinguished $*$-subalgebra from
`main.tex` (`arXiv:2212.05481v1`, Section 2, Subsection
*Morita equivalence*), together with $2 \times 2$ matrix linking algebras establishing that
equivariant diagonal-preserving $*$-isomorphisms induce triple Morita equivalence across arbitrary
universes.

## Main declarations

- `AreTripleMoritaEquivalent`, `areTripleMoritaEquivalent_def`,
  `AreTripleMoritaEquivalent.symm`,
  `AreTripleMoritaEquivalent.toAreEquivariantCornerMoritaEquivalent`,
  `AreTripleMoritaEquivalent.toAreDiagonalCornerMoritaEquivalent`,
  `AreTripleMoritaEquivalent.toAreCornerMoritaEquivalent`,
  `AreTripleMoritaEquivalent.of_compressCLM`,
  `AreTripleMoritaEquivalent.of_starAlgEquiv_left`,
  `AreTripleMoritaEquivalent.of_starAlgEquiv_right`,
  `AreTripleMoritaEquivalent.of_starAlgEquiv`, `AreTripleMoritaEquivalent.refl`.
- `AreEquivariantCornerMoritaEquivalent.of_starAlgEquiv`,
  `AreEquivariantCornerMoritaEquivalent.refl`,
  `AreDiagonalCornerMoritaEquivalent.of_starAlgEquiv`,
  `AreDiagonalCornerMoritaEquivalent.refl`, `AreCornerMoritaEquivalent.of_starAlgEquiv`,
  `AreCornerMoritaEquivalent.refl`.
- `not_areCornerMoritaEquivalent_complex_prod`: concrete negative witness showing $\mathbb{C}$ is
  not corner Morita equivalent to $\mathbb{C} \times \mathbb{C}$.

## Source correspondence

- `main.tex` (`arXiv:2212.05481v1`,
  Subsection *Morita equivalence*, lines 158–163):
  - Triple Morita equivalence: `AreTripleMoritaEquivalent`,
    `AreTripleMoritaEquivalent.of_compressCLM`, `AreTripleMoritaEquivalent.of_starAlgEquiv`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2212_05481

open CStarAlgebra Filter Topology
open scoped CStarAlgebra ComplexOrder ComplexStarModule MultiplierAlgebra

universe u₁ u₂

/-! ### Private Universe-Lift and $2 \times 2$ Matrix Linking Helpers -/

section MatrixHelpers

private instance instStarULift {A : Type u₁} [Star A] : Star (ULift.{u₂} A) :=
  ⟨fun x ↦ .up (star x.down)⟩

private instance instStarAddMonoidULift {A : Type u₁} [AddMonoid A] [StarAddMonoid A] :
    StarAddMonoid (ULift.{u₂} A) where
  star_involutive x := ULift.ext (star_star x.down)
  star_add x y := ULift.ext (star_add x.down y.down)

private instance instStarRingULift {A : Type u₁} [NonUnitalNonAssocSemiring A] [StarRing A] :
    StarRing (ULift.{u₂} A) where
  __ := instStarAddMonoidULift
  star_mul x y := ULift.ext (star_mul x.down y.down)

private instance instStarModuleULift {A : Type u₁} [SMul ℂ A] [Star A] [StarModule ℂ A] :
    StarModule ℂ (ULift.{u₂} A) := ⟨fun c x ↦ ULift.ext (star_smul c x.down)⟩

private instance instIsScalarTowerULift {A : Type u₁} [Mul A] [SMul ℂ A] [IsScalarTower ℂ A A] :
    IsScalarTower ℂ (ULift.{u₂} A) (ULift.{u₂} A) :=
  ⟨fun c x y ↦ ULift.ext (smul_assoc c x.down y.down)⟩

private instance instSMulCommClassULift {A : Type u₁} [Mul A] [SMul ℂ A] [SMulCommClass ℂ A A] :
    SMulCommClass ℂ (ULift.{u₂} A) (ULift.{u₂} A) :=
  ⟨fun c x y ↦ ULift.ext (smul_comm c x.down y.down)⟩

private instance instCStarRingULift {A : Type u₁} [NonUnitalCStarAlgebra A] :
    CStarRing (ULift.{u₂} A) := ⟨fun x ↦ CStarRing.norm_mul_self_le x.down⟩

private noncomputable instance instNonUnitalCStarAlgebraULift
    {A : Type u₁} [NonUnitalCStarAlgebra A] : NonUnitalCStarAlgebra (ULift.{u₂} A) where

private def uliftStarAlgEquiv {A : Type u₁} [NonUnitalCStarAlgebra A] : A ≃⋆ₐ[ℂ] ULift.{u₂} A where
  toFun := ULift.up; invFun := ULift.down; left_inv _ := rfl; right_inv _ := rfl
  map_mul' _ _ := rfl; map_add' _ _ := rfl; map_star' _ := rfl; map_smul' _ _ := rfl

private lemma isStarProjection_congr {C₀ C : Type*}
    [NonUnitalCStarAlgebra C₀] [NonUnitalCStarAlgebra C]
    (u : C₀ ≃⋆ₐ[ℂ] C) {P : 𝓜(ℂ, C₀)} (hP : IsStarProjection P) :
    IsStarProjection (DoubleCentralizer.congr u P) where
  isIdempotentElem := by
    change DoubleCentralizer.congr u P * DoubleCentralizer.congr u P =
      DoubleCentralizer.congr u P
    rw [← map_mul, hP.isIdempotentElem.eq]
  isSelfAdjoint := by
    change star (DoubleCentralizer.congr u P) = DoubleCentralizer.congr u P
    rw [← map_star, hP.isSelfAdjoint.star_eq]

private lemma isFullProjection_congr {C₀ C : Type*}
    [NonUnitalCStarAlgebra C₀] [NonUnitalCStarAlgebra C]
    (u : C₀ ≃⋆ₐ[ℂ] C) {P : 𝓜(ℂ, C₀)} (hP : P.IsFullProjection) :
    (DoubleCentralizer.congr u P).IsFullProjection := by
  refine ⟨isStarProjection_congr u hP.isStarProjection, ?_⟩
  let Q := DoubleCentralizer.congr u P
  let I : TwoSidedIdeal C₀ := Q.idealGen.comap u.toNonUnitalStarAlgHom
  have hI_set : (I : Set C₀) = u ⁻¹' (Q.idealGen : Set C) :=
    Set.ext fun _ ↦ TwoSidedIdeal.mem_comap u.toNonUnitalStarAlgHom
  have hI_closed : IsClosed (I : Set C₀) :=
    hI_set ▸ (DoubleCentralizer.isClosed_idealGen Q).preimage (StarAlgEquiv.isometry u).continuous
  have hPI : P.idealGen ≤ I := by
    rw [DoubleCentralizer.idealGen_def, TwoSidedIdeal.closedSpan_le_iff]
    rintro _ ⟨x, y, rfl⟩
    rw [SetLike.mem_coe, TwoSidedIdeal.mem_comap]
    change u (x * P.fst y) ∈ Q.idealGen
    rw [map_mul, show u (P.fst y) = Q.fst (u y) by simp [Q]]
    exact Q.mul_fst_mem_idealGen (u x) (u y)
  have hI_top : I = ⊤ := top_unique (hP.idealGen_eq_top ▸ hPI)
  refine top_unique fun c _ ↦ ?_
  have hmem : u.symm c ∈ I := hI_top ▸ trivial
  rw [TwoSidedIdeal.mem_comap] at hmem
  simpa using hmem

private lemma areComplementaryProjections_congr {C₀ C : Type*}
    [NonUnitalCStarAlgebra C₀] [NonUnitalCStarAlgebra C]
    (u : C₀ ≃⋆ₐ[ℂ] C) {P₁ P₂ : 𝓜(ℂ, C₀)}
    (h : DoubleCentralizer.AreComplementaryProjections P₁ P₂) :
    DoubleCentralizer.AreComplementaryProjections
      (DoubleCentralizer.congr u P₁) (DoubleCentralizer.congr u P₂) :=
  ⟨isStarProjection_congr u h.1, isStarProjection_congr u h.2.1, by
    rw [← map_add, h.2.2, map_one]⟩

private def multiplierCornerEquiv {C₀ C : Type*}
    [NonUnitalCStarAlgebra C₀] [NonUnitalCStarAlgebra C]
    (u : C₀ ≃⋆ₐ[ℂ] C) {P : 𝓜(ℂ, C₀)} (hP : IsStarProjection P) :
    hP.multiplierCorner ≃⋆ₐ[ℂ] (isStarProjection_congr u hP).multiplierCorner where
  toFun x := ⟨u x, by
    rw [IsStarProjection.mem_multiplierCorner_iff]
    have hx := (hP.mem_multiplierCorner_iff).mp x.2
    simp only [DoubleCentralizer.congr_apply_fst, DoubleCentralizer.congr_apply_snd,
      u.symm_apply_apply]
    exact ⟨congrArg u hx.1, congrArg u hx.2⟩⟩
  invFun y := ⟨u.symm y, by
    rw [IsStarProjection.mem_multiplierCorner_iff]
    have hy := ((isStarProjection_congr u hP).mem_multiplierCorner_iff).mp y.2
    rw [DoubleCentralizer.congr_apply_fst, DoubleCentralizer.congr_apply_snd] at hy
    exact ⟨(u.symm_apply_apply _).symm.trans (congrArg u.symm hy.1),
      (u.symm_apply_apply _).symm.trans (congrArg u.symm hy.2)⟩⟩
  left_inv x := Subtype.ext (u.symm_apply_apply x)
  right_inv y := Subtype.ext (u.apply_symm_apply y)
  map_mul' _ _ := Subtype.ext (map_mul u _ _)
  map_add' _ _ := Subtype.ext (map_add u _ _)
  map_star' _ := Subtype.ext (map_star u _)
  map_smul' _ _ := Subtype.ext (map_smul u _ _)

private lemma congr_fst_image_map {C₀ C : Type*}
    [NonUnitalCStarAlgebra C₀] [NonUnitalCStarAlgebra C]
    (u : C₀ ≃⋆ₐ[ℂ] C) (P : 𝓜(ℂ, C₀)) (S : NonUnitalStarSubalgebra ℂ C₀) :
    (DoubleCentralizer.congr u P).fst '' (S.map u.toNonUnitalStarAlgHom : Set C) =
      u '' (P.fst '' (S : Set C₀)) := by
  ext c
  simp only [Set.mem_image, NonUnitalStarSubalgebra.coe_map]
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨P.fst x, ⟨x, hx, rfl⟩, by simp⟩
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨u x, ⟨x, hx, rfl⟩, by simp⟩

private noncomputable def matrixSingleCLM {A : Type*} [NonUnitalCStarAlgebra A]
    (r s : Fin 2) : A →L[ℂ] CStarMatrix (Fin 2) (Fin 2) A :=
  CStarMatrix.ofMatrixL.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i : Fin 2 ↦ ContinuousLinearMap.pi fun j : Fin 2 ↦
      if i = r ∧ j = s then ContinuousLinearMap.id ℂ A else 0)

private noncomputable def matrixSingle {A : Type*} [Zero A] (r s : Fin 2) (a : A) :
    CStarMatrix (Fin 2) (Fin 2) A :=
  CStarMatrix.ofMatrix fun i j ↦ if i = r ∧ j = s then a else 0

private lemma matrixSingle_apply {A : Type*} [Zero A] (r s i j : Fin 2) (a : A) :
    matrixSingle r s a i j = if i = r ∧ j = s then a else 0 := rfl

private lemma matrixSingle_eq_clm {A : Type*} [NonUnitalCStarAlgebra A] (r s : Fin 2) :
    matrixSingle (A := A) r s = matrixSingleCLM r s := by
  funext a; ext i j
  change (if i = r ∧ j = s then a else 0) =
    (if i = r ∧ j = s then ContinuousLinearMap.id ℂ A else 0) a
  by_cases hij : i = r ∧ j = s <;> simp [hij]

private lemma continuous_matrixSingle {A : Type*} [NonUnitalCStarAlgebra A]
    (r s : Fin 2) : Continuous (matrixSingle (A := A) r s) := by
  rw [matrixSingle_eq_clm]
  exact (matrixSingleCLM r s).continuous

private lemma matrixSingle_mul_matrixSingle {A : Type*} [NonUnitalCStarAlgebra A]
    (r k s : Fin 2) (a b : A) :
    matrixSingle r k a * matrixSingle k s b = matrixSingle r s (a * b) := by
  ext i j
  rw [CStarMatrix.mul_apply, Fin.sum_univ_two]
  fin_cases k <;> fin_cases r <;> fin_cases s <;> fin_cases i <;> fin_cases j <;>
    simp [matrixSingle_apply]

private lemma sum_matrixSingle_eq {A : Type*} [AddCommMonoid A]
    (Z : CStarMatrix (Fin 2) (Fin 2) A) :
    Z = matrixSingle 0 0 (Z 0 0) + matrixSingle 0 1 (Z 0 1) +
      matrixSingle 1 0 (Z 1 0) + matrixSingle 1 1 (Z 1 1) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [matrixSingle_apply]

private noncomputable def matrixDiagProjCLML {A : Type*} [NonUnitalCStarAlgebra A]
    (k : Fin 2) : CStarMatrix (Fin 2) (Fin 2) A →L[ℂ] CStarMatrix (Fin 2) (Fin 2) A :=
  (CStarMatrix.ofMatrixL.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i : Fin 2 ↦ ContinuousLinearMap.pi fun j : Fin 2 ↦
      if i = k then
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ A) j).comp
          (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ Fin 2 → A) k)
      else 0)).comp CStarMatrix.ofMatrixL.symm.toContinuousLinearMap

private noncomputable def matrixDiagProjCLMR {A : Type*} [NonUnitalCStarAlgebra A]
    (k : Fin 2) : CStarMatrix (Fin 2) (Fin 2) A →L[ℂ] CStarMatrix (Fin 2) (Fin 2) A :=
  (CStarMatrix.ofMatrixL.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i : Fin 2 ↦ ContinuousLinearMap.pi fun j : Fin 2 ↦
      if j = k then
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ A) k).comp
          (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ Fin 2 → A) i)
      else 0)).comp CStarMatrix.ofMatrixL.symm.toContinuousLinearMap

private lemma matrixDiagProjCLML_apply {A : Type*} [NonUnitalCStarAlgebra A]
    (k : Fin 2) (M : CStarMatrix (Fin 2) (Fin 2) A) (i j : Fin 2) :
    matrixDiagProjCLML k M i j = if i = k then M k j else 0 := by
  change (if i = k then _ else (0 : Matrix (Fin 2) (Fin 2) A →L[ℂ] A))
    (CStarMatrix.ofMatrixL.symm M) = _
  by_cases hi : i = k <;> simp [hi]; rfl

private lemma matrixDiagProjCLMR_apply {A : Type*} [NonUnitalCStarAlgebra A]
    (k : Fin 2) (M : CStarMatrix (Fin 2) (Fin 2) A) (i j : Fin 2) :
    matrixDiagProjCLMR k M i j = if j = k then M i k else 0 := by
  change (if j = k then _ else (0 : Matrix (Fin 2) (Fin 2) A →L[ℂ] A))
    (CStarMatrix.ofMatrixL.symm M) = _
  by_cases hj : j = k <;> simp [hj]; rfl

private noncomputable def matrixDiagProj {A : Type*} [NonUnitalCStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] (k : Fin 2) :
    𝓜(ℂ, CStarMatrix (Fin 2) (Fin 2) A) where
  fst := matrixDiagProjCLML k
  snd := matrixDiagProjCLMR k
  central M N := by
    ext i j
    rw [CStarMatrix.mul_apply, CStarMatrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two,
      matrixDiagProjCLMR_apply, matrixDiagProjCLMR_apply,
      matrixDiagProjCLML_apply, matrixDiagProjCLML_apply]
    fin_cases k <;> simp

private lemma matrixDiagProj_fst_apply {A : Type*} [NonUnitalCStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] (k : Fin 2) (M : CStarMatrix (Fin 2) (Fin 2) A)
    (i j : Fin 2) :
    (matrixDiagProj k).fst M i j = if i = k then M k j else 0 :=
  matrixDiagProjCLML_apply k M i j

private lemma matrixDiagProj_snd_apply {A : Type*} [NonUnitalCStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] (k : Fin 2) (M : CStarMatrix (Fin 2) (Fin 2) A)
    (i j : Fin 2) :
    (matrixDiagProj k).snd M i j = if j = k then M i k else 0 :=
  matrixDiagProjCLMR_apply k M i j

private lemma isStarProjection_matrixDiagProj {A : Type*} [NonUnitalCStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] (k : Fin 2) :
    IsStarProjection (matrixDiagProj (A := A) k) where
  isIdempotentElem := by
    refine DoubleCentralizer.ext_fst_snd (fun M ↦ ?_) (fun M ↦ ?_)
    · ext i j
      change (matrixDiagProj k).fst ((matrixDiagProj k).fst M) i j = (matrixDiagProj k).fst M i j
      rw [matrixDiagProj_fst_apply]
      by_cases h : i = k <;> simp [h, matrixDiagProj_fst_apply]
    · ext i j
      change (matrixDiagProj k).snd ((matrixDiagProj k).snd M) i j = (matrixDiagProj k).snd M i j
      rw [matrixDiagProj_snd_apply]
      by_cases h : j = k <;> simp [h, matrixDiagProj_snd_apply]
  isSelfAdjoint := by
    refine DoubleCentralizer.ext_fst_snd (fun M ↦ ?_) (fun M ↦ ?_)
    · ext i j
      simp only [DoubleCentralizer.star_fst, CStarMatrix.star_apply,
        matrixDiagProj_snd_apply, matrixDiagProj_fst_apply]
      by_cases h : i = k <;> simp [h]
    · ext i j
      simp only [DoubleCentralizer.star_snd, CStarMatrix.star_apply,
        matrixDiagProj_fst_apply, matrixDiagProj_snd_apply]
      by_cases h : j = k <;> simp [h]

private lemma isFullProjection_matrixDiagProj {A : Type*} [NonUnitalCStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] (k : Fin 2) :
    (matrixDiagProj (A := A) k).IsFullProjection := by
  refine ⟨isStarProjection_matrixDiagProj k, top_unique fun Z _ ↦ ?_⟩
  let I := (matrixDiagProj (A := A) k).idealGen
  have hsingle (r s : Fin 2) (a : A) : matrixSingle r s a ∈ I := by
    have hl := CStarAlgebra.increasingApproximateUnit A
    have := hl.neBot
    have hlim : Tendsto (fun e : A ↦ matrixSingle r s (e * a))
        (CStarAlgebra.approximateUnit A) (𝓝 (matrixSingle r s a)) :=
      (continuous_matrixSingle r s).tendsto a |>.comp (hl.tendsto_mul_right a)
    refine (DoubleCentralizer.isClosed_idealGen _).mem_of_tendsto hlim
      (Eventually.of_forall fun e ↦ ?_)
    have hfst : (matrixDiagProj (A := A) k).fst (matrixSingle k s a) = matrixSingle k s a := by
      ext i j
      rw [matrixDiagProj_fst_apply, matrixSingle_apply, matrixSingle_apply]
      by_cases hik : i = k <;> simp [hik]
    have hprod : matrixSingle r s (e * a) =
        matrixSingle r k e * (matrixDiagProj (A := A) k).fst (matrixSingle k s a) := by
      rw [hfst, matrixSingle_mul_matrixSingle]
    rw [hprod]
    exact (matrixDiagProj (A := A) k).mul_fst_mem_idealGen _ _
  rw [sum_matrixSingle_eq Z]
  exact I.add_mem (I.add_mem (I.add_mem (hsingle 0 0 (Z 0 0)) (hsingle 0 1 (Z 0 1)))
    (hsingle 1 0 (Z 1 0))) (hsingle 1 1 (Z 1 1))

private lemma areComplementaryProjections_matrixDiagProj {A : Type*} [NonUnitalCStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] :
    DoubleCentralizer.AreComplementaryProjections
      (matrixDiagProj (A := A) 0) (matrixDiagProj (A := A) 1) := by
  refine ⟨isStarProjection_matrixDiagProj 0, isStarProjection_matrixDiagProj 1, ?_⟩
  refine DoubleCentralizer.ext_fst_snd (fun M ↦ ?_) (fun M ↦ ?_)
  · ext i j
    change (matrixDiagProj 0).fst M i j + (matrixDiagProj 1).fst M i j = M i j
    rw [matrixDiagProj_fst_apply, matrixDiagProj_fst_apply]
    fin_cases i <;> simp
  · ext i j
    change (matrixDiagProj 0).snd M i j + (matrixDiagProj 1).snd M i j = M i j
    rw [matrixDiagProj_snd_apply, matrixDiagProj_snd_apply]
    fin_cases j <;> simp

private noncomputable def matrixCornerEquiv {A : Type*} [NonUnitalCStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] (k : Fin 2) :
    A ≃⋆ₐ[ℂ] (isStarProjection_matrixDiagProj (A := A) k).multiplierCorner where
  toFun a := ⟨matrixSingle k k a, by
    rw [IsStarProjection.mem_multiplierCorner_iff]
    refine ⟨?_, ?_⟩ <;> ext i j
    · rw [matrixDiagProj_fst_apply, matrixSingle_apply, matrixSingle_apply]
      by_cases hik : i = k <;> simp [hik]
    · rw [matrixDiagProj_snd_apply, matrixSingle_apply, matrixSingle_apply]
      by_cases hjk : j = k <;> simp [hjk]⟩
  invFun M := (M : CStarMatrix (Fin 2) (Fin 2) A) k k
  left_inv a := by simp [matrixSingle_apply]
  right_inv M := Subtype.ext <| by
    have hM := (isStarProjection_matrixDiagProj (A := A) k).mem_multiplierCorner_iff.mp M.2
    ext i j
    change matrixSingle k k ((M : CStarMatrix (Fin 2) (Fin 2) A) k k) i j =
      (M : CStarMatrix (Fin 2) (Fin 2) A) i j
    rw [matrixSingle_apply]
    have h1 := congrFun (congrFun hM.1 i) j
    have h2 := congrFun (congrFun hM.2 i) j
    rw [matrixDiagProj_fst_apply] at h1
    rw [matrixDiagProj_snd_apply] at h2
    by_cases hik : i = k <;> by_cases hjk : j = k
    · simp [hik, hjk]
    · simp only [hik, hjk, and_false, ite_false]
      simp only [hjk, ite_false] at h2; rw [hik] at h2; exact h2
    · simp only [hik, hjk, false_and, ite_false]
      simp only [hik, ite_false] at h1; rw [hjk] at h1; exact h1
    · simp only [hik, hjk, and_false, ite_false]
      simp only [hik, ite_false] at h1; exact h1
  map_mul' a b := Subtype.ext (matrixSingle_mul_matrixSingle k k k a b).symm
  map_add' a b := Subtype.ext <| by
    ext i j
    change matrixSingle k k (a + b) i j = (matrixSingle k k a + matrixSingle k k b) i j
    by_cases h : i = k ∧ j = k <;> simp [matrixSingle_apply, h]
  map_star' a := Subtype.ext <| by
    ext i j
    change matrixSingle k k (star a) i j = (star (matrixSingle k k a)) i j
    rw [CStarMatrix.star_apply, matrixSingle_apply, matrixSingle_apply]
    by_cases h : i = k ∧ j = k
    · simp [h]
    · have h' : ¬ (j = k ∧ i = k) := fun hji ↦ h ⟨hji.2, hji.1⟩
      simp [h, h']
  map_smul' c a := Subtype.ext <| by
    ext i j
    change matrixSingle k k (c • a) i j = (c • matrixSingle k k a) i j
    by_cases h : i = k ∧ j = k <;> simp [matrixSingle_apply, h]

private noncomputable def matrixEntrywiseAction {A : Type*} [NonUnitalCStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] (α : TauCeti.CStarAction Circle A) :
    TauCeti.CStarAction Circle (CStarMatrix (Fin 2) (Fin 2) A) where
  toMonoidHom :=
    { toFun z :=
        { CStarMatrix.mapₙₐ (α z).toNonUnitalStarAlgHom with
          invFun := CStarMatrix.mapₙₐ (α z⁻¹).toNonUnitalStarAlgHom
          left_inv M := by ext i j; simp
          right_inv M := by ext i j; simp }
      map_one' := by ext M i j; simp
      map_mul' z w := by ext M i j; simp [TauCeti.CStarAction.mul_apply] }
  continuous_orbit M := by
    change Continuous (CStarMatrix.ofMatrixL ∘
      fun z : Circle ↦ fun i j : Fin 2 ↦ α z (M i j))
    exact CStarMatrix.ofMatrixL.continuous.comp
      (continuous_pi fun i ↦ continuous_pi fun j ↦ α.continuous_orbit (M i j))

private lemma matrixEntrywiseAction_apply {A : Type*} [NonUnitalCStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] (α : TauCeti.CStarAction Circle A)
    (z : Circle) (M : CStarMatrix (Fin 2) (Fin 2) A) (i j : Fin 2) :
    matrixEntrywiseAction α z M i j = α z (M i j) := rfl

private def matrixDiagSubalgebraOf {A : Type*} [NonUnitalCStarAlgebra A]
    (D : NonUnitalStarSubalgebra ℂ A) :
    NonUnitalStarSubalgebra ℂ (CStarMatrix (Fin 2) (Fin 2) A) where
  carrier := {M | M 0 0 ∈ D ∧ M 1 1 ∈ D ∧ M 0 1 = 0 ∧ M 1 0 = 0}
  mul_mem' {M N} hM hN := by
    change (M * N) 0 0 ∈ D ∧ (M * N) 1 1 ∈ D ∧ (M * N) 0 1 = 0 ∧ (M * N) 1 0 = 0
    have hmul (i j : Fin 2) : (M * N) i j = M i 0 * N 0 j + M i 1 * N 1 j := by
      rw [CStarMatrix.mul_apply, Fin.sum_univ_two]
    rw [hmul 0 0, hmul 1 1, hmul 0 1, hmul 1 0, hM.2.2.1, hM.2.2.2, hN.2.2.1, hN.2.2.2]
    refine ⟨?_, ?_, by simp, by simp⟩
    · simpa using D.mul_mem hM.1 hN.1
    · simpa using D.mul_mem hM.2.1 hN.2.1
  add_mem' {_ _} hM hN :=
    ⟨D.add_mem hM.1 hN.1, D.add_mem hM.2.1 hN.2.1,
      by simp [hM.2.2.1, hN.2.2.1], by simp [hM.2.2.2, hN.2.2.2]⟩
  zero_mem' := ⟨D.zero_mem, D.zero_mem, rfl, rfl⟩
  smul_mem' c {_} hM :=
    ⟨D.smul_mem c hM.1, D.smul_mem c hM.2.1,
      by simp [hM.2.2.1], by simp [hM.2.2.2]⟩
  star_mem' {M} hM :=
    ⟨by rw [CStarMatrix.star_apply]; exact D.star_mem' hM.1,
      by rw [CStarMatrix.star_apply]; exact D.star_mem' hM.2.1,
      by rw [CStarMatrix.star_apply, hM.2.2.2, star_zero],
      by rw [CStarMatrix.star_apply, hM.2.2.1, star_zero]⟩

private lemma fst_image_matrixDiagSubalgebraOf {A : Type*} [NonUnitalCStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] (D : NonUnitalStarSubalgebra ℂ A) (k : Fin 2) :
    (matrixDiagProj (A := A) k).fst '' (matrixDiagSubalgebraOf D : Set _) =
      (matrixSingle k k) '' (D : Set A) := by
  ext Z
  refine ⟨?_, ?_⟩
  · rintro ⟨M, hM, rfl⟩
    fin_cases k
    · refine ⟨M 0 0, hM.1, ?_⟩
      ext i j
      fin_cases i <;> fin_cases j <;> simp [matrixDiagProj_fst_apply, matrixSingle_apply, hM.2.2.1]
    · refine ⟨M 1 1, hM.2.1, ?_⟩
      ext i j
      fin_cases i <;> fin_cases j <;> simp [matrixDiagProj_fst_apply, matrixSingle_apply, hM.2.2.2]
  · rintro ⟨d, hd, rfl⟩
    refine ⟨matrixSingle k k d, ?_, ?_⟩
    · fin_cases k
      · exact ⟨by simpa [matrixSingle_apply] using hd, by simp [matrixSingle_apply],
          by simp [matrixSingle_apply], by simp [matrixSingle_apply]⟩
      · exact ⟨by simp [matrixSingle_apply], by simpa [matrixSingle_apply] using hd,
          by simp [matrixSingle_apply], by simp [matrixSingle_apply]⟩
    · ext i j
      rw [matrixDiagProj_fst_apply, matrixSingle_apply, matrixSingle_apply]
      by_cases hik : i = k <;> simp [hik]

end MatrixHelpers

/-! ### Triple Morita Equivalence and Isomorphism Invariance -/

section TripleMorita

/-- Two triples $(A_1, \alpha_1, \mathcal{D}_1)$ and $(A_2, \alpha_2, \mathcal{D}_2)$ consisting
of a (possibly non-unital) complex $C^*$-algebra, a continuous circle action, and a distinguished
$*$-subalgebra are *Morita equivalent* if there exist a linking $C^*$-algebra $C$, complementary
full projections $P_1, P_2 \in M(C)$, a circle action $\gamma : \mathbb{T} \curvearrowright C$,
a distinguished $*$-subalgebra $\mathcal{D}(C) \subseteq C$, and $*$-isomorphisms
$\pi_i : A_i \simeq_{\star} P_i C P_i$ that are both $\alpha_i$-$\gamma$-equivariant and
diagonal-preserving ($\pi_i(\mathcal{D}_i) = P_i \mathcal{D}(C)$). -/
@[expose] def AreTripleMoritaEquivalent {A₁ : Type u₁} {A₂ : Type u₂}
    [NonUnitalCStarAlgebra A₁] [NonUnitalCStarAlgebra A₂]
    (α₁ : TauCeti.CStarAction Circle A₁) (D₁ : NonUnitalStarSubalgebra ℂ A₁)
    (α₂ : TauCeti.CStarAction Circle A₂) (D₂ : NonUnitalStarSubalgebra ℂ A₂) : Prop :=
  ∃ (C : Type (max u₁ u₂)) (_ : NonUnitalCStarAlgebra C) (P₁ P₂ : 𝓜(ℂ, C))
    (hP₁ : P₁.IsFullProjection) (hP₂ : P₂.IsFullProjection),
    DoubleCentralizer.AreComplementaryProjections P₁ P₂ ∧
      ∃ (γ : TauCeti.CStarAction Circle C) (DC : NonUnitalStarSubalgebra ℂ C)
        (π₁ : A₁ ≃⋆ₐ[ℂ] hP₁.isStarProjection.multiplierCorner)
        (π₂ : A₂ ≃⋆ₐ[ℂ] hP₂.isStarProjection.multiplierCorner),
        (∀ (z : Circle) (a₁ : A₁), (π₁ (α₁ z a₁) : C) = γ z (π₁ a₁ : C)) ∧
          (∀ (z : Circle) (a₂ : A₂), (π₂ (α₂ z a₂) : C) = γ z (π₂ a₂ : C)) ∧
          Subtype.val '' (π₁ '' (D₁ : Set A₁)) = P₁.fst '' (DC : Set C) ∧
          Subtype.val '' (π₂ '' (D₂ : Set A₂)) = P₂.fst '' (DC : Set C)

/-- Definitional unfolding of `AreTripleMoritaEquivalent`. -/
theorem areTripleMoritaEquivalent_def {A₁ : Type u₁} {A₂ : Type u₂}
    [NonUnitalCStarAlgebra A₁] [NonUnitalCStarAlgebra A₂]
    (α₁ : TauCeti.CStarAction Circle A₁) (D₁ : NonUnitalStarSubalgebra ℂ A₁)
    (α₂ : TauCeti.CStarAction Circle A₂) (D₂ : NonUnitalStarSubalgebra ℂ A₂) :
    AreTripleMoritaEquivalent α₁ D₁ α₂ D₂ ↔
      ∃ (C : Type (max u₁ u₂)) (_ : NonUnitalCStarAlgebra C) (P₁ P₂ : 𝓜(ℂ, C))
        (hP₁ : P₁.IsFullProjection) (hP₂ : P₂.IsFullProjection),
        DoubleCentralizer.AreComplementaryProjections P₁ P₂ ∧
          ∃ (γ : TauCeti.CStarAction Circle C) (DC : NonUnitalStarSubalgebra ℂ C)
            (π₁ : A₁ ≃⋆ₐ[ℂ] hP₁.isStarProjection.multiplierCorner)
            (π₂ : A₂ ≃⋆ₐ[ℂ] hP₂.isStarProjection.multiplierCorner),
            (∀ (z : Circle) (a₁ : A₁), (π₁ (α₁ z a₁) : C) = γ z (π₁ a₁ : C)) ∧
              (∀ (z : Circle) (a₂ : A₂), (π₂ (α₂ z a₂) : C) = γ z (π₂ a₂ : C)) ∧
              Subtype.val '' (π₁ '' (D₁ : Set A₁)) = P₁.fst '' (DC : Set C) ∧
              Subtype.val '' (π₂ '' (D₂ : Set A₂)) = P₂.fst '' (DC : Set C) :=
  Iff.rfl

/-- Symmetry of `AreTripleMoritaEquivalent`. -/
@[symm]
theorem AreTripleMoritaEquivalent.symm {A₁ : Type u₁} {A₂ : Type u₂}
    [NonUnitalCStarAlgebra A₁] [NonUnitalCStarAlgebra A₂]
    {α₁ : TauCeti.CStarAction Circle A₁} {D₁ : NonUnitalStarSubalgebra ℂ A₁}
    {α₂ : TauCeti.CStarAction Circle A₂} {D₂ : NonUnitalStarSubalgebra ℂ A₂}
    (h : AreTripleMoritaEquivalent α₁ D₁ α₂ D₂) :
    AreTripleMoritaEquivalent α₂ D₂ α₁ D₁ := by
  rcases h with ⟨C, _, P₁, P₂, hP₁, hP₂, hComp, γ, DC, π₁, π₂, hα₁, hα₂, hD₁, hD₂⟩
  exact ⟨C, inferInstance, P₂, P₁, hP₂, hP₁, hComp.symm, γ, DC, π₂, π₁, hα₂, hα₁, hD₂, hD₁⟩

/-- Forgetting the distinguished subalgebras reduces triple Morita equivalence to equivariant corner
Morita equivalence. -/
theorem AreTripleMoritaEquivalent.toAreEquivariantCornerMoritaEquivalent
    {A₁ : Type u₁} {A₂ : Type u₂} [NonUnitalCStarAlgebra A₁] [NonUnitalCStarAlgebra A₂]
    {α₁ : TauCeti.CStarAction Circle A₁} {D₁ : NonUnitalStarSubalgebra ℂ A₁}
    {α₂ : TauCeti.CStarAction Circle A₂} {D₂ : NonUnitalStarSubalgebra ℂ A₂}
    (h : AreTripleMoritaEquivalent α₁ D₁ α₂ D₂) :
    AreEquivariantCornerMoritaEquivalent α₁ α₂ := by
  rcases h with ⟨C, _, P₁, P₂, hP₁, hP₂, hComp, γ, _, π₁, π₂, hα₁, hα₂, _, _⟩
  exact ⟨C, inferInstance, P₁, P₂, hP₁, hP₂, hComp, γ, π₁, π₂, hα₁, hα₂⟩

/-- Forgetting the circle actions reduces triple Morita equivalence to diagonal corner Morita
equivalence. -/
theorem AreTripleMoritaEquivalent.toAreDiagonalCornerMoritaEquivalent
    {A₁ : Type u₁} {A₂ : Type u₂} [NonUnitalCStarAlgebra A₁] [NonUnitalCStarAlgebra A₂]
    {α₁ : TauCeti.CStarAction Circle A₁} {D₁ : NonUnitalStarSubalgebra ℂ A₁}
    {α₂ : TauCeti.CStarAction Circle A₂} {D₂ : NonUnitalStarSubalgebra ℂ A₂}
    (h : AreTripleMoritaEquivalent α₁ D₁ α₂ D₂) :
    AreDiagonalCornerMoritaEquivalent D₁ D₂ := by
  rcases h with ⟨C, _, P₁, P₂, hP₁, hP₂, hComp, _, DC, π₁, π₂, _, _, hD₁, hD₂⟩
  exact ⟨C, inferInstance, P₁, P₂, hP₁, hP₂, hComp, DC, π₁, π₂, hD₁, hD₂⟩

/-- Forgetting both the circle actions and the distinguished subalgebras reduces triple Morita
equivalence to corner Morita equivalence. -/
theorem AreTripleMoritaEquivalent.toAreCornerMoritaEquivalent
    {A₁ : Type u₁} {A₂ : Type u₂} [NonUnitalCStarAlgebra A₁] [NonUnitalCStarAlgebra A₂]
    {α₁ : TauCeti.CStarAction Circle A₁} {D₁ : NonUnitalStarSubalgebra ℂ A₁}
    {α₂ : TauCeti.CStarAction Circle A₂} {D₂ : NonUnitalStarSubalgebra ℂ A₂}
    (h : AreTripleMoritaEquivalent α₁ D₁ α₂ D₂) :
    AreCornerMoritaEquivalent A₁ A₂ :=
  h.toAreEquivariantCornerMoritaEquivalent.toAreCornerMoritaEquivalent

/-- Construct `AreTripleMoritaEquivalent` from compression equalities
$\pi_i(\mathcal{D}_i) = P_i \mathcal{D}(C) P_i$ whenever $P_1, P_2$ commute pointwise with
$\mathcal{D}(C)$. -/
theorem AreTripleMoritaEquivalent.of_compressCLM
    {A₁ : Type u₁} {A₂ : Type u₂} [NonUnitalCStarAlgebra A₁] [NonUnitalCStarAlgebra A₂]
    {α₁ : TauCeti.CStarAction Circle A₁} {D₁ : NonUnitalStarSubalgebra ℂ A₁}
    {α₂ : TauCeti.CStarAction Circle A₂} {D₂ : NonUnitalStarSubalgebra ℂ A₂}
    (C : Type (max u₁ u₂)) [NonUnitalCStarAlgebra C]
    (P₁ P₂ : 𝓜(ℂ, C)) (hP₁ : P₁.IsFullProjection) (hP₂ : P₂.IsFullProjection)
    (hComp : DoubleCentralizer.AreComplementaryProjections P₁ P₂)
    (γ : TauCeti.CStarAction Circle C) (DC : NonUnitalStarSubalgebra ℂ C)
    (π₁ : A₁ ≃⋆ₐ[ℂ] hP₁.isStarProjection.multiplierCorner)
    (π₂ : A₂ ≃⋆ₐ[ℂ] hP₂.isStarProjection.multiplierCorner)
    (hα₁ : ∀ (z : Circle) (a₁ : A₁), (π₁ (α₁ z a₁) : C) = γ z (π₁ a₁ : C))
    (hα₂ : ∀ (z : Circle) (a₂ : A₂), (π₂ (α₂ z a₂) : C) = γ z (π₂ a₂ : C))
    (hcomm₁ : ∀ d ∈ DC, P₁.fst d = P₁.snd d)
    (hcomm₂ : ∀ d ∈ DC, P₂.fst d = P₂.snd d)
    (hD₁ : Subtype.val '' (π₁ '' (D₁ : Set A₁)) =
      hP₁.isStarProjection.compressCLM '' (DC : Set C))
    (hD₂ : Subtype.val '' (π₂ '' (D₂ : Set A₂)) =
      hP₂.isStarProjection.compressCLM '' (DC : Set C)) :
    AreTripleMoritaEquivalent α₁ D₁ α₂ D₂ :=
  ⟨C, inferInstance, P₁, P₂, hP₁, hP₂, hComp, γ, DC, π₁, π₂, hα₁, hα₂,
    hD₁.trans (fst_image_eq_compressCLM_image_of_commute hP₁.isStarProjection hcomm₁).symm,
    hD₂.trans (fst_image_eq_compressCLM_image_of_commute hP₂.isStarProjection hcomm₂).symm⟩

/-- Transfer `AreTripleMoritaEquivalent` along an equivariant diagonal-preserving $*$-isomorphism on
the left. -/
theorem AreTripleMoritaEquivalent.of_starAlgEquiv_left
    {A₁ B₁ : Type u₁} {A₂ : Type u₂}
    [NonUnitalCStarAlgebra A₁] [NonUnitalCStarAlgebra B₁] [NonUnitalCStarAlgebra A₂]
    {α₁ : TauCeti.CStarAction Circle A₁} {D₁ : NonUnitalStarSubalgebra ℂ A₁}
    {β₁ : TauCeti.CStarAction Circle B₁} {D₁' : NonUnitalStarSubalgebra ℂ B₁}
    {α₂ : TauCeti.CStarAction Circle A₂} {D₂ : NonUnitalStarSubalgebra ℂ A₂}
    (e : B₁ ≃⋆ₐ[ℂ] A₁)
    (he_act : ∀ (z : Circle) (b : B₁), e (β₁ z b) = α₁ z (e b))
    (he_diag : D₁'.map e.toNonUnitalStarAlgHom = D₁)
    (h : AreTripleMoritaEquivalent α₁ D₁ α₂ D₂) :
    AreTripleMoritaEquivalent β₁ D₁' α₂ D₂ := by
  rcases h with ⟨C, _, P₁, P₂, hP₁, hP₂, hComp, γ, DC, π₁, π₂, hα₁, hα₂, hD₁, hD₂⟩
  refine ⟨C, inferInstance, P₁, P₂, hP₁, hP₂, hComp, γ, DC, e.trans π₁, π₂, ?_, hα₂, ?_, hD₂⟩
  · intro z b
    change (π₁ (e (β₁ z b)) : C) = γ z (π₁ (e b) : C)
    rw [he_act z b, hα₁ z (e b)]
  · have he_set : e '' (D₁' : Set B₁) = (D₁ : Set A₁) := by
      simpa [NonUnitalStarSubalgebra.coe_map] using congrArg SetLike.coe he_diag
    rw [show (e.trans π₁) '' (D₁' : Set B₁) = π₁ '' (e '' (D₁' : Set B₁)) from
      (Set.image_image π₁ e (D₁' : Set B₁)).symm, he_set, hD₁]

/-- Transfer `AreTripleMoritaEquivalent` along an equivariant diagonal-preserving $*$-isomorphism on
the right. -/
theorem AreTripleMoritaEquivalent.of_starAlgEquiv_right
    {A₁ : Type u₁} {A₂ B₂ : Type u₂}
    [NonUnitalCStarAlgebra A₁] [NonUnitalCStarAlgebra A₂] [NonUnitalCStarAlgebra B₂]
    {α₁ : TauCeti.CStarAction Circle A₁} {D₁ : NonUnitalStarSubalgebra ℂ A₁}
    {α₂ : TauCeti.CStarAction Circle A₂} {D₂ : NonUnitalStarSubalgebra ℂ A₂}
    {β₂ : TauCeti.CStarAction Circle B₂} {D₂' : NonUnitalStarSubalgebra ℂ B₂}
    (e : B₂ ≃⋆ₐ[ℂ] A₂)
    (he_act : ∀ (z : Circle) (b : B₂), e (β₂ z b) = α₂ z (e b))
    (he_diag : D₂'.map e.toNonUnitalStarAlgHom = D₂)
    (h : AreTripleMoritaEquivalent α₁ D₁ α₂ D₂) :
    AreTripleMoritaEquivalent α₁ D₁ β₂ D₂' :=
  (h.symm.of_starAlgEquiv_left e he_act he_diag).symm

/-- **Isomorphism invariance of triple Morita equivalence**: any $*$-isomorphism
$e : A_1 \simeq_{\star} A_2$ intertwining circle actions $\alpha_1, \alpha_2$ and mapping
$\mathcal{D}_1$ onto $\mathcal{D}_2$ witnesses that $(A_1, \alpha_1, \mathcal{D}_1)$ and
$(A_2, \alpha_2, \mathcal{D}_2)$ are Morita equivalent via the $2 \times 2$ matrix linking
algebra $M_2(A_2)$ (universe-lifted to `max u₁ u₂`). -/
theorem AreTripleMoritaEquivalent.of_starAlgEquiv
    {A₁ : Type u₁} {A₂ : Type u₂} [NonUnitalCStarAlgebra A₁] [NonUnitalCStarAlgebra A₂]
    {α₁ : TauCeti.CStarAction Circle A₁} {D₁ : NonUnitalStarSubalgebra ℂ A₁}
    {α₂ : TauCeti.CStarAction Circle A₂} {D₂ : NonUnitalStarSubalgebra ℂ A₂}
    (e : A₁ ≃⋆ₐ[ℂ] A₂)
    (hα : ∀ (z : Circle) (a : A₁), e (α₁ z a) = α₂ z (e a))
    (hD : D₁.map e.toNonUnitalStarAlgHom = D₂) :
    AreTripleMoritaEquivalent α₁ D₁ α₂ D₂ := by
  let _ : PartialOrder A₂ := CStarAlgebra.spectralOrder A₂
  have _instSO : StarOrderedRing A₂ := CStarAlgebra.spectralOrderedRing A₂
  let C₀ := CStarMatrix (Fin 2) (Fin 2) A₂
  let C := ULift.{u₁} C₀
  let u : C₀ ≃⋆ₐ[ℂ] C := uliftStarAlgEquiv
  let P₁₀ : 𝓜(ℂ, C₀) := matrixDiagProj 0
  let P₂₀ : 𝓜(ℂ, C₀) := matrixDiagProj 1
  let P₁ : 𝓜(ℂ, C) := DoubleCentralizer.congr u P₁₀
  let P₂ : 𝓜(ℂ, C) := DoubleCentralizer.congr u P₂₀
  have hP₁ : P₁.IsFullProjection :=
    isFullProjection_congr u (isFullProjection_matrixDiagProj 0)
  have hP₂ : P₂.IsFullProjection :=
    isFullProjection_congr u (isFullProjection_matrixDiagProj 1)
  have hComp : DoubleCentralizer.AreComplementaryProjections P₁ P₂ :=
    areComplementaryProjections_congr u areComplementaryProjections_matrixDiagProj
  let γ₀ : TauCeti.CStarAction Circle C₀ := matrixEntrywiseAction α₂
  let γ : TauCeti.CStarAction Circle C := γ₀.conjugate u
  let DC₀ : NonUnitalStarSubalgebra ℂ C₀ := matrixDiagSubalgebraOf D₂
  let DC : NonUnitalStarSubalgebra ℂ C := DC₀.map u.toNonUnitalStarAlgHom
  let π₁ : A₁ ≃⋆ₐ[ℂ] hP₁.isStarProjection.multiplierCorner :=
    e.trans ((matrixCornerEquiv 0).trans
      (multiplierCornerEquiv u (isStarProjection_matrixDiagProj 0)))
  let π₂ : A₂ ≃⋆ₐ[ℂ] hP₂.isStarProjection.multiplierCorner :=
    (matrixCornerEquiv 1).trans
      (multiplierCornerEquiv u (isStarProjection_matrixDiagProj 1))
  refine ⟨C, inferInstance, P₁, P₂, hP₁, hP₂, hComp, γ, DC, π₁, π₂, ?_, ?_, ?_, ?_⟩
  · intro z a₁
    have hact : (π₁ (α₁ z a₁) : C) = u (matrixSingle 0 0 (e (α₁ z a₁))) := rfl
    have hact' : γ z (π₁ a₁ : C) = u (γ₀ z (matrixSingle 0 0 (e a₁))) := by
      simp [γ, π₁, u, TauCeti.CStarAction.conjugate_apply]; rfl
    rw [hact, hact', hα z a₁]; congr 1; ext i j
    rw [matrixEntrywiseAction_apply]; by_cases h : i = 0 ∧ j = 0 <;> simp [matrixSingle_apply, h]
  · intro z a₂
    have hact : (π₂ (α₂ z a₂) : C) = u (matrixSingle 1 1 (α₂ z a₂)) := rfl
    have hact' : γ z (π₂ a₂ : C) = u (γ₀ z (matrixSingle 1 1 a₂)) := by
      simp [γ, π₂, u, TauCeti.CStarAction.conjugate_apply]; rfl
    rw [hact, hact']; congr 1; ext i j
    rw [matrixEntrywiseAction_apply]; by_cases h : i = 1 ∧ j = 1 <;> simp [matrixSingle_apply, h]
  · have hP₁_img := congr_fst_image_map u P₁₀ DC₀
    have he_set : e '' (D₁ : Set A₁) = (D₂ : Set A₂) := by
      simpa [NonUnitalStarSubalgebra.coe_map] using congrArg SetLike.coe hD
    have hπ₁_img : Subtype.val '' (π₁ '' (D₁ : Set A₁)) =
        u '' ((matrixSingle 0 0) '' (D₂ : Set A₂)) := by
      rw [Set.image_image, show (fun a₁ ↦ (π₁ a₁ : C)) '' (D₁ : Set A₁) =
        (fun x ↦ u (matrixSingle 0 0 x)) '' (e '' (D₁ : Set A₁)) from by
          rw [Set.image_image]; rfl, he_set, Set.image_image]
    rw [hπ₁_img, hP₁_img, fst_image_matrixDiagSubalgebraOf]
  · have hP₂_img := congr_fst_image_map u P₂₀ DC₀
    have hπ₂_img : Subtype.val '' (π₂ '' (D₂ : Set A₂)) =
        u '' ((matrixSingle 1 1) '' (D₂ : Set A₂)) := by
      rw [Set.image_image, show (fun a₂ ↦ (π₂ a₂ : C)) =
        fun a₂ ↦ u (matrixSingle 1 1 a₂) from rfl, ← Set.image_image]
    rw [hπ₂_img, hP₂_img, fst_image_matrixDiagSubalgebraOf]

/-- Reflexivity of `AreTripleMoritaEquivalent`. -/
theorem AreTripleMoritaEquivalent.refl {A : Type u₁} [NonUnitalCStarAlgebra A]
    (α : TauCeti.CStarAction Circle A) (D : NonUnitalStarSubalgebra ℂ A) :
    AreTripleMoritaEquivalent α D α D :=
  AreTripleMoritaEquivalent.of_starAlgEquiv (StarAlgEquiv.refl ℂ A) (fun _ _ ↦ rfl)
    (NonUnitalStarSubalgebra.map_id D)

/-- Reflexivity of `AreEquivariantCornerMoritaEquivalent`. -/
theorem AreEquivariantCornerMoritaEquivalent.refl {A : Type u₁} [NonUnitalCStarAlgebra A]
    (α : TauCeti.CStarAction Circle A) :
    AreEquivariantCornerMoritaEquivalent α α :=
  (AreTripleMoritaEquivalent.refl α ⊥).toAreEquivariantCornerMoritaEquivalent

/-- An equivariant $*$-isomorphism induces equivariant corner Morita equivalence across arbitrary
universes. -/
theorem AreEquivariantCornerMoritaEquivalent.of_starAlgEquiv
    {A₁ : Type u₁} {A₂ : Type u₂} [NonUnitalCStarAlgebra A₁] [NonUnitalCStarAlgebra A₂]
    {α₁ : TauCeti.CStarAction Circle A₁} {α₂ : TauCeti.CStarAction Circle A₂}
    (e : A₁ ≃⋆ₐ[ℂ] A₂) (hα : ∀ (z : Circle) (a : A₁), e (α₁ z a) = α₂ z (e a)) :
    AreEquivariantCornerMoritaEquivalent α₁ α₂ :=
  (AreTripleMoritaEquivalent.of_starAlgEquiv e hα
    (NonUnitalStarAlgebra.map_bot e.toNonUnitalStarAlgHom)).toAreEquivariantCornerMoritaEquivalent

/-- Reflexivity of `AreDiagonalCornerMoritaEquivalent`. -/
theorem AreDiagonalCornerMoritaEquivalent.refl {A : Type u₁} [NonUnitalCStarAlgebra A]
    (D : NonUnitalStarSubalgebra ℂ A) :
    AreDiagonalCornerMoritaEquivalent D D :=
  (AreTripleMoritaEquivalent.refl TauCeti.CStarAction.trivial D).toAreDiagonalCornerMoritaEquivalent

/-- A diagonal-preserving $*$-isomorphism induces diagonal corner Morita equivalence across
arbitrary universes. -/
theorem AreDiagonalCornerMoritaEquivalent.of_starAlgEquiv
    {A₁ : Type u₁} {A₂ : Type u₂} [NonUnitalCStarAlgebra A₁] [NonUnitalCStarAlgebra A₂]
    {D₁ : NonUnitalStarSubalgebra ℂ A₁} {D₂ : NonUnitalStarSubalgebra ℂ A₂}
    (e : A₁ ≃⋆ₐ[ℂ] A₂) (hD : D₁.map e.toNonUnitalStarAlgHom = D₂) :
    AreDiagonalCornerMoritaEquivalent D₁ D₂ :=
  (AreTripleMoritaEquivalent.of_starAlgEquiv (α₁ := TauCeti.CStarAction.trivial)
    (α₂ := TauCeti.CStarAction.trivial) e (fun _ _ ↦ by simp)
    hD).toAreDiagonalCornerMoritaEquivalent

/-- Any $*$-isomorphism induces corner Morita equivalence across arbitrary universes. -/
theorem AreCornerMoritaEquivalent.of_starAlgEquiv
    {A₁ : Type u₁} {A₂ : Type u₂} [NonUnitalCStarAlgebra A₁] [NonUnitalCStarAlgebra A₂]
    (e : A₁ ≃⋆ₐ[ℂ] A₂) :
    AreCornerMoritaEquivalent A₁ A₂ :=
  (AreEquivariantCornerMoritaEquivalent.of_starAlgEquiv
    (α₁ := TauCeti.CStarAction.trivial) (α₂ := TauCeti.CStarAction.trivial) e
    (fun _ _ ↦ by simp)).toAreCornerMoritaEquivalent

/-- Reflexivity of `AreCornerMoritaEquivalent`. -/
theorem AreCornerMoritaEquivalent.refl (A : Type u₁) [NonUnitalCStarAlgebra A] :
    AreCornerMoritaEquivalent A A :=
  AreCornerMoritaEquivalent.of_starAlgEquiv (StarAlgEquiv.refl ℂ A)

/-- $\mathbb{C}$ is not corner Morita equivalent to $\mathbb{C} \times \mathbb{C}$, witnessing
non-triviality of `AreCornerMoritaEquivalent` via topological simplicity. -/
theorem not_areCornerMoritaEquivalent_complex_prod :
    ¬ AreCornerMoritaEquivalent ℂ (ℂ × ℂ) := fun h ↦
  not_isTopologicallySimple_prod (h.isTopologicallySimple_iff.mp isTopologicallySimple_complex)

end TripleMorita

end Papers.arxiv_2212_05481
