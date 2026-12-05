module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Aguilera, C. Cabrelli, D. Carbajal, V.
   Paternostro, "Frames by orbits of two operators that commute", arXiv:2206.11660,
   https://arxiv.org/abs/2206.11660, DOI: https://doi.org/10.1016/j.acha.2023.04.006. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_11660.Similarity

/-!
# Unilateral Basic Subspaces and Rigidity of Basic Tuples

Formalizes Section 3.1 (unilateral part) of Aguilera, Cabrelli, Carbajal, and Paternostro,
*Frames by orbits of two operators that commute* (`arXiv:2206.11660`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2206_11660.L2HardSeq`,
  `Papers.arxiv_2206_11660.IsUnilateralBasicSubspace`,
  `Papers.arxiv_2206_11660.unilateralBasicShift`,
  `Papers.arxiv_2206_11660.unilateralBasicCompression`,
  `Papers.arxiv_2206_11660.unilateralBasicGen`: unilateral basic subspaces and basic tuples on
  $L^2(\mathbb{T}, H^2_{\ell^2(I)})$.
* `Papers.arxiv_2206_11660.commute_unilateralBasicShift_compression`,
  `Papers.arxiv_2206_11660.orthogonalProjectionOnto_pointwiseShiftHilbertBasis`,
  `Papers.arxiv_2206_11660.IsUnilateralBasicSubspace.isUnilateralParseval`,
  `Papers.arxiv_2206_11660.IsUnilateralBasicSubspace.eq_of_areSimilar`: Parseval property and
  similarity rigidity of unilateral basic tuples.

## Source correspondence

* `main.tex` (`arXiv:2206.11660`):
  * `\label{b-t-unilateral-def}` (L437–446): `IsUnilateralBasicSubspace`,
    `unilateralBasicShift`, `unilateralBasicCompression`, `unilateralBasicGen`,
    `commute_unilateralBasicShift_compression`.
  * `\label{basic-frame-tuple}` (unilateral case, L462–481) and `\label{eq:intertwine-projection}`
    (L475–480): `orthogonalProjectionOnto_pointwiseShiftHilbertBasis`,
    `IsUnilateralBasicSubspace.isUnilateralParseval`.
  * `\label{thm:similar-basic-equal}` (unilateral case, L499–514):
    `IsUnilateralBasicSubspace.eq_of_areSimilar`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2206_11660

open MeasureTheory Filter Submodule InnerProductSpace TauCeti
open VectorHardy hiding hardySubmodule HardySpace mem_hardySubmodule_iff isClosed_hardySubmodule
open scoped ComplexConjugate ENNReal InnerProductSpace

/-! ### 1. Abstract Subspace Helpers and Unilateral Basic Tuples -/

section AbstractHelpers

private lemma commute_restrictClosed_compression {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (N : ClosedSubmodule ℂ E) {U S : E →L[ℂ] E}
    (hRed : N.toSubmodule.IsReducing U.toLinearMap) (hUS : Commute U S) :
    Commute (restrictClosed N U (fun _ hx ↦ hRed.mem_invtSubmodule hx)) (compression N S) := by
  rw [Commute, SemiconjBy]
  apply ContinuousLinearMap.ext; intro x; apply Subtype.ext
  have hcommU := Submodule.isReducing_coe_iff_commute_starProjection.mp hRed
  rw [mul_apply_eq_comp, mul_apply_eq_comp, coe_restrictClosed_apply, coe_compression_apply,
    coe_compression_apply, coe_restrictClosed_apply]
  exact (congrArg (fun M : E →L[ℂ] E ↦ M (S x.1)) hcommU.eq.symm).trans
    (congrArg N.toSubmodule.starProjection (congrArg (fun M : E →L[ℂ] E ↦ M x.1) hUS.eq))

private def subToClosed {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (N : ClosedSubmodule ℂ E) : N.toSubmodule ≃ₗᵢ[ℂ] N where
  toFun x := ⟨x.1, x.2⟩
  invFun x := ⟨x.1, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' _ := rfl

private lemma continuousLinearMap_eq_of_hilbertBasis {E F ι : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    (b : HilbertBasis ι ℂ E) {A B : E →L[ℂ] F} (h : ∀ i, A (b i) = B (b i)) : A = B := by
  apply ContinuousLinearMap.ext; intro x
  have hle : (Submodule.span ℂ (Set.range b)).topologicalClosure ≤
      LinearMap.eqLocus A.toLinearMap B.toLinearMap :=
    Submodule.topologicalClosure_minimal _
      (Submodule.span_le.mpr <| by rintro _ ⟨i, rfl⟩; exact h i)
      (isClosed_eq A.continuous B.continuous)
  rw [b.dense_span] at hle
  exact hle trivial

private lemma starProjection_inner_eq_starProjection {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (N : ClosedSubmodule ℂ E) (u v : E) :
    ⟪N.toSubmodule.starProjection u, v⟫_ℂ =
      ⟪N.toSubmodule.starProjection u, N.toSubmodule.starProjection v⟫_ℂ := by
  have horth : ⟪N.toSubmodule.starProjection u, v - N.toSubmodule.starProjection v⟫_ℂ = 0 :=
    (Submodule.mem_orthogonal N.toSubmodule _).mp
      (Submodule.sub_starProjection_mem_orthogonal v)
      _ (Submodule.starProjection_apply_mem N.toSubmodule u)
  rwa [inner_sub_right, sub_eq_zero] at horth

private lemma closedSubmodule_eq_of_unitary_map_starProjection {E ι : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (b : HilbertBasis ι ℂ E) {N₁ N₂ : ClosedSubmodule ℂ E} (C : N₁ ≃ₗᵢ[ℂ] N₂)
    (hC : ∀ p, (C (N₁.toSubmodule.orthogonalProjectionOnto (b p))).1 =
      (N₂.toSubmodule.orthogonalProjectionOnto (b p)).1) : N₁ = N₂ := by
  have hinner : ∀ p q : ι,
      ⟪N₁.toSubmodule.starProjection (b p), b q⟫_ℂ =
        ⟪N₂.toSubmodule.starProjection (b p), b q⟫_ℂ := fun p q ↦ by
    calc ⟪N₁.toSubmodule.starProjection (b p), b q⟫_ℂ
        = ⟪N₁.toSubmodule.orthogonalProjectionOnto (b p),
            N₁.toSubmodule.orthogonalProjectionOnto (b q)⟫_ℂ :=
          starProjection_inner_eq_starProjection N₁ (b p) (b q)
      _ = ⟪C (N₁.toSubmodule.orthogonalProjectionOnto (b p)),
            C (N₁.toSubmodule.orthogonalProjectionOnto (b q))⟫_ℂ :=
          (C.inner_map_map _ _).symm
      _ = ⟪N₂.toSubmodule.orthogonalProjectionOnto (b p),
            N₂.toSubmodule.orthogonalProjectionOnto (b q)⟫_ℂ :=
          congrArg₂ (inner ℂ) (Subtype.ext (hC p)) (Subtype.ext (hC q))
      _ = ⟪N₂.toSubmodule.starProjection (b p), b q⟫_ℂ :=
          (starProjection_inner_eq_starProjection N₂ (b p) (b q)).symm
  have hproj : N₁.toSubmodule.starProjection = N₂.toSubmodule.starProjection :=
    continuousLinearMap_eq_of_hilbertBasis b fun p ↦ ext_inner_right ℂ fun y ↦ by
      have hfun : innerSL ℂ (N₁.toSubmodule.starProjection (b p)) =
          innerSL ℂ (N₂.toSubmodule.starProjection (b p)) :=
        continuousLinearMap_eq_of_hilbertBasis b fun q ↦ by
          simpa [innerSL_apply_apply] using hinner p q
      exact congrArg (fun φ : E →L[ℂ] ℂ ↦ φ y) hfun
  ext x
  change x ∈ N₁.toSubmodule ↔ x ∈ N₂.toSubmodule
  rw [← Submodule.starProjection_eq_self_iff, ← Submodule.starProjection_eq_self_iff, hproj]

end AbstractHelpers

section UnilateralBasic

/-- Ambient space $L^2(\mathbb{T}, H^2_{\ell^2(I)})$ for unilateral basic tuples. -/
abbrev L2HardSeq (I : Type*) :=
  Lp (VectorHardy.HardySpace (lp (fun _ : I ↦ ℂ) 2)) 2 (AddCircle.haarAddCircle (T := 1))

/-- A closed subspace $\mathcal{N} \subseteq L^2(\mathbb{T}, H^2_{\ell^2(I)})$ is a
*unilateral basic subspace* if it is reducing for the bilateral shift $U$ and invariant under the
adjoint $\widehat{S}^*$ of the pointwise unilateral shift. -/
def IsUnilateralBasicSubspace {I : Type*} (N : ClosedSubmodule ℂ (L2HardSeq I)) : Prop :=
  N.toSubmodule.IsReducing
      (bilateralShift (K := VectorHardy.HardySpace (lp (fun _ : I ↦ ℂ) 2)) : Module.End ℂ _) ∧
    ∀ f ∈ N, (pointwiseShift (K := lp (fun _ : I ↦ ℂ) 2)).adjoint f ∈ N

theorem isUnilateralBasicSubspace_def {I : Type*} (N : ClosedSubmodule ℂ (L2HardSeq I)) :
    IsUnilateralBasicSubspace N =
      (N.toSubmodule.IsReducing
          (bilateralShift (K := VectorHardy.HardySpace (lp (fun _ : I ↦ ℂ) 2)) : Module.End ℂ _) ∧
        ∀ f ∈ N, (pointwiseShift (K := lp (fun _ : I ↦ ℂ) 2)).adjoint f ∈ N) := by rfl

@[simp, grind =]
theorem isUnilateralBasicSubspace_iff {I : Type*} {N : ClosedSubmodule ℂ (L2HardSeq I)} :
    IsUnilateralBasicSubspace N ↔
      N.toSubmodule.IsReducing
          (bilateralShift (K := VectorHardy.HardySpace (lp (fun _ : I ↦ ℂ) 2)) : Module.End ℂ _) ∧
        ∀ f ∈ N, (pointwiseShift (K := lp (fun _ : I ↦ ℂ) 2)).adjoint f ∈ N :=
  Iff.rfl

/-- A unilateral basic subspace is reducing for the bilateral shift $U$. -/
theorem IsUnilateralBasicSubspace.isReducing {I : Type*} {N : ClosedSubmodule ℂ (L2HardSeq I)}
    (hN : IsUnilateralBasicSubspace N) :
    N.toSubmodule.IsReducing
      (bilateralShift (K := VectorHardy.HardySpace (lp (fun _ : I ↦ ℂ) 2)) : Module.End ℂ _) :=
  hN.1

/-- A unilateral basic subspace is invariant under $\widehat{S}^*$. -/
theorem IsUnilateralBasicSubspace.adjoint_pointwiseShift_mem {I : Type*}
    {N : ClosedSubmodule ℂ (L2HardSeq I)} (hN : IsUnilateralBasicSubspace N)
    {f : L2HardSeq I} (hf : f ∈ N) :
    (pointwiseShift (K := lp (fun _ : I ↦ ℂ) 2)).adjoint f ∈ N :=
  hN.2 f hf

/-- A unilateral basic subspace is invariant under $U$. -/
theorem IsUnilateralBasicSubspace.bilateralShift_mem {I : Type*}
    {N : ClosedSubmodule ℂ (L2HardSeq I)} (hN : IsUnilateralBasicSubspace N)
    {f : L2HardSeq I} (hf : f ∈ N) :
    bilateralShift (K := VectorHardy.HardySpace (lp (fun _ : I ↦ ℂ) 2)) f ∈ N :=
  hN.isReducing.mem_invtSubmodule hf

/-- A unilateral basic subspace is invariant under $U^*$. -/
theorem IsUnilateralBasicSubspace.adjoint_bilateralShift_mem {I : Type*}
    {N : ClosedSubmodule ℂ (L2HardSeq I)} (hN : IsUnilateralBasicSubspace N)
    {f : L2HardSeq I} (hf : f ∈ N) :
    (bilateralShift (K := VectorHardy.HardySpace (lp (fun _ : I ↦ ℂ) 2))).adjoint f ∈ N :=
  (ContinuousLinearMap.isReducing_iff_mem_invtSubmodule_adjoint.mp hN.isReducing).2 hf

/-- The whole space $\top \subseteq L^2(\mathbb{T}, H^2_{\ell^2(I)})$ is a unilateral basic
subspace. -/
theorem isUnilateralBasicSubspace_top (I : Type*) :
    IsUnilateralBasicSubspace (⊤ : ClosedSubmodule ℂ (L2HardSeq I)) :=
  ⟨Submodule.isReducing_top, fun _ _ ↦ trivial⟩

/-- The trivial subspace $\bot \subseteq L^2(\mathbb{T}, H^2_{\ell^2(I)})$ is a unilateral basic
subspace. -/
theorem isUnilateralBasicSubspace_bot (I : Type*) :
    IsUnilateralBasicSubspace (⊥ : ClosedSubmodule ℂ (L2HardSeq I)) :=
  ⟨Submodule.isReducing_bot, fun f hf ↦ by
    rw [ClosedSubmodule.mem_bot] at hf ⊢
    rw [hf, map_zero]⟩

/-- The restricted bilateral shift $U|_{\mathcal{N}} : \mathcal{N} \to \mathcal{N}$ on a
unilateral basic subspace. -/
def unilateralBasicShift {I : Type*} (N : ClosedSubmodule ℂ (L2HardSeq I))
    (hN : IsUnilateralBasicSubspace N) : N →L[ℂ] N :=
  restrictClosed N (bilateralShift (K := VectorHardy.HardySpace (lp (fun _ : I ↦ ℂ) 2)))
    (fun _ hx ↦ hN.isReducing.mem_invtSubmodule hx)

theorem unilateralBasicShift_def {I : Type*} (N : ClosedSubmodule ℂ (L2HardSeq I))
    (hN : IsUnilateralBasicSubspace N) :
    unilateralBasicShift N hN =
      restrictClosed N (bilateralShift (K := VectorHardy.HardySpace (lp (fun _ : I ↦ ℂ) 2)))
        (fun _ hx ↦ hN.isReducing.mem_invtSubmodule hx) := by rfl

@[simp, grind =]
theorem coe_unilateralBasicShift_apply {I : Type*} (N : ClosedSubmodule ℂ (L2HardSeq I))
    (hN : IsUnilateralBasicSubspace N) (x : N) :
    (unilateralBasicShift N hN x : L2HardSeq I) =
      bilateralShift (K := VectorHardy.HardySpace (lp (fun _ : I ↦ ℂ) 2)) (x : L2HardSeq I) :=
  coe_restrictClosed_apply N _ _ x

/-- The restricted bilateral shift $U|_{\mathcal{N}}$ on a unilateral basic subspace is
invertible. -/
theorem isUnit_unilateralBasicShift {I : Type*} (N : ClosedSubmodule ℂ (L2HardSeq I))
    (hN : IsUnilateralBasicSubspace N) : IsUnit (unilateralBasicShift N hN) :=
  isUnit_restrictClosed_of_isReducing_unitary hN.isReducing
    bilateralShift_comp_adjoint adjoint_comp_bilateralShift

/-- The compression $P_{\mathcal{N}} \widehat{S}|_{\mathcal{N}} : \mathcal{N} \to \mathcal{N}$
of the pointwise unilateral shift to $\mathcal{N}$. -/
def unilateralBasicCompression {I : Type*} (N : ClosedSubmodule ℂ (L2HardSeq I)) : N →L[ℂ] N :=
  compression N (pointwiseShift (K := lp (fun _ : I ↦ ℂ) 2))

theorem unilateralBasicCompression_def {I : Type*} (N : ClosedSubmodule ℂ (L2HardSeq I)) :
    unilateralBasicCompression N =
      compression N (pointwiseShift (K := lp (fun _ : I ↦ ℂ) 2)) := by rfl

@[simp, grind =]
theorem coe_unilateralBasicCompression_apply {I : Type*} (N : ClosedSubmodule ℂ (L2HardSeq I))
    (x : N) :
    (unilateralBasicCompression N x : L2HardSeq I) =
      N.toSubmodule.starProjection
        (pointwiseShift (K := lp (fun _ : I ↦ ℂ) 2) (x : L2HardSeq I)) :=
  coe_compression_apply N _ x

/-- The canonical projected generator $\varphi_i = P_{\mathcal{N}} \varepsilon_i$ of a unilateral
basic tuple. -/
def unilateralBasicGen {I : Type*} (N : ClosedSubmodule ℂ (L2HardSeq I)) (i : I) : N :=
  N.toSubmodule.orthogonalProjectionOnto (constHardyCircleLp (seqBasis I i))

theorem unilateralBasicGen_def {I : Type*} (N : ClosedSubmodule ℂ (L2HardSeq I)) (i : I) :
    unilateralBasicGen N i =
      N.toSubmodule.orthogonalProjectionOnto (constHardyCircleLp (seqBasis I i)) := by rfl

@[simp, grind =]
theorem coe_unilateralBasicGen_apply {I : Type*} (N : ClosedSubmodule ℂ (L2HardSeq I)) (i : I) :
    (unilateralBasicGen N i : L2HardSeq I) =
      N.toSubmodule.starProjection (constHardyCircleLp (seqBasis I i)) := by rfl

/-- On a unilateral basic subspace $\mathcal{N}$, $U|_{\mathcal{N}}$ commutes with the
compression $P_{\mathcal{N}} \widehat{S}|_{\mathcal{N}}$. -/
theorem commute_unilateralBasicShift_compression {I : Type*} (N : ClosedSubmodule ℂ (L2HardSeq I))
    (hN : IsUnilateralBasicSubspace N) :
    Commute (unilateralBasicShift N hN) (unilateralBasicCompression N) :=
  commute_restrictClosed_compression N hN.isReducing commute_bilateralShift_pointwiseShift

end UnilateralBasic

/-! ### 2. Parseval Property and Uniqueness of Unilateral Basic Tuples -/

section UnilateralBasicResults

/-- Compatibility of `zpowCLM bilateralShift` with `VectorHardy.bilateralShiftPow`. -/
theorem zpowCLM_bilateralShift_eq_bilateralShiftPow {K : Type*}
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] (k : ℤ) :
    zpowCLM (bilateralShift (K := K)) isUnit_bilateralShift k = bilateralShiftPow k := by
  rw [zpowCLM_def, zpow_isUnit_bilateralShift]

/-- Orthogonal projection of $\{U^k \widehat{S}^j \varepsilon_i\}$ onto a unilateral basic
subspace $\mathcal{N}$ yields the orbit $\{U|_{\mathcal{N}}^k A^j \varphi_i\}$. -/
theorem orthogonalProjectionOnto_pointwiseShiftHilbertBasis {I : Type*}
    {N : ClosedSubmodule ℂ (L2HardSeq I)} (hN : IsUnilateralBasicSubspace N)
    (k : ℤ) (j : ℕ) (i : I) :
    (N.toSubmodule.orthogonalProjectionOnto
        (pointwiseShiftHilbertBasis (seqBasis I) (k, j, i))).1 =
      (unilateralOrbit (unilateralBasicShift N hN) (isUnit_unilateralBasicShift N hN)
        (unilateralBasicCompression N) (unilateralBasicGen N) (k, j, i)).1 := by
  let U := bilateralShift (K := VectorHardy.HardySpace (lp (fun _ : I ↦ ℂ) 2))
  let S := pointwiseShift (K := lp (fun _ : I ↦ ℂ) 2)
  let eᵢ := constHardyCircleLp (seqBasis I i)
  let uN := unilateralBasicShift N hN
  let huN := isUnit_unilateralBasicShift N hN
  have hzpow : bilateralShiftPow (K := VectorHardy.HardySpace (lp (fun _ : I ↦ ℂ) 2)) k =
      zpowCLM U isUnit_bilateralShift k :=
    (zpowCLM_bilateralShift_eq_bilateralShiftPow k).symm
  have hvec : pointwiseShiftHilbertBasis (seqBasis I) (k, j, i) =
      zpowCLM U isUnit_bilateralShift k ((S ^ j) eᵢ) :=
    (pointwiseShiftHilbertBasis_apply (seqBasis I) k j i).trans
      (congrArg (fun M : L2HardSeq I →L[ℂ] L2HardSeq I ↦ M ((S ^ j) eᵢ)) hzpow)
  have hz := zpowCLM_restrictClosed_orthogonalProjectionOnto (M := N) (U := U)
    isUnit_bilateralShift hN.isReducing huN k ((S ^ j) eᵢ)
  have hc := compression_pow_orthogonalProjectionOnto (M := N) (T := S)
    (fun _ hy ↦ hN.adjoint_pointwiseShift_mem hy) j eᵢ
  have hL : (N.toSubmodule.orthogonalProjectionOnto
      (pointwiseShiftHilbertBasis (seqBasis I) (k, j, i))).1 =
      (zpowCLM uN huN k (subToClosed N (N.toSubmodule.orthogonalProjectionOnto
        ((S ^ j) eᵢ)))).1 :=
    (congrArg (fun x ↦ (N.toSubmodule.orthogonalProjectionOnto x).1) hvec).trans
      (congrArg Subtype.val hz.symm)
  have hR : (unilateralOrbit uN huN (unilateralBasicCompression N)
      (unilateralBasicGen N) (k, j, i)).1 =
      (zpowCLM uN huN k (subToClosed N (N.toSubmodule.orthogonalProjectionOnto
        ((S ^ j) eᵢ)))).1 :=
    (congrArg Subtype.val (unilateralOrbit_apply uN huN
      (unilateralBasicCompression N) (unilateralBasicGen N) k j i)).trans
      (congrArg (fun v : N ↦ (zpowCLM uN huN k v).1) (Subtype.ext (congrArg Subtype.val hc)))
  exact hL.trans hR.symm

/-- Every unilateral basic tuple is a unilateral Parseval-tuple. -/
theorem IsUnilateralBasicSubspace.isUnilateralParseval {I : Type*}
    {N : ClosedSubmodule ℂ (L2HardSeq I)} (hN : IsUnilateralBasicSubspace N) :
    IsUnilateralParseval (unilateralBasicShift N hN) (isUnit_unilateralBasicShift N hN)
      (unilateralBasicCompression N) (unilateralBasicGen N) := by
  rw [isUnilateralParseval_iff, isParsevalFrame_iff]
  have horb :
      unilateralOrbit (unilateralBasicShift N hN) (isUnit_unilateralBasicShift N hN)
          (unilateralBasicCompression N) (unilateralBasicGen N) =
        fun p ↦ subToClosed N (N.toSubmodule.orthogonalProjectionOnto
          (pointwiseShiftHilbertBasis (seqBasis I) p)) := by
    funext ⟨k, j, i⟩
    exact Subtype.ext (orthogonalProjectionOnto_pointwiseShiftHilbertBasis hN k j i).symm
  rw [horb, isHilbertFrame_map_linearIsometryEquiv_iff (subToClosed N)]
  exact isParsevalFrame_iff.mp (isParsevalFrame_orthogonalProjectionOnto_hilbertBasis N
    (pointwiseShiftHilbertBasis (seqBasis I)))

/-- Every unilateral basic tuple is a unilateral frame-tuple. -/
theorem IsUnilateralBasicSubspace.isUnilateralFrame {I : Type*}
    {N : ClosedSubmodule ℂ (L2HardSeq I)} (hN : IsUnilateralBasicSubspace N) :
    IsUnilateralFrame (unilateralBasicShift N hN) (isUnit_unilateralBasicShift N hN)
      (unilateralBasicCompression N) (unilateralBasicGen N) :=
  isUnilateralFrame_iff.mpr
    ⟨1, 1, isParsevalFrame_iff.mp (isUnilateralParseval_iff.mp hN.isUnilateralParseval)⟩

/-- Every unilateral basic tuple is a unilateral Bessel family. -/
theorem IsUnilateralBasicSubspace.isUnilateralBessel {I : Type*}
    {N : ClosedSubmodule ℂ (L2HardSeq I)} (hN : IsUnilateralBasicSubspace N) :
    IsUnilateralBessel (unilateralBasicShift N hN) (isUnit_unilateralBasicShift N hN)
      (unilateralBasicCompression N) (unilateralBasicGen N) :=
  isUnilateralBessel_iff.mpr
    ⟨1, (isParsevalFrame_iff.mp (isUnilateralParseval_iff.mp
      hN.isUnilateralParseval)).isBesselFamily⟩

/-- If two unilateral basic tuples on $L^2(\mathbb{T}, H^2_{\ell^2(I)})$ are similar, then
their underlying subspaces are equal. -/
theorem IsUnilateralBasicSubspace.eq_of_areSimilar {I : Type*}
    {N₁ N₂ : ClosedSubmodule ℂ (L2HardSeq I)} (hN₁ : IsUnilateralBasicSubspace N₁)
    (hN₂ : IsUnilateralBasicSubspace N₂)
    (hSim : AreSimilar (unilateralBasicShift N₁ hN₁) (unilateralBasicCompression N₁)
      (unilateralBasicGen N₁) (unilateralBasicShift N₂ hN₂) (unilateralBasicCompression N₂)
      (unilateralBasicGen N₂)) : N₁ = N₂ := by
  rcases areUnitarilyEquivalent_iff.mp
    (hSim.areUnitarilyEquivalent_of_isUnilateralParseval
      hN₁.isUnilateralParseval hN₂.isUnilateralParseval) with ⟨C, hgen, hT, hL⟩
  refine closedSubmodule_eq_of_unitary_map_starProjection
    (pointwiseShiftHilbertBasis (seqBasis I)) C fun ⟨k, j, i⟩ ↦ ?_
  have h1 := congrArg (fun x : N₁ ↦ (C x).1)
    (Subtype.ext (orthogonalProjectionOnto_pointwiseShiftHilbertBasis hN₁ k j i))
  have hmap := congrArg Subtype.val <| map_unilateralOrbit
    (isUnit_unilateralBasicShift N₁ hN₁) (isUnit_unilateralBasicShift N₂ hN₂)
    C.toContinuousLinearEquiv.toContinuousLinearMap hgen hT hL (k, j, i)
  exact h1.trans (hmap.trans (orthogonalProjectionOnto_pointwiseShiftHilbertBasis hN₂ k j i).symm)

end UnilateralBasicResults

end Papers.arxiv_2206_11660
