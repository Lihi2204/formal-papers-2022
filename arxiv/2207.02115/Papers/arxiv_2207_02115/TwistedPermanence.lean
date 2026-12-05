module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Satyabrata Majee, Amit Maji, "Wold-type
   decomposition for Un-twisted contractions", arXiv:2207.02115,
   https://arxiv.org/abs/2207.02115, DOI: https://doi.org/10.1016/j.jmaa.2023.127148. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_02115.TwistedTuple
public import TauCeti.Analysis.InnerProductSpace.HilbertSum
public import TauCeti.Analysis.Normed.Lp.ProdLp

/-!
# Permanence of $\mathcal{U}_n$-Twisted Tuples under Constructions (`arXiv:2207.02115`, §§3–4)

Permanence theorems for `IsUnitaryTwist`, `IsTwistedTupleWith`, `IsTwistedTuple`,
`IsTwistedContraction`, `IsTwistedIsometry`, and their pair counterparts in Satyabrata Majee and
Amit Maji, *Wold-type decomposition for $\mathcal{U}_n$-twisted contractions*
(`arXiv:2207.02115`), under standard Lean axioms:

1. Injective index reindexing (`reindex`),
2. Unitary conjugation via `LinearIsometryEquiv.conjStarAlgEquiv` (`conj`),
3. Restriction to closed joint-reducing subspaces (`restrict`),
4. Binary `L²` direct sums on `WithLp 2 (H₁ × H₂)` (`withLpProdMap`),
5. Indexed Hilbert direct sums via `lp.mapCLM 2` (`mapCLM`).

## Main declarations

* `Papers.«arxiv-2207.02115».IsTwistedTupleWith.reindex`,
  `Papers.«arxiv-2207.02115».IsTwistedContraction.reindex`,
  `Papers.«arxiv-2207.02115».IsTwistedIsometry.reindex`.
* `Papers.«arxiv-2207.02115».IsTwistedTupleWith.conj`,
  `Papers.«arxiv-2207.02115».IsTwistedContraction.conj`,
  `Papers.«arxiv-2207.02115».IsTwistedIsometry.conj`.
* `Papers.«arxiv-2207.02115».IsTwistedTupleWith.restrict`.
* `Papers.«arxiv-2207.02115».IsTwistedTupleWith.withLpProdMap`,
  `Papers.«arxiv-2207.02115».IsDoublyTwistedContraction.withLpProdMap`,
  `Papers.«arxiv-2207.02115».IsDoublyTwistedIsometry.withLpProdMap`.
* `Papers.«arxiv-2207.02115».IsTwistedContraction.mapCLM`,
  `Papers.«arxiv-2207.02115».IsTwistedIsometry.mapCLM`.

## Source correspondence

Supports the block-diagonal and direct-sum constructions and subspace restrictions in Sections 3
and 4 of `main.tex` (Examples 3.4 & 3.6, Theorems 3.8, 3.9, 4.2,
and 4.3).
-/

public section

namespace Papers.arxiv_2207_02115

open ContinuousLinearMap OperatorDilation
open scoped ENNReal InnerProduct InnerProductSpace lp

section Helpers

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma opNorm_le_one_of_isometry {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] {V : E →L[ℂ] F} (hV : Isometry V) : ‖V‖ ≤ 1 :=
  opNorm_le_bound V zero_le_one fun x ↦ by rw [one_mul, hV.norm_map_of_map_zero (map_zero V)]

private lemma opNorm_le_one_of_mem_unitary {U : H →L[ℂ] H}
    (hU : U ∈ unitary (H →L[ℂ] H)) : ‖U‖ ≤ 1 := by
  have h1 : U† ∘L U = 1 := by
    have h := (Unitary.mem_iff.mp hU).1
    rwa [star_eq_adjoint, ContinuousLinearMap.mul_def] at h
  exact opNorm_le_one_of_isometry ((isometry_iff_adjoint_comp_self U).mpr h1)


end Helpers

/-! ### 5. Permanence under Reindexing, Conjugation, Restriction, and Direct Sums -/

section Permanence

section Reindexing

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Injective reindexing preserves `IsUnitaryTwist`. -/
theorem IsUnitaryTwist.reindex {m n : ℕ} {U : Fin n → Fin n → H →L[ℂ] H}
    (hU : IsUnitaryTwist U) {f : Fin m → Fin n} (hf : Function.Injective f) :
    IsUnitaryTwist (fun i j ↦ U (f i) (f j)) :=
  isUnitaryTwist_iff_of_ne.mpr
    ⟨fun _ _ hij ↦ hU.mem_unitary_of_ne (hf.ne hij),
     fun _ _ hij ↦ hU.swap_eq_adjoint (hf.ne hij),
     fun _ _ _ _ hij hkl ↦ hU.commute_of_ne (hf.ne hij) (hf.ne hkl)⟩

/-- Injective reindexing preserves `IsTwistedTupleWith`. -/
theorem IsTwistedTupleWith.reindex {m n : ℕ} {U : Fin n → Fin n → H →L[ℂ] H}
    {T : Fin n → H →L[ℂ] H} (hT : IsTwistedTupleWith U T) {f : Fin m → Fin n}
    (hf : Function.Injective f) :
    IsTwistedTupleWith (fun i j ↦ U (f i) (f j)) (T ∘ f) :=
  ⟨hT.1.reindex hf,
   fun i j hij ↦ hT.2.1 (f i) (f j) (hf.ne hij),
   fun i j hij ↦ hT.2.2.1 (f i) (f j) (hf.ne hij),
   fun i j k hij ↦ hT.2.2.2 (f i) (f j) (f k) (hf.ne hij)⟩

/-- Injective reindexing preserves `IsTwistedTuple`. -/
theorem IsTwistedTuple.reindex {m n : ℕ} {T : Fin n → H →L[ℂ] H}
    (hT : IsTwistedTuple T) {f : Fin m → Fin n} (hf : Function.Injective f) :
    IsTwistedTuple (T ∘ f) := let ⟨U, hU⟩ := hT; ⟨fun i j ↦ U (f i) (f j), hU.reindex hf⟩

/-- Injective reindexing preserves `IsTwistedContraction`. -/
theorem IsTwistedContraction.reindex {m n : ℕ} {T : Fin n → H →L[ℂ] H}
    (hT : IsTwistedContraction T) {f : Fin m → Fin n} (hf : Function.Injective f) :
    IsTwistedContraction (T ∘ f) := ⟨fun i ↦ hT.1 (f i), hT.2.reindex hf⟩

/-- Injective reindexing preserves `IsTwistedIsometry`. -/
theorem IsTwistedIsometry.reindex {m n : ℕ} {T : Fin n → H →L[ℂ] H}
    (hT : IsTwistedIsometry T) {f : Fin m → Fin n} (hf : Function.Injective f) :
    IsTwistedIsometry (T ∘ f) := ⟨fun i ↦ hT.1 (f i), hT.2.reindex hf⟩

end Reindexing

section Conjugation

variable {H H' : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H']

/-- Unitary conjugation via `e.conjStarAlgEquiv` preserves `IsUnitaryTwist`. -/
theorem IsUnitaryTwist.conj (e : H ≃ₗᵢ[ℂ] H') {n : ℕ} {U : Fin n → Fin n → H →L[ℂ] H}
    (hU : IsUnitaryTwist U) : IsUnitaryTwist (fun i j ↦ e.conjStarAlgEquiv (U i j)) := by
  refine ⟨fun i j hij ↦ ?_, fun i j hij ↦ ?_, fun i j k l hij hkl ↦ ?_⟩
  · obtain ⟨h₁, h₂⟩ := Unitary.mem_iff.mp (hU.1 i j hij)
    exact Unitary.mem_iff.mpr
      ⟨by rw [← map_star, ← map_mul, h₁, map_one], by rw [← map_star, ← map_mul, h₂, map_one]⟩
  · dsimp only; rw [hU.2.1 i j hij, ← star_eq_adjoint, ← star_eq_adjoint, map_star]
  · exact (hU.2.2 i j k l hij hkl).map e.conjStarAlgEquiv

/-- Unitary conjugation via `e.conjStarAlgEquiv` preserves `IsTwistedTupleWith`. -/
theorem IsTwistedTupleWith.conj (e : H ≃ₗᵢ[ℂ] H') {n : ℕ} {U : Fin n → Fin n → H →L[ℂ] H}
    {T : Fin n → H →L[ℂ] H} (hT : IsTwistedTupleWith U T) :
    IsTwistedTupleWith (fun i j ↦ e.conjStarAlgEquiv (U i j))
      (fun i ↦ e.conjStarAlgEquiv (T i)) := by
  refine ⟨hT.1.conj e, fun i j hij ↦ ?_, fun i j hij ↦ ?_, fun i j k hij ↦ ?_⟩
  · change e.conjStarAlgEquiv (T i) * e.conjStarAlgEquiv (T j) =
      e.conjStarAlgEquiv (U i j) * (e.conjStarAlgEquiv (T j) * e.conjStarAlgEquiv (T i))
    rw [← map_mul, ← map_mul, ← map_mul]; exact congrArg e.conjStarAlgEquiv (hT.2.1 i j hij)
  · change star (e.conjStarAlgEquiv (T i)) * e.conjStarAlgEquiv (T j) =
      star (e.conjStarAlgEquiv (U i j)) *
        (e.conjStarAlgEquiv (T j) * star (e.conjStarAlgEquiv (T i)))
    rw [← map_star, ← map_star, ← map_mul, ← map_mul, ← map_mul]
    exact congrArg e.conjStarAlgEquiv (hT.2.2.1 i j hij)
  · change e.conjStarAlgEquiv (T k) * e.conjStarAlgEquiv (U i j) =
      e.conjStarAlgEquiv (U i j) * e.conjStarAlgEquiv (T k)
    rw [← map_mul, ← map_mul]; exact congrArg e.conjStarAlgEquiv (hT.2.2.2 i j k hij)

/-- Unitary conjugation preserves `IsTwistedTuple`. -/
theorem IsTwistedTuple.conj (e : H ≃ₗᵢ[ℂ] H') {n : ℕ} {T : Fin n → H →L[ℂ] H}
    (hT : IsTwistedTuple T) : IsTwistedTuple (fun i ↦ e.conjStarAlgEquiv (T i)) :=
  let ⟨U, hU⟩ := hT; ⟨fun i j ↦ e.conjStarAlgEquiv (U i j), hU.conj e⟩

/-- Unitary conjugation preserves `IsTwistedContraction`. -/
theorem IsTwistedContraction.conj (e : H ≃ₗᵢ[ℂ] H') {n : ℕ} {T : Fin n → H →L[ℂ] H}
    (hT : IsTwistedContraction T) : IsTwistedContraction (fun i ↦ e.conjStarAlgEquiv (T i)) := by
  refine ⟨fun i ↦ opNorm_le_bound _ zero_le_one fun x ↦ ?_, hT.2.conj e⟩
  simp only [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply, LinearIsometryEquiv.norm_map,
    one_mul]
  exact ((T i).le_of_opNorm_le (hT.1 i) (e.symm x)).trans (by simp)

/-- Unitary conjugation preserves `IsTwistedIsometry`. -/
theorem IsTwistedIsometry.conj (e : H ≃ₗᵢ[ℂ] H') {n : ℕ} {T : Fin n → H →L[ℂ] H}
    (hT : IsTwistedIsometry T) : IsTwistedIsometry (fun i ↦ e.conjStarAlgEquiv (T i)) :=
  ⟨fun i ↦ e.isometry.comp ((hT.1 i).comp e.symm.isometry), hT.2.conj e⟩

end Conjugation

section Restriction

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Restricting a $\mathcal{U}_n$-twisted tuple `(U, T)` to a closed subspace `M` invariant under
every `T i`, `(T i)†`, `U i j`, and `(U i j)†` preserves `IsTwistedTupleWith`. -/
theorem IsTwistedTupleWith.restrict {n : ℕ} {U : Fin n → Fin n → H →L[ℂ] H}
    {T : Fin n → H →L[ℂ] H} (hT : IsTwistedTupleWith U T)
    {M : Submodule ℂ H} [CompleteSpace M]
    (hTM : ∀ i, ∀ x ∈ M, T i x ∈ M) (hTaM : ∀ i, ∀ x ∈ M, ((T i)†) x ∈ M)
    (hUM : ∀ i j, ∀ x ∈ M, U i j x ∈ M) (hUaM : ∀ i j, ∀ x ∈ M, ((U i j)†) x ∈ M) :
    IsTwistedTupleWith (fun i j ↦ (U i j).restrict (hUM i j))
      (fun i ↦ (T i).restrict (hTM i)) := by
  have hadjT : ∀ i, ((T i).restrict (hTM i))† = ((T i)†).restrict (hTaM i) :=
    fun i ↦ ContinuousLinearMap.adjoint_restrict (hTM i) (hTaM i)
  have hadjU : ∀ i j, ((U i j).restrict (hUM i j))† = ((U i j)†).restrict (hUaM i j) :=
    fun i j ↦ ContinuousLinearMap.adjoint_restrict (hUM i j) (hUaM i j)
  refine ⟨⟨fun i j hij ↦ ?_, fun i j hij ↦ ?_, fun i j k l hij hkl ↦ ?_⟩,
    fun i j hij ↦ ?_, fun i j hij ↦ ?_, fun i j k hij ↦ ?_⟩
  · rw [Unitary.mem_iff, star_eq_adjoint, hadjU i j]
    constructor <;> ext x
    · simpa [coe_restrict_apply] using
        DFunLike.congr_fun (hT.1.adjoint_comp_self (ne_of_lt hij)) x.1
    · simpa [coe_restrict_apply] using
        DFunLike.congr_fun (hT.1.comp_adjoint_self (ne_of_lt hij)) x.1
  · dsimp only; rw [hadjU i j]; ext x
    simpa [coe_restrict_apply] using DFunLike.congr_fun (hT.1.2.1 i j hij) x.1
  · change (U i j).restrict (hUM i j) ∘L (U k l).restrict (hUM k l) =
      (U k l).restrict (hUM k l) ∘L (U i j).restrict (hUM i j)
    ext x; simpa [coe_restrict_apply] using DFunLike.congr_fun (hT.1.2.2 i j k l hij hkl).eq x.1
  · ext x; simpa [coe_restrict_apply] using DFunLike.congr_fun (hT.2.1 i j hij) x.1
  · dsimp only; rw [hadjT i, hadjU i j]; ext x
    simpa [coe_restrict_apply] using DFunLike.congr_fun (hT.2.2.1 i j hij) x.1
  · ext x; simpa [coe_restrict_apply] using DFunLike.congr_fun (hT.2.2.2 i j k hij) x.1

end Restriction

section BinaryDirectSum

variable {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]

omit [CompleteSpace H₁] [CompleteSpace H₂] in
private lemma withLpProdMap_one :
    (1 : H₁ →L[ℂ] H₁).withLpProdMap 2 (1 : H₂ →L[ℂ] H₂) = 1 := by
  ext x; rw [withLpProdMap_apply]; exact WithLp.toLp_ofLp 2 x

omit [CompleteSpace H₁] [CompleteSpace H₂] in
private lemma withLpProdMap_comp (A₁ B₁ : H₁ →L[ℂ] H₁) (A₂ B₂ : H₂ →L[ℂ] H₂) :
    (A₁ ∘L B₁).withLpProdMap 2 (A₂ ∘L B₂) =
      (A₁.withLpProdMap 2 A₂) ∘L (B₁.withLpProdMap 2 B₂) := by
  ext x; simp [withLpProdMap_apply]

private lemma adjoint_withLpProdMap (A₁ : H₁ →L[ℂ] H₁) (A₂ : H₂ →L[ℂ] H₂) :
    (A₁.withLpProdMap 2 A₂)† = (A₁†).withLpProdMap 2 (A₂†) := by
  refine ((eq_adjoint_iff _ _).mpr fun x y ↦ ?_).symm
  simp [WithLp.prod_inner_apply, adjoint_inner_left]

private lemma mem_unitary_withLpProdMap {U₁ : H₁ →L[ℂ] H₁} {U₂ : H₂ →L[ℂ] H₂}
    (h₁ : U₁ ∈ unitary (H₁ →L[ℂ] H₁)) (h₂ : U₂ ∈ unitary (H₂ →L[ℂ] H₂)) :
    U₁.withLpProdMap 2 U₂ ∈ unitary (WithLp 2 (H₁ × H₂) →L[ℂ] WithLp 2 (H₁ × H₂)) := by
  obtain ⟨h₁l, h₁r⟩ := Unitary.mem_iff.mp h₁
  obtain ⟨h₂l, h₂r⟩ := Unitary.mem_iff.mp h₂
  rw [star_eq_adjoint, ContinuousLinearMap.mul_def] at h₁l h₁r h₂l h₂r
  rw [Unitary.mem_iff, star_eq_adjoint, adjoint_withLpProdMap, ContinuousLinearMap.mul_def,
    ContinuousLinearMap.mul_def, ← withLpProdMap_comp, ← withLpProdMap_comp, h₁l, h₂l, h₁r, h₂r,
    withLpProdMap_one]
  exact ⟨rfl, rfl⟩

private lemma isometry_withLpProdMap {V₁ : H₁ →L[ℂ] H₁} {V₂ : H₂ →L[ℂ] H₂}
    (h₁ : Isometry V₁) (h₂ : Isometry V₂) : Isometry (V₁.withLpProdMap 2 V₂) := by
  rw [isometry_iff_adjoint_comp_self, adjoint_withLpProdMap, ← withLpProdMap_comp,
    (isometry_iff_adjoint_comp_self V₁).mp h₁, (isometry_iff_adjoint_comp_self V₂).mp h₂,
    withLpProdMap_one]

/-- Binary `L²` direct sum on `WithLp 2 (H₁ × H₂)` preserves `IsUnitaryTwist`. -/
theorem IsUnitaryTwist.withLpProdMap {n : ℕ} {U₁ : Fin n → Fin n → H₁ →L[ℂ] H₁}
    {U₂ : Fin n → Fin n → H₂ →L[ℂ] H₂} (hU₁ : IsUnitaryTwist U₁) (hU₂ : IsUnitaryTwist U₂) :
    IsUnitaryTwist (fun i j ↦ (U₁ i j).withLpProdMap 2 (U₂ i j)) := by
  refine ⟨fun i j hij ↦ mem_unitary_withLpProdMap (hU₁.1 i j hij) (hU₂.1 i j hij),
    fun i j hij ↦ ?_, fun i j k l hij hkl ↦ ?_⟩
  · dsimp only; rw [adjoint_withLpProdMap, hU₁.2.1 i j hij, hU₂.2.1 i j hij]
  · change ((U₁ i j).withLpProdMap 2 (U₂ i j)) ∘L ((U₁ k l).withLpProdMap 2 (U₂ k l)) =
      ((U₁ k l).withLpProdMap 2 (U₂ k l)) ∘L ((U₁ i j).withLpProdMap 2 (U₂ i j))
    rw [← withLpProdMap_comp, ← withLpProdMap_comp]
    exact congrArg₂ (fun a b ↦ a.withLpProdMap 2 b)
      (hU₁.2.2 i j k l hij hkl).eq (hU₂.2.2 i j k l hij hkl).eq

/-- Binary `L²` direct sum on `WithLp 2 (H₁ × H₂)` preserves `IsTwistedTupleWith`. -/
theorem IsTwistedTupleWith.withLpProdMap {n : ℕ} {U₁ : Fin n → Fin n → H₁ →L[ℂ] H₁}
    {U₂ : Fin n → Fin n → H₂ →L[ℂ] H₂} {T₁ : Fin n → H₁ →L[ℂ] H₁} {T₂ : Fin n → H₂ →L[ℂ] H₂}
    (hT₁ : IsTwistedTupleWith U₁ T₁) (hT₂ : IsTwistedTupleWith U₂ T₂) :
    IsTwistedTupleWith (fun i j ↦ (U₁ i j).withLpProdMap 2 (U₂ i j))
      (fun i ↦ (T₁ i).withLpProdMap 2 (T₂ i)) :=
  ⟨hT₁.1.withLpProdMap hT₂.1,
   fun i j hij ↦ by
     simp only [← withLpProdMap_comp]
     exact congrArg₂ _ (hT₁.2.1 i j hij) (hT₂.2.1 i j hij),
   fun i j hij ↦ by
     simp only [adjoint_withLpProdMap, ← withLpProdMap_comp]
     exact congrArg₂ _ (hT₁.2.2.1 i j hij) (hT₂.2.2.1 i j hij),
   fun i j k hij ↦ by
     simp only [← withLpProdMap_comp]
     exact congrArg₂ _ (hT₁.2.2.2 i j k hij) (hT₂.2.2.2 i j k hij)⟩

/-- Binary `L²` direct sum on `WithLp 2 (H₁ × H₂)` preserves `IsTwistedContraction`. -/
theorem IsTwistedContraction.withLpProdMap {n : ℕ} {T₁ : Fin n → H₁ →L[ℂ] H₁}
    {T₂ : Fin n → H₂ →L[ℂ] H₂} (hT₁ : IsTwistedContraction T₁)
    (hT₂ : IsTwistedContraction T₂) :
    IsTwistedContraction (fun i ↦ (T₁ i).withLpProdMap 2 (T₂ i)) := by
  obtain ⟨U₁, hU₁⟩ := hT₁.2; obtain ⟨U₂, hU₂⟩ := hT₂.2
  exact ⟨fun i ↦ by rw [norm_withLpProdMap]; exact max_le (hT₁.1 i) (hT₂.1 i),
    _, hU₁.withLpProdMap hU₂⟩

/-- Binary `L²` direct sum on `WithLp 2 (H₁ × H₂)` preserves `IsTwistedIsometry`. -/
theorem IsTwistedIsometry.withLpProdMap {n : ℕ} {T₁ : Fin n → H₁ →L[ℂ] H₁}
    {T₂ : Fin n → H₂ →L[ℂ] H₂} (hT₁ : IsTwistedIsometry T₁)
    (hT₂ : IsTwistedIsometry T₂) :
    IsTwistedIsometry (fun i ↦ (T₁ i).withLpProdMap 2 (T₂ i)) := by
  obtain ⟨U₁, hU₁⟩ := hT₁.2; obtain ⟨U₂, hU₂⟩ := hT₂.2
  exact ⟨fun i ↦ isometry_withLpProdMap (hT₁.1 i) (hT₂.1 i), _, hU₁.withLpProdMap hU₂⟩

/-- Binary `L²` direct sum on `WithLp 2 (H₁ × H₂)` preserves `IsDoublyTwistedWith`. -/
theorem IsDoublyTwistedWith.withLpProdMap {U₁ A₁ B₁ : H₁ →L[ℂ] H₁} {U₂ A₂ B₂ : H₂ →L[ℂ] H₂}
    (h₁ : IsDoublyTwistedWith U₁ A₁ B₁) (h₂ : IsDoublyTwistedWith U₂ A₂ B₂) :
    IsDoublyTwistedWith (U₁.withLpProdMap 2 U₂) (A₁.withLpProdMap 2 A₂)
      (B₁.withLpProdMap 2 B₂) :=
  ⟨mem_unitary_withLpProdMap h₁.1 h₂.1,
   by simp only [← withLpProdMap_comp]; exact congrArg₂ _ h₁.2.1 h₂.2.1,
   by simp only [adjoint_withLpProdMap, ← withLpProdMap_comp]; exact congrArg₂ _ h₁.2.2.1 h₂.2.2.1,
   by simp only [← withLpProdMap_comp]; exact congrArg₂ _ h₁.2.2.2.1 h₂.2.2.2.1,
   by simp only [← withLpProdMap_comp]; exact congrArg₂ _ h₁.2.2.2.2 h₂.2.2.2.2⟩

/-- Binary `L²` direct sum preserves `IsDoublyTwistedContraction`. -/
theorem IsDoublyTwistedContraction.withLpProdMap {A₁ B₁ : H₁ →L[ℂ] H₁} {A₂ B₂ : H₂ →L[ℂ] H₂}
    (h₁ : IsDoublyTwistedContraction A₁ B₁) (h₂ : IsDoublyTwistedContraction A₂ B₂) :
    IsDoublyTwistedContraction (A₁.withLpProdMap 2 A₂) (B₁.withLpProdMap 2 B₂) := by
  obtain ⟨U₁, hU₁⟩ := h₁.2.2; obtain ⟨U₂, hU₂⟩ := h₂.2.2
  exact ⟨by rw [norm_withLpProdMap]; exact max_le h₁.1 h₂.1,
    by rw [norm_withLpProdMap]; exact max_le h₁.2.1 h₂.2.1, _, hU₁.withLpProdMap hU₂⟩

/-- Binary `L²` direct sum preserves `IsDoublyTwistedIsometry`. -/
theorem IsDoublyTwistedIsometry.withLpProdMap {A₁ B₁ : H₁ →L[ℂ] H₁} {A₂ B₂ : H₂ →L[ℂ] H₂}
    (h₁ : IsDoublyTwistedIsometry A₁ B₁) (h₂ : IsDoublyTwistedIsometry A₂ B₂) :
    IsDoublyTwistedIsometry (A₁.withLpProdMap 2 A₂) (B₁.withLpProdMap 2 B₂) := by
  obtain ⟨U₁, hU₁⟩ := h₁.2.2; obtain ⟨U₂, hU₂⟩ := h₂.2.2
  exact ⟨isometry_withLpProdMap h₁.1 h₂.1, isometry_withLpProdMap h₁.2.1 h₂.2.1,
    _, hU₁.withLpProdMap hU₂⟩

end BinaryDirectSum

section HilbertDirectSum

variable {ι : Type*} {E : ι → Type*}
  [∀ α, NormedAddCommGroup (E α)] [∀ α, InnerProductSpace ℂ (E α)] [∀ α, CompleteSpace (E α)]

private lemma exists_unit_norm_twist {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {n : ℕ} {T : Fin n → H →L[ℂ] H} (hT : IsTwistedTuple T) :
    ∃ U, IsTwistedTupleWith U T ∧ ∀ i j, ‖U i j‖ ≤ 1 := by
  obtain ⟨U₀, hU₀⟩ := hT
  refine ⟨fun i j ↦ if i = j then 1 else U₀ i j,
    ⟨⟨fun i j hij ↦ ?_, fun i j hij ↦ ?_, fun i j k l hij hkl ↦ ?_⟩,
      fun i j hij ↦ ?_, fun i j hij ↦ ?_, fun i j k hij ↦ ?_⟩, fun i j ↦ ?_⟩
  · dsimp only; split_ifs with h
    · exact absurd h (ne_of_lt hij)
    · exact hU₀.1.1 i j hij
  · dsimp only; split_ifs with h1 h2 h2
    · exact absurd h1.symm (ne_of_lt hij)
    · exact absurd h1.symm (ne_of_lt hij)
    · exact absurd h2 (ne_of_lt hij)
    · exact hU₀.1.2.1 i j hij
  · change (if i = j then 1 else U₀ i j) * (if k = l then 1 else U₀ k l) =
      (if k = l then 1 else U₀ k l) * (if i = j then 1 else U₀ i j)
    split_ifs with h1 h2 h2
    · exact absurd h1 (ne_of_lt hij)
    · exact absurd h1 (ne_of_lt hij)
    · exact absurd h2 (ne_of_lt hkl)
    · exact (hU₀.1.2.2 i j k l hij hkl).eq
  · dsimp only; split_ifs with h
    · exact absurd h hij
    · exact hU₀.2.1 i j hij
  · dsimp only; split_ifs with h
    · exact absurd h hij
    · exact hU₀.2.2.1 i j hij
  · dsimp only; split_ifs with h
    · exact absurd h hij
    · exact hU₀.2.2.2 i j k hij
  · dsimp only; split_ifs with h
    · exact norm_id_le
    · exact opNorm_le_one_of_mem_unitary (hU₀.1.mem_unitary_of_ne h)

/-- Indexed Hilbert direct sum via `lp.mapCLM 2` preserves `IsUnitaryTwist` for uniformly bounded
twist families. -/
theorem IsUnitaryTwist.mapCLM {n : ℕ} {U : ∀ α, Fin n → Fin n → E α →L[ℂ] E α}
    (hU : ∀ α, IsUnitaryTwist (U α)) {K : Fin n → Fin n → ℝ}
    (hK : ∀ i j, 0 ≤ K i j) (hUK : ∀ i j α, ‖U α i j‖ ≤ K i j) :
    IsUnitaryTwist (fun i j ↦ lp.mapCLM 2 (fun α ↦ U α i j) (hK i j) (hUK i j)) := by
  have hadj_le : ∀ i j α, ‖(U α i j)†‖ ≤ K i j := fun i j α ↦ by
    simpa only [ContinuousLinearMap.adjoint.norm_map] using hUK i j α
  refine ⟨fun i j hij ↦ ?_, fun i j hij ↦ ?_, fun i j k l hij hkl ↦ ?_⟩
  · rw [Unitary.mem_iff, star_eq_adjoint,
      lp.adjoint_mapCLM _ (hK i j) (hUK i j) (hK i j) (hadj_le i j)]
    have hmul_nonneg : 0 ≤ K i j * K i j := mul_nonneg (hK i j) (hK i j)
    have hmul_le1 : ∀ α, ‖(U α i j)† ∘L U α i j‖ ≤ K i j * K i j := fun α ↦
      (opNorm_comp_le _ _).trans (mul_le_mul (hadj_le i j α) (hUK i j α) (norm_nonneg _) (hK i j))
    have hmul_le2 : ∀ α, ‖U α i j ∘L (U α i j)†‖ ≤ K i j * K i j := fun α ↦
      (opNorm_comp_le _ _).trans (mul_le_mul (hUK i j α) (hadj_le i j α) (norm_nonneg _) (hK i j))
    constructor
    · rw [ContinuousLinearMap.mul_def,
        ← lp.mapCLM_comp _ _ (hK i j) (hadj_le i j) (hK i j) (hUK i j) hmul_nonneg hmul_le1]
      exact (lp.mapCLM_congr (funext fun α ↦ (hU α).adjoint_comp_self (ne_of_lt hij))
        hmul_nonneg hmul_le1 zero_le_one (fun _ ↦ norm_id_le)).trans
        (lp.mapCLM_id zero_le_one (fun _ ↦ norm_id_le))
    · rw [ContinuousLinearMap.mul_def,
        ← lp.mapCLM_comp _ _ (hK i j) (hUK i j) (hK i j) (hadj_le i j) hmul_nonneg hmul_le2]
      exact (lp.mapCLM_congr (funext fun α ↦ (hU α).comp_adjoint_self (ne_of_lt hij))
        hmul_nonneg hmul_le2 zero_le_one (fun _ ↦ norm_id_le)).trans
        (lp.mapCLM_id zero_le_one (fun _ ↦ norm_id_le))
  · rw [lp.adjoint_mapCLM _ (hK i j) (hUK i j) (hK i j) (hadj_le i j)]
    exact lp.mapCLM_congr (funext fun α ↦ (hU α).2.1 i j hij)
      (hK j i) (hUK j i) (hK i j) (hadj_le i j)
  · change lp.mapCLM 2 (fun α ↦ U α i j) (hK i j) (hUK i j) ∘L
        lp.mapCLM 2 (fun α ↦ U α k l) (hK k l) (hUK k l) =
      lp.mapCLM 2 (fun α ↦ U α k l) (hK k l) (hUK k l) ∘L
        lp.mapCLM 2 (fun α ↦ U α i j) (hK i j) (hUK i j)
    ext x α; exact DFunLike.congr_fun ((hU α).2.2 i j k l hij hkl).eq (x α)

/-- Indexed Hilbert direct sum via `lp.mapCLM 2` preserves `IsTwistedTupleWith` for uniformly
bounded operator and twist families. -/
theorem IsTwistedTupleWith.mapCLM {n : ℕ} {U : ∀ α, Fin n → Fin n → E α →L[ℂ] E α}
    {T : ∀ α, Fin n → E α →L[ℂ] E α} (hT : ∀ α, IsTwistedTupleWith (U α) (T α))
    {KU : Fin n → Fin n → ℝ} (hKU : ∀ i j, 0 ≤ KU i j) (hUK : ∀ i j α, ‖U α i j‖ ≤ KU i j)
    {KT : Fin n → ℝ} (hKT : ∀ i, 0 ≤ KT i) (hTK : ∀ i α, ‖T α i‖ ≤ KT i) :
    IsTwistedTupleWith
      (fun i j ↦ lp.mapCLM 2 (fun α ↦ U α i j) (hKU i j) (hUK i j))
      (fun i ↦ lp.mapCLM 2 (fun α ↦ T α i) (hKT i) (hTK i)) := by
  have hadjT : ∀ i α, ‖(T α i)†‖ ≤ KT i := fun i α ↦ by
    simpa only [ContinuousLinearMap.adjoint.norm_map] using hTK i α
  have hadjU : ∀ i j α, ‖(U α i j)†‖ ≤ KU i j := fun i j α ↦ by
    simpa only [ContinuousLinearMap.adjoint.norm_map] using hUK i j α
  refine ⟨IsUnitaryTwist.mapCLM (fun α ↦ (hT α).1) hKU hUK,
    fun i j hij ↦ ?_, fun i j hij ↦ ?_, fun i j k hij ↦ ?_⟩
  · ext x α; exact DFunLike.congr_fun ((hT α).2.1 i j hij) (x α)
  · dsimp only
    rw [lp.adjoint_mapCLM _ (hKT i) (hTK i) (hKT i) (hadjT i),
      lp.adjoint_mapCLM _ (hKU i j) (hUK i j) (hKU i j) (hadjU i j)]
    ext x α; exact DFunLike.congr_fun ((hT α).2.2.1 i j hij) (x α)
  · ext x α; exact DFunLike.congr_fun ((hT α).2.2.2 i j k hij) (x α)

/-- Indexed Hilbert direct sum via `lp.mapCLM 2` preserves `IsTwistedContractionWith` with
explicit twist `lp.mapCLM 2 (fun α ↦ U α i j)`. -/
theorem IsTwistedContractionWith.mapCLM {n : ℕ} {U : ∀ α, Fin n → Fin n → E α →L[ℂ] E α}
    {T : ∀ α, Fin n → E α →L[ℂ] E α} (hT : ∀ α, IsTwistedContractionWith (U α) (T α))
    {KU : Fin n → Fin n → ℝ} (hKU : ∀ i j, 0 ≤ KU i j) (hUK : ∀ i j α, ‖U α i j‖ ≤ KU i j) :
    IsTwistedContractionWith
      (fun i j ↦ lp.mapCLM 2 (fun α ↦ U α i j) (hKU i j) (hUK i j))
      (fun i ↦ lp.mapCLM 2 (fun α ↦ T α i) zero_le_one (fun α ↦ (hT α).1 i)) :=
  ⟨fun i ↦ lp.norm_mapCLM_le 2 _ zero_le_one (fun α ↦ (hT α).1 i),
   IsTwistedTupleWith.mapCLM (fun α ↦ (hT α).2) hKU hUK
     (fun _ ↦ zero_le_one) (fun i α ↦ (hT α).1 i)⟩

/-- Indexed Hilbert direct sum via `lp.mapCLM 2` preserves `IsTwistedContraction`. -/
theorem IsTwistedContraction.mapCLM {n : ℕ} {T : ∀ α, Fin n → E α →L[ℂ] E α}
    (hT : ∀ α, IsTwistedContraction (T α)) :
    IsTwistedContraction
      (fun i ↦ lp.mapCLM 2 (fun α ↦ T α i) zero_le_one (fun α ↦ (hT α).1 i)) := by
  let U : ∀ α, Fin n → Fin n → E α →L[ℂ] E α :=
    fun α ↦ Classical.choose (exists_unit_norm_twist (hT α).2)
  have hU : ∀ α, IsTwistedTupleWith (U α) (T α) ∧ ∀ i j, ‖U α i j‖ ≤ 1 :=
    fun α ↦ Classical.choose_spec (exists_unit_norm_twist (hT α).2)
  exact isTwistedContraction_iff_exists.mpr
    ⟨_, IsTwistedContractionWith.mapCLM (fun α ↦ ⟨(hT α).1, (hU α).1⟩)
      (fun _ _ ↦ zero_le_one) (fun i j α ↦ (hU α).2 i j)⟩

/-- Indexed Hilbert direct sum via `lp.mapCLM 2` preserves `IsTwistedIsometryWith` with explicit
twist `lp.mapCLM 2 (fun α ↦ U α i j)`. -/
theorem IsTwistedIsometryWith.mapCLM {n : ℕ} {U : ∀ α, Fin n → Fin n → E α →L[ℂ] E α}
    {T : ∀ α, Fin n → E α →L[ℂ] E α} (hT : ∀ α, IsTwistedIsometryWith (U α) (T α))
    {KU : Fin n → Fin n → ℝ} (hKU : ∀ i j, 0 ≤ KU i j) (hUK : ∀ i j α, ‖U α i j‖ ≤ KU i j) :
    IsTwistedIsometryWith
      (fun i j ↦ lp.mapCLM 2 (fun α ↦ U α i j) (hKU i j) (hUK i j))
      (fun i ↦ lp.mapCLM 2 (fun α ↦ T α i) zero_le_one
        (fun α ↦ (hT α).isTwistedContractionWith.1 i)) := by
  have hTK : ∀ i α, ‖T α i‖ ≤ 1 := fun i α ↦ (hT α).isTwistedContractionWith.1 i
  have hadjTK : ∀ i α, ‖(T α i)†‖ ≤ 1 := fun i α ↦ by
    simpa only [ContinuousLinearMap.adjoint.norm_map] using hTK i α
  refine ⟨fun i ↦ ?_, IsTwistedTupleWith.mapCLM (fun α ↦ (hT α).2) hKU hUK
    (fun _ ↦ zero_le_one) hTK⟩
  rw [isometry_iff_adjoint_comp_self,
    lp.adjoint_mapCLM _ zero_le_one (hTK i) zero_le_one (hadjTK i)]
  have hcomp_le : ∀ α, ‖(T α i)† ∘L T α i‖ ≤ 1 := fun α ↦ by
    rw [(isometry_iff_adjoint_comp_self (T α i)).mp ((hT α).1 i)]
    exact norm_id_le
  rw [← lp.mapCLM_comp _ _ zero_le_one (hadjTK i) zero_le_one (hTK i) zero_le_one hcomp_le]
  exact (lp.mapCLM_congr
      (funext fun α ↦ (isometry_iff_adjoint_comp_self (T α i)).mp ((hT α).1 i))
      zero_le_one hcomp_le zero_le_one (fun _ ↦ norm_id_le)).trans
    (lp.mapCLM_id zero_le_one (fun _ ↦ norm_id_le))

/-- Indexed Hilbert direct sum via `lp.mapCLM 2` preserves `IsTwistedIsometry`. -/
theorem IsTwistedIsometry.mapCLM {n : ℕ} {T : ∀ α, Fin n → E α →L[ℂ] E α}
    (hT : ∀ α, IsTwistedIsometry (T α)) :
    IsTwistedIsometry
      (fun i ↦ lp.mapCLM 2 (fun α ↦ T α i) zero_le_one
        (fun α ↦ (hT α).isTwistedContraction.1 i)) := by
  let U : ∀ α, Fin n → Fin n → E α →L[ℂ] E α :=
    fun α ↦ Classical.choose (exists_unit_norm_twist (hT α).2)
  have hU : ∀ α, IsTwistedTupleWith (U α) (T α) ∧ ∀ i j, ‖U α i j‖ ≤ 1 :=
    fun α ↦ Classical.choose_spec (exists_unit_norm_twist (hT α).2)
  exact isTwistedIsometry_iff_exists.mpr
    ⟨_, IsTwistedIsometryWith.mapCLM (fun α ↦ ⟨(hT α).1, (hU α).1⟩)
      (fun _ _ ↦ zero_le_one) (fun i j α ↦ (hU α).2 i j)⟩

end HilbertDirectSum

end Permanence

end Papers.arxiv_2207_02115
