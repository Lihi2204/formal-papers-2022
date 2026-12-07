module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rachna Aggarwal, Krishnendu Gongopadhyay,
   Mukund Madhav Mishra, "Fixed points and normal automorphisms of the unit ball of bounded
   operators on $\mathbb{C}^n$", arXiv:2210.16759 (v4), https://arxiv.org/abs/2210.16759, DOI:
   https://doi.org/10.1007/s43037-023-00255-4. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.SetTheory.Cardinal.Basic
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.SetTheory.Cardinal.Arithmetic

/-!
# Unequal Hilbert Dimension

Defines `HasDifferentHilbertDim H K` as the nonexistence of a `ℂ`-linear isometric equivalence
`H ≃ₗᵢ[ℂ] K` and characterizes it via Hilbert-basis index bijections and cardinalities, with
finite-dimensional Euclidean specializations for `arXiv:2210.16759v4`.

## Main declarations
* `Papers.arxiv_2210_16759.HasDifferentHilbertDim`,
  `Papers.arxiv_2210_16759.hasDifferentHilbertDim_iff_isEmpty_equiv`,
  `Papers.arxiv_2210_16759.hasDifferentHilbertDim_iff_cardinal_ne`,
  `Papers.arxiv_2210_16759.hasDifferentHilbertDim_of_not_finiteDimensional_left`,
  `Papers.arxiv_2210_16759.hasDifferentHilbertDim_euclidean_iff`

## Source correspondence
* Section 2 standing unequal-dimension hypothesis (`main.tex` line 190): `HasDifferentHilbertDim`,
  `hasDifferentHilbertDim_iff_isEmpty_equiv`, `hasDifferentHilbertDim_iff_cardinal_ne`.
-/

public section

open Filter InnerProductSpace
open scoped ENNReal lp

namespace Papers.arxiv_2210_16759

/-! ### Unequal Hilbert dimension -/

section HilbertDimension

/-- Two complex inner product spaces `H` and `K` have different Hilbert dimensions if there is no
`ℂ`-linear isometric equivalence `H ≃ₗᵢ[ℂ] K`. -/
def HasDifferentHilbertDim (H K : Type*)
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] : Prop :=
  IsEmpty (H ≃ₗᵢ[ℂ] K)

/-- Definitional unfolding of `HasDifferentHilbertDim`. -/
lemma hasDifferentHilbertDim_def (H K : Type*)
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] :
    HasDifferentHilbertDim H K = IsEmpty (H ≃ₗᵢ[ℂ] K) := by rfl

@[simp, grind =]
lemma hasDifferentHilbertDim_iff_isEmpty {H K : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] :
    HasDifferentHilbertDim H K ↔ IsEmpty (H ≃ₗᵢ[ℂ] K) := by rfl

/-- Symmetry of `HasDifferentHilbertDim`. -/
@[symm]
theorem hasDifferentHilbertDim_symm {H K : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (h : HasDifferentHilbertDim H K) : HasDifferentHilbertDim K H :=
  hasDifferentHilbertDim_iff_isEmpty.mpr
    ⟨fun e ↦ (hasDifferentHilbertDim_iff_isEmpty.mp h).false e.symm⟩

/-- Commutativity equivalence for `HasDifferentHilbertDim`. -/
theorem hasDifferentHilbertDim_comm {H K : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] :
    HasDifferentHilbertDim H K ↔ HasDifferentHilbertDim K H :=
  ⟨hasDifferentHilbertDim_symm, hasDifferentHilbertDim_symm⟩

private noncomputable def lpCongrEquiv {ι₁ ι₂ : Type*} (e : ι₁ ≃ ι₂) :
    ℓ²(ι₁, ℂ) ≃ₗᵢ[ℂ] ℓ²(ι₂, ℂ) where
  toFun f := ⟨(f : ι₁ → ℂ) ∘ e.symm, by
    change Memℓp ((f : ι₁ → ℂ) ∘ e.symm) 2
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
    exact e.symm.summable_iff.mpr (f.2.summable (by norm_num))⟩
  invFun g := ⟨(g : ι₂ → ℂ) ∘ e, by
    change Memℓp ((g : ι₂ → ℂ) ∘ e) 2
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
    exact e.summable_iff.mpr (g.2.summable (by norm_num))⟩
  left_inv f := by ext i; simp
  right_inv g := by ext j; simp
  map_add' f₁ f₂ := by ext j; rfl
  map_smul' c f := by ext j; simp
  norm_map' f := by
    have hp : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
    rw [lp.norm_eq_tsum_rpow hp, lp.norm_eq_tsum_rpow hp]; congr 1
    exact e.symm.tsum_eq (fun i ↦ ‖f i‖ ^ (2 : ℝ≥0∞).toReal)

private lemma hilbertBasis_cardinal_le_of_infinite.{u, v} {K : Type v}
    [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    {ι₁ ι₂ : Type u} [Infinite ι₁]
    (b₁ : HilbertBasis ι₁ ℂ K) (b₂ : HilbertBasis ι₂ ℂ K) :
    Cardinal.mk ι₂ ≤ Cardinal.mk ι₁ := by
  let S : ι₁ → Set ι₂ := fun i ↦ Function.support (b₂.repr (b₁ i) : ι₂ → ℂ)
  have hS_count : ∀ i : ι₁, (S i).Countable := fun i ↦ by
    refine ((b₂.repr (b₁ i)).2.summable (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal))
      |>.countable_support.mono fun j hj ↦ ?_
    rw [Function.mem_support] at hj ⊢
    exact (Real.rpow_ne_zero (norm_nonneg _) (by norm_num)).mpr (norm_ne_zero_iff.mpr hj)
  have hcov : (Set.univ : Set ι₂) = ⋃ i : ι₁, S i := by
    ext j; simp only [Set.mem_univ, Set.mem_iUnion, S, Function.mem_support, true_iff]
    by_contra! hall
    have hrepr_zero : b₁.repr (b₂ j) = 0 := by
      ext i; rw [lp.coeFn_zero, Pi.zero_apply, b₁.repr_apply_apply]
      have hij := hall i; rw [b₂.repr_apply_apply] at hij; exact inner_eq_zero_symm.mp hij
    have hb₂_zero : b₂ j = 0 := b₁.repr.injective (hrepr_zero.trans (map_zero _).symm)
    have hnorm := b₂.orthonormal.1 j; rw [hb₂_zero, norm_zero] at hnorm; exact zero_ne_one hnorm
  rw [show Cardinal.mk ι₂ = Cardinal.mk (⋃ i : ι₁, S i) by rw [← hcov, Cardinal.mk_univ]]
  have hinf : Cardinal.aleph0 ≤ Cardinal.mk ι₁ := Cardinal.infinite_iff.mp ‹_›
  calc Cardinal.mk (⋃ i : ι₁, S i)
    _ ≤ Cardinal.sum (fun i : ι₁ ↦ Cardinal.mk (S i)) := Cardinal.mk_iUnion_le_sum_mk
    _ ≤ Cardinal.sum (fun _ : ι₁ ↦ Cardinal.aleph0) :=
        Cardinal.sum_le_sum _ _ fun i ↦ (hS_count i).le_aleph0
    _ = Cardinal.mk ι₁ * Cardinal.aleph0 := by simp
    _ = Cardinal.mk ι₁ := Cardinal.mul_eq_left hinf hinf Cardinal.aleph0_ne_zero

private lemma nonempty_equiv_of_hilbertBasis.{u₁, u₂, v} {K : Type v}
    [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    {ι₁ : Type u₁} {ι₂ : Type u₂}
    (b₁ : HilbertBasis ι₁ ℂ K) (b₂ : HilbertBasis ι₂ ℂ K) : Nonempty (ι₁ ≃ ι₂) := by
  let ι₁' : Type (max u₁ u₂) := ULift.{u₂} ι₁
  let ι₂' : Type (max u₁ u₂) := ULift.{u₁} ι₂
  let b₁' : HilbertBasis ι₁' ℂ K :=
    HilbertBasis.ofRepr (b₁.repr.trans (lpCongrEquiv Equiv.ulift.symm))
  let b₂' : HilbertBasis ι₂' ℂ K :=
    HilbertBasis.ofRepr (b₂.repr.trans (lpCongrEquiv Equiv.ulift.symm))
  suffices Nonempty (ι₁' ≃ ι₂') by
    obtain ⟨e⟩ := this; exact ⟨Equiv.ulift.symm.trans (e.trans Equiv.ulift)⟩
  by_cases hfin₁ : Finite ι₁'
  · let _ : Fintype ι₁' := Fintype.ofFinite ι₁'
    let B₁ := b₁'.toOrthonormalBasis.toBasis
    have _ : Module.Finite ℂ K := Module.Finite.of_basis B₁
    have hfin₂ : Finite ι₂' := b₂'.orthonormal.linearIndependent.finite
    let _ : Fintype ι₂' := Fintype.ofFinite ι₂'
    exact ⟨B₁.indexEquiv b₂'.toOrthonormalBasis.toBasis⟩
  · have _ : Infinite ι₁' := not_finite_iff_infinite.mp hfin₁
    have hfin₂ : ¬ Finite ι₂' := fun hf₂ ↦ by
      let _ : Fintype ι₂' := Fintype.ofFinite ι₂'
      have _ : Module.Finite ℂ K := Module.Finite.of_basis b₂'.toOrthonormalBasis.toBasis
      exact hfin₁ b₁'.orthonormal.linearIndependent.finite
    have _ : Infinite ι₂' := not_finite_iff_infinite.mp hfin₂
    exact Cardinal.eq.mp (le_antisymm
      (hilbertBasis_cardinal_le_of_infinite b₂' b₁') (hilbertBasis_cardinal_le_of_infinite b₁' b₂'))

/-- Given Hilbert bases `bH : HilbertBasis ιH ℂ H` and `bK : HilbertBasis ιK ℂ K`, the spaces `H`
and `K` have different Hilbert dimensions if and only if there is no bijection `ιH ≃ ιK`. -/
theorem hasDifferentHilbertDim_iff_isEmpty_equiv {H K ιH ιK : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (bH : HilbertBasis ιH ℂ H) (bK : HilbertBasis ιK ℂ K) :
    HasDifferentHilbertDim H K ↔ IsEmpty (ιH ≃ ιK) := by
  rw [hasDifferentHilbertDim_iff_isEmpty, ← not_nonempty_iff, ← not_nonempty_iff]
  refine not_congr ⟨fun ⟨Φ⟩ ↦ ?_, fun ⟨e⟩ ↦ ?_⟩
  · exact nonempty_equiv_of_hilbertBasis (HilbertBasis.ofRepr (Φ.symm.trans bH.repr)) bK
  · exact ⟨bH.repr.trans ((lpCongrEquiv e).trans bK.repr.symm)⟩

/-- Same-universe Hilbert-basis cardinality characterization of `HasDifferentHilbertDim`: `H` and
`K` have different Hilbert dimensions if and only if `Cardinal.mk ιH ≠ Cardinal.mk ιK`. -/
theorem hasDifferentHilbertDim_iff_cardinal_ne.{u, v₁, v₂}
    {H : Type v₁} {K : Type v₂} {ιH ιK : Type u}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (bH : HilbertBasis ιH ℂ H) (bK : HilbertBasis ιK ℂ K) :
    HasDifferentHilbertDim H K ↔ Cardinal.mk ιH ≠ Cardinal.mk ιK := by
  rw [hasDifferentHilbertDim_iff_isEmpty_equiv bH bK, ne_eq, Cardinal.eq, not_nonempty_iff]

/-- An infinite-dimensional complex inner product space has different Hilbert dimension from every
finite-dimensional Euclidean space `EuclideanSpace ℂ (Fin n)`. -/
theorem hasDifferentHilbertDim_of_not_finiteDimensional_left {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (hH : ¬ FiniteDimensional ℂ H) (n : ℕ) :
    HasDifferentHilbertDim H (EuclideanSpace ℂ (Fin n)) := by
  rw [hasDifferentHilbertDim_iff_isEmpty]
  exact ⟨fun e ↦ hH (FiniteDimensional.of_injective e.toLinearEquiv.toLinearMap e.injective)⟩

/-- Two finite-dimensional complex Euclidean spaces `EuclideanSpace ℂ (Fin m)` and
`EuclideanSpace ℂ (Fin n)` have different Hilbert dimensions if and only if `m ≠ n`. -/
theorem hasDifferentHilbertDim_euclidean_iff {m n : ℕ} :
    HasDifferentHilbertDim (EuclideanSpace ℂ (Fin m)) (EuclideanSpace ℂ (Fin n)) ↔ m ≠ n := by
  rw [hasDifferentHilbertDim_iff_isEmpty]
  refine ⟨fun h heq ↦ ?_, fun hmn ↦ ⟨fun e ↦ hmn ?_⟩⟩
  · subst heq; exact h.false (LinearIsometryEquiv.refl ℂ _)
  · simpa [finrank_euclideanSpace_fin] using e.toLinearEquiv.finrank_eq

end HilbertDimension

end Papers.arxiv_2210_16759
