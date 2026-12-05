module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. P. Singh, Oinam Nilbir Singh, "k^{th}
   order Slant Hankel Operators on the Polydisk", arXiv:2202.09366,
   https://arxiv.org/abs/2202.09366, DOI: https://doi.org/10.1063/5.0137024. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Topology.Algebra.Module.Basic
public import Papers.arxiv_2202_09366.TorusFoundations

/-!
# Slant Hankel and Slant Toeplitz Operators on the Polydisk

This module defines `k`-th order slant Toeplitz and slant Hankel operators on `L²(𝕋ⁿ)` for `2 ≤ k`,
establishes the co-isometry and partial-isometry properties of the slant Hankel flip operator
`V_k^n`, and proves the algebraic intertwining characterizations and commutation theorems for
slant Hankel operators.

## Main declarations

* `slantToeplitzFlip`, `slantToeplitzFlip_basis`, and `slantToeplitz`: the `k`-th order slant
  Toeplitz flip operator `W_k^n` and slant Toeplitz operator `A_φ^{k,n} = W_k^n M_φ`.
* `slantFlipOp`, `slantFlipOp_basis`, `adjoint_slantFlipOp_eq_koopman`, `slantFlipOp_comp_adjoint`,
  `slantFlipOpSubspace`, `adjoint_comp_slantFlipOp_eq_proj`, `norm_slantFlipOp_apply_of_mem`, and
  `norm_slantFlipOp`: the slant Hankel flip operator `V_k^n`, its adjoint `(V_k^n)*`, its
  co-isometry relation `V_k^n (V_k^n)* = 1`, and the orthogonal projection `(V_k^n)* V_k^n`.
* `slantHankel`, `slantHankelLinearMap`, and `slantHankel_injective`: the `k`-th order slant
  Hankel operator `S_φ^{k,n} = V_k^n M_φ` and injectivity of the symbol map `φ ↦ S_φ^{k,n}`.
* `IsSlantHankel`, `forall_coordShift_iff_monomialShift`, `isSlantHankel_iff_coordShift`,
  `isSlantHankel_iff_monomialShift`, and `slantHankel_monomialShift`: characterization of `k`-th
  order slant Hankel operators via coordinate and monomial shift intertwining
  `M_{z^m} S = S M_{z^{-km}}`.
* `multiplicationOperator_comp_slantHankel` and
  `isSlantHankel_multiplicationOperator_comp_slantHankel`: left multiplication formula
  `M_φ S_ψ^{k,n} = S_{(φ ∘ z ↦ (-k) • z) ψ}^{k,n}`.
* `commute_slantHankel_multiplicationOperator_iff` and
  `isUnit_commute_slantHankel_multiplicationOperator_iff`: commutation of `S_φ^{k,n}` with `M_ψ`,
  and constancy of `ψ` when `φ` is invertible in `L∞(𝕋ⁿ)`.

## Source correspondence

Formalizes Section 2 (Definitions 1 and `\ref{mydefn7}`, Lemmas `\ref{lemma01}`, `\ref{lemma1}`,
and `\ref{lemma2}`) and the opening commutation results of Section 3 (Theorems `\ref{thm1}` and
`\ref{thm2}`) of M. P. Singh and O. N. Singh,
*k^{th} order Slant Hankel Operators on the Polydisk*, arXiv:2202.09366.
-/

@[expose] public section

open scoped NNReal ENNReal InnerProductSpace ComplexInnerProductSpace
open MeasureTheory

namespace Papers.arxiv_2202_09366

/-! ### Private Helper Lemmas -/

private theorem continuousLinearMap_ext_torusFourierBasis {n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [T2Space E]
    {A B : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin n))) →L[ℂ] E}
    (h : ∀ m : Fin n → ℤ, A (torusFourierBasis n m) = B (torusFourierBasis n m)) :
    A = B := by
  ext x
  have hmem : x ∈ (Submodule.span ℂ (Set.range (torusFourierBasis n))).topologicalClosure := by
    rw [(torusFourierBasis n).dense_span]
    trivial
  have hle : (Submodule.span ℂ (Set.range (torusFourierBasis n))).topologicalClosure ≤
      LinearMap.eqLocus A.toLinearMap B.toLinearMap := by
    refine Submodule.topologicalClosure_minimal
      (Submodule.span ℂ (Set.range (torusFourierBasis n)))
      (Submodule.span_le.mpr ?_) (isClosed_eq A.continuous B.continuous)
    rintro _ ⟨m, rfl⟩
    exact h m
  exact hle hmem

private theorem adjoint_koopmanTorusL2_basis {c : ℤ} (hc : c ≠ 0) (n : ℕ) (m : Fin n → ℤ) :
    (koopmanTorusL2 c hc n).adjoint (torusFourierBasis n m) =
      if ∀ j : Fin n, c ∣ m j then
        torusFourierBasis n (fun j ↦ m j / c)
      else 0 := by
  classical
  apply (torusFourierBasis n).repr.injective
  ext r
  rw [(torusFourierBasis n).repr_apply_apply, ContinuousLinearMap.adjoint_inner_right,
    koopmanTorusL2_basis]
  split_ifs with hdiv
  · set q : Fin n → ℤ := fun j ↦ m j / c
    have hcq : c • q = m := by
      ext j
      exact Int.mul_ediv_cancel' (hdiv j)
    rw [(torusFourierBasis n).repr_apply_apply]
    have hiff : c • r = m ↔ r = q := by
      rw [← hcq]
      constructor
      · intro h
        ext j
        exact mul_left_cancel₀ hc (congr_fun h j)
      · intro h
        rw [h]
    rw [orthonormal_iff_ite.mp (torusFourierBasis n).orthonormal (c • r) m,
      orthonormal_iff_ite.mp (torusFourierBasis n).orthonormal r q]
    simp only [hiff]
  · rw [map_zero]
    change ⟪torusFourierBasis n (c • r), torusFourierBasis n m⟫_ℂ = 0
    have hne : c • r ≠ m := by
      intro h
      apply hdiv
      intro j
      exact ⟨r j, (congr_fun h j).symm⟩
    exact (torusFourierBasis n).orthonormal.inner_eq_zero hne

/-! ### Slant Toeplitz Operators -/

/-- The `k`-th order slant Toeplitz flip operator `W_k^n` on `L²(𝕋ⁿ)` for `2 ≤ k`, defined as the
adjoint of the Koopman precomposition operator `f ↦ f ∘ (z ↦ k • z)`. -/
noncomputable def slantToeplitzFlip (k n : ℕ) (hk : 2 ≤ k) :
    Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin n))) →L[ℂ]
      Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin n))) :=
  (koopmanTorusL2 (k : ℤ) (by omega) n).adjoint

/-- Action of `slantToeplitzFlip k n hk` on the Fourier basis vector `torusFourierBasis n m`. -/
theorem slantToeplitzFlip_basis (k n : ℕ) (hk : 2 ≤ k) (m : Fin n → ℤ) :
    slantToeplitzFlip k n hk (torusFourierBasis n m) =
      if ∀ j : Fin n, (k : ℤ) ∣ m j then
        torusFourierBasis n (fun j ↦ m j / (k : ℤ))
      else 0 :=
  adjoint_koopmanTorusL2_basis (by omega) n m

/-- The `k`-th order slant Toeplitz operator `A_φ^{k,n} = W_k^n M_φ` on `L²(𝕋ⁿ)` with symbol
`φ ∈ L∞(𝕋ⁿ)`. -/
noncomputable def slantToeplitz (k n : ℕ) (hk : 2 ≤ k)
    (φ : Lp ℂ ∞ (volume : Measure (UnitAddTorus (Fin n)))) :
    Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin n))) →L[ℂ]
      Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin n))) :=
  slantToeplitzFlip k n hk ∘L MeasureTheory.Lp.multiplicationOperator φ

/-- Definitional unfolding of `slantToeplitz`. -/
theorem slantToeplitz_def (k n : ℕ) (hk : 2 ≤ k)
    (φ : Lp ℂ ∞ (volume : Measure (UnitAddTorus (Fin n)))) :
    slantToeplitz k n hk φ =
      slantToeplitzFlip k n hk ∘L MeasureTheory.Lp.multiplicationOperator φ :=
  rfl

@[simp]
theorem slantToeplitz_zero (k n : ℕ) (hk : 2 ≤ k) :
    slantToeplitz k n hk 0 = 0 := by
  simp [slantToeplitz]

@[simp]
theorem slantToeplitz_add (k n : ℕ) (hk : 2 ≤ k)
    (φ ψ : Lp ℂ ∞ (volume : Measure (UnitAddTorus (Fin n)))) :
    slantToeplitz k n hk (φ + ψ) = slantToeplitz k n hk φ + slantToeplitz k n hk ψ := by
  simp [slantToeplitz, ContinuousLinearMap.comp_add]

@[simp]
theorem slantToeplitz_smul (k n : ℕ) (hk : 2 ≤ k) (c : ℂ)
    (φ : Lp ℂ ∞ (volume : Measure (UnitAddTorus (Fin n)))) :
    slantToeplitz k n hk (c • φ) = c • slantToeplitz k n hk φ := by
  simp [slantToeplitz]

/-! ### Slant Hankel Flip Operator and Slant Hankel Operators -/

/-- The `k`-th order slant Hankel flip operator `V_k^n` on `L²(𝕋ⁿ)` for `2 ≤ k`, defined as the
adjoint of the Koopman precomposition operator `f ↦ f ∘ (z ↦ (-k) • z)`. -/
noncomputable def slantFlipOp (k n : ℕ) (hk : 2 ≤ k) :
    Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin n))) →L[ℂ]
      Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin n))) :=
  (koopmanTorusL2 (-k : ℤ) (by omega) n).adjoint

/-- Action of `slantFlipOp k n hk` on the Fourier basis vector `torusFourierBasis n m`. -/
theorem slantFlipOp_basis (k n : ℕ) (hk : 2 ≤ k) (m : Fin n → ℤ) :
    slantFlipOp k n hk (torusFourierBasis n m) =
      if ∀ j : Fin n, (k : ℤ) ∣ m j then
        torusFourierBasis n (fun j ↦ -(m j / (k : ℤ)))
      else 0 := by
  rw [slantFlipOp, adjoint_koopmanTorusL2_basis (by omega) n m]
  simp only [neg_dvd, Int.ediv_neg]

/-- The adjoint of `slantFlipOp k n hk` is the Koopman precomposition operator
`koopmanTorusL2 (-k : ℤ) _ n`. -/
theorem adjoint_slantFlipOp_eq_koopman (k n : ℕ) (hk : 2 ≤ k) :
    (slantFlipOp k n hk).adjoint = koopmanTorusL2 (-k : ℤ) (by omega) n :=
  ContinuousLinearMap.adjoint_adjoint _

/-- Action of `(slantFlipOp k n hk).adjoint` on `torusFourierBasis n m`. -/
@[simp]
theorem adjoint_slantFlipOp_basis (k n : ℕ) (hk : 2 ≤ k) (m : Fin n → ℤ) :
    (slantFlipOp k n hk).adjoint (torusFourierBasis n m) =
      torusFourierBasis n ((-k : ℤ) • m) := by
  rw [adjoint_slantFlipOp_eq_koopman, koopmanTorusL2_basis]

/-- `slantFlipOp k n hk` is a co-isometry on `L²(𝕋ⁿ)`. -/
@[simp]
theorem slantFlipOp_comp_adjoint (k n : ℕ) (hk : 2 ≤ k) :
    slantFlipOp k n hk ∘L (slantFlipOp k n hk).adjoint = 1 := by
  rw [adjoint_slantFlipOp_eq_koopman]
  exact koopmanTorusL2_adjoint_comp_self

/-- The closed subspace of `L²(𝕋ⁿ)` spanned by Fourier modes `e_{k • m}` for `m ∈ ℤⁿ`. -/
noncomputable def slantFlipOpSubspace (k n : ℕ) :
    Submodule ℂ (Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin n)))) :=
  (Submodule.span ℂ
    (Set.range fun m : Fin n → ℤ ↦ torusFourierBasis n ((k : ℤ) • m))).topologicalClosure

/-- Orthogonal projection instance for the closed subspace `slantFlipOpSubspace k n`. -/
instance instHasOrthogonalProjectionSlantFlipOpSubspace (k n : ℕ) :
    (slantFlipOpSubspace k n).HasOrthogonalProjection := by
  unfold slantFlipOpSubspace
  infer_instance

/-- `(slantFlipOp k n hk).adjoint ∘L slantFlipOp k n hk` is the orthogonal projection onto
`slantFlipOpSubspace k n`. -/
theorem adjoint_comp_slantFlipOp_eq_proj (k n : ℕ) (hk : 2 ≤ k) :
    (slantFlipOp k n hk).adjoint ∘L slantFlipOp k n hk =
      (slantFlipOpSubspace k n).subtypeL ∘L (slantFlipOpSubspace k n).orthogonalProjectionOnto := by
  classical
  refine continuousLinearMap_ext_torusFourierBasis fun m ↦ ?_
  simp only [ContinuousLinearMap.comp_apply]
  change (slantFlipOp k n hk).adjoint (slantFlipOp k n hk (torusFourierBasis n m)) =
    (slantFlipOpSubspace k n).starProjection (torusFourierBasis n m)
  rw [slantFlipOp_basis]
  split_ifs with hdiv
  · set q : Fin n → ℤ := fun j ↦ -(m j / (k : ℤ))
    have hkq : (k : ℤ) • (-q) = m := by
      ext j
      simp only [q, Pi.smul_apply, Pi.neg_apply, smul_eq_mul, neg_neg]
      exact Int.mul_ediv_cancel' (hdiv j)
    have hnegkq : (-k : ℤ) • q = m := by
      ext j
      simp only [q, Pi.smul_apply, smul_eq_mul, neg_mul_neg]
      exact Int.mul_ediv_cancel' (hdiv j)
    have hmem : torusFourierBasis n m ∈ slantFlipOpSubspace k n := by
      rw [← hkq]
      exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨-q, rfl⟩)
    rw [adjoint_slantFlipOp_basis, hnegkq,
      (slantFlipOpSubspace k n).starProjection_eq_self_iff.mpr hmem]
  · rw [map_zero]
    have horth : torusFourierBasis n m ∈ (slantFlipOpSubspace k n)ᗮ := by
      rw [Submodule.mem_orthogonal']
      intro u hu
      have hle : slantFlipOpSubspace k n ≤
          LinearMap.eqLocus (innerSL ℂ (torusFourierBasis n m)).toLinearMap 0 := by
        refine Submodule.topologicalClosure_minimal
          (Submodule.span ℂ
            (Set.range fun r : Fin n → ℤ ↦ torusFourierBasis n ((k : ℤ) • r)))
          (Submodule.span_le.mpr ?_)
          (isClosed_eq (innerSL ℂ (torusFourierBasis n m)).continuous continuous_const)
        rintro _ ⟨r, rfl⟩
        have hne : (k : ℤ) • r ≠ m := by
          intro h
          apply hdiv
          intro j
          exact ⟨r j, (congr_fun h j).symm⟩
        rw [SetLike.mem_coe, LinearMap.mem_eqLocus, ContinuousLinearMap.coe_coe,
          innerSL_apply_apply, LinearMap.zero_apply, inner_eq_zero_symm]
        exact (torusFourierBasis n).orthonormal.inner_eq_zero hne
      exact hle hu
    have hproj0 : (slantFlipOpSubspace k n).orthogonalProjectionOnto (torusFourierBasis n m) = 0 :=
      Submodule.orthogonalProjectionOnto_eq_zero_iff.mpr horth
    rw [Submodule.starProjection_apply, hproj0, Submodule.coe_zero]

/-- `slantFlipOp k n hk` acts isometrically on `slantFlipOpSubspace k n`. -/
theorem norm_slantFlipOp_apply_of_mem (k n : ℕ) (hk : 2 ≤ k)
    {f : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin n)))}
    (hf : f ∈ slantFlipOpSubspace k n) :
    ‖slantFlipOp k n hk f‖ = ‖f‖ := by
  have hproj : ((slantFlipOp k n hk).adjoint ∘L slantFlipOp k n hk) f = f := by
    rw [adjoint_comp_slantFlipOp_eq_proj]
    exact (slantFlipOpSubspace k n).starProjection_eq_self_iff.mpr hf
  rw [ContinuousLinearMap.comp_apply] at hproj
  have h1 : ((‖slantFlipOp k n hk f‖ : ℂ) ^ 2) =
      ⟪slantFlipOp k n hk f, slantFlipOp k n hk f⟫_ℂ :=
    (inner_self_eq_norm_sq_to_K (slantFlipOp k n hk f)).symm
  have h2 : ((‖f‖ : ℂ) ^ 2) = ⟪f, f⟫_ℂ :=
    (inner_self_eq_norm_sq_to_K f).symm
  have hsq : ((‖slantFlipOp k n hk f‖ : ℂ) ^ 2) = ((‖f‖ : ℂ) ^ 2) := by
    rw [h1, h2, ← ContinuousLinearMap.adjoint_inner_left, hproj]
  have hsq' : ‖slantFlipOp k n hk f‖ ^ 2 = ‖f‖ ^ 2 := by
    exact_mod_cast hsq
  nlinarith [norm_nonneg (slantFlipOp k n hk f), norm_nonneg f]

/-- The operator norm of `slantFlipOp k n hk` is `1`. -/
theorem norm_slantFlipOp (k n : ℕ) (hk : 2 ≤ k) : ‖slantFlipOp k n hk‖ = 1 := by
  rw [slantFlipOp, ContinuousLinearMap.adjoint.norm_map, norm_koopmanTorusL2]

/-- The `k`-th order slant Hankel operator `S_φ^{k,n} = V_k^n M_φ` on `L²(𝕋ⁿ)` induced by a
symbol `φ ∈ L∞(𝕋ⁿ)`. -/
noncomputable def slantHankel (k n : ℕ) (hk : 2 ≤ k)
    (φ : Lp ℂ ∞ (volume : Measure (UnitAddTorus (Fin n)))) :
    Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin n))) →L[ℂ]
      Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin n))) :=
  slantFlipOp k n hk ∘L MeasureTheory.Lp.multiplicationOperator φ

/-- Definitional unfolding of `slantHankel`. -/
theorem slantHankel_def (k n : ℕ) (hk : 2 ≤ k)
    (φ : Lp ℂ ∞ (volume : Measure (UnitAddTorus (Fin n)))) :
    slantHankel k n hk φ =
      slantFlipOp k n hk ∘L MeasureTheory.Lp.multiplicationOperator φ :=
  rfl

@[simp]
theorem slantHankel_zero (k n : ℕ) (hk : 2 ≤ k) :
    slantHankel k n hk 0 = 0 := by
  simp [slantHankel]

@[simp]
theorem slantHankel_add (k n : ℕ) (hk : 2 ≤ k)
    (φ ψ : Lp ℂ ∞ (volume : Measure (UnitAddTorus (Fin n)))) :
    slantHankel k n hk (φ + ψ) = slantHankel k n hk φ + slantHankel k n hk ψ := by
  simp [slantHankel, ContinuousLinearMap.comp_add]

@[simp]
theorem slantHankel_smul (k n : ℕ) (hk : 2 ≤ k) (c : ℂ)
    (φ : Lp ℂ ∞ (volume : Measure (UnitAddTorus (Fin n)))) :
    slantHankel k n hk (c • φ) = c • slantHankel k n hk φ := by
  simp [slantHankel]

/-- The symbol-to-operator map `φ ↦ slantHankel k n hk φ` as a `ℂ`-linear map. -/
noncomputable def slantHankelLinearMap (k n : ℕ) (hk : 2 ≤ k) :
    Lp ℂ ∞ (volume : Measure (UnitAddTorus (Fin n))) →ₗ[ℂ]
      (Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin n))) →L[ℂ]
        Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin n)))) where
  toFun := slantHankel k n hk
  map_add' := slantHankel_add k n hk
  map_smul' := slantHankel_smul k n hk

/-- The symbol-to-operator map `φ ↦ slantHankel k n hk φ` is injective. -/
theorem slantHankel_injective (k n : ℕ) (hk : 2 ≤ k) :
    Function.Injective (slantHankel k n hk) := by
  intro φ₁ φ₂ h
  suffices h0 : φ₁ - φ₂ = 0 from sub_eq_zero.mp h0
  refine eq_zero_of_forall_inner_mul_basis fun m ↦ ?_
  have hsub : slantHankel k n hk (φ₁ - φ₂) = 0 := by
    rw [sub_eq_add_neg, slantHankel_add, h, ← slantHankel_add, add_neg_cancel, slantHankel_zero]
  have heval := ContinuousLinearMap.ext_iff.mp hsub (torusFourierBasis n (-m))
  rw [slantHankel_def, ContinuousLinearMap.comp_apply, zero_apply] at heval
  have hinner : ⟪torusFourierBasis n 0,
      slantFlipOp k n hk
        (MeasureTheory.Lp.multiplicationOperator (φ₁ - φ₂) (torusFourierBasis n (-m)))⟫_ℂ = 0 := by
    rw [heval, inner_zero_right]
  rw [← ContinuousLinearMap.adjoint_inner_left, adjoint_slantFlipOp_basis, smul_zero,
    inner_torusFourierBasis_mul, zero_sub, neg_neg] at hinner
  exact hinner

/-! ### Characterization of Slant Hankel Operators by Shift Intertwining -/

/-- Predicate asserting that a bounded linear operator `S` on `L²(𝕋ⁿ)` is a `k`-th order slant
Hankel operator `slantHankel k n hk φ` for some symbol `φ ∈ L∞(𝕋ⁿ)`. -/
def IsSlantHankel (k n : ℕ) (hk : 2 ≤ k)
    (S : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin n))) →L[ℂ]
      Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin n)))) : Prop :=
  ∃ φ : Lp ℂ ∞ (volume : Measure (UnitAddTorus (Fin n))), S = slantHankel k n hk φ

/-- Definitional unfolding of `IsSlantHankel`. -/
theorem isSlantHankel_def (k n : ℕ) (hk : 2 ≤ k)
    (S : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin n))) →L[ℂ]
      Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin n)))) :
    IsSlantHankel k n hk S =
      (∃ φ : Lp ℂ ∞ (volume : Measure (UnitAddTorus (Fin n))), S = slantHankel k n hk φ) :=
  rfl

/-- Characterization of `IsSlantHankel k n hk S` via existence of an `L∞(𝕋ⁿ)` symbol. -/
@[simp, grind =]
theorem isSlantHankel_iff (k n : ℕ) (hk : 2 ≤ k)
    (S : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin n))) →L[ℂ]
      Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin n)))) :
    IsSlantHankel k n hk S ↔
      ∃ φ : Lp ℂ ∞ (volume : Measure (UnitAddTorus (Fin n))), S = slantHankel k n hk φ :=
  Iff.rfl

/-- Every operator of the form `slantHankel k n hk φ` satisfies `IsSlantHankel k n hk`. -/
@[simp, nolint simpNF]
theorem isSlantHankel_slantHankel (k n : ℕ) (hk : 2 ≤ k)
    (φ : Lp ℂ ∞ (volume : Measure (UnitAddTorus (Fin n)))) :
    IsSlantHankel k n hk (slantHankel k n hk φ) :=
  ⟨φ, rfl⟩

/-- A bounded linear operator `S` on `L²(𝕋ⁿ)` intertwines coordinate multiplication `M_{z_j}`
with `M_{z_j^{-k}}` for every `j : Fin n` if and only if it intertwines monomial multiplication
`M_{z^m}` with `M_{z^{-k • m}}` for every `m : Fin n → ℤ`. -/
theorem forall_coordShift_iff_monomialShift (k n : ℕ) (hk : 2 ≤ k)
    (S : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin n))) →L[ℂ]
      Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin n)))) :
    (∀ j : Fin n,
      MeasureTheory.Lp.multiplicationOperator (torusMonomialLInf n (Pi.single j 1)) ∘L S =
        S ∘L MeasureTheory.Lp.multiplicationOperator
          (torusMonomialLInf n (Pi.single j (-k : ℤ)))) ↔
      (∀ m : Fin n → ℤ,
        MeasureTheory.Lp.multiplicationOperator (torusMonomialLInf n m) ∘L S =
          S ∘L MeasureTheory.Lp.multiplicationOperator
            (torusMonomialLInf n ((-k : ℤ) • m))) := by
  classical
  have hk0 : (-k : ℤ) ≠ 0 := by omega
  let K := koopmanTorusLInf (-k : ℤ) hk0 n
  let P : Lp ℂ ∞ (volume : Measure (UnitAddTorus (Fin n))) → Prop := fun φ ↦
    MeasureTheory.Lp.multiplicationOperator (E := ℂ) φ ∘L S =
      S ∘L MeasureTheory.Lp.multiplicationOperator (E := ℂ) (K φ)
  have hsmul1 : ∀ (j : Fin n) (a : ℤ),
      a • Pi.single (M := fun _ ↦ ℤ) j (1 : ℤ) = Pi.single j a := by
    intro j a
    ext i
    by_cases hi : i = j <;> simp [hi]
  have hP_iff : ∀ m : Fin n → ℤ,
      P (torusMonomialLInf n m) ↔
        MeasureTheory.Lp.multiplicationOperator (torusMonomialLInf n m) ∘L S =
          S ∘L MeasureTheory.Lp.multiplicationOperator
            (torusMonomialLInf n ((-k : ℤ) • m)) := by
    intro m
    simp only [P, K, koopmanTorusLInf_monomial]
  constructor
  · intro hj m
    rw [← hP_iff]
    have hP_one : P 1 := by
      dsimp only [P, K]
      rw [koopmanTorusLInf_one,
        ← map_one (algebraMap ℂ (Lp ℂ ∞ (volume : Measure (UnitAddTorus (Fin n))))),
        MeasureTheory.Lp.multiplicationOperator_algebraMap, one_smul,
        ContinuousLinearMap.id_comp, ContinuousLinearMap.comp_id]
    have hP_mul : ∀ φ ψ, P φ → P ψ → P (φ * ψ) := by
      intro φ ψ hφ hψ
      dsimp only [P, K] at hφ hψ ⊢
      rw [koopmanTorusLInf_mul,
        ← MeasureTheory.Lp.multiplicationOperator_comp_multiplicationOperator,
        ← MeasureTheory.Lp.multiplicationOperator_comp_multiplicationOperator,
        ContinuousLinearMap.comp_assoc, hψ, ← ContinuousLinearMap.comp_assoc, hφ,
        ContinuousLinearMap.comp_assoc]
    have hP_inv : ∀ φ ψ, φ * ψ = 1 → P φ → P ψ := by
      intro φ ψ hmul hφ
      have hKmul : K φ * K ψ = 1 := by
        rw [← koopmanTorusLInf_mul, hmul, koopmanTorusLInf_one]
      have hM1 : MeasureTheory.Lp.multiplicationOperator (E := ℂ) ψ ∘L
          MeasureTheory.Lp.multiplicationOperator (E := ℂ) φ = ContinuousLinearMap.id ℂ _ := by
        rw [MeasureTheory.Lp.multiplicationOperator_comp_multiplicationOperator, mul_comm, hmul,
          ← map_one (algebraMap ℂ (Lp ℂ ∞ (volume : Measure (UnitAddTorus (Fin n))))),
          MeasureTheory.Lp.multiplicationOperator_algebraMap, one_smul]
      have hM2 : MeasureTheory.Lp.multiplicationOperator (E := ℂ) (K φ) ∘L
          MeasureTheory.Lp.multiplicationOperator (E := ℂ) (K ψ) =
          ContinuousLinearMap.id ℂ _ := by
        rw [MeasureTheory.Lp.multiplicationOperator_comp_multiplicationOperator, hKmul,
          ← map_one (algebraMap ℂ (Lp ℂ ∞ (volume : Measure (UnitAddTorus (Fin n))))),
          MeasureTheory.Lp.multiplicationOperator_algebraMap, one_smul]
      have hleft := congr_arg
        (fun T ↦ MeasureTheory.Lp.multiplicationOperator (E := ℂ) ψ ∘L T) hφ
      have hright := congr_arg
        (fun T ↦ T ∘L MeasureTheory.Lp.multiplicationOperator (E := ℂ) (K ψ)) hleft
      rw [← ContinuousLinearMap.comp_assoc, ← ContinuousLinearMap.comp_assoc, hM1,
        ContinuousLinearMap.id_comp, ContinuousLinearMap.comp_assoc, hM2,
        ContinuousLinearMap.comp_id] at hright
      exact hright.symm
    have hsingle : ∀ (j : Fin n) (c : ℤ), P (torusMonomialLInf n (Pi.single j c)) := by
      intro j c
      have hj1 : P (torusMonomialLInf n (Pi.single j 1)) := by
        rw [hP_iff, hsmul1]
        exact hj j
      have hj_neg1 : P (torusMonomialLInf n (Pi.single j (-1 : ℤ))) := by
        refine hP_inv _ _ ?_ hj1
        rw [← torusMonomialLInf_add, ← Pi.single_add, add_neg_cancel, Pi.single_zero,
          torusMonomialLInf_zero]
      induction c using Int.induction_on with
      | zero =>
        simpa only [Pi.single_zero, torusMonomialLInf_zero] using hP_one
      | succ c ih =>
        have hadd : Pi.single (M := fun _ ↦ ℤ) j ((c : ℤ) + 1) =
            Pi.single j (c : ℤ) + Pi.single j 1 := by
          rw [Pi.single_add]
        rw [hadd, torusMonomialLInf_add]
        exact hP_mul _ _ ih hj1
      | pred c ih =>
        have hsub : Pi.single (M := fun _ ↦ ℤ) j (-(c : ℤ) - 1) =
            Pi.single j (-(c : ℤ)) + Pi.single j (-1) := by
          rw [← Pi.single_add, sub_eq_add_neg]
        rw [hsub, torusMonomialLInf_add]
        exact hP_mul _ _ ih hj_neg1
    have hsum : ∀ s : Finset (Fin n),
        P (torusMonomialLInf n (∑ j ∈ s, Pi.single j (m j))) := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        simpa only [Finset.sum_empty, torusMonomialLInf_zero] using hP_one
      | @insert j s hj_not ih =>
        rw [Finset.sum_insert hj_not, torusMonomialLInf_add]
        exact hP_mul _ _ (hsingle j (m j)) ih
    simpa only [Finset.univ_sum_single] using hsum Finset.univ
  · intro hm j
    rw [← hsmul1 j (-k : ℤ)]
    exact hm (Pi.single j 1)

private theorem inner_torusFourierBasis_comp_of_monomialShift {k n : ℕ}
    {S : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin n))) →L[ℂ]
      Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin n)))}
    (hS : ∀ m : Fin n → ℤ,
      MeasureTheory.Lp.multiplicationOperator (torusMonomialLInf n m) ∘L S =
        S ∘L MeasureTheory.Lp.multiplicationOperator
          (torusMonomialLInf n ((-k : ℤ) • m)))
    (r m : Fin n → ℤ) :
    ⟪torusFourierBasis n r, S (torusFourierBasis n m)⟫_ℂ =
      ⟪torusFourierBasis n 0, S (torusFourierBasis n ((k : ℤ) • r + m))⟫_ℂ := by
  have hr : torusFourierBasis n r =
      MeasureTheory.Lp.multiplicationOperator (torusMonomialLInf n r) (torusFourierBasis n 0) := by
    rw [torusMonomialLInf_smul_torusFourierBasis, add_zero]
  conv_lhs => rw [hr]
  rw [← ContinuousLinearMap.adjoint_inner_right, MeasureTheory.Lp.adjoint_multiplicationOperator,
    torusMonomialLInf_star]
  have hcomp := ContinuousLinearMap.ext_iff.mp (hS (-r)) (torusFourierBasis n m)
  simp only [ContinuousLinearMap.comp_apply] at hcomp
  rw [hcomp, neg_smul_neg, torusMonomialLInf_smul_torusFourierBasis]

private theorem norm_torusMonomialLInf_le_one (n : ℕ) (m : Fin n → ℤ) :
    ‖torusMonomialLInf n m‖ ≤ 1 := by
  rw [Lp.norm_def]
  have hcoe : (torusMonomialLInf n m : UnitAddTorus (Fin n) → ℂ) =ᵐ[volume]
      UnitAddTorus.mFourier m :=
    ContinuousMap.coeFn_toLp volume (UnitAddTorus.mFourier m)
  have hbound : eLpNorm (torusMonomialLInf n m : UnitAddTorus (Fin n) → ℂ) ∞ volume ≤
      volume (Set.univ : Set (UnitAddTorus (Fin n))) ^ (ENNReal.toReal ∞)⁻¹ *
        ENNReal.ofReal 1 := by
    refine eLpNorm_le_of_ae_bound (Lp.aestronglyMeasurable _) ?_
    filter_upwards [hcoe] with z hz
    rw [hz]
    exact (UnitAddTorus.mFourier m).norm_coe_le_norm z |>.trans_eq UnitAddTorus.mFourier_norm
  simp only [ENNReal.toReal_top, inv_zero, ENNReal.rpow_zero, ENNReal.ofReal_one, mul_one]
    at hbound
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hbound)

private theorem multiplicationOperator_sum {ι : Type*} {n : ℕ} (s : Finset ι)
    (g : ι → Lp ℂ ∞ (volume : Measure (UnitAddTorus (Fin n)))) :
    MeasureTheory.Lp.multiplicationOperator (E := ℂ) (∑ i ∈ s, g i) =
      ∑ i ∈ s, MeasureTheory.Lp.multiplicationOperator (E := ℂ) (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, MeasureTheory.Lp.multiplicationOperator_zero (E := ℂ)]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi,
      MeasureTheory.Lp.multiplicationOperator_add (E := ℂ), ih]

/-- A bounded linear operator `S` on `L²(𝕋ⁿ)` is a `k`-th order slant Hankel operator if and
only if `M_{z_j} ∘ S = S ∘ M_{z_j^{-k}}` for every coordinate `j : Fin n`. -/
theorem isSlantHankel_iff_coordShift (k n : ℕ) (hk : 2 ≤ k)
    (S : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin n))) →L[ℂ]
      Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin n)))) :
    IsSlantHankel k n hk S ↔
      ∀ j : Fin n,
        MeasureTheory.Lp.multiplicationOperator (torusMonomialLInf n (Pi.single j 1)) ∘L S =
          S ∘L MeasureTheory.Lp.multiplicationOperator
            (torusMonomialLInf n (Pi.single j (-k : ℤ))) := by
  classical
  constructor
  · rintro ⟨φ, rfl⟩
    rw [forall_coordShift_iff_monomialShift k n hk]
    intro m
    rw [slantHankel_def, ← ContinuousLinearMap.comp_assoc, slantFlipOp,
      multiplicationOperator_comp_adjoint_koopmanTorusL2, koopmanTorusLInf_monomial]
    have hcomm :
        MeasureTheory.Lp.multiplicationOperator (E := ℂ) (torusMonomialLInf n ((-k : ℤ) • m)) ∘L
          MeasureTheory.Lp.multiplicationOperator (E := ℂ) φ =
        MeasureTheory.Lp.multiplicationOperator (E := ℂ) φ ∘L
          MeasureTheory.Lp.multiplicationOperator (E := ℂ)
            (torusMonomialLInf n ((-k : ℤ) • m)) :=
      (MeasureTheory.Lp.commute_multiplicationOperator (E := ℂ)
        (torusMonomialLInf n ((-k : ℤ) • m)) φ).eq
    rw [ContinuousLinearMap.comp_assoc, hcomm, ← ContinuousLinearMap.comp_assoc]
  · intro hj
    have hS : ∀ m : Fin n → ℤ,
        MeasureTheory.Lp.multiplicationOperator (torusMonomialLInf n m) ∘L S =
          S ∘L MeasureTheory.Lp.multiplicationOperator
            (torusMonomialLInf n ((-k : ℤ) • m)) :=
      (forall_coordShift_iff_monomialShift k n hk S).mp hj
    have hk0 : (-k : ℤ) ≠ 0 := by omega
    let remVec : (Fin n → Fin k) → (Fin n → ℤ) := fun r j ↦ (r j : ℤ)
    let φ₂ : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin n))) :=
      ∑ r : Fin n → Fin k,
        MeasureTheory.Lp.multiplicationOperator (torusMonomialLInf n (remVec r))
          (koopmanTorusL2 (-k : ℤ) hk0 n (S (torusFourierBasis n (-remVec r))))
    have hφ₂_coeff : ∀ t : Fin n → ℤ,
        ⟪torusFourierBasis n t, φ₂⟫_ℂ =
          ⟪torusFourierBasis n 0, S (torusFourierBasis n (-t))⟫_ℂ := by
      intro t
      simp only [φ₂, inner_sum]
      let q₀ := (piIntDivModEquiv k (by omega) n t).1
      let r₀ := (piIntDivModEquiv k (by omega) n t).2
      have hqr : (piIntDivModEquiv k (by omega) n).symm (q₀, r₀) = t :=
        (piIntDivModEquiv k (by omega) n).symm_apply_apply t
      have ht_eq : ∀ j : Fin n, t j = (k : ℤ) * q₀ j + remVec r₀ j := by
        intro j
        have h := congr_fun hqr j
        rw [piIntDivModEquiv_symm_apply] at h
        exact h.symm
      have hterm : ∀ r : Fin n → Fin k,
          ⟪torusFourierBasis n t,
            MeasureTheory.Lp.multiplicationOperator (torusMonomialLInf n (remVec r))
              (koopmanTorusL2 (-k : ℤ) hk0 n (S (torusFourierBasis n (-remVec r))))⟫_ℂ =
            if r = r₀ then
              ⟪torusFourierBasis n 0, S (torusFourierBasis n (-t))⟫_ℂ
            else 0 := by
        intro r
        rw [← ContinuousLinearMap.adjoint_inner_left,
          MeasureTheory.Lp.adjoint_multiplicationOperator, torusMonomialLInf_star,
          torusMonomialLInf_smul_torusFourierBasis,
          ← ContinuousLinearMap.adjoint_inner_left]
        change ⟪slantFlipOp k n hk (torusFourierBasis n (-remVec r + t)),
          S (torusFourierBasis n (-remVec r))⟫_ℂ = _
        rw [slantFlipOp_basis]
        have hdvd_iff : (∀ j : Fin n, (k : ℤ) ∣ (-remVec r + t) j) ↔ r = r₀ := by
          constructor
          · intro hdvd
            ext j
            have hj_eq : (-remVec r + t) j =
                (k : ℤ) * q₀ j + ((r₀ j : ℤ) - (r j : ℤ)) := by
              simp only [Pi.add_apply, Pi.neg_apply, ht_eq j]
              ring
            have hdvd_diff : (k : ℤ) ∣ ((r₀ j : ℤ) - (r j : ℤ)) := by
              have h1 := hdvd j
              rw [hj_eq] at h1
              exact (Int.dvd_add_right (dvd_mul_right (k : ℤ) (q₀ j))).mp h1
            obtain ⟨q', hq'⟩ := hdvd_diff
            have hr₀_lt : (r₀ j : ℤ) < k := Int.ofNat_lt.mpr (r₀ j).isLt
            have hr_lt : (r j : ℤ) < k := Int.ofNat_lt.mpr (r j).isLt
            have hq'_zero : q' = 0 := by
              by_contra hne
              rcases lt_or_gt_of_ne hne with hlt | hgt <;> nlinarith
            rw [hq'_zero, mul_zero, sub_eq_zero] at hq'
            exact Int.ofNat.inj hq'.symm
          · rintro rfl j
            refine ⟨q₀ j, ?_⟩
            simp only [Pi.add_apply, Pi.neg_apply, ht_eq j]
            ring
        split_ifs with hdiv hrr₀ hrr₀'
        · subst hrr₀
          have hq_eq : (fun j ↦ -((-remVec r₀ + t) j / (k : ℤ))) = -q₀ := by
            ext j
            have hj_eq : (-remVec r₀ + t) j = (k : ℤ) * q₀ j := by
              simp only [Pi.add_apply, Pi.neg_apply, ht_eq j]
              ring
            rw [hj_eq, Int.mul_ediv_cancel_left _ (by omega)]
            rfl
          rw [hq_eq, inner_torusFourierBasis_comp_of_monomialShift hS (-q₀) (-remVec r₀)]
          have hidx : (k : ℤ) • (-q₀) + -remVec r₀ = -t := by
            ext j
            simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul, ht_eq j]
            ring
          rw [hidx]
        · exact absurd (hdvd_iff.mp hdiv) hrr₀
        · exact absurd (hdvd_iff.mpr hrr₀') hdiv
        · rw [inner_zero_left]
      simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    let C₀ : ℝ≥0 := ⟨(k : ℝ) ^ ((n : ℝ) / 2), Real.rpow_nonneg (Nat.cast_nonneg k) _⟩
    have hmul_bound : ∀ q ∈ Submodule.span ℂ (Set.range (UnitAddTorus.mFourier (d := Fin n))),
        eLpNorm (⇑φ₂ * ⇑q) 2 volume ≤ ((C₀ * ‖S‖₊ : ℝ≥0) : ℝ≥0∞) * eLpNorm (⇑q) 2 volume := by
      intro q hq
      rw [Finsupp.mem_span_range_iff_exists_finsupp] at hq
      obtain ⟨c, rfl⟩ := hq
      let F : Finset (Fin n → ℤ) := c.support
      change eLpNorm (⇑φ₂ * ⇑(∑ m ∈ F, c m • UnitAddTorus.mFourier m)) 2 volume ≤
        ((C₀ * ‖S‖₊ : ℝ≥0) : ℝ≥0∞) * eLpNorm (⇑(∑ m ∈ F, c m • UnitAddTorus.mFourier m)) 2 volume
      let q_inf : Lp ℂ ∞ (volume : Measure (UnitAddTorus (Fin n))) :=
        ∑ m ∈ F, c m • torusMonomialLInf n m
      let q_2 : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin n))) :=
        ∑ m ∈ F, c m • torusFourierBasis n m
      have hq_inf_ae : (q_inf : UnitAddTorus (Fin n) → ℂ) =ᵐ[volume]
          ⇑(∑ m ∈ F, c m • UnitAddTorus.mFourier m) := by
        have htoLp : q_inf =
            ContinuousMap.toLp (E := ℂ) ∞ (volume : Measure (UnitAddTorus (Fin n))) ℂ
              (∑ m ∈ F, c m • UnitAddTorus.mFourier m) := by
          rw [map_sum]
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [map_smul]
          rfl
        rw [htoLp]
        exact ContinuousMap.coeFn_toLp volume _
      have hq_2_ae : (q_2 : UnitAddTorus (Fin n) → ℂ) =ᵐ[volume]
          ⇑(∑ m ∈ F, c m • UnitAddTorus.mFourier m) := by
        have htoLp : q_2 =
            ContinuousMap.toLp (E := ℂ) 2 (volume : Measure (UnitAddTorus (Fin n))) ℂ
              (∑ m ∈ F, c m • UnitAddTorus.mFourier m) := by
          simp only [q_2, torusFourierBasis_apply, map_sum, map_smul]
        rw [htoLp]
        exact ContinuousMap.coeFn_toLp volume _
      let h : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin n))) :=
        MeasureTheory.Lp.multiplicationOperator q_inf φ₂
      have hh_ae : (h : UnitAddTorus (Fin n) → ℂ) =ᵐ[volume]
          ⇑φ₂ * ⇑(∑ m ∈ F, c m • UnitAddTorus.mFourier m) := by
        filter_upwards [MeasureTheory.Lp.multiplicationOperator_ae q_inf φ₂, hq_inf_ae]
          with z hmul hq'
        rw [hmul, hq', Pi.mul_apply, smul_eq_mul, mul_comm]
      have hrepr : ∀ t : Fin n → ℤ,
          ((torusFourierBasis n).repr h) t =
            ⟪torusFourierBasis n (-(piIntDivModEquiv k (by omega) n t).1),
              S (MeasureTheory.Lp.multiplicationOperator
                (torusMonomialLInf n (-remVec (piIntDivModEquiv k (by omega) n t).2))
                q_2)⟫_ℂ := by
        intro t
        set u := (piIntDivModEquiv k (by omega) n t).1
        set r := (piIntDivModEquiv k (by omega) n t).2
        have ht_eq : t = (k : ℤ) • u + remVec r := by
          have hqr := (piIntDivModEquiv k (by omega) n).symm_apply_apply t
          ext j
          have hj := congr_fun hqr j
          rw [piIntDivModEquiv_symm_apply] at hj
          exact hj.symm
        have hh_sum : h = ∑ m ∈ F, c m •
            MeasureTheory.Lp.multiplicationOperator (torusMonomialLInf n m) φ₂ := by
          simp only [h, q_inf, multiplicationOperator_sum,
            MeasureTheory.Lp.multiplicationOperator_smul, sum_apply, smul_apply]
        rw [(torusFourierBasis n).repr_apply_apply, hh_sum, inner_sum]
        have hterm : ∀ m ∈ F,
            ⟪torusFourierBasis n t,
              c m • MeasureTheory.Lp.multiplicationOperator (torusMonomialLInf n m) φ₂⟫_ℂ =
              c m * ⟪torusFourierBasis n (-u),
                S (MeasureTheory.Lp.multiplicationOperator
                  (torusMonomialLInf n (-remVec r)) (torusFourierBasis n m))⟫_ℂ := by
          intro m _
          rw [inner_smul_right, ← ContinuousLinearMap.adjoint_inner_left,
            MeasureTheory.Lp.adjoint_multiplicationOperator, torusMonomialLInf_star,
            torusMonomialLInf_smul_torusFourierBasis, hφ₂_coeff]
          have hidx1 : -(-m + t) = (k : ℤ) • (-u) + (m - remVec r) := by
            ext j
            simp only [Pi.neg_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
              ht_eq]
            ring
          rw [hidx1, ← inner_torusFourierBasis_comp_of_monomialShift hS (-u) (m - remVec r),
            torusMonomialLInf_smul_torusFourierBasis, neg_add_eq_sub]
        rw [Finset.sum_congr rfl hterm]
        simp only [← inner_smul_right, ← inner_sum, ← map_smul, ← map_sum, q_2]
      have hnorm_le : ‖h‖ ≤ (k : ℝ) ^ ((n : ℝ) / 2) * ‖S‖ * ‖q_2‖ := by
        rw [← (torusFourierBasis n).repr.norm_map h]
        refine lp.norm_le_of_forall_sum_le (by norm_num) (by positivity) fun s ↦ ?_
        let e := piIntDivModEquiv k (by omega) n
        let U : Finset (Fin n → ℤ) := s.image (fun t ↦ (e t).1)
        have hs_sub : s ⊆ (U ×ˢ (Finset.univ : Finset (Fin n → Fin k))).image e.symm := by
          intro t ht
          refine Finset.mem_image.mpr ⟨e t, Finset.mem_product.mpr ?_, e.symm_apply_apply t⟩
          exact ⟨Finset.mem_image_of_mem _ ht, Finset.mem_univ _⟩
        have hsum1 : ∑ t ∈ s, ‖((torusFourierBasis n).repr h) t‖ ^ (2 : ℝ) ≤
            ∑ t ∈ (U ×ˢ (Finset.univ : Finset (Fin n → Fin k))).image e.symm,
              ‖((torusFourierBasis n).repr h) t‖ ^ (2 : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hs_sub fun _ _ _ ↦ by positivity
        rw [Finset.sum_image (fun a _ b _ hab ↦ e.symm.injective hab), Finset.sum_product_right]
          at hsum1
        have hortho : Orthonormal ℂ (fun u : Fin n → ℤ ↦ torusFourierBasis n (-u)) :=
          (torusFourierBasis n).orthonormal.comp _ neg_injective
        have hcol : ∀ r : Fin n → Fin k,
            ∑ u ∈ U, ‖((torusFourierBasis n).repr h) (e.symm (u, r))‖ ^ (2 : ℝ) ≤
              (‖S‖ * ‖q_2‖) ^ 2 := by
          intro r
          let v : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin n))) :=
            S (MeasureTheory.Lp.multiplicationOperator (torusMonomialLInf n (-remVec r)) q_2)
          have hterm_eq : ∀ u ∈ U,
              ‖((torusFourierBasis n).repr h) (e.symm (u, r))‖ ^ (2 : ℝ) =
                ‖⟪torusFourierBasis n (-u), v⟫_ℂ‖ ^ 2 := by
            intro u _
            rw [hrepr (e.symm (u, r)), e.apply_symm_apply, Real.rpow_two]
          rw [Finset.sum_congr rfl hterm_eq]
          refine (hortho.sum_inner_products_le v).trans ?_
          have hv_norm : ‖v‖ ≤ ‖S‖ * ‖q_2‖ := by
            calc ‖v‖ ≤ ‖S‖ * ‖MeasureTheory.Lp.multiplicationOperator
                    (torusMonomialLInf n (-remVec r)) q_2‖ := S.le_opNorm _
              _ ≤ ‖S‖ * (‖torusMonomialLInf n (-remVec r)‖ * ‖q_2‖) := by
                gcongr
                exact MeasureTheory.Lp.norm_multiplicationOperator_apply_le _ _
              _ ≤ ‖S‖ * (1 * ‖q_2‖) := by
                gcongr
                exact norm_torusMonomialLInf_le_one n (-remVec r)
              _ = ‖S‖ * ‖q_2‖ := by rw [one_mul]
          exact pow_le_pow_left₀ (norm_nonneg _) hv_norm 2
        have hk_sq : ((k : ℝ) ^ ((n : ℝ) / 2)) ^ 2 = (k : ℝ) ^ n := by
          rw [← Real.rpow_two, ← Real.rpow_mul (Nat.cast_nonneg k),
            div_mul_cancel₀ _ two_ne_zero, Real.rpow_natCast]
        have hsum2 : ∑ r : Fin n → Fin k,
            ∑ u ∈ U, ‖((torusFourierBasis n).repr h) (e.symm (u, r))‖ ^ (2 : ℝ) ≤
              ((k : ℝ) ^ ((n : ℝ) / 2) * ‖S‖ * ‖q_2‖) ^ (2 : ℝ) := by
          calc ∑ r : Fin n → Fin k,
                ∑ u ∈ U, ‖((torusFourierBasis n).repr h) (e.symm (u, r))‖ ^ (2 : ℝ)
              ≤ ∑ _r : Fin n → Fin k, (‖S‖ * ‖q_2‖) ^ 2 :=
                Finset.sum_le_sum fun r _ ↦ hcol r
            _ = (k : ℝ) ^ n * (‖S‖ * ‖q_2‖) ^ 2 := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
                nsmul_eq_mul, Nat.cast_pow]
            _ = ((k : ℝ) ^ ((n : ℝ) / 2) * ‖S‖ * ‖q_2‖) ^ (2 : ℝ) := by
              simp only [Real.rpow_two, mul_pow, hk_sq]
              ring
        exact hsum1.trans hsum2
      have hh_eq : eLpNorm (⇑h) 2 volume = ↑‖h‖₊ := by
        rw [Lp.nnNorm_def, ENNReal.coe_toNNReal (Lp.eLpNorm_ne_top _)]
      have hq_eq : eLpNorm (⇑q_2) 2 volume = ↑‖q_2‖₊ := by
        rw [Lp.nnNorm_def, ENNReal.coe_toNNReal (Lp.eLpNorm_ne_top _)]
      rw [eLpNorm_congr_ae hh_ae.symm, ← eLpNorm_congr_ae hq_2_ae, hh_eq, hq_eq,
        ← ENNReal.coe_mul, ENNReal.coe_le_coe]
      have hnn : ‖h‖₊ ≤ C₀ * ‖S‖₊ * ‖q_2‖₊ := by
        exact_mod_cast hnorm_le
      exact hnn
    have hmem_inf : MemLp (⇑φ₂) ∞ (volume : Measure (UnitAddTorus (Fin n))) :=
      (memLp_iff (f := (φ₂ : UnitAddTorus (Fin n) → ℂ)) (p := ∞) (μ := volume)).mpr
        (lt_of_le_of_lt
          (eLpNorm_top_le_of_forall_mem_span_mFourier (Lp.aestronglyMeasurable φ₂) hmul_bound)
          ENNReal.coe_lt_top)
    let φ : Lp ℂ ∞ (volume : Measure (UnitAddTorus (Fin n))) := hmem_inf.toLp (⇑φ₂)
    have hφ_ae : (φ : UnitAddTorus (Fin n) → ℂ) =ᵐ[volume] φ₂ := hmem_inf.coeFn_toLp
    refine ⟨φ, continuousLinearMap_ext_torusFourierBasis fun m ↦ ?_⟩
    apply (torusFourierBasis n).repr.injective
    ext r
    rw [(torusFourierBasis n).repr_apply_apply, (torusFourierBasis n).repr_apply_apply,
      slantHankel_def, ContinuousLinearMap.comp_apply]
    conv_rhs =>
      rw [← ContinuousLinearMap.adjoint_inner_left, adjoint_slantFlipOp_basis,
        inner_torusFourierBasis_mul]
    have hmul0 : MeasureTheory.Lp.multiplicationOperator φ (torusFourierBasis n 0) = φ₂ := by
      ext
      filter_upwards [MeasureTheory.Lp.multiplicationOperator_ae φ (torusFourierBasis n 0),
        hφ_ae, ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ)
          (volume : Measure (UnitAddTorus (Fin n))) (UnitAddTorus.mFourier 0)]
        with z hmul hφ' he0
      rw [hmul, smul_eq_mul, hφ', torusFourierBasis_apply, he0, UnitAddTorus.mFourier_zero,
        ContinuousMap.one_apply, mul_one]
    rw [hmul0, hφ₂_coeff]
    have hidx : -((-k : ℤ) • r - m) = (k : ℤ) • r + m := by
      ext j
      simp only [Pi.neg_apply, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [hidx, ← inner_torusFourierBasis_comp_of_monomialShift hS r m]

/-- A bounded linear operator `S` on `L²(𝕋ⁿ)` is a `k`-th order slant Hankel operator if and
only if `M_{z^m} ∘ S = S ∘ M_{z^{-k • m}}` for all `m : Fin n → ℤ`. -/
theorem isSlantHankel_iff_monomialShift (k n : ℕ) (hk : 2 ≤ k)
    (S : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin n))) →L[ℂ]
      Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin n)))) :
    IsSlantHankel k n hk S ↔
      ∀ m : Fin n → ℤ,
        MeasureTheory.Lp.multiplicationOperator (torusMonomialLInf n m) ∘L S =
          S ∘L MeasureTheory.Lp.multiplicationOperator
            (torusMonomialLInf n ((-k : ℤ) • m)) :=
  (isSlantHankel_iff_coordShift k n hk S).trans (forall_coordShift_iff_monomialShift k n hk S)

/-- Every `k`-th order slant Hankel operator `slantHankel k n hk φ` intertwines multiplication by
`z^m` with multiplication by `z^{-k • m}`. -/
theorem slantHankel_monomialShift (k n : ℕ) (hk : 2 ≤ k)
    (φ : Lp ℂ ∞ (volume : Measure (UnitAddTorus (Fin n)))) (m : Fin n → ℤ) :
    MeasureTheory.Lp.multiplicationOperator (torusMonomialLInf n m) ∘L slantHankel k n hk φ =
      slantHankel k n hk φ ∘L
        MeasureTheory.Lp.multiplicationOperator (torusMonomialLInf n ((-k : ℤ) • m)) :=
  (isSlantHankel_iff_monomialShift k n hk (slantHankel k n hk φ)).mp
    (isSlantHankel_slantHankel k n hk φ) m

/-! ### Left Multiplication and Commutation with Multiplication Operators -/

/-- Composing a multiplication operator `M_φ` on the left with `slantHankel k n hk ψ` yields the
slant Hankel operator with symbol `(φ ∘ (z ↦ (-k) • z)) * ψ`. -/
theorem multiplicationOperator_comp_slantHankel (k n : ℕ) (hk : 2 ≤ k)
    (φ ψ : Lp ℂ ∞ (volume : Measure (UnitAddTorus (Fin n)))) :
    MeasureTheory.Lp.multiplicationOperator φ ∘L slantHankel k n hk ψ =
      slantHankel k n hk (koopmanTorusLInf (-k : ℤ) (by omega) n φ * ψ) := by
  rw [slantHankel_def, ← ContinuousLinearMap.comp_assoc, slantFlipOp,
    multiplicationOperator_comp_adjoint_koopmanTorusL2, ContinuousLinearMap.comp_assoc,
    MeasureTheory.Lp.multiplicationOperator_comp_multiplicationOperator]
  rfl

/-- Left composition of a slant Hankel operator with any multiplication operator is again a slant
Hankel operator. -/
theorem isSlantHankel_multiplicationOperator_comp_slantHankel (k n : ℕ) (hk : 2 ≤ k)
    (φ ψ : Lp ℂ ∞ (volume : Measure (UnitAddTorus (Fin n)))) :
    IsSlantHankel k n hk (MeasureTheory.Lp.multiplicationOperator φ ∘L slantHankel k n hk ψ) := by
  rw [multiplicationOperator_comp_slantHankel]
  exact isSlantHankel_slantHankel k n hk _

/-- `slantHankel k n hk φ` commutes with `M_ψ` if and only if
`φ * ψ = φ * (ψ ∘ (z ↦ (-k) • z))`. -/
theorem commute_slantHankel_multiplicationOperator_iff (k n : ℕ) (hk : 2 ≤ k)
    (φ ψ : Lp ℂ ∞ (volume : Measure (UnitAddTorus (Fin n)))) :
    slantHankel k n hk φ ∘L MeasureTheory.Lp.multiplicationOperator ψ =
      MeasureTheory.Lp.multiplicationOperator ψ ∘L slantHankel k n hk φ ↔
      φ * ψ = φ * koopmanTorusLInf (-k : ℤ) (by omega) n ψ := by
  have hleft :
      slantHankel k n hk φ ∘L MeasureTheory.Lp.multiplicationOperator ψ =
        slantHankel k n hk (φ * ψ) := by
    rw [slantHankel_def, ContinuousLinearMap.comp_assoc,
      MeasureTheory.Lp.multiplicationOperator_comp_multiplicationOperator]
    rfl
  rw [hleft, multiplicationOperator_comp_slantHankel, mul_comm (koopmanTorusLInf _ _ _ ψ) φ]
  exact (slantHankel_injective k n hk).eq_iff

/-- When `φ ∈ L∞(𝕋ⁿ)` is invertible (`IsUnit φ`), `slantHankel k n hk φ` commutes with `M_ψ` if
and only if `ψ` is almost everywhere constant. -/
theorem isUnit_commute_slantHankel_multiplicationOperator_iff (k n : ℕ) (hk : 2 ≤ k)
    {φ : Lp ℂ ∞ (volume : Measure (UnitAddTorus (Fin n)))} (hφ : IsUnit φ)
    (ψ : Lp ℂ ∞ (volume : Measure (UnitAddTorus (Fin n)))) :
    ψ ∈ Set.range (algebraMap ℂ (Lp ℂ ∞ (volume : Measure (UnitAddTorus (Fin n))))) ↔
      slantHankel k n hk φ ∘L MeasureTheory.Lp.multiplicationOperator ψ =
        MeasureTheory.Lp.multiplicationOperator ψ ∘L slantHankel k n hk φ := by
  rw [commute_slantHankel_multiplicationOperator_iff]
  constructor
  · rintro ⟨c, rfl⟩
    rw [koopmanTorusLInf_algebraMap]
  · intro hcomm
    exact mem_range_algebraMap_of_koopman_eq hk (hφ.mul_left_cancel hcomm).symm

end Papers.arxiv_2202_09366
