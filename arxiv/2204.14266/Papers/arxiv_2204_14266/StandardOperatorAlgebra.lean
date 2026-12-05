module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hamid Farhadi, "Left or right centralizers
   on $ \star $-algebras through orthogonal elements", arXiv:2204.14266 (v1),
   https://arxiv.org/abs/2204.14266. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_14266.Defs

import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Left and Right Centralizers on Standard Operator Algebras

This module formalizes Section 2 (Theorems 2.4 and 2.5) of Hamid Farhadi, *Left or right
centralizers on $\star$-algebras through orthogonal elements* (`arXiv:2204.14266v1`), under
standard Lean axioms:

1. **Rank-one idempotent span of finite-rank operators**: every finite-rank bounded linear operator
   on a complex Hilbert space `H` lies in the `ℂ`-linear span of finite-rank idempotent bounded
   operators on `H`.
2. **Essentiality of finite-rank operators**: the ideal of finite-rank operators is left and right
   essential in `H →L[ℂ] H`.
3. **Theorem 2.4 (`isLeftCentralizer_iff_mul_star_eq_zero_of_standardOperatorAlgebra`)**: a
   `ℂ`-linear endomorphism `φ` of a unital $\star$-closed standard operator algebra `𝒜` on a
   complex Hilbert space `H` with `2 ≤ Module.rank ℂ H` is a left centralizer if and only if
   `A * star B = 0 → A * star (φ B) = 0` for all `A, B : 𝒜`.
4. **Theorem 2.5 (`isRightCentralizer_iff_star_mul_eq_zero_of_standardOperatorAlgebra`)**: a
   `ℂ`-linear endomorphism `φ` of a unital $\star$-closed standard operator algebra `𝒜` on a
   complex Hilbert space `H` with `2 ≤ Module.rank ℂ H` is a right centralizer if and only if
   `star A * B = 0 → star (φ A) * B = 0` for all `A, B : 𝒜`.
5. **Concrete intended-domain instantiation**: verification on the full operator algebra
   `⊤ : StarSubalgebra ℂ (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))`.

## Main declarations

* `Papers.arxiv_2204_14266.isFiniteRank_rankOne`: every rank-one operator has finite rank.
* `Papers.arxiv_2204_14266.mem_span_idempotent_finiteRank_of_isFiniteRank`: every finite-rank
  bounded operator on a Hilbert space lies in the `ℂ`-linear span of finite-rank idempotents.
* `Papers.arxiv_2204_14266.eq_zero_of_isFiniteRank_comp_eq_zero`: left essentiality of
  finite-rank operators in `H →L[ℂ] H`.
* `Papers.arxiv_2204_14266.eq_zero_of_comp_isFiniteRank_eq_zero`: right essentiality of
  finite-rank operators in `H →L[ℂ] H`.
* `Papers.arxiv_2204_14266.isLeftCentralizer_iff_mul_star_eq_zero_of_standardOperatorAlgebra`:
  Theorem 2.4.
* `Papers.arxiv_2204_14266.isRightCentralizer_iff_star_mul_eq_zero_of_standardOperatorAlgebra`:
  Theorem 2.5.

## Source correspondence

* Section 2, Theorem 2.4 (`main.tex`, lines 150–174): characterization of left centralizers on
  unital $\star$-closed standard operator algebras via `A * star B = 0 → A * star (φ B) = 0`.
* Section 2, Theorem 2.5 (`main.tex`, lines 176–198): characterization of right centralizers on
  unital $\star$-closed standard operator algebras via `star A * B = 0 → star (φ A) * B = 0`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2204_14266

/-! ### 1. Rank-one idempotent span of finite-rank operators and essentiality -/

section FiniteRankIdempotents

/-- Every rank-one operator `InnerProductSpace.rankOne ℂ x y` has finite rank. -/
theorem isFiniteRank_rankOne {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (x y : H) : (InnerProductSpace.rankOne ℂ x y).toLinearMap.IsFiniteRank := by
  rw [LinearMap.isFiniteRank_iff_forall_mem]
  refine ⟨Submodule.span ℂ {x}, Submodule.fg_span_singleton x, fun z ↦ ?_⟩
  simp only [ContinuousLinearMap.coe_coe, InnerProductSpace.rankOne_apply]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton x))

/-- For a unit vector `e : H` and any `u : H`, the rank-one operator
`InnerProductSpace.rankOne ℂ e u` belongs to the `ℂ`-linear span of finite-rank idempotent
operators on `H`. -/
theorem rankOne_mem_span_idempotent_finiteRank {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {e : H} (he : ‖e‖ = 1) (u : H) :
    InnerProductSpace.rankOne ℂ e u ∈
      Submodule.span ℂ {P : H →L[ℂ] H | IsIdempotentElem P ∧ P.toLinearMap.IsFiniteRank} := by
  let c : ℂ := inner ℂ e u
  let w : H := u - c • e
  have hee : inner ℂ e e = 1 := by
    rw [inner_self_eq_norm_sq_to_K, he]
    norm_num
  have hew : inner ℂ e w = 0 := by
    simp only [w, inner_sub_right, inner_smul_right, hee, mul_one, c, sub_self]
  have hwe : inner ℂ w e = 0 := by
    rw [← inner_conj_symm, hew, map_zero]
  let P : H →L[ℂ] H := InnerProductSpace.rankOne ℂ e e
  let Q : H →L[ℂ] H := InnerProductSpace.rankOne ℂ e (e + w)
  have hP_idem : IsIdempotentElem P := InnerProductSpace.isIdempotentElem_rankOne_self he
  have hQ_idem : IsIdempotentElem Q := by
    change Q * Q = Q
    rw [ContinuousLinearMap.mul_def]
    dsimp only [Q]
    rw [InnerProductSpace.rankOne_comp_rankOne, inner_add_left, hee, hwe, add_zero, one_smul]
  have hP_mem : P ∈
      Submodule.span ℂ {R : H →L[ℂ] H | IsIdempotentElem R ∧ R.toLinearMap.IsFiniteRank} :=
    Submodule.subset_span ⟨hP_idem, isFiniteRank_rankOne e e⟩
  have hQ_mem : Q ∈
      Submodule.span ℂ {R : H →L[ℂ] H | IsIdempotentElem R ∧ R.toLinearMap.IsFiniteRank} :=
    Submodule.subset_span ⟨hQ_idem, isFiniteRank_rankOne e (e + w)⟩
  have hdecomp : InnerProductSpace.rankOne ℂ e u = star c • P + (Q - P) := by
    ext z
    have hu : u = w + c • e := by
      simp only [w, sub_add_cancel]
    simp only [P, Q, add_apply, sub_apply, smul_apply, InnerProductSpace.rankOne_apply]
    rw [hu, inner_add_left, inner_smul_left, RCLike.star_def, add_smul, mul_smul, inner_add_left,
      add_smul, add_sub_cancel_left, add_comm]
  rw [hdecomp]
  exact add_mem (Submodule.smul_mem _ _ hP_mem) (sub_mem hQ_mem hP_mem)

private lemma isFiniteRank_of_mem_span_idempotent_finiteRank {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {Y : H →L[ℂ] H}
    (hY : Y ∈ Submodule.span ℂ
      {P : H →L[ℂ] H | IsIdempotentElem P ∧ P.toLinearMap.IsFiniteRank}) :
    Y.toLinearMap.IsFiniteRank :=
  Submodule.span_induction (fun _ h ↦ h.2) LinearMap.IsFiniteRank.zero
    (fun _ _ _ _ h₁ h₂ ↦ h₁.add h₂) (fun c _ _ h ↦ h.smul c) hY

/-- Every finite-rank bounded linear operator on a complex Hilbert space `H` lies in the
`ℂ`-linear span of finite-rank idempotent bounded linear operators on `H`. -/
theorem mem_span_idempotent_finiteRank_of_isFiniteRank {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {X : H →L[ℂ] H}
    (hX : X.toLinearMap.IsFiniteRank) :
    X ∈ Submodule.span ℂ {P : H →L[ℂ] H | IsIdempotentElem P ∧ P.toLinearMap.IsFiniteRank} := by
  have hfin : FiniteDimensional ℂ (LinearMap.range X.toLinearMap) :=
    Module.Finite.iff_fg.mpr hX.hasFiniteRange
  let b := stdOrthonormalBasis ℂ (LinearMap.range X.toLinearMap)
  have hsum :
      X = ∑ i, InnerProductSpace.rankOne ℂ (b i : H) (ContinuousLinearMap.adjoint X (b i : H)) := by
    ext v
    have hv_range : X v ∈ LinearMap.range X.toLinearMap := LinearMap.mem_range_self _ v
    have hrepr := congrArg Subtype.val (b.sum_repr ⟨X v, hv_range⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul, b.repr_apply_apply] at hrepr
    simp only [sum_apply, InnerProductSpace.rankOne_apply,
      ContinuousLinearMap.adjoint_inner_left]
    exact hrepr.symm
  rw [hsum]
  exact sum_mem fun i _ ↦
    rankOne_mem_span_idempotent_finiteRank (H := H) (b.orthonormal.1 i)
      (ContinuousLinearMap.adjoint X (b i : H))

/-- Left essentiality of finite-rank operators in `H →L[ℂ] H`: if `X * D = 0` for every
finite-rank operator `X`, then `D = 0`. -/
theorem eq_zero_of_isFiniteRank_comp_eq_zero {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {D : H →L[ℂ] H}
    (h : ∀ X : H →L[ℂ] H, X.toLinearMap.IsFiniteRank → X * D = 0) : D = 0 := by
  ext v
  have h0 := DFunLike.congr_fun
    (h (InnerProductSpace.rankOne ℂ (D v) (D v)) (isFiniteRank_rankOne (D v) (D v))) v
  simp only [mul_apply_eq_comp, InnerProductSpace.rankOne_apply,
    zero_apply, smul_eq_zero, inner_self_eq_zero] at h0
  exact h0.elim id id

/-- Right essentiality of finite-rank operators in `H →L[ℂ] H`: if `D * X = 0` for every
finite-rank operator `X`, then `D = 0`. -/
theorem eq_zero_of_comp_isFiniteRank_eq_zero {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {D : H →L[ℂ] H}
    (h : ∀ X : H →L[ℂ] H, X.toLinearMap.IsFiniteRank → D * X = 0) : D = 0 := by
  ext v
  have h0 := DFunLike.congr_fun
    (h (InnerProductSpace.rankOne ℂ v v) (isFiniteRank_rankOne v v)) v
  simp only [mul_apply_eq_comp, InnerProductSpace.rankOne_apply,
    zero_apply, map_smul, smul_eq_zero, inner_self_eq_zero] at h0
  rcases h0 with rfl | hDv
  · exact map_zero D
  · exact hDv

end FiniteRankIdempotents

/-! ### 2. Theorems 2.4 and 2.5: Centralizers on standard operator algebras -/

section StandardOperatorAlgebras

/-- A `ℂ`-linear endomorphism `φ : 𝒜 →ₗ[ℂ] 𝒜` of a unital $\star$-closed standard operator
algebra `𝒜` on a complex Hilbert space `H` with `2 ≤ Module.rank ℂ H` is a left centralizer if
and only if `A * star B = 0 → A * star (φ B) = 0` for all `A, B : 𝒜`. -/
theorem isLeftCentralizer_iff_mul_star_eq_zero_of_standardOperatorAlgebra
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (hdim : 2 ≤ Module.rank ℂ H)
    (𝒜 : StarSubalgebra ℂ (H →L[ℂ] H)) (h𝒜 : IsStandardOperatorAlgebra 𝒜)
    (φ : 𝒜 →ₗ[ℂ] 𝒜) :
    Ring.IsLeftCentralizer φ.toAddMonoidHom ↔
      ∀ A B : 𝒜, A * star B = 0 → A * star (φ B) = 0 := by
  constructor
  · intro hL A B hAB
    have hB : φ B = φ 1 * B :=
      (isLeftCentralizer_iff_apply_eq_apply_one_mul φ.toAddMonoidHom).mp hL B
    rw [hB, star_mul, ← mul_assoc, hAB, zero_mul]
  · intro h
    have : Nontrivial H := rank_pos_iff_nontrivial.mp (zero_lt_two.trans_le hdim)
    let ψ : 𝒜 → 𝒜 := fun A ↦ star (φ (star A))
    have hψ_zero : ψ 0 = 0 := by
      simp only [ψ, star_zero, map_zero]
    have hψ_add : ∀ A B : 𝒜, ψ (A + B) = ψ A + ψ B := fun A B ↦ by
      simp only [ψ, star_add, map_add]
    have hψ_smul : ∀ (c : ℂ) (A : 𝒜), ψ (c • A) = c • ψ A := fun c A ↦ by
      simp only [ψ, star_smul, map_smul, star_star]
    have hψ_orth : ∀ A B : 𝒜, A * B = 0 → A * ψ B = 0 := fun A B hAB ↦ by
      have hAB' : A * star (star B) = 0 := by simpa only [star_star] using hAB
      exact h A (star B) hAB'
    have hψ_idem : ∀ (P : 𝒜) (hP : IsIdempotentElem P) (A : 𝒜), ψ (P * A) = P * ψ A := by
      intro P hP A
      have hP1 : P * (1 - P) = 0 := by
        rw [mul_sub, mul_one, hP.eq, sub_self]
      have h1P : (1 - P) * P = 0 := by
        rw [sub_mul, one_mul, hP.eq, sub_self]
      have h1 : P * ψ ((1 - P) * A) = 0 :=
        hψ_orth P ((1 - P) * A) (by rw [← mul_assoc, hP1, zero_mul])
      have h2 : (1 - P) * ψ (P * A) = 0 :=
        hψ_orth (1 - P) (P * A) (by rw [← mul_assoc, h1P, zero_mul])
      have h3 : P * ψ A = P * ψ (P * A) := by
        have hsub : (1 - P) * A = A - P * A := by rw [sub_mul, one_mul]
        have hψsub : ψ ((1 - P) * A) = ψ A - ψ (P * A) := by
          rw [hsub, sub_eq_add_neg, ← neg_one_smul ℂ (P * A), hψ_add, hψ_smul, neg_one_smul,
            ← sub_eq_add_neg]
        rw [hψsub, mul_sub, sub_eq_zero] at h1
        exact h1
      have h4 : ψ (P * A) = P * ψ (P * A) := by
        rw [sub_mul, one_mul, sub_eq_zero] at h2
        exact h2
      exact h4.trans h3.symm
    have hψ_fin : ∀ (X : H →L[ℂ] H) (hX : X.toLinearMap.IsFiniteRank) (A : 𝒜),
        ψ (⟨X, h𝒜 X hX⟩ * A) = ⟨X, h𝒜 X hX⟩ * ψ A := by
      intro X hX A
      have hspan := mem_span_idempotent_finiteRank_of_isFiniteRank hX
      refine Submodule.span_induction
        (p := fun Y _ ↦ ∀ (hY : Y ∈ 𝒜), ψ (⟨Y, hY⟩ * A) = ⟨Y, hY⟩ * ψ A)
        (fun P (hP : P ∈ {R : H →L[ℂ] H | IsIdempotentElem R ∧ R.toLinearMap.IsFiniteRank}) hY ↦
          hψ_idem ⟨P, hY⟩ (Subtype.ext hP.1.eq) A)
        (fun hY ↦ by
          have h0 : (⟨0, hY⟩ : 𝒜) = 0 := Subtype.ext rfl
          rw [h0, zero_mul, hψ_zero, zero_mul])
        (fun Y₁ Y₂ hY₁ hY₂ ih₁ ih₂ hY ↦ by
          have h1 : Y₁ ∈ 𝒜 := h𝒜 Y₁ (isFiniteRank_of_mem_span_idempotent_finiteRank hY₁)
          have h2 : Y₂ ∈ 𝒜 := h𝒜 Y₂ (isFiniteRank_of_mem_span_idempotent_finiteRank hY₂)
          have hsum : (⟨Y₁ + Y₂, hY⟩ : 𝒜) = ⟨Y₁, h1⟩ + ⟨Y₂, h2⟩ := Subtype.ext rfl
          rw [hsum, add_mul, hψ_add, ih₁ h1, ih₂ h2, add_mul])
        (fun c Y hY_span ih hY ↦ by
          have h1 : Y ∈ 𝒜 := h𝒜 Y (isFiniteRank_of_mem_span_idempotent_finiteRank hY_span)
          have hsm : (⟨c • Y, hY⟩ : 𝒜) = c • ⟨Y, h1⟩ := Subtype.ext rfl
          rw [hsm, smul_mul_assoc, hψ_smul, ih h1, smul_mul_assoc])
        hspan (h𝒜 X hX)
    have hψ_one : ∀ (X : H →L[ℂ] H) (hX : X.toLinearMap.IsFiniteRank),
        ψ ⟨X, h𝒜 X hX⟩ = ⟨X, h𝒜 X hX⟩ * ψ 1 := fun X hX ↦ by
      simpa only [mul_one] using hψ_fin X hX 1
    have hψ_eq : ∀ A : 𝒜, ψ A = A * ψ 1 := by
      intro A
      apply Subtype.ext
      rw [← sub_eq_zero]
      apply eq_zero_of_isFiniteRank_comp_eq_zero
      intro X hX
      have hXA : (X * (A : H →L[ℂ] H)).toLinearMap.IsFiniteRank :=
        hX.comp_right (A : H →L[ℂ] H).toLinearMap
      have he1 := hψ_fin X hX A
      have he2 : ψ (⟨X, h𝒜 X hX⟩ * A) = (⟨X, h𝒜 X hX⟩ * A) * ψ 1 := by
        have hsub : (⟨X * (A : H →L[ℂ] H), h𝒜 _ hXA⟩ : 𝒜) = ⟨X, h𝒜 X hX⟩ * A := Subtype.ext rfl
        simpa only [hsub] using hψ_one (X * (A : H →L[ℂ] H)) hXA
      have hcomp := congrArg Subtype.val (he1.symm.trans he2)
      rw [mul_sub, sub_eq_zero]
      exact hcomp
    rw [isLeftCentralizer_iff_apply_eq_apply_one_mul]
    intro A
    have hstar : star (φ (star (star A))) = star A * star (φ (star 1)) := hψ_eq (star A)
    simp only [star_star, star_one] at hstar
    have hphi := congrArg star hstar
    simp only [star_star, star_mul] at hphi
    exact hphi

/-- A `ℂ`-linear endomorphism `φ : 𝒜 →ₗ[ℂ] 𝒜` of a unital $\star$-closed standard operator
algebra `𝒜` on a complex Hilbert space `H` with `2 ≤ Module.rank ℂ H` is a right centralizer if
and only if `star A * B = 0 → star (φ A) * B = 0` for all `A, B : 𝒜`. -/
theorem isRightCentralizer_iff_star_mul_eq_zero_of_standardOperatorAlgebra
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (hdim : 2 ≤ Module.rank ℂ H)
    (𝒜 : StarSubalgebra ℂ (H →L[ℂ] H)) (h𝒜 : IsStandardOperatorAlgebra 𝒜)
    (φ : 𝒜 →ₗ[ℂ] 𝒜) :
    Ring.IsRightCentralizer φ.toAddMonoidHom ↔
      ∀ A B : 𝒜, star A * B = 0 → star (φ A) * B = 0 := by
  constructor
  · intro hR A B hAB
    have hA : φ A = A * φ 1 :=
      (isRightCentralizer_iff_apply_eq_mul_apply_one φ.toAddMonoidHom).mp hR A
    rw [hA, star_mul, mul_assoc, hAB, mul_zero]
  · intro h
    have : Nontrivial H := rank_pos_iff_nontrivial.mp (zero_lt_two.trans_le hdim)
    let ψ : 𝒜 → 𝒜 := fun A ↦ star (φ (star A))
    have hψ_zero : ψ 0 = 0 := by
      simp only [ψ, star_zero, map_zero]
    have hψ_add : ∀ A B : 𝒜, ψ (A + B) = ψ A + ψ B := fun A B ↦ by
      simp only [ψ, star_add, map_add]
    have hψ_smul : ∀ (c : ℂ) (A : 𝒜), ψ (c • A) = c • ψ A := fun c A ↦ by
      simp only [ψ, star_smul, map_smul, star_star]
    have hψ_orth : ∀ A B : 𝒜, A * B = 0 → ψ A * B = 0 := fun A B hAB ↦ by
      have hAB' : star (star A) * B = 0 := by simpa only [star_star] using hAB
      exact h (star A) B hAB'
    have hψ_idem : ∀ (P : 𝒜) (hP : IsIdempotentElem P) (A : 𝒜), ψ (A * P) = ψ A * P := by
      intro P hP A
      have hP1 : P * (1 - P) = 0 := by
        rw [mul_sub, mul_one, hP.eq, sub_self]
      have h1P : (1 - P) * P = 0 := by
        rw [sub_mul, one_mul, hP.eq, sub_self]
      have h1 : ψ (A * P) * (1 - P) = 0 :=
        hψ_orth (A * P) (1 - P) (by rw [mul_assoc, hP1, mul_zero])
      have h2 : ψ (A * (1 - P)) * P = 0 :=
        hψ_orth (A * (1 - P)) P (by rw [mul_assoc, h1P, mul_zero])
      have h3 : ψ (A * P) = ψ (A * P) * P := by
        rw [mul_sub, mul_one, sub_eq_zero] at h1
        exact h1
      have h4 : ψ A * P = ψ (A * P) * P := by
        have hsub : A * (1 - P) = A - A * P := by rw [mul_sub, mul_one]
        have hψsub : ψ (A * (1 - P)) = ψ A - ψ (A * P) := by
          rw [hsub, sub_eq_add_neg, ← neg_one_smul ℂ (A * P), hψ_add, hψ_smul, neg_one_smul,
            ← sub_eq_add_neg]
        rw [hψsub, sub_mul, sub_eq_zero] at h2
        exact h2
      exact h3.trans h4.symm
    have hψ_fin : ∀ (X : H →L[ℂ] H) (hX : X.toLinearMap.IsFiniteRank) (A : 𝒜),
        ψ (A * ⟨X, h𝒜 X hX⟩) = ψ A * ⟨X, h𝒜 X hX⟩ := by
      intro X hX A
      have hspan := mem_span_idempotent_finiteRank_of_isFiniteRank hX
      refine Submodule.span_induction
        (p := fun Y _ ↦ ∀ (hY : Y ∈ 𝒜), ψ (A * ⟨Y, hY⟩) = ψ A * ⟨Y, hY⟩)
        (fun P (hP : P ∈ {R : H →L[ℂ] H | IsIdempotentElem R ∧ R.toLinearMap.IsFiniteRank}) hY ↦
          hψ_idem ⟨P, hY⟩ (Subtype.ext hP.1.eq) A)
        (fun hY ↦ by
          have h0 : (⟨0, hY⟩ : 𝒜) = 0 := Subtype.ext rfl
          rw [h0, mul_zero, hψ_zero, mul_zero])
        (fun Y₁ Y₂ hY₁ hY₂ ih₁ ih₂ hY ↦ by
          have h1 : Y₁ ∈ 𝒜 := h𝒜 Y₁ (isFiniteRank_of_mem_span_idempotent_finiteRank hY₁)
          have h2 : Y₂ ∈ 𝒜 := h𝒜 Y₂ (isFiniteRank_of_mem_span_idempotent_finiteRank hY₂)
          have hsum : (⟨Y₁ + Y₂, hY⟩ : 𝒜) = ⟨Y₁, h1⟩ + ⟨Y₂, h2⟩ := Subtype.ext rfl
          rw [hsum, mul_add, hψ_add, ih₁ h1, ih₂ h2, mul_add])
        (fun c Y hY_span ih hY ↦ by
          have h1 : Y ∈ 𝒜 := h𝒜 Y (isFiniteRank_of_mem_span_idempotent_finiteRank hY_span)
          have hsm : (⟨c • Y, hY⟩ : 𝒜) = c • ⟨Y, h1⟩ := Subtype.ext rfl
          rw [hsm, mul_smul_comm, hψ_smul, ih h1, mul_smul_comm])
        hspan (h𝒜 X hX)
    have hψ_one : ∀ (X : H →L[ℂ] H) (hX : X.toLinearMap.IsFiniteRank),
        ψ ⟨X, h𝒜 X hX⟩ = ψ 1 * ⟨X, h𝒜 X hX⟩ := fun X hX ↦ by
      simpa only [one_mul] using hψ_fin X hX 1
    have hψ_eq : ∀ A : 𝒜, ψ A = ψ 1 * A := by
      intro A
      apply Subtype.ext
      rw [← sub_eq_zero]
      apply eq_zero_of_comp_isFiniteRank_eq_zero
      intro X hX
      have hAX : ((A : H →L[ℂ] H) * X).toLinearMap.IsFiniteRank :=
        hX.comp_left (A : H →L[ℂ] H).toLinearMap
      have he3 := hψ_fin X hX A
      have he4 : ψ (A * ⟨X, h𝒜 X hX⟩) = ψ 1 * (A * ⟨X, h𝒜 X hX⟩) := by
        have hsub : (⟨(A : H →L[ℂ] H) * X, h𝒜 _ hAX⟩ : 𝒜) = A * ⟨X, h𝒜 X hX⟩ := Subtype.ext rfl
        simpa only [hsub] using hψ_one ((A : H →L[ℂ] H) * X) hAX
      have hcomp := congrArg Subtype.val (he3.symm.trans he4)
      rw [sub_mul, sub_eq_zero]
      exact hcomp
    rw [isRightCentralizer_iff_apply_eq_mul_apply_one]
    intro A
    have hstar : star (φ (star (star A))) = star (φ (star 1)) * star A := hψ_eq (star A)
    simp only [star_star, star_one] at hstar
    have hphi := congrArg star hstar
    simp only [star_star, star_mul] at hphi
    exact hphi

end StandardOperatorAlgebras

/-! ### 3. Concrete intended-domain non-vacuity checks -/

section ConcreteInstantiation

/-- The two-dimensional complex Hilbert space `EuclideanSpace ℂ (Fin 2)` satisfies the rank
hypothesis `2 ≤ Module.rank ℂ (EuclideanSpace ℂ (Fin 2))` of Theorems 2.4 and 2.5. -/
theorem two_le_rank_euclideanSpace_fin_two :
    2 ≤ Module.rank ℂ (EuclideanSpace ℂ (Fin 2)) := by
  have hfin : Module.finrank ℂ (EuclideanSpace ℂ (Fin 2)) = 2 := by
    simp only [finrank_euclideanSpace_fin]
  have hrank : Module.rank ℂ (EuclideanSpace ℂ (Fin 2)) = 2 := by
    rw [← Module.finrank_eq_rank, hfin]
    norm_num
  exact hrank.ge

/-- On the standard operator algebra
`⊤ : StarSubalgebra ℂ (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))`, every left
multiplication operator `X ↦ M * X` preserves right-star orthogonality `A * star B = 0` by
Theorem 2.4. -/
theorem leftMul_preserves_mul_star_eq_zero_euclideanSpace_fin_two
    (M A B : (⊤ : StarSubalgebra ℂ (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))))
    (hAB : A * star B = 0) :
    A * star (LinearMap.mulLeft ℂ M B) = 0 := by
  refine ((isLeftCentralizer_iff_mul_star_eq_zero_of_standardOperatorAlgebra
    two_le_rank_euclideanSpace_fin_two
    (⊤ : StarSubalgebra ℂ (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)))
    isStandardOperatorAlgebra_top (LinearMap.mulLeft ℂ M)).mp ?_) A B hAB
  intro X Y
  exact mul_assoc M X Y

/-- On the standard operator algebra
`⊤ : StarSubalgebra ℂ (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))`, every right
multiplication operator `X ↦ X * M` preserves left-star orthogonality `star A * B = 0` by
Theorem 2.5. -/
theorem rightMul_preserves_star_mul_eq_zero_euclideanSpace_fin_two
    (M A B : (⊤ : StarSubalgebra ℂ (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))))
    (hAB : star A * B = 0) :
    star (LinearMap.mulRight ℂ M A) * B = 0 := by
  refine ((isRightCentralizer_iff_star_mul_eq_zero_of_standardOperatorAlgebra
    two_le_rank_euclideanSpace_fin_two
    (⊤ : StarSubalgebra ℂ (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)))
    isStandardOperatorAlgebra_top (LinearMap.mulRight ℂ M)).mp ?_) A B hAB
  intro X Y
  exact (mul_assoc X Y M).symm

end ConcreteInstantiation

end Papers.arxiv_2204_14266
