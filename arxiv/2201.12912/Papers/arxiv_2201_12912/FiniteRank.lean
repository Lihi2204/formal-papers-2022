/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hayden Julius, "Fixed product preserving
   mappings on Banach algebras", arXiv:2201.12912v2, https://arxiv.org/abs/2201.12912. Original
   paper copyright (c) 2022 Hayden Julius, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.OperatorIdeal.FiniteRank

import Mathlib.Analysis.Normed.Operator.Banach

/-!
# Fixed Product Preserving Mappings at Finite-Rank Operators

This module formalizes Section 2 ("Fixed product preserving maps at finite-rank operators") of
Julius, *Fixed product preserving mappings on Banach algebras* (`arXiv:2201.12912v2`), together
with a full structural repair of the unclosed-range and subalgebra gaps, Eidelheit's spatial
implementation theorem for automorphisms and isomorphisms `B(X) ≃ₐ[ℂ] B(Y)`, counterexamples
under standard Lean axioms for the finite-dimensional and additive-Hilbert-space remarks, and an
intended-domain joint witness on `ℓ²(ℕ, ℂ)`.

1. **Reduction to zero-product preservation**: any additive map `φ : S →+ A` from a unital
   operator subalgebra `S ≤ (X →L[ℂ] X)` containing `finiteRankTwoSidedIdeal ℂ X` on an
   infinite-dimensional complex normed space `X` that preserves fixed products at a finite-rank
   operator `C : S` (`a * b = C → φ a * φ b = D`) must preserve zero products
   (`prop_two_one_subalgebra`, specializing to `X →L[ℂ] X` in `prop_two_one`). The proof
   decomposes `C` into rank-one sums and handles infinite-dimensional `range P` and
   finite-dimensional `ker Q` via finite-rank biorthogonal projections, eliminating the
   unclosed-range assumption of the source.
2. **Prime-target, Eidelheit, and subalgebra structure theorems**: for any infinite-dimensional
   complex Banach space `X` and prime unital `ℂ`-algebra `A`, every bijective `ℂ`-linear
   fixed-product preserver `φ : (X →L[ℂ] X) →ₗ[ℂ] A` at a finite-rank operator satisfies
   `IsUnit (φ 1)`, `φ 1 ∈ Set.center A`, and `φ T = φ 1 * Φ T` for an algebra equivalence
   `Φ : (X →L[ℂ] X) ≃ₐ[ℂ] A` (`thm_two_two`). Pulling `φ 1` back along `Φ.symm` into the central
   algebra `X →L[ℂ] X` sharpens `φ 1` to a nonzero scalar `(α : ℂ) • 1` (`thm_two_two_scalar`) and
   yields `D = (α : ℂ) • φ C` (`thm_two_two_fixedTarget`). Eidelheit's theorem
   (`eidelheit_algEquiv_eq_conj`) implements every `Φ : (X →L[ℂ] X) ≃ₐ[ℂ] (Y →L[ℂ] Y)` by a
   continuous linear equivalence `U : X ≃L[ℂ] Y`, giving the spatial `ℂ`-linear classification
   `φ T = (α : ℂ) • (U ∘L T ∘L U⁻¹)` and `D = (α : ℂ) • φ C` (`thm_two_two_eidelheit`). Both
   the prime-target homomorphism and scalar conclusions extend verbatim to any unital subalgebra
   `S` containing `finiteRankTwoSidedIdeal ℂ X` (`cor_two_three`).
3. **Counterexamples and intended-domain witness**:
   `erratum_cor_two_three_finite_dim_counterexample` refutes the un-repaired Corollary 2.3 when
   `FiniteDimensional ℂ X` holds (transpose on `Fin 2 → ℂ`);
   `erratum_hilbert_additive_conj_counterexample` refutes the unguarded additive Hilbert-space
   claim (entrywise conjugation on `ℓ²(ℕ, ℂ)`); and `l2NatComplex_section2_joint_witness` jointly
   realizes all hypotheses and conclusions of `thm_two_two`, `thm_two_two_eidelheit`, and
   `cor_two_three` on `ℓ²(ℕ, ℂ)` and the proper subalgebra `ℂ·1 + F(ℓ²) ≠ ⊤`.

## Main declarations

* `Papers.arxiv_2201_12912.prop_two_one_subalgebra`,
  `Papers.arxiv_2201_12912.prop_two_one`: reduction from fixed-product preservation at a
  finite-rank operator to zero-product preservation on operator subalgebras and `X →L[ℂ] X`.
* `Papers.arxiv_2201_12912.thm_two_two`,
  `Papers.arxiv_2201_12912.thm_two_two_scalar`,
  `Papers.arxiv_2201_12912.thm_two_two_fixedTarget`: prime-target classification of bijective
  `ℂ`-linear fixed-product preservers at finite-rank operators on `X →L[ℂ] X`.
* `Papers.arxiv_2201_12912.eidelheit_algEquiv_eq_conj`,
  `Papers.arxiv_2201_12912.thm_two_two_eidelheit`: Eidelheit spatial conjugation theorem for
  algebra isomorphisms `(X →L[ℂ] X) ≃ₐ[ℂ] (Y →L[ℂ] Y)` and the resulting `ℂ`-linear operator
  classification (`φ T = (α : ℂ) • (U ∘L T ∘L U⁻¹)` and `D = (α : ℂ) • φ C`).
* `Papers.arxiv_2201_12912.cor_two_three`: repaired subalgebra corollary on any
  `S : Subalgebra ℂ (X →L[ℂ] X)` containing `finiteRankTwoSidedIdeal ℂ X` with
  `¬ FiniteDimensional ℂ X`.
* `Papers.arxiv_2201_12912.erratum_cor_two_three_finite_dim_counterexample`: finite-dimensional
  transpose counterexample on `Fin 2 → ℂ`.
* `Papers.arxiv_2201_12912.erratum_hilbert_additive_conj_counterexample`: additive entrywise
  conjugation counterexample on `lp (fun _ : ℕ ↦ ℂ) 2`.
* `Papers.arxiv_2201_12912.l2NatComplex_section2_joint_witness`: intended-domain joint witness
  on `lp (fun _ : ℕ ↦ ℂ) 2` for both `X →L[ℂ] X` and a proper subalgebra `S ≠ ⊤`.

## Source correspondence

* `main2.tex`:
  * Section 2, Proposition 2.1 (lines 61–62) —
    `Papers.arxiv_2201_12912.prop_two_one_subalgebra`,
    `Papers.arxiv_2201_12912.prop_two_one`.
  * Section 2, Hilbert-space remark (`ℂ`-linear repair, lines 95–96) —
    `Papers.arxiv_2201_12912.thm_two_two_eidelheit` (with
    `Papers.arxiv_2201_12912.erratum_hilbert_additive_conj_counterexample` refuting the
    unrepaired additive statement).
  * Section 2, Theorem 2.2 (lines 99–101), `main2.tex` (Eidelheit & `D = α φ(C)`, line 108), and
    `intro.tex` (Theorem 2.2, lines 32–34) — `Papers.arxiv_2201_12912.thm_two_two`,
    `Papers.arxiv_2201_12912.thm_two_two_scalar`,
    `Papers.arxiv_2201_12912.thm_two_two_fixedTarget`,
    `Papers.arxiv_2201_12912.eidelheit_algEquiv_eq_conj`,
    `Papers.arxiv_2201_12912.thm_two_two_eidelheit`.
  * Section 2, Corollary 2.3 (lines 113–115) —
    `Papers.arxiv_2201_12912.cor_two_three`.
-/

@[expose] public section

namespace Papers.arxiv_2201_12912

section FiniteRankZeroProduct

private lemma finiteDimensional_of_ker_of_range {X : Type*} [AddCommGroup X] [Module ℂ X]
    (T : X →ₗ[ℂ] X) [FiniteDimensional ℂ (LinearMap.ker T)]
    [FiniteDimensional ℂ (LinearMap.range T)] : FiniteDimensional ℂ X := by
  have hquot : FiniteDimensional ℂ (X ⧸ LinearMap.ker T) :=
    (LinearMap.quotKerEquivRange T).symm.finiteDimensional
  exact Module.Finite.of_submodule_quotient (LinearMap.ker T)

private lemma sum_smulRight_mem_finiteRank {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {k : ℕ} (f : Fin k → StrongDual ℂ X) (v : Fin k → X) :
    ∑ i : Fin k, (f i).smulRight (v i) ∈ ContinuousLinearMap.finiteRankTwoSidedIdeal ℂ X :=
  Finset.sum_induction _ (· ∈ ContinuousLinearMap.finiteRankTwoSidedIdeal ℂ X)
    (fun _ _ ha hb ↦ (ContinuousLinearMap.finiteRankTwoSidedIdeal ℂ X).add_mem ha hb)
    (ContinuousLinearMap.finiteRankTwoSidedIdeal ℂ X).zero_mem fun i _ ↦
    ContinuousLinearMap.smulRight_mem_finiteRankTwoSidedIdeal (f i) (v i)

private lemma map_mul_eq_zero_of_exists_biorthogonal
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (S : Subalgebra ℂ (X →L[ℂ] X))
    (hS : (ContinuousLinearMap.finiteRankTwoSidedIdeal ℂ X : Set (X →L[ℂ] X)) ⊆
      (S : Set (X →L[ℂ] X)))
    {A : Type*} [Ring A] (φ : S →+ A) {C : S} {D : A}
    (hφ : IsFixedProductPreserving φ C D)
    {k : ℕ} (v : Fin k → X) (f : Fin k → StrongDual ℂ X)
    (hC_eq : (C : X →L[ℂ] X) = ∑ i : Fin k, (f i).smulRight (v i))
    {Q P : S} (hQP : Q * P = 0) (w : Fin k → X) (g : Fin k → StrongDual ℂ X)
    (hQw : ∀ j : Fin k, (Q : X →L[ℂ] X) (w j) = 0)
    (hgw : ∀ i j : Fin k, g i (w j) = if i = j then 1 else 0)
    (hgP : ∀ (i : Fin k) (x : X), g i ((P : X →L[ℂ] X) x) = 0) :
    φ Q * φ P = 0 := by
  let A₀ : X →L[ℂ] X := ∑ i : Fin k, (g i).smulRight (v i)
  let B₀ : X →L[ℂ] X := ∑ j : Fin k, (f j).smulRight (w j)
  have hA₀ : A₀ ∈ S := hS (sum_smulRight_mem_finiteRank g v)
  have hB₀ : B₀ ∈ S := hS (sum_smulRight_mem_finiteRank f w)
  let A' : S := ⟨A₀, hA₀⟩
  let B' : S := ⟨B₀, hB₀⟩
  have hAB : A' * B' = C := by
    apply Subtype.ext
    rw [Subalgebra.coe_mul, hC_eq]
    ext x
    simp only [A', B', A₀, B₀, mul_apply_eq_comp, sum_apply,
      ContinuousLinearMap.smulRight_apply, map_sum, map_smul, hgw]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp
  have hAP : A' * P = 0 := by
    apply Subtype.ext
    rw [Subalgebra.coe_mul, ZeroMemClass.coe_zero]
    ext x
    simp [A', A₀, mul_apply_eq_comp, hgP]
  have hQB : Q * B' = 0 := by
    apply Subtype.ext
    rw [Subalgebra.coe_mul, ZeroMemClass.coe_zero]
    ext x
    simp [B', B₀, mul_apply_eq_comp, hQw]
  have h1 : φ A' * φ B' = D := hφ A' B' hAB
  have h2 : φ (A' + Q) * φ B' = D := hφ (A' + Q) B' (by rw [add_mul, hAB, hQB, add_zero])
  have h3 : φ A' * φ (P + B') = D := hφ A' (P + B') (by rw [mul_add, hAP, hAB, zero_add])
  have h4 : φ (A' + Q) * φ (P + B') = D :=
    hφ (A' + Q) (P + B') (by rw [add_mul, mul_add, mul_add, hAP, hAB, hQP, hQB, zero_add,
      add_zero, add_zero])
  have hQB0 : φ Q * φ B' = 0 := by
    rw [map_add, add_mul, h1] at h2
    exact add_eq_left.mp h2
  have hAP0 : φ A' * φ P = 0 := by
    rw [map_add, mul_add, h1] at h3
    exact add_eq_right.mp h3
  rw [map_add, map_add, add_mul, mul_add, mul_add, hAP0, h1, hQB0, zero_add, add_zero] at h4
  exact add_eq_left.mp h4

private lemma map_mul_eq_zero_of_finiteDimensional_range_of_not_ker
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (S : Subalgebra ℂ (X →L[ℂ] X))
    (hS : (ContinuousLinearMap.finiteRankTwoSidedIdeal ℂ X : Set (X →L[ℂ] X)) ⊆
      (S : Set (X →L[ℂ] X)))
    {A : Type*} [Ring A] (φ : S →+ A) {C : S} {D : A}
    (hφ : IsFixedProductPreserving φ C D)
    {k : ℕ} (v : Fin k → X) (f : Fin k → StrongDual ℂ X)
    (hC_eq : (C : X →L[ℂ] X) = ∑ i : Fin k, (f i).smulRight (v i))
    {Q P : S} (hQP : Q * P = 0)
    (hP_fin : FiniteDimensional ℂ (LinearMap.range ((P : X →L[ℂ] X) : X →ₗ[ℂ] X)))
    (hQ_ker : ¬ FiniteDimensional ℂ (LinearMap.ker ((Q : X →L[ℂ] X) : X →ₗ[ℂ] X))) :
    φ Q * φ P = 0 := by
  let Q₀ : X →L[ℂ] X := Q
  let P₀ : X →L[ℂ] X := P
  obtain ⟨w, hwK, hw_ind⟩ := Submodule.exists_linearIndependent_mkQ_of_not_finiteDimensional
    (U := LinearMap.range (P₀ : X →ₗ[ℂ] X)) (LinearMap.ker (Q₀ : X →ₗ[ℂ] X)) hQ_ker k
  obtain ⟨g, hgw, hgU⟩ :=
    SeparatingDual.exists_strongDual_biorthogonal_eqOn_zero
      (LinearMap.range (P₀ : X →ₗ[ℂ] X)) w hw_ind
  exact map_mul_eq_zero_of_exists_biorthogonal S hS φ hφ v f hC_eq hQP w g
    (fun j ↦ hwK j) hgw (fun i x ↦ hgU i (P₀ x) ⟨x, rfl⟩)

private lemma map_mul_eq_zero_of_finiteDimensional_range
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (hinf : ¬ FiniteDimensional ℂ X)
    (S : Subalgebra ℂ (X →L[ℂ] X))
    (hS : (ContinuousLinearMap.finiteRankTwoSidedIdeal ℂ X : Set (X →L[ℂ] X)) ⊆
      (S : Set (X →L[ℂ] X)))
    {A : Type*} [Ring A] (φ : S →+ A) {C : S} {D : A}
    (hφ : IsFixedProductPreserving φ C D)
    {k : ℕ} (v : Fin k → X) (f : Fin k → StrongDual ℂ X)
    (hC_eq : (C : X →L[ℂ] X) = ∑ i : Fin k, (f i).smulRight (v i))
    {Q P : S} (hQP : Q * P = 0)
    (hP_fin : FiniteDimensional ℂ (LinearMap.range ((P : X →L[ℂ] X) : X →ₗ[ℂ] X))) :
    φ Q * φ P = 0 := by
  let Q₀ : X →L[ℂ] X := Q
  let P₀ : X →L[ℂ] X := P
  by_cases hQ_ker : FiniteDimensional ℂ (LinearMap.ker (Q₀ : X →ₗ[ℂ] X))
  · have hQ_rng_inf : ¬ FiniteDimensional ℂ (LinearMap.range (Q₀ : X →ₗ[ℂ] X)) := by
      intro hQ_rng
      exact hinf (finiteDimensional_of_ker_of_range (Q₀ : X →ₗ[ℂ] X))
    obtain ⟨y, hy_rng, hy_mkQ⟩ := Submodule.exists_linearIndependent_mkQ_of_not_finiteDimensional
      (U := (⊥ : Submodule ℂ X)) (LinearMap.range (Q₀ : X →ₗ[ℂ] X)) hQ_rng_inf k
    obtain ⟨h, hhy, -⟩ :=
      SeparatingDual.exists_strongDual_biorthogonal_eqOn_zero (⊥ : Submodule ℂ X) y hy_mkQ
    have hy_pre : ∀ j : Fin k, ∃ z : X, Q₀ z = y j := fun j ↦ hy_rng j
    choose z hz using hy_pre
    let E₀ : X →L[ℂ] X := ∑ i : Fin k, (h i).smulRight (y i)
    have hE₀_ideal : E₀ ∈ ContinuousLinearMap.finiteRankTwoSidedIdeal ℂ X :=
      sum_smulRight_mem_finiteRank h y
    have hE₀ : E₀ ∈ S := hS hE₀_ideal
    let E : S := ⟨E₀, hE₀⟩
    have hEQP : (E * Q) * P = 0 := by rw [mul_assoc, hQP, mul_zero]
    have h1EQP : ((1 - E) * Q) * P = 0 := by rw [mul_assoc, hQP, mul_zero]
    have hEQ_fin : ((E * Q : S) : X →L[ℂ] X) ∈
        ContinuousLinearMap.finiteRankTwoSidedIdeal ℂ X := by
      rw [Subalgebra.coe_mul]
      exact (ContinuousLinearMap.finiteRankTwoSidedIdeal ℂ X).mul_mem_right _ Q₀ hE₀_ideal
    have hEQ_ker : ¬ FiniteDimensional ℂ
        (LinearMap.ker (((E * Q : S) : X →L[ℂ] X) : X →ₗ[ℂ] X)) := by
      intro hfd
      have hrng : FiniteDimensional ℂ
          (LinearMap.range (((E * Q : S) : X →L[ℂ] X) : X →ₗ[ℂ] X)) :=
        Module.Finite.of_fg (ContinuousLinearMap.mem_finiteRankTwoSidedIdeal_iff.mp hEQ_fin)
      exact hinf (finiteDimensional_of_ker_of_range (((E * Q : S) : X →L[ℂ] X) : X →ₗ[ℂ] X))
    have h1 : φ (E * Q) * φ P = 0 :=
      map_mul_eq_zero_of_finiteDimensional_range_of_not_ker
        S hS φ hφ v f hC_eq hEQP hP_fin hEQ_ker
    have hle : LinearMap.range (P₀ : X →ₗ[ℂ] X) ≤ LinearMap.ker (Q₀ : X →ₗ[ℂ] X) := by
      rintro _ ⟨x, rfl⟩
      have heval := congrArg (fun T : S ↦ (T : X →L[ℂ] X) x) hQP
      simpa [Q₀, P₀, Subalgebra.coe_mul, mul_apply_eq_comp] using heval
    have hz_mkQ : LinearIndependent ℂ ((LinearMap.range (P₀ : X →ₗ[ℂ] X)).mkQ ∘ z) := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      have hmem : ∑ j : Fin k, c j • z j ∈ LinearMap.range (P₀ : X →ₗ[ℂ] X) := by
        rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_sum]
        simpa only [Function.comp_apply, map_smul] using hc
      have hQz : Q₀ (∑ j : Fin k, c j • z j) = 0 := hle hmem
      have hcy : ∑ j : Fin k, c j • y j = 0 := by
        simpa [map_sum, map_smul, hz] using hQz
      have hcy_mkQ : ∑ j : Fin k, c j • ((⊥ : Submodule ℂ X).mkQ ∘ y) j = 0 := by
        simp only [Function.comp_apply, ← map_smul, ← map_sum, hcy, map_zero]
      exact (Fintype.linearIndependent_iff.mp hy_mkQ) c hcy_mkQ
    obtain ⟨g, hgz, hgP⟩ :=
      SeparatingDual.exists_strongDual_biorthogonal_eqOn_zero
        (LinearMap.range (P₀ : X →ₗ[ℂ] X)) z hz_mkQ
    have h1EQz : ∀ j : Fin k, (((1 - E) * Q : S) : X →L[ℂ] X) (z j) = 0 := fun j ↦ by
      simp only [E, E₀, Subalgebra.coe_mul, Subalgebra.coe_sub, Subalgebra.coe_one,
        mul_apply_eq_comp, sub_apply, one_apply_eq_self, sum_apply,
        ContinuousLinearMap.smulRight_apply]
      change Q₀ (z j) - ∑ i : Fin k, h i (Q₀ (z j)) • y i = 0
      simp only [hz j, hhy, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ,
        ↓reduceIte, sub_self]
    have h2 : φ ((1 - E) * Q) * φ P = 0 :=
      map_mul_eq_zero_of_exists_biorthogonal S hS φ hφ v f hC_eq h1EQP z g h1EQz hgz
        (fun i x ↦ hgP i (P₀ x) ⟨x, rfl⟩)
    have hQ_eq : Q = E * Q + (1 - E) * Q := by
      rw [← add_mul, add_sub_cancel, one_mul]
    rw [hQ_eq, map_add, add_mul, h1, h2, add_zero]
  · exact map_mul_eq_zero_of_finiteDimensional_range_of_not_ker
      S hS φ hφ v f hC_eq hQP hP_fin hQ_ker

/-- Reduction of fixed-product preservation at a finite-rank operator to zero-product
preservation on any unital operator subalgebra containing the finite-rank ideal over an
infinite-dimensional complex normed space. -/
theorem prop_two_one_subalgebra
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (hinf : ¬ FiniteDimensional ℂ X)
    (S : Subalgebra ℂ (X →L[ℂ] X))
    (hS : (ContinuousLinearMap.finiteRankTwoSidedIdeal ℂ X : Set (X →L[ℂ] X)) ⊆
      (S : Set (X →L[ℂ] X)))
    {A : Type*} [Ring A] (φ : S →+ A) {C : S}
    (hC : ((C : X →L[ℂ] X) : X →ₗ[ℂ] X).HasFiniteRange)
    {D : A} (hφ : IsFixedProductPreserving φ C D) :
    IsZeroProductPreserving φ := by
  obtain ⟨k, v, f, -, -, hC_eq⟩ :=
    ContinuousLinearMap.exists_eq_sum_smulRight_of_hasFiniteRange hC
  intro Q P hQP
  let Q₀ : X →L[ℂ] X := Q
  let P₀ : X →L[ℂ] X := P
  by_cases hP_fin : FiniteDimensional ℂ (LinearMap.range (P₀ : X →ₗ[ℂ] X))
  · exact map_mul_eq_zero_of_finiteDimensional_range
      hinf S hS φ hφ v f hC_eq hQP hP_fin
  · obtain ⟨w, hw_rng, hw_mkQ⟩ := Submodule.exists_linearIndependent_mkQ_of_not_finiteDimensional
      (U := (⊥ : Submodule ℂ X)) (LinearMap.range (P₀ : X →ₗ[ℂ] X)) hP_fin k
    obtain ⟨g, hgw, -⟩ :=
      SeparatingDual.exists_strongDual_biorthogonal_eqOn_zero (⊥ : Submodule ℂ X) w hw_mkQ
    let E₀ : X →L[ℂ] X := ∑ i : Fin k, (g i).smulRight (w i)
    have hE₀_ideal : E₀ ∈ ContinuousLinearMap.finiteRankTwoSidedIdeal ℂ X :=
      sum_smulRight_mem_finiteRank g w
    have hE₀ : E₀ ∈ S := hS hE₀_ideal
    let E : S := ⟨E₀, hE₀⟩
    have hle : LinearMap.range (P₀ : X →ₗ[ℂ] X) ≤ LinearMap.ker (Q₀ : X →ₗ[ℂ] X) := by
      rintro _ ⟨x, rfl⟩
      have heval := congrArg (fun T : S ↦ (T : X →L[ℂ] X) x) hQP
      simpa [Q₀, P₀, Subalgebra.coe_mul, mul_apply_eq_comp] using heval
    have hQw : ∀ j : Fin k, Q₀ (w j) = 0 := fun j ↦ hle (hw_rng j)
    have hQEP : Q * (E * P) = 0 := by
      apply Subtype.ext
      rw [Subalgebra.coe_mul, Subalgebra.coe_mul, ZeroMemClass.coe_zero]
      ext x
      simp [E, E₀, Q₀, mul_apply_eq_comp, hQw]
    have hQ1EP : Q * ((1 - E) * P) = 0 := by
      rw [sub_mul, one_mul, mul_sub, hQP, hQEP, sub_zero]
    have hEP_ideal : ((E * P : S) : X →L[ℂ] X) ∈
        ContinuousLinearMap.finiteRankTwoSidedIdeal ℂ X := by
      rw [Subalgebra.coe_mul]
      exact (ContinuousLinearMap.finiteRankTwoSidedIdeal ℂ X).mul_mem_right _ P₀ hE₀_ideal
    have hEP_fin : FiniteDimensional ℂ
        (LinearMap.range (((E * P : S) : X →L[ℂ] X) : X →ₗ[ℂ] X)) :=
      Module.Finite.of_fg (ContinuousLinearMap.mem_finiteRankTwoSidedIdeal_iff.mp hEP_ideal)
    have hQ_ker : ¬ FiniteDimensional ℂ (LinearMap.ker (Q₀ : X →ₗ[ℂ] X)) := fun hfd ↦
      hP_fin (Submodule.finiteDimensional_of_le hle)
    have h1 : φ Q * φ (E * P) = 0 :=
      map_mul_eq_zero_of_finiteDimensional_range_of_not_ker
        S hS φ hφ v f hC_eq hQEP hEP_fin hQ_ker
    have hg1EP : ∀ (i : Fin k) (x : X),
        g i ((((1 - E) * P : S) : X →L[ℂ] X) x) = 0 := fun i x ↦ by
      simp only [E, E₀, Subalgebra.coe_mul, Subalgebra.coe_sub, Subalgebra.coe_one,
        mul_apply_eq_comp, sub_apply, one_apply_eq_self, sum_apply,
        ContinuousLinearMap.smulRight_apply]
      change g i (P₀ x - ∑ m : Fin k, g m (P₀ x) • w m) = 0
      simp only [map_sub, map_sum, map_smul, smul_eq_mul, hgw, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, sub_self]
    have h2 : φ Q * φ ((1 - E) * P) = 0 :=
      map_mul_eq_zero_of_exists_biorthogonal S hS φ hφ v f hC_eq hQ1EP w g hQw hgw hg1EP
    have hP_eq : P = E * P + (1 - E) * P := by
      rw [← add_mul, add_sub_cancel, one_mul]
    rw [hP_eq, map_add, mul_add, h1, h2, add_zero]

/-- Any additive map `φ : (X →L[ℂ] X) →+ A` from the bounded endomorphism algebra of an
infinite-dimensional complex Banach space `X` into an associative ring `A` that preserves fixed
products at a finite-rank operator `C` preserves zero products. -/
@[nolint unusedArguments]
theorem prop_two_one
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    (hinf : ¬ FiniteDimensional ℂ X)
    {A : Type*} [Ring A] (φ : (X →L[ℂ] X) →+ A) {C : X →L[ℂ] X}
    (hC : (C : X →ₗ[ℂ] X).HasFiniteRange) {D : A} (hφ : IsFixedProductPreserving φ C D) :
    IsZeroProductPreserving φ := by
  let S : Subalgebra ℂ (X →L[ℂ] X) := ⊤
  let φ₀ : S →+ A := φ.comp (Subalgebra.val S).toRingHom.toAddMonoidHom
  have hφ₀ : IsFixedProductPreserving φ₀ ⟨C, trivial⟩ D := fun Q P hQP ↦
    hφ (Q : X →L[ℂ] X) (P : X →L[ℂ] X)
      (by simpa [Subalgebra.coe_mul] using congrArg Subtype.val hQP)
  have hzero := prop_two_one_subalgebra hinf S (fun _ _ ↦ trivial) φ₀ hC hφ₀
  intro Q P hQP
  exact hzero ⟨Q, trivial⟩ ⟨P, trivial⟩ (Subtype.ext hQP)

end FiniteRankZeroProduct

section StructureTheorems

private lemma map_one_eq_smul_and_eq_smul_of_isCentral
    {R A : Type*} [Ring R] [Algebra ℂ R] [Algebra.IsCentral ℂ R]
    [Ring A] [Algebra ℂ A] [Nontrivial A]
    {φ : R →ₗ[ℂ] A} (hunit : IsUnit (φ 1)) (hcenter : φ 1 ∈ Set.center A)
    (Φ : R ≃ₐ[ℂ] A) (hΦ : ∀ T : R, φ T = φ 1 * Φ T) :
    ∃ α : ℂˣ, φ 1 = (α : ℂ) • (1 : A) ∧ ∀ T : R, φ T = (α : ℂ) • Φ T := by
  have hsymm_center : Φ.symm (φ 1) ∈ Subalgebra.center ℂ R :=
    Subalgebra.mem_center_iff.mpr fun T ↦ by
      have hcomm := Semigroup.mem_center_iff.mp hcenter (Φ T)
      simpa using congrArg Φ.symm hcomm
  obtain ⟨c, hc⟩ := Algebra.IsCentral.mem_center_iff (K := ℂ).mp hsymm_center
  have hφ1 : φ 1 = c • (1 : A) := by
    have hmap := congrArg Φ hc
    simpa [Algebra.algebraMap_eq_smul_one] using hmap
  have hc_ne : c ≠ 0 := by
    rintro rfl
    rw [zero_smul] at hφ1
    rw [hφ1] at hunit
    exact not_isUnit_zero hunit
  refine ⟨Units.mk0 c hc_ne, hφ1, fun T ↦ ?_⟩
  rw [hΦ T, hφ1, smul_mul_assoc, one_mul, Units.val_mk0]

/-- Prime-target classification of bijective `ℂ`-linear fixed-product preservers at a finite-rank
operator on `X →L[ℂ] X` for an infinite-dimensional complex Banach space `X`: `φ 1` is a central
unit of `A` and `φ T = φ 1 * Φ T` for an algebra equivalence `Φ : (X →L[ℂ] X) ≃ₐ[ℂ] A`. -/
theorem thm_two_two
    {X A : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    [Ring A] [Algebra ℂ A] [IsPrimeRing A]
    (hinf : ¬ FiniteDimensional ℂ X)
    (φ : (X →L[ℂ] X) →ₗ[ℂ] A) (hbij : Function.Bijective φ)
    {C : X →L[ℂ] X} (hC : (C : X →ₗ[ℂ] X).HasFiniteRange)
    {D : A} (hφ : IsFixedProductPreserving φ C D) :
    IsUnit (φ 1) ∧ φ 1 ∈ Set.center A ∧
      ∃ Φ : (X →L[ℂ] X) ≃ₐ[ℂ] A, ∀ T : X →L[ℂ] X, φ T = φ 1 * Φ T := by
  have hnt : Nontrivial X := not_subsingleton_iff_nontrivial.mp fun hsub ↦ hinf inferInstance
  have hzero : IsZeroProductPreserving φ := prop_two_one hinf φ.toAddMonoidHom hC hφ
  exact φ.isUnit_map_one_and_mem_center_and_algEquiv_of_isZeroProductPreserving
    (ContinuousLinearMap.finiteRankTwoSidedIdeal ℂ X)
    ContinuousLinearMap.finiteRankTwoSidedIdeal_ne_bot
    ContinuousLinearMap.finiteRankTwoSidedIdeal_subset_span_isIdempotentElem
    hbij hzero

/-- Scalar-multiple sharpening of the prime-target fixed-product preserver classification on
`X →L[ℂ] X`: pulling `φ 1` back into the central algebra `X →L[ℂ] X` yields `α : ℂˣ` and
`Φ : (X →L[ℂ] X) ≃ₐ[ℂ] A` with `φ 1 = (α : ℂ) • (1 : A)` and `φ T = (α : ℂ) • Φ T`. -/
theorem thm_two_two_scalar
    {X A : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    [Ring A] [Algebra ℂ A] [IsPrimeRing A]
    (hinf : ¬ FiniteDimensional ℂ X)
    (φ : (X →L[ℂ] X) →ₗ[ℂ] A) (hbij : Function.Bijective φ)
    {C : X →L[ℂ] X} (hC : (C : X →ₗ[ℂ] X).HasFiniteRange)
    {D : A} (hφ : IsFixedProductPreserving φ C D) :
    ∃ (α : ℂˣ) (Φ : (X →L[ℂ] X) ≃ₐ[ℂ] A),
      φ 1 = (α : ℂ) • (1 : A) ∧ ∀ T : X →L[ℂ] X, φ T = (α : ℂ) • Φ T := by
  obtain ⟨hunit, hcenter, Φ, hΦ⟩ := thm_two_two hinf φ hbij hC hφ
  have hcent_top : Algebra.IsCentral ℂ (⊤ : Subalgebra ℂ (X →L[ℂ] X)) :=
    Subalgebra.isCentral_of_finiteRankTwoSidedIdeal_le ⊤ (fun _ _ ↦ trivial)
  let Φ' : (⊤ : Subalgebra ℂ (X →L[ℂ] X)) ≃ₐ[ℂ] A := Subalgebra.topEquiv.trans Φ
  let φ' : (⊤ : Subalgebra ℂ (X →L[ℂ] X)) →ₗ[ℂ] A :=
    φ.comp Subalgebra.topEquiv.toLinearEquiv.toLinearMap
  have hΦ' : ∀ T : (⊤ : Subalgebra ℂ (X →L[ℂ] X)), φ' T = φ' 1 * Φ' T := fun T ↦ by
    simpa [φ', Φ'] using hΦ (T : X →L[ℂ] X)
  have hφ'1 : φ' 1 = φ 1 := by simp [φ']
  obtain ⟨α, h1, hT⟩ := map_one_eq_smul_and_eq_smul_of_isCentral (R := ↥(⊤ : Subalgebra ℂ _))
    (hφ'1 ▸ hunit) (hφ'1 ▸ hcenter) Φ' hΦ'
  refine ⟨α, Φ, hφ'1 ▸ h1, fun T ↦ ?_⟩
  simpa [φ', Φ'] using hT ⟨T, trivial⟩

/-- Explicit fixed-target sharpening of `thm_two_two_scalar`: in addition to `φ 1 = α • 1` and
`φ T = α • Φ T` for a nonzero unit scalar `α : ℂˣ` and algebra isomorphism
`Φ : (X →L[ℂ] X) ≃ₐ[ℂ] A`, one automatically has `D = (α : ℂ) • φ C`. -/
theorem thm_two_two_fixedTarget
    {X A : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    [Ring A] [Algebra ℂ A] [IsPrimeRing A]
    (hinf : ¬ FiniteDimensional ℂ X)
    (φ : (X →L[ℂ] X) →ₗ[ℂ] A) (hbij : Function.Bijective φ)
    {C : X →L[ℂ] X} (hC : (C : X →ₗ[ℂ] X).HasFiniteRange)
    {D : A} (hφ : IsFixedProductPreserving φ C D) :
    ∃ (α : ℂˣ) (Φ : (X →L[ℂ] X) ≃ₐ[ℂ] A),
      φ 1 = (α : ℂ) • (1 : A) ∧ (∀ T : X →L[ℂ] X, φ T = (α : ℂ) • Φ T) ∧
        D = (α : ℂ) • φ C := by
  obtain ⟨α, Φ, h1, hT⟩ := thm_two_two_scalar hinf φ hbij hC hφ
  refine ⟨α, Φ, h1, hT, ?_⟩
  have hD : φ 1 * φ C = D := hφ.apply (one_mul C)
  rw [← hD, h1, smul_mul_assoc, one_mul]

/-- **Eidelheit's theorem**: every `ℂ`-algebra isomorphism `Φ : (X →L[ℂ] X) ≃ₐ[ℂ] (Y →L[ℂ] Y)`
between the bounded endomorphism algebras of complex Banach spaces `X` and `Y` is spatially
implemented by a continuous linear equivalence `U : X ≃L[ℂ] Y`, i.e.,
`Φ T = U.toContinuousLinearMap ∘L T ∘L U.symm.toContinuousLinearMap` for all `T : X →L[ℂ] X`. -/
theorem eidelheit_algEquiv_eq_conj
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]
    (Φ : (X →L[ℂ] X) ≃ₐ[ℂ] (Y →L[ℂ] Y)) :
    ∃ U : X ≃L[ℂ] Y, ∀ T : X →L[ℂ] X,
      Φ T = U.toContinuousLinearMap ∘L T ∘L U.symm.toContinuousLinearMap := by
  rcases subsingleton_or_nontrivial X with hsubX | hntX
  · have hsubB : Subsingleton (Y →L[ℂ] Y) :=
      ⟨fun A B ↦ Φ.symm.injective (Subsingleton.elim _ _)⟩
    have hsubY : Subsingleton Y := ⟨fun y₁ y₂ ↦ by
      have hid0 : (1 : Y →L[ℂ] Y) = 0 := @Subsingleton.elim _ hsubB 1 0
      have hy₁ : y₁ = 0 := congrArg (fun T : Y →L[ℂ] Y ↦ T y₁) hid0
      have hy₂ : y₂ = 0 := congrArg (fun T : Y →L[ℂ] Y ↦ T y₂) hid0
      exact hy₁.trans hy₂.symm⟩
    let U : X ≃L[ℂ] Y :=
      { toFun := 0
        invFun := 0
        left_inv := fun _ ↦ Subsingleton.elim _ _
        right_inv := fun _ ↦ @Subsingleton.elim _ hsubY _ _
        map_add' := fun _ _ ↦ @Subsingleton.elim _ hsubY _ _
        map_smul' := fun _ _ ↦ @Subsingleton.elim _ hsubY _ _
        continuous_toFun := continuous_const
        continuous_invFun := continuous_const }
    exact ⟨U, fun _ ↦ @Subsingleton.elim _ hsubB _ _⟩
  · obtain ⟨x₀, hx₀⟩ := exists_ne (0 : X)
    obtain ⟨f₀, hf₀⟩ := SeparatingDual.exists_eq_one (R := ℂ) (x := x₀) hx₀
    let P₀ : X →L[ℂ] X := f₀.smulRight x₀
    have hP₀_ne : P₀ ≠ 0 := fun h ↦ hx₀ <| by
      have heval := congrArg (fun T : X →L[ℂ] X ↦ T x₀) h
      simpa [P₀, hf₀] using heval
    have hΦP₀_ne : Φ P₀ ≠ 0 := fun h ↦ hP₀_ne (Φ.injective (h.trans (map_zero Φ).symm))
    obtain ⟨y₀, hy₀⟩ := DFunLike.ne_iff.mp hΦP₀_ne
    let z₀ : Y := (Φ P₀) y₀
    have hz₀ : z₀ ≠ 0 := by simpa [z₀] using hy₀
    let Ulin : X →ₗ[ℂ] Y :=
      { toFun := fun x ↦ (Φ (f₀.smulRight x)) y₀
        map_add' := fun x₁ x₂ ↦ by
          have hadd : f₀.smulRight (x₁ + x₂) = f₀.smulRight x₁ + f₀.smulRight x₂ := by
            ext w
            simp [ContinuousLinearMap.smulRight_apply, smul_add]
          rw [hadd, map_add]
          rfl
        map_smul' := fun c x ↦ by
          have hsmul : f₀.smulRight (c • x) = c • f₀.smulRight x := by
            ext w
            simp only [ContinuousLinearMap.smulRight_apply, smul_apply]
            rw [smul_comm]
          rw [hsmul, map_smul Φ]
          simp }
    have hinter : ∀ (T : X →L[ℂ] X) (x : X), Ulin (T x) = (Φ T) (Ulin x) := by
      intro T x
      have hmul : T * f₀.smulRight x = f₀.smulRight (T x) := by
        ext w
        change T (f₀ w • x) = f₀ w • T x
        rw [map_smul]
      change (Φ (f₀.smulRight (T x))) y₀ = (Φ T) ((Φ (f₀.smulRight x)) y₀)
      rw [← hmul, map_mul]
      rfl
    have hUlin_x₀ : Ulin x₀ = z₀ := rfl
    have hinj0 : ∀ x : X, Ulin x = 0 → x = 0 := fun x hx ↦ by_contra fun hx_ne ↦ by
      obtain ⟨fx, hfx⟩ := SeparatingDual.exists_eq_one (R := ℂ) (x := x) hx_ne
      let Tx : X →L[ℂ] X := fx.smulRight x₀
      have hTx : Tx x = x₀ := by
        change fx x • x₀ = x₀
        rw [hfx, one_smul]
      have heq : z₀ = (Φ Tx) (Ulin x) := by
        rw [← hUlin_x₀, ← hTx, hinter Tx x]
      rw [hx, map_zero] at heq
      exact hz₀ heq
    have hinj : Function.Injective Ulin := fun x₁ x₂ h ↦
      sub_eq_zero.mp (hinj0 (x₁ - x₂) (by rw [map_sub, h, sub_self]))
    obtain ⟨g₀, hg₀⟩ := SeparatingDual.exists_eq_one (R := ℂ) (x := z₀) hz₀
    have hsurj : Function.Surjective Ulin := fun y ↦ by
      let S : Y →L[ℂ] Y := g₀.smulRight y
      refine ⟨(Φ.symm S) x₀, ?_⟩
      rw [hinter (Φ.symm S) x₀, Φ.apply_symm_apply, hUlin_x₀]
      change g₀ z₀ • y = y
      rw [hg₀, one_smul]
    have hgraph : ∀ (u : ℕ → X) (x : X) (y : Y),
        Filter.Tendsto u Filter.atTop (nhds x) →
        Filter.Tendsto (Ulin ∘ u) Filter.atTop (nhds y) → y = Ulin x := by
      intro u x y hux hUy
      by_contra hne
      obtain ⟨g, hg⟩ :=
        SeparatingDual.exists_eq_one (R := ℂ) (x := y - Ulin x) (sub_ne_zero.mpr hne)
      let S : Y →L[ℂ] Y := g.smulRight z₀
      let T : X →L[ℂ] X := Φ.symm S
      have hTw : ∀ w : X, f₀ (T w) = g (Ulin w) := fun w ↦ by
        have hUw : Ulin (T w) = Ulin (g (Ulin w) • x₀) := by
          rw [hinter T w, map_smul, Φ.apply_symm_apply, hUlin_x₀]
          rfl
        have hTw_eq : T w = g (Ulin w) • x₀ := hinj hUw
        rw [hTw_eq, map_smul, hf₀, smul_eq_mul, mul_one]
      have h1 : Filter.Tendsto (fun n ↦ g (Ulin (u n))) Filter.atTop (nhds (g y)) :=
        (g.continuous.tendsto y).comp hUy
      have h2 : Filter.Tendsto (fun n ↦ g (Ulin (u n))) Filter.atTop (nhds (g (Ulin x))) := by
        simp_rw [← hTw]
        exact (hTw x) ▸ ((f₀.comp T).continuous.tendsto x).comp hux
      have hgeq : g y = g (Ulin x) := tendsto_nhds_unique h1 h2
      have hsub : g (y - Ulin x) = 0 := by rw [map_sub, hgeq, sub_self]
      exact one_ne_zero (hg.symm.trans hsub)
    let U₀ : X →L[ℂ] Y := ContinuousLinearMap.ofSeqClosedGraph hgraph
    have hker : LinearMap.ker (U₀ : X →ₗ[ℂ] Y) = ⊥ := LinearMap.ker_eq_bot.mpr hinj
    have hrange : LinearMap.range (U₀ : X →ₗ[ℂ] Y) = ⊤ := LinearMap.range_eq_top.mpr hsurj
    let U : X ≃L[ℂ] Y := ContinuousLinearEquiv.ofBijective U₀ hker hrange
    refine ⟨U, fun T ↦ ContinuousLinearMap.ext fun y ↦ ?_⟩
    change (Φ T) y = U (T (U.symm y))
    have hy : y = U (U.symm y) := (U.apply_symm_apply y).symm
    conv_lhs => rw [hy]
    have hU : ∀ w : X, U w = Ulin w := fun w ↦ by
      simp [U, U₀, ContinuousLinearEquiv.coeFn_ofBijective,
        ContinuousLinearMap.coeFn_ofSeqClosedGraph]
    rw [hU (U.symm y), hU (T (U.symm y)), hinter T (U.symm y)]

/-- Eidelheit spatial classification of bijective `ℂ`-linear fixed-product preservers at a
finite-rank operator `φ : (X →L[ℂ] X) →ₗ[ℂ] (Y →L[ℂ] Y)` between infinite-dimensional complex
Banach spaces `X` and `Y` (including `X = Y` and Hilbert spaces `H₁, H₂`): there exist `α : ℂˣ`
and `U : X ≃L[ℂ] Y` with `φ 1 = (α : ℂ) • 1`, `φ T = (α : ℂ) • (U ∘L T ∘L U⁻¹)`, and
`D = (α : ℂ) • φ C`. -/
theorem thm_two_two_eidelheit
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]
    (hinf : ¬ FiniteDimensional ℂ X)
    (φ : (X →L[ℂ] X) →ₗ[ℂ] (Y →L[ℂ] Y)) (hbij : Function.Bijective φ)
    {C : X →L[ℂ] X} (hC : (C : X →ₗ[ℂ] X).HasFiniteRange)
    {D : Y →L[ℂ] Y} (hφ : IsFixedProductPreserving φ C D) :
    ∃ (α : ℂˣ) (U : X ≃L[ℂ] Y),
      φ 1 = (α : ℂ) • (1 : Y →L[ℂ] Y) ∧
      (∀ T : X →L[ℂ] X,
        φ T = (α : ℂ) • (U.toContinuousLinearMap ∘L T ∘L U.symm.toContinuousLinearMap)) ∧
      D = (α : ℂ) • φ C := by
  have hntX : Nontrivial X := not_subsingleton_iff_nontrivial.mp fun _ ↦ hinf inferInstance
  have hne10 : (1 : X →L[ℂ] X) ≠ 0 := one_ne_zero
  have hφ10 : φ 1 ≠ 0 := fun h ↦ hne10 (hbij.injective (h.trans (map_zero φ).symm))
  have hntB : Nontrivial (Y →L[ℂ] Y) := ⟨⟨φ 1, 0, hφ10⟩⟩
  have hntY : Nontrivial Y := by
    by_contra hsubY
    rw [not_nontrivial_iff_subsingleton] at hsubY
    exact (not_subsingleton (Y →L[ℂ] Y)) inferInstance
  have _ : IsPrimeRing (Y →L[ℂ] Y) := ContinuousLinearMap.instIsPrimeRing ℂ Y
  obtain ⟨α, Φ, h1, hT, hD⟩ := thm_two_two_fixedTarget hinf φ hbij hC hφ
  obtain ⟨U, hU⟩ := eidelheit_algEquiv_eq_conj Φ
  refine ⟨α, U, h1, fun T ↦ ?_, hD⟩
  rw [hT T, hU T]

/-- Subalgebra classification of bijective `ℂ`-linear fixed-product preservers at a finite-rank
operator on any unital subalgebra `S ≤ (X →L[ℂ] X)` containing `finiteRankTwoSidedIdeal ℂ X`
over an infinite-dimensional complex Banach space `X` (repaired with `hinf`). -/
@[nolint unusedArguments]
theorem cor_two_three
    {X A : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    [Ring A] [Algebra ℂ A] [IsPrimeRing A]
    (hinf : ¬ FiniteDimensional ℂ X)
    (S : Subalgebra ℂ (X →L[ℂ] X))
    (hS : (ContinuousLinearMap.finiteRankTwoSidedIdeal ℂ X : Set (X →L[ℂ] X)) ⊆
      (S : Set (X →L[ℂ] X)))
    (φ : S →ₗ[ℂ] A) (hbij : Function.Bijective φ)
    {C : S} (hC : ((C : X →L[ℂ] X) : X →ₗ[ℂ] X).HasFiniteRange)
    {D : A} (hφ : IsFixedProductPreserving φ C D) :
    IsUnit (φ 1) ∧ φ 1 ∈ Set.center A ∧
      ∃ (α : ℂˣ) (Φ : S ≃ₐ[ℂ] A),
        φ 1 = (α : ℂ) • (1 : A) ∧ ∀ T : S, φ T = (α : ℂ) • Φ T := by
  have hnt : Nontrivial X := not_subsingleton_iff_nontrivial.mp fun hsub ↦ hinf inferInstance
  have hzero : IsZeroProductPreserving φ :=
    prop_two_one_subalgebra hinf S hS φ.toAddMonoidHom hC hφ
  obtain ⟨I, hI_ne, hI_idem⟩ := S.exists_twoSidedIdeal_idempotent_of_finiteRank_le hS
  obtain ⟨hunit, hcenter, Φ, hΦ⟩ :=
    φ.isUnit_map_one_and_mem_center_and_algEquiv_of_isZeroProductPreserving
      I hI_ne hI_idem hbij hzero
  have hcent : Algebra.IsCentral ℂ S := S.isCentral_of_finiteRankTwoSidedIdeal_le hS
  obtain ⟨α, h1, hT⟩ := map_one_eq_smul_and_eq_smul_of_isCentral hunit hcenter Φ hΦ
  exact ⟨hunit, hcenter, α, Φ, h1, hT⟩

end StructureTheorems

section ErrataAndWitnesses

private noncomputable def fin2TransposeOp
    (T : (Fin 2 → ℂ) →L[ℂ] (Fin 2 → ℂ)) : (Fin 2 → ℂ) →L[ℂ] (Fin 2 → ℂ) :=
  LinearMap.toContinuousLinearMap
    ({ toFun := fun x i ↦ ∑ j : Fin 2, T (Pi.single i 1) j * x j
       map_add' := fun x y ↦ by
         ext i
         simp [mul_add, Finset.sum_add_distrib]
       map_smul' := fun c x ↦ by
         ext i
         simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul]
         rw [Finset.mul_sum]
         refine Finset.sum_congr rfl fun j _ ↦ ?_
         rw [mul_left_comm] } : (Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ))

private lemma fin2TransposeOp_apply
    (T : (Fin 2 → ℂ) →L[ℂ] (Fin 2 → ℂ)) (x : Fin 2 → ℂ) (i : Fin 2) :
    fin2TransposeOp T x i = ∑ j : Fin 2, T (Pi.single i 1) j * x j := rfl

private lemma fin2_vec_decomp (x : Fin 2 → ℂ) : x = ∑ j : Fin 2, x j • Pi.single j 1 := by
  ext m
  fin_cases m <;> simp [Fin.sum_univ_two]

private lemma fin2TransposeOp_involutive (T : (Fin 2 → ℂ) →L[ℂ] (Fin 2 → ℂ)) :
    fin2TransposeOp (fin2TransposeOp T) = T := by
  ext x i
  rw [fin2TransposeOp_apply]
  have hsingle : ∀ j : Fin 2, fin2TransposeOp T (Pi.single i 1) j = T (Pi.single j 1) i := by
    intro j
    rw [fin2TransposeOp_apply]
    simp [Pi.single_apply]
  simp_rw [hsingle]
  conv_rhs => rw [fin2_vec_decomp x]
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

private lemma fin2TransposeOp_one : fin2TransposeOp 1 = 1 := by
  ext x i
  rw [fin2TransposeOp_apply]
  simp [Pi.single_apply]

private lemma fin2TransposeOp_mul (S T : (Fin 2 → ℂ) →L[ℂ] (Fin 2 → ℂ)) :
    fin2TransposeOp (S * T) = fin2TransposeOp T * fin2TransposeOp S := by
  ext x i
  simp only [fin2TransposeOp_apply, mul_apply_eq_comp]
  have hT : S (T (Pi.single i 1)) = ∑ k : Fin 2, T (Pi.single i 1) k • S (Pi.single k 1) := by
    conv_lhs => rw [fin2_vec_decomp (T (Pi.single i 1))]
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ map_smul S _ _
  simp only [hT, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mul_assoc, mul_left_comm]

private lemma fin2_mul_eq_one_comm (P Q : (Fin 2 → ℂ) →L[ℂ] (Fin 2 → ℂ))
    (hPQ : P * Q = 1) : Q * P = 1 := by
  have hsurj : Function.Surjective (P : (Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ)) := fun y ↦
    ⟨Q y, DFunLike.congr_fun hPQ y⟩
  have hinj : Function.Injective (P : (Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ)) :=
    LinearMap.injective_iff_surjective.mpr hsurj
  exact ContinuousLinearMap.ext fun x ↦ hinj <| by
    change P ((Q * P) x) = P x
    rw [mul_apply_eq_comp, ← mul_apply_eq_comp P Q, hPQ, one_apply_eq_self]

/-- Finite-dimensional counterexample showing that infinite dimensionality is indispensable in the
subalgebra fixed-product preserver classification: on `X = Fin 2 → ℂ`, `S = ⊤`, `A = X →L[ℂ] X`,
and `C = D = 1`, the `ℂ`-linear transpose map satisfies every other hypothesis (including
`IsPrimeRing A`, finite-rank ideal containment, bijectivity, and `IsFixedProductPreserving` at
`C = D = 1`), yet is an anti-homomorphism and cannot factor as `α • Φ` for any `α : ℂ` and
`Φ : S →ₐ[ℂ] A`. -/
theorem erratum_cor_two_three_finite_dim_counterexample :
    let X := Fin 2 → ℂ
    let S : Subalgebra ℂ (X →L[ℂ] X) := ⊤
    let A := X →L[ℂ] X
    IsPrimeRing A ∧
      (ContinuousLinearMap.finiteRankTwoSidedIdeal ℂ X : Set (X →L[ℂ] X)) ⊆
        (S : Set (X →L[ℂ] X)) ∧
      ∃ φ : S →ₗ[ℂ] A,
        Function.Bijective φ ∧
        (((1 : S) : X →L[ℂ] X) : X →ₗ[ℂ] X).HasFiniteRange ∧
        IsFixedProductPreserving φ (1 : S) (1 : A) ∧
        ¬ ∃ (α : ℂ) (Φ : S →ₐ[ℂ] A), ∀ T : S, φ T = α • Φ T := by
  intro X S A
  let e : S ≃ₐ[ℂ] A := Subalgebra.topEquiv
  let transp : A →ₗ[ℂ] A :=
    { toFun := fin2TransposeOp
      map_add' := fun U V ↦ by
        ext x i
        simp [fin2TransposeOp_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := fun c U ↦ by
        ext x i
        simp only [RingHom.id_apply, smul_apply, Pi.smul_apply, smul_eq_mul, fin2TransposeOp_apply]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [mul_assoc] }
  let φ : S →ₗ[ℂ] A := transp.comp e.toLinearEquiv.toLinearMap
  have htransp_bij : Function.Bijective transp :=
    Function.Involutive.bijective fin2TransposeOp_involutive
  have hbij : Function.Bijective φ := htransp_bij.comp e.bijective
  have hC_fin : (((1 : S) : X →L[ℂ] X) : X →ₗ[ℂ] X).HasFiniteRange :=
    ContinuousLinearMap.mem_finiteRankTwoSidedIdeal_iff.mp
      (ContinuousLinearMap.one_mem_finiteRankTwoSidedIdeal_iff.mpr inferInstance)
  have hfp : IsFixedProductPreserving φ (1 : S) (1 : A) := fun P Q hPQ ↦ by
    have hPQ' : (P : A) * (Q : A) = 1 := by
      simpa [Subalgebra.coe_mul, Subalgebra.coe_one] using congrArg Subtype.val hPQ
    have hQP' : (Q : A) * (P : A) = 1 := fin2_mul_eq_one_comm (P : A) (Q : A) hPQ'
    change fin2TransposeOp (P : A) * fin2TransposeOp (Q : A) = 1
    rw [← fin2TransposeOp_mul (Q : A) (P : A), hQP', fin2TransposeOp_one]
  refine ⟨inferInstance, fun _ _ ↦ trivial, φ, hbij, hC_fin, hfp, ?_⟩
  rintro ⟨α, Φ, hΦ⟩
  have h1 : φ 1 = α • (1 : A) := by
    simpa only [map_one] using hΦ 1
  have hφ1 : φ 1 = (1 : A) := by
    change fin2TransposeOp 1 = 1
    exact fin2TransposeOp_one
  have hα : α = 1 := by
    have h1' : (1 : (Fin 2 → ℂ) →L[ℂ] (Fin 2 → ℂ)) = α • 1 := hφ1.symm.trans h1
    have heval := congrArg (fun T : (Fin 2 → ℂ) →L[ℂ] (Fin 2 → ℂ) ↦ T (Pi.single 0 1) 0) h1'
    rw [one_apply_eq_self, smul_apply, one_apply_eq_self] at heval
    simp only [Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one] at heval
    exact heval.symm
  let E00A : (Fin 2 → ℂ) →L[ℂ] (Fin 2 → ℂ) :=
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ) 0).smulRight (Pi.single 0 1)
  let E01A : (Fin 2 → ℂ) →L[ℂ] (Fin 2 → ℂ) :=
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ) 1).smulRight (Pi.single 0 1)
  have hE00A : ∀ x : Fin 2 → ℂ, E00A x = x 0 • Pi.single 0 (1 : ℂ) := fun _ ↦ rfl
  have hE01A : ∀ x : Fin 2 → ℂ, E01A x = x 1 • Pi.single 0 (1 : ℂ) := fun _ ↦ rfl
  let E00 : S := ⟨E00A, trivial⟩
  let E01 : S := ⟨E01A, trivial⟩
  have hmul_eq : E00 * E01 = E01 := by
    apply Subtype.ext
    rw [Subalgebra.coe_mul]
    ext x i
    rw [mul_apply_eq_comp, hE01A, hE00A]
    simp [Pi.single_apply]
  have hcomm : φ (E00 * E01) = φ E00 * φ E01 := by
    rw [hΦ (E00 * E01), hΦ E00, hΦ E01, hα, one_smul, one_smul, one_smul, map_mul]
  rw [hmul_eq] at hcomm
  have hL : (φ E01) (Pi.single 0 1) 1 = 1 := by
    change (fin2TransposeOp E01A) (Pi.single 0 1) 1 = 1
    rw [fin2TransposeOp_apply]
    simp [hE01A, Pi.single_apply]
  have hR : (φ E00 * φ E01) (Pi.single 0 1) 1 = 0 := by
    rw [mul_apply_eq_comp]
    change (fin2TransposeOp E00A) ((fin2TransposeOp E01A) (Pi.single 0 1)) 1 = 0
    rw [fin2TransposeOp_apply]
    simp [hE00A]
  have heq := congrArg (fun T : A ↦ T (Pi.single 0 1) 1) hcomm
  rw [hL, hR] at heq
  exact one_ne_zero heq

private noncomputable def conjVecL2 (x : lp (fun _ : ℕ ↦ ℂ) 2) : lp (fun _ : ℕ ↦ ℂ) 2 :=
  ⟨fun n ↦ starRingEnd ℂ (x n), (lp.memℓp x).mono' fun n ↦ by simp⟩

private lemma conjVecL2_apply (x : lp (fun _ : ℕ ↦ ℂ) 2) (n : ℕ) :
    conjVecL2 x n = starRingEnd ℂ (x n) := rfl

private lemma conjVecL2_add (x y : lp (fun _ : ℕ ↦ ℂ) 2) :
    conjVecL2 (x + y) = conjVecL2 x + conjVecL2 y := by
  ext n
  simp [conjVecL2_apply]

private lemma conjVecL2_smul (c : ℂ) (x : lp (fun _ : ℕ ↦ ℂ) 2) :
    conjVecL2 (c • x) = starRingEnd ℂ c • conjVecL2 x := by
  ext n
  simp [conjVecL2_apply, lp.coeFn_smul]

private lemma conjVecL2_conjVecL2 (x : lp (fun _ : ℕ ↦ ℂ) 2) :
    conjVecL2 (conjVecL2 x) = x := by
  ext n
  simp [conjVecL2_apply]

private lemma norm_conjVecL2_le (x : lp (fun _ : ℕ ↦ ℂ) 2) : ‖conjVecL2 x‖ ≤ ‖x‖ :=
  lp.norm_mono (by norm_num) fun n ↦ by simp [conjVecL2_apply]

private lemma continuous_conjVecL2 : Continuous conjVecL2 :=
  Metric.continuous_iff.mpr fun x ε hε ↦ ⟨ε, hε, fun y hy ↦ by
    rw [dist_eq_norm] at hy ⊢
    have hsub : conjVecL2 y - conjVecL2 x = conjVecL2 (y - x) := by
      ext n
      simp [conjVecL2_apply]
    rw [hsub]
    exact (norm_conjVecL2_le (y - x)).trans_lt hy⟩

private noncomputable def conjOpL2
    (T : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) :
    lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
  { toLinearMap :=
      { toFun := fun x ↦ conjVecL2 (T (conjVecL2 x))
        map_add' := fun x y ↦ by rw [conjVecL2_add, map_add, conjVecL2_add]
        map_smul' := fun c x ↦ by
          simp only [RingHom.id_apply, conjVecL2_smul, map_smul]
          simp }
    cont := (continuous_conjVecL2.comp T.continuous).comp continuous_conjVecL2 }

private lemma conjOpL2_apply
    (T : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) (x : lp (fun _ : ℕ ↦ ℂ) 2) :
    conjOpL2 T x = conjVecL2 (T (conjVecL2 x)) := rfl

private lemma conjOpL2_involutive
    (T : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) :
    conjOpL2 (conjOpL2 T) = T := by
  ext x n
  simp [conjOpL2_apply, conjVecL2_conjVecL2]

private lemma conjOpL2_mul
    (S T : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) :
    conjOpL2 (S * T) = conjOpL2 S * conjOpL2 T := by
  ext x n
  simp [conjOpL2_apply, mul_apply_eq_comp, conjVecL2_conjVecL2]

private lemma conjOpL2_one :
    conjOpL2 (1 : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) = 1 := by
  ext x n
  simp [conjOpL2_apply, conjVecL2_conjVecL2]

/-- Additive Hilbert-space counterexample refuting the unguarded claim that every bijective
additive fixed-product preserver at a finite-rank operator between infinite-dimensional complex
Hilbert spaces has the form `α • (U * T * U⁻¹)`: on `H = lp (fun _ : ℕ ↦ ℂ) 2`, entrywise
conjugation `T ↦ conjVecL2 ∘ T ∘ conjVecL2` is a bijective additive ring automorphism preserving
products at a nonzero rank-one operator `C`, yet takes `I • 1` to `(-I) • 1` and thus cannot
equal `T ↦ α • (U * T * ↑U⁻¹)` for any `α : ℂ` and `U : (H →L[ℂ] H)ˣ`. -/
theorem erratum_hilbert_additive_conj_counterexample :
    let H := lp (fun _ : ℕ ↦ ℂ) 2
    ∃ (φ : (H →L[ℂ] H) →+ (H →L[ℂ] H)) (C D : H →L[ℂ] H),
      ¬ FiniteDimensional ℂ H ∧
      Function.Bijective φ ∧
      C ≠ 0 ∧ (C : H →ₗ[ℂ] H).HasFiniteRange ∧
      IsFixedProductPreserving φ C D ∧
      ¬ ∃ (α : ℂ) (U : (H →L[ℂ] H)ˣ),
        ∀ T : H →L[ℂ] H, φ T = α • ((U : H →L[ℂ] H) * T * ↑U⁻¹) := by
  intro H
  let φ : (H →L[ℂ] H) →+ (H →L[ℂ] H) :=
    { toFun := conjOpL2
      map_zero' := by ext x n; simp [conjOpL2_apply, conjVecL2_apply]
      map_add' := fun S T ↦ by ext x n; simp [conjOpL2_apply, conjVecL2_apply] }
  let e0 : lp (fun _ : ℕ ↦ ℂ) 2 := lp.single 2 0 (1 : ℂ)
  have he0_ne : e0 ≠ 0 := fun h ↦ by
    have heval := congrArg (fun f : lp (fun _ : ℕ ↦ ℂ) 2 ↦ f 0) h
    simp [e0] at heval
  obtain ⟨f0, hf0⟩ := SeparatingDual.exists_eq_one (R := ℂ) (x := e0) he0_ne
  let C : H →L[ℂ] H := f0.smulRight e0
  have hC_ne : C ≠ 0 := fun h ↦ he0_ne <| by
    have heval := congrArg (fun T : H →L[ℂ] H ↦ T e0) h
    simpa [C, hf0] using heval
  have hC_fin : (C : H →ₗ[ℂ] H).HasFiniteRange :=
    ContinuousLinearMap.hasFiniteRange_smulRight f0 e0
  have hbij : Function.Bijective φ := Function.Involutive.bijective conjOpL2_involutive
  have hfp : IsFixedProductPreserving φ C (φ C) := fun A B hAB ↦ by
    change conjOpL2 A * conjOpL2 B = conjOpL2 C
    rw [← conjOpL2_mul, hAB]
  refine ⟨φ, C, φ C, lp.not_finiteDimensional_l2_nat_complex, hbij, hC_ne, hC_fin, hfp, ?_⟩
  rintro ⟨α, U, hU⟩
  have h1 : (1 : H →L[ℂ] H) = α • (1 : H →L[ℂ] H) := by
    have h := hU 1
    have hφ1 : φ 1 = 1 := conjOpL2_one
    simpa [hφ1] using h
  have hα : α = 1 := by
    have heval := congrArg (fun T : H →L[ℂ] H ↦ T e0 0) h1
    rw [one_apply_eq_self, smul_apply, one_apply_eq_self, lp.coeFn_smul] at heval
    simp [e0, lp.coeFn_single] at heval
    exact heval.symm
  have hI : φ (Complex.I • (1 : H →L[ℂ] H)) = (-Complex.I) • (1 : H →L[ℂ] H) := by
    ext x n
    dsimp only [H] at x ⊢
    change conjVecL2 (((Complex.I • (1 : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2))
      (conjVecL2 x))) n = ((-Complex.I) • (1 : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ]
      lp (fun _ : ℕ ↦ ℂ) 2)) x n
    rw [smul_apply, one_apply_eq_self, conjVecL2_smul, conjVecL2_conjVecL2,
      smul_apply, one_apply_eq_self]
    simp [lp.coeFn_smul]
  have hI_rhs := hU (Complex.I • (1 : H →L[ℂ] H))
  have hconj_I : (U : H →L[ℂ] H) * (Complex.I • (1 : H →L[ℂ] H)) * ↑U⁻¹ =
      Complex.I • (1 : H →L[ℂ] H) := by
    ext x
    simp only [mul_apply_eq_comp, smul_apply, one_apply_eq_self, map_smul]
    rw [← mul_apply_eq_comp (U : H →L[ℂ] H) ↑U⁻¹ x, Units.mul_inv, one_apply_eq_self]
  rw [hI, hα, one_smul, hconj_I] at hI_rhs
  have heval := congrArg (fun T : H →L[ℂ] H ↦ T e0 0) hI_rhs
  rw [smul_apply, smul_apply, one_apply_eq_self, lp.coeFn_smul, lp.coeFn_smul] at heval
  have heval' : (-Complex.I) = Complex.I := by
    simpa only [e0, Pi.smul_apply, lp.coeFn_single, Pi.single_eq_same, smul_eq_mul, mul_one]
      using heval
  have h2I : (2 : ℂ) * Complex.I = 0 := by
    calc
      (2 : ℂ) * Complex.I = Complex.I - (-Complex.I) := by ring
      _ = 0 := sub_eq_zero.mpr heval'.symm
  exact (mul_ne_zero (by norm_num) Complex.I_ne_zero) h2I

private noncomputable def coord0L2 : StrongDual ℂ (lp (fun _ : ℕ ↦ ℂ) 2) :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ x 0
      map_add' := fun x y ↦ by simp
      map_smul' := fun c x ↦ by simp [lp.coeFn_smul] }
    1
    (fun x ↦ by
      rw [one_mul]
      exact lp.norm_apply_le_norm (by norm_num) x 0)

private lemma coord0L2_apply (x : lp (fun _ : ℕ ↦ ℂ) 2) : coord0L2 x = x 0 := rfl

private noncomputable def l2RankOneProj :
    lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
  coord0L2.smulRight (lp.single 2 0 (1 : ℂ))

private lemma l2RankOneProj_ne_zero : l2RankOneProj ≠ 0 := fun h ↦ by
  have heval := congrArg (fun T : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 ↦
    T (lp.single 2 0 (1 : ℂ)) 0) h
  simp [l2RankOneProj, coord0L2_apply] at heval

private lemma l2RankOneProj_mem_ideal :
    l2RankOneProj ∈ ContinuousLinearMap.finiteRankTwoSidedIdeal ℂ (lp (fun _ : ℕ ↦ ℂ) 2) :=
  ContinuousLinearMap.smulRight_mem_finiteRankTwoSidedIdeal coord0L2 (lp.single 2 0 (1 : ℂ))

private lemma two_smul_id_bijective {R : Type*} [Ring R] [Algebra ℂ R] :
    Function.Bijective ((2 : ℂ) • (LinearMap.id : R →ₗ[ℂ] R)) :=
  ⟨fun U V h ↦ by
    simpa [smul_smul] using congrArg ((2 : ℂ)⁻¹ • ·) h,
    fun V ↦ ⟨(2 : ℂ)⁻¹ • V, by simp [smul_smul]⟩⟩

private lemma two_smul_id_fixedProduct {R : Type*} [Ring R] [Algebra ℂ R] (C : R) :
    IsFixedProductPreserving ((2 : ℂ) • (LinearMap.id : R →ₗ[ℂ] R)) C ((4 : ℂ) • C) :=
  fun A B hAB ↦ by
    simp only [LinearMap.smul_apply, LinearMap.id_apply, smul_mul_assoc, mul_smul_comm, hAB,
      smul_smul]
    norm_num

private lemma l2NatComplex_fullAlg_witness :
    let H := lp (fun _ : ℕ ↦ ℂ) 2
    ∃ (φ : (H →L[ℂ] H) →ₗ[ℂ] (H →L[ℂ] H)) (C D : H →L[ℂ] H),
      Function.Bijective φ ∧
      C ≠ 0 ∧ (C : H →ₗ[ℂ] H).HasFiniteRange ∧
      IsFixedProductPreserving φ C D ∧ φ 1 ≠ 1 ∧
      IsUnit (φ 1) ∧ φ 1 ∈ Set.center (H →L[ℂ] H) ∧
      ∃ (α : ℂˣ) (Φ : (H →L[ℂ] H) ≃ₐ[ℂ] (H →L[ℂ] H)) (U : H ≃L[ℂ] H),
        φ 1 = (α : ℂ) • (1 : H →L[ℂ] H) ∧ (∀ T : H →L[ℂ] H, φ T = (α : ℂ) • Φ T) ∧
        (∀ T : H →L[ℂ] H,
          φ T = (α : ℂ) • (U.toContinuousLinearMap ∘L T ∘L U.symm.toContinuousLinearMap)) ∧
        D = (α : ℂ) • φ C := by
  intro H
  have hnt : Nontrivial (lp (fun _ : ℕ ↦ ℂ) 2) := ⟨⟨lp.single 2 0 (1 : ℂ), 0, fun h ↦ by
    have heval := congrArg (fun f : lp (fun _ : ℕ ↦ ℂ) 2 ↦ f 0) h
    simp at heval⟩⟩
  let φ : (H →L[ℂ] H) →ₗ[ℂ] (H →L[ℂ] H) := (2 : ℂ) • LinearMap.id
  have hbij : Function.Bijective φ := two_smul_id_bijective
  have hC_fin : (l2RankOneProj : H →ₗ[ℂ] H).HasFiniteRange :=
    ContinuousLinearMap.mem_finiteRankTwoSidedIdeal_iff.mp l2RankOneProj_mem_ideal
  have hfp : IsFixedProductPreserving φ l2RankOneProj ((4 : ℂ) • l2RankOneProj) :=
    two_smul_id_fixedProduct l2RankOneProj
  have hφ1_ne : φ 1 ≠ 1 := fun h ↦ by
    have heval := congrArg (fun T : H →L[ℂ] H ↦ T (lp.single 2 0 (1 : ℂ)) 0) h
    simp only [φ, LinearMap.smul_apply, LinearMap.id_apply, smul_apply, one_apply_eq_self] at heval
    rw [lp.coeFn_smul] at heval
    simp [lp.coeFn_single] at heval
  have hprime : IsPrimeRing (H →L[ℂ] H) := ContinuousLinearMap.instIsPrimeRing ℂ H
  obtain ⟨hunit, hcenter, -⟩ :=
    thm_two_two lp.not_finiteDimensional_l2_nat_complex φ hbij hC_fin hfp
  obtain ⟨α, Φ, h1, hT, hD⟩ :=
    thm_two_two_fixedTarget lp.not_finiteDimensional_l2_nat_complex φ hbij hC_fin hfp
  obtain ⟨β, U, h1', hU, hD'⟩ :=
    thm_two_two_eidelheit lp.not_finiteDimensional_l2_nat_complex φ hbij hC_fin hfp
  have hβα : (β : ℂ) = (α : ℂ) := by
    have hsmul : (β : ℂ) • (1 : H →L[ℂ] H) = (α : ℂ) • (1 : H →L[ℂ] H) := h1'.symm.trans h1
    have heval := congrArg (fun T : H →L[ℂ] H ↦ T (lp.single 2 0 (1 : ℂ)) 0) hsmul
    simp only [smul_apply, one_apply_eq_self] at heval
    rw [lp.coeFn_smul, lp.coeFn_smul] at heval
    simp only [Pi.smul_apply, lp.coeFn_single, Pi.single_eq_same, smul_eq_mul, mul_one] at heval
    exact heval
  exact ⟨φ, l2RankOneProj, (4 : ℂ) • l2RankOneProj, hbij, l2RankOneProj_ne_zero, hC_fin, hfp,
    hφ1_ne, hunit, hcenter, α, Φ, U, h1, hT, fun T ↦ hβα ▸ hU T, hD⟩

private lemma section2_properSubalgebra_from_ideal
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    (hinf : ¬ FiniteDimensional ℂ X)
    (S : Subalgebra ℂ (X →L[ℂ] X)) (hS_ne_top : S ≠ ⊤)
    (hS_sub : (ContinuousLinearMap.finiteRankTwoSidedIdeal ℂ X : Set (X →L[ℂ] X)) ⊆
      (S : Set (X →L[ℂ] X)))
    (hS_prime : IsPrimeRing S)
    (C₀ : X →L[ℂ] X) (hC₀_ne : C₀ ≠ 0)
    (hC₀_ideal : C₀ ∈ ContinuousLinearMap.finiteRankTwoSidedIdeal ℂ X)
    (h2_ne_one : (2 : ℂ) • (1 : S) ≠ 1) :
    ∃ (S : Subalgebra ℂ (X →L[ℂ] X)) (φ : S →ₗ[ℂ] S) (C D : S),
      S ≠ ⊤ ∧
      (ContinuousLinearMap.finiteRankTwoSidedIdeal ℂ X : Set (X →L[ℂ] X)) ⊆
        (S : Set (X →L[ℂ] X)) ∧
      IsPrimeRing S ∧ Function.Bijective φ ∧
      C ≠ 0 ∧ ((C : X →L[ℂ] X) : X →ₗ[ℂ] X).HasFiniteRange ∧
      IsFixedProductPreserving φ C D ∧ φ 1 ≠ 1 ∧
      IsUnit (φ 1) ∧ φ 1 ∈ Set.center S ∧
      ∃ (α : ℂˣ) (Φ : S ≃ₐ[ℂ] S),
        φ 1 = (α : ℂ) • (1 : S) ∧ ∀ T : S, φ T = (α : ℂ) • Φ T := by
  let C : S := ⟨C₀, hS_sub hC₀_ideal⟩
  have hC_ne : C ≠ 0 := fun h ↦ hC₀_ne (congrArg Subtype.val h)
  have hC_fin : ((C : X →L[ℂ] X) : X →ₗ[ℂ] X).HasFiniteRange :=
    ContinuousLinearMap.mem_finiteRankTwoSidedIdeal_iff.mp hC₀_ideal
  let φ : S →ₗ[ℂ] S := (2 : ℂ) • LinearMap.id
  have hbij : Function.Bijective φ := two_smul_id_bijective
  have hfp : IsFixedProductPreserving φ C ((4 : ℂ) • C) := two_smul_id_fixedProduct C
  have hφ1_ne : φ 1 ≠ 1 := by simpa [φ] using h2_ne_one
  have hprime : IsPrimeRing S := hS_prime
  obtain ⟨hunit, hcenter, α, Φ, h1, hT⟩ :=
    cor_two_three hinf S hS_sub φ hbij hC_fin hfp
  exact ⟨S, φ, C, (4 : ℂ) • C, hS_ne_top, hS_sub, hS_prime, hbij, hC_ne, hC_fin, hfp, hφ1_ne,
    hunit, hcenter, α, Φ, h1, hT⟩

private lemma l2NatComplex_properAlg_witness :
    let H := lp (fun _ : ℕ ↦ ℂ) 2
    ∃ (S : Subalgebra ℂ (H →L[ℂ] H)) (φ : S →ₗ[ℂ] S) (C D : S),
      S ≠ ⊤ ∧
      (ContinuousLinearMap.finiteRankTwoSidedIdeal ℂ H : Set (H →L[ℂ] H)) ⊆
        (S : Set (H →L[ℂ] H)) ∧
      IsPrimeRing S ∧ Function.Bijective φ ∧
      C ≠ 0 ∧ ((C : H →L[ℂ] H) : H →ₗ[ℂ] H).HasFiniteRange ∧
      IsFixedProductPreserving φ C D ∧ φ 1 ≠ 1 ∧
      IsUnit (φ 1) ∧ φ 1 ∈ Set.center S ∧
      ∃ (α : ℂˣ) (Φ : S ≃ₐ[ℂ] S),
        φ 1 = (α : ℂ) • (1 : S) ∧ ∀ T : S, φ T = (α : ℂ) • Φ T := by
  intro H
  obtain ⟨S, hS_ne_top, hS_sub, hS_prime, -, -⟩ :=
    ContinuousLinearMap.l2NatComplex_properSubalgebra_witness
  have h2_ne_one : (2 : ℂ) • (1 : S) ≠ 1 := fun h ↦ by
    have heval := congrArg (fun T : S ↦ (T : H →L[ℂ] H) (lp.single 2 0 (1 : ℂ)) 0) h
    simp only [SetLike.val_smul, OneMemClass.coe_one, smul_apply, one_apply_eq_self] at heval
    rw [lp.coeFn_smul] at heval
    simp [lp.coeFn_single] at heval
  exact section2_properSubalgebra_from_ideal lp.not_finiteDimensional_l2_nat_complex S
    hS_ne_top hS_sub hS_prime l2RankOneProj l2RankOneProj_ne_zero l2RankOneProj_mem_ideal
    h2_ne_one

/-- Intended-domain joint witness on `H = lp (fun _ : ℕ ↦ ℂ) 2` simultaneously instantiating all
hypotheses and conclusions of the full-algebra classification (`thm_two_two`,
`thm_two_two_fixedTarget`, `thm_two_two_eidelheit`) and the repaired proper-subalgebra
classification (`S ≠ ⊤`, `cor_two_three`) at nonzero rank-one operators `C ≠ 0` with
`φ 1 ≠ 1`. -/
theorem l2NatComplex_section2_joint_witness :
    let H := lp (fun _ : ℕ ↦ ℂ) 2
    ¬ FiniteDimensional ℂ H ∧
      (∃ (φ : (H →L[ℂ] H) →ₗ[ℂ] (H →L[ℂ] H)) (C D : H →L[ℂ] H),
        Function.Bijective φ ∧ C ≠ 0 ∧ (C : H →ₗ[ℂ] H).HasFiniteRange ∧
        IsFixedProductPreserving φ C D ∧ φ 1 ≠ 1 ∧
        IsUnit (φ 1) ∧ φ 1 ∈ Set.center (H →L[ℂ] H) ∧
        ∃ (α : ℂˣ) (Φ : (H →L[ℂ] H) ≃ₐ[ℂ] (H →L[ℂ] H)) (U : H ≃L[ℂ] H),
          φ 1 = (α : ℂ) • (1 : H →L[ℂ] H) ∧ (∀ T : H →L[ℂ] H, φ T = (α : ℂ) • Φ T) ∧
          (∀ T : H →L[ℂ] H,
            φ T = (α : ℂ) • (U.toContinuousLinearMap ∘L T ∘L U.symm.toContinuousLinearMap)) ∧
          D = (α : ℂ) • φ C) ∧
      (∃ (S : Subalgebra ℂ (H →L[ℂ] H)) (φ : S →ₗ[ℂ] S) (C D : S),
        S ≠ ⊤ ∧
        (ContinuousLinearMap.finiteRankTwoSidedIdeal ℂ H : Set (H →L[ℂ] H)) ⊆
          (S : Set (H →L[ℂ] H)) ∧
        IsPrimeRing S ∧ Function.Bijective φ ∧
        C ≠ 0 ∧ ((C : H →L[ℂ] H) : H →ₗ[ℂ] H).HasFiniteRange ∧
        IsFixedProductPreserving φ C D ∧ φ 1 ≠ 1 ∧
        IsUnit (φ 1) ∧ φ 1 ∈ Set.center S ∧
        ∃ (α : ℂˣ) (Φ : S ≃ₐ[ℂ] S),
          φ 1 = (α : ℂ) • (1 : S) ∧ ∀ T : S, φ T = (α : ℂ) • Φ T) :=
  ⟨lp.not_finiteDimensional_l2_nat_complex,
    l2NatComplex_fullAlg_witness, l2NatComplex_properAlg_witness⟩

end ErrataAndWitnesses

end Papers.arxiv_2201_12912

end
