module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ibragim A. Tlyustangelov, "On symmetries of
   3-dimensional algebraic continued fractions", arXiv:2212.04758 (arXiv:2212.04758v1),
   https://arxiv.org/abs/2212.04758. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_04758.ModelClasses
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Papers.arxiv_2212_04758.AlgebraicEigenbasis
import Papers.arxiv_2212_04758.ProperSubspaces
import Papers.arxiv_2212_04758.SymmetryAction

/-!
# Prime Cyclic Symmetry Operators and Orbit Classes

This module formalizes the characterization of the seven model cyclic symmetry operators
`G'_1, \ldots, G'_7` in terms of the cyclic quartic algebraic continued-fraction classes
`\mathbf{CF}'_1, \ldots, \mathbf{CF}'_7`, the `GL_4(ℤ)`-invariance of `\mathfrak{A}'_3`, and the
equivalence between the cyclic quartic coordinate conditions of Theorem 4 and membership in the
`GL_4(ℤ)`-orbit classes `\overline{\mathbf{CF}'_i}` for I. A. Tlyustangelov, *On symmetries of
3-dimensional algebraic continued fractions* (`arXiv:2212.04758v1`), verified under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2212_04758.mem_primeCFClass_iff_properCyclicSymmetry_primeG`
* `Papers.arxiv_2212_04758.mem_primeA3_map_glZ_iff`
* `Papers.arxiv_2212_04758.theorem4Condition_iff_mem_orbitPrimeCFClass`

## Source correspondence

* `main.tex` (`arXiv:2212.04758v1`):
  Section 5 Lemma 10 (, `main.tex:3191-3831`) and Section 6 Lemma 12
  (, `main.tex:3850-3856`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2212_04758

open KleinPolyhedron Matrix IntermediateField
open scoped IntermediateField Polynomial

/-! ### Four-coordinate vector, Galois trace, and equivariance helpers -/

private lemma range_vec3_eq (α β γ : ℝ) :
    Set.range (![α, β, γ] : Fin 3 → ℝ) = ({α, β, γ} : Set ℝ) := by
  ext x
  simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨j, rfl⟩; fin_cases j <;> simp
  · rintro (rfl | rfl | rfl)
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩

private lemma cons_one_vec3_eq (α β γ : ℝ) :
    (Fin.cons (1 : ℝ) (![α, β, γ] : Fin 3 → ℝ) : Fin 4 → ℝ) = ![1, α, β, γ] := by
  ext k; fin_cases k <;> rfl

private lemma exists_field_embeddings_vec4
    {l : Fin 4 → Submodule ℝ (Fin 4 → ℝ)} (hl : IsAlgebraicCF l)
    {α β γ : ℝ} (hl0 : l 0 = ℝ ∙ ![1, α, β, γ]) :
    let K : IntermediateField ℚ ℝ := IntermediateField.adjoin ℚ ({α, β, γ} : Set ℝ)
    ∃ (_ : NumberField K), NumberField.IsTotallyReal K ∧
      LinearIndependent ℚ (![1, α, β, γ] : Fin 4 → ℝ) ∧
      Submodule.span ℚ (Set.range (![1, α, β, γ] : Fin 4 → ℝ)) = K.toSubmodule ∧
      ∃ φ : Fin 4 → (K →+* ℝ), Function.Bijective φ ∧ φ 0 = K.val.toRingHom ∧
        ∀ k : Fin 4, l k = ℝ ∙ ![1,
          φ k ⟨α, IntermediateField.subset_adjoin ℚ ({α, β, γ} : Set ℝ) (by simp)⟩,
          φ k ⟨β, IntermediateField.subset_adjoin ℚ ({α, β, γ} : Set ℝ) (by simp)⟩,
          φ k ⟨γ, IntermediateField.subset_adjoin ℚ ({α, β, γ} : Set ℝ) (by simp)⟩] := by
  dsimp only
  have hl0' : l 0 = ℝ ∙ Fin.cons (1 : ℝ) (![α, β, γ] : Fin 3 → ℝ) := by rwa [cons_one_vec3_eq]
  have hfe := hl.exists_field_embeddings hl0'
  dsimp only at hfe
  rcases hfe with ⟨hNF, hTR, hli, hspan, φ, hbij, hφ0, hlines⟩
  rw [cons_one_vec3_eq] at hli hspan
  let e : adjoin ℚ (Set.range (![α, β, γ] : Fin 3 → ℝ)) ≃ₐ[ℚ] adjoin ℚ ({α, β, γ} : Set ℝ) :=
    IntermediateField.equivOfEq (congrArg (adjoin ℚ) (range_vec3_eq α β γ))
  have hS : adjoin ℚ (Set.range (![α, β, γ] : Fin 3 → ℝ)) = adjoin ℚ ({α, β, γ} : Set ℝ) := by
    rw [range_vec3_eq]
  refine ⟨by rw [← hS]; exact hNF, by rw [← hS]; exact hTR, hli,
    by simpa [range_vec3_eq α β γ] using hspan,
    fun k ↦ (φ k).comp e.symm.toAlgHom.toRingHom, ?_, ?_, fun k ↦ ?_⟩
  · let pre : (adjoin ℚ (Set.range (![α, β, γ] : Fin 3 → ℝ)) →+* ℝ) →
        (adjoin ℚ ({α, β, γ} : Set ℝ) →+* ℝ) := fun ψ ↦ ψ.comp e.symm.toAlgHom.toRingHom
    have hpre_bij : Function.Bijective pre :=
      ⟨fun ψ₁ ψ₂ h ↦ RingHom.ext fun y ↦ by
        have h' := RingHom.congr_fun h (e y)
        change ψ₁ (e.symm (e y)) = ψ₂ (e.symm (e y)) at h'
        simpa using h',
      fun ψ ↦ ⟨ψ.comp e.toAlgHom.toRingHom, RingHom.ext fun x ↦ by
        change ψ (e (e.symm x)) = ψ x; simp⟩⟩
    exact hpre_bij.comp hbij
  · ext x; change φ 0 (e.symm x) = (x : ℝ); rw [hφ0]; rfl
  · refine (hlines k).trans (congrArg (ℝ ∙ ·) ?_)
    ext c; fin_cases c <;> rfl

private lemma finrank_adjoin_vec4_of_algebraicCF
    {l : Fin 4 → Submodule ℝ (Fin 4 → ℝ)} (hl : IsAlgebraicCF l)
    {α β γ : ℝ} (hl0 : l 0 = ℝ ∙ ![1, α, β, γ]) :
    Module.finrank ℚ (IntermediateField.adjoin ℚ ({α, β, γ} : Set ℝ)) = 4 := by
  obtain ⟨hNF, _, hli, hspan, _⟩ := exists_field_embeddings_vec4 hl hl0
  let K := IntermediateField.adjoin ℚ ({α, β, γ} : Set ℝ)
  let bK : Fin 4 → K := fun r ↦ ⟨![1, α, β, γ] r, by
    change (![1, α, β, γ] : Fin 4 → ℝ) r ∈ K.toSubmodule
    rw [← hspan]; exact Submodule.subset_span ⟨r, rfl⟩⟩
  have hbK_li : LinearIndependent ℚ bK := Fintype.linearIndependent_iff.mpr fun c hc ↦
    Fintype.linearIndependent_iff.mp hli c (by simpa [bK] using congrArg (K.val : K → ℝ) hc)
  have hbK_span : Submodule.span ℚ (Set.range bK) = ⊤ := by
    rw [eq_top_iff]; rintro ⟨x, hx⟩ _
    have hx' : x ∈ Submodule.span ℚ (Set.range (![1, α, β, γ] : Fin 4 → ℝ)) := hspan ▸ hx
    rw [Submodule.mem_span_range_iff_exists_fun] at hx' ⊢
    rcases hx' with ⟨c, rfl⟩
    exact ⟨c, Subtype.ext (by simp [bK])⟩
  exact (Module.finrank_eq_card_basis (Module.Basis.mk hbK_li hbK_span.ge)).trans
    (Fintype.card_fin 4)

private lemma bijective_pow_fin4 {G : Type*} [Group G] {σ : G}
    (hord : orderOf σ = 4) (hgen : ∀ τ : G, τ ∈ Subgroup.zpowers σ) :
    Function.Bijective (fun k : Fin 4 ↦ σ ^ k.1) := by
  refine ⟨fun j k hjk ↦ ?_, fun τ ↦ ?_⟩
  · dsimp only at hjk
    by_contra hne
    wlog hlt : j.1 < k.1 generalizing j k
    · exact this k j hjk.symm (Ne.symm hne)
        (Nat.lt_of_le_of_ne (Nat.not_lt.mp hlt) (Fin.val_ne_of_ne (Ne.symm hne)))
    have hpow : σ ^ (k.1 - j.1) = 1 := by
      apply mul_right_cancel (b := σ ^ j.1)
      rw [← pow_add, Nat.sub_add_cancel hlt.le, one_mul, hjk]
    have hle : orderOf σ ≤ k.1 - j.1 :=
      Nat.le_of_dvd (Nat.sub_pos_of_lt hlt) (orderOf_dvd_iff_pow_eq_one.mpr hpow)
    omega
  · rcases Subgroup.mem_zpowers_iff.mp (hgen τ) with ⟨m, rfl⟩
    have hm_nn : 0 ≤ m % 4 := Int.emod_nonneg m (by decide)
    have hm_lt : m % 4 < 4 := Int.emod_lt_of_pos m (by decide)
    refine ⟨⟨(m % 4).toNat, by omega⟩, ?_⟩
    have hmod := zpow_mod_orderOf σ m
    rw [hord] at hmod
    calc σ ^ (m % 4).toNat = σ ^ ((m % 4).toNat : ℤ) := (zpow_natCast σ _).symm
      _ = σ ^ (m % (4 : ℤ)) := by rw [Int.toNat_of_nonneg hm_nn]
      _ = σ ^ m := hmod

private lemma algEquiv_pow_two_apply {K : IntermediateField ℚ ℝ} (σ : K ≃ₐ[ℚ] K) (x : K) :
    (σ ^ 2) x = σ (σ x) := by rw [sq]; rfl

private lemma algEquiv_pow_three_apply {K : IntermediateField ℚ ℝ} (σ : K ≃ₐ[ℚ] K) (x : K) :
    (σ ^ 3) x = σ (σ (σ x)) := by change (σ * (σ * σ)) x = σ (σ (σ x)); rfl

private lemma trace_eq_sum_cyclic_quartic {K : IntermediateField ℚ ℝ} [FiniteDimensional ℚ K]
    [IsGalois ℚ K] {σ : K ≃ₐ[ℚ] K} (hord : orderOf σ = 4)
    (hgen : ∀ τ : K ≃ₐ[ℚ] K, τ ∈ Subgroup.zpowers σ) (x : K) :
    (Algebra.trace ℚ K x : ℝ) =
      (x : ℝ) + (σ x : ℝ) + (σ (σ x) : ℝ) + (σ (σ (σ x)) : ℝ) := by
  let e : Fin 4 ≃ (K ≃ₐ[ℚ] K) :=
    Equiv.ofBijective (fun k : Fin 4 ↦ σ ^ k.1) (bijective_pow_fin4 hord hgen)
  have htr := congrArg (K.val : K → ℝ) (trace_eq_sum_automorphisms (K := ℚ) (L := K) x)
  rw [← Equiv.sum_comp e (fun τ : K ≃ₐ[ℚ] K ↦ τ x)] at htr
  simpa [e, Fin.sum_univ_four, algEquiv_pow_two_apply, algEquiv_pow_three_apply, add_assoc]
    using htr

private lemma trace_eq_primeTraceVal_iff {K : IntermediateField ℚ ℝ} [FiniteDimensional ℚ K]
    [IsGalois ℚ K] {σ : K ≃ₐ[ℚ] K} (hord : orderOf σ = 4)
    (hgen : ∀ τ : K ≃ₐ[ℚ] K, τ ∈ Subgroup.zpowers σ) (i : Fin 7) (x : K) :
    Algebra.trace ℚ K x = primeTraceVal i ↔
      (σ x : ℝ) + (σ (σ (σ x)) : ℝ) =
        tildePsiSum ⟨i.1, by omega⟩ (x : ℝ) (σ (σ x) : ℝ) := by
  rw [← Rat.cast_inj (α := ℝ), trace_eq_sum_cyclic_quartic hord hgen x]
  fin_cases i <;>
    simp only [primeTraceVal_def, tildePsiSum_def, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Rat.cast_zero, Rat.cast_one,
      Rat.cast_ofNat] <;>
    constructor <;> intro h <;> linarith

private lemma map_tildeGamma_prime {K : IntermediateField ℚ ℝ} (τ : K ≃ₐ[ℚ] K)
    (i : Fin 7) {x y z : K} (hz : (z : ℝ) = tildeGamma ⟨i.1, by omega⟩ (x : ℝ) (y : ℝ)) :
    (τ z : ℝ) = tildeGamma ⟨i.1, by omega⟩ (τ x : ℝ) (τ y : ℝ) := by
  fin_cases i
  · exact congrArg (fun t : K ↦ (τ t : ℝ)) (Subtype.ext (by simpa [tildeGamma_def] using hz))
  · exact congrArg (fun t : K ↦ (τ t : ℝ)) (Subtype.ext (by simpa [tildeGamma_def] using hz))
  · exact congrArg (fun t : K ↦ (τ t : ℝ)) (Subtype.ext (by simpa [tildeGamma_def] using hz))
  · have hK : (2 : K) * z = x + y := Subtype.ext <| by
      have hz' : (z : ℝ) = ((x : ℝ) + (y : ℝ)) / 2 := by simpa [tildeGamma_def] using hz
      rw [IntermediateField.coe_mul, IntermediateField.coe_add,
        show ((2 : K) : ℝ) = (2 : ℝ) by norm_cast]
      linarith
    have hτ := congrArg (fun t : K ↦ (τ t : ℝ)) hK
    simp only [map_mul, map_ofNat, map_add, IntermediateField.coe_mul, IntermediateField.coe_add,
      show ((2 : K) : ℝ) = (2 : ℝ) by norm_cast] at hτ
    have hgoal : (τ z : ℝ) = ((τ x : ℝ) + (τ y : ℝ)) / 2 := by linarith
    simpa [tildeGamma_def] using hgoal
  · have hK : (2 : K) * z = x + y := Subtype.ext <| by
      have hz' : (z : ℝ) = ((x : ℝ) + (y : ℝ)) / 2 := by simpa [tildeGamma_def] using hz
      rw [IntermediateField.coe_mul, IntermediateField.coe_add,
        show ((2 : K) : ℝ) = (2 : ℝ) by norm_cast]
      linarith
    have hτ := congrArg (fun t : K ↦ (τ t : ℝ)) hK
    simp only [map_mul, map_ofNat, map_add, IntermediateField.coe_mul, IntermediateField.coe_add,
      show ((2 : K) : ℝ) = (2 : ℝ) by norm_cast] at hτ
    have hgoal : (τ z : ℝ) = ((τ x : ℝ) + (τ y : ℝ)) / 2 := by linarith
    simpa [tildeGamma_def] using hgoal
  · have hK : (2 : K) * z = x + y + 1 := Subtype.ext <| by
      have hz' : (z : ℝ) = ((x : ℝ) + (y : ℝ) + 1) / 2 := by simpa [tildeGamma_def] using hz
      rw [IntermediateField.coe_mul, IntermediateField.coe_add, IntermediateField.coe_add,
        IntermediateField.coe_one, show ((2 : K) : ℝ) = (2 : ℝ) by norm_cast]
      linarith
    have hτ := congrArg (fun t : K ↦ (τ t : ℝ)) hK
    simp only [map_mul, map_ofNat, map_add, map_one, IntermediateField.coe_mul,
      IntermediateField.coe_add, IntermediateField.coe_one,
      show ((2 : K) : ℝ) = (2 : ℝ) by norm_cast] at hτ
    have hgoal : (τ z : ℝ) = ((τ x : ℝ) + (τ y : ℝ) + 1) / 2 := by linarith
    simpa [tildeGamma_def] using hgoal
  · have hK : (2 : K) * z = x + y + 1 := Subtype.ext <| by
      have hz' : (z : ℝ) = ((x : ℝ) + (y : ℝ) + 1) / 2 := by simpa [tildeGamma_def] using hz
      rw [IntermediateField.coe_mul, IntermediateField.coe_add, IntermediateField.coe_add,
        IntermediateField.coe_one, show ((2 : K) : ℝ) = (2 : ℝ) by norm_cast]
      linarith
    have hτ := congrArg (fun t : K ↦ (τ t : ℝ)) hK
    simp only [map_mul, map_ofNat, map_add, map_one, IntermediateField.coe_mul,
      IntermediateField.coe_add, IntermediateField.coe_one,
      show ((2 : K) : ℝ) = (2 : ℝ) by norm_cast] at hτ
    have hgoal : (τ z : ℝ) = ((τ x : ℝ) + (τ y : ℝ) + 1) / 2 := by linarith
    simpa [tildeGamma_def] using hgoal

private lemma primeG_apply_zero (i : Fin 7) (v : Fin 4 → ℝ) :
    glZLinearEquiv (primeG i) v 0 = v 0 := by
  fin_cases i <;>
    simp [primeG_val, primeGMatrix_def, glZLinearEquiv_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_four]

private lemma primeG_vec_eval (i : Fin 7) (α β γ : ℝ) :
    glZLinearEquiv (primeG i) ![1, α, β, γ] =
      match i with
      | ⟨0, _⟩ => ![1, β, γ, -α - β - γ]
      | ⟨1, _⟩ => ![1, β, γ, 1 - α - β - γ]
      | ⟨2, _⟩ => ![1, β, γ, 2 - α - β - γ]
      | ⟨3, _⟩ => ![1, β, -α + 2 * γ, -γ]
      | ⟨4, _⟩ => ![1, β, -α + 2 * γ, 1 - γ]
      | ⟨5, _⟩ => ![1, β, -1 - α + 2 * γ, 1 - γ]
      | ⟨6, _⟩ => ![1, β, -1 - α + 2 * γ, 2 - γ] := by
  fin_cases i <;> ext r <;> fin_cases r <;>
    simp [primeG_val, primeGMatrix_def, glZLinearEquiv_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_four] <;> ring

private lemma primeG_vec_eq_iff {K : IntermediateField ℚ ℝ} (σ : K ≃ₐ[ℚ] K)
    (i : Fin 7) (αK βK γK : K) :
    glZLinearEquiv (primeG i) ![1, (αK : ℝ), (βK : ℝ), (γK : ℝ)] =
        ![1, (σ αK : ℝ), (σ βK : ℝ), (σ γK : ℝ)] ↔
      (βK : ℝ) = (σ αK : ℝ) ∧
      (γK : ℝ) = tildeGamma ⟨i.1, by omega⟩ (αK : ℝ) (σ (σ αK) : ℝ) ∧
      (αK : ℝ) + (σ αK : ℝ) + (σ (σ αK) : ℝ) + (σ (σ (σ αK)) : ℝ) = (primeTraceVal i : ℝ) := by
  rw [primeG_vec_eval]
  constructor
  · intro heq
    have h1 : (βK : ℝ) = (σ αK : ℝ) := by
      have h1' := congrFun heq 1
      fin_cases i <;> simpa using h1'
    have hσβ : (σ βK : ℝ) = (σ (σ αK) : ℝ) := congrArg (fun t : K ↦ (σ t : ℝ)) (Subtype.ext h1)
    have h2 : (γK : ℝ) = tildeGamma ⟨i.1, by omega⟩ (αK : ℝ) (σ (σ αK) : ℝ) := by
      have h2' := congrFun heq 2
      fin_cases i <;> simp only [Fin.isValue, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons, tildeGamma_def, hσβ] at h2' ⊢ <;> linarith
    have hσγ : (σ γK : ℝ) = tildeGamma ⟨i.1, by omega⟩ (σ αK : ℝ) (σ (σ (σ αK)) : ℝ) :=
      map_tildeGamma_prime σ i h2
    refine ⟨h1, h2, ?_⟩
    have h3' := congrFun heq 3
    fin_cases i <;>
      simp [tildeGamma_def, primeTraceVal_def, h1, h2, hσβ, hσγ] at h3' ⊢ <;> linarith
  · rintro ⟨h1, h2, h3⟩
    have hσβ : (σ βK : ℝ) = (σ (σ αK) : ℝ) := congrArg (fun t : K ↦ (σ t : ℝ)) (Subtype.ext h1)
    have hσγ : (σ γK : ℝ) = tildeGamma ⟨i.1, by omega⟩ (σ αK : ℝ) (σ (σ (σ αK)) : ℝ) :=
      map_tildeGamma_prime σ i h2
    fin_cases i <;> ext r <;> fin_cases r <;>
      simp [tildeGamma_def, primeTraceVal_def, h1, h2, hσβ, hσγ] at h3 ⊢ <;> linarith

private lemma glZ_equivariant {K : IntermediateField ℚ ℝ} (τ : K →+* ℝ)
    (G : Matrix.GeneralLinearGroup (Fin 4) ℤ) (v : Fin 4 → K) :
    glZLinearEquiv G (fun c ↦ τ (v c)) = fun r ↦ τ (∑ c : Fin 4, (G.1 r c : K) * v c) := by
  ext r; simp [glZLinearEquiv_apply, mulVec, dotProduct, map_sum, map_mul]

private lemma ringHom_eq_of_eq_on_generators {K : IntermediateField ℚ ℝ}
    {v : Fin 4 → ℝ} (hspan : Submodule.span ℚ (Set.range v) = K.toSubmodule)
    (hv : ∀ r : Fin 4, v r ∈ K) {φ₁ φ₂ : K →+* ℝ}
    (heq : ∀ r : Fin 4, φ₁ ⟨v r, hv r⟩ = φ₂ ⟨v r, hv r⟩) : φ₁ = φ₂ := by
  ext ⟨x, hx⟩
  have hx' : x ∈ Submodule.span ℚ (Set.range v) := hspan ▸ hx
  rw [Submodule.mem_span_range_iff_exists_fun] at hx'
  rcases hx' with ⟨c, rfl⟩
  have hsub : (⟨∑ r : Fin 4, c r • v r, hx⟩ : K) = ∑ r : Fin 4, (c r : K) * ⟨v r, hv r⟩ :=
    Subtype.ext (by simp [Rat.smul_def])
  rw [hsub, map_sum, map_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [map_mul, map_mul, map_ratCast, map_ratCast, heq r]

private lemma orderOf_permFourCycle : orderOf permFourCycle = 4 := by
  have h4 : permFourCycle ^ 4 = 1 := by
    ext x; fin_cases x <;> simp [pow_succ, pow_zero]
  have hne : ∀ m, 0 < m → m < 4 → permFourCycle ^ m ≠ 1 := fun m hm0 hm4 h ↦ by
    have hx := congrArg (· (0 : Fin 4)) h
    interval_cases m <;> simp [pow_succ, pow_zero] at hx
  exact (orderOf_eq_iff (by decide)).mpr ⟨h4, fun m hm4 hm0 ↦ hne m hm0 hm4⟩

/-! ### Characterization of model proper cyclic symmetries `G'_1, …, G'_7` -/

/-- For any 3-dimensional algebraic continued fraction `CF(l)` and `i : Fin 7`, `CF(l)` belongs to
`primeCFClass i` if and only if `primeG i` is a proper cyclic symmetry of `CF(l)`. -/
theorem mem_primeCFClass_iff_properCyclicSymmetry_primeG
    {l : Fin 4 → Submodule ℝ (Fin 4 → ℝ)} (hl : IsAlgebraicCF l) (i : Fin 7) :
    continuedFraction l ∈ primeCFClass i ↔ IsProperCyclicSymmetry l (primeG i) := by
  constructor
  · intro hmem
    rcases mem_primeCFClass_iff.mp hmem with
      ⟨l', α, β, γ, hl', hcf, hgal, σ, hord, hgen, hl'_lines, hβ, hγ, htr⟩
    rcases (continuedFraction_eq_iff hl.isIrrationalFrame hl'.isIrrationalFrame).mp hcf with
      ⟨π, rfl⟩
    rw [isProperCyclicSymmetry_comp_perm_iff hl'.isIrrationalFrame π (primeG i)]
    let K : IntermediateField ℚ ℝ := IntermediateField.adjoin ℚ ({α, β, γ} : Set ℝ)
    let αK : K := ⟨α, subset_adjoin ℚ _ (by simp)⟩
    let βK : K := ⟨β, subset_adjoin ℚ _ (by simp)⟩
    let γK : K := ⟨γ, subset_adjoin ℚ _ (by simp)⟩
    obtain ⟨hNF, _⟩ := exists_field_embeddings_vec4 hl' (by simpa using hl'_lines 0)
    let vK : Fin 4 → K := ![1, αK, βK, γK]
    let b : Fin 4 → (Fin 4 → ℝ) := fun k ↦
      ![1, (((σ ^ k.1) αK : K) : ℝ), (((σ ^ k.1) βK : K) : ℝ), (((σ ^ k.1) γK : K) : ℝ)]
    have hb_eq : ∀ k c, b k c = (((σ ^ k.1) (vK c) : K) : ℝ) := fun k c ↦ by
      fin_cases c <;> simp [b, vK]
    have hb_gen : ∀ k, b k ≠ 0 ∧ l' k = ℝ ∙ b k := fun k ↦
      ⟨fun h0 ↦ (one_ne_zero : (1 : ℝ) ≠ 0) (by simpa [b] using congrFun h0 0), hl'_lines k⟩
    have htr_sum : (αK : ℝ) + (σ αK : ℝ) + (σ (σ αK) : ℝ) + (σ (σ (σ αK)) : ℝ) =
        (primeTraceVal i : ℝ) := by
      rw [← trace_eq_sum_cyclic_quartic hord hgen αK, htr]
    have hb01 : glZLinearEquiv (primeG i) (b 0) = b 1 := by
      simpa [b] using (primeG_vec_eq_iff σ i αK βK γK).mpr ⟨hβ, hγ, htr_sum⟩
    have hmulK : ∀ r : Fin 4, ∑ c : Fin 4, ((primeG i).1 r c : K) * vK c = σ (vK r) := fun r ↦
      Subtype.ext <| by
        have hr := congrFun hb01 r
        rw [IntermediateField.coe_sum]
        have hlhs : (∑ c : Fin 4, (((((primeG i).1 r c : K) * vK c) : K) : ℝ)) =
            glZLinearEquiv (primeG i) (b 0) r := by
          simp only [glZLinearEquiv_apply, mulVec, dotProduct, Matrix.map_apply]
          refine Finset.sum_congr rfl fun c _ ↦ ?_
          rw [IntermediateField.coe_mul]
          fin_cases c <;> simp [b, vK, αK, βK, γK]
        exact hlhs.trans (hr.trans (by fin_cases r <;> simp [b, vK]))
    have hpow4 : σ ^ 4 = 1 := hord ▸ pow_orderOf_eq_one σ
    have hb_cyc : ∀ k : Fin 4, glZLinearEquiv (primeG i) (b k) = b (permFourCycle k) := fun k ↦ by
      have heq := glZ_equivariant (K.val.toRingHom.comp (σ ^ k.1).toAlgHom.toRingHom) (primeG i) vK
      have harg : (fun c ↦ (K.val.toRingHom.comp (σ ^ k.1).toAlgHom.toRingHom) (vK c)) = b k := by
        ext c; exact (hb_eq k c).symm
      rw [harg] at heq; rw [heq]; ext r
      change (((σ ^ k.1) (∑ c, ((primeG i).1 r c : K) * vK c) : K) : ℝ) = b (permFourCycle k) r
      rw [hmulK r, hb_eq (permFourCycle k) r]
      have hpow_eq : (σ ^ k.1) (σ (vK r)) = (σ ^ (permFourCycle k).1) (vK r) := by
        change ((σ ^ k.1 * σ) (vK r)) = (σ ^ (permFourCycle k).1) (vK r)
        rw [← pow_succ]
        fin_cases k <;> simp [hpow4]
      rw [hpow_eq]
    have hmap : ∀ k : Fin 4,
        Submodule.map (glZLinearEquiv (primeG i)).toLinearMap (l' k) = l' (permFourCycle k) :=
      fun k ↦ by
        rw [hl'_lines k, hl'_lines (permFourCycle k), Submodule.map_span, Set.image_singleton]
        exact congrArg (ℝ ∙ ·) (hb_cyc k)
    have hsymZ : primeG i ∈ symZ l' :=
      (mem_symZ_iff).mpr
        ((glZLinearEquiv_image_continuedFraction_eq_iff hl'.isIrrationalFrame (primeG i)).mpr
          ⟨permFourCycle, hmap⟩)
    have hperm : symPerm l' (primeG i) = permFourCycle :=
      symPerm_eq_of_map_eq (isIrrationalFrame_iff.mp hl'.isIrrationalFrame).1 hmap
    have hcyc : IsCyclicSymmetry l' (primeG i) :=
      isCyclicSymmetry_iff_orderOf_symPerm_eq_four.mpr ⟨hsymZ, hperm ▸ orderOf_permFourCycle⟩
    have hprop : IsProperSymmetry l' (primeG i) :=
      (isProperSymmetry_iff_prod_eq_one_of_cyclic_basis hl' hcyc.isPalindromicSymmetry hb_gen
        (μ := fun _ ↦ 1) (by simpa using hb_cyc 0) (by simpa using hb_cyc 1)
        (by simpa using hb_cyc 2) (by simpa using hb_cyc 3)).mpr (by ring)
    exact isProperCyclicSymmetry_iff.mpr ⟨hprop, hcyc⟩
  · intro hpc
    rcases isProperCyclicSymmetry_iff.mp hpc with ⟨hprop, hcyc⟩
    have hord_perm : orderOf (symPerm l (primeG i)) = 4 :=
      (isCyclicSymmetry_iff_orderOf_symPerm_eq_four.mp hcyc).2
    obtain ⟨π, hπ⟩ :=
      exists_perm_symPerm_fourCycle_of_order_four hl hcyc.isPalindromicSymmetry hord_perm
    let l' : Fin 4 → Submodule ℝ (Fin 4 → ℝ) := l ∘ π
    have hl' : IsAlgebraicCF l' := hl.comp_perm π
    have hcf : continuedFraction l = continuedFraction l' :=
      (continuedFraction_comp_perm l π).symm
    have hsymZ' : primeG i ∈ symZ l' :=
      (mem_symZ_comp_perm_iff π (primeG i)).mpr (isCyclicSymmetry_iff.mp hcyc).1
    obtain ⟨α3, hl'0_cons, _⟩ := hl'.existsUnique_cons_one 0
    let α := α3 0; let β := α3 1; let γ := α3 2
    have hl'0 : l' 0 = ℝ ∙ ![1, α, β, γ] :=
      (show (Fin.cons 1 α3 : Fin 4 → ℝ) = ![1, α, β, γ] by ext m; fin_cases m <;> rfl) ▸ hl'0_cons
    obtain ⟨hNF, _, hli, hspan, φ, hφ_bij, hφ0, hlines⟩ := exists_field_embeddings_vec4 hl' hl'0
    let K : IntermediateField ℚ ℝ := IntermediateField.adjoin ℚ ({α, β, γ} : Set ℝ)
    let αK : K := ⟨α, subset_adjoin ℚ _ (by simp)⟩
    let βK : K := ⟨β, subset_adjoin ℚ _ (by simp)⟩
    let γK : K := ⟨γ, subset_adjoin ℚ _ (by simp)⟩
    let vK : Fin 4 → K := ![1, αK, βK, γK]
    have hvK_mem : ∀ r : Fin 4, (![1, α, β, γ] : Fin 4 → ℝ) r ∈ K := fun r ↦ by
      fin_cases r <;> [exact K.one_mem; exact αK.2; exact βK.2; exact γK.2]
    let b : Fin 4 → (Fin 4 → ℝ) := fun k ↦ ![1, φ k αK, φ k βK, φ k γK]
    have hb_eq : ∀ k c, b k c = φ k (vK c) := fun k c ↦ by fin_cases c <;> simp [b, vK]
    have hb_cyc : ∀ k : Fin 4, glZLinearEquiv (primeG i) (b k) = b (permFourCycle k) := fun k ↦ by
      have hmap := map_line_eq_symPerm hl'.isIrrationalFrame hsymZ' k
      rw [hπ, hlines k, hlines (permFourCycle k), Submodule.map_span, Set.image_singleton] at hmap
      have hmem : glZLinearEquiv (primeG i) (b k) ∈ ℝ ∙ b (permFourCycle k) :=
        hmap ▸ Submodule.mem_span_singleton_self _
      rcases Submodule.mem_span_singleton.mp hmem with ⟨c, hc⟩
      have hc1 : c = 1 := by
        have h0 := congrFun hc 0
        rw [primeG_apply_zero] at h0
        simpa [b] using h0
      rw [← hc, hc1, one_smul]
    have hb0_val : b 0 = ![1, α, β, γ] := by
      ext c; fin_cases c <;> simp [b, hφ0, αK, βK, γK]
    have hφ1_mem_gen : ∀ r : Fin 4, φ 1 (vK r) ∈ K := fun r ↦ by
      have hsum : (glZLinearEquiv (primeG i) ![1, α, β, γ]) r =
          ∑ c : Fin 4, ((primeG i).1 r c : ℝ) * (![1, α, β, γ] c) := by
        simp [glZLinearEquiv_apply, mulVec, dotProduct]
      rw [← hb_eq 1 r, ← permFourCycle_zero, ← hb_cyc 0, hb0_val, hsum]
      exact K.sum_mem fun c _ ↦ K.mul_mem (K.intCast_mem _) (hvK_mem c)
    have hφ1_mem : ∀ x : K, φ 1 x ∈ K := by
      rintro ⟨x, hx⟩
      have hx' : x ∈ Submodule.span ℚ (Set.range (![1, α, β, γ] : Fin 4 → ℝ)) := hspan ▸ hx
      rw [Submodule.mem_span_range_iff_exists_fun] at hx'
      rcases hx' with ⟨c, rfl⟩
      have hsub : (⟨∑ r : Fin 4, c r • (![1, α, β, γ] : Fin 4 → ℝ) r, hx⟩ : K) =
          ∑ r : Fin 4, (c r : K) * vK r := Subtype.ext <| by
        dsimp only
        rw [IntermediateField.coe_sum]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [IntermediateField.coe_mul, Rat.smul_def, show ((c r : K) : ℝ) = (c r : ℝ) by
          norm_cast]
        fin_cases r <;> rfl
      rw [hsub, map_sum]
      refine K.sum_mem fun r _ ↦ ?_
      rw [map_mul, map_ratCast]
      exact K.mul_mem (SubfieldClass.ratCast_mem K (c r)) (hφ1_mem_gen r)
    let σHom : K →ₐ[ℚ] K := (φ 1).toRatAlgHom.codRestrict K.toSubalgebra hφ1_mem
    have hσHom_coe : ∀ x : K, (σHom x : ℝ) = φ 1 x := fun _ ↦ rfl
    have hmulK : ∀ r : Fin 4, ∑ c : Fin 4, ((primeG i).1 r c : K) * vK c = σHom (vK r) := fun r ↦
      Subtype.ext <| by
        have hr := congrFun (hb_cyc 0) r
        rw [permFourCycle_zero, hb0_val, hb_eq 1 r, ← hσHom_coe] at hr
        have hvK_coe : ∀ c, (vK c : ℝ) = (![1, α, β, γ] : Fin 4 → ℝ) c := fun c ↦ by
          fin_cases c <;> rfl
        simpa [glZLinearEquiv_apply, mulVec, dotProduct, hvK_coe] using hr
    have hφ_step : ∀ k : Fin 4, φ (permFourCycle k) = (φ k).comp σHom.toRingHom := fun k ↦ by
      refine ringHom_eq_of_eq_on_generators hspan hvK_mem fun r ↦ ?_
      have hv_eq : (⟨![1, α, β, γ] r, hvK_mem r⟩ : K) = vK r := by
        ext; fin_cases r <;> rfl
      rw [hv_eq, ← hb_eq (permFourCycle k) r, ← hb_cyc k]
      have heq := congrFun (glZ_equivariant (φ k) (primeG i) vK) r
      have harg : (fun c ↦ φ k (vK c)) = b k := funext fun c ↦ (hb_eq k c).symm
      rw [harg] at heq; rw [heq, hmulK r]; rfl
    have hφ1_eq : ∀ x : K, φ 1 x = (σHom x : ℝ) := fun x ↦ (hσHom_coe x).symm
    have hφ2_eq : ∀ x : K, φ 2 x = (σHom (σHom x) : ℝ) := fun x ↦ by
      have h := RingHom.congr_fun (hφ_step 1) x; simpa [hφ1_eq] using h
    have hφ3_eq : ∀ x : K, φ 3 x = (σHom (σHom (σHom x)) : ℝ) := fun x ↦ by
      have h := RingHom.congr_fun (hφ_step 2) x; simpa [hφ2_eq] using h
    have hσ4 : ∀ x : K, σHom (σHom (σHom (σHom x))) = x := fun x ↦ Subtype.ext <| by
      have h := RingHom.congr_fun (hφ_step 3) x; simpa [hφ0, hφ3_eq] using h.symm
    let σ : K ≃ₐ[ℚ] K := AlgEquiv.ofAlgHom σHom (σHom.comp (σHom.comp σHom))
      (AlgHom.ext hσ4) (AlgHom.ext hσ4)
    have hσ_coe : ∀ x : K, (σ x : ℝ) = φ 1 x := hσHom_coe
    have hφ_pow : ∀ (k : Fin 4) (x : K), φ k x = (((σ ^ k.1) x : K) : ℝ) := fun k x ↦ by
      fin_cases k
      · simp [hφ0]
      · exact (hσ_coe x).symm
      · rw [algEquiv_pow_two_apply]; exact hφ2_eq x
      · rw [algEquiv_pow_three_apply]; exact hφ3_eq x
    have hσ_pow4 : σ ^ 4 = 1 := by ext x; exact congrArg K.val (hσ4 x)
    have hσ_pow2_ne : σ ^ 2 ≠ 1 := fun h2 ↦ by
      have hφ20 : φ 2 = φ 0 := by
        ext x
        have h2x : (σ ^ 2) x = x := by rw [h2]; rfl
        rw [hφ_pow 2 x, show ((σ ^ (2 : Fin 4).1) x : ℝ) = ((σ ^ 2) x : ℝ) from rfl, h2x, hφ0]
        rfl
      exact absurd (hφ_bij.injective hφ20) (by decide)
    have hord : orderOf σ = 4 := by
      have hdvd : orderOf σ ∣ 4 := orderOf_dvd_iff_pow_eq_one.mpr hσ_pow4
      have hndvd : ¬ orderOf σ ∣ 2 := mt orderOf_dvd_iff_pow_eq_one.mp hσ_pow2_ne
      have hpos : 0 < orderOf σ := Nat.pos_of_dvd_of_pos hdvd (by decide)
      have hle : orderOf σ ≤ 4 := Nat.le_of_dvd (by decide) hdvd
      interval_cases orderOf σ <;> omega
    have hgen : ∀ τ : K ≃ₐ[ℚ] K, τ ∈ Subgroup.zpowers σ := fun τ ↦ by
      obtain ⟨k, hk⟩ := hφ_bij.surjective (K.val.toRingHom.comp τ.toAlgHom.toRingHom)
      refine ⟨k.1, ?_⟩
      ext x
      have hx := RingHom.congr_fun hk x
      change ((σ ^ k.1) x : ℝ) = (τ x : ℝ)
      rw [← hφ_pow k x, hx]; rfl
    have hfinrank : Module.finrank ℚ K = 4 := finrank_adjoin_vec4_of_algebraicCF hl' hl'0
    have hcard_aut : Nat.card (K ≃ₐ[ℚ] K) = 4 := by
      let e : Fin 4 ≃ (K ≃ₐ[ℚ] K) :=
        Equiv.ofBijective (fun k : Fin 4 ↦ σ ^ k.1) (bijective_pow_fin4 hord hgen)
      simpa using (Nat.card_congr e.symm)
    have hgal : IsGalois ℚ K := IsGalois.of_card_aut_eq_finrank ℚ K (hcard_aut.trans hfinrank.symm)
    have hb01' : glZLinearEquiv (primeG i) ![1, (αK : ℝ), (βK : ℝ), (γK : ℝ)] =
        ![1, (σ αK : ℝ), (σ βK : ℝ), (σ γK : ℝ)] := by
      simpa [hb0_val, b, hσ_coe] using hb_cyc 0
    rcases (primeG_vec_eq_iff σ i αK βK γK).mp hb01' with ⟨hβ, hγ, htr_sum⟩
    have htr : Algebra.trace ℚ K αK = primeTraceVal i := by
      apply Rat.cast_injective (α := ℝ)
      rw [trace_eq_sum_cyclic_quartic hord hgen αK, htr_sum]
    refine mem_primeCFClass_iff.mpr ⟨l', α, β, γ, hl', hcf, hgal, σ, hord, hgen, ?_, hβ, hγ, htr⟩
    intro k
    refine (hlines k).trans (congrArg (ℝ ∙ ·) ?_)
    ext m; fin_cases m <;> simp [hφ_pow]

/-! ### `GL_4(ℤ)`-invariance of `primeA3` and orbit characterization (Theorem 4 condition) -/

private lemma adjoin_le_of_glZ_smul {α₁ β₁ γ₁ α₂ β₂ γ₂ : ℝ}
    {X : Matrix.GeneralLinearGroup (Fin 4) ℤ} {μ : ℝ} (hμ : μ ≠ 0)
    (hX : glZLinearEquiv X ![1, α₁, β₁, γ₁] = μ • ![1, α₂, β₂, γ₂]) :
    μ ∈ IntermediateField.adjoin ℚ ({α₁, β₁, γ₁} : Set ℝ) ∧
      IntermediateField.adjoin ℚ ({α₂, β₂, γ₂} : Set ℝ) ≤
        IntermediateField.adjoin ℚ ({α₁, β₁, γ₁} : Set ℝ) := by
  let K₁ := IntermediateField.adjoin ℚ ({α₁, β₁, γ₁} : Set ℝ)
  have hv₁ : ∀ c : Fin 4, (![1, α₁, β₁, γ₁] : Fin 4 → ℝ) c ∈ K₁ := fun c ↦ by
    fin_cases c <;>
      [exact K₁.one_mem; exact subset_adjoin ℚ _ (by simp);
       exact subset_adjoin ℚ _ (by simp); exact subset_adjoin ℚ _ (by simp)]
  have hrow : ∀ r : Fin 4, μ * (![1, α₂, β₂, γ₂] : Fin 4 → ℝ) r ∈ K₁ := fun r ↦ by
    have hr : ∑ c : Fin 4, (X.1 r c : ℝ) * (![1, α₁, β₁, γ₁] : Fin 4 → ℝ) c =
        μ * (![1, α₂, β₂, γ₂] : Fin 4 → ℝ) r := by
      simpa [glZLinearEquiv_apply, mulVec, dotProduct] using congrFun hX r
    rw [← hr]
    exact K₁.sum_mem fun c _ ↦ K₁.mul_mem (K₁.intCast_mem _) (hv₁ c)
  have hμK₁ : μ ∈ K₁ := by simpa using hrow 0
  refine ⟨hμK₁, adjoin_le_iff.mpr ?_⟩
  rintro x (rfl | rfl | rfl)
  · simpa [inv_mul_cancel_left₀ hμ] using K₁.mul_mem (K₁.inv_mem hμK₁) (hrow 1)
  · simpa [inv_mul_cancel_left₀ hμ] using K₁.mul_mem (K₁.inv_mem hμK₁) (hrow 2)
  · simpa [inv_mul_cancel_left₀ hμ] using K₁.mul_mem (K₁.inv_mem hμK₁) (hrow 3)

private lemma adjoin_eq_of_vecEquiv {α₁ β₁ γ₁ α₂ β₂ γ₂ : ℝ}
    (h : VecEquiv ![1, α₁, β₁, γ₁] ![1, α₂, β₂, γ₂]) :
    IntermediateField.adjoin ℚ ({α₁, β₁, γ₁} : Set ℝ) =
      IntermediateField.adjoin ℚ ({α₂, β₂, γ₂} : Set ℝ) := by
  have hsymm := (vecEquiv_def _ _).mp (VecEquiv.symm h)
  rcases (vecEquiv_def _ _).mp h with ⟨X, μ, hμ, hX⟩
  rcases hsymm with ⟨Y, ν, hν, hY⟩
  exact le_antisymm (adjoin_le_of_glZ_smul hν hY).2 (adjoin_le_of_glZ_smul hμ hX).2

private lemma transport_primeA3_witness {K₁ K₂ : IntermediateField ℚ ℝ} (hK : K₁ = K₂)
    [hgal : IsGalois ℚ K₁] {σ₁ : K₁ ≃ₐ[ℚ] K₁} (hord : orderOf σ₁ = 4)
    (hgen : ∀ τ : K₁ ≃ₐ[ℚ] K₁, τ ∈ Subgroup.zpowers σ₁)
    {α β γ : ℝ} (hα₁ : α ∈ K₁) (hβ₁ : β ∈ K₁) (hγ₁ : γ ∈ K₁)
    (hα₂ : α ∈ K₂) (hβ₂ : β ∈ K₂) (hγ₂ : γ ∈ K₂)
    {l : Fin 4 → Submodule ℝ (Fin 4 → ℝ)}
    (hl : ∀ k : Fin 4, l k = ℝ ∙ ![1, (((σ₁ ^ k.1) ⟨α, hα₁⟩ : K₁) : ℝ),
      (((σ₁ ^ k.1) ⟨β, hβ₁⟩ : K₁) : ℝ), (((σ₁ ^ k.1) ⟨γ, hγ₁⟩ : K₁) : ℝ)]) :
    IsGalois ℚ K₂ ∧ ∃ σ₂ : K₂ ≃ₐ[ℚ] K₂, orderOf σ₂ = 4 ∧
      (∀ τ : K₂ ≃ₐ[ℚ] K₂, τ ∈ Subgroup.zpowers σ₂) ∧
      ∀ k : Fin 4, l k = ℝ ∙ ![1, (((σ₂ ^ k.1) ⟨α, hα₂⟩ : K₂) : ℝ),
        (((σ₂ ^ k.1) ⟨β, hβ₂⟩ : K₂) : ℝ), (((σ₂ ^ k.1) ⟨γ, hγ₂⟩ : K₂) : ℝ)] := by
  subst hK
  exact ⟨hgal, σ₁, hord, hgen, hl⟩

private lemma mem_primeA3_map_glZ (X : Matrix.GeneralLinearGroup (Fin 4) ℤ)
    {S : Set (Fin 4 → ℝ)} (hS : S ∈ primeA3) :
    glZLinearEquiv X '' S ∈ primeA3 := by
  rcases mem_primeA3_iff.mp hS with ⟨l', α', β', γ', hl', rfl, hgal', σ', hord', hgen', hl'_lines⟩
  let l'' : Fin 4 → Submodule ℝ (Fin 4 → ℝ) :=
    fun k ↦ Submodule.map (glZLinearEquiv X).toLinearMap (l' k)
  have hl'' : IsAlgebraicCF l'' := hl'.map_glZ X
  have hcf : glZLinearEquiv X '' continuedFraction l' = continuedFraction l'' :=
    glZLinearEquiv_image_continuedFraction X l'
  obtain ⟨α3, hl''0_cons, _⟩ := hl''.existsUnique_cons_one 0
  let α := α3 0; let β := α3 1; let γ := α3 2
  have hl''0 : l'' 0 = ℝ ∙ ![1, α, β, γ] :=
    (show (Fin.cons 1 α3 : Fin 4 → ℝ) = ![1, α, β, γ] by ext m; fin_cases m <;> rfl) ▸ hl''0_cons
  have hl'0 : l' 0 = ℝ ∙ ![1, α', β', γ'] := by simpa using hl'_lines 0
  have hXv_mem : glZLinearEquiv X ![1, α', β', γ'] ∈ ℝ ∙ ![1, α, β, γ] := by
    rw [← hl''0]; change _ ∈ Submodule.map (glZLinearEquiv X).toLinearMap (l' 0)
    rw [hl'0]; exact ⟨![1, α', β', γ'], Submodule.mem_span_singleton_self _, rfl⟩
  rcases Submodule.mem_span_singleton.mp hXv_mem with ⟨μ, hμ_eq⟩
  have hX : glZLinearEquiv X ![1, α', β', γ'] = μ • ![1, α, β, γ] := hμ_eq.symm
  have hμ_ne : μ ≠ 0 := fun h0 ↦ by
    have hv0 : (![1, α', β', γ'] : Fin 4 → ℝ) = 0 :=
      (glZLinearEquiv X).injective (by rw [hX, h0, zero_smul, map_zero])
    exact (one_ne_zero : (1 : ℝ) ≠ 0) (by simpa using congrFun hv0 0)
  let K' := IntermediateField.adjoin ℚ ({α', β', γ'} : Set ℝ)
  let K := IntermediateField.adjoin ℚ ({α, β, γ} : Set ℝ)
  have hμK' : μ ∈ K' := (adjoin_le_of_glZ_smul hμ_ne hX).1
  have hK : K' = K := adjoin_eq_of_vecEquiv ((vecEquiv_def _ _).mpr ⟨X, μ, hμ_ne, hX⟩)
  have hαK' : α ∈ K' := hK.symm ▸ subset_adjoin ℚ _ (by simp)
  have hβK' : β ∈ K' := hK.symm ▸ subset_adjoin ℚ _ (by simp)
  have hγK' : γ ∈ K' := hK.symm ▸ subset_adjoin ℚ _ (by simp)
  let α'K : K' := ⟨α', subset_adjoin ℚ _ (by simp)⟩
  let β'K : K' := ⟨β', subset_adjoin ℚ _ (by simp)⟩
  let γ'K : K' := ⟨γ', subset_adjoin ℚ _ (by simp)⟩
  let vK' : Fin 4 → K' := ![1, α'K, β'K, γ'K]
  let wK' : Fin 4 → K' := ![1, ⟨α, hαK'⟩, ⟨β, hβK'⟩, ⟨γ, hγK'⟩]
  have hmulK' : ∀ r : Fin 4, ∑ c : Fin 4, (X.1 r c : K') * vK' c = ⟨μ, hμK'⟩ * wK' r := fun r ↦
    Subtype.ext <| by
      have hr := congrFun hX r
      rw [IntermediateField.coe_sum, IntermediateField.coe_mul]
      have hlhs : (∑ c : Fin 4, (((X.1 r c : K') * vK' c : K') : ℝ)) =
          glZLinearEquiv X ![1, α', β', γ'] r := by
        simp only [glZLinearEquiv_apply, mulVec, dotProduct, Matrix.map_apply]
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        rw [IntermediateField.coe_mul]
        fin_cases c <;> simp [vK', α'K, β'K, γ'K]
      have hrhs : μ * (wK' r : ℝ) = (μ • ![1, α, β, γ]) r := by fin_cases r <;> rfl
      exact hlhs.trans (hr.trans hrhs.symm)
  have hl''_K' : ∀ k : Fin 4, l'' k = ℝ ∙ ![1, (((σ' ^ k.1) ⟨α, hαK'⟩ : K') : ℝ),
      (((σ' ^ k.1) ⟨β, hβK'⟩ : K') : ℝ), (((σ' ^ k.1) ⟨γ, hγK'⟩ : K') : ℝ)] := fun k ↦ by
    dsimp only [l'']
    rw [hl'_lines k, Submodule.map_span, Set.image_singleton]
    let φk : K' →+* ℝ := K'.val.toRingHom.comp (σ' ^ k.1).toAlgHom.toRingHom
    have heq := glZ_equivariant φk X vK'
    have harg : (fun c ↦ φk (vK' c)) =
        ![1, (((σ' ^ k.1) α'K : K') : ℝ), (((σ' ^ k.1) β'K : K') : ℝ),
          (((σ' ^ k.1) γ'K : K') : ℝ)] := by
      ext c; fin_cases c <;> simp [φk, vK']
    have hlhs : Submodule.span ℝ {((glZLinearEquiv X) ![1, (((σ' ^ k.1) α'K : K') : ℝ),
        (((σ' ^ k.1) β'K : K') : ℝ), (((σ' ^ k.1) γ'K : K') : ℝ)])} =
        ℝ ∙ (fun r ↦ φk (∑ c, (X.1 r c : K') * vK' c)) := by
      congr 2; rw [← harg, heq]
    have hrhs : (fun r ↦ φk (∑ c, (X.1 r c : K') * vK' c)) =
        (((σ' ^ k.1) ⟨μ, hμK'⟩ : K') : ℝ) • ![1, (((σ' ^ k.1) ⟨α, hαK'⟩ : K') : ℝ),
          (((σ' ^ k.1) ⟨β, hβK'⟩ : K') : ℝ), (((σ' ^ k.1) ⟨γ, hγK'⟩ : K') : ℝ)] := by
      ext r; rw [hmulK' r, map_mul]
      fin_cases r <;> simp [φk, wK', smul_eq_mul]
    have hμk_ne : (((σ' ^ k.1) ⟨μ, hμK'⟩ : K') : ℝ) ≠ 0 := by
      intro h0
      have hμk0 : (σ' ^ k.1) ⟨μ, hμK'⟩ = 0 := Subtype.ext h0
      have hμ0 : (⟨μ, hμK'⟩ : K') = 0 := (σ' ^ k.1).injective (hμk0.trans (map_zero _).symm)
      exact hμ_ne (congrArg Subtype.val hμ0)
    exact hlhs.trans (hrhs ▸ Submodule.span_singleton_smul_eq (IsUnit.mk0 _ hμk_ne) _)
  rcases transport_primeA3_witness hK hord' hgen' hαK' hβK' hγK'
      (subset_adjoin ℚ _ (by simp)) (subset_adjoin ℚ _ (by simp)) (subset_adjoin ℚ _ (by simp))
      hl''_K' with ⟨hgal, σ, hord, hgen, hl''_lines⟩
  exact mem_primeA3_iff.mpr ⟨l'', α, β, γ, hl'', hcf, hgal, σ, hord, hgen, hl''_lines⟩

/-- The cyclic quartic algebraic continued-fraction class `primeA3` is invariant under the natural
action of `GL_4(ℤ)`. -/
theorem mem_primeA3_map_glZ_iff (X : Matrix.GeneralLinearGroup (Fin 4) ℤ)
    (S : Set (Fin 4 → ℝ)) :
    glZLinearEquiv X '' S ∈ primeA3 ↔ S ∈ primeA3 := by
  refine ⟨fun h ↦ ?_, mem_primeA3_map_glZ X⟩
  have h' := mem_primeA3_map_glZ X⁻¹ h
  have hcomp : (glZLinearEquiv X⁻¹ : (Fin 4 → ℝ) → (Fin 4 → ℝ)) ∘ glZLinearEquiv X = id := by
    funext x
    change glZLinearEquiv X⁻¹ (glZLinearEquiv X x) = x
    rw [← glZLinearEquiv_symm, ContinuousLinearEquiv.symm_apply_apply]
  rwa [← Set.image_comp, hcomp, Set.image_id] at h'

private lemma degree_minpoly_eq_four_of_prime_generator {K : IntermediateField ℚ ℝ}
    [NumberField K] (hfinrank : Module.finrank ℚ K = 4) (σ : K ≃ₐ[ℚ] K)
    {αK βK γK : K} (hli : LinearIndependent ℚ (![1, (αK : ℝ), (βK : ℝ), (γK : ℝ)] : Fin 4 → ℝ))
    {i : Fin 7} (hβ : (βK : ℝ) = (σ αK : ℝ))
    (hγ : (γK : ℝ) = tildeGamma ⟨i.1, by omega⟩ (αK : ℝ) (σ (σ αK) : ℝ)) :
    (minpoly ℚ (αK : ℝ)).degree = 4 := by
  have hne01 : (σ αK : ℝ) ≠ (αK : ℝ) := fun heq ↦ by
    have hdep : ∑ r : Fin 4, (![0, 1, -1, 0] : Fin 4 → ℚ) r •
        (![1, (αK : ℝ), (βK : ℝ), (γK : ℝ)] : Fin 4 → ℝ) r = 0 := by
      simp [Fin.sum_univ_four, hβ, heq]
    exact one_ne_zero (α := ℚ) (Fintype.linearIndependent_iff.mp hli ![0, 1, -1, 0] hdep 1)
  have hne02 : (σ (σ αK) : ℝ) ≠ (αK : ℝ) := fun heq ↦ by
    rw [heq] at hγ
    have hcases : (γK : ℝ) = (αK : ℝ) ∨ (γK : ℝ) = (αK : ℝ) + 1 / 2 := by
      fin_cases i <;> simp only [tildeGamma_def] at hγ <;>
        [left; left; left; left; left; right; right] <;> linarith
    rcases hcases with h | h
    · have hdep : ∑ r : Fin 4, (![0, 1, 0, -1] : Fin 4 → ℚ) r •
          (![1, (αK : ℝ), (βK : ℝ), (γK : ℝ)] : Fin 4 → ℝ) r = 0 := by
        simp [Fin.sum_univ_four, h]
      exact one_ne_zero (α := ℚ) (Fintype.linearIndependent_iff.mp hli ![0, 1, 0, -1] hdep 1)
    · have hdep : ∑ r : Fin 4, (![1, 2, 0, -2] : Fin 4 → ℚ) r •
          (![1, (αK : ℝ), (βK : ℝ), (γK : ℝ)] : Fin 4 → ℝ) r = 0 := by
        simp only [Fin.sum_univ_four, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val, Rat.smul_def, Rat.cast_one, Rat.cast_ofNat, Rat.cast_zero,
          Rat.cast_neg, h]
        ring
      exact one_ne_zero (α := ℚ) (Fintype.linearIndependent_iff.mp hli ![1, 2, 0, -2] hdep 0)
  have hne12 : (σ (σ αK) : ℝ) ≠ (σ αK : ℝ) := fun heq ↦
    hne01 (congrArg K.val (σ.injective (Subtype.ext heq)))
  change (minpoly ℚ (K.val αK)).degree = 4
  rw [minpoly.algHom_eq K.val K.val.injective αK]
  have hint : IsIntegral ℚ αK := Algebra.IsIntegral.isIntegral αK
  let P : ℚ[X] := minpoly ℚ αK
  have hP_monic : P.Monic := minpoly.monic hint
  have hP_dvd : P.natDegree ∣ 4 := hfinrank ▸ minpoly.degree_dvd hint
  let Q : ℝ[X] := P.map (algebraMap ℚ ℝ)
  have hQ_monic : Q.Monic := hP_monic.map (algebraMap ℚ ℝ)
  have hQ_deg : Q.natDegree = P.natDegree := hP_monic.natDegree_map (algebraMap ℚ ℝ)
  have hroot : ∀ τ : K ≃ₐ[ℚ] K, Q.IsRoot (τ αK : ℝ) := fun τ ↦ by
    rw [Polynomial.IsRoot.def, Polynomial.eval_map, ← Polynomial.aeval_def,
      show (τ αK : ℝ) = (K.val.comp τ.toAlgHom) αK from rfl, Polynomial.aeval_algHom_apply,
      minpoly.aeval, map_zero]
  rcases Polynomial.dvd_iff_isRoot.mpr (hroot (AlgEquiv.refl)) with ⟨R₁, hQR₁⟩
  have hR₁_root : R₁.IsRoot (σ αK : ℝ) := by
    have hev : Q.eval (σ αK : ℝ) = 0 := hroot σ
    rw [hQR₁, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C] at hev
    exact (mul_eq_zero.mp hev).resolve_left (sub_ne_zero.mpr hne01)
  rcases Polynomial.dvd_iff_isRoot.mpr hR₁_root with ⟨R₂, hR₁R₂⟩
  have hR₂_root : R₂.IsRoot (σ (σ αK) : ℝ) := by
    have hev : Q.eval (σ (σ αK) : ℝ) = 0 := hroot (σ * σ)
    rw [hQR₁, hR₁R₂, Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_sub,
      Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_C] at hev
    have hmul0 := (mul_eq_zero.mp hev).resolve_left (sub_ne_zero.mpr hne02)
    exact (mul_eq_zero.mp hmul0).resolve_left (sub_ne_zero.mpr hne12)
  rcases Polynomial.dvd_iff_isRoot.mpr hR₂_root with ⟨R₃, hR₂R₃⟩
  let F : ℝ[X] := (Polynomial.X - Polynomial.C (αK : ℝ)) *
    (Polynomial.X - Polynomial.C (σ αK : ℝ)) * (Polynomial.X - Polynomial.C (σ (σ αK) : ℝ))
  have hF_dvd : F ∣ Q := ⟨R₃, by
    dsimp only [F]; rw [hQR₁, hR₁R₂, hR₂R₃]
    have hrefl : ((AlgEquiv.refl : K ≃ₐ[ℚ] K) αK : ℝ) = (αK : ℝ) := rfl
    rw [hrefl]; ring⟩
  have hF_deg : F.natDegree = 3 := by
    dsimp only [F]
    rw [((Polynomial.monic_X_sub_C _).mul (Polynomial.monic_X_sub_C _)).natDegree_mul
      (Polynomial.monic_X_sub_C _), (Polynomial.monic_X_sub_C _).natDegree_mul
      (Polynomial.monic_X_sub_C _), Polynomial.natDegree_X_sub_C, Polynomial.natDegree_X_sub_C,
      Polynomial.natDegree_X_sub_C]
  have h3_le : 3 ≤ P.natDegree := by
    rw [← hF_deg, ← hQ_deg]; exact Polynomial.natDegree_le_of_dvd hF_dvd hQ_monic.ne_zero
  have hle4 : P.natDegree ≤ 4 := Nat.le_of_dvd (by decide) hP_dvd
  have hdeg4 : P.natDegree = 4 := by
    interval_cases P.natDegree
    · exfalso; revert hP_dvd; decide
    · rfl
  change P.degree = 4
  rw [Polynomial.degree_eq_natDegree hP_monic.ne_zero, hdeg4]; rfl

private lemma primeCFClass_subset_primeA3 (i : Fin 7) : primeCFClass i ⊆ primeA3 := by
  intro S hS
  rcases mem_primeCFClass_iff.mp hS with
    ⟨l, α, β, γ, hl, hcf, hgal, σ, hord, hgen, hlines, _, _, _⟩
  exact mem_primeA3_iff.mpr ⟨l, α, β, γ, hl, hcf, hgal, σ, hord, hgen, hlines⟩

private lemma transport_cyclic_quartic_aut {K₁ K₂ : IntermediateField ℚ ℝ} (hK : K₁ = K₂)
    [hgal : IsGalois ℚ K₁] {σ₁ : K₁ ≃ₐ[ℚ] K₁} (hord : orderOf σ₁ = 4)
    (hgen : ∀ τ : K₁ ≃ₐ[ℚ] K₁, τ ∈ Subgroup.zpowers σ₁) (ω₁ : K₁) :
    IsGalois ℚ K₂ ∧ ∃ (σ₂ : K₂ ≃ₐ[ℚ] K₂) (ω₂ : K₂),
      orderOf σ₂ = 4 ∧ (∀ τ : K₂ ≃ₐ[ℚ] K₂, τ ∈ Subgroup.zpowers σ₂) ∧
      (ω₂ : ℝ) = (ω₁ : ℝ) ∧ (σ₂ ω₂ : ℝ) = (σ₁ ω₁ : ℝ) ∧
      (σ₂ (σ₂ ω₂) : ℝ) = (σ₁ (σ₁ ω₁) : ℝ) ∧
      (σ₂ (σ₂ (σ₂ ω₂)) : ℝ) = (σ₁ (σ₁ (σ₁ ω₁)) : ℝ) := by
  subst hK
  exact ⟨hgal, σ₁, ω₁, hord, hgen, rfl, rfl, rfl, rfl⟩

private lemma theorem4Condition_mp_orbitPrimeCFClass
    {l : Fin 4 → Submodule ℝ (Fin 4 → ℝ)} (hl : IsAlgebraicCF l)
    {α β γ : ℝ} (hl0 : l 0 = ℝ ∙ ![1, α, β, γ]) (i : Fin 7)
    (hcond : Theorem4Condition i α β γ) :
    continuedFraction l ∈ orbitPrimeCFClass i := by
  rcases (theorem4Condition_def i α β γ).mp hcond with ⟨hgal, σ, hord, hgen, ω, _, hvec, hpsi⟩
  let α' : ℝ := (ω : ℝ)
  let β' : ℝ := (σ ω : ℝ)
  let γ' : ℝ := tildeGamma ⟨i.1, by omega⟩ (ω : ℝ) (σ (σ ω) : ℝ)
  let K' := IntermediateField.adjoin ℚ ({α', β', γ'} : Set ℝ)
  have hK : IntermediateField.adjoin ℚ ({α, β, γ} : Set ℝ) = K' := adjoin_eq_of_vecEquiv hvec
  rcases (vecEquiv_def _ _).mp hvec with ⟨X, μ, hμ, hX⟩
  let l_map : Fin 4 → Submodule ℝ (Fin 4 → ℝ) :=
    fun k ↦ Submodule.map (glZLinearEquiv X).toLinearMap (l k)
  have hl_map : IsAlgebraicCF l_map := hl.map_glZ X
  have hl_map0 : l_map 0 = ℝ ∙ ![1, α', β', γ'] := by
    dsimp only [l_map]; rw [hl0, Submodule.map_span, Set.image_singleton]
    change ℝ ∙ (glZLinearEquiv X) ![1, α, β, γ] = ℝ ∙ ![1, α', β', γ']
    rw [hX]; exact Submodule.span_singleton_smul_eq (IsUnit.mk0 _ hμ) _
  obtain ⟨_, _, _, _, φ', hφ'_bij, _, hlines_map⟩ := exists_field_embeddings_vec4 hl_map hl_map0
  rcases transport_cyclic_quartic_aut hK hord hgen ω with
    ⟨hgal', σ', ω', hord', hgen', hω0, hω1, hω2, hω3⟩
  let ψ' : Fin 4 → (K' →+* ℝ) := fun k ↦ K'.val.toRingHom.comp (σ' ^ k.1).toAlgHom.toRingHom
  have hψ'_inj : Function.Injective ψ' := fun j k hjk ↦
    (bijective_pow_fin4 hord' hgen').1 <| AlgEquiv.ext fun x ↦ Subtype.ext (RingHom.congr_fun hjk x)
  let eφ : Fin 4 ≃ (K' →+* ℝ) := Equiv.ofBijective φ' hφ'_bij
  let π : Equiv.Perm (Fin 4) := Equiv.ofBijective (eφ.symm ∘ ψ')
    (Finite.injective_iff_bijective.mp (eφ.symm.injective.comp hψ'_inj))
  have hφπ : ∀ k : Fin 4, φ' (π k) = ψ' k := fun k ↦ by
    change eφ (eφ.symm (ψ' k)) = ψ' k; exact eφ.apply_symm_apply (ψ' k)
  let l' : Fin 4 → Submodule ℝ (Fin 4 → ℝ) := l_map ∘ π
  have hl' : IsAlgebraicCF l' := hl_map.comp_perm π
  have hcf : glZLinearEquiv X '' continuedFraction l = continuedFraction l' :=
    (glZLinearEquiv_image_continuedFraction X l).trans (continuedFraction_comp_perm l_map π).symm
  have hω'_eq : (⟨α', subset_adjoin ℚ _ (by simp)⟩ : K') = ω' := Subtype.ext hω0.symm
  have hβ' : β' = (σ' ⟨α', subset_adjoin ℚ _ (by simp)⟩ : ℝ) := by rw [hω'_eq, hω1]
  have hγ' : γ' = tildeGamma ⟨i.1, by omega⟩ α'
      (σ' (σ' ⟨α', subset_adjoin ℚ _ (by simp)⟩) : ℝ) := by rw [hω'_eq, hω2]
  have htr' : Algebra.trace ℚ K' ⟨α', subset_adjoin ℚ _ (by simp)⟩ = primeTraceVal i := by
    rw [hω'_eq]
    refine (trace_eq_primeTraceVal_iff hord' hgen' i ω').mpr ?_
    rwa [hω1, hω3, hω0, hω2]
  have hmem_prime : glZLinearEquiv X '' continuedFraction l ∈ primeCFClass i := by
    refine mem_primeCFClass_iff.mpr
      ⟨l', α', β', γ', hl', hcf, hgal', σ', hord', hgen', ?_, hβ', hγ', htr'⟩
    intro k; change l_map (π k) = _; rw [hlines_map (π k), hφπ k]; rfl
  exact mem_orbitPrimeCFClass_iff.mpr
    ⟨(mem_primeA3_map_glZ_iff X (continuedFraction l)).mp
      (primeCFClass_subset_primeA3 i hmem_prime), X, hmem_prime⟩

private lemma trace_eq_cyclic_shift {K : IntermediateField ℚ ℝ} [FiniteDimensional ℚ K]
    [IsGalois ℚ K] {σ : K ≃ₐ[ℚ] K} (hord : orderOf σ = 4)
    (hgen : ∀ τ : K ≃ₐ[ℚ] K, τ ∈ Subgroup.zpowers σ) (x : K) (m : Fin 4) :
    Algebra.trace ℚ K ((σ ^ m.1) x) = Algebra.trace ℚ K x := by
  apply Rat.cast_injective (α := ℝ)
  have hpow4 : σ ^ 4 = 1 := hord ▸ pow_orderOf_eq_one σ
  have hp4 : ∀ y : K, σ (σ (σ (σ y))) = y := fun y ↦ by change (σ ^ 4) y = y; rw [hpow4]; rfl
  rw [trace_eq_sum_cyclic_quartic hord hgen ((σ ^ m.1) x), trace_eq_sum_cyclic_quartic hord hgen x]
  fin_cases m
  · simp
  · simp [hp4]; ring
  · simp only [algEquiv_pow_two_apply, hp4]; ring
  · simp only [algEquiv_pow_three_apply, hp4]; ring

private lemma orbitPrimeCFClass_shift_coords {K' : IntermediateField ℚ ℝ}
    [FiniteDimensional ℚ K'] [IsGalois ℚ K']
    {σ' : K' ≃ₐ[ℚ] K'} (hord' : orderOf σ' = 4)
    (hgen' : ∀ τ : K' ≃ₐ[ℚ] K', τ ∈ Subgroup.zpowers σ')
    {αK' βK' γK' : K'} (i : Fin 7)
    (hβ' : (βK' : ℝ) = (σ' αK' : ℝ))
    (hγ' : (γK' : ℝ) = tildeGamma ⟨i.1, by omega⟩ (αK' : ℝ) (σ' (σ' αK') : ℝ))
    (htr' : Algebra.trace ℚ K' αK' = primeTraceVal i) (m : Fin 4) :
    (((σ' ^ m.1) βK' : K') : ℝ) = (σ' ((σ' ^ m.1) αK') : ℝ) ∧
      (((σ' ^ m.1) γK' : K') : ℝ) =
        tildeGamma ⟨i.1, by omega⟩ (((σ' ^ m.1) αK' : K') : ℝ)
          (σ' (σ' ((σ' ^ m.1) αK')) : ℝ) ∧
      (σ' ((σ' ^ m.1) αK') : ℝ) + (σ' (σ' (σ' ((σ' ^ m.1) αK'))) : ℝ) =
        tildePsiSum ⟨i.1, by omega⟩ (((σ' ^ m.1) αK' : K') : ℝ)
          (σ' (σ' ((σ' ^ m.1) αK')) : ℝ) := by
  have hcomm1 : (σ' ^ m.1) (σ' αK') = σ' ((σ' ^ m.1) αK') := by
    change ((σ' ^ m.1 * σ') αK') = (σ' * σ' ^ m.1) αK'
    rw [← pow_succ, ← pow_succ']
  have hcomm2 : (σ' ^ m.1) (σ' (σ' αK')) = σ' (σ' ((σ' ^ m.1) αK')) := by
    change ((σ' ^ m.1 * σ' ^ 2) αK') = ((σ' ^ 2 * σ' ^ m.1) αK')
    rw [← pow_add, ← pow_add, Nat.add_comm]
  refine ⟨by rw [show βK' = σ' αK' from Subtype.ext hβ', hcomm1], ?_, ?_⟩
  · have h := map_tildeGamma_prime (σ' ^ m.1) i hγ'
    rwa [hcomm2] at h
  · exact (trace_eq_primeTraceVal_iff hord' hgen' i ((σ' ^ m.1) αK')).mp
      ((trace_eq_cyclic_shift hord' hgen' αK' m).trans htr')

private lemma theorem4Condition_of_prime_witness
    {l : Fin 4 → Submodule ℝ (Fin 4 → ℝ)} (hl : IsAlgebraicCF l)
    {α β γ : ℝ} (hl0 : l 0 = ℝ ∙ ![1, α, β, γ]) (i : Fin 7)
    {K' : IntermediateField ℚ ℝ} [FiniteDimensional ℚ K'] [IsGalois ℚ K']
    (hfinrank' : Module.finrank ℚ K' = 4)
    {σ' : K' ≃ₐ[ℚ] K'} (hord' : orderOf σ' = 4)
    (hgen' : ∀ τ : K' ≃ₐ[ℚ] K', τ ∈ Subgroup.zpowers σ')
    (ω' : K') (hdeg_ω' : (minpoly ℚ (ω' : ℝ)).degree = 4)
    (hγmem : tildeGamma ⟨i.1, by omega⟩ (ω' : ℝ) (σ' (σ' ω') : ℝ) ∈ K')
    (hvec' : VecEquiv ![1, α, β, γ]
      ![1, (ω' : ℝ), (σ' ω' : ℝ), tildeGamma ⟨i.1, by omega⟩ (ω' : ℝ) (σ' (σ' ω') : ℝ)])
    (hpsi' : (σ' ω' : ℝ) + (σ' (σ' (σ' ω')) : ℝ) =
      tildePsiSum ⟨i.1, by omega⟩ (ω' : ℝ) (σ' (σ' ω') : ℝ)) :
    Theorem4Condition i α β γ := by
  let K := IntermediateField.adjoin ℚ ({α, β, γ} : Set ℝ)
  have hK_le : K ≤ K' := by
    dsimp only [K]
    rw [adjoin_eq_of_vecEquiv hvec']
    refine adjoin_le_iff.mpr ?_
    rintro x (rfl | rfl | rfl)
    · exact ω'.2
    · exact (σ' ω').2
    · exact hγmem
  obtain ⟨hNF, _⟩ := exists_field_embeddings_vec4 hl hl0
  have hfinrank : Module.finrank ℚ K = 4 := finrank_adjoin_vec4_of_algebraicCF hl hl0
  have hK : K' = K := (IntermediateField.eq_of_le_of_finrank_eq hK_le
    (hfinrank.trans hfinrank'.symm)).symm
  rcases transport_cyclic_quartic_aut hK hord' hgen' ω' with
    ⟨hgal, σ, ω, hord, hgen, hω0, hω1, hω2, hω3⟩
  refine (theorem4Condition_def i α β γ).mpr ⟨hgal, σ, hord, hgen, ω, ?_, ?_, ?_⟩
  · rwa [hω0]
  · rwa [hω0, hω1, hω2]
  · rwa [hω1, hω3, hω0, hω2]

private lemma orbitPrimeCFClass_mp_theorem4Condition
    {l : Fin 4 → Submodule ℝ (Fin 4 → ℝ)} (hl : IsAlgebraicCF l)
    {α β γ : ℝ} (hl0 : l 0 = ℝ ∙ ![1, α, β, γ]) (i : Fin 7)
    (horb : continuedFraction l ∈ orbitPrimeCFClass i) :
    Theorem4Condition i α β γ := by
  rcases mem_orbitPrimeCFClass_iff.mp horb with ⟨_, X, hmem_prime⟩
  rcases mem_primeCFClass_iff.mp hmem_prime with
    ⟨l', α', β', γ', hl', hcf, hgal', σ', hord', hgen', hl'_lines, hβ', hγ', htr'⟩
  let K' := IntermediateField.adjoin ℚ ({α', β', γ'} : Set ℝ)
  let αK' : K' := ⟨α', subset_adjoin ℚ _ (by simp)⟩
  let βK' : K' := ⟨β', subset_adjoin ℚ _ (by simp)⟩
  let γK' : K' := ⟨γ', subset_adjoin ℚ _ (by simp)⟩
  have hl'0 : l' 0 = ℝ ∙ ![1, α', β', γ'] := by simpa using hl'_lines 0
  obtain ⟨hNF', _, hli', _, _⟩ := exists_field_embeddings_vec4 hl' hl'0
  have hfinrank' : Module.finrank ℚ K' = 4 := finrank_adjoin_vec4_of_algebraicCF hl' hl'0
  have hli'_K' : LinearIndependent ℚ (![1, (αK' : ℝ), (βK' : ℝ), (γK' : ℝ)] : Fin 4 → ℝ) := hli'
  have hdeg_α' : (minpoly ℚ (αK' : ℝ)).degree = 4 :=
    degree_minpoly_eq_four_of_prime_generator hfinrank' σ'
      (αK := αK') (βK := βK') (γK := γK') hli'_K' (i := i) hβ' hγ'
  let l_map : Fin 4 → Submodule ℝ (Fin 4 → ℝ) :=
    fun k ↦ Submodule.map (glZLinearEquiv X).toLinearMap (l k)
  have hcf_map : continuedFraction l_map = continuedFraction l' :=
    (glZLinearEquiv_image_continuedFraction X l).symm.trans hcf
  rcases (continuedFraction_eq_iff (hl.map_glZ X).isIrrationalFrame
    hl'.isIrrationalFrame).mp hcf_map with ⟨π, hπ⟩
  let m : Fin 4 := π 0
  let bm : Fin 4 → ℝ := ![1, (((σ' ^ m.1) αK' : K') : ℝ),
    (((σ' ^ m.1) βK' : K') : ℝ), (((σ' ^ m.1) γK' : K') : ℝ)]
  have hl_map0 : l_map 0 = ℝ ∙ bm := (congrFun hπ 0).trans (hl'_lines m)
  have hXv_mem : glZLinearEquiv X ![1, α, β, γ] ∈ ℝ ∙ bm := by
    rw [← hl_map0]; change _ ∈ Submodule.map (glZLinearEquiv X).toLinearMap (l 0)
    rw [hl0]; exact ⟨![1, α, β, γ], Submodule.mem_span_singleton_self _, rfl⟩
  rcases Submodule.mem_span_singleton.mp hXv_mem with ⟨μ, hμ_eq⟩
  have hX : glZLinearEquiv X ![1, α, β, γ] = μ • bm := hμ_eq.symm
  have hμ_ne : μ ≠ 0 := fun h0 ↦ by
    have hv0 : (![1, α, β, γ] : Fin 4 → ℝ) = 0 :=
      (glZLinearEquiv X).injective (by rw [hX, h0, zero_smul, map_zero])
    exact (one_ne_zero : (1 : ℝ) ≠ 0) (by simpa using congrFun hv0 0)
  have hcoords := orbitPrimeCFClass_shift_coords hord' hgen'
    (αK' := αK') (βK' := βK') (γK' := γK') i hβ' hγ' htr' m
  rcases hcoords with ⟨hbm2, hbm3, hpsi'⟩
  have hbm_eq : bm = ![1, (((σ' ^ m.1) αK' : K') : ℝ), (σ' ((σ' ^ m.1) αK') : ℝ),
      tildeGamma ⟨i.1, by omega⟩ (((σ' ^ m.1) αK' : K') : ℝ)
        (σ' (σ' ((σ' ^ m.1) αK')) : ℝ)] := by
    dsimp only [bm]; rw [hbm2, hbm3]
  have hvec' : VecEquiv ![1, α, β, γ]
      ![1, (((σ' ^ m.1) αK' : K') : ℝ), (σ' ((σ' ^ m.1) αK') : ℝ),
        tildeGamma ⟨i.1, by omega⟩ (((σ' ^ m.1) αK' : K') : ℝ)
          (σ' (σ' ((σ' ^ m.1) αK')) : ℝ)] :=
    (vecEquiv_def _ _).mpr ⟨X, μ, hμ_ne, hbm_eq ▸ hX⟩
  have hdeg_ω' : (minpoly ℚ (((σ' ^ m.1) αK' : K') : ℝ)).degree = 4 := by
    have hmin_eq : minpoly ℚ (((σ' ^ m.1) αK' : K') : ℝ) = minpoly ℚ (αK' : ℝ) := by
      change minpoly ℚ (K'.val ((σ' ^ m.1) αK')) = minpoly ℚ (K'.val αK')
      rw [minpoly.algHom_eq K'.val K'.val.injective,
        minpoly.algHom_eq K'.val K'.val.injective, minpoly.algEquiv_eq]
    rw [hmin_eq]; exact hdeg_α'
  have hγmem : tildeGamma ⟨i.1, by omega⟩ (((σ' ^ m.1) αK' : K') : ℝ)
      (σ' (σ' ((σ' ^ m.1) αK')) : ℝ) ∈ K' := by
    rw [← hbm3]; exact ((σ' ^ m.1) γK').2
  exact theorem4Condition_of_prime_witness hl hl0 i hfinrank' hord' hgen'
    ((σ' ^ m.1) αK') hdeg_ω' hγmem hvec' hpsi'

/-- For any 3-dimensional algebraic continued fraction `CF(l)` with `l 0 = ℝ ∙ ![1, α, β, γ]` and
`i : Fin 7`, `Theorem4Condition i α β γ` holds if and only if `CF(l)` belongs to the `GL_4(ℤ)`-orbit
class `orbitPrimeCFClass i`. -/
theorem theorem4Condition_iff_mem_orbitPrimeCFClass
    {l : Fin 4 → Submodule ℝ (Fin 4 → ℝ)} (hl : IsAlgebraicCF l)
    {α β γ : ℝ} (hl0 : l 0 = ℝ ∙ ![1, α, β, γ]) (i : Fin 7) :
    Theorem4Condition i α β γ ↔ continuedFraction l ∈ orbitPrimeCFClass i :=
  ⟨theorem4Condition_mp_orbitPrimeCFClass hl hl0 i,
    orbitPrimeCFClass_mp_theorem4Condition hl hl0 i⟩

end Papers.arxiv_2212_04758
