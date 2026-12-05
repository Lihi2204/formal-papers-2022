module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abhibhav Garg, Rafael Oliveira, Akash
   Sengupta, "Robust Radical Sylvester-Gallai Theorem for Quadratics", arXiv:2203.05532,
   https://arxiv.org/abs/2203.05532. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Papers.arxiv_2203_05532.Defs

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Sort
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Order.ModularLattice
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring
import TauCeti.RingTheory.MvPolynomial.Homogeneous

/-!
# Preliminaries on Quadratic Forms, Linear Spaces, and Pencils (`prelim.tex`)

Formalizes the first half of Section 2 of `arXiv:2203.05532`:
* Irreducibility criteria for homogeneous linear and quadratic forms
  (`irreducible_of_mem_linearForms`, `irreducible_of_two_le_quadRank`).
* Uniqueness of `Lin(Q)` across all minimal representations (`minimal_repr_span_eq_linSpaceOld`),
  subalgebra characterization `Lin(Q) ≤ U ↔ Q ∈ K[U]` (`linSpaceOld_le_iff_mem_adjoin`),
  dimension bounds `finrank (linSpaceOld Q) ≤ 2 * quadRank Q` and `finrank (linSpace P) ≤ 8`, and
  **Lemma 2.5** (, `linSpaceOld_le_span_of_repr`).
* Symmetric bilinear matrix correspondence (**Remark 2.2**, `prelim.tex:24-26`,
  `quadRank_eq_polarMatrix_rank_div_two`), **Proposition 2.6**
  (, `card_pencil_quadRank_lt_le`), and **Remark 2.7**
  (, `quadRank_eq_two_and_linSpace_eq_of_two_rank_one_in_pencil`).
-/

public section

universe u v

namespace Papers.arxiv_2203_05532

open MvPolynomial PaperLib

section LinearEndomorphismsAndLinSpace

/-- `S_1` is spanned over `K` by the coordinate variables `{X i | i : σ}`. -/
theorem linearForms_eq_span_range_X (σ K : Type*) [CommSemiring K] :
    linearForms σ K = Submodule.span K (Set.range (X : σ → MvPolynomial σ K)) := by
  classical
  apply le_antisymm
  · intro ℓ hℓ
    have hℓ' : ℓ.IsHomogeneous 1 := hℓ
    rw [ℓ.as_sum]
    refine Submodule.sum_mem _ fun m hm ↦ ?_
    have hcoeff : ℓ.coeff m ≠ 0 := mem_support_iff.mp hm
    have hdeg : (m.sum fun _ c ↦ c) = 1 := by
      simpa [Finsupp.weight_apply, smul_eq_mul, mul_one] using hℓ' hcoeff
    have hdeg_supp : ∑ x ∈ m.support, m x = 1 := hdeg
    have hne : m.support.Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      simp [hemp] at hdeg_supp
    rcases hne with ⟨i, hi⟩
    have hmi : 0 < m i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
    have hm_single : m = Finsupp.single i 1 := by
      ext k
      by_cases hki : k = i
      · have hle : m i ≤ ∑ x ∈ m.support, m x :=
          Finset.single_le_sum (f := fun x ↦ m x) (fun _ _ ↦ Nat.zero_le _) hi
        rw [hki, Finsupp.single_eq_same]
        omega
      · rw [Finsupp.single_eq_of_ne hki]
        by_contra hmk
        have hk_mem : k ∈ m.support := Finsupp.mem_support_iff.mpr hmk
        have hpair : ({i, k} : Finset σ) ⊆ m.support := by
          intro z hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl <;> assumption
        have hsum_ge : ∑ z ∈ ({i, k} : Finset σ), m z ≤ ∑ z ∈ m.support, m z :=
          Finset.sum_le_sum_of_subset_of_nonneg hpair (fun _ _ _ ↦ Nat.zero_le _)
        have hne_ik : i ≠ k := Ne.symm hki
        rw [Finset.sum_pair hne_ik] at hsum_ge
        have hmk_pos : 0 < m k := Nat.pos_of_ne_zero hmk
        omega
    have hmon : monomial m (ℓ.coeff m) = (ℓ.coeff m) • X i := by
      rw [hm_single, X, smul_monomial, smul_eq_mul, mul_one]
    rw [hmon]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact isHomogeneous_X K i

/-- Any nonzero homogeneous degree-`1` polynomial over a field `K` is irreducible in
`MvPolynomial σ K`. -/
theorem irreducible_of_mem_linearForms {σ K : Type*} [Field K] {ℓ : MvPolynomial σ K}
    (hℓ : ℓ ∈ linearForms σ K) (hne : ℓ ≠ 0) : Irreducible ℓ := by
  have hℓ' : ℓ.IsHomogeneous 1 := hℓ
  refine MvPolynomial.irreducible_of_totalDegree_eq_one (hℓ'.totalDegree hne) ?_
  intro r hr
  by_cases hr0 : r = 0
  · subst hr0
    exfalso
    apply hne
    ext m
    simpa using hr m
  · exact IsUnit.mk0 r hr0

/-- No homogeneous quadratic form is a unit in `MvPolynomial σ K` over a nontrivial semiring. -/
theorem not_isUnit_of_mem_quadForms {σ K : Type*} [CommSemiring K] [Nontrivial K]
    {Q : MvPolynomial σ K} (hQ : Q ∈ quadForms σ K) : ¬ IsUnit Q := by
  rintro ⟨u, rfl⟩
  have hQ' : (u : MvPolynomial σ K).IsHomogeneous 2 := hQ
  have hc0 : constantCoeff (u : MvPolynomial σ K) = 0 := by
    rw [constantCoeff_eq]
    by_contra hne
    have hdeg := hQ' hne
    simp at hdeg
  have hmul : constantCoeff ((u : MvPolynomial σ K) * ((u⁻¹ : (MvPolynomial σ K)ˣ) :
      MvPolynomial σ K)) = 1 := by
    rw [Units.mul_inv, map_one]
  rw [map_mul, hc0, zero_mul] at hmul
  exact zero_ne_one hmul

/-- Over a field `K`, any quadratic form `Q ∈ S_2` with `2 ≤ quadRank Q` is irreducible in
`MvPolynomial σ K`. -/
theorem irreducible_of_two_le_quadRank {σ K : Type*} [Field K] {Q : MvPolynomial σ K}
    (hQ : Q ∈ quadForms σ K) (hrank : 2 ≤ quadRank Q) : Irreducible Q := by
  have hQ' : Q.IsHomogeneous 2 := hQ
  have hQ_ne : Q ≠ 0 := by
    rintro rfl
    simp at hrank
  refine ⟨not_isUnit_of_mem_quadForms hQ, ?_⟩
  intro A B hAB
  by_contra! hnot
  rcases hnot with ⟨hnA, hnB⟩
  have hA0 : A ≠ 0 := fun h0 ↦ hQ_ne (by rw [hAB, h0, zero_mul])
  have hB0 : B ≠ 0 := fun h0 ↦ hQ_ne (by rw [hAB, h0, mul_zero])
  have hAB_hom : (A * B).IsHomogeneous 2 := hAB ▸ hQ'
  have hAhom : A.IsHomogeneous A.totalDegree := hAB_hom.of_mul_left hB0
  have hBhom : B.IsHomogeneous B.totalDegree := hAB_hom.of_mul_right hA0
  have hdeg_sum : A.totalDegree + B.totalDegree = 2 := by
    have h1 := hQ'.totalDegree hQ_ne
    rw [hAB, totalDegree_mul_of_isDomain hA0 hB0] at h1
    exact h1
  have hAd_pos : 0 < A.totalDegree := by
    by_contra hle0
    have hd0 : A.totalDegree = 0 := by omega
    have hr : C (A.coeff 0) = A := (totalDegree_eq_zero_iff_eq_C.mp hd0).symm
    have hr0 : A.coeff 0 ≠ 0 := fun h0 ↦ hA0 (by rw [← hr, h0, map_zero])
    exact hnA (hr ▸ (IsUnit.mk0 (A.coeff 0) hr0).map C)
  have hBd_pos : 0 < B.totalDegree := by
    by_contra hle0
    have hd0 : B.totalDegree = 0 := by omega
    have hr : C (B.coeff 0) = B := (totalDegree_eq_zero_iff_eq_C.mp hd0).symm
    have hr0 : B.coeff 0 ≠ 0 := fun h0 ↦ hB0 (by rw [← hr, h0, map_zero])
    exact hnB (hr ▸ (IsUnit.mk0 (B.coeff 0) hr0).map C)
  have hAd1 : A.totalDegree = 1 := by omega
  have hBd1 : B.totalDegree = 1 := by omega
  have hA_lin : A ∈ linearForms σ K := by
    change A.IsHomogeneous 1
    rwa [← hAd1]
  have hB_lin : B ∈ linearForms σ K := by
    change B.IsHomogeneous 1
    rwa [← hBd1]
  have hle1 : quadRank Q ≤ 1 := hAB ▸ quadRank_mul_le_one hA_lin hB_lin
  omega

/-- Lift a `K`-linear endomorphism `π` of `S_1` to a `K`-algebra endomorphism of
`MvPolynomial σ K`. -/
noncomputable def liftLinearEnd {σ K : Type*} [CommSemiring K]
    (π : linearForms σ K →ₗ[K] linearForms σ K) :
    MvPolynomial σ K →ₐ[K] MvPolynomial σ K :=
  MvPolynomial.aeval fun i ↦ (π ⟨X i, isHomogeneous_X K i⟩).1

/-- `liftLinearEnd π` agrees with `π` on every `ℓ ∈ S_1`. -/
theorem liftLinearEnd_apply_mem {σ K : Type*} [CommSemiring K]
    (π : linearForms σ K →ₗ[K] linearForms σ K) {ℓ : MvPolynomial σ K}
    (hℓ : ℓ ∈ linearForms σ K) :
    liftLinearEnd π ℓ = (π ⟨ℓ, hℓ⟩).1 := by
  have hmem : ℓ ∈ Submodule.span K (Set.range (X : σ → MvPolynomial σ K)) := by
    rwa [← linearForms_eq_span_range_X]
  refine Submodule.span_induction (p := fun y _ ↦ ∀ hy : y ∈ linearForms σ K,
      liftLinearEnd π y = (π ⟨y, hy⟩).1)
    (fun y hy _ ↦ ?_)
    (fun h0 ↦ by
      have hz : (⟨0, h0⟩ : linearForms σ K) = 0 := rfl
      simp [hz])
    (fun x y hx hy ihx ihy hxy ↦ ?_)
    (fun c x hx ihx hcx ↦ ?_) hmem hℓ
  · rcases hy with ⟨i, rfl⟩
    simp [liftLinearEnd]
  · have hx' : x ∈ linearForms σ K := by rwa [linearForms_eq_span_range_X]
    have hy' : y ∈ linearForms σ K := by rwa [linearForms_eq_span_range_X]
    have hsplit : (⟨x + y, hxy⟩ : linearForms σ K) = ⟨x, hx'⟩ + ⟨y, hy'⟩ := rfl
    rw [map_add, ihx hx', ihy hy', hsplit, map_add, Submodule.coe_add]
  · have hx' : x ∈ linearForms σ K := by rwa [linearForms_eq_span_range_X]
    have hsmul : (⟨c • x, hcx⟩ : linearForms σ K) = c • ⟨x, hx'⟩ := rfl
    rw [AlgHom.map_smul_of_tower, ihx hx', hsmul, map_smul, Submodule.coe_smul_of_tower]

/-- `liftLinearEnd π` maps `S_1` into `S_1`. -/
theorem liftLinearEnd_mem_linearForms {σ K : Type*} [CommSemiring K]
    (π : linearForms σ K →ₗ[K] linearForms σ K) {ℓ : MvPolynomial σ K}
    (hℓ : ℓ ∈ linearForms σ K) :
    liftLinearEnd π ℓ ∈ linearForms σ K := by
  rw [liftLinearEnd_apply_mem π hℓ]
  exact (π ⟨ℓ, hℓ⟩).2

/-- `liftLinearEnd π` maps `S_2` into `S_2`. -/
theorem liftLinearEnd_mem_quadForms {σ K : Type*} [CommSemiring K]
    (π : linearForms σ K →ₗ[K] linearForms σ K) {Q : MvPolynomial σ K}
    (hQ : Q ∈ quadForms σ K) :
    liftLinearEnd π Q ∈ quadForms σ K := by
  rcases exists_quadRank_repr hQ with ⟨a, b, ha, hb, hQ_eq⟩
  rw [hQ_eq, map_sum]
  refine Submodule.sum_mem _ fun i _ ↦ ?_
  rw [map_mul]
  exact mul_mem_quadForms (liftLinearEnd_mem_linearForms π (ha i))
    (liftLinearEnd_mem_linearForms π (hb i))

/-- If `π` restricts to the identity on `U ≤ S_1`, then `liftLinearEnd π` fixes `K[U]` pointwise. -/
theorem liftLinearEnd_eq_self_of_mem_adjoin {σ K : Type*} [CommSemiring K]
    (π : linearForms σ K →ₗ[K] linearForms σ K)
    {U : Submodule K (MvPolynomial σ K)} (hU : U ≤ linearForms σ K)
    (hid : ∀ u (hu : u ∈ U), (π ⟨u, hU hu⟩).1 = u)
    {P : MvPolynomial σ K} (hP : P ∈ Algebra.adjoin K (U : Set (MvPolynomial σ K))) :
    liftLinearEnd π P = P := by
  refine Algebra.adjoin_induction (fun u hu ↦ ?_) (fun r ↦ ?_)
    (fun x y _ _ ihx ihy ↦ by rw [map_add, ihx, ihy])
    (fun x y _ _ ihx ihy ↦ by rw [map_mul, ihx, ihy]) hP
  · rw [liftLinearEnd_apply_mem π (hU hu), hid u hu]
  · exact AlgHom.commutes (liftLinearEnd π) r

private lemma exists_linearEnd_id_on_kill {σ K : Type*} [Field K]
    {U : Submodule K (MvPolynomial σ K)} (hU : U ≤ linearForms σ K)
    {v : MvPolynomial σ K} (hv : v ∈ linearForms σ K) (hvU : v ∉ U) :
    ∃ π : linearForms σ K →ₗ[K] linearForms σ K,
      (∀ u (hu : u ∈ U), (π ⟨u, hU hu⟩).1 = u) ∧ liftLinearEnd π v = 0 := by
  let V := linearForms σ K
  let U' : Submodule K V := U.comap V.subtype
  let v' : V := ⟨v, hv⟩
  have hv'U : v' ∉ U' := by simpa [U', v'] using hvU
  have hdisj : Disjoint (K ∙ v') U' := by
    rw [Submodule.disjoint_def]
    intro x hxv hxU
    rcases Submodule.mem_span_singleton.mp hxv with ⟨c, rfl⟩
    by_cases hc : c = 0
    · simp [hc]
    · exfalso
      exact hv'U ((Submodule.smul_mem_iff U' hc).mp hxU)
  rcases hdisj.exists_isCompl with ⟨W, hvW, hWU⟩
  have hUW : IsCompl U' W := hWU.symm
  let π : V →ₗ[K] V := U'.subtype.comp (U'.projectionOnto W hUW)
  refine ⟨π, ?_, ?_⟩
  · intro u hu
    have hu' : (⟨u, hU hu⟩ : V) ∈ U' := hu
    simp [π, Submodule.projectionOnto_apply_of_mem_left hUW hu']
  · rw [liftLinearEnd_apply_mem π hv]
    have hv'_mem : v' ∈ W := hvW (Submodule.mem_span_singleton_self v')
    have hzero : U'.projectionOnto W hUW v' = 0 :=
      Submodule.projectionOnto_apply_right hUW ⟨v', hv'_mem⟩
    simpa [π, v'] using congr_arg (fun z : U' ↦ (z : MvPolynomial σ K)) hzero

/-- Every minimal representation `Q = ∑_{i=1}^s a_i b_i` (`s = quadRank Q`) spans the exact
intrinsic linear space `linSpaceOld Q` (`prelim.tex:34-45`). -/
theorem minimal_repr_span_eq_linSpaceOld {σ K : Type*} [Field K] {Q : MvPolynomial σ K}
    {a b : Fin (quadRank Q) → MvPolynomial σ K}
    (hmin : IsQuadDecomp Q (quadRank Q) a b) :
    Submodule.span K (Set.range a ∪ Set.range b) = linSpaceOld Q := by
  rcases hmin with ⟨ha, hb, hQ_eq⟩
  apply le_antisymm
  · rw [le_linSpaceOld_iff]
    intro U hU hQU
    rw [Submodule.span_le]
    rintro v (⟨i₀, rfl⟩ | ⟨i₀, rfl⟩)
    · by_contra haU
      rcases exists_linearEnd_id_on_kill hU (ha i₀) haU with ⟨π, hid, hkill⟩
      have hfix : liftLinearEnd π Q = Q := liftLinearEnd_eq_self_of_mem_adjoin π hU hid hQU
      have hsum : Q = ∑ i ∈ Finset.univ.erase i₀,
          liftLinearEnd π (a i) * liftLinearEnd π (b i) := by
        calc
          Q = liftLinearEnd π Q := hfix.symm
          _ = ∑ i, liftLinearEnd π (a i) * liftLinearEnd π (b i) := by
            conv_lhs => rw [hQ_eq]
            simp [map_sum, map_mul]
          _ = liftLinearEnd π (a i₀) * liftLinearEnd π (b i₀) +
              ∑ i ∈ Finset.univ.erase i₀, liftLinearEnd π (a i) * liftLinearEnd π (b i) := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
          _ = ∑ i ∈ Finset.univ.erase i₀, liftLinearEnd π (a i) * liftLinearEnd π (b i) := by
            rw [hkill, zero_mul, zero_add]
      classical
      let S := (Finset.univ : Finset (Fin (quadRank Q))).erase i₀
      let e : Fin S.card ≃ {j // j ∈ S} := S.equivFin.symm
      have hcard_lt : S.card < quadRank Q := by
        have hpos : 1 ≤ quadRank Q := Fin.pos i₀
        rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin]
        omega
      have hle_S : quadRank Q ≤ S.card := by
        refine quadRank_le_of_repr
          (a := fun r ↦ liftLinearEnd π (a (e r).1))
          (b := fun r ↦ liftLinearEnd π (b (e r).1))
          ⟨fun r ↦ liftLinearEnd_mem_linearForms π (ha _),
            fun r ↦ liftLinearEnd_mem_linearForms π (hb _), ?_⟩
        conv_lhs => rw [hsum, ← Finset.sum_coe_sort S]
        exact (Equiv.sum_comp e fun j ↦ liftLinearEnd π (a j.1) * liftLinearEnd π (b j.1)).symm
      omega
    · by_contra hbU
      rcases exists_linearEnd_id_on_kill hU (hb i₀) hbU with ⟨π, hid, hkill⟩
      have hfix : liftLinearEnd π Q = Q := liftLinearEnd_eq_self_of_mem_adjoin π hU hid hQU
      have hsum : Q = ∑ i ∈ Finset.univ.erase i₀,
          liftLinearEnd π (a i) * liftLinearEnd π (b i) := by
        calc
          Q = liftLinearEnd π Q := hfix.symm
          _ = ∑ i, liftLinearEnd π (a i) * liftLinearEnd π (b i) := by
            conv_lhs => rw [hQ_eq]
            simp [map_sum, map_mul]
          _ = liftLinearEnd π (a i₀) * liftLinearEnd π (b i₀) +
              ∑ i ∈ Finset.univ.erase i₀, liftLinearEnd π (a i) * liftLinearEnd π (b i) := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
          _ = ∑ i ∈ Finset.univ.erase i₀, liftLinearEnd π (a i) * liftLinearEnd π (b i) := by
            rw [hkill, mul_zero, zero_add]
      classical
      let S := (Finset.univ : Finset (Fin (quadRank Q))).erase i₀
      let e : Fin S.card ≃ {j // j ∈ S} := S.equivFin.symm
      have hcard_lt : S.card < quadRank Q := by
        have hpos : 1 ≤ quadRank Q := Fin.pos i₀
        rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin]
        omega
      have hle_S : quadRank Q ≤ S.card := by
        refine quadRank_le_of_repr
          (a := fun r ↦ liftLinearEnd π (a (e r).1))
          (b := fun r ↦ liftLinearEnd π (b (e r).1))
          ⟨fun r ↦ liftLinearEnd_mem_linearForms π (ha _),
            fun r ↦ liftLinearEnd_mem_linearForms π (hb _), ?_⟩
        conv_lhs => rw [hsum, ← Finset.sum_coe_sort S]
        exact (Equiv.sum_comp e fun j ↦ liftLinearEnd π (a j.1) * liftLinearEnd π (b j.1)).symm
      omega
  · refine linSpaceOld_le_of_mem_adjoin ?_ ?_
    · rw [Submodule.span_le]
      rintro v (⟨i, rfl⟩ | ⟨i, rfl⟩)
      · exact ha i
      · exact hb i
    · suffices ∑ i, a i * b i ∈
          Algebra.adjoin K ((Submodule.span K (Set.range a ∪ Set.range b) : Submodule K _) :
            Set (MvPolynomial σ K)) by rwa [← hQ_eq] at this
      refine Subalgebra.sum_mem _ fun i _ ↦ Subalgebra.mul_mem _ ?_ ?_
      · exact Algebra.subset_adjoin (Submodule.subset_span (Or.inl ⟨i, rfl⟩))
      · exact Algebra.subset_adjoin (Submodule.subset_span (Or.inr ⟨i, rfl⟩))

/-- Convenience variant of `minimal_repr_span_eq_linSpaceOld` when `quadRank Q = r` is given as an
equality rather than definitionally in the index type. -/
theorem minimal_repr_span_eq_linSpaceOld_of_eq {σ K : Type*} [Field K] {Q : MvPolynomial σ K}
    {r : ℕ} {a b : Fin r → MvPolynomial σ K}
    (hdec : IsQuadDecomp Q r a b) (hr : quadRank Q = r) :
    Submodule.span K (Set.range a ∪ Set.range b) = linSpaceOld Q := by
  subst hr
  exact minimal_repr_span_eq_linSpaceOld hdec

/-- Every quadratic form `Q ∈ S_2` belongs to `K[Lin(Q)]`. -/
theorem mem_adjoin_linSpaceOld {σ K : Type*} [Field K] {Q : MvPolynomial σ K}
    (hQ : Q ∈ quadForms σ K) :
    Q ∈ Algebra.adjoin K (linSpaceOld Q : Set (MvPolynomial σ K)) := by
  rcases exists_quadRank_repr hQ with ⟨a, b, hmin⟩
  rw [← minimal_repr_span_eq_linSpaceOld hmin]
  rcases hmin with ⟨-, -, hQ_eq⟩
  suffices ∑ i, a i * b i ∈
      Algebra.adjoin K ((Submodule.span K (Set.range a ∪ Set.range b) : Submodule K _) :
        Set (MvPolynomial σ K)) by rwa [← hQ_eq] at this
  refine Subalgebra.sum_mem _ fun i _ ↦ Subalgebra.mul_mem _ ?_ ?_
  · exact Algebra.subset_adjoin (Submodule.subset_span (Or.inl ⟨i, rfl⟩))
  · exact Algebra.subset_adjoin (Submodule.subset_span (Or.inr ⟨i, rfl⟩))

/-- Subalgebra characterization of `Lin(Q)` (`[PS20a, Fact 2.14 & 2.15]`, `prelim.tex:46`,
`clean-ideals.tex:76`): for `Q ∈ S_2` and `U ≤ S_1`, `Lin(Q) ≤ U` iff `Q ∈ K[U]`. -/
theorem linSpaceOld_le_iff_mem_adjoin {σ K : Type*} [Field K] {Q : MvPolynomial σ K}
    (hQ : Q ∈ quadForms σ K) {U : Submodule K (MvPolynomial σ K)} (hU : U ≤ linearForms σ K) :
    linSpaceOld Q ≤ U ↔ Q ∈ Algebra.adjoin K (U : Set (MvPolynomial σ K)) := by
  constructor
  · intro hle
    exact Algebra.adjoin_mono hle (mem_adjoin_linSpaceOld hQ)
  · exact linSpaceOld_le_of_mem_adjoin hU

/-- **Lemma 2.5** (, `prelim.tex:54-56`):
If `Q = ∑_{i=1}^r x_i y_i` with `x_i, y_i ∈ S_1`, then `Lin(Q) ⊆ span{x_i, y_j | i, j ∈ [r]}`. -/
theorem linSpaceOld_le_span_of_repr {σ K : Type*} [CommSemiring K] {Q : MvPolynomial σ K} {r : ℕ}
    {x y : Fin r → MvPolynomial σ K} (h : IsQuadDecomp Q r x y) :
    linSpaceOld Q ≤ Submodule.span K (Set.range x ∪ Set.range y) := by
  rcases h with ⟨hx, hy, rfl⟩
  refine linSpaceOld_le_of_mem_adjoin ?_ ?_
  · rw [Submodule.span_le]
    rintro v (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · exact hx i
    · exact hy i
  · refine Subalgebra.sum_mem _ fun i _ ↦ Subalgebra.mul_mem _ ?_ ?_
    · exact Algebra.subset_adjoin (Submodule.subset_span (Or.inl ⟨i, rfl⟩))
    · exact Algebra.subset_adjoin (Submodule.subset_span (Or.inr ⟨i, rfl⟩))

/-- `Lin(Q)` is finite-dimensional of dimension at most `2 * quadRank Q`. -/
theorem finrank_linSpaceOld_le {σ K : Type*} [Field K] {Q : MvPolynomial σ K}
    (hQ : Q ∈ quadForms σ K) :
    Module.finrank K (linSpaceOld Q) ≤ 2 * quadRank Q := by
  classical
  rcases exists_quadRank_repr hQ with ⟨a, b, hmin⟩
  rw [← minimal_repr_span_eq_linSpaceOld hmin]
  let S : Finset (MvPolynomial σ K) := Finset.univ.image a ∪ Finset.univ.image b
  have hS_eq : (S : Set (MvPolynomial σ K)) = Set.range a ∪ Set.range b := by
    simp [S]
  rw [← hS_eq]
  have hfin : Module.Finite K (Submodule.span K (S : Set (MvPolynomial σ K))) :=
    Module.Finite.span_of_finite K S.finite_toSet
  calc
    Module.finrank K (Submodule.span K (S : Set (MvPolynomial σ K)))
        ≤ (S : Set (MvPolynomial σ K)).toFinset.card := finrank_span_le_card _
    _ = S.card := by simp
    _ ≤ (Finset.univ.image a).card + (Finset.univ.image b).card := Finset.card_union_le _ _
    _ ≤ (Finset.univ : Finset (Fin (quadRank Q))).card +
        (Finset.univ : Finset (Fin (quadRank Q))).card :=
      Nat.add_le_add Finset.card_image_le Finset.card_image_le
    _ = 2 * quadRank Q := by simp [two_mul]

/-- `Lin(Q)` is always a finite-dimensional `K`-module for `Q ∈ S_2`. -/
theorem finiteDimensional_linSpaceOld {σ K : Type*} [Field K] {Q : MvPolynomial σ K}
    (hQ : Q ∈ quadForms σ K) :
    FiniteDimensional K (linSpaceOld Q) := by
  rcases exists_quadRank_repr hQ with ⟨a, b, hmin⟩
  rw [← minimal_repr_span_eq_linSpaceOld hmin]
  exact FiniteDimensional.span_of_finite K
    ((Set.finite_range a).union (Set.finite_range b))

/-- `\mathbb{L}(P)` has dimension at most `8` for every linear or quadratic form `P`
(`prelim.tex:45`). -/
theorem finrank_linSpace_le {σ K : Type*} [Field K] {P : MvPolynomial σ K}
    (hP : P ∈ linearForms σ K ∨ P ∈ quadForms σ K) :
    Module.finrank K (linSpace P) ≤ 8 := by
  classical
  rcases hP with h1 | h2
  · rw [linSpace_of_mem_linearForms h1]
    calc
      Module.finrank K (Submodule.span K ({P} : Set (MvPolynomial σ K)))
          ≤ ({P} : Set (MvPolynomial σ K)).toFinset.card := finrank_span_le_card _
      _ ≤ 8 := by simp
  · rw [linSpace_of_mem_quadForms h2]
    by_cases hge5 : 5 ≤ quadRank P
    · have hite : (if 5 ≤ quadRank P then Submodule.span K {P} else linSpaceOld P) =
          Submodule.span K {P} := by split_ifs; rfl
      rw [hite]
      calc
        Module.finrank K (Submodule.span K ({P} : Set (MvPolynomial σ K)))
            ≤ ({P} : Set (MvPolynomial σ K)).toFinset.card := finrank_span_le_card _
        _ ≤ 8 := by simp
    · have hite : (if 5 ≤ quadRank P then Submodule.span K {P} else linSpaceOld P) =
          linSpaceOld P := by split_ifs; rfl
      rw [hite]
      have h1 := finrank_linSpaceOld_le h2
      omega

/-- Scaling by a nonzero constant `c ≠ 0` preserves `linSpaceOld`. -/
theorem linSpaceOld_smul {σ K : Type*} [Field K] {c : K} (hc : c ≠ 0) {Q : MvPolynomial σ K}
    (hQ : Q ∈ quadForms σ K) :
    linSpaceOld (c • Q) = linSpaceOld Q := by
  apply le_antisymm
  · rw [linSpaceOld_le_iff_mem_adjoin (Submodule.smul_mem _ c hQ) (linSpaceOld_le_linearForms hQ)]
    exact Subalgebra.smul_mem _ (mem_adjoin_linSpaceOld hQ) c
  · rw [linSpaceOld_le_iff_mem_adjoin hQ (linSpaceOld_le_linearForms (Submodule.smul_mem _ c hQ))]
    have hmem := Subalgebra.smul_mem _ (mem_adjoin_linSpaceOld (Submodule.smul_mem _ c hQ)) c⁻¹
    rwa [inv_smul_smul₀ hc] at hmem

/-- Scaling by a nonzero constant `c ≠ 0` preserves `linSpace`. -/
theorem linSpace_smul {σ K : Type*} [Field K] {c : K} (hc : c ≠ 0) {P : MvPolynomial σ K}
    (hP : P ∈ linearForms σ K ∨ P ∈ quadForms σ K) :
    linSpace (c • P) = linSpace P := by
  rcases hP with h1 | h2
  · rw [linSpace_of_mem_linearForms (Submodule.smul_mem _ c h1), linSpace_of_mem_linearForms h1]
    exact Submodule.span_singleton_smul_eq hc.isUnit P
  · rw [linSpace_of_mem_quadForms (Submodule.smul_mem _ c h2), linSpace_of_mem_quadForms h2,
      quadRank_smul hc h2, linSpaceOld_smul hc h2]
    split_ifs with hge5
    · exact Submodule.span_singleton_smul_eq hc.isUnit P
    · rfl

end LinearEndomorphismsAndLinSpace

section SymmetricMatrixAndPencils

/-- Evaluate a multivariate polynomial at a `K`-linear functional `ξ` on `MvPolynomial σ K` via
its values on the coordinate variables `X x`. -/
noncomputable def evalLinearFunctional {σ K : Type*} [CommSemiring K]
    (ξ : MvPolynomial σ K →ₗ[K] K) : MvPolynomial σ K →ₐ[K] K :=
  MvPolynomial.aeval fun x ↦ ξ (X x)

/-- `evalLinearFunctional ξ` agrees with `ξ` on every linear form `ℓ ∈ S_1`. -/
theorem evalLinearFunctional_apply_mem {σ K : Type*} [CommSemiring K]
    (ξ : MvPolynomial σ K →ₗ[K] K) {ℓ : MvPolynomial σ K} (hℓ : ℓ ∈ linearForms σ K) :
    evalLinearFunctional ξ ℓ = ξ ℓ := by
  have hmem : ℓ ∈ Submodule.span K (Set.range (X : σ → MvPolynomial σ K)) := by
    rwa [← linearForms_eq_span_range_X]
  refine Submodule.span_induction (p := fun y _ ↦ evalLinearFunctional ξ y = ξ y)
    (fun y hy ↦ ?_) (by simp)
    (fun x y _ _ ihx ihy ↦ by rw [map_add, map_add, ihx, ihy])
    (fun c x _ ihx ↦ by rw [AlgHom.map_smul_of_tower, map_smul, ihx]) hmem
  rcases hy with ⟨i, rfl⟩
  simp [evalLinearFunctional]

/-- Polarized symmetric matrix associated to a quadratic form `Q` with respect to a basis `b` of a
subspace `U ≤ S_1` and a linear projection `proj : MvPolynomial σ K →ₗ[K] U`
(`prelim.tex:24-26`). -/
noncomputable def quadPolarMatrix {σ K : Type*} [Field K] {m : ℕ}
    {U : Submodule K (MvPolynomial σ K)} (b : Module.Basis (Fin m) K U)
    (proj : MvPolynomial σ K →ₗ[K] U) (Q : MvPolynomial σ K) : Matrix (Fin m) (Fin m) K :=
  Matrix.of fun u v ↦
    let ξu := (b.coord u).comp proj
    let ξv := (b.coord v).comp proj
    (2 : K)⁻¹ * (evalLinearFunctional (ξu + ξv) Q -
      evalLinearFunctional ξu Q - evalLinearFunctional ξv Q)

private lemma quadPolarMatrix_isSymm {σ K : Type*} [Field K] {m : ℕ}
    {U : Submodule K (MvPolynomial σ K)} (b : Module.Basis (Fin m) K U)
    (proj : MvPolynomial σ K →ₗ[K] U) (Q : MvPolynomial σ K) :
    (quadPolarMatrix b proj Q).IsSymm := by
  ext u v
  simp only [Matrix.transpose_apply, quadPolarMatrix, Matrix.of_apply]
  rw [add_comm ((b.coord v).comp proj)]
  ring

private lemma quadPolarMatrix_add {σ K : Type*} [Field K] {m : ℕ}
    {U : Submodule K (MvPolynomial σ K)} (b : Module.Basis (Fin m) K U)
    (proj : MvPolynomial σ K →ₗ[K] U) (Q₁ Q₂ : MvPolynomial σ K) :
    quadPolarMatrix b proj (Q₁ + Q₂) = quadPolarMatrix b proj Q₁ + quadPolarMatrix b proj Q₂ := by
  ext u v
  simp only [quadPolarMatrix, Matrix.of_apply, Matrix.add_apply, map_add]
  ring

private lemma quadPolarMatrix_smul {σ K : Type*} [Field K] {m : ℕ}
    {U : Submodule K (MvPolynomial σ K)} (b : Module.Basis (Fin m) K U)
    (proj : MvPolynomial σ K →ₗ[K] U) (t : K) (Q : MvPolynomial σ K) :
    quadPolarMatrix b proj (t • Q) = t • quadPolarMatrix b proj Q := by
  ext u v
  simp only [quadPolarMatrix, Matrix.of_apply, Matrix.smul_apply, AlgHom.map_smul_of_tower,
    smul_eq_mul]
  ring

private lemma quadPolarMatrix_mul_linear {σ K : Type*} [Field K] {m : ℕ}
    {U : Submodule K (MvPolynomial σ K)} (hU : U ≤ linearForms σ K)
    (b : Module.Basis (Fin m) K U) (proj : MvPolynomial σ K →ₗ[K] U)
    (hproj : ∀ u : U, proj u.1 = u)
    {f g : MvPolynomial σ K} (hf : f ∈ U) (hg : g ∈ U) (u v : Fin m) :
    quadPolarMatrix b proj (f * g) u v =
      (2 : K)⁻¹ * (b.coord u ⟨f, hf⟩ * b.coord v ⟨g, hg⟩ +
        b.coord v ⟨f, hf⟩ * b.coord u ⟨g, hg⟩) := by
  simp only [quadPolarMatrix, Matrix.of_apply, map_mul,
    evalLinearFunctional_apply_mem _ (hU hf), evalLinearFunctional_apply_mem _ (hU hg),
    LinearMap.add_apply, LinearMap.comp_apply, hproj ⟨f, hf⟩, hproj ⟨g, hg⟩]
  ring

private lemma quadPolarMatrix_reconstruct {σ K : Type*} [Field K] [CharZero K] {m : ℕ}
    {U : Submodule K (MvPolynomial σ K)} (hU : U ≤ linearForms σ K)
    (b : Module.Basis (Fin m) K U) (proj : MvPolynomial σ K →ₗ[K] U)
    (hproj : ∀ u : U, proj u.1 = u)
    {Q : MvPolynomial σ K} (hQ : Q ∈ quadForms σ K) (hQU : linSpaceOld Q ≤ U) :
    ∑ u : Fin m, ∑ v : Fin m,
      (quadPolarMatrix b proj Q u v) • ((b u : MvPolynomial σ K) * (b v : MvPolynomial σ K)) =
      Q := by
  rcases exists_quadRank_repr hQ with ⟨a, c, hmin⟩
  have hspan_le : Submodule.span K (Set.range a ∪ Set.range c) ≤ U := by
    rwa [minimal_repr_span_eq_linSpaceOld hmin]
  rcases hmin with ⟨ha, hc, hQ_eq⟩
  have haU : ∀ i, a i ∈ U := fun i ↦ hspan_le (Submodule.subset_span (Or.inl ⟨i, rfl⟩))
  have hcU : ∀ i, c i ∈ U := fun i ↦ hspan_le (Submodule.subset_span (Or.inr ⟨i, rfl⟩))
  have hterm : ∀ (f g : MvPolynomial σ K) (hf : f ∈ U) (hg : g ∈ U),
      (∑ u : Fin m, ∑ v : Fin m, (quadPolarMatrix b proj (f * g) u v) •
        ((b u : MvPolynomial σ K) * (b v : MvPolynomial σ K))) = f * g := by
    intro f g hf hg
    simp_rw [quadPolarMatrix_mul_linear hU b proj hproj hf hg]
    have hsum_f : ∑ u : Fin m, b.coord u ⟨f, hf⟩ • (b u : MvPolynomial σ K) = f := by
      have hb_f := b.sum_repr ⟨f, hf⟩
      have hval := congr_arg Subtype.val hb_f
      rw [Submodule.coe_sum] at hval
      simpa only [Submodule.coe_smul_of_tower, Module.Basis.coord_apply] using hval
    have hsum_g : ∑ v : Fin m, b.coord v ⟨g, hg⟩ • (b v : MvPolynomial σ K) = g := by
      have hb_g := b.sum_repr ⟨g, hg⟩
      have hval := congr_arg Subtype.val hb_g
      rw [Submodule.coe_sum] at hval
      simpa only [Submodule.coe_smul_of_tower, Module.Basis.coord_apply] using hval
    have hprod1 : (∑ u : Fin m, ∑ v : Fin m,
        (b.coord u ⟨f, hf⟩ * b.coord v ⟨g, hg⟩) •
          ((b u : MvPolynomial σ K) * (b v : MvPolynomial σ K))) = f * g := by
      calc
        _ = (∑ u : Fin m, b.coord u ⟨f, hf⟩ • (b u : MvPolynomial σ K)) *
            (∑ v : Fin m, b.coord v ⟨g, hg⟩ • (b v : MvPolynomial σ K)) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun v _ ↦ ?_
          rw [smul_mul_smul_comm]
        _ = f * g := by rw [hsum_f, hsum_g]
    have hprod2 : (∑ u : Fin m, ∑ v : Fin m,
        (b.coord v ⟨f, hf⟩ * b.coord u ⟨g, hg⟩) •
          ((b u : MvPolynomial σ K) * (b v : MvPolynomial σ K))) = f * g := by
      rw [Finset.sum_comm]
      calc
        _ = (∑ v : Fin m, b.coord v ⟨f, hf⟩ • (b v : MvPolynomial σ K)) *
            (∑ u : Fin m, b.coord u ⟨g, hg⟩ • (b u : MvPolynomial σ K)) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun v _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          rw [smul_mul_smul_comm, mul_comm (b u : MvPolynomial σ K)]
        _ = f * g := by rw [hsum_f, hsum_g]
    have htwo : (2 : K) ≠ 0 := two_ne_zero
    calc
      ∑ u : Fin m, ∑ v : Fin m,
          ((2 : K)⁻¹ * (b.coord u ⟨f, hf⟩ * b.coord v ⟨g, hg⟩ +
            b.coord v ⟨f, hf⟩ * b.coord u ⟨g, hg⟩)) •
          ((b u : MvPolynomial σ K) * (b v : MvPolynomial σ K))
        = (2 : K)⁻¹ • (∑ u : Fin m, ∑ v : Fin m,
            (b.coord u ⟨f, hf⟩ * b.coord v ⟨g, hg⟩) •
              ((b u : MvPolynomial σ K) * (b v : MvPolynomial σ K)) +
          ∑ u : Fin m, ∑ v : Fin m,
            (b.coord v ⟨f, hf⟩ * b.coord u ⟨g, hg⟩) •
              ((b u : MvPolynomial σ K) * (b v : MvPolynomial σ K))) := by
        rw [← Finset.sum_add_distrib, Finset.smul_sum]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [← Finset.sum_add_distrib, Finset.smul_sum]
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        rw [← add_smul, smul_smul]
      _ = (2 : K)⁻¹ • (f * g + f * g) := by rw [hprod1, hprod2]
      _ = (2 : K)⁻¹ • ((2 : K) • (f * g)) := by rw [two_smul]
      _ = f * g := inv_smul_smul₀ htwo (f * g)
  conv_rhs => rw [hQ_eq]
  have hmat_sum : quadPolarMatrix b proj Q =
      ∑ i : Fin (quadRank Q), quadPolarMatrix b proj (a i * c i) := by
    conv_lhs => rw [hQ_eq]
    induction (Finset.univ : Finset (Fin (quadRank Q))) using Finset.cons_induction with
    | empty =>
      ext u v
      simp [quadPolarMatrix]
    | cons i s his ih =>
      rw [Finset.sum_cons, Finset.sum_cons, quadPolarMatrix_add, ih]
  calc
    ∑ u : Fin m, ∑ v : Fin m,
        (quadPolarMatrix b proj Q u v) • ((b u : MvPolynomial σ K) * (b v : MvPolynomial σ K))
      = ∑ i : Fin (quadRank Q), ∑ u : Fin m, ∑ v : Fin m,
          (quadPolarMatrix b proj (a i * c i) u v) •
            ((b u : MvPolynomial σ K) * (b v : MvPolynomial σ K)) := by
      rw [hmat_sum]
      simp_rw [Matrix.sum_apply, Finset.sum_smul]
      conv_lhs =>
        arg 2
        ext u
        rw [Finset.sum_comm]
      rw [Finset.sum_comm]
    _ = ∑ i : Fin (quadRank Q), a i * c i :=
      Finset.sum_congr rfl fun i _ ↦ hterm (a i) (c i) (haU i) (hcU i)

private lemma rank_quadPolarMatrix_le_two_mul_quadRank {σ K : Type*} [Field K] {m : ℕ}
    {U : Submodule K (MvPolynomial σ K)} (hU : U ≤ linearForms σ K)
    (b : Module.Basis (Fin m) K U) (proj : MvPolynomial σ K →ₗ[K] U)
    (hproj : ∀ u : U, proj u.1 = u)
    {Q : MvPolynomial σ K} (hQ : Q ∈ quadForms σ K) (hQU : linSpaceOld Q ≤ U) :
    (quadPolarMatrix b proj Q).rank ≤ 2 * quadRank Q := by
  classical
  rcases exists_quadRank_repr hQ with ⟨a, c, hmin⟩
  have hspan_le : Submodule.span K (Set.range a ∪ Set.range c) ≤ U := by
    rwa [minimal_repr_span_eq_linSpaceOld hmin]
  rcases hmin with ⟨ha, hc, hQ_eq⟩
  have haU : ∀ i, a i ∈ U := fun i ↦ hspan_le (Submodule.subset_span (Or.inl ⟨i, rfl⟩))
  have hcU : ∀ i, c i ∈ U := fun i ↦ hspan_le (Submodule.subset_span (Or.inr ⟨i, rfl⟩))
  let va : Fin (quadRank Q) → (Fin m → K) := fun i u ↦ b.coord u ⟨a i, haU i⟩
  let vc : Fin (quadRank Q) → (Fin m → K) := fun i u ↦ b.coord u ⟨c i, hcU i⟩
  let S : Finset (Fin m → K) := Finset.univ.image va ∪ Finset.univ.image vc
  have hcol_le : Submodule.span K (Set.range (quadPolarMatrix b proj Q).col) ≤
      Submodule.span K (S : Set (Fin m → K)) := by
    rw [Submodule.span_le]
    rintro _ ⟨v, rfl⟩
    have hmat_sum : quadPolarMatrix b proj Q =
        ∑ i : Fin (quadRank Q), quadPolarMatrix b proj (a i * c i) := by
      conv_lhs => rw [hQ_eq]
      induction (Finset.univ : Finset (Fin (quadRank Q))) using Finset.cons_induction with
      | empty =>
        ext u w
        simp [quadPolarMatrix]
      | cons i s his ih =>
        rw [Finset.sum_cons, Finset.sum_cons, quadPolarMatrix_add, ih]
    have hcol_eq : (quadPolarMatrix b proj Q).col v =
        ∑ i : Fin (quadRank Q),
          (((2 : K)⁻¹ * vc i v) • va i + ((2 : K)⁻¹ * va i v) • vc i) := by
      ext u
      simp only [Matrix.col_apply, hmat_sum, Matrix.sum_apply, Finset.sum_apply,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        quadPolarMatrix_mul_linear hU b proj hproj (haU _) (hcU _)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [va, vc]
      ring
    rw [hcol_eq]
    refine Submodule.sum_mem _ fun i _ ↦ Submodule.add_mem _ ?_ ?_
    · refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
      simp [S]
    · refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
      simp [S]
  rw [Matrix.rank_eq_finrank_span_cols]
  have hfin : Module.Finite K (Submodule.span K (S : Set (Fin m → K))) :=
    Module.Finite.span_of_finite K S.finite_toSet
  calc
    Module.finrank K (Submodule.span K (Set.range (quadPolarMatrix b proj Q).col))
        ≤ Module.finrank K (Submodule.span K (S : Set (Fin m → K))) :=
      Submodule.finrank_mono hcol_le
    _ ≤ (S : Set (Fin m → K)).toFinset.card := finrank_span_le_card _
    _ = S.card := by simp
    _ ≤ (Finset.univ.image va).card + (Finset.univ.image vc).card := Finset.card_union_le _ _
    _ ≤ (Finset.univ : Finset (Fin (quadRank Q))).card +
        (Finset.univ : Finset (Fin (quadRank Q))).card :=
      Nat.add_le_add Finset.card_image_le Finset.card_image_le
    _ = 2 * quadRank Q := by simp [two_mul]

private lemma quadRank_sum_squares_le {σ K : Type*} [Field K] [IsAlgClosed K] :
    ∀ (r : ℕ) (c : Fin r → K) (ℓ : Fin r → MvPolynomial σ K),
      (∀ i, ℓ i ∈ linearForms σ K) →
      quadRank (∑ i : Fin r, c i • (ℓ i ^ 2)) ≤ (r + 1) / 2
  | 0, _, _, _ => by simp
  | 1, c, ℓ, hℓ => by
    rcases IsAlgClosed.isSquare (c 0) with ⟨s, hs⟩
    have heq : (∑ i : Fin 1, c i • (ℓ i ^ 2)) = (s • ℓ 0) * (s • ℓ 0) := by
      simp only [Fin.sum_univ_one, hs, sq, Algebra.smul_def, map_mul]
      ring
    rw [heq]
    exact quadRank_mul_le_one (Submodule.smul_mem _ s (hℓ 0)) (Submodule.smul_mem _ s (hℓ 0))
  | r + 2, c, ℓ, hℓ => by
    rcases IsAlgClosed.isSquare (c 0) with ⟨s₀, hs₀⟩
    rcases IsAlgClosed.isSquare (-c 1) with ⟨s₁, hs₁⟩
    let c' : Fin r → K := fun j ↦ c j.succ.succ
    let ℓ' : Fin r → MvPolynomial σ K := fun j ↦ ℓ j.succ.succ
    have hsplit : (∑ i : Fin (r + 2), c i • (ℓ i ^ 2)) =
        ((s₀ • ℓ 0 + s₁ • ℓ 1) * (s₀ • ℓ 0 - s₁ • ℓ 1)) +
        ∑ j : Fin r, c' j • (ℓ' j ^ 2) := by
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ, ← add_assoc]
      congr 1
      have hsucc : Fin.succ (0 : Fin (r + 1)) = (1 : Fin (r + 2)) := rfl
      rw [hsucc]
      have hc0 : c 0 = s₀ * s₀ := hs₀
      have hc1 : c 1 = -(s₁ * s₁) := by linear_combination -hs₁
      rw [hc0, hc1]
      simp only [Algebra.smul_def, map_neg, map_mul]
      ring
    have h1_mem : (s₀ • ℓ 0 + s₁ • ℓ 1) * (s₀ • ℓ 0 - s₁ • ℓ 1) ∈ quadForms σ K :=
      mul_mem_quadForms
        (Submodule.add_mem _ (Submodule.smul_mem _ _ (hℓ 0)) (Submodule.smul_mem _ _ (hℓ 1)))
        (Submodule.sub_mem _ (Submodule.smul_mem _ _ (hℓ 0)) (Submodule.smul_mem _ _ (hℓ 1)))
    have h2_mem : (∑ j : Fin r, c' j • (ℓ' j ^ 2)) ∈ quadForms σ K :=
      Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (sq_mem_quadForms (hℓ _))
    rw [hsplit]
    have hadd := quadRank_add_le h1_mem h2_mem
    have hp1 : quadRank ((s₀ • ℓ 0 + s₁ • ℓ 1) * (s₀ • ℓ 0 - s₁ • ℓ 1)) ≤ 1 :=
      quadRank_mul_le_one
        (Submodule.add_mem _ (Submodule.smul_mem _ _ (hℓ 0)) (Submodule.smul_mem _ _ (hℓ 1)))
        (Submodule.sub_mem _ (Submodule.smul_mem _ _ (hℓ 0)) (Submodule.smul_mem _ _ (hℓ 1)))
    have hih := quadRank_sum_squares_le r c' ℓ' (fun j ↦ hℓ j.succ.succ)
    omega

private lemma exists_sum_squares_of_isSymm {σ K : Type*} [Field K] [CharZero K] {m : ℕ} :
    ∀ (r : ℕ) (M : Matrix (Fin m) (Fin m) K),
      M.IsSymm → M.rank = r →
      ∀ (e : Fin m → MvPolynomial σ K), (∀ u, e u ∈ linearForms σ K) →
      ∃ (c : Fin r → K) (ℓ : Fin r → MvPolynomial σ K),
        (∀ i, ℓ i ∈ linearForms σ K) ∧
        (∑ u : Fin m, ∑ v : Fin m, M u v • (e u * e v)) = ∑ i : Fin r, c i • (ℓ i ^ 2) := by
  intro r
  induction r with
  | zero =>
    intro M _ hrank0 e _
    have hM0 : M = 0 := by
      rw [Matrix.rank_eq_finrank_span_cols] at hrank0
      have hbot : Submodule.span K (Set.range M.col) = ⊥ :=
        Submodule.finrank_eq_zero.mp hrank0
      ext u v
      have hmem : M.col v ∈ Submodule.span K (Set.range M.col) :=
        Submodule.subset_span ⟨v, rfl⟩
      rw [hbot, Submodule.mem_bot] at hmem
      exact congr_fun hmem u
    refine ⟨Fin.elim0, Fin.elim0, fun i ↦ Fin.elim0 i, ?_⟩
    simp [hM0]
  | succ r ih =>
    intro M hsymm hrank e he
    have hM_ne : M ≠ 0 := by
      rintro rfl
      simp at hrank
    have hex_diag : ∃ (M' : Matrix (Fin m) (Fin m) K) (e' : Fin m → MvPolynomial σ K) (k : Fin m),
        (∀ u, e' u ∈ linearForms σ K) ∧ M'.IsSymm ∧ M'.rank = r + 1 ∧ M' k k ≠ 0 ∧
        (∑ u : Fin m, ∑ v : Fin m, M u v • (e u * e v)) =
          ∑ u : Fin m, ∑ v : Fin m, M' u v • (e' u * e' v) := by
      by_cases hdiag : ∃ k : Fin m, M k k ≠ 0
      · rcases hdiag with ⟨k, hkk⟩
        exact ⟨M, e, k, he, hsymm, hrank, hkk, rfl⟩
      · push Not at hdiag
        have hoff : ∃ j k : Fin m, j ≠ k ∧ M j k ≠ 0 := by
          by_contra! hall0
          apply hM_ne
          ext u v
          by_cases huv : u = v
          · subst huv; exact hdiag u
          · exact hall0 u v huv
        rcases hoff with ⟨j, k, hjk, hMjk⟩
        let E : Matrix (Fin m) (Fin m) K := Matrix.of fun u v ↦ if u = k ∧ v = j then 1 else 0
        let P : Matrix (Fin m) (Fin m) K := 1 + E
        let Pinv : Matrix (Fin m) (Fin m) K := 1 - E
        have hEE : E * E = 0 := by
          ext u v
          rw [Matrix.mul_apply]
          refine Finset.sum_eq_zero fun w _ ↦ ?_
          simp only [E, Matrix.of_apply]
          by_cases hwj : w = j
          · subst hwj
            simp [hjk]
          · simp [hwj]
        have hPPinv : P * Pinv = 1 := by
          dsimp only [P, Pinv]
          calc
            (1 + E) * (1 - E) = 1 - E + E - E * E := by noncomm_ring
            _ = 1 := by rw [hEE]; abel
        have hP_det : IsUnit P.det := by
          refine isUnit_iff_exists_inv.mpr ⟨Pinv.det, ?_⟩
          rw [← Matrix.det_mul, hPPinv, Matrix.det_one]
        have hPt_det : IsUnit P.transpose.det := by rwa [Matrix.det_transpose]
        let M' : Matrix (Fin m) (Fin m) K := P.transpose * M * P
        let e' : Fin m → MvPolynomial σ K := fun x ↦ ∑ u, Pinv x u • e u
        have he' : ∀ x, e' x ∈ linearForms σ K :=
          fun x ↦ Submodule.sum_mem _ fun u _ ↦ Submodule.smul_mem _ _ (he u)
        have hM'_symm : M'.IsSymm := by
          rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
            hsymm.eq, ← mul_assoc]
        have hM'_rank : M'.rank = r + 1 := by
          dsimp only [M']
          rw [Matrix.rank_mul_eq_left_of_isUnit_det P _ hP_det,
            Matrix.rank_mul_eq_right_of_isUnit_det P.transpose M hPt_det, hrank]
        have hM'_jj : M' j j ≠ 0 := by
          have hval : M' j j = 2 * M j k := by
            have hPj : ∀ u, P u j = (if u = j then 1 else 0) + (if u = k then 1 else 0) := by
              intro u
              simp [P, E, Matrix.one_apply]
            have hcalc : M' j j = ∑ u, P u j * ∑ v, M u v * P v j := by
              simp [M', Matrix.mul_apply, mul_assoc, Finset.mul_sum]
            rw [hcalc]
            simp_rw [hPj, add_mul, Finset.sum_add_distrib, mul_add, Finset.sum_add_distrib]
            simp only [ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero,
              Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
            have hMkj : M k j = M j k := hsymm.apply j k
            rw [hdiag j, hdiag k, hMkj]
            ring
          rw [hval]
          exact mul_ne_zero two_ne_zero hMjk
        have he_rec : ∀ a : Fin m, ∑ x, P a x • e' x = e a := by
          intro a
          simp only [e', Finset.smul_sum, smul_smul]
          rw [Finset.sum_comm]
          calc
            ∑ u, ∑ x, (P a x * Pinv x u) • e u
                = ∑ u, ((P * Pinv) a u) • e u := by
              refine Finset.sum_congr rfl fun u _ ↦ ?_
              rw [← Finset.sum_smul, Matrix.mul_apply]
            _ = ∑ u, ((1 : Matrix (Fin m) (Fin m) K) a u) • e u := by rw [hPPinv]
            _ = e a := by simp [Matrix.one_apply]
        have hsum_eq : (∑ a, ∑ b, M a b • (e a * e b)) = ∑ x, ∑ y, M' x y • (e' x * e' y) := by
          have hM'_entry : ∀ x y, M' x y = ∑ a, ∑ b, P a x * M a b * P b y := by
            intro x y
            simp only [M', Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
            exact Finset.sum_comm
          calc
            ∑ a, ∑ b, M a b • (e a * e b)
                = ∑ a, ∑ b, ∑ x, ∑ y, (P a x * M a b * P b y) • (e' x * e' y) := by
              refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
              rw [← he_rec a, ← he_rec b, Finset.sum_mul, Finset.smul_sum]
              refine Finset.sum_congr rfl fun x _ ↦ ?_
              rw [Finset.mul_sum, Finset.smul_sum]
              refine Finset.sum_congr rfl fun y _ ↦ ?_
              rw [smul_mul_smul_comm, smul_smul]
              congr 1
              ring
            _ = ∑ a, ∑ x, ∑ b, ∑ y, (P a x * M a b * P b y) • (e' x * e' y) :=
              Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
            _ = ∑ x, ∑ a, ∑ b, ∑ y, (P a x * M a b * P b y) • (e' x * e' y) := Finset.sum_comm
            _ = ∑ x, ∑ y, ∑ a, ∑ b, (P a x * M a b * P b y) • (e' x * e' y) := by
              refine Finset.sum_congr rfl fun _ _ ↦ ?_
              exact (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans Finset.sum_comm
            _ = ∑ x, ∑ y, M' x y • (e' x * e' y) := by
              refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
              rw [hM'_entry x y, Finset.sum_smul]
              exact Finset.sum_congr rfl fun a _ ↦ (Finset.sum_smul).symm
        exact ⟨M', e', j, he', hM'_symm, hM'_rank, hM'_jj, hsum_eq⟩
    rcases hex_diag with ⟨M', e', k, he', hM'_symm, hM'_rank, hd_ne, hsum_M'⟩
    let d : K := M' k k
    let ℓ₀ : MvPolynomial σ K := d⁻¹ • ∑ v, M' k v • e' v
    have hℓ₀ : ℓ₀ ∈ linearForms σ K :=
      Submodule.smul_mem _ _ (Submodule.sum_mem _ fun v _ ↦ Submodule.smul_mem _ _ (he' v))
    let M'' : Matrix (Fin m) (Fin m) K :=
      Matrix.of fun u v ↦ M' u v - d⁻¹ * M' k u * M' k v
    have hM''_symm : M''.IsSymm := by
      ext u v
      simp only [Matrix.transpose_apply, M'', Matrix.of_apply]
      have huv : M' v u = M' u v := hM'_symm.apply u v
      rw [huv]
      ring
    have hpeel : (∑ u, ∑ v, M' u v • (e' u * e' v)) =
        d • (ℓ₀ ^ 2) + ∑ u, ∑ v, M'' u v • (e' u * e' v) := by
      have hsq : d • (ℓ₀ ^ 2) =
          ∑ u, ∑ v, (d⁻¹ * M' k u * M' k v) • (e' u * e' v) := by
        dsimp only [ℓ₀]
        rw [sq, smul_mul_smul_comm, smul_smul]
        have hd_inv : d * (d⁻¹ * d⁻¹) = d⁻¹ := by field_simp
        rw [hd_inv, Finset.sum_mul, Finset.smul_sum]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [Finset.mul_sum, Finset.smul_sum]
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        rw [smul_mul_smul_comm, smul_smul]
        congr 1
        ring
      rw [hsq, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      simp only [M'', Matrix.of_apply, ← add_smul]
      congr 1
      ring
    have hM''_rank : M''.rank = r := by
      have hspan_eq : Submodule.span K (Set.range M'.col) =
          (K ∙ M'.col k) ⊔ Submodule.span K (Set.range M''.col) := by
        apply le_antisymm
        · rw [Submodule.span_le]
          rintro _ ⟨v, rfl⟩
          have hcol : M'.col v = (d⁻¹ * M' k v) • M'.col k + M''.col v := by
            ext u
            simp only [Matrix.col_apply, M'', Matrix.of_apply, Pi.add_apply, Pi.smul_apply,
              smul_eq_mul]
            have hku : M' u k = M' k u := hM'_symm.apply k u
            rw [hku]
            ring
          rw [hcol]
          exact Submodule.add_mem_sup (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
            (Submodule.subset_span ⟨v, rfl⟩)
        · rw [sup_le_iff]
          refine ⟨?_, ?_⟩
          · rw [Submodule.span_le, Set.singleton_subset_iff]
            exact Submodule.subset_span ⟨k, rfl⟩
          · rw [Submodule.span_le]
            rintro _ ⟨v, rfl⟩
            have hcol : M''.col v = M'.col v - (d⁻¹ * M' k v) • M'.col k := by
              ext u
              simp only [Matrix.col_apply, M'', Matrix.of_apply, Pi.sub_apply, Pi.smul_apply,
                smul_eq_mul]
              have hku : M' u k = M' k u := hM'_symm.apply k u
              rw [hku]
              ring
            rw [hcol]
            exact Submodule.sub_mem _ (Submodule.subset_span ⟨v, rfl⟩)
              (Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩))
      have hzero_k : ∀ w ∈ Submodule.span K (Set.range M''.col), w k = 0 := by
        intro w hw
        refine Submodule.span_induction (p := fun y _ ↦ y k = 0)
          (fun y hy ↦ ?_) rfl (fun x y _ _ hx hy ↦ by simp [hx, hy])
          (fun c x _ hx ↦ by simp [hx]) hw
        rcases hy with ⟨v, rfl⟩
        simp only [Matrix.col_apply, M'', Matrix.of_apply]
        change M' k v - d⁻¹ * d * M' k v = 0
        rw [inv_mul_cancel₀ hd_ne, one_mul, sub_self]
      have hinf_bot : (K ∙ M'.col k) ⊓ Submodule.span K (Set.range M''.col) = ⊥ := by
        rw [eq_bot_iff]
        intro w ⟨hw1, hw2⟩
        rcases Submodule.mem_span_singleton.mp hw1 with ⟨c, rfl⟩
        have hwk := hzero_k _ hw2
        simp only [Pi.smul_apply, Matrix.col_apply, smul_eq_mul] at hwk
        have hc0 : c = 0 := (mul_eq_zero.mp hwk).resolve_right hd_ne
        simp [hc0]
      have hcolk_ne : M'.col k ≠ 0 := by
        intro h0
        exact hd_ne (congr_fun h0 k)
      have h1 : Module.finrank K (K ∙ M'.col k) = 1 := finrank_span_singleton hcolk_ne
      have hadd := Submodule.finrank_sup_add_finrank_inf_eq
        (K ∙ M'.col k) (Submodule.span K (Set.range M''.col))
      rw [← hspan_eq, hinf_bot, finrank_bot, add_zero, h1] at hadd
      rw [Matrix.rank_eq_finrank_span_cols] at hM'_rank ⊢
      omega
    rcases ih M'' hM''_symm hM''_rank e' he' with ⟨c_tail, ℓ_tail, hℓ_tail, hsum_tail⟩
    refine ⟨Fin.cons d c_tail, Fin.cons ℓ₀ ℓ_tail,
      fun i ↦ Fin.cases hℓ₀ hℓ_tail i, ?_⟩
    rw [hsum_M', hpeel, hsum_tail, Fin.sum_univ_succ]
    simp

/-- **Remark 2.2** (`prelim.tex:24-26`):
Over an algebraically closed field `K` of characteristic zero, the decomposition rank `quadRank Q`
equals `(r + 1) / 2` (`⌈r / 2⌉`),
  where `r` is the rank of the symmetric matrix associated to `Q`. -/
theorem quadRank_eq_polarMatrix_rank_div_two {σ K : Type*} [Field K] [IsAlgClosed K]
    [CharZero K] {m : ℕ} {U : Submodule K (MvPolynomial σ K)} (hU : U ≤ linearForms σ K)
    (b : Module.Basis (Fin m) K U) (proj : MvPolynomial σ K →ₗ[K] U)
    (hproj : ∀ u : U, proj u.1 = u)
    {Q : MvPolynomial σ K} (hQ : Q ∈ quadForms σ K) (hQU : linSpaceOld Q ≤ U) :
    quadRank Q = ((quadPolarMatrix b proj Q).rank + 1) / 2 := by
  have h1 := rank_quadPolarMatrix_le_two_mul_quadRank hU b proj hproj hQ hQU
  rcases exists_sum_squares_of_isSymm (quadPolarMatrix b proj Q).rank (quadPolarMatrix b proj Q)
    (quadPolarMatrix_isSymm b proj Q) rfl (fun u ↦ (b u : MvPolynomial σ K))
    (fun u ↦ hU (b u).2) with ⟨c, ℓ, hℓ, hsum_sq⟩
  rw [quadPolarMatrix_reconstruct hU b proj hproj hQ hQU] at hsum_sq
  have h2 : quadRank Q ≤ ((quadPolarMatrix b proj Q).rank + 1) / 2 := by
    conv_lhs => rw [hsum_sq]
    exact quadRank_sum_squares_le _ c ℓ hℓ
  omega

/-- Over an algebraically closed field `K` of characteristic zero, every `Q ∈ S_2` satisfies
`quadRank Q ≤ (Module.finrank K (linSpaceOld Q) + 1) / 2`. -/
theorem quadRank_le_div_two_finrank_linSpaceOld {σ K : Type*} [Field K] [IsAlgClosed K]
    [CharZero K] {Q : MvPolynomial σ K} (hQ : Q ∈ quadForms σ K) :
    quadRank Q ≤ (Module.finrank K (linSpaceOld Q) + 1) / 2 := by
  let U := linSpaceOld Q
  have hU_lin : U ≤ linearForms σ K := linSpaceOld_le_linearForms hQ
  have : FiniteDimensional K U := finiteDimensional_linSpaceOld hQ
  let m := Module.finrank K U
  let b : Module.Basis (Fin m) K U := Module.finBasis K U
  rcases Submodule.exists_isCompl U with ⟨W, hUW⟩
  let proj : MvPolynomial σ K →ₗ[K] U := U.projectionOnto W hUW
  have hproj : ∀ u : U, proj u.1 = u := fun u ↦ Submodule.projectionOnto_apply_left hUW u
  rw [quadRank_eq_polarMatrix_rank_div_two hU_lin b proj hproj hQ le_rfl]
  have hle : (quadPolarMatrix b proj Q).rank ≤ m := by
    rw [Matrix.rank_eq_finrank_span_cols]
    exact le_trans (Submodule.finrank_le _) (by simp)
  dsimp only [m, U] at hle
  omega

private lemma exists_submatrix_det_ne_zero_of_le_rank {K : Type*} [Field K] {m k : ℕ}
    (M : Matrix (Fin m) (Fin m) K) (hk : k ≤ M.rank) :
    ∃ r c : Fin k → Fin m, (M.submatrix r c).det ≠ 0 := by
  classical
  -- Step 1: Extract `k` linearly independent columns of `M`
  obtain ⟨sc, hsc_sub, hsc_span, hsc_lin⟩ := exists_linearIndependent K (Set.range M.col)
  have hsc_fin : sc.Finite := (Set.finite_range M.col).subset hsc_sub
  let Bc : Finset (Fin m → K) := hsc_fin.toFinset
  have hBc_coe : (Bc : Set (Fin m → K)) = sc := hsc_fin.coe_toFinset
  have hBc_card : Bc.card = M.rank := by
    rw [Matrix.rank_eq_finrank_span_cols, ← hsc_span, ← hBc_coe]
    let f : Bc → sc := fun x ↦ ⟨x.1, hsc_fin.mem_toFinset.mp x.2⟩
    have hf_inj : Function.Injective f :=
      fun x y h ↦ Subtype.ext (by simpa [f] using congr_arg Subtype.val h)
    have hlin' : LinearIndependent K (fun x : Bc ↦ (x : Fin m → K)) := hsc_lin.comp f hf_inj
    have hrng : Set.range (fun x : Bc ↦ (x : Fin m → K)) = (Bc : Set (Fin m → K)) :=
      Subtype.range_coe
    rw [← hrng, finrank_span_eq_card hlin', Fintype.card_coe]
  obtain ⟨Bc0, hBc0_sub, hBc0_card⟩ := Finset.exists_subset_card_eq (hBc_card ▸ hk)
  let ec : Fin k ≃ {v // v ∈ Bc0} :=
    (Bc0.equivFin.trans (Equiv.cast (congr_arg Fin hBc0_card))).symm
  have hex_c : ∀ j : Fin k, ∃ cj : Fin m, M.col cj = (ec j).1 :=
    fun j ↦ hsc_sub (hsc_fin.mem_toFinset.mp (hBc0_sub (ec j).2))
  let c : Fin k → Fin m := fun j ↦ Classical.choose (hex_c j)
  have hc_eq : ∀ j : Fin k, M.col (c j) = (ec j).1 := fun j ↦ Classical.choose_spec (hex_c j)
  let N : Matrix (Fin m) (Fin k) K := M.submatrix id c
  have hN_col_lin : LinearIndependent K N.col := by
    let g : Fin k → sc := fun j ↦ ⟨(ec j).1, hsc_fin.mem_toFinset.mp (hBc0_sub (ec j).2)⟩
    have hg_inj : Function.Injective g := fun i j h ↦
      ec.injective (Subtype.ext (by simpa [g] using congr_arg Subtype.val h))
    have hcomp : N.col = Subtype.val ∘ g := by
      ext j u
      change M u (c j) = (ec j).1 u
      exact congr_fun (hc_eq j) u
    rw [hcomp]
    exact hsc_lin.comp g hg_inj
  have hN_rank : N.rank = k := by
    have hNt : N.transpose.row = N.col := rfl
    have hrank_t : N.transpose.rank = k := by
      simpa using (LinearIndependent.rank_matrix (M := N.transpose) (hNt ▸ hN_col_lin))
    rwa [Matrix.rank_transpose] at hrank_t
  -- Step 2: Extract `k` linearly independent rows of `N`
  obtain ⟨sr, hsr_sub, hsr_span, hsr_lin⟩ := exists_linearIndependent K (Set.range N.row)
  have hsr_fin : sr.Finite := (Set.finite_range N.row).subset hsr_sub
  let Br : Finset (Fin k → K) := hsr_fin.toFinset
  have hBr_coe : (Br : Set (Fin k → K)) = sr := hsr_fin.coe_toFinset
  have hBr_card : Br.card = k := by
    conv_rhs => rw [← hN_rank]
    rw [Matrix.rank_eq_finrank_span_row, ← hsr_span, ← hBr_coe]
    let f : Br → sr := fun x ↦ ⟨x.1, hsr_fin.mem_toFinset.mp x.2⟩
    have hf_inj : Function.Injective f :=
      fun x y h ↦ Subtype.ext (by simpa [f] using congr_arg Subtype.val h)
    have hlin' : LinearIndependent K (fun x : Br ↦ (x : Fin k → K)) := hsr_lin.comp f hf_inj
    have hrng : Set.range (fun x : Br ↦ (x : Fin k → K)) = (Br : Set (Fin k → K)) :=
      Subtype.range_coe
    rw [← hrng, finrank_span_eq_card hlin', Fintype.card_coe]
  let er : Fin k ≃ {v // v ∈ Br} := (Br.equivFin.trans (Equiv.cast (congr_arg Fin hBr_card))).symm
  have hex_r : ∀ i : Fin k, ∃ ri : Fin m, N.row ri = (er i).1 :=
    fun i ↦ hsr_sub (hsr_fin.mem_toFinset.mp (er i).2)
  let r : Fin k → Fin m := fun i ↦ Classical.choose (hex_r i)
  have hr_eq : ∀ i : Fin k, N.row (r i) = (er i).1 := fun i ↦ Classical.choose_spec (hex_r i)
  let A : Matrix (Fin k) (Fin k) K := M.submatrix r c
  have hA_row_lin : LinearIndependent K A.row := by
    let g : Fin k → sr := fun i ↦ ⟨(er i).1, hsr_fin.mem_toFinset.mp (er i).2⟩
    have hg_inj : Function.Injective g := fun i j h ↦
      er.injective (Subtype.ext (by simpa [g] using congr_arg Subtype.val h))
    have hcomp : A.row = Subtype.val ∘ g := by
      ext i j
      change M (r i) (c j) = (er i).1 j
      exact congr_fun (hr_eq i) j
    rw [hcomp]
    exact hsr_lin.comp g hg_inj
  have hA_surj : A.mulVec.Surjective := hA_row_lin.mulVec_surjective
  have hex_col : ∀ j : Fin k, ∃ v : Fin k → K, A.mulVec v = Pi.single j 1 :=
    fun j ↦ hA_surj (Pi.single j 1)
  let Binv : Matrix (Fin k) (Fin k) K := Matrix.of fun i j ↦ Classical.choose (hex_col j) i
  have hAB : A * Binv = 1 := by
    ext i j
    have hspec := congr_fun (Classical.choose_spec (hex_col j)) i
    simpa [Binv, Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.one_apply, Pi.single_apply,
      eq_comm] using hspec
  refine ⟨r, c, fun hdet0 ↦ ?_⟩
  have hdet1 : (A * Binv).det = 1 := by rw [hAB, Matrix.det_one]
  rw [Matrix.det_mul, hdet0, zero_mul] at hdet1
  exact zero_ne_one hdet1

private lemma det_submatrix_eq_zero_of_rank_lt {K : Type*} [Field K] {m k : ℕ}
    (M : Matrix (Fin m) (Fin m) K) (r c : Fin k → Fin m) (hlt : M.rank < k) :
    (M.submatrix r c).det = 0 := by
  by_contra hne
  let A := M.submatrix r c
  have hu : IsUnit A.det := IsUnit.mk0 A.det hne
  have hAAinv : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A hu
  have hA_row_lin : LinearIndependent K A.row := by
    rw [Fintype.linearIndependent_iff]
    intro w hw
    have hwA : A.vecMul w = 0 := by
      ext j
      simpa [Matrix.vecMul, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using
        congr_fun hw j
    have hw0 : w = A⁻¹.vecMul (A.vecMul w) := by
      have h1 : A⁻¹.transpose.mulVec (A.transpose.mulVec w) = w := by
        rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, hAAinv, Matrix.transpose_one,
          Matrix.one_mulVec]
      simpa [Matrix.mulVec_transpose] using h1.symm
    rw [hwA] at hw0
    intro i
    simpa [Matrix.vecMul] using congr_fun hw0 i
  let cProj : (Fin m → K) →ₗ[K] (Fin k → K) :=
    { toFun := fun v j ↦ v (c j)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hcomp : A.row = cProj ∘ (M.row ∘ r) := rfl
  have hMr_lin : LinearIndependent K (M.row ∘ r) :=
    LinearIndependent.of_comp cProj (hcomp ▸ hA_row_lin)
  let g : Fin k → Submodule.span K (Set.range M.row) := fun i ↦
    ⟨M.row (r i), Submodule.subset_span ⟨r i, rfl⟩⟩
  have hg_lin : LinearIndependent K g := by
    rw [Fintype.linearIndependent_iff]
    intro w hw
    exact (Fintype.linearIndependent_iff.mp hMr_lin) w (by
      simpa [Submodule.coe_sum, Submodule.coe_smul_of_tower, g] using congr_arg Subtype.val hw)
  have hge : k ≤ M.rank := by
    rw [Matrix.rank_eq_finrank_span_row]
    simpa using hg_lin.fintype_card_le_finrank
  omega

/-- **Proposition 2.6** (, `prelim.tex:58-60`):
Let `Q₁, Q₂ ∈ S_2` over an algebraically closed field `K` of characteristic zero, and suppose
`d ≤ quadRank Q₁`. Then there are at most `2 * d - 1` scalars `t : K` such that
`quadRank (Q₁ + t • Q₂) < d`. -/
theorem card_pencil_quadRank_lt_le {σ K : Type*} [Field K] [IsAlgClosed K] [CharZero K]
    {Q₁ Q₂ : MvPolynomial σ K} (hQ₁ : Q₁ ∈ quadForms σ K) (hQ₂ : Q₂ ∈ quadForms σ K)
    {d : ℕ} (hd : d ≤ quadRank Q₁) :
    ∃ S : Finset K, S.card ≤ 2 * d - 1 ∧
      ∀ t : K, quadRank (Q₁ + t • Q₂) < d → t ∈ S := by
  classical
  rcases Nat.eq_zero_or_pos d with rfl | hd_pos
  · exact ⟨∅, by simp, fun t ht ↦ (Nat.not_lt_zero _ ht).elim⟩
  obtain ⟨U, hU_def⟩ : ∃ U : Submodule K (MvPolynomial σ K),
      U = linSpaceOld Q₁ ⊔ linSpaceOld Q₂ := ⟨_, rfl⟩
  have hQ₁_U : linSpaceOld Q₁ ≤ U := hU_def ▸ le_sup_left
  have hQ₂_U : linSpaceOld Q₂ ≤ U := hU_def ▸ le_sup_right
  have hU_lin : U ≤ linearForms σ K :=
    hU_def ▸ sup_le (linSpaceOld_le_linearForms hQ₁) (linSpaceOld_le_linearForms hQ₂)
  have hU_fd : FiniteDimensional K U := by
    rw [hU_def]
    have := finiteDimensional_linSpaceOld hQ₁
    have := finiteDimensional_linSpaceOld hQ₂
    exact Submodule.finiteDimensional_sup (linSpaceOld Q₁) (linSpaceOld Q₂)
  obtain ⟨m, ⟨b⟩⟩ : ∃ (m : ℕ), Nonempty (Module.Basis (Fin m) K U) :=
    ⟨Module.finrank K U, ⟨Module.finBasis K U⟩⟩
  rcases Submodule.exists_isCompl U with ⟨W, hUW⟩
  obtain ⟨proj, hproj⟩ : ∃ proj : MvPolynomial σ K →ₗ[K] U, ∀ u : U, proj u.1 = u :=
    ⟨U.projectionOnto W hUW, fun u ↦ Submodule.projectionOnto_apply_left hUW u⟩
  obtain ⟨M₁, hM₁_def⟩ : ∃ M₁, M₁ = quadPolarMatrix b proj Q₁ := ⟨_, rfl⟩
  obtain ⟨M₂, hM₂_def⟩ : ∃ M₂, M₂ = quadPolarMatrix b proj Q₂ := ⟨_, rfl⟩
  have hQ₁_rank : quadRank Q₁ = (M₁.rank + 1) / 2 := by
    rw [hM₁_def]
    exact quadRank_eq_polarMatrix_rank_div_two hU_lin b proj hproj hQ₁ hQ₁_U
  obtain ⟨k, hk_def⟩ : ∃ k : ℕ, k = 2 * d - 1 := ⟨2 * d - 1, rfl⟩
  have hk_le_M₁ : k ≤ M₁.rank := by omega
  rcases exists_submatrix_det_ne_zero_of_le_rank M₁ hk_le_M₁ with ⟨r, c, hdet_ne⟩
  let A₁ : Matrix (Fin k) (Fin k) K := M₁.submatrix r c
  let A₂ : Matrix (Fin k) (Fin k) K := M₂.submatrix r c
  let PMat : Matrix (Fin k) (Fin k) (Polynomial K) :=
    Matrix.of fun i j ↦ Polynomial.C (A₁ i j) + Polynomial.C (A₂ i j) * Polynomial.X
  obtain ⟨P, hP_def⟩ : ∃ P : Polynomial K, P = PMat.det := ⟨PMat.det, rfl⟩
  have hP_eval : ∀ t : K, P.eval t = ((M₁ + t • M₂).submatrix r c).det := by
    intro t
    rw [hP_def]
    have hmap : (Polynomial.evalRingHom t).mapMatrix PMat = (M₁ + t • M₂).submatrix r c := by
      ext i j
      simp [PMat, A₁, A₂, Matrix.submatrix_apply, mul_comm t]
    rw [← hmap, ← RingHom.map_det]
    rfl
  have hP_ne : P ≠ 0 := by
    intro h0
    have h0_eval : P.eval 0 = 0 := by simp [h0]
    rw [hP_eval 0, zero_smul, add_zero] at h0_eval
    exact hdet_ne h0_eval
  have hP_deg : P.natDegree ≤ k := by
    rw [hP_def, Matrix.det_apply]
    refine le_trans (Polynomial.natDegree_sum_le _ _) ?_
    rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le k, fun perm _ ↦ ?_⟩
    have hzsmul : ∀ (u : ℤˣ) (q : Polynomial K), (u • q).natDegree ≤ q.natDegree := by
      intro u q
      rcases Int.units_eq_one_or u with rfl | rfl <;> simp
    refine le_trans (hzsmul _ _) ?_
    refine le_trans (Polynomial.natDegree_prod_le _ _) ?_
    have hterm : ∀ i : Fin k, (PMat (perm i) i).natDegree ≤ 1 := by
      intro i
      dsimp only [PMat, Matrix.of_apply]
      refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
      · simp
      · calc
          (Polynomial.C (A₂ (perm i) i) * Polynomial.X).natDegree
              ≤ (Polynomial.C (A₂ (perm i) i)).natDegree + Polynomial.X.natDegree :=
            Polynomial.natDegree_mul_le
          _ ≤ 1 := by rw [Polynomial.natDegree_C, zero_add]; exact Polynomial.natDegree_X_le
    calc
      ∑ i : Fin k, (PMat (perm i) i).natDegree ≤ ∑ _i : Fin k, 1 :=
        Finset.sum_le_sum fun i _ ↦ hterm i
      _ = k := by simp
  refine ⟨P.roots.toFinset, ?_, fun t ht ↦ ?_⟩
  · rw [← hk_def]
    calc
      P.roots.toFinset.card ≤ P.roots.card := Multiset.toFinset_card_le P.roots
      _ ≤ P.natDegree := Polynomial.card_roots' P
      _ ≤ k := hP_deg
  · rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne, Polynomial.IsRoot.def, hP_eval]
    have hQt_quad : Q₁ + t • Q₂ ∈ quadForms σ K :=
      Submodule.add_mem _ hQ₁ (Submodule.smul_mem _ t hQ₂)
    have hQt_U : linSpaceOld (Q₁ + t • Q₂) ≤ U := by
      rw [linSpaceOld_le_iff_mem_adjoin hQt_quad hU_lin]
      exact Subalgebra.add_mem _
        (Algebra.adjoin_mono hQ₁_U (mem_adjoin_linSpaceOld hQ₁))
        (Subalgebra.smul_mem _ (Algebra.adjoin_mono hQ₂_U (mem_adjoin_linSpaceOld hQ₂)) t)
    have hMrank_le := rank_quadPolarMatrix_le_two_mul_quadRank hU_lin b proj hproj hQt_quad hQt_U
    have hM_eq : quadPolarMatrix b proj (Q₁ + t • Q₂) = M₁ + t • M₂ := by
      rw [quadPolarMatrix_add, quadPolarMatrix_smul, ← hM₁_def, ← hM₂_def]
    rw [hM_eq] at hMrank_le
    exact det_submatrix_eq_zero_of_rank_lt (M₁ + t • M₂) r c (by omega)

/-- **Remark 2.7** (, `prelim.tex:65-67`):
If `Q₁, Q₂ ∈ S_2` are irreducible and there exist `t₁ ≠ t₂` in `K` such that
`quadRank (Q₁ + t₁ • Q₂) = 1` and `quadRank (Q₁ + t₂ • Q₂) = 1`, then
`quadRank Q₁ = 2`, `quadRank Q₂ = 2`, and `linSpace Q₁ = linSpace Q₂`. -/
theorem quadRank_eq_two_and_linSpace_eq_of_two_rank_one_in_pencil
    {σ K : Type*} [Field K] {Q₁ Q₂ : MvPolynomial σ K}
    (hQ₁ : Q₁ ∈ quadForms σ K) (hQ₂ : Q₂ ∈ quadForms σ K)
    (hirr₁ : Irreducible Q₁) (hirr₂ : Irreducible Q₂)
    {t₁ t₂ : K} (hne : t₁ ≠ t₂)
    (hr₁ : quadRank (Q₁ + t₁ • Q₂) = 1) (hr₂ : quadRank (Q₁ + t₂ • Q₂) = 1) :
    quadRank Q₁ = 2 ∧ quadRank Q₂ = 2 ∧ linSpace Q₁ = linSpace Q₂ := by
  have hge₁ : 2 ≤ quadRank Q₁ := two_le_quadRank_of_irreducible hQ₁ hirr₁
  have hge₂ : 2 ≤ quadRank Q₂ := two_le_quadRank_of_irreducible hQ₂ hirr₂
  have ht₁_ne : t₁ ≠ 0 := by
    rintro rfl
    simp only [zero_smul, add_zero] at hr₁
    omega
  have ht₂_ne : t₂ ≠ 0 := by
    rintro rfl
    simp only [zero_smul, add_zero] at hr₂
    omega
  let R₁ := Q₁ + t₁ • Q₂
  let R₂ := Q₁ + t₂ • Q₂
  have hR₁_quad : R₁ ∈ quadForms σ K := Submodule.add_mem _ hQ₁ (Submodule.smul_mem _ t₁ hQ₂)
  have hR₂_quad : R₂ ∈ quadForms σ K := Submodule.add_mem _ hQ₁ (Submodule.smul_mem _ t₂ hQ₂)
  rcases (quadRank_eq_one_iff hR₁_quad).mp hr₁ with ⟨-, a₁, ha₁, b₁, hb₁, hR₁_eq⟩
  rcases (quadRank_eq_one_iff hR₂_quad).mp hr₂ with ⟨-, a₂, ha₂, b₂, hb₂, hR₂_eq⟩
  have hsub_ne : t₁ - t₂ ≠ 0 := sub_ne_zero.mpr hne
  have hsub_ne' : t₂ - t₁ ≠ 0 := sub_ne_zero.mpr hne.symm
  have hQ₂_comb : Q₂ = ((t₁ - t₂)⁻¹ • a₁) * b₁ + ((-(t₁ - t₂)⁻¹) • a₂) * b₂ := by
    have hdiff : R₁ - R₂ = (t₁ - t₂) • Q₂ := by
      dsimp only [R₁, R₂]
      rw [sub_smul]
      abel
    calc
      Q₂ = (t₁ - t₂)⁻¹ • ((t₁ - t₂) • Q₂) := (inv_smul_smul₀ hsub_ne Q₂).symm
      _ = (t₁ - t₂)⁻¹ • (a₁ * b₁ - a₂ * b₂) := by rw [← hdiff, hR₁_eq, hR₂_eq]
      _ = ((t₁ - t₂)⁻¹ • a₁) * b₁ + ((-(t₁ - t₂)⁻¹) • a₂) * b₂ := by
        simp only [Algebra.smul_def, map_neg]
        ring
  have hQ₁_comb : Q₁ = (((t₂ - t₁)⁻¹ * t₂) • a₁) * b₁ + ((-((t₂ - t₁)⁻¹ * t₁)) • a₂) * b₂ := by
    have hcomb : t₂ • R₁ - t₁ • R₂ = (t₂ - t₁) • Q₁ := by
      dsimp only [R₁, R₂]
      rw [smul_add, smul_add, smul_smul, smul_smul, mul_comm t₂ t₁, sub_smul]
      abel
    calc
      Q₁ = (t₂ - t₁)⁻¹ • ((t₂ - t₁) • Q₁) := (inv_smul_smul₀ hsub_ne' Q₁).symm
      _ = (t₂ - t₁)⁻¹ • (t₂ • (a₁ * b₁) - t₁ • (a₂ * b₂)) := by
        rw [← hcomb, hR₁_eq, hR₂_eq]
      _ = (((t₂ - t₁)⁻¹ * t₂) • a₁) * b₁ + ((-((t₂ - t₁)⁻¹ * t₁)) • a₂) * b₂ := by
        simp only [Algebra.smul_def, map_neg, map_mul]
        ring
  have hdec₂ : IsQuadDecomp Q₂ 2 ![(t₁ - t₂)⁻¹ • a₁, (-(t₁ - t₂)⁻¹) • a₂] ![b₁, b₂] := by
    refine ⟨fun i ↦ ?_, fun i ↦ ?_, ?_⟩
    · fin_cases i <;> exact Submodule.smul_mem _ _ (by assumption)
    · fin_cases i <;> assumption
    · rw [Fin.sum_univ_two]
      exact hQ₂_comb
  have hdec₁ : IsQuadDecomp Q₁ 2
      ![((t₂ - t₁)⁻¹ * t₂) • a₁, (-((t₂ - t₁)⁻¹ * t₁)) • a₂] ![b₁, b₂] := by
    refine ⟨fun i ↦ ?_, fun i ↦ ?_, ?_⟩
    · fin_cases i <;> exact Submodule.smul_mem _ _ (by assumption)
    · fin_cases i <;> assumption
    · rw [Fin.sum_univ_two]
      exact hQ₁_comb
  have hrank₂ : quadRank Q₂ = 2 := le_antisymm (quadRank_le_of_repr hdec₂) hge₂
  have hrank₁ : quadRank Q₁ = 2 := le_antisymm (quadRank_le_of_repr hdec₁) hge₁
  refine ⟨hrank₁, hrank₂, ?_⟩
  rw [linSpace_of_mem_quadForms hQ₁, linSpace_of_mem_quadForms hQ₂, hrank₁, hrank₂]
  simp only [Nat.reduceLeDiff, ↓reduceIte]
  rw [← minimal_repr_span_eq_linSpaceOld_of_eq hdec₁ hrank₁,
    ← minimal_repr_span_eq_linSpaceOld_of_eq hdec₂ hrank₂]
  have hc1_ne : (t₂ - t₁)⁻¹ * t₂ ≠ 0 := mul_ne_zero (inv_ne_zero hsub_ne') ht₂_ne
  have hc2_ne : -((t₂ - t₁)⁻¹ * t₁) ≠ 0 :=
    neg_ne_zero.mpr (mul_ne_zero (inv_ne_zero hsub_ne') ht₁_ne)
  have hd1_ne : (t₁ - t₂)⁻¹ ≠ 0 := inv_ne_zero hsub_ne
  have hd2_ne : -(t₁ - t₂)⁻¹ ≠ 0 := neg_ne_zero.mpr hd1_ne
  have hspan_eq : ∀ (u₁ u₂ : K), u₁ ≠ 0 → u₂ ≠ 0 →
      Submodule.span K (Set.range ![u₁ • a₁, u₂ • a₂] ∪ Set.range ![b₁, b₂]) =
        Submodule.span K ({a₁, a₂, b₁, b₂} : Set (MvPolynomial σ K)) := by
    intro u₁ u₂ hu₁ hu₂
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro v (⟨i, rfl⟩ | ⟨i, rfl⟩)
      · fin_cases i
        · exact Submodule.smul_mem _ u₁ (Submodule.subset_span (by simp))
        · exact Submodule.smul_mem _ u₂ (Submodule.subset_span (by simp))
      · fin_cases i <;> exact Submodule.subset_span (by simp)
    · rw [Submodule.span_le]
      intro v hv
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
      rcases hv with hv | hv | hv | hv <;> rw [hv]
      · have hmem : u₁ • a₁ ∈ Submodule.span K
            (Set.range ![u₁ • a₁, u₂ • a₂] ∪ Set.range ![b₁, b₂]) :=
          Submodule.subset_span (Or.inl ⟨0, rfl⟩)
        simpa [inv_smul_smul₀ hu₁] using Submodule.smul_mem _ u₁⁻¹ hmem
      · have hmem : u₂ • a₂ ∈ Submodule.span K
            (Set.range ![u₁ • a₁, u₂ • a₂] ∪ Set.range ![b₁, b₂]) :=
          Submodule.subset_span (Or.inl ⟨1, rfl⟩)
        simpa [inv_smul_smul₀ hu₂] using Submodule.smul_mem _ u₂⁻¹ hmem
      · exact Submodule.subset_span (Or.inr ⟨0, rfl⟩)
      · exact Submodule.subset_span (Or.inr ⟨1, rfl⟩)
  rw [hspan_eq _ _ hc1_ne hc2_ne, hspan_eq _ _ hd1_ne hd2_ne]

end SymmetricMatrixAndPencils

end Papers.arxiv_2203_05532
