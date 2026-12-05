module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Heide Gluesing-Luerssen, Benjamin Jany,
   "Representability of the Direct Sum of $q$-Matroids", arXiv:2211.11626,
   https://arxiv.org/abs/2211.11626, DOI: https://doi.org/10.1007/s10801-025-01438-y. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Matroid.Flat
public import PaperLib.Combinatorics.Matroid.Representable
public import PaperLib.Combinatorics.QMatroid.Basic
public import PaperLib.Combinatorics.QMatroid.CyclicFlat
public import PaperLib.Combinatorics.QMatroid.Representable
public import PaperLib.Combinatorics.QMatroid.Union
public import PaperLib.FieldTheory.Finite.MooreMatrix
public import PaperLib.InformationTheory.Coding.Gabidulin
public import Mathlib.Combinatorics.Matroid.Sum
public import Mathlib.FieldTheory.Finite.GaloisField
public import Papers.arxiv_2211_11626.Defs

import PaperLib.Combinatorics.Matroid.Order
import PaperLib.Combinatorics.Matroid.Rank
import PaperLib.Combinatorics.QMatroid.DirectSum
import PaperLib.InformationTheory.Coding.LinearizedGabidulin
import PaperLib.LinearAlgebra.FiniteDimensional.SubspaceCount
import Mathlib.Combinatorics.Matroid.Circuit
import Mathlib.Combinatorics.Matroid.Closure
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Background on Representability, Classical vs. $q$-Matroid Direct Sums, and Property Spaces

Formalizes Section 2 of Gluesing-Luerssen and Jany (2025) beyond `Defs`: uniform $q$-matroid
representability via MRD codes and Moore matrices (`E-UnifRepr`), classical vs. $q$-matroid
direct sums (`R-DirSumClassMatr`), integer excess-set rank and dependence (`T-DirSum`),
loop-space lifting (`R-M1prime`), and property-space strictness witnesses (`R-DSPropSpaces`).

## Main declarations

- `E-UnifRepr`: `uniform_zero_eq_trivial`, `trivial_eq_ofMatrix_zero`, `trivial_isRepresentable`,
  `uniform_finrank_eq_free`, `free_eq_ofMatrix_one`, `free_isRepresentable`,
  `ofMatrix_eq_uniform_iff_forall_rank_mul_transpose`,
  `forall_rank_mul_transpose_iff_min_rankWeight`, `ofMatrix_uniform_singleton_bound`,
  `ofMatrix_mooreMatrix_eq_uniform`, `uniform_isRepresentable_mooreMatrix`,
  `uniform_isRepresentable_iff`.
- `R-DirSumClassMatr`: `classical_disjointSum_indep_iff`, `classical_disjointSum_isCircuit_iff`,
  `classical_disjointSum_isFlat_iff`, `classical_disjointSum_isCyclic_iff`,
  `classical_disjointSum_isRepresentableOver`, `classical_sum_vectorMatroid_eq_fromBlocks`,
  `exists_blockDiagMatrix_ne_of_same_qMatroid`.
- `T-DirSum` & `R-M1prime`: `directSum_rk_coe_int_eq_sInf_excessSet`,
  `directSum_rk_coe_int_eq_sInf_le`, `directSum_isDep_iff_exists_excessSet`,
  `liftSnd_trivial_eq_trivial`, `liftFst_trivial_eq_trivial`, `directSum_trivial_right_eq_liftFst`,
  `trivial_directSum_left_eq_liftSnd`, `liftFst_ofMatrix_eq`, `directSum_trivial_right_ofMatrix_eq`,
  `IsRepresentable.liftFst`, `IsRepresentable.liftSnd`, `IsRepresentable.directSum_trivial_right`,
  `IsRepresentable.trivial_directSum_left`.
- `R-DSPropSpaces`: `directSum_uniform_one_zmod_two_isIndep_strict`,
  `directSum_uniform_one_zmod_two_isFlat_strict`,
  `directSum_uniform_one_zmod_two_isCircuit_isOpen_strict`, `directSum_propSpaces_summary`.

## Source correspondence

In `main.tex`:
- `E-UnifRepr` (L274–284); `R-DirSumClassMatr` (L297–329); `T-DirSum` / `T-DirSumProp`
  (L351–385); `R-M1prime` (L391–403, L822–823); `R-DSPropSpaces` (L413–422).

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2211_11626

open QMatroid Submodule
open scoped Matrix

/-! ### 1. Uniform $q$-Matroids and Representability (`E-UnifRepr`) -/

section UniformRepresentability

/-- The rank-`0` uniform $q$-matroid on `Fin n → F` is the trivial $q$-matroid. -/
theorem uniform_zero_eq_trivial (F : Type*) [DivisionRing F] (n : ℕ) :
    uniform F (Fin n → F) 0 = trivial F (Fin n → F) := rfl

/-- The trivial $q$-matroid on `Fin n → F` is represented by the `1 × n` zero matrix over `F`. -/
theorem trivial_eq_ofMatrix_zero (F : Type*) [Field F] (n : ℕ) :
    trivial F (Fin n → F) = ofMatrix F (0 : Matrix (Fin 1) (Fin n) F) := by
  refine ext_rk fun V ↦ ?_
  obtain ⟨Y, _, hY⟩ := exists_matrix_rowSpace_eq V
  rw [trivial_rk_apply, ← hY, ofMatrix_rk_rowSpace, Matrix.zero_mul, Matrix.rank_zero]

/-- The trivial $q$-matroid on `Fin n → F` is representable over `F`. -/
theorem trivial_isRepresentable (F : Type*) [Field F] (n : ℕ) :
    (trivial F (Fin n → F)).IsRepresentable F := by
  rw [trivial_eq_ofMatrix_zero]; exact isRepresentable_ofMatrix _

/-- The rank-`n` uniform $q$-matroid on `Fin n → F` is the free $q$-matroid. -/
theorem uniform_finrank_eq_free (F : Type*) [DivisionRing F] (n : ℕ) :
    uniform F (Fin n → F) n = free F (Fin n → F) := by
  rw [free_def, Module.finrank_fin_fun]

/-- The free $q$-matroid on `Fin n → F` is represented by the `n × n` identity matrix over `F`. -/
theorem free_eq_ofMatrix_one (F : Type*) [Field F] (n : ℕ) :
    free F (Fin n → F) = ofMatrix F (1 : Matrix (Fin n) (Fin n) F) := by
  refine ext_rk fun V ↦ ?_
  obtain ⟨Y, hYrk, hY⟩ := exists_matrix_rowSpace_eq V
  have hmap : Y.map (algebraMap F F) = Y := by ext i j; simp
  rw [free_rk_apply, ← hY, ofMatrix_rk_rowSpace, hmap, Matrix.one_mul, Matrix.rank_transpose,
    hYrk, hY]

/-- The free $q$-matroid on `Fin n → F` is representable over `F`. -/
theorem free_isRepresentable (F : Type*) [Field F] (n : ℕ) :
    (free F (Fin n → F)).IsRepresentable F := by
  rw [free_eq_ofMatrix_one]; exact isRepresentable_ofMatrix _

private lemma exists_sup_finrank_eq {F : Type*} [Field F] {n k : ℕ} (hkn : k ≤ n)
    (V : Submodule F (Fin n → F)) (hkV : Module.finrank F V ≤ k) :
    ∃ W : Submodule F (Fin n → F), V ≤ W ∧ Module.finrank F W = k := by
  obtain ⟨C, hVC⟩ := Submodule.exists_isCompl V
  have hmod := Submodule.finrank_sup_add_finrank_inf_eq V C
  rw [hVC.sup_eq_top, hVC.inf_eq_bot, finrank_top, finrank_bot, add_zero,
    Module.finrank_fin_fun] at hmod
  obtain ⟨C', hC'C, hdimC'⟩ :=
    Submodule.exists_le_and_finrank_eq C (by omega : k - Module.finrank F V ≤ Module.finrank F C)
  have hinf : V ⊓ C' = ⊥ :=
    eq_bot_iff.mpr fun _ hx ↦ hVC.inf_eq_bot ▸ (⟨hx.1, hC'C hx.2⟩ : _ ∈ V ⊓ C)
  have hmod' := Submodule.finrank_sup_add_finrank_inf_eq V C'
  rw [hinf, finrank_bot, add_zero, hdimC'] at hmod'
  exact ⟨V ⊔ C', le_sup_left, by omega⟩

private lemma exists_matrix_fin_of_finrank_eq {F : Type*} [Field F] {n k : ℕ}
    (W : Submodule F (Fin n → F)) (hW : Module.finrank F W = k) :
    ∃ Y : Matrix (Fin k) (Fin n) F, Y.rank = k ∧ Submodule.span F (Set.range Y) = W := by
  obtain ⟨Y₀, _, hY₀span⟩ := exists_matrix_rowSpace_eq W
  let e : Fin (Module.finrank F W) ≃ Fin k := finCongr hW
  let Y : Matrix (Fin k) (Fin n) F := Y₀.reindex e (_root_.Equiv.refl (Fin n))
  have hspan : Submodule.span F (Set.range Y) = W := by
    rw [← hY₀span]; congr 1; ext v
    exact ⟨fun ⟨i, hi⟩ ↦ ⟨e.symm i, hi⟩,
      fun ⟨j, hj⟩ ↦ ⟨e j, by rw [← hj]; ext l; simp [Y]⟩⟩
  have hrk : Y.rank = k := by
    rw [Matrix.rank_eq_finrank_span_row]
    exact (congrArg (fun S : Submodule F (Fin n → F) ↦ Module.finrank F S) hspan).trans hW
  exact ⟨Y, hrk, hspan⟩

/-- A `k × n` matrix `G` over `K` (`k ≤ n`) represents `U_{k,n}(F)` iff
`G * (Y.map (algebraMap F K))ᵀ` has rank `k` for every full-row-rank `Y : F^{k × n}`. -/
theorem ofMatrix_eq_uniform_iff_forall_rank_mul_transpose {F K : Type*} [Field F] [Field K]
    [Algebra F K] {k n : ℕ} (hkn : k ≤ n) (G : Matrix (Fin k) (Fin n) K) :
    ofMatrix F G = uniform F (Fin n → F) k ↔
      ∀ Y : Matrix (Fin k) (Fin n) F, Y.rank = k → (G * (Y.map (algebraMap F K))ᵀ).rank = k := by
  constructor
  · intro hG Y hYrk
    have hdim : Module.finrank F (Submodule.span F (Set.range Y)) = k :=
      (Matrix.rank_eq_finrank_span_row Y).symm.trans hYrk
    rw [← ofMatrix_rk_rowSpace (F := F) G Y, hG, uniform_rk_apply, hdim, min_self]
  · intro hfull
    refine ext_rk fun V ↦ ?_
    rw [uniform_rk_apply]
    by_cases hVk : Module.finrank F V ≤ k
    · obtain ⟨W, hVW, hdimW⟩ := exists_sup_finrank_eq hkn V hVk
      obtain ⟨Y, hYrk, hYspan⟩ := exists_matrix_fin_of_finrank_eq W hdimW
      have hWind : (ofMatrix F G).IsIndep W := by
        rw [isIndep_def, hdimW, ← hYspan, ofMatrix_rk_rowSpace, hfull Y hYrk]
      rw [(hWind.mono hVW).rk_eq_finrank, min_eq_right hVk]
    · have hkV : k ≤ Module.finrank F V := by omega
      obtain ⟨W, hWV, hdimW⟩ := Submodule.exists_le_and_finrank_eq V hkV
      obtain ⟨Y, hYrk, hYspan⟩ := exists_matrix_fin_of_finrank_eq W hdimW
      have hlo : k ≤ (ofMatrix F G).rk V := by
        have hW : (ofMatrix F G).rk W = k := by
          rw [← hYspan, ofMatrix_rk_rowSpace, hfull Y hYrk]
        exact hW.symm.trans_le ((ofMatrix F G).rk_mono hWV)
      have hhi : (ofMatrix F G).rk V ≤ k := by
        have h1 := (ofMatrix F G).rk_le_rank V
        rw [ofMatrix_rank] at h1
        exact h1.trans (G.rank_le_card_height.trans_eq (Fintype.card_fin k))
      rw [min_eq_left hkV]
      exact le_antisymm hhi hlo

/-- Equivalence between the matrix rank condition for `U_{k,n}(F)` and the minimum rank weight
bound `n - k + 1 ≤ wt_rk(u * G)` for all nonzero `u : K^k` (MRD criterion). -/
theorem forall_rank_mul_transpose_iff_min_rankWeight {F K : Type*} [Field F] [Field K]
    [Algebra F K] {k n : ℕ} (hkn : k ≤ n) (G : Matrix (Fin k) (Fin n) K) :
    (∀ Y : Matrix (Fin k) (Fin n) F, Y.rank = k → (G * (Y.map (algebraMap F K))ᵀ).rank = k) ↔
      ∀ u : Fin k → K, u ≠ 0 → n - k + 1 ≤ RankMetric.vectorRankWeight F (u ᵥ* G) := by
  have hmul (u : Fin k → K) (Y : Matrix (Fin k) (Fin n) F) (i : Fin k) :
      (u ᵥ* (G * (Y.map (algebraMap F K))ᵀ)) i = (Fintype.linearCombination F (u ᵥ* G)) (Y i) := by
    rw [← Matrix.vecMul_vecMul, Fintype.linearCombination_apply]
    simp only [Matrix.vecMul, dotProduct, Matrix.transpose_apply, Matrix.map_apply,
      Algebra.smul_def]
    exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  have hrn_wt (u : Fin k → K) : RankMetric.vectorRankWeight F (u ᵥ* G) +
      Module.finrank F (LinearMap.ker (Fintype.linearCombination F (u ᵥ* G))) = n := by
    have hrn := LinearMap.finrank_range_add_finrank_ker (Fintype.linearCombination F (u ᵥ* G))
    rwa [Fintype.range_linearCombination, ← RankMetric.vectorRankWeight_def,
      Module.finrank_fin_fun] at hrn
  constructor
  · intro hfull u hu
    by_contra hlt
    have hkpos : 1 ≤ k := by
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · exact (hu (Subsingleton.elim u 0)).elim
      · exact hk
    have hwt_rn := hrn_wt u
    obtain ⟨V, hVker, hdimV⟩ := Submodule.exists_le_and_finrank_eq
      (LinearMap.ker (Fintype.linearCombination F (u ᵥ* G))) (by omega : k ≤ _)
    obtain ⟨Y, hYrk, hYspan⟩ := exists_matrix_fin_of_finrank_eq V hdimV
    have hzero : u ᵥ* (G * (Y.map (algebraMap F K))ᵀ) = 0 := funext fun i ↦ by
      rw [hmul u Y i, Pi.zero_apply]
      exact LinearMap.mem_ker.mp (hVker (hYspan ▸ Submodule.subset_span ⟨i, rfl⟩))
    have hinj : Function.Injective (G * (Y.map (algebraMap F K))ᵀ).vecMul :=
      (Matrix.rank_eq_card_iff_vecMul_injective _).mp
        ((hfull Y hYrk).trans (Fintype.card_fin k).symm)
    exact hu (hinj (hzero.trans (Matrix.zero_vecMul _).symm))
  · intro hwt Y hYrk
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · exact Nat.eq_zero_of_le_zero ((G * (Y.map (algebraMap F K))ᵀ).rank_le_card_height.trans_eq
        (Fintype.card_fin 0))
    · suffices Function.Injective (G * (Y.map (algebraMap F K))ᵀ).vecMul by
        exact (Matrix.rank_eq_card_iff_vecMul_injective _).mpr this |>.trans (Fintype.card_fin k)
      intro u₁ u₂ hu
      rw [← sub_eq_zero]
      by_contra hune
      have hzero : (u₁ - u₂) ᵥ* (G * (Y.map (algebraMap F K))ᵀ) = 0 := by
        ext j
        simp only [Matrix.vecMul, dotProduct, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib,
          Pi.zero_apply, sub_eq_zero]
        exact congrFun hu j
      have hVker : Submodule.span F (Set.range Y) ≤
          LinearMap.ker (Fintype.linearCombination F ((u₁ - u₂) ᵥ* G)) := by
        refine Submodule.span_le.mpr ?_
        rintro _ ⟨i, rfl⟩
        rw [SetLike.mem_coe, LinearMap.mem_ker, ← hmul (u₁ - u₂) Y i]
        exact congrFun hzero i
      have hdimV : Module.finrank F (Submodule.span F (Set.range Y)) = k :=
        (Matrix.rank_eq_finrank_span_row Y).symm.trans hYrk
      have hk_le : k ≤ Module.finrank F
          (LinearMap.ker (Fintype.linearCombination F ((u₁ - u₂) ᵥ* G))) :=
        hdimV.symm.trans_le (Submodule.finrank_mono hVker)
      have hwt_rn := hrn_wt (u₁ - u₂)
      have hwtu := hwt (u₁ - u₂) hune
      omega

/-- Singleton-bound obstruction: if `G : K^{k × n}` represents `U_{k,n}(F)` with `0 < k < n`,
then the extension degree `[K : F]` is at least `n`. -/
theorem ofMatrix_uniform_singleton_bound {F K : Type*} [Field F] [Field K] [Algebra F K]
    [FiniteDimensional F K] {k n : ℕ} (hk0 : 0 < k) (hkn : k < n)
    (G : Matrix (Fin k) (Fin n) K) (hG : ofMatrix F G = uniform F (Fin n → F) k) :
    n ≤ Module.finrank F K := by
  have hwt := (forall_rank_mul_transpose_iff_min_rankWeight hkn.le G).mp
    ((ofMatrix_eq_uniform_iff_forall_rank_mul_transpose hkn.le G).mp hG)
  set m : ℕ := Module.finrank F K
  let b : Module.Basis (Fin m) F K := Module.finBasis F K
  let φ : (Fin k → K) →ₗ[F] Matrix (Fin m) (Fin n) F :=
    { toFun := fun u ↦ RankMetric.basisCoordMatrixLinearEquiv b (u ᵥ* G)
      map_add' := fun u v ↦ by rw [Matrix.add_vecMul, map_add]
      map_smul' := fun c u ↦ by
        have hsmul : (c • u) ᵥ* G = c • (u ᵥ* G) := by
          ext j
          simp only [Matrix.vecMul, dotProduct, Pi.smul_apply, Algebra.smul_def, Finset.mul_sum,
            mul_assoc]
        rw [RingHom.id_apply, hsmul, map_smul] }
  have hinj : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro u hu
    by_contra hune
    have huG : u ᵥ* G = 0 := (RankMetric.basisCoordMatrixLinearEquiv b).injective
      (hu.trans (RankMetric.basisCoordMatrixLinearEquiv b).map_zero.symm)
    have hlb := hwt u hune
    rw [huG, RankMetric.vectorRankWeight_zero] at hlb; omega
  let C : Submodule F (Matrix (Fin m) (Fin n) F) := LinearMap.range φ
  have hdimC : Module.finrank F C = k * m := by
    rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_pi_fintype, Finset.sum_const,
      Finset.card_fin, smul_eq_mul]
  have hrank : ∀ X ∈ C, X ≠ 0 → n - k + 1 ≤ X.rank := by
    rintro X ⟨u, rfl⟩ hXne
    change n - k + 1 ≤ (RankMetric.basisCoordMatrixLinearEquiv b (u ᵥ* G)).rank
    rw [RankMetric.basisCoordMatrixLinearEquiv_apply, RankMetric.rank_basisCoordMatrix]
    exact hwt u fun h0 ↦ hXne (by simp [φ, h0])
  by_contra hlt
  have hmn : m < n := by omega
  have hm_ge : n - k + 1 ≤ m := by
    let u₀ : Fin k → K := Pi.single ⟨0, hk0⟩ 1
    have hu₀ : u₀ ≠ 0 := fun h0 ↦ by simpa [u₀] using congrFun h0 ⟨0, hk0⟩
    have hlo := hrank (φ u₀) ⟨u₀, rfl⟩ fun h0 ↦ hu₀ (hinj (h0.trans φ.map_zero.symm))
    exact hlo.trans ((φ u₀).rank_le_card_height.trans_eq (Fintype.card_fin m))
  have hsing := RankMetric.finrank_le_max_mul_min_sub_of_forall_rank_ge (C := C)
    (d := n - k + 1) (by omega) hrank
  rw [hdimC, Fintype.card_fin, Fintype.card_fin, max_eq_right hmn.le,
    min_eq_left hmn.le] at hsing
  zify [hmn.le, hkn.le, hm_ge] at hsing
  nlinarith

/-- Explicit Moore-matrix representation: for any `F`-linearly independent `β : Fin n → K` and
`k ≤ n`, `FiniteField.mooreMatrix F K k β` represents `uniform F (Fin n → F) k`. -/
theorem ofMatrix_mooreMatrix_eq_uniform {F K : Type*} [Field F] [Fintype F] [Field K]
    [Algebra F K] {k n : ℕ} (hkn : k ≤ n) {β : Fin n → K} (hβ : LinearIndependent F β) :
    ofMatrix F (FiniteField.mooreMatrix F K k β) = uniform F (Fin n → F) k := by
  rw [ofMatrix_eq_uniform_iff_forall_rank_mul_transpose hkn]
  intro Y hYrk
  have hYli : LinearIndependent F Y.row := by
    rw [linearIndependent_iff_card_eq_finrank_span, Fintype.card_fin]
    exact ((Matrix.rank_eq_finrank_span_row Y).symm.trans hYrk).symm
  let f : (Fin n → F) →ₗ[F] K := Fintype.linearCombination F β
  have hf_ker : LinearMap.ker f = ⊥ := eq_bot_iff.mpr fun x hx ↦ funext fun j ↦
    Fintype.linearIndependent_iff.mp hβ x
      (by simpa [f, Fintype.linearCombination_apply] using LinearMap.mem_ker.mp hx) j
  let γ : Fin k → K := fun l ↦ ∑ j : Fin n, Yᵀ j l • β j
  have hγ_eq : γ = f ∘ Y.row := funext fun l ↦ by
    simp [γ, f, Fintype.linearCombination_apply, Matrix.transpose_apply, Matrix.row_apply]
  have hγli : LinearIndependent F γ := hγ_eq ▸ hYli.map' f hf_ker
  have hmap : (Y.map (algebraMap F K))ᵀ = Yᵀ.map (algebraMap F K) := by ext i j; rfl
  rw [hmap, FiniteField.mooreMatrix_mul_map, FiniteField.rank_mooreMatrix_eq_min_finrank_span,
    finrank_span_eq_card hγli, Fintype.card_fin, min_self]

/-- Over a finite field `F` and finite extension `K / F` with `n ≤ [K : F]`, `U_{k,n}(F)`
(`k ≤ n`) is representable over `K` via a Moore matrix on `n` basis elements of `K / F`. -/
theorem uniform_isRepresentable_mooreMatrix {F K : Type*} [Field F] [Finite F] [Field K]
    [Algebra F K] [FiniteDimensional F K] {k n : ℕ} (hkn : k ≤ n)
    (hn : n ≤ Module.finrank F K) :
    (uniform F (Fin n → F) k).IsRepresentable K := by
  let _ := Fintype.ofFinite F
  let b := Module.finBasis F K
  have hβ : LinearIndependent F (fun j : Fin n ↦ b (Fin.castLE hn j)) :=
    b.linearIndependent.comp _ (Fin.castLE_injective hn)
  rw [← ofMatrix_mooreMatrix_eq_uniform hkn hβ]
  exact isRepresentable_ofMatrix _

/-- For `0 < k < n`, the uniform $q$-matroid `U_{k,n}(F)` is representable over a finite-degree
extension `K / F` if and only if `n ≤ [K : F]`. -/
theorem uniform_isRepresentable_iff {F K : Type*} [Field F] [Finite F] [Field K] [Algebra F K]
    [FiniteDimensional F K] {k n : ℕ} (hk0 : 0 < k) (hkn : k < n) :
    (uniform F (Fin n → F) k).IsRepresentable K ↔ n ≤ Module.finrank F K := by
  constructor
  · intro hrep
    obtain ⟨r, G, hG⟩ := (isRepresentable_iff_exists_eq_ofMatrix _).mp hrep
    obtain ⟨G', _, hG'⟩ := exists_fullRowRank_ofMatrix_eq hG
    have hrk : (uniform F (Fin n → F) k).rank = k := by
      rw [uniform_rank, Module.finrank_fin_fun, min_eq_left hkn.le]
    let e : Fin (uniform F (Fin n → F) k).rank ≃ Fin k := finCongr hrk
    let G'' : Matrix (Fin k) (Fin n) K := G'.reindex e (_root_.Equiv.refl (Fin n))
    have hG'' : ofMatrix F G'' = uniform F (Fin n → F) k := by
      rw [← ofMatrix_reindex (F := F) G' e (_root_.Equiv.refl (Fin n)), ← hG']
      refine ext_rk fun V ↦ ?_
      rw [comap_rk_apply]; congr 1; ext x; simp
    exact ofMatrix_uniform_singleton_bound hk0 hkn G'' hG''
  · exact uniform_isRepresentable_mooreMatrix hkn.le

end UniformRepresentability

/-! ### 2. Classical vs. $q$-Matroid Direct Sums (`R-DirSumClassMatr`) -/

section ClassicalVsQMatroidDirectSum

/-- Independent sets of `M₁.disjointSum M₂ h` are unions `I₁ ∪ I₂` of independent sets. -/
theorem classical_disjointSum_indep_iff {α : Type*} {M₁ M₂ : Matroid α}
    (h : Disjoint M₁.E M₂.E) (I : Set α) :
    (M₁.disjointSum M₂ h).Indep I ↔ ∃ I₁ I₂, M₁.Indep I₁ ∧ M₂.Indep I₂ ∧ I = I₁ ∪ I₂ := by
  constructor
  · intro hI
    obtain ⟨I₁, I₂, h₁, h₂, _, rfl⟩ := hI.eq_union_image_of_disjointSum
    exact ⟨I₁, I₂, h₁, h₂, rfl⟩
  · rintro ⟨I₁, I₂, h₁, h₂, rfl⟩
    have h1 : (I₁ ∪ I₂) ∩ M₁.E = I₁ := by
      rw [Set.union_inter_distrib_right, Set.inter_eq_self_of_subset_left h₁.subset_ground,
        (h.symm.mono_left h₂.subset_ground).inter_eq, Set.union_empty]
    have h2 : (I₁ ∪ I₂) ∩ M₂.E = I₂ := by
      rw [Set.union_inter_distrib_right, (h.mono_left h₁.subset_ground).inter_eq,
        Set.inter_eq_self_of_subset_left h₂.subset_ground, Set.empty_union]
    rw [Matroid.disjointSum_indep_iff, h1, h2]
    exact ⟨h₁, h₂, Set.union_subset (h₁.subset_ground.trans Set.subset_union_left)
      (h₂.subset_ground.trans Set.subset_union_right)⟩

/-- Circuits of `M₁.disjointSum M₂ h` are the circuits of `M₁` together with those of `M₂`. -/
theorem classical_disjointSum_isCircuit_iff {α : Type*} {M₁ M₂ : Matroid α}
    (h : Disjoint M₁.E M₂.E) (C : Set α) :
    (M₁.disjointSum M₂ h).IsCircuit C ↔ M₁.IsCircuit C ∨ M₂.IsCircuit C := by
  have dep_left {D : Set α} (hD : M₁.Dep D) : (M₁.disjointSum M₂ h).Dep D := by
    rw [Matroid.dep_iff, Matroid.disjointSum_ground_eq, Matroid.disjointSum_indep_iff]
    exact ⟨fun hI ↦ hD.not_indep (by simpa [Set.inter_eq_self_of_subset_left hD.subset_ground]
      using hI.1), hD.subset_ground.trans Set.subset_union_left⟩
  have dep_right {D : Set α} (hD : M₂.Dep D) : (M₁.disjointSum M₂ h).Dep D := by
    rw [Matroid.dep_iff, Matroid.disjointSum_ground_eq, Matroid.disjointSum_indep_iff]
    exact ⟨fun hI ↦ hD.not_indep (by simpa [Set.inter_eq_self_of_subset_left hD.subset_ground]
      using hI.2.1), hD.subset_ground.trans Set.subset_union_right⟩
  constructor
  · intro hC
    have hCE : C ⊆ M₁.E ∪ M₂.E := by
      simpa [Matroid.disjointSum_ground_eq] using hC.subset_ground
    have hnot : ¬ (M₁.disjointSum M₂ h).Indep C := hC.not_indep
    rw [Matroid.disjointSum_indep_iff] at hnot
    by_cases h1 : M₁.Indep (C ∩ M₁.E)
    · obtain ⟨C₂, hC₂sub, hC₂⟩ := (Matroid.dep_iff_superset_isCircuit'.mp
        ⟨fun h2 ↦ hnot ⟨h1, h2, hCE⟩, Set.inter_subset_right⟩).1
      exact Or.inr (by
        rwa [← hC.eq_of_dep_subset (dep_right hC₂.dep) (hC₂sub.trans Set.inter_subset_left)])
    · obtain ⟨C₁, hC₁sub, hC₁⟩ := (Matroid.dep_iff_superset_isCircuit'.mp
        ⟨h1, Set.inter_subset_right⟩).1
      exact Or.inl (by
        rwa [← hC.eq_of_dep_subset (dep_left hC₁.dep) (hC₁sub.trans Set.inter_subset_left)])
  · rintro (hC₁ | hC₂)
    · rw [Matroid.isCircuit_iff_forall_ssubset]
      refine ⟨dep_left hC₁.dep, fun I hIC ↦ ?_⟩
      have hIE : I ⊆ M₁.E := hIC.subset.trans hC₁.subset_ground
      rw [Matroid.disjointSum_indep_iff, Set.inter_eq_self_of_subset_left hIE,
        (h.mono_left hIE).inter_eq]
      exact ⟨hC₁.ssubset_indep hIC, M₂.empty_indep, hIE.trans Set.subset_union_left⟩
    · rw [Matroid.isCircuit_iff_forall_ssubset]
      refine ⟨dep_right hC₂.dep, fun I hIC ↦ ?_⟩
      have hIE : I ⊆ M₂.E := hIC.subset.trans hC₂.subset_ground
      rw [Matroid.disjointSum_indep_iff, (h.symm.mono_left hIE).inter_eq,
        Set.inter_eq_self_of_subset_left hIE]
      exact ⟨M₁.empty_indep, hC₂.ssubset_indep hIC, hIE.trans Set.subset_union_right⟩

/-- Flats of `M₁.disjointSum M₂ h` are unions `F₁ ∪ F₂` of flats of `M₁` and `M₂`. -/
theorem classical_disjointSum_isFlat_iff {α : Type*} {M₁ M₂ : Matroid α}
    (h : Disjoint M₁.E M₂.E) (F : Set α) :
    (M₁.disjointSum M₂ h).IsFlat F ↔ ∃ F₁ F₂, M₁.IsFlat F₁ ∧ M₂.IsFlat F₂ ∧ F = F₁ ∪ F₂ := by
  constructor
  · intro hF
    have hFE : F ⊆ M₁.E ∪ M₂.E := by
      simpa [Matroid.disjointSum_ground_eq] using hF.subset_ground
    have hcl : M₁.closure F ∪ M₂.closure F = F := by
      rw [← Matroid.disjointSum_closure_eq M₁ M₂ h F, hF.closure]
    have h1 : M₁.closure (F ∩ M₁.E) = F ∩ M₁.E := by
      have hi := congrArg (· ∩ M₁.E) hcl
      rwa [Set.union_inter_distrib_right,
        Set.inter_eq_self_of_subset_left (M₁.closure_subset_ground F),
        (h.symm.mono_left (M₂.closure_subset_ground F)).inter_eq, Set.union_empty,
        ← M₁.closure_inter_ground] at hi
    have h2 : M₂.closure (F ∩ M₂.E) = F ∩ M₂.E := by
      have hi := congrArg (· ∩ M₂.E) hcl
      rwa [Set.union_inter_distrib_right, (h.mono_left (M₁.closure_subset_ground F)).inter_eq,
        Set.inter_eq_self_of_subset_left (M₂.closure_subset_ground F), Set.empty_union,
        ← M₂.closure_inter_ground] at hi
    exact ⟨F ∩ M₁.E, F ∩ M₂.E, Matroid.isFlat_iff_closure_eq.mpr h1,
      Matroid.isFlat_iff_closure_eq.mpr h2,
      (Set.inter_eq_self_of_subset_left hFE).symm.trans (Set.inter_union_distrib_left F M₁.E M₂.E)⟩
  · rintro ⟨F₁, F₂, hF₁, hF₂, rfl⟩
    rw [Matroid.isFlat_iff_closure_eq, Matroid.disjointSum_closure_eq,
      ← M₁.closure_inter_ground (F₁ ∪ F₂), ← M₂.closure_inter_ground (F₁ ∪ F₂),
      Set.union_inter_distrib_right, Set.inter_eq_self_of_subset_left hF₁.subset_ground,
      (h.symm.mono_left hF₂.subset_ground).inter_eq, Set.union_empty,
      Set.union_inter_distrib_right, (h.mono_left hF₁.subset_ground).inter_eq,
      Set.inter_eq_self_of_subset_left hF₂.subset_ground, Set.empty_union, hF₁.closure, hF₂.closure]

/-- Open (cyclic) sets of `M₁.disjointSum M₂ h` are unions `O₁ ∪ O₂` of cyclic sets. -/
theorem classical_disjointSum_isCyclic_iff {α : Type*} {M₁ M₂ : Matroid α}
    (h : Disjoint M₁.E M₂.E) (O : Set α) :
    (M₁.disjointSum M₂ h).IsCyclic O ↔
      ∃ O₁ O₂, M₁.IsCyclic O₁ ∧ M₂.IsCyclic O₂ ∧ O = O₁ ∪ O₂ := by
  have hcyc : (M₁.disjointSum M₂ h).cyclicCore O = M₁.cyclicCore O ∪ M₂.cyclicCore O := by
    ext e
    simp only [Matroid.mem_cyclicCore_iff, Set.mem_union, classical_disjointSum_isCircuit_iff h]
    exact ⟨fun ⟨C, hC, hCO, heC⟩ ↦
        hC.elim (fun h ↦ Or.inl ⟨C, h, hCO, heC⟩) (fun h ↦ Or.inr ⟨C, h, hCO, heC⟩),
      fun hO ↦ hO.elim (fun ⟨C, hC, hCO, heC⟩ ↦ ⟨C, Or.inl hC, hCO, heC⟩)
        (fun ⟨C, hC, hCO, heC⟩ ↦ ⟨C, Or.inr hC, hCO, heC⟩)⟩
  constructor
  · rintro ⟨hOE, hEq⟩
    rw [Matroid.disjointSum_ground_eq] at hOE
    rw [hcyc] at hEq
    have h1 : M₁.cyclicCore (O ∩ M₁.E) = O ∩ M₁.E := by
      have hi := congrArg (· ∩ M₁.E) hEq
      rwa [Set.union_inter_distrib_right,
        Set.inter_eq_self_of_subset_left (M₁.cyclicCore_subset_ground O),
        (h.symm.mono_left (M₂.cyclicCore_subset_ground O)).inter_eq, Set.union_empty,
        ← M₁.cyclicCore_inter_ground] at hi
    have h2 : M₂.cyclicCore (O ∩ M₂.E) = O ∩ M₂.E := by
      have hi := congrArg (· ∩ M₂.E) hEq
      rwa [Set.union_inter_distrib_right, (h.mono_left (M₁.cyclicCore_subset_ground O)).inter_eq,
        Set.inter_eq_self_of_subset_left (M₂.cyclicCore_subset_ground O), Set.empty_union,
        ← M₂.cyclicCore_inter_ground] at hi
    exact ⟨O ∩ M₁.E, O ∩ M₂.E, ⟨Set.inter_subset_right, h1⟩, ⟨Set.inter_subset_right, h2⟩,
      (Set.inter_eq_self_of_subset_left hOE).symm.trans (Set.inter_union_distrib_left O M₁.E M₂.E)⟩
  · rintro ⟨O₁, O₂, hO₁, hO₂, rfl⟩
    rw [Matroid.isCyclic_def, Matroid.disjointSum_ground_eq]
    refine ⟨Set.union_subset (hO₁.subset_ground.trans Set.subset_union_left)
      (hO₂.subset_ground.trans Set.subset_union_right), ?_⟩
    rw [hcyc, ← M₁.cyclicCore_inter_ground (O₁ ∪ O₂), ← M₂.cyclicCore_inter_ground (O₁ ∪ O₂),
      Set.union_inter_distrib_right, Set.inter_eq_self_of_subset_left hO₁.subset_ground,
      (h.symm.mono_left hO₂.subset_ground).inter_eq, Set.union_empty,
      Set.union_inter_distrib_right, (h.mono_left hO₁.subset_ground).inter_eq,
      Set.inter_eq_self_of_subset_left hO₂.subset_ground, Set.empty_union,
      hO₁.cyclicCore_eq, hO₂.cyclicCore_eq]

/-- Disjoint sums of `K`-representable classical matroids are `K`-representable. -/
theorem classical_disjointSum_isRepresentableOver {α K : Type*} [DivisionRing K]
    {M₁ M₂ : Matroid α} (h : Disjoint M₁.E M₂.E)
    (hM₁ : M₁.IsRepresentableOver K) (hM₂ : M₂.IsRepresentableOver K) :
    (M₁.disjointSum M₂ h).IsRepresentableOver K :=
  hM₁.disjointSum h hM₂

/-- Block-diagonal matrix representation of classical matroid direct sums: the sum of two vector
matroids represented by `G₁` and `G₂` is represented by `Matrix.fromBlocks G₁ 0 0 G₂`. -/
theorem classical_sum_vectorMatroid_eq_fromBlocks {K : Type*} [DivisionRing K]
    {k₁ k₂ n₁ n₂ : ℕ} (G₁ : Matrix (Fin k₁) (Fin n₁) K) (G₂ : Matrix (Fin k₂) (Fin n₂) K) :
    (Matroid.vectorMatroid K G₁.col Set.univ).sum (Matroid.vectorMatroid K G₂.col Set.univ) =
      Matroid.vectorMatroid K (Matrix.fromBlocks G₁ 0 0 G₂).col Set.univ := by
  classical
  refine Matroid.ext_indep (by simp [Matroid.sum_ground]) fun I _ ↦ ?_
  rw [Matroid.sum_indep_iff, Matroid.vectorMatroid_indep_iff, Matroid.vectorMatroid_indep_iff,
    Matroid.vectorMatroid_indep_iff]
  simp only [Set.subset_univ, true_and]
  let e : ↑(Sum.inl ⁻¹' I) ⊕ ↑(Sum.inr ⁻¹' I) ≃ I :=
    { toFun := Sum.elim (fun x ↦ ⟨Sum.inl x.1, x.2⟩) (fun y ↦ ⟨Sum.inr y.1, y.2⟩)
      invFun := fun z ↦ match z with
        | ⟨Sum.inl a, ha⟩ => Sum.inl ⟨a, ha⟩
        | ⟨Sum.inr b, hb⟩ => Sum.inr ⟨b, hb⟩
      left_inv := fun s ↦ by cases s <;> rfl
      right_inv := fun ⟨z, _⟩ ↦ by cases z <;> rfl }
  rw [← linearIndependent_equiv e, Fintype.linearIndependent_iff, Fintype.linearIndependent_iff,
    Fintype.linearIndependent_iff]
  have hsplit (c : ↑(Sum.inl ⁻¹' I) ⊕ ↑(Sum.inr ⁻¹' I) → K) :
      (∑ s, c s • ((fun z : I ↦ (Matrix.fromBlocks G₁ 0 0 G₂).col z.1) ∘ e) s) =
        Sum.elim (∑ x, c (Sum.inl x) • G₁.col x.1) (∑ y, c (Sum.inr y) • G₂.col y.1) := by
    rw [Fintype.sum_sum_type]
    ext i
    cases i <;> simp [e, Finset.sum_apply, Matrix.col_apply]
  constructor
  · intro ⟨h₁, h₂⟩ c hc s
    rw [hsplit] at hc
    rcases s with x | y
    · exact h₁ _ (funext fun i₁ ↦ congrFun hc (Sum.inl i₁)) x
    · exact h₂ _ (funext fun i₂ ↦ congrFun hc (Sum.inr i₂)) y
  · intro h
    refine ⟨fun c₁ hc₁ x ↦ ?_, fun c₂ hc₂ y ↦ ?_⟩
    · exact h (Sum.elim c₁ 0) (by rw [hsplit]; ext i; cases i <;> simp [hc₁]) (Sum.inl x)
    · exact h (Sum.elim 0 c₂) (by rw [hsplit]; ext i; cases i <;> simp [hc₂]) (Sum.inr y)

private lemma linearIndependent_one_pair_zmod_two {K : Type*} [Field K] [Algebra (ZMod 2) K]
    {a : K} (ha0 : a ≠ 0) (ha1 : a ≠ 1) :
    LinearIndependent (ZMod 2) ![1, a] := by
  have h11 : (1 : K) + 1 = 0 := by
    simpa [map_add, map_one, map_zero] using congrArg (algebraMap (ZMod 2) K)
      (by decide : (1 + 1 : ZMod 2) = 0)
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  rw [Fin.sum_univ_two] at hc
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Algebra.smul_def] at hc
  have h01 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  rcases h01 (c 0) with hc0 | hc0 <;> rcases h01 (c 1) with hc1 | hc1
  · fin_cases i <;> simp [hc0, hc1]
  · simp only [hc0, hc1, map_zero, zero_mul, zero_add, map_one, one_mul] at hc
    exact (ha0 hc).elim
  · simp only [hc0, hc1, map_one, one_mul, map_zero, zero_mul, add_zero] at hc
    exact (one_ne_zero hc).elim
  · simp only [hc0, hc1, map_one, one_mul] at hc
    exact (ha1 (by calc a = (1 + 1) + a := by rw [h11, zero_add]
      _ = 1 + (1 + a) := add_assoc 1 1 a
      _ = 1 := by rw [hc, add_zero])).elim

private lemma ofMatrix_pair_eq_uniform_one {K : Type*} [Field K] [Algebra (ZMod 2) K]
    {a : K} (ha0 : a ≠ 0) (ha1 : a ≠ 1) :
    ofMatrix (ZMod 2) (Matrix.of fun (_ : Fin 1) ↦ ![1, a]) =
      uniform (ZMod 2) (Fin 2 → ZMod 2) 1 := by
  let G : Matrix (Fin 1) (Fin 2) K := Matrix.of fun _ ↦ ![1, a]
  rw [ofMatrix_eq_uniform_iff_forall_rank_mul_transpose (by decide : 1 ≤ 2),
    forall_rank_mul_transpose_iff_min_rankWeight (by decide : 1 ≤ 2)]
  intro u hu
  have hu0 : u 0 ≠ 0 := fun h0 ↦ hu (funext fun i ↦ by fin_cases i; exact h0)
  have huG : u ᵥ* G = u 0 • ![1, a] := by ext j; simp [G, Matrix.vecMul, dotProduct]
  rw [huG, ← RankMetric.rankWeight_eq_vectorRankWeight,
    RankMetric.rankWeight_smul_of_ne_zero (ZMod 2) K hu0,
    RankMetric.rankWeight_eq_vectorRankWeight, RankMetric.vectorRankWeight_def,
    finrank_span_eq_card (linearIndependent_one_pair_zmod_two ha0 ha1), Fintype.card_fin]

/-- Failure of `(e)` for $q$-matroids: over `F = ZMod 2` and `K = GaloisField 2 2`, there exist
matrices `G₁, G₂, G₂'` all representing `U_{1,2}(F₂)` such that `blockDiagMatrix G₁ G₂` and
`blockDiagMatrix G₁ G₂'` represent distinct $q$-matroids on `F₂⁴`. -/
theorem exists_blockDiagMatrix_ne_of_same_qMatroid :
    ∃ (G₁ G₂ G₂' : Matrix (Fin 1) (Fin 2) (GaloisField 2 2)),
      ofMatrix (ZMod 2) G₁ = uniform (ZMod 2) (Fin 2 → ZMod 2) 1 ∧
      ofMatrix (ZMod 2) G₂ = uniform (ZMod 2) (Fin 2 → ZMod 2) 1 ∧
      ofMatrix (ZMod 2) G₂' = uniform (ZMod 2) (Fin 2 → ZMod 2) 1 ∧
      ofMatrix (ZMod 2) (blockDiagMatrix G₁ G₂) ≠
        ofMatrix (ZMod 2) (blockDiagMatrix G₁ G₂') := by
  classical
  let K := GaloisField 2 2
  let _ := Fintype.ofFinite K
  have hcard : Fintype.card K = 4 := (Nat.card_eq_fintype_card.symm).trans
    (GaloisField.card 2 2 two_ne_zero)
  have ⟨ω, hωmem⟩ : ∃ ω : K, ω ≠ 0 ∧ ω ≠ 1 := by
    by_contra hnone; push Not at hnone
    have hle : (Finset.univ : Finset K).card ≤ ({0, 1} : Finset K).card :=
      Finset.card_le_card fun x _ ↦ by
        by_cases hx0 : x = 0 <;> simp [hx0, hnone x]
    have h2 : ({0, 1} : Finset K).card ≤ 2 := Finset.card_le_two
    rw [Finset.card_univ, hcard] at hle; omega
  obtain ⟨hω0, hω1⟩ := hωmem
  have hωp0 : ω + 1 ≠ 0 := fun h ↦ by
    have h11 : (1 : K) + 1 = 0 := by
      simpa [map_add, map_one, map_zero] using congrArg (algebraMap (ZMod 2) K)
        (by decide : (1 + 1 : ZMod 2) = 0)
    exact hω1 (by calc ω = ω + (1 + 1) := by rw [h11, add_zero]
      _ = (ω + 1) + 1 := (add_assoc ω 1 1).symm
      _ = 1 := by rw [h, zero_add])
  have hωp1 : ω + 1 ≠ 1 := fun h ↦ hω0 (add_eq_right.mp h)
  let G₁ : Matrix (Fin 1) (Fin 2) K := Matrix.of fun _ ↦ ![1, ω]
  let G₂ : Matrix (Fin 1) (Fin 2) K := Matrix.of fun _ ↦ ![1, ω]
  let G₂' : Matrix (Fin 1) (Fin 2) K := Matrix.of fun _ ↦ ![1, ω + 1]
  refine ⟨G₁, G₂, G₂', ofMatrix_pair_eq_uniform_one hω0 hω1,
    ofMatrix_pair_eq_uniform_one hω0 hω1, ofMatrix_pair_eq_uniform_one hωp0 hωp1, ?_⟩
  let Y : Matrix (Fin 2) (Fin 4) (ZMod 2) :=
    Matrix.of fun i j ↦ if (i : ℕ) = (j : ℕ) % 2 then 1 else 0
  let M₁ : Matrix (Fin 2) (Fin 2) K := blockDiagMatrix G₁ G₂ * (Y.map (algebraMap (ZMod 2) K))ᵀ
  let M₂ : Matrix (Fin 2) (Fin 2) K := blockDiagMatrix G₁ G₂' * (Y.map (algebraMap (ZMod 2) K))ᵀ
  have hblk (A B : Matrix (Fin 1) (Fin 2) K) (i j : Fin 2) :
      (blockDiagMatrix A B * (Y.map (algebraMap (ZMod 2) K))ᵀ) i j =
        if i = 0 then (if j = 0 then A 0 0 else A 0 1)
        else (if j = 0 then B 0 0 else B 0 1) := by
    fin_cases i
    · change (blockDiagMatrix A B * (Y.map (algebraMap (ZMod 2) K))ᵀ)
        (Fin.castAdd 1 (0 : Fin 1)) j = _
      rw [Matrix.mul_apply, Fin.sum_univ_add (a := 2) (b := 2), Fin.sum_univ_two, Fin.sum_univ_two]
      simp only [blockDiagMatrix_castAdd_castAdd, blockDiagMatrix_castAdd_natAdd]
      fin_cases j <;> simp [Y]
    · change (blockDiagMatrix A B * (Y.map (algebraMap (ZMod 2) K))ᵀ)
        (Fin.natAdd 1 (0 : Fin 1)) j = _
      rw [Matrix.mul_apply, Fin.sum_univ_add (a := 2) (b := 2), Fin.sum_univ_two, Fin.sum_univ_two]
      simp only [blockDiagMatrix_natAdd_castAdd, blockDiagMatrix_natAdd_natAdd]
      fin_cases j <;> simp [Y]
  have hM₁_rows : ∀ i : Fin 2, M₁.row i = ![1, ω] := fun i ↦ funext fun j ↦ by
    change (blockDiagMatrix G₁ G₂ * (Y.map (algebraMap (ZMod 2) K))ᵀ) i j = _
    rw [hblk]; fin_cases i <;> fin_cases j <;> simp [G₁, G₂]
  have hM₁_rk : M₁.rank = 1 := by
    have hspan : Submodule.span K (Set.range M₁.row) = K ∙ (![1, ω] : Fin 2 → K) := by
      refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
      · rintro _ ⟨i, rfl⟩; rw [hM₁_rows i]; exact Submodule.mem_span_singleton_self _
      · rintro _ rfl; rw [← hM₁_rows 0]; exact Submodule.subset_span ⟨0, rfl⟩
    rw [Matrix.rank_eq_finrank_span_row, hspan]
    exact finrank_span_singleton fun h ↦ one_ne_zero (congrFun h 0)
  have hM₂_entry (i j : Fin 2) :
      M₂ i j = if i = 0 then (if j = 0 then 1 else ω) else (if j = 0 then 1 else ω + 1) :=
    (hblk G₁ G₂' i j).trans (by fin_cases i <;> fin_cases j <;> simp [G₁, G₂'])
  have hM₂_det : M₂.det = 1 := by
    rw [Matrix.det_fin_two, hM₂_entry, hM₂_entry, hM₂_entry, hM₂_entry]; simp
  have hM₂_rk : M₂.rank = 2 := by
    have hunit : IsUnit M₂ :=
      (Matrix.isUnit_iff_isUnit_det M₂).mpr (by rw [hM₂_det]; exact isUnit_one)
    have hli : LinearIndependent K M₂.row :=
      Matrix.vecMul_injective_iff.mp (Matrix.vecMul_injective_of_isUnit hunit)
    simpa using hli.rank_matrix
  intro heq
  have hrk := congrArg (fun M : QMatroid (ZMod 2) (Fin 4 → ZMod 2) ↦
    M.rk (Submodule.span (ZMod 2) (Set.range Y))) heq
  rw [ofMatrix_rk_rowSpace, ofMatrix_rk_rowSpace] at hrk
  change M₁.rank = M₂.rank at hrk
  omega

end ClassicalVsQMatroidDirectSum

/-! ### 3. Direct-Sum Excess Formulas and Loop-Space Lifting (`T-DirSum`, `R-M1prime`) -/

section DirectSumExcessAndLifting

private lemma coe_nat_sInf_eq_add_sInf_int_local {α : Type*} {s : Set α} (c : ℕ) (g d : α → ℕ)
    (hd : ∀ a ∈ s, d a ≤ c) (hs : s.Nonempty) :
    ((sInf ((fun a ↦ g a + (c - d a)) '' s) : ℕ) : ℤ) =
      c + sInf ((fun a ↦ (g a : ℤ) - d a) '' s) := by
  obtain ⟨a₀, ha₀, hEq⟩ := Nat.sInf_mem (hs.image fun a ↦ g a + (c - d a))
  dsimp only at hEq
  have hle0 := hd a₀ ha₀
  have hlb : ∀ z ∈ (fun a ↦ (g a : ℤ) - d a) '' s, (g a₀ : ℤ) - d a₀ ≤ z := by
    rintro _ ⟨a, ha, rfl⟩
    have hle := Nat.sInf_le (s := (fun b ↦ g b + (c - d b)) '' s) ⟨a, ha, rfl⟩
    have hda := hd a ha
    dsimp only at hle ⊢; omega
  have hsInf : sInf ((fun a ↦ (g a : ℤ) - d a) '' s) = (g a₀ : ℤ) - d a₀ :=
    le_antisymm (csInf_le ⟨_, hlb⟩ ⟨a₀, ha₀, rfl⟩) (le_csInf ⟨_, ⟨a₀, ha₀, rfl⟩⟩ hlb)
  rw [hsInf, ← hEq]; omega

/-- Integer-valued excess-set rank formula `(e-rho)` for `M₁.directSum M₂`:
`rk V = dim V + min_{X ∈ 𝒳₀ ∩ L(V)} (rk₁'(X) + rk₂'(X) - dim X)`. -/
theorem directSum_rk_coe_int_eq_sInf_excessSet {F E₁ E₂ : Type*} [DivisionRing F]
    [AddCommGroup E₁] [Module F E₁] [FiniteDimensional F E₁]
    [AddCommGroup E₂] [Module F E₂] [FiniteDimensional F E₂]
    (M₁ : QMatroid F E₁) (M₂ : QMatroid F E₂) (V : Submodule F (E₁ × E₂)) :
    ((M₁.directSum M₂).rk V : ℤ) = Module.finrank F V +
      sInf ((fun X : Submodule F (E₁ × E₂) ↦
        ((M₁.liftFst E₂).rk X : ℤ) + (liftSnd E₁ M₂).rk X - Module.finrank F X) ''
        ({⊥} ∪ {X | X ∈ directSumExcessSet M₁ M₂ ∧ X ≤ V})) := by
  rw [directSum_rk_eq_sInf_excessSet]
  simpa only [Nat.cast_add] using coe_nat_sInf_eq_add_sInf_int_local
    (s := {⊥} ∪ {X | X ∈ directSumExcessSet M₁ M₂ ∧ X ≤ V})
    (Module.finrank F V)
    (fun X : Submodule F (E₁ × E₂) ↦ (M₁.liftFst E₂).rk X + (liftSnd E₁ M₂).rk X)
    (fun X ↦ Module.finrank F X)
    (fun _ hX ↦ hX.elim
      (fun h ↦ by rw [Set.mem_singleton_iff.mp h, finrank_bot]; exact Nat.zero_le _)
      fun ⟨_, hXV⟩ ↦ Submodule.finrank_mono hXV)
    ⟨⊥, Or.inl rfl⟩

/-- Alternative integer-valued rank formula `(e-rhoDSAlt)` for `M₁.directSum M₂` over `X ≤ V`. -/
theorem directSum_rk_coe_int_eq_sInf_le {F E₁ E₂ : Type*} [DivisionRing F]
    [AddCommGroup E₁] [Module F E₁] [FiniteDimensional F E₁]
    [AddCommGroup E₂] [Module F E₂] [FiniteDimensional F E₂]
    (M₁ : QMatroid F E₁) (M₂ : QMatroid F E₂) (V : Submodule F (E₁ × E₂)) :
    ((M₁.directSum M₂).rk V : ℤ) = Module.finrank F V +
      sInf ((fun X : Submodule F (E₁ × E₂) ↦
        ((M₁.liftFst E₂).rk X : ℤ) + (liftSnd E₁ M₂).rk X - Module.finrank F X) ''
        {X | X ≤ V}) := by
  rw [directSum_def, union_rk_coe_int]

/-- A subspace `V` is dependent in `M₁.directSum M₂` iff it contains an element of
`directSumExcessSet M₁ M₂`. -/
theorem directSum_isDep_iff_exists_excessSet {F E₁ E₂ : Type*} [DivisionRing F]
    [AddCommGroup E₁] [Module F E₁] [FiniteDimensional F E₁]
    [AddCommGroup E₂] [Module F E₂] [FiniteDimensional F E₂]
    (M₁ : QMatroid F E₁) (M₂ : QMatroid F E₂) (V : Submodule F (E₁ × E₂)) :
    (M₁.directSum M₂).IsDep V ↔ ∃ X ∈ directSumExcessSet M₁ M₂, X ≤ V := by
  rw [isDep_def, directSum_isIndep_iff_disjoint_excessSet]; push Not
  exact exists_congr fun _ ↦ and_comm

/-- Lifting the trivial $q$-matroid along the second projection yields `trivial F (E₁ × E₂)`. -/
theorem liftSnd_trivial_eq_trivial {F : Type*} (E₁ E₂ : Type*) [DivisionRing F]
    [AddCommGroup E₁] [Module F E₁] [FiniteDimensional F E₁]
    [AddCommGroup E₂] [Module F E₂] [FiniteDimensional F E₂] :
    liftSnd E₁ (trivial F E₂) = trivial F (E₁ × E₂) :=
  ext_rk fun V ↦ by rw [liftSnd_rk_apply, trivial_rk_apply, trivial_rk_apply]

/-- Lifting the trivial $q$-matroid along the first projection yields `trivial F (E₁ × E₂)`. -/
theorem liftFst_trivial_eq_trivial {F : Type*} (E₁ E₂ : Type*) [DivisionRing F]
    [AddCommGroup E₁] [Module F E₁] [FiniteDimensional F E₁]
    [AddCommGroup E₂] [Module F E₂] [FiniteDimensional F E₂] :
    (trivial F E₁).liftFst E₂ = trivial F (E₁ × E₂) :=
  ext_rk fun V ↦ by rw [liftFst_rk_apply, trivial_rk_apply, trivial_rk_apply]

/-- Direct sum with the trivial $q$-matroid on the right coincides with `liftFst`. -/
theorem directSum_trivial_right_eq_liftFst {F E₁ E₂ : Type*} [DivisionRing F]
    [AddCommGroup E₁] [Module F E₁] [FiniteDimensional F E₁]
    [AddCommGroup E₂] [Module F E₂] [FiniteDimensional F E₂]
    (M₁ : QMatroid F E₁) : M₁.directSum (trivial F E₂) = M₁.liftFst E₂ := by
  rw [directSum_def, liftSnd_trivial_eq_trivial, union_trivial_right]

/-- Direct sum with the trivial $q$-matroid on the left coincides with `liftSnd`. -/
theorem trivial_directSum_left_eq_liftSnd {F E₁ E₂ : Type*} [DivisionRing F]
    [AddCommGroup E₁] [Module F E₁] [FiniteDimensional F E₁]
    [AddCommGroup E₂] [Module F E₂] [FiniteDimensional F E₂]
    (M₂ : QMatroid F E₂) : (trivial F E₁).directSum M₂ = liftSnd E₁ M₂ := by
  rw [directSum_def, liftFst_trivial_eq_trivial, union_trivial_left]

/-- Adding a loop space to `ofMatrix F G` is represented by `appendZeroCols G n₂ = (G | 0)`. -/
theorem liftFst_ofMatrix_eq {F K : Type*} [Field F] [Field K] [Algebra F K]
    {k n₁ : ℕ} (G : Matrix (Fin k) (Fin n₁) K) (n₂ : ℕ) :
    ((ofMatrix F G).liftFst (Fin n₂ → F)).mapEquiv (prodFinFunEquiv F n₁ n₂) =
      ofMatrix F (appendZeroCols G n₂) := by
  have hcomp :
      (matrixToLinearMap F (appendZeroCols G n₂)).comp (prodFinFunEquiv F n₁ n₂).toLinearMap =
        (matrixToLinearMap F G).comp (LinearMap.fst F (Fin n₁ → F) (Fin n₂ → F)) := by
    apply LinearMap.ext; rintro ⟨x, y⟩; ext i
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, matrixToLinearMap_apply,
      LinearMap.fst_apply, Matrix.mulVec, dotProduct]
    rw [← Equiv.sum_comp finSumFinEquiv]; simp
  have hcomap : (ofMatrix F (appendZeroCols G n₂)).comap (prodFinFunEquiv F n₁ n₂) =
      (ofMatrix F G).liftFst (Fin n₂ → F) := by
    rw [ofMatrix_def, ofLinearMap_comp_linearEquiv, hcomp]
    refine ext_rk fun W ↦ ?_
    rw [ofLinearMap_rk_apply, liftFst_rk_apply, ofMatrix_rk_apply, LinearMap.coe_comp,
      Set.image_comp, Submodule.map_coe]
  rw [← hcomap, mapEquiv_comap]

/-- Direct sum of `ofMatrix F G` with the trivial $q$-matroid on `Fin n₂ → F` is represented
under `prodFinFunEquiv F n₁ n₂` by `(G | 0)`. -/
theorem directSum_trivial_right_ofMatrix_eq {F K : Type*} [Field F] [Field K] [Algebra F K]
    {k n₁ : ℕ} (G : Matrix (Fin k) (Fin n₁) K) (n₂ : ℕ) :
    ((ofMatrix F G).directSum (trivial F (Fin n₂ → F))).mapEquiv (prodFinFunEquiv F n₁ n₂) =
      ofMatrix F (appendZeroCols G n₂) := by
  rw [directSum_trivial_right_eq_liftFst, liftFst_ofMatrix_eq]

/-- Lifting a `K`-representable $q$-matroid along the first projection preserves
`K`-representability. -/
theorem IsRepresentable.liftFst {F K E₁ : Type*} [Field F] [Field K] [Algebra F K]
    [AddCommGroup E₁] [Module F E₁] [FiniteDimensional F E₁]
    {M₁ : QMatroid F E₁} (hM₁ : M₁.IsRepresentable K)
    (E₂ : Type*) [AddCommGroup E₂] [Module F E₂] [FiniteDimensional F E₂] :
    (M₁.liftFst E₂).IsRepresentable K := by
  obtain ⟨k, φ, rfl⟩ := hM₁.exists_ofLinearMap
  have heq : (ofLinearMap K φ).liftFst E₂ =
      ofLinearMap K (φ.comp (LinearMap.fst F E₁ E₂)) := ext_rk fun V ↦ by
    rw [liftFst_rk_apply, ofLinearMap_rk_apply, ofLinearMap_rk_apply, LinearMap.coe_comp,
      Set.image_comp, Submodule.map_coe]
  rw [heq]; exact isRepresentable_ofLinearMap _

/-- Lifting a `K`-representable $q$-matroid along the second projection preserves
`K`-representability. -/
theorem IsRepresentable.liftSnd {F K E₂ : Type*} [Field F] [Field K] [Algebra F K]
    (E₁ : Type*) [AddCommGroup E₁] [Module F E₁] [FiniteDimensional F E₁]
    [AddCommGroup E₂] [Module F E₂] [FiniteDimensional F E₂]
    {M₂ : QMatroid F E₂} (hM₂ : M₂.IsRepresentable K) :
    (QMatroid.liftSnd E₁ M₂).IsRepresentable K := by
  obtain ⟨k, φ, rfl⟩ := hM₂.exists_ofLinearMap
  have heq : QMatroid.liftSnd E₁ (ofLinearMap K φ) =
      ofLinearMap K (φ.comp (LinearMap.snd F E₁ E₂)) := ext_rk fun V ↦ by
    rw [liftSnd_rk_apply, ofLinearMap_rk_apply, ofLinearMap_rk_apply, LinearMap.coe_comp,
      Set.image_comp, Submodule.map_coe]
  rw [heq]; exact isRepresentable_ofLinearMap _

/-- Taking the direct sum with a trivial $q$-matroid on the right preserves `K`-representability. -/
theorem IsRepresentable.directSum_trivial_right {F K E₁ E₂ : Type*} [Field F] [Field K]
    [Algebra F K] [AddCommGroup E₁] [Module F E₁] [FiniteDimensional F E₁]
    [AddCommGroup E₂] [Module F E₂] [FiniteDimensional F E₂]
    {M₁ : QMatroid F E₁} (hM₁ : M₁.IsRepresentable K) :
    (M₁.directSum (trivial F E₂)).IsRepresentable K := by
  rw [directSum_trivial_right_eq_liftFst]; exact IsRepresentable.liftFst hM₁ E₂

/-- Taking the direct sum with a trivial $q$-matroid on the left preserves `K`-representability. -/
theorem IsRepresentable.trivial_directSum_left {F K E₁ E₂ : Type*} [Field F] [Field K]
    [Algebra F K] [AddCommGroup E₁] [Module F E₁] [FiniteDimensional F E₁]
    [AddCommGroup E₂] [Module F E₂] [FiniteDimensional F E₂]
    {M₂ : QMatroid F E₂} (hM₂ : M₂.IsRepresentable K) :
    ((trivial F E₁).directSum M₂).IsRepresentable K := by
  rw [trivial_directSum_left_eq_liftSnd]; exact IsRepresentable.liftSnd E₁ hM₂

end DirectSumExcessAndLifting

/-! ### 4. Subspace Collections of Direct Sums (`R-DSPropSpaces`) -/

section DirectSumPropertySpaces

/-- Strictness witness for independent spaces of a direct sum: in `U_{1,2}(F₂) ⊕ U_{1,2}(F₂)`,
the diagonal line `span {(![1, 0], ![1, 0])}` is independent and not of the form `I₁ × I₂`. -/
theorem directSum_uniform_one_zmod_two_isIndep_strict :
    let U := uniform (ZMod 2) (Fin 2 → ZMod 2) 1
    let L : Submodule (ZMod 2) ((Fin 2 → ZMod 2) × (Fin 2 → ZMod 2)) :=
      (ZMod 2) ∙ ((![1, 0] : Fin 2 → ZMod 2), (![1, 0] : Fin 2 → ZMod 2))
    (U.directSum U).IsIndep L ∧
      ∀ I₁ I₂ : Submodule (ZMod 2) (Fin 2 → ZMod 2), L ≠ I₁.prod I₂ :=
  ⟨directSum_uniform_one_zmod_two_isIndep_diag,
    directSum_uniform_one_zmod_two_isFlat_and_not_isCyclicFlat_diag.2.2⟩

/-- Strictness witness for flats of a direct sum: in `U_{1,2}(F₂) ⊕ U_{1,2}(F₂)`, the diagonal
line `span {(![1, 0], ![1, 0])}` is a flat that is neither a cyclic flat nor of the form
`F₁ × F₂`. -/
theorem directSum_uniform_one_zmod_two_isFlat_strict :
    let U := uniform (ZMod 2) (Fin 2 → ZMod 2) 1
    let L : Submodule (ZMod 2) ((Fin 2 → ZMod 2) × (Fin 2 → ZMod 2)) :=
      (ZMod 2) ∙ ((![1, 0] : Fin 2 → ZMod 2), (![1, 0] : Fin 2 → ZMod 2))
    (U.directSum U).IsFlat L ∧ ¬ (U.directSum U).IsCyclicFlat L ∧
      ∀ F₁ F₂ : Submodule (ZMod 2) (Fin 2 → ZMod 2), L ≠ F₁.prod F₂ :=
  directSum_uniform_one_zmod_two_isFlat_and_not_isCyclicFlat_diag

/-- Strictness witness for circuits and open spaces of a direct sum: in `U_{1,2}(F₂) ⊕ U_{1,2}(F₂)`,
the hyperplane `V = ker ((x, y) ↦ x 0 - y 0)` is both a circuit and open, yet is not of the form
`C₁.map inl`, `C₂.map inr`, or `O₁ × O₂`. -/
theorem directSum_uniform_one_zmod_two_isCircuit_isOpen_strict :
    let E := Fin 2 → ZMod 2
    let U := uniform (ZMod 2) E 1
    let V : Submodule (ZMod 2) (E × E) :=
      LinearMap.ker ((LinearMap.proj 0).comp (LinearMap.fst (ZMod 2) E E) -
        (LinearMap.proj 0).comp (LinearMap.snd (ZMod 2) E E))
    (U.directSum U).IsCircuit V ∧ (U.directSum U).IsOpen V ∧
      (∀ C₁ : Submodule (ZMod 2) E, V ≠ C₁.map (LinearMap.inl (ZMod 2) E E)) ∧
      (∀ C₂ : Submodule (ZMod 2) E, V ≠ C₂.map (LinearMap.inr (ZMod 2) E E)) ∧
      (∀ O₁ O₂ : Submodule (ZMod 2) E, V ≠ O₁.prod O₂) := by
  intro E U V
  let φ : (E × E) →ₗ[ZMod 2] ZMod 2 :=
    (LinearMap.proj 0).comp (LinearMap.fst (ZMod 2) E E) -
      (LinearMap.proj 0).comp (LinearMap.snd (ZMod 2) E E)
  have hV : V = LinearMap.ker φ := rfl
  have hφ_surj : LinearMap.range φ = ⊤ := eq_top_iff.mpr fun c _ ↦ by
    refine ⟨(c • (![1, 0] : Fin 2 → ZMod 2), (0 : Fin 2 → ZMod 2)), ?_⟩
    dsimp only [φ, E]; simp
  have hrn := LinearMap.finrank_range_add_finrank_ker φ
  rw [hφ_surj, finrank_top, Module.finrank_prod, Module.finrank_fin_fun,
    Module.finrank_self, ← hV] at hrn
  have hdimV : Module.finrank (ZMod 2) V = 3 := by omega
  have hVexc : V ∈ directSumExcessSet U U := by
    rw [mem_directSumExcessSet_iff, liftFst_rk_apply, liftSnd_rk_apply, hdimV]
    have h1 : U.rk (V.map (LinearMap.fst (ZMod 2) E E)) ≤ 1 :=
      (U.rk_le_rank _).trans (by rw [uniform_rank]; exact min_le_left _ _)
    have h2 : U.rk (V.map (LinearMap.snd (ZMod 2) E E)) ≤ 1 :=
      (U.rk_le_rank _).trans (by rw [uniform_rank]; exact min_le_left _ _)
    omega
  have hcirc : (U.directSum U).IsCircuit V := by
    rw [directSum_isCircuit_iff_minimal_excessSet]
    refine ⟨hVexc, fun D hDexc hDV ↦ ?_⟩
    by_contra hnot
    have hDdim : Module.finrank (ZMod 2) D ≤ 2 := by
      have := Submodule.finrank_lt_finrank_of_lt (lt_of_le_not_ge hDV hnot); omega
    dsimp only at hDexc
    rw [mem_directSumExcessSet_iff, liftFst_rk_apply, liftSnd_rk_apply] at hDexc
    rcases Nat.lt_trichotomy (Module.finrank (ZMod 2) D) 1 with h0 | h1 | h2
    · omega
    · have hDne : D ≠ ⊥ := fun hbot ↦ by rw [hbot, finrank_bot] at h1; omega
      obtain ⟨⟨x₁, x₂⟩, hxD, hxne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hDne
      have hne_or : x₁ ≠ 0 ∨ x₂ ≠ 0 := by
        by_contra hboth; push Not at hboth; exact hxne (Prod.ext hboth.1 hboth.2)
      rcases hne_or with hx₁ | hx₂
      · have hdim1 : 1 ≤ Module.finrank (ZMod 2) (D.map (LinearMap.fst (ZMod 2) E E)) :=
          (finrank_span_singleton hx₁).symm.trans_le (Submodule.finrank_mono
            (span_le.mpr (Set.singleton_subset_iff.mpr ⟨(x₁, x₂), hxD, rfl⟩)))
        rw [uniform_rk_apply, uniform_rk_apply] at hDexc; omega
      · have hdim2 : 1 ≤ Module.finrank (ZMod 2) (D.map (LinearMap.snd (ZMod 2) E E)) :=
          (finrank_span_singleton hx₂).symm.trans_le (Submodule.finrank_mono
            (span_le.mpr (Set.singleton_subset_iff.mpr ⟨(x₁, x₂), hxD, rfl⟩)))
        rw [uniform_rk_apply, uniform_rk_apply] at hDexc; omega
    · have h2' : Module.finrank (ZMod 2) D = 2 := by omega
      rw [uniform_rk_apply, uniform_rk_apply, h2'] at hDexc
      have hzero : Module.finrank (ZMod 2) (D.map (LinearMap.fst (ZMod 2) E E)) = 0 ∨
          Module.finrank (ZMod 2) (D.map (LinearMap.snd (ZMod 2) E E)) = 0 := by omega
      rcases hzero with hfst0 | hsnd0
      · have hbot := finrank_eq_zero.mp hfst0
        have hle : D ≤ (⊥ : Submodule (ZMod 2) E).prod ⊤ := fun ⟨a, b⟩ hab ↦
          ⟨by have ha : a ∈ D.map (LinearMap.fst (ZMod 2) E E) := ⟨(a, b), hab, rfl⟩
              rwa [hbot, Submodule.mem_bot] at ha, Submodule.mem_top⟩
        have hdimp : Module.finrank (ZMod 2)
            ↥((⊥ : Submodule (ZMod 2) E).prod (⊤ : Submodule (ZMod 2) E)) = 2 := by
          rw [((⊥ : Submodule (ZMod 2) E).prodEquiv (⊤ : Submodule (ZMod 2) E)).finrank_eq,
            Module.finrank_prod, finrank_bot, finrank_top, Module.finrank_fin_fun]
        have hDeq := Submodule.eq_of_le_of_finrank_eq hle (h2'.trans hdimp.symm)
        have h0 : φ ((0 : Fin 2 → ZMod 2), (![1, 0] : Fin 2 → ZMod 2)) = 0 :=
          LinearMap.mem_ker.mp (hV ▸ hDV (hDeq ▸ ⟨Submodule.zero_mem _, Submodule.mem_top⟩))
        dsimp only [φ, E] at h0; simp at h0
      · have hbot := finrank_eq_zero.mp hsnd0
        have hle : D ≤ (⊤ : Submodule (ZMod 2) E).prod ⊥ := fun ⟨a, b⟩ hab ↦
          ⟨Submodule.mem_top, by
            have hb : b ∈ D.map (LinearMap.snd (ZMod 2) E E) := ⟨(a, b), hab, rfl⟩
            rwa [hbot, Submodule.mem_bot] at hb⟩
        have hdimp : Module.finrank (ZMod 2)
            ↥((⊤ : Submodule (ZMod 2) E).prod (⊥ : Submodule (ZMod 2) E)) = 2 := by
          rw [((⊤ : Submodule (ZMod 2) E).prodEquiv (⊥ : Submodule (ZMod 2) E)).finrank_eq,
            Module.finrank_prod, finrank_top, finrank_bot, Module.finrank_fin_fun]
        have hDeq := Submodule.eq_of_le_of_finrank_eq hle (h2'.trans hdimp.symm)
        have h0 : φ ((![1, 0] : Fin 2 → ZMod 2), (0 : Fin 2 → ZMod 2)) = 0 :=
          LinearMap.mem_ker.mp (hV ▸ hDV (hDeq ▸ ⟨Submodule.mem_top, Submodule.zero_mem _⟩))
        dsimp only [φ, E] at h0; simp at h0
  have hopen : (U.directSum U).IsOpen V :=
    ⟨{V}, fun _ hC ↦ (Set.mem_singleton_iff.mp hC) ▸ hcirc, sSup_singleton.symm⟩
  refine ⟨hcirc, hopen, ?_, ?_, ?_⟩
  · intro C₁ heq
    have hle : Module.finrank (ZMod 2) (C₁.map (LinearMap.inl (ZMod 2) E E)) ≤ 2 := by
      rw [← (Submodule.equivMapOfInjective (LinearMap.inl (ZMod 2) E E)
        LinearMap.inl_injective C₁).finrank_eq]
      exact (Submodule.finrank_le C₁).trans_eq (Module.finrank_fin_fun _)
    rw [← heq, hdimV] at hle; omega
  · intro C₂ heq
    have hle : Module.finrank (ZMod 2) (C₂.map (LinearMap.inr (ZMod 2) E E)) ≤ 2 := by
      rw [← (Submodule.equivMapOfInjective (LinearMap.inr (ZMod 2) E E)
        LinearMap.inr_injective C₂).finrank_eq]
      exact (Submodule.finrank_le C₂).trans_eq (Module.finrank_fin_fun _)
    rw [← heq, hdimV] at hle; omega
  · intro O₁ O₂ heq
    have hdiag : ((![1, 0] : Fin 2 → ZMod 2), (![1, 0] : Fin 2 → ZMod 2)) ∈ V := by
      rw [hV, LinearMap.mem_ker]; dsimp only [φ, E]; simp
    rw [heq] at hdiag
    have h0 : φ ((![1, 0] : Fin 2 → ZMod 2), (0 : Fin 2 → ZMod 2)) = 0 := LinearMap.mem_ker.mp
      (hV ▸ (heq.symm ▸ (⟨hdiag.1, O₂.zero_mem⟩ :
        ((![1, 0] : Fin 2 → ZMod 2), (0 : Fin 2 → ZMod 2)) ∈ O₁.prod O₂)))
    dsimp only [φ, E] at h0; simp at h0

universe u v w

/-- Summary of subspace collections under direct sum (`R-DSPropSpaces`): products preserve
independence, flats, and open spaces, `inl`/`inr` preserve circuits, all four inclusions can be
strict, whereas cyclic flats of `M₁.directSum M₂` are precisely products `Z₁ × Z₂` of cyclic
flats. -/
theorem directSum_propSpaces_summary :
    (∀ {F : Type u} {E₁ : Type v} {E₂ : Type w} [Field F]
      [AddCommGroup E₁] [Module F E₁] [FiniteDimensional F E₁]
      [AddCommGroup E₂] [Module F E₂] [FiniteDimensional F E₂]
      (M₁ : QMatroid F E₁) (M₂ : QMatroid F E₂),
        (∀ I₁ I₂, M₁.IsIndep I₁ → M₂.IsIndep I₂ → (M₁.directSum M₂).IsIndep (I₁.prod I₂)) ∧
        (∀ F₁ F₂, M₁.IsFlat F₁ → M₂.IsFlat F₂ → (M₁.directSum M₂).IsFlat (F₁.prod F₂)) ∧
        (∀ O₁ O₂, M₁.IsOpen O₁ → M₂.IsOpen O₂ → (M₁.directSum M₂).IsOpen (O₁.prod O₂)) ∧
        (∀ C₁, M₁.IsCircuit C₁ →
          (M₁.directSum M₂).IsCircuit (C₁.map (LinearMap.inl F E₁ E₂))) ∧
        (∀ C₂, M₂.IsCircuit C₂ →
          (M₁.directSum M₂).IsCircuit (C₂.map (LinearMap.inr F E₁ E₂))) ∧
        (∀ Z, (M₁.directSum M₂).IsCyclicFlat Z ↔
          ∃ Z₁ Z₂, M₁.IsCyclicFlat Z₁ ∧ M₂.IsCyclicFlat Z₂ ∧ Z = Z₁.prod Z₂)) ∧
    (let E := Fin 2 → ZMod 2
     let U := uniform (ZMod 2) E 1
     let M := U.directSum U
     (∃ I, M.IsIndep I ∧ ∀ I₁ I₂ : Submodule (ZMod 2) E, I ≠ I₁.prod I₂) ∧
     (∃ F, M.IsFlat F ∧ ∀ F₁ F₂ : Submodule (ZMod 2) E, F ≠ F₁.prod F₂) ∧
     (∃ C, M.IsCircuit C ∧
       (∀ C₁ : Submodule (ZMod 2) E, C ≠ C₁.map (LinearMap.inl (ZMod 2) E E)) ∧
       (∀ C₂ : Submodule (ZMod 2) E, C ≠ C₂.map (LinearMap.inr (ZMod 2) E E))) ∧
     (∃ O, M.IsOpen O ∧ ∀ O₁ O₂ : Submodule (ZMod 2) E, O ≠ O₁.prod O₂)) := by
  refine ⟨fun M₁ M₂ ↦ ⟨fun _ _ h₁ h₂ ↦ M₁.directSum_isIndep_prod M₂ h₁ h₂,
    fun _ _ h₁ h₂ ↦ M₁.directSum_isFlat_prod M₂ h₁ h₂,
    fun _ _ h₁ h₂ ↦ M₁.directSum_isOpen_prod M₂ h₁ h₂,
    fun _ h₁ ↦ M₁.directSum_isCircuit_map_inl M₂ h₁,
    fun _ h₂ ↦ M₁.directSum_isCircuit_map_inr M₂ h₂,
    fun Z ↦ M₁.directSum_isCyclicFlat_iff M₂ Z⟩, ?_⟩
  obtain ⟨hInd, hIndNe⟩ := directSum_uniform_one_zmod_two_isIndep_strict
  obtain ⟨hFlat, -, hFlatNe⟩ := directSum_uniform_one_zmod_two_isFlat_strict
  obtain ⟨hCirc, hOpen, hC₁Ne, hC₂Ne, hONe⟩ :=
    directSum_uniform_one_zmod_two_isCircuit_isOpen_strict
  exact ⟨⟨_, hInd, hIndNe⟩, ⟨_, hFlat, hFlatNe⟩, ⟨_, hCirc, hC₁Ne, hC₂Ne⟩, ⟨_, hOpen, hONe⟩⟩

end DirectSumPropertySpaces

end Papers.arxiv_2211_11626
