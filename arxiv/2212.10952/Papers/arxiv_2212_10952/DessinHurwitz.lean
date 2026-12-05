module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Alexandrov, "On W-operators and
   superintegrability for dessins d'enfant", arXiv:2212.10952 (v1),
   https://arxiv.org/abs/2212.10952, DOI: https://doi.org/10.1140/epjc/s10052-023-11308-1.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_10952.HurwitzDessins
public import TauCeti.Combinatorics.PermutationTriple.Basic
public import TauCeti.Combinatorics.RibbonGraph.OfPermutationTriple

import TauCeti.Combinatorics.RibbonGraph.Genus
import TauCeti.GroupTheory.Perm.OrbitCount.Basic
import TauCeti.GroupTheory.Perm.Partition
import TauCeti.RepresentationTheory.CharacterTable.CentralCharacter
import TauCeti.RepresentationTheory.CharacterTable.ClassSum.Representation
import TauCeti.RepresentationTheory.Symmetric.ClassSize
import TauCeti.RepresentationTheory.Symmetric.Specht.Orthogonality

/-!
# Dessins d'Enfant and Double / Orbifold Strictly Monotone Hurwitz Numbers (Eqs. (9)–(10))

Formalizes the dessin d'enfant / `TauCeti.PermutationTriple.ribbonGraph` (`BipartiteRibbonGraph`)
enumerative geometry interpretation of `zTwoComponent` (Eq. (9)) and `zPartFun` (Eq. (10)) in
Section 3 of `arXiv:2212.10952v1`.

## Main declarations

* `Papers.arxiv_2212_10952.coeff_timePsumPart`,
  `Papers.arxiv_2212_10952.partitionOfFinsupp`: explicit monomial coefficients and partition
  correspondence.
* `Papers.arxiv_2212_10952.dessinTripleSet`,
  `Papers.arxiv_2212_10952.dessinTripleGeneratingSum`,
  `Papers.arxiv_2212_10952.factorial_mul_dessinTripleGeneratingSum_eq_sum_schur`:
  Hurwitz--Frobenius character identity for bipartite ribbon graphs / dessins d'enfant.
* `Papers.arxiv_2212_10952.strictlyMonotoneDoubleSet`,
  `Papers.arxiv_2212_10952.strictlyMonotoneDoubleCount`,
  `Papers.arxiv_2212_10952.dessinTripleGeneratingSum_eq_sum_strictlyMonotone`:
  bijection with strictly monotone `k`-step transposition factorizations and expansion in
  `N^{d - k}`.
* `Papers.arxiv_2212_10952.doubleMonotoneHurwitz`,
  `Papers.arxiv_2212_10952.coeff_zTwoComponent_eq_doubleMonotoneHurwitz`,
  `Papers.arxiv_2212_10952.doubleMonotoneHurwitz_eq_sum_strictlyMonotone`:
  Eq. (9) strictly monotone double Hurwitz expansion of `Z(t, s)`.
* `Papers.arxiv_2212_10952.orbifoldMonotoneHurwitz`,
  `Papers.arxiv_2212_10952.coeff_zPartFun_eq_orbifoldMonotoneHurwitz`,
  `Papers.arxiv_2212_10952.orbifoldMonotoneHurwitz_eq_sum_strictlyMonotone`:
  Eq. (10) strictly monotone $n$-orbifold Hurwitz expansion of $Z_{-n}({\bf t})$.

## Source correspondence

`MM.tex` (`arXiv:2212.10952v1`), Section 3: Eqs. (9)–(10).

## Formalization Notes

None in this module.
-/

public section

noncomputable section

namespace Papers.arxiv_2212_10952

open Finset MvPolynomial TauCeti TauCeti.SymmetricFunction
open YoungDiagram (ofPartition)
open scoped MonoidAlgebra

/-! ### 1. Monomial coefficients and `partitionOfFinsupp` -/

section MonomialCoeffs

/-- Monomial coefficient of `timePsumPart R μ` at a time monomial `α : ℕ+ →₀ ℕ`:
nonzero iff `partitionToFinsupp μ = α`, where it equals `∏ k ∈ α.support, k ^ α(k)`. -/
theorem coeff_timePsumPart (R : Type*) [CommRing R] [Algebra ℚ R] {d : ℕ} (μ : d.Partition)
    (α : ℕ+ →₀ ℕ) :
    (timePsumPart R μ).coeff α =
      if partitionToFinsupp μ = α then ∏ k ∈ α.support, ((k : ℕ) : R) ^ α k else 0 := by
  classical
  rw [timePsumPart_eq_monomial, MvPolynomial.aeval_monomial, map_one, one_mul, Finsupp.prod]
  have hprod : (∏ k ∈ (partitionToFinsupp μ).support,
      (((k : ℕ) : R) • (MvPolynomial.X k : MvPolynomial ℕ+ R)) ^ (partitionToFinsupp μ) k) =
      MvPolynomial.monomial (partitionToFinsupp μ)
        (∏ k ∈ (partitionToFinsupp μ).support,
          ((k : ℕ) : R) ^ (partitionToFinsupp μ) k) := by
    have hsmul : ∀ k : ℕ+,
        (((k : ℕ) : R) • (MvPolynomial.X k : MvPolynomial ℕ+ R)) ^ (partitionToFinsupp μ) k =
          MvPolynomial.C (((k : ℕ) : R) ^ (partitionToFinsupp μ) k) *
            (MvPolynomial.X k : MvPolynomial ℕ+ R) ^ (partitionToFinsupp μ) k := fun k ↦ by
      rw [smul_pow, Algebra.smul_def, MvPolynomial.algebraMap_eq]
    simp_rw [hsmul, Finset.prod_mul_distrib, ← map_prod]
    have hp : (∏ k ∈ (partitionToFinsupp μ).support,
          (MvPolynomial.X k : MvPolynomial ℕ+ R) ^ (partitionToFinsupp μ) k) =
          MvPolynomial.monomial (partitionToFinsupp μ) (1 : R) := by
      simp [MvPolynomial.monomial_eq, Finsupp.prod]
    rw [hp, MvPolynomial.C_mul_monomial, mul_one]
  rw [hprod, MvPolynomial.coeff_monomial]
  split_ifs with h
  · subst h; rfl
  · rfl

/-- Every time monomial `α : ℕ+ →₀ ℕ` of weight `d = Finsupp.weight PNat.val α` defines a unique
partition `partitionOfFinsupp α : d.Partition` whose parts have multiplicities `α(k)`. -/
def partitionOfFinsupp (α : ℕ+ →₀ ℕ) : (Finsupp.weight PNat.val α).Partition where
  parts := α.sum fun k e ↦ Multiset.replicate e (k : ℕ)
  parts_pos hi := by
    rw [Finsupp.sum, Multiset.mem_sum] at hi
    obtain ⟨k, _, hk⟩ := hi
    exact (Multiset.eq_of_mem_replicate hk) ▸ k.pos
  parts_sum := by
    rw [Finsupp.sum, Multiset.sum_sum, Finsupp.weight_apply]
    change (∑ k ∈ α.support, (Multiset.replicate (α k) (k : ℕ)).sum) =
      ∑ k ∈ α.support, α k • (k : ℕ)
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Multiset.sum_replicate]

@[simp] theorem partitionToFinsupp_partitionOfFinsupp (α : ℕ+ →₀ ℕ) :
    partitionToFinsupp (partitionOfFinsupp α) = α := by
  ext k
  rw [TauCeti.SymmetricFunction.partitionToFinsupp_apply, partitionOfFinsupp]
  dsimp only [Finsupp.sum]
  rw [Multiset.count_sum']
  simp only [Multiset.count_replicate, PNat.coe_inj]
  rw [Finset.sum_ite_eq']
  split_ifs with hk
  · rfl
  · exact (Finsupp.notMem_support_iff.mp hk).symm

@[simp] theorem partitionOfFinsupp_partitionToFinsupp {d : ℕ} (μ : d.Partition) :
    (partitionOfFinsupp (partitionToFinsupp μ)).parts = μ.parts := by
  classical
  ext m
  by_cases hm : 0 < m
  · let k : ℕ+ := ⟨m, hm⟩
    have hc := DFunLike.congr_fun
      (partitionToFinsupp_partitionOfFinsupp (partitionToFinsupp μ)) k
    rw [TauCeti.SymmetricFunction.partitionToFinsupp_apply,
      TauCeti.SymmetricFunction.partitionToFinsupp_apply] at hc
    exact hc
  · have hm0 : m = 0 := by omega
    subst hm0
    have h1 : (0 : ℕ) ∉ (partitionOfFinsupp (partitionToFinsupp μ)).parts := fun h ↦
      (Nat.lt_irrefl 0 ((partitionOfFinsupp (partitionToFinsupp μ)).parts_pos h))
    have h2 : (0 : ℕ) ∉ μ.parts := fun h ↦ (Nat.lt_irrefl 0 (μ.parts_pos h))
    rw [Multiset.count_eq_zero.mpr h1, Multiset.count_eq_zero.mpr h2]

theorem partitionToFinsupp_eq_iff {d : ℕ} (μ : d.Partition) {α : ℕ+ →₀ ℕ}
    (hd : Finsupp.weight PNat.val α = d) :
    partitionToFinsupp μ = α ↔ μ = Eq.rec (motive := fun n _ ↦ n.Partition)
      (partitionOfFinsupp α) hd := by
  subst hd
  constructor
  · intro h
    apply Nat.Partition.ext
    rw [← partitionOfFinsupp_partitionToFinsupp μ, h]
  · intro h
    subst h
    exact partitionToFinsupp_partitionOfFinsupp α

private lemma zPart_partitionOfFinsupp (α : ℕ+ →₀ ℕ) :
    TauCeti.zPart (partitionOfFinsupp α) =
      ∏ k ∈ α.support, (k : ℕ) ^ α k * (α k).factorial := by
  have hsub : (partitionOfFinsupp α).parts.toFinset ⊆ α.support.image PNat.val := by
    intro m hm
    rw [Multiset.mem_toFinset] at hm
    have hm0 : 0 < m := (partitionOfFinsupp α).parts_pos hm
    let k : ℕ+ := ⟨m, hm0⟩
    have hc : α k ≠ 0 := by
      rw [← partitionToFinsupp_partitionOfFinsupp α,
        TauCeti.SymmetricFunction.partitionToFinsupp_apply]
      exact (Multiset.count_pos.mpr hm).ne'
    exact Finset.mem_image.mpr ⟨k, Finsupp.mem_support_iff.mpr hc, rfl⟩
  rw [TauCeti.zPart_eq_prod_of_subset _ hsub,
    Finset.prod_image (fun a _ b _ h ↦ PNat.coe_injective h)]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  have hc := DFunLike.congr_fun (partitionToFinsupp_partitionOfFinsupp α) k
  rw [TauCeti.SymmetricFunction.partitionToFinsupp_apply] at hc
  rw [hc]

private lemma card_perm_partition_eq_partitionOfFinsupp (α : ℕ+ →₀ ℕ) :
    (Finset.univ.filter fun σ : Equiv.Perm (Fin (Finsupp.weight PNat.val α)) ↦
        σ.partition.parts = (partitionOfFinsupp α).parts).card *
      (∏ k ∈ α.support, (k : ℕ) ^ α k * (α k).factorial) =
      (Finsupp.weight PNat.val α).factorial := by
  have hcm := TauCeti.card_partition_parts_mul_zPart_fin (Finsupp.weight PNat.val α)
    (partitionOfFinsupp α)
  rw [zPart_partitionOfFinsupp α] at hcm
  have hcard : Nat.card {σ : Equiv.Perm (Fin (Finsupp.weight PNat.val α)) //
      σ.partition.parts = (partitionOfFinsupp α).parts} =
      (Finset.univ.filter fun σ : Equiv.Perm (Fin (Finsupp.weight PNat.val α)) ↦
        σ.partition.parts = (partitionOfFinsupp α).parts).card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rwa [← hcard]

private lemma coeff_timeSchur_eq_spechtChar_div (R : Type*) [CommRing R] [Algebra ℚ R]
    (α : ℕ+ →₀ ℕ) (lam : (Finsupp.weight PNat.val α).Partition) :
    (timeSchur R lam).coeff α =
      (algebraMap ℚ R (∏ k ∈ α.support, (k : ℕ) ^ α k : ℕ) *
        algebraMap ℚ R (TauCeti.zPart (partitionOfFinsupp α) : ℚ)⁻¹) *
        (TauCeti.spechtCharValue lam (partitionOfFinsupp α) : R) := by
  classical
  rw [timeSchur_eq_sum_partition, MvPolynomial.coeff_sum]
  have hsingle : ∀ ρ : (Finsupp.weight PNat.val α).Partition,
      ((algebraMap ℚ R (TauCeti.zPart ρ : ℚ)⁻¹ * (TauCeti.spechtCharValue lam ρ : R)) •
        timePsumPart R ρ).coeff α =
        if ρ = partitionOfFinsupp α then
          (algebraMap ℚ R (TauCeti.zPart (partitionOfFinsupp α) : ℚ)⁻¹ *
            (TauCeti.spechtCharValue lam (partitionOfFinsupp α) : R)) *
            ∏ k ∈ α.support, ((k : ℕ) : R) ^ α k
        else 0 := fun ρ ↦ by
    rw [MvPolynomial.coeff_smul, smul_eq_mul, coeff_timePsumPart]
    by_cases hρ : ρ = partitionOfFinsupp α
    · subst hρ
      rw [ite_eq_left (partitionToFinsupp_partitionOfFinsupp α), ite_eq_left rfl]
    · have hne : partitionToFinsupp ρ ≠ α :=
        mt (partitionToFinsupp_eq_iff ρ rfl).mp hρ
      rw [ite_eq_right hne, ite_eq_right hρ, mul_zero]
  rw [Finset.sum_congr rfl fun ρ _ ↦ hsingle ρ, Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ↓reduceIte]
  rw [map_natCast, Nat.cast_prod]
  simp only [Nat.cast_pow]
  ring

private lemma coeff_timeSchur_eq_factorial_inv_mul_sum_spechtChar (R : Type*) [CommRing R]
    [Algebra ℚ R] (α : ℕ+ →₀ ℕ) (lam : (Finsupp.weight PNat.val α).Partition) :
    (timeSchur R lam).coeff α =
      algebraMap ℚ R (((Finsupp.weight PNat.val α).factorial : ℚ)⁻¹) *
        (∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin (Finsupp.weight PNat.val α)) ↦
            σ.partition.parts = (partitionOfFinsupp α).parts),
          (TauCeti.spechtChar lam σ : R)) *
        (∏ k ∈ α.support, ((k : ℕ) : R) ^ α k) := by
  let d := Finsupp.weight PNat.val α
  let S := Finset.univ.filter fun σ : Equiv.Perm (Fin d) ↦
    σ.partition.parts = (partitionOfFinsupp α).parts
  have hchar : ∀ σ ∈ S, (TauCeti.spechtChar lam σ : R) =
      (TauCeti.spechtCharValue lam (partitionOfFinsupp α) : R) := fun σ hσ ↦ by
    have hσp : σ.partition.parts = (partitionOfFinsupp α).parts :=
      (Finset.mem_filter.mp hσ).2
    have hconj : ConjClasses.mk σ = TauCeti.partitionEquivConjClasses d (partitionOfFinsupp α) := by
      refine (TauCeti.partitionEquivConjClasses d).symm_apply_eq.mp ?_
      exact Nat.Partition.ext ((TauCeti.parts_partitionEquivConjClasses_symm_mk d σ).trans hσp)
    rw [TauCeti.spechtCharValue_eq_spechtChar lam (partitionOfFinsupp α) hconj]
  rw [Finset.sum_congr rfl hchar, Finset.sum_const, ← Nat.cast_smul_eq_nsmul R, smul_eq_mul]
  have hcm := card_perm_partition_eq_partitionOfFinsupp α
  rw [← zPart_partitionOfFinsupp α] at hcm
  have hz0 : (TauCeti.zPart (partitionOfFinsupp α) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (TauCeti.zPart_pos _).ne'
  have hd0 : ((d.factorial : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos d).ne'
  have hq : ((S.card : ℚ) / (d.factorial : ℚ)) = (TauCeti.zPart (partitionOfFinsupp α) : ℚ)⁻¹ := by
    have hcmq : (S.card : ℚ) * (TauCeti.zPart (partitionOfFinsupp α) : ℚ) = (d.factorial : ℚ) := by
      exact_mod_cast hcm
    field_simp [hz0, hd0]
    exact hcmq
  rw [coeff_timeSchur_eq_spechtChar_div]
  have hmap : algebraMap ℚ R (d.factorial : ℚ)⁻¹ * (S.card : R) =
      algebraMap ℚ R (TauCeti.zPart (partitionOfFinsupp α) : ℚ)⁻¹ := by
    rw [show (S.card : R) = algebraMap ℚ R (S.card : ℚ) by simp, ← map_mul]
    congr 1
    rw [← div_eq_inv_mul]
    exact hq
  calc (algebraMap ℚ R (∏ k ∈ α.support, (k : ℕ) ^ α k : ℕ) *
        algebraMap ℚ R (TauCeti.zPart (partitionOfFinsupp α) : ℚ)⁻¹) *
        (TauCeti.spechtCharValue lam (partitionOfFinsupp α) : R)
      = algebraMap ℚ R (TauCeti.zPart (partitionOfFinsupp α) : ℚ)⁻¹ *
          (TauCeti.spechtCharValue lam (partitionOfFinsupp α) : R) *
          (∏ k ∈ α.support, ((k : ℕ) : R) ^ α k) := by
        rw [map_natCast, Nat.cast_prod]
        simp only [Nat.cast_pow]
        ring
    _ = algebraMap ℚ R (d.factorial : ℚ)⁻¹ * ((S.card : R) *
          (TauCeti.spechtCharValue lam (partitionOfFinsupp α) : R)) *
          (∏ k ∈ α.support, ((k : ℕ) : R) ^ α k) := by
        rw [← hmap]; ring

end MonomialCoeffs

/-! ### 2. Dessins d'enfant, `BipartiteRibbonGraph`, and strictly monotone Hurwitz -/

section DessinsAndMonotoneHurwitz

/-- Set of degree-`d` dessin / bipartite-ribbon-graph triples
`t : TauCeti.PermutationTriple d` (defining `t.ribbonGraph : TauCeti.BipartiteRibbonGraph`) with
prescribed black-vertex cycle partition `σ0.partition.parts = μ₀.parts` and white-vertex cycle
partition `σ1.partition.parts = μ₁.parts`. -/
def dessinTripleSet {d : ℕ} (μ₀ μ₁ : d.Partition) : Finset (TauCeti.PermutationTriple d) :=
  Finset.univ.filter fun t ↦
    t.σ0.partition.parts = μ₀.parts ∧ t.σ1.partition.parts = μ₁.parts

theorem mem_dessinTripleSet_iff {d : ℕ} {μ₀ μ₁ : d.Partition}
    {t : TauCeti.PermutationTriple d} :
    t ∈ dessinTripleSet μ₀ μ₁ ↔
      t.σ0.partition.parts = μ₀.parts ∧ t.σ1.partition.parts = μ₁.parts := by
  simp [dessinTripleSet]

/-- Orbit-count (equivalently face-count `t.ribbonGraph.faceCount`) generating sum over
`TauCeti.PermutationTriple d` (bipartite ribbon graphs / dessins d'enfant):
`∑_{t ∈ dessinTripleSet μ₀ μ₁} N^{faceCount(t.ribbonGraph)}`. -/
def dessinTripleGeneratingSum (R : Type*) [CommRing R] {d : ℕ} (N : R)
    (μ₀ μ₁ : d.Partition) : R :=
  ∑ t ∈ dessinTripleSet μ₀ μ₁, N ^ t.ribbonGraph.faceCount

theorem dessinTripleGeneratingSum_eq_sum_orbitCount (R : Type*) [CommRing R] {d : ℕ} (N : R)
    (μ₀ μ₁ : d.Partition) :
    dessinTripleGeneratingSum R N μ₀ μ₁ =
      ∑ t ∈ dessinTripleSet μ₀ μ₁, N ^ TauCeti.orbitCount t.σinf := by
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [TauCeti.PermutationTriple.faceCount_ribbonGraph]

private lemma sum_orbitCount_mul_spechtChar_mul_eq (R : Type*) [CommRing R] [Algebra ℚ R]
    {d : ℕ} (N : R) (lam : d.Partition) (τ : Equiv.Perm (Fin d)) :
    ∑ π : Equiv.Perm (Fin d),
        N ^ TauCeti.orbitCount π * (TauCeti.spechtChar lam (π * τ) : R) =
      YoungDiagram.diagramRisingFactorial N (ofPartition lam) * (TauCeti.spechtChar lam τ : R) := by
  classical
  let P : Polynomial ℚ :=
    ∑ π : Equiv.Perm (Fin d),
      Polynomial.C (TauCeti.spechtChar lam (π * τ) : ℚ) * Polynomial.X ^ TauCeti.orbitCount π
  let Q : Polynomial ℚ :=
    Polynomial.C (TauCeti.spechtChar lam τ : ℚ) *
      ∏ c ∈ (ofPartition lam).cells,
        (Polynomial.X + Polynomial.C ((c.2 : ℚ) - (c.1 : ℚ)))
  have hPQ_nat : ∀ n : ℕ, Polynomial.eval (n : ℚ) P = Polynomial.eval (n : ℚ) Q := fun n ↦ by
    let Z : MonoidAlgebra ℂ (Equiv.Perm (Fin d)) :=
      ∑ π : Equiv.Perm (Fin d), ((n : ℂ) ^ TauCeti.orbitCount π) • MonoidAlgebra.single π 1
    have hZ_center : Z ∈ Subalgebra.center ℂ (MonoidAlgebra ℂ (Equiv.Perm (Fin d))) := by
      have hZ_sum : Z = ∑ C : ConjClasses (Equiv.Perm (Fin d)),
          ((n : ℂ) ^ TauCeti.orbitCount C.exists_rep.choose) • TauCeti.classSum ℂ C := by
        have hfib : (∑ π : Equiv.Perm (Fin d),
            ((n : ℂ) ^ TauCeti.orbitCount π) • MonoidAlgebra.single π (1 : ℂ)) =
            ∑ C : ConjClasses (Equiv.Perm (Fin d)),
              ∑ π : Equiv.Perm (Fin d) with ConjClasses.mk π = C,
                ((n : ℂ) ^ TauCeti.orbitCount π) • MonoidAlgebra.single π 1 :=
          (Finset.sum_fiberwise_of_maps_to (s := Finset.univ)
            (t := (Finset.univ : Finset (ConjClasses (Equiv.Perm (Fin d)))))
            (fun _ _ ↦ Finset.mem_univ _) _).symm
        rw [show Z = ∑ π : Equiv.Perm (Fin d),
            ((n : ℂ) ^ TauCeti.orbitCount π) • MonoidAlgebra.single π (1 : ℂ) from rfl, hfib]
        refine Finset.sum_congr rfl fun C _ ↦ ?_
        have hg := C.exists_rep.choose_spec
        have hcon : ∀ π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin d) ↦ ConjClasses.mk π = C),
            ((n : ℂ) ^ TauCeti.orbitCount π) • MonoidAlgebra.single π (1 : ℂ) =
              ((n : ℂ) ^ TauCeti.orbitCount C.exists_rep.choose) •
                MonoidAlgebra.single π 1 := fun π hπ ↦ by
          have hconj : IsConj C.exists_rep.choose π :=
            ConjClasses.mk_eq_mk_iff_isConj.mp (hg.trans (Finset.mem_filter.mp hπ).2.symm)
          obtain ⟨g, rfl⟩ := isConj_iff.mp hconj
          rw [TauCeti.orbitCount_conj]
        rw [Finset.sum_congr rfl hcon, ← Finset.smul_sum]
        congr 1
        rw [TauCeti.classSum_eq_sum]
        refine Finset.sum_bij (fun π hπ ↦ (⟨π,
            ConjClasses.mem_carrier_iff_mk_eq.mpr (Finset.mem_filter.mp hπ).2⟩ : C.carrier))
          (fun _ _ ↦ Finset.mem_univ _)
          (fun _ _ _ _ h ↦ Subtype.ext_iff.mp h)
          (fun x _ ↦ ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            ConjClasses.mem_carrier_iff_mk_eq.mp x.2⟩, rfl⟩)
          (fun _ _ ↦ rfl)
      rw [hZ_sum]
      exact Subalgebra.sum_mem _ fun C _ ↦
        Subalgebra.smul_mem _ (TauCeti.classSum_mem_center ℂ C) _
    let ρ : _root_.Representation ℂ (Equiv.Perm (Fin d)) (TauCeti.spechtModuleℂ lam) :=
      (TauCeti.spechtModuleℂ lam).ρ
    have : ρ.IsIrreducible := FDRep.isIrreducible_of_simple (TauCeti.spechtModuleℂ lam)
    let Zc : Subalgebra.center ℂ (MonoidAlgebra ℂ (Equiv.Perm (Fin d))) := ⟨Z, hZ_center⟩
    have hact : ρ.asAlgebraHom Z = TauCeti.Representation.centralCharacter ρ Zc • LinearMap.id :=
      TauCeti.Representation.asAlgebraHom_center ρ Zc
    have htr1 : LinearMap.trace ℂ (TauCeti.spechtModuleℂ lam) (ρ.asAlgebraHom Z) =
        TauCeti.Representation.centralCharacter ρ Zc *
          (Module.finrank ℚ (TauCeti.spechtModule (R := ℚ) lam) : ℂ) := by
      rw [hact, map_smul, LinearMap.trace_id, smul_eq_mul, TauCeti.finrank_spechtModuleℂ]
    have htr2 : LinearMap.trace ℂ (TauCeti.spechtModuleℂ lam) (ρ.asAlgebraHom Z) =
        ∑ π : Equiv.Perm (Fin d),
          (n : ℂ) ^ TauCeti.orbitCount π * (TauCeti.spechtChar lam π : ℂ) := by
      dsimp only [Z]
      rw [map_sum, map_sum]
      refine Finset.sum_congr rfl fun π _ ↦ ?_
      rw [map_smul, Representation.asAlgebraHom_single, one_smul, map_smul, smul_eq_mul,
        ← TauCeti.character_spechtModuleℂ_intCast]
      rfl
    have hdim_ne : (Module.finrank ℚ (TauCeti.spechtModule (R := ℚ) lam) : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (TauCeti.finrank_spechtModule_pos (R := ℚ) lam).ne'
    have hj_c : ∑ π : Equiv.Perm (Fin d),
        (n : ℂ) ^ TauCeti.orbitCount π * (TauCeti.spechtChar lam π : ℂ) =
        (Module.finrank ℚ (TauCeti.spechtModule (R := ℚ) lam) : ℂ) *
          YoungDiagram.diagramRisingFactorial (n : ℂ) (ofPartition lam) := by
      have hr := congrArg (algebraMap ℝ ℂ)
        (jucysMurphyProd_spechtChar_eq_diagramRisingFactorial n d lam)
      simp only [map_sum, map_mul, map_pow, map_natCast, map_intCast] at hr
      have hrf : algebraMap ℝ ℂ (YoungDiagram.diagramRisingFactorial (n : ℝ) (ofPartition lam)) =
          YoungDiagram.diagramRisingFactorial (n : ℂ) (ofPartition lam) := by
        simpa using YoungDiagram.map_diagramRisingFactorial (algebraMap ℝ ℂ)
          (n : ℝ) (ofPartition lam)
      rwa [hrf] at hr
    have hcc_val : TauCeti.Representation.centralCharacter ρ Zc =
        YoungDiagram.diagramRisingFactorial (n : ℂ) (ofPartition lam) := by
      apply mul_right_cancel₀ hdim_ne
      rw [← htr1, htr2, hj_c, mul_comm]
    have htr_tau1 : LinearMap.trace ℂ (TauCeti.spechtModuleℂ lam) (ρ.asAlgebraHom Z * ρ τ) =
        YoungDiagram.diagramRisingFactorial (n : ℂ) (ofPartition lam) *
          (TauCeti.spechtChar lam τ : ℂ) := by
      rw [hact, smul_mul_assoc, ← Module.End.one_eq_id, one_mul, map_smul, smul_eq_mul,
        hcc_val, ← TauCeti.character_spechtModuleℂ_intCast]
      rfl
    have htr_tau2 : LinearMap.trace ℂ (TauCeti.spechtModuleℂ lam) (ρ.asAlgebraHom Z * ρ τ) =
        ∑ π : Equiv.Perm (Fin d),
          (n : ℂ) ^ TauCeti.orbitCount π * (TauCeti.spechtChar lam (π * τ) : ℂ) := by
      dsimp only [Z]
      rw [map_sum, Finset.sum_mul, map_sum]
      refine Finset.sum_congr rfl fun π _ ↦ ?_
      rw [map_smul, Representation.asAlgebraHom_single, one_smul, smul_mul_assoc, map_smul,
        smul_eq_mul, ← map_mul, ← TauCeti.character_spechtModuleℂ_intCast]
      rfl
    have hc_eq : algebraMap ℚ ℂ (Polynomial.eval (n : ℚ) P) =
        algebraMap ℚ ℂ (Polynomial.eval (n : ℚ) Q) := by
      have h1 : Polynomial.eval (n : ℚ) P =
          ∑ π : Equiv.Perm (Fin d),
            (n : ℚ) ^ TauCeti.orbitCount π * (TauCeti.spechtChar lam (π * τ) : ℚ) := by
        rw [← Polynomial.coe_aeval_eq_eval]
        simp only [P, map_sum, map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X,
          eq_ratCast, Rat.cast_intCast, mul_comm]
      have h2 : Polynomial.eval (n : ℚ) Q =
          YoungDiagram.diagramRisingFactorial (n : ℚ) (ofPartition lam) *
            (TauCeti.spechtChar lam τ : ℚ) := by
        simp only [Q, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod,
          Polynomial.eval_add, Polynomial.eval_X, YoungDiagram.diagramRisingFactorial_def]
        rw [mul_comm]
        congr 1
        refine Finset.prod_congr rfl fun c _ ↦ by ring
      rw [h1, h2, map_sum, map_mul]
      have hrf : algebraMap ℚ ℂ (YoungDiagram.diagramRisingFactorial (n : ℚ) (ofPartition lam)) =
          YoungDiagram.diagramRisingFactorial (n : ℂ) (ofPartition lam) := by
        simpa using YoungDiagram.map_diagramRisingFactorial (algebraMap ℚ ℂ)
          (n : ℚ) (ofPartition lam)
      simp only [map_mul, map_pow, map_natCast, map_intCast, hrf]
      rw [← htr_tau2, htr_tau1]
    exact RingHom.injective (algebraMap ℚ ℂ) hc_eq
  have hinf : Set.Infinite {x : ℚ | Polynomial.eval x P = Polynomial.eval x Q} := by
    refine Set.Infinite.mono (fun x hx ↦ ?_) (Set.infinite_range_of_injective Nat.cast_injective)
    rcases hx with ⟨n, rfl⟩
    exact hPQ_nat n
  have hPQ : P = Q := Polynomial.eq_of_infinite_eval_eq P Q hinf
  have hR := congrArg (Polynomial.aeval N : Polynomial ℚ →ₐ[ℚ] R) hPQ
  have hL : Polynomial.aeval N P =
      ∑ π : Equiv.Perm (Fin d),
        N ^ TauCeti.orbitCount π * (TauCeti.spechtChar lam (π * τ) : R) := by
    simp only [P, map_sum, map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X, mul_comm]
    refine Finset.sum_congr rfl fun π _ ↦ ?_
    rw [show ((TauCeti.spechtChar lam (π * τ) : ℤ) : ℚ) =
        algebraMap ℤ ℚ (TauCeti.spechtChar lam (π * τ)) by rfl,
      ← IsScalarTower.algebraMap_apply ℤ ℚ R, IsScalarTower.algebraMap_eq ℤ ℚ R]
    simp
  have hRR : Polynomial.aeval N Q =
      YoungDiagram.diagramRisingFactorial N (ofPartition lam) * (TauCeti.spechtChar lam τ : R) := by
    simp only [Q, map_mul, map_prod, map_add, map_sub, Polynomial.aeval_X,
      YoungDiagram.diagramRisingFactorial_def, Polynomial.aeval_C]
    have hcast : algebraMap ℚ R (algebraMap ℤ ℚ (TauCeti.spechtChar lam τ)) =
        (TauCeti.spechtChar lam τ : R) := by
      rw [← IsScalarTower.algebraMap_apply ℤ ℚ R, IsScalarTower.algebraMap_eq ℤ ℚ R]
      simp
    rw [show (TauCeti.spechtChar lam τ : ℚ) = algebraMap ℤ ℚ (TauCeti.spechtChar lam τ) by rfl,
      show algebraMap ℚ R (algebraMap ℤ ℚ (TauCeti.spechtChar lam τ)) =
        (TauCeti.spechtChar lam τ : R) from hcast,
      mul_comm]
    congr 1
    refine Finset.prod_congr rfl fun c _ ↦ by
      simp [sub_eq_add_neg, add_assoc]
  rw [← hL, ← hRR, hR]

private lemma sum_spechtChar_mul_classSum_eq (R : Type*) [CommRing R] [Algebra ℚ R]
    {d : ℕ} (lam : d.Partition) (μ : d.Partition) (τ : Equiv.Perm (Fin d)) :
    (Module.finrank ℚ (TauCeti.spechtModule (R := ℚ) lam) : R) *
      (∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin d) ↦ σ.partition.parts = μ.parts),
        (TauCeti.spechtChar lam (σ * τ) : R)) =
      (∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin d) ↦ σ.partition.parts = μ.parts),
        (TauCeti.spechtChar lam σ : R)) * (TauCeti.spechtChar lam τ : R) := by
  classical
  let C := TauCeti.partitionEquivConjClasses d μ
  let ρ : _root_.Representation ℂ (Equiv.Perm (Fin d)) (TauCeti.spechtModuleℂ lam) :=
    (TauCeti.spechtModuleℂ lam).ρ
  have : ρ.IsIrreducible := FDRep.isIrreducible_of_simple (TauCeti.spechtModuleℂ lam)
  let S := Finset.univ.filter fun σ : Equiv.Perm (Fin d) ↦ σ.partition.parts = μ.parts
  have hmem_iff : ∀ σ : Equiv.Perm (Fin d), σ ∈ S ↔ σ ∈ C.carrier := fun σ ↦ by
    rw [Finset.mem_filter, ConjClasses.mem_carrier_iff_mk_eq]
    simp only [Finset.mem_univ, true_and]
    constructor
    · intro hσ
      refine (TauCeti.partitionEquivConjClasses d).symm_apply_eq.mp ?_
      exact Nat.Partition.ext ((TauCeti.parts_partitionEquivConjClasses_symm_mk d σ).trans hσ)
    · intro hC
      have hp := TauCeti.parts_partitionEquivConjClasses_symm_mk d σ
      rw [hC, Equiv.symm_apply_apply] at hp
      exact hp.symm
  have hq : ((Module.finrank ℚ (TauCeti.spechtModule (R := ℚ) lam) : ℚ) *
      ∑ σ ∈ S, (TauCeti.spechtChar lam (σ * τ) : ℚ)) =
      (∑ σ ∈ S, (TauCeti.spechtChar lam σ : ℚ)) * (TauCeti.spechtChar lam τ : ℚ) := by
    apply RingHom.injective (algebraMap ℚ ℂ)
    simp only [map_mul, map_sum, map_natCast, map_intCast]
    have hact : _root_.Representation.asAlgebraHom ρ (TauCeti.classSum ℂ C) =
        TauCeti.Representation.centralCharacter ρ (TauCeti.classSumCenter C) • LinearMap.id := by
      rw [← TauCeti.classSumCenter_coe (k := ℂ) C, TauCeti.Representation.asAlgebraHom_center]
    have htr_prod1 : LinearMap.trace ℂ (TauCeti.spechtModuleℂ lam)
        (_root_.Representation.asAlgebraHom ρ (TauCeti.classSum ℂ C) * ρ τ) =
        TauCeti.Representation.centralCharacter ρ (TauCeti.classSumCenter C) *
          (TauCeti.spechtChar lam τ : ℂ) := by
      rw [hact, smul_mul_assoc, ← Module.End.one_eq_id, one_mul, map_smul, smul_eq_mul,
        ← TauCeti.character_spechtModuleℂ_intCast]
      rfl
    have htr_prod2 : LinearMap.trace ℂ (TauCeti.spechtModuleℂ lam)
        (_root_.Representation.asAlgebraHom ρ (TauCeti.classSum ℂ C) * ρ τ) =
        ∑ σ ∈ S, (TauCeti.spechtChar lam (σ * τ) : ℂ) := by
      rw [TauCeti.Representation.asAlgebraHom_classSum, Finset.sum_mul, map_sum]
      refine Finset.sum_bij (fun x _ ↦ x.1)
        (fun x _ ↦ (hmem_iff x.1).mpr x.2)
        (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun σ hσ ↦ ⟨⟨σ, (hmem_iff σ).mp hσ⟩, Finset.mem_univ _, rfl⟩)
        (fun x _ ↦ ?_)
      rw [← map_mul, ← TauCeti.character_spechtModuleℂ_intCast]
      rfl
    have htr_sum : LinearMap.trace ℂ (TauCeti.spechtModuleℂ lam)
        (_root_.Representation.asAlgebraHom ρ (TauCeti.classSum ℂ C)) =
        ∑ σ ∈ S, (TauCeti.spechtChar lam σ : ℂ) := by
      rw [TauCeti.Representation.asAlgebraHom_classSum, map_sum]
      refine Finset.sum_bij (fun x _ ↦ x.1)
        (fun x _ ↦ (hmem_iff x.1).mpr x.2)
        (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun σ hσ ↦ ⟨⟨σ, (hmem_iff σ).mp hσ⟩, Finset.mem_univ _, rfl⟩)
        (fun x _ ↦ ?_)
      rw [← TauCeti.character_spechtModuleℂ_intCast]
      rfl
    have htr_cc : LinearMap.trace ℂ (TauCeti.spechtModuleℂ lam)
        (_root_.Representation.asAlgebraHom ρ (TauCeti.classSum ℂ C)) =
        TauCeti.Representation.centralCharacter ρ (TauCeti.classSumCenter C) *
          (Module.finrank ℚ (TauCeti.spechtModule (R := ℚ) lam) : ℂ) := by
      rw [hact, map_smul, LinearMap.trace_id, smul_eq_mul, TauCeti.finrank_spechtModuleℂ]
    rw [← htr_prod2, htr_prod1, ← htr_sum, htr_cc]
    ring
  have hr := congrArg (algebraMap ℚ R) hq
  simpa only [map_mul, map_sum, map_natCast, map_intCast] using hr

/-- **Hurwitz--Frobenius / Dessins d'enfant character identity**: for any `N : R` and partitions
`μ₀ μ₁ : d.Partition`,
`d! · ∑_{t ∈ dessinTripleSet μ₀ μ₁} N^{faceCount(t.ribbonGraph)} =
  ∑_{λ ⊢ d} [N]^λ · (∑_{σ₀ ∈ C_{μ₀}} χ^λ(σ₀)) · (∑_{σ₁ ∈ C_{μ₁}} χ^λ(σ₁))`. -/
theorem factorial_mul_dessinTripleGeneratingSum_eq_sum_schur (R : Type*) [CommRing R] [Algebra ℚ R]
    {d : ℕ} (N : R) (μ₀ μ₁ : d.Partition) :
    ((d.factorial : ℕ) : R) * dessinTripleGeneratingSum R N μ₀ μ₁ =
      ∑ lam : d.Partition,
        YoungDiagram.diagramRisingFactorial N (ofPartition lam) *
          ((∑ σ₀ ∈ Finset.univ.filter
                (fun σ : Equiv.Perm (Fin d) ↦ σ.partition.parts = μ₀.parts),
              (TauCeti.spechtChar lam σ₀ : R)) *
            (∑ σ₁ ∈ Finset.univ.filter
                (fun σ : Equiv.Perm (Fin d) ↦ σ.partition.parts = μ₁.parts),
              (TauCeti.spechtChar lam σ₁ : R))) := by
  classical
  let S₀ := Finset.univ.filter fun σ : Equiv.Perm (Fin d) ↦ σ.partition.parts = μ₀.parts
  let S₁ := Finset.univ.filter fun σ : Equiv.Perm (Fin d) ↦ σ.partition.parts = μ₁.parts
  have hbij : dessinTripleGeneratingSum R N μ₀ μ₁ =
      ∑ p ∈ S₀ ×ˢ S₁, N ^ TauCeti.orbitCount (p.1 * p.2) := by
    rw [dessinTripleGeneratingSum_eq_sum_orbitCount]
    refine Finset.sum_bij (fun t _ ↦ (t.σ0, t.σ1)) (fun t ht ↦ ?_)
      (fun t₁ _ t₂ _ hEq ↦ ?_) (fun p hp ↦ ?_) (fun t _ ↦ ?_)
    · rw [mem_dessinTripleSet_iff] at ht
      exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht.1⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht.2⟩⟩
    · exact TauCeti.PermutationTriple.ext_of_two (congrArg Prod.fst hEq) (congrArg Prod.snd hEq)
    · obtain ⟨hp0, hp1⟩ := Finset.mem_product.mp hp
      refine ⟨TauCeti.PermutationTriple.ofTwo p.1 p.2, mem_dessinTripleSet_iff.mpr
        ⟨(Finset.mem_filter.mp hp0).2, (Finset.mem_filter.mp hp1).2⟩, rfl⟩
    · rw [TauCeti.PermutationTriple.σinf_eq_inv, Equiv.Perm.orbitCount_inv,
        TauCeti.orbitCount_mul_comm]
  have hstep1 : ∀ σ₀ σ₁ : Equiv.Perm (Fin d),
      ((d.factorial : ℕ) : R) * N ^ TauCeti.orbitCount (σ₀ * σ₁) =
        ∑ π : Equiv.Perm (Fin d), N ^ TauCeti.orbitCount π *
          if π * (σ₀ * σ₁)⁻¹ = 1 then ((d.factorial : ℕ) : R) else 0 := fun σ₀ σ₁ ↦ by
    have heq : ∀ π : Equiv.Perm (Fin d),
        (π * (σ₀ * σ₁)⁻¹ = 1) ↔ π = σ₀ * σ₁ := fun _ ↦ mul_inv_eq_one
    simp_rw [heq, mul_ite, mul_zero, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _),
      mul_comm]
  have hcol : ∀ τ : Equiv.Perm (Fin d),
      (∑ lam : d.Partition,
        (Module.finrank ℚ (TauCeti.spechtModule (R := ℚ) lam) : R) *
          (TauCeti.spechtChar lam τ : R)) =
        if τ = 1 then ((d.factorial : ℕ) : R) else 0 := fun τ ↦ by
    have hz := congrArg (Int.cast (R := R))
      (TauCeti.sum_finrank_spechtModule_mul_spechtChar τ)
    simp only [Int.cast_sum, Int.cast_mul, Int.cast_natCast] at hz
    rw [hz]
    split_ifs <;> simp
  have hstepA : ∀ σ₀ ∈ S₀,
      (∑ σ₁ ∈ S₁, ∑ π : Equiv.Perm (Fin d), ∑ lam : d.Partition,
        N ^ TauCeti.orbitCount π *
          ((Module.finrank ℚ (TauCeti.spechtModule (R := ℚ) lam) : R) *
            (TauCeti.spechtChar lam (π * (σ₀ * σ₁)⁻¹) : R))) =
      ∑ lam : d.Partition, ∑ σ₁ ∈ S₁, ∑ π : Equiv.Perm (Fin d),
        (Module.finrank ℚ (TauCeti.spechtModule (R := ℚ) lam) : R) *
          (N ^ TauCeti.orbitCount π *
            (TauCeti.spechtChar lam (π * (σ₀ * σ₁)⁻¹) : R)) := by
    intro σ₀ _
    rw [Finset.sum_comm]
    have hswap1 :
        (∑ π : Equiv.Perm (Fin d), ∑ σ₁ ∈ S₁, ∑ lam : d.Partition,
          N ^ TauCeti.orbitCount π *
            ((Module.finrank ℚ (TauCeti.spechtModule (R := ℚ) lam) : R) *
              (TauCeti.spechtChar lam (π * (σ₀ * σ₁)⁻¹) : R))) =
        ∑ lam : d.Partition, ∑ π : Equiv.Perm (Fin d), ∑ σ₁ ∈ S₁,
          (Module.finrank ℚ (TauCeti.spechtModule (R := ℚ) lam) : R) *
            (N ^ TauCeti.orbitCount π *
              (TauCeti.spechtChar lam (π * (σ₀ * σ₁)⁻¹) : R)) := by
      simp_rw [Finset.sum_comm (s := S₁)]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun lam _ ↦ Finset.sum_congr rfl fun π _ ↦
        Finset.sum_congr rfl fun σ₁ _ ↦ by ring
    rw [hswap1]
    exact Finset.sum_congr rfl fun lam _ ↦ Finset.sum_comm
  calc ((d.factorial : ℕ) : R) * dessinTripleGeneratingSum R N μ₀ μ₁
      = ∑ σ₀ ∈ S₀, ∑ σ₁ ∈ S₁, ((d.factorial : ℕ) : R) * N ^ TauCeti.orbitCount (σ₀ * σ₁) := by
        rw [hbij, Finset.sum_product, Finset.mul_sum]
        refine Finset.sum_congr rfl fun σ₀ _ ↦ Finset.mul_sum _ _ _
    _ = ∑ σ₀ ∈ S₀, ∑ σ₁ ∈ S₁, ∑ π : Equiv.Perm (Fin d), N ^ TauCeti.orbitCount π *
          ∑ lam : d.Partition, (Module.finrank ℚ (TauCeti.spechtModule (R := ℚ) lam) : R) *
            (TauCeti.spechtChar lam (π * (σ₀ * σ₁)⁻¹) : R) := by
        refine Finset.sum_congr rfl fun σ₀ _ ↦ Finset.sum_congr rfl fun σ₁ _ ↦ ?_
        rw [hstep1 σ₀ σ₁]
        refine Finset.sum_congr rfl fun π _ ↦ ?_
        rw [hcol]
    _ = ∑ σ₀ ∈ S₀, ∑ σ₁ ∈ S₁, ∑ π : Equiv.Perm (Fin d), ∑ lam : d.Partition,
          N ^ TauCeti.orbitCount π *
            ((Module.finrank ℚ (TauCeti.spechtModule (R := ℚ) lam) : R) *
              (TauCeti.spechtChar lam (π * (σ₀ * σ₁)⁻¹) : R)) := by
        simp_rw [Finset.mul_sum]
    _ = ∑ σ₀ ∈ S₀, ∑ lam : d.Partition, ∑ σ₁ ∈ S₁, ∑ π : Equiv.Perm (Fin d),
          (Module.finrank ℚ (TauCeti.spechtModule (R := ℚ) lam) : R) *
            (N ^ TauCeti.orbitCount π *
              (TauCeti.spechtChar lam (π * (σ₀ * σ₁)⁻¹) : R)) :=
        Finset.sum_congr rfl fun σ₀ hσ₀ ↦ hstepA σ₀ hσ₀
    _ = ∑ lam : d.Partition, ∑ σ₀ ∈ S₀, ∑ σ₁ ∈ S₁, ∑ π : Equiv.Perm (Fin d),
          (Module.finrank ℚ (TauCeti.spechtModule (R := ℚ) lam) : R) *
            (N ^ TauCeti.orbitCount π *
              (TauCeti.spechtChar lam (π * (σ₀ * σ₁)⁻¹) : R)) := Finset.sum_comm
    _ = ∑ lam : d.Partition,
          ((Module.finrank ℚ (TauCeti.spechtModule (R := ℚ) lam) : R) *
            ∑ σ₁ ∈ S₁, ∑ σ₀ ∈ S₀, ∑ π : Equiv.Perm (Fin d),
              N ^ TauCeti.orbitCount π * (TauCeti.spechtChar lam (π * (σ₀ * σ₁)⁻¹) : R)) := by
        refine Finset.sum_congr rfl fun lam _ ↦ ?_
        rw [Finset.sum_comm (s := S₁), Finset.mul_sum]
        refine Finset.sum_congr rfl fun σ₀ _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun σ₁ _ ↦ ?_
        rw [Finset.mul_sum]
    _ = ∑ lam : d.Partition,
          YoungDiagram.diagramRisingFactorial N (ofPartition lam) *
            ((∑ σ₀ ∈ S₀, (TauCeti.spechtChar lam σ₀ : R)) *
              (∑ σ₁ ∈ S₁, (TauCeti.spechtChar lam σ₁ : R))) := by
        refine Finset.sum_congr rfl fun lam _ ↦ ?_
        have hinner : (∑ σ₁ ∈ S₁, ∑ σ₀ ∈ S₀, ∑ π : Equiv.Perm (Fin d),
              N ^ TauCeti.orbitCount π * (TauCeti.spechtChar lam (π * (σ₀ * σ₁)⁻¹) : R)) =
            YoungDiagram.diagramRisingFactorial N (ofPartition lam) *
              ∑ σ₁ ∈ S₁, ∑ σ₀ ∈ S₀, (TauCeti.spechtChar lam (σ₁⁻¹ * σ₀⁻¹) : R) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun σ₁ _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun σ₀ _ ↦ ?_
          rw [sum_orbitCount_mul_spechtChar_mul_eq R N lam ((σ₀ * σ₁)⁻¹), mul_inv_rev]
        have hinv1 : (∑ σ₁ ∈ S₁, ∑ σ₀ ∈ S₀, (TauCeti.spechtChar lam (σ₁⁻¹ * σ₀⁻¹) : R)) =
            ∑ σ₁ ∈ S₁, ∑ σ₀ ∈ S₀, (TauCeti.spechtChar lam (σ₀ * σ₁) : R) := by
          refine Finset.sum_bij (fun σ₁ _ ↦ σ₁⁻¹)
            (fun σ₁ hσ₁ ↦ by
              rw [Finset.mem_filter] at hσ₁ ⊢
              exact ⟨Finset.mem_univ _, (Equiv.Perm.parts_partition_inv σ₁).trans hσ₁.2⟩)
            (fun _ _ _ _ h ↦ inv_inj.mp h)
            (fun σ₁ hσ₁ ↦ ⟨σ₁⁻¹, by
              rw [Finset.mem_filter] at hσ₁ ⊢
              exact ⟨Finset.mem_univ _, (Equiv.Perm.parts_partition_inv σ₁).trans hσ₁.2⟩,
              inv_inv σ₁⟩)
            (fun σ₁ _ ↦ ?_)
          refine Finset.sum_bij (fun σ₀ _ ↦ σ₀⁻¹)
            (fun σ₀ hσ₀ ↦ by
              rw [Finset.mem_filter] at hσ₀ ⊢
              exact ⟨Finset.mem_univ _, (Equiv.Perm.parts_partition_inv σ₀).trans hσ₀.2⟩)
            (fun _ _ _ _ h ↦ inv_inj.mp h)
            (fun σ₀ hσ₀ ↦ ⟨σ₀⁻¹, by
              rw [Finset.mem_filter] at hσ₀ ⊢
              exact ⟨Finset.mem_univ _, (Equiv.Perm.parts_partition_inv σ₀).trans hσ₀.2⟩,
              inv_inv σ₀⟩)
            (fun σ₀ _ ↦ ?_)
          have hconj : IsConj (σ₁⁻¹ * σ₀⁻¹) (σ₀⁻¹ * σ₁⁻¹) :=
            isConj_iff.mpr ⟨σ₀⁻¹, by group⟩
          have hpart : (σ₁⁻¹ * σ₀⁻¹).partition = (σ₀⁻¹ * σ₁⁻¹).partition :=
            Equiv.Perm.partition_eq_of_isConj.mp hconj
          exact congrArg Int.cast (TauCeti.spechtChar_eq_of_partition_eq lam hpart)
        have hdim_sum : (Module.finrank ℚ (TauCeti.spechtModule (R := ℚ) lam) : R) *
            ∑ σ₁ ∈ S₁, ∑ σ₀ ∈ S₀, (TauCeti.spechtChar lam (σ₀ * σ₁) : R) =
            (∑ σ₀ ∈ S₀, (TauCeti.spechtChar lam σ₀ : R)) *
              (∑ σ₁ ∈ S₁, (TauCeti.spechtChar lam σ₁ : R)) := by
          rw [Finset.mul_sum]
          have hterm : ∀ σ₁ ∈ S₁,
              (Module.finrank ℚ (TauCeti.spechtModule (R := ℚ) lam) : R) *
                (∑ σ₀ ∈ S₀, (TauCeti.spechtChar lam (σ₀ * σ₁) : R)) =
              (∑ σ₀ ∈ S₀, (TauCeti.spechtChar lam σ₀ : R)) *
                (TauCeti.spechtChar lam σ₁ : R) :=
            fun σ₁ _ ↦ sum_spechtChar_mul_classSum_eq R lam μ₀ σ₁
          rw [Finset.sum_congr rfl hterm, Finset.mul_sum]
        rw [hinner, hinv1]
        calc (Module.finrank ℚ (TauCeti.spechtModule (R := ℚ) lam) : R) *
              (YoungDiagram.diagramRisingFactorial N (ofPartition lam) *
                ∑ σ₁ ∈ S₁, ∑ σ₀ ∈ S₀, (TauCeti.spechtChar lam (σ₀ * σ₁) : R))
            = YoungDiagram.diagramRisingFactorial N (ofPartition lam) *
                ((Module.finrank ℚ (TauCeti.spechtModule (R := ℚ) lam) : R) *
                  ∑ σ₁ ∈ S₁, ∑ σ₀ ∈ S₀, (TauCeti.spechtChar lam (σ₀ * σ₁) : R)) := by ring
          _ = YoungDiagram.diagramRisingFactorial N (ofPartition lam) *
                ((∑ σ₀ ∈ S₀, (TauCeti.spechtChar lam σ₀ : R)) *
                  (∑ σ₁ ∈ S₁, (TauCeti.spechtChar lam σ₁ : R))) := by rw [hdim_sum]

/-- **Double strictly monotone Hurwitz number / dessin d'enfant weighted count**:
given time monomials `α β : ℕ+ →₀ ℕ` of equal weight `d`,
`doubleMonotoneHurwitz R N α β` is the weighted generating polynomial in `N` counting bipartite
ribbon graphs / dessins d'enfant (`TauCeti.PermutationTriple d` / `t.ribbonGraph`) with cycle
partitions `partitionOfFinsupp α` and `partitionOfFinsupp β` at black and white vertices, weighted
by `(∏ k, k^{α(k) + β(k)}) / d! · N^{faceCount(t.ribbonGraph)}`. -/
def doubleMonotoneHurwitz (R : Type*) [CommRing R] [Algebra ℚ R] (N : R)
    (α β : ℕ+ →₀ ℕ) : R :=
  algebraMap ℚ R (((Finsupp.weight PNat.val α).factorial : ℚ)⁻¹) *
    (∏ k ∈ α.support, ((k : ℕ) : R) ^ α k) *
    (∏ k ∈ β.support, ((k : ℕ) : R) ^ β k) *
    if h : Finsupp.weight PNat.val α = Finsupp.weight PNat.val β then
      dessinTripleGeneratingSum R N (partitionOfFinsupp α)
        (Eq.rec (motive := fun n _ ↦ n.Partition) (partitionOfFinsupp β) h.symm)
    else 0

/-- **Eq. (9) of `MM.tex` (Dessins d'enfant / double strictly monotone Hurwitz expansion of
`Z(t, s)`)**: for any two-time monomial `γ : ℕ+ ⊕ ℕ+ →₀ ℕ`, the coefficient `[γ] Z(t, s)` equals
`doubleMonotoneHurwitz R N (leftIndex γ) (rightIndex γ)`. -/
theorem coeff_zTwoComponent_eq_doubleMonotoneHurwitz (R : Type*) [CommRing R] [Algebra ℚ R]
    (N : R) (γ : ℕ+ ⊕ ℕ+ →₀ ℕ) :
    MvPowerSeries.coeff γ (zTwoComponent R N) =
      doubleMonotoneHurwitz R N (leftIndex γ) (rightIndex γ) := by
  classical
  let α := leftIndex γ
  let β := rightIndex γ
  rw [coeff_zTwoComponent, doubleMonotoneHurwitz]
  change (if Finsupp.weight PNat.val α = Finsupp.weight PNat.val β then _ else 0) = _
  by_cases h : Finsupp.weight PNat.val α = Finsupp.weight PNat.val β
  · rw [ite_eq_left h, dite_eq_left h]
    have haux : ∀ (d : ℕ) (hdα : Finsupp.weight PNat.val α = d)
        (hdβ : Finsupp.weight PNat.val β = d),
        (∑ lam : d.Partition,
          YoungDiagram.diagramRisingFactorial N (ofPartition lam) *
            (timeSchur R lam).coeff α * (timeSchur R lam).coeff β) =
        algebraMap ℚ R (((Finsupp.weight PNat.val α).factorial : ℚ)⁻¹) *
          (∏ k ∈ α.support, ((k : ℕ) : R) ^ α k) *
          (∏ k ∈ β.support, ((k : ℕ) : R) ^ β k) *
          dessinTripleGeneratingSum R N
            (Eq.rec (motive := fun n _ ↦ n.Partition) (partitionOfFinsupp α) hdα)
            (Eq.rec (motive := fun n _ ↦ n.Partition) (partitionOfFinsupp β) hdβ) := by
      intro d hdα hdβ
      subst hdα
      have hcα : ∀ lam : (Finsupp.weight PNat.val α).Partition,
          (timeSchur R lam).coeff α =
            algebraMap ℚ R (((Finsupp.weight PNat.val α).factorial : ℚ)⁻¹) *
              (∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin (Finsupp.weight PNat.val α)) ↦
                  σ.partition.parts = (partitionOfFinsupp α).parts),
                (TauCeti.spechtChar lam σ : R)) *
              (∏ k ∈ α.support, ((k : ℕ) : R) ^ α k) :=
        fun lam ↦ coeff_timeSchur_eq_factorial_inv_mul_sum_spechtChar R α lam
      let μ₁ : (Finsupp.weight PNat.val α).Partition :=
        Eq.rec (motive := fun n _ ↦ n.Partition) (partitionOfFinsupp β) hdβ
      have hcβ : ∀ lam : (Finsupp.weight PNat.val α).Partition,
          (timeSchur R lam).coeff β =
            algebraMap ℚ R (((Finsupp.weight PNat.val α).factorial : ℚ)⁻¹) *
              (∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin (Finsupp.weight PNat.val α)) ↦
                  σ.partition.parts = μ₁.parts),
                (TauCeti.spechtChar lam σ : R)) *
              (∏ k ∈ β.support, ((k : ℕ) : R) ^ β k) := by
        have hcast : ∀ {n m : ℕ} (heq : n = m)
            (hd_eq : Finsupp.weight PNat.val β = n) (lam0 : m.Partition),
            (timeSchur R lam0).coeff β =
              algebraMap ℚ R ((m.factorial : ℚ)⁻¹) *
                (∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin m) ↦
                    σ.partition.parts =
                      (Eq.rec (motive := fun (k : ℕ) _ ↦ Nat.Partition k)
                        (Eq.rec (motive := fun (k : ℕ) _ ↦ Nat.Partition k)
                          (partitionOfFinsupp β) hd_eq)
                        heq).parts),
                  (TauCeti.spechtChar lam0 σ : R)) *
                (∏ k ∈ β.support, ((k : ℕ) : R) ^ β k) := by
          rintro n m rfl rfl lam0
          exact coeff_timeSchur_eq_factorial_inv_mul_sum_spechtChar R β lam0
        exact fun lam ↦ hcast rfl hdβ lam
      simp_rw [hcα, hcβ]
      have hpull : (∑ lam : (Finsupp.weight PNat.val α).Partition,
            YoungDiagram.diagramRisingFactorial N (ofPartition lam) *
              (algebraMap ℚ R (((Finsupp.weight PNat.val α).factorial : ℚ)⁻¹) *
                (∑ σ ∈ Finset.univ.filter
                    (fun σ : Equiv.Perm (Fin (Finsupp.weight PNat.val α)) ↦
                      σ.partition.parts = (partitionOfFinsupp α).parts),
                  (TauCeti.spechtChar lam σ : R)) *
                (∏ k ∈ α.support, ((k : ℕ) : R) ^ α k)) *
              (algebraMap ℚ R (((Finsupp.weight PNat.val α).factorial : ℚ)⁻¹) *
                (∑ σ ∈ Finset.univ.filter
                    (fun σ : Equiv.Perm (Fin (Finsupp.weight PNat.val α)) ↦
                      σ.partition.parts = μ₁.parts),
                  (TauCeti.spechtChar lam σ : R)) *
                (∏ k ∈ β.support, ((k : ℕ) : R) ^ β k))) =
          (algebraMap ℚ R (((Finsupp.weight PNat.val α).factorial : ℚ)⁻¹) ^ 2 *
            (∏ k ∈ α.support, ((k : ℕ) : R) ^ α k) *
            (∏ k ∈ β.support, ((k : ℕ) : R) ^ β k)) *
            ∑ lam : (Finsupp.weight PNat.val α).Partition,
              YoungDiagram.diagramRisingFactorial N (ofPartition lam) *
                ((∑ σ₀ ∈ Finset.univ.filter
                    (fun σ : Equiv.Perm (Fin (Finsupp.weight PNat.val α)) ↦
                      σ.partition.parts = (partitionOfFinsupp α).parts),
                  (TauCeti.spechtChar lam σ₀ : R)) *
                  (∑ σ₁ ∈ Finset.univ.filter
                    (fun σ : Equiv.Perm (Fin (Finsupp.weight PNat.val α)) ↦
                      σ.partition.parts = μ₁.parts),
                    (TauCeti.spechtChar lam σ₁ : R))) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun lam _ ↦ by ring
      rw [hpull, ← factorial_mul_dessinTripleGeneratingSum_eq_sum_schur R N
        (partitionOfFinsupp α) μ₁]
      have hfac0 : ((Finsupp.weight PNat.val α).factorial : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_pos _).ne'
      have hcancel : algebraMap ℚ R (((Finsupp.weight PNat.val α).factorial : ℚ)⁻¹) *
          (((Finsupp.weight PNat.val α).factorial : ℕ) : R) = 1 := by
        rw [show (((Finsupp.weight PNat.val α).factorial : ℕ) : R) =
            algebraMap ℚ R ((Finsupp.weight PNat.val α).factorial : ℚ) by simp,
          ← map_mul, inv_mul_cancel₀ hfac0, map_one]
      calc (algebraMap ℚ R (((Finsupp.weight PNat.val α).factorial : ℚ)⁻¹) ^ 2 *
            (∏ k ∈ α.support, ((k : ℕ) : R) ^ α k) *
            (∏ k ∈ β.support, ((k : ℕ) : R) ^ β k)) *
            ((((Finsupp.weight PNat.val α).factorial : ℕ) : R) *
              dessinTripleGeneratingSum R N (partitionOfFinsupp α) μ₁)
          = (algebraMap ℚ R (((Finsupp.weight PNat.val α).factorial : ℚ)⁻¹) *
              (((Finsupp.weight PNat.val α).factorial : ℕ) : R)) *
              (algebraMap ℚ R (((Finsupp.weight PNat.val α).factorial : ℚ)⁻¹) *
                (∏ k ∈ α.support, ((k : ℕ) : R) ^ α k) *
                (∏ k ∈ β.support, ((k : ℕ) : R) ^ β k) *
                dessinTripleGeneratingSum R N (partitionOfFinsupp α) μ₁) := by ring
        _ = algebraMap ℚ R (((Finsupp.weight PNat.val α).factorial : ℚ)⁻¹) *
              (∏ k ∈ α.support, ((k : ℕ) : R) ^ α k) *
              (∏ k ∈ β.support, ((k : ℕ) : R) ^ β k) *
              dessinTripleGeneratingSum R N (partitionOfFinsupp α) μ₁ := by
          rw [hcancel, one_mul]
    exact haux (Finsupp.weight PNat.val α) rfl h.symm
  · rw [ite_eq_right h, dite_eq_right h, mul_zero]

/-- **Strictly monotone `n`-orbifold Hurwitz number** associated to a `t`-monomial `α : ℕ+ →₀ ℕ`
of weight `d = Finsupp.weight PNat.val α`: the generating polynomial in `N` counting dessins
d'enfant / `TauCeti.PermutationTriple d` (`t.ribbonGraph`) whose black-vertex permutation has
cycle type `partitionOfFinsupp α` and whose white-vertex permutation is `(n, ..., n)` (`n^m` with
`n m = d`), weighted by `(∏ k, k^{α(k)}) / d! · N^{faceCount(t.ribbonGraph)}` when `n ∣ d`
and `0` otherwise. -/
def orbifoldMonotoneHurwitz (R : Type*) [CommRing R] [Algebra ℚ R] (N : R) (n : ℕ)
    (hn : 0 < n) (α : ℕ+ →₀ ℕ) : R :=
  if n ∣ Finsupp.weight PNat.val α then
    let m := Finsupp.weight PNat.val α / n
    algebraMap ℚ R (n : ℚ)⁻¹ ^ m *
      doubleMonotoneHurwitz R N α
        (Finsupp.single (Nat.toPNat n hn) m)
  else 0

/-- **Eq. (10) of `MM.tex` (Strictly monotone $n$-orbifold Hurwitz expansion of $Z_{-n}$)**:
for every `n ≥ 1` and every time monomial `α : ℕ+ →₀ ℕ`, the coefficient `[α] Z_{-n}(t)` equals
`orbifoldMonotoneHurwitz R N n hn α`. -/
theorem coeff_zPartFun_eq_orbifoldMonotoneHurwitz (R : Type*) [CommRing R] [Algebra ℚ R]
    (N : R) {n : ℕ} (hn : 0 < n) (α : ℕ+ →₀ ℕ) :
    MvPowerSeries.coeff α (zPartFun R N n) = orbifoldMonotoneHurwitz R N n hn α := by
  rw [← evalRightDelta_zTwoComponent R N hn, coeff_evalRightDelta, orbifoldMonotoneHurwitz]
  by_cases hdiv : n ∣ Finsupp.weight PNat.val α
  · rw [ite_eq_left hdiv, ite_eq_left hdiv, coeff_zTwoComponent_eq_doubleMonotoneHurwitz]
    have hl : leftIndex (Finsupp.mapDomain Sum.inl α +
        Finsupp.mapDomain Sum.inr
          (Finsupp.single (Nat.toPNat n hn) (Finsupp.weight PNat.val α / n))) = α := by
      ext k
      simp [leftIndex_apply, Finsupp.mapDomain_apply_of_injective Sum.inl_injective]
    have hr : rightIndex (Finsupp.mapDomain Sum.inl α +
        Finsupp.mapDomain Sum.inr
          (Finsupp.single (Nat.toPNat n hn) (Finsupp.weight PNat.val α / n))) =
        Finsupp.single (Nat.toPNat n hn) (Finsupp.weight PNat.val α / n) := by
      ext k
      simp [rightIndex_apply, Finsupp.mapDomain_of_notMem_range, Finsupp.single_apply]
    rw [hl, hr]
  · rw [ite_eq_right hdiv, ite_eq_right hdiv]

/-- Set of strictly monotone `k`-step double Hurwitz transposition factorizations connecting
cycle type `μ₀` to cycle type `μ₁`: pairs `(σ₀, f)` with `σ₀.partition.parts = μ₀.parts`,
`f ∈ strictlyMonotoneTupleSet d k`, and `(σ₀ * transpTupleProd f).partition.parts = μ₁.parts`. -/
def strictlyMonotoneDoubleSet {d : ℕ} (μ₀ μ₁ : d.Partition) (k : ℕ) :
    Finset (Equiv.Perm (Fin d) × (Fin k → Fin d × Fin d)) :=
  Finset.univ.filter fun p ↦
    p.1.partition.parts = μ₀.parts ∧
      p.2 ∈ strictlyMonotoneTupleSet d k ∧
      (p.1 * transpTupleProd p.2).partition.parts = μ₁.parts

/-- Number of strictly monotone `k`-step double Hurwitz transposition factorizations connecting
cycle type `μ₀` to cycle type `μ₁`. -/
def strictlyMonotoneDoubleCount {d : ℕ} (μ₀ μ₁ : d.Partition) (k : ℕ) : ℕ :=
  (strictlyMonotoneDoubleSet μ₀ μ₁ k).card

/-- Bijection between pairs `(t, f)` of a dessin triple `t ∈ dessinTripleSet μ₀ μ₁` equipped with
a strictly monotone `k`-step factorization `transpTupleProd f = t.σinf` and double strictly
monotone Hurwitz tuples `(σ₀, f) ∈ strictlyMonotoneDoubleSet μ₀ μ₁ k`. -/
theorem sum_dessinTripleSet_strictlyMonotoneFactorCount {d : ℕ} (μ₀ μ₁ : d.Partition) (k : ℕ) :
    ∑ t ∈ dessinTripleSet μ₀ μ₁, strictlyMonotoneFactorCount k t.σinf =
      strictlyMonotoneDoubleCount μ₀ μ₁ k := by
  classical
  let T : Finset (Σ _ : TauCeti.PermutationTriple d, (Fin k → Fin d × Fin d)) :=
    (dessinTripleSet μ₀ μ₁).sigma fun t ↦
      (strictlyMonotoneTupleSet d k).filter fun f ↦ transpTupleProd f = t.σinf
  have hT_card : T.card = ∑ t ∈ dessinTripleSet μ₀ μ₁, strictlyMonotoneFactorCount k t.σinf := by
    rw [Finset.card_sigma]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [strictlyMonotoneFactorCount_def]
  rw [← hT_card, strictlyMonotoneDoubleCount]
  refine Finset.card_bij (fun p _ ↦ (p.1.σ0, p.2)) (fun p hp ↦ ?_)
    (fun p₁ hp₁ p₂ hp₂ hEq ↦ ?_) (fun q hq ↦ ?_)
  · obtain ⟨ht, hf⟩ := Finset.mem_sigma.mp hp
    rw [mem_dessinTripleSet_iff] at ht
    obtain ⟨hf_mem, hf_prod⟩ := Finset.mem_filter.mp hf
    have hprod_eq : p.1.σ0 * transpTupleProd p.2 = p.1.σ1⁻¹ := by
      rw [hf_prod, TauCeti.PermutationTriple.σinf_eq_inv]
      group
    have hpart : (p.1.σ0 * transpTupleProd p.2).partition.parts = μ₁.parts := by
      rw [hprod_eq, Equiv.Perm.parts_partition_inv, ht.2]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht.1, hf_mem, hpart⟩
  · obtain ⟨_, hf₁⟩ := Finset.mem_sigma.mp hp₁
    obtain ⟨_, hf₂⟩ := Finset.mem_sigma.mp hp₂
    have hf_eq : p₁.2 = p₂.2 := congrArg Prod.snd hEq
    have h0_eq : p₁.1.σ0 = p₂.1.σ0 := congrArg Prod.fst hEq
    have hinf_eq : p₁.1.σinf = p₂.1.σinf := by
      rw [← (Finset.mem_filter.mp hf₁).2, ← (Finset.mem_filter.mp hf₂).2, hf_eq]
    have hinv : (p₁.1.σ1 * p₁.1.σ0)⁻¹ = (p₂.1.σ1 * p₂.1.σ0)⁻¹ := by
      rw [← TauCeti.PermutationTriple.σinf_eq_inv,
        ← TauCeti.PermutationTriple.σinf_eq_inv, hinf_eq]
    have h10 : p₁.1.σ1 * p₁.1.σ0 = p₂.1.σ1 * p₂.1.σ0 := inv_inj.mp hinv
    have h1_eq : p₁.1.σ1 = p₂.1.σ1 := mul_right_cancel (by rwa [← h0_eq] at h10)
    have ht_eq : p₁.1 = p₂.1 := TauCeti.PermutationTriple.ext_of_two h0_eq h1_eq
    exact Sigma.ext ht_eq (heq_of_eq hf_eq)
  · obtain ⟨h0, hf_mem, h1⟩ := (Finset.mem_filter.mp hq).2
    let π := transpTupleProd q.2
    let t := TauCeti.PermutationTriple.ofTwo q.1 (q.1 * π)⁻¹
    have ht1 : t.σ1.partition.parts = μ₁.parts := by
      change (q.1 * π)⁻¹.partition.parts = μ₁.parts
      rw [Equiv.Perm.parts_partition_inv]
      exact h1
    have ht_mem : t ∈ dessinTripleSet μ₀ μ₁ :=
      mem_dessinTripleSet_iff.mpr ⟨h0, ht1⟩
    have ht_inf : π = t.σinf := by
      dsimp only [t, π]
      rw [TauCeti.PermutationTriple.σinf_eq_inv]
      change transpTupleProd q.2 = ((q.1 * transpTupleProd q.2)⁻¹ * q.1)⁻¹
      group
    exact ⟨⟨t, q.2⟩, Finset.mem_sigma.mpr ⟨ht_mem, Finset.mem_filter.mpr ⟨hf_mem, ht_inf⟩⟩, rfl⟩

/-- **Strictly monotone Hurwitz expansion of `dessinTripleGeneratingSum`**:
`∑_{t ∈ dessinTripleSet μ₀ μ₁} N^{faceCount(t.ribbonGraph)} =
  ∑_{k ≤ d} N^{d - k} * strictlyMonotoneDoubleCount μ₀ μ₁ k`. -/
theorem dessinTripleGeneratingSum_eq_sum_strictlyMonotone (R : Type*) [CommRing R] {d : ℕ}
    (N : R) (μ₀ μ₁ : d.Partition) :
    dessinTripleGeneratingSum R N μ₀ μ₁ =
      ∑ k ∈ Finset.range (d + 1),
        N ^ (d - k) * (strictlyMonotoneDoubleCount μ₀ μ₁ k : R) := by
  rw [dessinTripleGeneratingSum_eq_sum_orbitCount]
  simp_rw [pow_orbitCount_eq_sum_strictlyMonotoneFactorCount]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Finset.mul_sum, ← Nat.cast_sum, sum_dessinTripleSet_strictlyMonotoneFactorCount]

/-- **Eq. (9) strictly monotone Hurwitz expansion of `doubleMonotoneHurwitz`**:
expresses `doubleMonotoneHurwitz R N α β` explicitly as the `N^{d - k}`-weighted generating
polynomial of `k`-step strictly monotone double Hurwitz numbers. -/
theorem doubleMonotoneHurwitz_eq_sum_strictlyMonotone (R : Type*) [CommRing R] [Algebra ℚ R]
    (N : R) {α β : ℕ+ →₀ ℕ} (h : Finsupp.weight PNat.val α = Finsupp.weight PNat.val β) :
    doubleMonotoneHurwitz R N α β =
      algebraMap ℚ R (((Finsupp.weight PNat.val α).factorial : ℚ)⁻¹) *
        (∏ k ∈ α.support, ((k : ℕ) : R) ^ α k) *
        (∏ k ∈ β.support, ((k : ℕ) : R) ^ β k) *
        ∑ k ∈ Finset.range (Finsupp.weight PNat.val α + 1),
          N ^ (Finsupp.weight PNat.val α - k) *
            (strictlyMonotoneDoubleCount (partitionOfFinsupp α)
              (Eq.rec (motive := fun n _ ↦ n.Partition) (partitionOfFinsupp β) h.symm) k : R) := by
  rw [doubleMonotoneHurwitz, dite_eq_left h, dessinTripleGeneratingSum_eq_sum_strictlyMonotone]

/-- **Eq. (9) of `MM.tex` in strictly monotone factorization form**: for every equal-weight
two-time index `γ : ℕ+ ⊕ ℕ+ →₀ ℕ`, `[γ] Z(t, s)` equals the `k`-step strictly monotone double
Hurwitz generating polynomial. -/
theorem coeff_zTwoComponent_eq_sum_strictlyMonotone (R : Type*) [CommRing R] [Algebra ℚ R]
    (N : R) {γ : ℕ+ ⊕ ℕ+ →₀ ℕ}
    (h : Finsupp.weight PNat.val (leftIndex γ) = Finsupp.weight PNat.val (rightIndex γ)) :
    MvPowerSeries.coeff γ (zTwoComponent R N) =
      algebraMap ℚ R (((Finsupp.weight PNat.val (leftIndex γ)).factorial : ℚ)⁻¹) *
        (∏ k ∈ (leftIndex γ).support, ((k : ℕ) : R) ^ leftIndex γ k) *
        (∏ k ∈ (rightIndex γ).support, ((k : ℕ) : R) ^ rightIndex γ k) *
        ∑ k ∈ Finset.range (Finsupp.weight PNat.val (leftIndex γ) + 1),
          N ^ (Finsupp.weight PNat.val (leftIndex γ) - k) *
            (strictlyMonotoneDoubleCount (partitionOfFinsupp (leftIndex γ))
              (Eq.rec (motive := fun n _ ↦ n.Partition)
                (partitionOfFinsupp (rightIndex γ)) h.symm) k : R) := by
  rw [coeff_zTwoComponent_eq_doubleMonotoneHurwitz,
    doubleMonotoneHurwitz_eq_sum_strictlyMonotone R N h]

/-- Orbifold cycle partition `(n, ..., n)` (`n^{d/n}`) of `d` when `n ∣ d` and `0 < n`. -/
def orbifoldWhitePartition {d n : ℕ} (hn : 0 < n) (hdiv : n ∣ d) : d.Partition where
  parts := Multiset.replicate (d / n) n
  parts_pos hi := (Multiset.eq_of_mem_replicate hi) ▸ hn
  parts_sum := by
    rw [Multiset.sum_replicate, smul_eq_mul, Nat.div_mul_cancel hdiv]

/-- **Eq. (10) strictly monotone `n`-orbifold Hurwitz expansion**: when `n ∣ weight α`,
`orbifoldMonotoneHurwitz R N n hn α` expands in `N^{d - k}` with the strictly monotone
`k`-step orbifold Hurwitz counts
`strictlyMonotoneDoubleCount (partitionOfFinsupp α) (n^{d/n}) k`. -/
theorem orbifoldMonotoneHurwitz_eq_sum_strictlyMonotone (R : Type*) [CommRing R] [Algebra ℚ R]
    (N : R) {n : ℕ} (hn : 0 < n) {α : ℕ+ →₀ ℕ} (hdiv : n ∣ Finsupp.weight PNat.val α) :
    orbifoldMonotoneHurwitz R N n hn α =
      algebraMap ℚ R (((Finsupp.weight PNat.val α).factorial : ℚ)⁻¹) *
        (∏ k ∈ α.support, ((k : ℕ) : R) ^ α k) *
        ∑ k ∈ Finset.range (Finsupp.weight PNat.val α + 1),
          N ^ (Finsupp.weight PNat.val α - k) *
            (strictlyMonotoneDoubleCount (partitionOfFinsupp α)
              (orbifoldWhitePartition hn hdiv) k : R) := by
  classical
  let d := Finsupp.weight PNat.val α
  let m := d / n
  let β := Finsupp.single (Nat.toPNat n hn) m
  have hwt : d = Finsupp.weight PNat.val β := by
    dsimp only [β]
    rw [Finsupp.weight_apply, Finsupp.sum_single_index (by simp), smul_eq_mul]
    change d = m * n
    exact (Nat.div_mul_cancel hdiv).symm
  have hpart : (Eq.rec (motive := fun l _ ↦ l.Partition) (partitionOfFinsupp β) hwt.symm) =
      orbifoldWhitePartition hn hdiv := by
    refine Nat.Partition.ext ?_
    have hparts_cast : ∀ {l : ℕ} (hl : l = d) (μ : l.Partition),
        (Eq.rec (motive := fun (k : ℕ) _ ↦ Nat.Partition k) μ hl).parts = μ.parts := by
      rintro l rfl μ; rfl
    rw [hparts_cast hwt.symm (partitionOfFinsupp β)]
    change (β.sum fun k e ↦ Multiset.replicate e (k : ℕ)) = Multiset.replicate m n
    dsimp only [β]
    rw [Finsupp.sum_single_index (by simp)]
    rfl
  have hprod_beta : (∏ k ∈ β.support, ((k : ℕ) : R) ^ β k) = (n : R) ^ m := by
    by_cases hm : m = 0
    · have hsupp : β.support = ∅ := by simp [β, hm]
      rw [hm, pow_zero, hsupp, Finset.prod_empty]
    · have hsupp : β.support = {Nat.toPNat n hn} := by
        simp [β, Finsupp.support_single, hm]
      rw [hsupp, Finset.prod_singleton]
      simp [β]
      rfl
  have hcancel : algebraMap ℚ R (n : ℚ)⁻¹ ^ m * (n : R) ^ m = 1 := by
    have hn0 : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    rw [← mul_pow, show (n : R) = algebraMap ℚ R (n : ℚ) by simp, ← map_mul,
      inv_mul_cancel₀ hn0, map_one, one_pow]
  rw [orbifoldMonotoneHurwitz, ite_eq_left hdiv]
  change algebraMap ℚ R (n : ℚ)⁻¹ ^ m * doubleMonotoneHurwitz R N α β = _
  rw [doubleMonotoneHurwitz_eq_sum_strictlyMonotone R N hwt, hpart, hprod_beta]
  calc algebraMap ℚ R (n : ℚ)⁻¹ ^ m *
        (algebraMap ℚ R (d.factorial : ℚ)⁻¹ *
          (∏ k ∈ α.support, ((k : ℕ) : R) ^ α k) * (n : R) ^ m *
          ∑ k ∈ Finset.range (d + 1),
            N ^ (d - k) *
              (strictlyMonotoneDoubleCount (partitionOfFinsupp α)
                (orbifoldWhitePartition hn hdiv) k : R))
      = (algebraMap ℚ R (n : ℚ)⁻¹ ^ m * (n : R) ^ m) *
          (algebraMap ℚ R (d.factorial : ℚ)⁻¹ *
            (∏ k ∈ α.support, ((k : ℕ) : R) ^ α k) *
            ∑ k ∈ Finset.range (d + 1),
              N ^ (d - k) *
                (strictlyMonotoneDoubleCount (partitionOfFinsupp α)
                  (orbifoldWhitePartition hn hdiv) k : R)) := by ring
    _ = algebraMap ℚ R (d.factorial : ℚ)⁻¹ *
          (∏ k ∈ α.support, ((k : ℕ) : R) ^ α k) *
          ∑ k ∈ Finset.range (d + 1),
            N ^ (d - k) *
              (strictlyMonotoneDoubleCount (partitionOfFinsupp α)
                (orbifoldWhitePartition hn hdiv) k : R) := by rw [hcancel, one_mul]

/-- **Eq. (10) of `MM.tex` in strictly monotone factorization form**: for every `n ≥ 1` and
`α : ℕ+ →₀ ℕ` with `n ∣ weight α`, `[α] Z_{-n}(t)` equals the `k`-step strictly monotone
orbifold Hurwitz generating polynomial. -/
theorem coeff_zPartFun_eq_sum_strictlyMonotone (R : Type*) [CommRing R] [Algebra ℚ R]
    (N : R) {n : ℕ} (hn : 0 < n) {α : ℕ+ →₀ ℕ} (hdiv : n ∣ Finsupp.weight PNat.val α) :
    MvPowerSeries.coeff α (zPartFun R N n) =
      algebraMap ℚ R (((Finsupp.weight PNat.val α).factorial : ℚ)⁻¹) *
        (∏ k ∈ α.support, ((k : ℕ) : R) ^ α k) *
        ∑ k ∈ Finset.range (Finsupp.weight PNat.val α + 1),
          N ^ (Finsupp.weight PNat.val α - k) *
            (strictlyMonotoneDoubleCount (partitionOfFinsupp α)
              (orbifoldWhitePartition hn hdiv) k : R) := by
  rw [coeff_zPartFun_eq_orbifoldMonotoneHurwitz R N hn α,
    orbifoldMonotoneHurwitz_eq_sum_strictlyMonotone R N hn hdiv]

end DessinsAndMonotoneHurwitz

end Papers.arxiv_2212_10952
