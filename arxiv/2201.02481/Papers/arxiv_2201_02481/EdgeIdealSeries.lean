module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Zahraa Mohsen and Hussein Mourtada,
"Neighborly partitions and the numerators of Rogers-Ramanujan identities",
arXiv:2201.02481v1 (2022-01-07), https://arxiv.org/abs/2201.02481.
Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import PaperLib.RingTheory.StanleyReisner.EdgeIdeal
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.MvPowerSeries.Inverse
public import Mathlib.RingTheory.MvPowerSeries.PiTopology
public import Papers.arxiv_2201_02481.SubgraphSeries

import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Ambient Euler Factor Series, Multigraded Edge-Ideal Hilbert Series, and Inclusion-Exclusion

This module formalizes the ambient monomial power series $\mathcal{H}_A(\mathbf{v})$, the
multivariate Euler factor product $\prod_{v \in V} (1 - v)$, the edge-ring multigraded Hilbert
series $\mathcal{H}_G(\mathbf{v}) = \sum_{M \notin \mathcal{I}(G)} M$, and the edge-generator
$\mathrm{lcm}$ inclusion-exclusion expansion from Section 2.2 of `arXiv:2201.02481v1` for arbitrary
vertex types `V` without finiteness or countability assumptions.

## Main declarations

* `Papers.arxiv_2201_02481.allMonomialsSeries`, `Papers.arxiv_2201_02481.eulerFactorProd`,
  `Papers.arxiv_2201_02481.hasProd_one_sub_X`, `Papers.arxiv_2201_02481.tprod_one_sub_X`,
  `Papers.arxiv_2201_02481.allMonomialsSeries_mul_eulerFactorProd`,
  `Papers.arxiv_2201_02481.eulerFactorUnits`: ambient monomial series, Euler factor product,
  unconditional infinite-product convergence in `MvPowerSeries.WithPiTopology`, and unit inverse.
* `Papers.arxiv_2201_02481.multigradedHilbertSeries`,
  `Papers.arxiv_2201_02481.coeff_multigradedHilbertSeries`,
  `Papers.arxiv_2201_02481.hasSum_monomial_multigradedHilbertSeries`,
  `Papers.arxiv_2201_02481.multidegreePiece`,
  `Papers.arxiv_2201_02481.coeff_multigradedHilbertSeries_eq_finrank_multidegreePiece`:
  edge-ring multigraded Hilbert series, independent-set coefficient criterion, monomial `HasSum`,
  and multidegree quotient-piece `Module.finrank` bridge.
* `Papers.arxiv_2201_02481.edgeExp`, `Papers.arxiv_2201_02481.edgeLcmExp`,
  `Papers.arxiv_2201_02481.hasSum_inclusionExclusion_multigradedHilbertSeries`,
  `Papers.arxiv_2201_02481.tsum_inclusionExclusion_eq_multigradedHilbertSeries`:
  squarefree edge and finite-subset $\mathrm{lcm}$ exponents and inclusion-exclusion `HasSum`.

## Source correspondence

* Section 2.2, Definition 9 (, `arXiv:2201.02481v1`, `main.tex` lines 293–302):
  `allMonomialsSeries`, `multigradedHilbertSeries`, `coeff_multigradedHilbertSeries`,
  `hasSum_monomial_multigradedHilbertSeries`, `hasSum_monomial_isIndepSet_multigradedHilbertSeries`,
  `multidegreePiece`, `coeff_multigradedHilbertSeries_eq_finrank_multidegreePiece`.
* Section 2.2, Equation (3) (, `arXiv:2201.02481v1`, `main.tex` lines 314–328):
  `eulerFactorProd`, `hasProd_one_sub_X`, `tprod_one_sub_X`, `eulerFactorUnits`, `edgeExp`,
  `edgeLcmExp`, `hasSum_inclusionExclusion_multigradedHilbertSeries`,
  `tsum_inclusionExclusion_eq_multigradedHilbertSeries`.

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2201_02481

open SimpleGraph
open scoped MvPowerSeries.WithPiTopology

section SquarefreeMultiIndex
variable {V : Type*}

/-- Squarefree multi-index `∑ v ∈ t, Finsupp.single v 1` of a finite vertex set `t : Finset V`. -/
noncomputable def sqfExp (t : Finset V) : V →₀ ℕ := ∑ v ∈ t, Finsupp.single v 1
/-- Definitional expansion of `sqfExp`. -/
theorem sqfExp_def (t : Finset V) : sqfExp t = ∑ v ∈ t, Finsupp.single v 1 := by rfl

private lemma finset_sum_single_one_apply (t : Finset V) (v : V) :
    (∑ w ∈ t, Finsupp.single w (1 : ℕ)) v = by classical exact if v ∈ t then 1 else 0 := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finsupp.add_apply, ih, Finsupp.single_apply]
    simp only [Finset.mem_insert]
    rcases eq_or_ne a v with rfl | hne
    · simp [ha]
    · simp [hne, hne.symm]

/-- Pointwise evaluation of `sqfExp t` at a vertex `v`. -/
@[simp, grind =]
theorem sqfExp_apply (t : Finset V) (v : V) :
    sqfExp t v = by classical exact if v ∈ t then 1 else 0 := finset_sum_single_one_apply t v
/-- The support of `sqfExp t` is `t`. -/
@[simp, grind =]
theorem support_sqfExp (t : Finset V) : (sqfExp t).support = t := by
  classical ext v; rw [Finsupp.mem_support_iff, sqfExp_apply]; split_ifs with hv <;> simp [hv]
/-- Every coordinate of `sqfExp t` is at most `1`. -/
theorem sqfExp_le_one (t : Finset V) (v : V) : sqfExp t v ≤ 1 := by
  classical rw [sqfExp_apply]; split_ifs <;> omega
/-- A squarefree multi-index `d` (`∀ v, d v ≤ 1`) equals `sqfExp d.support`. -/
theorem sqfExp_support_eq_of_le_one {d : V →₀ ℕ} (hd : ∀ v, d v ≤ 1) :
    sqfExp d.support = d := by
  classical ext v; rw [sqfExp_apply]; have hdv := hd v
  by_cases hv : v ∈ d.support
  · rw [ite_eq_left hv]; have hne := Finsupp.mem_support_iff.mp hv; omega
  · rw [ite_eq_right hv, Finsupp.notMem_support_iff.mp hv]
/-- `sqfExp t = d` if and only if `d` is squarefree and `t = d.support`. -/
theorem sqfExp_eq_iff {t : Finset V} {d : V →₀ ℕ} :
    sqfExp t = d ↔ (∀ v, d v ≤ 1) ∧ t = d.support :=
  ⟨fun h ↦ h ▸ ⟨sqfExp_le_one t, (support_sqfExp t).symm⟩,
    fun ⟨hd, ht⟩ ↦ ht ▸ sqfExp_support_eq_of_le_one hd⟩
/-- `sqfExp t ≤ d` if and only if `t ⊆ d.support`. -/
theorem sqfExp_le_iff {t : Finset V} {d : V →₀ ℕ} :
    sqfExp t ≤ d ↔ t ⊆ d.support := by
  classical rw [Finsupp.le_def, Finset.subset_iff]
  refine ⟨fun h v hv ↦ ?_, fun h v ↦ ?_⟩
  · have hv1 := h v; rw [sqfExp_apply, ite_eq_left hv] at hv1
    exact Finsupp.mem_support_iff.mpr (by omega)
  · rw [sqfExp_apply]; split_ifs with hv
    · have hne := Finsupp.mem_support_iff.mp (h hv); omega
    · exact Nat.zero_le _

private lemma sum_powerset_neg_one_pow_card {α R : Type*} [CommRing R] (s : Finset α) :
    ∑ t ∈ s.powerset, (-1 : R) ^ t.card = by classical exact if s = ∅ then 1 else 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.powerset_insert, Finset.sum_union]
    · rw [Finset.sum_image]
      · have hcard : ∑ t ∈ s.powerset, (-1 : R) ^ (insert a t).card =
            -(∑ t ∈ s.powerset, (-1 : R) ^ t.card) := by
          rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun t ht ↦ ?_
          rw [Finset.card_insert_of_notMem (Finset.notMem_mono (Finset.mem_powerset.mp ht) ha),
            pow_succ, mul_neg_one]
        rw [hcard, add_neg_cancel, ite_eq_right (Finset.insert_ne_empty a s)]
      · intro t₁ ht₁ t₂ ht₂ h
        have ha₁ : a ∉ t₁ := Finset.notMem_mono (Finset.mem_powerset.mp ht₁) ha
        have ha₂ : a ∉ t₂ := Finset.notMem_mono (Finset.mem_powerset.mp ht₂) ha
        simpa [Finset.erase_insert ha₁, Finset.erase_insert ha₂] using
          congrArg (fun u ↦ Finset.erase u a) h
    · refine Finset.disjoint_left.mpr fun u hu₁ hu₂ ↦ ?_
      obtain ⟨t, -, rfl⟩ := Finset.mem_image.mp hu₂
      exact ha (Finset.mem_powerset.mp hu₁ (Finset.mem_insert_self a t))
end SquarefreeMultiIndex

section AllMonomialsAndEulerFactor
/-- Ambient polynomial-ring multigraded Hilbert series $\sum_{d : V \to_0 \mathbb{N}} \mathbf{v}^d$
in `MvPowerSeries V R`, taking coefficient `1` at every multidegree `d`. -/
def allMonomialsSeries (V R : Type*) [CommRing R] : MvPowerSeries V R := fun _ ↦ 1
/-- Definitional expansion of `allMonomialsSeries`. -/
theorem allMonomialsSeries_def (V R : Type*) [CommRing R] :
    allMonomialsSeries V R = fun _ ↦ (1 : R) := by rfl
/-- Every multidegree coefficient of `allMonomialsSeries V R` is `1`. -/
@[simp, grind =]
theorem coeff_allMonomialsSeries (V R : Type*) [CommRing R] (d : V →₀ ℕ) :
    MvPowerSeries.coeff d (allMonomialsSeries V R) = 1 := by rfl
/-- The constant coefficient of `allMonomialsSeries V R` is `1`. -/
@[simp, grind =]
theorem constantCoeff_allMonomialsSeries (V R : Type*) [CommRing R] :
    MvPowerSeries.constantCoeff (allMonomialsSeries V R) = 1 := by rfl
/-- In `MvPowerSeries.WithPiTopology`, the family of all monic monomials `monomial d 1` sums to
`allMonomialsSeries V R` for every topological space structure on `R`. -/
theorem hasSum_monomial_allMonomialsSeries (V R : Type*) [CommRing R] [TopologicalSpace R] :
    HasSum (fun d : V →₀ ℕ ↦ MvPowerSeries.monomial d (1 : R)) (allMonomialsSeries V R) := by
  simpa using MvPowerSeries.WithPiTopology.hasSum_of_monomials_self (allMonomialsSeries V R)
/-- Over a Hausdorff coefficient ring `R`, `∑' d : V →₀ ℕ, monomial d 1` equals
`allMonomialsSeries V R` in `MvPowerSeries.WithPiTopology`. -/
theorem tsum_monomial_eq_allMonomialsSeries (V R : Type*) [CommRing R] [TopologicalSpace R]
    [T2Space R] :
    (∑' d : V →₀ ℕ, MvPowerSeries.monomial d (1 : R)) = allMonomialsSeries V R :=
  (hasSum_monomial_allMonomialsSeries V R).tsum_eq

/-- Formal Euler product $\prod_{v \in V} (1 - X_v)$ in `MvPowerSeries V R`, whose multidegree-`d`
coefficient is `(-1) ^ d.support.card` when `d` is squarefree (`∀ v, d v ≤ 1`) and `0` else. -/
noncomputable def eulerFactorProd (V R : Type*) [CommRing R] : MvPowerSeries V R :=
  fun d ↦ if ∀ v, d v ≤ 1 then (-1 : R) ^ d.support.card else 0
/-- Definitional expansion of `eulerFactorProd`. -/
theorem eulerFactorProd_def (V R : Type*) [CommRing R] :
    eulerFactorProd V R =
      fun d ↦ if ∀ v, d v ≤ 1 then (-1 : R) ^ d.support.card else 0 := by rfl
/-- Coefficient formula for `eulerFactorProd V R` at multidegree `d`. -/
@[simp, grind =]
theorem coeff_eulerFactorProd (V R : Type*) [CommRing R] (d : V →₀ ℕ) :
    MvPowerSeries.coeff d (eulerFactorProd V R) =
      if ∀ v, d v ≤ 1 then (-1 : R) ^ d.support.card else 0 := by rfl
/-- At a squarefree multidegree `d`, `eulerFactorProd V R` has coefficient `(-1) ^ d.support.card`.
-/
theorem coeff_eulerFactorProd_of_le_one {V : Type*} (R : Type*) [CommRing R] {d : V →₀ ℕ}
    (hd : ∀ v, d v ≤ 1) :
    MvPowerSeries.coeff d (eulerFactorProd V R) = (-1 : R) ^ d.support.card := by
  rw [coeff_eulerFactorProd, ite_eq_left hd]
/-- At a non-squarefree multidegree `d`, `eulerFactorProd V R` has coefficient `0`. -/
theorem coeff_eulerFactorProd_of_not_le_one {V : Type*} (R : Type*) [CommRing R] {d : V →₀ ℕ}
    (hd : ¬ ∀ v, d v ≤ 1) :
    MvPowerSeries.coeff d (eulerFactorProd V R) = 0 := by
  rw [coeff_eulerFactorProd, ite_eq_right hd]
/-- The constant coefficient of `eulerFactorProd V R` is `1`. -/
@[simp, grind =]
theorem constantCoeff_eulerFactorProd (V R : Type*) [CommRing R] :
    MvPowerSeries.constantCoeff (eulerFactorProd V R) = 1 := by
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_eulerFactorProd]; simp

/-- Finite expansion of `∏ v ∈ s, (1 - X v)` in `MvPowerSeries V R` over `s.powerset`. -/
theorem prod_one_sub_X_eq_sum_powerset {V : Type*} (R : Type*) [CommRing R] (s : Finset V) :
    (∏ v ∈ s, (1 - (MvPowerSeries.X v : MvPowerSeries V R))) =
      ∑ t ∈ s.powerset,
        (-1 : R) ^ t.card • MvPowerSeries.monomial (∑ v ∈ t, Finsupp.single v 1) (1 : R) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, ih, sub_mul, one_mul, Finset.powerset_insert, Finset.sum_union]
    · rw [Finset.sum_image, sub_eq_add_neg, Finset.mul_sum, ← Finset.sum_neg_distrib]
      · congr 1; refine Finset.sum_congr rfl fun t ht ↦ ?_
        have hat : a ∉ t := Finset.notMem_mono (Finset.mem_powerset.mp ht) ha
        rw [Finset.card_insert_of_notMem hat, Finset.sum_insert hat, pow_succ, mul_neg_one,
          neg_smul, MvPowerSeries.X_def, mul_smul_comm, MvPowerSeries.monomial_mul_monomial,
          one_mul]
      · intro t₁ ht₁ t₂ ht₂ h
        have ha₁ : a ∉ t₁ := Finset.notMem_mono (Finset.mem_powerset.mp ht₁) ha
        have ha₂ : a ∉ t₂ := Finset.notMem_mono (Finset.mem_powerset.mp ht₂) ha
        simpa [Finset.erase_insert ha₁, Finset.erase_insert ha₂] using
          congrArg (fun u ↦ Finset.erase u a) h
    · refine Finset.disjoint_left.mpr fun u hu₁ hu₂ ↦ ?_
      obtain ⟨t, -, rfl⟩ := Finset.mem_image.mp hu₂
      exact ha (Finset.mem_powerset.mp hu₁ (Finset.mem_insert_self a t))

/-- Whenever `d.support ⊆ s`, the `d`-th coefficient of `∏ v ∈ s, (1 - X v)` stabilizes to
`MvPowerSeries.coeff d (eulerFactorProd V R)`. -/
theorem coeff_prod_one_sub_X_of_support_subset {V : Type*} (R : Type*) [CommRing R]
    {d : V →₀ ℕ} {s : Finset V} (hds : d.support ⊆ s) :
    MvPowerSeries.coeff d (∏ v ∈ s, (1 - (MvPowerSeries.X v : MvPowerSeries V R))) =
      MvPowerSeries.coeff d (eulerFactorProd V R) := by
  classical
  rw [prod_one_sub_X_eq_sum_powerset, map_sum, coeff_eulerFactorProd]
  by_cases hd : ∀ v, d v ≤ 1
  · rw [ite_eq_left hd, Finset.sum_eq_single d.support]
    · rw [MvPowerSeries.coeff_smul, ← sqfExp_def, sqfExp_support_eq_of_le_one hd,
        MvPowerSeries.coeff_monomial_same, mul_one]
    · intro t _ hne
      rw [MvPowerSeries.coeff_smul, MvPowerSeries.coeff_monomial, ite_eq_right, mul_zero]
      rw [← sqfExp_def]; exact fun heq ↦ hne (sqfExp_eq_iff.mp heq.symm).2
    · exact fun hnot ↦ (hnot (Finset.mem_powerset.mpr hds)).elim
  · rw [ite_eq_right hd]; refine Finset.sum_eq_zero fun t _ ↦ ?_
    rw [MvPowerSeries.coeff_smul, MvPowerSeries.coeff_monomial, ite_eq_right, mul_zero]
    rw [← sqfExp_def]; exact fun heq ↦ hd (sqfExp_eq_iff.mp heq.symm).1

/-- In `MvPowerSeries.WithPiTopology`, the infinite product of `1 - X v` over `v : V` converges
unconditionally to `eulerFactorProd V R` for every topological space structure on `R`. -/
theorem hasProd_one_sub_X (V R : Type*) [CommRing R] [TopologicalSpace R] :
    HasProd (fun v : V ↦ 1 - (MvPowerSeries.X v : MvPowerSeries V R)) (eulerFactorProd V R) := by
  rw [HasProd, SummationFilter.unconditional_filter,
    MvPowerSeries.WithPiTopology.tendsto_iff_coeff_tendsto]
  exact fun d ↦ tendsto_atTop_of_eventually_const (i₀ := d.support) fun _ hds ↦
    coeff_prod_one_sub_X_of_support_subset R hds

/-- Over any Hausdorff topological space `R`, the unconditional infinite product
`∏' v : V, (1 - X v)` in `MvPowerSeries.WithPiTopology` equals `eulerFactorProd V R`. -/
theorem tprod_one_sub_X (V R : Type*) [CommRing R] [TopologicalSpace R] [T2Space R] :
    (∏' v : V, (1 - (MvPowerSeries.X v : MvPowerSeries V R))) = eulerFactorProd V R :=
  (hasProd_one_sub_X V R).tprod_eq

/-- Right-inverse unit reciprocity: `allMonomialsSeries V R * eulerFactorProd V R = 1`. -/
@[simp]
theorem allMonomialsSeries_mul_eulerFactorProd (V R : Type*) [CommRing R] :
    allMonomialsSeries V R * eulerFactorProd V R = 1 := by
  classical
  ext d; rw [MvPowerSeries.coeff_mul, MvPowerSeries.coeff_one]
  have hsum :
      ∑ p ∈ Finset.antidiagonal d,
        MvPowerSeries.coeff p.1 (allMonomialsSeries V R) *
          MvPowerSeries.coeff p.2 (eulerFactorProd V R) =
      ∑ t ∈ d.support.powerset, (-1 : R) ^ t.card := by
    simp only [coeff_allMonomialsSeries, one_mul, coeff_eulerFactorProd, ← Finset.sum_filter]
    refine Finset.sum_nbij' (fun p ↦ p.2.support) (fun t ↦ (d - sqfExp t, sqfExp t)) ?_ ?_ ?_ ?_ ?_
    · intro p hp; rw [Finset.mem_filter, Finset.mem_antidiagonal] at hp
      exact Finset.mem_powerset.mpr (Finsupp.support_mono (le_iff_exists_add'.mpr ⟨p.1, hp.1.symm⟩))
    · intro t ht; rw [Finset.mem_filter, Finset.mem_antidiagonal]
      exact ⟨tsub_add_cancel_of_le (sqfExp_le_iff.mpr (Finset.mem_powerset.mp ht)), sqfExp_le_one t⟩
    · intro p hp; rw [Finset.mem_filter, Finset.mem_antidiagonal] at hp
      ext1
      · dsimp only; rw [sqfExp_support_eq_of_le_one hp.2, ← hp.1, add_tsub_cancel_right]
      · exact sqfExp_support_eq_of_le_one hp.2
    · exact fun t _ ↦ support_sqfExp t
    · exact fun _ _ ↦ rfl
  rw [hsum, sum_powerset_neg_one_pow_card]; simp only [Finsupp.support_eq_empty]

/-- Left-inverse unit reciprocity: `eulerFactorProd V R * allMonomialsSeries V R = 1`. -/
@[simp]
theorem eulerFactorProd_mul_allMonomialsSeries (V R : Type*) [CommRing R] :
    eulerFactorProd V R * allMonomialsSeries V R = 1 := by
  rw [mul_comm, allMonomialsSeries_mul_eulerFactorProd]

/-- Bundled unit `(MvPowerSeries V R)ˣ` whose value is `eulerFactorProd V R` and whose inverse is
`allMonomialsSeries V R`. -/
noncomputable def eulerFactorUnits (V R : Type*) [CommRing R] : (MvPowerSeries V R)ˣ where
  val := eulerFactorProd V R
  inv := allMonomialsSeries V R
  val_inv := eulerFactorProd_mul_allMonomialsSeries V R
  inv_val := allMonomialsSeries_mul_eulerFactorProd V R
/-- Definitional expansion of `eulerFactorUnits`. -/
theorem eulerFactorUnits_def (V R : Type*) [CommRing R] :
    eulerFactorUnits V R =
      { val := eulerFactorProd V R, inv := allMonomialsSeries V R,
        val_inv := eulerFactorProd_mul_allMonomialsSeries V R,
        inv_val := allMonomialsSeries_mul_eulerFactorProd V R } := by rfl
/-- Coercing `eulerFactorUnits V R` to `MvPowerSeries V R` yields `eulerFactorProd V R`. -/
@[simp, grind =]
theorem val_eulerFactorUnits (V R : Type*) [CommRing R] :
    (↑(eulerFactorUnits V R) : MvPowerSeries V R) = eulerFactorProd V R := by rfl
/-- Coercing `(eulerFactorUnits V R)⁻¹` to `MvPowerSeries V R` yields `allMonomialsSeries V R`. -/
@[simp, grind =]
theorem val_inv_eulerFactorUnits (V R : Type*) [CommRing R] :
    (↑(eulerFactorUnits V R)⁻¹ : MvPowerSeries V R) = allMonomialsSeries V R := by rfl
/-- Over a field `K`, `(eulerFactorProd V K)⁻¹` equals `allMonomialsSeries V K`. -/
@[simp]
theorem inv_eulerFactorProd (V K : Type*) [Field K] :
    (eulerFactorProd V K)⁻¹ = allMonomialsSeries V K := by
  rw [MvPowerSeries.inv_eq_iff_mul_eq_one, allMonomialsSeries_mul_eulerFactorProd]; simp
/-- Over a field `K`, `(allMonomialsSeries V K)⁻¹` equals `eulerFactorProd V K`. -/
@[simp]
theorem inv_allMonomialsSeries (V K : Type*) [Field K] :
    (allMonomialsSeries V K)⁻¹ = eulerFactorProd V K := by
  rw [MvPowerSeries.inv_eq_iff_mul_eq_one, eulerFactorProd_mul_allMonomialsSeries]; simp

end AllMonomialsAndEulerFactor

section MultigradedHilbertSeries
variable {V : Type*}
/-- Over `[Nontrivial K]`, `monomial d 1 ∈ G.edgeIdeal K` iff `(d.support : Set V)` is not an
independent set of `G`. -/
@[scoped simp]
theorem monomial_one_mem_edgeIdeal_iff (K : Type*) [CommSemiring K] [Nontrivial K]
    {G : SimpleGraph V} {d : V →₀ ℕ} :
    MvPolynomial.monomial d (1 : K) ∈ G.edgeIdeal K ↔ ¬ G.IsIndepSet (d.support : Set V) := by
  classical rw [mem_edgeIdeal_iff, MvPolynomial.support_monomial, ite_eq_right one_ne_zero]; simp
/-- Over `[Nontrivial K]`, `monomial d 1 ∉ G.edgeIdeal K` iff `(d.support : Set V)` is an
independent set of `G`. -/
theorem monomial_one_notMem_edgeIdeal_iff (K : Type*) [CommSemiring K] [Nontrivial K]
    {G : SimpleGraph V} {d : V →₀ ℕ} :
    MvPolynomial.monomial d (1 : K) ∉ G.edgeIdeal K ↔ G.IsIndepSet (d.support : Set V) := by
  rw [monomial_one_mem_edgeIdeal_iff, not_not]

/-- Multigraded Hilbert series $\mathcal{H}_{A/\mathcal{I}(G)}(\mathbf{v}) =
\sum_{M \notin \mathcal{I}(G)} M$ of the edge ring `G.EdgeRing K`, with coefficients in `R`. -/
noncomputable def multigradedHilbertSeries (K : Type*) [CommRing K] (R : Type*) [CommRing R]
    (G : SimpleGraph V) : MvPowerSeries V R :=
  fun d ↦ by classical exact if MvPolynomial.monomial d (1 : K) ∉ G.edgeIdeal K then 1 else 0
/-- Definitional expansion of `multigradedHilbertSeries`. -/
theorem multigradedHilbertSeries_def (K : Type*) [CommRing K] (R : Type*) [CommRing R]
    (G : SimpleGraph V) :
    multigradedHilbertSeries K R G =
      fun d ↦ by
        classical exact if MvPolynomial.monomial d (1 : K) ∉ G.edgeIdeal K then 1 else 0 := by rfl
/-- Unconditional coefficient formula for `multigradedHilbertSeries K R G` in terms of monomial
non-membership in `G.edgeIdeal K`. -/
theorem coeff_multigradedHilbertSeries_eq_ite_notMem (K : Type*) [CommRing K] (R : Type*)
    [CommRing R] (G : SimpleGraph V) (d : V →₀ ℕ) :
    MvPowerSeries.coeff d (multigradedHilbertSeries K R G) =
      by classical exact if MvPolynomial.monomial d (1 : K) ∉ G.edgeIdeal K then 1 else 0 := by rfl
/-- Over `[Nontrivial K]`, the `d`-th coefficient of `multigradedHilbertSeries K R G` is `1` when
`(d.support : Set V)` is an independent set of `G`, and `0` otherwise. -/
@[simp, grind =]
theorem coeff_multigradedHilbertSeries (K : Type*) [CommRing K] [Nontrivial K] (R : Type*)
    [CommRing R] (G : SimpleGraph V) (d : V →₀ ℕ) :
    MvPowerSeries.coeff d (multigradedHilbertSeries K R G) =
      by classical exact if G.IsIndepSet (d.support : Set V) then 1 else 0 := by
  classical
  rw [coeff_multigradedHilbertSeries_eq_ite_notMem]
  simp only [monomial_one_mem_edgeIdeal_iff, not_not]
/-- Over `[Nontrivial K]`, the constant coefficient of `multigradedHilbertSeries K R G` is `1`. -/
@[simp, grind =]
theorem constantCoeff_multigradedHilbertSeries (K : Type*) [CommRing K] [Nontrivial K]
    (R : Type*) [CommRing R] (G : SimpleGraph V) :
    MvPowerSeries.constantCoeff (multigradedHilbertSeries K R G) = 1 := by
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_multigradedHilbertSeries]; simp
/-- Over nontrivial base rings `K` and `K'`, `multigradedHilbertSeries K R G` is independent of the
polynomial coefficient ring. -/
theorem multigradedHilbertSeries_congr_ring (K K' : Type*) [CommRing K] [Nontrivial K]
    [CommRing K'] [Nontrivial K'] (R : Type*) [CommRing R] (G : SimpleGraph V) :
    multigradedHilbertSeries K R G = multigradedHilbertSeries K' R G := by
  ext d; rw [coeff_multigradedHilbertSeries, coeff_multigradedHilbertSeries]
/-- Over `[Nontrivial K]`, the multigraded Hilbert series of `⊥` is `allMonomialsSeries V R`. -/
@[simp]
theorem multigradedHilbertSeries_bot (K : Type*) [CommRing K] [Nontrivial K] (R : Type*)
    [CommRing R] :
    multigradedHilbertSeries K R (⊥ : SimpleGraph V) = allMonomialsSeries V R := by
  ext d; classical
  rw [coeff_multigradedHilbertSeries, coeff_allMonomialsSeries, ite_eq_left]
  exact fun _ _ _ _ _ hadj ↦ hadj
/-- Convergent monomial `HasSum` expansion of `multigradedHilbertSeries K R G` in
`MvPowerSeries.WithPiTopology` over `{d : V →₀ ℕ // monomial d 1 ∉ G.edgeIdeal K}`. -/
theorem hasSum_monomial_multigradedHilbertSeries (K : Type*) [CommRing K] (R : Type*)
    [CommRing R] [TopologicalSpace R] (G : SimpleGraph V) :
    HasSum
      (fun d : {d : V →₀ ℕ // MvPolynomial.monomial d (1 : K) ∉ G.edgeIdeal K} ↦
        MvPowerSeries.monomial d.1 (1 : R))
      (multigradedHilbertSeries K R G) := by
  classical
  let g : {d : V →₀ ℕ // MvPolynomial.monomial d (1 : K) ∉ G.edgeIdeal K} → (V →₀ ℕ) :=
    Subtype.val
  let F : (V →₀ ℕ) → MvPowerSeries V R := fun d ↦
    MvPowerSeries.monomial d (MvPowerSeries.coeff d (multigradedHilbertSeries K R G))
  have hself : HasSum F (multigradedHilbertSeries K R G) :=
    MvPowerSeries.WithPiTopology.hasSum_of_monomials_self (multigradedHilbertSeries K R G)
  have hsub : HasSum (F ∘ g) (multigradedHilbertSeries K R G) := by
    refine (Subtype.val_injective.hasSum_iff ?_).mpr hself; intro d hd
    have hmem : ¬ MvPolynomial.monomial d (1 : K) ∉ G.edgeIdeal K := fun hnot ↦
      hd ⟨⟨d, hnot⟩, rfl⟩
    change MvPowerSeries.monomial d (MvPowerSeries.coeff d (multigradedHilbertSeries K R G)) = 0
    rw [coeff_multigradedHilbertSeries_eq_ite_notMem, ite_eq_right hmem, map_zero]
  refine hsub.congr_fun fun d ↦ ?_
  change MvPowerSeries.monomial d.1 1 =
    MvPowerSeries.monomial d.1 (MvPowerSeries.coeff d.1 (multigradedHilbertSeries K R G))
  rw [coeff_multigradedHilbertSeries_eq_ite_notMem, ite_eq_left d.2]
/-- Over `[Nontrivial K]`, convergent monomial `HasSum` expansion of
`multigradedHilbertSeries K R G` over `{d : V →₀ ℕ // G.IsIndepSet (d.support : Set V)}`. -/
theorem hasSum_monomial_isIndepSet_multigradedHilbertSeries (K : Type*) [CommRing K] [Nontrivial K]
    (R : Type*) [CommRing R] [TopologicalSpace R] (G : SimpleGraph V) :
    HasSum
      (fun d : {d : V →₀ ℕ // G.IsIndepSet (d.support : Set V)} ↦
        MvPowerSeries.monomial d.1 (1 : R))
      (multigradedHilbertSeries K R G) := by
  let e : {d : V →₀ ℕ // G.IsIndepSet (d.support : Set V)} ≃
      {d : V →₀ ℕ // MvPolynomial.monomial d (1 : K) ∉ G.edgeIdeal K} :=
    Equiv.subtypeEquivRight fun _ ↦ (monomial_one_notMem_edgeIdeal_iff K).symm
  exact e.hasSum_iff.mpr (hasSum_monomial_multigradedHilbertSeries K R G)
/-- Over a Hausdorff coefficient ring `R`, `multigradedHilbertSeries K R G` is the `tsum` of
`monomial d.1 1` over `{d // monomial d 1 ∉ G.edgeIdeal K}`. -/
theorem tsum_monomial_eq_multigradedHilbertSeries (K : Type*) [CommRing K] (R : Type*)
    [CommRing R] [TopologicalSpace R] [T2Space R] (G : SimpleGraph V) :
    (∑' d : {d : V →₀ ℕ // MvPolynomial.monomial d (1 : K) ∉ G.edgeIdeal K},
      MvPowerSeries.monomial d.1 (1 : R)) = multigradedHilbertSeries K R G :=
  (hasSum_monomial_multigradedHilbertSeries K R G).tsum_eq

/-- Multidegree-`d` homogeneous piece of `G.EdgeRing K`, defined as the image of
`Submodule.span K {MvPolynomial.monomial d 1}` in `MvPolynomial V K ⧸ G.edgeIdeal K`. -/
noncomputable def multidegreePiece (K : Type*) [CommRing K] (G : SimpleGraph V) (d : V →₀ ℕ) :
    Submodule K (G.EdgeRing K) :=
  Submodule.map (G.edgeRingMk K).toLinearMap (Submodule.span K {MvPolynomial.monomial d (1 : K)})
/-- Definitional expansion of `multidegreePiece`. -/
theorem multidegreePiece_def (K : Type*) [CommRing K] (G : SimpleGraph V) (d : V →₀ ℕ) :
    multidegreePiece K G d =
      Submodule.map (G.edgeRingMk K).toLinearMap
        (Submodule.span K {MvPolynomial.monomial d (1 : K)}) := by rfl
/-- `multidegreePiece K G d` is spanned over `K` by the quotient residue class of `monomial d 1`. -/
theorem multidegreePiece_eq_span_mk (K : Type*) [CommRing K] (G : SimpleGraph V) (d : V →₀ ℕ) :
    multidegreePiece K G d =
      Submodule.span K {G.edgeRingMk K (MvPolynomial.monomial d (1 : K))} := by
  rw [multidegreePiece_def, LinearMap.map_span, Set.image_singleton]; rfl
/-- Every multidegree piece `multidegreePiece K G d` is finitely generated as a `K`-module. -/
instance instModuleFiniteMultidegreePiece (K : Type*) [CommRing K] (G : SimpleGraph V)
    (d : V →₀ ℕ) : Module.Finite K (multidegreePiece K G d) := by
  rw [Module.Finite.iff_fg, multidegreePiece_eq_span_mk]; exact Submodule.fg_span_singleton _
/-- Over a field `K`, `Module.finrank K (multidegreePiece K G d)` is `1` when
`(d.support : Set V)` is an independent set of `G` and `0` otherwise. -/
theorem finrank_multidegreePiece (K : Type*) [Field K] (G : SimpleGraph V) (d : V →₀ ℕ) :
    Module.finrank K (multidegreePiece K G d) =
      by classical exact if G.IsIndepSet (d.support : Set V) then 1 else 0 := by
  classical rw [multidegreePiece_eq_span_mk]
  have hzero : G.edgeRingMk K (MvPolynomial.monomial d (1 : K)) = 0 ↔
      ¬ G.IsIndepSet (d.support : Set V) := by
    rw [edgeRingMk_def, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem,
      monomial_one_mem_edgeIdeal_iff]
  by_cases hind : G.IsIndepSet (d.support : Set V)
  · rw [ite_eq_left hind]; exact finrank_span_singleton (hzero.not.mpr (not_not.mpr hind))
  · rw [ite_eq_right hind, hzero.mpr hind, Submodule.span_zero_singleton]
    exact finrank_bot K (G.EdgeRing K)
/-- Multigraded vector-space dimension bridge: over a field `K`, the `d`-th coefficient of
`multigradedHilbertSeries K R G` equals `(Module.finrank K (multidegreePiece K G d) : R)`. -/
theorem coeff_multigradedHilbertSeries_eq_finrank_multidegreePiece (K : Type*) [Field K]
    (R : Type*) [CommRing R] (G : SimpleGraph V) (d : V →₀ ℕ) :
    MvPowerSeries.coeff d (multigradedHilbertSeries K R G) =
      (Module.finrank K (multidegreePiece K G d) : R) := by
  classical rw [coeff_multigradedHilbertSeries, finrank_multidegreePiece]; split_ifs <;> simp
end MultigradedHilbertSeries

section EdgeLcmAndInclusionExclusion
variable {V : Type*}
/-- Squarefree exponent vector `V →₀ ℕ` of a vertex pair `e : Sym2 V`, taking value `1` on
vertices incident to `e` and `0` elsewhere. -/
noncomputable def edgeExp (e : Sym2 V) : V →₀ ℕ :=
  let _ := Classical.decEq V; sqfExp e.toFinset
/-- Definitional expansion of `edgeExp`. -/
theorem edgeExp_def (e : Sym2 V) :
    edgeExp e = (let _ := Classical.decEq V; sqfExp e.toFinset) := by rfl
/-- Pointwise evaluation of `edgeExp e` at a vertex `v`. -/
theorem edgeExp_apply (e : Sym2 V) (v : V) :
    edgeExp e v = by classical exact if v ∈ e then 1 else 0 := by
  classical
  have heq : edgeExp e = sqfExp e.toFinset := by rw [edgeExp_def]
  rw [heq, sqfExp_apply]; simp only [Sym2.mem_toFinset]
/-- A vertex `v` belongs to `(edgeExp e).support` if and only if `v ∈ e`. -/
@[grind =]
theorem mem_support_edgeExp {e : Sym2 V} {v : V} :
    v ∈ (edgeExp e).support ↔ v ∈ e := by
  classical rw [Finsupp.mem_support_iff, edgeExp_apply]; split_ifs with hv <;> simp [hv]
/-- Every coordinate of `edgeExp e` is at most `1`. -/
theorem edgeExp_le_one (e : Sym2 V) (v : V) : edgeExp e v ≤ 1 := by
  classical rw [edgeExp_apply]; split_ifs <;> omega
/-- For distinct vertices `u ≠ v`, `edgeExp s(u, v) = Finsupp.single u 1 + Finsupp.single v 1`. -/
theorem edgeExp_mk_of_ne {u v : V} (hne : u ≠ v) :
    edgeExp s(u, v) = Finsupp.single u 1 + Finsupp.single v 1 := by
  classical
  ext w; rw [edgeExp_apply, Finsupp.add_apply, Finsupp.single_apply, Finsupp.single_apply]
  simp only [Sym2.mem_iff]
  rcases eq_or_ne w u with rfl | hwu
  · simp [hne.symm]
  · simp [hwu, hwu.symm, eq_comm]
/-- For an edge `G.Adj u v`, `monomial (edgeExp s(u, v)) 1` is `X u * X v`. -/
theorem monomial_edgeExp_of_adj (R : Type*) [CommSemiring R] {G : SimpleGraph V} {u v : V}
    (h : G.Adj u v) :
    MvPolynomial.monomial (edgeExp s(u, v)) (1 : R) = MvPolynomial.X u * MvPolynomial.X v := by
  rw [edgeExp_mk_of_ne h.ne, MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial,
    one_mul]
/-- Least-common-multiple exponent vector `F.sup (fun e ↦ edgeExp e.1)` of a finite set of edges
`F : Finset G.edgeSet`, equal to the squarefree indicator of vertices incident to `F`. -/
noncomputable def edgeLcmExp {G : SimpleGraph V} (F : Finset G.edgeSet) : V →₀ ℕ :=
  F.sup fun e ↦ edgeExp e.1
/-- Definitional expansion of `edgeLcmExp`. -/
theorem edgeLcmExp_def {G : SimpleGraph V} (F : Finset G.edgeSet) :
    edgeLcmExp F = F.sup fun e ↦ edgeExp e.1 := by rfl
/-- `edgeLcmExp` of the empty edge set is `0`. -/
@[simp]
theorem edgeLcmExp_empty {G : SimpleGraph V} :
    edgeLcmExp (∅ : Finset G.edgeSet) = 0 := Finset.sup_empty
/-- Pointwise evaluation of `edgeLcmExp F` at a vertex `v`. -/
theorem edgeLcmExp_apply {G : SimpleGraph V} (F : Finset G.edgeSet) (v : V) :
    edgeLcmExp F v = by classical exact if ∃ e ∈ F, v ∈ e.1 then 1 else 0 := by
  classical
  induction F using Finset.induction_on with
  | empty => simp
  | insert e₀ F he₀ ih =>
    rw [edgeLcmExp_def, Finset.sup_insert, ← edgeLcmExp_def, Finsupp.sup_apply, edgeExp_apply, ih]
    by_cases hv₀ : v ∈ e₀.1
    · have hex : ∃ e ∈ insert e₀ F, v ∈ e.1 := ⟨e₀, Finset.mem_insert_self e₀ F, hv₀⟩
      rw [ite_eq_left hv₀, ite_eq_left hex]; split_ifs <;> simp
    · rw [ite_eq_right hv₀, zero_sup]
      congr 1; exact propext ⟨fun ⟨e, he, hv⟩ ↦ ⟨e, Finset.mem_insert_of_mem he, hv⟩,
        fun ⟨e, he, hv⟩ ↦ ⟨e, (Finset.mem_insert.mp he).resolve_left (fun h ↦ hv₀ (h ▸ hv)), hv⟩⟩
/-- A vertex `v` belongs to `(edgeLcmExp F).support` iff `v` is incident to some edge `e ∈ F`. -/
@[grind =]
theorem mem_support_edgeLcmExp {G : SimpleGraph V} {F : Finset G.edgeSet} {v : V} :
    v ∈ (edgeLcmExp F).support ↔ ∃ e ∈ F, v ∈ e.1 := by
  classical rw [Finsupp.mem_support_iff, edgeLcmExp_apply]; split_ifs with h <;> simp [h]
/-- Every coordinate of `edgeLcmExp F` is at most `1`. -/
theorem edgeLcmExp_le_one {G : SimpleGraph V} (F : Finset G.edgeSet) (v : V) :
    edgeLcmExp F v ≤ 1 := by
  classical rw [edgeLcmExp_apply]; split_ifs <;> omega
/-- `edgeLcmExp F` equals the sum of `Finsupp.single v 1` over `(edgeLcmExp F).support`. -/
theorem sum_support_edgeLcmExp {G : SimpleGraph V} (F : Finset G.edgeSet) :
    (∑ v ∈ (edgeLcmExp F).support, Finsupp.single v 1) = edgeLcmExp F :=
  sqfExp_support_eq_of_le_one (edgeLcmExp_le_one F)
/-- `edgeLcmExp F = d` iff `d` is squarefree and `(edgeLcmExp F).support = d.support`. -/
theorem edgeLcmExp_eq_iff {G : SimpleGraph V} {F : Finset G.edgeSet} {d : V →₀ ℕ} :
    edgeLcmExp F = d ↔ (∀ v, d v ≤ 1) ∧ (edgeLcmExp F).support = d.support := by
  rw [← sqfExp_support_eq_of_le_one (edgeLcmExp_le_one F), sqfExp_eq_iff, support_sqfExp]
/-- `edgeLcmExp F ≤ d` iff every endpoint of every edge in `F` lies in `d.support`. -/
theorem edgeLcmExp_le_iff {G : SimpleGraph V} {F : Finset G.edgeSet} {d : V →₀ ℕ} :
    edgeLcmExp F ≤ d ↔ ∀ e ∈ F, ∀ v ∈ e.1, v ∈ d.support := by
  rw [← sqfExp_support_eq_of_le_one (edgeLcmExp_le_one F), sqfExp_le_iff]
  simp only [Finset.subset_iff, mem_support_edgeLcmExp]
  exact ⟨fun h e he v hv ↦ h ⟨e, he, hv⟩, fun h _ ⟨e, he, hv⟩ ↦ h e he _ hv⟩
/-- Finite set of edges of `G` with both endpoints in `s : Finset V`. -/
noncomputable def inducedEdgeFinset (G : SimpleGraph V) (s : Finset V) : Finset G.edgeSet :=
  by classical exact s.sym2.preimage Subtype.val Subtype.coe_injective.injOn
/-- Definitional expansion of `inducedEdgeFinset`. -/
theorem inducedEdgeFinset_def (G : SimpleGraph V) (s : Finset V) :
    inducedEdgeFinset G s =
      by classical exact s.sym2.preimage Subtype.val Subtype.coe_injective.injOn := by rfl
/-- An edge `e : G.edgeSet` belongs to `inducedEdgeFinset G s` iff both endpoints lie in `s`. -/
@[simp, grind =]
theorem mem_inducedEdgeFinset_iff {G : SimpleGraph V} {s : Finset V} {e : G.edgeSet} :
    e ∈ inducedEdgeFinset G s ↔ ∀ v ∈ e.1, v ∈ s := by
  classical simp [inducedEdgeFinset_def, Finset.mem_sym2_iff]
/-- `(edgeLcmExp F).support ⊆ s` iff `F` belongs to `(inducedEdgeFinset G s).powerset`. -/
theorem support_edgeLcmExp_subset_iff {G : SimpleGraph V} {F : Finset G.edgeSet} {s : Finset V} :
    (edgeLcmExp F).support ⊆ s ↔ F ∈ (inducedEdgeFinset G s).powerset := by
  simp only [Finset.mem_powerset, Finset.subset_iff, mem_support_edgeLcmExp,
    mem_inducedEdgeFinset_iff]
  exact ⟨fun h e he v hv ↦ h ⟨e, he, hv⟩, fun h _ ⟨e, he, hv⟩ ↦ h he _ hv⟩
/-- `edgeLcmExp F ≤ d` iff `F ∈ (inducedEdgeFinset G d.support).powerset`. -/
theorem edgeLcmExp_le_iff_mem_powerset {G : SimpleGraph V} {F : Finset G.edgeSet} {d : V →₀ ℕ} :
    edgeLcmExp F ≤ d ↔ F ∈ (inducedEdgeFinset G d.support).powerset := by
  rw [Finset.mem_powerset, Finset.subset_iff, edgeLcmExp_le_iff]
  exact forall₂_congr fun _ _ ↦ mem_inducedEdgeFinset_iff.symm
/-- `inducedEdgeFinset G s` is empty iff `(s : Set V)` is an independent set of `G`. -/
theorem inducedEdgeFinset_eq_empty_iff_isIndepSet {G : SimpleGraph V} {s : Finset V} :
    inducedEdgeFinset G s = ∅ ↔ G.IsIndepSet (s : Set V) := by
  rw [Finset.eq_empty_iff_forall_notMem, isIndepSet_iff]
  refine ⟨fun h u hu w hw _ hadj ↦ ?_, fun h e he ↦ ?_⟩
  · refine h ⟨s(u, w), hadj⟩ (mem_inducedEdgeFinset_iff.mpr fun v hv ↦ ?_)
    rcases Sym2.mem_iff.mp hv with rfl | rfl <;> assumption
  · have hv := mem_inducedEdgeFinset_iff.mp he; obtain ⟨e_val, he_mem⟩ := e
    induction e_val using Sym2.ind with | _ u w =>
      have hadj : G.Adj u w := he_mem
      exact h (hv u (Sym2.mem_mk_left u w)) (hv w (Sym2.mem_mk_right u w)) hadj.ne hadj
/-- The alternating powerset sum over `inducedEdgeFinset G s` equals `1` if `(s : Set V)` is an
independent set of `G` and `0` otherwise. -/
theorem sum_powerset_inducedEdgeFinset {R : Type*} [CommRing R] (G : SimpleGraph V)
    (s : Finset V) :
    ∑ F ∈ (inducedEdgeFinset G s).powerset, (-1 : R) ^ F.card =
      by classical exact if G.IsIndepSet (s : Set V) then 1 else 0 := by
  classical
  rw [sum_powerset_neg_one_pow_card]; simp only [inducedEdgeFinset_eq_empty_iff_isIndepSet]
/-- Inclusion-exclusion `HasSum` formula for `multigradedHilbertSeries K R G` in
`MvPowerSeries.WithPiTopology` over finite edge subsets `F : Finset G.edgeSet`. -/
theorem hasSum_inclusionExclusion_multigradedHilbertSeries (K : Type*) [CommRing K] [Nontrivial K]
    (R : Type*) [CommRing R] [TopologicalSpace R] (G : SimpleGraph V) :
    HasSum
      (fun F : Finset G.edgeSet ↦
        (-1 : R) ^ F.card •
          (MvPowerSeries.monomial (edgeLcmExp F) (1 : R) * allMonomialsSeries V R))
      (multigradedHilbertSeries K R G) := by
  classical
  rw [MvPowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff]
  intro d; rw [coeff_multigradedHilbertSeries, ← sum_powerset_inducedEdgeFinset]
  have hvanish : ∀ F ∉ (inducedEdgeFinset G d.support).powerset,
      MvPowerSeries.coeff d ((-1 : R) ^ F.card •
        (MvPowerSeries.monomial (edgeLcmExp F) (1 : R) * allMonomialsSeries V R)) = 0 :=
    fun F hF ↦ by
      rw [MvPowerSeries.coeff_smul, MvPowerSeries.coeff_monomial_mul,
        ite_eq_right (mt edgeLcmExp_le_iff_mem_powerset.mp hF), mul_zero]
  have hval :
      ∑ F ∈ (inducedEdgeFinset G d.support).powerset,
        MvPowerSeries.coeff d ((-1 : R) ^ F.card •
          (MvPowerSeries.monomial (edgeLcmExp F) (1 : R) * allMonomialsSeries V R)) =
      ∑ F ∈ (inducedEdgeFinset G d.support).powerset, (-1 : R) ^ F.card :=
    Finset.sum_congr rfl fun F hF ↦ by
      rw [MvPowerSeries.coeff_smul, MvPowerSeries.coeff_monomial_mul,
        ite_eq_left (edgeLcmExp_le_iff_mem_powerset.mpr hF), one_mul,
        coeff_allMonomialsSeries, mul_one]
  rw [← hval]; exact hasSum_sum_of_ne_finset_zero hvanish
/-- Over a Hausdorff coefficient ring `R`, the `tsum` over `F : Finset G.edgeSet` of
`(-1) ^ F.card • (monomial (edgeLcmExp F) 1 * allMonomialsSeries V R)` equals
`multigradedHilbertSeries K R G`. -/
theorem tsum_inclusionExclusion_eq_multigradedHilbertSeries (K : Type*) [CommRing K]
    [Nontrivial K] (R : Type*) [CommRing R] [TopologicalSpace R] [T2Space R] (G : SimpleGraph V) :
    (∑' F : Finset G.edgeSet,
      (-1 : R) ^ F.card •
        (MvPowerSeries.monomial (edgeLcmExp F) (1 : R) * allMonomialsSeries V R)) =
      multigradedHilbertSeries K R G :=
  (hasSum_inclusionExclusion_multigradedHilbertSeries K R G).tsum_eq
end EdgeLcmAndInclusionExclusion

end Papers.arxiv_2201_02481

end
