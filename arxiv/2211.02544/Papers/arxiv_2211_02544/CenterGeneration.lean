module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph Ben Geloun, Sanjaye Ramgoolam,
   "Kronecker coefficients from algebras of bi-partite ribbon graphs", arXiv:2211.02544 (v1),
   https://arxiv.org/abs/2211.02544, DOI: https://doi.org/10.1140/epjs/s11734-023-00850-4.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_02544.CenterOperators
public import TauCeti.RepresentationTheory.CharacterTable.CentralCharacter
public import TauCeti.RepresentationTheory.Symmetric.ClassSize
public import TauCeti.RepresentationTheory.Symmetric.Specht.AbsoluteIrreducibility
public import TauCeti.RepresentationTheory.Symmetric.Specht.Character
public import TauCeti.RepresentationTheory.Symmetric.Specht.Complex
public import TauCeti.RepresentationTheory.Symmetric.Specht.Module
public import TauCeti.RingTheory.Semisimple.CentralCharacter

import PaperLib.RepresentationTheory.SymmetricGroup.Immanant
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import TauCeti.GroupTheory.Perm.Partition
import TauCeti.RepresentationTheory.Simple.Basic

/-!
# Normalized Central Characters and Single-Cycle Generation of $\mathcal{Z}(\mathbb{Q}[S_n])$

This module formalizes the integrality of normalized central characters
$\chi_R(T_p) / d(R) \in \mathbb{Z}$ and the algebraic generation of
$\mathcal{Z}(\mathbb{Q}[S_n])$ by single-cycle sums $T_k$ for $2 \le k \le k_*(n)$
(`arXiv:2211.02544v1`, Section 3.3, Proposition 2).

## Main declarations

* `Papers.arxiv_2211_02544.spechtRatCentralChar`, `asAlgebraHom_spechtModule_center`,
  `isIntegral_spechtRatCentralChar_classSumCenter`: rational Specht central character
  $\omega_R : \mathcal{Z}(\mathbb{Q}[S_n]) \to \mathbb{Q}$ and integrality of $\omega_R(T_p)$.
* `normCentralChar`, `normCentralChar_mul_finrank`, `normCentralChar_eq_sum_div`,
  `normSingleCycleChar`: the integer-valued normalized central characters
  $\chi_R(T_p) / d(R) \in \mathbb{Z}$.
* `singleCycleGenSubalgebra`, `singleCycleGenSubalgebra_top`, `kStar`, `kStar_le`, `two_le_kStar`,
  `singleCycleGenSubalgebra_eq_top_of_kStar_le`, `partition_eq_of_normSingleCycleChar_eq`,
  `partitionTriple_eq_of_normSingleCycleChar_eq`: generation of $\mathcal{Z}(\mathbb{Q}[S_n])$
  by single-cycle sums up to $k_*(n)$ and separation of partition triples by their $T_k^{(i)}$
  eigenvalues (Proposition 2).
-/

public section

namespace Papers.arxiv_2211_02544

open TauCeti

noncomputable section

/-! ### 5. Integrality of normalized central characters $\chi_R(T_p) / d(R) \in \mathbb{Z}$ -/

/-- The rational central character $\omega_R : \mathcal{Z}(\mathbb{Q}[S_n]) \to \mathbb{Q}$ of the
rational Specht module $S^R$. -/
def spechtRatCentralChar {n : ℕ} (R : n.Partition) :
    Subalgebra.center ℚ (MonoidAlgebra ℚ (Equiv.Perm (Fin n))) →ₐ[ℚ] ℚ :=
  (TauCeti.spechtModuleEndAlgEquiv R).toAlgHom.comp
    (TauCeti.centerToEnd ℚ (MonoidAlgebra ℚ (Equiv.Perm (Fin n)))
      (_root_.Representation.asModule (TauCeti.spechtModule (R := ℚ) R).ρ))

theorem spechtRatCentralChar_def {n : ℕ} (R : n.Partition) :
    spechtRatCentralChar R =
      (TauCeti.spechtModuleEndAlgEquiv R).toAlgHom.comp
        (TauCeti.centerToEnd ℚ (MonoidAlgebra ℚ (Equiv.Perm (Fin n)))
          (_root_.Representation.asModule (TauCeti.spechtModule (R := ℚ) R).ρ)) := by rfl

theorem asAlgebraHom_spechtModule_center {n : ℕ} (R : n.Partition)
    (z : Subalgebra.center ℚ (MonoidAlgebra ℚ (Equiv.Perm (Fin n)))) :
    _root_.Representation.asAlgebraHom (TauCeti.spechtModule (R := ℚ) R).ρ
        (z : MonoidAlgebra ℚ (Equiv.Perm (Fin n))) =
      spechtRatCentralChar R z • LinearMap.id := by
  apply LinearMap.ext; intro v
  let e := _root_.Representation.asModuleEquiv (TauCeti.spechtModule (R := ℚ) R).ρ
  have hEnd :
      TauCeti.centerToEnd ℚ (MonoidAlgebra ℚ (Equiv.Perm (Fin n)))
          (_root_.Representation.asModule (TauCeti.spechtModule (R := ℚ) R).ρ) z =
        algebraMap ℚ _ (spechtRatCentralChar R z) := by
    rw [spechtRatCentralChar_def, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom]
    have hcomm := (TauCeti.spechtModuleEndAlgEquiv R).symm.commutes
      ((TauCeti.spechtModuleEndAlgEquiv R)
        (TauCeti.centerToEnd ℚ (MonoidAlgebra ℚ (Equiv.Perm (Fin n)))
          (_root_.Representation.asModule (TauCeti.spechtModule (R := ℚ) R).ρ) z))
    simp only [Algebra.algebraMap_self, RingHom.id_apply, AlgEquiv.symm_apply_apply] at hcomm
    exact hcomm
  have hm := congrArg (fun f : Module.End _ _ ↦ f (e.symm v)) hEnd
  rw [TauCeti.centerToEnd_apply, Module.algebraMap_end_apply] at hm
  have hv := congrArg e hm
  rwa [_root_.Representation.asModuleEquiv_map_smul, map_smul,
    LinearEquiv.apply_symm_apply] at hv

private theorem spechtRatCentralChar_classSumCenter_mul_finrank {n : ℕ} (R p : n.Partition) :
    spechtRatCentralChar R (TauCeti.classSumCenter (TauCeti.partitionEquivConjClasses n p)) *
        (Module.finrank ℚ (TauCeti.spechtModule (R := ℚ) R) : ℚ) =
      ((n.factorial / TauCeti.zPart p : ℕ) : ℚ) * (TauCeti.spechtCharValue R p : ℚ) := by
  let C := TauCeti.partitionEquivConjClasses n p
  obtain ⟨σ, hσ⟩ := C.exists_rep
  have htr1 :
      LinearMap.trace ℚ (TauCeti.spechtModule (R := ℚ) R)
          (_root_.Representation.asAlgebraHom (TauCeti.spechtModule (R := ℚ) R).ρ
            (TauCeti.classSum ℚ C)) =
        spechtRatCentralChar R (TauCeti.classSumCenter C) *
          (Module.finrank ℚ (TauCeti.spechtModule (R := ℚ) R) : ℚ) := by
    rw [← TauCeti.classSumCenter_coe (k := ℚ) C, asAlgebraHom_spechtModule_center, map_smul,
      LinearMap.trace_id, smul_eq_mul]
  have htr2 := TauCeti.Representation.trace_asAlgebraHom_classSum
    (TauCeti.spechtModule (R := ℚ) R).ρ hσ
  change LinearMap.trace ℚ (TauCeti.spechtModule (R := ℚ) R)
      (_root_.Representation.asAlgebraHom (TauCeti.spechtModule (R := ℚ) R).ρ
        (TauCeti.classSum ℚ C)) =
      (Nat.card C.carrier : ℚ) * (TauCeti.spechtModule (R := ℚ) R).character σ at htr2
  rw [htr1] at htr2
  rw [htr2, TauCeti.card_carrier_partitionEquivConjClasses, ← TauCeti.spechtChar_cast,
    TauCeti.spechtCharValue_eq_spechtChar R p hσ]

private theorem complexCast_spechtRatCentralChar_classSumCenter {n : ℕ} (R p : n.Partition)
    [_root_.Representation.IsIrreducible (TauCeti.spechtModuleℂ R).ρ] :
    ((spechtRatCentralChar R
        (TauCeti.classSumCenter (TauCeti.partitionEquivConjClasses n p)) : ℚ) : ℂ) =
      TauCeti.Representation.centralCharacter (TauCeti.spechtModuleℂ R).ρ
        (TauCeti.classSumCenter (TauCeti.partitionEquivConjClasses n p)) := by
  let C := TauCeti.partitionEquivConjClasses n p
  obtain ⟨σ, hσ⟩ := C.exists_rep
  have hdeg : _root_.Representation.character (TauCeti.spechtModuleℂ R).ρ 1 ≠ 0 := by
    change (TauCeti.spechtModuleℂ R).character 1 ≠ 0
    rw [TauCeti.character_spechtModuleℂ_intCast, TauCeti.spechtChar_one]
    exact Nat.cast_ne_zero.mpr (TauCeti.finrank_spechtModule_pos R).ne'
  rw [TauCeti.Representation.centralCharacter_classSumCenter (TauCeti.spechtModuleℂ R).ρ hσ hdeg]
  have hchar1 : _root_.Representation.character (TauCeti.spechtModuleℂ R).ρ 1 =
      (Module.finrank ℚ (TauCeti.spechtModule (R := ℚ) R) : ℂ) := by
    change (TauCeti.spechtModuleℂ R).character 1 = _
    rw [TauCeti.character_spechtModuleℂ_intCast, TauCeti.spechtChar_one]; simp
  have hchars : _root_.Representation.character (TauCeti.spechtModuleℂ R).ρ σ =
      (TauCeti.spechtCharValue R p : ℂ) := by
    change (TauCeti.spechtModuleℂ R).character σ = _
    rw [TauCeti.character_spechtModuleℂ_intCast, TauCeti.spechtCharValue_eq_spechtChar R p hσ]
  rw [hchar1, hchars, TauCeti.card_carrier_partitionEquivConjClasses]
  have hrat := congrArg (Rat.cast (K := ℂ)) (spechtRatCentralChar_classSumCenter_mul_finrank R p)
  push_cast at hrat
  exact eq_div_of_mul_eq (Nat.cast_ne_zero.mpr (TauCeti.finrank_spechtModule_pos R).ne') hrat

theorem isIntegral_spechtRatCentralChar_classSumCenter {n : ℕ} (R p : n.Partition) :
    IsIntegral ℤ
      (spechtRatCentralChar R
        (TauCeti.classSumCenter (TauCeti.partitionEquivConjClasses n p))) := by
  have := FDRep.isIrreducible_of_simple (TauCeti.spechtModuleℂ R)
  have hintℂ := TauCeti.Representation.isIntegral_centralCharacter_classSumCenter
    (TauCeti.spechtModuleℂ R).ρ (TauCeti.partitionEquivConjClasses n p)
  rw [← complexCast_spechtRatCentralChar_classSumCenter R p] at hintℂ
  exact (isIntegral_algebraMap_iff (A := ℚ) (B := ℂ)).mp hintℂ

/-- The normalized central character $\chi_R(T_p) / d(R) \in \mathbb{Z}$ as an integer
(`eq. chiint`), extracted via integrality of the central character and `IsIntegrallyClosed ℤ`. -/
def normCentralChar {n : ℕ} (R p : n.Partition) : ℤ :=
  Classical.choose
    (IsIntegrallyClosed.isIntegral_iff.mp (isIntegral_spechtRatCentralChar_classSumCenter R p))

theorem ratCast_normCentralChar {n : ℕ} (R p : n.Partition) :
    (normCentralChar R p : ℚ) =
      spechtRatCentralChar R (TauCeti.classSumCenter (TauCeti.partitionEquivConjClasses n p)) :=
  Classical.choose_spec
    (IsIntegrallyClosed.isIntegral_iff.mp (isIntegral_spechtRatCentralChar_classSumCenter R p))

theorem complexCast_normCentralChar {n : ℕ} (R p : n.Partition)
    [_root_.Representation.IsIrreducible (TauCeti.spechtModuleℂ R).ρ] :
    (normCentralChar R p : ℂ) =
      TauCeti.Representation.centralCharacter (TauCeti.spechtModuleℂ R).ρ
        (TauCeti.classSumCenter (TauCeti.partitionEquivConjClasses n p)) := by
  rw [← Rat.cast_intCast, ratCast_normCentralChar, complexCast_spechtRatCentralChar_classSumCenter]

theorem normCentralChar_mul_finrank {n : ℕ} (R p : n.Partition) :
    normCentralChar R p * (Module.finrank ℚ (TauCeti.spechtModule (R := ℚ) R) : ℤ) =
      ((n.factorial / TauCeti.zPart p : ℕ) : ℤ) * TauCeti.spechtCharValue R p := by
  apply Int.cast_injective (α := ℚ); push_cast
  rw [ratCast_normCentralChar]; exact spechtRatCentralChar_classSumCenter_mul_finrank R p

theorem normCentralChar_eq_sum_div {n : ℕ} (R p : n.Partition) :
    (normCentralChar R p : ℂ) =
      (∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) ↦
          ConjClasses.mk σ = TauCeti.partitionEquivConjClasses n p),
        (TauCeti.spechtChar R σ : ℂ)) /
        (Module.finrank ℚ (TauCeti.spechtModule (R := ℚ) R) : ℂ) := by
  let C := TauCeti.partitionEquivConjClasses n p
  have hsum :
      (∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) ↦ ConjClasses.mk σ = C),
          (TauCeti.spechtChar R σ : ℂ)) =
        ((n.factorial / TauCeti.zPart p : ℕ) : ℂ) * (TauCeti.spechtCharValue R p : ℂ) := by
    have hcongr :
        (∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) ↦ ConjClasses.mk σ = C),
            (TauCeti.spechtChar R σ : ℂ)) =
          ∑ _σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) ↦ ConjClasses.mk σ = C),
            (TauCeti.spechtCharValue R p : ℂ) :=
      Finset.sum_congr rfl fun σ hσ ↦ by
        rw [TauCeti.spechtCharValue_eq_spechtChar R p (Finset.mem_filter.mp hσ).2]
    have hcard :
        (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) ↦ ConjClasses.mk σ = C)).card =
          Nat.card C.carrier := by
      rw [Nat.card_eq_fintype_card, Fintype.card_of_subtype
        (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) ↦ ConjClasses.mk σ = C))]
      intro σ
      rw [Finset.mem_filter, and_iff_right (Finset.mem_univ _), ConjClasses.mem_carrier_iff_mk_eq,
        eq_comm]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul, hcard,
      TauCeti.card_carrier_partitionEquivConjClasses]
  rw [hsum]
  have hmul := congrArg (Int.cast (R := ℂ)) (normCentralChar_mul_finrank R p)
  push_cast at hmul
  exact eq_div_of_mul_eq (Nat.cast_ne_zero.mpr (TauCeti.finrank_spechtModule_pos R).ne') hmul

/-- The normalized central character $\chi_R(T_k) / d(R) \in \mathbb{Z}$ on a single-cycle
class sum (`1 ≤ k ≤ n`). -/
def normSingleCycleChar {n : ℕ} (R : n.Partition) (k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n) : ℤ :=
  normCentralChar R (singleCyclePartition n k hk hkn)

theorem normSingleCycleChar_def {n : ℕ} (R : n.Partition) (k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n) :
    normSingleCycleChar R k hk hkn =
      normCentralChar R (singleCyclePartition n k hk hkn) := by
  rfl

theorem ratCast_normSingleCycleChar {n : ℕ} (R : n.Partition) (k : ℕ) (hk : 1 ≤ k)
    (hkn : k ≤ n) :
    (normSingleCycleChar R k hk hkn : ℚ) =
      spechtRatCentralChar R (singleCycleCenter ℚ n k hk hkn) := by
  rw [normSingleCycleChar_def, ratCast_normCentralChar, singleCycleCenter_def, singleCycleClass_def]

@[simp]
theorem normSingleCycleChar_one {n : ℕ} (R : n.Partition) (hk : 1 ≤ 1) (h1n : 1 ≤ n) :
    normSingleCycleChar R 1 hk h1n = 1 := by
  apply Int.cast_injective (α := ℚ)
  rw [ratCast_normSingleCycleChar, singleCycleCenter_one, map_one, Int.cast_one]

/-! ### 6. Single-cycle generation of $\mathcal{Z}(\mathbb{Q}[S_n])$ and $k_*(n)$ -/

/-- The subalgebra of $\mathcal{Z}(\mathbb{Q}[S_n])$ generated by single-cycle sums $T_k$
for `2 ≤ k ≤ min n K`. -/
def singleCycleGenSubalgebra (n K : ℕ) :
    Subalgebra ℚ (Subalgebra.center ℚ (MonoidAlgebra ℚ (Equiv.Perm (Fin n)))) :=
  Algebra.adjoin ℚ
    { z | ∃ (k : ℕ) (hk : 2 ≤ k) (hkn : k ≤ n),
        k ≤ K ∧ z = singleCycleCenter ℚ n k (by omega) hkn }

theorem singleCycleGenSubalgebra_def (n K : ℕ) :
    singleCycleGenSubalgebra n K =
      Algebra.adjoin ℚ
        { z | ∃ (k : ℕ) (hk : 2 ≤ k) (hkn : k ≤ n),
            k ≤ K ∧ z = singleCycleCenter ℚ n k (by omega) hkn } := by rfl

private def nonFixedWeight {n : ℕ} (μ : n.Partition) : ℕ :=
  (μ.parts.filter (fun m : ℕ ↦ 2 ≤ m)).sum

private lemma nonFixedWeight_eq_support_card {n : ℕ} {μ : n.Partition}
    {σ : Equiv.Perm (Fin n)} (hσ : ConjClasses.mk σ = TauCeti.partitionEquivConjClasses n μ) :
    σ.support.card = nonFixedWeight μ := by
  have hparts : σ.partition.parts = μ.parts := by
    rw [← TauCeti.parts_partitionEquivConjClasses_symm_mk n σ, hσ, Equiv.symm_apply_apply]
  rw [← Equiv.Perm.sum_cycleType, ← Equiv.Perm.filter_fullCycleType_eq_cycleType,
    Equiv.Perm.fullCycleType_def, hparts, nonFixedWeight]

private lemma partition_eq_of_filter_two_le_eq {n : ℕ} {μ ν : n.Partition}
    (h : μ.parts.filter (fun m : ℕ ↦ 2 ≤ m) = ν.parts.filter (fun m : ℕ ↦ 2 ≤ m)) :
    μ = ν := by
  apply Nat.Partition.ext; apply Nat.Partition.parts_eq_of_count_succ; intro k
  by_cases hk : k = 0
  · subst hk
    have hsplit (p : n.Partition) :
        (p.parts.filter (fun m : ℕ ↦ 2 ≤ m)).sum + p.parts.count 1 = n := by
      have hpart := Multiset.filter_add_not (fun m : ℕ ↦ 2 ≤ m) p.parts
      have hones : p.parts.filter (fun m : ℕ ↦ ¬ 2 ≤ m) =
          Multiset.replicate (p.parts.count 1) 1 := by
        have hle : ∀ a ∈ p.parts.filter (fun m : ℕ ↦ ¬ 2 ≤ m), a = 1 := fun a ha ↦ by
          have := p.parts_pos (Multiset.mem_filter.mp ha).1
          have := (Multiset.mem_filter.mp ha).2; omega
        have hc := congrArg (Multiset.count 1) (Multiset.eq_replicate_card.mpr hle)
        rw [Multiset.count_filter_of_pos (by omega), Multiset.count_replicate_self] at hc
        exact hc ▸ Multiset.eq_replicate_card.mpr hle
      have hsum := congrArg Multiset.sum hpart
      rwa [Multiset.sum_add, p.parts_sum, hones, Multiset.sum_replicate, smul_eq_mul,
        mul_one] at hsum
    have hμ := hsplit μ; have hν := hsplit ν; rw [h] at hμ; rw [zero_add]; omega
  · have hk2 : 2 ≤ k + 1 := by omega
    have hcnt := congrArg (Multiset.count (k + 1)) h
    simpa [Multiset.count_filter_of_pos hk2] using hcnt

private lemma partition_parts_eq_of_filter_two_le_eq {m n : ℕ} (hmn : m = n)
    {μ : m.Partition} {ν : n.Partition}
    (h : μ.parts.filter (fun a : ℕ ↦ 2 ≤ a) = ν.parts.filter (fun a : ℕ ↦ 2 ≤ a)) :
    μ.parts = ν.parts := by
  subst hmn; exact congrArg Nat.Partition.parts (partition_eq_of_filter_two_le_eq h)

private lemma cycleFactorsFinset_mem_of_disjoint_isCycle {n : ℕ}
    {τ σ : Equiv.Perm (Fin n)} (hd : τ.Disjoint σ) (hσ : σ.IsCycle) :
    σ ∈ (τ * σ).cycleFactorsFinset := by
  rw [hd.cycleFactorsFinset_mul_eq_union, Finset.mem_union]
  exact Or.inr (hσ.cycleFactorsFinset_eq_singleton ▸ Finset.mem_singleton_self σ)

private lemma classSum_mul_coeff_eq_count {n : ℕ}
    (C₁ C₂ : ConjClasses (Equiv.Perm (Fin n))) (π : Equiv.Perm (Fin n)) :
    (TauCeti.classSum ℚ C₁ * TauCeti.classSum ℚ C₂).coeff π =
      ((Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦
        ConjClasses.mk σ = C₁ ∧ ConjClasses.mk (π * σ⁻¹) = C₂).card : ℚ) := by
  rw [TauCeti.classSum_eq_sum, TauCeti.classSum_eq_sum, Finset.sum_mul]
  simp_rw [Finset.mul_sum, MonoidAlgebra.of_apply, MonoidAlgebra.single_mul_single, one_mul]
  simp only [MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, MonoidAlgebra.coeff_single,
    Finsupp.single_apply]
  have hrewrite : ∀ x : C₁.carrier,
      (∑ y : C₂.carrier,
          if (x : Equiv.Perm (Fin n)) * (y : Equiv.Perm (Fin n)) = π then (1 : ℚ) else 0) =
        if ConjClasses.mk ((x : Equiv.Perm (Fin n))⁻¹ * π) = C₂ then 1 else 0 := by
    intro x
    by_cases hy : ConjClasses.mk ((x : Equiv.Perm (Fin n))⁻¹ * π) = C₂
    · rw [ite_eq_left_iff.mpr (fun hnot ↦ (hnot hy).elim)]
      let y₀ : C₂.carrier :=
        ⟨(x : Equiv.Perm (Fin n))⁻¹ * π, ConjClasses.mem_carrier_iff_mk_eq.mpr hy⟩
      rw [Finset.sum_eq_single y₀]
      · simp [y₀]
      · intro y _ hy0
        exact ite_eq_right_iff.mpr fun hxy ↦
          (hy0 (Subtype.ext (eq_inv_mul_iff_mul_eq.mpr hxy))).elim
      · intro hnot; exact (hnot (Finset.mem_univ y₀)).elim
    · rw [ite_eq_right_iff.mpr (fun h ↦ (hy h).elim)]
      refine Finset.sum_eq_zero fun y _ ↦ ite_eq_right_iff.mpr fun hxy ↦ (hy ?_).elim
      rw [← hxy, inv_mul_cancel_left]; exact ConjClasses.mem_carrier_iff_mk_eq.mp y.property
  simp_rw [hrewrite]
  have hbij :
      (∑ x : C₁.carrier,
          if ConjClasses.mk ((x : Equiv.Perm (Fin n))⁻¹ * π) = C₂ then (1 : ℚ) else 0) =
        ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) ↦ ConjClasses.mk σ = C₁),
          if ConjClasses.mk (π * σ⁻¹) = C₂ then (1 : ℚ) else 0 := by
    refine Finset.sum_bij (fun x _ ↦ (x : Equiv.Perm (Fin n)))
      (fun x _ ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, ConjClasses.mem_carrier_iff_mk_eq.mp x.property⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun σ hσ ↦ ⟨⟨σ, ConjClasses.mem_carrier_iff_mk_eq.mpr (Finset.mem_filter.mp hσ).2⟩,
        Finset.mem_univ _, rfl⟩)
      fun x _ ↦ ?_
    have hconj : ConjClasses.mk ((x : Equiv.Perm (Fin n))⁻¹ * π) =
        ConjClasses.mk (π * (x : Equiv.Perm (Fin n))⁻¹) :=
      ConjClasses.mk_eq_mk_iff_isConj.mpr
        (isConj_iff.mpr ⟨(x : Equiv.Perm (Fin n)), by group⟩)
    rw [hconj]
  rw [hbij, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.filter_filter]

private lemma filter_erase_of_pos {α : Type*} [DecidableEq α] (p : α → Prop) [DecidablePred p]
    {s : Multiset α} {a : α} (ha : a ∈ s) (hpa : p a) :
    (s.erase a).filter p = (s.filter p).erase a := by
  have h1 : (a ::ₘ s.erase a).filter p = s.filter p := by rw [Multiset.cons_erase ha]
  rw [Multiset.filter_cons, ite_eq_left_iff.mpr (fun hnot ↦ (hnot hpa).elim)] at h1
  rw [← h1, Multiset.singleton_add, Multiset.erase_cons_head]

private lemma classSum_mul_singleCycle_peel {n k : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n)
    (μ ν : n.Partition) (hν : ν.parts = μ.parts.erase k + Multiset.replicate k 1)
    (hkmem : k ∈ μ.parts) (ρ : n.Partition) (π : Equiv.Perm (Fin n))
    (hπ : ConjClasses.mk π = TauCeti.partitionEquivConjClasses n ρ) :
    (nonFixedWeight ρ > nonFixedWeight μ →
      ((singleCycleCenter ℚ n k (by omega) hkn *
        TauCeti.classSumCenter (TauCeti.partitionEquivConjClasses n ν) : Subalgebra.center ℚ _) :
        MonoidAlgebra ℚ (Equiv.Perm (Fin n))).coeff π = 0) ∧
    (nonFixedWeight ρ = nonFixedWeight μ → ρ ≠ μ →
      ((singleCycleCenter ℚ n k (by omega) hkn *
        TauCeti.classSumCenter (TauCeti.partitionEquivConjClasses n ν) : Subalgebra.center ℚ _) :
        MonoidAlgebra ℚ (Equiv.Perm (Fin n))).coeff π = 0) ∧
    (ρ = μ →
      ((singleCycleCenter ℚ n k (by omega) hkn *
        TauCeti.classSumCenter (TauCeti.partitionEquivConjClasses n ν) : Subalgebra.center ℚ _) :
        MonoidAlgebra ℚ (Equiv.Perm (Fin n))).coeff π = (μ.parts.count k : ℚ)) := by
  have hcoe :
      ((singleCycleCenter ℚ n k (by omega) hkn *
          TauCeti.classSumCenter (TauCeti.partitionEquivConjClasses n ν) : Subalgebra.center ℚ _) :
          MonoidAlgebra ℚ (Equiv.Perm (Fin n))) =
        TauCeti.classSum ℚ (singleCycleClass n k (by omega) hkn) *
          TauCeti.classSum ℚ (TauCeti.partitionEquivConjClasses n ν) := by
    rw [Subalgebra.coe_mul, singleCycleCenter_coe, singleCycleSum_def, TauCeti.classSumCenter_coe]
  rw [hcoe, classSum_mul_coeff_eq_count]
  have hrep : (Multiset.replicate k 1).filter (fun m : ℕ ↦ 2 ≤ m) = 0 :=
    Multiset.filter_eq_nil.mpr fun a ha ↦ by rw [Multiset.eq_of_mem_replicate ha]; omega
  have hνfilt : ν.parts.filter (fun m : ℕ ↦ 2 ≤ m) =
      (μ.parts.filter (fun m : ℕ ↦ 2 ≤ m)).erase k := by
    rw [hν, Multiset.filter_add, hrep, add_zero, filter_erase_of_pos _ hkmem hk]
  have hwν : nonFixedWeight ν + k = nonFixedWeight μ := by
    rw [nonFixedWeight, hνfilt, nonFixedWeight]
    have hkfilt : k ∈ μ.parts.filter (fun m : ℕ ↦ 2 ≤ m) := Multiset.mem_filter.mpr ⟨hkmem, hk⟩
    have hsum := congrArg Multiset.sum (Multiset.cons_erase hkfilt)
    rw [Multiset.sum_cons] at hsum; omega
  have hbound : ∀ σ : Equiv.Perm (Fin n),
      ConjClasses.mk σ = singleCycleClass n k (by omega) hkn →
      ConjClasses.mk (π * σ⁻¹) = TauCeti.partitionEquivConjClasses n ν →
      nonFixedWeight ρ ≤ nonFixedWeight μ ∧
        (nonFixedWeight ρ = nonFixedWeight μ →
          (π * σ⁻¹).Disjoint σ ∧ σ ∈ π.cycleFactorsFinset) := by
    intro σ hσ hτ
    have hσc := (mk_eq_singleCycleClass_iff hk hkn).mp hσ
    have hτw := nonFixedWeight_eq_support_card hτ
    have hπw := nonFixedWeight_eq_support_card hπ
    have hmul_eq : (π * σ⁻¹) * σ = π := inv_mul_cancel_right π σ
    have hsupp_sub : π.support ⊆ (π * σ⁻¹).support ∪ σ.support := by
      intro x hx
      rw [Finset.mem_union, Equiv.Perm.mem_support, Equiv.Perm.mem_support]
      by_contra hnot; push Not at hnot
      apply Equiv.Perm.mem_support.mp hx
      calc π x = ((π * σ⁻¹) * σ) x := by rw [hmul_eq]
        _ = (π * σ⁻¹) (σ x) := rfl
        _ = x := by rw [hnot.2, hnot.1]
    have hcard_le := (Finset.card_le_card hsupp_sub).trans (Finset.card_union_le _ _)
    refine ⟨by omega, fun hweq ↦ ?_⟩
    have hcard_inter := Finset.card_union_add_card_inter (π * σ⁻¹).support σ.support
    have hcard_u_le := Finset.card_le_card hsupp_sub
    have hinter_zero : ((π * σ⁻¹).support ∩ σ.support).card = 0 := by omega
    have hdisj : (π * σ⁻¹).Disjoint σ :=
      Equiv.Perm.disjoint_iff_disjoint_support.mpr
        (Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp hinter_zero))
    exact ⟨hdisj, hmul_eq ▸ cycleFactorsFinset_mem_of_disjoint_isCycle hdisj hσc.1⟩
  refine ⟨?_, ?_, ?_⟩
  · intro hgt
    rw [Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun σ _ hpair ↦
      absurd (hbound σ hpair.1 hpair.2).1 (not_le_of_gt hgt)), Nat.cast_zero]
  · intro heq hne
    rw [Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun σ _ hpair ↦ ?_), Nat.cast_zero]
    have hdisj := ((hbound σ hpair.1 hpair.2).2 heq).1
    have hcyc : π.cycleType = μ.parts.filter (fun m : ℕ ↦ 2 ≤ m) := by
      have h1 : π.cycleType = (π * σ⁻¹).cycleType + σ.cycleType := by
        conv_lhs => rw [← inv_mul_cancel_right π σ]
        exact hdisj.cycleType_mul
      have hτparts : (π * σ⁻¹).partition.parts = ν.parts := by
        rw [← TauCeti.parts_partitionEquivConjClasses_symm_mk n (π * σ⁻¹), hpair.2,
          Equiv.symm_apply_apply]
      have hτcyc : (π * σ⁻¹).cycleType = ν.parts.filter (fun m : ℕ ↦ 2 ≤ m) := by
        rw [← Equiv.Perm.filter_fullCycleType_eq_cycleType, Equiv.Perm.fullCycleType_def, hτparts]
      have hσc := (mk_eq_singleCycleClass_iff hk hkn).mp hpair.1
      rw [h1, hτcyc, hσc.1.cycleType, hσc.2, hνfilt, add_comm, Multiset.singleton_add,
        Multiset.cons_erase (Multiset.mem_filter.mpr ⟨hkmem, hk⟩)]
    have hρparts : π.partition.parts = ρ.parts := by
      rw [← TauCeti.parts_partitionEquivConjClasses_symm_mk n π, hπ, Equiv.symm_apply_apply]
    have hρfilt : ρ.parts.filter (fun m : ℕ ↦ 2 ≤ m) = μ.parts.filter (fun m : ℕ ↦ 2 ≤ m) := by
      rw [← hρparts, ← Equiv.Perm.fullCycleType_def, Equiv.Perm.filter_fullCycleType_eq_cycleType,
        hcyc]
    exact hne (partition_eq_of_filter_two_le_eq hρfilt)
  · intro hρμ; subst hρμ
    have hfilt_eq :
        (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦
          ConjClasses.mk σ = singleCycleClass n k (by omega) hkn ∧
            ConjClasses.mk (π * σ⁻¹) = TauCeti.partitionEquivConjClasses n ν) =
          π.cycleFactorsFinset.filter (fun σ : Equiv.Perm (Fin n) ↦ σ.support.card = k) := by
      ext σ
      rw [Finset.mem_filter, Finset.mem_filter, and_iff_right (Finset.mem_univ _)]
      constructor
      · rintro ⟨hσ, hτ⟩
        exact ⟨((hbound σ hσ hτ).2 rfl).2, ((mk_eq_singleCycleClass_iff hk hkn).mp hσ).2⟩
      · rintro ⟨hmem, hcard⟩
        have hσcyc : σ.IsCycle := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hmem).1
        refine ⟨(mk_eq_singleCycleClass_iff hk hkn).mpr ⟨hσcyc, hcard⟩, ?_⟩
        rw [← Equiv.symm_apply_eq, Nat.Partition.ext_iff,
          TauCeti.parts_partitionEquivConjClasses_symm_mk]
        have hτcyc : (π * σ⁻¹).cycleType = ν.parts.filter (fun m : ℕ ↦ 2 ≤ m) := by
          rw [Equiv.Perm.cycleType_def, Equiv.Perm.cycleFactorsFinset_mul_inv_mem_eq_sdiff hmem,
            Finset.sdiff_singleton_eq_erase, Finset.erase_val]
          have hmap_erase :
              (π.cycleFactorsFinset.val.erase σ).map (Finset.card ∘ Equiv.Perm.support) =
                (π.cycleFactorsFinset.val.map (Finset.card ∘ Equiv.Perm.support)).erase
                  σ.support.card := by
            rw [← Multiset.cons_erase (Finset.mem_def.mpr hmem), Multiset.map_cons,
              Function.comp_apply]; simp
          have hπparts : π.partition.parts = ρ.parts := by
            rw [← TauCeti.parts_partitionEquivConjClasses_symm_mk n π, hπ, Equiv.symm_apply_apply]
          rw [hmap_erase, ← Equiv.Perm.cycleType_def, hcard,
            ← Equiv.Perm.filter_fullCycleType_eq_cycleType, Equiv.Perm.fullCycleType_def,
            hπparts, hνfilt]
        have hνsum : (π * σ⁻¹).partition.parts.filter (fun m : ℕ ↦ 2 ≤ m) =
            ν.parts.filter (fun m : ℕ ↦ 2 ≤ m) := by
          rwa [← Equiv.Perm.fullCycleType_def, Equiv.Perm.filter_fullCycleType_eq_cycleType]
        exact partition_parts_eq_of_filter_two_le_eq (Fintype.card_fin n) hνsum
    rw [hfilt_eq]
    have hcount_card :
        (π.cycleFactorsFinset.filter (fun σ : Equiv.Perm (Fin n) ↦ σ.support.card = k)).card =
          π.cycleType.count k := by
      rw [Equiv.Perm.CycleType.count_def, ← Fintype.card_coe
        (π.cycleFactorsFinset.filter (fun σ : Equiv.Perm (Fin n) ↦ σ.support.card = k))]
      refine Fintype.card_congr
        ⟨fun x ↦ ⟨⟨x.1, (Finset.mem_filter.mp x.2).1⟩, (Finset.mem_filter.mp x.2).2⟩,
          fun x ↦ ⟨x.1.1, Finset.mem_filter.mpr ⟨x.1.2, x.2⟩⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
    have hπparts : π.partition.parts = ρ.parts := by
      rw [← TauCeti.parts_partitionEquivConjClasses_symm_mk n π, hπ, Equiv.symm_apply_apply]
    rw [hcount_card, ← Equiv.Perm.count_parts_partition_of_ne_one π (by omega), hπparts]

private lemma classSumCenter_mem_singleCycleGenSubalgebra (n : ℕ) :
    ∀ (m : ℕ) (μ : n.Partition), nonFixedWeight μ = m →
      TauCeti.classSumCenter (k := ℚ) (TauCeti.partitionEquivConjClasses n μ) ∈
        singleCycleGenSubalgebra n n := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro μ hm
    by_cases hm0 : m = 0
    · subst hm0
      have hnil : μ.parts.filter (fun a : ℕ ↦ 2 ≤ a) = 0 := by
        rw [nonFixedWeight, Multiset.sum_eq_zero_iff] at hm
        by_contra hne
        obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero hne
        have ha2 := (Multiset.mem_filter.mp ha).2; have ha0 := hm a ha; omega
      have hall1 : ∀ a ∈ μ.parts, a = 1 := fun a ha ↦ by
        have hpos := μ.parts_pos ha
        have hnot2 : ¬ 2 ≤ a := fun h2 ↦
          Multiset.notMem_zero a (hnil ▸ Multiset.mem_filter.mpr ⟨ha, h2⟩)
        omega
      have hones : μ.parts = Multiset.replicate n 1 := by
        rw [Multiset.eq_replicate.mpr ⟨?_, hall1⟩]
        have hsum := μ.parts_sum
        rwa [Multiset.eq_replicate_card.mpr hall1, Multiset.sum_replicate, smul_eq_mul,
          mul_one] at hsum
      have hC : TauCeti.partitionEquivConjClasses n μ = ConjClasses.mk 1 := by
        apply (TauCeti.partitionEquivConjClasses n).symm.injective
        rw [Equiv.symm_apply_apply]; ext1
        rw [TauCeti.parts_partitionEquivConjClasses_symm_mk, Equiv.Perm.parts_partition_one,
          Fintype.card_fin, hones]
      rw [hC, TauCeti.classSumCenter_mk_one]
      exact (singleCycleGenSubalgebra n n).one_mem
    · have hne0 : μ.parts.filter (fun a : ℕ ↦ 2 ≤ a) ≠ 0 := fun hnil ↦ by
        rw [nonFixedWeight, hnil, Multiset.sum_zero] at hm; exact hm0 hm.symm
      obtain ⟨k, hkmem_filt⟩ := Multiset.exists_mem_of_ne_zero hne0
      have hkmem : k ∈ μ.parts := (Multiset.mem_filter.mp hkmem_filt).1
      have hk2 : 2 ≤ k := (Multiset.mem_filter.mp hkmem_filt).2
      have hkn : k ≤ n := Nat.Partition.le_of_mem_parts hkmem
      let ν : n.Partition :=
        { parts := μ.parts.erase k + Multiset.replicate k 1
          parts_pos {a} ha := by
            rcases Multiset.mem_add.mp ha with ha | ha
            · exact μ.parts_pos (Multiset.mem_of_mem_erase ha)
            · rw [Multiset.eq_of_mem_replicate ha]; exact Nat.one_pos
          parts_sum := by
            have hsum := congrArg Multiset.sum (Multiset.cons_erase hkmem)
            rw [Multiset.sum_cons, μ.parts_sum] at hsum
            rw [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_one]; omega }
      have hνparts : ν.parts = μ.parts.erase k + Multiset.replicate k 1 := rfl
      have hwν_lt : nonFixedWeight ν < m := by
        have hrep : (Multiset.replicate k 1).filter (fun a : ℕ ↦ 2 ≤ a) = 0 :=
          Multiset.filter_eq_nil.mpr fun a ha ↦ by rw [Multiset.eq_of_mem_replicate ha]; omega
        have hνfilt : ν.parts.filter (fun a : ℕ ↦ 2 ≤ a) =
            (μ.parts.filter (fun a : ℕ ↦ 2 ≤ a)).erase k := by
          rw [hνparts, Multiset.filter_add, hrep, add_zero, filter_erase_of_pos _ hkmem hk2]
        have hsum := congrArg Multiset.sum (Multiset.cons_erase hkmem_filt)
        rw [Multiset.sum_cons] at hsum
        rw [nonFixedWeight, hνfilt]; rw [nonFixedWeight] at hm; omega
      have hzν : TauCeti.classSumCenter (k := ℚ) (TauCeti.partitionEquivConjClasses n ν) ∈
          singleCycleGenSubalgebra n n := ih (nonFixedWeight ν) hwν_lt ν rfl
      have hTk : singleCycleCenter ℚ n k (by omega) hkn ∈ singleCycleGenSubalgebra n n :=
        Algebra.subset_adjoin ⟨k, hk2, hkn, hkn, rfl⟩
      let prod := singleCycleCenter ℚ n k (by omega) hkn *
        TauCeti.classSumCenter (k := ℚ) (TauCeti.partitionEquivConjClasses n ν)
      have hprod_mem := (singleCycleGenSubalgebra n n).mul_mem hTk hzν
      let c : n.Partition → ℚ := fun ρ ↦
        (TauCeti.classSumBasis (k := ℚ) (G := Equiv.Perm (Fin n))).repr prod
          (TauCeti.partitionEquivConjClasses n ρ)
      have hprod_sum :
          prod = ∑ ρ : n.Partition,
            c ρ • TauCeti.classSumCenter (k := ℚ) (TauCeti.partitionEquivConjClasses n ρ) := by
        rw [← (TauCeti.classSumBasis (k := ℚ) (G := Equiv.Perm (Fin n))).sum_repr prod]
        refine (Fintype.sum_equiv (TauCeti.partitionEquivConjClasses n) _ _ fun ρ ↦ ?_).symm
        rw [TauCeti.classSumBasis_apply]
      have hcoeff_val : ∀ ρ : n.Partition,
          (nonFixedWeight ρ > m → c ρ = 0) ∧
          (nonFixedWeight ρ = m → ρ ≠ μ → c ρ = 0) ∧
          (ρ = μ → c ρ = (μ.parts.count k : ℚ)) := by
        intro ρ
        obtain ⟨π, hπ⟩ := (TauCeti.partitionEquivConjClasses n ρ).exists_rep
        have hc : c ρ = (prod : MonoidAlgebra ℚ (Equiv.Perm (Fin n))).coeff π := by
          dsimp only [c]
          rw [TauCeti.classSumBasis_repr_apply, ← hπ, TauCeti.centerToConjClasses_mk]
        rw [hc, ← hm]
        exact classSum_mul_singleCycle_peel hk2 hkn μ ν hνparts hkmem ρ π hπ
      have hprod_split :
          prod = c μ • TauCeti.classSumCenter (k := ℚ) (TauCeti.partitionEquivConjClasses n μ) +
            ∑ ρ ∈ Finset.univ.filter (fun ρ : n.Partition ↦ nonFixedWeight ρ < m),
              c ρ • TauCeti.classSumCenter (k := ℚ) (TauCeti.partitionEquivConjClasses n ρ) := by
        rw [hprod_sum, ← Finset.sum_filter_add_sum_filter_not Finset.univ
          (fun ρ : n.Partition ↦ nonFixedWeight ρ < m), add_comm]
        congr 1
        rw [Finset.sum_eq_single μ]
        · intro ρ hρ hne
          rcases lt_or_eq_of_le (not_lt.mp (Finset.mem_filter.mp hρ).2) with hgt | heq
          · rw [(hcoeff_val ρ).1 hgt, zero_smul]
          · rw [(hcoeff_val ρ).2.1 heq.symm hne, zero_smul]
        · intro hnot; exact (hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩)).elim
      have hrest_mem :
          (∑ ρ ∈ Finset.univ.filter (fun ρ : n.Partition ↦ nonFixedWeight ρ < m),
              c ρ • TauCeti.classSumCenter (k := ℚ) (TauCeti.partitionEquivConjClasses n ρ)) ∈
            singleCycleGenSubalgebra n n :=
        (singleCycleGenSubalgebra n n).sum_mem fun ρ hρ ↦
          (singleCycleGenSubalgebra n n).smul_mem
            (ih (nonFixedWeight ρ) (Finset.mem_filter.mp hρ).2 ρ rfl) _
      have hcm_mem :
          c μ • TauCeti.classSumCenter (k := ℚ) (TauCeti.partitionEquivConjClasses n μ) ∈
            singleCycleGenSubalgebra n n := by
        rw [eq_sub_of_add_eq hprod_split.symm]
        exact (singleCycleGenSubalgebra n n).sub_mem hprod_mem hrest_mem
      have hne0_c : c μ ≠ 0 := by
        rw [(hcoeff_val μ).2.2 rfl]
        exact Nat.cast_ne_zero.mpr (Multiset.count_pos.mpr hkmem).ne'
      have hinv := (singleCycleGenSubalgebra n n).smul_mem hcm_mem (c μ)⁻¹
      rwa [smul_smul, inv_mul_cancel₀ hne0_c, one_smul] at hinv

theorem singleCycleGenSubalgebra_top (n : ℕ) : singleCycleGenSubalgebra n n = ⊤ := by
  rw [eq_top_iff]
  intro z _
  rw [← (TauCeti.classSumBasis (k := ℚ) (G := Equiv.Perm (Fin n))).sum_repr z]
  refine (singleCycleGenSubalgebra n n).sum_mem fun C _ ↦
    (singleCycleGenSubalgebra n n).smul_mem ?_ _
  rw [TauCeti.classSumBasis_apply]
  obtain ⟨μ, rfl⟩ := (TauCeti.partitionEquivConjClasses n).surjective C
  exact classSumCenter_mem_singleCycleGenSubalgebra n (nonFixedWeight μ) μ rfl

private lemma exists_singleCycleGenSubalgebra_top (n : ℕ) :
    ∃ K, singleCycleGenSubalgebra n K = ⊤ :=
  ⟨n, singleCycleGenSubalgebra_top n⟩

/-- The minimal generator cutoff $k_*(n) \le n$ such that $\{T_k : 2 \le k \le k_*(n)\}$
algebraically generates the center $\mathcal{Z}(\mathbb{Q}[S_n])$. -/
def kStar (n : ℕ) : ℕ := by
  classical
  exact if 2 ≤ n then Nat.find (exists_singleCycleGenSubalgebra_top n) else n

theorem kStar_le (n : ℕ) : kStar n ≤ n := by
  classical
  rw [kStar]
  split_ifs with hn
  · exact Nat.find_min' (exists_singleCycleGenSubalgebra_top n) (singleCycleGenSubalgebra_top n)
  · exact le_rfl

theorem two_le_kStar {n : ℕ} (hn : 2 ≤ n) : 2 ≤ kStar n := by
  classical
  rw [kStar, ite_eq_left_iff.mpr (fun hnot ↦ (hnot hn).elim)]
  by_contra hlt; push Not at hlt
  have htop := Nat.find_spec (exists_singleCycleGenSubalgebra_top n)
  have hempty :
      { z : Subalgebra.center ℚ (MonoidAlgebra ℚ (Equiv.Perm (Fin n))) |
        ∃ (k : ℕ) (hk : 2 ≤ k) (hkn : k ≤ n),
          k ≤ Nat.find (exists_singleCycleGenSubalgebra_top n) ∧
          z = singleCycleCenter ℚ n k (by omega) hkn } = ∅ := by
    ext z; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨k, hk, _, hkK, _⟩; omega
  rw [singleCycleGenSubalgebra_def, hempty, Algebra.adjoin_empty] at htop
  have hz : singleCycleCenter ℚ n n (by omega) le_rfl ∈
      (⊥ : Subalgebra ℚ (Subalgebra.center ℚ (MonoidAlgebra ℚ (Equiv.Perm (Fin n))))) := by
    rw [htop]; trivial
  obtain ⟨q, hq⟩ := Algebra.mem_bot.mp hz
  obtain ⟨σ, hσ⟩ := (singleCycleClass n n (by omega) le_rfl).exists_rep
  have hσc := (mk_eq_singleCycleClass_iff hn le_rfl).mp hσ
  have hσ_ne_one : σ ≠ 1 := fun h1 ↦ by
    rw [h1, Equiv.Perm.support_one, Finset.card_empty] at hσc; omega
  have hcoeff := congrArg
    (fun w : Subalgebra.center ℚ (MonoidAlgebra ℚ (Equiv.Perm (Fin n))) ↦
      (w : MonoidAlgebra ℚ (Equiv.Perm (Fin n))).coeff σ) hq
  have hlhs :
      ((algebraMap ℚ (Subalgebra.center ℚ (MonoidAlgebra ℚ (Equiv.Perm (Fin n)))) q :
          Subalgebra.center ℚ (MonoidAlgebra ℚ (Equiv.Perm (Fin n)))) :
        MonoidAlgebra ℚ (Equiv.Perm (Fin n))) = MonoidAlgebra.single 1 q := by
    rw [Subalgebra.coe_algebraMap, Algebra.algebraMap_eq_smul_one, MonoidAlgebra.one_def,
      MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
  rw [hlhs, singleCycleCenter_coe, singleCycleSum_coeff,
    ite_eq_left_iff.mpr (fun hnot ↦ (hnot hσ).elim), MonoidAlgebra.coeff_single,
    Finsupp.single_eq_of_ne hσ_ne_one] at hcoeff
  norm_num at hcoeff

private theorem singleCycleGenSubalgebra_mono {n K₁ K₂ : ℕ} (hK : K₁ ≤ K₂) :
    singleCycleGenSubalgebra n K₁ ≤ singleCycleGenSubalgebra n K₂ := by
  rw [singleCycleGenSubalgebra_def, singleCycleGenSubalgebra_def]
  exact Algebra.adjoin_mono fun z ⟨k, hk, hkn, hk1, heq⟩ ↦ ⟨k, hk, hkn, hk1.trans hK, heq⟩

theorem singleCycleGenSubalgebra_eq_top_of_kStar_le {n kTil : ℕ} (hk : kStar n ≤ kTil) :
    singleCycleGenSubalgebra n kTil = ⊤ := by
  classical
  have hkstar : singleCycleGenSubalgebra n (kStar n) = ⊤ := by
    rw [kStar]
    split_ifs with hn
    · exact Nat.find_spec (exists_singleCycleGenSubalgebra_top n)
    · exact singleCycleGenSubalgebra_top n
  exact top_le_iff.mp (hkstar ▸ singleCycleGenSubalgebra_mono hk)

theorem partition_eq_of_normSingleCycleChar_eq {n kTil : ℕ} (hkTil : kStar n ≤ kTil)
    {R R' : n.Partition}
    (h : ∀ (k : ℕ) (hk : 2 ≤ k) (hkn : k ≤ n), k ≤ kTil →
      normSingleCycleChar R k (by omega) hkn = normSingleCycleChar R' k (by omega) hkn) :
    R = R' := by
  have htop := singleCycleGenSubalgebra_eq_top_of_kStar_le hkTil
  have heq_alg : spechtRatCentralChar R = spechtRatCentralChar R' := by
    ext z
    have hz : z ∈ singleCycleGenSubalgebra n kTil := by rw [htop]; trivial
    rw [singleCycleGenSubalgebra_def] at hz
    refine Algebra.adjoin_induction ?_ (fun r ↦ by simp) (fun _ _ _ _ hx hy ↦ by simp [hx, hy])
      (fun _ _ _ _ hx hy ↦ by simp [hx, hy]) hz
    rintro y ⟨k, hk, hkn, hkTil', rfl⟩
    rw [← ratCast_normSingleCycleChar R k (by omega) hkn,
      ← ratCast_normSingleCycleChar R' k (by omega) hkn, h k hk hkn hkTil']
  let eR : Subalgebra.center ℚ (MonoidAlgebra ℚ (Equiv.Perm (Fin n))) :=
    ⟨TauCeti.spechtCentralIdempotent ℚ R, TauCeti.spechtCentralIdempotent_mem_center ℚ R⟩
  have eval_idem : ∀ ν : n.Partition,
      spechtRatCentralChar ν eR = if R = ν then 1 else 0 := fun ν ↦ by
    have hact := asAlgebraHom_spechtModule_center ν eR
    have heval := TauCeti.asAlgebraHom_spechtCentralIdempotent_spechtModule R ν
    change _ = if R = ν then LinearMap.id else 0 at heval
    have hlin : spechtRatCentralChar ν eR • (LinearMap.id :
          (TauCeti.spechtModule (R := ℚ) ν) →ₗ[ℚ] (TauCeti.spechtModule (R := ℚ) ν)) =
        (if R = ν then (1 : ℚ) else 0) • LinearMap.id := by
      rw [← hact, heval]; split_ifs <;> simp
    have htr := congrArg (LinearMap.trace ℚ (TauCeti.spechtModule (R := ℚ) ν)) hlin
    simp only [map_smul, LinearMap.trace_id, smul_eq_mul] at htr
    exact mul_right_cancel₀ (Nat.cast_ne_zero.mpr (TauCeti.finrank_spechtModule_pos ν).ne') htr
  have h1 := congrArg (fun φ : Subalgebra.center ℚ _ →ₐ[ℚ] ℚ ↦ φ eR) heq_alg
  rw [eval_idem R, eval_idem R', ite_eq_left_iff.mpr (fun hnot ↦ (hnot rfl).elim)] at h1
  by_contra hne; split_ifs at h1 with heq
  · exact hne heq
  · norm_num at h1

/-- Proposition 2 (`PropTkFS`): for any $\widetilde{k}_* \ge k_*(n)$, the list of single-cycle
eigenvalues $\chi_{R_i}(T_k) / d(R_i)$ for $2 \le k \le \min(n, \widetilde{k}_*)$ and
$i \in \{0, 1, 2\}$ uniquely determines the partition triple $(R_1, R_2, R_3)$. -/
theorem partitionTriple_eq_of_normSingleCycleChar_eq {n kTil : ℕ} (hkTil : kStar n ≤ kTil)
    {R R' : Fin 3 → n.Partition}
    (h : ∀ (i : Fin 3) (k : ℕ) (hk : 2 ≤ k) (hkn : k ≤ n), k ≤ kTil →
      normSingleCycleChar (R i) k (by omega) hkn =
        normSingleCycleChar (R' i) k (by omega) hkn) :
    R = R' :=
  funext fun i ↦ partition_eq_of_normSingleCycleChar_eq hkTil fun k hk hkn hkTil' ↦
    h i k hk hkn hkTil'

end

end Papers.arxiv_2211_02544
