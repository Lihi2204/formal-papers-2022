module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chungan Ji, Dasheng Wei, "On the number of
   certain Galois extensions of local fields", arXiv:2207.06575,
   https://arxiv.org/abs/2207.06575. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.TypeTags.Basic
public import Mathlib.Data.ZMod.Defs
public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import Papers.arxiv_2207_06575.Notation
public import TauCeti.NumberTheory.LocalField.AbsoluteRamificationIndex

import Mathlib.FieldTheory.Galois.Abelian
import Mathlib.FieldTheory.Relrank
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Papers.arxiv_2207_06575.AbelianCount
import Papers.arxiv_2207_06575.AlternatingFourDescent
import Papers.arxiv_2207_06575.GroupSubgroups
import TauCeti.FieldTheory.IntermediateField.Quadratic
import TauCeti.FieldTheory.SquareClassGroup.Multiplicative
import TauCeti.GroupTheory.SpecificGroups.KleinFour
import TauCeti.NumberTheory.LocalField.FiniteExtension.IntermediateField
import TauCeti.NumberTheory.LocalField.FiniteExtension.SquareClass
import TauCeti.NumberTheory.LocalField.UnitFiltration.RamificationGroup
import TauCeti.NumberTheory.Multiquadratic.Degree
import TauCeti.NumberTheory.Multiquadratic.Galois.Group
import TauCeti.NumberTheory.Multiquadratic.Galois.Kummer

/-!
# Vanishing of `S₄`/`A₄` Extensions for `p ≥ 3` and Counting `A₄` Extensions for `p = 2`

This module formalizes Propositions 4.1 and 4.2 of Chungan Ji and Dasheng Wei,
"On the number of certain Galois extensions of local fields" (`arXiv:2207.06575v1`).

* **Proposition 4.1 (`p ≥ 3`)**: Over `F / ℚ_[p]` (`p ≥ 3`), wild inertia is trivial on `S₄`/`A₄`,
  forcing cyclic inertia and quotient, so `ν(F, S₄) = ν(F, A₄) = 0`.
* **Proposition 4.2 (`p = 2`)**: Over `F / ℚ_[2]` (`m = [F : ℚ_[2]]`), `A₄`-extensions over
  `F' ∈ abelianExtensionSet F 3` match size-`3` `G'`-orbits in `ker(N_{F'/F}) \ {0}`, giving
  `ν(F, A₄)`, `ν(F, A₄ × ℤ/2ℤ) = ν(F, A₄) * ν(F, ℤ/2ℤ)`, and the orbit-sum formulas in `q, e`.

## Main declarations

* `Papers.«arxiv-2207.06575».galoisExtensionSet_permFour_eq_empty_of_three_le`,
  `galoisExtensionCount_permFour_eq_zero_of_three_le`,
  `galoisExtensionSet_alternatingFour_eq_empty_of_three_le`,
  `galoisExtensionCount_alternatingFour_eq_zero_of_three_le`: vanishing for `p ≥ 3`.
* `Papers.«arxiv-2207.06575».galoisExtensionCount_alternatingFour_of_isPrimitiveRoot`,
  `galoisExtensionCount_alternatingFour_of_not_isPrimitiveRoot`,
  `galoisExtensionCount_alternatingFour_of_padicTwo`: exact `ν(F, A₄)` formulas for `F / ℚ_[2]`.
* `Papers.«arxiv-2207.06575».galoisExtensionCount_zmodTwo_of_padicTwo`,
  `galoisExtensionCount_alternatingFour_prod_zmodTwo`,
  `three_mul_galoisExtensionCount_alternatingFour_add_prod_of_not_isPrimitiveRoot`,
  `three_mul_galoisExtensionCount_alternatingFour_add_prod_of_isPrimitiveRoot`:
  `ν(F, ℤ/2ℤ) = 4 * q^e - 1`, `ν(F, A₄ × ℤ/2ℤ) = ν(F, A₄) * ν(F, ℤ/2ℤ)`, and orbit-sum equations.

## Source correspondence

* `main.tex`, Section 4, Propositions 4.1 and 4.2.
-/

public section
noncomputable section

namespace Papers.arxiv_2207_06575

open ValuativeRel TauCeti IntermediateField

/-! ### 1. Proposition 4.1: vanishing of `S₄`- and `A₄`-extensions for `p ≥ 3` -/

section OddResidueCharVanishing

private lemma ramification_normal_isPGroup_and_cyclic_quotients
    (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (p : ℕ) [Fact p.Prime] [FinitePadicExtension F p] {G : Type*} [Group G] [Finite G]
    (hnoP : ∀ P : Subgroup G, P.Normal → IsPGroup p P → P = ⊥)
    {K : IntermediateField F (SeparableClosure F)} (hK : K ∈ galoisExtensionSet F G) :
    ∃ (N : Subgroup G) (_ : N.Normal), IsCyclic N ∧ IsCyclic (G ⧸ N) := by
  have _ : FiniteDimensional F K := finiteDimensional_of_mem_galoisExtensionSet hK
  obtain ⟨_, ⟨e⟩⟩ := hK
  let _ := algebraicExtensionValuativeRel F K; let _ := algebraicExtensionNormedFieldTopology F K
  have := finiteExtension_isNonarchimedeanLocalField F K
  have := algebraicExtension_valuativeExtension F K
  have _ : CharP 𝓀[F] p := TauCeti.charP_residueField F p
  have _ : CharP 𝓀[K] p := charP_of_injective_algebraMap (algebraMap 𝓀[F] 𝓀[K]).injective p
  let G₀ := TauCeti.LocalFieldsRamification.lowerRamificationGroup F K 0
  let G₁ := TauCeti.LocalFieldsRamification.lowerRamificationGroup F K 1
  have hG₀_eq : G₀ = TauCeti.IsLocalRing.ramificationGroup (↥K ≃ₐ[F] ↥K) 𝒪[↥K] 0 :=
    TauCeti.LocalFieldsRamification.lowerRamificationGroup_def F K 0
  have hG₁_eq : G₁ = TauCeti.IsLocalRing.ramificationGroup (↥K ≃ₐ[F] ↥K) 𝒪[↥K] 1 :=
    TauCeti.LocalFieldsRamification.lowerRamificationGroup_def F K 1
  have hG₁_isP : IsPGroup p G₁ := hG₁_eq ▸
    TauCeti.isPGroup_ramificationGroup (L := ↥K) (↥K ≃ₐ[F] ↥K) p (i := 1) (by decide)
  have hG₁_bot : G₁ = ⊥ := (Subgroup.map_eq_bot_iff_of_injective (H := G₁) e.injective).mp <|
    hnoP (G₁.map e.toMonoidHom) (Subgroup.Normal.map inferInstance e.toMonoidHom e.surjective)
      (hG₁_isP.map e.toMonoidHom)
  have hsub_bot : (TauCeti.IsLocalRing.ramificationGroup (↥K ≃ₐ[F] ↥K) 𝒪[↥K] (0 + 1)).subgroupOf
      (TauCeti.IsLocalRing.ramificationGroup (↥K ≃ₐ[F] ↥K) 𝒪[↥K] 0) = ⊥ := by
    rw [show TauCeti.IsLocalRing.ramificationGroup (↥K ≃ₐ[F] ↥K) 𝒪[↥K] (0 + 1) = ⊥ by
      simpa only [zero_add, ← hG₁_eq] using hG₁_bot, Subgroup.bot_subgroupOf]
  have _ := TauCeti.isCyclic_ramificationGroupGraded_zero (↥K) (↥K ≃ₐ[F] ↥K)
  have e₀_graded : G₀ ≃* TauCeti.IsLocalRing.RamificationGroupGraded (↥K ≃ₐ[F] ↥K) 𝒪[↥K] 0 :=
    (MulEquiv.subgroupCongr hG₀_eq).trans
      (QuotientGroup.quotientBot.symm.trans (QuotientGroup.quotientMulEquivOfEq hsub_bot.symm))
  have _ : IsCyclic G₀ := isCyclic_of_surjective e₀_graded.symm e₀_graded.symm.surjective
  have _ := TauCeti.LocalFieldsRamification.isCyclic_quotient_lowerRamificationGroup_zero F K
  let N : Subgroup G := G₀.map e.toMonoidHom
  have _ : N.Normal := Subgroup.Normal.map inferInstance e.toMonoidHom e.surjective
  have eN : G₀ ≃* N := G₀.equivMapOfInjective e.toMonoidHom e.injective
  have eqN : Gal(↥K/F) ⧸ G₀ ≃* G ⧸ N := QuotientGroup.congr G₀ N e rfl
  exact ⟨N, inferInstance,
    isCyclic_of_surjective eN eN.surjective, isCyclic_of_surjective eqN eqN.surjective⟩

/-- For any finite extension `F / ℚ_[p]` with `p ≥ 3`, there are no `Equiv.Perm (Fin 4)`-Galois
subextensions of `SeparableClosure F`. -/
theorem galoisExtensionSet_permFour_eq_empty_of_three_le
    (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (p : ℕ) [Fact p.Prime] [FinitePadicExtension F p] (hp : 3 ≤ p) :
    galoisExtensionSet F (Equiv.Perm (Fin 4)) = ∅ :=
  Set.eq_empty_of_forall_notMem fun _ hK ↦ not_exists_normal_isCyclic_isCyclic_quotient_permFour
    (ramification_normal_isPGroup_and_cyclic_quotients F p
      (fun P _ hP ↦ eq_bot_of_normal_isPGroup_permFour Fact.out hp P hP) hK)

/-- For any finite extension `F / ℚ_[p]` with `p ≥ 3`, there are no
`alternatingGroup (Fin 4)`-Galois subextensions of `SeparableClosure F`. -/
theorem galoisExtensionSet_alternatingFour_eq_empty_of_three_le
    (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (p : ℕ) [Fact p.Prime] [FinitePadicExtension F p] (hp : 3 ≤ p) :
    galoisExtensionSet F (alternatingGroup (Fin 4)) = ∅ :=
  Set.eq_empty_of_forall_notMem fun _ hK ↦
    not_exists_normal_isCyclic_isCyclic_quotient_alternatingFour
      (ramification_normal_isPGroup_and_cyclic_quotients F p
        (fun P _ hP ↦ eq_bot_of_normal_isPGroup_alternatingFour Fact.out hp P hP) hK)

/-- For any finite extension `F / ℚ_[p]` with `p ≥ 3`, `ν(F, S₄) = 0`. -/
theorem galoisExtensionCount_permFour_eq_zero_of_three_le
    (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (p : ℕ) [Fact p.Prime] [FinitePadicExtension F p] (hp : 3 ≤ p) :
    galoisExtensionCount F (Equiv.Perm (Fin 4)) = 0 := by
  rw [galoisExtensionCount_def, galoisExtensionSet_permFour_eq_empty_of_three_le F p hp,
    Set.ncard_empty]

/-- For any finite extension `F / ℚ_[p]` with `p ≥ 3`, `ν(F, A₄) = 0`. -/
theorem galoisExtensionCount_alternatingFour_eq_zero_of_three_le
    (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (p : ℕ) [Fact p.Prime] [FinitePadicExtension F p] (hp : 3 ≤ p) :
    galoisExtensionCount F (alternatingGroup (Fin 4)) = 0 := by
  rw [galoisExtensionCount_def, galoisExtensionSet_alternatingFour_eq_empty_of_three_le F p hp,
    Set.ncard_empty]

end OddResidueCharVanishing

/-! ### 2. Bijection between `A₄`-extensions over `F'` and `G'`-orbits in `ker(N_{F'/F}) \ {0}` -/

section AlternatingFourOverCubic

private lemma zmod_two_add_self {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] (x : V) :
    x + x = 0 := by
  simpa [two_smul] using show (2 : ZMod 2) • x = 0 by
    rw [show (2 : ZMod 2) = 0 by decide, zero_smul]

private lemma range_fin_two {α : Type*} (f : Fin 2 → α) : Set.range f = {f 0, f 1} := by
  ext x; simp only [Set.mem_range, Fin.exists_fin_two, Set.mem_insert_iff, Set.mem_singleton_iff]
  exact ⟨fun h ↦ h.imp Eq.symm Eq.symm, fun h ↦ h.imp Eq.symm Eq.symm⟩

private def invariantKernelSubspaces (F : Type*) [Field F]
    (F' : IntermediateField F (SeparableClosure F)) (σ : Gal(F'/F)) :
    Set (Submodule (ZMod 2) (SquareClassGroup F')) :=
  {W | Module.finrank (ZMod 2) W = 2 ∧ W ≤ LinearMap.ker (normSquareClass F F') ∧
    ∀ z ∈ W, galActionSquareClass F' σ z ∈ W}

private lemma ncard_eq_sum_fiberwise {α β : Type*} {S : Set α} {T : Set β}
    (hS : S.Finite) (hT : T.Finite) (f : α → β) (hf : ∀ a ∈ S, f a ∈ T) :
    S.ncard = ∑ b ∈ hT.toFinset, {a ∈ S | f a = b}.ncard := by
  classical
  have hsum := Finset.card_eq_sum_card_fiberwise fun a ha ↦
    hT.mem_toFinset.mpr (hf a (hS.mem_toFinset.mp ha))
  rw [← Set.ncard_coe_finset hS.toFinset, hS.coe_toFinset] at hsum; rw [hsum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [← Set.ncard_coe_finset (hS.toFinset.filter fun a ↦ f a = b)]
  congr 1; ext a; simp [hS.mem_toFinset]

private lemma ncard_mem_ne_zero {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Finite V]
    (U : Submodule (ZMod 2) V) : {x : V | x ∈ U ∧ x ≠ 0}.ncard = (U : Set V).ncard - 1 := by
  have hins : (U : Set V) = insert 0 {x : V | x ∈ U ∧ x ≠ 0} := by
    ext x; simp only [SetLike.mem_coe, Set.mem_insert_iff, Set.mem_ofPred_eq]
    by_cases hx : x = 0 <;> simp [hx]
  have hnc := Set.ncard_insert_of_notMem
    (fun (h : (0 : V) ∈ {x : V | x ∈ U ∧ x ≠ 0}) ↦ h.2 rfl) (Set.toFinite _)
  rw [← hins] at hnc; omega

private lemma ncard_invariantSubspaces_of_zmodTwo
    {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Finite V]
    (K₀ : Submodule (ZMod 2) V) (T : V ≃ₗ[ZMod 2] V) (hTK₀ : ∀ x ∈ K₀, T x ∈ K₀)
    (hTne : ∀ x ∈ K₀, x ≠ 0 → T x ≠ x) (hTsum : ∀ x ∈ K₀, x + T x + T (T x) = 0) :
    3 * {W : Submodule (ZMod 2) V |
      Module.finrank (ZMod 2) W = 2 ∧ W ≤ K₀ ∧ ∀ z ∈ W, T z ∈ W}.ncard =
      (K₀ : Set V).ncard - 1 := by
  classical
  have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let S : Set (Submodule (ZMod 2) V) :=
    {W | Module.finrank (ZMod 2) W = 2 ∧ W ≤ K₀ ∧ ∀ z ∈ W, T z ∈ W}
  let X : Set V := {x | x ∈ K₀ ∧ x ≠ 0}
  let f : V → Submodule (ZMod 2) V := fun x ↦ Submodule.span (ZMod 2) {x, T x}
  have hf_mem : ∀ x ∈ X, f x ∈ S := fun x ⟨hxK, hx0⟩ ↦ by
    have hTx0 : T x ≠ 0 := fun h ↦ hx0 (T.injective (h.trans (map_zero T).symm))
    have hTTx : T (T x) = x + T x := by
      simpa [← add_assoc, zmod_two_add_self, add_zero] using
        congrArg (fun z ↦ (x + T x) + z) (hTsum x hxK)
    refine ⟨finrank_span_pair_zmod_two hx0 hTx0 (hTne x hxK hx0),
      Submodule.span_le.mpr (by rintro y (rfl | rfl) <;> [exact hxK; exact hTK₀ x hxK]),
      fun z hz ↦ ?_⟩
    rcases (mem_span_pair_zmod_two_iff x (T x) z).mp hz with hz0 | hzx | hzTx | hzsum
    · rw [hz0, map_zero]; exact Submodule.zero_mem _
    · rw [hzx]; exact Submodule.subset_span (Set.mem_insert_of_mem x (Set.mem_singleton (T x)))
    · rw [hzTx, hTTx]
      exact (mem_span_pair_zmod_two_iff x (T x) _).mpr (Or.inr (Or.inr (Or.inr rfl)))
    · rw [hzsum, map_add, hTTx, show T x + (x + T x) = x by
        rw [add_comm x (T x), ← add_assoc, zmod_two_add_self, zero_add]]
      exact Submodule.subset_span (Set.mem_insert x {T x})
  have hS_fin : S.Finite := Set.toFinite _
  have hsum := ncard_eq_sum_fiberwise (Set.toFinite X) hS_fin f hf_mem
  have hfib : ∀ W ∈ hS_fin.toFinset, {x ∈ X | f x = W}.ncard = 3 := fun W hW ↦ by
    obtain ⟨hWdim, hWK, hWT⟩ := hS_fin.mem_toFinset.mp hW
    have _ : Module.Finite (ZMod 2) W := Module.finite_of_finrank_pos (by rw [hWdim]; decide)
    have hset : {x ∈ X | f x = W} = {x : V | x ∈ W ∧ x ≠ 0} := by
      ext x; simp only [Set.mem_ofPred_eq, X]
      refine ⟨fun ⟨⟨_, hx0⟩, hfx⟩ ↦ ⟨hfx ▸ Submodule.subset_span (by simp), hx0⟩,
        fun ⟨hxW, hx0⟩ ↦ ⟨⟨hWK hxW, hx0⟩, Submodule.eq_of_le_of_finrank_eq
          (Submodule.span_le.mpr (by rintro y (rfl | rfl) <;> [exact hxW; exact hWT x hxW])) ?_⟩⟩
      rw [finrank_span_pair_zmod_two hx0 (fun h ↦ hx0 (T.injective (h.trans (map_zero T).symm)))
        (hTne x (hWK hxW) hx0), hWdim]
    rw [hset, ncard_mem_ne_zero W, ← Nat.card_coe_set_eq, SetLike.coe_sort_coe,
      Module.natCard_eq_pow_finrank (K := ZMod 2) (V := W), Nat.card_zmod, hWdim]; decide
  rw [ncard_mem_ne_zero K₀, Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul,
    ← Set.ncard_coe_finset hS_fin.toFinset, hS_fin.coe_toFinset, mul_comm] at hsum
  exact hsum.symm

private lemma galActionSquareClass_ne_self_of_mem_ker {F : Type*} [Field F] (h2 : (2 : F) ≠ 0)
    {F' : IntermediateField F (SeparableClosure F)} [FiniteDimensional F F'] [IsGalois F F']
    (hdeg : Module.finrank F F' = 3) {σ : Gal(F'/F)} (hσ : σ ≠ 1)
    {x : SquareClassGroup F'} (hxK : x ∈ LinearMap.ker (normSquareClass F F')) (hx0 : x ≠ 0) :
    galActionSquareClass F' σ x ≠ x := fun hTx ↦ by
  obtain ⟨y, hy⟩ := (fixedPoints_galAction_eq_range h2 hdeg hσ x).mp hTx
  have hker : normSquareClass F F' x = 0 := LinearMap.mem_ker.mp hxK
  rw [← hy, normSquareClass_comp_algebraMap F F' hdeg y] at hker; rw [hker, map_zero] at hy
  exact hx0 hy.symm

private lemma ncard_invariantKernelSubspaces (F : Type*) [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] [FinitePadicExtension F 2]
    {F' : IntermediateField F (SeparableClosure F)} (hF' : F' ∈ abelianExtensionSet F 3)
    {σ : Gal(F'/F)} (hσ : σ ≠ 1) :
    3 * (invariantKernelSubspaces F F' σ).ncard = 2 ^ (2 * Module.finrank ℚ_[2] F) - 1 := by
  have _ : CharZero F := FinitePadicExtension.charZero F 2
  have h2F : (2 : F) ≠ 0 := by norm_num
  have hdeg : Module.finrank F F' = 3 := hF'.1
  have _ : FiniteDimensional F F' := Module.finite_of_finrank_pos (by omega)
  have _ : IsAbelianGalois F F' := hF'.2; have _ : IsGalois F F' := inferInstance
  have hcard_V : Nat.card (SquareClassGroup F') = 4 * 2 ^ (3 * Module.finrank ℚ_[2] F) := by
    rw [TauCeti.natCard_squareClassGroup_eq_four_mul_pow_finrank h2F F', hdeg,
      ← absoluteRamificationIndex_eq_natCastValuation F 2,
      natCard_residueField_pow_absoluteRamificationIndex_eq F 2, ← pow_mul, mul_comm 3]
  have _ : Finite (SquareClassGroup F') := Nat.finite_of_card_ne_zero (by rw [hcard_V]; positivity)
  rw [← show ((LinearMap.ker (normSquareClass F F') : Submodule (ZMod 2) (SquareClassGroup F')) :
      Set (SquareClassGroup F')).ncard = 2 ^ (2 * Module.finrank ℚ_[2] F) by
    rw [← Nat.card_coe_set_eq, SetLike.coe_sort_coe, card_ker_normSquareClass F hdeg]]
  exact ncard_invariantSubspaces_of_zmodTwo (LinearMap.ker (normSquareClass F F'))
    (galActionSquareClass F' σ)
    (fun x hxK ↦ by rw [LinearMap.mem_ker]; exact (normSquareClass_galAction F' σ x).trans hxK)
    (fun _ hxK hx0 ↦ galActionSquareClass_ne_self_of_mem_ker h2F hdeg hσ hxK hx0)
    (fun x hxK ↦ by rw [← algebraMap_normSquareClass_eq_sum hdeg hσ x, LinearMap.mem_ker.mp hxK,
      map_zero])

private lemma exists_pair_span_of_zmodTwo {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    (K₀ : Submodule (ZMod 2) V) (T : V ≃ₗ[ZMod 2] V) (hTne : ∀ x ∈ K₀, x ≠ 0 → T x ≠ x)
    {W : Submodule (ZMod 2) V} (hWdim : Module.finrank (ZMod 2) W = 2) (hWK₀ : W ≤ K₀)
    (hWT : ∀ z ∈ W, T z ∈ W) :
    ∃ x : V, x ∈ W ∧ x ≠ 0 ∧ T x ≠ 0 ∧ T x ≠ x ∧
      W = Submodule.span (ZMod 2) ({x, T x} : Set V) := by
  have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have _ : Nontrivial W := not_subsingleton_iff_nontrivial.mp fun _ ↦ by
    have := Module.finrank_zero_of_subsingleton (R := ZMod 2) (M := W); omega
  have _ : Module.Finite (ZMod 2) W := Module.finite_of_finrank_pos (by rw [hWdim]; decide)
  obtain ⟨⟨x, hxW⟩, hx0⟩ := exists_ne (0 : W)
  have hx0' : x ≠ 0 := fun h ↦ hx0 (Subtype.ext h)
  have hTx0 : T x ≠ 0 := fun h ↦ hx0' (T.injective (h.trans (map_zero T).symm))
  have hTxx : T x ≠ x := hTne x (hWK₀ hxW) hx0'
  exact ⟨x, hxW, hx0', hTx0, hTxx, (Submodule.eq_of_le_of_finrank_eq
    (Submodule.span_le.mpr (by rintro y (rfl | rfl) <;> [exact hxW; exact hWT x hxW]))
    ((finrank_span_pair_zmod_two hx0' hTx0 hTxx).trans hWdim.symm)).symm⟩

private lemma basis_of_invariantKernelSubspace {F : Type*} [Field F] (h2 : (2 : F) ≠ 0)
    {F' : IntermediateField F (SeparableClosure F)} [FiniteDimensional F F'] [IsGalois F F']
    (hdeg : Module.finrank F F' = 3) {σ : Gal(F'/F)} (hσ : σ ≠ 1)
    {W : Submodule (ZMod 2) (SquareClassGroup F')} (hW : W ∈ invariantKernelSubspaces F F' σ) :
    ∃ (u₀ u₁ : F'ˣ) (r₀ r₁ : SeparableClosure F),
      r₀ ^ 2 = algebraMap F' (SeparableClosure F) (u₀ : F') ∧
      r₁ ^ 2 = algebraMap F' (SeparableClosure F) (u₁ : F') ∧
      squareClass u₀ ≠ 0 ∧ squareClass u₁ ≠ 0 ∧ squareClass u₀ ≠ squareClass u₁ ∧
      galActionSquareClass F' σ (squareClass u₀) = squareClass u₁ ∧
      W = Submodule.span (ZMod 2) ({squareClass u₀, squareClass u₁} : Set _) := by
  have h2' : (2 : F') ≠ 0 := by simpa only [map_ofNat] using (map_ne_zero (algebraMap F F')).mpr h2
  obtain ⟨x, _, hx0, hTx0, hTxx, hWeq⟩ := exists_pair_span_of_zmodTwo
    (LinearMap.ker (normSquareClass F F')) (galActionSquareClass F' σ)
    (fun _ hxK hx0 ↦ galActionSquareClass_ne_self_of_mem_ker h2 hdeg hσ hxK hx0) hW.1 hW.2.1 hW.2.2
  obtain ⟨u₀, hu₀_eq⟩ : ∃ u₀ : F'ˣ, squareClass u₀ = x := ⟨_, squareClass_toMul_out x⟩
  let u₁ : F'ˣ := Units.map σ.toMonoidHom u₀
  have hu₁_eq : galActionSquareClass F' σ (squareClass u₀) = squareClass u₁ :=
    galActionSquareClass_apply F' σ u₀
  obtain ⟨r₀, hr₀⟩ := exists_sq_eq_sep F' h2' (u₀ : F')
  obtain ⟨r₁, hr₁⟩ := exists_sq_eq_sep F' h2' (u₁ : F')
  rw [← hu₀_eq] at hx0 hTx0 hTxx hWeq; rw [hu₁_eq] at hTx0 hTxx hWeq
  exact ⟨u₀, u₁, r₀, r₁, hr₀, hr₁, hx0, hTx0, hTxx.symm, hu₁_eq, hWeq⟩

private def fixingSubgroupEquivGalExtendScalars {F : Type*} [Field F]
    {F' K : IntermediateField F (SeparableClosure F)} (hF'K : F' ≤ K) :
    (IntermediateField.restrict hF'K).fixingSubgroup ≃*
      Gal(IntermediateField.extendScalars hF'K / F') :=
  (IntermediateField.restrict hF'K).fixingSubgroupEquiv.trans
    { toFun := fun τ ↦
        { toFun := fun x ↦ ⟨(τ ⟨x.1, x.2⟩).1, (τ ⟨x.1, x.2⟩).2⟩
          invFun := fun x ↦ ⟨(τ.symm ⟨x.1, x.2⟩).1, (τ.symm ⟨x.1, x.2⟩).2⟩
          left_inv := fun x ↦ Subtype.ext (congrArg Subtype.val (τ.symm_apply_apply ⟨x.1, x.2⟩))
          right_inv := fun x ↦ Subtype.ext (congrArg Subtype.val (τ.apply_symm_apply ⟨x.1, x.2⟩))
          map_mul' := fun x y ↦ Subtype.ext (congrArg Subtype.val (τ.map_mul ⟨x.1, x.2⟩ ⟨y.1, y.2⟩))
          map_add' := fun x y ↦ Subtype.ext (congrArg Subtype.val (τ.map_add ⟨x.1, x.2⟩ ⟨y.1, y.2⟩))
          commutes' := fun a ↦ Subtype.ext <| congrArg (fun z : K ↦ (z : SeparableClosure F))
            (τ.commutes ⟨⟨a.1, hF'K a.2⟩,
              (IntermediateField.mem_restrict hF'K ⟨a.1, hF'K a.2⟩).mpr a.2⟩) }
      invFun := fun τ ↦
        { toFun := fun x ↦ ⟨(τ ⟨x.1, x.2⟩).1, (τ ⟨x.1, x.2⟩).2⟩
          invFun := fun x ↦ ⟨(τ.symm ⟨x.1, x.2⟩).1, (τ.symm ⟨x.1, x.2⟩).2⟩
          left_inv := fun x ↦ Subtype.ext (congrArg Subtype.val (τ.symm_apply_apply ⟨x.1, x.2⟩))
          right_inv := fun x ↦ Subtype.ext (congrArg Subtype.val (τ.apply_symm_apply ⟨x.1, x.2⟩))
          map_mul' := fun x y ↦ Subtype.ext (congrArg Subtype.val (τ.map_mul ⟨x.1, x.2⟩ ⟨y.1, y.2⟩))
          map_add' := fun x y ↦ Subtype.ext (congrArg Subtype.val (τ.map_add ⟨x.1, x.2⟩ ⟨y.1, y.2⟩))
          commutes' := fun a ↦ Subtype.ext <|
            congrArg (fun z : IntermediateField.extendScalars hF'K ↦ (z : SeparableClosure F))
              (τ.commutes ⟨(a : K).1, (IntermediateField.mem_restrict hF'K a).mp a.2⟩) }
      left_inv := fun _ ↦ by ext; rfl
      right_inv := fun _ ↦ by ext; rfl
      map_mul' := fun _ _ ↦ by ext; rfl }

private lemma isKleinFour_multiplicative_fin2_zmod2 :
    IsKleinFour (Multiplicative (Fin 2 → ZMod 2)) where
  card_four := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_fun, Nat.card_zmod, Nat.card_fin]; decide
  exponent_two := by
    have hdvd : Monoid.exponent (Multiplicative (Fin 2 → ZMod 2)) ∣ 2 := by
      rw [Monoid.exponent_dvd]; intro x; rw [orderOf_dvd_iff_pow_eq_one]
      apply Multiplicative.toAdd.injective; rw [toAdd_pow, toAdd_one, funext_iff]
      intro i; rw [Pi.smul_apply, two_nsmul]; exact zmod_two_add_self _
    refine (Nat.dvd_prime Nat.prime_two).mp hdvd |>.resolve_left fun h1 ↦ ?_
    rw [Monoid.exp_eq_one_iff, ← Finite.card_le_one_iff_subsingleton,
      Nat.card_congr Multiplicative.toAdd, Nat.card_fun, Nat.card_zmod, Nat.card_fin] at h1; omega

private lemma not_isMulCommutative_kummerField {F : Type*} [Field F]
    {F' : IntermediateField F (SeparableClosure F)} [IsGalois F F']
    {σ : Gal(F'/F)} {u₀ u₁ : F'ˣ} {r₀ : SeparableClosure F} (h2' : (2 : F') ≠ 0)
    (hr₀ : r₀ ^ 2 = algebraMap F' (SeparableClosure F) (u₀ : F'))
    (hu₁ : squareClass u₁ ≠ 0) (hu₀₁ : squareClass u₀ ≠ squareClass u₁)
    (hTu₀ : galActionSquareClass F' σ (squareClass u₀) = squareClass u₁)
    {K : IntermediateField F (SeparableClosure F)} [FiniteDimensional F K] [IsGalois F K]
    (hF'K : F' ≤ K) (hr₀K : r₀ ∈ K) : ¬ IsMulCommutative Gal(K/F) := by
  have _ : NeZero (2 : F') := ⟨h2'⟩; intro _
  let M_F' : IntermediateField F' (SeparableClosure F) := IntermediateField.adjoin F' {r₀}
  let M : IntermediateField F (SeparableClosure F) := M_F'.restrictScalars F
  have hMK : M ≤ K := fun y hy ↦ (IntermediateField.adjoin_simple_le_iff.mpr
    (hr₀K : r₀ ∈ IntermediateField.extendScalars hF'K) :
    M_F' ≤ IntermediateField.extendScalars hF'K) hy
  have hF'M : F' ≤ M := fun x hx ↦ M_F'.algebraMap_mem ⟨x, hx⟩
  let M_K : IntermediateField F K := IntermediateField.restrict hMK
  have _ : M_K.fixingSubgroup.Normal := Subgroup.normal_of_isMulCommutative _
  have _ : IsGalois F (IntermediateField.fixedField M_K.fixingSubgroup) :=
    IsGalois.of_fixedField_normal_subgroup M_K.fixingSubgroup
  have _ : IsGalois F M_K :=
    IsGalois.of_algEquiv (IntermediateField.equivOfEq (IsGalois.fixedField_fixingSubgroup M_K))
  have _ : IsGalois F M := IsGalois.of_algEquiv (IntermediateField.restrictAlgEquiv hMK).symm
  obtain ⟨σ_hat, hσ_hat⟩ := lift_gal_to_ext hF'M σ
  have hr₀M : r₀ ∈ M := IntermediateField.mem_adjoin_simple_self F' r₀
  let r' : SeparableClosure F := (σ_hat ⟨r₀, hr₀M⟩ : M)
  let u_σ : F'ˣ := Units.map σ.toMonoidHom u₀
  have hr'2 : r' ^ 2 = algebraMap F' (SeparableClosure F) (u_σ : F') := by
    have h1 : (⟨r₀, hr₀M⟩ : M) ^ 2 = ⟨((u₀ : F') : SeparableClosure F), hF'M u₀.val.2⟩ :=
      Subtype.ext hr₀
    have h2 := congrArg (fun y : M ↦ (y : SeparableClosure F)) (congrArg σ_hat h1)
    rw [map_pow] at h2
    change r' ^ 2 = ((σ_hat ⟨((u₀ : F') : SeparableClosure F), hF'M u₀.val.2⟩ : M) :
      SeparableClosure F) at h2
    rw [h2, hσ_hat ⟨(u₀ : F'), u₀.val.2⟩]; rfl
  obtain ⟨T, s, hs⟩ := TauCeti.Multiquadratic.squareClass_of_sq_mem_fintype
    (fun _ : Fin 1 ↦ (u₀ : F')) (fun _ ↦ r₀) (fun _ ↦ hr₀) hr'2
    ((show M_F' = IntermediateField.adjoin F' (Set.range (fun _ : Fin 1 ↦ r₀)) by
      rw [Set.range_const]) ▸ (σ_hat ⟨r₀, hr₀M⟩).2)
  have hs0 : s ≠ 0 := fun h0 ↦ u_σ.ne_zero (by rw [hs, h0]; simp)
  have hu₁_eq : squareClass u₁ = squareClass u_σ := by rw [← hTu₀, galActionSquareClass_apply]
  by_cases hT : (0 : Fin 1) ∈ T
  · rw [show T = {0} from Finset.ext fun i ↦ by fin_cases i; simp [hT],
      Finset.prod_singleton] at hs
    exact hu₀₁ <| ((squareClass_eq_iff_isSquare_mul _ _).mpr ⟨Units.mk0 s hs0 * u₀,
      Units.ext (by simp only [Units.val_mul, Units.val_mk0, hs]; ring)⟩).symm.trans hu₁_eq.symm
  · rw [show T = ∅ from Finset.eq_empty_of_forall_notMem fun i ↦ by fin_cases i; exact hT,
      Finset.prod_empty, mul_one] at hs
    exact hu₁ (hu₁_eq.trans <| (squareClass_eq_zero_iff u_σ).mpr
      ⟨Units.mk0 s hs0, Units.ext (by simpa [sq] using hs)⟩)

private lemma kummerField_mem_alternatingFour {F : Type*} [Field F] (h2 : (2 : F) ≠ 0)
    {F' : IntermediateField F (SeparableClosure F)} [FiniteDimensional F F'] [IsGalois F F']
    (hdeg : Module.finrank F F' = 3) {σ : Gal(F'/F)} (hσ : σ ≠ 1)
    {W : Submodule (ZMod 2) (SquareClassGroup F')} (hW : W ∈ invariantKernelSubspaces F F' σ) :
    let h2' : (2 : F') ≠ 0 := by
      simpa only [map_ofNat] using (map_ne_zero (algebraMap F F')).mpr h2
    kummerField F' h2' W ∈ galoisExtensionSet F (alternatingGroup (Fin 4)) ∧
      F' ≤ kummerField F' h2' W ∧
      squareSubmodule F' h2' (IntermediateField.extendScalars (le_kummerField F' h2' W)) = W := by
  have h2' : (2 : F') ≠ 0 := by simpa only [map_ofNat] using (map_ne_zero (algebraMap F F')).mpr h2
  have _ : NeZero (2 : F') := ⟨h2'⟩
  obtain ⟨u₀, u₁, r₀, r₁, hr₀, hr₁, hu₀, hu₁, hu₀₁, hTu₀, hWeq⟩ :=
    basis_of_invariantKernelSubspace h2 hdeg hσ hW
  let d : Fin 2 → F'ˣ := ![u₀, u₁]; let root : Fin 2 → SeparableClosure F := ![r₀, r₁]
  have hroot : ∀ i, root i ^ 2 = algebraMap F' (SeparableClosure F) (d i : F') := fun i ↦ by
    fin_cases i <;> simp [d, root, hr₀, hr₁]
  have hindep : ∀ S : Finset (Fin 2), S.Nonempty → ¬ IsSquare (∏ i ∈ S, (d i : F')) := by
    have hli : LinearIndependent (ZMod 2) (fun i ↦ squareClass (d i)) := by
      rw [show (fun i ↦ squareClass (d i)) = ![squareClass u₀, squareClass u₁] from
        funext fun i ↦ by fin_cases i <;> rfl]
      exact linearIndependent_pair_zmod_two hu₀ hu₁ hu₀₁
    intro S hS ⟨s, hs⟩
    have hprod_ne : ∏ i ∈ S, (d i : F') ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦ (d i).ne_zero
    exact (TauCeti.linearIndependent_squareClass_iff d).mp hli S hS
      ⟨Units.mk0 s (fun h0 ↦ hprod_ne (by simp [hs, h0])), Units.ext (by simpa [sq] using hs)⟩
  let K_F' := IntermediateField.adjoin F' (Set.range root)
  have hrange_root : Set.range root = {r₀, r₁} := by rw [range_fin_two]; rfl
  have hK_F'_eq : ⨆ z ∈ W, quadKummerF' F' h2' z = K_F' := by
    dsimp only [K_F']; rw [hWeq, iSup_quadKummerF'_span_pair F' h2' hr₀ hr₁, hrange_root]
  let K : IntermediateField F (SeparableClosure F) := kummerField F' h2' W
  have hK_eq : K = K_F'.restrictScalars F :=
    (kummerField_eq_restrictScalars F' h2' W).trans
      (congrArg (IntermediateField.restrictScalars F) hK_F'_eq)
  have hF'K : F' ≤ K := le_kummerField F' h2' W
  have hK_ext : IntermediateField.extendScalars hF'K = K_F' :=
    IntermediateField.ext fun y ↦ by rw [IntermediateField.mem_extendScalars, hK_eq]; rfl
  have hfin_ext : Module.finrank F' (IntermediateField.extendScalars hF'K) = 4 :=
    (IntermediateField.equivOfEq hK_ext).toLinearEquiv.finrank_eq.trans <| by
      simpa [K_F', Nat.card_eq_fintype_card] using
        TauCeti.Multiquadratic.finrank_adjoin_range hroot hindep
  have hK_deg : Module.finrank F K = 12 := by
    have ht := IntermediateField.finrank_bot_mul_relfinrank hF'K
    rw [IntermediateField.relfinrank_eq_finrank_of_le hF'K, hfin_ext, hdeg] at ht; exact ht.symm
  have _ : FiniteDimensional F K := Module.finite_of_finrank_pos (by rw [hK_deg]; decide)
  have _ : FiniteDimensional F' K_F' := TauCeti.Multiquadratic.finiteDimensional_adjoin_range hroot
  have hK_norm : Normal F K := by
    rw [show K = (IntermediateField.adjoin F' ({r₀, r₁} :
        Set (SeparableClosure F))).restrictScalars F by rw [hK_eq, ← hrange_root]]
    exact normal_kummerField_span_pair hdeg hσ hW.2.2 hr₀ hr₁ hWeq
  have _ : Algebra.IsSeparable F K :=
    Algebra.isSeparable_tower_bot_of_isSeparable F K (SeparableClosure F)
  have _ : IsGalois F K := ⟨⟩
  let H : Subgroup Gal(K/F) := (IntermediateField.restrict hF'K).fixingSubgroup
  have _ : IsGalois F (IntermediateField.restrict hF'K) :=
    IsGalois.of_algEquiv (IntermediateField.restrictAlgEquiv hF'K)
  have _ : H.Normal := inferInstance
  let eHK : H ≃* Gal(K_F'/F') := (fixingSubgroupEquivGalExtendScalars hF'K).trans
    (AlgEquiv.autCongr (IntermediateField.equivOfEq hK_ext.symm).symm)
  have _ : IsGalois F' K_F' := TauCeti.Multiquadratic.isGalois hroot
  have _ := isKleinFour_multiplicative_fin2_zmod2
  have hH_klein : IsKleinFour H :=
    MulEquiv.isKleinFour (eHK.trans (TauCeti.Multiquadratic.galoisGroupEquiv hroot hindep)).symm
  have hr₀K : r₀ ∈ K := by rw [hK_eq]; exact IntermediateField.subset_adjoin F' _ ⟨0, rfl⟩
  refine ⟨⟨inferInstance, nonempty_mulEquiv_alternatingFour_of_natCard_eq_twelve
    (by rw [IsGalois.card_aut_eq_finrank, hK_deg])
    (not_isMulCommutative_kummerField h2' hr₀ hu₁ hu₀₁ hTu₀ hF'K hr₀K) H hH_klein⟩, hF'K, ?_⟩
  rw [hK_ext, squareSubmodule_adjoin_range F' h2' hroot, hWeq]; rfl

private lemma alternatingFour_over_cubic_basis {F : Type*} [Field F] (h2 : (2 : F) ≠ 0)
    {F' : IntermediateField F (SeparableClosure F)} (hdeg : Module.finrank F F' = 3)
    {K : IntermediateField F (SeparableClosure F)}
    (hK : K ∈ galoisExtensionSet F (alternatingGroup (Fin 4))) (hF'K : F' ≤ K) :
    ∃ (d : Fin 2 → F'ˣ) (root : Fin 2 → SeparableClosure F),
      (∀ i, root i ^ 2 = algebraMap F' (SeparableClosure F) (d i : F')) ∧
      IntermediateField.extendScalars hF'K = IntermediateField.adjoin F' (Set.range root) ∧
      (∀ S : Finset (Fin 2), S.Nonempty → ¬ IsSquare (∏ i ∈ S, d i)) := by
  have _ : FiniteDimensional F K := finiteDimensional_of_mem_galoisExtensionSet hK
  obtain ⟨_, ⟨e⟩⟩ := hK
  let F'_K := IntermediateField.restrict hF'K
  let eF' : F' ≃ₐ[F] F'_K := IntermediateField.restrictAlgEquiv hF'K
  let H : Subgroup Gal(K/F) := F'_K.fixingSubgroup
  have hH_idx : H.index = 3 := by
    rw [← IntermediateField.finrank_eq_fixingSubgroup_index, ← eF'.toLinearEquiv.finrank_eq, hdeg]
  have hH_map_eq : H.map e.toMonoidHom = alternatingGroup.kleinFour (Fin 4) :=
    eq_kleinFour_of_index_eq_three_alternatingFour <|
      (show (H.map e.toMonoidHom).index =
        (H.map (e : Gal(K/F) →* alternatingGroup (Fin 4))).index from rfl).trans
        ((Subgroup.index_map_equiv H e).trans hH_idx)
  have hH_klein : IsKleinFour H := by
    have _ := alternatingGroup.kleinFour_isKleinFour (α := Fin 4) (by simp)
    exact MulEquiv.isKleinFour ((H.equivMapOfInjective e.toMonoidHom e.injective).trans
      (MulEquiv.subgroupCongr hH_map_eq)).symm
  have _ : IsGalois F'_K K := inferInstance; have _ : FiniteDimensional F'_K K := inferInstance
  have _ : NeZero (2 : F'_K) :=
    ⟨by simpa only [map_ofNat] using (map_ne_zero (algebraMap F F'_K)).mpr h2⟩
  have hK_deg : Module.finrank F'_K K = 4 := by
    rw [← IsGalois.card_aut_eq_finrank,
      Nat.card_congr F'_K.fixingSubgroupEquiv.symm.toEquiv, hH_klein.card_four]
  obtain ⟨n, d0, root0, hd0, hindep0, hadj0, hfin0⟩ :=
    TauCeti.Multiquadratic.exists_root_adjoin_range_eq_top (K := F'_K) (L := K)
      (by rw [Monoid.exponent_eq_of_mulEquiv F'_K.fixingSubgroupEquiv.symm, hH_klein.exponent_two])
  have hn2 : n = 2 := (Nat.pow_right_injective (by decide : 1 < 2)
    (by rw [hK_deg, show (4 : ℕ) = 2 ^ 2 by decide] at hfin0; exact hfin0)).symm
  subst hn2
  have hd_ne0 : ∀ i : Fin 2, d0 i ≠ 0 := fun i h0 ↦
    hindep0 {i} (Finset.singleton_nonempty i) (by simp [h0])
  let d : Fin 2 → F'ˣ := fun i ↦ Units.mk0 (eF'.symm (d0 i)) (by simp [hd_ne0 i])
  let root : Fin 2 → SeparableClosure F := fun i ↦ (root0 i : SeparableClosure F)
  have heF'_coe : ∀ a : F'_K, ((eF'.symm a : F') : SeparableClosure F) =
      ((a : K) : SeparableClosure F) := fun a ↦
    congrArg (fun b : F'_K ↦ ((b : K) : SeparableClosure F)) (eF'.apply_symm_apply a)
  have hroot : ∀ i, root i ^ 2 = algebraMap F' (SeparableClosure F) (d i : F') := fun i ↦ by
    change ((root0 i ^ 2 : K) : SeparableClosure F) = ((eF'.symm (d0 i) : F') : SeparableClosure F)
    rw [hd0 i, heF'_coe]; rfl
  have hx_sub : ∀ y : K, y ∈ IntermediateField.adjoin F'_K (Set.range root0) →
      (y : SeparableClosure F) ∈ IntermediateField.adjoin F' (Set.range root) := fun y hy ↦ by
    induction hy using IntermediateField.adjoin_induction with
    | mem z hz => obtain ⟨i, rfl⟩ := hz; exact IntermediateField.subset_adjoin F' _ ⟨i, rfl⟩
    | algebraMap a => exact heF'_coe a ▸
        (IntermediateField.adjoin F' (Set.range root)).algebraMap_mem (eF'.symm a)
    | add _ _ _ _ ihx ihy => exact (IntermediateField.adjoin F' (Set.range root)).add_mem ihx ihy
    | mul _ _ _ _ ihx ihy => exact (IntermediateField.adjoin F' (Set.range root)).mul_mem ihx ihy
    | inv _ _ ihx => exact (IntermediateField.adjoin F' (Set.range root)).inv_mem ihx
  refine ⟨d, root, hroot, le_antisymm (fun x hxK ↦ hx_sub ⟨x, hxK⟩ (hadj0 ▸ trivial))
    (IntermediateField.adjoin_le_iff.mpr (Set.range_subset_iff.mpr fun i ↦ (root0 i).2)), ?_⟩
  rintro S hS ⟨s, hs⟩; refine hindep0 S hS ⟨eF' s, ?_⟩
  have h1 := congrArg (fun z : F'ˣ ↦ eF' (z : F')) hs
  rw [show ((∏ i ∈ S, d i : F'ˣ) : F') = ∏ i ∈ S, (d i : F') by
    rw [← Units.coeHom_apply, map_prod]; rfl] at h1
  simpa only [map_prod, d, Units.val_mk0, AlgEquiv.apply_symm_apply, sq, Units.val_mul,
    map_mul] using h1

private lemma alternatingFour_over_cubic_props {F : Type*} [Field F] (h2 : (2 : F) ≠ 0)
    {F' : IntermediateField F (SeparableClosure F)} [FiniteDimensional F F'] [IsGalois F F']
    (hdeg : Module.finrank F F' = 3) {σ : Gal(F'/F)} (hσ : σ ≠ 1)
    {K : IntermediateField F (SeparableClosure F)}
    (hK : K ∈ galoisExtensionSet F (alternatingGroup (Fin 4))) (hF'K : F' ≤ K) :
    let h2' : (2 : F') ≠ 0 := by
      simpa only [map_ofNat] using (map_ne_zero (algebraMap F F')).mpr h2
    let W := squareSubmodule F' h2' (IntermediateField.extendScalars hF'K)
    W ∈ invariantKernelSubspaces F F' σ ∧ kummerField F' h2' W = K := by
  have h2' : (2 : F') ≠ 0 := by simpa only [map_ofNat] using (map_ne_zero (algebraMap F F')).mpr h2
  have _ : FiniteDimensional F K := finiteDimensional_of_mem_galoisExtensionSet hK
  have ⟨_, ⟨e⟩⟩ := hK
  obtain ⟨d, root, hroot, hK_F'_eq, hd_sq⟩ := alternatingFour_over_cubic_basis h2 hdeg hK hF'K
  let W := squareSubmodule F' h2' (IntermediateField.extendScalars hF'K)
  have hW_span : W = Submodule.span (ZMod 2) ({squareClass (d 0), squareClass (d 1)} : Set _) := by
    dsimp only [W]; rw [hK_F'_eq]; exact squareSubmodule_adjoin_range F' h2' hroot
  have hW_dim : Module.finrank (ZMod 2) W = 2 := by
    rw [hW_span]
    exact finrank_span_pair_zmod_two
      (fun h0 ↦ hd_sq {0} ⟨0, by simp⟩ ((squareClass_eq_zero_iff _).mp (by simpa using h0)))
      (fun h0 ↦ hd_sq {1} ⟨1, by simp⟩ ((squareClass_eq_zero_iff _).mp (by simpa using h0)))
      (fun h ↦ hd_sq {0, 1} ⟨0, by simp⟩ (by
        rw [Finset.prod_pair (by decide : (0 : Fin 2) ≠ 1)]
        exact (squareClass_eq_iff_isSquare_mul _ _).mp h.symm))
  have hW_inv : ∀ z ∈ W, galActionSquareClass F' σ z ∈ W := fun z hz ↦ by
    let u : F'ˣ := Additive.toMul (Quotient.out z)
    obtain ⟨r, hr⟩ := exists_sq_eq_sep F' h2' (u : F')
    have hrK : r ∈ K := mem_of_quadKummerF'_le hz (squareClass_toMul_out z) hr
    obtain ⟨σ_hat, hσ_hat⟩ := lift_gal_to_ext hF'K σ
    let r' : SeparableClosure F := (σ_hat ⟨r, hrK⟩ : K)
    have hr'2 : r' ^ 2 =
        algebraMap F' (SeparableClosure F) ((Units.map σ.toMonoidHom u : F'ˣ) : F') := by
      have h2 := congrArg (fun y : K ↦ (y : SeparableClosure F))
        (congrArg σ_hat (Subtype.ext hr :
          (⟨r, hrK⟩ : K) ^ 2 = ⟨((u : F') : SeparableClosure F), hF'K u.val.2⟩))
      rw [map_pow] at h2
      change r' ^ 2 = ((σ_hat ⟨((u : F') : SeparableClosure F), hF'K u.val.2⟩ : K) :
        SeparableClosure F) at h2
      rw [h2, hσ_hat ⟨(u : F'), u.val.2⟩]; rfl
    rw [mem_squareSubmodule_iff, ← squareClass_toMul_out z, galActionSquareClass_apply,
      quadKummerF'_squareClass_eq_adjoin F' h2' hr'2, IntermediateField.adjoin_simple_le_iff]
    exact (σ_hat ⟨r, hrK⟩).2
  have hW_inf_bot : W ⊓ LinearMap.range ((algebraMap F F').squareClassMap) = ⊥ := by
    rw [eq_bot_iff]; rintro z ⟨hzW, y, hy⟩; rw [Submodule.mem_bot]; by_contra hz0
    have hy0 : y ≠ 0 := fun h0 ↦ hz0 (by rw [← hy, h0, map_zero])
    let a : Fˣ := Additive.toMul (Quotient.out y)
    obtain ⟨r, hr⟩ := exists_sq_eq_sep F' h2' (algebraMap F F' (a : F))
    have hr_F : r ^ 2 = algebraMap F (SeparableClosure F) (a : F) := by
      simpa only [IsScalarTower.algebraMap_apply F F' (SeparableClosure F)] using hr
    have hu_eq : squareClass (Units.map (algebraMap F F').toMonoidHom a) = z := by
      rw [← hy, ← squareClass_toMul_out y, RingHom.squareClassMap_apply]
    have hMK : IntermediateField.adjoin F {r} ≤ K :=
      IntermediateField.adjoin_simple_le_iff.mpr (mem_of_quadKummerF'_le hzW hu_eq hr)
    refine not_index_eq_two_alternatingFour
      ((IntermediateField.restrict hMK).fixingSubgroup.map e.toMonoidHom) ?_
    refine (show ((IntermediateField.restrict hMK).fixingSubgroup.map e.toMonoidHom).index =
      ((IntermediateField.restrict hMK).fixingSubgroup.map
        (e : Gal(K/F) →* alternatingGroup (Fin 4))).index from rfl).trans ?_
    rw [Subgroup.index_map_equiv (IntermediateField.restrict hMK).fixingSubgroup e,
      ← IntermediateField.finrank_eq_fixingSubgroup_index,
      ← (IntermediateField.restrictAlgEquiv hMK).toLinearEquiv.finrank_eq,
      TauCeti.IntermediateField.finrank_adjoin_simple_eq_two_of_not_isSquare hr_F
        (not_isSquare_of_squareClass_ne_zero hy0)]
  have hW_ker : W ≤ LinearMap.ker (normSquareClass F F') := fun w hw ↦ by
    rw [LinearMap.mem_ker]
    have hin_inf : (algebraMap F F').squareClassMap (normSquareClass F F' w) ∈
        W ⊓ LinearMap.range ((algebraMap F F').squareClassMap) :=
      ⟨by rw [algebraMap_normSquareClass_eq_sum hdeg hσ w]
          exact W.add_mem (W.add_mem hw (hW_inv w hw)) (hW_inv _ (hW_inv w hw)), ⟨_, rfl⟩⟩
    rw [hW_inf_bot, Submodule.mem_bot] at hin_inf
    exact algebraMap_squareClassMap_injective F F' hdeg (hin_inf.trans (map_zero _).symm)
  refine ⟨⟨hW_dim, hW_ker, hW_inv⟩, ?_⟩
  change kummerField F' h2' W = K
  rw [kummerField_eq_restrictScalars, hW_span,
    iSup_quadKummerF'_span_pair F' h2' (hroot 0) (hroot 1), ← range_fin_two, ← hK_F'_eq]
  exact IntermediateField.extendScalars_restrictScalars hF'K

end AlternatingFourOverCubic

/-! ### 3. Proposition 4.2: counting `A₄`-extensions over finite extensions of `ℚ_[2]` -/

section AlternatingFourCount

private lemma ncard_alternatingFour_over_cubic
    (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [FinitePadicExtension F 2]
    {F' : IntermediateField F (SeparableClosure F)} (hF' : F' ∈ abelianExtensionSet F 3) :
    3 * {K ∈ galoisExtensionSet F (alternatingGroup (Fin 4)) | F' ≤ K}.ncard =
      2 ^ (2 * Module.finrank ℚ_[2] F) - 1 := by
  have _ : CharZero F := FinitePadicExtension.charZero F 2
  have h2 : (2 : F) ≠ 0 := by norm_num
  have h2' : (2 : F') ≠ 0 := by simpa only [map_ofNat] using (map_ne_zero (algebraMap F F')).mpr h2
  have hdeg : Module.finrank F F' = 3 := hF'.1
  have _ : FiniteDimensional F F' := Module.finite_of_finrank_pos (by omega)
  have _ : IsAbelianGalois F F' := hF'.2; have _ : IsGalois F F' := inferInstance
  have _ : Nontrivial Gal(F'/F) := Finite.one_lt_card_iff_nontrivial.mp
    (by rw [IsGalois.card_aut_eq_finrank, hdeg]; decide)
  obtain ⟨σ, hσ⟩ := exists_ne (1 : Gal(F'/F))
  let bij : invariantKernelSubspaces F F' σ ≃
      {K ∈ galoisExtensionSet F (alternatingGroup (Fin 4)) | F' ≤ K} :=
    { toFun := fun ⟨W, hW⟩ ↦
        have hp := kummerField_mem_alternatingFour h2 hdeg hσ hW
        ⟨kummerField F' h2' W, hp.1, hp.2.1⟩
      invFun := fun ⟨K, hK, hF'K⟩ ↦
        ⟨squareSubmodule F' h2' (IntermediateField.extendScalars hF'K),
          (alternatingFour_over_cubic_props h2 hdeg hσ hK hF'K).1⟩
      left_inv := fun ⟨W, hW⟩ ↦ Subtype.ext (kummerField_mem_alternatingFour h2 hdeg hσ hW).2.2
      right_inv := fun ⟨K, hK, hF'K⟩ ↦
        Subtype.ext (alternatingFour_over_cubic_props h2 hdeg hσ hK hF'K).2 }
  rw [show {K ∈ galoisExtensionSet F (alternatingGroup (Fin 4)) | F' ≤ K}.ncard =
      (invariantKernelSubspaces F F' σ).ncard by
    rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]; exact Nat.card_congr bij.symm]
  exact ncard_invariantKernelSubspaces F hF' hσ

private lemma three_dvd_two_pow_two_mul_sub_one (m : ℕ) : 3 ∣ 2 ^ (2 * m) - 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
      obtain ⟨k, hk⟩ := ih; have _ : 1 ≤ 2 ^ (2 * m) := Nat.one_le_two_pow
      have _ : 2 ^ (2 * (m + 1)) = 4 * 2 ^ (2 * m) := by rw [mul_add, pow_add]; ring
      exact ⟨4 * k + 1, by omega⟩

private lemma galoisExtensionCount_alternatingFour_eq_abelian_mul
    (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [FinitePadicExtension F 2] :
    galoisExtensionCount F (alternatingGroup (Fin 4)) =
      (abelianExtensionSet F 3).ncard * ((2 ^ (2 * Module.finrank ℚ_[2] F) - 1) / 3) := by
  rw [galoisExtensionCount_def]
  have hS_fin := finite_galoisExtensionSet_of_padic F 2 (alternatingGroup (Fin 4))
  have hT_fin := finite_abelianExtensionSet_of_padic F 2 (n := 3) (by decide)
  have hsum := ncard_eq_sum_fiberwise hS_fin hT_fin (cubicSubfieldOfAlternatingFour F)
    fun K hK ↦ cubicSubfieldOfAlternatingFour_mem_abelianExtensionSet F hK
  have hfib : ∀ F' ∈ hT_fin.toFinset, {K ∈ galoisExtensionSet F (alternatingGroup (Fin 4)) |
      cubicSubfieldOfAlternatingFour F K = F'}.ncard =
      (2 ^ (2 * Module.finrank ℚ_[2] F) - 1) / 3 := fun F' hF' ↦ by
    have hF'mem := hT_fin.mem_toFinset.mp hF'
    rw [show {K ∈ galoisExtensionSet F (alternatingGroup (Fin 4)) |
          cubicSubfieldOfAlternatingFour F K = F'} =
          {K ∈ galoisExtensionSet F (alternatingGroup (Fin 4)) | F' ≤ K} by
        ext K; simp only [Set.mem_ofPred_eq]
        exact and_congr_right fun hK ↦ cubicSubfieldOfAlternatingFour_eq_iff F hK hF'mem,
      ← ncard_alternatingFour_over_cubic F hF'mem, Nat.mul_div_right _ (by decide)]
  rw [hsum, Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul,
    ← Set.ncard_coe_finset hT_fin.toFinset, hT_fin.coe_toFinset]

/-- For any finite extension `F / ℚ_[2]` containing a primitive `3`-rd root of unity,
`ν(F, A₄) = 4 * (2 ^ (2 * m) - 1) / 3`, where `m = [F : ℚ_[2]]`. -/
theorem galoisExtensionCount_alternatingFour_of_isPrimitiveRoot
    (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [FinitePadicExtension F 2] (hμ : ∃ ζ : F, IsPrimitiveRoot ζ 3) :
    galoisExtensionCount F (alternatingGroup (Fin 4)) =
      4 * (2 ^ (2 * Module.finrank ℚ_[2] F) - 1) / 3 := by
  rw [galoisExtensionCount_alternatingFour_eq_abelian_mul F,
    abelianExtensionCount_three_of_ne_three_of_exists_isPrimitiveRoot F 2 (by decide) hμ,
    Nat.mul_div_assoc _ (three_dvd_two_pow_two_mul_sub_one _)]

/-- For any finite extension `F / ℚ_[2]` containing no primitive `3`-rd root of unity,
`ν(F, A₄) = (2 ^ (2 * m) - 1) / 3`, where `m = [F : ℚ_[2]]`. -/
theorem galoisExtensionCount_alternatingFour_of_not_isPrimitiveRoot
    (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [FinitePadicExtension F 2] (hμ : ¬ ∃ ζ : F, IsPrimitiveRoot ζ 3) :
    galoisExtensionCount F (alternatingGroup (Fin 4)) =
      (2 ^ (2 * Module.finrank ℚ_[2] F) - 1) / 3 := by
  rw [galoisExtensionCount_alternatingFour_eq_abelian_mul F,
    abelianExtensionCount_three_of_ne_three_of_not_exists_isPrimitiveRoot F 2 (by decide) hμ,
    one_mul]

/-- Combined `p = 2` count of `A₄`-Galois extensions of `F / ℚ_[2]`. -/
theorem galoisExtensionCount_alternatingFour_of_padicTwo
    (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [FinitePadicExtension F 2] [Decidable (∃ ζ : F, IsPrimitiveRoot ζ 3)] :
    galoisExtensionCount F (alternatingGroup (Fin 4)) =
      if ∃ ζ : F, IsPrimitiveRoot ζ 3 then 4 * (2 ^ (2 * Module.finrank ℚ_[2] F) - 1) / 3
      else (2 ^ (2 * Module.finrank ℚ_[2] F) - 1) / 3 := by
  split_ifs with hμ
  · exact galoisExtensionCount_alternatingFour_of_isPrimitiveRoot F hμ
  · exact galoisExtensionCount_alternatingFour_of_not_isPrimitiveRoot F hμ

end AlternatingFourCount

/-! ### 4. Product counting for `A₄ × ℤ/2ℤ` extensions -/

section ProductWithZModTwo

private lemma card_zmodTwo : Nat.card (Multiplicative (ZMod 2)) = 2 := by
  rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]

private lemma card_alternatingFour_eq : Nat.card (alternatingGroup (Fin 4)) = 12 := by
  rw [Nat.card_eq_fintype_card]; decide

private lemma card_alternatingFour_prod_zmodTwo :
    Nat.card (alternatingGroup (Fin 4) × Multiplicative (ZMod 2)) = 24 := by
  rw [Nat.card_prod, card_alternatingFour_eq, card_zmodTwo]

private lemma mem_galoisExtensionSet_zmodTwo_iff {F : Type*} [Field F]
    {E : IntermediateField F (SeparableClosure F)} :
    E ∈ galoisExtensionSet F (Multiplicative (ZMod 2)) ↔ Module.finrank F E = 2 := by
  refine ⟨fun hE ↦ ?_, fun hdeg ↦ ?_⟩
  · have _ : FiniteDimensional F E := finiteDimensional_of_mem_galoisExtensionSet hE
    obtain ⟨_, ⟨e⟩⟩ := hE
    rw [← IsGalois.card_aut_eq_finrank, Nat.card_congr e.toEquiv, card_zmodTwo]
  · have _ : FiniteDimensional F E := Module.finite_of_finrank_pos (by omega)
    have _ : Algebra.IsQuadraticExtension F E := ⟨hdeg⟩
    have hcard : Nat.card Gal(E/F) = 2 := by rw [IsGalois.card_aut_eq_finrank, hdeg]
    exact ⟨inferInstance, ⟨(zmodCyclicMulEquiv inferInstance).symm.trans
      (AddEquiv.toMultiplicative (ZMod.ringEquivCongr hcard).toAddEquiv)⟩⟩

private lemma galoisExtensionCount_zmodTwo_eq_card_squareClassGroup {F : Type*} [Field F]
    (h2 : (2 : F) ≠ 0) [Finite (SquareClassGroup F)] :
    galoisExtensionCount F (Multiplicative (ZMod 2)) = Nat.card (SquareClassGroup F) - 1 := by
  classical
  have _ : NeZero (2 : F) := ⟨h2⟩
  have _ : NeZero ((2 : ℕ) : SeparableClosure F) :=
    NeZero.nat_of_injective (algebraMap F (SeparableClosure F)).injective
  let aOf (z : SquareClassGroup F) : Fˣ := Additive.toMul (Quotient.out z)
  let rOf (z : SquareClassGroup F) : SeparableClosure F :=
    (IsSepClosed.exists_pow_nat_eq (algebraMap F (SeparableClosure F) (aOf z : F)) 2).choose
  have hrOf (z : SquareClassGroup F) :
      (rOf z) ^ 2 = algebraMap F (SeparableClosure F) (aOf z : F) :=
    (IsSepClosed.exists_pow_nat_eq (algebraMap F (SeparableClosure F) (aOf z : F)) 2).choose_spec
  let f : {z : SquareClassGroup F // z ≠ 0} → galoisExtensionSet F (Multiplicative (ZMod 2)) :=
    fun ⟨z, hz⟩ ↦ ⟨IntermediateField.adjoin F {rOf z}, mem_galoisExtensionSet_zmodTwo_iff.mpr
      (TauCeti.IntermediateField.finrank_adjoin_simple_eq_two_of_not_isSquare (hrOf z)
        (not_isSquare_of_squareClass_ne_zero hz))⟩
  have hbij : Function.Bijective f := ⟨fun ⟨z₁, _⟩ ⟨z₂, _⟩ h ↦ Subtype.ext <| by
      obtain ⟨c, hc⟩ := TauCeti.IntermediateField.isSquare_mul_of_adjoin_simple_eq
        (hrOf z₁) (hrOf z₂) (congrArg Subtype.val h)
      have hc0 : c ≠ 0 := fun h0 ↦ ((aOf z₁) * (aOf z₂)).ne_zero (by simp [hc, h0])
      exact (squareClass_toMul_out z₁).symm.trans <| ((squareClass_eq_iff_isSquare_mul _ _).mpr
        ⟨Units.mk0 c hc0, Units.ext (by simpa [sq] using hc)⟩).trans (squareClass_toMul_out z₂),
    fun ⟨E, hE⟩ ↦ by
      obtain ⟨x, _, hx_bot, ⟨b, hx2⟩, hadj⟩ :=
        TauCeti.IntermediateField.exists_sq_mem_range_adjoin_simple_eq_of_finrank_eq_two
          (mem_galoisExtensionSet_zmodTwo_iff.mp hE)
      have hb0 : b ≠ 0 := fun h0 ↦ hx_bot <| by
        rw [h0, map_zero, sq_eq_zero_iff] at hx2; exact hx2 ▸ zero_mem _
      have hnsq : ¬ IsSquare b := fun ⟨c, hc⟩ ↦ hx_bot <| by
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hx2.trans (by rw [hc, ← sq, map_pow])) with h | h
        · exact h ▸ IntermediateField.algebraMap_mem _ c
        · exact h ▸ neg_mem (IntermediateField.algebraMap_mem _ c)
      let u : Fˣ := Units.mk0 b hb0
      have hz0 : squareClass u ≠ 0 := fun h0 ↦ by
        obtain ⟨v, hv⟩ := (squareClass_eq_zero_iff u).mp h0
        exact hnsq ⟨v, by simpa [u, sq] using congrArg Units.val hv⟩
      obtain ⟨v, hv⟩ := (squareClass_eq_iff_isSquare_mul (aOf (squareClass u)) u).mp
        (squareClass_toMul_out (squareClass u))
      exact ⟨⟨squareClass u, hz0⟩, Subtype.ext <|
        (TauCeti.IntermediateField.adjoin_simple_eq_of_isSquare_mul (hrOf (squareClass u))
          hx2 (aOf (squareClass u)).ne_zero hb0
          ⟨v, by simpa [u, sq] using congrArg Units.val hv⟩).trans hadj⟩⟩
  let _ : Fintype (SquareClassGroup F) := Fintype.ofFinite _
  let eFin : {z : SquareClassGroup F // z ≠ 0} ≃
      {z : SquareClassGroup F // z ∈ Finset.univ.erase 0} := Equiv.subtypeEquivRight fun _ ↦ by simp
  rw [galoisExtensionCount_def, ← Nat.card_coe_set_eq, ← Nat.card_congr (Equiv.ofBijective f hbij),
    Nat.card_congr eFin, Nat.card_eq_fintype_card, Fintype.card_coe,
    Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, ← Nat.card_eq_fintype_card]

/-- For any finite extension `F / ℚ_[2]`, `ν(F, ℤ/2ℤ) = 4 * q ^ e - 1`, where `q = Nat.card 𝓀[F]`
and `e = absoluteRamificationIndex F 2`. -/
theorem galoisExtensionCount_zmodTwo_of_padicTwo
    (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [FinitePadicExtension F 2] :
    galoisExtensionCount F (Multiplicative (ZMod 2)) =
      4 * Nat.card 𝓀[F] ^ absoluteRamificationIndex F 2 - 1 := by
  have _ : CharZero F := FinitePadicExtension.charZero F 2; have h2 : (2 : F) ≠ 0 := by norm_num
  have hcard : Nat.card (SquareClassGroup F) =
      4 * Nat.card 𝓀[F] ^ absoluteRamificationIndex F 2 := by
    rw [TauCeti.natCard_squareClassGroup_eq_four_mul_pow_finrank h2 F, Module.finrank_self,
      pow_one, ← absoluteRamificationIndex_eq_natCastValuation F 2]
  have _ : Finite (SquareClassGroup F) := Nat.finite_of_card_ne_zero
    (hcard ▸ mul_ne_zero (by decide) (pow_ne_zero _ Nat.card_pos.ne'))
  rw [galoisExtensionCount_zmodTwo_eq_card_squareClassGroup h2, hcard]

private lemma eq_ker_fst_of_normal_card_two
    {M : Subgroup (alternatingGroup (Fin 4) × Multiplicative (ZMod 2))} [M.Normal]
    (hM : Nat.card M = 2) :
    M = (MonoidHom.fst (alternatingGroup (Fin 4)) (Multiplicative (ZMod 2))).ker := by
  let A₄ := alternatingGroup (Fin 4); let C₂ := Multiplicative (ZMod 2)
  let Z₂ := (MonoidHom.fst A₄ C₂).ker
  have hZ₂_card : Nat.card Z₂ = 2 := by
    rw [← show (MonoidHom.inr A₄ C₂).range = Z₂ by
        ext ⟨a, c⟩; change (∃ y, (1, y) = (a, c)) ↔ a = 1; simp [eq_comm],
      ← Nat.card_congr (MonoidHom.ofInjective (f := MonoidHom.inr A₄ C₂)
        (fun _ _ h ↦ (Prod.mk.inj h).2)).toEquiv, card_zmodTwo]
  refine Subgroup.eq_of_le_of_card_ge (fun m hm ↦ ?_) (by rw [hZ₂_card, hM])
  rcases eq_or_ne m 1 with rfl | hm1
  · exact Z₂.one_mem
  · classical
    let _ : Fintype M := Fintype.ofFinite M
    have huniv : ({1, ⟨m, hm⟩} : Finset M) = Finset.univ :=
      Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by
        rw [Finset.card_univ, ← Nat.card_eq_fintype_card, hM,
          Finset.card_pair (fun h ↦ hm1 (congrArg Subtype.val h.symm))])
    have ha_center : m.1 ∈ Subgroup.center A₄ := Subgroup.mem_center_iff.mpr fun x ↦ by
      let g : A₄ × C₂ := (x, 1)
      have hmem : (⟨g * m * g⁻¹, ‹M.Normal›.conj_mem m hm g⟩ : M) ∈ ({1, ⟨m, hm⟩} : Finset M) :=
        huniv.symm ▸ Finset.mem_univ _
      rcases Finset.mem_insert.mp hmem with h1 | hmeq
      · exact absurd (mul_left_cancel
          ((mul_inv_eq_one.mp (congrArg Subtype.val h1)).trans (mul_one g).symm)) hm1
      · exact congrArg Prod.fst (mul_inv_eq_iff_eq_mul.mp
          (congrArg Subtype.val (Finset.mem_singleton.mp hmeq)))
    rwa [alternatingGroup.center_eq_bot (by simp : 4 ≤ Nat.card (Fin 4)), Subgroup.mem_bot]
      at ha_center

private lemma index_ker_snd_eq_two :
    (MonoidHom.snd (alternatingGroup (Fin 4)) (Multiplicative (ZMod 2))).ker.index = 2 := by
  rw [Subgroup.index_ker, MonoidHom.range_eq_top.mpr Prod.snd_surjective, Subgroup.card_top,
    card_zmodTwo]

private lemma eq_ker_snd_of_index_two
    {H : Subgroup (alternatingGroup (Fin 4) × Multiplicative (ZMod 2))} (hH : H.index = 2) :
    H = (MonoidHom.snd (alternatingGroup (Fin 4)) (Multiplicative (ZMod 2))).ker := by
  let A₄ := alternatingGroup (Fin 4); let C₂ := Multiplicative (ZMod 2)
  let N₂ := (MonoidHom.snd A₄ C₂).ker; have _ : H.Normal := Subgroup.normal_of_index_eq_two hH
  let ψ : A₄ →* (A₄ × C₂) ⧸ H := (QuotientGroup.mk' H).comp (MonoidHom.inl A₄ C₂)
  have hdvd : ψ.ker.index ∣ 2 := by
    rw [Subgroup.index_eq_card, Nat.card_congr (QuotientGroup.quotientKerEquivRange ψ).toEquiv]
    exact (Subgroup.card_subgroup_dvd_card ψ.range).trans (by rw [← Subgroup.index_eq_card, hH])
  have hker_top : ψ.ker = ⊤ := Subgroup.index_eq_one.mp <|
    ((Nat.dvd_prime Nat.prime_two).mp hdvd).resolve_right (not_index_eq_two_alternatingFour ψ.ker)
  have hle : N₂ ≤ H := fun ⟨a, c⟩ hc ↦ by
    have hc1 : c = 1 := hc; subst hc1
    exact (QuotientGroup.eq_one_iff (a, 1)).mp (show a ∈ ψ.ker by rw [hker_top]; trivial)
  have hN₂_card : Nat.card N₂ = 12 := by
    have hm := N₂.index_mul_card
    rw [index_ker_snd_eq_two, card_alternatingFour_prod_zmodTwo] at hm; omega
  have hH_card : Nat.card H = 12 := by
    have hm := H.index_mul_card; rw [hH, card_alternatingFour_prod_zmodTwo] at hm; omega
  exact (Subgroup.eq_of_le_of_card_ge hle (by rw [hH_card, hN₂_card])).symm

private lemma existsUnique_subfields_of_mem_alternatingFour_prod_zmodTwo {F : Type*} [Field F]
    {K : IntermediateField F (SeparableClosure F)}
    (hK : K ∈ galoisExtensionSet F (alternatingGroup (Fin 4) × Multiplicative (ZMod 2))) :
    (∃! K₁ ∈ galoisExtensionSet F (alternatingGroup (Fin 4)), K₁ ≤ K) ∧
      (∃! K₂ ∈ galoisExtensionSet F (Multiplicative (ZMod 2)), K₂ ≤ K) := by
  let A₄ := alternatingGroup (Fin 4); let C₂ := Multiplicative (ZMod 2)
  have _ : FiniteDimensional F K := finiteDimensional_of_mem_galoisExtensionSet hK
  obtain ⟨_, ⟨e⟩⟩ := hK
  have hcardK : Nat.card Gal(K/F) = 24 := by
    rw [Nat.card_congr e.toEquiv, card_alternatingFour_prod_zmodTwo]
  let Z₂ := (MonoidHom.fst A₄ C₂).ker; let N₂ := (MonoidHom.snd A₄ C₂).ker
  refine ⟨?_, ?_⟩
  · let M := Z₂.comap e.toMonoidHom
    have _ : M.Normal := Subgroup.Normal.comap inferInstance e.toMonoidHom
    have hM_map : M.map e.toMonoidHom = Z₂ :=
      Subgroup.map_comap_eq_self_of_surjective e.surjective Z₂
    let K₁_K : IntermediateField F K := fixedField M
    let K₁ : IntermediateField F (SeparableClosure F) := lift K₁_K
    have _ : IsGalois F K₁_K := IsGalois.of_fixedField_normal_subgroup M
    have _ : IsGalois F K₁ := IsGalois.of_algEquiv (liftAlgEquiv K₁_K)
    refine ⟨K₁, ⟨⟨inferInstance, ⟨(AlgEquiv.autCongr (liftAlgEquiv K₁_K).symm).trans
      ((IsGalois.normalAutEquivQuotient M).symm.trans ((QuotientGroup.congr M Z₂ e hM_map).trans
        (QuotientGroup.quotientKerEquivOfSurjective (MonoidHom.fst A₄ C₂) Prod.fst_surjective)))⟩⟩,
      lift_le K₁_K⟩, fun K₁' ⟨hK₁', hK₁'K⟩ ↦ ?_⟩
    have _ : FiniteDimensional F K₁' := finiteDimensional_of_mem_galoisExtensionSet hK₁'
    have _ : IsGalois F K₁' := hK₁'.1; let E₁ : IntermediateField F K := restrict hK₁'K
    have _ : IsGalois F E₁ := IsGalois.of_algEquiv (restrictAlgEquiv hK₁'K)
    have _ : E₁.fixingSubgroup.Normal := inferInstance
    have hidx : E₁.fixingSubgroup.index = 12 := by
      obtain ⟨_, ⟨e₁'⟩⟩ := hK₁'
      rw [← finrank_eq_fixingSubgroup_index, ← (restrictAlgEquiv hK₁'K).toLinearEquiv.finrank_eq,
        ← IsGalois.card_aut_eq_finrank, Nat.card_congr e₁'.toEquiv, card_alternatingFour_eq]
    have hcard_fix : Nat.card E₁.fixingSubgroup = 2 := by
      have hm := E₁.fixingSubgroup.index_mul_card; rw [hidx, hcardK] at hm; omega
    let M' := E₁.fixingSubgroup.map e.toMonoidHom
    have _ : M'.Normal := Subgroup.Normal.map inferInstance e.toMonoidHom e.surjective
    have hcard_M' : Nat.card M' = 2 := by
      rw [← Nat.card_congr
        (E₁.fixingSubgroup.equivMapOfInjective e.toMonoidHom e.injective).toEquiv, hcard_fix]
    have hmap_eq : E₁.fixingSubgroup.map e.toMonoidHom = M.map e.toMonoidHom :=
      (eq_ker_fst_of_normal_card_two hcard_M').trans hM_map.symm
    simpa only [E₁, lift_restrict] using congrArg (lift (F := K)) (show E₁ = K₁_K by
      rw [← IsGalois.fixedField_fixingSubgroup E₁, Subgroup.map_injective e.injective hmap_eq])
  · let P := N₂.comap e.toMonoidHom
    have hP_map : P.map e.toMonoidHom = N₂ :=
      Subgroup.map_comap_eq_self_of_surjective e.surjective N₂
    have hP_idx : P.index = 2 := by
      rw [← Subgroup.index_map_equiv P e,
        show P.map (e : Gal(K/F) →* A₄ × C₂) = N₂ from hP_map, index_ker_snd_eq_two]
    let K₂_K : IntermediateField F K := fixedField P
    let K₂ : IntermediateField F (SeparableClosure F) := lift K₂_K
    have hK₂_deg : Module.finrank F K₂ = 2 := by
      rw [← (liftAlgEquiv K₂_K).toLinearEquiv.finrank_eq, finrank_eq_fixingSubgroup_index,
        fixingSubgroup_fixedField, hP_idx]
    refine ⟨K₂, ⟨mem_galoisExtensionSet_zmodTwo_iff.mpr hK₂_deg, lift_le K₂_K⟩,
      fun K₂' ⟨hK₂', hK₂'K⟩ ↦ ?_⟩
    let E₂ : IntermediateField F K := restrict hK₂'K
    have hidx : E₂.fixingSubgroup.index = 2 := by
      rw [← finrank_eq_fixingSubgroup_index, ← (restrictAlgEquiv hK₂'K).toLinearEquiv.finrank_eq,
        mem_galoisExtensionSet_zmodTwo_iff.mp hK₂']
    have hmap_idx : (E₂.fixingSubgroup.map e.toMonoidHom).index = 2 :=
      (show (E₂.fixingSubgroup.map e.toMonoidHom).index =
        (E₂.fixingSubgroup.map (e : Gal(K/F) →* A₄ × C₂)).index from rfl).trans
        ((Subgroup.index_map_equiv E₂.fixingSubgroup e).trans hidx)
    have hmap_eq : E₂.fixingSubgroup.map e.toMonoidHom = P.map e.toMonoidHom :=
      (eq_ker_snd_of_index_two hmap_idx).trans hP_map.symm
    simpa only [E₂, lift_restrict] using congrArg (lift (F := K)) (show E₂ = K₂_K by
      rw [← IsGalois.fixedField_fixingSubgroup E₂, Subgroup.map_injective e.injective hmap_eq])

private lemma sup_mem_alternatingFour_prod_zmodTwo {F : Type*} [Field F]
    {K₁ K₂ : IntermediateField F (SeparableClosure F)}
    (hK₁ : K₁ ∈ galoisExtensionSet F (alternatingGroup (Fin 4)))
    (hK₂ : K₂ ∈ galoisExtensionSet F (Multiplicative (ZMod 2))) :
    K₁ ⊔ K₂ ∈ galoisExtensionSet F (alternatingGroup (Fin 4) × Multiplicative (ZMod 2)) := by
  have _ : FiniteDimensional F K₁ := finiteDimensional_of_mem_galoisExtensionSet hK₁
  have _ : FiniteDimensional F K₂ := finiteDimensional_of_mem_galoisExtensionSet hK₂
  obtain ⟨_, ⟨e₁⟩⟩ := hK₁; obtain ⟨_, ⟨e₂⟩⟩ := hK₂
  have _ : FiniteDimensional F ↥(K₁ ⊔ K₂) := IntermediateField.finiteDimensional_sup K₁ K₂
  have _ : Normal F ↥(K₁ ⊔ K₂) := IntermediateField.normal_sup F (SeparableClosure F) K₁ K₂
  have _ : IsGalois F ↥(K₁ ⊔ K₂) := ⟨⟩
  let φ := IntermediateField.restrictNormalHomSupProd K₁ K₂
  have hinj : Function.Injective φ := IntermediateField.restrictNormalHomSupProd_injective K₁ K₂
  let φ₁ : Gal(↥(K₁ ⊔ K₂)/F) →* Gal(K₁/F) := (MonoidHom.fst _ _).comp φ
  let φ₂ : Gal(↥(K₁ ⊔ K₂)/F) →* Gal(K₂/F) := (MonoidHom.snd _ _).comp φ
  have hsurj₁ : Function.Surjective φ₁ := fun τ₁ ↦ by
    let _ : Algebra K₁ ↥(K₁ ⊔ K₂) := (IntermediateField.inclusion le_sup_left).toAlgebra
    obtain ⟨σ, hσ⟩ := AlgEquiv.restrictNormalHom_surjective ↥(K₁ ⊔ K₂) τ₁
    exact ⟨σ, by simp only [φ₁, φ, MonoidHom.comp_apply, MonoidHom.coe_fst,
      IntermediateField.restrictNormalHomSupProd_apply]; convert hσ⟩
  have hsurj₂ : Function.Surjective φ₂ := fun τ₂ ↦ by
    let _ : Algebra K₂ ↥(K₁ ⊔ K₂) := (IntermediateField.inclusion le_sup_right).toAlgebra
    obtain ⟨σ, hσ⟩ := AlgEquiv.restrictNormalHom_surjective ↥(K₁ ⊔ K₂) τ₂
    exact ⟨σ, by simp only [φ₂, φ, MonoidHom.comp_apply, MonoidHom.coe_snd,
      IntermediateField.restrictNormalHomSupProd_apply]; convert hσ⟩
  have hcard₁ : Nat.card Gal(K₁/F) = 12 := by
    rw [Nat.card_congr e₁.toEquiv, card_alternatingFour_eq]
  have hcard₂ : Nat.card Gal(K₂/F) = 2 := by rw [Nat.card_congr e₂.toEquiv, card_zmodTwo]
  have hidx₁ : φ₁.ker.index = 12 := by
    rw [Subgroup.index_ker, MonoidHom.range_eq_top.mpr hsurj₁, Subgroup.card_top, hcard₁]
  have hidx₂ : φ₂.ker.index = 2 := by
    rw [Subgroup.index_ker, MonoidHom.range_eq_top.mpr hsurj₂, Subgroup.card_top, hcard₂]
  have hnle : ¬ (φ₁.ker ≤ φ₂.ker) := fun hle ↦ by
    have hm := Subgroup.index_map φ₂.ker φ₁
    rw [sup_eq_left.mpr hle, hidx₂, MonoidHom.range_eq_top.mpr hsurj₁, Subgroup.index_top,
      mul_one] at hm
    exact not_index_eq_two_alternatingFour _
      ((Subgroup.index_map_equiv (φ₂.ker.map φ₁) e₁).trans hm)
  obtain ⟨g, hg₁, hg₂⟩ := Set.not_subset.mp hnle
  have _ : Finite (Gal(K₁/F) × Gal(K₂/F)) :=
    Nat.finite_of_card_ne_zero (by rw [Nat.card_prod, hcard₁, hcard₂]; decide)
  have _ : Finite Gal(↥(K₁ ⊔ K₂)/F) := Finite.of_injective φ hinj
  have _ : Nontrivial φ₁.ker := ⟨⟨⟨g, hg₁⟩, 1, fun h1 ↦
    hg₂ (by rw [show g = 1 from congrArg Subtype.val h1]; exact φ₂.ker.one_mem)⟩⟩
  have hker_ge : 2 ≤ Nat.card φ₁.ker := Finite.one_lt_card
  have hcard_ge : 24 ≤ Nat.card Gal(↥(K₁ ⊔ K₂)/F) := by
    have hm := φ₁.ker.index_mul_card; rw [hidx₁] at hm; omega
  let _ : Fintype Gal(↥(K₁ ⊔ K₂)/F) := Fintype.ofFinite _
  let _ : Fintype (Gal(K₁/F) × Gal(K₂/F)) := Fintype.ofFinite _
  have hcard_prod : Fintype.card (Gal(K₁/F) × Gal(K₂/F)) = 24 := by
    rw [← Nat.card_eq_fintype_card, Nat.card_prod, hcard₁, hcard₂]
  have hle : Fintype.card Gal(↥(K₁ ⊔ K₂)/F) ≤ 24 :=
    hcard_prod ▸ Fintype.card_le_of_injective φ hinj
  have hge : 24 ≤ Fintype.card Gal(↥(K₁ ⊔ K₂)/F) := by rwa [← Nat.card_eq_fintype_card]
  exact ⟨inferInstance, ⟨(MulEquiv.ofBijective φ ((Fintype.bijective_iff_injective_and_card φ).mpr
    ⟨hinj, (le_antisymm hle hge).trans hcard_prod.symm⟩)).trans (e₁.prodCongr e₂)⟩⟩

/-- Taking the compositum `K₁ ⊔ K₂` puts `(A₄ × ℤ/2ℤ)`-Galois extensions of `F` in bijection with
pairs `(K₁, K₂)` of an `A₄`-Galois extension and a `(ℤ/2ℤ)`-Galois extension of `F`, so
`ν(F, A₄ × ℤ/2ℤ) = ν(F, A₄) * ν(F, ℤ/2ℤ)`. -/
theorem galoisExtensionCount_alternatingFour_prod_zmodTwo (F : Type*) [Field F] :
    galoisExtensionCount F (alternatingGroup (Fin 4) × Multiplicative (ZMod 2)) =
      galoisExtensionCount F (alternatingGroup (Fin 4)) *
        galoisExtensionCount F (Multiplicative (ZMod 2)) := by
  classical
  let A₄ := alternatingGroup (Fin 4); let C₂ := Multiplicative (ZMod 2)
  let bij : galoisExtensionSet F (A₄ × C₂) ≃
      galoisExtensionSet F A₄ × galoisExtensionSet F C₂ :=
    { toFun := fun ⟨K, hK⟩ ↦
        let hEx := existsUnique_subfields_of_mem_alternatingFour_prod_zmodTwo hK
        (⟨hEx.1.choose, hEx.1.choose_spec.1.1⟩, ⟨hEx.2.choose, hEx.2.choose_spec.1.1⟩)
      invFun := fun ⟨⟨K₁, hK₁⟩, ⟨K₂, hK₂⟩⟩ ↦
        ⟨K₁ ⊔ K₂, sup_mem_alternatingFour_prod_zmodTwo hK₁ hK₂⟩
      left_inv := fun ⟨K, hK⟩ ↦ Subtype.ext <| by
        dsimp only
        let hEx := existsUnique_subfields_of_mem_alternatingFour_prod_zmodTwo hK
        have hsub : hEx.1.choose ⊔ hEx.2.choose ≤ K :=
          sup_le hEx.1.choose_spec.1.2 hEx.2.choose_spec.1.2
        have hdeg_sup : Module.finrank F ↥(hEx.1.choose ⊔ hEx.2.choose) = 24 :=
          mem_extensionSet_iff.mp (galoisExtensionSet_subset_extensionSet
            card_alternatingFour_prod_zmodTwo
            (sup_mem_alternatingFour_prod_zmodTwo hEx.1.choose_spec.1.1 hEx.2.choose_spec.1.1))
        have hdeg_K : Module.finrank F K = 24 := mem_extensionSet_iff.mp
          (galoisExtensionSet_subset_extensionSet card_alternatingFour_prod_zmodTwo hK)
        have _ : FiniteDimensional F K := finiteDimensional_of_mem_galoisExtensionSet hK
        exact IntermediateField.eq_of_le_of_finrank_eq hsub (hdeg_sup.trans hdeg_K.symm)
      right_inv := fun ⟨⟨K₁, hK₁⟩, ⟨K₂, hK₂⟩⟩ ↦ by
        let hEx := existsUnique_subfields_of_mem_alternatingFour_prod_zmodTwo
          (sup_mem_alternatingFour_prod_zmodTwo hK₁ hK₂)
        exact Prod.ext (Subtype.ext (hEx.1.choose_spec.2 K₁ ⟨hK₁, le_sup_left⟩).symm)
          (Subtype.ext (hEx.2.choose_spec.2 K₂ ⟨hK₂, le_sup_right⟩).symm) }
  rw [galoisExtensionCount_def, galoisExtensionCount_def, galoisExtensionCount_def,
    ← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq,
    Nat.card_congr bij, Nat.card_prod]

private lemma orbit_sum_calc {q e m c n : ℕ} (hqe : q ^ e = 2 ^ m)
    (hn : 3 * n = c * (2 ^ (2 * m) - 1)) :
    3 * n + 3 * (n * (4 * q ^ e - 1)) = c * (4 * q ^ (3 * e) - 4 * q ^ e) := by
  have hq3e : q ^ (3 * e) = (2 ^ m) ^ 3 := by rw [mul_comm 3 e, pow_mul, hqe]
  have h2m : 2 ^ (2 * m) = (2 ^ m) ^ 2 := by rw [mul_comm 2 m, pow_mul]
  have hm1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  calc
    3 * n + 3 * (n * (4 * q ^ e - 1)) = (3 * n) * (1 + (4 * q ^ e - 1)) := by ring
    _ = c * (2 ^ (2 * m) - 1) * (4 * 2 ^ m) := by rw [hn, hqe]; congr 1; omega
    _ = c * (4 * q ^ (3 * e) - 4 * q ^ e) := by
      rw [hq3e, hqe, h2m]
      zify [show 1 ≤ (2 ^ m) ^ 2 by nlinarith, show 4 * 2 ^ m ≤ 4 * (2 ^ m) ^ 3 by nlinarith]
      ring

/-- When `F / ℚ_[2]` contains no primitive `3`-rd root of unity,
`3 * ν(F, A₄) + 3 * ν(F, A₄ × ℤ/2ℤ) = 4 * q ^ (3 * e) - 4 * q ^ e`, where `q = Nat.card 𝓀[F]` and
`e = absoluteRamificationIndex F 2`. -/
theorem three_mul_galoisExtensionCount_alternatingFour_add_prod_of_not_isPrimitiveRoot
    (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [FinitePadicExtension F 2]
    (hμ : ¬ ∃ ζ : F, IsPrimitiveRoot ζ 3) :
    3 * galoisExtensionCount F (alternatingGroup (Fin 4)) +
        3 * galoisExtensionCount F (alternatingGroup (Fin 4) × Multiplicative (ZMod 2)) =
      4 * Nat.card 𝓀[F] ^ (3 * absoluteRamificationIndex F 2) -
        4 * Nat.card 𝓀[F] ^ absoluteRamificationIndex F 2 := by
  rw [galoisExtensionCount_alternatingFour_prod_zmodTwo F, galoisExtensionCount_zmodTwo_of_padicTwo,
    ← one_mul (4 * Nat.card 𝓀[F] ^ (3 * absoluteRamificationIndex F 2) - _)]
  refine orbit_sum_calc (natCard_residueField_pow_absoluteRamificationIndex_eq F 2) ?_
  rw [one_mul, galoisExtensionCount_alternatingFour_of_not_isPrimitiveRoot F hμ,
    Nat.mul_div_cancel' (three_dvd_two_pow_two_mul_sub_one _)]

/-- When `F / ℚ_[2]` contains a primitive `3`-rd root of unity,
`3 * ν(F, A₄) + 3 * ν(F, A₄ × ℤ/2ℤ) = 4 * (4 * q ^ (3 * e) - 4 * q ^ e)`, where
`q = Nat.card 𝓀[F]` and `e = absoluteRamificationIndex F 2`. -/
theorem three_mul_galoisExtensionCount_alternatingFour_add_prod_of_isPrimitiveRoot
    (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [FinitePadicExtension F 2]
    (hμ : ∃ ζ : F, IsPrimitiveRoot ζ 3) :
    3 * galoisExtensionCount F (alternatingGroup (Fin 4)) +
        3 * galoisExtensionCount F (alternatingGroup (Fin 4) × Multiplicative (ZMod 2)) =
      4 * (4 * Nat.card 𝓀[F] ^ (3 * absoluteRamificationIndex F 2) -
        4 * Nat.card 𝓀[F] ^ absoluteRamificationIndex F 2) := by
  rw [galoisExtensionCount_alternatingFour_prod_zmodTwo F, galoisExtensionCount_zmodTwo_of_padicTwo]
  refine orbit_sum_calc (natCard_residueField_pow_absoluteRamificationIndex_eq F 2) ?_
  rw [galoisExtensionCount_alternatingFour_of_isPrimitiveRoot F hμ,
    Nat.mul_div_cancel' (dvd_mul_of_dvd_right (three_dvd_two_pow_two_mul_sub_one _) 4)]

end ProductWithZModTwo

end Papers.arxiv_2207_06575

end
