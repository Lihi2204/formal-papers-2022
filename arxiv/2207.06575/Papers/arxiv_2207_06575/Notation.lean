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

public import PaperLib.NumberTheory.LocalField.BoundedDegree
public import PaperLib.NumberTheory.LocalField.Classification
public import Mathlib.Data.Set.Card
public import Mathlib.FieldTheory.Galois.Abelian
public import Mathlib.FieldTheory.IntermediateField.Basic
public import Mathlib.GroupTheory.SpecificGroups.Alternating

import Mathlib.GroupTheory.IsPerfect
import Mathlib.GroupTheory.Solvable
import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
import TauCeti.FieldTheory.Galois.GaloisClosure
import TauCeti.GroupTheory.Solvable
import TauCeti.NumberTheory.LocalField.Solvable

/-!
# Notation, Basic Finiteness, and Galois Closure Lemmas for Local Field Extensions

This module sets up the counting notation and foundational lemmas for Galois extensions of
nonarchimedean local fields, following Section 1 and Section 2 of Da-sheng Wei and Chun-gang Ji,
"On the number of certain Galois extensions of local fields" (`arXiv:2207.06575v1`).

## Main declarations

* `Papers.«arxiv-2207.06575».extensionSet`: the set of subextensions of `SeparableClosure F` of
  degree `n` over `F` (`M(n)`).
* `Papers.«arxiv-2207.06575».abelianExtensionSet`: the set of abelian Galois subextensions of
  degree `n` over `F` (`Ab(n)`).
* `Papers.«arxiv-2207.06575».galoisExtensionSet`: the set of Galois subextensions of
  `SeparableClosure F` with Galois group isomorphic to `G` (`M(G)`).
* `Papers.«arxiv-2207.06575».galoisExtensionCount`: the number `ν(F, G)` of `G`-Galois
  extensions of `F` inside `SeparableClosure F`.
* `Papers.«arxiv-2207.06575».finite_extensionSet`,
  `Papers.«arxiv-2207.06575».finite_abelianExtensionSet`,
  `Papers.«arxiv-2207.06575».finite_galoisExtensionSet`: finiteness of `M(n)`, `Ab(n)`, and
  `M(G)` for nonarchimedean local fields when the degree or group order is nonzero in `F`.
* `Papers.«arxiv-2207.06575».natCard_residueField_pow_absoluteRamificationIndex_eq`,
  `Papers.«arxiv-2207.06575».residueField_zmod_finrank_mul_absoluteRamificationIndex_eq`:
  local-field invariant bridges `q ^ e = p ^ m` and `f * e = m`.
* `Papers.«arxiv-2207.06575».galoisExtensionSet_perm_eq_empty`,
  `Papers.«arxiv-2207.06575».galoisExtensionCount_perm_eq_zero`,
  `Papers.«arxiv-2207.06575».galoisExtensionSet_alternating_eq_empty`,
  `Papers.«arxiv-2207.06575».galoisExtensionCount_alternating_eq_zero`: nonexistence of `S_n`- and
  `A_n`-Galois extensions of nonarchimedean local fields for `n ≥ 5`.
* `Papers.«arxiv-2207.06575».fixingSubgroup_normalClosure_fixedField`,
  `Papers.«arxiv-2207.06575».normalClosure_fixedField_eq`,
  `Papers.«arxiv-2207.06575».galoisClosure_subfield_galEquiv`: Galois closure of fixed fields and
  the normal core correspondence.

## Source correspondence

* `main.tex`:
  - Section 1 (Introduction): `extensionSet`, `abelianExtensionSet`, `galoisExtensionSet`,
    `galoisExtensionCount`, `natCard_residueField_pow_absoluteRamificationIndex_eq`,
    `residueField_zmod_finrank_mul_absoluteRamificationIndex_eq`.
  - Section 2, Lemma 1: `galoisExtensionSet_perm_eq_empty`, `galoisExtensionCount_perm_eq_zero`,
    `galoisExtensionSet_alternating_eq_empty`, `galoisExtensionCount_alternating_eq_zero`.
  - Section 2, Lemma 2: `fixingSubgroup_normalClosure_fixedField`,
    `normalClosure_fixedField_eq`, `normalClosure_eq_iff_normalCore_eq_bot`,
    `galoisClosure_subfield_galEquiv`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2207_06575

open ValuativeRel TauCeti IntermediateField

/-! ### 1. Extension sets and counting notation -/

section ExtensionSets

/-- The set of intermediate fields of `SeparableClosure F / F` of degree `n`. -/
@[expose] noncomputable def extensionSet (F : Type*) [Field F] (n : ℕ) :
    Set (IntermediateField F (SeparableClosure F)) :=
  {L | Module.finrank F L = n}

/-- Definitional formula for `extensionSet`. -/
theorem extensionSet_def (F : Type*) [Field F] (n : ℕ) :
    extensionSet F n =
      {L : IntermediateField F (SeparableClosure F) | Module.finrank F L = n} := rfl

/-- Membership characterization for `extensionSet`. -/
@[simp, grind =]
theorem mem_extensionSet_iff {F : Type*} [Field F] {n : ℕ}
    {L : IntermediateField F (SeparableClosure F)} :
    L ∈ extensionSet F n ↔ Module.finrank F L = n := Iff.rfl

/-- The set of abelian Galois intermediate fields of `SeparableClosure F / F` of degree `n`. -/
@[expose] noncomputable def abelianExtensionSet (F : Type*) [Field F] (n : ℕ) :
    Set (IntermediateField F (SeparableClosure F)) :=
  {L | Module.finrank F L = n ∧ IsAbelianGalois F L}

/-- Definitional formula for `abelianExtensionSet`. -/
theorem abelianExtensionSet_def (F : Type*) [Field F] (n : ℕ) :
    abelianExtensionSet F n =
      {L : IntermediateField F (SeparableClosure F) |
        Module.finrank F L = n ∧ IsAbelianGalois F L} := rfl

/-- Membership characterization for `abelianExtensionSet`. -/
@[simp, grind =]
theorem mem_abelianExtensionSet_iff {F : Type*} [Field F] {n : ℕ}
    {L : IntermediateField F (SeparableClosure F)} :
    L ∈ abelianExtensionSet F n ↔ Module.finrank F L = n ∧ IsAbelianGalois F L := Iff.rfl

/-- Every abelian extension of degree `n` belongs to `extensionSet F n`. -/
theorem abelianExtensionSet_subset_extensionSet (F : Type*) [Field F] (n : ℕ) :
    abelianExtensionSet F n ⊆ extensionSet F n :=
  fun _ hL ↦ hL.1

/-- The set of Galois intermediate fields of `SeparableClosure F / F` with Galois group isomorphic
to `G`. -/
@[expose] def galoisExtensionSet (F : Type*) [Field F] (G : Type*) [Group G] :
    Set (IntermediateField F (SeparableClosure F)) :=
  {L | IsGalois F L ∧ Nonempty (Gal(L/F) ≃* G)}

/-- Definitional formula for `galoisExtensionSet`. -/
theorem galoisExtensionSet_def (F : Type*) [Field F] (G : Type*) [Group G] :
    galoisExtensionSet F G =
      {L : IntermediateField F (SeparableClosure F) |
        IsGalois F L ∧ Nonempty (Gal(L/F) ≃* G)} := rfl

/-- Membership characterization for `galoisExtensionSet`. -/
@[simp, grind =]
theorem mem_galoisExtensionSet_iff {F : Type*} [Field F] {G : Type*} [Group G]
    {L : IntermediateField F (SeparableClosure F)} :
    L ∈ galoisExtensionSet F G ↔ IsGalois F L ∧ Nonempty (Gal(L/F) ≃* G) := Iff.rfl

/-- Any Galois extension in `galoisExtensionSet F G` for a finite group `G` is finite-dimensional
over `F`. -/
theorem finiteDimensional_of_mem_galoisExtensionSet {F : Type*} [Field F] {G : Type*} [Group G]
    [Finite G] {L : IntermediateField F (SeparableClosure F)} (hL : L ∈ galoisExtensionSet F G) :
    FiniteDimensional F L := by
  obtain ⟨hgal, ⟨e⟩⟩ := hL
  have : Finite Gal(L/F) := Finite.of_equiv G e.symm.toEquiv
  exact IsGalois.finiteDimensional_of_finite F L

/-- Every `G`-Galois extension of `F` for a finite group `G` of order `n` belongs to
`extensionSet F n`. -/
theorem galoisExtensionSet_subset_extensionSet {F : Type*} [Field F] {G : Type*} [Group G]
    [Finite G] {n : ℕ} (hcard : Nat.card G = n) :
    galoisExtensionSet F G ⊆ extensionSet F n := by
  intro L hL
  have hfin : FiniteDimensional F L := finiteDimensional_of_mem_galoisExtensionSet hL
  obtain ⟨hgal, ⟨e⟩⟩ := hL
  rw [mem_extensionSet_iff, ← IsGalois.card_aut_eq_finrank, Nat.card_congr e.toEquiv, hcard]

/-- The number of Galois extensions of `F` inside `SeparableClosure F` with Galois group
isomorphic to `G`. -/
@[expose] noncomputable def galoisExtensionCount (F : Type*) [Field F] (G : Type*) [Group G] : ℕ :=
  (galoisExtensionSet F G).ncard

/-- Definitional formula for `galoisExtensionCount`. -/
theorem galoisExtensionCount_def (F : Type*) [Field F] (G : Type*) [Group G] :
    galoisExtensionCount F G = (galoisExtensionSet F G).ncard := rfl

/-- Isomorphic groups yield the same set of Galois extensions. -/
theorem galoisExtensionSet_congr {F : Type*} [Field F] {G H : Type*} [Group G] [Group H]
    (e : G ≃* H) :
    galoisExtensionSet F G = galoisExtensionSet F H := by
  ext L
  simp only [mem_galoisExtensionSet_iff]
  exact and_congr_right fun _ ↦
    ⟨fun ⟨φ⟩ ↦ ⟨φ.trans e⟩, fun ⟨ψ⟩ ↦ ⟨ψ.trans e.symm⟩⟩

/-- Isomorphic groups have the same Galois extension count. -/
theorem galoisExtensionCount_congr {F : Type*} [Field F] {G H : Type*} [Group G] [Group H]
    (e : G ≃* H) :
    galoisExtensionCount F G = galoisExtensionCount F H := by
  rw [galoisExtensionCount_def, galoisExtensionCount_def, galoisExtensionSet_congr e]

end ExtensionSets

/-! ### 2. Finiteness and local-field invariant bridges -/

section FinitenessAndInvariants

/-- For a nonarchimedean local field `F`, there are only finitely many extensions of degree `n > 0`
inside `SeparableClosure F` whenever `(n : F) ≠ 0`. -/
theorem finite_extensionSet (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {n : ℕ} (hn : 0 < n) (hnF : (n : F) ≠ 0) :
    (extensionSet F n).Finite := by
  rw [extensionSet_def]
  exact TauCeti.finite_intermediateField_separableClosure_finrank_eq F hn hnF

/-- For a nonarchimedean local field `F`, there are only finitely many abelian Galois extensions of
degree `n > 0` inside `SeparableClosure F` whenever `(n : F) ≠ 0`. -/
theorem finite_abelianExtensionSet (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {n : ℕ} (hn : 0 < n) (hnF : (n : F) ≠ 0) :
    (abelianExtensionSet F n).Finite :=
  (finite_extensionSet F hn hnF).subset (abelianExtensionSet_subset_extensionSet F n)

/-- For a nonarchimedean local field `F` and a finite group `G`, there are only finitely many
`G`-Galois extensions inside `SeparableClosure F` whenever `(Nat.card G : F) ≠ 0`. -/
theorem finite_galoisExtensionSet (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (G : Type*) [Group G] [Finite G]
    (hcardF : ((Nat.card G : ℕ) : F) ≠ 0) :
    (galoisExtensionSet F G).Finite :=
  (finite_extensionSet F Nat.card_pos hcardF).subset (galoisExtensionSet_subset_extensionSet rfl)

/-- For a finite extension `F` of `ℚ_[p]` with residue field `k`,
`|k| ^ e(F/ℚ_[p]) = p ^ [F:ℚ_[p]]`. -/
theorem natCard_residueField_pow_absoluteRamificationIndex_eq
    (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (p : ℕ) [Fact p.Prime] [FinitePadicExtension F p] :
    Nat.card 𝓀[F] ^ absoluteRamificationIndex F p = p ^ Module.finrank ℚ_[p] F := by
  rw [TauCeti.natCard_residueField ℚ_[p] F, Padic.natCard_residueField p, ← pow_mul,
    mul_comm, ← TauCeti.finrank_over_padic_eq_ramification_mul_inertia F p]

/-- For a finite extension `F` of `ℚ_[p]` with residue field `k`,
`[k : 𝔽_p] * e(F/ℚ_[p]) = [F : ℚ_[p]]`. -/
theorem residueField_zmod_finrank_mul_absoluteRamificationIndex_eq
    (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (p : ℕ) [Fact p.Prime] [FinitePadicExtension F p] [Module (ZMod p) 𝓀[F]] :
    Module.finrank (ZMod p) 𝓀[F] * absoluteRamificationIndex F p = Module.finrank ℚ_[p] F := by
  let _ : CharP 𝓀[F] p := TauCeti.charP_residueField F p
  rw [TauCeti.finrank_zmod_residueField_eq_absoluteInertiaDegree F p,
    ← TauCeti.inertiaDegree_padic_eq_absoluteInertiaDegree F p, mul_comm,
    ← TauCeti.finrank_over_padic_eq_ramification_mul_inertia F p]

/-- Any finite extension `F` of `ℚ_[p]` has only finitely many subextensions of degree `n > 0` in
`SeparableClosure F`. -/
theorem finite_extensionSet_of_padic
    (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (p : ℕ) [Fact p.Prime] [FinitePadicExtension F p] {n : ℕ} (hn : 0 < n) :
    (extensionSet F n).Finite := by
  have := FinitePadicExtension.charZero F p
  exact finite_extensionSet F hn (Nat.cast_ne_zero.mpr hn.ne')

/-- Any finite extension `F` of `ℚ_[p]` has only finitely many abelian Galois subextensions of
degree `n > 0` in `SeparableClosure F`. -/
theorem finite_abelianExtensionSet_of_padic
    (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (p : ℕ) [Fact p.Prime] [FinitePadicExtension F p] {n : ℕ} (hn : 0 < n) :
    (abelianExtensionSet F n).Finite :=
  (finite_extensionSet_of_padic F p hn).subset (abelianExtensionSet_subset_extensionSet F n)

/-- Any finite extension `F` of `ℚ_[p]` has only finitely many `G`-Galois subextensions in
`SeparableClosure F` for any finite group `G`. -/
theorem finite_galoisExtensionSet_of_padic
    (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (p : ℕ) [Fact p.Prime] [FinitePadicExtension F p] (G : Type*) [Group G] [Finite G] :
    (galoisExtensionSet F G).Finite := by
  have := FinitePadicExtension.charZero F p
  exact finite_galoisExtensionSet F G (Nat.cast_ne_zero.mpr Nat.card_pos.ne')

end FinitenessAndInvariants

/-! ### 3. Nonexistence of `S_n`- and `A_n`-extensions for `n ≥ 5` -/

section NonSolvableVanishing

/-- Every `G`-Galois extension of a nonarchimedean local field has solvable group `G` when `G` is
finite; equivalently, `galoisExtensionSet F G` is empty whenever `G` is finite and nonsolvable. -/
theorem galoisExtensionSet_eq_empty_of_not_isSolvable
    (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {G : Type*} [Group G] [Finite G] (hnsolv : ¬ Group.IsSolvable G) :
    galoisExtensionSet F G = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun L hL ↦ ?_
  have hfin : FiniteDimensional F L := finiteDimensional_of_mem_galoisExtensionSet hL
  obtain ⟨_, ⟨e⟩⟩ := hL
  let _ := finiteIntermediateFieldValuativeRel F (SeparableClosure F) L
  let _ := finiteIntermediateFieldTopology F (SeparableClosure F) L
  have := finiteIntermediateField_isNonarchimedeanLocalField F (SeparableClosure F) L
  have := finiteIntermediateField_valuativeExtension F (SeparableClosure F) L
  have hsolvL : Group.IsSolvable Gal(L/F) :=
    TauCeti.LocalFieldsRamification.isSolvable_algEquiv F L
  exact hnsolv ((MulEquiv.isSolvable_congr e).mp hsolvL)

/-- For `n ≥ 5`, `alternatingGroup (Fin n)` is not solvable. -/
theorem not_isSolvable_alternatingGroup {n : ℕ} (hn : 5 ≤ n) :
    ¬ Group.IsSolvable (alternatingGroup (Fin n)) := by
  have h5 : 5 ≤ Nat.card (Fin n) := by simpa using hn
  have : IsSimpleGroup (alternatingGroup (Fin n)) := alternatingGroup.isSimpleGroup h5
  have : Group.IsPerfect (alternatingGroup (Fin n)) := ⟨commutator_alternatingGroup_eq_top h5⟩
  exact Group.IsPerfect.not_isSolvable (alternatingGroup (Fin n))

/-- There is no Galois extension of a nonarchimedean local field `F` with Galois group `S_n` for
`n ≥ 5`. -/
theorem galoisExtensionSet_perm_eq_empty
    (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {n : ℕ} (hn : 5 ≤ n) :
    galoisExtensionSet F (Equiv.Perm (Fin n)) = ∅ := by
  refine galoisExtensionSet_eq_empty_of_not_isSolvable F ?_
  refine Equiv.Perm.not_isSolvable (Fin n) ?_
  simpa using hn

/-- The count `ν(F, S_n)` vanishes for every nonarchimedean local field `F` and `n ≥ 5`. -/
theorem galoisExtensionCount_perm_eq_zero
    (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {n : ℕ} (hn : 5 ≤ n) :
    galoisExtensionCount F (Equiv.Perm (Fin n)) = 0 := by
  rw [galoisExtensionCount_def, galoisExtensionSet_perm_eq_empty F hn, Set.ncard_empty]

/-- There is no Galois extension of a nonarchimedean local field `F` with Galois group `A_n` for
`n ≥ 5`. -/
theorem galoisExtensionSet_alternating_eq_empty
    (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {n : ℕ} (hn : 5 ≤ n) :
    galoisExtensionSet F (alternatingGroup (Fin n)) = ∅ :=
  galoisExtensionSet_eq_empty_of_not_isSolvable F (not_isSolvable_alternatingGroup hn)

/-- The count `ν(F, A_n)` vanishes for every nonarchimedean local field `F` and `n ≥ 5`. -/
theorem galoisExtensionCount_alternating_eq_zero
    (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {n : ℕ} (hn : 5 ≤ n) :
    galoisExtensionCount F (alternatingGroup (Fin n)) = 0 := by
  rw [galoisExtensionCount_def, galoisExtensionSet_alternating_eq_empty F hn, Set.ncard_empty]

end NonSolvableVanishing

/-! ### 4. Galois closure of fixed fields and normal cores -/

section GaloisClosureNormalCore

/-- In a Galois extension `K / F`, the subgroup of `Gal(K / F)` fixing the normal closure of the
fixed field of `A` is the normal core of `A` (when `K / F` is finite). -/
theorem fixingSubgroup_normalClosure_fixedField {F K : Type*} [Field F] [Field K] [Algebra F K]
    [FiniteDimensional F K] [IsGalois F K] (A : Subgroup Gal(K/F)) :
    IntermediateField.fixingSubgroup
        (IntermediateField.normalClosure F (IntermediateField.fixedField A) K) =
      A.normalCore := by
  rw [IntermediateField.fixingSubgroup_normalClosure, IntermediateField.fixingSubgroup_fixedField]

/-- In a finite Galois extension `K / F`, the normal closure of the fixed field of a subgroup
`A ≤ Gal(K / F)` equals the fixed field of the normal core of `A`. -/
theorem normalClosure_fixedField_eq {F K : Type*} [Field F] [Field K] [Algebra F K]
    [FiniteDimensional F K] [IsGalois F K] (A : Subgroup Gal(K/F)) :
    IntermediateField.normalClosure F (IntermediateField.fixedField A) K =
      IntermediateField.fixedField A.normalCore :=
  IntermediateField.normalClosure_fixedField A

/-- For any finite subextension `L` of `SeparableClosure F / F`, its Galois closure
`normalClosure F L (SeparableClosure F)` is finite-dimensional and Galois over `F`. -/
theorem isGalois_normalClosure {F : Type*} [Field F]
    (L : IntermediateField F (SeparableClosure F)) [FiniteDimensional F L] :
    FiniteDimensional F (IntermediateField.normalClosure F L (SeparableClosure F)) ∧
      IsGalois F (IntermediateField.normalClosure F L (SeparableClosure F)) :=
  ⟨normalClosure.is_finiteDimensional F L (SeparableClosure F),
    IsGalois.normalClosure F L (SeparableClosure F)⟩

/-- If `L ≤ K` inside `SeparableClosure F` with `K / F` normal, then the normal closure of `L`
is contained in `K`. -/
theorem normalClosure_le_of_le {F : Type*} [Field F]
    {L K : IntermediateField F (SeparableClosure F)} [Normal F K] (hLK : L ≤ K) :
    IntermediateField.normalClosure F L (SeparableClosure F) ≤ K :=
  IntermediateField.normalClosure_le_iff_of_normal.mpr hLK

private lemma lift_normalClosure_restrict_eq {F : Type*} [Field F]
    {L K : IntermediateField F (SeparableClosure F)} [IsGalois F K] (hLK : L ≤ K) :
    IntermediateField.lift
        (IntermediateField.normalClosure F (IntermediateField.restrict hLK) K) =
      IntermediateField.normalClosure F L (SeparableClosure F) := by
  let N := IntermediateField.normalClosure F L (SeparableClosure F)
  let N_K := IntermediateField.normalClosure F (IntermediateField.restrict hLK) K
  have hNK_norm : Normal F (IntermediateField.lift N_K) :=
    Normal.of_algEquiv (IntermediateField.liftAlgEquiv N_K)
  have hL_le_lift : L ≤ IntermediateField.lift N_K := by
    rw [← IntermediateField.lift_restrict hLK]
    exact IntermediateField.map_mono K.val (IntermediateField.le_normalClosure _)
  have hN_le_lift : N ≤ IntermediateField.lift N_K :=
    IntermediateField.normalClosure_le_iff_of_normal.mpr hL_le_lift
  have hN_le_K : N ≤ K := IntermediateField.normalClosure_le_iff_of_normal.mpr hLK
  have hlift_le_N : IntermediateField.lift N_K ≤ N := by
    have hrest_le : IntermediateField.restrict hLK ≤ IntermediateField.restrict hN_le_K := by
      intro x hx
      rw [IntermediateField.mem_restrict] at hx ⊢
      exact IntermediateField.le_normalClosure L hx
    have hN_rest_norm : Normal F (IntermediateField.restrict hN_le_K) :=
      Normal.of_algEquiv (IntermediateField.restrictAlgEquiv hN_le_K)
    have hNK_le : N_K ≤ IntermediateField.restrict hN_le_K :=
      IntermediateField.normalClosure_le_iff_of_normal.mpr hrest_le
    calc
      IntermediateField.lift N_K ≤
          IntermediateField.lift (IntermediateField.restrict hN_le_K) :=
        IntermediateField.map_mono K.val hNK_le
      _ = N := IntermediateField.lift_restrict hN_le_K
  exact le_antisymm hlift_le_N hN_le_lift

/-- Given `L ≤ K` in `SeparableClosure F` with `K / F` finite Galois, `K` is the Galois closure
of `L` if and only if the fixing subgroup of `L` in `Gal(K / F)` has trivial normal core. -/
theorem normalClosure_eq_iff_normalCore_eq_bot {F : Type*} [Field F]
    {L K : IntermediateField F (SeparableClosure F)} [FiniteDimensional F K] [IsGalois F K]
    (hLK : L ≤ K) :
    IntermediateField.normalClosure F L (SeparableClosure F) = K ↔
      (IntermediateField.restrict hLK).fixingSubgroup.normalCore = ⊥ := by
  let N_K := IntermediateField.normalClosure F (IntermediateField.restrict hLK) K
  have hlift : IntermediateField.lift N_K =
      IntermediateField.normalClosure F L (SeparableClosure F) :=
    lift_normalClosure_restrict_eq hLK
  have hfix : N_K.fixingSubgroup = (IntermediateField.restrict hLK).fixingSubgroup.normalCore :=
    IntermediateField.fixingSubgroup_normalClosure (IntermediateField.restrict hLK)
  constructor
  · intro hEq
    have hNK_top : N_K = ⊤ := by
      apply IntermediateField.lift_injective K
      rw [IntermediateField.lift_top, hlift, hEq]
    rw [← hfix, hNK_top, IntermediateField.fixingSubgroup_top]
  · intro hbot
    have hfix_top : N_K.fixingSubgroup = ⊥ := hfix.trans hbot
    have hNK_top : N_K = ⊤ := by
      rw [← IsGalois.fixedField_fixingSubgroup N_K, hfix_top, IntermediateField.fixedField_bot]
    rw [← hlift, hNK_top, IntermediateField.lift_top]

/-- When `L ≤ K` in `SeparableClosure F` with `K / F` finite Galois and the fixing subgroup of `L`
in `Gal(K / F)` has trivial normal core, `Gal(normalClosure F L (SeparableClosure F) / F)` is
isomorphic to `Gal(K / F)`. More generally, `Gal(normalClosure F L (SeparableClosure F) / F)` is
isomorphic to `Gal(K / F) ⧸ (IntermediateField.restrict hLK).fixingSubgroup.normalCore`. -/
noncomputable def galoisClosure_subfield_galEquiv {F : Type*} [Field F]
    {L K : IntermediateField F (SeparableClosure F)} [FiniteDimensional F K] [IsGalois F K]
    (hLK : L ≤ K) :
    Gal(K/F) ⧸ (IntermediateField.restrict hLK).fixingSubgroup.normalCore ≃*
      Gal(IntermediateField.normalClosure F L (SeparableClosure F)/F) := by
  let L_K := IntermediateField.restrict hLK
  let N_K := IntermediateField.normalClosure F L_K K
  have hN_K : N_K = IntermediateField.fixedField L_K.fixingSubgroup.normalCore := by
    rw [← IsGalois.fixedField_fixingSubgroup N_K,
      IntermediateField.fixingSubgroup_normalClosure L_K]
  let e1 : Gal(K/F) ⧸ L_K.fixingSubgroup.normalCore ≃*
      Gal(IntermediateField.fixedField L_K.fixingSubgroup.normalCore/F) :=
    IsGalois.normalAutEquivQuotient L_K.fixingSubgroup.normalCore
  let e2 : Gal(IntermediateField.fixedField L_K.fixingSubgroup.normalCore/F) ≃* Gal(N_K/F) :=
    AlgEquiv.autCongr (IntermediateField.equivOfEq hN_K.symm)
  let e3 : Gal(N_K/F) ≃* Gal(IntermediateField.lift N_K/F) :=
    AlgEquiv.autCongr (IntermediateField.liftAlgEquiv N_K)
  let e4 : Gal(IntermediateField.lift N_K/F) ≃*
      Gal(IntermediateField.normalClosure F L (SeparableClosure F)/F) :=
    AlgEquiv.autCongr (IntermediateField.equivOfEq (lift_normalClosure_restrict_eq hLK))
  exact e1.trans (e2.trans (e3.trans e4))

end GaloisClosureNormalCore

end Papers.arxiv_2207_06575
