module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
J. I. García-García, M. A. Moreno-Frías, J. C. Rosales, A. Vigneron-Tenorio, "The complexity of
a numerical semigroup", arXiv:2202.00920, https://arxiv.org/abs/2202.00920. Original paper
copyright (c) 2022 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5, see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import PaperLib.AlgebraicGeometry.Singularity.WeierstrassSemigroup
public import PaperLib.NumberTheory.NumericalSemigroup.Apery
public import PaperLib.NumberTheory.NumericalSemigroup.PseudoFrobenius

/-!
# Ideal Extensions of Numerical Semigroups

This module formalizes the Introduction and Section 1 ("Ideal extensions of a numerical
semigroup") of J. I. García-García, M. A. Moreno-Frías, J. C. Rosales, and A. Vigneron-Tenorio,
*The complexity of a numerical semigroup* (`main.tex`,
arXiv:2202.00920), on canonical `AddSubmonoid ℕ` numerical semigroups.

It develops minimal generating sets and embedding dimension, the Frobenius-plus-multiplicity upper
bound on minimal generators of proper numerical semigroups, semigroup ideals, $I(\Delta)$-semigroups
and ideal extensions $\mathcal{J}(\Delta)$, $\mathcal{J}(\mathscr{F})$, and
$\{\Delta \mid \Delta \text{ is an ideal extension of } S\}$, the multiplicity bound on the type,
the oversemigroup $S \cup \mathrm{PF}(S)$, the characterization and finiteness/cardinality bound
$|\{\Delta\}| \le 2^{t(S)}$ for ideal extensions, Apéry-set and pseudo-Frobenius characterizations,
and $i(S)$-pertinent sets.

## Main declarations

- **Minimal generating sets, embedding dimension, and generator bound**:
  `IsMinimalGeneratingSet`, `isMinimalGeneratingSet_def`, `isMinimalGeneratingSet_iff`,
  `embeddingDim`, `embeddingDim_def`, `embeddingDim_top`, `embeddingDim_le_multiplicity`,
  `le_numericalFrobenius_add_multiplicity_of_mem_minimalGenerators`.
- **Semigroup ideals, $I(\Delta)$-semigroups, and ideal extensions**:
  `IsSemigroupIdeal`, `isSemigroupIdeal_def`, `isSemigroupIdeal_iff`,
  `IsSemigroupIdeal.toAddSubmonoid`, `IsSemigroupIdeal.coe_toAddSubmonoid`,
  `IsSemigroupIdeal.mem_toAddSubmonoid_iff`, `IsSemigroupIdeal.toAddSubmonoid_le`,
  `IsSemigroupIdeal.isNumericalSemigroup_insert_zero`, `IsISemigroup`, `isISemigroup_def`,
  `isISemigroup_iff`, `IsISemigroup.le`, `IsIdealExtension`, `isIdealExtension_def`,
  `isIdealExtension_iff`, `IsIdealExtension.le`, `idealExtensions`, `idealExtensions_def`,
  `mem_idealExtensions_iff`, `idealExtensionsFamily`, `idealExtensionsFamily_def`,
  `mem_idealExtensionsFamily_iff`, `idealExtensionsOf`, `idealExtensionsOf_def`,
  `mem_idealExtensionsOf_eq`, `mem_idealExtensionsOf_iff`.
- **Section 1 theorems, Apéry sets, and $i(S)$-pertinent sets**:
  `proposition1_type_le_multiplicity_sub_one`, `unionPseudoFrobenius`,
  `coe_unionPseudoFrobenius`, `mem_unionPseudoFrobenius_iff`, `le_unionPseudoFrobenius`,
  `coe_unionPseudoFrobenius_eq_union_toNat`, `natCast_image_unionPseudoFrobenius`,
  `proposition2_isNumericalSemigroup_unionPseudoFrobenius`,
  `theorem3_isIdealExtension_iff_forall`, `theorem3_isIdealExtension_iff`,
  `finite_idealExtensionsOf`, `corollary4_card_idealExtensionsOf_le`, `proposition5_aperySet`,
  `proposition6_pseudoFrobenius_eq_maximals_aperySet`, `IsIPertinentSet`, `isIPertinentSet_def`,
  `isIPertinentSet_iff`, `unionIntSubset`, `unionIntSubset_def`, `le_unionIntSubset`,
  `mem_unionIntSubset_of_mem`, `isNumericalSemigroup_unionIntSubset`,
  `coe_unionIntSubset_of_isIPertinentSet`, `mem_unionIntSubset_iff_of_isIPertinentSet`,
  `natCast_image_unionIntSubset_of_isIPertinentSet`, `isIdealExtension_unionIntSubset`,
  `injOn_unionIntSubset_isIPertinentSet`, `proposition8_isNumericalSemigroup_union_iff`,
  `proposition8_isIPertinentSet_iff`, `corollary9_idealExtensionsOf_eq`,
  `corollary9_idealExtensionsOf_eq_image`.

## Source correspondence

Source file: `main.tex` (arXiv:2202.00920).

- Introduction (lines 161–204): `IsMinimalGeneratingSet`, `isMinimalGeneratingSet_def`,
  `isMinimalGeneratingSet_iff`, `embeddingDim`, `embeddingDim_def`,
  `le_numericalFrobenius_add_multiplicity_of_mem_minimalGenerators`, `IsSemigroupIdeal`,
  `isSemigroupIdeal_def`, `isSemigroupIdeal_iff`, `IsSemigroupIdeal.toAddSubmonoid`,
  `IsSemigroupIdeal.isNumericalSemigroup_insert_zero`, `IsISemigroup`, `isISemigroup_def`,
  `isISemigroup_iff`, `IsISemigroup.le`, `IsIdealExtension`, `isIdealExtension_def`,
  `isIdealExtension_iff`, `IsIdealExtension.le`, `idealExtensions`, `idealExtensions_def`,
  `mem_idealExtensions_iff`, `idealExtensionsFamily`, `idealExtensionsFamily_def`,
  `mem_idealExtensionsFamily_iff`, `idealExtensionsOf`, `idealExtensionsOf_def`,
  `mem_idealExtensionsOf_iff`.
- : `proposition1_type_le_multiplicity_sub_one`.
- : `unionPseudoFrobenius`,
  `proposition2_isNumericalSemigroup_unionPseudoFrobenius`,
  `coe_unionPseudoFrobenius_eq_union_toNat`, `natCast_image_unionPseudoFrobenius`.
- : `theorem3_isIdealExtension_iff_forall`, `theorem3_isIdealExtension_iff`.
- : `finite_idealExtensionsOf`, `corollary4_card_idealExtensionsOf_le`.
- : `proposition5_aperySet`.
- : `proposition6_pseudoFrobenius_eq_maximals_aperySet`.
- `IsIPertinentSet`, `isIPertinentSet_def`, `isIPertinentSet_iff`, `unionIntSubset`,
  `unionIntSubset_def`, `coe_unionIntSubset_of_isIPertinentSet`,
  `natCast_image_unionIntSubset_of_isIPertinentSet`.
- : `proposition8_isNumericalSemigroup_union_iff`,
  `proposition8_isIPertinentSet_iff`.
- : `corollary9_idealExtensionsOf_eq`, `corollary9_idealExtensionsOf_eq_image`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2202_00920

open AddSubmonoid

section PseudoFrobeniusHelpers

/-- Membership of `(n : ℤ)` in `S.pseudoFrobeniusSet` for `n : ℕ`. -/
theorem natCast_mem_pseudoFrobeniusSet_iff {S : AddSubmonoid ℕ} {n : ℕ} :
    (n : ℤ) ∈ S.pseudoFrobeniusSet ↔ n ∉ S ∧ ∀ s ∈ S, s ≠ 0 → n + s ∈ S := by
  rw [mem_pseudoFrobeniusSet_iff]
  refine ⟨fun ⟨hnot, hadd⟩ ↦ ⟨fun hnS ↦ hnot n hnS rfl, fun s hs hs0 ↦ ?_⟩,
    fun ⟨hnot, hadd⟩ ↦ ⟨fun s hs heq ↦ hnot ((Nat.cast_injective heq : s = n) ▸ hs),
      fun s hs hs0 ↦ ⟨n + s, hadd s hs hs0, Nat.cast_add n s⟩⟩⟩
  obtain ⟨t, htS, hteq⟩ := hadd s hs hs0
  have htn : t = n + s := by omega
  exact htn ▸ htS

/-- Characterization of `S.SemigroupLE (a : ℤ) (b : ℤ)` on natural numbers. -/
theorem semigroupLE_natCast_iff {S : AddSubmonoid ℕ} {a b : ℕ} :
    S.SemigroupLE (a : ℤ) (b : ℤ) ↔ ∃ s ∈ S, a + s = b := by
  rw [semigroupLE_iff]
  refine ⟨fun ⟨s, hs, hseq⟩ ↦ ⟨s, hs, by omega⟩, fun ⟨s, hs, hseq⟩ ↦ ⟨s, hs, by omega⟩⟩

/-- For any numerical semigroup `S`, `S.numericalFrobenius` is the greatest integer outside `S`. -/
theorem isGreatest_numericalFrobenius {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup) :
    IsGreatest {z : ℤ | ∀ s ∈ S, (s : ℤ) ≠ z} S.numericalFrobenius := by
  refine ⟨(mem_pseudoFrobeniusSet_iff.mp (numericalFrobenius_mem_pseudoFrobeniusSet hS)).1,
    fun z hz ↦ ?_⟩
  by_contra! hlt
  have hcond := S.numericalFrobenius_add_one
  have hnn : 0 ≤ z := by omega
  exact hz z.toNat (mem_of_numericalFrobenius_lt hS (by omega)) (Int.toNat_of_nonneg hnn)

/-- For a proper numerical semigroup `S ≠ ⊤`, the sum of two pseudo-Frobenius numbers lies in
`S ∪ PF(S)`. -/
theorem add_mem_or_mem_pseudoFrobeniusSet {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup)
    (hSne : S ≠ ⊤) {x y : ℤ} (hx : x ∈ S.pseudoFrobeniusSet)
    (hy : y ∈ S.pseudoFrobeniusSet) :
    (∃ s ∈ S, (s : ℤ) = x + y) ∨ x + y ∈ S.pseudoFrobeniusSet := by
  by_cases hmem : ∃ s ∈ S, (s : ℤ) = x + y
  · exact Or.inl hmem
  · refine Or.inr (mem_pseudoFrobeniusSet_iff.mpr ⟨fun s hs heq ↦ hmem ⟨s, hs, heq⟩,
      fun s hs hs0 ↦ ?_⟩)
    have hy_pos : 0 < y := pos_of_mem_pseudoFrobeniusSet hS hSne hy
    obtain ⟨u, hu, hueq⟩ := (mem_pseudoFrobeniusSet_iff.mp hy).2 s hs hs0
    have hu0 : u ≠ 0 := by omega
    obtain ⟨t, ht, hteq⟩ := (mem_pseudoFrobeniusSet_iff.mp hx).2 u hu hu0
    exact ⟨t, ht, by omega⟩

end PseudoFrobeniusHelpers

section IntroductionNotions

/-- A subset `A ⊆ ℕ` is a minimal generating set of `S : AddSubmonoid ℕ` if
`AddSubmonoid.closure A = S` and no proper subset `B ⊂ A` generates `S`. -/
def IsMinimalGeneratingSet (S : AddSubmonoid ℕ) (A : Set ℕ) : Prop :=
  AddSubmonoid.closure A = S ∧ ∀ B ⊂ A, AddSubmonoid.closure B ≠ S

/-- Definitional unfolding of `IsMinimalGeneratingSet`. -/
theorem isMinimalGeneratingSet_def (S : AddSubmonoid ℕ) (A : Set ℕ) :
    IsMinimalGeneratingSet S A ↔ AddSubmonoid.closure A = S ∧ ∀ B ⊂ A, AddSubmonoid.closure B ≠ S :=
  Iff.rfl

/-- Uniqueness of minimal generating sets: `A` is a minimal generating set of `S` if and only if
`A = S.minimalGenerators`. -/
@[simp, grind =]
theorem isMinimalGeneratingSet_iff {S : AddSubmonoid ℕ} {A : Set ℕ} :
    IsMinimalGeneratingSet S A ↔ A = S.minimalGenerators := by
  rw [isMinimalGeneratingSet_def]
  constructor
  · rintro ⟨hclos, hmin⟩
    have hsub : S.minimalGenerators ⊆ A := minimalGenerators_subset_of_closure_eq hclos
    by_contra hne
    exact hmin S.minimalGenerators (ssubset_iff_subset_ne.mpr ⟨hsub, Ne.symm hne⟩)
      S.closure_minimalGenerators
  · rintro rfl
    refine ⟨S.closure_minimalGenerators, fun B hBA hB ↦ ?_⟩
    exact hBA.not_subset (minimalGenerators_subset_of_closure_eq hB)

/-- The embedding dimension `e(S) = |msg(S)|` of an additive submonoid `S ≤ ℕ`. -/
noncomputable def embeddingDim (S : AddSubmonoid ℕ) : ℕ :=
  S.minimalGenerators.ncard

/-- Definitional unfolding of `embeddingDim`. -/
theorem embeddingDim_def (S : AddSubmonoid ℕ) : embeddingDim S = S.minimalGenerators.ncard :=
  rfl

/-- The full semigroup `⊤ : AddSubmonoid ℕ` has embedding dimension `1`. -/
@[simp]
theorem embeddingDim_top : embeddingDim (⊤ : AddSubmonoid ℕ) = 1 := by
  rw [embeddingDim_def, minimalGenerators_top, Set.ncard_singleton]

/-- Every numerical semigroup satisfies `e(S) ≤ m(S)`. -/
theorem embeddingDim_le_multiplicity {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup) :
    embeddingDim S ≤ S.numericalMultiplicity :=
  ncard_minimalGenerators_le_numericalMultiplicity hS

/-- For any proper numerical semigroup `S ≠ ⊤`, every minimal generator `x ∈ S.minimalGenerators`
satisfies `(x : ℤ) ≤ S.numericalFrobenius + S.numericalMultiplicity`. -/
theorem le_numericalFrobenius_add_multiplicity_of_mem_minimalGenerators
    {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup) (hSne : S ≠ ⊤) {x : ℕ}
    (hx : x ∈ S.minimalGenerators) :
    (x : ℤ) ≤ S.numericalFrobenius + S.numericalMultiplicity := by
  by_contra! hgt
  let m : ℕ := S.numericalMultiplicity
  have hm_mem : m ∈ S := numericalMultiplicity_mem hS
  have hm_pos : 0 < m := numericalMultiplicity_pos hS
  have hf_nn : 0 ≤ S.numericalFrobenius := numericalFrobenius_nonneg hS hSne
  have hm_lt : m < x := by omega
  have hsub_gt : S.numericalFrobenius < ((x - m : ℕ) : ℤ) := by omega
  have hsub_mem : x - m ∈ S := mem_of_numericalFrobenius_lt hS hsub_gt
  have hsub_pos : 0 < x - m := by omega
  have hmin := (isMinimalGenerator_iff S x).mp ((mem_minimalGenerators_iff S).mp hx)
  exact hmin.2.2 (x - m) hsub_mem m hm_mem hsub_pos hm_pos (by omega)

/-- A subset `I ⊆ ℕ` is a semigroup ideal of `Δ : AddSubmonoid ℕ` if `I` is nonempty, `I ⊆ Δ`,
and `a + b ∈ I` whenever `a ∈ I` and `b ∈ Δ`. -/
def IsSemigroupIdeal (Δ : AddSubmonoid ℕ) (I : Set ℕ) : Prop :=
  I.Nonempty ∧ I ⊆ Δ ∧ ∀ a ∈ I, ∀ b ∈ Δ, a + b ∈ I

/-- Definitional unfolding of `IsSemigroupIdeal`. -/
theorem isSemigroupIdeal_def (Δ : AddSubmonoid ℕ) (I : Set ℕ) :
    IsSemigroupIdeal Δ I ↔ I.Nonempty ∧ I ⊆ Δ ∧ ∀ a ∈ I, ∀ b ∈ Δ, a + b ∈ I :=
  Iff.rfl

/-- Membership characterization of `IsSemigroupIdeal`. -/
@[grind =]
theorem isSemigroupIdeal_iff {Δ : AddSubmonoid ℕ} {I : Set ℕ} :
    IsSemigroupIdeal Δ I ↔ I.Nonempty ∧ I ⊆ Δ ∧ ∀ a ∈ I, ∀ b ∈ Δ, a + b ∈ I :=
  Iff.rfl

/-- The additive submonoid `insert 0 I ≤ ℕ` associated to a semigroup ideal `I` of `Δ`. -/
def IsSemigroupIdeal.toAddSubmonoid {Δ : AddSubmonoid ℕ} {I : Set ℕ}
    (hI : IsSemigroupIdeal Δ I) : AddSubmonoid ℕ where
  carrier := insert 0 I
  zero_mem' := Set.mem_insert 0 I
  add_mem' := by
    rintro a b (rfl | ha) (rfl | hb)
    · exact Set.mem_insert 0 I
    · simpa using Set.mem_insert_of_mem 0 hb
    · simpa using Set.mem_insert_of_mem 0 ha
    · exact Set.mem_insert_of_mem 0 (hI.2.2 a ha b (hI.2.1 hb))

/-- Underlying-set identity for `IsSemigroupIdeal.toAddSubmonoid`. -/
theorem IsSemigroupIdeal.coe_toAddSubmonoid {Δ : AddSubmonoid ℕ} {I : Set ℕ}
    (hI : IsSemigroupIdeal Δ I) : (hI.toAddSubmonoid : Set ℕ) = insert 0 I :=
  rfl

/-- Membership characterization for `IsSemigroupIdeal.toAddSubmonoid`. -/
@[simp, grind =]
theorem IsSemigroupIdeal.mem_toAddSubmonoid_iff {Δ : AddSubmonoid ℕ} {I : Set ℕ}
    (hI : IsSemigroupIdeal Δ I) {n : ℕ} : n ∈ hI.toAddSubmonoid ↔ n = 0 ∨ n ∈ I :=
  Iff.rfl

/-- The submonoid `insert 0 I` of a semigroup ideal of `Δ` is contained in `Δ`. -/
theorem IsSemigroupIdeal.toAddSubmonoid_le {Δ : AddSubmonoid ℕ} {I : Set ℕ}
    (hI : IsSemigroupIdeal Δ I) : hI.toAddSubmonoid ≤ Δ := by
  rintro n (rfl | hn)
  · exact Δ.zero_mem
  · exact hI.2.1 hn

/-- If `Δ` is a numerical semigroup and `I` is a semigroup ideal of `Δ`, then `insert 0 I` is a
numerical semigroup. -/
theorem IsSemigroupIdeal.isNumericalSemigroup_insert_zero {Δ : AddSubmonoid ℕ} {I : Set ℕ}
    (hI : IsSemigroupIdeal Δ I) (hΔ : Δ.IsNumericalSemigroup) :
    hI.toAddSubmonoid.IsNumericalSemigroup := by
  obtain ⟨a, ha⟩ := hI.1
  refine (isNumericalSemigroup_iff_exists_bound _).mpr ⟨a + Δ.numericalConductor, fun n hn ↦ ?_⟩
  have hmemΔ : n - a ∈ Δ := mem_of_numericalConductor_le hΔ (by omega)
  have hmemI : a + (n - a) ∈ I := hI.2.2 a ha (n - a) hmemΔ
  rw [Nat.add_sub_cancel' (by omega : a ≤ n)] at hmemI
  exact hI.mem_toAddSubmonoid_iff.mpr (Or.inr hmemI)

/-- A submonoid `S` is an `I(Δ)`-semigroup if `S` and `Δ` are numerical semigroups and `S \ {0}`
is a semigroup ideal of `Δ`. -/
def IsISemigroup (S Δ : AddSubmonoid ℕ) : Prop :=
  S.IsNumericalSemigroup ∧ Δ.IsNumericalSemigroup ∧ IsSemigroupIdeal Δ ((S : Set ℕ) \ {0})

/-- Definitional unfolding of `IsISemigroup`. -/
theorem isISemigroup_def (S Δ : AddSubmonoid ℕ) :
    IsISemigroup S Δ ↔
      S.IsNumericalSemigroup ∧ Δ.IsNumericalSemigroup ∧ IsSemigroupIdeal Δ ((S : Set ℕ) \ {0}) :=
  Iff.rfl

/-- Equivalence unfolding `IsISemigroup`. -/
@[grind =]
theorem isISemigroup_iff {S Δ : AddSubmonoid ℕ} :
    IsISemigroup S Δ ↔
      S.IsNumericalSemigroup ∧ Δ.IsNumericalSemigroup ∧ IsSemigroupIdeal Δ ((S : Set ℕ) \ {0}) :=
  Iff.rfl

/-- Every `I(Δ)`-semigroup `S` satisfies `S ≤ Δ`. -/
theorem IsISemigroup.le {S Δ : AddSubmonoid ℕ} (h : IsISemigroup S Δ) : S ≤ Δ := by
  intro n hn
  rcases eq_or_ne n 0 with rfl | hn0
  · exact Δ.zero_mem
  · exact h.2.2.2.1 ⟨hn, hn0⟩

/-- A submonoid `Δ` is an ideal extension of `S` if `S` is an `I(Δ)`-semigroup. -/
def IsIdealExtension (Δ S : AddSubmonoid ℕ) : Prop :=
  IsISemigroup S Δ

/-- Definitional unfolding of `IsIdealExtension`. -/
theorem isIdealExtension_def (Δ S : AddSubmonoid ℕ) :
    IsIdealExtension Δ S ↔ IsISemigroup S Δ :=
  Iff.rfl

/-- Equivalence characterization of `IsIdealExtension`. -/
@[simp, grind =]
theorem isIdealExtension_iff {Δ S : AddSubmonoid ℕ} :
    IsIdealExtension Δ S ↔ IsISemigroup S Δ :=
  Iff.rfl

/-- If `Δ` is an ideal extension of `S`, then `S ≤ Δ`. -/
theorem IsIdealExtension.le {Δ S : AddSubmonoid ℕ} (h : IsIdealExtension Δ S) : S ≤ Δ :=
  IsISemigroup.le h

/-- The set `J(Δ) = {S | IsISemigroup S Δ}` of all `I(Δ)`-semigroups. -/
def idealExtensions (Δ : AddSubmonoid ℕ) : Set (AddSubmonoid ℕ) :=
  {S | IsISemigroup S Δ}

/-- Definitional unfolding of `idealExtensions`. -/
theorem idealExtensions_def (Δ : AddSubmonoid ℕ) :
    idealExtensions Δ = {S | IsISemigroup S Δ} :=
  rfl

/-- Membership characterization of `idealExtensions`. -/
@[simp, grind =]
theorem mem_idealExtensions_iff {Δ S : AddSubmonoid ℕ} :
    S ∈ idealExtensions Δ ↔ IsISemigroup S Δ :=
  Iff.rfl

/-- The union `J(F) = ⋃ Δ ∈ F, J(Δ)` over a family `F` of submonoids. -/
def idealExtensionsFamily (F : Set (AddSubmonoid ℕ)) : Set (AddSubmonoid ℕ) :=
  ⋃ Δ ∈ F, idealExtensions Δ

/-- Definitional unfolding of `idealExtensionsFamily`. -/
theorem idealExtensionsFamily_def (F : Set (AddSubmonoid ℕ)) :
    idealExtensionsFamily F = ⋃ Δ ∈ F, idealExtensions Δ :=
  rfl

/-- Membership characterization of `idealExtensionsFamily`. -/
@[simp, grind =]
theorem mem_idealExtensionsFamily_iff {F : Set (AddSubmonoid ℕ)} {S : AddSubmonoid ℕ} :
    S ∈ idealExtensionsFamily F ↔ ∃ Δ ∈ F, IsISemigroup S Δ := by
  simp [idealExtensionsFamily_def]

/-- The set `{Δ | IsIdealExtension Δ S}` of all ideal extensions of `S`. -/
def idealExtensionsOf (S : AddSubmonoid ℕ) : Set (AddSubmonoid ℕ) :=
  {Δ | IsIdealExtension Δ S}

/-- Definitional unfolding of `idealExtensionsOf`. -/
theorem idealExtensionsOf_def (S : AddSubmonoid ℕ) :
    idealExtensionsOf S = {Δ | IsIdealExtension Δ S} :=
  rfl

/-- Equivalence characterization of membership in `idealExtensionsOf S`. -/
theorem mem_idealExtensionsOf_eq {S Δ : AddSubmonoid ℕ} :
    Δ ∈ idealExtensionsOf S ↔ IsIdealExtension Δ S :=
  Iff.rfl

/-- Simp-normal membership characterization of `idealExtensionsOf`. -/
@[simp, grind =]
theorem mem_idealExtensionsOf_iff {S Δ : AddSubmonoid ℕ} :
    Δ ∈ idealExtensionsOf S ↔ IsISemigroup S Δ :=
  Iff.rfl

end IntroductionNotions

section SectionOne

/-- For any proper numerical semigroup `S ≠ ⊤`, its type satisfies `t(S) ≤ m(S) - 1`. -/
theorem proposition1_type_le_multiplicity_sub_one {S : AddSubmonoid ℕ}
    (hS : S.IsNumericalSemigroup) (hSne : S ≠ ⊤) :
    S.numericalType ≤ S.numericalMultiplicity - 1 := by
  let m := S.numericalMultiplicity
  have hm : m ∈ S := numericalMultiplicity_mem hS
  have hm_pos : 0 < m := numericalMultiplicity_pos hS
  have hm_gt : 1 < m := by
    by_contra! hm_le
    have hm1 : m = 1 := by omega
    have h1 : 1 ∈ S := hm1 ▸ hm
    exact hSne (eq_top_iff.mpr fun k _ ↦ by simpa using S.nsmul_mem h1 k)
  let M : Set ℕ := S.semigroupMaximals (S.aperySet m)
  have hinj : Function.Injective (fun w : ℕ ↦ (w : ℤ) - m) := fun a b h ↦ by
    dsimp only at h
    omega
  have hcard_eq : S.numericalType = M.ncard := by
    rw [numericalType_def, S.pseudoFrobeniusSet_eq_image_semigroupMaximals_aperySet hm hm_pos,
      Set.ncard_image_of_injective _ hinj]
  have hsub : M ⊆ S.aperySet m \ {0} := by
    rintro w ⟨hw_ap, hw_max⟩
    refine ⟨hw_ap, ?_⟩
    rintro rfl
    obtain ⟨w₁, ⟨hw₁_ap, hw₁_mod⟩, _⟩ := existsUnique_aperySet_mem_modEq hS hm hm_pos 1
    have hle0 : S.SemigroupLE (0 : ℤ) (w₁ : ℤ) :=
      semigroupLE_natCast_iff.mpr ⟨w₁, aperySet_subset S m hw₁_ap, zero_add w₁⟩
    have hw₁_eq : w₁ = 0 := hw_max w₁ hw₁_ap hle0
    rw [hw₁_eq, Nat.ModEq, Nat.zero_mod, Nat.mod_eq_of_lt hm_gt] at hw₁_mod
    exact one_ne_zero hw₁_mod.symm
  have hfin_diff : (S.aperySet m \ {0}).Finite := (hS.finite_aperySet m).sdiff
  have hle_diff : M.ncard ≤ (S.aperySet m \ {0}).ncard := Set.ncard_le_ncard hsub hfin_diff
  rw [Set.ncard_sdiff_singleton_of_mem (zero_mem_aperySet S hm_pos),
    Set.ncard_eq_toFinset_card _ (hS.finite_aperySet m), hS.card_toFinset_aperySet hm] at hle_diff
  exact hcard_eq ▸ hle_diff

/-- The oversemigroup `S ∪ PF(S)` associated to a numerical semigroup `S`, with underlying set
`(S : Set ℕ) ∪ {n : ℕ | (n : ℤ) ∈ S.pseudoFrobeniusSet}`. -/
def unionPseudoFrobenius {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup) : AddSubmonoid ℕ where
  carrier := (S : Set ℕ) ∪ {n : ℕ | (n : ℤ) ∈ S.pseudoFrobeniusSet}
  zero_mem' := Or.inl S.zero_mem
  add_mem' := by
    intro a b ha hb
    rcases ha with haS | haPF <;> rcases hb with hbS | hbPF
    · exact Or.inl (S.add_mem haS hbS)
    · rcases eq_or_ne a 0 with rfl | ha0
      · simpa using Or.inr hbPF
      · exact Or.inl
          (by rw [add_comm]; exact (natCast_mem_pseudoFrobeniusSet_iff.mp hbPF).2 a haS ha0)
    · rcases eq_or_ne b 0 with rfl | hb0
      · simpa using Or.inr haPF
      · exact Or.inl ((natCast_mem_pseudoFrobeniusSet_iff.mp haPF).2 b hbS hb0)
    · by_cases htop : S = ⊤
      · subst htop
        simp only [Set.mem_ofPred_eq, pseudoFrobeniusSet_top, Set.mem_singleton_iff] at haPF
        omega
      · rcases add_mem_or_mem_pseudoFrobeniusSet hS htop haPF hbPF with ⟨s, hs, hseq⟩ | hsum
        · have hs_eq : a + b = s := by omega
          exact Or.inl (hs_eq ▸ hs)
        · refine Or.inr ?_
          rw [Set.mem_ofPred_eq, Nat.cast_add]
          exact hsum

/-- Underlying-set identity for `unionPseudoFrobenius`. -/
theorem coe_unionPseudoFrobenius {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup) :
    (unionPseudoFrobenius hS : Set ℕ) =
      (S : Set ℕ) ∪ {n : ℕ | (n : ℤ) ∈ S.pseudoFrobeniusSet} :=
  rfl

/-- Membership characterization for `unionPseudoFrobenius`. -/
@[simp, grind =]
theorem mem_unionPseudoFrobenius_iff {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup) {n : ℕ} :
    n ∈ unionPseudoFrobenius hS ↔ n ∈ S ∨ (n : ℤ) ∈ S.pseudoFrobeniusSet :=
  Iff.rfl

/-- Every numerical semigroup is contained in `unionPseudoFrobenius hS`. -/
theorem le_unionPseudoFrobenius {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup) :
    S ≤ unionPseudoFrobenius hS :=
  fun _ hn ↦ Or.inl hn

/-- Underlying `Set ℕ` equality for `unionPseudoFrobenius hS`:
`(unionPseudoFrobenius hS : Set ℕ) = (S : Set ℕ) ∪ Int.toNat '' S.pseudoFrobeniusSet`. -/
theorem coe_unionPseudoFrobenius_eq_union_toNat {S : AddSubmonoid ℕ}
    (hS : S.IsNumericalSemigroup) (hSne : S ≠ ⊤) :
    (unionPseudoFrobenius hS : Set ℕ) = (S : Set ℕ) ∪ Int.toNat '' S.pseudoFrobeniusSet := by
  rw [coe_unionPseudoFrobenius]
  ext n
  simp only [Set.mem_union, SetLike.mem_coe, Set.mem_ofPred_eq, Set.mem_image]
  constructor
  · rintro (hn | hpf)
    · exact Or.inl hn
    · exact Or.inr ⟨(n : ℤ), hpf, Int.toNat_natCast n⟩
  · rintro (hn | ⟨x, hx, rfl⟩)
    · exact Or.inl hn
    · have hx_pos : 0 < x := pos_of_mem_pseudoFrobeniusSet hS hSne hx
      rw [Int.toNat_of_nonneg hx_pos.le]
      exact Or.inr hx

/-- In `ℤ`, the image of `unionPseudoFrobenius hS` equals `(Nat.cast '' S) ∪ PF(S)` whenever
`S ≠ ⊤`. -/
theorem natCast_image_unionPseudoFrobenius {S : AddSubmonoid ℕ}
    (hS : S.IsNumericalSemigroup) (hSne : S ≠ ⊤) :
    (Nat.cast '' (unionPseudoFrobenius hS : Set ℕ) : Set ℤ) =
      Nat.cast '' (S : Set ℕ) ∪ S.pseudoFrobeniusSet := by
  ext z
  simp only [Set.mem_image, SetLike.mem_coe, mem_unionPseudoFrobenius_iff, Set.mem_union]
  constructor
  · rintro ⟨n, hnS | hnpf, rfl⟩
    · exact Or.inl ⟨n, hnS, rfl⟩
    · exact Or.inr hnpf
  · rintro (⟨n, hnS, rfl⟩ | hzpf)
    · exact ⟨n, Or.inl hnS, rfl⟩
    · have hz_pos : 0 < z := pos_of_mem_pseudoFrobeniusSet hS hSne hzpf
      refine ⟨z.toNat, Or.inr ?_, Int.toNat_of_nonneg hz_pos.le⟩
      rwa [Int.toNat_of_nonneg hz_pos.le]

/-- For a proper numerical semigroup `S ≠ ⊤`, `S ∪ PF(S)` is a numerical semigroup. -/
theorem proposition2_isNumericalSemigroup_unionPseudoFrobenius {S : AddSubmonoid ℕ}
    (hS : S.IsNumericalSemigroup) (hSne : S ≠ ⊤) :
    (unionPseudoFrobenius hS).IsNumericalSemigroup := by
  rw [isNumericalSemigroup_def]
  exact hS.finite_numericalGaps.subset fun n hn ↦
    (mem_numericalGaps _).mpr fun hmem ↦
      hn ((coe_unionPseudoFrobenius_eq_union_toNat hS hSne).symm ▸ Or.inl hmem)

/-- Elementwise characterization of ideal extensions: for numerical semigroups `S` and `Δ`,
`Δ` is an ideal extension of `S` if and only if `S ≤ Δ` and every `d ∈ Δ \ S` satisfies
`(d : ℤ) ∈ S.pseudoFrobeniusSet`. -/
theorem theorem3_isIdealExtension_iff_forall {S Δ : AddSubmonoid ℕ}
    (hS : S.IsNumericalSemigroup) (hΔ : Δ.IsNumericalSemigroup) :
    IsIdealExtension Δ S ↔ S ≤ Δ ∧ ∀ d ∈ Δ, d ∉ S → (d : ℤ) ∈ S.pseudoFrobeniusSet := by
  rw [isIdealExtension_iff, isISemigroup_iff, isSemigroupIdeal_iff]
  constructor
  · rintro ⟨_, _, _, hsub, hmul⟩
    have hle : S ≤ Δ := fun n hn ↦ by
      rcases eq_or_ne n 0 with rfl | hn0
      · exact Δ.zero_mem
      · exact hsub ⟨hn, hn0⟩
    refine ⟨hle, fun d hd hdS ↦ natCast_mem_pseudoFrobeniusSet_iff.mpr ⟨hdS, fun s hs hs0 ↦ ?_⟩⟩
    rw [add_comm]
    exact (hmul s ⟨hs, hs0⟩ d hd).1
  · rintro ⟨hle, hpf⟩
    refine ⟨hS, hΔ, ?_, fun n hn ↦ hle hn.1, fun a ⟨haS, ha0⟩ d hd ↦ ?_⟩
    · obtain ⟨p, hpS, hp_pos⟩ := hS.exists_pos
      exact ⟨p, hpS, hp_pos.ne'⟩
    · refine ⟨?_, by simp only [Set.mem_singleton_iff] at ha0 ⊢; omega⟩
      by_cases hdS : d ∈ S
      · exact S.add_mem haS hdS
      · rw [add_comm]
        exact (natCast_mem_pseudoFrobeniusSet_iff.mp (hpf d hd hdS)).2 a haS ha0

/-- Characterization of ideal extensions in `ℤ`: for numerical semigroups `S` and `Δ`,
`IsIdealExtension Δ S` if and only if `S ≤ Δ` and `Nat.cast '' Δ ⊆ Nat.cast '' S ∪ PF(S)`. -/
theorem theorem3_isIdealExtension_iff {S Δ : AddSubmonoid ℕ}
    (hS : S.IsNumericalSemigroup) (hΔ : Δ.IsNumericalSemigroup) :
    IsIdealExtension Δ S ↔
      S ≤ Δ ∧
        (Nat.cast '' (Δ : Set ℕ) : Set ℤ) ⊆ Nat.cast '' (S : Set ℕ) ∪ S.pseudoFrobeniusSet := by
  rw [theorem3_isIdealExtension_iff_forall hS hΔ]
  refine and_congr_right fun _ ↦ ?_
  constructor
  · rintro h _ ⟨d, hd, rfl⟩
    by_cases hdS : d ∈ S
    · exact Or.inl ⟨d, hdS, rfl⟩
    · exact Or.inr (h d hd hdS)
  · intro hsub d hd hdS
    rcases hsub ⟨d, hd, rfl⟩ with ⟨s, hs, heq⟩ | hpf
    · exact absurd ((Nat.cast_injective heq) ▸ hs) hdS
    · exact hpf

private noncomputable def filterPseudoFrobenius (S : AddSubmonoid ℕ)
    (hS : S.IsNumericalSemigroup) (Δ : AddSubmonoid ℕ) : Finset ℤ := by
  classical
  exact (finite_pseudoFrobeniusSet hS).toFinset.filter (fun x ↦ ∃ d ∈ Δ, (d : ℤ) = x)

private lemma injOn_filter_pseudoFrobenius {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup) :
    Set.InjOn (filterPseudoFrobenius S hS) (idealExtensionsOf S) := by
  classical
  intro Δ₁ h₁ Δ₂ h₂ heq
  rw [mem_idealExtensionsOf_iff, isISemigroup_iff] at h₁ h₂
  have h1 := (theorem3_isIdealExtension_iff_forall hS h₁.2.1).mp (isIdealExtension_iff.mpr h₁)
  have h2 := (theorem3_isIdealExtension_iff_forall hS h₂.2.1).mp (isIdealExtension_iff.mpr h₂)
  apply le_antisymm
  · intro d hd₁
    by_cases hdS : d ∈ S
    · exact h2.1 hdS
    · have hd_pf : (d : ℤ) ∈ S.pseudoFrobeniusSet := h1.2 d hd₁ hdS
      have hmem₁ : (d : ℤ) ∈ filterPseudoFrobenius S hS Δ₁ := by
        unfold filterPseudoFrobenius
        rw [Finset.mem_filter, Set.Finite.mem_toFinset]
        exact ⟨hd_pf, d, hd₁, rfl⟩
      rw [heq] at hmem₁
      unfold filterPseudoFrobenius at hmem₁
      rw [Finset.mem_filter] at hmem₁
      obtain ⟨a, ha₂, haeq⟩ := hmem₁.2
      exact Nat.cast_injective haeq ▸ ha₂
  · intro d hd₂
    by_cases hdS : d ∈ S
    · exact h1.1 hdS
    · have hd_pf : (d : ℤ) ∈ S.pseudoFrobeniusSet := h2.2 d hd₂ hdS
      have hmem₂ : (d : ℤ) ∈ filterPseudoFrobenius S hS Δ₂ := by
        unfold filterPseudoFrobenius
        rw [Finset.mem_filter, Set.Finite.mem_toFinset]
        exact ⟨hd_pf, d, hd₂, rfl⟩
      rw [← heq] at hmem₂
      unfold filterPseudoFrobenius at hmem₂
      rw [Finset.mem_filter] at hmem₂
      obtain ⟨a, ha₁, haeq⟩ := hmem₂.2
      exact Nat.cast_injective haeq ▸ ha₁

/-- Every numerical semigroup has finitely many ideal extensions. -/
theorem finite_idealExtensionsOf {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup) :
    (idealExtensionsOf S).Finite := by
  classical
  have hmaps : Set.MapsTo (filterPseudoFrobenius S hS) (idealExtensionsOf S)
      ((finite_pseudoFrobeniusSet hS).toFinset.powerset : Set (Finset ℤ)) := fun Δ _ ↦ by
    rw [Finset.mem_coe, Finset.mem_powerset]
    unfold filterPseudoFrobenius
    convert Finset.filter_subset _ _
  have himg : (filterPseudoFrobenius S hS '' idealExtensionsOf S).Finite :=
    (finite_pseudoFrobeniusSet hS).toFinset.powerset.finite_toSet.subset hmaps.image_subset
  exact himg.of_finite_image (injOn_filter_pseudoFrobenius hS)

/-- A numerical semigroup `S` has at most `2 ^ S.numericalType` ideal extensions. -/
theorem corollary4_card_idealExtensionsOf_le {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup) :
    Nat.card (idealExtensionsOf S) ≤ 2 ^ S.numericalType := by
  classical
  have hmaps : Set.MapsTo (filterPseudoFrobenius S hS) (idealExtensionsOf S)
      ((finite_pseudoFrobeniusSet hS).toFinset.powerset : Set (Finset ℤ)) := fun Δ _ ↦ by
    rw [Finset.mem_coe, Finset.mem_powerset]
    unfold filterPseudoFrobenius
    convert Finset.filter_subset _ _
  have hle := Set.ncard_le_ncard_of_injOn (filterPseudoFrobenius S hS) hmaps
    (injOn_filter_pseudoFrobenius hS)
    (finite_pseudoFrobeniusSet hS).toFinset.powerset.finite_toSet
  rw [← Nat.card_coe_set_eq, Set.ncard_coe_finset, Finset.card_powerset,
    ← Set.ncard_eq_toFinset_card _ (finite_pseudoFrobeniusSet hS), ← numericalType_def] at hle
  exact hle

/-- Apéry-set structure: for a numerical semigroup `S` and positive `n ∈ S`, `|Ap(S, n)| = n`
and `Ap(S, n)` is enumerated injectively by `w(i) = min {s ∈ S | s ≡ i [MOD n]}` for
`i ∈ Fin n`, with `w(0) = 0`. -/
theorem proposition5_aperySet {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup) {n : ℕ}
    (hn : n ∈ S) (hn_pos : 0 < n) :
    Nat.card (S.aperySet n) = n ∧
      ((hS.aperySetEquivFin hn hn_pos).symm ⟨0, hn_pos⟩ : ℕ) = 0 ∧
      Function.Injective (fun i : Fin n ↦ ((hS.aperySetEquivFin hn hn_pos).symm i : ℕ)) ∧
      (∀ i : Fin n,
        IsLeast {s ∈ S | s ≡ i.1 [MOD n]} ((hS.aperySetEquivFin hn hn_pos).symm i : ℕ)) ∧
      S.aperySet n =
        Set.range (fun i : Fin n ↦ ((hS.aperySetEquivFin hn hn_pos).symm i : ℕ)) := by
  let e := hS.aperySetEquivFin hn hn_pos
  refine ⟨hS.natCard_aperySet hn, hS.aperySetEquivFin_symm_zero hn hn_pos, ?_, ?_, ?_⟩
  · intro i j hij
    exact e.symm.injective (Subtype.ext hij)
  · intro i
    have hmem : (e.symm i : ℕ) ∈ S.aperySet n := (e.symm i).2
    have hmod_app : e (e.symm i) = i := e.apply_symm_apply i
    have hmod : (e.symm i : ℕ) ≡ i.1 [MOD n] := by
      have hval := congrArg Fin.val hmod_app
      rw [hS.aperySetEquivFin_apply] at hval
      change (e.symm i : ℕ) % n = i.1 at hval
      rw [Nat.ModEq, hval, Nat.mod_eq_of_lt i.2]
    have hleast := (mem_aperySet_iff_isLeast hn hn_pos).mp hmem
    refine ⟨⟨hleast.1.1, hmod⟩, fun t ⟨htS, htmod⟩ ↦ ?_⟩
    exact hleast.2 ⟨htS, htmod.trans hmod.symm⟩
  · ext s
    simp only [Set.mem_range]
    constructor
    · intro hs
      refine ⟨e ⟨s, hs⟩, ?_⟩
      exact congrArg Subtype.val (e.symm_apply_apply ⟨s, hs⟩)
    · rintro ⟨i, rfl⟩
      exact (e.symm i).2

/-- Characterization of `PF(S)` via maximal elements of `Ap(S, n)` under the Kunz order `≤_S`,
for any additive submonoid `S ≤ ℕ` and positive `n ∈ S`. -/
theorem proposition6_pseudoFrobenius_eq_maximals_aperySet {S : AddSubmonoid ℕ}
    {n : ℕ} (hn : n ∈ S) (hn_pos : 0 < n) :
    S.pseudoFrobeniusSet =
      (fun w : ℕ ↦ (w : ℤ) - n) ''
        {w ∈ S.aperySet n | ∀ w' ∈ S.aperySet n, S.SemigroupLE w w' → w' = w} :=
  S.pseudoFrobeniusSet_eq_image_semigroupMaximals_aperySet hn hn_pos

/-- A set `A ⊆ ℤ` is `i(S)`-pertinent if `A ⊆ S.pseudoFrobeniusSet` and whenever `a, b ∈ A`
satisfy `a + b ∈ S.pseudoFrobeniusSet`, we have `a + b ∈ A`. -/
def IsIPertinentSet (S : AddSubmonoid ℕ) (A : Set ℤ) : Prop :=
  A ⊆ S.pseudoFrobeniusSet ∧ ∀ a ∈ A, ∀ b ∈ A, a + b ∈ S.pseudoFrobeniusSet → a + b ∈ A

/-- Definitional unfolding of `IsIPertinentSet`. -/
theorem isIPertinentSet_def (S : AddSubmonoid ℕ) (A : Set ℤ) :
    IsIPertinentSet S A ↔
      A ⊆ S.pseudoFrobeniusSet ∧ ∀ a ∈ A, ∀ b ∈ A, a + b ∈ S.pseudoFrobeniusSet → a + b ∈ A :=
  Iff.rfl

/-- Equivalence characterization of `IsIPertinentSet`. -/
@[simp, grind =]
theorem isIPertinentSet_iff {S : AddSubmonoid ℕ} {A : Set ℤ} :
    IsIPertinentSet S A ↔
      A ⊆ S.pseudoFrobeniusSet ∧ ∀ a ∈ A, ∀ b ∈ A, a + b ∈ S.pseudoFrobeniusSet → a + b ∈ A :=
  Iff.rfl

/-- The additive submonoid of `ℕ` generated by `S` together with the nonnegative integers in
`A : Set ℤ`. -/
def unionIntSubset (S : AddSubmonoid ℕ) (A : Set ℤ) : AddSubmonoid ℕ :=
  AddSubmonoid.closure ((S : Set ℕ) ∪ {n : ℕ | (n : ℤ) ∈ A})

/-- Definitional unfolding of `unionIntSubset`. -/
theorem unionIntSubset_def (S : AddSubmonoid ℕ) (A : Set ℤ) :
    unionIntSubset S A = AddSubmonoid.closure ((S : Set ℕ) ∪ {n : ℕ | (n : ℤ) ∈ A}) :=
  rfl

/-- Every submonoid `S` is contained in `unionIntSubset S A`. -/
theorem le_unionIntSubset (S : AddSubmonoid ℕ) (A : Set ℤ) : S ≤ unionIntSubset S A :=
  fun _ hn ↦ subset_closure (Or.inl hn)

/-- If `(n : ℤ) ∈ A`, then `n ∈ unionIntSubset S A`. -/
theorem mem_unionIntSubset_of_mem {S : AddSubmonoid ℕ} {A : Set ℤ} {n : ℕ} (hn : (n : ℤ) ∈ A) :
    n ∈ unionIntSubset S A :=
  subset_closure (Or.inr hn)

/-- For any numerical semigroup `S` and any `A : Set ℤ`, `unionIntSubset S A` is a numerical
semigroup. -/
theorem isNumericalSemigroup_unionIntSubset {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup)
    (A : Set ℤ) : (unionIntSubset S A).IsNumericalSemigroup := by
  rw [isNumericalSemigroup_def]
  exact hS.finite_numericalGaps.subset fun n hn ↦
    (mem_numericalGaps S).mpr fun hmem ↦ hn (le_unionIntSubset S A hmem)

/-- For a proper numerical semigroup `S ≠ ⊤` and an `i(S)`-pertinent set `A`, no new elements
are generated beyond `S ∪ {n : ℕ | (n : ℤ) ∈ A}`. -/
theorem coe_unionIntSubset_of_isIPertinentSet {S : AddSubmonoid ℕ}
    (hS : S.IsNumericalSemigroup) (hSne : S ≠ ⊤) {A : Set ℤ} (hA : IsIPertinentSet S A) :
    (unionIntSubset S A : Set ℕ) = (S : Set ℕ) ∪ {n : ℕ | (n : ℤ) ∈ A} := by
  let M : AddSubmonoid ℕ :=
    { carrier := (S : Set ℕ) ∪ {n : ℕ | (n : ℤ) ∈ A}
      zero_mem' := Or.inl S.zero_mem
      add_mem' := by
        intro a b ha hb
        rcases ha with haS | haA <;> rcases hb with hbS | hbA
        · exact Or.inl (S.add_mem haS hbS)
        · rcases eq_or_ne a (0 : ℕ) with rfl | ha0
          · simpa using Or.inr hbA
          · exact Or.inl (by
              rw [add_comm]
              exact (natCast_mem_pseudoFrobeniusSet_iff.mp (hA.1 hbA)).2 a haS ha0)
        · rcases eq_or_ne b (0 : ℕ) with rfl | hb0
          · simpa using Or.inr haA
          · exact Or.inl ((natCast_mem_pseudoFrobeniusSet_iff.mp (hA.1 haA)).2 b hbS hb0)
        · rcases add_mem_or_mem_pseudoFrobeniusSet hS hSne (hA.1 haA) (hA.1 hbA) with
            ⟨s, hsS, hseq⟩ | hpf
          · exact Or.inl ((Nat.cast_injective hseq : s = a + b) ▸ hsS)
          · refine Or.inr ?_
            change ((a + b : ℕ) : ℤ) ∈ A
            rw [Nat.cast_add]
            exact hA.2 _ haA _ hbA (by simpa [Nat.cast_add] using hpf) }
  have hle : unionIntSubset S A ≤ M := by
    rw [unionIntSubset_def, closure_le]
    exact le_rfl
  exact Set.Subset.antisymm hle subset_closure

/-- Membership characterization of `unionIntSubset S A` when `S ≠ ⊤` and `A` is
`i(S)`-pertinent. -/
theorem mem_unionIntSubset_iff_of_isIPertinentSet {S : AddSubmonoid ℕ}
    (hS : S.IsNumericalSemigroup) (hSne : S ≠ ⊤) {A : Set ℤ} (hA : IsIPertinentSet S A)
    {n : ℕ} : n ∈ unionIntSubset S A ↔ n ∈ S ∨ (n : ℤ) ∈ A := by
  rw [← SetLike.mem_coe, coe_unionIntSubset_of_isIPertinentSet hS hSne hA]
  rfl

/-- In `ℤ`, `Nat.cast '' (unionIntSubset S A)` equals `(Nat.cast '' S) ∪ A` whenever `S ≠ ⊤` and
`A` is `i(S)`-pertinent. -/
theorem natCast_image_unionIntSubset_of_isIPertinentSet {S : AddSubmonoid ℕ}
    (hS : S.IsNumericalSemigroup) (hSne : S ≠ ⊤) {A : Set ℤ} (hA : IsIPertinentSet S A) :
    (Nat.cast '' (unionIntSubset S A : Set ℕ) : Set ℤ) = Nat.cast '' (S : Set ℕ) ∪ A := by
  ext z
  simp only [Set.mem_image, SetLike.mem_coe, mem_unionIntSubset_iff_of_isIPertinentSet hS hSne hA,
    Set.mem_union]
  constructor
  · rintro ⟨n, hnS | hnA, rfl⟩
    · exact Or.inl ⟨n, hnS, rfl⟩
    · exact Or.inr hnA
  · rintro (⟨n, hnS, rfl⟩ | hzA)
    · exact ⟨n, Or.inl hnS, rfl⟩
    · have hz_pos : 0 < z := pos_of_mem_pseudoFrobeniusSet hS hSne (hA.1 hzA)
      refine ⟨z.toNat, Or.inr ?_, Int.toNat_of_nonneg hz_pos.le⟩
      rwa [Int.toNat_of_nonneg hz_pos.le]

/-- For a proper numerical semigroup `S ≠ ⊤` and an `i(S)`-pertinent set `A`,
`unionIntSubset S A` is an ideal extension of `S`. -/
theorem isIdealExtension_unionIntSubset {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup)
    (hSne : S ≠ ⊤) {A : Set ℤ} (hA : IsIPertinentSet S A) :
    IsIdealExtension (unionIntSubset S A) S := by
  rw [theorem3_isIdealExtension_iff hS (isNumericalSemigroup_unionIntSubset hS A),
    natCast_image_unionIntSubset_of_isIPertinentSet hS hSne hA]
  exact ⟨le_unionIntSubset S A, Set.union_subset_union_right _ hA.1⟩

/-- Distinct `i(S)`-pertinent sets yield distinct ideal extensions via `unionIntSubset S` whenever
`S ≠ ⊤`. -/
theorem injOn_unionIntSubset_isIPertinentSet {S : AddSubmonoid ℕ}
    (hS : S.IsNumericalSemigroup) (hSne : S ≠ ⊤) :
    Set.InjOn (unionIntSubset S) {A : Set ℤ | IsIPertinentSet S A} := by
  intro A₁ hA₁ A₂ hA₂ heq
  have himg : Nat.cast '' (S : Set ℕ) ∪ A₁ = Nat.cast '' (S : Set ℕ) ∪ A₂ := by
    rw [← natCast_image_unionIntSubset_of_isIPertinentSet hS hSne hA₁,
      ← natCast_image_unionIntSubset_of_isIPertinentSet hS hSne hA₂, heq]
  ext z
  constructor
  · intro hz₁
    have hz : z ∈ Nat.cast '' (S : Set ℕ) ∪ A₂ := himg ▸ Or.inr hz₁
    rcases hz with ⟨s, hs, rfl⟩ | hz₂
    · exact absurd rfl ((mem_pseudoFrobeniusSet_iff.mp (hA₁.1 hz₁)).1 s hs)
    · exact hz₂
  · intro hz₂
    have hz : z ∈ Nat.cast '' (S : Set ℕ) ∪ A₁ := himg.symm ▸ Or.inr hz₂
    rcases hz with ⟨s, hs, rfl⟩ | hz₁
    · exact absurd rfl ((mem_pseudoFrobeniusSet_iff.mp (hA₂.1 hz₂)).1 s hs)
    · exact hz₁

/-- Characterization of when `S ∪ A` is a numerical semigroup: for a proper numerical semigroup
`S ≠ ⊤` and `A ⊆ PF(S)`, there exists a numerical semigroup `Δ` with `Nat.cast '' Δ = Nat.cast ''
S ∪ A` if and only if `A` is closed under sums landing in `PF(S)`. -/
theorem proposition8_isNumericalSemigroup_union_iff {S : AddSubmonoid ℕ}
    (hS : S.IsNumericalSemigroup) (hSne : S ≠ ⊤) {A : Set ℤ} (hA : A ⊆ S.pseudoFrobeniusSet) :
    (∃ Δ : AddSubmonoid ℕ, Δ.IsNumericalSemigroup ∧
      (Nat.cast '' (Δ : Set ℕ) : Set ℤ) = Nat.cast '' (S : Set ℕ) ∪ A) ↔
      ∀ a ∈ A, ∀ b ∈ A, a + b ∈ S.pseudoFrobeniusSet → a + b ∈ A := by
  constructor
  · rintro ⟨Δ, _, hΔ_eq⟩ a ha b hb hab_pf
    have ha_img : a ∈ Nat.cast '' (Δ : Set ℕ) := hΔ_eq.symm ▸ Or.inr ha
    have hb_img : b ∈ Nat.cast '' (Δ : Set ℕ) := hΔ_eq.symm ▸ Or.inr hb
    obtain ⟨m, hm, rfl⟩ := ha_img
    obtain ⟨n, hn, rfl⟩ := hb_img
    have hsum_img : ((m + n : ℕ) : ℤ) ∈ Nat.cast '' (Δ : Set ℕ) := ⟨m + n, Δ.add_mem hm hn, rfl⟩
    rw [hΔ_eq, Nat.cast_add] at hsum_img
    rcases hsum_img with ⟨s, hs, hseq⟩ | hab_A
    · exact absurd hseq ((mem_pseudoFrobeniusSet_iff.mp hab_pf).1 s hs)
    · exact hab_A
  · intro hclosed
    have hIP : IsIPertinentSet S A := ⟨hA, hclosed⟩
    exact ⟨unionIntSubset S A, isNumericalSemigroup_unionIntSubset hS A,
      natCast_image_unionIntSubset_of_isIPertinentSet hS hSne hIP⟩

/-- Equivalence between `(Nat.cast '' (unionIntSubset S A)) = Nat.cast '' S ∪ A` and
`IsIPertinentSet S A` when `S ≠ ⊤` and `A ⊆ PF(S)`. -/
theorem proposition8_isIPertinentSet_iff {S : AddSubmonoid ℕ}
    (hS : S.IsNumericalSemigroup) (hSne : S ≠ ⊤) {A : Set ℤ} (hA : A ⊆ S.pseudoFrobeniusSet) :
    (Nat.cast '' (unionIntSubset S A : Set ℕ) : Set ℤ) = Nat.cast '' (S : Set ℕ) ∪ A ↔
      IsIPertinentSet S A := by
  refine ⟨fun heq ↦ ⟨hA, ?_⟩, fun hIP ↦ natCast_image_unionIntSubset_of_isIPertinentSet hS hSne hIP⟩
  exact (proposition8_isNumericalSemigroup_union_iff hS hSne hA).mp
    ⟨unionIntSubset S A, isNumericalSemigroup_unionIntSubset hS A, heq⟩

/-- Every ideal extension of a proper numerical semigroup `S ≠ ⊤` arises as `unionIntSubset S A`
for an `i(S)`-pertinent set `A`, and conversely. -/
theorem corollary9_idealExtensionsOf_eq {S : AddSubmonoid ℕ}
    (hS : S.IsNumericalSemigroup) (hSne : S ≠ ⊤) :
    idealExtensionsOf S = {Δ | ∃ A : Set ℤ, IsIPertinentSet S A ∧ Δ = unionIntSubset S A} := by
  ext Δ
  rw [mem_idealExtensionsOf_eq]
  simp only [Set.mem_ofPred_eq]
  constructor
  · intro hExt
    have hΔ : Δ.IsNumericalSemigroup := (isIdealExtension_iff.mp hExt).2.1
    obtain ⟨hle, himg⟩ := (theorem3_isIdealExtension_iff hS hΔ).mp hExt
    let A : Set ℤ := (Nat.cast '' (Δ : Set ℕ)) ∩ S.pseudoFrobeniusSet
    have hA_sub : A ⊆ S.pseudoFrobeniusSet := Set.inter_subset_right
    have hΔ_img : (Nat.cast '' (Δ : Set ℕ) : Set ℤ) = Nat.cast '' (S : Set ℕ) ∪ A := by
      ext z
      constructor
      · intro hz
        rcases himg hz with hzS | hzpf
        · exact Or.inl hzS
        · exact Or.inr ⟨hz, hzpf⟩
      · rintro (⟨s, hs, rfl⟩ | ⟨hz, _⟩)
        · exact ⟨s, hle hs, rfl⟩
        · exact hz
    have hclosed :=
      (proposition8_isNumericalSemigroup_union_iff hS hSne hA_sub).mp
        ⟨Δ, hΔ, hΔ_eq_of_hΔ_img hΔ_img⟩
    have hIP : IsIPertinentSet S A := ⟨hA_sub, hclosed⟩
    refine ⟨A, hIP, ?_⟩
    have heq_img :
        (Nat.cast '' (Δ : Set ℕ) : Set ℤ) = Nat.cast '' (unionIntSubset S A : Set ℕ) :=
      hΔ_img.trans (natCast_image_unionIntSubset_of_isIPertinentSet hS hSne hIP).symm
    ext n
    constructor
    · intro hn
      have hn_img : (n : ℤ) ∈ Nat.cast '' (unionIntSubset S A : Set ℕ) :=
        heq_img ▸ ⟨n, hn, rfl⟩
      obtain ⟨m, hm, hmn⟩ := hn_img
      exact Nat.cast_injective hmn ▸ hm
    · intro hn
      have hn_img : (n : ℤ) ∈ Nat.cast '' (Δ : Set ℕ) := heq_img.symm ▸ ⟨n, hn, rfl⟩
      obtain ⟨m, hm, hmn⟩ := hn_img
      exact Nat.cast_injective hmn ▸ hm
  · rintro ⟨A, hIP, rfl⟩
    exact isIdealExtension_unionIntSubset hS hSne hIP
where
  hΔ_eq_of_hΔ_img {Δ : AddSubmonoid ℕ} {A : Set ℤ}
      (h : (Nat.cast '' (Δ : Set ℕ) : Set ℤ) = Nat.cast '' (S : Set ℕ) ∪ A) :
      (Nat.cast '' (Δ : Set ℕ) : Set ℤ) = Nat.cast '' (S : Set ℕ) ∪ A := h

/-- Image formulation of `corollary9_idealExtensionsOf_eq`: for `S ≠ ⊤`, `idealExtensionsOf S` is
the image of `{A | IsIPertinentSet S A}` under `unionIntSubset S`. -/
theorem corollary9_idealExtensionsOf_eq_image {S : AddSubmonoid ℕ}
    (hS : S.IsNumericalSemigroup) (hSne : S ≠ ⊤) :
    idealExtensionsOf S = unionIntSubset S '' {A : Set ℤ | IsIPertinentSet S A} := by
  rw [corollary9_idealExtensionsOf_eq hS hSne]
  ext Δ
  simp [eq_comm]

end SectionOne

end Papers.arxiv_2202_00920
