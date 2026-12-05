module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amartya Goswami, "Is\'{e}ki spaces of
   semirings", arXiv:2212.14769, https://arxiv.org/abs/2212.14769. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2212_14769.Defs
public import PaperLib.Topology.Order.LowerSpectral
public import Mathlib.RingTheory.Jacobson.Radical
public import Mathlib.RingTheory.Spectrum.Maximal.Topology
public import Mathlib.RingTheory.Spectrum.Prime.Topology

/-!
# Algebraic Preliminaries, Topological Bridges, and Iséki Spaces of Semirings

This module develops the algebraic and topological foundations for Iséki spaces of commutative
semirings (`arXiv:2212.14769`, Sections 2–3) on top of `Papers.arxiv_2212_14769.Defs` under
standard Lean axioms (see `Papers/arxiv_2212_14769/README.md`):

1. **Irreducible ideals and Jacobson radical**:
   `isIrreducibleIdeal_iff_proper`, `isStronglyIrreducible_iff_proper`, implications to
   `IsIrreducibleIdeal`, and `semiringJacobson_eq_ringJacobson`.
2. **Distinguished ideal spectra and semiring ideal lemmas**: properness (`⊤ ∉ σ`), maximal
   inclusions, zero-ideal membership, `mem_radical_iff_exists_pos_pow`, `radical_eq_sInf_prime`,
   `exists_le_maximal_of_ne_top`, and `isPrime_of_isMaximal`.
3. **Iséki spaces, upper-cone calculus, $T_0$ separation, and contraction**: closed subbasis
   characterizations, `closure_singleton_eq_upCone`, `isIrreducible_upCone_of_mem`,
   `isIrreducible_upCone_of_mem_upCone`, upper-cone lattice/radical calculus,
   `instT0SpaceIsekiSpace`, and unconditional contraction for `properSpectrumSet`,
   `primeSpectrumSet`, `primarySpectrumSet`, and `radicalSpectrumSet`.
4. **Canonical Mathlib topological bridges**: `toWithLower`, `isEmbedding_toWithLower`,
   `homeomorphSubtypeWithLower`, `homeomorphPrimeSpectrum`, and `homeomorphMaximalSpectrum`.

## Source correspondence

- Section 2: `isIrreducibleIdeal_iff_proper`,
  `isStronglyIrreducible_iff_proper`, `semiringJacobson_eq_ringJacobson`,
  `mem_radical_iff_exists_pos_pow`, `radical_eq_sInf_prime`, `exists_le_maximal_of_ne_top`,
  `isPrime_of_isMaximal`.
- Section 3: `isClosed_upCone`, `upCone_antitone`, `upCone_bot`, `upCone_top`,
  `upCone_union_subset_upCone_inf`, `upCone_inf_subset_upCone_mul`, `iInter_upCone_eq_upCone_iSup`,
  `sInter_upCone_eq_upCone_sSup`, `upCone_radical_subset`, `forall_isRadical_iff_upCone_radical_eq`,
  `closure_singleton_eq_upCone`, `isIrreducible_upCone`, `isIrreducible_upCone_of_mem`,
  `isIrreducible_upCone_of_mem_upCone`, `instT0SpaceIsekiSpace`.
- Formalization notes: in (1), $\mathfrak{o}^{\uparrow}$ denotes `Set.univ`
  (`upCone_bot`), and in (5), a spectrum of radical ideals satisfies
  `forall_isRadical_iff_upCone_radical_eq`; see `Papers/arxiv_2212_14769/README.md`.
-/

@[expose] public section

namespace Papers.arxiv_2212_14769

/-! ### 1. Irreducible Ideals, Jacobson Radical, and Homomorphism Kernels -/

section AlgebraicFoundations

variable {S S' : Type*} [CommSemiring S] [CommSemiring S']

/-- Every irreducible ideal is proper. -/
theorem IsIrreducibleIdeal.ne_top {I : Ideal S} (hI : IsIrreducibleIdeal I) : I ≠ ⊤ := hI.1

/-- If `I` is an irreducible ideal and `A ⊓ B = I`, then `A = I` or `B = I`. -/
theorem IsIrreducibleIdeal.eq_or_eq_of_inf_eq {I A B : Ideal S} (hI : IsIrreducibleIdeal I)
    (hAB : A ⊓ B = I) : A = I ∨ B = I := hI.2 hAB

/-- An ideal `I` is irreducible if and only if it is proper and cannot be expressed as the
intersection of two proper ideals `A ≠ ⊤`, `B ≠ ⊤` equal to `I` only trivially. -/
theorem isIrreducibleIdeal_iff_proper {I : Ideal S} :
    IsIrreducibleIdeal I ↔
      I ≠ ⊤ ∧ ∀ ⦃A B : Ideal S⦄, A ≠ ⊤ → B ≠ ⊤ → A ⊓ B = I → A = I ∨ B = I := by
  refine ⟨fun h ↦ ⟨h.1, fun A B _ _ hAB ↦ h.2 hAB⟩, fun ⟨hI, h⟩ ↦ ⟨hI, fun A B hAB ↦ ?_⟩⟩
  by_cases hA : A = ⊤
  · exact Or.inr (by rw [← hAB, hA, top_inf_eq])
  · by_cases hB : B = ⊤
    · exact Or.inl (by rw [← hAB, hB, inf_top_eq])
    · exact h hA hB hAB

/-- An ideal `I` is strongly irreducible if and only if it is proper and `A ⊓ B ≤ I` implies
`A ≤ I ∨ B ≤ I` for all proper ideals `A ≠ ⊤`, `B ≠ ⊤`. -/
theorem isStronglyIrreducible_iff_proper {I : Ideal S} :
    I.IsStronglyIrreducible ↔
      I ≠ ⊤ ∧ ∀ ⦃A B : Ideal S⦄, A ≠ ⊤ → B ≠ ⊤ → A ⊓ B ≤ I → A ≤ I ∨ B ≤ I := by
  rw [Ideal.isStronglyIrreducible_iff]
  refine ⟨fun h ↦ ⟨h.1, fun A B _ _ hAB ↦ h.2 hAB⟩, fun ⟨hI, h⟩ ↦ ⟨hI, fun A B hAB ↦ ?_⟩⟩
  by_cases hA : A = ⊤
  · exact Or.inr (by simpa [hA] using hAB)
  · by_cases hB : B = ⊤
    · exact Or.inl (by simpa [hB] using hAB)
    · exact h hA hB hAB

/-- Every strongly irreducible ideal of a commutative semiring is irreducible. -/
theorem isIrreducibleIdeal_of_isStronglyIrreducible {I : Ideal S}
    (hI : I.IsStronglyIrreducible) : IsIrreducibleIdeal I :=
  ⟨hI.ne_top, fun _ _ hAB ↦
    (hI.inf_le hAB.le).imp
      (fun hA ↦ le_antisymm hA (hAB ▸ inf_le_left))
      (fun hB ↦ le_antisymm hB (hAB ▸ inf_le_right))⟩

/-- Every prime ideal of a commutative semiring is irreducible. -/
theorem isIrreducibleIdeal_of_isPrime {I : Ideal S} (hI : I.IsPrime) : IsIrreducibleIdeal I :=
  isIrreducibleIdeal_of_isStronglyIrreducible hI.isStronglyIrreducible

/-- Every maximal ideal of a commutative semiring is irreducible. -/
theorem isIrreducibleIdeal_of_isMaximal {I : Ideal S} (hI : I.IsMaximal) : IsIrreducibleIdeal I :=
  isIrreducibleIdeal_of_isPrime hI.isPrime

/-- On any commutative ring `R`, `semiringJacobson R` coincides with Mathlib's `Ring.jacobson R`. -/
theorem semiringJacobson_eq_ringJacobson (R : Type*) [CommRing R] :
    semiringJacobson R = Ring.jacobson R := by
  rw [semiringJacobson_def, Ring.jacobson_eq_sInf_isMaximal]

end AlgebraicFoundations

/-! ### 2. Distinguished Ideal Spectra and Semiring Ideal Propositions -/

section SpectraAndPreliminaries

variable {S : Type*} [CommSemiring S]

/-- The improper ideal `⊤` does not belong to `properSpectrumSet S`. -/
theorem top_notMem_properSpectrumSet : (⊤ : Ideal S) ∉ properSpectrumSet S := fun h ↦ h rfl

/-- The improper ideal `⊤` does not belong to `primeSpectrumSet S`. -/
theorem top_notMem_primeSpectrumSet : (⊤ : Ideal S) ∉ primeSpectrumSet S := fun h ↦ h.ne_top rfl

/-- The improper ideal `⊤` does not belong to `maximalSpectrumSet S`. -/
theorem top_notMem_maximalSpectrumSet :
    (⊤ : Ideal S) ∉ maximalSpectrumSet S := fun h ↦ h.ne_top rfl

/-- The improper ideal `⊤` does not belong to `primarySpectrumSet S`. -/
theorem top_notMem_primarySpectrumSet :
    (⊤ : Ideal S) ∉ primarySpectrumSet S := fun h ↦ h.ne_top rfl

/-- The improper ideal `⊤` does not belong to `stronglyIrreducibleSpectrumSet S`. -/
theorem top_notMem_stronglyIrreducibleSpectrumSet :
    (⊤ : Ideal S) ∉ stronglyIrreducibleSpectrumSet S := fun h ↦ h.ne_top rfl

/-- The improper ideal `⊤` does not belong to `irreducibleSpectrumSet S`. -/
theorem top_notMem_irreducibleSpectrumSet :
    (⊤ : Ideal S) ∉ irreducibleSpectrumSet S := fun h ↦ h.ne_top rfl

/-- The improper ideal `⊤` does not belong to `radicalSpectrumSet S`. -/
theorem top_notMem_radicalSpectrumSet : (⊤ : Ideal S) ∉ radicalSpectrumSet S := fun h ↦ h.2 rfl

/-- The improper ideal `⊤` does not belong to `fgProperSpectrumSet S`. -/
theorem top_notMem_fgProperSpectrumSet : (⊤ : Ideal S) ∉ fgProperSpectrumSet S := fun h ↦ h.2 rfl

/-- The improper ideal `⊤` does not belong to `principalProperSpectrumSet S`. -/
theorem top_notMem_principalProperSpectrumSet :
    (⊤ : Ideal S) ∉ principalProperSpectrumSet S := fun h ↦ h.2 rfl

/-- Every maximal ideal belongs to `properSpectrumSet S`. -/
theorem maximalSpectrumSet_subset_properSpectrumSet :
    maximalSpectrumSet S ⊆ properSpectrumSet S := fun _ hm ↦ hm.ne_top

/-- Every maximal ideal belongs to `primeSpectrumSet S`. -/
theorem maximalSpectrumSet_subset_primeSpectrumSet :
    maximalSpectrumSet S ⊆ primeSpectrumSet S := fun _ hm ↦ hm.isPrime

/-- Every maximal ideal belongs to `primarySpectrumSet S`. -/
theorem maximalSpectrumSet_subset_primarySpectrumSet :
    maximalSpectrumSet S ⊆ primarySpectrumSet S := fun _ hm ↦ hm.isPrime.isPrimary

/-- Every maximal ideal belongs to `stronglyIrreducibleSpectrumSet S`. -/
theorem maximalSpectrumSet_subset_stronglyIrreducibleSpectrumSet :
    maximalSpectrumSet S ⊆ stronglyIrreducibleSpectrumSet S :=
  fun _ hm ↦ hm.isPrime.isStronglyIrreducible

/-- Every maximal ideal belongs to `irreducibleSpectrumSet S`. -/
theorem maximalSpectrumSet_subset_irreducibleSpectrumSet :
    maximalSpectrumSet S ⊆ irreducibleSpectrumSet S := fun _ hm ↦ isIrreducibleIdeal_of_isMaximal hm

/-- Every maximal ideal belongs to `radicalSpectrumSet S`. -/
theorem maximalSpectrumSet_subset_radicalSpectrumSet :
    maximalSpectrumSet S ⊆ radicalSpectrumSet S := fun _ hm ↦ ⟨hm.isPrime.isRadical, hm.ne_top⟩

/-- In a nontrivial commutative semiring, the zero ideal `⊥` belongs to `properSpectrumSet S`. -/
theorem bot_mem_properSpectrumSet [Nontrivial S] :
    (⊥ : Ideal S) ∈ properSpectrumSet S := bot_ne_top

/-- In a nontrivial commutative semiring, the zero ideal `⊥` belongs to `fgProperSpectrumSet S`. -/
theorem bot_mem_fgProperSpectrumSet [Nontrivial S] :
    (⊥ : Ideal S) ∈ fgProperSpectrumSet S := ⟨⟨∅, by simp⟩, bot_ne_top⟩

/-- In a nontrivial commutative semiring, the zero ideal `⊥` belongs to
`principalProperSpectrumSet S`. -/
theorem bot_mem_principalProperSpectrumSet [Nontrivial S] :
    (⊥ : Ideal S) ∈ principalProperSpectrumSet S := ⟨bot_isPrincipal, bot_ne_top⟩

/-- An element `r : S` belongs to the radical `a.radical` if and only if `r ^ n ∈ a` for some
positive integer `0 < n`. -/
theorem mem_radical_iff_exists_pos_pow {a : Ideal S} {r : S} :
    r ∈ a.radical ↔ ∃ n : ℕ, 0 < n ∧ r ^ n ∈ a := by
  refine ⟨fun ⟨n, hn⟩ ↦ ?_, fun ⟨n, _, hn⟩ ↦ ⟨n, hn⟩⟩
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · rw [pow_zero] at hn
    exact ⟨1, Nat.one_pos, by simpa using a.mul_mem_left r hn⟩
  · exact ⟨n, hpos, hn⟩

/-- The radical of any ideal `a` of a commutative semiring `S` equals the intersection of all prime
ideals of `S` containing `a`. -/
theorem radical_eq_sInf_prime (a : Ideal S) :
    a.radical = sInf {p : Ideal S | a ≤ p ∧ p.IsPrime} :=
  a.radical_eq_sInf

/-- Every proper ideal `a ≠ ⊤` of a commutative semiring `S` is contained in at least one maximal
ideal of `S`. -/
theorem exists_le_maximal_of_ne_top {a : Ideal S} (ha : a ≠ ⊤) :
    ∃ m : Ideal S, m.IsMaximal ∧ a ≤ m :=
  Ideal.exists_le_maximal a ha

/-- Every maximal ideal of a commutative semiring is a prime ideal. -/
theorem isPrime_of_isMaximal {m : Ideal S} (hm : m.IsMaximal) : m.IsPrime := hm.isPrime

end SpectraAndPreliminaries

/-! ### 3. Iséki Spaces, Upper-Cone Calculus, $T_0$ Separation, and Contraction -/

section IsekiSpaces

variable {S S' : Type*} [CommSemiring S] [CommSemiring S']

/-- Unfolding of the topology on `IsekiSpace S σ` in terms of complements of `upCone σ a`. -/
theorem topologicalSpace_eq_generateFrom (σ : Set (Ideal S)) :
    (inferInstance : TopologicalSpace (IsekiSpace S σ)) =
      TopologicalSpace.generateFrom
        {U : Set (IsekiSpace S σ) | ∃ a : Ideal S, (upCone σ a)ᶜ = U} :=
  rfl

/-- Unfolding of the topology on `IsekiSpace S σ` in terms of complements of `closedSubbasis σ`,
matching the closed-subbasis form used by `IsClosed.eq_sInter_sUnion_of_closedSubbasis` and
`IsIrreducible.eq_sInter_of_closedSubbasis`. -/
theorem topologicalSpace_eq_generateFrom_closedSubbasis (σ : Set (Ideal S)) :
    (inferInstance : TopologicalSpace (IsekiSpace S σ)) =
      TopologicalSpace.generateFrom
        {U : Set (IsekiSpace S σ) | ∃ B ∈ closedSubbasis σ, Bᶜ = U} := by
  rw [topologicalSpace_eq_generateFrom]
  congr 1
  ext U
  simp [mem_closedSubbasis_iff]

variable {σ : Set (Ideal S)}

/-- Every upper cone `upCone σ a` is closed in `IsekiSpace S σ`. -/
theorem isClosed_upCone (a : Ideal S) : IsClosed (upCone σ a) := by
  rw [← isOpen_compl_iff]
  exact TopologicalSpace.GenerateOpen.basic _ ⟨a, rfl⟩

/-- The topological closure of a singleton `{y}` in `IsekiSpace S σ` equals the upper cone
`upCone σ y.asIdeal`. -/
theorem closure_singleton_eq_upCone (y : IsekiSpace S σ) :
    closure ({y} : Set (IsekiSpace S σ)) = upCone σ y.asIdeal := by
  refine Set.Subset.antisymm
    (closure_minimal (Set.singleton_subset_iff.mpr (mem_upCone_iff.mpr le_rfl))
      (isClosed_upCone y.asIdeal)) fun x hx ↦ ?_
  rw [isClosed_closure.eq_sInter_sUnion_of_closedSubbasis
    (topologicalSpace_eq_generateFrom_closedSubbasis σ)]
  rintro W ⟨ℱ, hℱ_sub, _, rfl, hyW⟩
  obtain ⟨B, hBℱ, hyB⟩ := Set.mem_sUnion.mp (hyW (subset_closure (Set.mem_singleton y)))
  obtain ⟨a, rfl⟩ := hℱ_sub hBℱ
  exact Set.mem_sUnion_of_mem ((mem_upCone_iff.mp hyB).trans (mem_upCone_iff.mp hx)) hBℱ

/-- Specialization in `IsekiSpace S σ` coincides with ideal inclusion:
`x ⤳ y ↔ x.asIdeal ≤ y.asIdeal`. -/
@[simp, grind =]
theorem specializes_iff_le {x y : IsekiSpace S σ} :
    x ⤳ y ↔ x.asIdeal ≤ y.asIdeal := by
  rw [specializes_iff_mem_closure, closure_singleton_eq_upCone, mem_upCone_iff]

/-- Every point `y : IsekiSpace S σ` is a generic point of `upCone σ y.asIdeal`. -/
theorem isGenericPoint_upCone (y : IsekiSpace S σ) : IsGenericPoint y (upCone σ y.asIdeal) :=
  isGenericPoint_def.mpr (closure_singleton_eq_upCone y)

/-- For every point `y : IsekiSpace S σ`, the upper cone `upCone σ y.asIdeal` is irreducible. -/
theorem isIrreducible_upCone (y : IsekiSpace S σ) : IsIrreducible (upCone σ y.asIdeal) :=
  (isGenericPoint_upCone y).isIrreducible

/-- For every ideal `a ∈ σ`, the subbasic closed upper cone `upCone σ a` is irreducible in
`IsekiSpace S σ`. -/
theorem isIrreducible_upCone_of_mem {a : Ideal S} (ha : a ∈ σ) : IsIrreducible (upCone σ a) :=
  isIrreducible_upCone ⟨a, ha⟩

/-- If there exists a point `y : IsekiSpace S σ` with `y.asIdeal = a` and `y ∈ upCone σ a`, then
`upCone σ a` is irreducible. -/
theorem isIrreducible_upCone_of_mem_upCone {a : Ideal S}
    (ha : ∃ y : IsekiSpace S σ, y.asIdeal = a ∧ y ∈ upCone σ a) :
    IsIrreducible (upCone σ a) := by
  obtain ⟨y, rfl, _⟩ := ha
  exact isIrreducible_upCone y

/-- The upper-cone map `upCone σ` is order-reversing (`Antitone`). -/
theorem upCone_antitone : Antitone (upCone σ) := fun _ _ hab _ hx ↦ hab.trans hx

/-- The upper cone of the zero ideal `⊥` is the entire Iséki space `Set.univ`. -/
@[simp]
theorem upCone_bot : upCone σ ⊥ = Set.univ :=
  Set.eq_univ_of_forall fun _ ↦ mem_upCone_iff.mpr bot_le

/-- If the improper ideal `⊤` does not belong to `σ`, its upper cone `upCone σ ⊤` is empty. -/
theorem upCone_top (hσ : ⊤ ∉ σ) : upCone σ ⊤ = ∅ :=
  Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦
    hσ (top_unique (mem_upCone_iff.mp hx) ▸ x.mem_spectrum)

/-- Binary intersection of upper cones equals the upper cone of the ideal sum `a ⊔ b`. -/
theorem upCone_inter_eq_upCone_sup (a b : Ideal S) :
    upCone σ a ∩ upCone σ b = upCone σ (a ⊔ b) := by ext x; simp [sup_le_iff]

/-- The union `upCone σ a ∪ upCone σ b` is contained in `upCone σ (a ⊓ b)`. -/
theorem upCone_union_subset_upCone_inf (a b : Ideal S) :
    upCone σ a ∪ upCone σ b ⊆ upCone σ (a ⊓ b) :=
  Set.union_subset (upCone_antitone inf_le_left) (upCone_antitone inf_le_right)

/-- The upper cone `upCone σ (a ⊓ b)` is contained in `upCone σ (a * b)`. -/
theorem upCone_inf_subset_upCone_mul (a b : Ideal S) : upCone σ (a ⊓ b) ⊆ upCone σ (a * b) :=
  upCone_antitone Ideal.mul_le_inf

/-- Arbitrary indexed intersection of upper cones equals the upper cone of the indexed supremum
(sum) of ideals. -/
theorem iInter_upCone_eq_upCone_iSup {ι : Sort*} (a : ι → Ideal S) :
    (⋂ i, upCone σ (a i)) = upCone σ (⨆ i, a i) := by ext x; simp [iSup_le_iff]

/-- Set-indexed intersection of upper cones equals the upper cone of `sSup 𝒜`. -/
theorem sInter_upCone_eq_upCone_sSup (𝒜 : Set (Ideal S)) :
    (⋂ a ∈ 𝒜, upCone σ a) = upCone σ (sSup 𝒜) := by ext x; simp [sSup_le_iff]

/-- For every ideal `a`, `upCone σ a.radical` is contained in `upCone σ a`. -/
theorem upCone_radical_subset (a : Ideal S) : upCone σ a.radical ⊆ upCone σ a :=
  upCone_antitone Ideal.le_radical

/-- Every ideal in `σ` is radical if and only if `upCone σ a = upCone σ a.radical` for every ideal
`a : Ideal S`. -/
theorem forall_isRadical_iff_upCone_radical_eq :
    (∀ x ∈ σ, x.IsRadical) ↔ ∀ a : Ideal S, upCone σ a = upCone σ a.radical := by
  refine ⟨fun hrad a ↦ Set.Subset.antisymm ?_ (upCone_radical_subset a), fun heq x hx ↦ ?_⟩
  · intro x hx
    exact (hrad x.asIdeal x.mem_spectrum).radical_le_iff.mpr hx
  · have hmem : (⟨x, hx⟩ : IsekiSpace S σ) ∈ upCone σ x := mem_upCone_iff.mpr le_rfl
    rw [heq x] at hmem
    exact mem_upCone_iff.mp hmem

/-- Distinct points of `IsekiSpace S σ` have distinct point upper cones. -/
theorem upCone_asIdeal_inj {x y : IsekiSpace S σ} :
    upCone σ x.asIdeal = upCone σ y.asIdeal ↔ x = y := by
  refine ⟨fun h ↦ IsekiSpace.ext (le_antisymm ?_ ?_), fun h ↦ h ▸ rfl⟩
  · have hy : y ∈ upCone σ y.asIdeal := mem_upCone_iff.mpr le_rfl
    rwa [← h, mem_upCone_iff] at hy
  · have hx : x ∈ upCone σ x.asIdeal := mem_upCone_iff.mpr le_rfl
    rwa [h, mem_upCone_iff] at hx

/-- Every Iséki space `IsekiSpace S σ` is a $T_0$-space. -/
instance instT0SpaceIsekiSpace (σ : Set (Ideal S)) : T0Space (IsekiSpace S σ) := by
  rw [t0Space_iff_inseparable]
  intro x y hxy
  rw [inseparable_iff_closure_eq, closure_singleton_eq_upCone, closure_singleton_eq_upCone] at hxy
  exact upCone_asIdeal_inj.mp hxy

/-- Every semiring homomorphism satisfies contraction for the spectrum of proper ideals. -/
theorem isContractingHom_properSpectrumSet (φ : S →+* S') :
    IsContractingHom (properSpectrumSet S) (properSpectrumSet S') φ :=
  fun _ hI' ↦ Ideal.comap_ne_top φ hI'

/-- Every semiring homomorphism satisfies contraction for the spectrum of prime ideals. -/
theorem isContractingHom_primeSpectrumSet (φ : S →+* S') :
    IsContractingHom (primeSpectrumSet S) (primeSpectrumSet S') φ :=
  fun _ hI' ↦ hI'.comap φ

/-- Every semiring homomorphism satisfies contraction for the spectrum of primary ideals. -/
theorem isContractingHom_primarySpectrumSet (φ : S →+* S') :
    IsContractingHom (primarySpectrumSet S) (primarySpectrumSet S') φ :=
  fun _ hI' ↦ Ideal.IsPrimary.comap hI' φ

/-- Every semiring homomorphism satisfies contraction for the spectrum of proper radical ideals. -/
theorem isContractingHom_radicalSpectrumSet (φ : S →+* S') :
    IsContractingHom (radicalSpectrumSet S) (radicalSpectrumSet S') φ :=
  fun _ hI' ↦ ⟨Ideal.IsRadical.comap φ hI'.1, Ideal.comap_ne_top φ hI'.2⟩

end IsekiSpaces

/-! ### 4. Canonical Mathlib Topological Bridges -/

section LowerBridges

variable {S : Type*} [CommSemiring S]

/-- The canonical inclusion of `IsekiSpace S σ` into `Topology.WithLower (Ideal S)`. -/
def toWithLower (σ : Set (Ideal S)) : IsekiSpace S σ → Topology.WithLower (Ideal S) :=
  fun x ↦ Topology.WithLower.toLower x.asIdeal

/-- Unfolding of `Topology.WithLower.ofLower (toWithLower σ x)`. -/
@[simp]
theorem ofLower_toWithLower (σ : Set (Ideal S)) (x : IsekiSpace S σ) :
    Topology.WithLower.ofLower (toWithLower σ x) = x.asIdeal :=
  rfl

/-- The canonical map `toWithLower σ : IsekiSpace S σ → Topology.WithLower (Ideal S)` is a
topological embedding. -/
theorem isEmbedding_toWithLower (σ : Set (Ideal S)) :
    Topology.IsEmbedding (toWithLower (S := S) σ) where
  toIsInducing := by
    refine ⟨le_antisymm (continuous_iff_le_induced.mp ?_) ?_⟩
    · refine continuous_generateFrom_iff.mpr ?_
      rintro _ ⟨a, rfl⟩
      exact (isClosed_upCone (Topology.WithLower.ofLower a)).isOpen_compl
    · rw [show instTopologicalSpaceIsekiSpace σ = _ from topologicalSpace_eq_generateFrom σ]
      refine le_generateFrom ?_
      rintro _ ⟨a, rfl⟩
      refine isOpen_induced_iff.mpr
        ⟨(Set.Ici (Topology.WithLower.toLower a))ᶜ, isClosed_Ici.isOpen_compl, rfl⟩
  injective := fun _ _ hxy ↦ IsekiSpace.ext hxy

/-- Canonical homeomorphism between `IsekiSpace S σ` and the subspace
`{ x : Topology.WithLower (Ideal S) // Topology.WithLower.ofLower x ∈ σ }` of
`Topology.WithLower (Ideal S)`. -/
def homeomorphSubtypeWithLower (σ : Set (Ideal S)) :
    IsekiSpace S σ ≃ₜ { x : Topology.WithLower (Ideal S) // Topology.WithLower.ofLower x ∈ σ } where
  toFun x := ⟨Topology.WithLower.toLower x.asIdeal, x.mem_spectrum⟩
  invFun x := ⟨Topology.WithLower.ofLower x.1, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (isEmbedding_toWithLower σ).continuous.subtype_mk _
  continuous_invFun := by
    rw [show instTopologicalSpaceIsekiSpace σ = _ from topologicalSpace_eq_generateFrom σ,
      continuous_generateFrom_iff]
    rintro _ ⟨a, rfl⟩
    exact isOpen_induced_iff.mpr
      ⟨(Set.Ici (Topology.WithLower.toLower a))ᶜ, isClosed_Ici.isOpen_compl, rfl⟩

/-- Forward evaluation of `homeomorphSubtypeWithLower`. -/
@[simp] theorem homeomorphSubtypeWithLower_apply_coe (σ : Set (Ideal S)) (x : IsekiSpace S σ) :
    (homeomorphSubtypeWithLower σ x : Topology.WithLower (Ideal S)) =
      Topology.WithLower.toLower x.asIdeal := rfl

/-- Inverse evaluation of `homeomorphSubtypeWithLower`. -/
@[simp] theorem homeomorphSubtypeWithLower_symm_asIdeal (σ : Set (Ideal S))
    (x : { x : Topology.WithLower (Ideal S) // Topology.WithLower.ofLower x ∈ σ }) :
    ((homeomorphSubtypeWithLower σ).symm x).asIdeal = Topology.WithLower.ofLower x.1 := rfl

end LowerBridges

section SpectrumBridges

/-- Canonical homeomorphism between `IsekiSpace S (primeSpectrumSet S)` and Mathlib's
`PrimeSpectrum S` equipped with the Zariski topology. -/
def homeomorphPrimeSpectrum (S : Type*) [CommSemiring S] :
    IsekiSpace S (primeSpectrumSet S) ≃ₜ PrimeSpectrum S where
  toFun x := ⟨x.asIdeal, x.mem_spectrum⟩
  invFun p := ⟨p.asIdeal, p.isPrime⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by
    rw [continuous_iff_isClosed]
    intro Z hZ
    obtain ⟨I, rfl⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus_ideal Z).mp hZ
    exact isClosed_upCone I
  continuous_invFun := by
    rw [show instTopologicalSpaceIsekiSpace (primeSpectrumSet S) = _ from
      topologicalSpace_eq_generateFrom (primeSpectrumSet S), continuous_generateFrom_iff]
    rintro _ ⟨a, rfl⟩
    exact (PrimeSpectrum.isClosed_zeroLocus (a : Set S)).isOpen_compl

/-- Forward evaluation of `homeomorphPrimeSpectrum`. -/
@[simp] theorem homeomorphPrimeSpectrum_apply_asIdeal (S : Type*) [CommSemiring S]
    (x : IsekiSpace S (primeSpectrumSet S)) :
    (homeomorphPrimeSpectrum S x).asIdeal = x.asIdeal := rfl

/-- Inverse evaluation of `homeomorphPrimeSpectrum`. -/
@[simp] theorem homeomorphPrimeSpectrum_symm_asIdeal (S : Type*) [CommSemiring S]
    (p : PrimeSpectrum S) : ((homeomorphPrimeSpectrum S).symm p).asIdeal = p.asIdeal := rfl

/-- Canonical homeomorphism between `IsekiSpace R (maximalSpectrumSet R)` and Mathlib's
`MaximalSpectrum R` equipped with the Zariski topology. -/
def homeomorphMaximalSpectrum (R : Type*) [CommRing R] :
    IsekiSpace R (maximalSpectrumSet R) ≃ₜ MaximalSpectrum R where
  toFun x := ⟨x.asIdeal, x.mem_spectrum⟩
  invFun m := ⟨m.asIdeal, m.isMaximal⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by
    rw [continuous_induced_rng, continuous_iff_isClosed]
    intro Z hZ
    obtain ⟨I, rfl⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus_ideal Z).mp hZ
    exact isClosed_upCone I
  continuous_invFun := by
    rw [show instTopologicalSpaceIsekiSpace (maximalSpectrumSet R) = _ from
      topologicalSpace_eq_generateFrom (maximalSpectrumSet R), continuous_generateFrom_iff]
    rintro _ ⟨a, rfl⟩
    exact isOpen_induced_iff.mpr
      ⟨(PrimeSpectrum.zeroLocus (a : Set R))ᶜ,
        (PrimeSpectrum.isClosed_zeroLocus (a : Set R)).isOpen_compl, rfl⟩

/-- Forward evaluation of `homeomorphMaximalSpectrum`. -/
@[simp] theorem homeomorphMaximalSpectrum_apply_asIdeal (R : Type*) [CommRing R]
    (x : IsekiSpace R (maximalSpectrumSet R)) :
    (homeomorphMaximalSpectrum R x).asIdeal = x.asIdeal := rfl

/-- Inverse evaluation of `homeomorphMaximalSpectrum`. -/
@[simp] theorem homeomorphMaximalSpectrum_symm_asIdeal (R : Type*) [CommRing R]
    (m : MaximalSpectrum R) : ((homeomorphMaximalSpectrum R).symm m).asIdeal = m.asIdeal := rfl

end SpectrumBridges

end Papers.arxiv_2212_14769
