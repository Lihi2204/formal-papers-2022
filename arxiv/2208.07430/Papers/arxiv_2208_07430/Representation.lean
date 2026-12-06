module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph McDonald, Katalin Bimbó,
   "Topological duality for orthomodular lattices", arXiv:2208.07430v2,
   https://arxiv.org/abs/2208.07430. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Order.PFilter
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Connected.TotallyDisconnected
public import Mathlib.Topology.Homeomorph.Lemmas
public import Mathlib.Topology.Separation.Hausdorff
public import PaperLib.Order.Heyting.Subdirect
public import Papers.arxiv_2208_07430.Frames
import Mathlib.Topology.Bases

/-!
# Topological Representation of Orthomodular Lattices

This module formalizes Section 3 of Joseph McDonald and Katalin Bimbó, *"Topological duality for
orthomodular lattices"* (`arXiv:2208.07430v2`), under standard Lean axioms.

Starting from Hartonas's orthomodular frames and the Galois orthocomplement operator $U^\perp$, we
define orthomodular spaces $\mathcal{X} = \langle X; \preceq, \perp, \Omega, \mathcal{T}_X \rangle$,
prove Alexander's Subbase Theorem, construct the dual filter spectrum $\mathscr{S}_0(\mathfrak{A})$
of any orthomodular lattice $\mathfrak{A}$ and verify that it forms an orthomodular Stone space with
$\mathcal{CO}(\mathscr{S}_0(\mathfrak{A}))^\dagger = \{h(a) : a \in A\}$, construct the dual
orthomodular lattice $\mathscr{A}_0(\mathcal{X}) = \mathcal{CO}(\mathcal{X})^\dagger$ of any
orthomodular space $\mathcal{X}$, establish the topological representation isomorphism
$\mathfrak{A} \cong \mathscr{A}_0(\mathscr{S}_0(\mathfrak{A}))$, and prove the algebraic realization
relational homeomorphism $\mathcal{X} \cong \mathscr{S}_0(\mathscr{A}_0(\mathcal{X}))$.

## Main declarations

- `Papers.arxiv_2208_07430.closedSets`, `Papers.arxiv_2208_07430.openSets`,
  `Papers.arxiv_2208_07430.orthoStableSets`, `Papers.arxiv_2208_07430.clopenSets`,
  `Papers.arxiv_2208_07430.clopenOrthoStableSets`,
  `Papers.arxiv_2208_07430.IsClopenOrthoStable`: set families $\mathcal{C}(\mathcal{X})$,
  $\mathcal{O}(\mathcal{X})$, $(\mathcal{X})^\dagger$, $\mathcal{CO}(\mathcal{X})$, and
  $\mathcal{CO}(\mathcal{X})^\dagger$.
- `Papers.arxiv_2208_07430.OrthomodularSpace`: class of orthomodular spaces.
- `Papers.arxiv_2208_07430.alexander_subbase_iff`: Alexander's Subbase Theorem.
- `Papers.arxiv_2208_07430.FilterSpectrum`, `Papers.arxiv_2208_07430.principalFilters`,
  `Papers.arxiv_2208_07430.filterOrtho`, `Papers.arxiv_2208_07430.repSet`,
  `Papers.arxiv_2208_07430.spectrumSubbasis`,
  `Papers.arxiv_2208_07430.instOrthomodularSpaceFilterSpectrum`: dual filter spectrum
  $\mathscr{S}_0(\mathfrak{A})$ of an orthomodular lattice and its `OrthomodularSpace` structure.
- `Papers.arxiv_2208_07430.IsClopenTotallyDisconnected`,
  `Papers.arxiv_2208_07430.IsClopenStoneSpace`, `Papers.arxiv_2208_07430.properFilters`,
  `Papers.arxiv_2208_07430.filterSpectrum_stone_and_ortho_proper`: Stone space structure and
  orthogonality on proper filters $\mathfrak{F}(\mathfrak{A}) \setminus \{\omega\}$.
- `Papers.arxiv_2208_07430.ClopenOrthoStable`,
  `Papers.arxiv_2208_07430.instComplOrthomodularLatticeClopenOrthoStable`: dual orthomodular
  lattice $\mathscr{A}_0(\mathcal{X}) = \langle \mathcal{CO}(\mathcal{X})^\dagger; \cap, {}^\perp,
  \{\omega\} \rangle$ of an orthomodular space.
- `Papers.arxiv_2208_07430.repClopen`, `Papers.arxiv_2208_07430.repOrderIso`,
  `Papers.arxiv_2208_07430.IsOrthomodularIso`,
  `Papers.arxiv_2208_07430.exists_orthomodular_rep_iso`: topological representation isomorphism
  $h \colon \mathfrak{A} \xrightarrow{\sim} \mathscr{A}_0(\mathscr{S}_0(\mathfrak{A}))$.
- `Papers.arxiv_2208_07430.homeomorphOfContinuousBijective`,
  `Papers.arxiv_2208_07430.isHomeomorph_of_continuous_bijective`,
  `Papers.arxiv_2208_07430.RelHomeomorph`, `Papers.arxiv_2208_07430.OMSRelHomeomorph`,
  `Papers.arxiv_2208_07430.realizationMap`, `Papers.arxiv_2208_07430.realizationHomeomorph`,
  `Papers.arxiv_2208_07430.orthomodularSpace_topology_eq_generateFrom_clopenOrthoStable`,
  `Papers.arxiv_2208_07430.realizationRelHomeomorph`,
  `Papers.arxiv_2208_07430.exists_realization_relHomeomorph`: algebraic realization relational
  homeomorphism $f \colon \mathcal{X} \xrightarrow{\sim} \mathscr{S}_0(\mathscr{A}_0(\mathcal{X}))$
  and subbasis generation of $\mathcal{T}_X$ by clopen $\perp$-stable sets and their complements.

## Source correspondence

- Notation 3.1: `closedSets`, `openSets`, `orthoStableSets`, `clopenSets`, `clopenOrthoStableSets`,
  `IsClopenOrthoStable`.
- Definition 3.2: `OrthomodularSpace`, `instCompactSpaceOfOrthomodularSpace`,
  `isClopenOrthoStable_univ`, `isClopenOrthoStable_singleton_top`.
- Remark on filters in finite lattices: `FilterSpectrum.exists_principal_of_finite`,
  `principalFilters_eq_univ_of_finite`.
- Theorem 3.3 (Alexander's Subbase Theorem): `alexander_subbase_iff`.
- Definition 3.4: `FilterSpectrum`, `FilterSpectrum.principal`, `principalFilters`, `filterOrtho`,
  `repSet`, `spectrumSubbasis`, `instTopologicalSpaceFilterSpectrum`.
- Lemma 3.5: `instOrthomodularFrameFilterSpectrum`,
  `instCompactSpaceFilterSpectrum`, `isClopenOrthoStable_repSet`,
  `isClopenOrthoStable_iff_mem_range_repSet`, `clopenOrthoStableSets_filterSpectrum_eq_range`,
  `instOrthomodularSpaceFilterSpectrum`, `nonempty_orthomodularSpace_filterSpectrum`.
- Definition 3.6 & Corollary 3.7: `IsClopenTotallyDisconnected`, `IsClopenStoneSpace`,
  `isClopenTotallyDisconnected_iff_totallySeparatedSpace`,
  `isClopenTotallyDisconnected_of_orthomodularSpace`, `isClopenStoneSpace_of_orthomodularSpace`,
  `instTotallySeparatedSpaceOfOrthomodularSpace`, `instT2SpaceOfOrthomodularSpace`,
  `properFilters`, `filterSpectrum_isClopenStoneSpace`, `filterOrtho_irrefl_on_properFilters`,
  `filterOrtho_symm_on_properFilters`, `filterSpectrum_stone_and_ortho_proper`.
- Lemma 3.8: `ClopenOrthoStable`,
  `ClopenOrthoStable.existsUnique_mem_omegaSet_coe_eq_Ici`,
  `ClopenOrthoStable.instOrtholattice`, `ClopenOrthoStable.eq_of_le_of_compl_inf_eq_bot`,
  `instComplOrthomodularLatticeClopenOrthoStable`,
  `instReducedOrthomodularLatticeClopenOrthoStable`.
- Theorem 3.9: `repClopen`, `repOrderIso`, `IsOrthomodularIso`,
  `isOrthomodularIso_repClopen`, `exists_orthomodular_rep_iso`.
- Lemma 3.10 & relational homeomorphisms: `homeomorphOfContinuousBijective`,
  `isHomeomorph_of_continuous_bijective`, `IsRelHomeomorph`, `RelHomeomorph`, `OMSRelHomeomorph`.
- Theorem 3.11 & Section 3 subbasis remark: `realizationMap`,
  `realizationMap_injective`, `realizationMap_surjective`, `continuous_realizationMap`,
  `realizationHomeomorph`, `orthomodularSpace_topology_eq_generateFrom_clopenOrthoStable`,
  `realizationMap_ortho_iff`, `realizationMap_le_iff`, `realizationRelHomeomorph`,
  `isRelHomeomorph_realizationMap`, `exists_realization_relHomeomorph`.
-/

public section

namespace Papers.arxiv_2208_07430

/-! ### Set families and orthomodular spaces -/

/-- The family $\mathcal{C}(\mathcal{X}) = \{U \in \wp(X) : U \text{ is closed in } \mathcal{X}\}$
of closed subsets of $X$. -/
@[expose] def closedSets (X : Type*) [TopologicalSpace X] : Set (Set X) := {U : Set X | IsClosed U}
/-- Definitional unfolding of `closedSets`. -/
lemma closedSets_def (X : Type*) [TopologicalSpace X] :
    closedSets X = {U : Set X | IsClosed U} := rfl
/-- Membership characterization for `closedSets`: `U ∈ closedSets X ↔ IsClosed U`. -/
@[simp, grind =] lemma mem_closedSets_iff {X : Type*} [TopologicalSpace X] {U : Set X} :
    U ∈ closedSets X ↔ IsClosed U := Iff.rfl

/-- The family $\mathcal{O}(\mathcal{X}) = \{U \in \wp(X) : U \text{ is open in } \mathcal{X}\}$
of open subsets of $X$. -/
@[expose] def openSets (X : Type*) [TopologicalSpace X] : Set (Set X) := {U : Set X | IsOpen U}
/-- Definitional unfolding of `openSets`. -/
lemma openSets_def (X : Type*) [TopologicalSpace X] :
    openSets X = {U : Set X | IsOpen U} := rfl
/-- Membership characterization for `openSets`: `U ∈ openSets X ↔ IsOpen U`. -/
@[simp, grind =] lemma mem_openSets_iff {X : Type*} [TopologicalSpace X] {U : Set X} :
    U ∈ openSets X ↔ IsOpen U := Iff.rfl

/-- The family $(\mathcal{X})^\dagger = \{U \in \wp(X) : U \text{ is } \perp\text{-stable}\}$ of
$\perp$-stable subsets of an orthomodular frame $X$. -/
@[expose] def orthoStableSets (X : Type*) [OrthomodularFrame X] : Set (Set X) :=
  {U : Set X | IsOrthoStable U}
/-- Definitional unfolding of `orthoStableSets`. -/
lemma orthoStableSets_def (X : Type*) [OrthomodularFrame X] :
    orthoStableSets X = {U : Set X | IsOrthoStable U} := rfl
/-- Membership characterization for `orthoStableSets`: `U ∈ orthoStableSets X ↔ IsOrthoStable U`. -/
@[simp, grind =] lemma mem_orthoStableSets_iff {X : Type*} [OrthomodularFrame X] {U : Set X} :
    U ∈ orthoStableSets X ↔ IsOrthoStable U := Iff.rfl

/-- The family $\mathcal{CO}(\mathcal{X}) = \mathcal{C}(\mathcal{X}) \cap \mathcal{O}(\mathcal{X})$
of clopen subsets of $X$. -/
@[expose] def clopenSets (X : Type*) [TopologicalSpace X] : Set (Set X) := closedSets X ∩ openSets X
/-- Definitional unfolding of `clopenSets`. -/
lemma clopenSets_def (X : Type*) [TopologicalSpace X] :
    clopenSets X = closedSets X ∩ openSets X := rfl
/-- Membership characterization for `clopenSets`: `U ∈ clopenSets X ↔ IsClopen U`. -/
@[simp, grind =] lemma mem_clopenSets_iff {X : Type*} [TopologicalSpace X] {U : Set X} :
    U ∈ clopenSets X ↔ IsClopen U := Iff.rfl

/-- Predicate stating that a subset $U \subseteq X$ is both clopen and $\perp$-stable. -/
@[expose] def IsClopenOrthoStable {X : Type*} [OrthomodularFrame X] [TopologicalSpace X]
    (U : Set X) : Prop :=
  IsClopen U ∧ IsOrthoStable U
/-- Definitional unfolding of `IsClopenOrthoStable`. -/
lemma isClopenOrthoStable_def {X : Type*} [OrthomodularFrame X] [TopologicalSpace X] (U : Set X) :
    IsClopenOrthoStable U = (IsClopen U ∧ IsOrthoStable U) := rfl
/-- Equivalence unpacking `IsClopenOrthoStable U` as `IsClopen U ∧ IsOrthoStable U`. -/
lemma isClopenOrthoStable_iff {X : Type*} [OrthomodularFrame X] [TopologicalSpace X] {U : Set X} :
    IsClopenOrthoStable U ↔ IsClopen U ∧ IsOrthoStable U := Iff.rfl

/-- The family $\mathcal{CO}(\mathcal{X})^\dagger = \mathcal{CO}(\mathcal{X}) \cap
(\mathcal{X})^\dagger$ of clopen $\perp$-stable subsets of $\mathcal{X}$. -/
@[expose] def clopenOrthoStableSets (X : Type*) [OrthomodularFrame X] [TopologicalSpace X] :
    Set (Set X) :=
  clopenSets X ∩ orthoStableSets X
/-- Definitional unfolding of `clopenOrthoStableSets`. -/
lemma clopenOrthoStableSets_def (X : Type*) [OrthomodularFrame X] [TopologicalSpace X] :
    clopenOrthoStableSets X = clopenSets X ∩ orthoStableSets X := rfl
/-- Membership characterization for `clopenOrthoStableSets` via `IsClopenOrthoStable`. -/
@[simp, grind =] lemma mem_clopenOrthoStableSets_iff {X : Type*} [OrthomodularFrame X]
    [TopologicalSpace X] {U : Set X} :
    U ∈ clopenOrthoStableSets X ↔ IsClopenOrthoStable U := Iff.rfl
/-- Set-equality characterization `clopenOrthoStableSets X = {U | IsClopenOrthoStable U}`. -/
lemma clopenOrthoStableSets_eq_setOf (X : Type*) [OrthomodularFrame X] [TopologicalSpace X] :
    clopenOrthoStableSets X = {U : Set X | IsClopenOrthoStable U} := rfl

/-- An orthomodular space $\mathcal{X} = \langle X; \preceq, \perp, \Omega, \mathcal{T}_X \rangle$
is an orthomodular frame equipped with a compact topology whose clopen $\perp$-stable subsets are
closed under binary intersection and orthogonal complement, are all principal upsets generated by
elements of $\Omega$, and separate both non-inequalities $x \not\preceq y$ and orthogonal pairs
$x \perp y$. -/
class OrthomodularSpace (X : Type*) [TopologicalSpace X] extends OrthomodularFrame X where
  /-- The underlying topological space `(X, T_X)` is compact. -/
  compactSpace : CompactSpace X
  /-- Clopen `⊥`-stable subsets are closed under binary set intersection. -/
  inter_clopenOrthoStable :
    ∀ ⦃U V : Set X⦄, IsClopenOrthoStable U → IsClopenOrthoStable V → IsClopenOrthoStable (U ∩ V)
  /-- Clopen `⊥`-stable subsets are closed under orthogonal complementation `orthoCompl`. -/
  orthoCompl_clopenOrthoStable :
    ∀ ⦃U : Set X⦄, IsClopenOrthoStable U → IsClopenOrthoStable (orthoCompl U)
  /-- Every clopen `⊥`-stable subset has the form `Set.Ici z` for some `z ∈ Ω`. -/
  exists_mem_omegaSet_Ici_eq :
    ∀ ⦃U : Set X⦄, IsClopenOrthoStable U → ∃ z ∈ OrthomodularFrame.omegaSet, U = Set.Ici z
  /-- Order separation: whenever `¬ x ≤ y`, some clopen `⊥`-stable subset contains `x` and omits
  `y`. -/
  exists_clopenOrthoStable_of_not_le :
    ∀ ⦃x y : X⦄, ¬ x ≤ y → ∃ U : Set X, IsClopenOrthoStable U ∧ x ∈ U ∧ y ∉ U
  /-- Orthogonality separation: whenever `ortho x y`, some clopen `⊥`-stable subset `U` contains `x`
  while `orthoCompl U` contains `y`. -/
  exists_clopenOrthoStable_of_ortho :
    ∀ ⦃x y : X⦄, OrthomodularFrame.ortho x y →
      ∃ U : Set X, IsClopenOrthoStable U ∧ x ∈ U ∧ y ∈ orthoCompl U

/-- Every orthomodular space is compact. -/
scoped instance instCompactSpaceOfOrthomodularSpace {X : Type*} [TopologicalSpace X]
    [OrthomodularSpace X] : CompactSpace X := OrthomodularSpace.compactSpace

/-- In any topological orthomodular frame, `Set.univ` is clopen and `⊥`-stable. -/
theorem isClopenOrthoStable_univ {X : Type*} [TopologicalSpace X] [OrthomodularFrame X] :
    IsClopenOrthoStable (Set.univ : Set X) := ⟨isClopen_univ, isOrthoStable_univ⟩

/-- In any orthomodular space, the singleton `{⊤}` is clopen and `⊥`-stable. -/
theorem isClopenOrthoStable_singleton_top {X : Type*} [TopologicalSpace X] [OrthomodularSpace X] :
    IsClopenOrthoStable ({⊤} : Set X) := by
  have h := OrthomodularSpace.orthoCompl_clopenOrthoStable (isClopenOrthoStable_univ (X := X))
  rwa [orthoCompl_univ] at h

/-- In any orthomodular space, every clopen `⊥`-stable subset `U` has a unique principal generator
`z ∈ Ω` satisfying `U = Set.Ici z`. -/
theorem existsUnique_mem_omegaSet_Ici_eq {X : Type*} [TopologicalSpace X] [OrthomodularSpace X]
    {U : Set X} (hU : IsClopenOrthoStable U) :
    ∃! z : X, z ∈ OrthomodularFrame.omegaSet ∧ U = Set.Ici z := by
  rcases OrthomodularSpace.exists_mem_omegaSet_Ici_eq hU with ⟨z, hz, hUz⟩
  refine ⟨z, ⟨hz, hUz⟩, fun w ⟨_, hUw⟩ ↦ ?_⟩
  have heq : Set.Ici w = Set.Ici z := hUw.symm.trans hUz
  have hwz : z ≤ w := Set.mem_Ici.mp (heq ▸ Set.mem_Ici.mpr le_rfl)
  have hzw : w ≤ z := Set.mem_Ici.mp (heq.symm ▸ Set.mem_Ici.mpr le_rfl)
  exact le_antisymm hzw hwz

/-! ### Alexander's Subbase Theorem -/

/-- Alexander's Subbase Theorem: a topological space generated by a subbasis `S` is compact if and
only if every subbasic open cover `C ⊆ S` of `Set.univ` admits a finite subcover. -/
theorem alexander_subbase_iff {X : Type*} [t : TopologicalSpace X] {S : Set (Set X)}
    (hS : t = TopologicalSpace.generateFrom S) :
    CompactSpace X ↔
      ∀ C : Set (Set X), C ⊆ S → Set.univ ⊆ ⋃₀ C →
        ∃ F : Finset (Set X), (F : Set (Set X)) ⊆ C ∧ Set.univ ⊆ ⋃ U ∈ F, U := by
  constructor
  · intro _ C hCS hcov
    classical
    have hopen : ∀ U : C, IsOpen (U : Set X) := fun U ↦
      hS ▸ TopologicalSpace.isOpen_generateFrom_of_mem (hCS U.2)
    have hcov' : (Set.univ : Set X) ⊆ ⋃ U : C, (U : Set X) := by rwa [← Set.sUnion_eq_iUnion]
    rcases isCompact_univ.elim_finite_subcover (fun U : C ↦ (U : Set X)) hopen hcov' with ⟨F₀, hF₀⟩
    refine ⟨F₀.image Subtype.val, fun V hV ↦ ?_, by rwa [Finset.set_biUnion_finset_image]⟩
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hV) with ⟨U, _, rfl⟩
    exact U.2
  · intro h
    refine compactSpace_generateFrom hS fun C hCS hC ↦ ?_
    rcases h C hCS hC.symm.subset with ⟨F, hFC, hFcov⟩
    refine ⟨(F : Set (Set X)), hFC, F.finite_toSet, Set.Subset.antisymm (Set.subset_univ _) ?_⟩
    rwa [Set.sUnion_eq_biUnion]

/-! ### Dual filter spectrum $\mathscr{S}_0(\mathfrak{A})$ of an orthomodular lattice -/

/-- The filter spectrum $\mathfrak{F}(\mathfrak{A})$ of an orthomodular lattice $\mathfrak{A}$,
consisting of all non-empty (possibly improper) order filters on $A$. -/
structure FilterSpectrum (A : Type*) [ComplOrthomodularLattice A] where
  /-- The underlying order filter on `A`. -/
  toPFilter : Order.PFilter A

namespace FilterSpectrum

section LatticeAndFilters

variable {A : Type*} [ComplOrthomodularLattice A]

/-- Set-membership structure identifying each filter in `FilterSpectrum A` with its subset of `A`.
-/
instance instSetLike : SetLike (FilterSpectrum A) A where
  coe x := (x.toPFilter : Set A)
  coe_injective | ⟨_⟩, ⟨_⟩, h => congrArg mk (SetLike.coe_injective h)

/-- Extensionality of filters in `FilterSpectrum A` by element membership. -/
@[ext] theorem ext {x y : FilterSpectrum A} (h : ∀ a : A, a ∈ x ↔ a ∈ y) : x = y := SetLike.ext h
/-- Injectivity of `FilterSpectrum.toPFilter`. -/
theorem toPFilter_injective : Function.Injective (toPFilter (A := A)) :=
  fun ⟨_⟩ ⟨_⟩ h ↦ congrArg mk h
/-- Membership in `x.toPFilter` coincides with membership in `x`. -/
@[simp] lemma mem_toPFilter_iff {x : FilterSpectrum A} {a : A} : a ∈ x.toPFilter ↔ a ∈ x := Iff.rfl

/-- Construct a filter in `FilterSpectrum A` from a subset `s : Set A` containing `⊤` and closed
under binary meets and upward order closure. -/
@[expose] def ofSet (s : Set A) (htop : (⊤ : A) ∈ s) (hinf : ∀ ⦃a b : A⦄, a ∈ s → b ∈ s → a ⊓ b ∈ s)
    (hup : ∀ ⦃a b : A⦄, a ≤ b → a ∈ s → b ∈ s) : FilterSpectrum A :=
  ⟨(Order.IsPFilter.of_def ⟨⊤, htop⟩
    (fun a ha b hb ↦ ⟨a ⊓ b, hinf ha hb, inf_le_left, inf_le_right⟩)
    (fun hab ha ↦ hup hab ha)).toPFilter⟩
/-- Membership in `FilterSpectrum.ofSet s htop hinf hup` reduces to membership in `s`. -/
@[simp, grind =] lemma mem_ofSet_iff {s : Set A} {htop : (⊤ : A) ∈ s}
    {hinf : ∀ ⦃a b : A⦄, a ∈ s → b ∈ s → a ⊓ b ∈ s}
    {hup : ∀ ⦃a b : A⦄, a ≤ b → a ∈ s → b ∈ s} {a : A} :
    a ∈ ofSet s htop hinf hup ↔ a ∈ s := Iff.rfl

/-- Complete lattice structure on `FilterSpectrum A` ordered by subset inclusion `⊆`. -/
instance instCompleteLattice : CompleteLattice (FilterSpectrum A) where
  le x y := x.toPFilter ≤ y.toPFilter
  lt x y := x.toPFilter < y.toPFilter
  le_refl x := le_refl x.toPFilter
  le_trans _ _ _ := le_trans
  lt_iff_le_not_ge _ _ := lt_iff_le_not_ge
  le_antisymm _ _ hxy hyx := toPFilter_injective (le_antisymm hxy hyx)
  sup x y := ⟨x.toPFilter ⊔ y.toPFilter⟩
  le_sup_left x y := (le_sup_left : x.toPFilter ≤ x.toPFilter ⊔ y.toPFilter)
  le_sup_right x y := (le_sup_right : y.toPFilter ≤ x.toPFilter ⊔ y.toPFilter)
  sup_le _ _ _ hxz hyz := (sup_le hxz hyz : _ ⊔ _ ≤ _)
  inf x y := ⟨x.toPFilter ⊓ y.toPFilter⟩
  inf_le_left x y := (inf_le_left : x.toPFilter ⊓ y.toPFilter ≤ x.toPFilter)
  inf_le_right x y := (inf_le_right : x.toPFilter ⊓ y.toPFilter ≤ y.toPFilter)
  le_inf _ _ _ hxy hxz := (le_inf hxy hxz : _ ≤ _ ⊓ _)
  sSup S := ⟨sSup (toPFilter '' S)⟩
  sInf S := ⟨sInf (toPFilter '' S)⟩
  isLUB_sSup S :=
    ⟨fun x hx ↦ (le_sSup (Set.mem_image_of_mem toPFilter hx) : x.toPFilter ≤ _),
     fun x hx ↦ (sSup_le (by rintro _ ⟨y, hy, rfl⟩; exact hx hy) : sSup _ ≤ x.toPFilter)⟩
  isGLB_sInf S :=
    ⟨fun x hx ↦ (sInf_le (Set.mem_image_of_mem toPFilter hx) : _ ≤ x.toPFilter),
     fun x hx ↦ (le_sInf (by rintro _ ⟨y, hy, rfl⟩; exact hx hy) : x.toPFilter ≤ _)⟩
  top := ⟨⊤⟩
  le_top x := (le_top : x.toPFilter ≤ ⊤)
  bot := ⟨⊥⟩
  bot_le x := (bot_le : (⊥ : Order.PFilter A) ≤ x.toPFilter)

variable (A) in
/-- Order isomorphism between `FilterSpectrum A` and `Order.PFilter A`. -/
@[expose] def orderIsoPFilter : FilterSpectrum A ≃o Order.PFilter A where
  toFun := toPFilter
  invFun := mk
  left_inv x := by cases x; rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

/-- Forward evaluation of `orderIsoPFilter` returns the underlying `Order.PFilter`. -/
@[simp, grind =] lemma orderIsoPFilter_apply (x : FilterSpectrum A) :
    orderIsoPFilter A x = x.toPFilter := rfl

/-- Inverse evaluation of `orderIsoPFilter` wraps an `Order.PFilter` as a `FilterSpectrum`. -/
@[simp, grind =] lemma orderIsoPFilter_symm_apply (p : Order.PFilter A) :
    (orderIsoPFilter A).symm p = ⟨p⟩ := rfl

/-- Partial order on `FilterSpectrum A` coincides with subset inclusion. -/
lemma le_def {x y : FilterSpectrum A} : x ≤ y ↔ (x : Set A) ⊆ y := Iff.rfl
/-- Every filter in `FilterSpectrum A` contains `⊤ : A`. -/
@[simp] theorem top_mem (x : FilterSpectrum A) : (⊤ : A) ∈ x := x.toPFilter.top_mem
/-- Filters in `FilterSpectrum A` are upward closed with respect to `≤` on `A`. -/
theorem mem_of_le {x : FilterSpectrum A} {a b : A} (hab : a ≤ b) (ha : a ∈ x) : b ∈ x :=
  x.toPFilter.mem_of_le hab ha
/-- Filters in `FilterSpectrum A` are closed under binary meets `⊓`. -/
theorem inf_mem {x : FilterSpectrum A} {a b : A} (ha : a ∈ x) (hb : b ∈ x) : a ⊓ b ∈ x :=
  x.toPFilter.inf_mem ha hb
/-- A binary meet `a ⊓ b` belongs to a filter `x` iff both `a ∈ x` and `b ∈ x`. -/
@[simp] theorem inf_mem_iff {x : FilterSpectrum A} {a b : A} : a ⊓ b ∈ x ↔ a ∈ x ∧ b ∈ x :=
  x.toPFilter.inf_mem_iff

/-- A finite meet `S.inf f` belongs to a filter `x` iff `f i ∈ x` for all `i ∈ S`. -/
theorem finset_inf_mem_iff {ι : Type*} {x : FilterSpectrum A} (S : Finset ι) (f : ι → A) :
    S.inf f ∈ x ↔ ∀ i ∈ S, f i ∈ x := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [top_mem]
  | insert _ _ _ ih => simp [Finset.inf_insert, ih]

/-- Underlying set of `⊤ : FilterSpectrum A` is `Set.univ`. -/
@[simp, norm_cast] lemma coe_top : ((⊤ : FilterSpectrum A) : Set A) = Set.univ := rfl
/-- Every element of `A` belongs to `⊤ : FilterSpectrum A`. -/
@[simp] lemma mem_top (a : A) : a ∈ (⊤ : FilterSpectrum A) := trivial
/-- A filter `x : FilterSpectrum A` contains `⊥ : A` iff `x = ⊤`. -/
@[simp] theorem bot_mem_iff {x : FilterSpectrum A} : (⊥ : A) ∈ x ↔ x = ⊤ :=
  ⟨fun hbot ↦ ext fun _ ↦ ⟨fun _ ↦ trivial, fun _ ↦ mem_of_le bot_le hbot⟩, fun h ↦ h ▸ trivial⟩
/-- A filter `x : FilterSpectrum A` is proper (`x ≠ ⊤`) iff `(⊥ : A) ∉ x`. -/
theorem ne_top_iff_bot_notMem {x : FilterSpectrum A} : x ≠ ⊤ ↔ (⊥ : A) ∉ x := bot_mem_iff.not.symm
/-- Underlying set of `x ⊓ y` in `FilterSpectrum A` is `(x : Set A) ∩ y`. -/
@[simp, norm_cast] lemma coe_inf (x y : FilterSpectrum A) :
    ((x ⊓ y : FilterSpectrum A) : Set A) = (x : Set A) ∩ y := rfl
/-- Membership in `x ⊓ y` is conjunction of memberships. -/
@[simp] lemma mem_inf_iff {x y : FilterSpectrum A} {a : A} : a ∈ x ⊓ y ↔ a ∈ x ∧ a ∈ y := Iff.rfl
/-- Membership in `⊥ : FilterSpectrum A` holds iff `a = ⊤`. -/
@[simp] lemma mem_bot_iff {a : A} : a ∈ (⊥ : FilterSpectrum A) ↔ a = ⊤ := Order.PFilter.mem_bot
/-- Underlying set of `⊥ : FilterSpectrum A` is `{⊤}`. -/
@[simp, norm_cast] lemma coe_bot : ((⊥ : FilterSpectrum A) : Set A) = {⊤} :=
  Set.ext fun _ ↦ mem_bot_iff

/-- The principal filter ${\uparrow}a = \{b \in A : a \leq b\}$ generated by $a \in A$. -/
@[expose] def principal (a : A) : FilterSpectrum A := ⟨Order.PFilter.principal a⟩
/-- Definitional unfolding of `FilterSpectrum.principal`. -/
lemma principal_def (a : A) : principal a = ⟨Order.PFilter.principal a⟩ := rfl
/-- Membership in `FilterSpectrum.principal a`: `b ∈ principal a ↔ a ≤ b`. -/
@[simp, grind =] lemma mem_principal {a b : A} : b ∈ principal a ↔ a ≤ b := Iff.rfl
/-- Underlying set of `FilterSpectrum.principal a` is `Set.Ici a`. -/
@[simp, norm_cast] lemma coe_principal (a : A) :
    ((principal a : FilterSpectrum A) : Set A) = Set.Ici a := rfl
/-- Galois property of principal filters: `principal a ≤ x ↔ a ∈ x`. -/
@[simp] theorem principal_le_iff {a : A} {x : FilterSpectrum A} : principal a ≤ x ↔ a ∈ x :=
  Order.PFilter.principal_le_iff
/-- Order reversal of principal filter generation: `principal a ≤ principal b ↔ b ≤ a`. -/
theorem principal_le_principal_iff {a b : A} : principal a ≤ principal b ↔ b ≤ a := by
  rw [principal_le_iff, mem_principal]
/-- Injectivity of `FilterSpectrum.principal`: `principal a = principal b ↔ a = b`. -/
@[simp] theorem principal_inj {a b : A} : principal a = principal b ↔ a = b :=
  ⟨fun h ↦ le_antisymm (principal_le_principal_iff.mp h.ge) (principal_le_principal_iff.mp h.le),
   congrArg principal⟩
/-- The principal filter generated by `⊥ : A` is `⊤`. -/
@[simp] theorem principal_bot : principal (⊥ : A) = ⊤ :=
  ext fun _ ↦ ⟨fun _ ↦ trivial, fun _ ↦ bot_le⟩
/-- The principal filter generated by `⊤ : A` is `⊥ = {⊤}`. -/
@[simp] theorem principal_top : principal (⊤ : A) = ⊥ := rfl
/-- Intersection of principal filters is generated by the lattice join:
`principal (a ⊔ b) = principal a ⊓ principal b`. -/
@[simp] theorem principal_sup (a b : A) : principal (a ⊔ b) = principal a ⊓ principal b := by
  ext c; rw [mem_principal, mem_inf_iff, mem_principal, mem_principal, sup_le_iff]

/-- In a finite orthomodular lattice, every filter in `FilterSpectrum A` is principal. -/
theorem exists_principal_of_finite [Finite A] (x : FilterSpectrum A) :
    ∃ a : A, x = principal a := by
  classical
  let _ : Fintype A := Fintype.ofFinite A
  let S : Finset A := Finset.univ.filter (· ∈ x)
  refine ⟨S.inf id, ext fun b ↦ ?_⟩
  rw [mem_principal]
  exact ⟨fun hbx ↦ Finset.inf_le (Finset.mem_filter.mpr ⟨Finset.mem_univ b, hbx⟩),
    fun hle ↦ mem_of_le hle ((finset_inf_mem_iff S id).mpr fun _ hc ↦ (Finset.mem_filter.mp hc).2)⟩

/-- The filter $x_C = \{d \in A : \exists S \subseteq_{\mathrm{fin}} C,\, \bigwedge S \leq d\}$
generated by $C \subseteq A$. -/
def generate (C : Set A) : FilterSpectrum A :=
  ofSet {d : A | ∃ S : Finset A, (S : Set A) ⊆ C ∧ S.inf id ≤ d} ⟨∅, by simp, le_rfl⟩
    (fun {_ _} ⟨S₁, hS₁C, hS₁⟩ ⟨S₂, hS₂C, hS₂⟩ ↦ by
      classical
      refine ⟨S₁ ∪ S₂, ?_, ?_⟩
      · rw [Finset.coe_union]; exact Set.union_subset hS₁C hS₂C
      · rw [Finset.inf_union]; exact inf_le_inf hS₁ hS₂)
    (fun {_ _} hab ⟨S, hSC, hS⟩ ↦ ⟨S, hSC, hS.trans hab⟩)
/-- Characterization of membership in `FilterSpectrum.generate C`. -/
@[simp, grind =] lemma mem_generate_iff {C : Set A} {d : A} :
    d ∈ generate C ↔ ∃ S : Finset A, (S : Set A) ⊆ C ∧ S.inf id ≤ d := Iff.rfl
/-- Every element of `C` belongs to `FilterSpectrum.generate C`. -/
theorem subset_generate (C : Set A) : C ⊆ (generate C : Set A) := fun c hc ↦
  ⟨{c}, by simp [hc], by simp⟩

end LatticeAndFilters

end FilterSpectrum

section SpectrumSpace

variable {A : Type*} [ComplOrthomodularLattice A]

variable (A) in
/-- The distinguished subset $\mathfrak{P}(\mathfrak{A}) \subseteq \mathfrak{F}(\mathfrak{A})$ of
all principal filters of $\mathfrak{A}$. -/
@[expose] def principalFilters : Set (FilterSpectrum A) :=
  Set.range (FilterSpectrum.principal (A := A))
variable (A) in
/-- Definitional unfolding of `principalFilters`. -/
lemma principalFilters_def : principalFilters A = Set.range (FilterSpectrum.principal (A := A)) :=
  rfl
/-- Membership characterization for `principalFilters`. -/
@[simp, grind =] lemma mem_principalFilters_iff {x : FilterSpectrum A} :
    x ∈ principalFilters A ↔ ∃ a : A, FilterSpectrum.principal a = x := Iff.rfl

variable (A) in
/-- On any finite orthomodular lattice `A`, `principalFilters A = Set.univ`. -/
theorem principalFilters_eq_univ_of_finite [Finite A] : principalFilters A = Set.univ := by
  ext x; simp only [mem_principalFilters_iff, Set.mem_univ, iff_true]
  rcases FilterSpectrum.exists_principal_of_finite x with ⟨a, rfl⟩
  exact ⟨a, rfl⟩

/-- Filter orthogonality relation $x \perp_A y$ on $\mathfrak{F}(\mathfrak{A})$, holding iff there
exists $a \in A$ with $a \in x$ and $-a \in y$. -/
@[expose] def filterOrtho (x y : FilterSpectrum A) : Prop := ∃ a : A, a ∈ x ∧ aᶜ ∈ y
/-- Definitional unfolding of `filterOrtho`. -/
lemma filterOrtho_def (x y : FilterSpectrum A) : filterOrtho x y = (∃ a : A, a ∈ x ∧ aᶜ ∈ y) := rfl
/-- Equivalence unpacking `filterOrtho x y`. -/
@[grind =] lemma filterOrtho_iff {x y : FilterSpectrum A} :
    filterOrtho x y ↔ ∃ a : A, a ∈ x ∧ aᶜ ∈ y := Iff.rfl

/-- Canonical representation map $h \colon \mathfrak{A} \to \wp(\mathfrak{F}(\mathfrak{A}))$
sending $a \in A$ to $h(a) = \{x \in \mathfrak{F}(\mathfrak{A}) : a \in x\}$. -/
@[expose] def repSet (a : A) : Set (FilterSpectrum A) := {x : FilterSpectrum A | a ∈ x}
/-- Definitional unfolding of `repSet`. -/
lemma repSet_def (a : A) : repSet a = {x : FilterSpectrum A | a ∈ x} := rfl
/-- Membership characterization for `repSet`: `x ∈ repSet a ↔ a ∈ x`. -/
@[simp, grind =] lemma mem_repSet_iff {a : A} {x : FilterSpectrum A} : x ∈ repSet a ↔ a ∈ x :=
  Iff.rfl

/-- Each `repSet a` equals the principal upset `Set.Ici (FilterSpectrum.principal a)`. -/
theorem repSet_eq_Ici_principal (a : A) : repSet a = Set.Ici (FilterSpectrum.principal a) := by
  ext x; rw [mem_repSet_iff, Set.mem_Ici, FilterSpectrum.principal_le_iff]

/-- `repSet` preserves binary meets: `repSet (a ⊓ b) = repSet a ∩ repSet b`. -/
@[simp] theorem repSet_inf (a b : A) : repSet (a ⊓ b) = repSet a ∩ repSet b := by
  ext x; simp only [mem_repSet_iff, Set.mem_inter_iff, FilterSpectrum.inf_mem_iff]

/-- Finite intersections of `repSet` collapse to a single `repSet` over `Finset.inf`. -/
theorem biInter_repSet {ι : Type*} (S : Finset ι) (f : ι → A) :
    (⋂ i ∈ S, repSet (f i)) = repSet (S.inf f) := by
  ext x; simp only [Set.mem_iInter, mem_repSet_iff, FilterSpectrum.finset_inf_mem_iff]

/-- `repSet ⊥` is `{⊤}`. -/
@[simp] theorem repSet_bot : repSet (⊥ : A) = {⊤} := by
  ext x; simp only [mem_repSet_iff, FilterSpectrum.bot_mem_iff, Set.mem_singleton_iff]

/-- `repSet ⊤` is `Set.univ`. -/
@[simp] theorem repSet_top : repSet (⊤ : A) = Set.univ := by
  ext x; simp only [mem_repSet_iff, FilterSpectrum.top_mem, Set.mem_univ]

variable (A) in
/-- Defining subbasis $\mathcal{S} = \{h(a) : a \in A\} \cup \{\mathfrak{F}(\mathfrak{A}) \setminus
h(a) : a \in A\}$ for the Stone topology on `FilterSpectrum A`. -/
@[expose] def spectrumSubbasis : Set (Set (FilterSpectrum A)) :=
  Set.range (repSet (A := A)) ∪ Set.range (fun a : A ↦ (repSet a)ᶜ)
variable (A) in
/-- Definitional unfolding of `spectrumSubbasis`. -/
lemma spectrumSubbasis_def :
    spectrumSubbasis A = Set.range (repSet (A := A)) ∪ Set.range (fun a : A ↦ (repSet a)ᶜ) := rfl

/-- The topology $\mathcal{T}(\mathcal{S})$ on `FilterSpectrum A` generated by `spectrumSubbasis A`.
-/
instance instTopologicalSpaceFilterSpectrum : TopologicalSpace (FilterSpectrum A) :=
  TopologicalSpace.generateFrom (spectrumSubbasis A)

/-- Orthomodular frame structure $\langle \mathfrak{F}(\mathfrak{A}); \subseteq, \perp_A,
\mathfrak{P}(\mathfrak{A}) \rangle$ on `FilterSpectrum A`. -/
instance instOrthomodularFrameFilterSpectrum : OrthomodularFrame (FilterSpectrum A) where
  __ := (inferInstance : SemilatticeInf (FilterSpectrum A))
  __ := (inferInstance : OrderTop (FilterSpectrum A))
  orthoSet := {p : FilterSpectrum A × FilterSpectrum A | filterOrtho p.1 p.2}
  omegaSet := principalFilters A
  top_mem_omegaSet := ⟨⊥, FilterSpectrum.principal_bot⟩
  exists_ortho_principal := by
    rintro _ ⟨a, rfl⟩
    refine ⟨FilterSpectrum.principal aᶜ, ⟨aᶜ, rfl⟩, fun y ↦ ?_, fun u ↦ ?_⟩
    · change filterOrtho (FilterSpectrum.principal a) y ↔ FilterSpectrum.principal aᶜ ≤ y
      rw [filterOrtho_iff, FilterSpectrum.principal_le_iff]
      refine ⟨?_, fun hacy ↦ ⟨a, FilterSpectrum.mem_principal.mpr le_rfl, hacy⟩⟩
      rintro ⟨b, hab, hbcy⟩
      rw [FilterSpectrum.mem_principal] at hab
      exact FilterSpectrum.mem_of_le (Ortholattice.compl_anti hab) hbcy
    · change filterOrtho (FilterSpectrum.principal aᶜ) u → FilterSpectrum.principal a ≤ u
      rw [filterOrtho_iff, FilterSpectrum.principal_le_iff]
      rintro ⟨b, hacb, hbcu⟩
      rw [FilterSpectrum.mem_principal] at hacb
      exact FilterSpectrum.mem_of_le
        (by simpa only [Ortholattice.compl_compl] using Ortholattice.compl_anti hacb) hbcu
  eq_of_le_of_forall_ortho_eq_top := by
    rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩ hyx h
    have hab : a ≤ b := FilterSpectrum.principal_le_principal_iff.mp hyx
    let z : FilterSpectrum A := FilterSpectrum.principal (aᶜ ⊓ b)
    have hbz : FilterSpectrum.principal b ≤ z :=
      FilterSpectrum.principal_le_principal_iff.mpr inf_le_right
    have hzx : filterOrtho z (FilterSpectrum.principal a) :=
      ⟨aᶜ, FilterSpectrum.mem_principal.mpr inf_le_left, by simp⟩
    have hztop : FilterSpectrum.principal (aᶜ ⊓ b) = FilterSpectrum.principal ⊥ := by
      rw [FilterSpectrum.principal_bot]; exact h z hbz hzx
    have heq : a = b :=
      (orthomodular_iff_eq_of_le_of_compl_inf_eq_bot.mp
        (fun u v huv ↦ by rw [inf_comm]; exact ComplOrthomodularLattice.orthomodular huv))
        a b hab (FilterSpectrum.principal_inj.mp hztop)
    exact congrArg FilterSpectrum.principal heq
  eq_top_of_ortho_self := by
    rintro x ⟨a, hax, hacx⟩
    exact FilterSpectrum.bot_mem_iff.mp
      (Ortholattice.inf_compl_eq_bot a ▸ FilterSpectrum.inf_mem hax hacx)
  inf_mem_omegaSet := by
    rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨a ⊔ b, FilterSpectrum.principal_sup a b⟩
  ortho_top x := ⟨⊤, FilterSpectrum.top_mem x, FilterSpectrum.mem_top _⟩
  ortho_symm := by
    rintro x y ⟨a, hax, hacy⟩; exact ⟨aᶜ, hacy, by simpa only [Ortholattice.compl_compl] using hax⟩
  ortho_mono_left := by rintro x y z ⟨a, hax, hacy⟩ hxz; exact ⟨a, hxz hax, hacy⟩

/-- Unfolding `OrthomodularFrame.ortho` on `FilterSpectrum A` to `filterOrtho`. -/
@[simp] lemma filterSpectrum_ortho_iff {x y : FilterSpectrum A} :
    OrthomodularFrame.ortho x y ↔ filterOrtho x y := Iff.rfl
variable (A) in
/-- Unfolding `OrthomodularFrame.omegaSet` on `FilterSpectrum A` to `principalFilters A`. -/
lemma filterSpectrum_omegaSet_eq :
    (OrthomodularFrame.omegaSet : Set (FilterSpectrum A)) = principalFilters A := rfl

/-- Compactness of `FilterSpectrum A` via Alexander's Subbase Theorem and `FilterSpectrum.generate`.
-/
instance instCompactSpaceFilterSpectrum : CompactSpace (FilterSpectrum A) := by
  rw [alexander_subbase_iff (S := spectrumSubbasis A) rfl]
  intro K hKS hcov
  classical
  let C : Set A := {c : A | (repSet c)ᶜ ∈ K}
  let xC : FilterSpectrum A := FilterSpectrum.generate C
  rcases Set.mem_sUnion.mp (hcov (Set.mem_univ xC)) with ⟨U, hUK, hxCU⟩
  rcases hKS hUK with ⟨b, rfl⟩ | ⟨c, rfl⟩
  · rw [mem_repSet_iff] at hxCU
    rcases FilterSpectrum.mem_generate_iff.mp hxCU with ⟨S, hSC, hSb⟩
    refine ⟨insert (repSet b) (S.image fun c : A ↦ (repSet c)ᶜ), fun V hV ↦ ?_, fun x _ ↦ ?_⟩
    · rcases Finset.mem_insert.mp (Finset.mem_coe.mp hV) with rfl | hV'
      · exact hUK
      · rcases Finset.mem_image.mp hV' with ⟨c, hcS, rfl⟩; exact hSC hcS
    · by_cases hall : ∀ c ∈ S, c ∈ x
      · exact Set.mem_biUnion (Finset.mem_insert_self _ _)
          (FilterSpectrum.mem_of_le hSb ((FilterSpectrum.finset_inf_mem_iff S id).mpr hall))
      · push Not at hall
        rcases hall with ⟨c, hcS, hcx⟩
        exact Set.mem_biUnion (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hcS)) hcx
  · exact False.elim (hxCU (FilterSpectrum.subset_generate C hUK))

/-- Every canonical representation set `repSet a` is clopen in `FilterSpectrum A`. -/
theorem isClopen_repSet (a : A) : IsClopen (repSet a) :=
  ⟨isOpen_compl_iff.mp (TopologicalSpace.isOpen_generateFrom_of_mem (Or.inr ⟨a, rfl⟩)),
   TopologicalSpace.isOpen_generateFrom_of_mem (Or.inl ⟨a, rfl⟩)⟩

/-- Orthogonal complementation on `FilterSpectrum A` maps `repSet a` to `repSet aᶜ`. -/
@[simp] theorem orthoCompl_repSet (a : A) : orthoCompl (repSet a) = repSet aᶜ := by
  ext x
  simp only [mem_orthoCompl_iff, mem_repSet_iff, filterSpectrum_ortho_iff, filterOrtho_iff]
  refine ⟨fun h ↦ ?_, fun hacx y hay ↦ ⟨aᶜ, hacx, by simpa using hay⟩⟩
  rcases h (FilterSpectrum.principal a) (FilterSpectrum.mem_principal.mpr le_rfl) with
    ⟨b, hbx, habc⟩
  rw [FilterSpectrum.mem_principal] at habc
  exact FilterSpectrum.mem_of_le (Ortholattice.le_compl_iff_le_compl.mp habc) hbx

/-- Every `repSet a` is `⊥`-stable in `FilterSpectrum A`. -/
theorem isOrthoStable_repSet (a : A) : IsOrthoStable (repSet a) := by
  rw [isOrthoStable_iff, orthoCompl_repSet, orthoCompl_repSet, Ortholattice.compl_compl]

/-- Every `repSet a` is clopen and `⊥`-stable in `FilterSpectrum A`. -/
theorem isClopenOrthoStable_repSet (a : A) : IsClopenOrthoStable (repSet a) :=
  ⟨isClopen_repSet a, isOrthoStable_repSet a⟩

private lemma exists_principal_mem_biInter_subbasis {x : FilterSpectrum A}
    (G : Finset (Set (FilterSpectrum A))) (hG : ∀ W ∈ G, W ∈ spectrumSubbasis A)
    (hx : ∀ W ∈ G, x ∈ W) :
    ∃ a₀ : A, a₀ ∈ x ∧ ∀ b : A, b ≤ a₀ → b ∈ x → FilterSpectrum.principal b ∈ ⋂ W ∈ G, W := by
  classical
  induction G using Finset.induction_on with
  | empty => exact ⟨⊤, FilterSpectrum.top_mem x, fun _ _ _ ↦ by simp⟩
  | insert W T hWT ih =>
    rcases ih (fun V hV ↦ hG V (Finset.mem_insert_of_mem hV))
      (fun V hV ↦ hx V (Finset.mem_insert_of_mem hV)) with ⟨a₁, ha₁x, ha₁T⟩
    have hxW : x ∈ W := hx W (Finset.mem_insert_self W T)
    rcases hG W (Finset.mem_insert_self W T) with ⟨a, rfl⟩ | ⟨c, rfl⟩
    · refine ⟨a ⊓ a₁, FilterSpectrum.inf_mem hxW ha₁x, fun b hb hbx ↦ ?_⟩
      refine Set.mem_iInter₂.mpr fun V hV ↦ ?_
      rcases Finset.mem_insert.mp hV with rfl | hVT
      · exact FilterSpectrum.mem_principal.mpr (hb.trans inf_le_left)
      · exact Set.mem_iInter₂.mp (ha₁T b (hb.trans inf_le_right) hbx) V hVT
    · refine ⟨a₁, ha₁x, fun b hb hbx ↦ ?_⟩
      refine Set.mem_iInter₂.mpr fun V hV ↦ ?_
      rcases Finset.mem_insert.mp hV with rfl | hVT
      · exact fun hbc ↦ hxW (FilterSpectrum.mem_of_le (FilterSpectrum.mem_principal.mp hbc) hbx)
      · exact Set.mem_iInter₂.mp (ha₁T b hb hbx) V hVT

private lemma exists_repSet_subset_of_isOpen_isUpperSet {U : Set (FilterSpectrum A)}
    (hUopen : IsOpen U) (hUup : IsUpperSet U) {x : FilterSpectrum A} (hxU : x ∈ U) :
    ∃ a : A, x ∈ repSet a ∧ repSet a ⊆ U := by
  classical
  have hbasis := TopologicalSpace.isTopologicalBasis_of_subbasis
    (rfl : instTopologicalSpaceFilterSpectrum (A := A) =
      TopologicalSpace.generateFrom (spectrumSubbasis A))
  rcases hbasis.isOpen_iff.mp hUopen x hxU with ⟨B, ⟨f, ⟨hf_fin, hf_sub⟩, rfl⟩, hxB, hBU⟩
  let G : Finset (Set (FilterSpectrum A)) := hf_fin.toFinset
  rcases exists_principal_mem_biInter_subbasis G (fun W hW ↦ hf_sub (hf_fin.mem_toFinset.mp hW))
    (fun W hW ↦ Set.mem_sInter.mp hxB W (hf_fin.mem_toFinset.mp hW)) with ⟨a₀, ha₀x, ha₀G⟩
  have hpU : FilterSpectrum.principal a₀ ∈ U := hBU (Set.mem_sInter.mpr fun W hW ↦
    Set.mem_iInter₂.mp (ha₀G a₀ le_rfl ha₀x) W (hf_fin.mem_toFinset.mpr hW))
  exact ⟨a₀, ha₀x, fun y hy ↦ hUup (FilterSpectrum.principal_le_iff.mpr hy) hpU⟩

/-- Exact characterization of clopen `⊥`-stable subsets of `FilterSpectrum A`:
`IsClopenOrthoStable U ↔ U ∈ Set.range repSet`. -/
theorem isClopenOrthoStable_iff_mem_range_repSet {U : Set (FilterSpectrum A)} :
    IsClopenOrthoStable U ↔ U ∈ Set.range (repSet (A := A)) := by
  constructor
  · rintro ⟨hUclopen, hUstable⟩
    classical
    have hex : ∀ x : U, ∃ a : A, (x : FilterSpectrum A) ∈ repSet a ∧ repSet a ⊆ U :=
      fun x ↦ exists_repSet_subset_of_isOpen_isUpperSet hUclopen.2
        (isUpperSet_of_isOrthoStable hUstable) x.2
    choose g hg_mem hg_sub using hex
    rcases hUclopen.1.isCompact.elim_finite_subcover (fun x : U ↦ repSet (g x))
      (fun x ↦ (isClopen_repSet (g x)).2)
      (fun x hx ↦ Set.mem_iUnion.mpr ⟨⟨x, hx⟩, hg_mem ⟨x, hx⟩⟩) with ⟨F, hFU⟩
    have hU_eq : U = ⋃ x ∈ F, repSet (g x) :=
      Set.Subset.antisymm hFU (Set.iUnion₂_subset fun x _ ↦ hg_sub x)
    have hcompl : orthoCompl U = repSet (F.inf fun x : U ↦ (g x)ᶜ) := by
      calc orthoCompl U
        _ = orthoCompl (⋃ x ∈ F, repSet (g x)) := congrArg orthoCompl hU_eq
        _ = ⋂ x ∈ F, repSet (g x)ᶜ := by simp only [orthoCompl_iUnion, orthoCompl_repSet]
        _ = repSet (F.inf fun x : U ↦ (g x)ᶜ) := biInter_repSet F (fun x : U ↦ (g x)ᶜ)
    exact ⟨(F.inf fun x : U ↦ (g x)ᶜ)ᶜ,
      (orthoCompl_repSet _).symm.trans ((congrArg orthoCompl hcompl.symm).trans hUstable.symm)⟩
  · rintro ⟨a, rfl⟩; exact isClopenOrthoStable_repSet a

variable (A) in
/-- Set-level identity $\mathcal{CO}(\mathscr{S}_0(\mathfrak{A}))^\dagger = \{h(a) : a \in A\}$. -/
theorem clopenOrthoStableSets_filterSpectrum_eq_range :
    clopenOrthoStableSets (FilterSpectrum A) = Set.range (repSet (A := A)) :=
  Set.ext fun _ ↦ isClopenOrthoStable_iff_mem_range_repSet

/-- Dual space theorem: for every orthomodular lattice $\mathfrak{A}$, its filter spectrum
$\mathscr{S}_0(\mathfrak{A})$ is an orthomodular space. -/
instance instOrthomodularSpaceFilterSpectrum : OrthomodularSpace (FilterSpectrum A) where
  __ := instOrthomodularFrameFilterSpectrum
  compactSpace := instCompactSpaceFilterSpectrum
  inter_clopenOrthoStable {_ _} hU hV := ⟨hU.1.inter hV.1, isOrthoStable_inter hU.2 hV.2⟩
  orthoCompl_clopenOrthoStable {U} hU := by
    rcases isClopenOrthoStable_iff_mem_range_repSet.mp hU with ⟨a, rfl⟩
    rw [orthoCompl_repSet]; exact isClopenOrthoStable_repSet aᶜ
  exists_mem_omegaSet_Ici_eq {U} hU := by
    rcases isClopenOrthoStable_iff_mem_range_repSet.mp hU with ⟨a, rfl⟩
    exact ⟨FilterSpectrum.principal a, ⟨a, rfl⟩, repSet_eq_Ici_principal a⟩
  exists_clopenOrthoStable_of_not_le {x y} hnle := by
    have hex : ∃ a : A, a ∈ x ∧ a ∉ y := by by_contra h; push Not at h; exact hnle h
    rcases hex with ⟨a, hax, hay⟩
    exact ⟨repSet a, isClopenOrthoStable_repSet a, hax, hay⟩
  exists_clopenOrthoStable_of_ortho {x y} hxy := by
    rcases hxy with ⟨a, hax, hacy⟩
    exact ⟨repSet a, isClopenOrthoStable_repSet a, hax, (orthoCompl_repSet a).symm ▸ hacy⟩

variable (A) in
/-- Explicit theorem witnessing the `OrthomodularSpace` structure on `FilterSpectrum A`. -/
theorem nonempty_orthomodularSpace_filterSpectrum :
    Nonempty (OrthomodularSpace (FilterSpectrum A)) := ⟨inferInstance⟩

end SpectrumSpace

/-! ### Stone space structure and proper-filter orthogonality -/

/-- A topological space $X$ is clopen-totally-disconnected if any two distinct points $x \neq y$
can be separated by a clopen subset containing $x$ and omitting $y$. -/
@[expose] def IsClopenTotallyDisconnected (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ ⦃x y : X⦄, x ≠ y → ∃ U : Set X, IsClopen U ∧ x ∈ U ∧ y ∉ U
/-- Definitional unfolding of `IsClopenTotallyDisconnected`. -/
lemma isClopenTotallyDisconnected_def (X : Type*) [TopologicalSpace X] :
    IsClopenTotallyDisconnected X =
      (∀ ⦃x y : X⦄, x ≠ y → ∃ U : Set X, IsClopen U ∧ x ∈ U ∧ y ∉ U) := rfl

/-- Equivalence between `IsClopenTotallyDisconnected X` and `TotallySeparatedSpace X`. -/
theorem isClopenTotallyDisconnected_iff_totallySeparatedSpace (X : Type*) [TopologicalSpace X] :
    IsClopenTotallyDisconnected X ↔ TotallySeparatedSpace X := by
  rw [totallySeparatedSpace_iff_exists_isClopen]; rfl

/-- Every clopen-totally-disconnected space is Hausdorff (`T2Space`). -/
theorem t2Space_of_isClopenTotallyDisconnected {X : Type*} [TopologicalSpace X]
    (hX : IsClopenTotallyDisconnected X) : T2Space X :=
  ⟨fun _ _ hne ↦ let ⟨U, hU, hxU, hyU⟩ := hX hne
    ⟨U, Uᶜ, hU.2, hU.compl.2, hxU, hyU, disjoint_compl_right⟩⟩

/-- A Stone space is a compact clopen-totally-disconnected topological space. -/
@[expose] def IsClopenStoneSpace (X : Type*) [TopologicalSpace X] : Prop :=
  CompactSpace X ∧ IsClopenTotallyDisconnected X
/-- Definitional unfolding of `IsClopenStoneSpace`. -/
lemma isClopenStoneSpace_def (X : Type*) [TopologicalSpace X] :
    IsClopenStoneSpace X = (CompactSpace X ∧ IsClopenTotallyDisconnected X) := rfl
/-- Equivalence unpacking `IsClopenStoneSpace X`. -/
lemma isClopenStoneSpace_iff {X : Type*} [TopologicalSpace X] :
    IsClopenStoneSpace X ↔ CompactSpace X ∧ IsClopenTotallyDisconnected X := Iff.rfl

/-- Every orthomodular space is clopen-totally-disconnected. -/
theorem isClopenTotallyDisconnected_of_orthomodularSpace (X : Type*) [TopologicalSpace X]
    [OrthomodularSpace X] : IsClopenTotallyDisconnected X := by
  intro x y hne
  by_cases hxy : x ≤ y
  · have hyx : ¬ y ≤ x := fun hyx ↦ hne (le_antisymm hxy hyx)
    rcases OrthomodularSpace.exists_clopenOrthoStable_of_not_le hyx with ⟨V, hV, hyV, hxV⟩
    exact ⟨Vᶜ, hV.1.compl, hxV, fun hyVc ↦ hyVc hyV⟩
  · rcases OrthomodularSpace.exists_clopenOrthoStable_of_not_le hxy with ⟨U, hU, hxU, hyU⟩
    exact ⟨U, hU.1, hxU, hyU⟩

/-- Every orthomodular space is a Stone space. -/
theorem isClopenStoneSpace_of_orthomodularSpace (X : Type*) [TopologicalSpace X]
    [OrthomodularSpace X] : IsClopenStoneSpace X :=
  ⟨OrthomodularSpace.compactSpace, isClopenTotallyDisconnected_of_orthomodularSpace X⟩

/-- Every orthomodular space is a `TotallySeparatedSpace` (and hence `TotallyDisconnectedSpace`). -/
scoped instance instTotallySeparatedSpaceOfOrthomodularSpace {X : Type*} [TopologicalSpace X]
    [OrthomodularSpace X] : TotallySeparatedSpace X :=
  (isClopenTotallyDisconnected_iff_totallySeparatedSpace X).mp
    (isClopenTotallyDisconnected_of_orthomodularSpace X)

/-- Every orthomodular space is Hausdorff (`T2Space`). -/
scoped instance instT2SpaceOfOrthomodularSpace {X : Type*} [TopologicalSpace X]
    [OrthomodularSpace X] : T2Space X :=
  t2Space_of_isClopenTotallyDisconnected (isClopenTotallyDisconnected_of_orthomodularSpace X)

/-- The set $\mathfrak{F}(\mathfrak{A}) \setminus \{\omega\}$ of proper filters of $\mathfrak{A}$.
-/
@[expose] def properFilters (A : Type*) [ComplOrthomodularLattice A] : Set (FilterSpectrum A) :=
  {x : FilterSpectrum A | x ≠ ⊤}
/-- Definitional unfolding of `properFilters`. -/
lemma properFilters_def (A : Type*) [ComplOrthomodularLattice A] :
    properFilters A = {x : FilterSpectrum A | x ≠ ⊤} := rfl
/-- Membership characterization for `properFilters`: `x ∈ properFilters A ↔ x ≠ ⊤`. -/
@[simp, grind =] lemma mem_properFilters_iff {A : Type*} [ComplOrthomodularLattice A]
    {x : FilterSpectrum A} : x ∈ properFilters A ↔ x ≠ ⊤ := Iff.rfl
/-- Characterization of proper filters by `⊥ ∉ x`. -/
theorem mem_properFilters_iff_bot_notMem {A : Type*} [ComplOrthomodularLattice A]
    {x : FilterSpectrum A} : x ∈ properFilters A ↔ (⊥ : A) ∉ x :=
  FilterSpectrum.ne_top_iff_bot_notMem

/-- For every orthomodular lattice `A`, `FilterSpectrum A` is a Stone space. -/
theorem filterSpectrum_isClopenStoneSpace (A : Type*) [ComplOrthomodularLattice A] :
    IsClopenStoneSpace (FilterSpectrum A) :=
  isClopenStoneSpace_of_orthomodularSpace (FilterSpectrum A)

/-- Filter orthogonality `filterOrtho` is irreflexive on `properFilters A`. -/
theorem filterOrtho_irrefl_on_properFilters {A : Type*} [ComplOrthomodularLattice A]
    {x : FilterSpectrum A} (hx : x ∈ properFilters A) : ¬ filterOrtho x x :=
  fun hxx ↦ hx (OrthomodularFrame.eq_top_of_ortho_self (X := FilterSpectrum A) hxx)

/-- Filter orthogonality `filterOrtho` is symmetric on the subtype `properFilters A`. -/
theorem filterOrtho_symm_on_properFilters (A : Type*) [ComplOrthomodularLattice A]
    (x y : properFilters A) (hxy : filterOrtho (x : FilterSpectrum A) y) :
    filterOrtho (y : FilterSpectrum A) x :=
  OrthomodularFrame.ortho_symm (X := FilterSpectrum A) hxy

/-- For any orthomodular lattice `A`, `FilterSpectrum A` is a Stone space and `filterOrtho` is an
irreflexive symmetric orthogonality relation on `properFilters A`. -/
theorem filterSpectrum_stone_and_ortho_proper (A : Type*) [ComplOrthomodularLattice A] :
    IsClopenStoneSpace (FilterSpectrum A) ∧
      (∀ x ∈ properFilters A, ¬ filterOrtho x x) ∧
      (∀ x ∈ properFilters A, ∀ y ∈ properFilters A, filterOrtho x y → filterOrtho y x) :=
  ⟨filterSpectrum_isClopenStoneSpace A,
   fun _ hx ↦ filterOrtho_irrefl_on_properFilters hx,
   fun x hx y hy hxy ↦ filterOrtho_symm_on_properFilters A ⟨x, hx⟩ ⟨y, hy⟩ hxy⟩

/-! ### Dual orthomodular lattice $\mathscr{A}_0(\mathcal{X})$ of an orthomodular space -/

/-- The dual algebra $\mathscr{A}_0(\mathcal{X}) = \mathcal{CO}(\mathcal{X})^\dagger$ of clopen
$\perp$-stable subsets of an orthomodular space $\mathcal{X}$. -/
structure ClopenOrthoStable (X : Type*) [TopologicalSpace X] [OrthomodularSpace X] where
  /-- The underlying clopen `⊥`-stable subset of `X`. -/
  carrier : Set X
  /-- Proof that `carrier` is clopen and `⊥`-stable. -/
  isClopenOrthoStable' : IsClopenOrthoStable carrier

namespace ClopenOrthoStable

section DualLattice

variable {X : Type*} [TopologicalSpace X] [OrthomodularSpace X]

/-- Set-membership structure identifying each `U : ClopenOrthoStable X` with `(U : Set X)`. -/
instance instSetLike : SetLike (ClopenOrthoStable X) X where
  coe := carrier
  coe_injective | ⟨_, _⟩, ⟨_, _⟩, h => by cases h; rfl

/-- Extensionality of elements of `ClopenOrthoStable X` by point membership. -/
@[ext] theorem ext {U V : ClopenOrthoStable X} (h : ∀ x : X, x ∈ U ↔ x ∈ V) : U = V := SetLike.ext h
/-- Coercion of `ClopenOrthoStable.mk s hs` to `Set X` is `s`. -/
@[simp] lemma coe_mk (s : Set X) (hs : IsClopenOrthoStable s) :
    ((⟨s, hs⟩ : ClopenOrthoStable X) : Set X) = s := rfl
/-- Membership in `ClopenOrthoStable.mk s hs` reduces to membership in `s`. -/
@[simp] lemma mem_mk_iff {s : Set X} {hs : IsClopenOrthoStable s} {x : X} :
    x ∈ (⟨s, hs⟩ : ClopenOrthoStable X) ↔ x ∈ s := Iff.rfl

/-- Every `U : ClopenOrthoStable X` satisfies `IsClopenOrthoStable (U : Set X)`. -/
theorem isClopenOrthoStable (U : ClopenOrthoStable X) : IsClopenOrthoStable (U : Set X) :=
  U.isClopenOrthoStable'
/-- Every `U : ClopenOrthoStable X` is clopen in `X`. -/
theorem isClopen (U : ClopenOrthoStable X) : IsClopen (U : Set X) := U.isClopenOrthoStable'.1
/-- Every `U : ClopenOrthoStable X` is closed in `X`. -/
theorem isClosed (U : ClopenOrthoStable X) : IsClosed (U : Set X) := U.isClopen.1
/-- Every `U : ClopenOrthoStable X` is open in `X`. -/
theorem isOpen (U : ClopenOrthoStable X) : IsOpen (U : Set X) := U.isClopen.2
/-- Every `U : ClopenOrthoStable X` is `⊥`-stable in `X`. -/
theorem isOrthoStable (U : ClopenOrthoStable X) : IsOrthoStable (U : Set X) :=
  U.isClopenOrthoStable'.2
/-- Every `U : ClopenOrthoStable X` is an upper set with respect to `≤` on `X`. -/
theorem isUpperSet (U : ClopenOrthoStable X) : IsUpperSet (U : Set X) :=
  isUpperSet_of_isOrthoStable U.isOrthoStable
/-- Every `U : ClopenOrthoStable X` contains `⊤ : X`. -/
@[simp] theorem top_mem (U : ClopenOrthoStable X) : (⊤ : X) ∈ U :=
  top_mem_of_isOrthoStable U.isOrthoStable

/-- Every `U : ClopenOrthoStable X` has a unique generator `z ∈ Ω` with `(U : Set X) = Set.Ici z`.
-/
theorem existsUnique_mem_omegaSet_coe_eq_Ici (U : ClopenOrthoStable X) :
    ∃! z : X, z ∈ OrthomodularFrame.omegaSet ∧ (U : Set X) = Set.Ici z :=
  existsUnique_mem_omegaSet_Ici_eq U.isClopenOrthoStable

/-- Ortholattice structure on `ClopenOrthoStable X` with meet `∩`, orthocomplement `orthoCompl`,
least element `{⊤}`, greatest element `Set.univ`, and De Morgan join. -/
instance instOrtholattice : Ortholattice (ClopenOrthoStable X) where
  le U V := (U : Set X) ⊆ (V : Set X)
  lt U V := (U : Set X) ⊂ (V : Set X)
  le_refl _ := Set.Subset.rfl
  le_trans _ _ _ := Set.Subset.trans
  lt_iff_le_not_ge _ _ := Iff.rfl
  le_antisymm _ _ hUV hVU := SetLike.coe_injective (Set.Subset.antisymm hUV hVU)
  inf U V :=
    ⟨(U : Set X) ∩ V,
      OrthomodularSpace.inter_clopenOrthoStable U.isClopenOrthoStable V.isClopenOrthoStable⟩
  inf_le_left _ _ := Set.inter_subset_left
  inf_le_right _ _ := Set.inter_subset_right
  le_inf _ _ _ := Set.subset_inter
  compl U :=
    ⟨orthoCompl (U : Set X),
      OrthomodularSpace.orthoCompl_clopenOrthoStable U.isClopenOrthoStable⟩
  sup U V :=
    ⟨orthoCompl (orthoCompl (U : Set X) ∩ orthoCompl (V : Set X)),
      OrthomodularSpace.orthoCompl_clopenOrthoStable
        (OrthomodularSpace.inter_clopenOrthoStable
          (OrthomodularSpace.orthoCompl_clopenOrthoStable U.isClopenOrthoStable)
          (OrthomodularSpace.orthoCompl_clopenOrthoStable V.isClopenOrthoStable))⟩
  le_sup_left U V := by
    change (U : Set X) ⊆ orthoCompl (orthoCompl (U : Set X) ∩ orthoCompl (V : Set X))
    simpa only [← isOrthoStable_iff.mp U.isOrthoStable] using
      orthoCompl_antitone (Set.inter_subset_left : orthoCompl (U : Set X) ∩ _ ⊆ _)
  le_sup_right U V := by
    change (V : Set X) ⊆ orthoCompl (orthoCompl (U : Set X) ∩ orthoCompl (V : Set X))
    simpa only [← isOrthoStable_iff.mp V.isOrthoStable] using
      orthoCompl_antitone (Set.inter_subset_right : _ ∩ orthoCompl (V : Set X) ⊆ _)
  sup_le U V W hUW hVW := by
    change orthoCompl (orthoCompl (U : Set X) ∩ orthoCompl (V : Set X)) ⊆ (W : Set X)
    simpa only [← isOrthoStable_iff.mp W.isOrthoStable] using
      orthoCompl_antitone (Set.subset_inter (orthoCompl_antitone hUW) (orthoCompl_antitone hVW))
  bot := ⟨{⊤}, isClopenOrthoStable_singleton_top⟩
  bot_le U := Set.singleton_subset_iff.mpr U.top_mem
  top := ⟨Set.univ, isClopenOrthoStable_univ⟩
  le_top U := Set.subset_univ (U : Set X)
  compl_compl U := SetLike.coe_injective (isOrthoStable_iff.mp U.isOrthoStable).symm
  compl_anti h := orthoCompl_antitone h
  inf_compl_eq_bot U :=
    SetLike.coe_injective (inter_orthoCompl_self_of_isOrthoStable U.isOrthoStable)
  sup_compl_eq_top U := by
    apply SetLike.coe_injective
    change orthoCompl (orthoCompl (U : Set X) ∩ orthoCompl (orthoCompl (U : Set X))) = Set.univ
    rw [← isOrthoStable_iff.mp U.isOrthoStable, Set.inter_comm,
      inter_orthoCompl_self_of_isOrthoStable U.isOrthoStable, orthoCompl_singleton_top]

/-- Order on `ClopenOrthoStable X` is subset inclusion. -/
lemma le_def {U V : ClopenOrthoStable X} : U ≤ V ↔ (U : Set X) ⊆ V := Iff.rfl
/-- Coercion of `U ⊓ V` to `Set X` is `(U : Set X) ∩ V`. -/
@[simp, norm_cast] lemma coe_inf (U V : ClopenOrthoStable X) :
    ((U ⊓ V : ClopenOrthoStable X) : Set X) = (U : Set X) ∩ V := rfl
/-- Membership in `U ⊓ V` is conjunction of memberships. -/
@[simp] lemma mem_inf_iff {U V : ClopenOrthoStable X} {x : X} :
    x ∈ U ⊓ V ↔ x ∈ U ∧ x ∈ V := Iff.rfl
/-- Coercion of `Uᶜ` to `Set X` is `orthoCompl (U : Set X)`. -/
@[simp, norm_cast] lemma coe_compl (U : ClopenOrthoStable X) :
    ((Uᶜ : ClopenOrthoStable X) : Set X) = orthoCompl (U : Set X) := rfl
/-- Membership in `Uᶜ` holds iff `x` is orthogonal to every element of `U`. -/
@[simp] lemma mem_compl_iff {U : ClopenOrthoStable X} {x : X} :
    x ∈ Uᶜ ↔ ∀ y ∈ U, OrthomodularFrame.ortho x y := Iff.rfl
/-- Coercion of `U ⊔ V` to `Set X` is `orthoCompl (orthoCompl U ∩ orthoCompl V)`. -/
@[simp, norm_cast] lemma coe_sup (U V : ClopenOrthoStable X) :
    ((U ⊔ V : ClopenOrthoStable X) : Set X) =
      orthoCompl (orthoCompl (U : Set X) ∩ orthoCompl (V : Set X)) := rfl
/-- Coercion of `⊥ : ClopenOrthoStable X` to `Set X` is `{⊤}`. -/
@[simp, norm_cast] lemma coe_bot : ((⊥ : ClopenOrthoStable X) : Set X) = {⊤} := rfl
/-- Membership in `⊥ : ClopenOrthoStable X` holds iff `x = ⊤`. -/
@[simp] lemma mem_bot_iff {x : X} : x ∈ (⊥ : ClopenOrthoStable X) ↔ x = ⊤ := Iff.rfl
/-- Coercion of `⊤ : ClopenOrthoStable X` to `Set X` is `Set.univ`. -/
@[simp, norm_cast] lemma coe_top : ((⊤ : ClopenOrthoStable X) : Set X) = Set.univ := rfl
/-- Every point of `X` belongs to `⊤ : ClopenOrthoStable X`. -/
@[simp] lemma mem_top (x : X) : x ∈ (⊤ : ClopenOrthoStable X) := trivial

/-- Coercion of a finite meet `S.inf f` in `ClopenOrthoStable X` equals `⋂ i ∈ S, (f i : Set X)`. -/
theorem coe_finset_inf {ι : Type*} (S : Finset ι) (f : ι → ClopenOrthoStable X) :
    ((S.inf f : ClopenOrthoStable X) : Set X) = ⋂ i ∈ S, (f i : Set X) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert _ _ _ ih => simp [Finset.inf_insert, ih]

/-- Orthomodular cancellation law on `ClopenOrthoStable X`: `U ≤ V` and `Uᶜ ⊓ V = ⊥` imply `U = V`.
-/
theorem eq_of_le_of_compl_inf_eq_bot (U V : ClopenOrthoStable X) (hUV : U ≤ V)
    (hbot : Uᶜ ⊓ V = ⊥) : U = V := by
  rcases OrthomodularSpace.exists_mem_omegaSet_Ici_eq U.isClopenOrthoStable with ⟨x, hx, hxU⟩
  rcases OrthomodularSpace.exists_mem_omegaSet_Ici_eq V.isClopenOrthoStable with ⟨y, hy, hyV⟩
  have hyx : y ≤ x := Set.mem_Ici.mp (hyV ▸ hUV (hxU ▸ Set.mem_Ici.mpr le_rfl))
  have hxy_eq : x = y := by
    refine OrthomodularFrame.eq_of_le_of_forall_ortho_eq_top hx hy hyx fun z hyz hzx ↦ ?_
    have hzV : z ∈ (V : Set X) := hyV ▸ Set.mem_Ici.mpr hyz
    have hzUc : z ∈ orthoCompl (U : Set X) := by rw [hxU, orthoCompl_Ici]; exact hzx
    have hz_inter : z ∈ ((Uᶜ ⊓ V : ClopenOrthoStable X) : Set X) := ⟨hzUc, hzV⟩
    rwa [hbot, coe_bot, Set.mem_singleton_iff] at hz_inter
  exact SetLike.coe_injective (by rw [hxU, hyV, hxy_eq])

end DualLattice

end ClopenOrthoStable

/-- Dual lattice lemma: for every orthomodular space $\mathcal{X}$, the algebra
$\mathscr{A}_0(\mathcal{X}) = \langle \mathcal{CO}(\mathcal{X})^\dagger; \cap, {}^\perp,
\{\omega\} \rangle$ is an orthomodular lattice (`ComplOrthomodularLattice`). -/
instance instComplOrthomodularLatticeClopenOrthoStable {X : Type*} [TopologicalSpace X]
    [OrthomodularSpace X] : ComplOrthomodularLattice (ClopenOrthoStable X) :=
  complOrthomodularLatticeOfEqOfLeOfComplInfEqBot ClopenOrthoStable.eq_of_le_of_compl_inf_eq_bot

/-- Reduced-signature orthomodular lattice instance on `ClopenOrthoStable X`. -/
instance instReducedOrthomodularLatticeClopenOrthoStable {X : Type*} [TopologicalSpace X]
    [OrthomodularSpace X] : ReducedOrthomodularLattice (ClopenOrthoStable X) :=
  ReducedOrthomodularLattice.ofComplOrthomodularLattice

/-! ### Topological representation theorem for orthomodular lattices -/

section Representation

variable {A : Type*} [ComplOrthomodularLattice A]

/-- Canonical representation map
$h \colon \mathfrak{A} \to \mathscr{A}_0(\mathscr{S}_0(\mathfrak{A}))$ sending $a \in A$ to
$h(a) = \{x \in \mathfrak{F}(\mathfrak{A}) : a \in x\}$ in `ClopenOrthoStable (FilterSpectrum A)`.
-/
@[expose] def repClopen (a : A) : ClopenOrthoStable (FilterSpectrum A) :=
  ⟨repSet a, isClopenOrthoStable_repSet a⟩
/-- Definitional unfolding of `repClopen`. -/
lemma repClopen_def (a : A) : repClopen a = ⟨repSet a, isClopenOrthoStable_repSet a⟩ := rfl
/-- Underlying set of `repClopen a` is `repSet a`. -/
@[simp, norm_cast] lemma coe_repClopen (a : A) :
    ((repClopen a : ClopenOrthoStable (FilterSpectrum A)) : Set (FilterSpectrum A)) = repSet a :=
  rfl
/-- Membership characterization for `repClopen`: `x ∈ repClopen a ↔ a ∈ x`. -/
@[simp, grind =] lemma mem_repClopen_iff {a : A} {x : FilterSpectrum A} :
    x ∈ repClopen a ↔ a ∈ x := Iff.rfl

/-- `repClopen` preserves binary meets. -/
@[simp] theorem repClopen_inf (a b : A) : repClopen (a ⊓ b) = repClopen a ⊓ repClopen b :=
  SetLike.coe_injective (repSet_inf a b)
/-- `repClopen` preserves orthocomplements. -/
@[simp] theorem repClopen_compl (a : A) : repClopen aᶜ = (repClopen a)ᶜ :=
  SetLike.coe_injective (orthoCompl_repSet a).symm
/-- `repClopen` preserves least elements. -/
@[simp] theorem repClopen_bot : repClopen (⊥ : A) = ⊥ := SetLike.coe_injective repSet_bot
/-- `repClopen` preserves greatest elements. -/
@[simp] theorem repClopen_top : repClopen (⊤ : A) = ⊤ := SetLike.coe_injective repSet_top

/-- `repClopen` preserves binary joins. -/
@[simp] theorem repClopen_sup (a b : A) : repClopen (a ⊔ b) = repClopen a ⊔ repClopen b := by
  rw [sup_eq_compl_inf_compl_of_ortholattice a b, repClopen_compl, repClopen_inf, repClopen_compl,
    repClopen_compl, ← sup_eq_compl_inf_compl_of_ortholattice]

/-- `repClopen` reflects and preserves the partial order: `repClopen a ≤ repClopen b ↔ a ≤ b`. -/
@[simp] theorem repClopen_le_iff {a b : A} : repClopen a ≤ repClopen b ↔ a ≤ b := by
  refine ⟨fun hab ↦ ?_, fun hab _ hax ↦ FilterSpectrum.mem_of_le hab hax⟩
  have hmem : FilterSpectrum.principal a ∈ repClopen a := FilterSpectrum.mem_principal.mpr le_rfl
  exact FilterSpectrum.mem_principal.mp (hab hmem)

variable (A) in
/-- `repClopen` is injective. -/
theorem repClopen_injective : Function.Injective (repClopen (A := A)) :=
  fun _ _ h ↦ le_antisymm (repClopen_le_iff.mp h.le) (repClopen_le_iff.mp h.ge)

variable (A) in
/-- `repClopen` is surjective onto `ClopenOrthoStable (FilterSpectrum A)`. -/
theorem repClopen_surjective : Function.Surjective (repClopen (A := A)) := fun U ↦
  let ⟨a, ha⟩ := isClopenOrthoStable_iff_mem_range_repSet.mp U.isClopenOrthoStable
  ⟨a, SetLike.coe_injective ha⟩

variable (A) in
/-- `repClopen` is bijective. -/
theorem repClopen_bijective : Function.Bijective (repClopen (A := A)) :=
  ⟨repClopen_injective A, repClopen_surjective A⟩

variable (A) in
/-- Bundled order isomorphism $h \colon \mathfrak{A} \xrightarrow{\sim}
\mathscr{A}_0(\mathscr{S}_0(\mathfrak{A}))$ realizing any orthomodular lattice as the dual lattice
of clopen $\perp$-stable subsets of its filter spectrum. -/
@[expose] noncomputable def repOrderIso : A ≃o ClopenOrthoStable (FilterSpectrum A) :=
  { Equiv.ofBijective repClopen (repClopen_bijective A) with map_rel_iff' := repClopen_le_iff }

/-- Evaluation of `repOrderIso A` agrees with `repClopen`. -/
@[simp] lemma repOrderIso_apply (a : A) : repOrderIso A a = repClopen a := by rfl
/-- `repOrderIso A` intertwines orthocomplementation `ᶜ`. -/
theorem repOrderIso_compl (a : A) : repOrderIso A aᶜ = (repOrderIso A a)ᶜ :=
  repClopen_compl a

/-- The inverse `(repOrderIso A).symm` intertwines orthocomplementation `ᶜ`. -/
@[simp] theorem repOrderIso_symm_compl (U : ClopenOrthoStable (FilterSpectrum A)) :
    (repOrderIso A).symm Uᶜ = ((repOrderIso A).symm U)ᶜ :=
  (repOrderIso A).injective <| by
    rw [OrderIso.apply_symm_apply, repOrderIso_compl, (repOrderIso A).apply_symm_apply U]

end Representation

/-- Predicate characterizing an orthomodular lattice isomorphism in the reduced signature
$\langle A; \cdot, -, 0 \rangle$ as a bijective homomorphism preserving meets, orthocomplements,
and bottom. -/
@[expose] def IsOrthomodularIso {A B : Type*}
    [ComplOrthomodularLattice A] [ComplOrthomodularLattice B] (f : A → B) : Prop :=
  Function.Bijective f ∧ (∀ a b : A, f (a ⊓ b) = f a ⊓ f b) ∧
    (∀ a : A, f aᶜ = (f a)ᶜ) ∧ f ⊥ = ⊥
/-- Definitional unfolding of `IsOrthomodularIso`. -/
lemma isOrthomodularIso_def {A B : Type*} [ComplOrthomodularLattice A] [ComplOrthomodularLattice B]
    (f : A → B) :
    IsOrthomodularIso f = (Function.Bijective f ∧ (∀ a b : A, f (a ⊓ b) = f a ⊓ f b) ∧
      (∀ a : A, f aᶜ = (f a)ᶜ) ∧ f ⊥ = ⊥) := rfl
/-- Equivalence unpacking `IsOrthomodularIso f`. -/
lemma isOrthomodularIso_iff {A B : Type*} [ComplOrthomodularLattice A] [ComplOrthomodularLattice B]
    {f : A → B} :
    IsOrthomodularIso f ↔ Function.Bijective f ∧ (∀ a b : A, f (a ⊓ b) = f a ⊓ f b) ∧
      (∀ a : A, f aᶜ = (f a)ᶜ) ∧ f ⊥ = ⊥ := Iff.rfl

/-- The canonical representation map `repClopen` is an orthomodular lattice isomorphism. -/
theorem isOrthomodularIso_repClopen (A : Type*) [ComplOrthomodularLattice A] :
    IsOrthomodularIso (repClopen (A := A)) :=
  ⟨repClopen_bijective A, repClopen_inf, repClopen_compl, repClopen_bot⟩

/-- Topological representation theorem for orthomodular lattices: for every orthomodular lattice
`A`, there exists an orthomodular lattice isomorphism `A → ClopenOrthoStable (FilterSpectrum A)`. -/
theorem exists_orthomodular_rep_iso (A : Type*) [ComplOrthomodularLattice A] :
    ∃ f : A → ClopenOrthoStable (FilterSpectrum A), IsOrthomodularIso f :=
  ⟨repClopen, isOrthomodularIso_repClopen A⟩

/-! ### Continuous bijections and relational homeomorphisms -/

/-- Bundled homeomorphism constructed from a continuous bijection from a compact space `X` to a
Hausdorff space `X'`. -/
@[expose] noncomputable def homeomorphOfContinuousBijective {X X' : Type*}
    [TopologicalSpace X] [TopologicalSpace X'] [CompactSpace X] [T2Space X']
    {f : X → X'} (hf_cont : Continuous f) (hf_bij : Function.Bijective f) : X ≃ₜ X' :=
  Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hf_bij) hf_cont
/-- Underlying function of `homeomorphOfContinuousBijective hf_cont hf_bij` is `f`. -/
@[simp] lemma coe_homeomorphOfContinuousBijective {X X' : Type*}
    [TopologicalSpace X] [TopologicalSpace X'] [CompactSpace X] [T2Space X']
    {f : X → X'} (hf_cont : Continuous f) (hf_bij : Function.Bijective f) :
    (homeomorphOfContinuousBijective hf_cont hf_bij : X → X') = f := by rfl

/-- Every continuous bijection from a compact space `X` to a Hausdorff space `X'` is a
homeomorphism. -/
theorem isHomeomorph_of_continuous_bijective {X X' : Type*}
    [TopologicalSpace X] [TopologicalSpace X'] [CompactSpace X] [T2Space X']
    {f : X → X'} (hf_cont : Continuous f) (hf_bij : Function.Bijective f) : IsHomeomorph f :=
  (homeomorphOfContinuousBijective hf_cont hf_bij).isHomeomorph

/-- Predicate stating that `f : X → Y` is a relational homeomorphism with respect to pairs of binary
relations `(R_X, Q_X)` on `X` and `(R_Y, Q_Y)` on `Y`. -/
@[expose] def IsRelHomeomorph {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (R_X Q_X : X → X → Prop) (R_Y Q_Y : Y → Y → Prop) (f : X → Y) : Prop :=
  IsHomeomorph f ∧ (∀ x y : X, R_X x y ↔ R_Y (f x) (f y)) ∧ (∀ x y : X, Q_X x y ↔ Q_Y (f x) (f y))
/-- Definitional unfolding of `IsRelHomeomorph`. -/
lemma isRelHomeomorph_def {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (R_X Q_X : X → X → Prop) (R_Y Q_Y : Y → Y → Prop) (f : X → Y) :
    IsRelHomeomorph R_X Q_X R_Y Q_Y f =
      (IsHomeomorph f ∧ (∀ x y : X, R_X x y ↔ R_Y (f x) (f y)) ∧
        (∀ x y : X, Q_X x y ↔ Q_Y (f x) (f y))) := rfl
/-- Equivalence unpacking `IsRelHomeomorph`. -/
lemma isRelHomeomorph_iff {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {R_X Q_X : X → X → Prop} {R_Y Q_Y : Y → Y → Prop} {f : X → Y} :
    IsRelHomeomorph R_X Q_X R_Y Q_Y f ↔
      IsHomeomorph f ∧ (∀ x y : X, R_X x y ↔ R_Y (f x) (f y)) ∧
        (∀ x y : X, Q_X x y ↔ Q_Y (f x) (f y)) := Iff.rfl

/-- A bundled relational homeomorphism between relational topological spaces
$\langle X; R_X, Q_X, \mathcal{T}_X \rangle$ and $\langle Y; R_Y, Q_Y, \mathcal{T}_Y \rangle$. -/
structure RelHomeomorph (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y]
    (R_X Q_X : X → X → Prop) (R_Y Q_Y : Y → Y → Prop) extends X ≃ₜ Y where
  /-- Bidirectional preservation of the first binary relation. -/
  map_rel₁' : ∀ {x y : X}, R_X x y ↔ R_Y (toHomeomorph x) (toHomeomorph y)
  /-- Bidirectional preservation of the second binary relation. -/
  map_rel₂' : ∀ {x y : X}, Q_X x y ↔ Q_Y (toHomeomorph x) (toHomeomorph y)

namespace RelHomeomorph

section API

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {R_X Q_X : X → X → Prop} {R_Y Q_Y : Y → Y → Prop} {R_Z Q_Z : Z → Z → Prop}

/-- `FunLike` instance coercing a `RelHomeomorph` to its underlying continuous map. -/
instance instFunLike : FunLike (RelHomeomorph X Y R_X Q_X R_Y Q_Y) X Y where
  coe e := e.toHomeomorph
  coe_injective | ⟨_, _, _⟩, ⟨_, _, _⟩, h => by congr; exact DFunLike.coe_injective h

/-- Extensionality of bundled relational homeomorphisms. -/
@[ext] theorem ext {e₁ e₂ : RelHomeomorph X Y R_X Q_X R_Y Q_Y} (h : ∀ x : X, e₁ x = e₂ x) :
    e₁ = e₂ := DFunLike.ext e₁ e₂ h
/-- Coercion of `e.toHomeomorph` agrees with `e`. -/
@[simp] lemma coe_toHomeomorph (e : RelHomeomorph X Y R_X Q_X R_Y Q_Y) :
    (e.toHomeomorph : X → Y) = e := by rfl
/-- First relational isomorphism equivalence `R_Y (e x) (e y) ↔ R_X x y`. -/
theorem map_rel₁_iff (e : RelHomeomorph X Y R_X Q_X R_Y Q_Y) {x y : X} :
    R_Y (e x) (e y) ↔ R_X x y := e.map_rel₁'.symm
/-- Second relational isomorphism equivalence `Q_Y (e x) (e y) ↔ Q_X x y`. -/
theorem map_rel₂_iff (e : RelHomeomorph X Y R_X Q_X R_Y Q_Y) {x y : X} :
    Q_Y (e x) (e y) ↔ Q_X x y := e.map_rel₂'.symm

/-- Every bundled `RelHomeomorph` satisfies `IsRelHomeomorph`. -/
theorem isRelHomeomorph (e : RelHomeomorph X Y R_X Q_X R_Y Q_Y) :
    IsRelHomeomorph R_X Q_X R_Y Q_Y e :=
  ⟨e.toHomeomorph.isHomeomorph, fun _ _ ↦ e.map_rel₁', fun _ _ ↦ e.map_rel₂'⟩

/-- Inverse of a relational homeomorphism. -/
@[expose] def symm (e : RelHomeomorph X Y R_X Q_X R_Y Q_Y) :
    RelHomeomorph Y X R_Y Q_Y R_X Q_X where
  toHomeomorph := e.toHomeomorph.symm
  map_rel₁' {x y} := by
    simpa only [Homeomorph.apply_symm_apply] using
      (e.map_rel₁' (x := e.toHomeomorph.symm x) (y := e.toHomeomorph.symm y)).symm
  map_rel₂' {x y} := by
    simpa only [Homeomorph.apply_symm_apply] using
      (e.map_rel₂' (x := e.toHomeomorph.symm x) (y := e.toHomeomorph.symm y)).symm

/-- Composition of relational homeomorphisms. -/
@[expose] def trans (e₁ : RelHomeomorph X Y R_X Q_X R_Y Q_Y)
    (e₂ : RelHomeomorph Y Z R_Y Q_Y R_Z Q_Z) :
    RelHomeomorph X Z R_X Q_X R_Z Q_Z :=
  ⟨e₁.toHomeomorph.trans e₂.toHomeomorph, e₁.map_rel₁'.trans e₂.map_rel₁',
    e₁.map_rel₂'.trans e₂.map_rel₂'⟩

end API

/-- Identity relational homeomorphism. -/
@[expose] def refl (X : Type*) [TopologicalSpace X] (R_X Q_X : X → X → Prop) :
    RelHomeomorph X X R_X Q_X R_X Q_X := ⟨Homeomorph.refl X, Iff.rfl, Iff.rfl⟩

/-- Pointwise evaluation of the identity relational homeomorphism `RelHomeomorph.refl`. -/
@[simp, grind =] lemma refl_apply (X : Type*) [TopologicalSpace X] (R_X Q_X : X → X → Prop)
    (x : X) : refl X R_X Q_X x = x := rfl

end RelHomeomorph

/-- Bundled relational homeomorphism between orthomodular frames/spaces preserving and reflecting
both `≤` and `OrthomodularFrame.ortho`. -/
abbrev OMSRelHomeomorph (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y]
    [OrthomodularFrame X] [OrthomodularFrame Y] :=
  RelHomeomorph X Y (· ≤ ·) OrthomodularFrame.ortho (· ≤ ·) OrthomodularFrame.ortho

/-! ### Algebraic realization of orthomodular spaces -/

section Realization

variable {X : Type*} [TopologicalSpace X] [OrthomodularSpace X]

/-- Algebraic realization map $f \colon \mathcal{X} \to \mathscr{S}_0(\mathscr{A}_0(\mathcal{X}))$
sending $x \in X$ to $f(x) = \{U \in \mathcal{CO}(\mathcal{X})^\dagger : x \in U\}$. -/
@[expose] def realizationMap (x : X) : FilterSpectrum (ClopenOrthoStable X) :=
  FilterSpectrum.ofSet {U : ClopenOrthoStable X | x ∈ U} trivial
    (fun {_ _} hxU hxV ↦ ⟨hxU, hxV⟩) (fun {_ _} hUV hxU ↦ hUV hxU)

/-- Membership characterization for `realizationMap`: `U ∈ realizationMap x ↔ x ∈ U`. -/
@[simp, grind =] lemma mem_realizationMap_iff {x : X} {U : ClopenOrthoStable X} :
    U ∈ realizationMap x ↔ x ∈ U := Iff.rfl

/-- `realizationMap` sends `⊤ : X` to the improper filter `⊤`. -/
@[simp] theorem realizationMap_top : realizationMap (⊤ : X) = ⊤ :=
  FilterSpectrum.ext fun U ↦ ⟨fun _ ↦ trivial, fun _ ↦ U.top_mem⟩

/-- `realizationMap` preserves and reflects the partial order. -/
@[simp] theorem realizationMap_le_iff {x y : X} : realizationMap x ≤ realizationMap y ↔ x ≤ y := by
  refine ⟨fun hle ↦ ?_, fun hxy U hxU ↦ U.isUpperSet hxy hxU⟩
  by_contra hnle
  rcases OrthomodularSpace.exists_clopenOrthoStable_of_not_le hnle with ⟨U, hU, hxU, hyU⟩
  have hmem : (⟨U, hU⟩ : ClopenOrthoStable X) ∈ realizationMap x := hxU
  exact hyU (hle hmem)

variable (X) in
/-- `realizationMap` is injective on any orthomodular space `X`. -/
theorem realizationMap_injective : Function.Injective (realizationMap (X := X)) :=
  fun _ _ h ↦ le_antisymm (realizationMap_le_iff.mp h.le) (realizationMap_le_iff.mp h.ge)

/-- `realizationMap x = ⊤` if and only if `x = ⊤`. -/
@[simp] theorem realizationMap_eq_top_iff {x : X} : realizationMap x = ⊤ ↔ x = ⊤ := by
  rw [← realizationMap_top (X := X)]; exact (realizationMap_injective X).eq_iff

variable (X) in
/-- `realizationMap` is surjective onto `FilterSpectrum (ClopenOrthoStable X)`. -/
theorem realizationMap_surjective : Function.Surjective (realizationMap (X := X)) := by
  intro z
  classical
  let F : ClopenOrthoStable X → Set X := fun U ↦ if U ∈ z then (U : Set X) else (U : Set X)ᶜ
  have hF_closed : ∀ U : ClopenOrthoStable X, IsClosed (F U) := fun U ↦ by
    dsimp only [F]; split_ifs; exacts [U.isClosed, U.isOpen.isClosed_compl]
  have hF_fip : ∀ u : Finset (ClopenOrthoStable X), (Set.univ ∩ ⋂ U ∈ u, F U).Nonempty := by
    intro u
    let uPos : Finset (ClopenOrthoStable X) := u.filter (· ∈ z)
    let W : ClopenOrthoStable X := uPos.inf id
    have hWz : W ∈ z :=
      (FilterSpectrum.finset_inf_mem_iff uPos id).mpr fun _ hU ↦ (Finset.mem_filter.mp hU).2
    have hW_coe : (W : Set X) = ⋂ U ∈ uPos, (U : Set X) := ClopenOrthoStable.coe_finset_inf uPos id
    rcases OrthomodularSpace.exists_mem_omegaSet_Ici_eq W.isClopenOrthoStable with ⟨x₀, _, hx₀W⟩
    have hx₀_in_W : x₀ ∈ (W : Set X) := hx₀W ▸ Set.mem_Ici.mpr le_rfl
    refine ⟨x₀, Set.mem_univ x₀, Set.mem_iInter₂.mpr fun U hUu ↦ ?_⟩
    dsimp only [F]; split_ifs with hUz
    · exact Set.mem_iInter₂.mp (hW_coe ▸ hx₀_in_W) U (Finset.mem_filter.mpr ⟨hUu, hUz⟩)
    · intro hx₀U
      have hWU : W ≤ U := by
        change (W : Set X) ⊆ (U : Set X); rw [hx₀W]; exact fun _ hy ↦ U.isUpperSet hy hx₀U
      exact hUz (FilterSpectrum.mem_of_le hWU hWz)
  rcases isCompact_univ.inter_iInter_nonempty F hF_closed hF_fip with ⟨x, _, hx⟩
  refine ⟨x, FilterSpectrum.ext fun U ↦ ?_⟩
  have hxU := Set.mem_iInter.mp hx U
  dsimp only [F] at hxU; rw [mem_realizationMap_iff]; split_ifs at hxU with hUz
  · exact ⟨fun _ ↦ hUz, fun _ ↦ hxU⟩
  · exact ⟨fun h ↦ False.elim (hxU h), fun h ↦ False.elim (hUz h)⟩

variable (X) in
/-- `realizationMap` is bijective on any orthomodular space `X`. -/
theorem realizationMap_bijective : Function.Bijective (realizationMap (X := X)) :=
  ⟨realizationMap_injective X, realizationMap_surjective X⟩

/-- Preimage of `repSet U` under `realizationMap` is `(U : Set X)`. -/
@[simp] lemma realizationMap_preimage_repSet (U : ClopenOrthoStable X) :
    realizationMap ⁻¹' repSet U = (U : Set X) := rfl
/-- Preimage of `(repSet U)ᶜ` under `realizationMap` is `(U : Set X)ᶜ`. -/
@[simp] lemma realizationMap_preimage_compl_repSet (U : ClopenOrthoStable X) :
    realizationMap ⁻¹' (repSet U)ᶜ = (U : Set X)ᶜ := rfl

variable (X) in
/-- `realizationMap` is continuous from `X` to `FilterSpectrum (ClopenOrthoStable X)`. -/
theorem continuous_realizationMap : Continuous (realizationMap (X := X)) := by
  refine continuous_generateFrom_iff.mpr ?_
  rintro S (⟨U, rfl⟩ | ⟨U, rfl⟩)
  · exact U.isOpen
  · exact U.isClosed.isOpen_compl

variable (X) in
/-- `realizationMap` is a homeomorphism from `X` onto `FilterSpectrum (ClopenOrthoStable X)`. -/
theorem isHomeomorph_realizationMap : IsHomeomorph (realizationMap (X := X)) :=
  isHomeomorph_of_continuous_bijective (continuous_realizationMap X) (realizationMap_bijective X)

variable (X) in
/-- Bundled homeomorphism $f \colon \mathcal{X} \xrightarrow{\sim}
\mathscr{S}_0(\mathscr{A}_0(\mathcal{X}))$ induced by `realizationMap`. -/
@[expose] noncomputable def realizationHomeomorph : X ≃ₜ FilterSpectrum (ClopenOrthoStable X) :=
  homeomorphOfContinuousBijective (continuous_realizationMap X) (realizationMap_bijective X)
/-- Evaluation of `realizationHomeomorph X` agrees with `realizationMap`. -/
@[simp] lemma realizationHomeomorph_apply (x : X) : realizationHomeomorph X x = realizationMap x :=
  by rfl

/-- `realizationMap` preserves and reflects the orthogonality relation. -/
theorem realizationMap_ortho_iff {x y : X} :
    OrthomodularFrame.ortho (realizationMap x) (realizationMap y) ↔
      OrthomodularFrame.ortho x y := by
  rw [filterSpectrum_ortho_iff, filterOrtho_iff]
  refine ⟨?_, fun hxy ↦ ?_⟩
  · rintro ⟨U, hxU, hyUc⟩
    exact OrthomodularFrame.ortho_symm ((ClopenOrthoStable.mem_compl_iff.mp hyUc) x hxU)
  · rcases OrthomodularSpace.exists_clopenOrthoStable_of_ortho hxy with ⟨U, hU, hxU, hyUc⟩
    exact ⟨⟨U, hU⟩, hxU, mem_orthoCompl_iff.mp hyUc⟩

/-- A point `x : X` maps to a principal filter under `realizationMap` iff `Set.Ici x` is clopen and
`⊥`-stable. -/
theorem realizationMap_mem_principalFilters_iff {x : X} :
    realizationMap x ∈ principalFilters (ClopenOrthoStable X) ↔
      IsClopenOrthoStable (Set.Ici x) := by
  constructor
  · rintro ⟨U, hU⟩
    have hU_eq : (U : Set X) = Set.Ici x := by
      ext y; refine ⟨fun hyU ↦ ?_, fun hxy ↦ ?_⟩
      · by_contra hnxy
        rcases OrthomodularSpace.exists_clopenOrthoStable_of_not_le hnxy with ⟨V, hV, hxV, hyV⟩
        have hVx : (⟨V, hV⟩ : ClopenOrthoStable X) ∈ realizationMap x := hxV
        rw [← hU, FilterSpectrum.mem_principal] at hVx
        exact hyV (hVx hyU)
      · have hmem : U ∈ FilterSpectrum.principal U := FilterSpectrum.mem_principal.mpr le_rfl
        rw [hU, mem_realizationMap_iff] at hmem
        exact U.isUpperSet hxy hmem
    exact hU_eq ▸ U.isClopenOrthoStable
  · intro hx
    refine ⟨⟨Set.Ici x, hx⟩, FilterSpectrum.ext fun V ↦ ?_⟩
    rw [FilterSpectrum.mem_principal, mem_realizationMap_iff, ClopenOrthoStable.le_def]
    exact ⟨fun hUV ↦ hUV (Set.mem_Ici.mpr le_rfl), fun hxV _ hxy ↦ V.isUpperSet hxy hxV⟩

/-- Every `x : X` whose image `realizationMap x` is a principal filter belongs to `omegaSet`. -/
theorem mem_omegaSet_of_realizationMap_mem_principalFilters {x : X}
    (hx : realizationMap x ∈ principalFilters (ClopenOrthoStable X)) :
    x ∈ OrthomodularFrame.omegaSet := by
  rcases OrthomodularSpace.exists_mem_omegaSet_Ici_eq
    (realizationMap_mem_principalFilters_iff.mp hx) with ⟨z, hz, hz_eq⟩
  have h1 : x ∈ Set.Ici z := hz_eq ▸ Set.mem_Ici.mpr le_rfl
  have h2 : z ∈ Set.Ici x := hz_eq.symm ▸ Set.mem_Ici.mpr le_rfl
  exact le_antisymm h1 h2 ▸ hz

variable (X) in
/-- Bundled relational homeomorphism $f \colon \mathcal{X} \xrightarrow{\sim}
\mathscr{S}_0(\mathscr{A}_0(\mathcal{X}))$ realizing any orthomodular space as the filter spectrum
of its dual orthomodular lattice. -/
@[expose] noncomputable def realizationRelHomeomorph :
    OMSRelHomeomorph X (FilterSpectrum (ClopenOrthoStable X)) where
  toHomeomorph := realizationHomeomorph X
  map_rel₁' := realizationMap_le_iff.symm
  map_rel₂' := realizationMap_ortho_iff.symm
/-- Evaluation of `realizationRelHomeomorph X` agrees with `realizationMap`. -/
@[simp] lemma realizationRelHomeomorph_apply (x : X) :
    realizationRelHomeomorph X x = realizationMap x := by rfl

variable (X) in
/-- `realizationMap` satisfies `IsRelHomeomorph` with respect to `≤` and `OrthomodularFrame.ortho`.
-/
theorem isRelHomeomorph_realizationMap :
    IsRelHomeomorph (· ≤ ·) OrthomodularFrame.ortho (· ≤ ·) OrthomodularFrame.ortho
      (realizationMap (X := X)) := (realizationRelHomeomorph X).isRelHomeomorph

variable (X) in
/-- Algebraic realization theorem for orthomodular spaces: for every orthomodular space `X`, there
exists a relational homeomorphism `X → FilterSpectrum (ClopenOrthoStable X)`. -/
theorem exists_realization_relHomeomorph :
    ∃ f : X → FilterSpectrum (ClopenOrthoStable X),
      IsRelHomeomorph (· ≤ ·) OrthomodularFrame.ortho (· ≤ ·) OrthomodularFrame.ortho f :=
  ⟨realizationMap, isRelHomeomorph_realizationMap X⟩

end Realization

/-- The topology of any orthomodular space `X` is generated by its clopen `⊥`-stable subsets and
their complements. -/
theorem orthomodularSpace_topology_eq_generateFrom_clopenOrthoStable (X : Type*)
    [t : TopologicalSpace X] [OrthomodularSpace X] :
    t = TopologicalSpace.generateFrom
      (clopenOrthoStableSets X ∪ Set.compl '' clopenOrthoStableSets X) := by
  have hind : t = TopologicalSpace.induced (realizationMap (X := X))
      (TopologicalSpace.generateFrom (spectrumSubbasis (ClopenOrthoStable X))) :=
    (realizationHomeomorph X).isInducing.eq_induced
  refine hind.trans ?_
  rw [induced_generateFrom_eq]
  congr 1
  ext S
  simp only [Set.mem_image, spectrumSubbasis_def, Set.mem_union, Set.mem_range,
    mem_clopenOrthoStableSets_iff]
  constructor
  · rintro ⟨_, ⟨U, rfl⟩ | ⟨U, rfl⟩, rfl⟩
    · exact Or.inl U.isClopenOrthoStable
    · exact Or.inr ⟨(U : Set X), U.isClopenOrthoStable, rfl⟩
  · rintro (hS | ⟨U, hU, rfl⟩)
    · exact ⟨repSet (⟨S, hS⟩ : ClopenOrthoStable X), Or.inl ⟨⟨S, hS⟩, rfl⟩, rfl⟩
    · exact ⟨(repSet (⟨U, hU⟩ : ClopenOrthoStable X))ᶜ, Or.inr ⟨⟨U, hU⟩, rfl⟩, rfl⟩

/-! ### Concrete non-vacuity instantiations -/

/-- Non-vacuous finite non-distributive orthomodular space on the filter spectrum of the six-element
Chinese-lantern lattice `LatticeOML6`, together with its representation isomorphism and realization
relational homeomorphism. -/
theorem latticeOML6_spectrum_representation_and_realization :
    Nonempty (OrthomodularSpace (FilterSpectrum LatticeOML6)) ∧
      principalFilters LatticeOML6 = Set.univ ∧
      Nonempty (LatticeOML6 ≃o ClopenOrthoStable (FilterSpectrum LatticeOML6)) ∧
      Nonempty (OMSRelHomeomorph (FilterSpectrum LatticeOML6)
        (FilterSpectrum (ClopenOrthoStable (FilterSpectrum LatticeOML6)))) :=
  ⟨⟨inferInstance⟩, principalFilters_eq_univ_of_finite LatticeOML6,
   ⟨repOrderIso LatticeOML6⟩, ⟨realizationRelHomeomorph (FilterSpectrum LatticeOML6)⟩⟩

/-- Non-vacuous infinite-dimensional non-distributive orthomodular space on the filter spectrum of
the projection lattice `ClosedSubmodule ℂ (lp (fun _ : ℕ ↦ ℂ) 2)` of $\ell^2(\mathbb{N},
\mathbb{C})$, together with its representation isomorphism and realization relational homeomorphism.
-/
theorem hilbertLp_spectrum_representation_and_realization :
    Nonempty (OrthomodularSpace (FilterSpectrum (ClosedSubmodule ℂ (lp (fun _ : ℕ ↦ ℂ) 2)))) ∧
      Nonempty (ClosedSubmodule ℂ (lp (fun _ : ℕ ↦ ℂ) 2) ≃o
        ClopenOrthoStable (FilterSpectrum (ClosedSubmodule ℂ (lp (fun _ : ℕ ↦ ℂ) 2)))) ∧
      Nonempty (OMSRelHomeomorph
        (FilterSpectrum (ClosedSubmodule ℂ (lp (fun _ : ℕ ↦ ℂ) 2)))
        (FilterSpectrum (ClopenOrthoStable
          (FilterSpectrum (ClosedSubmodule ℂ (lp (fun _ : ℕ ↦ ℂ) 2)))))) :=
  ⟨⟨inferInstance⟩, ⟨repOrderIso (ClosedSubmodule ℂ (lp (fun _ : ℕ ↦ ℂ) 2))⟩,
   ⟨realizationRelHomeomorph (FilterSpectrum (ClosedSubmodule ℂ (lp (fun _ : ℕ ↦ ℂ) 2)))⟩⟩

end Papers.arxiv_2208_07430
