module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guojun Wu, Luoshan Xu, "Representations of
   Domains via CF-approximation Spaces", arXiv:2211.17099, https://arxiv.org/abs/2211.17099,
   DOI: https://doi.org/10.46298/entics.10420. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_17099.AbstractBases
public import Papers.arxiv_2211_17099.ApproximationSpaces

/-!
# CF-Approximation Spaces, CF-Closed Sets, and Representation of Continuous Domains

This module formalizes Section 3 (*CF-approximation Spaces and CF-closed Sets*) of Wu and Xu,
*Representations of Domains via CF-approximation Spaces* (`arXiv:2211.17099v2`), proved under
standard Lean axioms.

## Main declarations

- `IsCFApproxSpace`, `CFApproxSpace`, `gaUpperApprox_subset_of_subset_gaUpperApprox`:
  CF-approximation spaces, unbundled/bundled bridges, and transitive upper-approximation closure.
- `IsCFClosed`, `cfClosedSets`, `CFClosed`, `CFClosed.orderIsoSubtype`: CF-closed subsets of a
  CF-approximation space and their inclusion-ordered poset $\mathfrak{C}(U, R, \mathcal{F})$.
- `isCFClosed_empty_iff_empty_mem`, `CFApproxSpace.toAbstractBasisOfSingletons`,
  `CFClosed.orderIsoRoundIdealOfSingletons`, `AbstractBasis.toCFApproxSpace`,
  `AbstractBasis.cfClosedOrderIsoRoundIdeal`: empty-set criterion and bidirectional equivalence
  between singleton-family CF-approximation spaces and abstract bases with round ideals.
- `example35CFApproxSpace`, `cfClosedSets_example35CFApproxSpace`,
  `instNontrivialCFClosedExample35`, `not_isFullyTransitive_example35Rel`: benchmark on `ℕ`
  separating CF-approximation spaces from abstract bases.
- `IsCFClosed.isRelClosed`, `upperApproxCFClosed`, `isCFClosed_iUnion_of_directed`,
  `CFClosed.instIsDirectedComplete`, `CFClosed.isLUB_of_directedOn`, `isCFClosed_tfae`,
  `CFClosed.approxSet`: $R$-closedness, directed completeness, and four-way characterization of
  CF-closed sets.
- `CFClosed.wayBelow_iff`, `wayBelow_upperApproxCFClosed_of_subset`,
  `wayBelow_self_upperApproxCFClosed_iff`, `cfBasisSet`, `upperApproxFamilySet`,
  `cfBasisSetOrderIsoUpperApproxFamily`, `isDomainBasis_cfBasisSet`,
  `CFClosed.instIsContinuousPreorder`, `CFClosed.isContinuousDomain`: way-below relation, canonical
  basis, and continuous domain structure of `CFClosed S`.
- `toppedFiniteSubsets`, `domainCFApproxSpace`, `cfClosedSets_domainCFApproxSpace`,
  `upperApproxFamilySet_domainCFApproxSpace`, `domainOrderIsoCFClosed`,
  `domainOrderIsoUpperApproxFamily`, `isContinuousDomain_iff_exists_cfApproxSpace`: canonical
  CF-approximation space of a continuous domain and the representation theorem.

## Source correspondence

Cites `Wu-Xu-repDomain-final.tex`, Section 3 (lines 396–516):

- `\label{dn-cf-ga}` (Definition 3.1, line 403): `IsCFApproxSpace`, `isCFApproxSpace_def`,
  `isCFApproxSpace_iff`, `CFApproxSpace`, `CFApproxSpace.toGASpace`,
  `CFApproxSpace.isCFApproxSpace`, `IsCFApproxSpace.toCFApproxSpace`.
- `\label{lm2-tr-up}` (Lemma 3.2, line 405): `gaUpperApprox_subset_of_subset_gaUpperApprox`,
  `CFApproxSpace.gaUpperApprox_subset_of_subset`.
- `\label{dn-cf-cl}` (Definition 3.3, line 411): `IsCFClosed`, `isCFClosed_def`, `isCFClosed_iff`,
  `cfClosedSets`, `cfClosedSets_def`, `mem_cfClosedSets_iff`, `CFClosed`, `CFClosed.le_iff_subset`,
  `CFClosed.coe_mk`, `CFClosed.mem_mk`, `CFClosed.orderIsoSubtype`.
- Remark 3.4 (line 413): `empty_mem_family_of_isCFClosed_empty`, `isCFClosed_empty_iff_empty_mem`,
  `CFApproxSpace.isFullyTransitive_of_singletons`, `CFApproxSpace.toAbstractBasisOfSingletons`,
  `isCFClosed_iff_isRoundIdeal_of_singletons`, `CFClosed.orderIsoRoundIdealOfSingletons`,
  `AbstractBasis.toCFApproxSpace`, `isCFClosed_toCFApproxSpace_iff`,
  `AbstractBasis.cfClosedOrderIsoRoundIdeal`.
- Example 3.5 (line 419): `example35Rel`, `example35Family`, `example35CFApproxSpace`,
  `cfClosedSets_example35CFApproxSpace`, `instNontrivialCFClosedExample35`, `example35Rel_one_four`,
  `example35Rel_two_four`, `not_exists_example35Rel_interp`, `not_isFullyTransitive_example35Rel`.
- `\label{pn1-cf-clo}` (Proposition 3.6, line 424): `IsCFClosed.gaUpperApprox_self_subset`,
  `IsCFClosed.isRelClosed`, `CFClosed.isRelClosed`.
- `\label{pn2-cf-clo}` (Proposition 3.7, line 429): `CFApproxSpace.isCFClosed_gaUpperApprox`,
  `upperApproxCFClosed`, `coe_upperApproxCFClosed`, `mem_upperApproxCFClosed_iff`,
  `IsCFClosed.gaUpperApprox_subset`, `CFClosed.gaUpperApprox_subset`,
  `isCFClosed_sUnion_of_directedOn`, `isCFClosed_iUnion_of_directed`,
  `CFClosed.instIsDirectedComplete`, `CFClosed.isLUB_of_directedOn`,
  `CFClosed.coe_eq_biUnion_of_isLUB_of_directedOn`, `CFClosed.mem_iff_exists_mem_of_isLUB`.
- `\label{pn3-cf-cl}` (Proposition 3.8, line 445): `isCFClosed_tfae`,
  `isCFClosed_iff_directedOn_sUnion`, `isCFClosed_iff_exists_directed_iUnion`,
  `isCFClosed_iff_forall_finite_subset`, `CFClosed.approxSet`, `CFClosed.mem_approxSet_iff`,
  `CFClosed.nonempty_approxSet`, `CFClosed.directedOn_approxSet`,
  `CFClosed.sUnion_coe_approxSet`, `CFClosed.isLUB_approxSet`.
- `\label{tm-cfga-way}` (Theorem 3.9, line 471) and `\label{cy-cfga-way}` (Corollary 3.10,
  line 479): `CFClosed.wayBelow_iff`, `wayBelow_upperApproxCFClosed_of_subset`,
  `wayBelow_self_upperApproxCFClosed_iff`, `isCompactElement_upperApproxCFClosed_iff`.
- `\label{tm-CF-CDO}` (Theorem 3.11, line 488): `cfBasisSet`, `cfBasisSet_def`,
  `mem_cfBasisSet_iff`, `upperApproxFamilySet`, `upperApproxFamilySet_def`,
  `mem_upperApproxFamilySet_iff`, `cfBasisSetOrderIsoUpperApproxFamily`,
  `isDomainBasis_cfBasisSet`, `CFClosed.instIsContinuousPreorder`, `CFClosed.isContinuousDomain`.
- `\label{tm-CDO-CFGA}` (Theorem 3.12, line 497), `\label{tm-CDO-CFCLO}` (Theorem 3.13, line 503),
  and `\label{tm-rep}` (Theorem 3.14, line 508): `toppedFiniteSubsets`, `toppedFiniteSubsets_def`,
  `mem_toppedFiniteSubsets_iff`, `singleton_mem_toppedFiniteSubsets`,
  `gaUpperApprox_wayBelow_eq_wayBelowLower_of_isGreatest`, `wayBelowLower_subset_iff`,
  `isCFApproxSpace_wayBelow_toppedFiniteSubsets`, `domainCFApproxSpace`,
  `upperApproxFamilySet_domainCFApproxSpace`, `cfClosedSets_domainCFApproxSpace`,
  `domainOrderIsoCFClosed`, `domainOrderIsoUpperApproxFamily`,
  `isContinuousDomain_of_orderIso_cfClosed`, `isContinuousDomain_iff_exists_cfApproxSpace`.
-/

@[expose] public section

universe u v

open Set

namespace Papers.arxiv_2211_17099

/-! ### CF-Approximation Spaces and Transitive Upper Approximations -/

/-- Unbundled predicate asserting that `(U, R, ℱ)` is a *CF-approximation space*: `R` is
transitive, every member of `ℱ` is finite, and every finite subset `K ⊆ gaUpperApprox R F` with
`F ∈ ℱ` admits `G ∈ ℱ` interpolating `K ⊆ gaUpperApprox R G` and `G ⊆ gaUpperApprox R F`. -/
def IsCFApproxSpace {U : Type*} (R : U → U → Prop) (ℱ : Set (Set U)) : Prop :=
  Transitive R ∧ (∀ ⦃F : Set U⦄, F ∈ ℱ → F.Finite) ∧
    ∀ ⦃F : Set U⦄, F ∈ ℱ → ∀ ⦃K : Set U⦄, K.Finite → K ⊆ gaUpperApprox R F →
      ∃ G ∈ ℱ, K ⊆ gaUpperApprox R G ∧ G ⊆ gaUpperApprox R F
/-- Unfolding equation for `IsCFApproxSpace`. -/
theorem isCFApproxSpace_def {U : Type*} (R : U → U → Prop) (ℱ : Set (Set U)) :
    IsCFApproxSpace R ℱ = (Transitive R ∧ (∀ ⦃F : Set U⦄, F ∈ ℱ → F.Finite) ∧
      ∀ ⦃F : Set U⦄, F ∈ ℱ → ∀ ⦃K : Set U⦄, K.Finite → K ⊆ gaUpperApprox R F →
        ∃ G ∈ ℱ, K ⊆ gaUpperApprox R G ∧ G ⊆ gaUpperApprox R F) := rfl
/-- Characterization of `IsCFApproxSpace`. -/
@[grind =] theorem isCFApproxSpace_iff {U : Type*} {R : U → U → Prop} {ℱ : Set (Set U)} :
    IsCFApproxSpace R ℱ ↔ Transitive R ∧ (∀ ⦃F : Set U⦄, F ∈ ℱ → F.Finite) ∧
      ∀ ⦃F : Set U⦄, F ∈ ℱ → ∀ ⦃K : Set U⦄, K.Finite → K ⊆ gaUpperApprox R F →
        ∃ G ∈ ℱ, K ⊆ gaUpperApprox R G ∧ G ⊆ gaUpperApprox R F := Iff.rfl

/-- A *CF-approximation space* (*generalized approximation space with consistent family of finite
subsets*) on a universe `U` consists of a transitive binary relation `rel` on `U` and a family
`family` of finite subsets of `U` satisfying finite upper-approximation interpolation. -/
@[ext]
structure CFApproxSpace (U : Type u) where
  /-- The underlying transitive binary relation $R$ on `U`. -/
  rel : U → U → Prop
  /-- The coordinating family $\mathcal{F}$ of finite subsets of `U`. -/
  family : Set (Set U)
  /-- Proof that `rel` is transitive. -/
  trans_rel : Transitive rel
  /-- Every set in `family` is finite. -/
  finite_mem : ∀ ⦃F : Set U⦄, F ∈ family → F.Finite
  /-- Finite subsets of `gaUpperApprox rel F` (`F ∈ family`) interpolate through `G ∈ family`. -/
  consistent_interp :
    ∀ ⦃F : Set U⦄, F ∈ family → ∀ ⦃K : Set U⦄, K.Finite → K ⊆ gaUpperApprox rel F →
      ∃ G ∈ family, K ⊆ gaUpperApprox rel G ∧ G ⊆ gaUpperApprox rel F

/-- Forgetful projection from a `CFApproxSpace` to its underlying `GASpace`. -/
def CFApproxSpace.toGASpace {U : Type u} (S : CFApproxSpace U) : GASpace U := ⟨S.rel⟩
/-- Every bundled `CFApproxSpace` satisfies `IsCFApproxSpace`. -/
theorem CFApproxSpace.isCFApproxSpace {U : Type u} (S : CFApproxSpace U) :
    IsCFApproxSpace S.rel S.family := ⟨S.trans_rel, S.finite_mem, S.consistent_interp⟩
/-- Bundle an unbundled `IsCFApproxSpace` witness into a `CFApproxSpace`. -/
def IsCFApproxSpace.toCFApproxSpace {U : Type u} {R : U → U → Prop} {ℱ : Set (Set U)}
    (h : IsCFApproxSpace R ℱ) : CFApproxSpace U where
  rel := R
  family := ℱ
  trans_rel := by exact h.1
  finite_mem := by exact h.2.1
  consistent_interp := by exact h.2.2

/-- If `R` is transitive and `B ⊆ gaUpperApprox R A`, then
`gaUpperApprox R B ⊆ gaUpperApprox R A`. -/
theorem gaUpperApprox_subset_of_subset_gaUpperApprox {U : Type*} {R : U → U → Prop} {A B : Set U}
    (hR : Transitive R) (hBA : B ⊆ gaUpperApprox R A) :
    gaUpperApprox R B ⊆ gaUpperApprox R A :=
  (gaUpperApprox_mono R hBA).trans (transitive_iff_gaUpperApprox_idem_subset.mp hR A)
/-- In any CF-approximation space `S`, `B ⊆ gaUpperApprox S.rel A` implies
`gaUpperApprox S.rel B ⊆ gaUpperApprox S.rel A`. -/
theorem CFApproxSpace.gaUpperApprox_subset_of_subset {U : Type u} (S : CFApproxSpace U)
    {A B : Set U} (hBA : B ⊆ gaUpperApprox S.rel A) :
    gaUpperApprox S.rel B ⊆ gaUpperApprox S.rel A :=
  gaUpperApprox_subset_of_subset_gaUpperApprox S.trans_rel hBA

/-! ### CF-Closed Sets and Their Inclusion Poset -/

/-- A subset `E` of `U` is *CF-closed* in a CF-approximation space `S` if every finite subset
`K ⊆ E` admits `F ∈ S.family` with `K ⊆ gaUpperApprox S.rel F`, `gaUpperApprox S.rel F ⊆ E`, and
`F ⊆ E`. -/
def IsCFClosed {U : Type*} (S : CFApproxSpace U) (E : Set U) : Prop :=
  ∀ ⦃K : Set U⦄, K.Finite → K ⊆ E →
    ∃ F ∈ S.family, K ⊆ gaUpperApprox S.rel F ∧ gaUpperApprox S.rel F ⊆ E ∧ F ⊆ E
/-- Unfolding equation for `IsCFClosed`. -/
theorem isCFClosed_def {U : Type*} (S : CFApproxSpace U) (E : Set U) :
    IsCFClosed S E = (∀ ⦃K : Set U⦄, K.Finite → K ⊆ E →
      ∃ F ∈ S.family, K ⊆ gaUpperApprox S.rel F ∧ gaUpperApprox S.rel F ⊆ E ∧ F ⊆ E) := rfl
/-- Characterization of `IsCFClosed`. -/
@[grind =] theorem isCFClosed_iff {U : Type*} {S : CFApproxSpace U} {E : Set U} :
    IsCFClosed S E ↔ ∀ ⦃K : Set U⦄, K.Finite → K ⊆ E →
      ∃ F ∈ S.family, K ⊆ gaUpperApprox S.rel F ∧ gaUpperApprox S.rel F ⊆ E ∧ F ⊆ E := Iff.rfl

/-- The collection $\mathfrak{C}(U, R, \mathcal{F})$ of all CF-closed subsets of `S`. -/
def cfClosedSets {U : Type*} (S : CFApproxSpace U) : Set (Set U) := {E : Set U | IsCFClosed S E}
/-- Unfolding equation for `cfClosedSets`. -/
theorem cfClosedSets_def {U : Type*} (S : CFApproxSpace U) :
    cfClosedSets S = {E : Set U | IsCFClosed S E} := rfl
/-- Membership in `cfClosedSets S`. -/
@[simp, grind =] theorem mem_cfClosedSets_iff {U : Type*} {S : CFApproxSpace U} {E : Set U} :
    E ∈ cfClosedSets S ↔ IsCFClosed S E := Iff.rfl

/-- Bundled type of *CF-closed sets* of a CF-approximation space `S`, ordered by inclusion. -/
@[ext]
structure CFClosed {U : Type u} (S : CFApproxSpace U) where
  /-- The underlying subset of `U`. -/
  carrier : Set U
  /-- Proof that `carrier` is CF-closed in `S`. -/
  isCFClosed : IsCFClosed S carrier

namespace CFClosed
variable {U : Type u} {S : CFApproxSpace U}

/-- `SetLike` instance viewing `CFClosed S` as subsets of `U`. -/
instance instSetLike : SetLike (CFClosed S) U where
  coe := CFClosed.carrier
  coe_injective _ _ h := by exact CFClosed.ext h

/-- Partial order on `CFClosed S` given by set-theoretic inclusion. -/
instance instPartialOrder : PartialOrder (CFClosed S) :=
  PartialOrder.lift (SetLike.coe : CFClosed S → Set U) SetLike.coe_injective

/-- The order on `CFClosed S` is set-theoretic inclusion. -/
@[simp, grind =] theorem le_iff_subset {E₁ E₂ : CFClosed S} : E₁ ≤ E₂ ↔ (E₁ : Set U) ⊆ E₂ := Iff.rfl
/-- Coercion of a constructed `CFClosed` set. -/
@[simp] theorem coe_mk (s : Set U) (hs : IsCFClosed S s) :
    ((⟨s, hs⟩ : CFClosed S) : Set U) = s := rfl
/-- Membership in a constructed `CFClosed` set. -/
@[simp, grind =] theorem mem_mk {s : Set U} {hs : IsCFClosed S s} {x : U} :
    x ∈ (⟨s, hs⟩ : CFClosed S) ↔ x ∈ s := Iff.rfl

/-- Canonical order isomorphism between `CFClosed S` and the subtype `↥(cfClosedSets S)`. -/
def orderIsoSubtype (S : CFApproxSpace U) : CFClosed S ≃o ↥(cfClosedSets S) where
  toFun E := ⟨(E : Set U), E.isCFClosed⟩
  invFun E := ⟨E.1, E.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl
/-- Underlying set of `orderIsoSubtype S E`. -/
@[simp] theorem coe_orderIsoSubtype_apply (S : CFApproxSpace U) (E : CFClosed S) :
    ((orderIsoSubtype S E : ↥(cfClosedSets S)) : Set U) = (E : Set U) := rfl
/-- Underlying set of `(orderIsoSubtype S).symm E`. -/
@[simp] theorem coe_orderIsoSubtype_symm_apply (S : CFApproxSpace U) (E : ↥(cfClosedSets S)) :
    (((orderIsoSubtype S).symm E : CFClosed S) : Set U) = (E : Set U) := rfl

end CFClosed

/-! ### Empty CF-Closed Set and Equivalence with Abstract Bases on Singletons -/

/-- If `∅` is CF-closed in `S`, then `∅ ∈ S.family`. -/
theorem empty_mem_family_of_isCFClosed_empty {U : Type*} {S : CFApproxSpace U}
    (h : IsCFClosed S ∅) : ∅ ∈ S.family := by
  obtain ⟨F, hF, _, _, hFempty⟩ := isCFClosed_iff.mp h finite_empty Subset.rfl
  rwa [subset_empty_iff.mp hFempty] at hF

/-- The empty set is CF-closed in `S` if and only if `∅ ∈ S.family`. -/
theorem isCFClosed_empty_iff_empty_mem {U : Type*} {S : CFApproxSpace U} :
    IsCFClosed S ∅ ↔ ∅ ∈ S.family :=
  ⟨empty_mem_family_of_isCFClosed_empty, fun hempty ↦ isCFClosed_iff.mpr fun _ _ hKempty ↦
    ⟨∅, hempty, hKempty.trans (empty_subset _), by simp, Subset.rfl⟩⟩

/-- If `S.family` consists precisely of all singletons `{x}` (`x : U`), then `S.rel` is fully
transitive. -/
theorem CFApproxSpace.isFullyTransitive_of_singletons {U : Type u} (S : CFApproxSpace U)
    (hS : S.family = Set.range (fun x : U ↦ ({x} : Set U))) : IsFullyTransitive S.rel := by
  rw [isFullyTransitive_iff]
  refine ⟨S.trans_rel, fun K z hK hKz ↦ ?_⟩
  have hKsub : K ⊆ gaUpperApprox S.rel {z} := fun t ht ↦ by
    rw [gaUpperApprox_singleton, mem_relPred_iff]; exact hKz t ht
  obtain ⟨G, hG, hKG, hGz⟩ := S.consistent_interp (hS ▸ mem_range_self z) hK hKsub
  obtain ⟨y, rfl⟩ : ∃ y : U, ({y} : Set U) = G := by rwa [hS, mem_range] at hG
  have hyz := hGz (mem_singleton y)
  rw [gaUpperApprox_singleton, mem_relPred_iff] at hyz
  refine ⟨y, hyz, fun t ht ↦ ?_⟩
  have hty := hKG ht; rwa [gaUpperApprox_singleton, mem_relPred_iff] at hty

/-- When `S.family` consists of all singletons in `U`, `(U, S.rel)` forms an `AbstractBasis`. -/
def CFApproxSpace.toAbstractBasisOfSingletons {U : Type u} (S : CFApproxSpace U)
    (hS : S.family = Set.range (fun x : U ↦ ({x} : Set U))) : AbstractBasis U where
  rel := S.rel
  isFullyTransitive := by exact S.isFullyTransitive_of_singletons hS

private lemma exists_mem_rel_all_of_isRoundIdeal {U : Type*} {A : AbstractBasis U} {I K : Set U}
    (hI : IsRoundIdeal A I) (hK : K.Finite) (hKI : K ⊆ I) :
    ∃ z ∈ I, ∀ x ∈ K, A.rel x z := by
  obtain ⟨hne, _, hdir⟩ := isRoundIdeal_iff.mp hI
  refine Set.Finite.induction_on (motive := fun s _ ↦ s ⊆ I → ∃ z ∈ I, ∀ x ∈ s, A.rel x z)
    K hK (fun _ ↦ let ⟨w, hw⟩ := hne; ⟨w, hw, fun _ hx ↦ False.elim hx⟩)
    (fun {a s} _ _ ih hsI ↦ ?_) hKI
  obtain ⟨z₁, hz₁I, hsz₁⟩ := ih ((subset_insert a s).trans hsI)
  obtain ⟨z, hzI, haz, hz₁z⟩ := hdir (hsI (mem_insert a s)) hz₁I
  exact ⟨z, hzI, fun x hx ↦ (mem_insert_iff.mp hx).elim
    (fun hxa ↦ hxa ▸ haz) (fun hxs ↦ A.trans (hsz₁ x hxs) hz₁z)⟩

/-- When `S.family` is the family of all singletons in `U`, CF-closed subsets of `S` coincide
with round ideals of `S.toAbstractBasisOfSingletons hS`. -/
theorem isCFClosed_iff_isRoundIdeal_of_singletons {U : Type u} (S : CFApproxSpace U)
    (hS : S.family = Set.range (fun x : U ↦ ({x} : Set U))) {E : Set U} :
    IsCFClosed S E ↔ IsRoundIdeal (S.toAbstractBasisOfSingletons hS) E := by
  rw [isCFClosed_iff, isRoundIdeal_iff]
  constructor
  · intro hE
    refine ⟨?_, fun x y hy hxy ↦ ?_, fun x y hx hy ↦ ?_⟩
    · obtain ⟨F, hF, _, _, hFE⟩ := hE finite_empty (empty_subset E)
      obtain ⟨z, rfl⟩ : ∃ z : U, ({z} : Set U) = F := by rwa [hS, mem_range] at hF
      exact ⟨z, hFE (mem_singleton z)⟩
    · obtain ⟨F, hF, hyF, hFE, _⟩ := hE (finite_singleton y) (singleton_subset_iff.mpr hy)
      obtain ⟨z, rfl⟩ : ∃ z : U, ({z} : Set U) = F := by rwa [hS, mem_range] at hF
      have hyz := hyF (mem_singleton y)
      rw [gaUpperApprox_singleton, mem_relPred_iff] at hyz
      refine hFE ?_
      rw [gaUpperApprox_singleton, mem_relPred_iff]; exact S.trans_rel hxy hyz
    · obtain ⟨F, hF, hxyF, _, hFE⟩ := hE ((finite_singleton y).insert x)
        (insert_subset hx (singleton_subset_iff.mpr hy))
      obtain ⟨z, rfl⟩ : ∃ z : U, ({z} : Set U) = F := by rwa [hS, mem_range] at hF
      have hxz := hxyF (mem_insert x {y})
      have hyz := hxyF (mem_insert_of_mem x (mem_singleton y))
      rw [gaUpperApprox_singleton, mem_relPred_iff] at hxz hyz
      exact ⟨z, hFE (mem_singleton z), hxz, hyz⟩
  · intro hRI K hK hKE
    obtain ⟨z, hzE, hKz⟩ :=
      exists_mem_rel_all_of_isRoundIdeal (isRoundIdeal_iff.mpr hRI) hK hKE
    refine ⟨{z}, hS ▸ mem_range_self z, fun x hxK ↦ ?_, fun x hx ↦ ?_,
      singleton_subset_iff.mpr hzE⟩
    · rw [gaUpperApprox_singleton, mem_relPred_iff]; exact hKz x hxK
    · rw [gaUpperApprox_singleton, mem_relPred_iff] at hx; exact hRI.2.1 hzE hx

/-- Canonical order isomorphism between `CFClosed S` and `RoundIdeal` when `S.family` is the
collection of all singletons. -/
def CFClosed.orderIsoRoundIdealOfSingletons {U : Type u} (S : CFApproxSpace U)
    (hS : S.family = Set.range (fun x : U ↦ ({x} : Set U))) :
    CFClosed S ≃o RoundIdeal (S.toAbstractBasisOfSingletons hS) where
  toFun E := ⟨(E : Set U), by
    exact (isCFClosed_iff_isRoundIdeal_of_singletons S hS).mp E.isCFClosed⟩
  invFun I := ⟨(I : Set U), by
    exact (isCFClosed_iff_isRoundIdeal_of_singletons S hS).mpr I.isRoundIdeal⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

/-- Every abstract basis `(U, ≺)` canonically induces a CF-approximation space on `U` whose family
is the set of all singletons `{x}` (`x : U`). -/
def AbstractBasis.toCFApproxSpace {U : Type u} (B : AbstractBasis U) : CFApproxSpace U where
  rel := B.rel
  family := Set.range (fun x : U ↦ ({x} : Set U))
  trans_rel := by exact (isFullyTransitive_iff.mp B.isFullyTransitive).1
  finite_mem := by rintro _ ⟨x, rfl⟩; exact finite_singleton x
  consistent_interp := by
    rintro _ ⟨z, rfl⟩ K hK hKz
    have hKz' : ∀ t ∈ K, B.rel t z := fun t ht ↦ by
      have ht' := hKz ht; rwa [gaUpperApprox_singleton, mem_relPred_iff] at ht'
    obtain ⟨y, hyz, hKy⟩ := (isFullyTransitive_iff.mp B.isFullyTransitive).2 hK hKz'
    refine ⟨{y}, mem_range_self y, fun t ht ↦ ?_, ?_⟩
    · rw [gaUpperApprox_singleton, mem_relPred_iff]; exact hKy t ht
    · rwa [singleton_subset_iff, gaUpperApprox_singleton, mem_relPred_iff]

/-- CF-closed sets of `B.toCFApproxSpace` are precisely the round ideals of `B`. -/
theorem isCFClosed_toCFApproxSpace_iff {U : Type u} (B : AbstractBasis U) {I : Set U} :
    IsCFClosed B.toCFApproxSpace I ↔ IsRoundIdeal B I := by
  have hB : B.toCFApproxSpace.toAbstractBasisOfSingletons rfl = B := AbstractBasis.ext rfl
  simpa [hB] using isCFClosed_iff_isRoundIdeal_of_singletons B.toCFApproxSpace rfl (E := I)

/-- Canonical order isomorphism between `CFClosed B.toCFApproxSpace` and `RoundIdeal B` for any
abstract basis `B`. -/
def AbstractBasis.cfClosedOrderIsoRoundIdeal {U : Type u} (B : AbstractBasis U) :
    CFClosed B.toCFApproxSpace ≃o RoundIdeal B where
  toFun E := ⟨(E : Set U), by exact (isCFClosed_toCFApproxSpace_iff B).mp E.isCFClosed⟩
  invFun I := ⟨(I : Set U), by exact (isCFClosed_toCFApproxSpace_iff B).mpr I.isRoundIdeal⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

/-! ### Benchmark Separating CF-Approximation Spaces from Abstract Bases -/

/-- Binary relation on `ℕ` given by
$\{(1, 1), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (4, 3)\} \cup \{(i, i) \mid i \ge 5\}$. -/
def example35Rel (x y : ℕ) : Prop :=
  (x = 1 ∧ (y = 1 ∨ y = 2 ∨ y = 3 ∨ y = 4)) ∨ (x = 2 ∧ (y = 3 ∨ y = 4)) ∨
    (x = 4 ∧ y = 3) ∨ (5 ≤ x ∧ y = x)

/-- Family of finite subsets `{{1}, {1, 2}, ∅} ∪ {{i} | 5 ≤ i}` of `ℕ`. -/
def example35Family : Set (Set ℕ) :=
  {{1}, {1, 2}, ∅} ∪ {F : Set ℕ | ∃ i : ℕ, 5 ≤ i ∧ F = {i}}

private lemma transitive_example35Rel : Transitive example35Rel := by
  rw [transitive_iff]; intro x y z hxy hyz; dsimp [example35Rel] at hxy hyz ⊢; omega

private lemma gaUpperApprox_example35Rel_one :
    gaUpperApprox example35Rel {1} = ({1} : Set ℕ) := by
  ext x; rw [gaUpperApprox_singleton, mem_relPred_iff, mem_singleton_iff]; dsimp [example35Rel]
  omega

private lemma gaUpperApprox_example35Rel_one_two :
    gaUpperApprox example35Rel {1, 2} = ({1} : Set ℕ) := by
  ext x; simp only [mem_gaUpperApprox_iff, mem_insert_iff, mem_singleton_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨y, rfl | rfl, hxy⟩ <;> (dsimp [example35Rel] at hxy; omega)
  · rintro rfl; exact ⟨1, Or.inl rfl, Or.inl ⟨rfl, Or.inl rfl⟩⟩

private lemma gaUpperApprox_example35Rel_ge_five {i : ℕ} (hi : 5 ≤ i) :
    gaUpperApprox example35Rel {i} = ({i} : Set ℕ) := by
  ext x; rw [gaUpperApprox_singleton, mem_relPred_iff, mem_singleton_iff]; dsimp [example35Rel]
  omega

private lemma mem_example35Family_one : ({1} : Set ℕ) ∈ example35Family := Or.inl (mem_insert _ _)
private lemma mem_example35Family_empty : (∅ : Set ℕ) ∈ example35Family :=
  Or.inl (mem_insert_of_mem _ (mem_insert_of_mem _ (mem_singleton _)))
private lemma mem_example35Family_ge_five {i : ℕ} (hi : 5 ≤ i) :
    ({i} : Set ℕ) ∈ example35Family := Or.inr ⟨i, hi, rfl⟩

/-- The benchmark CF-approximation space on `ℕ` whose underlying relation is not an abstract
basis. -/
def example35CFApproxSpace : CFApproxSpace ℕ where
  rel := example35Rel
  family := example35Family
  trans_rel := by exact transitive_example35Rel
  finite_mem := by
    rintro F ((rfl | rfl | hF) | ⟨i, _, rfl⟩)
    · exact finite_singleton 1
    · exact (finite_singleton 2).insert 1
    · exact mem_singleton_iff.mp hF ▸ finite_empty
    · exact finite_singleton i
  consistent_interp := by
    rintro F ((rfl | rfl | hF) | ⟨i, hi, rfl⟩) K _ hKF
    · exact ⟨{1}, mem_example35Family_one, hKF, gaUpperApprox_example35Rel_one.symm.le⟩
    · refine ⟨{1}, mem_example35Family_one, ?_, gaUpperApprox_example35Rel_one_two.symm.le⟩
      rwa [gaUpperApprox_example35Rel_one, ← gaUpperApprox_example35Rel_one_two]
    · rw [mem_singleton_iff.mp hF] at hKF
      exact ⟨∅, mem_example35Family_empty, hKF, empty_subset _⟩
    · exact ⟨{i}, mem_example35Family_ge_five hi, hKF,
        (gaUpperApprox_example35Rel_ge_five hi).symm.le⟩

private lemma subsingleton_gaUpperApprox_of_mem_example35Family {F : Set ℕ}
    (hF : F ∈ example35Family) : (gaUpperApprox example35Rel F).Subsingleton := by
  rcases hF with (rfl | rfl | hF) | ⟨i, hi, rfl⟩
  · rw [gaUpperApprox_example35Rel_one]; exact subsingleton_singleton
  · rw [gaUpperApprox_example35Rel_one_two]; exact subsingleton_singleton
  · rw [mem_singleton_iff.mp hF, gaUpperApprox_empty]; exact subsingleton_empty
  · rw [gaUpperApprox_example35Rel_ge_five hi]; exact subsingleton_singleton

private lemma eq_one_or_ge_five_of_mem_gaUpperApprox_example35Family {F : Set ℕ}
    (hF : F ∈ example35Family) {x : ℕ} (hx : x ∈ gaUpperApprox example35Rel F) :
    x = 1 ∨ 5 ≤ x := by
  rcases hF with (rfl | rfl | hF) | ⟨i, hi, rfl⟩
  · rw [gaUpperApprox_example35Rel_one, mem_singleton_iff] at hx; exact Or.inl hx
  · rw [gaUpperApprox_example35Rel_one_two, mem_singleton_iff] at hx; exact Or.inl hx
  · rw [mem_singleton_iff.mp hF, gaUpperApprox_empty] at hx; exact False.elim hx
  · rw [gaUpperApprox_example35Rel_ge_five hi, mem_singleton_iff] at hx; exact Or.inr (hx ▸ hi)

/-- Explicit computation of the CF-closed sets of `example35CFApproxSpace`:
`cfClosedSets example35CFApproxSpace = {∅, {1}} ∪ {{i} | 5 ≤ i}`. -/
theorem cfClosedSets_example35CFApproxSpace :
    cfClosedSets example35CFApproxSpace =
      {∅, {1}} ∪ {E : Set ℕ | ∃ i : ℕ, 5 ≤ i ∧ E = {i}} := by
  ext E; rw [mem_cfClosedSets_iff]
  constructor
  · intro hE
    have hval : ∀ x ∈ E, x = 1 ∨ 5 ≤ x := fun x hxE ↦ by
      obtain ⟨F, hF, hxF, _, _⟩ :=
        isCFClosed_iff.mp hE (finite_singleton x) (singleton_subset_iff.mpr hxE)
      exact eq_one_or_ge_five_of_mem_gaUpperApprox_example35Family hF (hxF (mem_singleton x))
    have hsub : E.Subsingleton := fun x hxE y hyE ↦ by
      obtain ⟨F, hF, hxyF, _, _⟩ := isCFClosed_iff.mp hE ((finite_singleton y).insert x)
        (insert_subset hxE (singleton_subset_iff.mpr hyE))
      exact subsingleton_gaUpperApprox_of_mem_example35Family hF
        (hxyF (mem_insert x {y})) (hxyF (mem_insert_of_mem x (mem_singleton y)))
    rcases E.eq_empty_or_nonempty with rfl | ⟨x, hxE⟩
    · exact Or.inl (mem_insert _ _)
    · have hEx : E = {x} := eq_singleton_iff_unique_mem.mpr ⟨hxE, fun y hy ↦ hsub hy hxE⟩
      exact (hval x hxE).elim
        (fun h1 ↦ Or.inl (mem_insert_of_mem _ (mem_singleton_iff.mpr (h1 ▸ hEx))))
        (fun hx5 ↦ Or.inr ⟨x, hx5, hEx⟩)
  · rintro ((rfl | hE1) | ⟨i, hi, rfl⟩)
    · exact isCFClosed_empty_iff_empty_mem.mpr mem_example35Family_empty
    · rw [mem_singleton_iff.mp hE1, isCFClosed_iff]
      intro K _ hK1; refine ⟨{1}, mem_example35Family_one, ?_, ?_, Subset.rfl⟩
      · change K ⊆ gaUpperApprox example35Rel {1}; rwa [gaUpperApprox_example35Rel_one]
      · change gaUpperApprox example35Rel {1} ⊆ {1}; rw [gaUpperApprox_example35Rel_one]
    · rw [isCFClosed_iff]
      intro K _ hKi; refine ⟨{i}, mem_example35Family_ge_five hi, ?_, ?_, Subset.rfl⟩
      · change K ⊆ gaUpperApprox example35Rel {i}; rwa [gaUpperApprox_example35Rel_ge_five hi]
      · change gaUpperApprox example35Rel {i} ⊆ {i}; rw [gaUpperApprox_example35Rel_ge_five hi]

/-- The poset `CFClosed example35CFApproxSpace` is nontrivial (`∅ ≠ {1}`). -/
instance instNontrivialCFClosedExample35 : Nontrivial (CFClosed example35CFApproxSpace) := by
  have h0 : IsCFClosed example35CFApproxSpace ∅ :=
    isCFClosed_empty_iff_empty_mem.mpr mem_example35Family_empty
  have h1 : IsCFClosed example35CFApproxSpace {1} := by
    rw [← mem_cfClosedSets_iff, cfClosedSets_example35CFApproxSpace]
    exact Or.inl (mem_insert_of_mem _ (mem_singleton _))
  refine ⟨⟨∅, h0⟩, ⟨{1}, h1⟩, fun h ↦ ?_⟩
  have hset : (∅ : Set ℕ) = {1} := congrArg SetLike.coe h
  have hmem : (1 : ℕ) ∈ (∅ : Set ℕ) := hset.symm ▸ mem_singleton 1
  exact hmem

/-- `(1, 4)` belongs to `example35Rel`. -/
theorem example35Rel_one_four : example35Rel 1 4 := Or.inl ⟨rfl, Or.inr (Or.inr (Or.inr rfl))⟩
/-- `(2, 4)` belongs to `example35Rel`. -/
theorem example35Rel_two_four : example35Rel 2 4 := Or.inr (Or.inl ⟨rfl, Or.inr rfl⟩)
/-- No element `t : ℕ` interpolates between `{1, 2}` and `4` under `example35Rel`. -/
theorem not_exists_example35Rel_interp :
    ¬ ∃ t : ℕ, example35Rel 1 t ∧ example35Rel 2 t ∧ example35Rel t 4 := by
  rintro ⟨t, h1t, h2t, ht4⟩; dsimp [example35Rel] at h1t h2t ht4; omega
/-- `example35Rel` is not fully transitive, so `(ℕ, example35Rel)` is not an abstract basis even
though `example35CFApproxSpace` is a CF-approximation space. -/
theorem not_isFullyTransitive_example35Rel : ¬ IsFullyTransitive example35Rel := fun h ↦
  let ⟨t, ht4, h1t, h2t⟩ := h.exists_between_pair example35Rel_one_four example35Rel_two_four
  not_exists_example35Rel_interp ⟨t, h1t, h2t, ht4⟩

/-! ### R-Closedness, Closure Properties, and Directed Completeness -/

/-- Every CF-closed set `E` satisfies `gaUpperApprox S.rel E ⊆ E`. -/
theorem IsCFClosed.gaUpperApprox_self_subset {U : Type*} {S : CFApproxSpace U} {E : Set U}
    (hE : IsCFClosed S E) : gaUpperApprox S.rel E ⊆ E := fun x hx ↦ by
  obtain ⟨y, hyE, hxy⟩ := mem_gaUpperApprox_iff.mp hx
  obtain ⟨F, _, hyF, hFE, _⟩ :=
    isCFClosed_iff.mp hE (finite_singleton y) (singleton_subset_iff.mpr hyE)
  refine hFE (S.gaUpperApprox_subset_of_subset hyF ?_)
  rwa [gaUpperApprox_singleton, mem_relPred_iff]
/-- Every CF-closed subset of `S` is `S.rel`-closed in the underlying GA-space. -/
theorem IsCFClosed.isRelClosed {U : Type*} {S : CFApproxSpace U} {E : Set U}
    (hE : IsCFClosed S E) : IsRelClosed S.rel E := isRelClosed_iff.mpr hE.gaUpperApprox_self_subset
/-- Every bundled `CFClosed S` element is `S.rel`-closed. -/
theorem CFClosed.isRelClosed {U : Type u} {S : CFApproxSpace U} (E : CFClosed S) :
    IsRelClosed S.rel (E : Set U) := E.isCFClosed.isRelClosed

/-- For every `F ∈ S.family`, the upper approximation `gaUpperApprox S.rel F` is CF-closed. -/
theorem CFApproxSpace.isCFClosed_gaUpperApprox {U : Type*} (S : CFApproxSpace U) {F : Set U}
    (hF : F ∈ S.family) : IsCFClosed S (gaUpperApprox S.rel F) :=
  isCFClosed_iff.mpr fun _ hK hKF ↦
    let ⟨G, hG, hKG, hGF⟩ := S.consistent_interp hF hK hKF
    ⟨G, hG, hKG, S.gaUpperApprox_subset_of_subset hGF, hGF⟩

/-- Bundled CF-closed set $\overline{R}(F)$ associated to `F ∈ S.family`. -/
def upperApproxCFClosed {U : Type u} (S : CFApproxSpace U) {F : Set U} (hF : F ∈ S.family) :
    CFClosed S where
  carrier := gaUpperApprox S.rel F
  isCFClosed := by exact S.isCFClosed_gaUpperApprox hF
/-- Underlying carrier of `upperApproxCFClosed S hF`. -/
@[simp] theorem coe_upperApproxCFClosed {U : Type u} (S : CFApproxSpace U) {F : Set U}
    (hF : F ∈ S.family) :
    ((upperApproxCFClosed S hF : CFClosed S) : Set U) = gaUpperApprox S.rel F := rfl
/-- Membership in `upperApproxCFClosed S hF`. -/
@[simp, grind =] theorem mem_upperApproxCFClosed_iff {U : Type u} {S : CFApproxSpace U}
    {F : Set U} (hF : F ∈ S.family) {x : U} :
    x ∈ upperApproxCFClosed S hF ↔ x ∈ gaUpperApprox S.rel F := Iff.rfl

/-- If `E` is CF-closed and `A ⊆ E`, then `gaUpperApprox S.rel A ⊆ E`. -/
theorem IsCFClosed.gaUpperApprox_subset {U : Type*} {S : CFApproxSpace U} {E A : Set U}
    (hE : IsCFClosed S E) (hAE : A ⊆ E) : gaUpperApprox S.rel A ⊆ E :=
  (gaUpperApprox_mono S.rel hAE).trans hE.gaUpperApprox_self_subset
/-- Bundled version of `IsCFClosed.gaUpperApprox_subset` for `E : CFClosed S`. -/
theorem CFClosed.gaUpperApprox_subset {U : Type u} {S : CFApproxSpace U} {E : CFClosed S}
    {A : Set U} (hAE : A ⊆ (E : Set U)) : gaUpperApprox S.rel A ⊆ (E : Set U) :=
  E.isCFClosed.gaUpperApprox_subset hAE

/-- The union `⋃₀ 𝒟` of any nonempty inclusion-directed family `𝒟` of CF-closed sets is
CF-closed. -/
theorem isCFClosed_sUnion_of_directedOn {U : Type*} {S : CFApproxSpace U} {𝒟 : Set (Set U)}
    (hne : 𝒟.Nonempty) (h𝒟 : 𝒟 ⊆ cfClosedSets S) (hdir : DirectedOn (· ⊆ ·) 𝒟) :
    IsCFClosed S (⋃₀ 𝒟) := by
  rw [isCFClosed_iff]; intro K hK hKsub
  obtain ⟨E, hE𝒟, hKE⟩ := exists_mem_of_finite_subset_sUnion_directedOn hne hdir hK hKsub
  obtain ⟨F, hF, hKF, hFE, hFsub⟩ := isCFClosed_iff.mp (mem_cfClosedSets_iff.mp (h𝒟 hE𝒟)) hK hKE
  exact ⟨F, hF, hKF, hFE.trans (subset_sUnion_of_mem hE𝒟), hFsub.trans (subset_sUnion_of_mem hE𝒟)⟩

/-- The indexed union `⋃ i, E i` of any nonempty inclusion-directed indexed family of CF-closed
sets is CF-closed. -/
theorem isCFClosed_iUnion_of_directed {U : Type*} {ι : Sort*} [Nonempty ι]
    {S : CFApproxSpace U} {E : ι → Set U} (hE : ∀ i, IsCFClosed S (E i))
    (hdir : Directed (· ⊆ ·) E) : IsCFClosed S (⋃ i, E i) := by
  rw [← sUnion_range]
  refine isCFClosed_sUnion_of_directedOn (range_nonempty E) ?_ (directedOn_range.mpr hdir)
  rintro _ ⟨i, rfl⟩; exact mem_cfClosedSets_iff.mpr (hE i)

namespace CFClosed
variable {U : Type u} {S : CFApproxSpace U}

private lemma isCFClosed_biUnion_of_directedOn {𝒟 : Set (CFClosed S)} (hne : 𝒟.Nonempty)
    (hdir : DirectedOn (· ≤ ·) 𝒟) : IsCFClosed S (⋃ E ∈ 𝒟, (E : Set U)) := by
  have heq : (⋃ E ∈ 𝒟, (E : Set U)) = ⋃₀ ((SetLike.coe : CFClosed S → Set U) '' 𝒟) :=
    (sUnion_image _ _).symm
  rw [heq]
  refine isCFClosed_sUnion_of_directedOn (hne.image _) ?_ (directedOn_image.mpr hdir)
  rintro _ ⟨E, _, rfl⟩; exact mem_cfClosedSets_iff.mpr E.isCFClosed

/-- For any CF-approximation space `S`, `CFClosed S` is a directed-complete partial order under
set-theoretic union. -/
instance instIsDirectedComplete (S : CFApproxSpace U) :
    Order.IsDirectedComplete (CFClosed S) where
  exists_isLUB 𝒟 hne hdir :=
    ⟨⟨⋃ E ∈ 𝒟, (E : Set U), isCFClosed_biUnion_of_directedOn hne hdir⟩,
      fun E hE _ hx ↦ mem_iUnion₂.mpr ⟨E, hE, hx⟩,
      fun _ hN _ hx ↦ let ⟨_, hE, hxE⟩ := mem_iUnion₂.mp hx; hN hE hxE⟩

/-- For any nonempty directed subset `𝒟 ⊆ CFClosed S` and `M : CFClosed S`, `M` is the least
upper bound of `𝒟` if and only if `(M : Set U) = ⋃ E ∈ 𝒟, (E : Set U)`. -/
theorem isLUB_of_directedOn {𝒟 : Set (CFClosed S)} {M : CFClosed S}
    (hne : 𝒟.Nonempty) (hdir : DirectedOn (· ≤ ·) 𝒟) :
    IsLUB 𝒟 M ↔ (M : Set U) = ⋃ E ∈ 𝒟, (E : Set U) := by
  let U₀ : CFClosed S := ⟨⋃ E ∈ 𝒟, (E : Set U), isCFClosed_biUnion_of_directedOn hne hdir⟩
  have hU₀ : IsLUB 𝒟 U₀ :=
    ⟨fun E hE _ hx ↦ mem_iUnion₂.mpr ⟨E, hE, hx⟩,
      fun _ hN _ hx ↦ let ⟨_, hE, hxE⟩ := mem_iUnion₂.mp hx; hN hE hxE⟩
  refine ⟨fun hlub ↦ congrArg SetLike.coe (hlub.unique hU₀), fun hM ↦ ?_⟩
  have hMU₀ : M = U₀ := CFClosed.ext hM
  exact hMU₀ ▸ hU₀

/-- Underlying carrier of the least upper bound of a nonempty directed family in `CFClosed S`. -/
theorem coe_eq_biUnion_of_isLUB_of_directedOn {𝒟 : Set (CFClosed S)} {M : CFClosed S}
    (hne : 𝒟.Nonempty) (hdir : DirectedOn (· ≤ ·) 𝒟) (hlub : IsLUB 𝒟 M) :
    (M : Set U) = ⋃ E ∈ 𝒟, (E : Set U) := (isLUB_of_directedOn hne hdir).mp hlub
/-- Membership in the least upper bound of a nonempty directed family in `CFClosed S`. -/
theorem mem_iff_exists_mem_of_isLUB {𝒟 : Set (CFClosed S)} {M : CFClosed S}
    (hne : 𝒟.Nonempty) (hdir : DirectedOn (· ≤ ·) 𝒟) (hlub : IsLUB 𝒟 M) (x : U) :
    x ∈ M ↔ ∃ E ∈ 𝒟, x ∈ E := by
  change x ∈ (M : Set U) ↔ ∃ E ∈ 𝒟, x ∈ E
  rw [coe_eq_biUnion_of_isLUB_of_directedOn hne hdir hlub]
  simp only [mem_iUnion, exists_prop, SetLike.mem_coe]

end CFClosed

/-! ### Equivalent Characterizations of CF-Closed Sets -/

private lemma isCFClosed_imp_directedOn_sUnion {U : Type u} {S : CFApproxSpace U} {E : Set U}
    (hE : IsCFClosed S E) :
    let 𝒜 := {X : Set U | ∃ F ∈ S.family, F ⊆ E ∧ X = gaUpperApprox S.rel F}
    𝒜.Nonempty ∧ DirectedOn (· ⊆ ·) 𝒜 ∧ E = ⋃₀ 𝒜 := by
  intro 𝒜
  have hne : 𝒜.Nonempty :=
    let ⟨F, hF, _, _, hFE⟩ := isCFClosed_iff.mp hE finite_empty (empty_subset E)
    ⟨gaUpperApprox S.rel F, F, hF, hFE, rfl⟩
  have hdir : DirectedOn (· ⊆ ·) 𝒜 := by
    rintro _ ⟨F₁, hF₁, hF₁E, rfl⟩ _ ⟨F₂, hF₂, hF₂E, rfl⟩
    obtain ⟨F₃, hF₃, h12, _, hF₃E⟩ := isCFClosed_iff.mp hE
      ((S.finite_mem hF₁).union (S.finite_mem hF₂)) (union_subset hF₁E hF₂E)
    exact ⟨gaUpperApprox S.rel F₃, ⟨F₃, hF₃, hF₃E, rfl⟩,
      S.gaUpperApprox_subset_of_subset (subset_union_left.trans h12),
      S.gaUpperApprox_subset_of_subset (subset_union_right.trans h12)⟩
  refine ⟨hne, hdir, Subset.antisymm (fun x hxE ↦ ?_) (sUnion_subset ?_)⟩
  · obtain ⟨F, hF, hxF, _, hFE⟩ :=
      isCFClosed_iff.mp hE (finite_singleton x) (singleton_subset_iff.mpr hxE)
    exact mem_sUnion.mpr ⟨gaUpperApprox S.rel F, ⟨F, hF, hFE, rfl⟩, hxF (mem_singleton x)⟩
  · rintro _ ⟨F, _, hFE, rfl⟩; exact hE.gaUpperApprox_subset hFE

private lemma directedOn_sUnion_imp_exists_directed_iUnion {U : Type u} {S : CFApproxSpace U}
    {E : Set U}
    (h : let 𝒜 := {X : Set U | ∃ F ∈ S.family, F ⊆ E ∧ X = gaUpperApprox S.rel F}
      𝒜.Nonempty ∧ DirectedOn (· ⊆ ·) 𝒜 ∧ E = ⋃₀ 𝒜) :
    ∃ (I : Type u) (_ : Nonempty I) (F : I → Set U),
      (∀ i, F i ∈ S.family) ∧ Directed (· ⊆ ·) (fun i ↦ gaUpperApprox S.rel (F i)) ∧
      E = ⋃ i, gaUpperApprox S.rel (F i) := by
  obtain ⟨⟨_, F₀, hF₀, hF₀E, rfl⟩, hdir, heq⟩ := h
  let I : Type u := {F : Set U // F ∈ S.family ∧ F ⊆ E}
  refine ⟨I, ⟨⟨F₀, hF₀, hF₀E⟩⟩, fun i ↦ i.1, fun i ↦ i.2.1, fun i₁ i₂ ↦ ?_, ?_⟩
  · obtain ⟨_, ⟨F₃, hF₃, hF₃E, rfl⟩, h₁₃, h₂₃⟩ := hdir
      (gaUpperApprox S.rel i₁.1) ⟨i₁.1, i₁.2.1, i₁.2.2, rfl⟩
      (gaUpperApprox S.rel i₂.1) ⟨i₂.1, i₂.2.1, i₂.2.2, rfl⟩
    exact ⟨⟨F₃, hF₃, hF₃E⟩, h₁₃, h₂₃⟩
  · ext x; simp only [mem_iUnion]
    refine ⟨fun hxE ↦ ?_, ?_⟩
    · rw [heq, mem_sUnion] at hxE
      obtain ⟨_, ⟨F, hF, hFE, rfl⟩, hx⟩ := hxE; exact ⟨⟨F, hF, hFE⟩, hx⟩
    · rintro ⟨⟨F, hF, hFE⟩, hx⟩
      rw [heq, mem_sUnion]; exact ⟨gaUpperApprox S.rel F, ⟨F, hF, hFE, rfl⟩, hx⟩

private lemma exists_directed_iUnion_imp_forall_finite {U : Type u} {S : CFApproxSpace U}
    {E : Set U}
    (h : ∃ (I : Type u) (_ : Nonempty I) (F : I → Set U),
      (∀ i, F i ∈ S.family) ∧ Directed (· ⊆ ·) (fun i ↦ gaUpperApprox S.rel (F i)) ∧
      E = ⋃ i, gaUpperApprox S.rel (F i)) :
    ∀ ⦃K : Set U⦄, K.Finite → K ⊆ E →
      ∃ F ∈ S.family, K ⊆ gaUpperApprox S.rel F ∧ gaUpperApprox S.rel F ⊆ E := by
  obtain ⟨I, _, F, hFmem, hdir, rfl⟩ := h
  intro K hK hKsub
  rw [← sUnion_range] at hKsub
  obtain ⟨_, ⟨i, rfl⟩, hKi⟩ := exists_mem_of_finite_subset_sUnion_directedOn
    (range_nonempty _) (directedOn_range.mpr hdir) hK hKsub
  exact ⟨F i, hFmem i, hKi, subset_iUnion (fun j ↦ gaUpperApprox S.rel (F j)) i⟩

private lemma forall_finite_imp_isCFClosed {U : Type*} {S : CFApproxSpace U} {E : Set U}
    (h : ∀ ⦃K : Set U⦄, K.Finite → K ⊆ E →
      ∃ F ∈ S.family, K ⊆ gaUpperApprox S.rel F ∧ gaUpperApprox S.rel F ⊆ E) :
    IsCFClosed S E :=
  isCFClosed_iff.mpr fun _ hK hKE ↦
    let ⟨_, hF, hKF, hFE⟩ := h hK hKE
    let ⟨G, hG, hKG, hGF⟩ := S.consistent_interp hF hK hKF
    ⟨G, hG, hKG, (S.gaUpperApprox_subset_of_subset hGF).trans hFE, hGF.trans hFE⟩

/-- Four-way equivalence characterizing CF-closed subsets `E ⊆ U` of a CF-approximation space
`S`. -/
theorem isCFClosed_tfae {U : Type u} (S : CFApproxSpace U) (E : Set U) :
    List.TFAE [
      IsCFClosed S E,
      let 𝒜 := {X : Set U | ∃ F ∈ S.family, F ⊆ E ∧ X = gaUpperApprox S.rel F}
      𝒜.Nonempty ∧ DirectedOn (· ⊆ ·) 𝒜 ∧ E = ⋃₀ 𝒜,
      ∃ (I : Type u) (_ : Nonempty I) (F : I → Set U),
        (∀ i, F i ∈ S.family) ∧ Directed (· ⊆ ·) (fun i ↦ gaUpperApprox S.rel (F i)) ∧
        E = ⋃ i, gaUpperApprox S.rel (F i),
      ∀ ⦃K : Set U⦄, K.Finite → K ⊆ E →
        ∃ F ∈ S.family, K ⊆ gaUpperApprox S.rel F ∧ gaUpperApprox S.rel F ⊆ E] := by
  tfae_have 1 → 2 := isCFClosed_imp_directedOn_sUnion
  tfae_have 2 → 3 := directedOn_sUnion_imp_exists_directed_iUnion
  tfae_have 3 → 4 := exists_directed_iUnion_imp_forall_finite
  tfae_have 4 → 1 := forall_finite_imp_isCFClosed
  tfae_finish

/-- Characterization of `IsCFClosed S E` via directedness and union of
`{gaUpperApprox S.rel F | F ∈ S.family ∧ F ⊆ E}`. -/
theorem isCFClosed_iff_directedOn_sUnion {U : Type u} {S : CFApproxSpace U} {E : Set U} :
    IsCFClosed S E ↔
      let 𝒜 := {X : Set U | ∃ F ∈ S.family, F ⊆ E ∧ X = gaUpperApprox S.rel F}
      𝒜.Nonempty ∧ DirectedOn (· ⊆ ·) 𝒜 ∧ E = ⋃₀ 𝒜 :=
  (isCFClosed_tfae S E).out 1 2
/-- Characterization of `IsCFClosed S E` as a directed indexed union of upper approximations of
members of `S.family`. -/
theorem isCFClosed_iff_exists_directed_iUnion {U : Type u} {S : CFApproxSpace U} {E : Set U} :
    IsCFClosed S E ↔
      ∃ (I : Type u) (_ : Nonempty I) (F : I → Set U),
        (∀ i, F i ∈ S.family) ∧ Directed (· ⊆ ·) (fun i ↦ gaUpperApprox S.rel (F i)) ∧
        E = ⋃ i, gaUpperApprox S.rel (F i) :=
  (isCFClosed_tfae S E).out 1 3
/-- Characterization of `IsCFClosed S E` omitting the explicit `F ⊆ E` clause in favor of
consistency interpolation. -/
theorem isCFClosed_iff_forall_finite_subset {U : Type*} {S : CFApproxSpace U} {E : Set U} :
    IsCFClosed S E ↔
      ∀ ⦃K : Set U⦄, K.Finite → K ⊆ E →
        ∃ F ∈ S.family, K ⊆ gaUpperApprox S.rel F ∧ gaUpperApprox S.rel F ⊆ E :=
  ⟨fun hE _ hK hKE ↦ let ⟨F, hF, hKF, hFE, _⟩ := isCFClosed_iff.mp hE hK hKE; ⟨F, hF, hKF, hFE⟩,
    forall_finite_imp_isCFClosed⟩

namespace CFClosed
variable {U : Type u} {S : CFApproxSpace U}

/-- The approximating family $\{\overline{R}(F) \mid F \in \mathcal{F},\, F \subseteq E\}$ inside
`CFClosed S` for a CF-closed set `E`. -/
def approxSet (E : CFClosed S) : Set (CFClosed S) :=
  {B : CFClosed S | ∃ (F : Set U) (hF : F ∈ S.family),
    F ⊆ (E : Set U) ∧ B = upperApproxCFClosed S hF}
/-- Membership in `E.approxSet`. -/
@[simp, grind =] theorem mem_approxSet_iff {E B : CFClosed S} :
    B ∈ E.approxSet ↔
      ∃ (F : Set U) (hF : F ∈ S.family), F ⊆ (E : Set U) ∧ B = upperApproxCFClosed S hF :=
  Iff.rfl
/-- For every `E : CFClosed S`, `E.approxSet` is nonempty. -/
theorem nonempty_approxSet (E : CFClosed S) : E.approxSet.Nonempty :=
  let ⟨⟨_, F, hF, hFE, rfl⟩, _, _⟩ := isCFClosed_imp_directedOn_sUnion E.isCFClosed
  ⟨upperApproxCFClosed S hF, F, hF, hFE, rfl⟩
/-- For every `E : CFClosed S`, `E.approxSet` is upward-directed. -/
theorem directedOn_approxSet (E : CFClosed S) : DirectedOn (· ≤ ·) E.approxSet := by
  obtain ⟨_, hdir, _⟩ := isCFClosed_imp_directedOn_sUnion E.isCFClosed
  rintro _ ⟨F₁, hF₁, hF₁E, rfl⟩ _ ⟨F₂, hF₂, hF₂E, rfl⟩
  obtain ⟨_, ⟨F₃, hF₃, hF₃E, rfl⟩, h₁₃, h₂₃⟩ := hdir
    (gaUpperApprox S.rel F₁) ⟨F₁, hF₁, hF₁E, rfl⟩
    (gaUpperApprox S.rel F₂) ⟨F₂, hF₂, hF₂E, rfl⟩
  exact ⟨upperApproxCFClosed S hF₃, ⟨F₃, hF₃, hF₃E, rfl⟩, h₁₃, h₂₃⟩
/-- The union of the carriers of `E.approxSet` equals `(E : Set U)`. -/
theorem sUnion_coe_approxSet (E : CFClosed S) :
    (⋃ B ∈ E.approxSet, (B : Set U)) = (E : Set U) := by
  have hECF : IsCFClosed S (E : Set U) := E.isCFClosed
  obtain ⟨_, _, heq⟩ := isCFClosed_imp_directedOn_sUnion hECF
  ext x; rw [heq]; simp only [mem_iUnion, exists_prop, mem_approxSet_iff, mem_sUnion]
  exact ⟨fun ⟨_, ⟨F, hF, hFE, rfl⟩, hx⟩ ↦ ⟨gaUpperApprox S.rel F, ⟨F, hF, hFE, rfl⟩, hx⟩,
    fun ⟨_, ⟨F, hF, hFE, rfl⟩, hx⟩ ↦ ⟨upperApproxCFClosed S hF, ⟨F, hF, hFE, rfl⟩, hx⟩⟩
/-- Every `E : CFClosed S` is the least upper bound of `E.approxSet`. -/
theorem isLUB_approxSet (E : CFClosed S) : IsLUB E.approxSet E :=
  (isLUB_of_directedOn E.nonempty_approxSet E.directedOn_approxSet).mpr E.sUnion_coe_approxSet.symm

/-! ### Way-Below Relation and Compact Upper Approximations in `CFClosed S` -/

/-- In the dcpo `CFClosed S`, `E₁` is way below `E₂` if and only if there exists `F ∈ S.family`
such that `(E₁ : Set U) ⊆ gaUpperApprox S.rel F` and `F ⊆ (E₂ : Set U)`. -/
theorem wayBelow_iff {E₁ E₂ : CFClosed S} :
    Order.WayBelow E₁ E₂ ↔
      ∃ F ∈ S.family, (E₁ : Set U) ⊆ gaUpperApprox S.rel F ∧ F ⊆ (E₂ : Set U) := by
  constructor
  · intro hwb
    obtain ⟨_, ⟨F, hF, hFE₂, rfl⟩, hE₁B⟩ := hwb E₂ E₂.nonempty_approxSet E₂.directedOn_approxSet
      E₂.isLUB_approxSet le_rfl
    exact ⟨F, hF, hE₁B, hFE₂⟩
  · rintro ⟨F, hF, hE₁F, hFE₂⟩ 𝒟 M hne hdir hlub hE₂M
    have hFM : F ⊆ ⋃₀ ((SetLike.coe : CFClosed S → Set U) '' 𝒟) := by
      rw [sUnion_image, ← coe_eq_biUnion_of_isLUB_of_directedOn hne hdir hlub]
      exact hFE₂.trans hE₂M
    obtain ⟨_, ⟨C, hC𝒟, rfl⟩, hFC⟩ := exists_mem_of_finite_subset_sUnion_directedOn
      (hne.image _) (directedOn_image.mpr hdir) (S.finite_mem hF) hFM
    exact ⟨C, hC𝒟, hE₁F.trans (C.gaUpperApprox_subset hFC)⟩

end CFClosed

/-- Whenever `F ∈ S.family` and `F ⊆ (E : Set U)`, `upperApproxCFClosed S hF` is way below `E`
in `CFClosed S`. -/
theorem wayBelow_upperApproxCFClosed_of_subset {U : Type u} {S : CFApproxSpace U}
    {E : CFClosed S} {F : Set U} (hF : F ∈ S.family) (hFE : F ⊆ (E : Set U)) :
    Order.WayBelow (upperApproxCFClosed S hF) E :=
  CFClosed.wayBelow_iff.mpr ⟨F, hF, Subset.rfl, hFE⟩
/-- For `F ∈ S.family`, `upperApproxCFClosed S hF` is way below itself in `CFClosed S` if and only
if there exists `G ∈ S.family` with `G ⊆ gaUpperApprox S.rel G` and
`gaUpperApprox S.rel G = gaUpperApprox S.rel F`. -/
theorem wayBelow_self_upperApproxCFClosed_iff {U : Type u} {S : CFApproxSpace U} {F : Set U}
    (hF : F ∈ S.family) :
    Order.WayBelow (upperApproxCFClosed S hF) (upperApproxCFClosed S hF) ↔
      ∃ G ∈ S.family, G ⊆ gaUpperApprox S.rel G ∧
        gaUpperApprox S.rel G = gaUpperApprox S.rel F := by
  rw [CFClosed.wayBelow_iff, coe_upperApproxCFClosed]
  exact ⟨fun ⟨G, hG, hFG, hGF⟩ ↦
      ⟨G, hG, hGF.trans hFG, Subset.antisymm (S.gaUpperApprox_subset_of_subset hGF) hFG⟩,
    fun ⟨G, hG, hGG, hGF⟩ ↦ ⟨G, hG, hGF.symm.le, hGG.trans hGF.le⟩⟩
/-- Compactness characterization for `upperApproxCFClosed S hF` in `CFClosed S`. -/
theorem isCompactElement_upperApproxCFClosed_iff {U : Type u} {S : CFApproxSpace U} {F : Set U}
    (hF : F ∈ S.family) :
    IsCompactElement (upperApproxCFClosed S hF) ↔
      ∃ G ∈ S.family, G ⊆ gaUpperApprox S.rel G ∧
        gaUpperApprox S.rel G = gaUpperApprox S.rel F := by
  rw [← Order.wayBelow_self_iff_isCompactElement, wayBelow_self_upperApproxCFClosed_iff]

/-! ### Canonical Basis and Continuous Domain Structure of `CFClosed S` -/

/-- The canonical basis $\{\overline{R}(F) \mid F \in \mathcal{F}\}$ inside `CFClosed S`. -/
def cfBasisSet {U : Type u} (S : CFApproxSpace U) : Set (CFClosed S) :=
  {B : CFClosed S | ∃ (F : Set U) (hF : F ∈ S.family), B = upperApproxCFClosed S hF}
/-- Unfolding equation for `cfBasisSet`. -/
theorem cfBasisSet_def {U : Type u} (S : CFApproxSpace U) :
    cfBasisSet S =
      {B : CFClosed S | ∃ (F : Set U) (hF : F ∈ S.family), B = upperApproxCFClosed S hF} := rfl
/-- Membership in `cfBasisSet S`. -/
@[simp, grind =] theorem mem_cfBasisSet_iff {U : Type u} {S : CFApproxSpace U} {B : CFClosed S} :
    B ∈ cfBasisSet S ↔ ∃ (F : Set U) (hF : F ∈ S.family), B = upperApproxCFClosed S hF := Iff.rfl

/-- The family $\{\overline{R}(F) \mid F \in \mathcal{F}\}$ of upper approximations of members of
`S.family` viewed as subsets of `U`. -/
def upperApproxFamilySet {U : Type u} (S : CFApproxSpace U) : Set (Set U) :=
  gaUpperApprox S.rel '' S.family
/-- Unfolding equation for `upperApproxFamilySet`. -/
theorem upperApproxFamilySet_def {U : Type u} (S : CFApproxSpace U) :
    upperApproxFamilySet S = gaUpperApprox S.rel '' S.family := rfl
/-- Membership in `upperApproxFamilySet S`. -/
@[simp, grind =] theorem mem_upperApproxFamilySet_iff {U : Type u} {S : CFApproxSpace U}
    {X : Set U} :
    X ∈ upperApproxFamilySet S ↔ ∃ F ∈ S.family, gaUpperApprox S.rel F = X := Iff.rfl

/-- Canonical order isomorphism between `↥(cfBasisSet S)` and `↥(upperApproxFamilySet S)`. -/
def cfBasisSetOrderIsoUpperApproxFamily {U : Type u} (S : CFApproxSpace U) :
    ↥(cfBasisSet S) ≃o ↥(upperApproxFamilySet S) where
  toFun B := ⟨(B.1 : Set U), by
    obtain ⟨F, hF, hB⟩ := B.2; exact ⟨F, hF, by rw [hB, coe_upperApproxCFClosed]⟩⟩
  invFun X := ⟨⟨X.1, by obtain ⟨F, hF, hFX⟩ := X.2; exact hFX ▸ S.isCFClosed_gaUpperApprox hF⟩,
    by obtain ⟨F, hF, hFX⟩ := X.2; exact ⟨F, hF, CFClosed.ext hFX.symm⟩⟩
  left_inv _ := Subtype.ext (CFClosed.ext rfl)
  right_inv _ := Subtype.ext rfl
  map_rel_iff' := Iff.rfl
/-- Underlying subset of `cfBasisSetOrderIsoUpperApproxFamily S B`. -/
@[simp] theorem coe_cfBasisSetOrderIsoUpperApproxFamily_apply {U : Type u} (S : CFApproxSpace U)
    (B : ↥(cfBasisSet S)) :
    ((cfBasisSetOrderIsoUpperApproxFamily S B : ↥(upperApproxFamilySet S)) : Set U) =
      (B.1 : Set U) := rfl

/-- `cfBasisSet S` is a domain basis of `CFClosed S`. -/
theorem isDomainBasis_cfBasisSet {U : Type u} (S : CFApproxSpace U) :
    IsDomainBasis (cfBasisSet S) := by
  rw [isDomainBasis_iff]; intro E
  refine ⟨E.approxSet, E.nonempty_approxSet, E.directedOn_approxSet, ?_, E.isLUB_approxSet⟩
  rintro _ ⟨F, hF, hFE, rfl⟩
  exact ⟨⟨F, hF, rfl⟩, mem_wayBelowLower_iff.mpr (wayBelow_upperApproxCFClosed_of_subset hF hFE)⟩

namespace CFClosed
variable {U : Type u}

/-- For any CF-approximation space `S`, `CFClosed S` is a continuous poset. -/
instance instIsContinuousPreorder (S : CFApproxSpace U) :
    Order.IsContinuousPreorder (CFClosed S) :=
  isContinuousPreorder_iff_exists_isDomainBasis.mpr ⟨cfBasisSet S, isDomainBasis_cfBasisSet S⟩
/-- For any CF-approximation space `S`, `(CFClosed S, ≤)` is a continuous domain. -/
theorem isContinuousDomain (S : CFApproxSpace U) : IsContinuousDomain (CFClosed S) :=
  isContinuousDomain_iff.mpr ⟨inferInstance, inferInstance⟩

end CFClosed

/-! ### Canonical CF-Approximation Space of a Continuous Domain and Representation Theorem -/

/-- The family $\mathcal{F}_L$ of finite subsets of a preorder `L` that possess a greatest
element. -/
def toppedFiniteSubsets (L : Type u) [Preorder L] : Set (Set L) :=
  {F : Set L | F.Finite ∧ ∃ c : L, IsGreatest F c}
/-- Unfolding equation for `toppedFiniteSubsets`. -/
theorem toppedFiniteSubsets_def (L : Type u) [Preorder L] :
    toppedFiniteSubsets L = {F : Set L | F.Finite ∧ ∃ c : L, IsGreatest F c} := rfl
/-- Membership in `toppedFiniteSubsets L`. -/
@[simp, grind =] theorem mem_toppedFiniteSubsets_iff {L : Type u} [Preorder L] {F : Set L} :
    F ∈ toppedFiniteSubsets L ↔ F.Finite ∧ ∃ c : L, IsGreatest F c := Iff.rfl
/-- Every singleton `{x}` belongs to `toppedFiniteSubsets L`. -/
theorem singleton_mem_toppedFiniteSubsets {L : Type u} [Preorder L] (x : L) :
    ({x} : Set L) ∈ toppedFiniteSubsets L :=
  ⟨finite_singleton x, x, isGreatest_singleton⟩

/-- If `c` is the greatest element of `F ⊆ L`, then the upper approximation of `F` under
`Order.WayBelow` equals `wayBelowLower c`. -/
theorem gaUpperApprox_wayBelow_eq_wayBelowLower_of_isGreatest {L : Type u} [PartialOrder L]
    {F : Set L} {c : L} (hc : IsGreatest F c) :
    gaUpperApprox (Order.WayBelow : L → L → Prop) F = wayBelowLower c := by
  ext x; rw [mem_gaUpperApprox_iff, mem_wayBelowLower_iff]
  exact ⟨fun ⟨y, hyF, hxy⟩ ↦ wayBelow_of_le_of_wayBelow_of_le le_rfl hxy (hc.2 hyF),
    fun hxc ↦ ⟨c, hc.1, hxc⟩⟩

/-- In any continuous poset `L`, `wayBelowLower x ⊆ wayBelowLower y` holds if and only if
`x ≤ y`. -/
theorem wayBelowLower_subset_iff {L : Type u} [PartialOrder L] [Order.IsContinuousPreorder L]
    {x y : L} : wayBelowLower x ⊆ wayBelowLower y ↔ x ≤ y :=
  ⟨fun hsub ↦ (Order.IsContinuousPreorder.isLUB_wayBelow x).2 fun _ hzx ↦
      wayBelow_le (mem_wayBelowLower_iff.mp (hsub hzx)),
    fun hxy _ hzx ↦ mem_wayBelowLower_iff.mpr
      (wayBelow_of_le_of_wayBelow_of_le le_rfl (mem_wayBelowLower_iff.mp hzx) hxy)⟩

/-- On any continuous poset `L`, `(L, Order.WayBelow, toppedFiniteSubsets L)` satisfies
`IsCFApproxSpace`. -/
theorem isCFApproxSpace_wayBelow_toppedFiniteSubsets (L : Type u) [PartialOrder L]
    [Order.IsContinuousPreorder L] :
    IsCFApproxSpace (Order.WayBelow : L → L → Prop) (toppedFiniteSubsets L) := by
  rw [isCFApproxSpace_iff]
  refine ⟨transitive_wayBelow L, fun _ hF ↦ hF.1, fun F ⟨_, c, hc⟩ K hK hKF ↦ ?_⟩
  rw [gaUpperApprox_wayBelow_eq_wayBelowLower_of_isGreatest hc] at hKF ⊢
  obtain ⟨x, hxc, hKx⟩ := exists_mem_of_finite_subset_directedOn
    (Order.IsContinuousPreorder.nonempty_wayBelow c)
    (Order.IsContinuousPreorder.directedOn_wayBelow c) hK fun k hk ↦ ⟨k, hKF hk, le_rfl⟩
  obtain ⟨y, hxy, hyc⟩ := exists_wayBelow_between (mem_wayBelowLower_iff.mp hxc)
  refine ⟨{y}, singleton_mem_toppedFiniteSubsets y, ?_, singleton_subset_iff.mpr hyc⟩
  rw [gaUpperApprox_wayBelow_eq_wayBelowLower_of_isGreatest isGreatest_singleton]
  exact fun k hk ↦
    mem_wayBelowLower_iff.mpr (wayBelow_of_le_of_wayBelow_of_le (hKx k hk) hxy le_rfl)

/-- The canonical CF-approximation space `(L, ≪, ℱ_L)` induced by a continuous poset `L`. -/
def domainCFApproxSpace (L : Type u) [PartialOrder L]
    [Order.IsContinuousPreorder L] : CFApproxSpace L :=
  (isCFApproxSpace_wayBelow_toppedFiniteSubsets L).toCFApproxSpace

/-- Underlying relation of `domainCFApproxSpace L`. -/
@[simp] theorem domainCFApproxSpace_rel (L : Type u) [PartialOrder L]
    [Order.IsContinuousPreorder L] :
    (domainCFApproxSpace L).rel = (Order.WayBelow : L → L → Prop) := rfl
/-- Underlying family of `domainCFApproxSpace L`. -/
@[simp] theorem domainCFApproxSpace_family (L : Type u) [PartialOrder L]
    [Order.IsContinuousPreorder L] :
    (domainCFApproxSpace L).family = toppedFiniteSubsets L := rfl

/-- For a continuous poset `L`, the upper-approximation family of `domainCFApproxSpace L` is
precisely `{wayBelowLower x | x : L}`. -/
theorem upperApproxFamilySet_domainCFApproxSpace (L : Type u) [PartialOrder L]
    [Order.IsContinuousPreorder L] :
    upperApproxFamilySet (domainCFApproxSpace L) = Set.range (wayBelowLower : L → Set L) := by
  ext X
  rw [mem_upperApproxFamilySet_iff, domainCFApproxSpace_rel, domainCFApproxSpace_family, mem_range]
  exact ⟨fun ⟨_, ⟨_, c, hc⟩, hX⟩ ↦
      ⟨c, hX ▸ (gaUpperApprox_wayBelow_eq_wayBelowLower_of_isGreatest hc).symm⟩,
    fun ⟨x, hX⟩ ↦ ⟨{x}, singleton_mem_toppedFiniteSubsets x,
      hX ▸ gaUpperApprox_wayBelow_eq_wayBelowLower_of_isGreatest isGreatest_singleton⟩⟩

/-- Every way-below lower set `wayBelowLower x` is CF-closed in `domainCFApproxSpace L`. -/
theorem isCFClosed_domainCFApproxSpace_wayBelowLower {L : Type u} [PartialOrder L]
    [Order.IsContinuousPreorder L] (x : L) :
    IsCFClosed (domainCFApproxSpace L) (wayBelowLower x) := by
  have hx : ({x} : Set L) ∈ (domainCFApproxSpace L).family := singleton_mem_toppedFiniteSubsets x
  have heq : gaUpperApprox (domainCFApproxSpace L).rel {x} = wayBelowLower x :=
    gaUpperApprox_wayBelow_eq_wayBelowLower_of_isGreatest isGreatest_singleton
  exact heq ▸ (domainCFApproxSpace L).isCFClosed_gaUpperApprox hx

/-- For a continuous domain `L`, the CF-closed subsets of `domainCFApproxSpace L` are precisely
the way-below lower sets `wayBelowLower x` (`x : L`). -/
theorem cfClosedSets_domainCFApproxSpace (L : Type u) [PartialOrder L]
    [Order.IsDirectedComplete L] [Order.IsContinuousPreorder L] :
    cfClosedSets (domainCFApproxSpace L) = Set.range (wayBelowLower : L → Set L) := by
  ext E; rw [mem_cfClosedSets_iff, mem_range]
  refine ⟨fun hE ↦ ?_, fun ⟨x, hE⟩ ↦ hE ▸ isCFClosed_domainCFApproxSpace_wayBelowLower x⟩
  obtain ⟨I, ⟨i₀⟩, F, hFmem, hdir, hEeq⟩ := isCFClosed_iff_exists_directed_iUnion.mp hE
  rw [domainCFApproxSpace_rel] at hdir hEeq; rw [domainCFApproxSpace_family] at hFmem
  let D : Set L := {c : L | ∃ i : I, IsGreatest (F i) c}
  have hDne : D.Nonempty := let ⟨_, c₀, hc₀⟩ := hFmem i₀; ⟨c₀, i₀, hc₀⟩
  have hDdir : DirectedOn (· ≤ ·) D := by
    rintro c₁ ⟨i₁, hc₁⟩ c₂ ⟨i₂, hc₂⟩
    obtain ⟨i₃, h₁₃, h₂₃⟩ := hdir i₁ i₂; obtain ⟨_, c₃, hc₃⟩ := hFmem i₃; dsimp only at h₁₃ h₂₃
    rw [gaUpperApprox_wayBelow_eq_wayBelowLower_of_isGreatest hc₁,
      gaUpperApprox_wayBelow_eq_wayBelowLower_of_isGreatest hc₃, wayBelowLower_subset_iff] at h₁₃
    rw [gaUpperApprox_wayBelow_eq_wayBelowLower_of_isGreatest hc₂,
      gaUpperApprox_wayBelow_eq_wayBelowLower_of_isGreatest hc₃, wayBelowLower_subset_iff] at h₂₃
    exact ⟨c₃, ⟨i₃, hc₃⟩, h₁₃, h₂₃⟩
  let u : L := Order.directedSup D hDne hDdir
  have hlub : IsLUB D u := Order.isLUB_directedSup hDne hDdir
  refine ⟨u, Subset.antisymm (fun x hxu ↦ ?_) (fun x hxE ↦ ?_)⟩
  · obtain ⟨y, hxy, hyu⟩ := exists_wayBelow_between (mem_wayBelowLower_iff.mp hxu)
    obtain ⟨_, ⟨i, hdi⟩, hyd⟩ := hyu u hDne hDdir hlub le_rfl
    rw [hEeq, mem_iUnion]; refine ⟨i, ?_⟩
    rw [gaUpperApprox_wayBelow_eq_wayBelowLower_of_isGreatest hdi, mem_wayBelowLower_iff]
    exact wayBelow_of_le_of_wayBelow_of_le le_rfl hxy hyd
  · rw [hEeq, mem_iUnion] at hxE; obtain ⟨i, hxi⟩ := hxE; obtain ⟨_, c, hc⟩ := hFmem i
    rw [gaUpperApprox_wayBelow_eq_wayBelowLower_of_isGreatest hc, mem_wayBelowLower_iff] at hxi
    exact mem_wayBelowLower_iff.mpr (wayBelow_of_le_of_wayBelow_of_le le_rfl hxi (hlub.1 ⟨i, hc⟩))

/-- Canonical order isomorphism $L \simeq_o \mathfrak{C}(L, R_L, \mathcal{F}_L)$ sending each
element `x : L` of a continuous domain to `wayBelowLower x`. -/
noncomputable def domainOrderIsoCFClosed (L : Type u) [PartialOrder L]
    [Order.IsDirectedComplete L] [Order.IsContinuousPreorder L] :
    L ≃o CFClosed (domainCFApproxSpace L) := by
  let f : L → CFClosed (domainCFApproxSpace L) :=
    fun x ↦ ⟨wayBelowLower x, isCFClosed_domainCFApproxSpace_wayBelowLower x⟩
  refine { toEquiv := Equiv.ofBijective f ⟨fun _ _ hxy ↦ ?_, fun E ↦ ?_⟩
           map_rel_iff' := fun {_ _} ↦ wayBelowLower_subset_iff }
  · have hset : wayBelowLower _ = wayBelowLower _ := congrArg SetLike.coe hxy
    exact le_antisymm (wayBelowLower_subset_iff.mp hset.le)
      (wayBelowLower_subset_iff.mp hset.symm.le)
  · obtain ⟨x, hx⟩ : (E : Set L) ∈ Set.range (wayBelowLower : L → Set L) :=
      cfClosedSets_domainCFApproxSpace L ▸ mem_cfClosedSets_iff.mpr E.isCFClosed
    exact ⟨x, CFClosed.ext hx⟩
/-- Underlying carrier of `domainOrderIsoCFClosed L x` is `wayBelowLower x`. -/
@[simp] theorem coe_domainOrderIsoCFClosed_apply (L : Type u) [PartialOrder L]
    [Order.IsDirectedComplete L] [Order.IsContinuousPreorder L] (x : L) :
    ((domainOrderIsoCFClosed L x : CFClosed (domainCFApproxSpace L)) : Set L) =
      wayBelowLower x := rfl

/-- Canonical order isomorphism between a continuous poset `L` and the upper-approximation family
`↥(upperApproxFamilySet (domainCFApproxSpace L))` sending `x` to `wayBelowLower x`. -/
noncomputable def domainOrderIsoUpperApproxFamily (L : Type u) [PartialOrder L]
    [Order.IsContinuousPreorder L] :
    L ≃o ↥(upperApproxFamilySet (domainCFApproxSpace L)) := by
  let f : L → ↥(upperApproxFamilySet (domainCFApproxSpace L)) := fun x ↦
    ⟨wayBelowLower x, upperApproxFamilySet_domainCFApproxSpace L ▸ mem_range_self x⟩
  refine { toEquiv := Equiv.ofBijective f ⟨fun _ _ hxy ↦ ?_, fun X ↦ ?_⟩
           map_rel_iff' := fun {_ _} ↦ wayBelowLower_subset_iff }
  · have hset : wayBelowLower _ = wayBelowLower _ := congrArg Subtype.val hxy
    exact le_antisymm (wayBelowLower_subset_iff.mp hset.le)
      (wayBelowLower_subset_iff.mp hset.symm.le)
  · obtain ⟨x, hx⟩ : X.1 ∈ Set.range (wayBelowLower : L → Set L) :=
      upperApproxFamilySet_domainCFApproxSpace L ▸ X.2
    exact ⟨x, Subtype.ext hx⟩
/-- Underlying subset of `domainOrderIsoUpperApproxFamily L x` is `wayBelowLower x`. -/
@[simp] theorem coe_domainOrderIsoUpperApproxFamily_apply (L : Type u) [PartialOrder L]
    [Order.IsContinuousPreorder L] (x : L) :
    ((domainOrderIsoUpperApproxFamily L x :
      ↥(upperApproxFamilySet (domainCFApproxSpace L))) : Set L) = wayBelowLower x := rfl

/-- Any poset `L` order-isomorphic to `CFClosed S` for some CF-approximation space `S` is a
continuous domain. -/
theorem isContinuousDomain_of_orderIso_cfClosed {L : Type u} {U : Type v} [PartialOrder L]
    {S : CFApproxSpace U} (e : L ≃o CFClosed S) : IsContinuousDomain L :=
  (isContinuousDomain_iff_of_orderIso e).mpr (CFClosed.isContinuousDomain S)
/-- *Representation theorem for continuous domains via CF-approximation spaces*: a poset `L` in
`Type u` is a continuous domain if and only if there exists a CF-approximation space `S` on some
type `U : Type u` such that `L ≃o CFClosed S`. -/
theorem isContinuousDomain_iff_exists_cfApproxSpace {L : Type u} [PartialOrder L] :
    IsContinuousDomain L ↔
      ∃ (U : Type u) (S : CFApproxSpace U), Nonempty (L ≃o CFClosed S) :=
  ⟨fun hL ↦ let ⟨_, _⟩ := isContinuousDomain_iff.mp hL
      ⟨L, domainCFApproxSpace L, ⟨domainOrderIsoCFClosed L⟩⟩,
    fun ⟨_, _, ⟨e⟩⟩ ↦ isContinuousDomain_of_orderIso_cfClosed e⟩

end Papers.arxiv_2211_17099
