module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rafael Stekolshchik, "Extending Snow's
   algorithm for computations in the finite Weyl groups", arXiv:2212.03156 (v1),
   https://arxiv.org/abs/2212.03156, DOI: https://doi.org/10.1186/s13663-023-00755-w. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.RootSystem.WeightLattice
public import TauCeti.Algebra.Lie.HighestWeight.Existence
public import TauCeti.Algebra.Lie.HighestWeight.FiniteDimensional
public import TauCeti.Algebra.Lie.HighestWeight.Irreducible
public import TauCeti.LinearAlgebra.RootSystem.Chamber
public import TauCeti.LinearAlgebra.RootSystem.Coxeter.Length
public import TauCeti.LinearAlgebra.RootSystem.FundamentalDomain
public import TauCeti.LinearAlgebra.RootSystem.InvariantForm.Basic
public import TauCeti.LinearAlgebra.RootSystem.Inversions.Length
public import TauCeti.LinearAlgebra.RootSystem.LongestElement
public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.B.RankTwo
public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.Rational
public import TauCeti.LinearAlgebra.RootSystem.Weyl.Chamber
public import TauCeti.LinearAlgebra.RootSystem.Weyl.DominantIntegral

import TauCeti.LinearAlgebra.RootSystem.DominantCone

/-!
# Weight Lattices, Weyl Chambers, Coxeter Length, and Highest Weights

This module formalizes Appendix A of `arXiv:2212.03156v1`, establishing the foundational properties
of root systems, Weyl chambers, dominant weights, the dominance partial order, Coxeter length, the
longest Weyl-group element, Snow's coordinate reflection formula in the basis of fundamental
weights, Lie representation weight spaces, and Cartan's theorem of the highest weight under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2212_03156.mem_openDominantChamber_iff_posRoots`,
  `Papers.arxiv_2212_03156.mem_openDominantChamber_iff_negRoots`,
  `Papers.arxiv_2212_03156.coroot'_eq_two_mul_invariantForm_div`,
  `Papers.arxiv_2212_03156.coroot'_eq_invariantForm_of_root_length_two`: positivity and
  negativity characterizations of the open fundamental Weyl chamber, and normalization of coroot
  pairings against Weyl-invariant bilinear forms.
* `Papers.arxiv_2212_03156.existsUnique_smul_openWeylChambers`,
  `Papers.arxiv_2212_03156.weylGroupEquivOpenChambers`,
  `Papers.arxiv_2212_03156.card_weylGroup_eq_card_openWeylChambers`,
  `Papers.arxiv_2212_03156.existsUnique_mem_openWeylChambers`,
  `Papers.arxiv_2212_03156.existsUnique_mem_openWeylChambers_of_forall_coroot'_ne_zero`,
  `Papers.arxiv_2212_03156.existsUnique_orbit_inter_dominantChamber`: simple transitivity of
  the Weyl group on the open Weyl chambers, equality of cardinalities, unique open-chamber
  membership for regular weights, and the closed fundamental chamber as a strict fundamental
  domain.
* `Papers.arxiv_2212_03156.dominantWeightSet`, `Papers.arxiv_2212_03156.WeightLE`,
  `Papers.arxiv_2212_03156.IntegralWeightLE`,
  `Papers.arxiv_2212_03156.mem_dominantChamber_iff_forall_weylGroup_weightLE`,
  `Papers.arxiv_2212_03156.isDominantIntegral_iff_forall_weylGroup_integralWeightLE`,
  `Papers.arxiv_2212_03156.existsUnique_orbit_isDominantIntegral`: dominant integral weights,
  real and integral dominance partial orders, Weyl-orbit maximality, and uniqueness of the
  dominant integral representative in each Weyl orbit.
* `Papers.arxiv_2212_03156.coroot'_fundamentalWeightBasis`,
  `Papers.arxiv_2212_03156.existsUnique_zsmul_fundamentalWeightBasis`: Kronecker-delta pairing
  and unique integral expansion in the fundamental dominant weights.
* `Papers.arxiv_2212_03156.weylLength`,
  `Papers.arxiv_2212_03156.weylLength_eq_ncard_inversions`,
  `Papers.arxiv_2212_03156.weylLength_eq_ncard_posRoots_sent_to_negRoots`,
  `Papers.arxiv_2212_03156.weylLength_ofIdx_mul_of_inv_mem_posRoots`,
  `Papers.arxiv_2212_03156.weylLength_ofIdx_mul_of_inv_mem_negRoots`,
  `Papers.arxiv_2212_03156.weylGroupToPerm_longestElement_mem_negRoots`,
  `Papers.arxiv_2212_03156.image_weylGroupToPerm_longestElement_posRoots_eq_negRoots`,
  `Papers.arxiv_2212_03156.existsUnique_weylLength_eq_ncard_posRoots`: Coxeter length as the
  inversion count, the simple-reflection step law, sign reversal of positive roots under `w₀`,
  and uniqueness of the longest element `w₀`.
* `Papers.arxiv_2212_03156.weightCoords`,
  `Papers.arxiv_2212_03156.eq_sum_weightCoords_smul_fundamentalWeightBasis`,
  `Papers.arxiv_2212_03156.weightCoords_ofIdx_smul`,
  `Papers.arxiv_2212_03156.weightCoords_ofIdx_smul_of_isSymm_cartanMatrix`,
  `Papers.arxiv_2212_03156.weightCoords_reflection_B_two_ne_transposed`,
  `Papers.arxiv_2212_03156.root_B_two_ne_sum_transposed_cartanMatrix`,
  `Papers.arxiv_2212_03156.root_rationalRootSystem_B_two_ne_sum_transposed_cartanMatrix`:
  fundamental-weight coordinates, Snow's coordinate reflection formula across crystallographic
  root pairings, agreement with transposed indexing in the simply-laced case, and non-simply-laced
  `B₂` separation witnesses for both coordinate reflections and simple-root expansions.
* `Papers.arxiv_2212_03156.mem_weightSpace_iff_forall_cartan_smul`,
  `Papers.arxiv_2212_03156.mem_genWeightSpace_iff_forall_cartan_smul`,
  `Papers.arxiv_2212_03156.cartan_highest_weight_existsUnique`,
  `Papers.arxiv_2212_03156.cartan_highest_weight_isomorphic`,
  `Papers.arxiv_2212_03156.cartan_highest_weight_eq_of_equiv`,
  `Papers.arxiv_2212_03156.cartan_highest_weight_eq_of_nonempty_equiv`,
  `Papers.arxiv_2212_03156.cartan_highest_weight_nonempty_equiv_iff`,
  `Papers.arxiv_2212_03156.cartan_highest_weight_exists_irreducible`: simultaneous eigenspace
  characterization of representation weight spaces and Cartan's theorem of the highest weight
  (including the converse and full isomorphism equivalence).

## Source correspondence

* Appendix A (`App_weights.tex`, §A.1–§A.5):
  - §A.1 (, Eqs. ,
    , Theorem ):
    `mem_openDominantChamber_iff_posRoots`, `mem_openDominantChamber_iff_negRoots`,
    `openDominantChamber_invariantForm_iff`, `existsUnique_smul_openWeylChambers`,
    `weylGroupEquivOpenChambers`, `card_weylGroup_eq_card_openWeylChambers`,
    `regularWeight_iff_mem_iUnion_openWeylChamber`, `existsUnique_mem_openWeylChambers`,
    `existsUnique_mem_openWeylChambers_of_forall_coroot'_ne_zero`,
    `existsUnique_orbit_inter_dominantChamber`.
  - §A.2 (, Eq. , Eq. ,
    , Proposition , Eq. ,
    Proposition , ,
    Eq. ):
    `coroot'_eq_two_mul_invariantForm_div`, `coroot'_eq_invariantForm_of_root_length_two`,
    `root_mem_weightLattice`, `dominantWeightSet`, `mem_dominantWeightSet_iff_isDominantIntegral`,
    `not_forall_coroot'_nonneg_of_ne_zero`, `WeightLE`, `IntegralWeightLE`,
    `mem_dominantChamber_iff_forall_weylGroup_weightLE`,
    `isDominantIntegral_iff_forall_weylGroup_integralWeightLE`,
    `existsUnique_orbit_isDominantIntegral`, `coroot'_fundamentalWeightBasis`,
    `existsUnique_zsmul_fundamentalWeightBasis`.
  - §A.3 (, Theorem ,
    Proposition , , Eq. ,
    Eq. ):
    `ofIdx_smul_eq_sub_coroot'_smul_root`, `weylLength`, `weylLength_eq_ncard_inversions`,
    `weylLength_eq_ncard_posRoots_sent_to_negRoots`, `weylLength_eq_ncard_inversions_inv`,
    `weylLength_ofIdx_mul_of_inv_mem_posRoots`, `weylLength_ofIdx_mul_add_one_of_inv_mem_negRoots`,
    `weylLength_ofIdx_mul_of_inv_mem_negRoots`, `weylLength_longestElement`,
    `weylGroupToPerm_longestElement_mem_negRoots`,
    `image_weylGroupToPerm_longestElement_posRoots_eq_negRoots`,
    `existsUnique_weylLength_eq_ncard_posRoots`, `weightCoords`,
    `eq_sum_weightCoords_smul_fundamentalWeightBasis`, `weightCoords_root_eq_cartanMatrix`,
    `root_eq_sum_cartanRow_smul_fundamentalWeightBasis`, `weightCoords_ofIdx_smul`,
    `weightCoords_ofIdx_smul_of_isSymm_cartanMatrix`,
    `weightCoords_reflection_B_two_ne_transposed`,
    `root_B_two_ne_sum_transposed_cartanMatrix`,
    `root_rationalRootSystem_B_two_ne_sum_transposed_cartanMatrix`.
  - §A.4 & §A.5 (, Theorem ):
    `mem_weightSpace_iff_forall_cartan_smul`, `mem_genWeightSpace_iff_forall_cartan_smul`,
    `mem_rootSpace_iff_forall_cartan_bracket`, `IsModuleHighestWeight`,
    `cartan_highest_weight_existsUnique`, `cartan_highest_weight_maximality`,
    `cartan_highest_weight_isomorphic`, `cartan_highest_weight_eq_of_equiv`,
    `cartan_highest_weight_eq_of_nonempty_equiv`, `cartan_highest_weight_nonempty_equiv_iff`,
    `cartan_highest_weight_exists_irreducible`.

## Formalization Notes

* In §A.2 (`arXiv:2212.03156v1`, `App_weights.tex`), Eq. `(A.4)` writes
  the dominant-weight condition as `⟨λ, α⟩ ≥ 0` for all `α ∈ Φ`; since `-α ∈ Φ` whenever `α ∈ Φ`,
  literally requiring nonnegativity on all roots forces `⟨λ, α⟩ = 0` everywhere
  (`not_forall_coroot'_nonneg_of_ne_zero`), whereas the intended standard convention (used in
  Eq. `(A.6)`, , `\Lambda^+ = \Lambda \cap \overline{C}`) restricts
  nonnegativity to positive (equivalently simple) roots.
* In §A.3.3 (`arXiv:2212.03156v1`, `App_weights.tex`), Eq. `(A.10)` writes the fundamental-weight
  expansion of a simple root `α_j` as `α_j = ∑_{i=1}^l c_{ij} \bar{ω}_i` with
  `c_{ij} = ⟨α_i, α_j⟩` (`⟨x, β⟩ = 2(x, β)/(β, β)`). Since `m_i = ⟨λ, α_i⟩` by Eq. `(A.9)`,
  expanding `α_j` gives `α_j = ∑_{i=1}^l ⟨α_j, α_i⟩ \bar{ω}_i = ∑_{i=1}^l c_{ji} \bar{ω}_i`
  (using row `j` rather than column `j`), which agrees with Eq. `(A.10)` only when the Cartan
  matrix is symmetric; meanwhile Eq. `(A.11)` uses the row
  `\bar{c}_i = (c_{i1}, …, c_{il})` of `α_i`. In Mathlib's `RootPairing.Base.cartanMatrix`, entry
  `(i, j)` is `P.pairingIn ℤ i j = ⟨α_i, α_j^∨⟩ = c_{ij}`. We prove the general crystallographic
  identities `root_eq_sum_cartanRow_smul_fundamentalWeightBasis` and `weightCoords_ofIdx_smul`,
  together with the `B₂` witnesses `root_B_two_ne_sum_transposed_cartanMatrix`,
  `root_rationalRootSystem_B_two_ne_sum_transposed_cartanMatrix`, and
  `weightCoords_reflection_B_two_ne_transposed` separating row and column indexing on
  non-simply-laced root systems.
-/

public section

namespace Papers.arxiv_2212_03156

open Module Submodule Set

/-! ### Fundamental Weyl Chamber and Weyl-Invariant Bilinear Forms -/

/-- Normalization of a Weyl-invariant symmetric bilinear form against coroot pairings over a
field: `⟨x, α_i^∨⟩ = 2 B(x, α_i) / B(α_i, α_i)`. -/
theorem coroot'_eq_two_mul_invariantForm_div {ι K M N : Type*} [Field K]
    [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
    (P : RootPairing ι K M N) (B : P.InvariantForm) (i : ι) (x : M) :
    P.coroot' i x = 2 * B.form x (P.root i) / B.form (P.root i) (P.root i) := by
  rw [B.two_mul_apply_root x i, mul_div_cancel_right₀ _ (B.ne_zero i)]

section Chambers

variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] (P : RootPairing ι R M N)

/-- When a root `α_i` is normalized to squared length `B(α_i, α_i) = 2` (as in the standard
simply-laced normalization), its coroot pairing agrees directly with the invariant form
`B(x, α_i)`. -/
theorem coroot'_eq_invariantForm_of_root_length_two [IsDomain R] [CharZero R]
    (B : P.InvariantForm) {i : ι} (hlen : B.form (P.root i) (P.root i) = 2) (x : M) :
    P.coroot' i x = B.form x (P.root i) := by
  have h := B.two_mul_apply_root x i
  rw [hlen, mul_comm (P.coroot' i x) 2] at h
  exact mul_left_cancel₀ two_ne_zero h.symm

/-- For an ordered ring and a Weyl-invariant bilinear form taking positive values on all root
squares, positivity of the coroot pairing `0 < ⟨x, α_i^∨⟩` is equivalent to positivity of the
bilinear pairing `0 < B(x, α_i)`. -/
theorem coroot'_pos_iff_invariantForm_pos [LinearOrder R] [IsStrictOrderedRing R]
    (B : P.InvariantForm) {i : ι} (hpos : 0 < B.form (P.root i) (P.root i)) (x : M) :
    0 < P.coroot' i x ↔ 0 < B.form x (P.root i) := by
  have h := B.two_mul_apply_root x i
  constructor
  · intro hx
    exact pos_of_mul_pos_right (h ▸ mul_pos hx hpos) zero_le_two
  · intro hx
    exact pos_of_mul_pos_left (h ▸ mul_pos zero_lt_two hx) hpos.le

/-- Membership in the open fundamental Weyl chamber expressed via a positive Weyl-invariant
symmetric bilinear form: `x` lies in `openDominantChamber P b` if and only if `0 < B(x, α_i)` for
every simple root `α_i` (`i ∈ b.support`). -/
theorem openDominantChamber_invariantForm_iff [LinearOrder R] [IsStrictOrderedRing R]
    (b : P.Base) (B : P.InvariantForm)
    (hpos : ∀ i ∈ b.support, 0 < B.form (P.root i) (P.root i)) (x : M) :
    x ∈ RootPairing.openDominantChamber P b ↔
      ∀ i ∈ b.support, 0 < B.form x (P.root i) :=
  (RootPairing.mem_openDominantChamber P b x).trans
    (forall₂_congr fun i hi ↦ coroot'_pos_iff_invariantForm_pos P B (hpos i hi) x)

section PosNegEquiv

variable [LinearOrder R] [IsStrictOrderedRing R] [Finite ι]
  [P.IsCrystallographic] [P.IsReduced] [P.flip.IsReduced] (b : P.Base)

/-- Equivalence between the simple-root positivity defining the open fundamental Weyl chamber and
positivity on all positive roots `α ∈ Φ⁺`. -/
theorem mem_openDominantChamber_iff_posRoots (x : M) :
    (∀ i ∈ b.support, 0 < P.coroot' i x) ↔
      ∀ i ∈ TauCeti.posRoots P b, 0 < P.coroot' i x := by
  rw [← RootPairing.mem_openDominantChamber,
    RootPairing.mem_openDominantChamber_iff_forall_mem_posRoots]

/-- Equivalence between the simple-root positivity defining the open fundamental Weyl chamber and
negativity on all negative roots `α ∈ Φ⁻`. -/
theorem mem_openDominantChamber_iff_negRoots (x : M) :
    (∀ i ∈ b.support, 0 < P.coroot' i x) ↔
      ∀ i ∈ TauCeti.negRoots P b, P.coroot' i x < 0 := by
  rw [mem_openDominantChamber_iff_posRoots P b x]
  refine ⟨fun hpos i hi ↦ RootPairing.coroot'_neg_of_mem_negRoots P b
    ((RootPairing.mem_openDominantChamber_iff_forall_mem_posRoots P b).mpr hpos) hi,
    fun hneg i hi ↦ ?_⟩
  have hlt := hneg (P.reflectionPerm i i)
    ((TauCeti.reflectionPerm_self_mem_negRoots_iff_mem_posRoots P b i).mpr hi)
  rwa [P.coroot'_reflectionPerm_self, LinearMap.neg_apply, neg_lt_zero] at hlt

/-- Combined equivalence characterizing the open fundamental Weyl chamber simultaneously via
simple roots, positive roots, and negative roots. -/
theorem openDominantChamber_tfae (x : M) :
    List.TFAE
      [x ∈ RootPairing.openDominantChamber P b,
       ∀ i ∈ b.support, 0 < P.coroot' i x,
       ∀ i ∈ TauCeti.posRoots P b, 0 < P.coroot' i x,
       ∀ i ∈ TauCeti.negRoots P b, P.coroot' i x < 0] := by
  tfae_have 1 ↔ 2 := RootPairing.mem_openDominantChamber P b x
  tfae_have 2 ↔ 3 := mem_openDominantChamber_iff_posRoots P b x
  tfae_have 2 ↔ 4 := mem_openDominantChamber_iff_negRoots P b x
  tfae_finish

/-- Simple transitivity of the Weyl group on the open Weyl chambers: for any two open Weyl
chambers `C` and `D`, there exists a unique `w : P.weylGroup` carrying `C` to `D`. -/
theorem existsUnique_smul_openWeylChambers (C D : TauCeti.openWeylChambers P b) :
    ∃! w : P.weylGroup, w • C = D := by
  obtain ⟨w, hw⟩ := MulAction.exists_smul_eq P.weylGroup C D
  refine ⟨w, hw, fun v hv ↦ ?_⟩
  have hmem : w⁻¹ * v ∈ MulAction.stabilizer P.weylGroup C :=
    MulAction.mem_stabilizer_iff.mpr (by rw [mul_smul, hv, ← hw, inv_smul_smul])
  rw [TauCeti.openWeylChambers.stabilizer_eq_bot P b C, Subgroup.mem_bot] at hmem
  exact (eq_of_inv_mul_eq_one hmem).symm

/-- Canonical bijection between the Weyl group `P.weylGroup` and the set of open Weyl chambers
`TauCeti.openWeylChambers P b` given by translating the open fundamental chamber. -/
noncomputable def weylGroupEquivOpenChambers :
    P.weylGroup ≃ TauCeti.openWeylChambers P b :=
  TauCeti.weylGroupEquivOpenWeylChambers P b

/-- Applying `weylGroupEquivOpenChambers` to `w` yields `w • openDominantChamber`. -/
@[simp]
theorem coe_weylGroupEquivOpenChambers_apply (w : P.weylGroup) :
    (weylGroupEquivOpenChambers P b w : Set M) = TauCeti.openWeylChamber P b w :=
  TauCeti.weylGroupEquivOpenWeylChambers_apply P b w

/-- The order of the Weyl group equals the number of open Weyl chambers. -/
theorem card_weylGroup_eq_card_openWeylChambers :
    Nat.card P.weylGroup = Nat.card (TauCeti.openWeylChambers P b) :=
  Nat.card_congr (weylGroupEquivOpenChambers P b)

/-- The union of the open Weyl chambers is precisely the set of regular weights (the complement
`M \ ⋃_{α ∈ Φ} H_α` of the root hyperplanes). -/
theorem regularWeight_iff_mem_iUnion_openWeylChamber [P.IsRootSystem] (x : M) :
    RootPairing.IsRegularWeight P x ↔ x ∈ ⋃ w : P.weylGroup, TauCeti.openWeylChamber P b w := by
  rw [TauCeti.iUnion_openWeylChamber_eq_setOf_isRegularWeight P b, Set.mem_ofPred_eq]

/-- Every regular weight `x : M` of a finite reduced crystallographic root system over a linearly
ordered ring belongs to a unique open Weyl chamber `C : TauCeti.openWeylChambers P b`. -/
theorem existsUnique_mem_openWeylChambers [P.IsRootSystem] {x : M}
    (hx : RootPairing.IsRegularWeight P x) :
    ∃! C : TauCeti.openWeylChambers P b, x ∈ (C : Set M) := by
  obtain ⟨w, hw, huniq⟩ := TauCeti.existsUnique_mem_openWeylChamber P b hx
  refine ⟨weylGroupEquivOpenChambers P b w, ?_, fun C hC ↦ ?_⟩
  · dsimp only
    rwa [coe_weylGroupEquivOpenChambers_apply]
  · obtain ⟨v, rfl⟩ := (weylGroupEquivOpenChambers P b).surjective C
    rw [coe_weylGroupEquivOpenChambers_apply] at hC
    exact congrArg (weylGroupEquivOpenChambers P b) (huniq v hC)

/-- Explicit hyperplane-complement form of unique open-chamber membership: every vector `x : M`
lying off all root hyperplanes (`∀ i, P.coroot' i x ≠ 0`) belongs to a unique open Weyl chamber. -/
theorem existsUnique_mem_openWeylChambers_of_forall_coroot'_ne_zero [P.IsRootSystem] {x : M}
    (hx : ∀ i, P.coroot' i x ≠ 0) :
    ∃! C : TauCeti.openWeylChambers P b, x ∈ (C : Set M) :=
  existsUnique_mem_openWeylChambers P b ((RootPairing.isRegularWeight_iff P x).mpr hx)

/-- Strict fundamental-domain theorem for the closed fundamental Weyl chamber: every vector
`ξ : M` in the weight space of a root system is Weyl-conjugate to a unique point in the closed
dominant chamber `dominantChamber P b`. -/
theorem existsUnique_orbit_inter_dominantChamber [P.IsRootSystem] (ξ : M) :
    ∃! ν : M, ν ∈ MulAction.orbit P.weylGroup ξ ∩ RootPairing.dominantChamber P b :=
  TauCeti.existsUnique_mem_orbit_inter_dominantChamber P b ξ

end PosNegEquiv

end Chambers

/-! ### Dominant Weights, Partial Ordering, and Fundamental Dominant Weights -/

section DominantWeights

variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] (P : RootPairing ι R M N)

/-- Every root of a crystallographic root pairing belongs to the weight lattice `Λ`, confirming
the inclusion `Φ ⊆ Λ ⊆ M` where `Λ` is an additive subgroup (`ℤ`-submodule) of `M`. -/
theorem root_mem_weightLattice [P.IsCrystallographic] (i : ι) :
    P.root i ∈ P.weightLattice :=
  P.root_mem_weightLattice i

/-- The additive subgroup of integral weights `Λ ⊆ M` extracted from `P.weightLattice`. -/
def weightAddSubgroup : AddSubgroup M := P.weightLattice.toAddSubgroup

/-- Membership in `weightAddSubgroup` agrees with membership in `P.weightLattice`. -/
@[simp, grind =]
theorem mem_weightAddSubgroup {x : M} :
    x ∈ weightAddSubgroup P ↔ x ∈ P.weightLattice := Iff.rfl

/-- The set `Λ⁺ = Λ ∩ C̄` of dominant integral weights over a preordered coefficient ring, defined
as the intersection of `P.weightLattice` with `RootPairing.dominantChamber P b`. -/
def dominantWeightSet [Preorder R] (b : P.Base) : Set M :=
  (P.weightLattice : Set M) ∩ RootPairing.dominantChamber P b

/-- Definitional unfolding of `dominantWeightSet`. -/
lemma dominantWeightSet_def [Preorder R] (b : P.Base) :
    dominantWeightSet P b = (P.weightLattice : Set M) ∩ RootPairing.dominantChamber P b := (rfl)

/-- Membership in `dominantWeightSet P b` means integrality and simple-coroot nonnegativity. -/
@[simp, grind =]
theorem mem_dominantWeightSet [Preorder R] (b : P.Base) {x : M} :
    x ∈ dominantWeightSet P b ↔
      x ∈ P.weightLattice ∧ x ∈ RootPairing.dominantChamber P b := Iff.rfl

/-- Over a linearly ordered ring, `Λ⁺ = Λ ∩ C̄` coincides with `b.IsDominantIntegral`. -/
theorem mem_dominantWeightSet_iff_isDominantIntegral [LinearOrder R] [IsStrictOrderedRing R]
    (b : P.Base) {x : M} :
    x ∈ dominantWeightSet P b ↔ b.IsDominantIntegral x := by
  rw [mem_dominantWeightSet, b.mem_weightLattice_iff, RootPairing.mem_dominantChamber,
    b.isDominantIntegral_iff]
  constructor
  · rintro ⟨hint, hdom⟩ i hi
    obtain ⟨z, hz⟩ := hint ⟨i, hi⟩
    have hz0 : 0 ≤ z := Int.cast_nonneg_iff.mp (hz ▸ hdom i hi)
    exact ⟨z.toNat, by rw [hz, ← Int.cast_natCast, Int.toNat_of_nonneg hz0]⟩
  · intro hdom
    refine ⟨fun i ↦ ?_, fun i hi ↦ ?_⟩
    · obtain ⟨n, hn⟩ := hdom i i.2
      exact ⟨n, by simpa using hn⟩
    · obtain ⟨n, hn⟩ := hdom i hi
      exact hn ▸ Nat.cast_nonneg n

/-- In any root system over a linearly ordered ring, requiring `0 ≤ ⟨x, α^∨⟩` for *every* root
`α ∈ Φ` (both positive and negative) forces `x = 0`; in particular, no nonzero dominant weight
can pair nonnegatively with all roots simultaneously. -/
theorem not_forall_coroot'_nonneg_of_ne_zero [LinearOrder R] [IsOrderedAddMonoid R]
    [P.IsRootSystem] {x : M} (hx : x ≠ 0) :
    ¬ ∀ i : ι, 0 ≤ P.coroot' i x := by
  intro hall
  refine hx (P.eq_zero_iff_forall_coroot'_eq_zero.mpr fun i ↦ ?_)
  have hneg := hall (P.reflectionPerm i i)
  rw [P.coroot'_reflectionPerm_self, LinearMap.neg_apply, neg_nonneg] at hneg
  exact le_antisymm hneg (hall i)

/-- The cone of nonnegative scalar combinations of the positive roots over an ordered ring `R`:
`Submodule.span R≥0 (P.root '' posRoots P b)`. -/
def nonnegPosRootCone [PartialOrder R] [IsOrderedRing R] [CharZero R] (b : P.Base) :
    Submodule {c : R // 0 ≤ c} M :=
  Submodule.span {c : R // 0 ≤ c} (P.root '' TauCeti.posRoots P b)

/-- Over an ordered commutative ring of characteristic zero, the cone of nonnegative `R`-linear
combinations of positive roots coincides with the cone generated by simple roots. -/
theorem nonnegPosRootCone_eq_span_support [PartialOrder R] [IsOrderedRing R] [CharZero R]
    (b : P.Base) :
    nonnegPosRootCone P b = Submodule.span {c : R // 0 ≤ c} (P.root '' (b.support : Set ι)) := by
  refine le_antisymm (Submodule.span_le.mpr ?_)
    (Submodule.span_mono (Set.image_mono (TauCeti.support_subset_posRoots P b)))
  rintro _ ⟨i, hi, rfl⟩
  obtain ⟨f, -, hf⟩ := TauCeti.exists_root_eq_sum_nat_of_mem_posRoots P b hi
  rw [hf]
  exact Submodule.sum_mem _ fun j hj ↦
    AddSubmonoid.nsmul_mem _
      (Submodule.subset_span (s := P.root '' (b.support : Set ι)) ⟨j, hj, rfl⟩) (f j)

/-- **Dominance partial order on weights (`λ ≤ μ`)** with nonnegative scalar coefficients: `μ` is
higher than `λ` when `μ - λ` is a nonnegative `R`-linear combination of positive roots. -/
def WeightLE [PartialOrder R] [IsOrderedRing R] [CharZero R] (b : P.Base) (lam mu : M) : Prop :=
  mu - lam ∈ nonnegPosRootCone P b

/-- Definitional unfolding of `WeightLE`. -/
lemma weightLE_def [PartialOrder R] [IsOrderedRing R] [CharZero R] (b : P.Base) (lam mu : M) :
    WeightLE P b lam mu = (mu - lam ∈ nonnegPosRootCone P b) := (rfl)

/-- Characterization of `WeightLE P b lam mu` by nonnegative simple-root coordinates. -/
theorem weightLE_iff_exists_nonneg_support [PartialOrder R] [IsOrderedRing R] [CharZero R]
    (b : P.Base) {lam mu : M} :
    WeightLE P b lam mu ↔
      ∃ c : ι → R, (∀ i ∈ b.support, 0 ≤ c i) ∧ mu - lam = ∑ i ∈ b.support, c i • P.root i := by
  classical
  rw [WeightLE, nonnegPosRootCone_eq_span_support,
    Submodule.mem_span_image_finset_iff_exists_fun']
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨fun i ↦ if hi : i ∈ b.support then (c i : R) else 0,
      fun i hi ↦ by simp [hi, (c i).2], ?_⟩
    rw [← hc]
    exact Finset.sum_congr rfl fun i hi ↦ by simp [hi]
  · rintro ⟨c, hc, hsum⟩
    refine ⟨fun i ↦ ⟨if i ∈ b.support then c i else 0,
        by split_ifs with hi; exacts [hc i hi, le_rfl]⟩, ?_⟩
    rw [hsum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    change (if i ∈ b.support then c i else 0) • P.root i = c i • P.root i
    simp [hi]

/-- **Integral dominance partial order (`λ ≤_ℤ μ`)**: `μ - λ ∈ TauCeti.posRootCone P b`. -/
def IntegralWeightLE (b : P.Base) (lam mu : M) : Prop :=
  mu - lam ∈ TauCeti.posRootCone P b

/-- Definitional unfolding of `IntegralWeightLE`. -/
lemma integralWeightLE_def (b : P.Base) (lam mu : M) :
    IntegralWeightLE P b lam mu = (mu - lam ∈ TauCeti.posRootCone P b) := (rfl)

/-- Every integral dominance relation `IntegralWeightLE` implies `WeightLE`. -/
theorem IntegralWeightLE.toWeightLE [PartialOrder R] [IsOrderedRing R] [CharZero R]
    {b : P.Base} {lam mu : M} (h : IntegralWeightLE P b lam mu) :
    WeightLE P b lam mu := by
  obtain ⟨f, hf⟩ := (TauCeti.mem_posRootCone P b).mp h
  refine (weightLE_iff_exists_nonneg_support P b).mpr
    ⟨fun i ↦ (f i : R), fun i _ ↦ Nat.cast_nonneg (f i), ?_⟩
  rw [hf]
  exact Finset.sum_congr rfl fun i _ ↦ (Nat.cast_smul_eq_nsmul R (f i) (P.root i)).symm

section RealOrder

variable [PartialOrder R] [IsOrderedRing R] [CharZero R] (b : P.Base)

/-- Reflexivity of `WeightLE`. -/
@[refl]
theorem weightLE_refl (lam : M) : WeightLE P b lam lam := by
  rw [WeightLE, sub_self]
  exact Submodule.zero_mem _

/-- Transitivity of `WeightLE`. -/
theorem weightLE_trans {lam mu nu : M} (h₁ : WeightLE P b lam mu) (h₂ : WeightLE P b mu nu) :
    WeightLE P b lam nu := by
  rw [WeightLE] at h₁ h₂ ⊢
  exact sub_add_sub_cancel nu mu lam ▸ Submodule.add_mem _ h₂ h₁

/-- Antisymmetry of `WeightLE`: because the simple roots are linearly independent over `R`, the
nonnegative cone they span is pointed. -/
theorem weightLE_antisymm {lam mu : M} (h₁ : WeightLE P b lam mu) (h₂ : WeightLE P b mu lam) :
    lam = mu := by
  obtain ⟨c, hc, hsum₁⟩ := (weightLE_iff_exists_nonneg_support P b).mp h₁
  obtain ⟨d, hd, hsum₂⟩ := (weightLE_iff_exists_nonneg_support P b).mp h₂
  have hzero : ∑ i ∈ b.support, (c i + d i) • P.root i = 0 := by
    simp_rw [add_smul]
    rw [Finset.sum_add_distrib, ← hsum₁, ← hsum₂]
    abel
  have hcd := linearIndepOn_iff'.mp b.linearIndepOn_root b.support (fun i ↦ c i + d i)
    Set.Subset.rfl hzero
  have hc0 : ∀ i ∈ b.support, c i = 0 := fun i hi ↦
    le_antisymm ((le_add_of_nonneg_right (hd i hi)).trans_eq (hcd i hi)) (hc i hi)
  have hdiff : mu - lam = 0 :=
    hsum₁.trans (Finset.sum_eq_zero fun i hi ↦ by rw [hc0 i hi, zero_smul])
  exact (sub_eq_zero.mp hdiff).symm

end RealOrder

/-- Reflexivity of `IntegralWeightLE`. -/
@[refl]
theorem integralWeightLE_refl (b : P.Base) (lam : M) : IntegralWeightLE P b lam lam := by
  rw [IntegralWeightLE, sub_self]
  exact AddSubmonoid.zero_mem _

/-- Transitivity of `IntegralWeightLE`. -/
theorem integralWeightLE_trans {b : P.Base} {lam mu nu : M}
    (h₁ : IntegralWeightLE P b lam mu) (h₂ : IntegralWeightLE P b mu nu) :
    IntegralWeightLE P b lam nu := by
  rw [IntegralWeightLE] at h₁ h₂ ⊢
  exact sub_add_sub_cancel nu mu lam ▸ AddSubmonoid.add_mem _ h₂ h₁

/-- Antisymmetry of `IntegralWeightLE` in characteristic zero. -/
theorem integralWeightLE_antisymm [CharZero R] {b : P.Base} {lam mu : M}
    (h₁ : IntegralWeightLE P b lam mu) (h₂ : IntegralWeightLE P b mu lam) :
    lam = mu :=
  (sub_eq_zero.mp (TauCeti.eq_zero_of_add_eq_zero_of_mem_posRootCone P b h₁ h₂ (by abel))).symm

section DominanceOrderEquiv

private lemma sub_weylGroup_smul_mem_nonnegPosRootCone [LinearOrder R] [IsStrictOrderedRing R]
    [Finite ι] [P.IsCrystallographic] [P.IsReduced] (b : P.Base) {ξ : M}
    (hξ : ξ ∈ RootPairing.dominantChamber P b) (w : P.weylGroup) :
    ξ - w • ξ ∈ nonnegPosRootCone P b := by
  suffices h : ∀ n : ℕ, ∀ v : P.weylGroup, (TauCeti.inversions P b v).ncard = n →
      ξ - v • ξ ∈ nonnegPosRootCone P b from h _ w rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro v hv
    rcases eq_or_ne v 1 with rfl | hne
    · simp
    obtain ⟨i, hi, hmem⟩ := TauCeti.exists_mem_support_mem_inversions_of_ne_one P b hne
    have hipos : b.IsPos i := b.isPos_of_mem_support hi
    set u := v * RootPairing.weylGroup.ofIdx P i with hu
    have hlt : (TauCeti.inversions P b u).ncard < n :=
      hv ▸ hu ▸ TauCeti.ncard_inversions_mul_ofIdx_lt_of_mem P b v hmem
    have hvu : v = u * RootPairing.weylGroup.ofIdx P i := by
      rw [hu, mul_assoc, RootPairing.weylGroup.ofIdx_mul_self, mul_one]
    have hnotinv : i ∉ TauCeti.inversions P b u := by
      rw [← TauCeti.lt_ncard_inversions_mul_ofIdx_iff P b u hipos, ← hvu, hv]
      exact hlt
    have hupos : P.weylGroupToPerm u i ∈ TauCeti.posRoots P b :=
      (TauCeti.mem_posRoots P b _).mpr
        (by by_contra hc; exact hnotinv ((TauCeti.mem_inversions P b u i).mpr ⟨hipos, hc⟩))
    have hstep : ξ - v • ξ =
        (ξ - u • ξ) + P.coroot' i ξ • P.root (P.weylGroupToPerm u i) := by
      rw [hvu, mul_smul, RootPairing.weylGroup.ofIdx_smul, RootPairing.Equiv.reflection_smul,
        P.reflection_apply, smul_sub, smul_comm, P.weylGroup_apply_root]
      abel
    rw [hstep]
    exact Submodule.add_mem _ (ih _ hlt u rfl)
      (Submodule.smul_mem (nonnegPosRootCone P b)
        ⟨P.coroot' i ξ, (RootPairing.mem_dominantChamber P b ξ).mp hξ i hi⟩
        (Submodule.subset_span ⟨P.weylGroupToPerm u i, hupos, rfl⟩))

/-- **Characterization of dominant vectors via the partial order (`λ ≥ w(λ)` for all `w ∈ W`)**:
for a finite reduced crystallographic root pairing over a linearly ordered domain, `ξ : M` lies
in the closed dominant chamber if and only if `WeightLE P b (w • ξ) ξ` for every `w ∈ W`. -/
theorem mem_dominantChamber_iff_forall_weylGroup_weightLE [LinearOrder R] [IsStrictOrderedRing R]
    [Finite ι] [P.IsCrystallographic] [P.IsReduced] (b : P.Base) (ξ : M) :
    ξ ∈ RootPairing.dominantChamber P b ↔ ∀ w : P.weylGroup, WeightLE P b (w • ξ) ξ := by
  refine ⟨fun hξ w ↦ sub_weylGroup_smul_mem_nonnegPosRootCone P b hξ w, fun hmax ↦ ?_⟩
  rw [RootPairing.mem_dominantChamber]
  intro i hi
  obtain ⟨c, hc, hsum⟩ :=
    (weightLE_iff_exists_nonneg_support P b).mp (hmax (RootPairing.weylGroup.ofIdx P i))
  rw [RootPairing.weylGroup.ofIdx_smul, RootPairing.Equiv.reflection_smul,
    P.reflection_apply, sub_sub_cancel] at hsum
  classical
  have hsingle : P.coroot' i ξ • P.root i =
      ∑ j ∈ b.support, (if j = i then P.coroot' i ξ else 0) • P.root j := by
    rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [hj]) (fun hni ↦ absurd hi hni)]
    simp
  have hzero : ∑ j ∈ b.support,
      (c j - if j = i then P.coroot' i ξ else 0) • P.root j = 0 := by
    simp_rw [sub_smul]
    rw [Finset.sum_sub_distrib, ← hsum, ← hsingle, sub_self]
  have hcoeff := linearIndepOn_iff'.mp b.linearIndepOn_root b.support
    (fun j ↦ c j - if j = i then P.coroot' i ξ else 0) Set.Subset.rfl hzero i hi
  simp only [↓reduceIte, sub_eq_zero] at hcoeff
  exact hcoeff ▸ hc i hi

/-- Order-free integral counterpart of Weyl-orbit maximality: a weight `ξ` is dominant integral
(`b.IsDominantIntegral ξ`) if and only if `IntegralWeightLE P b (w • ξ) ξ` for all `w ∈ W`. -/
theorem isDominantIntegral_iff_forall_weylGroup_integralWeightLE [CharZero R] [IsDomain R]
    [Finite ι] [P.IsCrystallographic] [P.IsReduced] (b : P.Base) (ξ : M) :
    b.IsDominantIntegral ξ ↔ ∀ w : P.weylGroup, IntegralWeightLE P b (w • ξ) ξ := by
  rw [b.isDominantIntegral_iff]
  refine ⟨fun hdom w ↦ TauCeti.sub_weylGroup_smul_mem_posRootCone_of_dominantIntegral hdom w,
    fun hmax i hi ↦ ?_⟩
  obtain ⟨f, hf⟩ := (TauCeti.mem_posRootCone P b).mp (hmax (RootPairing.weylGroup.ofIdx P i))
  rw [RootPairing.weylGroup.ofIdx_smul, RootPairing.Equiv.reflection_smul,
    P.reflection_apply, sub_sub_cancel] at hf
  classical
  have hsingle : P.coroot' i ξ • P.root i =
      ∑ j ∈ b.support, (if j = i then P.coroot' i ξ else 0) • P.root j := by
    rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [hj]) (fun hni ↦ absurd hi hni)]
    simp
  have hzero : ∑ j ∈ b.support,
      ((f j : R) - if j = i then P.coroot' i ξ else 0) • P.root j = 0 := by
    simp_rw [sub_smul, Nat.cast_smul_eq_nsmul]
    rw [Finset.sum_sub_distrib, ← hf, ← hsingle, sub_self]
  have hcoeff := linearIndepOn_iff'.mp b.linearIndepOn_root b.support
    (fun j ↦ (f j : R) - if j = i then P.coroot' i ξ else 0) Set.Subset.rfl hzero i hi
  simp only [↓reduceIte, sub_eq_zero] at hcoeff
  exact ⟨f i, hcoeff.symm⟩

/-- **Existence and uniqueness of the dominant integral Weyl conjugate**: every integral weight
`ξ ∈ P.weightLattice` of a finite reduced crystallographic root system over a characteristic-zero
integral domain is Weyl-conjugate to a unique dominant integral weight. -/
theorem existsUnique_orbit_isDominantIntegral [CharZero R] [IsDomain R] [Finite ι]
    [P.IsCrystallographic] [P.IsReduced] [P.IsRootSystem] (b : P.Base) {ξ : M}
    (hξ : ξ ∈ P.weightLattice) :
    ∃! ν : M, ν ∈ MulAction.orbit P.weylGroup ξ ∧ b.IsDominantIntegral ν := by
  obtain ⟨w, hw⟩ := b.exists_weylGroup_smul_isDominantIntegral hξ
  refine ⟨w • ξ, ⟨MulAction.mem_orbit ξ w, hw⟩, ?_⟩
  rintro ν ⟨⟨v, rfl⟩, hν⟩
  have hrel : (v * w⁻¹) • (w • ξ) = v • ξ := by rw [mul_smul, inv_smul_smul]
  have hν' : ∀ i ∈ b.support, ∃ n : ℕ, P.coroot' i ((v * w⁻¹) • (w • ξ)) = (n : R) :=
    hrel.symm ▸ b.isDominantIntegral_iff.mp hν
  exact hrel.symm.trans
    (TauCeti.weylGroup_smul_eq_self_of_dominantIntegral (b.isDominantIntegral_iff.mp hw) hν')

end DominanceOrderEquiv

section FundamentalWeights

variable {P} [P.IsRootSystem] (b : P.Base)

/-- Kronecker-delta pairing characterizing the fundamental dominant weights:
`⟨ϖ_i, α_j^∨⟩ = δ_{i, j}` for all `i, j : b.support`. -/
@[scoped grind =]
theorem coroot'_fundamentalWeightBasis [DecidableEq ι] (i j : b.support) :
    P.coroot' j (b.fundamentalWeightBasis i) = if i = j then 1 else 0 :=
  b.toLinearMap_fundamentalWeightBasis_coroot i j

/-- Every integral weight `ξ ∈ P.weightLattice` over a characteristic-zero ring admits a unique
expansion as an integral linear combination of the fundamental dominant weights. -/
theorem existsUnique_zsmul_fundamentalWeightBasis [CharZero R] {ξ : M}
    (hξ : ξ ∈ P.weightLattice) :
    ∃! m : b.support → ℤ, ξ = ∑ i : b.support, m i • b.fundamentalWeightBasis i := by
  let ξ' : P.weightLattice := ⟨ξ, hξ⟩
  refine ⟨fun i ↦ b.weightLatticeBasis.repr ξ' i, ?_, fun m hm ↦ ?_⟩
  · have hsum := congrArg (P.weightLattice.subtype : P.weightLattice →ₗ[ℤ] M)
      (b.weightLatticeBasis.sum_repr ξ')
    rw [map_sum] at hsum
    simp only [map_zsmul, Submodule.subtype_apply, b.coe_weightLatticeBasis] at hsum
    exact hsum.symm
  · ext j
    apply Int.cast_injective (α := R)
    rw [b.weightLatticeBasis_repr ξ' j]
    change (m j : R) = P.coroot' j ξ
    classical
    rw [hm, map_sum]
    simp_rw [map_zsmul, coroot'_fundamentalWeightBasis, zsmul_eq_mul]
    rw [Finset.sum_eq_single j (fun i _ hij ↦ by simp [hij])
      (fun hnj ↦ absurd (Finset.mem_univ j) hnj)]
    simp

end FundamentalWeights

end DominantWeights

/-! ### Weyl Group Length, Longest Element, and Snow's Coordinate Reflection Formula -/

section WeylActionAndLength

variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] (P : RootPairing ι R M N)

/-- Action of a simple reflection `s_i` (`ofIdx P i`) on any vector `x ∈ M`:
`s_i(x) = x - ⟨x, α_i^∨⟩ α_i`. -/
theorem ofIdx_smul_eq_sub_coroot'_smul_root (i : ι) (x : M) :
    RootPairing.weylGroup.ofIdx P i • x = x - P.coroot' i x • P.root i := by
  rw [RootPairing.weylGroup.ofIdx_smul, RootPairing.Equiv.reflection_smul, P.reflection_apply]

section CoxeterLength

variable [Finite ι] [CharZero R] [IsDomain R] [P.IsCrystallographic] [P.IsReduced] (b : P.Base)

/-- **Coxeter length `l(w)`** of an element `w` of the Weyl group relative to the simple
reflections of `b`, defined via the marked Coxeter system `TauCeti.weylCoxeterSystem P b`. -/
noncomputable def weylLength (w : P.weylGroup) : ℕ :=
  (TauCeti.weylCoxeterSystem P b).length w

/-- Definitional unfolding of `weylLength`. -/
lemma weylLength_def (w : P.weylGroup) :
    weylLength P b w = (TauCeti.weylCoxeterSystem P b).length w := (rfl)

/-- The identity element of the Weyl group has Coxeter length `0`. -/
@[simp]
theorem weylLength_one : weylLength P b 1 = 0 :=
  (TauCeti.weylCoxeterSystem P b).length_one

/-- Every simple reflection `s_i` (`i ∈ b.support`) has Coxeter length `1`. -/
@[simp]
theorem weylLength_ofIdx {i : ι} (hi : i ∈ b.support) :
    weylLength P b (RootPairing.weylGroup.ofIdx P i) = 1 := by
  rw [weylLength, ← TauCeti.weylCoxeterSystem_simple P b ⟨i, hi⟩]
  exact (TauCeti.weylCoxeterSystem P b).length_simple ⟨i, hi⟩

/-- Coxeter length is invariant under taking inverses: `l(w⁻¹) = l(w)`. -/
@[simp]
theorem weylLength_inv (w : P.weylGroup) : weylLength P b w⁻¹ = weylLength P b w :=
  (TauCeti.weylCoxeterSystem P b).length_inv w

/-- **Length equals number of inversions**: the Coxeter length `l(w)` equals the cardinality of
`TauCeti.inversions P b w`. -/
theorem weylLength_eq_ncard_inversions (w : P.weylGroup) :
    weylLength P b w = (TauCeti.inversions P b w).ncard :=
  TauCeti.length_weylCoxeterSystem_eq P b w

/-- **Length equals the number of positive roots sent to negative roots under `w`**:
`l(w) = |{α ∈ Φ⁺ | w(α) ∈ Φ⁻}|`. -/
theorem weylLength_eq_ncard_posRoots_sent_to_negRoots (w : P.weylGroup) :
    weylLength P b w =
      {i ∈ TauCeti.posRoots P b | P.weylGroupToPerm w i ∈ TauCeti.negRoots P b}.ncard := by
  rw [weylLength_eq_ncard_inversions]
  congr 1
  ext i
  rw [TauCeti.mem_inversions, Set.mem_sep_iff, TauCeti.mem_posRoots, TauCeti.mem_negRoots]

/-- **Length also equals the number of positive roots whose `w⁻¹`-preimage is negative**:
`l(w) = |{α ∈ Φ⁺ | w⁻¹(α) ∈ Φ⁻}|`, matching the left-multiplication descent test. -/
theorem weylLength_eq_ncard_inversions_inv (w : P.weylGroup) :
    weylLength P b w =
      {i ∈ TauCeti.posRoots P b | P.weylGroupToPerm w⁻¹ i ∈ TauCeti.negRoots P b}.ncard := by
  rw [← weylLength_inv P b w, weylLength_eq_ncard_posRoots_sent_to_negRoots]

/-- **Simple-reflection length-step theorem (ascent case)**: if `i ∈ b.support` satisfies
`w⁻¹(α_i) ∈ Φ⁺`, then `l(s_i w) = l(w) + 1`. -/
theorem weylLength_ofIdx_mul_of_inv_mem_posRoots (w : P.weylGroup) {i : ι} (hi : i ∈ b.support)
    (hpos : P.weylGroupToPerm w⁻¹ i ∈ TauCeti.posRoots P b) :
    weylLength P b (RootPairing.weylGroup.ofIdx P i * w) = weylLength P b w + 1 := by
  rw [weylLength_eq_ncard_inversions, weylLength_eq_ncard_inversions,
    TauCeti.ncard_inversions_ofIdx_mul, ← TauCeti.ncard_inversions_inv P b w]
  refine TauCeti.ncard_inversions_mul_ofIdx_of_notMem P w⁻¹ b hi ?_
  rw [TauCeti.mem_inversions, not_and, not_not]
  exact fun _ ↦ (TauCeti.mem_posRoots P b _).mp hpos

/-- **Simple-reflection length-step theorem (additive descent case)**: if `i ∈ b.support`
satisfies `w⁻¹(α_i) ∈ Φ⁻`, then `l(s_i w) + 1 = l(w)`. -/
theorem weylLength_ofIdx_mul_add_one_of_inv_mem_negRoots (w : P.weylGroup) {i : ι}
    (hi : i ∈ b.support) (hneg : P.weylGroupToPerm w⁻¹ i ∈ TauCeti.negRoots P b) :
    weylLength P b (RootPairing.weylGroup.ofIdx P i * w) + 1 = weylLength P b w := by
  rw [weylLength_eq_ncard_inversions, weylLength_eq_ncard_inversions,
    TauCeti.ncard_inversions_ofIdx_mul, ← TauCeti.ncard_inversions_inv P b w]
  refine TauCeti.ncard_inversions_mul_ofIdx_of_mem P w⁻¹ b hi ?_
  rw [TauCeti.mem_inversions]
  exact ⟨b.isPos_of_mem_support hi, (TauCeti.mem_negRoots P b _).mp hneg⟩

/-- **Simple-reflection length-step theorem (subtractive descent case)**: if `i ∈ b.support`
satisfies `w⁻¹(α_i) ∈ Φ⁻`, then `1 ≤ l(w)` and `l(s_i w) = l(w) - 1`. -/
theorem weylLength_ofIdx_mul_of_inv_mem_negRoots (w : P.weylGroup) {i : ι} (hi : i ∈ b.support)
    (hneg : P.weylGroupToPerm w⁻¹ i ∈ TauCeti.negRoots P b) :
    1 ≤ weylLength P b w ∧
      weylLength P b (RootPairing.weylGroup.ofIdx P i * w) = weylLength P b w - 1 := by
  have hadd := weylLength_ofIdx_mul_add_one_of_inv_mem_negRoots P b w hi hneg
  omega

/-- For every `w : P.weylGroup`, the Coxeter length `l(w)` is bounded above by `|Φ⁺|`. -/
theorem weylLength_le_ncard_posRoots (w : P.weylGroup) :
    weylLength P b w ≤ (TauCeti.posRoots P b).ncard := by
  rw [weylLength_eq_ncard_inversions]
  exact TauCeti.ncard_inversions_le P b w

/-- The longest element `w₀ = TauCeti.longestElement P b` of a finite root system has Coxeter
length equal to the number of positive roots `|Φ⁺|`. -/
@[simp]
theorem weylLength_longestElement [P.IsRootSystem] :
    weylLength P b (TauCeti.longestElement P b) = (TauCeti.posRoots P b).ncard := by
  rw [weylLength_eq_ncard_inversions, TauCeti.ncard_inversions_longestElement]

/-- The longest element `w₀` of a finite root system sends every positive root `i ∈ Φ⁺` to a
negative root `w₀(i) ∈ Φ⁻`. -/
theorem weylGroupToPerm_longestElement_mem_negRoots [P.IsRootSystem] {i : ι}
    (hi : i ∈ TauCeti.posRoots P b) :
    P.weylGroupToPerm (TauCeti.longestElement P b) i ∈ TauCeti.negRoots P b :=
  TauCeti.mapsTo_posRoots_negRoots_longestElement P b hi

/-- The longest element `w₀` of a finite root system maps the set of positive roots bijectively
onto the set of negative roots: `w₀(Φ⁺) = Φ⁻`. -/
theorem image_weylGroupToPerm_longestElement_posRoots_eq_negRoots [P.IsRootSystem] :
    P.weylGroupToPerm (TauCeti.longestElement P b) '' TauCeti.posRoots P b =
      TauCeti.negRoots P b :=
  TauCeti.image_weylGroupToPerm_longestElement_posRoots P b

/-- **Uniqueness of the element of maximal length**: in the Weyl group of a finite root system,
`TauCeti.longestElement P b` is the unique element of maximal Coxeter length, and its length equals
the number of positive roots. -/
theorem existsUnique_weylLength_eq_ncard_posRoots [P.IsRootSystem] :
    ∃! w₀ : P.weylGroup,
      (∀ w : P.weylGroup, weylLength P b w ≤ weylLength P b w₀) ∧
        weylLength P b w₀ = (TauCeti.posRoots P b).ncard := by
  refine ⟨TauCeti.longestElement P b,
    ⟨fun w ↦ by rw [weylLength_longestElement]; exact weylLength_le_ncard_posRoots P b w,
     weylLength_longestElement P b⟩, ?_⟩
  rintro w ⟨hmax, -⟩
  have hle₁ := hmax (TauCeti.longestElement P b)
  have hle₂ := weylLength_le_ncard_posRoots P b w
  rw [weylLength_longestElement] at hle₁
  have heq : (TauCeti.inversions P b w).ncard = (TauCeti.posRoots P b).ncard := by
    rw [← weylLength_eq_ncard_inversions]
    omega
  exact TauCeti.eq_longestElement_iff_ncard_inversions.mpr heq

end CoxeterLength

/-! ### Snow's Coordinate Reflection Formula in Fundamental-Weight Coordinates -/

section SnowCoordinates

/-- **Fundamental-weight coordinates** `m = (m_j)_{j ∈ b.support}` of a vector `x ∈ M`, defined by
pairing `x` with each simple coroot: `m_j = ⟨x, α_j^∨⟩`. -/
def weightCoords (b : P.Base) (x : M) (j : b.support) : R :=
  P.coroot' j x

/-- Definitional unfolding of `weightCoords`. -/
lemma weightCoords_def (b : P.Base) (x : M) (j : b.support) :
    weightCoords P b x j = P.coroot' j x := (rfl)

/-- Pointwise evaluation of `weightCoords`. -/
@[simp, grind =]
theorem weightCoords_apply (b : P.Base) (x : M) (j : b.support) :
    weightCoords P b x j = P.coroot' j x := (rfl)

/-- Every vector `x` in the weight space of a root system expands in the basis of fundamental
dominant weights with coefficients `weightCoords P b x`:
`x = ∑_{i ∈ b.support} m_i ϖ_i`. -/
theorem eq_sum_weightCoords_smul_fundamentalWeightBasis [P.IsRootSystem] (b : P.Base) (x : M) :
    x = ∑ i : b.support, weightCoords P b x i • b.fundamentalWeightBasis i := by
  have h := b.fundamentalWeightBasis.sum_repr x
  simp only [b.fundamentalWeightBasis_repr] at h
  exact h.symm

/-- For a crystallographic root pairing, the fundamental-weight coordinates of the `i`-th simple
root `α_i` form the `i`-th row `(c_{i, j})_j` of the Cartan matrix `b.cartanMatrix`:
`weightCoords P b (P.root i) j = b.cartanMatrix i j`. -/
theorem weightCoords_root_eq_cartanMatrix [P.IsCrystallographic] (b : P.Base)
    (i j : b.support) :
    weightCoords P b (P.root i) j = (b.cartanMatrix i j : R) := by
  rw [weightCoords_apply, P.root_coroot'_eq_pairing, ← b.algebraMap_cartanMatrixIn_apply ℤ i j]
  rfl

/-- Expansion of the `i`-th simple root `α_i` in the basis of fundamental weights via the `i`-th
row of the Cartan matrix: `α_i = ∑_j c_{i, j} ϖ_j`. -/
theorem root_eq_sum_cartanRow_smul_fundamentalWeightBasis [P.IsRootSystem] [P.IsCrystallographic]
    (b : P.Base) (i : b.support) :
    P.root i = ∑ j : b.support, b.cartanMatrix i j • b.fundamentalWeightBasis j :=
  b.root_eq_sum_cartanMatrix_smul_fundamentalWeightBasis i

/-- **Snow's main coordinate formula (general pairing form)**: for any root pairing `P`, simple
root `i : b.support`, and weight `x : M`,
`weightCoords (s_i • x) j = weightCoords x j - weightCoords x i * P.pairing i j`. -/
theorem weightCoords_ofIdx_smul_pairing (b : P.Base) (i j : b.support) (x : M) :
    weightCoords P b (RootPairing.weylGroup.ofIdx P i • x) j =
      weightCoords P b x j - weightCoords P b x i * P.pairing i j := by
  rw [ofIdx_smul_eq_sub_coroot'_smul_root, weightCoords_apply, map_sub, map_smul,
    P.root_coroot'_eq_pairing, smul_eq_mul, weightCoords_apply, weightCoords_apply]

/-- **Snow's main coordinate formula (Cartan-matrix row form)**: for any crystallographic root
pairing `P` (both simply-laced and non-simply-laced), reflecting `x` across `α_i` subtracts
`m_i` times the `i`-th row of `b.cartanMatrix`:
`m(s_i(x))_j = m_j - m_i * C_{i, j}`. -/
theorem weightCoords_ofIdx_smul [P.IsCrystallographic] (b : P.Base) (i j : b.support) (x : M) :
    weightCoords P b (RootPairing.weylGroup.ofIdx P i • x) j =
      weightCoords P b x j - weightCoords P b x i * (b.cartanMatrix i j : R) := by
  rw [weightCoords_ofIdx_smul_pairing, ← b.algebraMap_cartanMatrixIn_apply ℤ i j]
  rfl

/-- Function-level form of Snow's coordinate reflection formula:
`weightCoords (s_i • x) = weightCoords x - m_i • row_i(C)`. -/
theorem weightCoords_ofIdx_smul_fun [P.IsCrystallographic] (b : P.Base) (i : b.support) (x : M) :
    weightCoords P b (RootPairing.weylGroup.ofIdx P i • x) =
      fun j ↦ weightCoords P b x j - weightCoords P b x i * (b.cartanMatrix i j : R) := by
  ext j
  exact weightCoords_ofIdx_smul P b i j x

/-- When the Cartan matrix `b.cartanMatrix` is symmetric (the simply-laced case, such as `A_n`,
`D_n`, `E_6`, `E_7`, `E_8`), row indexing `C_{i, j}` and column indexing `C_{j, i}` in Snow's
coordinate reflection formula coincide. -/
theorem weightCoords_ofIdx_smul_of_isSymm_cartanMatrix [P.IsCrystallographic] (b : P.Base)
    (hsym : b.cartanMatrix.IsSymm) (i j : b.support) (x : M) :
    weightCoords P b (RootPairing.weylGroup.ofIdx P i • x) j =
      weightCoords P b x j - weightCoords P b x i * (b.cartanMatrix j i : R) := by
  rw [weightCoords_ofIdx_smul, hsym.apply i j]

end SnowCoordinates

end WeylActionAndLength

section RankTwoB2Witness

open TauCeti.DynkinType

/-- **Non-simply-laced `B₂` Cartan-indexing witness**: on the rank-2 root datum
`typeBSimplyConnectedRootDatum 2` with Cartan matrix `!![2, -2; -1, 2]`, reflecting the dominant
weight `x = ![1, 1]` by `s₀` gives `j = 1` coordinate `1 - 1 * (-2) = 3` (using row entry
`C_{0, 1} = -2`), whereas the transposed entry `C_{1, 0} = -1` would give `1 - 1 * (-1) = 2 ≠ 3`. -/
theorem weightCoords_reflection_B_two_ne_transposed :
    let P := typeBSimplyConnectedRootDatum 2
    let b := typeBSimplyConnectedBase 2
    let i₀ : b.support := ⟨typeBSimpleIndex 2 0,
      by rw [typeBSimplyConnectedBase_two_support]; simp⟩
    let i₁ : b.support := ⟨typeBSimpleIndex 2 1,
      by rw [typeBSimplyConnectedBase_two_support]; simp⟩
    let x : Fin 2 → ℤ := ![1, 1]
    weightCoords P b (RootPairing.weylGroup.ofIdx P (i₀ : Fin (2 * 2 ^ 2)) • x) i₁ = 3 ∧
      weightCoords P b x i₁ - weightCoords P b x i₀ * b.cartanMatrix i₁ i₀ = 2 ∧
      weightCoords P b (RootPairing.weylGroup.ofIdx P (i₀ : Fin (2 * 2 ^ 2)) • x) i₁ ≠
        weightCoords P b x i₁ - weightCoords P b x i₀ * b.cartanMatrix i₁ i₀ := by
  set P := typeBSimplyConnectedRootDatum 2
  set b := typeBSimplyConnectedBase 2
  let i₀ : b.support := ⟨typeBSimpleIndex 2 0, by rw [typeBSimplyConnectedBase_two_support]; simp⟩
  let i₁ : b.support := ⟨typeBSimpleIndex 2 1, by rw [typeBSimplyConnectedBase_two_support]; simp⟩
  let x : Fin 2 → ℤ := ![1, 1]
  have hcor : ∀ (k : Fin 2) (v : Fin 2 → ℤ),
      P.coroot' (typeBSimpleIndex 2 k) v = v k := fun k v ↦ by
    rw [LinearMap.flip_apply, toLinearMap_typeBSimplyConnectedRootDatum,
      coroot_typeBSimpleIndex, dotProduct_single, mul_one]
  have hc01 : (b.cartanMatrix i₀ i₁ : ℤ) = -2 := by
    have h := b.algebraMap_cartanMatrixIn_apply ℤ i₀ i₁
    change b.cartanMatrix i₀ i₁ = P.pairing i₀ i₁ at h
    rw [h, ← RootPairing.root_coroot_eq_pairing, toLinearMap_typeBSimplyConnectedRootDatum]
    change (typeBSimplyConnectedRootDatum 2).root (typeBSimpleIndex 2 0) ⬝ᵥ
      (typeBSimplyConnectedRootDatum 2).coroot (typeBSimpleIndex 2 1) = -2
    rw [root_typeBSimpleIndex, coroot_typeBSimpleIndex]
    decide
  have hc10 : (b.cartanMatrix i₁ i₀ : ℤ) = -1 := by
    have h := b.algebraMap_cartanMatrixIn_apply ℤ i₁ i₀
    change b.cartanMatrix i₁ i₀ = P.pairing i₁ i₀ at h
    rw [h, ← RootPairing.root_coroot_eq_pairing, toLinearMap_typeBSimplyConnectedRootDatum]
    change (typeBSimplyConnectedRootDatum 2).root (typeBSimpleIndex 2 1) ⬝ᵥ
      (typeBSimplyConnectedRootDatum 2).coroot (typeBSimpleIndex 2 0) = -1
    rw [root_typeBSimpleIndex, coroot_typeBSimpleIndex]
    decide
  have hrefl : weightCoords P b (RootPairing.weylGroup.ofIdx P (i₀ : Fin (2 * 2 ^ 2)) • x) i₁ =
      weightCoords P b x i₁ - weightCoords P b x i₀ * (b.cartanMatrix i₀ i₁ : ℤ) :=
    weightCoords_ofIdx_smul P b i₀ i₁ x
  change weightCoords P b (RootPairing.weylGroup.ofIdx P (i₀ : Fin (2 * 2 ^ 2)) • x) i₁ = 3 ∧
    weightCoords P b x i₁ - weightCoords P b x i₀ * b.cartanMatrix i₁ i₀ = 2 ∧
    weightCoords P b (RootPairing.weylGroup.ofIdx P (i₀ : Fin (2 * 2 ^ 2)) • x) i₁ ≠
      weightCoords P b x i₁ - weightCoords P b x i₀ * b.cartanMatrix i₁ i₀
  rw [hrefl, hc01, hc10, weightCoords_apply, weightCoords_apply]
  change P.coroot' (typeBSimpleIndex 2 1) x - P.coroot' (typeBSimpleIndex 2 0) x * (-2) = 3 ∧
    P.coroot' (typeBSimpleIndex 2 1) x - P.coroot' (typeBSimpleIndex 2 0) x * (-1) = 2 ∧ _
  rw [hcor 1 x, hcor 0 x]
  decide

/-- **Direct `B₂` simple-root expansion witness**: on `typeBSimplyConnectedRootDatum 2` (whose
character lattice `Fin 2 → ℤ` is written in fundamental-weight coordinates `Pi.single k 1`), the
long simple root `α₀` equals `![2, -2]`, matching its Cartan-row expansion
`∑ k, C_{0, k} • e_k = ![2, -2]`, whereas the transposed column sum `∑ k, C_{k, 0} • e_k`
(`fun k ↦ C_{k, 0}`) equals `![2, -1] ≠ α₀`. -/
theorem root_B_two_ne_sum_transposed_cartanMatrix :
    let P := typeBSimplyConnectedRootDatum 2
    let b := typeBSimplyConnectedBase 2
    let idx : Fin 2 → b.support := fun k ↦
      ⟨typeBSimpleIndex 2 k, by
        rw [typeBSimplyConnectedBase_two_support]
        fin_cases k <;> simp [b2Index_zero, b2Index_one]⟩
    let i₀ : b.support := idx 0
    P.root (i₀ : Fin (2 * 2 ^ 2)) = ![2, -2] ∧
      (∑ k : Fin 2, b.cartanMatrix i₀ (idx k) • (Pi.single k 1 : Fin 2 → ℤ)) =
        P.root (i₀ : Fin (2 * 2 ^ 2)) ∧
      (fun k : Fin 2 ↦ b.cartanMatrix (idx k) i₀) = ![2, -1] ∧
      (∑ k : Fin 2, b.cartanMatrix (idx k) i₀ • (Pi.single k 1 : Fin 2 → ℤ)) = ![2, -1] ∧
      P.root (i₀ : Fin (2 * 2 ^ 2)) ≠
        ∑ k : Fin 2, b.cartanMatrix (idx k) i₀ • (Pi.single k 1 : Fin 2 → ℤ) := by
  set P := typeBSimplyConnectedRootDatum 2
  set b := typeBSimplyConnectedBase 2
  let idx : Fin 2 → b.support := fun k ↦
    ⟨typeBSimpleIndex 2 k, by
      rw [typeBSimplyConnectedBase_two_support]
      fin_cases k <;> simp [b2Index_zero, b2Index_one]⟩
  let i₀ : b.support := idx 0
  have hc : ∀ r s : Fin 2, b.cartanMatrix (idx r) (idx s) = CartanMatrix.B 2 r s := fun r s ↦ by
    have h := b.algebraMap_cartanMatrixIn_apply ℤ (idx r) (idx s)
    change b.cartanMatrix (idx r) (idx s) =
      P.pairing (typeBSimpleIndex 2 r) (typeBSimpleIndex 2 s) at h
    exact h.trans (pairing_typeBSimpleIndex r s)
  have hroot : P.root (i₀ : Fin (2 * 2 ^ 2)) = ![2, -2] := by
    have hi₀ : (i₀ : Fin (2 * 2 ^ 2)) = b2Index 0 := b2Index_zero.symm
    rw [hi₀, root_b2Index]
    decide
  have hrow : (∑ k : Fin 2, b.cartanMatrix i₀ (idx k) • (Pi.single k 1 : Fin 2 → ℤ)) =
      ![2, -2] := by
    rw [Fin.sum_univ_two, show i₀ = idx 0 from rfl, hc 0 0, hc 0 1]
    decide
  have hcol_fun : (fun k : Fin 2 ↦ b.cartanMatrix (idx k) i₀) = ![2, -1] := by
    funext k
    fin_cases k <;> rw [show i₀ = idx 0 from rfl, hc] <;> decide
  have hcol : (∑ k : Fin 2, b.cartanMatrix (idx k) i₀ • (Pi.single k 1 : Fin 2 → ℤ)) =
      ![2, -1] := by
    rw [Fin.sum_univ_two, show i₀ = idx 0 from rfl, hc 0 0, hc 1 0]
    decide
  refine ⟨hroot, hrow.trans hroot.symm, hcol_fun, hcol, ?_⟩
  rw [hroot, hcol]
  decide

/-- **Non-simply-laced `B₂` simple-root expansion witness in `fundamentalWeightBasis`**: on the
rational `B₂` root system `(B 2).rationalRootSystem (by decide)`, the simple root `α₀` equals the
Cartan-row combination `∑ k, C_{0, k} • ϖ_k`, and is unequal to the transposed Cartan-column
combination `∑ k, C_{k, 0} • ϖ_k`. -/
theorem root_rationalRootSystem_B_two_ne_sum_transposed_cartanMatrix :
    let ht : (B 2).Valid := by decide
    let P := (B 2).rationalRootSystem ht
    let b := (B 2).rationalBase ht
    let i₀ : b.support := (B 2).simpleSupportEquiv ht (0 : Fin 2)
    P.root i₀ = ∑ k : b.support, b.cartanMatrix i₀ k • b.fundamentalWeightBasis k ∧
      P.root i₀ ≠ ∑ k : b.support, b.cartanMatrix k i₀ • b.fundamentalWeightBasis k := by
  have ht : (B 2).Valid := by decide
  set P := (B 2).rationalRootSystem ht
  set b := (B 2).rationalBase ht
  set e := (B 2).simpleSupportEquiv ht
  set i₀ : b.support := e (0 : Fin 2)
  set i₁ : b.support := e (1 : Fin 2)
  refine ⟨root_eq_sum_cartanRow_smul_fundamentalWeightBasis P b i₀, fun heq ↦ ?_⟩
  have hcor := congrArg (P.coroot' i₁) heq
  have hlhs : P.coroot' i₁ (P.root i₀) = ((B 2).cartanMatrix (0 : Fin 2) (1 : Fin 2) : ℚ) := by
    rw [← weightCoords_apply P b, weightCoords_root_eq_cartanMatrix,
      cartanMatrix_rationalBase (B 2) ht (0 : Fin 2) (1 : Fin 2)]
  have hrhs : P.coroot' i₁ (∑ k : b.support, b.cartanMatrix k i₀ • b.fundamentalWeightBasis k) =
      ((B 2).cartanMatrix (1 : Fin 2) (0 : Fin 2) : ℚ) := by
    classical
    rw [map_sum]
    simp_rw [map_zsmul, coroot'_fundamentalWeightBasis, zsmul_eq_mul]
    rw [Finset.sum_eq_single i₁
      (fun k _ hk ↦ by rw [ite_eq_right_of_eq_false _ _ (eq_false hk), mul_zero])
      (fun hni ↦ absurd (Finset.mem_univ i₁) hni)]
    simp only [↓reduceIte, mul_one]
    exact congrArg Int.cast (cartanMatrix_rationalBase (B 2) ht (1 : Fin 2) (0 : Fin 2))
  rw [hlhs, hrhs] at hcor
  have hmat : (B 2).cartanMatrix (0 : Fin 2) (1 : Fin 2) =
      (B 2).cartanMatrix (1 : Fin 2) (0 : Fin 2) :=
    Int.cast_injective hcor
  rw [cartanMatrix_B] at hmat
  revert hmat
  decide

end RankTwoB2Witness

/-! ### Representation Weight Spaces and Cartan's Theorem of Highest Weight -/

section HighestWeightTheory

open LieAlgebra LieModule

/-- Membership in `LieModule.weightSpace M χ` for any Lie algebra `L`, Lie subalgebra `H`, and
`L`-module `M` is the simultaneous eigenvector condition `{x ∈ M | ∀ h ∈ H, h • x = χ(h) • x}`. -/
theorem mem_weightSpace_iff_forall_cartan_smul {K L M : Type*} [Field K] [LieRing L]
    [LieAlgebra K L] {H : LieSubalgebra K L} [AddCommGroup M] [Module K M]
    [LieRingModule L M] [LieModule K L M] (χ : H → K) (x : M) :
    x ∈ weightSpace M χ ↔ ∀ h : H, ⁅(h : L), x⁆ = χ h • x := by
  rw [mem_weightSpace]
  simp

variable {K L : Type*} [Field K] [CharZero K] [IsAlgClosed K]
  [LieRing L] [LieAlgebra K L] [IsKilling K L] [FiniteDimensional K L]
  {H : LieSubalgebra K L} [H.IsCartanSubalgebra]
  (b : (IsKilling.rootSystem H).Base)

/-- For a finite-dimensional representation `M` of a finite-dimensional Killing-semisimple Lie
algebra `L`, generalized weight spaces coincide with honest simultaneous eigenspaces:
`x ∈ genWeightSpace M χ ↔ ∀ h : H, ⁅(h : L), x⁆ = χ h • x`. -/
theorem mem_genWeightSpace_iff_forall_cartan_smul {M : Type*} [AddCommGroup M] [Module K M]
    [LieRingModule L M] [LieModule K L M] [FiniteDimensional K M] (χ : H → K) (x : M) :
    x ∈ genWeightSpace M χ ↔ ∀ h : H, ⁅(h : L), x⁆ = χ h • x :=
  TauCeti.mem_genWeightSpace_iff_forall_lie_eq_smul

/-- Root spaces of `L` with respect to `H` are the nonzero adjoint weight spaces characterized by
`[h, x] = α(h) x` for all `h ∈ H`. -/
theorem mem_rootSpace_iff_forall_cartan_bracket (α : H.root) (x : L) :
    x ∈ rootSpace H (α : H → K) ↔ ∀ h : H, ⁅(h : L), x⁆ = (α : H → K) h • x :=
  TauCeti.mem_genWeightSpace_iff_forall_lie_eq_smul

/-- Compatibility bridge between `TauCeti.IsDominantIntegral b lam` on `Module.Dual K H` and the
general root-pairing predicate `(IsKilling.rootSystem H).Base.IsDominantIntegral`. -/
theorem isDominantIntegral_iff_base_isDominantIntegral (lam : Dual K H) :
    TauCeti.IsDominantIntegral b lam ↔ b.IsDominantIntegral lam := by
  rw [TauCeti.isDominantIntegral_iff, b.isDominantIntegral_iff]
  refine forall₂_congr fun i _ ↦ exists_congr fun n ↦ ?_
  rw [TauCeti.rootSystem_coroot'_apply]

/-- **Partial-order highest weight predicate** on a representation `M`: a linear functional
`lam : Module.Dual K H` is a highest weight of `M` in the dominance order if `lam` is a weight of
`M` (`genWeightSpace M lam ≠ ⊥`) and every weight `mu` of `M` satisfies
`IntegralWeightLE (IsKilling.rootSystem H) b mu lam` (i.e. `lam - mu ∈ Q⁺`). -/
def IsModuleHighestWeight (M : Type*) [AddCommGroup M] [Module K M] [LieRingModule L M]
    [LieModule K L M] (lam : Dual K H) : Prop :=
  genWeightSpace M (lam : H → K) ≠ ⊥ ∧
    ∀ χ : H → K, genWeightSpace M χ ≠ ⊥ →
      ∃ nu ∈ TauCeti.posRootCone (IsKilling.rootSystem H) b,
        ((lam - nu : Dual K H) : H → K) = χ

/-- Definitional unfolding of `IsModuleHighestWeight`. -/
lemma isModuleHighestWeight_def (M : Type*) [AddCommGroup M] [Module K M] [LieRingModule L M]
    [LieModule K L M] (lam : Dual K H) :
    IsModuleHighestWeight b M lam =
      (genWeightSpace M (lam : H → K) ≠ ⊥ ∧
        ∀ χ : H → K, genWeightSpace M χ ≠ ⊥ →
          ∃ nu ∈ TauCeti.posRootCone (IsKilling.rootSystem H) b,
            ((lam - nu : Dual K H) : H → K) = χ) := (rfl)

/-- On a finite-dimensional irreducible `L`-module `M`, possessing a highest weight vector of
weight `lam` is equivalent to `lam` being the partial-order highest weight of `M`. -/
theorem exists_isHighestWeightVector_iff_isModuleHighestWeight {M : Type*} [AddCommGroup M]
    [Module K M] [LieRingModule L M] [LieModule K L M] [FiniteDimensional K M]
    [LieModule.IsIrreducible K L M] (lam : Dual K H) :
    (∃ v : M, TauCeti.IsHighestWeightVector b lam v) ↔ IsModuleHighestWeight b M lam := by
  constructor
  · rintro ⟨v, hv⟩
    have hgen : LieSubmodule.lieSpan K L {v} = ⊤ :=
      TauCeti.lieSpan_singleton_eq_top_of_ne_zero hv.ne_zero
    exact ⟨hv.genWeightSpace_ne_bot, fun χ hχ ↦
      TauCeti.exists_sub_eq_of_genWeightSpace_ne_bot_of_isHighestWeightVector_of_lieSpan_eq_top
        hv hgen hχ⟩
  · rintro ⟨hne, hmax⟩
    rw [ne_eq, ← LieSubmodule.toSubmodule_eq_bot] at hne
    obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    rw [LieSubmodule.mem_toSubmodule] at hv
    refine ⟨v, TauCeti.isHighestWeightVector_of_forall_genWeightSpace_add_eq_bot b
      (fun α hα ↦ ?_) hv hv0⟩
    by_contra hbot
    obtain ⟨nu, hnu, heq⟩ := hmax ((α : H → K) + (lam : H → K)) hbot
    have hcoe : (((IsKilling.rootSystem H).root α + lam : Dual K H) : H → K) =
        (α : H → K) + (lam : H → K) := by ext h; simp
    have hdual : lam - nu = (IsKilling.rootSystem H).root α + lam :=
      DFunLike.coe_injective (heq.trans hcoe.symm)
    have hsum : (IsKilling.rootSystem H).root α + nu = 0 := by
      calc (IsKilling.rootSystem H).root α + nu
          = ((IsKilling.rootSystem H).root α + lam) - (lam - nu) := by abel
        _ = 0 := by rw [hdual, sub_self]
    exact TauCeti.root_add_ne_zero_of_mem_posRoots_of_mem_posRootCone (IsKilling.rootSystem H) b
      hα hnu hsum

/-- **Existence and uniqueness of the highest weight**: every finite-dimensional irreducible
representation `M` of `L` has a unique highest weight `lam : Module.Dual K H` (characterized both
by highest-weight vectors and by partial-order maximality `IsModuleHighestWeight`), and `lam` is
dominant integral. -/
theorem cartan_highest_weight_existsUnique (M : Type*) [AddCommGroup M] [Module K M]
    [LieRingModule L M] [LieModule K L M] [FiniteDimensional K M]
    [LieModule.IsIrreducible K L M] :
    ∃! lam : Dual K H, IsModuleHighestWeight b M lam ∧ TauCeti.IsDominantIntegral b lam := by
  obtain ⟨lam, ⟨hdom, v, hv⟩, huniq⟩ :=
    TauCeti.existsUnique_isDominantIntegral_highestWeight_of_finiteDimensional_irreducible
      (M := M) b
  refine ⟨lam, ⟨(exists_isHighestWeightVector_iff_isModuleHighestWeight b lam).mp ⟨v, hv⟩, hdom⟩,
    ?_⟩
  rintro mu ⟨hmu, hdom_mu⟩
  obtain ⟨w, hw⟩ := (exists_isHighestWeightVector_iff_isModuleHighestWeight b mu).mpr hmu
  exact huniq mu ⟨hdom_mu, w, hw⟩

/-- **Dominance-order maximality of the highest weight**: if `v` is a highest weight vector of
weight `lam` in an irreducible finite-dimensional `L`-module `M`, then every weight
`χ : Weight K H M` of `M` satisfies `IntegralWeightLE (IsKilling.rootSystem H) b χ lam`. -/
theorem cartan_highest_weight_maximality {M : Type*} [AddCommGroup M] [Module K M]
    [LieRingModule L M] [LieModule K L M] [FiniteDimensional K M]
    [LieModule.IsIrreducible K L M] {lam : Dual K H} {v : M}
    (hv : TauCeti.IsHighestWeightVector b lam v) (χ : Weight K H M) :
    IntegralWeightLE (IsKilling.rootSystem H) b (χ : Dual K H) lam := by
  have hgen : LieSubmodule.lieSpan K L {v} = ⊤ :=
    TauCeti.lieSpan_singleton_eq_top_of_ne_zero hv.ne_zero
  have hne : genWeightSpace M ((χ : Dual K H) : H → K) ≠ ⊥ := by
    have hcoe : ((χ : Dual K H) : H → K) = (χ : H → K) := by ext h; simp
    exact hcoe ▸ χ.genWeightSpace_ne_bot
  exact
    TauCeti.sub_mem_posRootCone_of_genWeightSpace_ne_bot_of_isHighestWeightVector_of_lieSpan_eq_top
      hv hgen hne

/-- **Isomorphism of irreducible modules with equal highest weights**: any two finite-dimensional
irreducible `L`-modules `M₁` and `M₂` having the same highest weight `lam` are isomorphic as
`L`-modules. -/
theorem cartan_highest_weight_isomorphic {M₁ M₂ : Type*}
    [AddCommGroup M₁] [Module K M₁] [LieRingModule L M₁] [LieModule K L M₁]
    [FiniteDimensional K M₁] [LieModule.IsIrreducible K L M₁]
    [AddCommGroup M₂] [Module K M₂] [LieRingModule L M₂] [LieModule K L M₂]
    [FiniteDimensional K M₂] [LieModule.IsIrreducible K L M₂]
    {lam : Dual K H} (h₁ : IsModuleHighestWeight b M₁ lam)
    (h₂ : IsModuleHighestWeight b M₂ lam) :
    Nonempty (M₁ ≃ₗ⁅K,L⁆ M₂) := by
  obtain ⟨v₁, hv₁⟩ := (exists_isHighestWeightVector_iff_isModuleHighestWeight b lam).mpr h₁
  obtain ⟨v₂, hv₂⟩ := (exists_isHighestWeightVector_iff_isModuleHighestWeight b lam).mpr h₂
  exact TauCeti.nonempty_lieModuleEquiv_of_isHighestWeightVector hv₁ hv₂

/-- **Equality of highest weights from an `L`-module isomorphism**: if `M₁` and `M₂` are
finite-dimensional irreducible `L`-modules with highest weights `lam₁` and `lam₂` and
`e : M₁ ≃ₗ⁅K,L⁆ M₂` is an `L`-module equivalence, then `lam₁ = lam₂`. -/
theorem cartan_highest_weight_eq_of_equiv {M₁ M₂ : Type*}
    [AddCommGroup M₁] [Module K M₁] [LieRingModule L M₁] [LieModule K L M₁]
    [FiniteDimensional K M₁] [LieModule.IsIrreducible K L M₁]
    [AddCommGroup M₂] [Module K M₂] [LieRingModule L M₂] [LieModule K L M₂]
    [FiniteDimensional K M₂] [LieModule.IsIrreducible K L M₂]
    {lam₁ lam₂ : Dual K H} (h₁ : IsModuleHighestWeight b M₁ lam₁)
    (h₂ : IsModuleHighestWeight b M₂ lam₂) (e : M₁ ≃ₗ⁅K,L⁆ M₂) :
    lam₁ = lam₂ := by
  obtain ⟨v₁, hv₁⟩ := (exists_isHighestWeightVector_iff_isModuleHighestWeight b lam₁).mpr h₁
  obtain ⟨v₂, hv₂⟩ := (exists_isHighestWeightVector_iff_isModuleHighestWeight b lam₂).mpr h₂
  exact (hv₁.congr e).unique_of_isIrreducible hv₂

/-- **Converse of highest-weight isomorphism**: isomorphic finite-dimensional irreducible
`L`-modules `M₁` and `M₂` with highest weights `lam₁` and `lam₂` satisfy `lam₁ = lam₂`. -/
theorem cartan_highest_weight_eq_of_nonempty_equiv {M₁ M₂ : Type*}
    [AddCommGroup M₁] [Module K M₁] [LieRingModule L M₁] [LieModule K L M₁]
    [FiniteDimensional K M₁] [LieModule.IsIrreducible K L M₁]
    [AddCommGroup M₂] [Module K M₂] [LieRingModule L M₂] [LieModule K L M₂]
    [FiniteDimensional K M₂] [LieModule.IsIrreducible K L M₂]
    {lam₁ lam₂ : Dual K H} (h₁ : IsModuleHighestWeight b M₁ lam₁)
    (h₂ : IsModuleHighestWeight b M₂ lam₂) (hequiv : Nonempty (M₁ ≃ₗ⁅K,L⁆ M₂)) :
    lam₁ = lam₂ :=
  let ⟨e⟩ := hequiv
  cartan_highest_weight_eq_of_equiv b h₁ h₂ e

/-- **Classification of finite-dimensional irreducible `L`-modules by highest weight**: two
finite-dimensional irreducible `L`-modules `M₁` and `M₂` with highest weights `lam₁` and `lam₂`
are isomorphic as `L`-modules if and only if `lam₁ = lam₂`. -/
theorem cartan_highest_weight_nonempty_equiv_iff {M₁ M₂ : Type*}
    [AddCommGroup M₁] [Module K M₁] [LieRingModule L M₁] [LieModule K L M₁]
    [FiniteDimensional K M₁] [LieModule.IsIrreducible K L M₁]
    [AddCommGroup M₂] [Module K M₂] [LieRingModule L M₂] [LieModule K L M₂]
    [FiniteDimensional K M₂] [LieModule.IsIrreducible K L M₂]
    {lam₁ lam₂ : Dual K H} (h₁ : IsModuleHighestWeight b M₁ lam₁)
    (h₂ : IsModuleHighestWeight b M₂ lam₂) :
    Nonempty (M₁ ≃ₗ⁅K,L⁆ M₂) ↔ lam₁ = lam₂ :=
  ⟨cartan_highest_weight_eq_of_nonempty_equiv b h₁ h₂,
    fun h ↦ cartan_highest_weight_isomorphic b (h ▸ h₁) h₂⟩

/-- **Existence of a finite-dimensional irreducible module of given dominant integral highest
weight**: for every dominant integral weight `lam`, the canonical module
`TauCeti.irreducibleQuotient b lam` is a finite-dimensional irreducible `L`-module whose highest
weight is `lam` (both via highest-weight vectors and via `IsModuleHighestWeight`). -/
theorem cartan_highest_weight_exists_irreducible {lam : Dual K H}
    (hlam : TauCeti.IsDominantIntegral b lam) :
    FiniteDimensional K (TauCeti.irreducibleQuotient b lam) ∧
      LieModule.IsIrreducible K L (TauCeti.irreducibleQuotient b lam) ∧
      IsModuleHighestWeight b (TauCeti.irreducibleQuotient b lam) lam ∧
      ∃ v : TauCeti.irreducibleQuotient b lam, TauCeti.IsHighestWeightVector b lam v := by
  have hfd : FiniteDimensional K (TauCeti.irreducibleQuotient b lam) :=
    TauCeti.finiteDimensional_irreducibleQuotient_of_isDominantIntegral hlam
  have hirr : LieModule.IsIrreducible K L (TauCeti.irreducibleQuotient b lam) :=
    TauCeti.isIrreducible_irreducibleQuotient b lam
  have hv : TauCeti.IsHighestWeightVector b lam (TauCeti.irreducibleQuotientGenerator b lam) :=
    TauCeti.isHighestWeightVector_irreducibleQuotientGenerator b lam
  exact ⟨hfd, hirr,
    (exists_isHighestWeightVector_iff_isModuleHighestWeight b lam).mp ⟨_, hv⟩, ⟨_, hv⟩⟩

end HighestWeightTheory

end Papers.arxiv_2212_03156
