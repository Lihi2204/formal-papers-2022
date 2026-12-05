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

public import PaperLib.LinearAlgebra.RootSystem.ParabolicWeyl
public import Papers.arxiv_2212_03156.WeightFoundations

import Mathlib.Data.Finset.Max

/-!
# Snow's Algorithm and Repetition-Free Level Enumeration in Finite Weyl Groups

This module formalizes the mathematical foundations and repetition-free traversal mechanism of
Snow's algorithm for computing Weyl-group orbits and reduced words by Coxeter-length levels, under
standard Lean axioms.

Given a finite reduced crystallographic root pairing `P : RootPairing ι R M N` over a linearly
ordered integral domain `R` with base `b : P.Base` and finite Weyl group `P.weylGroup`, every
vector `ξ : M` is Weyl-conjugate to a unique dominant vector `v ∈ RootPairing.dominantChamber P b`.
When `v` lies on chamber walls, the moving element `w : P.weylGroup` satisfying `w • v = ξ` is
determined up to right multiplication by the wall stabilizer `W_v`; accordingly, `weightLevel P b ξ`
is defined as the minimal Coxeter length `weylLength P b w` among all `w` carrying a dominant
weight to `ξ`, achieved uniquely at the Kostant minimal coset representative of `w W_{J(v)}` (and
at the unique moving Weyl-group element whenever `v` lies in `openDominantChamber P b`).

## Main declarations

* `Papers.arxiv_2212_03156.weightLevel`,
  `Papers.arxiv_2212_03156.exists_weylLength_eq_weightLevel`,
  `Papers.arxiv_2212_03156.weightLevel_le_weylLength`,
  `Papers.arxiv_2212_03156.weightLevel_eq_zero_iff`: minimal Coxeter-length level of a vector
  relative to the closed fundamental Weyl chamber, minimal-length representative, and dominance.
* `Papers.arxiv_2212_03156.stabilizer_openDominantChamber_eq_bot`,
  `Papers.arxiv_2212_03156.existsUnique_smul_eq_of_mem_openDominantChamber`,
  `Papers.arxiv_2212_03156.weightLevel_smul_of_mem_openDominantChamber`,
  `Papers.arxiv_2212_03156.weylGroupEquivOrbit`,
  `Papers.arxiv_2212_03156.card_orbit_eq_card_weylGroup_of_mem_openDominantChamber`,
  `Papers.arxiv_2212_03156.card_orbit_zero_lt_card_weylGroup`: freeness on the open dominant
  chamber, `weightLevel (w • v) = weylLength w`, `|W · v| = |W|`, and boundary sharpness at `0`.
* `Papers.arxiv_2212_03156.zeroCorootSet`,
  `Papers.arxiv_2212_03156.stabilizer_eq_parabolic_zeroCorootSet`,
  `Papers.arxiv_2212_03156.existsUnique_minimal_smul_eq_of_mem_dominantChamber`,
  `Papers.arxiv_2212_03156.weylLength_eq_weightLevel_iff_posRoots`: parabolic wall-stabilizer
  identification and Kostant minimal coset characterization for arbitrary dominant weights.
* `Papers.arxiv_2212_03156.ofIdx_smul_eq_self_of_weightCoords_eq_zero`,
  `Papers.arxiv_2212_03156.invariantForm_weylGroup_inv_pos_of_weightCoords_pos`,
  `Papers.arxiv_2212_03156.invariantForm_weylGroup_inv_neg_of_weightCoords_neg`,
  `Papers.arxiv_2212_03156.weightLevel_ofIdx_smul_of_pos`,
  `Papers.arxiv_2212_03156.weightLevel_ofIdx_smul_of_eq_zero`,
  `Papers.arxiv_2212_03156.weightLevel_ofIdx_smul_add_one_of_neg`,
  `Papers.arxiv_2212_03156.weightLevel_ofIdx_smul_of_neg`,
  `Papers.arxiv_2212_03156.weightLevel_ofIdx_smul`: the three-case simple-reflection transition
  law for `weightLevel` and its invariant-form sign characterizations.
* `Papers.arxiv_2212_03156.orbitLevel`, `Papers.arxiv_2212_03156.orbitLevelFinset`,
  `Papers.arxiv_2212_03156.orbitLevel_zero_of_mem_dominantChamber`,
  `Papers.arxiv_2212_03156.pairwiseDisjoint_orbitLevel`,
  `Papers.arxiv_2212_03156.iUnion_orbitLevel_eq_orbit`,
  `Papers.arxiv_2212_03156.weightLevel_le_ncard_posRoots`,
  `Papers.arxiv_2212_03156.orbitLevel_ncard_posRoots_of_mem_openDominantChamber`,
  `Papers.arxiv_2212_03156.orbitLevel_zero_weight_eq_empty`,
  `Papers.arxiv_2212_03156.orbitLevel_succ_eq`: level sets of a Weyl orbit, disjoint level
  decomposition up to `|Φ⁺|`, maximal attained level, boundary collapse, and level recursion.
* `Papers.arxiv_2212_03156.snowExistsUniqueParent`,
  `Papers.arxiv_2212_03156.snowTransitionEquiv`,
  `Papers.arxiv_2212_03156.snowExistsUniqueParent_fin`,
  `Papers.arxiv_2212_03156.weightCoords_ofIdx_smul_self`,
  `Papers.arxiv_2212_03156.snowLiteralSelfIndex_empty`,
  `Papers.arxiv_2212_03156.snowLiteralB2Witness`: Snow's repetition-free parent uniqueness
  theorem, canonical level-step bijection, `Fin r` specialization, and rank-two witness.
* `Papers.arxiv_2212_03156.snowCoordReflect`, `Papers.arxiv_2212_03156.snowNextLevel`,
  `Papers.arxiv_2212_03156.snowLevels`, `Papers.arxiv_2212_03156.snowWordLevels`,
  `Papers.arxiv_2212_03156.nodup_snowLevels`,
  `Papers.arxiv_2212_03156.mem_snowLevels_iff_mem_orbitLevel`,
  `Papers.arxiv_2212_03156.nodup_map_wordProd_snowWordLevels`,
  `Papers.arxiv_2212_03156.mem_map_wordProd_snowWordLevels_iff`,
  `Papers.arxiv_2212_03156.snowCanonicalWord`: executable list-based Snow level enumerators on
  Cartan-matrix coordinate vectors and reduced words, proved duplicate-free and exhaustive.

## Source correspondence

* Section 1.1 (`Intro.tex`, lines 3–55, Eq. `(1.1)`):
  `weightLevel`, `exists_weylLength_eq_weightLevel`, `weightLevel_le_weylLength`,
  `weightLevel_eq_zero_iff`, `existsUnique_smul_eq_of_mem_openDominantChamber`,
  `weightLevel_smul_of_mem_openDominantChamber`, `weylGroupEquivOrbit`,
  `card_orbit_eq_card_weylGroup_of_mem_openDominantChamber`,
  `card_orbit_zero_lt_card_weylGroup`, `existsUnique_minimal_smul_eq_of_mem_dominantChamber`.
* Section 2.1–2.2 (`Intro.tex`, lines 118–188, Eqs. , ,
  , , ):
  `ofIdx_smul_eq_self_of_weightCoords_eq_zero`, `invariantForm_pos_of_weightCoords_pos`,
  `invariantForm_neg_of_weightCoords_neg`, `invariantForm_weylGroup_inv_pos_of_weightCoords_pos`,
  `invariantForm_weylGroup_inv_neg_of_weightCoords_neg`, `weightLevel_ofIdx_smul_of_pos`,
  `weightLevel_ofIdx_smul_of_eq_zero`, `weightLevel_ofIdx_smul_add_one_of_neg`,
  `weightLevel_ofIdx_smul_of_neg`, `weightLevel_ofIdx_smul`.
* Section 2.3 (`Intro.tex`, lines 189–211, Eq. ):
  `orbitLevel`, `orbitLevelFinset`, `orbitLevel_zero_of_mem_dominantChamber`,
  `pairwiseDisjoint_orbitLevel`, `iUnion_orbitLevel_eq_orbit`, `weightLevel_le_ncard_posRoots`,
  `orbitLevel_ncard_posRoots_of_mem_openDominantChamber`, `orbitLevel_zero_weight_eq_empty`,
  `orbitLevel_succ_eq`.
* Section 2.4 (`Intro.tex`, lines 212–343, Theorem ):
  `snowExistsUniqueParent`, `snowTransitionEquiv`, `snowExistsUniqueParent_fin`,
  `weightCoords_ofIdx_smul_self`, `snowLiteralSelfIndex_empty`, `snowLiteralB2Witness`,
  `snowCoordReflect`, `snowNextLevel`, `snowLevels`, `nodup_snowLevels`,
  `mem_snowLevels_iff_mem_orbitLevel`, `snowWordLevels`, `nodup_map_wordProd_snowWordLevels`,
  `mem_map_wordProd_snowWordLevels_iff`, `snowCanonicalWord`.

## Formalization Notes

* In Section 1.1 (`Intro.tex`, lines 21–23), the introductory summary writes that each element
  from the closure `\overline{C}` of the fundamental Weyl chamber generates a `W`-orbit whose
  cardinality coincides with the order of `W`. That equality holds for interior (regular) dominant
  weights `v ∈ C` (`card_orbit_eq_card_weylGroup_of_mem_openDominantChamber`), whereas boundary
  dominant weights `v ∈ \overline{C} \setminus C` have nontrivial parabolic wall stabilizers and
  strictly smaller orbits, as witnessed by `0 ∈ \overline{C}` (`card_orbit_zero_lt_card_weylGroup`)
  and `orbitLevel_zero_weight_eq_empty`. Similarly, in Eq. `(1.1)` (`\text{level}(\xi) = l(w)` for
  `\xi = w(v)`), when `v` is singular `w` must be chosen of minimal Coxeter length in its coset
  `w W_v`, matching the prose immediately below `(1.1)` (lines 47–49).
* In Section 2.4, Theorem 2.1 (, `Intro.tex`, lines 322 and 328–329), line 322
  prints `$x_i \geq 0$ for $j > i$` (instead of `$x_j \geq 0$ for $j > i$`), and Eq. `(2.8)` on
  lines 328–329 prints `$x_k \geq 0, j > i$` (reusing the level subscript `$k$` instead of `$x_j$`
  and omitting the closing parenthesis in `(x_1, \dots, x_l)`), whereas line 325 states the
  intended condition accurately in words (*"the coordinates of `s_i(\nu)` after the `i`th are
  nonnegative"*). Because `(s_i(\nu))_i = -y_i < 0` whenever `y_i > 0`
  (`weightCoords_ofIdx_smul_self`), literally requiring `x_i ≥ 0` alongside `y_i > 0` yields the
  empty set (`snowLiteralSelfIndex_empty`, `snowLiteralB2Witness`).
-/

public section

namespace Papers.arxiv_2212_03156

open Function Set

/-! ### §1.1 Weight Level, Regular Orbits, and Kostant Minimal Coset Representatives -/

section WeightLevel

variable {ι R M N : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  (P : RootPairing ι R M N) [Finite ι] [P.IsCrystallographic] [P.IsReduced]
  (b : P.Base)

/-- Every vector `ξ : M` admits at least one Weyl-group element `w` carrying a dominant weight to
`ξ` with some Coxeter length `k`. -/
lemma exists_length_smul_mem_dominantChamber [Finite P.weylGroup] (ξ : M) :
    ∃ k : ℕ, ∃ w : P.weylGroup,
      weylLength P b w = k ∧ w⁻¹ • ξ ∈ RootPairing.dominantChamber P b := by
  obtain ⟨u, hu⟩ := RootPairing.exists_mem_dominantChamber_of_finite_weylGroup P b ξ
  exact ⟨weylLength P b u⁻¹, u⁻¹, rfl, by simpa using hu⟩

/-- **Level of a weight `ξ`** relative to the closed fundamental Weyl chamber
`RootPairing.dominantChamber P b`, defined as the minimal Coxeter length `weylLength P b w` over
all `w : P.weylGroup` such that `w⁻¹ • ξ ∈ RootPairing.dominantChamber P b`. -/
noncomputable def weightLevel [Finite P.weylGroup] (ξ : M) : ℕ :=
  @Nat.find _ (Classical.decPred _) (exists_length_smul_mem_dominantChamber P b ξ)

/-- Definitional characterization of `weightLevel` via `Nat.find`. -/
lemma weightLevel_def [Finite P.weylGroup] (ξ : M) :
    weightLevel P b ξ =
      @Nat.find _ (Classical.decPred _) (exists_length_smul_mem_dominantChamber P b ξ) :=
  (rfl)

/-- Every vector `ξ : M` can be written as `ξ = w • v` with `v ∈ RootPairing.dominantChamber P b`
and `weylLength P b w = weightLevel P b ξ`. -/
theorem exists_weylLength_eq_weightLevel [Finite P.weylGroup] (ξ : M) :
    ∃ (w : P.weylGroup) (v : M),
      v ∈ RootPairing.dominantChamber P b ∧ ξ = w • v ∧
        weylLength P b w = weightLevel P b ξ := by
  have hspec : ∃ w : P.weylGroup,
      weylLength P b w = weightLevel P b ξ ∧ w⁻¹ • ξ ∈ RootPairing.dominantChamber P b := by
    rw [weightLevel_def]
    exact @Nat.find_spec _ (Classical.decPred _) (exists_length_smul_mem_dominantChamber P b ξ)
  obtain ⟨w, hlen, hdom⟩ := hspec
  exact ⟨w, w⁻¹ • ξ, hdom, (smul_inv_smul w ξ).symm, hlen⟩

/-- Upper bound on `weightLevel`: whenever `v ∈ RootPairing.dominantChamber P b` and
`w : P.weylGroup`, the level of `w • v` is at most `weylLength P b w`. -/
theorem weightLevel_le_weylLength [Finite P.weylGroup] (w : P.weylGroup) {v : M}
    (hv : v ∈ RootPairing.dominantChamber P b) :
    weightLevel P b (w • v) ≤ weylLength P b w := by
  rw [weightLevel_def]
  exact @Nat.find_min' _ (Classical.decPred _)
    (exists_length_smul_mem_dominantChamber P b (w • v)) (weylLength P b w)
    ⟨w, rfl, by simpa using hv⟩

/-- Equivalent form of `weightLevel_le_weylLength` for `w⁻¹ • ξ ∈ dominantChamber P b`. -/
theorem weightLevel_le_weylLength_of_inv_smul_mem [Finite P.weylGroup] (w : P.weylGroup) {ξ : M}
    (h : w⁻¹ • ξ ∈ RootPairing.dominantChamber P b) :
    weightLevel P b ξ ≤ weylLength P b w := by
  simpa using weightLevel_le_weylLength P b w h

/-- A vector `ξ : M` has level `0` if and only if `ξ` lies in the closed dominant chamber. -/
@[simp, grind =]
theorem weightLevel_eq_zero_iff [Finite P.weylGroup] (ξ : M) :
    weightLevel P b ξ = 0 ↔ ξ ∈ RootPairing.dominantChamber P b := by
  constructor
  · intro h0
    obtain ⟨w, v, hv, rfl, hlen⟩ := exists_weylLength_eq_weightLevel P b ξ
    rw [h0, weylLength_def, CoxeterSystem.length_eq_zero_iff] at hlen
    rwa [hlen, one_smul]
  · intro hξ
    have hle := weightLevel_le_weylLength P b 1 hξ
    rw [one_smul, weylLength_one] at hle
    exact Nat.le_zero.mp hle

/-- Every dominant vector has weight level `0`. -/
theorem weightLevel_eq_zero_of_mem_dominantChamber [Finite P.weylGroup] {v : M}
    (hv : v ∈ RootPairing.dominantChamber P b) :
    weightLevel P b v = 0 :=
  (weightLevel_eq_zero_iff P b v).mpr hv

/-- **Boundary sharpness witness for singular dominant weights**: the zero vector `0 : M` belongs
to the closed dominant chamber `RootPairing.dominantChamber P b`, yet whenever the root index type
`ι` is nonempty and `P.weylGroup` is finite, its Weyl orbit `{0}` has cardinality `1 < |W|`. -/
theorem card_orbit_zero_lt_card_weylGroup [Finite P.weylGroup] [Nonempty ι] :
    (0 : M) ∈ RootPairing.dominantChamber P b ∧
      Nat.card (MulAction.orbit P.weylGroup (0 : M)) = 1 ∧
      Nat.card (MulAction.orbit P.weylGroup (0 : M)) < Nat.card P.weylGroup := by
  have horb : MulAction.orbit P.weylGroup (0 : M) = {0} := by
    ext x
    simp [MulAction.mem_orbit_iff, eq_comm]
  have hcard : Nat.card (MulAction.orbit P.weylGroup (0 : M)) = 1 := by
    rw [horb]
    exact Nat.card_unique
  have hne_supp : b.support.Nonempty := by
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    obtain ⟨g, -, -, hg⟩ := b.exists_root_eq_sum_int i₀
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, Finset.sum_empty] at hg
    exact P.ne_zero i₀ hg
  obtain ⟨i, hi⟩ := hne_supp
  have hs_ne : (TauCeti.weylCoxeterSystem P b).simple ⟨i, hi⟩ ≠ 1 :=
    (TauCeti.weylCoxeterSystem P b).simple_ne_one ⟨i, hi⟩
  have hgt : 1 < Nat.card P.weylGroup := by
    have : Nontrivial P.weylGroup := ⟨⟨_, 1, hs_ne⟩⟩
    exact Finite.one_lt_card
  exact ⟨RootPairing.zero_mem_dominantChamber P b, hcard, hcard ▸ hgt⟩

section FlipReduced

variable [P.flip.IsReduced]

/-- Any point `v ∈ RootPairing.openDominantChamber P b` has trivial Weyl stabilizer. -/
theorem stabilizer_openDominantChamber_eq_bot {v : M}
    (hv : v ∈ RootPairing.openDominantChamber P b) :
    MulAction.stabilizer P.weylGroup v = ⊥ := by
  rw [TauCeti.stabilizer_eq_closure_wallReflections P b
    (RootPairing.openDominantChamber_subset_dominantChamber P b hv),
    TauCeti.wallReflections_eq_empty_of_mem_openDominantChamber P b hv,
    Subgroup.closure_empty]

/-- For a strictly dominant weight `v ∈ RootPairing.openDominantChamber P b` and any weight
`ξ ∈ MulAction.orbit P.weylGroup v`, there exists a **unique** `w : P.weylGroup` with
`w • v = ξ`. -/
theorem existsUnique_smul_eq_of_mem_openDominantChamber {v : M}
    (hv : v ∈ RootPairing.openDominantChamber P b) {ξ : M}
    (hξ : ξ ∈ MulAction.orbit P.weylGroup v) :
    ∃! w : P.weylGroup, w • v = ξ := by
  obtain ⟨w, rfl⟩ := hξ
  refine ⟨w, rfl, fun u hu ↦ ?_⟩
  change u • v = w • v at hu
  have hfix : (u⁻¹ * w) • v = v := by rw [mul_smul, ← hu, inv_smul_smul]
  exact eq_of_inv_mul_eq_one (TauCeti.eq_one_of_smul_eq_self_of_mem_openDominantChamber P b
    (u⁻¹ * w) hv hfix)

/-- On a strictly dominant weight `v ∈ RootPairing.openDominantChamber P b`, the action map
`w ↦ w • v` is injective on `P.weylGroup`. -/
theorem smul_right_injective_of_mem_openDominantChamber {v : M}
    (hv : v ∈ RootPairing.openDominantChamber P b) :
    Injective (fun w : P.weylGroup ↦ w • v) := by
  intro w₁ w₂ h
  obtain ⟨_, -, huniq⟩ := existsUnique_smul_eq_of_mem_openDominantChamber P b hv
    (MulAction.mem_orbit v w₂)
  exact (huniq w₁ h).trans (huniq w₂ rfl).symm

/-- **Unconditional level formula on the open dominant chamber**: for every strictly dominant
weight `v ∈ RootPairing.openDominantChamber P b` and every `w : P.weylGroup`,
`weightLevel P b (w • v) = weylLength P b w`. -/
@[simp]
theorem weightLevel_smul_of_mem_openDominantChamber [Finite P.weylGroup] {v : M}
    (hv : v ∈ RootPairing.openDominantChamber P b) (w : P.weylGroup) :
    weightLevel P b (w • v) = weylLength P b w := by
  obtain ⟨u, v', hv', heq, hlen⟩ := exists_weylLength_eq_weightLevel P b (w • v)
  have hv_dom : v ∈ RootPairing.dominantChamber P b :=
    RootPairing.openDominantChamber_subset_dominantChamber P b hv
  have horb : v' ∈ MulAction.orbit P.weylGroup v :=
    ⟨u⁻¹ * w, by change (u⁻¹ * w) • v = v'; rw [mul_smul, heq, inv_smul_smul]⟩
  have hv_eq : v' = v := TauCeti.eq_of_mem_orbit_of_mem_dominantChamber P b horb hv_dom hv'
  subst hv_eq
  have huw : u = w := smul_right_injective_of_mem_openDominantChamber P b hv heq.symm
  exact huw ▸ hlen.symm

/-- Canonical bijection between the Weyl group `P.weylGroup` and the Weyl orbit of any strictly
dominant weight `v ∈ RootPairing.openDominantChamber P b`. -/
noncomputable def weylGroupEquivOrbit {v : M}
    (hv : v ∈ RootPairing.openDominantChamber P b) :
    P.weylGroup ≃ MulAction.orbit P.weylGroup v :=
  Equiv.ofBijective (fun w ↦ ⟨w • v, MulAction.mem_orbit v w⟩)
    ⟨fun _ _ h ↦ smul_right_injective_of_mem_openDominantChamber P b hv (Subtype.ext_iff.mp h),
     fun ⟨_, w, rfl⟩ ↦ ⟨w, rfl⟩⟩

/-- Pointwise evaluation of `weylGroupEquivOrbit`. -/
@[simp, grind =]
theorem coe_weylGroupEquivOrbit_apply {v : M}
    (hv : v ∈ RootPairing.openDominantChamber P b) (w : P.weylGroup) :
    (weylGroupEquivOrbit P b hv w : M) = w • v := (rfl)

/-- For any strictly dominant weight `v ∈ RootPairing.openDominantChamber P b`, the cardinality of
its Weyl orbit coincides with the order of the Weyl group. -/
theorem card_orbit_eq_card_weylGroup_of_mem_openDominantChamber {v : M}
    (hv : v ∈ RootPairing.openDominantChamber P b) :
    Nat.card (MulAction.orbit P.weylGroup v) = Nat.card P.weylGroup :=
  (Nat.card_congr (weylGroupEquivOrbit P b hv)).symm

end FlipReduced

end WeightLevel

/-! #### Parabolic Stabilizer and Kostant Minimal Representative Characterization -/

section ParabolicStabilizer

variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] (P : RootPairing ι R M N) (b : P.Base)

/-- The subset `J(v) = {i : b.support | ⟨v, α_i^∨⟩ = 0}` of simple roots whose walls pass through
a vector `v : M`. -/
def zeroCorootSet (v : M) : Set b.support :=
  {i : b.support | P.coroot' i v = 0}

/-- Definitional unfolding of `zeroCorootSet`. -/
lemma zeroCorootSet_def (v : M) :
    zeroCorootSet P b v = {i : b.support | P.coroot' i v = 0} := (rfl)

/-- Membership in `zeroCorootSet P b v` means `P.coroot' i v = 0`. -/
@[simp, grind =]
theorem mem_zeroCorootSet {v : M} {i : b.support} :
    i ∈ zeroCorootSet P b v ↔ P.coroot' i v = 0 := Iff.rfl

section Ordered

variable [LinearOrder R] [IsStrictOrderedRing R] [Finite ι]
  [P.IsCrystallographic] [P.IsReduced] [P.flip.IsReduced]

/-- The stabilizer `MulAction.stabilizer P.weylGroup v` of any dominant weight
`v ∈ RootPairing.dominantChamber P b` equals the standard parabolic subgroup generated by
`zeroCorootSet P b v`. -/
theorem stabilizer_eq_parabolic_zeroCorootSet {v : M}
    (hv : v ∈ RootPairing.dominantChamber P b) :
    MulAction.stabilizer P.weylGroup v =
      (TauCeti.weylCoxeterSystem P b).parabolic (zeroCorootSet P b v) := by
  apply le_antisymm
  · rw [TauCeti.stabilizer_eq_closure_wallReflections P b hv, Subgroup.closure_le]
    rintro w hw
    obtain ⟨i, hi, hz, rfl⟩ := TauCeti.mem_wallReflections.mp hw
    rw [← TauCeti.weylCoxeterSystem_simple P b ⟨i, hi⟩]
    exact (TauCeti.weylCoxeterSystem P b).simple_mem_parabolic hz
  · rw [CoxeterSystem.parabolic_le_iff]
    intro i hi
    rw [TauCeti.weylCoxeterSystem_simple, MulAction.mem_stabilizer_iff]
    exact TauCeti.ofIdx_smul_eq_self_of_coroot'_eq_zero hi

/-- **Kostant minimal coset uniqueness for arbitrary dominant weights**: for any dominant weight
`v ∈ RootPairing.dominantChamber P b` (regular or singular) and any `ξ ∈ MulAction.orbit W v`,
there exists a **unique** `w : P.weylGroup` moving `v` to `ξ` of minimal Coxeter length, and its
length is `weightLevel P b ξ`. -/
theorem existsUnique_minimal_smul_eq_of_mem_dominantChamber [Finite P.weylGroup] {v : M}
    (hv : v ∈ RootPairing.dominantChamber P b) {ξ : M}
    (hξ : ξ ∈ MulAction.orbit P.weylGroup v) :
    ∃! w : P.weylGroup,
      w • v = ξ ∧ weylLength P b w = weightLevel P b ξ := by
  obtain ⟨w₀, rfl⟩ := hξ
  change ∃! w : P.weylGroup, w • v = w₀ • v ∧ weylLength P b w = weightLevel P b (w₀ • v)
  let J := zeroCorootSet P b v
  obtain ⟨⟨u, y⟩, ⟨hu, hy, hw₀⟩, -⟩ :=
    (TauCeti.weylCoxeterSystem P b).existsUnique_isMinimalCosetRep_mul J w₀
  dsimp only at hu hy hw₀
  have hy_stab : y ∈ MulAction.stabilizer P.weylGroup v := by
    rwa [stabilizer_eq_parabolic_zeroCorootSet P b hv]
  have hu_smul : u • v = w₀ • v := by
    rw [hw₀, mul_smul, MulAction.mem_stabilizer_iff.mp hy_stab]
  have hu_lvl : weylLength P b u = weightLevel P b (w₀ • v) := by
    apply le_antisymm
    · obtain ⟨w₁, v₁, hv₁, heq₁, hlen₁⟩ := exists_weylLength_eq_weightLevel P b (w₀ • v)
      have horb₁ : v₁ ∈ MulAction.orbit P.weylGroup v :=
        ⟨w₁⁻¹ * w₀, by change (w₁⁻¹ * w₀) • v = v₁; rw [mul_smul, heq₁, inv_smul_smul]⟩
      have hv_eq : v₁ = v := TauCeti.eq_of_mem_orbit_of_mem_dominantChamber P b horb₁ hv hv₁
      subst hv_eq
      have hcoset : u⁻¹ * w₁ ∈ (TauCeti.weylCoxeterSystem P b).parabolic J := by
        rw [← stabilizer_eq_parabolic_zeroCorootSet P b hv, MulAction.mem_stabilizer_iff,
          mul_smul, ← heq₁, ← hu_smul, inv_smul_smul]
      have hadd := (TauCeti.weylCoxeterSystem P b).length_mul_of_isMinimalCosetRep hu hcoset
      rw [mul_inv_cancel_left] at hadd
      rw [← hlen₁, weylLength_def, weylLength_def]
      omega
    · rw [← hu_smul]
      exact weightLevel_le_weylLength P b u hv
  refine ⟨u, ⟨hu_smul, hu_lvl⟩, fun w ⟨hw_smul, hw_lvl⟩ ↦ ?_⟩
  have hcoset : u⁻¹ * w ∈ (TauCeti.weylCoxeterSystem P b).parabolic J := by
    rw [← stabilizer_eq_parabolic_zeroCorootSet P b hv, MulAction.mem_stabilizer_iff,
      mul_smul, hw_smul, ← hu_smul, inv_smul_smul]
  have hadd := (TauCeti.weylCoxeterSystem P b).length_mul_of_isMinimalCosetRep hu hcoset
  rw [mul_inv_cancel_left] at hadd
  have hlen_eq : (TauCeti.weylCoxeterSystem P b).length w =
      (TauCeti.weylCoxeterSystem P b).length u := by
    rw [← weylLength_def, ← weylLength_def, hw_lvl, hu_lvl]
  have hzero : (TauCeti.weylCoxeterSystem P b).length (u⁻¹ * w) = 0 := by omega
  exact (eq_of_inv_mul_eq_one ((TauCeti.weylCoxeterSystem P b).length_eq_zero_iff.mp hzero)).symm

/-- Positivity characterization of the minimal-length moving element: for any dominant weight
`v ∈ RootPairing.dominantChamber P b` and any `w : P.weylGroup`, `weylLength P b w` equals
`weightLevel P b (w • v)` if and only if `w` keeps every wall simple root in `zeroCorootSet P b v`
positive. -/
theorem weylLength_eq_weightLevel_iff_posRoots [Finite P.weylGroup] {v : M}
    (hv : v ∈ RootPairing.dominantChamber P b) (w : P.weylGroup) :
    weylLength P b w = weightLevel P b (w • v) ↔
      ∀ i ∈ zeroCorootSet P b v, P.weylGroupToPerm w (i : ι) ∈ TauCeti.posRoots P b := by
  let J := zeroCorootSet P b v
  have hmin_iff : (TauCeti.weylCoxeterSystem P b).IsMinimalCosetRep J w ↔
      ∀ i ∈ J, P.weylGroupToPerm w (i : ι) ∈ TauCeti.posRoots P b := by
    conv_lhs => rw [← inv_inv w]
    rw [← b.isMinimalRightCosetRep_iff_isMinimalCosetRep_inv, b.isMinimalRightCosetRep_iff_pos,
      inv_inv]
  rw [← hmin_iff]
  constructor
  · intro hlen
    rw [CoxeterSystem.isMinimalCosetRep_iff]
    intro i hi hdesc
    have hlt := (TauCeti.weylCoxeterSystem P b).isRightDescent_iff.mp hdesc
    have hi_stab :
        (TauCeti.weylCoxeterSystem P b).simple i ∈ MulAction.stabilizer P.weylGroup v := by
      rw [stabilizer_eq_parabolic_zeroCorootSet P b hv]
      exact (TauCeti.weylCoxeterSystem P b).simple_mem_parabolic hi
    have hsmul : (w * (TauCeti.weylCoxeterSystem P b).simple i) • v = w • v := by
      rw [mul_smul, MulAction.mem_stabilizer_iff.mp hi_stab]
    have hle := weightLevel_le_weylLength P b (w * (TauCeti.weylCoxeterSystem P b).simple i) hv
    rw [hsmul, ← hlen, weylLength_def, weylLength_def] at hle
    omega
  · intro hmin
    obtain ⟨u, ⟨hu_smul, hu_lvl⟩, -⟩ := existsUnique_minimal_smul_eq_of_mem_dominantChamber P b hv
      (MulAction.mem_orbit v w)
    have hcoset : w⁻¹ * u ∈ (TauCeti.weylCoxeterSystem P b).parabolic J := by
      rw [← stabilizer_eq_parabolic_zeroCorootSet P b hv, MulAction.mem_stabilizer_iff,
        mul_smul, hu_smul, inv_smul_smul]
    have hadd := (TauCeti.weylCoxeterSystem P b).length_mul_of_isMinimalCosetRep hmin hcoset
    rw [mul_inv_cancel_left] at hadd
    have hle : weylLength P b w ≤ weylLength P b u := by
      rw [weylLength_def, weylLength_def]
      omega
    exact le_antisymm (hu_lvl ▸ hle) (weightLevel_le_weylLength P b w hv)

end Ordered

end ParabolicStabilizer

/-! ### §2.2 Sign Relations and the Three-Case Level Transition Law -/

section LevelTransition

variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] (P : RootPairing ι R M N)

/-- If the `i`-th fundamental-weight coordinate `weightCoords P b ξ i` vanishes, the simple
reflection `s_i` fixes `ξ`. -/
theorem ofIdx_smul_eq_self_of_weightCoords_eq_zero (b : P.Base) (ξ : M) (i : b.support)
    (h0 : weightCoords P b ξ i = 0) :
    RootPairing.weylGroup.ofIdx P i • ξ = ξ := by
  rw [weightCoords_apply] at h0
  exact TauCeti.ofIdx_smul_eq_self_of_coroot'_eq_zero h0

/-- Reflecting `ξ` across `α_i` negates the `i`-th fundamental-weight coordinate:
`weightCoords (s_i • ξ) i = -weightCoords ξ i`. -/
theorem weightCoords_ofIdx_smul_self (b : P.Base) (i : b.support) (ξ : M) :
    weightCoords P b (RootPairing.weylGroup.ofIdx P i • ξ) i = -weightCoords P b ξ i := by
  rw [weightCoords_apply, weightCoords_apply, RootPairing.weylGroup.ofIdx_smul,
    RootPairing.Equiv.reflection_smul, RootPairing.coroot'_reflection_self]

section OrderedSigns

variable [LinearOrder R] [IsStrictOrderedRing R]

/-- Sign equivalence between `weightCoords P b ξ i > 0` and positivity of a Weyl-invariant
symmetric bilinear form `B(ξ, α_i) > 0`. -/
theorem invariantForm_pos_of_weightCoords_pos (b : P.Base) (B : P.InvariantForm) {i : b.support}
    (hpos : 0 < B.form (P.root i) (P.root i)) (ξ : M)
    (hx : 0 < weightCoords P b ξ i) :
    0 < B.form ξ (P.root i) := by
  rw [weightCoords_apply] at hx
  exact (coroot'_pos_iff_invariantForm_pos P B hpos ξ).mp hx

/-- Sign equivalence between `weightCoords P b ξ i < 0` and negativity of a Weyl-invariant
symmetric bilinear form `B(ξ, α_i) < 0`. -/
theorem invariantForm_neg_of_weightCoords_neg (b : P.Base) (B : P.InvariantForm) {i : b.support}
    (hpos : 0 < B.form (P.root i) (P.root i)) (ξ : M)
    (hx : weightCoords P b ξ i < 0) :
    B.form ξ (P.root i) < 0 := by
  rw [weightCoords_apply] at hx
  have h := coroot'_pos_iff_invariantForm_pos P B hpos (-ξ)
  rw [map_neg, neg_pos, map_neg, LinearMap.neg_apply, neg_pos] at h
  exact h.mp hx

/-- Weyl-invariance transport of positivity: for `ξ = w • v`, positivity `0 < weightCoords P b ξ i`
implies `0 < B(v, w⁻¹(α_i))`. -/
theorem invariantForm_weylGroup_inv_pos_of_weightCoords_pos (b : P.Base) (B : P.InvariantForm)
    {i : b.support} (hpos : 0 < B.form (P.root i) (P.root i))
    (w : P.weylGroup) (v : M) (hx : 0 < weightCoords P b (w • v) i) :
    0 < B.form v (P.root (P.weylGroupToPerm w⁻¹ i)) := by
  have h1 := invariantForm_pos_of_weightCoords_pos P b B hpos (w • v) hx
  have hinv := RootPairing.InvariantForm.apply_weylGroup_smul P (B := B) w v
    (P.root (P.weylGroupToPerm w⁻¹ i))
  rw [P.weylGroup_apply_root, ← Equiv.Perm.mul_apply, ← map_mul, mul_inv_cancel, map_one,
    Equiv.Perm.one_apply] at hinv
  rwa [← hinv]

/-- Weyl-invariance transport of negativity: for `ξ = w • v`, negativity `weightCoords P b ξ i < 0`
implies `B(v, w⁻¹(α_i)) < 0`. -/
theorem invariantForm_weylGroup_inv_neg_of_weightCoords_neg (b : P.Base) (B : P.InvariantForm)
    {i : b.support} (hpos : 0 < B.form (P.root i) (P.root i))
    (w : P.weylGroup) (v : M) (hx : weightCoords P b (w • v) i < 0) :
    B.form v (P.root (P.weylGroupToPerm w⁻¹ i)) < 0 := by
  have h1 := invariantForm_neg_of_weightCoords_neg P b B hpos (w • v) hx
  have hinv := RootPairing.InvariantForm.apply_weylGroup_smul P (B := B) w v
    (P.root (P.weylGroupToPerm w⁻¹ i))
  rw [P.weylGroup_apply_root, ← Equiv.Perm.mul_apply, ← map_mul, mul_inv_cancel, map_one,
    Equiv.Perm.one_apply] at hinv
  rwa [← hinv]

/-- **Level transition law (zero coordinate case)**: if `weightCoords P b ξ i = 0`, then
`weightLevel P b (s_i • ξ) = weightLevel P b ξ`. -/
theorem weightLevel_ofIdx_smul_of_eq_zero [Finite ι] [P.IsCrystallographic] [P.IsReduced]
    (b : P.Base) [Finite P.weylGroup] (ξ : M) {i : b.support}
    (hx : weightCoords P b ξ i = 0) :
    weightLevel P b (RootPairing.weylGroup.ofIdx P i • ξ) = weightLevel P b ξ := by
  rw [ofIdx_smul_eq_self_of_weightCoords_eq_zero P b ξ i hx]

section WeylLengthSign

variable [Finite ι] [P.IsCrystallographic] [P.IsReduced] [P.flip.IsReduced] (b : P.Base)

/-- If `ξ = w • v` with `v ∈ RootPairing.dominantChamber P b` and `0 < weightCoords P b ξ i`, then
`w⁻¹(α_i) ∈ TauCeti.posRoots P b` and `weylLength P b (s_i * w) = weylLength P b w + 1`. -/
theorem inv_mem_posRoots_and_weylLength_of_weightCoords_pos {w : P.weylGroup} {v : M}
    (hv : v ∈ RootPairing.dominantChamber P b) {i : b.support}
    (hx : 0 < weightCoords P b (w • v) i) :
    P.weylGroupToPerm w⁻¹ (i : ι) ∈ TauCeti.posRoots P b ∧
      weylLength P b (RootPairing.weylGroup.ofIdx P i * w) = weylLength P b w + 1 := by
  rw [weightCoords_apply] at hx
  have hcor : 0 < P.coroot' (P.weylGroupToPerm w⁻¹ (i : ι)) v := by
    have h := RootPairing.coroot'_weylGroupToPerm_smul P w⁻¹ (i : ι) (w • v)
    rw [inv_smul_smul] at h; exact h ▸ hx
  have hpos : P.weylGroupToPerm w⁻¹ (i : ι) ∈ TauCeti.posRoots P b := by
    by_contra hnot
    rw [TauCeti.not_mem_posRoots_iff_mem_negRoots] at hnot
    exact (RootPairing.coroot'_nonpos_of_mem_negRoots P b hv hnot).not_gt hcor
  exact ⟨hpos, weylLength_ofIdx_mul_of_inv_mem_posRoots P b w i.2 hpos⟩

/-- If `ξ = w • v` with `v ∈ RootPairing.dominantChamber P b` and `weightCoords P b ξ i < 0`, then
`w⁻¹(α_i) ∈ TauCeti.negRoots P b` and `weylLength P b (s_i * w) + 1 = weylLength P b w`. -/
theorem inv_mem_negRoots_and_weylLength_of_weightCoords_neg {w : P.weylGroup} {v : M}
    (hv : v ∈ RootPairing.dominantChamber P b) {i : b.support}
    (hx : weightCoords P b (w • v) i < 0) :
    P.weylGroupToPerm w⁻¹ (i : ι) ∈ TauCeti.negRoots P b ∧
      weylLength P b (RootPairing.weylGroup.ofIdx P i * w) + 1 = weylLength P b w := by
  rw [weightCoords_apply] at hx
  have hcor : P.coroot' (P.weylGroupToPerm w⁻¹ (i : ι)) v < 0 := by
    have h := RootPairing.coroot'_weylGroupToPerm_smul P w⁻¹ (i : ι) (w • v)
    rw [inv_smul_smul] at h; exact h ▸ hx
  have hneg : P.weylGroupToPerm w⁻¹ (i : ι) ∈ TauCeti.negRoots P b := by
    rw [← TauCeti.not_mem_posRoots_iff_mem_negRoots]
    intro hpos
    exact (RootPairing.coroot'_nonneg_of_mem_posRoots P b hv hpos).not_gt hcor
  exact ⟨hneg, weylLength_ofIdx_mul_add_one_of_inv_mem_negRoots P b w i.2 hneg⟩

section FiniteWeyl

variable [Finite P.weylGroup]

/-- **Level transition law (positive coordinate case)**: for *every* weight `ξ : M` (whether its
dominant conjugate is regular or singular), if `0 < weightCoords P b ξ i`, then
`weightLevel P b (s_i • ξ) = weightLevel P b ξ + 1`. -/
theorem weightLevel_ofIdx_smul_of_pos (ξ : M) {i : b.support}
    (hx : 0 < weightCoords P b ξ i) :
    weightLevel P b (RootPairing.weylGroup.ofIdx P i • ξ) = weightLevel P b ξ + 1 := by
  obtain ⟨w, v, hv, hξ, hw⟩ := exists_weylLength_eq_weightLevel P b ξ
  obtain ⟨u, v', hv', hsξ, hu⟩ :=
    exists_weylLength_eq_weightLevel P b (RootPairing.weylGroup.ofIdx P i • ξ)
  have horb_v : v' ∈ MulAction.orbit P.weylGroup v :=
    ⟨u⁻¹ * RootPairing.weylGroup.ofIdx P i * w, by
      change (u⁻¹ * RootPairing.weylGroup.ofIdx P i * w) • v = v'
      rw [mul_smul, mul_smul, ← hξ, hsξ, inv_smul_smul]⟩
  have hv_eq : v = v' := (TauCeti.eq_of_mem_orbit_of_mem_dominantChamber P b horb_v hv hv').symm
  subst hv_eq
  have hup := (inv_mem_posRoots_and_weylLength_of_weightCoords_pos P b hv (hξ ▸ hx)).2
  have hle₁ : weightLevel P b (RootPairing.weylGroup.ofIdx P i • ξ) ≤ weightLevel P b ξ + 1 := by
    have hsmul : (RootPairing.weylGroup.ofIdx P i * w) • v =
        RootPairing.weylGroup.ofIdx P i • ξ := by
      rw [mul_smul, ← hξ]
    rw [← hsmul, ← hw, ← hup]
    exact weightLevel_le_weylLength P b _ hv
  have hneg_s : weightCoords P b (u • v) i < 0 := by
    rw [← hsξ, weightCoords_ofIdx_smul_self]
    exact neg_neg_of_pos hx
  have hdown := (inv_mem_negRoots_and_weylLength_of_weightCoords_neg P b hv hneg_s).2
  have hsmul₂ : (RootPairing.weylGroup.ofIdx P i * u) • v = ξ := by
    rw [mul_smul, ← hsξ, smul_smul, RootPairing.weylGroup.ofIdx_mul_self, one_smul]
  have hle₂ : weightLevel P b ξ ≤ weylLength P b (RootPairing.weylGroup.ofIdx P i * u) := by
    rw [← hsmul₂]
    exact weightLevel_le_weylLength P b _ hv
  omega

/-- **Level transition law (additive negative coordinate case)**: if `weightCoords P b ξ i < 0`,
then `weightLevel P b (s_i • ξ) + 1 = weightLevel P b ξ`. -/
theorem weightLevel_ofIdx_smul_add_one_of_neg (ξ : M) {i : b.support}
    (hx : weightCoords P b ξ i < 0) :
    weightLevel P b (RootPairing.weylGroup.ofIdx P i • ξ) + 1 = weightLevel P b ξ := by
  set ξ' := RootPairing.weylGroup.ofIdx P i • ξ
  have hx' : 0 < weightCoords P b ξ' i := by
    rw [weightCoords_ofIdx_smul_self]
    exact neg_pos.mpr hx
  have hstep := weightLevel_ofIdx_smul_of_pos P b ξ' hx'
  have hinv : RootPairing.weylGroup.ofIdx P i • ξ' = ξ := by
    rw [smul_smul, RootPairing.weylGroup.ofIdx_mul_self, one_smul]
  rwa [hinv, eq_comm] at hstep

/-- **Level transition law (subtractive negative coordinate case)**: if `weightCoords P b ξ i < 0`,
then `1 ≤ weightLevel P b ξ` and `weightLevel P b (s_i • ξ) = weightLevel P b ξ - 1`. -/
theorem weightLevel_ofIdx_smul_of_neg (ξ : M) {i : b.support}
    (hx : weightCoords P b ξ i < 0) :
    1 ≤ weightLevel P b ξ ∧
      weightLevel P b (RootPairing.weylGroup.ofIdx P i • ξ) = weightLevel P b ξ - 1 := by
  have hadd := weightLevel_ofIdx_smul_add_one_of_neg P b ξ hx
  omega

/-- **Unified three-case level transition law**: for every vector `ξ : M` and simple reflection
index `i : b.support`, `weightLevel (s_i • ξ)` equals `weightLevel ξ + 1` if
`weightCoords ξ i > 0`, `weightLevel ξ` if `weightCoords ξ i = 0`, and `weightLevel ξ - 1` if
`weightCoords ξ i < 0`. -/
theorem weightLevel_ofIdx_smul (ξ : M) (i : b.support) :
    weightLevel P b (RootPairing.weylGroup.ofIdx P i • ξ) =
      if 0 < weightCoords P b ξ i then weightLevel P b ξ + 1
      else if weightCoords P b ξ i = 0 then weightLevel P b ξ
      else weightLevel P b ξ - 1 := by
  split_ifs with hpos hzero
  · exact weightLevel_ofIdx_smul_of_pos P b ξ hpos
  · exact weightLevel_ofIdx_smul_of_eq_zero P b ξ hzero
  · exact (weightLevel_ofIdx_smul_of_neg P b ξ
      (lt_of_le_of_ne (le_of_not_gt hpos) hzero)).2

end FiniteWeyl

end WeylLengthSign

end OrderedSigns

end LevelTransition

/-! ### §2.3 Arranging Weights by Levels and Level Recursion -/

section OrbitLevels

variable {ι R M N : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  (P : RootPairing ι R M N) [Finite ι] [P.IsCrystallographic] [P.IsReduced]
  (b : P.Base) [Finite P.weylGroup]

/-- The `k`-th level `L_k(μ)` of the Weyl orbit `W · μ`, consisting of all orbit weights
`ξ ∈ MulAction.orbit P.weylGroup μ` with `weightLevel P b ξ = k`. -/
def orbitLevel (μ : M) (k : ℕ) : Set M :=
  {ξ ∈ MulAction.orbit P.weylGroup μ | weightLevel P b ξ = k}

/-- Definitional unfolding of `orbitLevel`. -/
lemma orbitLevel_def (μ : M) (k : ℕ) :
    orbitLevel P b μ k = {ξ ∈ MulAction.orbit P.weylGroup μ | weightLevel P b ξ = k} := (rfl)

/-- Membership in `orbitLevel P b μ k`. -/
@[simp, grind =]
theorem mem_orbitLevel {μ : M} {k : ℕ} {ξ : M} :
    ξ ∈ orbitLevel P b μ k ↔ ξ ∈ MulAction.orbit P.weylGroup μ ∧ weightLevel P b ξ = k := Iff.rfl

/-- Every level `orbitLevel P b μ k` is a finite set because `P.weylGroup` is finite. -/
theorem finite_orbitLevel (μ : M) (k : ℕ) : (orbitLevel P b μ k).Finite :=
  (Set.finite_range fun w : P.weylGroup ↦ w • μ).subset fun _ h ↦ h.1

/-- Finite-set version of `orbitLevel P b μ k`. -/
noncomputable def orbitLevelFinset (μ : M) (k : ℕ) : Finset M :=
  (finite_orbitLevel P b μ k).toFinset

/-- Membership in `orbitLevelFinset` agrees with `orbitLevel`. -/
@[simp, grind =]
theorem mem_orbitLevelFinset {μ : M} {k : ℕ} {ξ : M} :
    ξ ∈ orbitLevelFinset P b μ k ↔ ξ ∈ orbitLevel P b μ k :=
  (finite_orbitLevel P b μ k).mem_toFinset

/-- Coercion of `orbitLevelFinset` back to `Set M`. -/
@[simp, norm_cast]
theorem coe_orbitLevelFinset (μ : M) (k : ℕ) :
    (orbitLevelFinset P b μ k : Set M) = orbitLevel P b μ k :=
  (finite_orbitLevel P b μ k).coe_toFinset

/-- Distinct level indices cut out pairwise disjoint subsets of the Weyl orbit. -/
theorem pairwiseDisjoint_orbitLevel (μ : M) :
    Pairwise fun k l : ℕ ↦ Disjoint (orbitLevel P b μ k) (orbitLevel P b μ l) :=
  fun _ _ hne ↦ Set.disjoint_left.mpr fun _ hk hl ↦ hne (hk.2.symm.trans hl.2)

/-- Every vector `ξ : M` has level bounded above by the number of positive roots `|Φ⁺|`. -/
theorem weightLevel_le_ncard_posRoots (ξ : M) :
    weightLevel P b ξ ≤ (TauCeti.posRoots P b).ncard := by
  obtain ⟨w, -, -, -, hlen⟩ := exists_weylLength_eq_weightLevel P b ξ
  exact hlen ▸ weylLength_le_ncard_posRoots P b w

/-- For `k > |Φ⁺|`, the `k`-th level `orbitLevel P b μ k` is empty. -/
theorem orbitLevel_eq_empty_of_ncard_posRoots_lt (μ : M) {k : ℕ}
    (hk : (TauCeti.posRoots P b).ncard < k) :
    orbitLevel P b μ k = ∅ := by
  ext ξ
  simp only [mem_orbitLevel, Set.mem_empty_iff_false, iff_false, not_and]
  intro _ hlen
  have := weightLevel_le_ncard_posRoots P b ξ
  omega

/-- **Disjoint level decomposition of a Weyl orbit**: `W · μ` is the union of `orbitLevel P b μ k`
over `0 ≤ k ≤ |Φ⁺|` (pairwise disjoint by `pairwiseDisjoint_orbitLevel`). -/
theorem iUnion_orbitLevel_eq_orbit (μ : M) :
    (⋃ k ≤ (TauCeti.posRoots P b).ncard, orbitLevel P b μ k) =
      MulAction.orbit P.weylGroup μ := by
  ext ξ
  simp only [Set.mem_iUnion, mem_orbitLevel, exists_prop]
  exact ⟨fun ⟨_, _, horb, _⟩ ↦ horb,
    fun horb ↦ ⟨weightLevel P b ξ, weightLevel_le_ncard_posRoots P b ξ, horb, rfl⟩⟩

/-- Boundary witness for singular dominant weights: for `μ = 0 ∈ dominantChamber P b` and every
`k ≥ 1`, `orbitLevel P b 0 k = ∅` (so positive levels are not inhabited when `μ = 0`). -/
theorem orbitLevel_zero_weight_eq_empty {k : ℕ} (hk : 1 ≤ k) :
    orbitLevel P b (0 : M) k = ∅ := by
  ext ξ
  simp only [mem_orbitLevel, Set.mem_empty_iff_false, iff_false, not_and]
  rintro ⟨w, rfl⟩ hlen
  change weightLevel P b (w • (0 : M)) = k at hlen
  rw [smul_zero, weightLevel_eq_zero_of_mem_dominantChamber P b
    (RootPairing.zero_mem_dominantChamber P b)] at hlen
  omega

section FlipReduced

variable [P.flip.IsReduced]

/-- For a dominant weight `μ ∈ RootPairing.dominantChamber P b`, level `0` of its Weyl orbit is
the singleton `{μ}`. -/
@[simp]
theorem orbitLevel_zero_of_mem_dominantChamber {μ : M}
    (hμ : μ ∈ RootPairing.dominantChamber P b) :
    orbitLevel P b μ 0 = {μ} := by
  ext ξ
  rw [mem_orbitLevel, weightLevel_eq_zero_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨horb, hdom⟩ ↦ TauCeti.eq_of_mem_orbit_of_mem_dominantChamber P b horb hμ hdom, ?_⟩
  rintro rfl
  exact ⟨MulAction.mem_orbit_self _, hμ⟩

/-- When `μ` lies in the open dominant chamber of a root system, the top level `|Φ⁺|` of `W · μ`
is the singleton `{w₀ • μ}`, so the maximal level `|Φ⁺|` is genuinely attained. -/
theorem orbitLevel_ncard_posRoots_of_mem_openDominantChamber
    {μ : M} (hμ : μ ∈ RootPairing.openDominantChamber P b) [P.IsRootSystem] :
    orbitLevel P b μ (TauCeti.posRoots P b).ncard = {TauCeti.longestElement P b • μ} := by
  ext ξ
  rw [mem_orbitLevel, Set.mem_singleton_iff]
  constructor
  · rintro ⟨⟨w, rfl⟩, hlen⟩
    change weightLevel P b (w • μ) = _ at hlen
    rw [weightLevel_smul_of_mem_openDominantChamber P b hμ w,
      weylLength_eq_ncard_inversions] at hlen
    rw [TauCeti.eq_longestElement_iff_ncard_inversions.mpr hlen]
  · rintro rfl
    exact ⟨MulAction.mem_orbit μ _,
      (weightLevel_smul_of_mem_openDominantChamber P b hμ _).trans (weylLength_longestElement P b)⟩

/-- **Level recursion theorem**: for any dominant weight `μ ∈ RootPairing.dominantChamber P b`
(regular or singular) and every `k : ℕ`, level `L_{k+1}(μ)` consists precisely of the reflections
`s_i • ξ` of weights `ξ ∈ L_k(μ)` along simple roots `i : b.support` with
`0 < weightCoords P b ξ i`. -/
theorem orbitLevel_succ_eq {μ : M} (hμ : μ ∈ RootPairing.dominantChamber P b) (k : ℕ) :
    orbitLevel P b μ (k + 1) =
      {η | ∃ i : b.support, ∃ ξ ∈ orbitLevel P b μ k,
        0 < weightCoords P b ξ i ∧ RootPairing.weylGroup.ofIdx P i • ξ = η} := by
  ext η
  simp only [mem_orbitLevel, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨horb, hlvl⟩
    obtain ⟨w, v, hv, hη, hw⟩ := exists_weylLength_eq_weightLevel P b η
    have horb_v : v ∈ MulAction.orbit P.weylGroup μ := by
      obtain ⟨u, rfl⟩ := horb
      change u • μ = w • v at hη
      exact ⟨w⁻¹ * u, by change (w⁻¹ * u) • μ = v; rw [mul_smul, hη, inv_smul_smul]⟩
    have hv_eq : v = μ := TauCeti.eq_of_mem_orbit_of_mem_dominantChamber P b horb_v hμ hv
    subst hv_eq
    have hw_len : weylLength P b w = k + 1 := hw.trans hlvl
    have hw_inv_ne : w⁻¹ ≠ 1 := by
      intro h1
      have hw1 : w = 1 := inv_eq_one.mp h1
      rw [hw1, weylLength_one] at hw_len
      omega
    obtain ⟨i_raw, hi_supp, hi_inv⟩ :=
      TauCeti.exists_mem_support_mem_inversions_of_ne_one P b hw_inv_ne
    let i : b.support := ⟨i_raw, hi_supp⟩
    have hneg_root : P.weylGroupToPerm w⁻¹ (i : ι) ∈ TauCeti.negRoots P b :=
      (TauCeti.mem_negRoots P b _).mpr ((TauCeti.mem_inversions P b w⁻¹ i).mp hi_inv).2
    have hle : P.coroot' (P.weylGroupToPerm w⁻¹ (i : ι)) v ≤ 0 :=
      RootPairing.coroot'_nonpos_of_mem_negRoots P b hv hneg_root
    have hcor_eq : P.coroot' (i : ι) η = P.coroot' (P.weylGroupToPerm w⁻¹ (i : ι)) v := by
      have h := RootPairing.coroot'_weylGroupToPerm_smul P w⁻¹ (i : ι) (w • v)
      rw [inv_smul_smul, ← hη] at h
      exact h.symm
    have hne0 : P.coroot' (i : ι) η ≠ 0 := by
      intro h0
      have hfix : RootPairing.weylGroup.ofIdx P i • η = η :=
        TauCeti.ofIdx_smul_eq_self_of_coroot'_eq_zero h0
      have hsmul : (RootPairing.weylGroup.ofIdx P i * w) • v = η := by
        rw [mul_smul, ← hη, hfix]
      have hdown := weylLength_ofIdx_mul_add_one_of_inv_mem_negRoots P b w i.2 hneg_root
      have hmin := weightLevel_le_weylLength P b (RootPairing.weylGroup.ofIdx P i * w) hv
      rw [hsmul] at hmin
      omega
    have hneg_coord : weightCoords P b η i < 0 := by
      rw [weightCoords_apply]
      exact lt_of_le_of_ne (hcor_eq ▸ hle) hne0
    set ξ := RootPairing.weylGroup.ofIdx P i • η with hξ_def
    have hpos_ξ : 0 < weightCoords P b ξ i := by
      rw [hξ_def, weightCoords_ofIdx_smul_self]
      exact neg_pos.mpr hneg_coord
    have hsξ : RootPairing.weylGroup.ofIdx P i • ξ = η := by
      rw [hξ_def, smul_smul, RootPairing.weylGroup.ofIdx_mul_self, one_smul]
    have hξ_orb : ξ ∈ MulAction.orbit P.weylGroup v := by
      obtain ⟨u, rfl⟩ := horb
      exact ⟨RootPairing.weylGroup.ofIdx P i * u, mul_smul _ u v⟩
    have hξ_lvl : weightLevel P b ξ = k := by
      have hadd := weightLevel_ofIdx_smul_add_one_of_neg P b η hneg_coord
      rw [← hξ_def, hlvl] at hadd
      omega
    exact ⟨i, ξ, ⟨hξ_orb, hξ_lvl⟩, hpos_ξ, hsξ⟩
  · rintro ⟨i, ξ, ⟨⟨u, rfl⟩, hξ_lvl⟩, hpos_ξ, rfl⟩
    refine ⟨⟨RootPairing.weylGroup.ofIdx P i * u, mul_smul _ u μ⟩, ?_⟩
    exact (weightLevel_ofIdx_smul_of_pos P b (u • μ) hpos_ξ).trans (by rw [hξ_lvl])

end FlipReduced

end OrbitLevels

/-! ### §2.4 Snow's Repetition-Free Level Theorem and Typographical Sharpness -/

section SnowTheorem

variable {ι R M N : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  (P : RootPairing ι R M N) [Finite ι] [P.IsCrystallographic] [P.IsReduced]
  (b : P.Base) [Finite P.weylGroup]

/-- The set of valid Snow transition pairs `(ν, p)` from `orbitLevel P b μ k` with respect to an
ordered indexing `e : κ ≃ b.support`. -/
def SnowValidPairs {κ : Type*} [LinearOrder κ] (e : κ ≃ b.support) (μ : M) (k : ℕ) :
    Set (M × κ) :=
  {pair | pair.1 ∈ orbitLevel P b μ k ∧
    0 < weightCoords P b pair.1 (e pair.2) ∧
    ∀ q : κ, pair.2 < q →
      0 ≤ weightCoords P b (RootPairing.weylGroup.ofIdx P (e pair.2) • pair.1) (e q)}

/-- Definitional unfolding of `SnowValidPairs`. -/
lemma snowValidPairs_def {κ : Type*} [LinearOrder κ] (e : κ ≃ b.support) (μ : M) (k : ℕ) :
    SnowValidPairs P b e μ k =
      {pair | pair.1 ∈ orbitLevel P b μ k ∧
        0 < weightCoords P b pair.1 (e pair.2) ∧
        ∀ q : κ, pair.2 < q →
          0 ≤ weightCoords P b (RootPairing.weylGroup.ofIdx P (e pair.2) • pair.1) (e q)} :=
  (rfl)

/-- Membership in `SnowValidPairs`. -/
@[simp, grind =]
theorem mem_snowValidPairs {κ : Type*} [LinearOrder κ] (e : κ ≃ b.support) {μ : M} {k : ℕ}
    {pair : M × κ} :
    pair ∈ SnowValidPairs P b e μ k ↔
      pair.1 ∈ orbitLevel P b μ k ∧
        0 < weightCoords P b pair.1 (e pair.2) ∧
        ∀ q : κ, pair.2 < q →
          0 ≤ weightCoords P b (RootPairing.weylGroup.ofIdx P (e pair.2) • pair.1) (e q) :=
  Iff.rfl

/-- **Self-index typographical witness (general form)**: because `weightCoords (s_i • ν) i =
-weightCoords ν i < 0` whenever `0 < weightCoords ν i`, the literal condition requiring
`0 < weightCoords ν (e p)` together with `0 ≤ weightCoords (s_{e p} • ν) (e p)` is empty for every
`μ`, `k`, and `e`. -/
theorem snowLiteralSelfIndex_empty {κ : Type*} (e : κ ≃ b.support) (μ : M) (k : ℕ) :
    {η : M | ∃ (p : κ) (ν : M), ν ∈ orbitLevel P b μ k ∧
      0 < weightCoords P b ν (e p) ∧
      0 ≤ weightCoords P b (RootPairing.weylGroup.ofIdx P (e p) • ν) (e p) ∧
      RootPairing.weylGroup.ofIdx P (e p) • ν = η} = ∅ := by
  ext η
  simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
  intro p ν _ hpos hnonneg _
  rw [weightCoords_ofIdx_smul_self] at hnonneg
  linarith

section FlipReduced

variable [P.flip.IsReduced]

/-- **Snow's Repetition-Free Parent Uniqueness Theorem** (Snow 1990): fix any linear ordering
`[LinearOrder κ]` on the simple roots via a bijection `e : κ ≃ b.support`, and let
`μ ∈ RootPairing.dominantChamber P b` be any dominant weight (regular or singular). Then for every
`k : ℕ` and every `ξ ∈ orbitLevel P b μ (k + 1)`, there exists a **unique** pair `(ν, p)` with
`ν ∈ orbitLevel P b μ k` and `p : κ` such that `s_{e p} • ν = ξ` and all coordinates of `ξ`
strictly after `p` are nonnegative (`∀ q > p, 0 ≤ weightCoords P b ξ (e q)`). -/
theorem snowExistsUniqueParent {κ : Type*} [LinearOrder κ] (e : κ ≃ b.support)
    {μ : M} (hμ : μ ∈ RootPairing.dominantChamber P b) {k : ℕ} {ξ : M}
    (hξ : ξ ∈ orbitLevel P b μ (k + 1)) :
    ∃! pair : M × κ,
      pair.1 ∈ orbitLevel P b μ k ∧
        RootPairing.weylGroup.ofIdx P (e pair.2) • pair.1 = ξ ∧
        ∀ q : κ, pair.2 < q → 0 ≤ weightCoords P b ξ (e q) := by
  classical
  have : Fintype κ := Fintype.ofEquiv b.support e.symm
  have hξ_lvl : weightLevel P b ξ = k + 1 := ((mem_orbitLevel P b).mp hξ).2
  rw [orbitLevel_succ_eq P b hμ k] at hξ
  obtain ⟨i₀, ν₀, hν₀, hpos₀, hs₀⟩ := hξ
  have hneg₀ : weightCoords P b ξ (e (e.symm i₀)) < 0 := by
    rw [e.apply_symm_apply, ← hs₀, weightCoords_ofIdx_smul_self]
    exact neg_neg_of_pos hpos₀
  set D : Finset κ := Finset.univ.filter fun p ↦ weightCoords P b ξ (e p) < 0
  have hD_ne : D.Nonempty := ⟨e.symm i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hneg₀⟩⟩
  set p_max := D.max' hD_ne
  have hp_neg : weightCoords P b ξ (e p_max) < 0 :=
    (Finset.mem_filter.mp (Finset.max'_mem D hD_ne)).2
  have hp_after : ∀ q : κ, p_max < q → 0 ≤ weightCoords P b ξ (e q) := fun q hlt ↦ by
    by_contra hnot
    exact hlt.not_ge (Finset.le_max' D q
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_not_ge hnot⟩))
  set ν_max := RootPairing.weylGroup.ofIdx P (e p_max) • ξ with hν_max_def
  have hs_max : RootPairing.weylGroup.ofIdx P (e p_max) • ν_max = ξ := by
    rw [hν_max_def, smul_smul, RootPairing.weylGroup.ofIdx_mul_self, one_smul]
  have hν_orb : ν_max ∈ MulAction.orbit P.weylGroup μ := by
    obtain ⟨u, rfl⟩ := ((mem_orbitLevel P b).mp hν₀).1
    rw [hν_max_def, ← hs₀]
    exact ⟨RootPairing.weylGroup.ofIdx P (e p_max) *
      (RootPairing.weylGroup.ofIdx P i₀ * u), by simp [mul_smul]⟩
  have hν_lvl : weightLevel P b ν_max = k := by
    have hadd := weightLevel_ofIdx_smul_add_one_of_neg P b ξ hp_neg
    rw [← hν_max_def, hξ_lvl] at hadd; omega
  refine ⟨(ν_max, p_max), ⟨⟨hν_orb, hν_lvl⟩, hs_max, hp_after⟩, ?_⟩
  rintro ⟨ν, p⟩ ⟨hν, hs, hafter⟩
  dsimp only at hν hs hafter
  have hpos_ν : 0 < weightCoords P b ν (e p) := by
    by_contra hle
    rcases eq_or_lt_of_le (le_of_not_gt hle) with h0 | hlt
    · have := weightLevel_ofIdx_smul_of_eq_zero P b ν h0
      rw [hs, hξ_lvl, hν.2] at this; omega
    · have := (weightLevel_ofIdx_smul_of_neg P b ν hlt).2
      rw [hs, hξ_lvl, hν.2] at this; omega
  have hp_neg' : weightCoords P b ξ (e p) < 0 := by
    rw [← hs, weightCoords_ofIdx_smul_self]; exact neg_neg_of_pos hpos_ν
  have hp_eq : p = p_max := by
    rcases lt_trichotomy p p_max with hlt | rfl | hgt
    · exact absurd (hafter p_max hlt) (not_le_of_gt hp_neg)
    · rfl
    · exact absurd (hp_after p hgt) (not_le_of_gt hp_neg')
  subst hp_eq
  have hν_eq : ν = ν_max := by
    rw [hν_max_def, ← hs, smul_smul, RootPairing.weylGroup.ofIdx_mul_self, one_smul]
  exact Prod.ext hν_eq rfl

/-- **Snow's Repetition-Free Bijection**: the reflection map `(ν, p) ↦ s_{e p} • ν` restricts to
a bijection from `SnowValidPairs P b e μ k` onto `orbitLevel P b μ (k + 1)`. -/
noncomputable def snowTransitionEquiv {κ : Type*} [LinearOrder κ] (e : κ ≃ b.support)
    {μ : M} (hμ : μ ∈ RootPairing.dominantChamber P b) (k : ℕ) :
    SnowValidPairs P b e μ k ≃ orbitLevel P b μ (k + 1) :=
  Equiv.ofBijective
    (fun x ↦ ⟨RootPairing.weylGroup.ofIdx P (e x.1.2) • x.1.1, by
      rcases x with ⟨⟨ν, p⟩, hν, hpos, _⟩
      rw [orbitLevel_succ_eq P b hμ k]
      exact ⟨e p, ν, hν, hpos, rfl⟩⟩)
    ⟨fun ⟨p₁, hp₁⟩ ⟨p₂, hp₂⟩ heq ↦ by
      have hval : RootPairing.weylGroup.ofIdx P (e p₁.2) • p₁.1 =
          RootPairing.weylGroup.ofIdx P (e p₂.2) • p₂.1 := Subtype.ext_iff.mp heq
      set ξ := RootPairing.weylGroup.ofIdx P (e p₁.2) • p₁.1
      have hξ : ξ ∈ orbitLevel P b μ (k + 1) := by
        rw [orbitLevel_succ_eq P b hμ k]
        exact ⟨e p₁.2, p₁.1, hp₁.1, hp₁.2.1, rfl⟩
      obtain ⟨_, -, huniq⟩ := snowExistsUniqueParent P b e hμ hξ
      exact Subtype.ext ((huniq p₁ ⟨hp₁.1, rfl, hp₁.2.2⟩).trans
        (huniq p₂ ⟨hp₂.1, hval.symm, hval.symm ▸ hp₂.2.2⟩).symm),
     fun ⟨ξ, hξ⟩ ↦ by
      obtain ⟨⟨ν, p⟩, ⟨hν, hs, hafter⟩, -⟩ := snowExistsUniqueParent P b e hμ hξ
      dsimp only at hν hs hafter
      have hpos : 0 < weightCoords P b ν (e p) := by
        by_contra hle
        rcases eq_or_lt_of_le (le_of_not_gt hle) with h0 | hlt
        · have := weightLevel_ofIdx_smul_of_eq_zero P b ν h0
          rw [hs, hξ.2, hν.2] at this; omega
        · have := (weightLevel_ofIdx_smul_of_neg P b ν hlt).2
          rw [hs, hξ.2, hν.2] at this; omega
      exact ⟨⟨(ν, p), hν, hpos, hs.symm ▸ hafter⟩, Subtype.ext hs⟩⟩

/-- Pointwise evaluation of `snowTransitionEquiv`. -/
@[simp, grind =]
theorem coe_snowTransitionEquiv_apply {κ : Type*} [LinearOrder κ] (e : κ ≃ b.support)
    {μ : M} (hμ : μ ∈ RootPairing.dominantChamber P b) (k : ℕ)
    (x : SnowValidPairs P b e μ k) :
    (snowTransitionEquiv P b e hμ k x : M) =
      RootPairing.weylGroup.ofIdx P (e x.1.2) • x.1.1 := (rfl)

/-- Concrete specialization of Snow's parent-uniqueness theorem to a `Fin r`-indexed base
`e : Fin r ≃ b.support`. -/
theorem snowExistsUniqueParent_fin {r : ℕ} (e : Fin r ≃ b.support)
    {μ : M} (hμ : μ ∈ RootPairing.dominantChamber P b) {k : ℕ} {ξ : M}
    (hξ : ξ ∈ orbitLevel P b μ (k + 1)) :
    ∃! pair : M × Fin r,
      pair.1 ∈ orbitLevel P b μ k ∧
        RootPairing.weylGroup.ofIdx P (e pair.2) • pair.1 = ξ ∧
        ∀ j : Fin r, pair.2 < j → 0 ≤ weightCoords P b ξ (e j) :=
  snowExistsUniqueParent P b e hμ hξ

end FlipReduced

end SnowTheorem

section SnowTypoRankTwoWitness

open TauCeti.DynkinType

/-- **Concrete rank-two `B₂` witness for the printed subscript misprints**: on the rank-two root
datum `typeBSimplyConnectedRootDatum 2` with dominant weight `μ = ![1, 1]` and `k = 0`, level `1`
`orbitLevel P b μ 1` is nonempty (`s₀ • μ ∈ orbitLevel P b μ 1`), whereas both literal subscript
variants (`x_i ≥ 0` on line 322 and `x_0 ≥ 0` on line 329 at `k = 0`, `i = 0`) exclude `s₀ • μ`. -/
theorem snowLiteralB2Witness :
    let P := typeBSimplyConnectedRootDatum 2
    let b := typeBSimplyConnectedBase 2
    let i₀ : b.support := ⟨typeBSimpleIndex 2 0,
      by rw [typeBSimplyConnectedBase_two_support]; simp⟩
    let i₁ : b.support := ⟨typeBSimpleIndex 2 1,
      by rw [typeBSimplyConnectedBase_two_support]; simp⟩
    let μ : Fin 2 → ℤ := ![1, 1]
    let _ : Finite P.weylGroup := P.finite_weylGroup_of_base b
    μ ∈ RootPairing.openDominantChamber P b ∧
      RootPairing.weylGroup.ofIdx P (i₀ : Fin (2 * 2 ^ 2)) • μ ∈ orbitLevel P b μ 1 ∧
      0 < weightCoords P b μ i₀ ∧
      0 ≤ weightCoords P b (RootPairing.weylGroup.ofIdx P (i₀ : Fin (2 * 2 ^ 2)) • μ) i₁ ∧
      weightCoords P b (RootPairing.weylGroup.ofIdx P (i₀ : Fin (2 * 2 ^ 2)) • μ) i₀ < 0 := by
  set P := typeBSimplyConnectedRootDatum 2
  set b := typeBSimplyConnectedBase 2
  let i₀ : b.support := ⟨typeBSimpleIndex 2 0, by rw [typeBSimplyConnectedBase_two_support]; simp⟩
  let i₁ : b.support := ⟨typeBSimpleIndex 2 1, by rw [typeBSimplyConnectedBase_two_support]; simp⟩
  let μ : Fin 2 → ℤ := ![1, 1]
  let _ : Finite P.weylGroup := P.finite_weylGroup_of_base b
  have hcor : ∀ (k : Fin 2) (v : Fin 2 → ℤ),
      P.coroot' (typeBSimpleIndex 2 k) v = v k := fun k v ↦ by
    rw [LinearMap.flip_apply, toLinearMap_typeBSimplyConnectedRootDatum,
      coroot_typeBSimpleIndex, dotProduct_single, mul_one]
  have hμ_open : μ ∈ RootPairing.openDominantChamber P b := by
    rw [RootPairing.mem_openDominantChamber]
    intro j hj
    rw [typeBSimplyConnectedBase_two_support] at hj
    simp only [Finset.mem_insert, Finset.mem_singleton, b2Index_zero, b2Index_one] at hj
    rcases hj with rfl | rfl
    · rw [hcor 0 μ]; decide
    · rw [hcor 1 μ]; decide
  have hpos₀ : 0 < weightCoords P b μ i₀ := by
    rw [weightCoords_apply]
    change 0 < P.coroot' (typeBSimpleIndex 2 0) μ
    rw [hcor 0 μ]; decide
  have hlvl1 : RootPairing.weylGroup.ofIdx P (i₀ : Fin (2 * 2 ^ 2)) • μ ∈ orbitLevel P b μ 1 := by
    rw [mem_orbitLevel]
    exact ⟨MulAction.mem_orbit μ _,
      (weightLevel_smul_of_mem_openDominantChamber P b hμ_open _).trans (weylLength_ofIdx P b i₀.2)⟩
  have hcoord1 :
      0 ≤ weightCoords P b (RootPairing.weylGroup.ofIdx P (i₀ : Fin (2 * 2 ^ 2)) • μ) i₁ := by
    have h := weightCoords_reflection_B_two_ne_transposed.1
    change weightCoords P b (RootPairing.weylGroup.ofIdx P (i₀ : Fin (2 * 2 ^ 2)) • μ) i₁ = 3 at h
    omega
  have hcoord0 :
      weightCoords P b (RootPairing.weylGroup.ofIdx P (i₀ : Fin (2 * 2 ^ 2)) • μ) i₀ < 0 := by
    rw [weightCoords_ofIdx_smul_self]; exact neg_neg_of_pos hpos₀
  exact ⟨hμ_open, hlvl1, hpos₀, hcoord1, hcoord0⟩

end SnowTypoRankTwoWitness

/-! ### §2.4 Executable Snow Level-Step Lists and Canonical Reduced Words -/

section ExecutableSnow

/-- Coordinate reflection operator `s_p(y)_q = y_q - y_p * C_{p, q}` on fundamental-weight
coordinate vectors `(κ → R)` for a Cartan matrix `C : Matrix κ κ ℤ`. -/
def snowCoordReflect {κ R : Type*} [Ring R] (C : Matrix κ κ ℤ) (p : κ) (y : κ → R) : κ → R :=
  fun q ↦ y q - y p * (C p q : R)

/-- Definitional unfolding of `snowCoordReflect`. -/
lemma snowCoordReflect_def {κ R : Type*} [Ring R] (C : Matrix κ κ ℤ) (p : κ) (y : κ → R) :
    snowCoordReflect C p y = fun q ↦ y q - y p * (C p q : R) := (rfl)

/-- Pointwise evaluation of `snowCoordReflect`. -/
@[simp, grind =]
theorem snowCoordReflect_apply {κ R : Type*} [Ring R] (C : Matrix κ κ ℤ) (p : κ) (y : κ → R)
    (q : κ) :
    snowCoordReflect C p y q = y q - y p * (C p q : R) := (rfl)

/-- Executable Snow predicate testing whether reflecting coordinate vector `y` at index `p`
satisfies `y p > 0` and `(s_p y)_q ≥ 0` for every index `q > p` along `order : List κ`. -/
def snowAcceptsCoord {κ R : Type*} [LT κ] [DecidableLT κ] [Ring R] [LinearOrder R]
    (C : Matrix κ κ ℤ) (order : List κ) (y : κ → R) (p : κ) : Bool :=
  decide (0 < y p) && order.all fun q ↦ decide (p < q → 0 ≤ snowCoordReflect C p y q)

/-- Characterization of `snowAcceptsCoord = true` when `order` covers `κ`. -/
theorem snowAcceptsCoord_eq_true_iff {κ R : Type*} [LT κ] [DecidableLT κ] [Ring R] [LinearOrder R]
    (C : Matrix κ κ ℤ) {order : List κ} (hfull : ∀ q : κ, q ∈ order) (y : κ → R) (p : κ) :
    snowAcceptsCoord C order y p = true ↔
      0 < y p ∧ ∀ q : κ, p < q → 0 ≤ snowCoordReflect C p y q := by
  simp only [snowAcceptsCoord, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  exact ⟨fun ⟨hp, hall⟩ ↦ ⟨hp, fun q hlt ↦ hall q (hfull q) hlt⟩,
    fun ⟨hp, hall⟩ ↦ ⟨hp, fun q _ hlt ↦ hall q hlt⟩⟩

/-- **Executable Snow level-step operator on coordinate vectors**: given an ordered duplicate-free
list `order : List κ` of all simple-root indices and the current level `L : List (κ → R)`,
computes the next level without duplicate checks or hash sets. -/
def snowNextLevel {κ R : Type*} [LT κ] [DecidableLT κ] [Ring R] [LinearOrder R]
    (C : Matrix κ κ ℤ) (order : List κ) (L : List (κ → R)) : List (κ → R) :=
  L.flatMap fun y ↦
    (order.filter fun p ↦ snowAcceptsCoord C order y p).map fun p ↦ snowCoordReflect C p y

/-- Iterated Snow coordinate-level enumerator starting from `[y₀]`. -/
def snowLevels {κ R : Type*} [LT κ] [DecidableLT κ] [Ring R] [LinearOrder R]
    (C : Matrix κ κ ℤ) (order : List κ) (y₀ : κ → R) : ℕ → List (κ → R)
  | 0 => [y₀]
  | k + 1 => snowNextLevel C order (snowLevels C order y₀ k)

/-- Executable Snow level-step operator carrying both the coordinate vector `y : κ → R` and the
accumulated reduced word `ω : List κ` (`s_{p_1} ⋯ s_{p_k}`). -/
def snowNextWordLevel {κ R : Type*} [LT κ] [DecidableLT κ] [Ring R] [LinearOrder R]
    (C : Matrix κ κ ℤ) (order : List κ) (L : List ((κ → R) × List κ)) :
    List ((κ → R) × List κ) :=
  L.flatMap fun yw ↦
    (order.filter fun p ↦ snowAcceptsCoord C order yw.1 p).map fun p ↦
      (snowCoordReflect C p yw.1, p :: yw.2)

/-- Iterated Snow enumerator of `(coordinate_vector, reduced_word)` pairs starting from
`[(y₀, [])]`. -/
def snowWordLevels {κ R : Type*} [LT κ] [DecidableLT κ] [Ring R] [LinearOrder R]
    (C : Matrix κ κ ℤ) (order : List κ) (y₀ : κ → R) : ℕ → List ((κ → R) × List κ)
  | 0 => [(y₀, [])]
  | k + 1 => snowNextWordLevel C order (snowWordLevels C order y₀ k)

/-- Projecting the first component of `snowWordLevels` recovers `snowLevels`. -/
theorem map_fst_snowWordLevels {κ R : Type*} [LT κ] [DecidableLT κ] [Ring R] [LinearOrder R]
    (C : Matrix κ κ ℤ) (order : List κ) (y₀ : κ → R) (k : ℕ) :
    (snowWordLevels C order y₀ k).map Prod.fst = snowLevels C order y₀ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [snowWordLevels, snowLevels, snowNextWordLevel, snowNextLevel,
      List.map_flatMap, List.map_map, Function.comp_def]
    rw [← ih, List.flatMap_map]

section RootSystemSoundness

variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] (P : RootPairing ι R M N) (b : P.Base)

/-- Reindexed Cartan matrix `C_{p, q} = b.cartanMatrix (e p) (e q)` along `e : κ ≃ b.support`. -/
noncomputable def reindexedCartan [P.IsCrystallographic] {κ : Type*} (e : κ ≃ b.support) :
    Matrix κ κ ℤ :=
  Matrix.of fun p q ↦ b.cartanMatrix (e p) (e q)

/-- Reindexed coordinate map `p ↦ weightCoords P b x (e p)`. -/
def reindexedCoords {κ : Type*} (e : κ ≃ b.support) (x : M) : κ → R :=
  fun p ↦ weightCoords P b x (e p)

/-- Injectivity of `reindexedCoords P b e` on the weight space `M` of a root system. -/
theorem reindexedCoords_injective [P.IsRootSystem] {κ : Type*} (e : κ ≃ b.support) :
    Injective (reindexedCoords P b e) := by
  intro x y hxy
  rw [eq_sum_weightCoords_smul_fundamentalWeightBasis P b x,
    eq_sum_weightCoords_smul_fundamentalWeightBasis P b y]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h := congrFun hxy (e.symm i)
  simp only [reindexedCoords, e.apply_symm_apply] at h
  rw [h]

/-- Equivariance of `reindexedCoords` with `snowCoordReflect`: reflecting `x` by `s_{e p}` matches
applying `snowCoordReflect (reindexedCartan P b e) p` to `reindexedCoords P b e x`. -/
theorem reindexedCoords_ofIdx_smul [P.IsCrystallographic] {κ : Type*} (e : κ ≃ b.support) (p : κ)
    (x : M) :
    reindexedCoords P b e (RootPairing.weylGroup.ofIdx P (e p) • x) =
      snowCoordReflect (reindexedCartan P b e) p (reindexedCoords P b e x) := by
  ext q
  simp only [reindexedCoords, snowCoordReflect_apply, reindexedCartan, Matrix.of_apply]
  exact weightCoords_ofIdx_smul P b (e p) (e q) x

/-- Product in `P.weylGroup` of an index word `ω : List κ` along `e : κ ≃ b.support`. -/
noncomputable def reindexedWordProd [Finite ι] [CharZero R] [IsDomain R] [P.IsCrystallographic]
    [P.IsReduced] {κ : Type*} (e : κ ≃ b.support) (ω : List κ) : P.weylGroup :=
  (TauCeti.weylCoxeterSystem P b).wordProd (ω.map e)

/-- Empty word evaluates to `1` under `reindexedWordProd`. -/
@[simp]
theorem reindexedWordProd_nil [Finite ι] [CharZero R] [IsDomain R] [P.IsCrystallographic]
    [P.IsReduced] {κ : Type*} (e : κ ≃ b.support) :
    reindexedWordProd P b e [] = 1 :=
  (TauCeti.weylCoxeterSystem P b).wordProd_nil

/-- Cons word step under `reindexedWordProd`. -/
@[simp]
theorem reindexedWordProd_cons [Finite ι] [CharZero R] [IsDomain R] [P.IsCrystallographic]
    [P.IsReduced] {κ : Type*} (e : κ ≃ b.support) (p : κ) (ω : List κ) :
    reindexedWordProd P b e (p :: ω) =
      RootPairing.weylGroup.ofIdx P (e p) * reindexedWordProd P b e ω := by
  rw [reindexedWordProd, List.map_cons, CoxeterSystem.wordProd_cons,
    TauCeti.weylCoxeterSystem_simple]
  rfl

section OrderedRootSystem

variable [LinearOrder R] [IsStrictOrderedRing R] [Finite ι] [P.IsCrystallographic] [P.IsReduced]
  [P.flip.IsReduced] [P.IsRootSystem]

/-- **Completeness and duplicate-freeness of `snowLevels`**: for any root system `P`, base `b`,
linear order `e : κ ≃ b.support`, duplicate-free complete index list `order : List κ`, and
dominant weight `μ ∈ RootPairing.dominantChamber P b` (regular or singular), `snowLevels` produces
at every level `k` a `List.Nodup` list whose elements are in exact bijection with
`orbitLevel P b μ k` via `reindexedCoords P b e`. -/
theorem nodup_and_mem_snowLevels_iff {κ : Type*} [LinearOrder κ]
    (e : κ ≃ b.support) {order : List κ} (hnodup_ord : order.Nodup) (hfull : ∀ q : κ, q ∈ order)
    {μ : M} (hμ : μ ∈ RootPairing.dominantChamber P b) (k : ℕ) :
    let _ : Finite P.weylGroup := RootPairing.finite_weylGroup P
    (snowLevels (reindexedCartan P b e) order (reindexedCoords P b e μ) k).Nodup ∧
      ∀ y : κ → R,
        y ∈ snowLevels (reindexedCartan P b e) order (reindexedCoords P b e μ) k ↔
          ∃ ξ ∈ orbitLevel P b μ k, reindexedCoords P b e ξ = y := by
  let _ : Finite P.weylGroup := RootPairing.finite_weylGroup P
  induction k with
  | zero =>
    refine ⟨List.nodup_singleton _, fun y ↦ ?_⟩
    simp only [snowLevels, List.mem_singleton, orbitLevel_zero_of_mem_dominantChamber P b hμ,
      Set.mem_singleton_iff, exists_eq_left]
    exact ⟨fun h ↦ h.symm, fun h ↦ h.symm⟩
  | succ k ih =>
    obtain ⟨hnodup_k, hmem_k⟩ := ih
    have hmem_succ : ∀ y : κ → R,
        y ∈ snowLevels (reindexedCartan P b e) order (reindexedCoords P b e μ) (k + 1) ↔
          ∃ ξ ∈ orbitLevel P b μ (k + 1), reindexedCoords P b e ξ = y := by
      intro y
      simp only [snowLevels, snowNextLevel, List.mem_flatMap, List.mem_map, List.mem_filter]
      constructor
      · rintro ⟨z, hz, p, ⟨_, hacc⟩, rfl⟩
        obtain ⟨ν, hν, rfl⟩ := (hmem_k z).mp hz
        rw [snowAcceptsCoord_eq_true_iff _ hfull] at hacc
        refine ⟨RootPairing.weylGroup.ofIdx P (e p) • ν, ?_, reindexedCoords_ofIdx_smul P b e p ν⟩
        rw [orbitLevel_succ_eq P b hμ k]
        exact ⟨e p, ν, hν, hacc.1, rfl⟩
      · rintro ⟨ξ, hξ, rfl⟩
        obtain ⟨⟨ν, p⟩, ⟨hν, hs, hafter⟩, -⟩ := snowExistsUniqueParent P b e hμ hξ
        dsimp only at hν hs hafter
        have hpos : 0 < weightCoords P b ν (e p) := by
          by_contra hle
          rcases eq_or_lt_of_le (le_of_not_gt hle) with h0 | hlt
          · have := weightLevel_ofIdx_smul_of_eq_zero P b ν h0
            rw [hs, hξ.2, hν.2] at this; omega
          · have := (weightLevel_ofIdx_smul_of_neg P b ν hlt).2
            rw [hs, hξ.2, hν.2] at this; omega
        refine ⟨reindexedCoords P b e ν, (hmem_k _).mpr ⟨ν, hν, rfl⟩, p,
          ⟨hfull p, (snowAcceptsCoord_eq_true_iff _ hfull _ p).mpr ⟨hpos, ?_⟩⟩, ?_⟩
        · intro q hlt
          rw [← reindexedCoords_ofIdx_smul P b e p ν, hs]
          exact hafter q hlt
        · rw [← reindexedCoords_ofIdx_smul P b e p ν, hs]
    refine ⟨?_, hmem_succ⟩
    rw [snowLevels, snowNextLevel, List.nodup_flatMap]
    refine ⟨fun z hz ↦ ?_, hnodup_k.pairwise_of_forall_ne fun z₁ hz₁ z₂ hz₂ hne ↦ ?_⟩
    · obtain ⟨ν, hν, rfl⟩ := (hmem_k z).mp hz
      rw [List.nodup_map_iff_inj_on (hnodup_ord.filter _)]
      intro p₁ hp₁ p₂ hp₂ hp_eq
      rw [List.mem_filter, snowAcceptsCoord_eq_true_iff _ hfull] at hp₁ hp₂
      have hsmul_eq : RootPairing.weylGroup.ofIdx P (e p₁) • ν =
          RootPairing.weylGroup.ofIdx P (e p₂) • ν :=
        reindexedCoords_injective P b e
          (by rwa [reindexedCoords_ofIdx_smul, reindexedCoords_ofIdx_smul])
      set ξ := RootPairing.weylGroup.ofIdx P (e p₁) • ν
      have hξ : ξ ∈ orbitLevel P b μ (k + 1) := by
        rw [orbitLevel_succ_eq P b hμ k]
        exact ⟨e p₁, ν, hν, hp₁.2.1, rfl⟩
      obtain ⟨_, -, huniq⟩ := snowExistsUniqueParent P b e hμ hξ
      have h₁ := huniq (ν, p₁) ⟨hν, rfl, fun q hlt ↦ by
        have hq := hp₁.2.2 q hlt; rwa [← reindexedCoords_ofIdx_smul P b e p₁ ν] at hq⟩
      have h₂ := huniq (ν, p₂) ⟨hν, hsmul_eq.symm, fun q hlt ↦ by
        have hq := hp₂.2.2 q hlt; rwa [← reindexedCoords_ofIdx_smul P b e p₂ ν, ← hsmul_eq] at hq⟩
      exact congrArg Prod.snd (h₁.trans h₂.symm)
    · dsimp only [Function.onFun]
      rw [List.disjoint_left]
      intro y hy₁ hy₂
      obtain ⟨ν₁, hν₁, rfl⟩ := (hmem_k z₁).mp hz₁
      obtain ⟨ν₂, hν₂, rfl⟩ := (hmem_k z₂).mp hz₂
      rw [List.mem_map] at hy₁ hy₂
      obtain ⟨p₁, hp₁, rfl⟩ := hy₁
      obtain ⟨p₂, hp₂, heq⟩ := hy₂
      rw [List.mem_filter, snowAcceptsCoord_eq_true_iff _ hfull] at hp₁ hp₂
      have hsmul_eq : RootPairing.weylGroup.ofIdx P (e p₁) • ν₁ =
          RootPairing.weylGroup.ofIdx P (e p₂) • ν₂ :=
        reindexedCoords_injective P b e
          (by rwa [reindexedCoords_ofIdx_smul, reindexedCoords_ofIdx_smul, eq_comm])
      set ξ := RootPairing.weylGroup.ofIdx P (e p₁) • ν₁
      have hξ : ξ ∈ orbitLevel P b μ (k + 1) := by
        rw [orbitLevel_succ_eq P b hμ k]; exact ⟨e p₁, ν₁, hν₁, hp₁.2.1, rfl⟩
      obtain ⟨_, -, huniq⟩ := snowExistsUniqueParent P b e hμ hξ
      have h₁ := huniq (ν₁, p₁) ⟨hν₁, rfl, fun q hlt ↦ by
        have hq := hp₁.2.2 q hlt; rwa [← reindexedCoords_ofIdx_smul P b e p₁ ν₁] at hq⟩
      have h₂ := huniq (ν₂, p₂) ⟨hν₂, hsmul_eq.symm, fun q hlt ↦ by
        have hq := hp₂.2.2 q hlt; rwa [← reindexedCoords_ofIdx_smul P b e p₂ ν₂, ← hsmul_eq] at hq⟩
      exact hne (congrArg (reindexedCoords P b e) (Prod.ext_iff.mp (h₁.trans h₂.symm)).1)

/-- Duplicate-freeness of `snowLevels` for every dominant weight `μ ∈ dominantChamber P b`. -/
theorem nodup_snowLevels {κ : Type*} [LinearOrder κ]
    (e : κ ≃ b.support) {order : List κ} (hnodup_ord : order.Nodup) (hfull : ∀ q : κ, q ∈ order)
    {μ : M} (hμ : μ ∈ RootPairing.dominantChamber P b) (k : ℕ) :
    (snowLevels (reindexedCartan P b e) order (reindexedCoords P b e μ) k).Nodup :=
  (nodup_and_mem_snowLevels_iff P b e hnodup_ord hfull hμ k).1

/-- Exact membership correspondence between `snowLevels` and `orbitLevel P b μ k`. -/
theorem mem_snowLevels_iff_mem_orbitLevel {κ : Type*} [LinearOrder κ]
    (e : κ ≃ b.support) {order : List κ} (hnodup_ord : order.Nodup) (hfull : ∀ q : κ, q ∈ order)
    {μ : M} (hμ : μ ∈ RootPairing.dominantChamber P b) (k : ℕ) (ξ : M) :
    let _ : Finite P.weylGroup := RootPairing.finite_weylGroup P
    reindexedCoords P b e ξ ∈
        snowLevels (reindexedCartan P b e) order (reindexedCoords P b e μ) k ↔
      ξ ∈ orbitLevel P b μ k := by
  let _ : Finite P.weylGroup := RootPairing.finite_weylGroup P
  rw [(nodup_and_mem_snowLevels_iff P b e hnodup_ord hfull hμ k).2]
  exact ⟨fun ⟨η, hη, heq⟩ ↦ reindexedCoords_injective P b e heq ▸ hη,
    fun hξ ↦ ⟨ξ, hξ, rfl⟩⟩

/-- Soundness invariant of `snowWordLevels`: every entry `(y, ω)` at level `k` has `ω.length = k`,
spells a reduced word (`weylLength P b (reindexedWordProd P b e ω) = k`), and moves `μ` to the
weight with coordinates `y`. -/
theorem mem_snowWordLevels_invariant {κ : Type*} [LinearOrder κ]
    (e : κ ≃ b.support) {order : List κ} (hfull : ∀ q : κ, q ∈ order)
    {μ : M} (hμ : μ ∈ RootPairing.dominantChamber P b) (k : ℕ) :
    let _ : Finite P.weylGroup := RootPairing.finite_weylGroup P
    ∀ yw ∈ snowWordLevels (reindexedCartan P b e) order (reindexedCoords P b e μ) k,
      yw.2.length = k ∧
        weylLength P b (reindexedWordProd P b e yw.2) = k ∧
        weightLevel P b (reindexedWordProd P b e yw.2 • μ) = k ∧
        reindexedCoords P b e (reindexedWordProd P b e yw.2 • μ) = yw.1 := by
  let _ : Finite P.weylGroup := RootPairing.finite_weylGroup P
  dsimp only
  induction k with
  | zero =>
    rintro ⟨y, ω⟩ hmem
    simp only [snowWordLevels, List.mem_singleton, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl⟩
    simp [weightLevel_eq_zero_of_mem_dominantChamber P b hμ]
  | succ k ih =>
    rintro ⟨y, ω⟩ hmem
    simp only [snowWordLevels, snowNextWordLevel, List.mem_flatMap, List.mem_map,
      List.mem_filter, Prod.mk.injEq] at hmem
    obtain ⟨⟨z, ω₀⟩, hmem₀, p, ⟨_, hacc⟩, rfl, rfl⟩ := hmem
    obtain ⟨hlen₀, hweyl₀, hlvl₀, hcoord₀⟩ := ih (z, ω₀) hmem₀
    rw [snowAcceptsCoord_eq_true_iff _ hfull] at hacc
    have hpos : 0 < weightCoords P b (reindexedWordProd P b e ω₀ • μ) (e p) := by
      have h := hacc.1
      rwa [← hcoord₀] at h
    have hup := inv_mem_posRoots_and_weylLength_of_weightCoords_pos P b hμ hpos
    refine ⟨by simp [hlen₀], ?_, ?_, ?_⟩
    · rw [reindexedWordProd_cons, hup.2, hweyl₀]
    · rw [reindexedWordProd_cons, mul_smul, weightLevel_ofIdx_smul_of_pos P b _ hpos, hlvl₀]
    · rw [reindexedWordProd_cons, mul_smul, reindexedCoords_ofIdx_smul, hcoord₀]

/-- **Repetition-free enumeration of Weyl-group elements on regular dominant weights**: when
`μ ∈ RootPairing.openDominantChamber P b`, mapping `snowWordLevels` by `reindexedWordProd`
produces a `List.Nodup` list containing every `w : P.weylGroup` of Coxeter length `k` exactly
once. -/
theorem nodup_map_wordProd_snowWordLevels {κ : Type*} [LinearOrder κ]
    (e : κ ≃ b.support) {order : List κ} (hnodup_ord : order.Nodup) (hfull : ∀ q : κ, q ∈ order)
    {μ : M} (hμ : μ ∈ RootPairing.openDominantChamber P b) (k : ℕ) :
    ((snowWordLevels (reindexedCartan P b e) order (reindexedCoords P b e μ) k).map
      (fun yw ↦ reindexedWordProd P b e yw.2)).Nodup := by
  have hμ_dom : μ ∈ RootPairing.dominantChamber P b :=
    RootPairing.openDominantChamber_subset_dominantChamber P b hμ
  have hnodup_fst :
      ((snowWordLevels (reindexedCartan P b e) order (reindexedCoords P b e μ) k).map
        Prod.fst).Nodup := by
    rw [map_fst_snowWordLevels]
    exact nodup_snowLevels P b e hnodup_ord hfull hμ_dom k
  have hnodup_yw :
      (snowWordLevels (reindexedCartan P b e) order (reindexedCoords P b e μ) k).Nodup :=
    List.Nodup.of_map Prod.fst hnodup_fst
  rw [List.nodup_map_iff_inj_on hnodup_yw]
  intro yw₁ h₁ yw₂ h₂ hw_eq
  have hinv₁ := mem_snowWordLevels_invariant P b e hfull hμ_dom k yw₁ h₁
  have hinv₂ := mem_snowWordLevels_invariant P b e hfull hμ_dom k yw₂ h₂
  have hfst_eq : yw₁.1 = yw₂.1 := by rw [← hinv₁.2.2.2, ← hinv₂.2.2.2, hw_eq]
  rw [List.nodup_map_iff_inj_on hnodup_yw] at hnodup_fst
  exact hnodup_fst yw₁ h₁ yw₂ h₂ hfst_eq

/-- Every `w : P.weylGroup` of Coxeter length `k` appears in the `reindexedWordProd` image of
`snowWordLevels` starting from any `μ ∈ RootPairing.openDominantChamber P b`. -/
theorem mem_map_wordProd_snowWordLevels_iff {κ : Type*} [LinearOrder κ]
    (e : κ ≃ b.support) {order : List κ} (hnodup_ord : order.Nodup) (hfull : ∀ q : κ, q ∈ order)
    {μ : M} (hμ : μ ∈ RootPairing.openDominantChamber P b) (k : ℕ) (w : P.weylGroup) :
    w ∈ (snowWordLevels (reindexedCartan P b e) order (reindexedCoords P b e μ) k).map
        (fun yw ↦ reindexedWordProd P b e yw.2) ↔
      weylLength P b w = k := by
  let _ : Finite P.weylGroup := RootPairing.finite_weylGroup P
  have hμ_dom : μ ∈ RootPairing.dominantChamber P b :=
    RootPairing.openDominantChamber_subset_dominantChamber P b hμ
  constructor
  · rw [List.mem_map]
    rintro ⟨yw, hyw, rfl⟩
    exact (mem_snowWordLevels_invariant P b e hfull hμ_dom k yw hyw).2.1
  · intro hlen
    have horb : w • μ ∈ orbitLevel P b μ k :=
      ⟨MulAction.mem_orbit μ w,
        (weightLevel_smul_of_mem_openDominantChamber P b hμ w).trans hlen⟩
    have hmem_coord := (mem_snowLevels_iff_mem_orbitLevel P b e hnodup_ord hfull hμ_dom k
      (w • μ)).mpr horb
    rw [← map_fst_snowWordLevels, List.mem_map] at hmem_coord
    obtain ⟨yw, hyw, hfst⟩ := hmem_coord
    have hinv := mem_snowWordLevels_invariant P b e hfull hμ_dom k yw hyw
    have hw_eq : reindexedWordProd P b e yw.2 = w :=
      smul_right_injective_of_mem_openDominantChamber P b hμ
        (reindexedCoords_injective P b e (hinv.2.2.2.trans hfst))
    exact List.mem_map.mpr ⟨yw, hyw, hw_eq⟩

/-- **Unique Snow canonical reduced word** of an element `w : P.weylGroup` relative to a strictly
dominant weight `μ ∈ RootPairing.openDominantChamber P b` and an ordered indexing
`e : κ ≃ b.support`: for every `w`, there exists a unique reduced word `ω : List κ` in
`snowWordLevels` at level `weylLength P b w` whose word product equals `w`. -/
theorem existsUnique_snowCanonicalWord {κ : Type*} [LinearOrder κ]
    (e : κ ≃ b.support) {order : List κ} (hnodup_ord : order.Nodup) (hfull : ∀ q : κ, q ∈ order)
    {μ : M} (hμ : μ ∈ RootPairing.openDominantChamber P b) (w : P.weylGroup) :
    ∃! ω : List κ,
      (reindexedCoords P b e (w • μ), ω) ∈
          snowWordLevels (reindexedCartan P b e) order (reindexedCoords P b e μ)
            (weylLength P b w) ∧
        reindexedWordProd P b e ω = w ∧
        ω.length = weylLength P b w := by
  have hμ_dom : μ ∈ RootPairing.dominantChamber P b :=
    RootPairing.openDominantChamber_subset_dominantChamber P b hμ
  have hmem := (mem_map_wordProd_snowWordLevels_iff P b e hnodup_ord hfull hμ
    (weylLength P b w) w).mpr rfl
  rw [List.mem_map] at hmem
  obtain ⟨⟨y, ω⟩, hyw, hw_eq⟩ := hmem
  have hinv := mem_snowWordLevels_invariant P b e hfull hμ_dom (weylLength P b w) (y, ω) hyw
  have hy_eq : reindexedCoords P b e (w • μ) = y := hw_eq ▸ hinv.2.2.2
  refine ⟨ω, ⟨hy_eq ▸ hyw, hw_eq, hinv.1⟩, ?_⟩
  rintro ω' ⟨hyw', hw_eq', -⟩
  have hnodup_map := nodup_map_wordProd_snowWordLevels P b e hnodup_ord hfull hμ (weylLength P b w)
  have hnodup_yw :
      (snowWordLevels (reindexedCartan P b e) order (reindexedCoords P b e μ)
        (weylLength P b w)).Nodup :=
    List.Nodup.of_map _ hnodup_map
  rw [List.nodup_map_iff_inj_on hnodup_yw] at hnodup_map
  exact congrArg Prod.snd (hnodup_map (reindexedCoords P b e (w • μ), ω') hyw'
    (reindexedCoords P b e (w • μ), ω) (hy_eq ▸ hyw) (hw_eq'.trans hw_eq.symm))

/-- Canonical reduced word `snowCanonicalWord` extracted from Snow's level traversal for any
`w : P.weylGroup`. -/
noncomputable def snowCanonicalWord {κ : Type*} [LinearOrder κ]
    (e : κ ≃ b.support) {order : List κ} (hnodup_ord : order.Nodup) (hfull : ∀ q : κ, q ∈ order)
    {μ : M} (hμ : μ ∈ RootPairing.openDominantChamber P b) (w : P.weylGroup) : List κ :=
  (existsUnique_snowCanonicalWord P b e hnodup_ord hfull hμ w).choose

/-- `snowCanonicalWord` spells `w` and has length equal to `weylLength P b w`. -/
theorem snowCanonicalWord_spec {κ : Type*} [LinearOrder κ]
    (e : κ ≃ b.support) {order : List κ} (hnodup_ord : order.Nodup) (hfull : ∀ q : κ, q ∈ order)
    {μ : M} (hμ : μ ∈ RootPairing.openDominantChamber P b) (w : P.weylGroup) :
    reindexedWordProd P b e (snowCanonicalWord P b e hnodup_ord hfull hμ w) = w ∧
      (snowCanonicalWord P b e hnodup_ord hfull hμ w).length = weylLength P b w := by
  have h := (existsUnique_snowCanonicalWord P b e hnodup_ord hfull hμ w).choose_spec.1
  exact ⟨h.2.1, h.2.2⟩

end OrderedRootSystem

end RootSystemSoundness

end ExecutableSnow

end Papers.arxiv_2212_03156
