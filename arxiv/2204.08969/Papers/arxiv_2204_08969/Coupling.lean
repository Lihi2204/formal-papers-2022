

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jürgen Voigt, "Couplings and primitives on
   topological spaces", arXiv:2204.08969 (v3), https://arxiv.org/abs/2204.08969. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.LocallyConstant.Basic
import TauCeti.AlgebraicTopology.FundamentalGroupoid.Glue
import TauCeti.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-!
# Couplings and Primitives on Topological Spaces

This module formalizes the topological theory of couplings and primitives on open covers of
simply connected spaces, together with path-subdivision telescoping formulas, uniqueness up to an
additive constant on preconnected spaces, gluing of locally defined functions differing by
constants on overlaps, a hypothesis-sharpness counterexample on the unit circle, and a concrete
two-dimensional Euclidean witness, under standard Lean axioms.

Given a family `𝒰` of subsets of a carrier `Ω` and an additive commutative group `K`, a
*coupling* `d : Coupling 𝒰 K` assigns an element `d_{UV} ∈ K` to every pair `(U, V) ∈ 𝒰 × 𝒰`
whose intersection `U ∩ V` is nonempty (`IntersectingPairs 𝒰`). A map `C : 𝒰 → K` is a
*primitive* of `d` (`IsPrimitive 𝒰 d C`) if `d_{UV} = C_V - C_U` on every intersecting pair. Every
coupling admitting a primitive satisfies the antisymmetry and triple-overlap cocycle conditions
(`IsCompatibleCoupling 𝒰 d`). Conversely, when `Ω` is a simply connected topological space and `𝒰`
is an open cover of `Ω` by path-connected sets, every compatible coupling admits a primitive
(`exists_primitive_of_simplyConnected`).

## Main declarations

* `Papers.arxiv_2204_08969.IntersectingPairs`: the set `{(U, V) ∈ 𝒰 × 𝒰 | (U ∩ V).Nonempty}`
  of intersecting pairs from `𝒰`.
* `Papers.arxiv_2204_08969.Coupling`: a map `IntersectingPairs 𝒰 → K` together with
  `Papers.arxiv_2204_08969.Coupling.eval`.
* `Papers.arxiv_2204_08969.IsPrimitive`: the relation `d (U, V) = C V - C U` on all intersecting
  pairs.
* `Papers.arxiv_2204_08969.IsCompatibleCoupling`: antisymmetry `d_{UV} = -d_{VU}` and
  triple-overlap cocycle `d_{UW} = d_{UV} + d_{VW}` on nonempty triple intersections `U ∩ V ∩ W`.
* `Papers.arxiv_2204_08969.diffCoupling`: the coboundary coupling `(U, V) ↦ C V - C U` of a map
  `C : 𝒰 → K`.
* `Papers.arxiv_2204_08969.IsPrimitive.sub_eq_sub_of_preconnectedSpace`: uniqueness of primitives
  up to a single additive constant across nonempty cover members on a preconnected space.
* `Papers.arxiv_2204_08969.exists_indexed_primitive_of_simplyConnected` and
  `Papers.arxiv_2204_08969.exists_indexed_primitive_of_isPathConnected`: existence of primitives
  for compatible couplings on indexed open covers of simply connected spaces.
* `Papers.arxiv_2204_08969.exists_primitive_of_simplyConnected`: existence of primitives for
  compatible couplings on path-connected open covers `𝒰 : Set (Set Ω)` of simply connected spaces.
* `Papers.arxiv_2204_08969.exists_monotone_subdivision_mem_cover` and
  `Papers.arxiv_2204_08969.subdivisionSum`: monotone path subdivisions subordinate to an open
  cover and their telescoping coupling sums.
* `Papers.arxiv_2204_08969.exists_global_add_primitive_of_sub_const` and
  `Papers.arxiv_2204_08969.exists_global_sub_const_of_simplyConnected`: global gluing of local
  functions whose pairwise differences are constant on nonempty overlaps.
* `Papers.arxiv_2204_08969.exists_compatibleCoupling_not_exists_primitive_addCircle`: sharpness
  of `SimplyConnectedSpace Ω` via a compatible coupling without primitive on `AddCircle (1 : ℝ)`.
* `Papers.arxiv_2204_08969.exists_nonconstant_local_functions_euclideanSpace_fin_two`: concrete
  two-dimensional non-vacuity witness on `EuclideanSpace ℝ (Fin 2)`.

## Source correspondence

*  (Section 1 definitions & minimal requirements):
  `Papers.arxiv_2204_08969.IntersectingPairs`, `Papers.arxiv_2204_08969.Coupling`,
  `Papers.arxiv_2204_08969.IsPrimitive`, `Papers.arxiv_2204_08969.diffCoupling`,
  `Papers.arxiv_2204_08969.isPrimitive_diffCoupling`,
  `Papers.arxiv_2204_08969.isCompatibleCoupling_diffCoupling`,
  `Papers.arxiv_2204_08969.IsPrimitive.isCompatibleCoupling`.
*  (compatibility conditions `(1.1)`):
  `Papers.arxiv_2204_08969.IsCompatibleCoupling`.
*  (existence of primitives on simply connected spaces):
  `Papers.arxiv_2204_08969.exists_primitive_of_simplyConnected`,
  `Papers.arxiv_2204_08969.exists_primitive_of_simplyConnected_of_joinedIn`,
  `Papers.arxiv_2204_08969.exists_indexed_primitive_of_simplyConnected`,
  `Papers.arxiv_2204_08969.exists_indexed_primitive_of_isPathConnected`.
*  (path subdivision subordinate to an open cover):
  `Papers.arxiv_2204_08969.exists_monotone_subdivision_mem_cover`.
*  (path-subdivision coupling sum and invariance):
  `Papers.arxiv_2204_08969.subdivisionChain`, `Papers.arxiv_2204_08969.subdivisionSum`,
  `Papers.arxiv_2204_08969.IsPrimitive.sum_subdivisionChain_eq`,
  `Papers.arxiv_2204_08969.IsPrimitive.subdivisionSum_eq`,
  `Papers.arxiv_2204_08969.subdivisionSum_eq_subdivisionSum_of_simplyConnected`.
*  (gluing local functions with constant overlap differences):
  `Papers.arxiv_2204_08969.exists_global_add_primitive_of_sub_const`,
  `Papers.arxiv_2204_08969.exists_global_sub_const_of_simplyConnected`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2204_08969

open CategoryTheory Set
open scoped Topology unitInterval

/-! ### Couplings, primitives, and compatibility conditions -/

section SetTheoretic

variable {Ω K : Type*}

/-- The set `{(U, V) ∈ 𝒰 × 𝒰 | (U ∩ V).Nonempty}` of intersecting pairs from a family `𝒰` of
subsets of `Ω`. -/
@[expose] def IntersectingPairs (𝒰 : Set (Set Ω)) : Set (Set Ω × Set Ω) :=
  {p | p.1 ∈ 𝒰 ∧ p.2 ∈ 𝒰 ∧ (p.1 ∩ p.2).Nonempty}

theorem intersectingPairs_def (𝒰 : Set (Set Ω)) :
    IntersectingPairs 𝒰 = {p | p.1 ∈ 𝒰 ∧ p.2 ∈ 𝒰 ∧ (p.1 ∩ p.2).Nonempty} :=
  rfl

@[simp, grind =]
theorem mem_intersectingPairs {𝒰 : Set (Set Ω)} {p : Set Ω × Set Ω} :
    p ∈ IntersectingPairs 𝒰 ↔ p.1 ∈ 𝒰 ∧ p.2 ∈ 𝒰 ∧ (p.1 ∩ p.2).Nonempty :=
  Iff.rfl

/-- Swapping components preserves membership in `IntersectingPairs 𝒰`. -/
theorem swap_mem_intersectingPairs {𝒰 : Set (Set Ω)} {p : Set Ω × Set Ω}
    (hp : p ∈ IntersectingPairs 𝒰) : p.swap ∈ IntersectingPairs 𝒰 :=
  ⟨hp.2.1, hp.1, Set.inter_comm p.1 p.2 ▸ hp.2.2⟩

@[grind =]
theorem swap_mem_intersectingPairs_iff {𝒰 : Set (Set Ω)} {p : Set Ω × Set Ω} :
    p.swap ∈ IntersectingPairs 𝒰 ↔ p ∈ IntersectingPairs 𝒰 :=
  ⟨fun h ↦ Prod.swap_swap p ▸ swap_mem_intersectingPairs h, swap_mem_intersectingPairs⟩

/-- Every nonempty member `U ∈ 𝒰` forms a diagonal intersecting pair `(U, U)`. -/
theorem diag_mem_intersectingPairs {𝒰 : Set (Set Ω)} {U : Set Ω}
    (hU : U ∈ 𝒰) (hne : U.Nonempty) : (U, U) ∈ IntersectingPairs 𝒰 :=
  ⟨hU, hU, by rwa [Set.inter_self]⟩

/-- A `K`-valued coupling on a family `𝒰` of subsets of `Ω`, assigning a value in `K` to each
intersecting pair in `IntersectingPairs 𝒰`. -/
abbrev Coupling (𝒰 : Set (Set Ω)) (K : Type*) : Type _ :=
  IntersectingPairs 𝒰 → K

/-- Evaluate a coupling `d : Coupling 𝒰 K` on sets `U, V ∈ 𝒰` with nonempty intersection. -/
@[expose] def Coupling.eval {𝒰 : Set (Set Ω)} (d : Coupling 𝒰 K) {U V : Set Ω}
    (hU : U ∈ 𝒰) (hV : V ∈ 𝒰) (hUV : (U ∩ V).Nonempty) : K :=
  d ⟨(U, V), hU, hV, hUV⟩

theorem Coupling.eval_def {𝒰 : Set (Set Ω)} (d : Coupling 𝒰 K) {U V : Set Ω}
    (hU : U ∈ 𝒰) (hV : V ∈ 𝒰) (hUV : (U ∩ V).Nonempty) :
    d.eval hU hV hUV = d ⟨(U, V), hU, hV, hUV⟩ :=
  rfl

@[simp, grind =]
theorem Coupling.eval_mk {𝒰 : Set (Set Ω)} (d : Coupling 𝒰 K) {U V : Set Ω}
    (hU : U ∈ 𝒰) (hV : V ∈ 𝒰) (hUV : (U ∩ V).Nonempty) :
    d.eval hU hV hUV = d ⟨(U, V), hU, hV, hUV⟩ :=
  rfl

variable [AddCommGroup K]

/-- A map `C : 𝒰 → K` is a primitive of a coupling `d : Coupling 𝒰 K` if
`d (U, V) = C V - C U` holds for all `U, V ∈ 𝒰` with `(U ∩ V).Nonempty`. -/
@[expose] def IsPrimitive (𝒰 : Set (Set Ω)) (d : Coupling 𝒰 K) (C : 𝒰 → K) : Prop :=
  ∀ ⦃U V : Set Ω⦄ (hU : U ∈ 𝒰) (hV : V ∈ 𝒰) (hUV : (U ∩ V).Nonempty),
    d ⟨(U, V), hU, hV, hUV⟩ = C ⟨V, hV⟩ - C ⟨U, hU⟩

theorem isPrimitive_def (𝒰 : Set (Set Ω)) (d : Coupling 𝒰 K) (C : 𝒰 → K) :
    IsPrimitive 𝒰 d C =
      ∀ ⦃U V : Set Ω⦄ (hU : U ∈ 𝒰) (hV : V ∈ 𝒰) (hUV : (U ∩ V).Nonempty),
        d ⟨(U, V), hU, hV, hUV⟩ = C ⟨V, hV⟩ - C ⟨U, hU⟩ :=
  rfl

@[simp, grind =]
theorem isPrimitive_iff {𝒰 : Set (Set Ω)} {d : Coupling 𝒰 K} {C : 𝒰 → K} :
    IsPrimitive 𝒰 d C ↔
      ∀ ⦃U V : Set Ω⦄ (hU : U ∈ 𝒰) (hV : V ∈ 𝒰) (hUV : (U ∩ V).Nonempty),
        d ⟨(U, V), hU, hV, hUV⟩ = C ⟨V, hV⟩ - C ⟨U, hU⟩ :=
  Iff.rfl

/-- Evaluate a coupling on an intersecting pair via a primitive. -/
theorem IsPrimitive.apply {𝒰 : Set (Set Ω)} {d : Coupling 𝒰 K} {C : 𝒰 → K}
    (hC : IsPrimitive 𝒰 d C) {U V : Set Ω} (hU : U ∈ 𝒰) (hV : V ∈ 𝒰)
    (hUV : (U ∩ V).Nonempty) :
    d ⟨(U, V), hU, hV, hUV⟩ = C ⟨V, hV⟩ - C ⟨U, hU⟩ :=
  hC hU hV hUV

/-- Evaluate `d.eval` via a primitive `C` of `d`. -/
theorem IsPrimitive.eval_eq {𝒰 : Set (Set Ω)} {d : Coupling 𝒰 K} {C : 𝒰 → K}
    (hC : IsPrimitive 𝒰 d C) {U V : Set Ω} (hU : U ∈ 𝒰) (hV : V ∈ 𝒰)
    (hUV : (U ∩ V).Nonempty) :
    d.eval hU hV hUV = C ⟨V, hV⟩ - C ⟨U, hU⟩ :=
  hC hU hV hUV

/-- Characterization of `IsPrimitive` quantified directly over `IntersectingPairs 𝒰`. -/
theorem isPrimitive_iff_forall_pair {𝒰 : Set (Set Ω)} {d : Coupling 𝒰 K} {C : 𝒰 → K} :
    IsPrimitive 𝒰 d C ↔
      ∀ p : IntersectingPairs 𝒰, d p = C ⟨p.1.2, p.2.2.1⟩ - C ⟨p.1.1, p.2.1⟩ :=
  ⟨fun hC ⟨⟨_, _⟩, hU, hV, hUV⟩ ↦ hC hU hV hUV,
    fun h _ _ hU hV hUV ↦ h ⟨(_, _), hU, hV, hUV⟩⟩

/-- Compatibility conditions for a coupling `d : Coupling 𝒰 K`: antisymmetry `d_{UV} = -d_{VU}` on
every intersecting pair and the cocycle identity `d_{UW} = d_{UV} + d_{VW}` whenever
`U ∩ V ∩ W` is nonempty. -/
@[expose] def IsCompatibleCoupling (𝒰 : Set (Set Ω)) (d : Coupling 𝒰 K) : Prop :=
  (∀ ⦃U V : Set Ω⦄ (hU : U ∈ 𝒰) (hV : V ∈ 𝒰) (hUV : (U ∩ V).Nonempty),
    d ⟨(U, V), hU, hV, hUV⟩ = -d ⟨(V, U), hV, hU, Set.inter_comm U V ▸ hUV⟩) ∧
  (∀ ⦃U V W : Set Ω⦄ (hU : U ∈ 𝒰) (hV : V ∈ 𝒰) (hW : W ∈ 𝒰) (hUVW : (U ∩ V ∩ W).Nonempty),
    d ⟨(U, W), hU, hW, hUVW.mono (Set.inter_subset_inter_left W Set.inter_subset_left)⟩ =
      d ⟨(U, V), hU, hV, hUVW.mono Set.inter_subset_left⟩ +
      d ⟨(V, W), hV, hW, hUVW.mono (Set.inter_subset_inter_left W Set.inter_subset_right)⟩)

theorem isCompatibleCoupling_def (𝒰 : Set (Set Ω)) (d : Coupling 𝒰 K) :
    IsCompatibleCoupling 𝒰 d =
      ((∀ ⦃U V : Set Ω⦄ (hU : U ∈ 𝒰) (hV : V ∈ 𝒰) (hUV : (U ∩ V).Nonempty),
        d ⟨(U, V), hU, hV, hUV⟩ = -d ⟨(V, U), hV, hU, Set.inter_comm U V ▸ hUV⟩) ∧
      (∀ ⦃U V W : Set Ω⦄ (hU : U ∈ 𝒰) (hV : V ∈ 𝒰) (hW : W ∈ 𝒰) (hUVW : (U ∩ V ∩ W).Nonempty),
        d ⟨(U, W), hU, hW, hUVW.mono (Set.inter_subset_inter_left W Set.inter_subset_left)⟩ =
          d ⟨(U, V), hU, hV, hUVW.mono Set.inter_subset_left⟩ +
          d ⟨(V, W), hV, hW, hUVW.mono (Set.inter_subset_inter_left W Set.inter_subset_right)⟩)) :=
  rfl

@[simp, grind =]
theorem isCompatibleCoupling_iff {𝒰 : Set (Set Ω)} {d : Coupling 𝒰 K} :
    IsCompatibleCoupling 𝒰 d ↔
      (∀ ⦃U V : Set Ω⦄ (hU : U ∈ 𝒰) (hV : V ∈ 𝒰) (hUV : (U ∩ V).Nonempty),
        d ⟨(U, V), hU, hV, hUV⟩ = -d ⟨(V, U), hV, hU, Set.inter_comm U V ▸ hUV⟩) ∧
      (∀ ⦃U V W : Set Ω⦄ (hU : U ∈ 𝒰) (hV : V ∈ 𝒰) (hW : W ∈ 𝒰) (hUVW : (U ∩ V ∩ W).Nonempty),
        d ⟨(U, W), hU, hW, hUVW.mono (Set.inter_subset_inter_left W Set.inter_subset_left)⟩ =
          d ⟨(U, V), hU, hV, hUVW.mono Set.inter_subset_left⟩ +
          d ⟨(V, W), hV, hW, hUVW.mono (Set.inter_subset_inter_left W Set.inter_subset_right)⟩) :=
  Iff.rfl

/-- Antisymmetry `d_{UV} = -d_{VU}` of a compatible coupling. -/
theorem IsCompatibleCoupling.symm_eq_neg {𝒰 : Set (Set Ω)} {d : Coupling 𝒰 K}
    (hd : IsCompatibleCoupling 𝒰 d) {U V : Set Ω}
    (hU : U ∈ 𝒰) (hV : V ∈ 𝒰) (hUV : (U ∩ V).Nonempty)
    (hVU : (V ∩ U).Nonempty := Set.inter_comm U V ▸ hUV) :
    d ⟨(U, V), hU, hV, hUV⟩ = -d ⟨(V, U), hV, hU, hVU⟩ :=
  hd.1 hU hV hUV

/-- Antisymmetry of `Coupling.eval` for a compatible coupling. -/
theorem IsCompatibleCoupling.eval_symm_eq_neg {𝒰 : Set (Set Ω)} {d : Coupling 𝒰 K}
    (hd : IsCompatibleCoupling 𝒰 d) {U V : Set Ω}
    (hU : U ∈ 𝒰) (hV : V ∈ 𝒰) (hUV : (U ∩ V).Nonempty)
    (hVU : (V ∩ U).Nonempty := Set.inter_comm U V ▸ hUV) :
    d.eval hU hV hUV = -d.eval hV hU hVU :=
  hd.1 hU hV hUV

/-- Triple-overlap cocycle identity `d_{UW} = d_{UV} + d_{VW}` of a compatible coupling. -/
theorem IsCompatibleCoupling.cocycle {𝒰 : Set (Set Ω)} {d : Coupling 𝒰 K}
    (hd : IsCompatibleCoupling 𝒰 d) {U V W : Set Ω}
    (hU : U ∈ 𝒰) (hV : V ∈ 𝒰) (hW : W ∈ 𝒰) (hUVW : (U ∩ V ∩ W).Nonempty)
    (hUW : (U ∩ W).Nonempty := hUVW.mono (Set.inter_subset_inter_left W Set.inter_subset_left))
    (hUV : (U ∩ V).Nonempty := hUVW.mono Set.inter_subset_left)
    (hVW : (V ∩ W).Nonempty := hUVW.mono (Set.inter_subset_inter_left W Set.inter_subset_right)) :
    d ⟨(U, W), hU, hW, hUW⟩ = d ⟨(U, V), hU, hV, hUV⟩ + d ⟨(V, W), hV, hW, hVW⟩ :=
  hd.2 hU hV hW hUVW

/-- Triple-overlap cocycle identity for `Coupling.eval` of a compatible coupling. -/
theorem IsCompatibleCoupling.eval_cocycle {𝒰 : Set (Set Ω)} {d : Coupling 𝒰 K}
    (hd : IsCompatibleCoupling 𝒰 d) {U V W : Set Ω}
    (hU : U ∈ 𝒰) (hV : V ∈ 𝒰) (hW : W ∈ 𝒰) (hUVW : (U ∩ V ∩ W).Nonempty)
    (hUW : (U ∩ W).Nonempty := hUVW.mono (Set.inter_subset_inter_left W Set.inter_subset_left))
    (hUV : (U ∩ V).Nonempty := hUVW.mono Set.inter_subset_left)
    (hVW : (V ∩ W).Nonempty := hUVW.mono (Set.inter_subset_inter_left W Set.inter_subset_right)) :
    d.eval hU hW hUW = d.eval hU hV hUV + d.eval hV hW hVW :=
  hd.2 hU hV hW hUVW

/-- Diagonal vanishing `d_{UU} = 0` over any `AddCommGroup K` (including groups with 2-torsion),
deduced from the triple cocycle `d_{UU} = d_{UU} + d_{UU}`. -/
theorem IsCompatibleCoupling.diag_eq_zero {𝒰 : Set (Set Ω)} {d : Coupling 𝒰 K}
    (hd : IsCompatibleCoupling 𝒰 d) {U : Set Ω} (hU : U ∈ 𝒰) (hUU : (U ∩ U).Nonempty) :
    d ⟨(U, U), hU, hU, hUU⟩ = 0 := by
  rcases hUU with ⟨x, hx, _⟩
  have hUU' : (U ∩ U).Nonempty := ⟨x, Set.mem_inter hx hx⟩
  have hUUU : (U ∩ U ∩ U).Nonempty := ⟨x, Set.mem_inter (Set.mem_inter hx hx) hx⟩
  simpa using (hd.cocycle hU hU hU hUUU hUU' hUU' hUU').symm

/-- Diagonal vanishing for `Coupling.eval` of a compatible coupling. -/
theorem IsCompatibleCoupling.eval_diag_eq_zero {𝒰 : Set (Set Ω)} {d : Coupling 𝒰 K}
    (hd : IsCompatibleCoupling 𝒰 d) {U : Set Ω} (hU : U ∈ 𝒰) (hUU : (U ∩ U).Nonempty) :
    d.eval hU hU hUU = 0 :=
  hd.diag_eq_zero hU hUU

/-- Any coupling satisfying the triple-overlap cocycle identity automatically satisfies
antisymmetry and therefore `IsCompatibleCoupling`. -/
theorem IsCompatibleCoupling.of_cocycle {𝒰 : Set (Set Ω)} {d : Coupling 𝒰 K}
    (hcocycle : ∀ ⦃U V W : Set Ω⦄ (hU : U ∈ 𝒰) (hV : V ∈ 𝒰) (hW : W ∈ 𝒰)
      (hUVW : (U ∩ V ∩ W).Nonempty),
      d ⟨(U, W), hU, hW, hUVW.mono (Set.inter_subset_inter_left W Set.inter_subset_left)⟩ =
        d ⟨(U, V), hU, hV, hUVW.mono Set.inter_subset_left⟩ +
        d ⟨(V, W), hV, hW, hUVW.mono (Set.inter_subset_inter_left W Set.inter_subset_right)⟩) :
    IsCompatibleCoupling 𝒰 d := by
  refine ⟨fun U V hU hV hUV ↦ ?_, hcocycle⟩
  rcases hUV with ⟨x, hxU, hxV⟩
  have hUUU : (U ∩ U ∩ U).Nonempty := ⟨x, Set.mem_inter (Set.mem_inter hxU hxU) hxU⟩
  have hdiag : d ⟨(U, U), hU, hU, ⟨x, Set.mem_inter hxU hxU⟩⟩ = 0 := by
    simpa using (hcocycle hU hU hU hUUU).symm
  have hUVU : (U ∩ V ∩ U).Nonempty := ⟨x, Set.mem_inter (Set.mem_inter hxU hxV) hxU⟩
  have hsum := hcocycle hU hV hU hUVU
  rw [hdiag] at hsum
  exact eq_neg_of_add_eq_zero_left hsum.symm

/-- The coboundary coupling `d_{UV} = C_V - C_U` induced by a map `C : 𝒰 → K`. -/
@[expose] def diffCoupling (𝒰 : Set (Set Ω)) (C : 𝒰 → K) : Coupling 𝒰 K :=
  fun p ↦ C ⟨p.1.2, p.2.2.1⟩ - C ⟨p.1.1, p.2.1⟩

theorem diffCoupling_def (𝒰 : Set (Set Ω)) (C : 𝒰 → K) :
    diffCoupling 𝒰 C = fun p ↦ C ⟨p.1.2, p.2.2.1⟩ - C ⟨p.1.1, p.2.1⟩ :=
  rfl

@[simp, grind =]
theorem diffCoupling_apply (𝒰 : Set (Set Ω)) (C : 𝒰 → K) (p : IntersectingPairs 𝒰) :
    diffCoupling 𝒰 C p = C ⟨p.1.2, p.2.2.1⟩ - C ⟨p.1.1, p.2.1⟩ :=
  rfl

/-- Every map `C : 𝒰 → K` is a primitive of its induced difference coupling `diffCoupling 𝒰 C`. -/
theorem isPrimitive_diffCoupling (𝒰 : Set (Set Ω)) (C : 𝒰 → K) :
    IsPrimitive 𝒰 (diffCoupling 𝒰 C) C :=
  fun _ _ _ _ _ ↦ rfl

/-- Every difference coupling `diffCoupling 𝒰 C` satisfies `IsCompatibleCoupling`. -/
theorem isCompatibleCoupling_diffCoupling (𝒰 : Set (Set Ω)) (C : 𝒰 → K) :
    IsCompatibleCoupling 𝒰 (diffCoupling 𝒰 C) := by
  refine ⟨fun _ _ _ _ _ ↦ ?_, fun _ _ _ _ _ _ _ ↦ ?_⟩ <;> simp

/-- If `C` is a primitive of `d`, then `d` equals `diffCoupling 𝒰 C`. -/
theorem IsPrimitive.eq_diffCoupling {𝒰 : Set (Set Ω)} {d : Coupling 𝒰 K} {C : 𝒰 → K}
    (hC : IsPrimitive 𝒰 d C) : d = diffCoupling 𝒰 C := by
  funext ⟨⟨U, V⟩, hU, hV, hUV⟩
  exact hC hU hV hUV

/-- Necessity of compatibility: every coupling admitting a primitive satisfies
`IsCompatibleCoupling`. -/
theorem IsPrimitive.isCompatibleCoupling {𝒰 : Set (Set Ω)} {d : Coupling 𝒰 K} {C : 𝒰 → K}
    (hC : IsPrimitive 𝒰 d C) : IsCompatibleCoupling 𝒰 d := by
  rw [hC.eq_diffCoupling]
  exact isCompatibleCoupling_diffCoupling 𝒰 C

end SetTheoretic

/-! ### Uniqueness of primitives up to an additive constant -/

section Uniqueness

/-- On a preconnected topological space `Ω` covered by open sets `𝒰`, any two primitives `C₁` and
`C₂` of the same coupling `d` differ by the same additive constant across all nonempty members of
`𝒰`. -/
theorem IsPrimitive.sub_eq_sub_of_preconnectedSpace {Ω : Type*} [TopologicalSpace Ω]
    [PreconnectedSpace Ω] {K : Type*} [AddCommGroup K] {𝒰 : Set (Set Ω)}
    (h𝒰_open : ∀ U ∈ 𝒰, IsOpen U) (h𝒰_cov : ⋃₀ 𝒰 = Set.univ)
    {d : Coupling 𝒰 K} {C₁ C₂ : 𝒰 → K}
    (hC₁ : IsPrimitive 𝒰 d C₁) (hC₂ : IsPrimitive 𝒰 d C₂)
    {U V : 𝒰} (hU : U.1.Nonempty) (hV : V.1.Nonempty) :
    C₁ U - C₂ U = C₁ V - C₂ V := by
  classical
  have hoverlap : ∀ (A B : 𝒰) {x : Ω}, x ∈ A.1 → x ∈ B.1 → C₁ A - C₂ A = C₁ B - C₂ B := by
    intro A B x hxA hxB
    have hAB : (A.1 ∩ B.1).Nonempty := ⟨x, Set.mem_inter hxA hxB⟩
    have heq : C₁ B - C₁ A = C₂ B - C₂ A :=
      (hC₁.apply A.2 B.2 hAB).symm.trans (hC₂.apply A.2 B.2 hAB)
    calc
      C₁ A - C₂ A = C₁ B - (C₁ B - C₁ A) - C₂ A := by abel
      _ = C₁ B - (C₂ B - C₂ A) - C₂ A := by rw [heq]
      _ = C₁ B - C₂ B := by abel
  have hmem : ∀ x : Ω, ∃ W : 𝒰, x ∈ W.1 := by
    intro x
    obtain ⟨W, hW, hxW⟩ := Set.mem_sUnion.mp (h𝒰_cov.symm ▸ Set.mem_univ x)
    exact ⟨⟨W, hW⟩, hxW⟩
  choose u hu using hmem
  let g : Ω → K := fun x ↦ C₁ (u x) - C₂ (u x)
  have hg_eq : ∀ (W : 𝒰) {x : Ω}, x ∈ W.1 → g x = C₁ W - C₂ W :=
    fun W _ hxW ↦ hoverlap (u _) W (hu _) hxW
  have hg_loc : IsLocallyConstant g :=
    (IsLocallyConstant.iff_exists_open g).mpr fun x ↦
      ⟨(u x).1, h𝒰_open _ (u x).2, hu x, fun y hy ↦ hg_eq (u x) hy⟩
  obtain ⟨x, hxU⟩ := hU
  obtain ⟨y, hyV⟩ := hV
  calc
    C₁ U - C₂ U = g x := (hg_eq U hxU).symm
    _ = g y := hg_loc.apply_eq_of_preconnectedSpace x y
    _ = C₁ V - C₂ V := hg_eq V hyV

end Uniqueness

/-! ### Existence of primitives on simply connected spaces -/

section Existence

/-- **Existence of primitives for indexed open covers of simply connected spaces** (weakened to
path-joinability within each cover member). Let `U : ι → Set Ω` be an open cover of a simply
connected space `Ω` such that any two points in `U i` can be joined by a path inside `U i`. Every
family `d i j : (U i ∩ U j).Nonempty → K` satisfying antisymmetry and the triple-overlap cocycle
identity admits a primitive `C : ι → K` with `d i j h = C j - C i`. -/
theorem exists_indexed_primitive_of_simplyConnected {Ω : Type*} [TopologicalSpace Ω]
    [SimplyConnectedSpace Ω] {ι : Type*} {K : Type*} [AddCommGroup K] (U : ι → Set Ω)
    (hU_open : ∀ i, IsOpen (U i))
    (hU_joined : ∀ i, ∀ x ∈ U i, ∀ y ∈ U i, JoinedIn (U i) x y)
    (hU_cov : ⋃ i, U i = Set.univ) (d : ∀ i j, (U i ∩ U j).Nonempty → K)
    (hd_symm : ∀ i j (h : (U i ∩ U j).Nonempty),
      d i j h = -d j i (Set.inter_comm (U i) (U j) ▸ h))
    (hd_cocycle : ∀ i j k (h : (U i ∩ U j ∩ U k).Nonempty),
      d i k (h.mono (Set.inter_subset_inter_left (U k) Set.inter_subset_left)) =
        d i j (h.mono Set.inter_subset_left) +
        d j k (h.mono (Set.inter_subset_inter_left (U k) Set.inter_subset_right))) :
    ∃ C : ι → K, ∀ i j (h : (U i ∩ U j).Nonempty), d i j h = C j - C i := by
  classical
  have hw_ex : ∀ x : Ω, ∃ i : ι, x ∈ U i := fun x ↦
    Set.mem_iUnion.mp (hU_cov.symm ▸ Set.mem_univ x)
  choose w hw using hw_ex
  have hnhds : ∀ x : Ω, ∃ i : ι, U i ∈ 𝓝 x := fun x ↦
    ⟨w x, (hU_open (w x)).mem_nhds (hw x)⟩
  let F : ∀ i, FundamentalGroupoid (U i) ⥤ SingleObj (Multiplicative K) := fun i ↦
    SingleObj.differenceFunctor fun y ↦
      Multiplicative.ofAdd
        (d i (w y.as.1) (Set.nonempty_of_mem (Set.mem_inter y.as.2 (hw y.as.1))))
  have hF : ∀ i j,
      FundamentalGroupoid.map
          (ContinuousMap.inclusion (Set.inter_subset_left : U i ∩ U j ⊆ U i)) ⋙ F i =
        FundamentalGroupoid.map
          (ContinuousMap.inclusion (Set.inter_subset_right : U i ∩ U j ⊆ U j)) ⋙ F j := by
    intro i j
    refine CategoryTheory.Functor.ext (fun _ ↦ rfl) fun a b _ ↦ ?_
    apply Multiplicative.toAdd.injective
    simp only [Functor.comp_map, F, SingleObj.differenceFunctor_map, Category.id_comp,
      Category.comp_id, eqToHom_refl, toAdd_mul, toAdd_inv, toAdd_ofAdd]
    have ha : (U i ∩ U j ∩ U (w a.as.1)).Nonempty :=
      Set.nonempty_of_mem (Set.mem_inter (Set.mem_inter a.as.2.1 a.as.2.2) (hw a.as.1))
    have hb : (U i ∩ U j ∩ U (w b.as.1)).Nonempty :=
      Set.nonempty_of_mem (Set.mem_inter (Set.mem_inter b.as.2.1 b.as.2.2) (hw b.as.1))
    change d i (w b.as.1) (hb.mono (Set.inter_subset_inter_left _ Set.inter_subset_left)) +
        -d i (w a.as.1) (ha.mono (Set.inter_subset_inter_left _ Set.inter_subset_left)) =
      d j (w b.as.1) (hb.mono (Set.inter_subset_inter_left _ Set.inter_subset_right)) +
        -d j (w a.as.1) (ha.mono (Set.inter_subset_inter_left _ Set.inter_subset_right))
    rw [hd_cocycle i j (w a.as.1) ha, hd_cocycle i j (w b.as.1) hb]
    abel
  let G := TauCeti.FundamentalGroupoid.glue hnhds F hF
  let x₀ : Ω := Classical.arbitrary Ω
  let Φ : Ω → K := fun x ↦
    Multiplicative.toAdd
      (G.map (default : FundamentalGroupoid.mk x₀ ⟶ FundamentalGroupoid.mk x))
  have hlocal : ∀ (i : ι) {y x : Ω} (hy : y ∈ U i) (hx : x ∈ U i),
      Φ x + d (w x) i (Set.nonempty_of_mem (Set.mem_inter (hw x) hx)) =
        Φ y + d (w y) i (Set.nonempty_of_mem (Set.mem_inter (hw y) hy)) := by
    intro i y x hy hx
    let p := (hU_joined i y hy x hx).joined_subtype.somePath
    have hglue := Functor.congr_hom
      (TauCeti.FundamentalGroupoid.map_subtypeVal_comp_glue hnhds F hF i)
      (Path.Homotopic.Quotient.mk p :
        FundamentalGroupoid.mk (⟨y, hy⟩ : U i) ⟶ FundamentalGroupoid.mk (⟨x, hx⟩ : U i))
    let q : FundamentalGroupoid.mk y ⟶ FundamentalGroupoid.mk x :=
      (FundamentalGroupoid.map (ContinuousMap.subtypeVal (U i))).map
        (Path.Homotopic.Quotient.mk p)
    have hsub : q = (default : FundamentalGroupoid.mk y ⟶ FundamentalGroupoid.mk x) :=
      Subsingleton.elim _ _
    have hmap : Multiplicative.toAdd
        (G.map (default : FundamentalGroupoid.mk y ⟶ FundamentalGroupoid.mk x)) =
          d i (w x) (Set.nonempty_of_mem (Set.mem_inter hx (hw x))) -
            d i (w y) (Set.nonempty_of_mem (Set.mem_inter hy (hw y))) := by
      rw [← congrArg (fun m ↦ Multiplicative.toAdd (G.map m)) hsub]
      change Multiplicative.toAdd
          (((FundamentalGroupoid.map (ContinuousMap.subtypeVal (U i)) ⋙ G).map
            (Path.Homotopic.Quotient.mk p))) = _
      rw [hglue]
      have heqToHom : ∀ {A B : SingleObj (Multiplicative K)} (h : A = B), eqToHom h = 𝟙 B := by
        rintro A _ rfl; rfl
      rw [heqToHom]
      simp only [SingleObj.id_as_one, SingleObj.comp_as_mul, one_mul, mul_one, F,
        SingleObj.differenceFunctor_map, toAdd_mul, toAdd_inv, toAdd_ofAdd, sub_eq_add_neg]
    have hcomp : Φ x =
        Multiplicative.toAdd
          (G.map (default : FundamentalGroupoid.mk y ⟶ FundamentalGroupoid.mk x)) + Φ y := by
      have hc := G.map_default_comp (FundamentalGroupoid.mk x₀)
        (FundamentalGroupoid.mk y) (FundamentalGroupoid.mk x)
      exact congrArg Multiplicative.toAdd hc.symm
    have hwx := hd_symm (w x) i (Set.nonempty_of_mem (Set.mem_inter (hw x) hx))
    have hwy := hd_symm (w y) i (Set.nonempty_of_mem (Set.mem_inter (hw y) hy))
    rw [hcomp, hmap, hwx, hwy]
    abel
  let C : ι → K := fun i ↦
    if hi : (U i).Nonempty then
      Φ hi.some + d (w hi.some) i (Set.nonempty_of_mem (Set.mem_inter (hw hi.some) hi.some_mem))
    else 0
  have hC_eval : ∀ (i : ι) {x : Ω} (hx : x ∈ U i),
      C i = Φ x + d (w x) i (Set.nonempty_of_mem (Set.mem_inter (hw x) hx)) := by
    intro i x hx
    have hi : (U i).Nonempty := ⟨x, hx⟩
    simp only [C, hi, ↓reduceDIte]
    exact hlocal i hx hi.some_mem
  refine ⟨C, fun i j h ↦ ?_⟩
  rcases h with ⟨x, hxi, hxj⟩
  rw [hC_eval i hxi, hC_eval j hxj]
  have htri : (U (w x) ∩ U i ∩ U j).Nonempty :=
    Set.nonempty_of_mem (Set.mem_inter (Set.mem_inter (hw x) hxi) hxj)
  rw [hd_cocycle (w x) i j htri]
  abel

/-- **Existence of primitives for path-connected indexed open covers of simply connected spaces.**
Every compatible indexed coupling on an open cover of a simply connected space by path-connected
sets admits a primitive `C : ι → K`. -/
theorem exists_indexed_primitive_of_isPathConnected {Ω : Type*} [TopologicalSpace Ω]
    [SimplyConnectedSpace Ω] {ι : Type*} {K : Type*} [AddCommGroup K] (U : ι → Set Ω)
    (hU_open : ∀ i, IsOpen (U i)) (hU_pc : ∀ i, IsPathConnected (U i))
    (hU_cov : ⋃ i, U i = Set.univ) (d : ∀ i j, (U i ∩ U j).Nonempty → K)
    (hd_symm : ∀ i j (h : (U i ∩ U j).Nonempty),
      d i j h = -d j i (Set.inter_comm (U i) (U j) ▸ h))
    (hd_cocycle : ∀ i j k (h : (U i ∩ U j ∩ U k).Nonempty),
      d i k (h.mono (Set.inter_subset_inter_left (U k) Set.inter_subset_left)) =
        d i j (h.mono Set.inter_subset_left) +
        d j k (h.mono (Set.inter_subset_inter_left (U k) Set.inter_subset_right))) :
    ∃ C : ι → K, ∀ i j (h : (U i ∩ U j).Nonempty), d i j h = C j - C i :=
  exists_indexed_primitive_of_simplyConnected U hU_open
    (fun i x hx y hy ↦ (hU_pc i).joinedIn x hx y hy) hU_cov d hd_symm hd_cocycle

/-- Generalized existence of primitives on a simply connected space `Ω` for an open cover
`𝒰 : Set (Set Ω)` whose members are internally path-joinable (allowing `∅ ∈ 𝒰`). -/
theorem exists_primitive_of_simplyConnected_of_joinedIn {Ω : Type*} [TopologicalSpace Ω]
    [SimplyConnectedSpace Ω] {K : Type*} [AddCommGroup K] {𝒰 : Set (Set Ω)}
    (h𝒰_open : ∀ U ∈ 𝒰, IsOpen U)
    (h𝒰_joined : ∀ U ∈ 𝒰, ∀ x ∈ U, ∀ y ∈ U, JoinedIn U x y)
    (h𝒰_cov : ⋃₀ 𝒰 = Set.univ) {d : Coupling 𝒰 K} (hd : IsCompatibleCoupling 𝒰 d) :
    ∃ C : 𝒰 → K, IsPrimitive 𝒰 d C := by
  have hiUnion : (⋃ U : 𝒰, U.1) = Set.univ := by rwa [← Set.sUnion_eq_iUnion]
  obtain ⟨C, hC⟩ := exists_indexed_primitive_of_simplyConnected (fun U : 𝒰 ↦ U.1)
    (fun U ↦ h𝒰_open U.1 U.2) (fun U ↦ h𝒰_joined U.1 U.2) hiUnion
    (fun U V hUV ↦ d ⟨(U.1, V.1), U.2, V.2, hUV⟩)
    (fun U V hUV ↦ hd.symm_eq_neg U.2 V.2 hUV)
    (fun U V W hUVW ↦ hd.cocycle U.2 V.2 W.2 hUVW)
  exact ⟨C, fun U V hU hV hUV ↦ hC ⟨U, hU⟩ ⟨V, hV⟩ hUV⟩

/-- **Existence of primitives for compatible couplings on simply connected spaces.** Let `Ω` be a
simply connected topological space, `𝒰` a covering of `Ω` consisting of path-connected open sets,
and `d : Coupling 𝒰 K` a coupling satisfying `IsCompatibleCoupling 𝒰 d`. Then `d` admits a
primitive `C : 𝒰 → K`. -/
theorem exists_primitive_of_simplyConnected {Ω : Type*} [TopologicalSpace Ω]
    [SimplyConnectedSpace Ω] {K : Type*} [AddCommGroup K] {𝒰 : Set (Set Ω)}
    (h𝒰_open : ∀ U ∈ 𝒰, IsOpen U) (h𝒰_pc : ∀ U ∈ 𝒰, IsPathConnected U)
    (h𝒰_cov : ⋃₀ 𝒰 = Set.univ) {d : Coupling 𝒰 K} (hd : IsCompatibleCoupling 𝒰 d) :
    ∃ C : 𝒰 → K, IsPrimitive 𝒰 d C :=
  exists_primitive_of_simplyConnected_of_joinedIn h𝒰_open
    (fun U hU x hx y hy ↦ (h𝒰_pc U hU).joinedIn x hx y hy) h𝒰_cov hd

end Existence

/-! ### Path subdivisions and telescoping coupling sums -/

section Subdivision

/-- Every path `γ : Path x₀ x` in a topological space `Ω` covered by open sets `𝒰` admits a
finite monotone subdivision `0 = t 0 ≤ ⋯ ≤ t (Fin.last n) = 1` together with cover members
`U : Fin n → 𝒰` such that `γ` maps each subinterval `[t k, t (k + 1)]` into `(U k).1`. -/
theorem exists_monotone_subdivision_mem_cover {Ω : Type*} [TopologicalSpace Ω]
    {𝒰 : Set (Set Ω)} (h𝒰_open : ∀ U ∈ 𝒰, IsOpen U) (h𝒰_cov : ⋃₀ 𝒰 = Set.univ)
    {x₀ x : Ω} (γ : Path x₀ x) :
    ∃ (n : ℕ) (t : Fin (n + 1) → unitInterval) (U : Fin n → 𝒰),
      t 0 = 0 ∧ t (Fin.last n) = 1 ∧ Monotone t ∧
        ∀ (k : Fin n) ⦃s : unitInterval⦄, s ∈ Set.Icc (t k.castSucc) (t k.succ) →
          γ s ∈ (U k).1 := by
  classical
  have hnhds : ∀ s : unitInterval, ∃ V : 𝒰, γ ⁻¹' V.1 ∈ 𝓝 s := by
    intro s
    obtain ⟨W, hW, hxW⟩ := Set.mem_sUnion.mp (h𝒰_cov.symm ▸ Set.mem_univ (γ s))
    exact ⟨⟨W, hW⟩, γ.continuous.continuousAt.preimage_mem_nhds ((h𝒰_open W hW).mem_nhds hxW)⟩
  obtain ⟨n, t, ht0, ht1, ht_mono, hsub⟩ :=
    γ.exists_monotone_range_subpath_subset (U := fun V : 𝒰 ↦ V.1) hnhds
  choose U hU using hsub
  refine ⟨n, t, U, ht0, ht1, ht_mono, fun k s hs ↦ ?_⟩
  have hrange := hU k
  rw [Path.range_subpath_of_le γ (t k.castSucc) (t k.succ) (ht_mono k.castSucc_le_succ)] at hrange
  exact hrange ⟨s, hs, rfl⟩

/-- The extended `(n + 2)`-chain `(U₀, U 0, ..., U (n - 1), U_end)` associated with an `n`-step
subdivision `U : Fin n → 𝒰` from `U₀` to `U_end`. -/
@[expose]
def subdivisionChain {Ω : Type*} {𝒰 : Set (Set Ω)} (U₀ U_end : 𝒰) {n : ℕ} (U : Fin n → 𝒰) :
    Fin (n + 2) → 𝒰 :=
  Fin.cons U₀ (Fin.snoc U U_end)

theorem subdivisionChain_def {Ω : Type*} {𝒰 : Set (Set Ω)} (U₀ U_end : 𝒰) {n : ℕ}
    (U : Fin n → 𝒰) :
    subdivisionChain U₀ U_end U = Fin.cons U₀ (Fin.snoc U U_end) :=
  rfl

@[simp, grind =]
theorem subdivisionChain_zero {Ω : Type*} {𝒰 : Set (Set Ω)} (U₀ U_end : 𝒰) {n : ℕ}
    (U : Fin n → 𝒰) :
    subdivisionChain U₀ U_end U 0 = U₀ :=
  rfl

@[simp, grind =]
theorem subdivisionChain_succ_castSucc {Ω : Type*} {𝒰 : Set (Set Ω)} (U₀ U_end : 𝒰) {n : ℕ}
    (U : Fin n → 𝒰) (k : Fin n) :
    subdivisionChain U₀ U_end U k.castSucc.succ = U k := by
  simp [subdivisionChain]

@[simp, grind =]
theorem subdivisionChain_last {Ω : Type*} {𝒰 : Set (Set Ω)} (U₀ U_end : 𝒰) {n : ℕ}
    (U : Fin n → 𝒰) :
    subdivisionChain U₀ U_end U (Fin.last (n + 1)) = U_end := by
  have hlast : Fin.last (n + 1) = (Fin.last n).succ := rfl
  rw [subdivisionChain_def, hlast, Fin.cons_succ, Fin.snoc_last]

/-- Along a path subdivision subordinate to `U : Fin n → 𝒰`, the partition point `γ (t k)`
witnesses that consecutive sets in `subdivisionChain U₀ U_end U` have nonempty intersection. -/
theorem subdivisionChain_inter_nonempty {Ω : Type*} [TopologicalSpace Ω]
    {𝒰 : Set (Set Ω)} {U₀ U_end : 𝒰} {x₀ x : Ω} (hx₀ : x₀ ∈ U₀.1) (hx : x ∈ U_end.1)
    (γ : Path x₀ x) {n : ℕ} {t : Fin (n + 1) → unitInterval} (ht0 : t 0 = 0)
    (ht1 : t (Fin.last n) = 1) (ht_mono : Monotone t) {U : Fin n → 𝒰}
    (hγU : ∀ (k : Fin n) ⦃s : unitInterval⦄,
      s ∈ Set.Icc (t k.castSucc) (t k.succ) → γ s ∈ (U k).1)
    (k : Fin (n + 1)) :
    ((subdivisionChain U₀ U_end U k.castSucc).1 ∩
      (subdivisionChain U₀ U_end U k.succ).1).Nonempty := by
  refine ⟨γ (t k), ?_, ?_⟩
  · refine Fin.cases ?_ (fun i ↦ ?_) k
    · simpa [ht0] using hx₀
    · change γ (t i.succ) ∈ (subdivisionChain U₀ U_end U i.castSucc.succ).1
      rw [subdivisionChain_succ_castSucc]
      exact hγU i ⟨ht_mono i.castSucc_le_succ, le_rfl⟩
  · refine Fin.lastCases ?_ (fun i ↦ ?_) k
    · change γ (t (Fin.last n)) ∈ (subdivisionChain U₀ U_end U (Fin.last (n + 1))).1
      simpa [ht1] using hx
    · rw [subdivisionChain_succ_castSucc]
      exact hγU i ⟨le_rfl, ht_mono i.castSucc_le_succ⟩

/-- The coupling sum `∑_{k=0}^n d(V_k, V_{k+1})` along the extended subdivision chain
`V = subdivisionChain U₀ U_end U` of a path `γ : Path x₀ x`. -/
@[expose] def subdivisionSum {Ω : Type*} [TopologicalSpace Ω] {K : Type*} [AddCommGroup K]
    {𝒰 : Set (Set Ω)} (d : Coupling 𝒰 K) {U₀ U_end : 𝒰} {x₀ x : Ω}
    (hx₀ : x₀ ∈ U₀.1) (hx : x ∈ U_end.1) (γ : Path x₀ x) {n : ℕ}
    {t : Fin (n + 1) → unitInterval} (ht0 : t 0 = 0) (ht1 : t (Fin.last n) = 1)
    (ht_mono : Monotone t) {U : Fin n → 𝒰}
    (hγU : ∀ (k : Fin n) ⦃s : unitInterval⦄,
      s ∈ Set.Icc (t k.castSucc) (t k.succ) → γ s ∈ (U k).1) : K :=
  ∑ k : Fin (n + 1),
    d.eval (subdivisionChain U₀ U_end U k.castSucc).2
      (subdivisionChain U₀ U_end U k.succ).2
      (subdivisionChain_inter_nonempty hx₀ hx γ ht0 ht1 ht_mono hγU k)

theorem subdivisionSum_def {Ω : Type*} [TopologicalSpace Ω] {K : Type*} [AddCommGroup K]
    {𝒰 : Set (Set Ω)} (d : Coupling 𝒰 K) {U₀ U_end : 𝒰} {x₀ x : Ω}
    (hx₀ : x₀ ∈ U₀.1) (hx : x ∈ U_end.1) (γ : Path x₀ x) {n : ℕ}
    {t : Fin (n + 1) → unitInterval} (ht0 : t 0 = 0) (ht1 : t (Fin.last n) = 1)
    (ht_mono : Monotone t) {U : Fin n → 𝒰}
    (hγU : ∀ (k : Fin n) ⦃s : unitInterval⦄,
      s ∈ Set.Icc (t k.castSucc) (t k.succ) → γ s ∈ (U k).1) :
    subdivisionSum d hx₀ hx γ ht0 ht1 ht_mono hγU =
      ∑ k : Fin (n + 1),
        d.eval (subdivisionChain U₀ U_end U k.castSucc).2
          (subdivisionChain U₀ U_end U k.succ).2
          (subdivisionChain_inter_nonempty hx₀ hx γ ht0 ht1 ht_mono hγU k) :=
  rfl

/-- Telescoping path-sum identity: if `C` is a primitive of `d`, then summing `d` along any
extended chain `V = subdivisionChain U₀ U_end U` with nonempty consecutive intersections yields
`C U_end - C U₀`. -/
theorem IsPrimitive.sum_subdivisionChain_eq {Ω K : Type*} [AddCommGroup K]
    {𝒰 : Set (Set Ω)} {d : Coupling 𝒰 K} {C : 𝒰 → K} (hC : IsPrimitive 𝒰 d C)
    (U₀ U_end : 𝒰) {n : ℕ} (U : Fin n → 𝒰)
    (hinter : ∀ k : Fin (n + 1),
      ((subdivisionChain U₀ U_end U k.castSucc).1 ∩
        (subdivisionChain U₀ U_end U k.succ).1).Nonempty) :
    (∑ k : Fin (n + 1),
      d.eval (subdivisionChain U₀ U_end U k.castSucc).2
        (subdivisionChain U₀ U_end U k.succ).2 (hinter k)) = C U_end - C U₀ := by
  let g : Fin (n + 2) → K := fun j ↦ C (subdivisionChain U₀ U_end U j)
  have hterm : ∀ k : Fin (n + 1),
      d.eval (subdivisionChain U₀ U_end U k.castSucc).2
        (subdivisionChain U₀ U_end U k.succ).2 (hinter k) = g k.succ - g k.castSucc :=
    fun k ↦ hC.eval_eq _ _ (hinter k)
  simp_rw [hterm, Finset.sum_sub_distrib]
  have h₁ := Fin.sum_univ_succ g
  have h₂ := Fin.sum_univ_castSucc g
  rw [h₁] at h₂
  have htel : (∑ k : Fin (n + 1), g k.succ) - ∑ k : Fin (n + 1), g k.castSucc =
      g (Fin.last (n + 1)) - g 0 := by
    calc
      (∑ k : Fin (n + 1), g k.succ) - ∑ k : Fin (n + 1), g k.castSucc =
          (g 0 + ∑ k : Fin (n + 1), g k.succ) - g 0 - ∑ k : Fin (n + 1), g k.castSucc := by abel
      _ = (∑ k : Fin (n + 1), g k.castSucc + g (Fin.last (n + 1))) - g 0 -
          ∑ k : Fin (n + 1), g k.castSucc := by rw [h₂]
      _ = g (Fin.last (n + 1)) - g 0 := by abel
  simpa [g] using htel

/-- Evaluating `subdivisionSum` against any primitive `C` of `d` gives `C U_end - C U₀`,
independently of `n`, `t`, `U`, `γ`, and the endpoint `x ∈ U_end.1`. -/
theorem IsPrimitive.subdivisionSum_eq {Ω : Type*} [TopologicalSpace Ω]
    {K : Type*} [AddCommGroup K] {𝒰 : Set (Set Ω)} {d : Coupling 𝒰 K} {C : 𝒰 → K}
    (hC : IsPrimitive 𝒰 d C) {U₀ U_end : 𝒰} {x₀ x : Ω}
    (hx₀ : x₀ ∈ U₀.1) (hx : x ∈ U_end.1) (γ : Path x₀ x) {n : ℕ}
    {t : Fin (n + 1) → unitInterval} (ht0 : t 0 = 0) (ht1 : t (Fin.last n) = 1)
    (ht_mono : Monotone t) {U : Fin n → 𝒰}
    (hγU : ∀ (k : Fin n) ⦃s : unitInterval⦄,
      s ∈ Set.Icc (t k.castSucc) (t k.succ) → γ s ∈ (U k).1) :
    subdivisionSum d hx₀ hx γ ht0 ht1 ht_mono hγU = C U_end - C U₀ :=
  hC.sum_subdivisionChain_eq U₀ U_end U _

/-- On a simply connected space `Ω` covered by path-connected open sets `𝒰`, the path-subdivision
coupling sum of any compatible coupling `d` depends only on the initial set `U₀` and terminal set
`U_end`, and is invariant under changes of intermediate sets, subdivision times, path, and
terminal point in `U_end`. -/
theorem subdivisionSum_eq_subdivisionSum_of_simplyConnected {Ω : Type*} [TopologicalSpace Ω]
    [SimplyConnectedSpace Ω] {K : Type*} [AddCommGroup K] {𝒰 : Set (Set Ω)}
    (h𝒰_open : ∀ U ∈ 𝒰, IsOpen U) (h𝒰_pc : ∀ U ∈ 𝒰, IsPathConnected U)
    (h𝒰_cov : ⋃₀ 𝒰 = Set.univ) {d : Coupling 𝒰 K} (hd : IsCompatibleCoupling 𝒰 d)
    {U₀ U_end : 𝒰} {x₀ x₁ x₂ : Ω} (hx₀ : x₀ ∈ U₀.1) (hx₁ : x₁ ∈ U_end.1) (hx₂ : x₂ ∈ U_end.1)
    (γ₁ : Path x₀ x₁) (γ₂ : Path x₀ x₂) {n₁ n₂ : ℕ}
    {t₁ : Fin (n₁ + 1) → unitInterval} {t₂ : Fin (n₂ + 1) → unitInterval}
    (ht₁0 : t₁ 0 = 0) (ht₁1 : t₁ (Fin.last n₁) = 1) (ht₁_mono : Monotone t₁)
    (ht₂0 : t₂ 0 = 0) (ht₂1 : t₂ (Fin.last n₂) = 1) (ht₂_mono : Monotone t₂)
    {U₁ : Fin n₁ → 𝒰} {U₂ : Fin n₂ → 𝒰}
    (hγ₁U : ∀ (k : Fin n₁) ⦃s : unitInterval⦄,
      s ∈ Set.Icc (t₁ k.castSucc) (t₁ k.succ) → γ₁ s ∈ (U₁ k).1)
    (hγ₂U : ∀ (k : Fin n₂) ⦃s : unitInterval⦄,
      s ∈ Set.Icc (t₂ k.castSucc) (t₂ k.succ) → γ₂ s ∈ (U₂ k).1) :
    subdivisionSum d hx₀ hx₁ γ₁ ht₁0 ht₁1 ht₁_mono hγ₁U =
      subdivisionSum d hx₀ hx₂ γ₂ ht₂0 ht₂1 ht₂_mono hγ₂U := by
  obtain ⟨C, hC⟩ := exists_primitive_of_simplyConnected h𝒰_open h𝒰_pc h𝒰_cov hd
  rw [hC.subdivisionSum_eq, hC.subdivisionSum_eq]

end Subdivision

/-! ### Gluing local functions differing by constants on overlaps -/

section LocalFunctions

/-- Given an open cover `𝒰` of a simply connected space `Ω` by path-connected sets and local
functions `f_loc U : U.1 → K` whose pairwise differences `f_loc V - f_loc U` are constant on every
nonempty overlap `U ∩ V`, there exist a map `C : 𝒰 → K` and a global function `f : Ω → K` such
that `f_loc U x = f x + C U` for all `U ∈ 𝒰` and `x ∈ U`. -/
theorem exists_global_add_primitive_of_sub_const {Ω : Type*} [TopologicalSpace Ω]
    [SimplyConnectedSpace Ω] {K : Type*} [AddCommGroup K] {𝒰 : Set (Set Ω)}
    (h𝒰_open : ∀ U ∈ 𝒰, IsOpen U) (h𝒰_pc : ∀ U ∈ 𝒰, IsPathConnected U)
    (h𝒰_cov : ⋃₀ 𝒰 = Set.univ) (f_loc : ∀ U : 𝒰, U.1 → K)
    (hconst : ∀ U V : 𝒰, (U.1 ∩ V.1).Nonempty →
      ∃ c : K, ∀ x (hxU : x ∈ U.1) (hxV : x ∈ V.1),
        f_loc V ⟨x, hxV⟩ - f_loc U ⟨x, hxU⟩ = c) :
    ∃ (C : 𝒰 → K) (f : Ω → K), ∀ (U : 𝒰) (x : U.1), f_loc U x = f x.1 + C U := by
  classical
  let d : Coupling 𝒰 K := fun p ↦
    (hconst ⟨p.1.1, p.2.1⟩ ⟨p.1.2, p.2.2.1⟩ p.2.2.2).choose
  have hd_spec : ∀ ⦃U V : Set Ω⦄ (hU : U ∈ 𝒰) (hV : V ∈ 𝒰) (hUV : (U ∩ V).Nonempty)
      {x : Ω} (hxU : x ∈ U) (hxV : x ∈ V),
      f_loc ⟨V, hV⟩ ⟨x, hxV⟩ - f_loc ⟨U, hU⟩ ⟨x, hxU⟩ = d ⟨(U, V), hU, hV, hUV⟩ :=
    fun _ _ hU hV hUV x hxU hxV ↦ (hconst ⟨_, hU⟩ ⟨_, hV⟩ hUV).choose_spec x hxU hxV
  have hd : IsCompatibleCoupling 𝒰 d := by
    refine ⟨fun U V hU hV hUV ↦ ?_, fun U V W hU hV hW hUVW ↦ ?_⟩
    · rcases hUV with ⟨x, hxU, hxV⟩
      rw [← hd_spec hU hV ⟨x, Set.mem_inter hxU hxV⟩ hxU hxV,
        ← hd_spec hV hU ⟨x, Set.mem_inter hxV hxU⟩ hxV hxU, neg_sub]
    · rcases hUVW with ⟨x, ⟨hxU, hxV⟩, hxW⟩
      rw [← hd_spec hU hW ⟨x, Set.mem_inter hxU hxW⟩ hxU hxW,
        ← hd_spec hU hV ⟨x, Set.mem_inter hxU hxV⟩ hxU hxV,
        ← hd_spec hV hW ⟨x, Set.mem_inter hxV hxW⟩ hxV hxW]
      abel
  obtain ⟨C, hC⟩ := exists_primitive_of_simplyConnected h𝒰_open h𝒰_pc h𝒰_cov hd
  have hmem : ∀ x : Ω, ∃ W : 𝒰, x ∈ W.1 := by
    intro x
    obtain ⟨W, hW, hxW⟩ := Set.mem_sUnion.mp (h𝒰_cov.symm ▸ Set.mem_univ x)
    exact ⟨⟨W, hW⟩, hxW⟩
  choose u hu using hmem
  let f : Ω → K := fun x ↦ f_loc (u x) ⟨x, hu x⟩ - C (u x)
  refine ⟨C, f, fun U x ↦ ?_⟩
  have hinter : ((u x.1).1 ∩ U.1).Nonempty := ⟨x.1, Set.mem_inter (hu x.1) x.2⟩
  have hdiff : f_loc U x - f_loc (u x.1) ⟨x.1, hu x.1⟩ = C U - C (u x.1) :=
    (hd_spec (u x.1).2 U.2 hinter (hu x.1) x.2).trans (hC.apply (u x.1).2 U.2 hinter)
  rw [sub_eq_iff_eq_add.mp hdiff]
  dsimp only [f]
  abel

/-- **Gluing local functions with constant overlap differences on simply connected spaces.** Let `Ω`
be a simply connected topological space covered by path-connected open sets `𝒰`, and let
`f_loc U : U.1 → K` be local functions such that `f_loc V - f_loc U` is constant on `U ∩ V`
whenever `U ∩ V` is nonempty. Then there exists a global function `f : Ω → K` such that
`f_loc U - f` is constant on `U` for every `U ∈ 𝒰`. -/
theorem exists_global_sub_const_of_simplyConnected {Ω : Type*} [TopologicalSpace Ω]
    [SimplyConnectedSpace Ω] {K : Type*} [AddCommGroup K] {𝒰 : Set (Set Ω)}
    (h𝒰_open : ∀ U ∈ 𝒰, IsOpen U) (h𝒰_pc : ∀ U ∈ 𝒰, IsPathConnected U)
    (h𝒰_cov : ⋃₀ 𝒰 = Set.univ) (f_loc : ∀ U : 𝒰, U.1 → K)
    (hconst : ∀ U V : 𝒰, (U.1 ∩ V.1).Nonempty →
      ∃ c : K, ∀ x (hxU : x ∈ U.1) (hxV : x ∈ V.1),
        f_loc V ⟨x, hxV⟩ - f_loc U ⟨x, hxU⟩ = c) :
    ∃ f : Ω → K, ∀ U : 𝒰, ∃ c : K, ∀ x : U.1, f_loc U x - f x.1 = c := by
  obtain ⟨C, f, hf⟩ :=
    exists_global_add_primitive_of_sub_const h𝒰_open h𝒰_pc h𝒰_cov f_loc hconst
  exact ⟨f, fun U ↦ ⟨C U, fun x ↦ by rw [hf U x, add_sub_cancel_left]⟩⟩

end LocalFunctions

/-! ### Hypothesis-sharpness counterexample and two-dimensional non-vacuity witness -/

section SharpnessAndBenchmarks

private noncomputable def circleArc0 : Set (AddCircle (1 : ℝ)) :=
  ((↑) : ℝ → AddCircle (1 : ℝ)) '' Set.Ioo (0 : ℝ) (2 / 3)

private noncomputable def circleArc1 : Set (AddCircle (1 : ℝ)) :=
  ((↑) : ℝ → AddCircle (1 : ℝ)) '' Set.Ioo (1 / 3 : ℝ) 1

private noncomputable def circleArc2 : Set (AddCircle (1 : ℝ)) :=
  ((↑) : ℝ → AddCircle (1 : ℝ)) '' Set.Ioo (2 / 3 : ℝ) (4 / 3)

private noncomputable def circleOpenCover : Set (Set (AddCircle (1 : ℝ))) :=
  {circleArc0, circleArc1, circleArc2}

private lemma not_mem_circleArc2_of_mem_Ioo {x : ℝ} (hx : x ∈ Set.Ioo (1 / 3 : ℝ) (2 / 3)) :
    (x : AddCircle (1 : ℝ)) ∉ circleArc2 := by
  rintro ⟨c, hc, hcx⟩
  have hzero : ((c - x : ℝ) : AddCircle (1 : ℝ)) = 0 := by
    rw [AddCircle.coe_sub, hcx, sub_self]
  obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp hzero
  rw [zsmul_one] at hn
  have hlt1 : (0 : ℝ) < (n : ℝ) := by linarith [hx.2, hc.1]
  have hlt2 : (n : ℝ) < (1 : ℝ) := by linarith [hx.1, hc.2]
  have hn0 : (0 : ℤ) < n := by exact_mod_cast hlt1
  have hn1 : n < (1 : ℤ) := by exact_mod_cast hlt2
  omega

private lemma circleArc0_ne_circleArc2 : circleArc0 ≠ circleArc2 := by
  intro h
  have hmem : ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) ∈ circleArc0 :=
    ⟨1 / 2, by norm_num, rfl⟩
  rw [h] at hmem
  exact not_mem_circleArc2_of_mem_Ioo (by norm_num : (1 / 2 : ℝ) ∈ Set.Ioo (1 / 3) (2 / 3)) hmem

private lemma circleArc_triple_disjoint {z : AddCircle (1 : ℝ)}
    (hz0 : z ∈ circleArc0) (hz1 : z ∈ circleArc1) (hz2 : z ∈ circleArc2) : False := by
  have : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  obtain ⟨a, ha, rfl⟩ := hz0
  obtain ⟨b, hb, hba⟩ := hz1
  have haIco : a ∈ Set.Ico (0 : ℝ) (0 + 1) := ⟨ha.1.le, by linarith [ha.2]⟩
  have hbIco : b ∈ Set.Ico (0 : ℝ) (0 + 1) := ⟨by linarith [hb.1], by linarith [hb.2]⟩
  have hab : a = b := (AddCircle.coe_eq_coe_iff_of_mem_Ico haIco hbIco).mp hba.symm
  subst hab
  exact not_mem_circleArc2_of_mem_Ioo ⟨hb.1, ha.2⟩ hz2

/-- **Sharpness of simple connectedness.** On the path-connected compact circle
`AddCircle (1 : ℝ)`, there exist a three-element open cover `𝒰` by path-connected open arcs and a
compatible coupling `d : Coupling 𝒰 ℝ` admitting no primitive `C : 𝒰 → ℝ`. -/
theorem exists_compatibleCoupling_not_exists_primitive_addCircle :
    ∃ (𝒰 : Set (Set (AddCircle (1 : ℝ)))) (d : Coupling 𝒰 ℝ),
      (∀ U ∈ 𝒰, IsOpen U) ∧ (∀ U ∈ 𝒰, IsPathConnected U) ∧ ⋃₀ 𝒰 = Set.univ ∧
        IsCompatibleCoupling 𝒰 d ∧ ¬∃ C : 𝒰 → ℝ, IsPrimitive 𝒰 d C := by
  classical
  have : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  let d : Coupling circleOpenCover ℝ := fun p ↦
    if p.1 = (circleArc0, circleArc2) then 1
    else if p.1 = (circleArc2, circleArc0) then -1
    else 0
  refine ⟨circleOpenCover, d, ?_, ?_, ?_, ?_, ?_⟩
  · rintro U (rfl | rfl | rfl) <;> exact QuotientAddGroup.isOpenMap_coe _ isOpen_Ioo
  · rintro U (rfl | rfl | rfl)
    exacts [((convex_Ioo (0 : ℝ) (2 / 3)).isPathConnected ⟨1 / 3, by norm_num⟩).image
        (AddCircle.continuous_mk' 1),
      ((convex_Ioo (1 / 3 : ℝ) 1).isPathConnected ⟨2 / 3, by norm_num⟩).image
        (AddCircle.continuous_mk' 1),
      ((convex_Ioo (2 / 3 : ℝ) (4 / 3)).isPathConnected ⟨1, by norm_num⟩).image
        (AddCircle.continuous_mk' 1)]
  · refine Set.eq_univ_of_forall fun z ↦ Set.mem_sUnion.mpr ?_
    obtain ⟨x, hx, rfl⟩ := AddCircle.eq_coe_Ico z
    rcases eq_or_lt_of_le hx.1 with rfl | hx_pos
    · exact ⟨circleArc2, Or.inr (Or.inr rfl), 1, by norm_num, by simp⟩
    · rcases lt_or_ge x (1 / 2) with hx_half | hx_half
      · exact ⟨circleArc0, Or.inl rfl, x, ⟨hx_pos, by linarith⟩, rfl⟩
      · exact ⟨circleArc1, Or.inr (Or.inl rfl), x, ⟨by linarith, hx.2⟩, rfl⟩
  · have hsymm : ∀ ⦃A B : Set (AddCircle (1 : ℝ))⦄ (hA : A ∈ circleOpenCover)
        (hB : B ∈ circleOpenCover) (hAB : (A ∩ B).Nonempty) (hBA : (B ∩ A).Nonempty),
        d ⟨(A, B), hA, hB, hAB⟩ = -d ⟨(B, A), hB, hA, hBA⟩ := by
      intro A B hA hB hAB hBA
      dsimp only [d]
      by_cases h1 : (A, B) = (circleArc0, circleArc2)
      · rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩; simp [circleArc0_ne_circleArc2.symm]
      · by_cases h2 : (A, B) = (circleArc2, circleArc0)
        · rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩; simp [h1]
        · have h1' : (B, A) ≠ (circleArc0, circleArc2) :=
            fun h ↦ h2 (Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1)
          have h2' : (B, A) ≠ (circleArc2, circleArc0) :=
            fun h ↦ h1 (Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1)
          simp only [h1, h2, h1', h2', ↓reduceIte, neg_zero]
    have hdiag : ∀ ⦃A : Set (AddCircle (1 : ℝ))⦄ (hA : A ∈ circleOpenCover)
        (hAA : (A ∩ A).Nonempty), d ⟨(A, A), hA, hA, hAA⟩ = 0 := fun A _ _ ↦ by
      have hne1 : (A, A) ≠ (circleArc0, circleArc2) :=
        fun h ↦ circleArc0_ne_circleArc2 ((Prod.mk.inj h).1.symm.trans (Prod.mk.inj h).2)
      have hne2 : (A, A) ≠ (circleArc2, circleArc0) :=
        fun h ↦ circleArc0_ne_circleArc2 ((Prod.mk.inj h).2.symm.trans (Prod.mk.inj h).1)
      simp only [d, hne1, hne2, ↓reduceIte]
    refine ⟨fun A B hA hB hAB ↦ hsymm hA hB hAB (Set.inter_comm A B ▸ hAB),
      fun A B W hA hB hW hABW ↦ ?_⟩
    rcases hABW with ⟨z, ⟨hzA, hzB⟩, hzW⟩
    have hcoincide : A = B ∨ B = W ∨ A = W := by
      by_contra! hne
      rcases hA with rfl | rfl | rfl <;> rcases hB with rfl | rfl | rfl <;>
        rcases hW with rfl | rfl | rfl
      all_goals first | exact hne.1 rfl | exact hne.2.1 rfl | exact hne.2.2 rfl |
        exact circleArc_triple_disjoint ‹_› ‹_› ‹_›
    rcases hcoincide with rfl | rfl | rfl
    · rw [hdiag hA ⟨z, Set.mem_inter hzA hzB⟩, zero_add]
    · rw [hdiag hB ⟨z, Set.mem_inter hzB hzW⟩, add_zero]
    · rw [hdiag hA ⟨z, Set.mem_inter hzA hzW⟩,
        hsymm hA hB ⟨z, Set.mem_inter hzA hzB⟩ ⟨z, Set.mem_inter hzB hzA⟩, neg_add_cancel]
  · rintro ⟨C, hC⟩
    have h01 : (circleArc0 ∩ circleArc1).Nonempty :=
      ⟨((1 / 2 : ℝ) : AddCircle (1 : ℝ)),
        Set.mem_inter ⟨1 / 2, by norm_num, rfl⟩ ⟨1 / 2, by norm_num, rfl⟩⟩
    have h12 : (circleArc1 ∩ circleArc2).Nonempty :=
      ⟨((5 / 6 : ℝ) : AddCircle (1 : ℝ)),
        Set.mem_inter ⟨5 / 6, by norm_num, rfl⟩ ⟨5 / 6, by norm_num, rfl⟩⟩
    have h02 : (circleArc0 ∩ circleArc2).Nonempty := by
      refine ⟨((1 / 6 : ℝ) : AddCircle (1 : ℝ)),
        Set.mem_inter ⟨1 / 6, by norm_num, rfl⟩ ⟨7 / 6, by norm_num, ?_⟩⟩
      have hper := AddCircle.coe_add_period (1 : ℝ) (1 / 6 : ℝ)
      norm_num at hper; exact hper
    have h1_ne_2 : circleArc1 ≠ circleArc2 := by
      intro h
      have hmem : ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) ∈ circleArc1 := ⟨1 / 2, by norm_num, rfl⟩
      rw [h] at hmem
      exact not_mem_circleArc2_of_mem_Ioo (by norm_num : (1 / 2 : ℝ) ∈ Set.Ioo (1 / 3) (2 / 3)) hmem
    have h1_ne_0 : circleArc1 ≠ circleArc0 := by
      intro h
      have hmem : ((5 / 6 : ℝ) : AddCircle (1 : ℝ)) ∈ circleArc1 := ⟨5 / 6, by norm_num, rfl⟩
      rw [h] at hmem
      obtain ⟨a, ha, ha_eq⟩ := hmem
      have heq := (AddCircle.coe_eq_coe_iff_of_mem_Ico
        (⟨ha.1.le, by linarith [ha.2]⟩ : a ∈ Set.Ico (0 : ℝ) (0 + 1)) (by norm_num)).mp ha_eq
      linarith [ha.2]
    have eq01 : (0 : ℝ) = C ⟨circleArc1, Or.inr (Or.inl rfl)⟩ - C ⟨circleArc0, Or.inl rfl⟩ := by
      simpa [d, h1_ne_2, circleArc0_ne_circleArc2] using
        hC.apply (Or.inl rfl) (Or.inr (Or.inl rfl)) h01
    have eq12 : (0 : ℝ) =
        C ⟨circleArc2, Or.inr (Or.inr rfl)⟩ - C ⟨circleArc1, Or.inr (Or.inl rfl)⟩ := by
      simpa [d, h1_ne_0, circleArc0_ne_circleArc2.symm] using
        hC.apply (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)) h12
    have eq02 : (1 : ℝ) = C ⟨circleArc2, Or.inr (Or.inr rfl)⟩ - C ⟨circleArc0, Or.inl rfl⟩ := by
      simpa [d] using hC.apply (Or.inl rfl) (Or.inr (Or.inr rfl)) h02
    linarith

/-- **Two-dimensional Euclidean non-vacuity witness.** On `EuclideanSpace ℝ (Fin 2)`, there exist
two distinct overlapping path-connected open half-planes covering the plane and genuinely
non-constant local functions `f_loc U : U.1 → ℝ` having a non-zero constant difference on their
overlap, for which `exists_global_add_primitive_of_sub_const` produces a global function `f` and
primitive `C`. -/
theorem exists_nonconstant_local_functions_euclideanSpace_fin_two :
    ∃ (U₁ U₂ : Set (EuclideanSpace ℝ (Fin 2)))
      (f_loc : ∀ U : ({U₁, U₂} : Set (Set (EuclideanSpace ℝ (Fin 2)))), U.1 → ℝ),
      U₁ ≠ U₂ ∧
      (∀ U ∈ ({U₁, U₂} : Set (Set (EuclideanSpace ℝ (Fin 2)))), IsOpen U) ∧
      (∀ U ∈ ({U₁, U₂} : Set (Set (EuclideanSpace ℝ (Fin 2)))), IsPathConnected U) ∧
      ⋃₀ ({U₁, U₂} : Set (Set (EuclideanSpace ℝ (Fin 2)))) = Set.univ ∧
      (U₁ ∩ U₂).Nonempty ∧
      (∀ U : ({U₁, U₂} : Set (Set (EuclideanSpace ℝ (Fin 2)))),
        ∃ x y : U.1, f_loc U x ≠ f_loc U y) ∧
      (∀ x (hx₁ : x ∈ U₁) (hx₂ : x ∈ U₂),
        f_loc ⟨U₂, Or.inr rfl⟩ ⟨x, hx₂⟩ - f_loc ⟨U₁, Or.inl rfl⟩ ⟨x, hx₁⟩ = 3) ∧
      ∃ (C : ({U₁, U₂} : Set (Set (EuclideanSpace ℝ (Fin 2)))) → ℝ)
        (f : EuclideanSpace ℝ (Fin 2) → ℝ),
        ∀ (U : ({U₁, U₂} : Set (Set (EuclideanSpace ℝ (Fin 2))))) (x : U.1),
          f_loc U x = f x.1 + C U := by
  classical
  let proj0 := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0
  let U₁ : Set (EuclideanSpace ℝ (Fin 2)) := {x | x 0 < 1}
  let U₂ : Set (EuclideanSpace ℝ (Fin 2)) := {x | -1 < x 0}
  let 𝒰 : Set (Set (EuclideanSpace ℝ (Fin 2))) := {U₁, U₂}
  have hU_ne : U₁ ≠ U₂ := by
    intro h
    let p : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (2 : ℝ)
    have hp0 : p 0 = 2 := by simp [p]
    have hp₂ : p ∈ U₂ := by change -1 < p 0; linarith
    have hp₁ : p ∉ U₁ := by change ¬p 0 < 1; linarith
    exact hp₁ (h.symm ▸ hp₂)
  have h𝒰_open : ∀ U ∈ 𝒰, IsOpen U := by
    rintro U (rfl | rfl)
    exacts [isOpen_lt proj0.continuous continuous_const,
      isOpen_lt continuous_const proj0.continuous]
  have h0_U₁ : (0 : EuclideanSpace ℝ (Fin 2)) ∈ U₁ := by simp [U₁]
  have h0_U₂ : (0 : EuclideanSpace ℝ (Fin 2)) ∈ U₂ := by simp [U₂]
  have h𝒰_pc : ∀ U ∈ 𝒰, IsPathConnected U := by
    rintro U (rfl | rfl)
    · exact ((convex_Iio (1 : ℝ)).linear_preimage
        (EuclideanSpace.projₗ (𝕜 := ℝ) (ι := Fin 2) 0)).isPathConnected ⟨0, h0_U₁⟩
    · exact ((convex_Ioi (-1 : ℝ)).linear_preimage
        (EuclideanSpace.projₗ (𝕜 := ℝ) (ι := Fin 2) 0)).isPathConnected ⟨0, h0_U₂⟩
  have h𝒰_cov : ⋃₀ 𝒰 = Set.univ := by
    refine Set.eq_univ_of_forall fun x ↦ Set.mem_sUnion.mpr ?_
    rcases lt_or_ge (x 0) 1 with hx | hx
    · exact ⟨U₁, Or.inl rfl, hx⟩
    · exact ⟨U₂, Or.inr rfl, by change -1 < x 0; linarith⟩
  let f_loc : ∀ U : 𝒰, U.1 → ℝ := fun U x ↦ x.1 0 + x.1 1 + if U.1 = U₁ then 1 else 4
  have hconst : ∀ U V : 𝒰, (U.1 ∩ V.1).Nonempty →
      ∃ c : ℝ, ∀ x (hxU : x ∈ U.1) (hxV : x ∈ V.1),
        f_loc V ⟨x, hxV⟩ - f_loc U ⟨x, hxU⟩ = c := fun U V _ ↦
    ⟨(if V.1 = U₁ then (1 : ℝ) else 4) - (if U.1 = U₁ then 1 else 4),
      fun _ _ _ ↦ by dsimp only [f_loc]; ring⟩
  refine ⟨U₁, U₂, f_loc, hU_ne, h𝒰_open, h𝒰_pc, h𝒰_cov, ⟨0, Set.mem_inter h0_U₁ h0_U₂⟩, ?_, ?_,
    exists_global_add_primitive_of_sub_const h𝒰_open h𝒰_pc h𝒰_cov f_loc hconst⟩
  · let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 (1 : ℝ)
    have he₁_0 : e₁ 0 = 0 := by simp [e₁]
    have he₁_1 : e₁ 1 = 1 := by simp [e₁]
    rintro ⟨U, rfl | rfl⟩
    · exact ⟨⟨0, h0_U₁⟩, ⟨e₁, by change e₁ 0 < 1; linarith⟩,
        by dsimp only [f_loc]; simp [he₁_0, he₁_1]⟩
    · exact ⟨⟨0, h0_U₂⟩, ⟨e₁, by change -1 < e₁ 0; linarith⟩,
        by dsimp only [f_loc]; simp [he₁_0, he₁_1]⟩
  · intro x hx₁ hx₂
    dsimp only [f_loc]; simp [hU_ne.symm]; norm_num

end SharpnessAndBenchmarks

end Papers.arxiv_2204_08969
