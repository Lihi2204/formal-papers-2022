module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul A Cummings, Brian Ortega, "On a
   reformulation of the commutator subgroup", arXiv:2211.00187 (v1),
   https://arxiv.org/abs/2211.00187. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.GroupTheory.Abelianization.Defs
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.GroupTheory.QuotientGroup.Defs
public import Mathlib.SetTheory.Cardinal.Finite
public import Papers.arxiv_2211_00187.Defs
public import Papers.arxiv_2211_00187.OrientableEquations

import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.Data.List.Perm.Basic

/-!
# Reformulation of the Commutator Subgroup and Abelianization via Orientable Equations

For an arbitrary group `G`, this module establishes that the semigroup-theoretic set of orientable
elements `orientable G` coincides with the commutator subgroup `commutator G` ($[G, G]$), and that
the orientable congruence `orientableCon G` ($\sigma_{\mathrm{orient}}$) coincides with the
normal-subgroup congruence `QuotientGroup.con (commutator G)` inducing the abelianization
$G / [G, G]$, under standard Lean axioms.

Following the paper's proofs on group carriers, we formalize both the abelianization projection
arguments and the explicit one-variable and two-variable orientable-equation constructions on
non-empty commutator factorizations $g = \prod_{i=1}^n x_i y_i x_i^{-1} y_i^{-1}$. We also verify
genuine non-degeneracy on the symmetric group `Equiv.Perm (Fin 3)`, where `orientable` has size `3`
inside a group of order `6` and the orientable quotient is canonically isomorphic to `ℤˣ` of
cardinality `2`.

## Main declarations

* `Papers.arxiv_2211_00187.commutator_leftRel_iff_mul_inv_mem`,
  `Papers.arxiv_2211_00187.commutator_mul_inv_mem_comm`,
  `Papers.arxiv_2211_00187.mem_commutator_iff_exists_nonempty_list_commutators`: equivalence of
  `QuotientGroup.leftRel (commutator G)` with $g h^{-1} \in [G, G]$, and characterization of
  `commutator G` as non-empty products of commutators $x_i y_i x_i^{-1} y_i^{-1}$.
* `Papers.arxiv_2211_00187.commutatorElement_mem_orientable`,
  `Papers.arxiv_2211_00187.mem_orientable_of_mul_commutatorElement_mem`: base case $x y = t y x$
  and inductive equation step $a x x^{-1} y y^{-1} = b t y x y^{-1} x^{-1} c$ for orientability of
  commutator products.
* `Papers.arxiv_2211_00187.orientable_eq_commutator`,
  `Papers.arxiv_2211_00187.orientableSubgroup`,
  `Papers.arxiv_2211_00187.orientableSubgroup_eq_commutator`: first main result identifying
  $\mathrm{Orientable}(G)$ with $[G, G]$ as sets, subsemigroups, and subgroups of `G`.
* `Papers.arxiv_2211_00187.orientablyEquivalent_group_iff`,
  `Papers.arxiv_2211_00187.orientableEquivClass_eq_commutatorClass`,
  `Papers.arxiv_2211_00187.orientableCon_eq_quotientGroupCon_commutator`: characterization of
  orientable equivalence on `G` by $g h^{-1} \in [G, G]$, equality of congruence classes
  $[g]_{\sigma} = [g]$, and equality of multiplicative congruences on `G`.
* `Papers.arxiv_2211_00187.orientableQuotientMulEquivQuotientCommutator`,
  `Papers.arxiv_2211_00187.orientableQuotientMulEquivAbelianization`: second main result giving
  canonical multiplicative isomorphisms $(G / \sigma_{\mathrm{orient}}) \simeq^* G / [G, G]$ and
  $(G / \sigma_{\mathrm{orient}}) \simeq^* \mathrm{Abelianization}(G)$.
* `Papers.arxiv_2211_00187.commutator_swap_ne_one_perm_fin_three`,
  `Papers.arxiv_2211_00187.commutator_swap_mem_orientable_perm_fin_three`,
  `Papers.arxiv_2211_00187.swap_not_mem_orientable_perm_fin_three`,
  `Papers.arxiv_2211_00187.not_orientablyEquivalent_swap_one_perm_fin_three`,
  `Papers.arxiv_2211_00187.orientableQuotientPermFinThreeMulEquivUnitsInt`,
  `Papers.arxiv_2211_00187.natCard_orientableQuotient_perm_fin_three`: non-abelian benchmark on
  `Equiv.Perm (Fin 3)` witnessing $\{1\} \subsetneq \mathrm{Orientable}(S_3) \subsetneq S_3$
  and $(S_3 / \sigma_{\mathrm{orient}}) \simeq^* \mathbb{Z}^\times$.

## Source correspondence

*  (Section 2 commutator-subgroup preliminaries and inductive equation steps,
  lines 142–153 of `arXiv:2211.00187v1`): `commutator_leftRel_iff_mul_inv_mem`,
  `commutator_mul_inv_mem_comm`, `mem_commutator_iff_exists_nonempty_list_commutators`,
  `commutatorElement_mem_orientable`, `mem_orientable_of_mul_commutatorElement_mem`.
*  (Section 2 first main theorem, lines 146–153 of `arXiv:2211.00187v1`):
  `orientable_subset_commutator`, `commutator_subset_orientable`, `orientable_eq_commutator`,
  `mem_orientable_group_iff`, `orientableSubsemigroup_eq_commutator_toSubsemigroup`,
  `orientableSubgroup`, `orientableSubgroup_eq_commutator`.
* Section 2 second main theorem (unlabelled theorem on lines 155–159 of `arXiv:2211.00187v1`):
  `orientablyEquivalent_of_mul_inv_mem_orientable`,
  `mul_inv_mem_commutator_of_orientablyEquivalent`, `orientablyEquivalent_group_iff`,
  `orientablyEquivalent_group_iff_leftRel`, `orientableEquivClass_eq_commutatorClass`,
  `orientableCon_eq_quotientGroupCon_commutator`, `orientableCon_toSetoid_eq_leftRel_commutator`,
  `orientableCon_subgroup_eq_commutator`, `orientableQuotientMulEquivQuotientCommutator`,
  `orientableQuotientMulEquivAbelianization`.
-/

public section

namespace Papers.arxiv_2211_00187

open scoped commutatorElement

/-! ### Commutator subgroup preliminaries and explicit orientable-equation steps -/

section CommutatorPreliminaries

/-- On any group `G`, the left-coset relation `QuotientGroup.leftRel (commutator G)` of the normal
subgroup `commutator G` agrees with the congruence relation $g \sim h \iff g h^{-1} \in [G, G]$. -/
theorem commutator_leftRel_iff_mul_inv_mem {G : Type*} [Group G] {g h : G} :
    (QuotientGroup.leftRel (commutator G)).r g h ↔ g * h⁻¹ ∈ commutator G := by
  rw [QuotientGroup.leftRel_apply]
  have hnorm : (commutator G).Normal := inferInstance
  rw [← Subgroup.inv_mem_iff, mul_inv_rev, inv_inv, hnorm.mem_comm_iff]

/-- Because `commutator G` is closed under inversion, the condition $g h^{-1} \in [G, G]$ is
symmetric in `g` and `h`. -/
theorem commutator_mul_inv_mem_comm {G : Type*} [Group G] {g h : G} :
    g * h⁻¹ ∈ commutator G ↔ h * g⁻¹ ∈ commutator G := by
  rw [← Subgroup.inv_mem_iff (H := commutator G) (x := g * h⁻¹), mul_inv_rev, inv_inv]

private def nonemptyCommutatorProdSubgroup (G : Type*) [Group G] : Subgroup G where
  carrier := {g : G | ∃ l : List (G × G), l ≠ [] ∧ (l.map fun p ↦ ⁅p.1, p.2⁆).prod = g}
  one_mem' := ⟨[(1, 1)], List.cons_ne_nil _ _, by simp⟩
  mul_mem' := by
    rintro a b ⟨l₁, hl₁, ha⟩ ⟨l₂, _, hb⟩
    refine ⟨l₁ ++ l₂, List.append_ne_nil_of_left_ne_nil hl₁ l₂, ?_⟩
    rw [List.map_append, List.prod_append, ha, hb]
  inv_mem' := by
    rintro a ⟨l, hl, ha⟩
    refine ⟨l.reverse.map Prod.swap, by simp [hl], ?_⟩
    rw [List.map_map, List.map_reverse]
    have hswap : ((fun p : G × G ↦ ⁅p.1, p.2⁆) ∘ Prod.swap) =
        (fun x : G ↦ x⁻¹) ∘ (fun p : G × G ↦ ⁅p.1, p.2⁆) := by
      funext p
      exact (commutatorElement_inv p.1 p.2).symm
    rw [hswap, ← List.map_map, ← List.prod_inv_reverse, ha]

/-- An element `g` of a group `G` belongs to the commutator subgroup `commutator G` if and only if
`g` can be written as a non-empty product $\prod_{i=1}^n x_i y_i x_i^{-1} y_i^{-1}$ of commutators
in `G` ($n \ge 1$). -/
theorem mem_commutator_iff_exists_nonempty_list_commutators {G : Type*} [Group G] {g : G} :
    g ∈ commutator G ↔
      ∃ l : List (G × G), l ≠ [] ∧ (l.map fun p ↦ ⁅p.1, p.2⁆).prod = g := by
  constructor
  · intro hg
    have hle : commutator G ≤ nonemptyCommutatorProdSubgroup G := by
      rw [commutator_eq_closure, Subgroup.closure_le]
      rintro z ⟨x, y, hz⟩
      exact ⟨[(x, y)], List.cons_ne_nil _ _, by simpa using hz⟩
    exact hle hg
  · rintro ⟨l, -, rfl⟩
    induction l with
    | nil => exact Subgroup.one_mem _
    | cons p ps ih =>
      rw [List.map_cons, List.prod_cons]
      refine Subgroup.mul_mem _ ?_ ih
      rw [commutator_eq_closure]
      exact Subgroup.subset_closure (commutator_mem_commutatorSet p.1 p.2)

/-- Every single commutator `⁅x, y⁆ = x * y * x⁻¹ * y⁻¹` in a group `G` is an orientable element of
`G`, witnessed by the one-variable orientable equation $x y = t y x$. -/
theorem commutatorElement_mem_orientable {G : Type*} [Group G] (x y : G) :
    ⁅x, y⁆ ∈ orientable G := by
  rw [mem_orientable_monoid_iff_exists_list_perm]
  refine ⟨[x, y], [], [y, x], List.cons_ne_nil _ _, ?_, ?_⟩
  · simpa using List.Perm.swap y x []
  · simp [commutatorElement_def, mul_assoc]

private lemma perm_append_commutator_factors {G : Type*} [Group G] {la lb lc : List G}
    (hperm : la.Perm (lb ++ lc)) (x y : G) :
    (la ++ [x, x⁻¹, y, y⁻¹]).Perm (lb ++ ([y, x, y⁻¹, x⁻¹] ++ lc)) := by
  have h1 : ([x, x⁻¹, y, y⁻¹] : List G).Perm [x, y, x⁻¹, y⁻¹] :=
    List.Perm.cons x (List.Perm.swap y x⁻¹ [y⁻¹])
  have h2 : ([x, y, x⁻¹, y⁻¹] : List G).Perm [y, x, x⁻¹, y⁻¹] :=
    List.Perm.swap y x [x⁻¹, y⁻¹]
  have h3 : ([y, x, x⁻¹, y⁻¹] : List G).Perm [y, x, y⁻¹, x⁻¹] :=
    List.Perm.cons y (List.Perm.cons x (List.Perm.swap y⁻¹ x⁻¹ []))
  have hfour : ([x, x⁻¹, y, y⁻¹] : List G).Perm [y, x, y⁻¹, x⁻¹] :=
    h1.trans (h2.trans h3)
  have happ : (la ++ [x, x⁻¹, y, y⁻¹]).Perm ((lb ++ lc) ++ [y, x, y⁻¹, x⁻¹]) :=
    hperm.append hfour
  rw [List.append_assoc] at happ
  exact happ.trans ((List.Perm.refl lb).append List.perm_append_comm)

/-- Inductive equation step for orientability in a group `G`: if `g * ⁅y, x⁆` belongs to
`orientable G` via some orientable equation $a = b t c$, then `g` belongs to `orientable G` via the
orientable equation $a x x^{-1} y y^{-1} = b t y x y^{-1} x^{-1} c$. -/
theorem mem_orientable_of_mul_commutatorElement_mem {G : Type*} [Group G] {g : G} (x y : G)
    (h : g * ⁅y, x⁆ ∈ orientable G) : g ∈ orientable G := by
  rcases mem_orientable_monoid_iff_exists_list_perm.mp h with ⟨la, lb, lc, hla, hperm, hprod⟩
  rw [mem_orientable_monoid_iff_exists_list_perm]
  refine ⟨la ++ [x, x⁻¹, y, y⁻¹], lb, [y, x, y⁻¹, x⁻¹] ++ lc,
    List.append_ne_nil_of_left_ne_nil hla _, perm_append_commutator_factors hperm x y, ?_⟩
  have hunit : ([x, x⁻¹, y, y⁻¹] : List G).prod = 1 := by simp
  have hcomm : ([y, x, y⁻¹, x⁻¹] : List G).prod = ⁅y, x⁆ := by
    simp [commutatorElement_def, mul_assoc]
  rw [List.prod_append, hunit, mul_one, List.prod_append, hcomm]
  calc
    la.prod = lb.prod * (g * ⁅y, x⁆) * lc.prod := hprod
    _ = lb.prod * g * (⁅y, x⁆ * lc.prod) := by simp only [mul_assoc]

end CommutatorPreliminaries

/-! ### First main theorem: `orientable G = commutator G` -/

section FirstMainTheorem

/-- Every orientable element of a group `G` belongs to the commutator subgroup `commutator G`:
projecting an orientable equation $a = b g c$ to `Abelianization G` cancels the paired factors of
`a` against those of `b` and `c`, forcing `Abelianization.of g = 1`. -/
theorem orientable_subset_commutator (G : Type*) [Group G] :
    orientable G ⊆ (commutator G : Set G) := by
  intro g hg
  rcases mem_orientable_monoid_iff_exists_list_perm.mp hg with ⟨la, lb, lc, _, hperm, hprod⟩
  have hmap := congrArg (Group.Abelianization.of : G →* Group.Abelianization G) hprod
  simp only [← List.prod_hom _ (Group.Abelianization.of : G →* Group.Abelianization G),
    map_mul] at hmap
  have hperm_ab :
      (la.map (Group.Abelianization.of : G →* Group.Abelianization G)).prod =
        (lb.map (Group.Abelianization.of : G →* Group.Abelianization G)).prod *
          (lc.map (Group.Abelianization.of : G →* Group.Abelianization G)).prod := by
    rw [← List.prod_append, ← List.map_append]
    exact (hperm.map (Group.Abelianization.of : G →* Group.Abelianization G)).prod_eq
  rw [hperm_ab] at hmap
  have hg_ab : Group.Abelianization.of g = 1 := by
    let B := (lb.map (Group.Abelianization.of : G →* Group.Abelianization G)).prod
    let C := (lc.map (Group.Abelianization.of : G →* Group.Abelianization G)).prod
    change B * C = B * Group.Abelianization.of g * C at hmap
    have hBC : (B * C) * Group.Abelianization.of g = (B * C) * 1 := by
      calc
        (B * C) * Group.Abelianization.of g = B * (C * Group.Abelianization.of g) := mul_assoc B C _
        _ = B * (Group.Abelianization.of g * C) := by rw [mul_comm C (Group.Abelianization.of g)]
        _ = B * Group.Abelianization.of g * C := (mul_assoc B _ C).symm
        _ = B * C := hmap.symm
        _ = (B * C) * 1 := (mul_one (B * C)).symm
    exact mul_left_cancel hBC
  have hker : g ∈ (Group.Abelianization.of : G →* Group.Abelianization G).ker := hg_ab
  rwa [Group.Abelianization.ker_of] at hker

/-- Every element of the commutator subgroup `commutator G` is an orientable element of `G`, proved
by induction on the number $n \ge 1$ of commutator factors in
$g = \prod_{i=1}^n x_i y_i x_i^{-1} y_i^{-1}$. -/
theorem commutator_subset_orientable (G : Type*) [Group G] :
    (commutator G : Set G) ⊆ orientable G := by
  intro g hg
  rcases mem_commutator_iff_exists_nonempty_list_commutators.mp hg with ⟨l, hl, rfl⟩
  clear hg
  induction l using List.reverseRecOn with
  | nil => exact absurd rfl hl
  | append_singleton init last ih =>
    rcases eq_or_ne init [] with rfl | hinit
    · simpa using commutatorElement_mem_orientable last.1 last.2
    · refine mem_orientable_of_mul_commutatorElement_mem last.1 last.2 ?_
      have hcancel :
          ((init ++ [last]).map fun r ↦ ⁅r.1, r.2⁆).prod * ⁅last.2, last.1⁆ =
            (init.map fun r ↦ ⁅r.1, r.2⁆).prod := by
        rw [List.map_append, List.prod_append, List.map_singleton, List.prod_singleton,
          mul_assoc, ← commutatorElement_inv last.1 last.2, mul_inv_cancel, mul_one]
      rw [hcancel]
      exact ih hinit

/-- For any group `G`, the set `orientable G` of orientable elements coincides with the commutator
subgroup `commutator G` ($[G, G]$). -/
theorem orientable_eq_commutator (G : Type*) [Group G] :
    orientable G = (commutator G : Set G) :=
  Set.Subset.antisymm (orientable_subset_commutator G) (commutator_subset_orientable G)

/-- An element `g` of a group `G` belongs to `orientable G` if and only if `g` belongs to
`commutator G`. -/
theorem mem_orientable_group_iff {G : Type*} [Group G] {g : G} :
    g ∈ orientable G ↔ g ∈ commutator G := by
  rw [← SetLike.mem_coe, ← orientable_eq_commutator G]

/-- An element `g` of a group `G` is orientable if and only if `g` belongs to `commutator G`. -/
theorem isOrientableElement_group_iff {G : Type*} [Group G] {g : G} :
    IsOrientableElement g ↔ g ∈ commutator G := by
  rw [← mem_orientable_iff, mem_orientable_group_iff]

/-- For any group `G`, the orientable subsemigroup `orientableSubsemigroup G` coincides with the
underlying subsemigroup of `commutator G`. -/
theorem orientableSubsemigroup_eq_commutator_toSubsemigroup (G : Type*) [Group G] :
    orientableSubsemigroup G = (commutator G).toSubsemigroup := by
  ext g
  exact mem_orientable_group_iff

/-- The orientable elements of a group `G`, bundled as a `Subgroup G`. -/
def orientableSubgroup (G : Type*) [Group G] : Subgroup G where
  carrier := orientable G
  one_mem' := by exact one_mem_orientable G
  mul_mem' := by exact fun hu hv ↦ orientable_mul_mem hu hv
  inv_mem' := by
    intro g hg
    rcases mem_orientable_monoid_iff_exists_list_perm.mp hg with ⟨la, lb, lc, hla, hperm, hprod⟩
    rw [mem_orientable_monoid_iff_exists_list_perm]
    refine ⟨la.map (·⁻¹) |>.reverse, lc.map (·⁻¹) |>.reverse, lb.map (·⁻¹) |>.reverse,
      by simp [hla], ?_, ?_⟩
    · rw [← List.reverse_append, ← List.map_append]
      exact List.reverse_perm _ |>.trans ((hperm.map (·⁻¹)).trans (List.reverse_perm _).symm)
    · rw [← List.prod_inv_reverse, ← List.prod_inv_reverse, ← List.prod_inv_reverse, hprod]
      simp [mul_inv_rev, mul_assoc]

@[simp, grind =]
theorem orientableSubgroup_carrier (G : Type*) [Group G] :
    (orientableSubgroup G : Set G) = orientable G := by
  rfl

@[simp, grind =]
theorem mem_orientableSubgroup {G : Type*} [Group G] {g : G} :
    g ∈ orientableSubgroup G ↔ g ∈ orientable G := by
  rfl

/-- For any group `G`, the bundled subgroup `orientableSubgroup G` is equal to `commutator G`. -/
theorem orientableSubgroup_eq_commutator (G : Type*) [Group G] :
    orientableSubgroup G = commutator G := by
  ext g
  rw [mem_orientableSubgroup, mem_orientable_group_iff]

end FirstMainTheorem

/-! ### Second main theorem: `G / σ_orient ≃* G ⧸ commutator G` and `Abelianization G` -/

section SecondMainTheorem

/-- Explicit two-variable orientable-equation step on a group `G`: if `g * h⁻¹` satisfies a
one-variable orientable equation $a = b (g h^{-1}) c$, then `(h, g)` satisfies the two-variable
orientable equation $a t_1 h^{-1} = b t_2 h^{-1} c$, so `OrientablyEquivalent h g`. -/
theorem orientablyEquivalent_of_mul_inv_mem_orientable {G : Type*} [Group G] {g h : G}
    (hgh : g * h⁻¹ ∈ orientable G) : OrientablyEquivalent h g := by
  rcases mem_orientable_monoid_iff_exists_list_perm.mp hgh with ⟨la, lb, lc, _, hperm, hprod⟩
  rw [orientablyEquivalent_monoid_iff_exists_list_perm]
  refine ⟨la, [h⁻¹], lb, [h⁻¹] ++ lc, ?_, ?_⟩
  · have happ : (la ++ [h⁻¹]).Perm ((lb ++ lc) ++ [h⁻¹]) :=
      hperm.append (List.Perm.refl [h⁻¹])
    rw [List.append_assoc] at happ
    exact happ.trans ((List.Perm.refl lb).append List.perm_append_comm)
  · rw [List.prod_singleton, List.prod_append, List.prod_singleton, mul_assoc la.prod h h⁻¹,
      mul_inv_cancel, mul_one, hprod]
    simp only [mul_assoc]

/-- Forward abelianization projection for two-variable orientable equations on a group `G`: if
`OrientablyEquivalent h g` (so `a * h * b = c * g * d` with `la ++ lb` a permutation of `lc ++ ld`),
then projecting to `Abelianization G` cancels `[a b] = [c d]` and yields `[g] = [h]`, i.e.
`g * h⁻¹ ∈ commutator G`. -/
theorem mul_inv_mem_commutator_of_orientablyEquivalent {G : Type*} [Group G] {g h : G}
    (hgh : OrientablyEquivalent h g) : g * h⁻¹ ∈ commutator G := by
  rcases orientablyEquivalent_monoid_iff_exists_list_perm.mp hgh with ⟨la, lb, lc, ld, hperm, heq⟩
  have hmap := congrArg (Group.Abelianization.of : G →* Group.Abelianization G) heq
  simp only [← List.prod_hom _ (Group.Abelianization.of : G →* Group.Abelianization G),
    map_mul] at hmap
  have hperm_ab :
      (la.map (Group.Abelianization.of : G →* Group.Abelianization G)).prod *
          (lb.map (Group.Abelianization.of : G →* Group.Abelianization G)).prod =
        (lc.map (Group.Abelianization.of : G →* Group.Abelianization G)).prod *
          (ld.map (Group.Abelianization.of : G →* Group.Abelianization G)).prod := by
    rw [← List.prod_append, ← List.prod_append, ← List.map_append, ← List.map_append]
    exact (hperm.map (Group.Abelianization.of : G →* Group.Abelianization G)).prod_eq
  have hgh_ab : Group.Abelianization.of g = Group.Abelianization.of h := by
    let A := (la.map (Group.Abelianization.of : G →* Group.Abelianization G)).prod
    let B := (lb.map (Group.Abelianization.of : G →* Group.Abelianization G)).prod
    let C := (lc.map (Group.Abelianization.of : G →* Group.Abelianization G)).prod
    let D := (ld.map (Group.Abelianization.of : G →* Group.Abelianization G)).prod
    change A * Group.Abelianization.of h * B = C * Group.Abelianization.of g * D at hmap
    change A * B = C * D at hperm_ab
    have hlhs : A * Group.Abelianization.of h * B = (A * B) * Group.Abelianization.of h := by
      rw [mul_assoc A, mul_comm (Group.Abelianization.of h) B, ← mul_assoc]
    have hrhs : C * Group.Abelianization.of g * D = (C * D) * Group.Abelianization.of g := by
      rw [mul_assoc C, mul_comm (Group.Abelianization.of g) D, ← mul_assoc]
    rw [hlhs, hrhs, hperm_ab] at hmap
    exact (mul_left_cancel hmap).symm
  have hker : g * h⁻¹ ∈ (Group.Abelianization.of : G →* Group.Abelianization G).ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, hgh_ab, mul_inv_cancel]
  rwa [Group.Abelianization.ker_of] at hker

/-- On any group `G`, two elements `g` and `h` are orientably equivalent if and only if
`g * h⁻¹ ∈ commutator G`. -/
theorem orientablyEquivalent_group_iff {G : Type*} [Group G] {g h : G} :
    OrientablyEquivalent g h ↔ g * h⁻¹ ∈ commutator G := by
  constructor
  · intro hgh
    exact commutator_mul_inv_mem_comm.mp (mul_inv_mem_commutator_of_orientablyEquivalent hgh)
  · intro hgh
    exact (orientablyEquivalent_of_mul_inv_mem_orientable
      (mem_orientable_group_iff.mpr hgh)).symm

/-- On any group `G`, orientable equivalence coincides with the left-coset relation
`QuotientGroup.leftRel (commutator G)`. -/
theorem orientablyEquivalent_group_iff_leftRel {G : Type*} [Group G] {g h : G} :
    OrientablyEquivalent g h ↔ (QuotientGroup.leftRel (commutator G)).r g h := by
  rw [orientablyEquivalent_group_iff, commutator_leftRel_iff_mul_inv_mem]

/-- For every `g : G`, the $\sigma_{\mathrm{orient}}$-congruence class `[g]_σ` equals the
commutator congruence class `[g] = {h : G | h * g⁻¹ ∈ commutator G}`. -/
theorem orientableEquivClass_eq_commutatorClass {G : Type*} [Group G] (g : G) :
    {h : G | OrientablyEquivalent h g} = {h : G | h * g⁻¹ ∈ commutator G} := by
  ext h
  exact orientablyEquivalent_group_iff

/-- On any group `G`, the orientable congruence `orientableCon G` is identically equal to the
normal-subgroup congruence `QuotientGroup.con (commutator G)`. -/
theorem orientableCon_eq_quotientGroupCon_commutator (G : Type*) [Group G] :
    orientableCon G = QuotientGroup.con (commutator G) := by
  ext g h
  rw [orientableCon_rel, orientablyEquivalent_group_iff_leftRel]
  rfl

/-- On any group `G`, the underlying setoid of `orientableCon G` coincides with
`QuotientGroup.leftRel (commutator G)`. -/
theorem orientableCon_toSetoid_eq_leftRel_commutator (G : Type*) [Group G] :
    (orientableCon G).toSetoid = QuotientGroup.leftRel (commutator G) :=
  congrArg Con.toSetoid (orientableCon_eq_quotientGroupCon_commutator G)

/-- On any group `G`, the congruence kernel `(orientableCon G).subgroup` equals `commutator G`. -/
theorem orientableCon_subgroup_eq_commutator (G : Type*) [Group G] :
    (orientableCon G).subgroup = commutator G := by
  rw [orientableCon_eq_quotientGroupCon_commutator G, Con.subgroup_quotientGroupCon]

/-- Canonical multiplicative isomorphism between the orientable quotient
`(orientableCon G).Quotient` ($G / \sigma_{\mathrm{orient}}$) and the quotient group
`G ⧸ commutator G` ($G / [G, G]$). -/
def orientableQuotientMulEquivQuotientCommutator (G : Type*) [Group G] :
    (orientableCon G).Quotient ≃* G ⧸ commutator G where
  toFun :=
    (orientableCon G).lift (QuotientGroup.mk' (commutator G)) fun g h hgh ↦ by
      rw [Con.ker_rel, QuotientGroup.mk'_apply, QuotientGroup.mk'_apply, QuotientGroup.eq,
        ← QuotientGroup.leftRel_apply]
      exact orientablyEquivalent_group_iff_leftRel.mp (orientableCon_rel.mp hgh)
  invFun :=
    QuotientGroup.lift (commutator G) (orientableCon G).mk' fun g hg ↦ by
      rw [MonoidHom.mem_ker, Con.coe_mk', ← Con.coe_one, orientableCon_eq,
        orientablyEquivalent_group_iff, inv_one, mul_one]
      exact hg
  left_inv q := by
    induction q using Con.induction_on with | H g => rfl
  right_inv q :=
    QuotientGroup.induction_on q fun _ ↦ rfl
  map_mul' := map_mul _

@[simp]
theorem orientableQuotientMulEquivQuotientCommutator_coe {G : Type*} [Group G] (g : G) :
    orientableQuotientMulEquivQuotientCommutator G (g : (orientableCon G).Quotient) =
      (g : G ⧸ commutator G) := by
  rfl

@[simp]
theorem orientableQuotientMulEquivQuotientCommutator_symm_coe {G : Type*} [Group G] (g : G) :
    (orientableQuotientMulEquivQuotientCommutator G).symm (g : G ⧸ commutator G) =
      (g : (orientableCon G).Quotient) := by
  rfl

/-- Canonical multiplicative isomorphism between the orientable quotient
`(orientableCon G).Quotient` ($G / \sigma_{\mathrm{orient}}$) and `Abelianization G`. -/
def orientableQuotientMulEquivAbelianization (G : Type*) [Group G] :
    (orientableCon G).Quotient ≃* Group.Abelianization G :=
  orientableQuotientMulEquivQuotientCommutator G

@[simp]
theorem orientableQuotientMulEquivAbelianization_coe {G : Type*} [Group G] (g : G) :
    orientableQuotientMulEquivAbelianization G (g : (orientableCon G).Quotient) =
      Group.Abelianization.of g := by
  rfl

@[simp]
theorem orientableQuotientMulEquivAbelianization_symm_of {G : Type*} [Group G] (g : G) :
    (orientableQuotientMulEquivAbelianization G).symm (Group.Abelianization.of g) =
      (g : (orientableCon G).Quotient) := by
  rfl

end SecondMainTheorem

/-! ### Non-abelian benchmark on `Equiv.Perm (Fin 3)` -/

section PermFinThreeBenchmark

/-- In `Equiv.Perm (Fin 3)`, the commutator of the adjacent transpositions `Equiv.swap 0 1` and
`Equiv.swap 1 2` is non-trivial. -/
theorem commutator_swap_ne_one_perm_fin_three :
    (⁅Equiv.swap (0 : Fin 3) 1, Equiv.swap 1 2⁆ : Equiv.Perm (Fin 3)) ≠ 1 := by
  decide

/-- The non-trivial 3-cycle `⁅Equiv.swap 0 1, Equiv.swap 1 2⁆` belongs to
`orientable (Equiv.Perm (Fin 3))`, witnessing `{1} ⊂neq orientable (Equiv.Perm (Fin 3))`. -/
theorem commutator_swap_mem_orientable_perm_fin_three :
    (⁅Equiv.swap (0 : Fin 3) 1, Equiv.swap 1 2⁆ : Equiv.Perm (Fin 3)) ∈
      orientable (Equiv.Perm (Fin 3)) :=
  commutatorElement_mem_orientable _ _

/-- The odd transposition `Equiv.swap 0 1` does not belong to `orientable (Equiv.Perm (Fin 3))`,
witnessing `orientable (Equiv.Perm (Fin 3)) ⊂neq Set.univ`. -/
theorem swap_not_mem_orientable_perm_fin_three :
    (Equiv.swap (0 : Fin 3) 1 : Equiv.Perm (Fin 3)) ∉ orientable (Equiv.Perm (Fin 3)) := by
  rw [mem_orientable_group_iff]
  intro hmem
  have hker :
      (Equiv.swap (0 : Fin 3) 1 : Equiv.Perm (Fin 3)) ∈
        (Equiv.Perm.sign : Equiv.Perm (Fin 3) →* ℤˣ).ker :=
    Group.Abelianization.commutator_le_ker Equiv.Perm.sign hmem
  rw [MonoidHom.mem_ker, Equiv.Perm.sign_swap (by decide)] at hker
  exact absurd (congrArg Units.val hker) (by decide)

/-- In `Equiv.Perm (Fin 3)`, the transposition `Equiv.swap 0 1` is not orientably equivalent to
`1`. -/
theorem not_orientablyEquivalent_swap_one_perm_fin_three :
    ¬ OrientablyEquivalent (Equiv.swap (0 : Fin 3) 1 : Equiv.Perm (Fin 3)) 1 := by
  rw [← mem_orientable_monoid_iff_orientablyEquivalent_one]
  exact swap_not_mem_orientable_perm_fin_three

private lemma mem_commutator_of_sign_eq_one_perm_fin_three
    {σ : Equiv.Perm (Fin 3)} (hσ : Equiv.Perm.sign σ = 1) :
    σ ∈ commutator (Equiv.Perm (Fin 3)) := by
  let c : Equiv.Perm (Fin 3) := ⁅Equiv.swap (0 : Fin 3) 1, Equiv.swap 1 2⁆
  have hc_mem : c ∈ commutator (Equiv.Perm (Fin 3)) :=
    (mem_orientable_group_iff).mp commutator_swap_mem_orientable_perm_fin_three
  have hcases : σ = 1 ∨ σ = c ∨ σ = c⁻¹ := by
    revert σ hσ
    decide
  rcases hcases with rfl | rfl | rfl
  · exact Subgroup.one_mem _
  · exact hc_mem
  · exact Subgroup.inv_mem _ hc_mem

/-- The orientable quotient `(orientableCon (Equiv.Perm (Fin 3))).Quotient` is canonically
isomorphic to `ℤˣ` ($\{\pm 1\}$) via the permutation sign homomorphism. -/
def orientableQuotientPermFinThreeMulEquivUnitsInt :
    (orientableCon (Equiv.Perm (Fin 3))).Quotient ≃* ℤˣ :=
  (orientableQuotientMulEquivAbelianization (Equiv.Perm (Fin 3))).trans
    { toFun := Group.Abelianization.lift Equiv.Perm.sign
      invFun := fun u ↦
        if u = 1 then 1 else Group.Abelianization.of (Equiv.swap (0 : Fin 3) 1)
      left_inv := fun q ↦ by
        refine QuotientGroup.induction_on q fun σ ↦ ?_
        change (if Equiv.Perm.sign σ = 1 then (1 : Group.Abelianization (Equiv.Perm (Fin 3)))
          else Group.Abelianization.of (Equiv.swap (0 : Fin 3) 1)) = Group.Abelianization.of σ
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | hm1
        · rw [ite_eq_left h1]
          symm
          rw [← MonoidHom.mem_ker, Group.Abelianization.ker_of]
          exact mem_commutator_of_sign_eq_one_perm_fin_three h1
        · have hne : (-1 : ℤˣ) ≠ 1 := by decide
          rw [hm1, ite_eq_right hne]
          have hmul : Equiv.Perm.sign (σ * (Equiv.swap (0 : Fin 3) 1)⁻¹) = 1 := by
            rw [map_mul, map_inv, hm1, Equiv.Perm.sign_swap (by decide)]
            decide
          have hmem := mem_commutator_of_sign_eq_one_perm_fin_three hmul
          have heq :
              ((Equiv.swap (0 : Fin 3) 1 : Equiv.Perm (Fin 3)) :
                  Equiv.Perm (Fin 3) ⧸ commutator (Equiv.Perm (Fin 3))) =
                (σ : Equiv.Perm (Fin 3) ⧸ commutator (Equiv.Perm (Fin 3))) := by
            rw [QuotientGroup.eq, ← QuotientGroup.leftRel_apply]
            exact (QuotientGroup.leftRel (commutator (Equiv.Perm (Fin 3)))).symm
              (commutator_leftRel_iff_mul_inv_mem.mpr hmem)
          exact heq
      right_inv := fun u ↦ by
        rcases Int.units_eq_one_or u with rfl | rfl
        · simp
        · have hne : (-1 : ℤˣ) ≠ 1 := by decide
          dsimp only
          rw [ite_eq_right hne, Group.Abelianization.lift_apply_of,
            Equiv.Perm.sign_swap (by decide)]
      map_mul' := map_mul (Group.Abelianization.lift Equiv.Perm.sign) }

/-- The orientable quotient of `Equiv.Perm (Fin 3)` has cardinality `2`. -/
theorem natCard_orientableQuotient_perm_fin_three :
    Nat.card (orientableCon (Equiv.Perm (Fin 3))).Quotient = 2 := by
  rw [Nat.card_congr orientableQuotientPermFinThreeMulEquivUnitsInt.toEquiv,
    Nat.card_eq_fintype_card, Fintype.card_units_int]

end PermFinThreeBenchmark

end Papers.arxiv_2211_00187
