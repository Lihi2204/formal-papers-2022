module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Damian Osajda, Piotr Przytycki, "Coxeter
   groups are biautomatic", arXiv:2206.07804, https://arxiv.org/abs/2206.07804. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.CoxeterPoset.WeakLattice
public import PaperLib.GroupTheory.Coxeter.IntersectingWalls
public import PaperLib.GroupTheory.GeometricGroupTheory.Biautomatic

/-!
# Voracious Candidates, Sharp-Angled Reflections, and Geometric Fundamental Domains

This module formalizes the foundational definitions of Section 2 (Preliminaries) and Section 3
(Definition 3.1) of Damian Osajda and Piotr Przytycki, *"Coxeter groups are biautomatic"*
(`arXiv:2206.07804`):

* `voraciousCandidates cs g` ($P(g)$): the set of elements `p : W` lying on a Cayley geodesic
  from `1` to `g` (`cs.RightWeakLE p g`) such that no minimal wall `r ∈ cs.minimalWalls g`
  ($\mathcal{W}(g)$) separates `p` from `1`.
* `IsSharpAngled cs r q`: two reflections `r, q` whose walls intersect (`cs.WallsIntersect r q`),
  which do not commute (`¬ Commute r q`), and whose pair `{r, q}` is conjugate into the simple
  generating set `Set.range cs.simple`.
* `IsGeometricFundamentalDomain cs r q F`: a connected component `F` of the vertex set of
  `cs.cayleyGraph.deleteEdges (cs.wallEdges r ∪ cs.wallEdges q)` forming a fundamental domain for
  the left action of `Subgroup.closure {r, q}` on `W`.

## Source correspondence

* Section 2 (`sec:intro`, `P(g)`): `voraciousCandidates`, `one_mem_voraciousCandidates`,
  `ne_self_of_mem_voraciousCandidates`.
* Section 3 (`sec:well defined`, Definition 3.1): `IsSharpAngled`,
  `IsGeometricFundamentalDomain`.
-/

@[expose] public section

namespace Papers.arxiv_2206_07804

section Preliminaries

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-- The candidate set $P(g) \subset W$ of voracious approximations to `g`: elements `p : W`
satisfying `cs.RightWeakLE p g` ($p \preceq g$) such that no minimal wall `r ∈ cs.minimalWalls g`
($\mathcal{W}(g)$) separates `p` from `1`. -/
def voraciousCandidates (g : W) : Set W :=
  {p : W | cs.RightWeakLE p g ∧ ∀ r ∈ cs.minimalWalls g, ¬ cs.WallSeparatesVertices r 1 p}

/-- Definitional unfolding of `voraciousCandidates`. -/
theorem voraciousCandidates_def (g : W) :
    voraciousCandidates cs g =
      {p : W | cs.RightWeakLE p g ∧ ∀ r ∈ cs.minimalWalls g, ¬ cs.WallSeparatesVertices r 1 p} :=
  (rfl)

/-- Membership characterization of `voraciousCandidates cs g`. -/
@[simp]
theorem mem_voraciousCandidates {g p : W} :
    p ∈ voraciousCandidates cs g ↔
      cs.RightWeakLE p g ∧ ∀ r ∈ cs.minimalWalls g, ¬ cs.WallSeparatesVertices r 1 p :=
  Iff.rfl

/-- Every candidate `p ∈ voraciousCandidates cs g` satisfies `cs.RightWeakLE p g`. -/
theorem rightWeakLE_of_mem_voraciousCandidates {g p : W} (hp : p ∈ voraciousCandidates cs g) :
    cs.RightWeakLE p g := hp.1

/-- No minimal wall of `g` separates `1` from `p ∈ voraciousCandidates cs g`. -/
theorem not_wallSeparatesVertices_of_mem_voraciousCandidates {g p : W}
    (hp : p ∈ voraciousCandidates cs g) {r : W} (hr : r ∈ cs.minimalWalls g) :
    ¬ cs.WallSeparatesVertices r 1 p := hp.2 r hr

/-- `1 ∈ voraciousCandidates cs g` for every `g : W`. -/
theorem one_mem_voraciousCandidates (g : W) : (1 : W) ∈ voraciousCandidates cs g := by
  refine ⟨cs.one_rightWeakLE g, fun r _ hsep ↦ ?_⟩
  simp at hsep

/-- `voraciousCandidates cs 1 = {1}`. -/
@[simp]
theorem voraciousCandidates_one : voraciousCandidates cs 1 = {1} := by
  ext p
  simp only [mem_voraciousCandidates, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hp, _⟩
    have hlen := cs.rightWeakLE_iff.mp hp
    rw [cs.length_one] at hlen
    exact cs.length_eq_zero_iff.mp (by omega)
  · rintro rfl
    exact one_mem_voraciousCandidates cs 1

/-- For `g ≠ 1`, every `p ∈ voraciousCandidates cs g` satisfies `p ≠ g` (Section 2:
"Note that $p(g) \neq g$ for $g \neq \mathrm{id}$"). -/
theorem ne_self_of_mem_voraciousCandidates {g p : W} (hg : g ≠ 1)
    (hp : p ∈ voraciousCandidates cs g) : p ≠ g := by
  intro hpg
  subst p
  obtain ⟨i, hi⟩ := cs.exists_rightDescent_of_ne_one hg
  have hi_ext : cs.simple i ∈ cs.extremalWalls :=
    ⟨cs.isReflection_simple i, fun ⟨q, hq⟩ ↦ cs.not_wallSeparatesFromWall_one_simple q i hq⟩
  have hmin : g * cs.simple i * g⁻¹ ∈ cs.minimalWalls g := by
    rw [← cs.conj_inv_mem_extremalWalls_iff_mem_minimalWalls]
    refine ⟨?_, ?_⟩
    · simpa [mul_assoc] using hi_ext
    · rw [cs.mem_leftInversions]
      refine ⟨(cs.isReflection_simple i).conj g, ?_⟩
      have hmul : (g * cs.simple i * g⁻¹) * g = g * cs.simple i := by group
      rw [hmul]
      have hlen := cs.isRightDescent_iff.mp hi
      omega
  exact hp.2 (g * cs.simple i * g⁻¹) hmin hmin.1

/-- Two reflections `r, q : W` are *sharp-angled* (Definition 3.1) if their walls intersect,
they do not commute, and `{r, q}` is conjugate into the simple generating set `Set.range cs.simple`.
-/
def IsSharpAngled (r q : W) : Prop :=
  cs.WallsIntersect r q ∧ ¬ Commute r q ∧
    ∃ (w : W) (i j : B), w * r * w⁻¹ = cs.simple i ∧ w * q * w⁻¹ = cs.simple j

/-- Definitional unfolding of `IsSharpAngled`. -/
theorem isSharpAngled_def (r q : W) :
    IsSharpAngled cs r q = (cs.WallsIntersect r q ∧ ¬ Commute r q ∧
      ∃ (w : W) (i j : B), w * r * w⁻¹ = cs.simple i ∧ w * q * w⁻¹ = cs.simple j) :=
  (rfl)

/-- Symmetry of `IsSharpAngled`. -/
theorem IsSharpAngled.symm {r q : W} (h : IsSharpAngled cs r q) : IsSharpAngled cs q r := by
  obtain ⟨hwi, hnc, w, i, j, hwr, hwq⟩ := h
  exact ⟨cs.wallsIntersect_symm.mp hwi, fun hc ↦ hnc hc.symm, w, j, i, hwq, hwr⟩

/-- `F : Set W` is a *geometric fundamental domain* for `⟨r, q⟩` (Definition 3.1) if `r, q` are
reflections, `F` is a connected component of `cs.cayleyGraph.deleteEdges (cs.wallEdges r ∪
cs.wallEdges q)`, and `F` is a fundamental domain for the left action of `Subgroup.closure {r, q}`
on `W`. -/
def IsGeometricFundamentalDomain (r q : W) (F : Set W) : Prop :=
  cs.IsReflection r ∧ cs.IsReflection q ∧
    (∃ x₀ : W,
      F = {x : W | (cs.cayleyGraph.deleteEdges (cs.wallEdges r ∪ cs.wallEdges q)).Reachable x₀ x}) ∧
    ∀ g : W, ∃! h : Subgroup.closure ({r, q} : Set W), h.1 * g ∈ F

/-- Definitional unfolding of `IsGeometricFundamentalDomain`. -/
theorem isGeometricFundamentalDomain_def (r q : W) (F : Set W) :
    IsGeometricFundamentalDomain cs r q F =
      (cs.IsReflection r ∧ cs.IsReflection q ∧
        (∃ x₀ : W,
          F = {x : W |
            (cs.cayleyGraph.deleteEdges (cs.wallEdges r ∪ cs.wallEdges q)).Reachable x₀ x}) ∧
        ∀ g : W, ∃! h : Subgroup.closure ({r, q} : Set W), h.1 * g ∈ F) :=
  (rfl)

end Preliminaries

end Papers.arxiv_2206_07804
