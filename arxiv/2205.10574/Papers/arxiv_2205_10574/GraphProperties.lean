module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lisbeth Danyeli Delgado Ordoñez, John H.
   Castillo, Alexander Holguín-Villa, "A graphical representation of binary linear codes",
   arXiv:2205.10574 (v1), https://arxiv.org/abs/2205.10574. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Combinatorics.SimpleGraph.Star
public import Papers.arxiv_2205_10574.CosetPoset
public import TauCeti.InformationTheory.Coding.Equivalence

import Mathlib.Combinatorics.SimpleGraph.Triangle.Basic

/-!
# Structural Properties of the Coset Hasse Graph of a Binary Linear Code

This module formalizes the main theorems of Section 3 of `arXiv:2205.10574v1` on
the coset Hasse graph `cosetGraph C` ($\Gamma(\mathcal{C})$) of a binary linear code
`C : LinearCode (ZMod 2) ι`:

1. **Connectedness (`connected_cosetGraph`, Theorem 3.1)**:
   for every binary linear code `C`, `cosetGraph C` is connected. Every comparable pair `u ≼ v`
   is joined by a descending chain of coset leaders of length `cosetWeight C v - cosetWeight C u`,
   so every coset is connected to the zero coset `0`.
2. **Graph distance, comparable-coset formula, and common-descendant upper bound (Corollary 3.1,
   )**:
   every walk in `cosetGraph C` changes coset weights by at most `1` per step, so
   `Int.natAbs ((cosetWeight C u : ℤ) - cosetWeight C v) ≤ (cosetGraph C).dist u v`.
   When `cosetLE C u v` (in particular when `cosetLT C u v`),
   `(cosetGraph C).dist u v = cosetWeight C v - cosetWeight C u`, which equals `hammingDist x₁ x₂`
   for any coset leaders `x₁ ∈ cosetLeaders C u` and `x₂ ∈ cosetLeaders C v` with
   `wordSupportLE x₁ x₂`. For non-comparable cosets, any common descendant `w` with compatible
   coset leaders `x_w ≼ x_u` and `x_w ≼ x_v` yields the upper bound
   `(cosetGraph C).dist u v ≤ hammingDist x_u x_w + hammingDist x_w x_v` (see
   `Papers/arxiv_2205_10574/Examples.lean` and `Papers/arxiv_2205_10574/README.md` for why
   equality in Case 2 of Corollary 3.1 does not hold in general).
3. **Diameter lower bound (`coveringRadius_le_diam_cosetGraph`, Corollary 3.2)**:
   the diameter of `cosetGraph C` is at least the covering radius `coveringRadius C`.
4. **Triangle-freeness (`cliqueFree_cosetGraph_three`, Theorem 3.2 )**:
   `cosetGraph C` is triangle-free (`(cosetGraph C).CliqueFree 3`).
5. **Bipartiteness and chromatic number (`isBipartiteWith_cosetGraph`, `isBipartite_cosetGraph`,
   `chromaticNumber_cosetGraph_eq_two`, Theorem 3.3)**:
   `cosetGraph C` is bipartite with respect to the odd-weight and even-weight coset partition,
   and whenever `C ≠ ⊤` ($\mathcal{C} \subsetneq \mathbb{F}_2^n$),
   `(cosetGraph C).chromaticNumber = 2`.
6. **Permutation equivalence invariance (`cosetGraphIsoOfPermEquiv`,
   `nonempty_cosetGraph_iso_of_isPermutationEquivalent`, Theorem 3.4 )**:
   permutation-equivalent binary linear codes have isomorphic coset Hasse graphs.
7. **Star graph characterization (`cosetGraph_eq_starGraph_iff_coveringRadius_le_one`,
   `nonempty_cosetGraph_iso_starGraph_iff_coveringRadius_eq_one`,
   `nonempty_cosetGraph_iso_completeBipartiteGraph_iff_coveringRadius_eq_one`,
   `not_nonempty_cosetGraph_iso_completeBipartiteGraph_pow`, Theorem 3.5)**:
   for a proper binary linear code `C ≠ ⊤`, `cosetGraph C` is isomorphic to the star graph on the
   $2^{n-k}$ cosets of `C` (i.e. $S_{2^{n-k}-1} = K_{1, 2^{n-k}-1}$) if and only if
   `coveringRadius C = 1`, whereas the literal index $S_{2^{n-k}} = K_{1, 2^{n-k}}$ in Theorem 3.5
   has $2^{n-k} + 1$ vertices and is never isomorphic to `cosetGraph C`.

## Main declarations

All declarations live in `namespace Papers.arxiv_2205_10574`:

* `exists_walk_of_cosetLE`, `connected_cosetGraph`.
* `natAbs_cosetWeight_sub_le_dist_cosetGraph`, `dist_cosetGraph_eq_sub_cosetWeight_of_cosetLE`,
  `dist_cosetGraph_eq_hammingDist_of_wordSupportLE`,
  `dist_cosetGraph_eq_hammingDist_of_wordSupportLT`,
  `dist_cosetGraph_eq_hammingDist_of_cosetLT`, `dist_cosetGraph_zero_left`,
  `dist_cosetGraph_zero_right`, `commonDescendants`, `exists_max_cosetWeight_commonDescendants`,
  `dist_cosetGraph_le_add_hammingDist_of_common_descendant`,
  `exists_leaders_dist_cosetGraph_le_add_hammingDist`.
* `coveringRadius_le_diam_cosetGraph`.
* `cliqueFree_cosetGraph_three`.
* `oddWeightCosets`, `evenWeightCosets`, `isBipartiteWith_cosetGraph`, `isBipartite_cosetGraph`,
  `chromaticNumber_cosetGraph_eq_two`.
* `cosetGraphIsoOfPermEquiv`, `nonempty_cosetGraph_iso_of_isPermutationEquivalent`.
* `cosetGraph_eq_starGraph_iff_coveringRadius_le_one`,
  `nonempty_cosetGraph_iso_starGraph_iff_coveringRadius_le_one`,
  `nonempty_cosetGraph_iso_starGraph_iff_coveringRadius_eq_one`,
  `nonempty_cosetGraph_iso_completeBipartiteGraph_iff_coveringRadius_eq_one`,
  `not_nonempty_cosetGraph_iso_completeBipartiteGraph_pow`.

## Source correspondence

* `Graph_Codes_Final.tex` (`arXiv:2205.10574v1`, Section 3
  ):
  * Unlabelled Theorem 3.1 (lines 307–326): `exists_walk_of_cosetLE`, `connected_cosetGraph`.
  * Corollary 3.1 (, lines 330–340):
    `dist_cosetGraph_eq_sub_cosetWeight_of_cosetLE`,
    `dist_cosetGraph_eq_hammingDist_of_wordSupportLE`,
    `dist_cosetGraph_eq_hammingDist_of_wordSupportLT`,
    `dist_cosetGraph_eq_hammingDist_of_cosetLT`, `commonDescendants`,
    `exists_max_cosetWeight_commonDescendants`,
    `dist_cosetGraph_le_add_hammingDist_of_common_descendant`,
    `exists_leaders_dist_cosetGraph_le_add_hammingDist`.
  * Unlabelled Corollary 3.2 (lines 345–347): `coveringRadius_le_diam_cosetGraph`.
  * Theorem 3.2 (, lines 353–360): `cliqueFree_cosetGraph_three`.
  * Unlabelled Theorem 3.3 (lines 364–370) and preceding paragraph (line 362):
    `isBipartiteWith_cosetGraph`, `isBipartite_cosetGraph`, `chromaticNumber_cosetGraph_eq_two`.
  * Theorem 3.4 (, lines 379–386): `cosetGraphIsoOfPermEquiv`,
    `nonempty_cosetGraph_iso_of_isPermutationEquivalent`.
  * Unlabelled Theorem 3.5 (lines 428–431):
    `cosetGraph_eq_starGraph_iff_coveringRadius_le_one`,
    `nonempty_cosetGraph_iso_starGraph_iff_coveringRadius_le_one`,
    `nonempty_cosetGraph_iso_starGraph_iff_coveringRadius_eq_one`,
    `nonempty_cosetGraph_iso_completeBipartiteGraph_iff_coveringRadius_eq_one`,
    `not_nonempty_cosetGraph_iso_completeBipartiteGraph_pow`.

## Formalization Notes

1. In Corollary 3.1 (, lines 330–340 of `Graph_Codes_Final.tex`), Case 2 asserts
   the equality $d_\Gamma(\mathcal{C}_k, \mathcal{C}_l) = d(\boldsymbol{x}_k, \boldsymbol{x}'') +
   d(\boldsymbol{x}'', \boldsymbol{x}_l)$ when $\mathcal{C}_k \not\prec \mathcal{C}_l$ and
   $\mathcal{C}'' \in \Omega$ maximizes $\mathrm{wt}(\mathcal{C}'')$ among common descendants of
   $\mathcal{C}_k$ and $\mathcal{C}_l$. In general, this quantity is a sharp upper bound
   (`dist_cosetGraph_le_add_hammingDist_of_common_descendant` and
   `exists_leaders_dist_cosetGraph_le_add_hammingDist`) for compatible coset leaders, while
   equality can fail because a shorter path in $\Gamma(\mathcal{C})$ may pass through a common
   ancestor of higher weight (or because chosen coset leaders need not be comparable with
   $\boldsymbol{x}''$). Compiling counterexamples are provided in
   `Papers/arxiv_2205_10574/Examples.lean`.
2. In Theorem 3.5 (lines 417 and 428–431 of `Graph_Codes_Final.tex`), the star graph is defined as
   $S_m = K_{1, m}$ (having $m + 1$ vertices), yet Theorem 3.5 writes
   $\Gamma(\mathcal{C}) \simeq S_{2^{n-k}}$ instead of $S_{2^{n-k}-1} = K_{1, 2^{n-k}-1}$. Since
   $|V_{\mathcal{C}}| = 2^{n-k}$, $\Gamma(\mathcal{C})$ is never isomorphic to $K_{1, 2^{n-k}}$
   (`not_nonempty_cosetGraph_iso_completeBipartiteGraph_pow`); the sharp characterization holds
   for $K_{1, 2^{n-k}-1}$ whenever $\mathcal{C} \subsetneq \mathbb{F}_2^n$ is a proper code
   (`nonempty_cosetGraph_iso_completeBipartiteGraph_iff_coveringRadius_eq_one`). See
   `Papers/arxiv_2205_10574/README.md` (`## Formalization Notes`).
-/

@[expose] public section

namespace Papers.arxiv_2205_10574

open Finset Function Matrix Set SimpleGraph
open TauCeti (LinearCode coveringRadius hammingBall hammingDistInf)
open TauCeti.LinearCode (IsCosetLeader IsGeneratorMatrix IsParityCheckMatrix cosetWeight)

/-! ### Section 3: Connectedness of $\Gamma(\mathcal{C})$ (Theorem 3.1) -/

section Connectedness

variable {ι : Type*} [Fintype ι]

/-- If `cosetLT C u v`, then `v` has a child `w` in `cosetGraph C` such that `cosetLE C u w` and
`cosetWeight C w + 1 = cosetWeight C v`. -/
theorem exists_isChild_right_of_cosetLT {C : LinearCode (ZMod 2) ι}
    {u v : (ι → ZMod 2) ⧸ C} (huv : cosetLT C u v) :
    ∃ w : (ι → ZMod 2) ⧸ C, cosetLE C u w ∧ IsChild C w v ∧
      cosetWeight C w + 1 = cosetWeight C v := by
  classical
  have hlt_wt : cosetWeight C u < cosetWeight C v := cosetWeight_lt_of_cosetLT huv
  obtain ⟨⟨x₁, hx₁, x₂, hx₂, h12⟩, _⟩ := huv
  have hlt : hammingNorm x₁ < hammingNorm x₂ := by
    rw [hammingNorm_eq_cosetWeight_of_mem_cosetLeaders hx₁,
      hammingNorm_eq_cosetWeight_of_mem_cosetLeaders hx₂]
    exact hlt_wt
  have hne : x₂ - x₁ ≠ 0 := by
    have hsum := wordSupportLE_iff_hammingNorm_eq_add_sub.mp h12
    intro h0
    rw [h0, hammingNorm_zero] at hsum
    omega
  obtain ⟨i, hi⟩ : (Function.support (x₂ - x₁)).Nonempty :=
    Function.support_nonempty_iff.mpr hne
  have hisdiff : i ∈ Function.support x₂ \ Function.support x₁ := by
    rwa [← support_sub_eq_sdiff_of_wordSupportLE h12]
  let y : ι → ZMod 2 := x₂ + Pi.single i 1
  obtain ⟨hy2, hwy⟩ := wordSupportLE_add_single_of_mem_support hisdiff.1
  change hammingNorm y + 1 = hammingNorm x₂ at hwy
  have h1y : wordSupportLE x₁ y := by
    intro j hj
    have hji : j ≠ i := fun h ↦ hisdiff.2 (h ▸ hj)
    simp [y, Function.mem_support, Pi.single_eq_of_ne hji, Function.mem_support.mp (h12 hj)]
  have hy_leader : C.IsCosetLeader y := isCosetLeader_of_wordSupportLE hx₂.2 hy2
  let w : (ι → ZMod 2) ⧸ C := Submodule.Quotient.mk y
  have hy_mem : y ∈ cosetLeaders C w := ⟨rfl, hy_leader⟩
  have hwx₂ : hammingNorm x₂ = cosetWeight C v := hammingNorm_eq_cosetWeight_of_mem_cosetLeaders hx₂
  have hww : cosetWeight C w = hammingNorm y :=
    (hammingNorm_eq_cosetWeight_of_mem_cosetLeaders hy_mem).symm
  have huw : cosetLE C u w := ⟨x₁, hx₁, y, hy_mem, h1y⟩
  have hwv : cosetLT C w v := ⟨⟨y, hy_mem, x₂, hx₂, hy2⟩, fun heq ↦ by
    have : cosetWeight C w = cosetWeight C v := congrArg (cosetWeight C) heq
    omega⟩
  exact ⟨w, huw, ⟨hwv, by omega⟩, by omega⟩

private lemma exists_walk_of_cosetLE_aux {C : LinearCode (ZMod 2) ι} :
    ∀ (d : ℕ) {u v : (ι → ZMod 2) ⧸ C},
      cosetLE C u v → cosetWeight C v - cosetWeight C u = d →
        ∃ p : (cosetGraph C).Walk u v, p.length = d
  | 0, u, v, huv, hd => by
    have hle := cosetWeight_le_of_cosetLE huv
    have heq : u = v := eq_of_cosetLE_of_cosetWeight_eq huv (by omega)
    subst heq
    exact ⟨Walk.nil, rfl⟩
  | d + 1, u, v, huv, hd => by
    have hne : u ≠ v := fun heq ↦ by
      have : cosetWeight C u = cosetWeight C v := congrArg (cosetWeight C) heq
      omega
    obtain ⟨w, huw, hchild, hwv_wt⟩ := exists_isChild_right_of_cosetLT ⟨huv, hne⟩
    have hle_uw := cosetWeight_le_of_cosetLE huw
    have hd' : cosetWeight C w - cosetWeight C u = d := by omega
    obtain ⟨p, hp⟩ := exists_walk_of_cosetLE_aux d huw hd'
    have hadj : (cosetGraph C).Adj w v := Or.inl hchild
    exact ⟨p.append (Walk.cons hadj Walk.nil), by simp [hp]⟩

/-- Whenever `cosetLE C u v`, there exists a walk in `cosetGraph C` from `u` to `v` of length
`cosetWeight C v - cosetWeight C u`. -/
theorem exists_walk_of_cosetLE {C : LinearCode (ZMod 2) ι} {u v : (ι → ZMod 2) ⧸ C}
    (huv : cosetLE C u v) :
    ∃ p : (cosetGraph C).Walk u v, p.length = cosetWeight C v - cosetWeight C u :=
  exists_walk_of_cosetLE_aux (cosetWeight C v - cosetWeight C u) huv rfl

/-- Whenever `cosetLE C u v`, `v` is reachable from `u` in `cosetGraph C`. -/
theorem reachable_cosetGraph_of_cosetLE {C : LinearCode (ZMod 2) ι} {u v : (ι → ZMod 2) ⧸ C}
    (huv : cosetLE C u v) : (cosetGraph C).Reachable u v := by
  obtain ⟨p, _⟩ := exists_walk_of_cosetLE huv
  exact ⟨p⟩

/-- For every binary linear code `C`, the coset Hasse graph `cosetGraph C` is connected. -/
theorem connected_cosetGraph (C : LinearCode (ZMod 2) ι) : (cosetGraph C).Connected := by
  rw [connected_iff_exists_forall_reachable]
  exact ⟨0, fun u ↦ reachable_cosetGraph_of_cosetLE (zero_cosetLE C u)⟩

end Connectedness

/-! ### Section 3: Graph distance and Corollary 3.1 -/

section GraphDistance

variable {ι : Type*} [Fintype ι]

/-- Adjacent cosets in `cosetGraph C` have coset weights differing by `1`. -/
theorem natAbs_cosetWeight_sub_eq_one_of_adj {C : LinearCode (ZMod 2) ι}
    {u v : (ι → ZMod 2) ⧸ C} (hadj : (cosetGraph C).Adj u v) :
    Int.natAbs ((cosetWeight C u : ℤ) - cosetWeight C v) = 1 := by
  rcases cosetGraph_adj_iff_add_one.mp hadj with ⟨_, hw⟩ | ⟨_, hw⟩ <;> omega

/-- The length of any walk in `cosetGraph C` between `u` and `v` is at least
`|cosetWeight C u - cosetWeight C v|`. -/
theorem natAbs_cosetWeight_sub_le_walk_length {C : LinearCode (ZMod 2) ι}
    {u v : (ι → ZMod 2) ⧸ C} (p : (cosetGraph C).Walk u v) :
    Int.natAbs ((cosetWeight C u : ℤ) - cosetWeight C v) ≤ p.length := by
  induction p with
  | nil => simp
  | @cons a b c hadj p ih =>
    have hstep := natAbs_cosetWeight_sub_eq_one_of_adj hadj
    rw [Walk.length_cons]
    omega

/-- In `cosetGraph C`, the graph distance between any two cosets `u` and `v` is at least
`|cosetWeight C u - cosetWeight C v|`. -/
theorem natAbs_cosetWeight_sub_le_dist_cosetGraph (C : LinearCode (ZMod 2) ι)
    (u v : (ι → ZMod 2) ⧸ C) :
    Int.natAbs ((cosetWeight C u : ℤ) - cosetWeight C v) ≤ (cosetGraph C).dist u v := by
  obtain ⟨p, hp⟩ := (connected_cosetGraph C).exists_walk_length_eq_dist u v
  rw [← hp]
  exact natAbs_cosetWeight_sub_le_walk_length p

/-- If `cosetLE C u v`, the graph distance `(cosetGraph C).dist u v` equals
`cosetWeight C v - cosetWeight C u`. -/
theorem dist_cosetGraph_eq_sub_cosetWeight_of_cosetLE {C : LinearCode (ZMod 2) ι}
    {u v : (ι → ZMod 2) ⧸ C} (huv : cosetLE C u v) :
    (cosetGraph C).dist u v = cosetWeight C v - cosetWeight C u := by
  apply le_antisymm
  · obtain ⟨p, hp⟩ := exists_walk_of_cosetLE huv
    exact (SimpleGraph.dist_le p).trans_eq hp
  · have hlb := natAbs_cosetWeight_sub_le_dist_cosetGraph C u v
    have hle := cosetWeight_le_of_cosetLE huv
    omega

/-- **Corollary 3.1 (Case 1, non-strict form)**: if `x₁ ∈ cosetLeaders C u` and
`x₂ ∈ cosetLeaders C v` satisfy `wordSupportLE x₁ x₂`, then
`(cosetGraph C).dist u v = hammingDist x₁ x₂`. -/
theorem dist_cosetGraph_eq_hammingDist_of_wordSupportLE {C : LinearCode (ZMod 2) ι}
    {u v : (ι → ZMod 2) ⧸ C} {x₁ x₂ : ι → ZMod 2}
    (hx₁ : x₁ ∈ cosetLeaders C u) (hx₂ : x₂ ∈ cosetLeaders C v) (h12 : wordSupportLE x₁ x₂) :
    (cosetGraph C).dist u v = hammingDist x₁ x₂ := by
  have huv : cosetLE C u v := ⟨x₁, hx₁, x₂, hx₂, h12⟩
  rw [dist_cosetGraph_eq_sub_cosetWeight_of_cosetLE huv]
  have hw₁ := hammingNorm_eq_cosetWeight_of_mem_cosetLeaders hx₁
  have hw₂ := hammingNorm_eq_cosetWeight_of_mem_cosetLeaders hx₂
  have hadd := wordSupportLE_iff_hammingNorm_eq_add_hammingDist.mp h12
  omega

/-- **Corollary 3.1 (Case 1, strict-leader form)**: if `x₁ ∈ cosetLeaders C u` and
`x₂ ∈ cosetLeaders C v` satisfy `wordSupportLT x₁ x₂`, then `cosetLT C u v` and
`(cosetGraph C).dist u v = hammingDist x₁ x₂`. -/
theorem dist_cosetGraph_eq_hammingDist_of_wordSupportLT {C : LinearCode (ZMod 2) ι}
    {u v : (ι → ZMod 2) ⧸ C} {x₁ x₂ : ι → ZMod 2}
    (hx₁ : x₁ ∈ cosetLeaders C u) (hx₂ : x₂ ∈ cosetLeaders C v) (h12 : wordSupportLT x₁ x₂) :
    cosetLT C u v ∧ (cosetGraph C).dist u v = hammingDist x₁ x₂ := by
  have hlt_wt : cosetWeight C u < cosetWeight C v := by
    rw [← hammingNorm_eq_cosetWeight_of_mem_cosetLeaders hx₁,
      ← hammingNorm_eq_cosetWeight_of_mem_cosetLeaders hx₂]
    exact hammingNorm_lt_of_wordSupportLT h12
  have huv : cosetLT C u v :=
    ⟨⟨x₁, hx₁, x₂, hx₂, h12.1⟩, fun heq ↦ hlt_wt.ne (congrArg (cosetWeight C) heq)⟩
  exact ⟨huv, dist_cosetGraph_eq_hammingDist_of_wordSupportLE hx₁ hx₂ h12.1⟩

/-- **Corollary 3.1 (Case 1, coset-order lifting form)**: if `cosetLT C u v`, then for every
coset leader `x₁ ∈ cosetLeaders C u` there exists a compatible coset leader
`x₂ ∈ cosetLeaders C v` with `wordSupportLT x₁ x₂` and
`(cosetGraph C).dist u v = hammingDist x₁ x₂`. -/
theorem dist_cosetGraph_eq_hammingDist_of_cosetLT {C : LinearCode (ZMod 2) ι}
    {u v : (ι → ZMod 2) ⧸ C} (huv : cosetLT C u v) {x₁ : ι → ZMod 2}
    (hx₁ : x₁ ∈ cosetLeaders C u) :
    ∃ x₂ ∈ cosetLeaders C v,
      wordSupportLT x₁ x₂ ∧ (cosetGraph C).dist u v = hammingDist x₁ x₂ := by
  obtain ⟨x₂, hx₂, h12⟩ := exists_mem_cosetLeaders_wordSupportLE_of_cosetLE huv.1 hx₁
  have hne : x₁ ≠ x₂ := fun heq ↦ huv.2 (hx₁.1.symm.trans (heq ▸ hx₂.1))
  exact ⟨x₂, hx₂, ⟨h12, hne⟩, dist_cosetGraph_eq_hammingDist_of_wordSupportLE hx₁ hx₂ h12⟩

/-- The distance in `cosetGraph C` from the zero coset `0` to any coset `u` equals
`cosetWeight C u`. -/
@[simp]
theorem dist_cosetGraph_zero_left (C : LinearCode (ZMod 2) ι) (u : (ι → ZMod 2) ⧸ C) :
    (cosetGraph C).dist 0 u = cosetWeight C u := by
  rw [dist_cosetGraph_eq_sub_cosetWeight_of_cosetLE (zero_cosetLE C u),
    LinearCode.cosetWeight_zero, Nat.sub_zero]

/-- The distance in `cosetGraph C` from any coset `u` to the zero coset `0` equals
`cosetWeight C u`. -/
@[simp]
theorem dist_cosetGraph_zero_right (C : LinearCode (ZMod 2) ι) (u : (ι → ZMod 2) ⧸ C) :
    (cosetGraph C).dist u 0 = cosetWeight C u := by
  rw [SimpleGraph.dist_comm, dist_cosetGraph_zero_left]

/-- The set $\Omega(u, v)$ of common strict descendants of two cosets `u` and `v`. -/
def commonDescendants (C : LinearCode (ZMod 2) ι) (u v : (ι → ZMod 2) ⧸ C) :
    Set ((ι → ZMod 2) ⧸ C) :=
  {w : (ι → ZMod 2) ⧸ C | cosetLT C w u ∧ cosetLT C w v}

/-- Membership characterization of `commonDescendants C u v`. -/
@[simp, grind =]
theorem mem_commonDescendants_iff {C : LinearCode (ZMod 2) ι} {u v w : (ι → ZMod 2) ⧸ C} :
    w ∈ commonDescendants C u v ↔ cosetLT C w u ∧ cosetLT C w v :=
  Iff.rfl

/-- Whenever both `u ≠ 0` and `v ≠ 0`, the zero coset `0` is a common strict descendant of `u` and
`v`. -/
theorem zero_mem_commonDescendants {C : LinearCode (ZMod 2) ι} {u v : (ι → ZMod 2) ⧸ C}
    (hu : u ≠ 0) (hv : v ≠ 0) : (0 : (ι → ZMod 2) ⧸ C) ∈ commonDescendants C u v :=
  ⟨⟨zero_cosetLE C u, hu.symm⟩, ⟨zero_cosetLE C v, hv.symm⟩⟩

/-- Whenever both `u ≠ 0` and `v ≠ 0`, there exists a common strict descendant
`w ∈ commonDescendants C u v` of maximum coset weight among all elements of
`commonDescendants C u v`. -/
theorem exists_max_cosetWeight_commonDescendants {C : LinearCode (ZMod 2) ι}
    {u v : (ι → ZMod 2) ⧸ C} (hu : u ≠ 0) (hv : v ≠ 0) :
    ∃ w ∈ commonDescendants C u v,
      ∀ w' ∈ commonDescendants C u v, cosetWeight C w' ≤ cosetWeight C w := by
  classical
  let s : Finset ((ι → ZMod 2) ⧸ C) := (commonDescendants C u v).toFinset
  have hs : s.Nonempty := ⟨0, Set.mem_toFinset.mpr (zero_mem_commonDescendants hu hv)⟩
  obtain ⟨w, hw, hmax⟩ := s.exists_max_image (cosetWeight C) hs
  exact ⟨w, Set.mem_toFinset.mp hw, fun w' hw' ↦ hmax w' (Set.mem_toFinset.mpr hw')⟩

/-- **Corollary 3.1 (Case 2, sharp repaired upper bound)**: for any common lower bound `w` of
`u` and `v` and any coset leaders `x_w ∈ cosetLeaders C w`, `x_u ∈ cosetLeaders C u`,
`x_v ∈ cosetLeaders C v` satisfying `wordSupportLE x_w x_u` and `wordSupportLE x_w x_v`,
the graph distance satisfies
`(cosetGraph C).dist u v ≤ hammingDist x_u x_w + hammingDist x_w x_v`. -/
theorem dist_cosetGraph_le_add_hammingDist_of_common_descendant {C : LinearCode (ZMod 2) ι}
    {u v w : (ι → ZMod 2) ⧸ C} {x_u x_v x_w : ι → ZMod 2}
    (hxu : x_u ∈ cosetLeaders C u) (hxv : x_v ∈ cosetLeaders C v) (hxw : x_w ∈ cosetLeaders C w)
    (hwu : wordSupportLE x_w x_u) (hwv : wordSupportLE x_w x_v) :
    (cosetGraph C).dist u v ≤ hammingDist x_u x_w + hammingDist x_w x_v := by
  have h1 : (cosetGraph C).dist w u = hammingDist x_w x_u :=
    dist_cosetGraph_eq_hammingDist_of_wordSupportLE hxw hxu hwu
  have h2 : (cosetGraph C).dist w v = hammingDist x_w x_v :=
    dist_cosetGraph_eq_hammingDist_of_wordSupportLE hxw hxv hwv
  have htri : (cosetGraph C).dist u v ≤ (cosetGraph C).dist u w + (cosetGraph C).dist w v :=
    (connected_cosetGraph C).dist_triangle
  rw [SimpleGraph.dist_comm (u := u) (v := w), h1, h2, hammingDist_comm x_w x_u] at htri
  exact htri

/-- **Corollary 3.1 (Case 2, existential upper bound)**: for every common strict descendant
`w ∈ commonDescendants C u v` and every coset leader `x_w ∈ cosetLeaders C w`, there exist
compatible coset leaders `x_u ∈ cosetLeaders C u` and `x_v ∈ cosetLeaders C v` with
`wordSupportLT x_w x_u`, `wordSupportLT x_w x_v`, and
`(cosetGraph C).dist u v ≤ hammingDist x_u x_w + hammingDist x_w x_v`. -/
theorem exists_leaders_dist_cosetGraph_le_add_hammingDist {C : LinearCode (ZMod 2) ι}
    {u v w : (ι → ZMod 2) ⧸ C} (hw : w ∈ commonDescendants C u v) {x_w : ι → ZMod 2}
    (hxw : x_w ∈ cosetLeaders C w) :
    ∃ x_u ∈ cosetLeaders C u, ∃ x_v ∈ cosetLeaders C v,
      wordSupportLT x_w x_u ∧ wordSupportLT x_w x_v ∧
        (cosetGraph C).dist u v ≤ hammingDist x_u x_w + hammingDist x_w x_v ∧
        hammingDist x_u x_w + hammingDist x_w x_v =
          (cosetWeight C u - cosetWeight C w) + (cosetWeight C v - cosetWeight C w) := by
  obtain ⟨x_u, hxu, hwu, hdu⟩ := dist_cosetGraph_eq_hammingDist_of_cosetLT hw.1 hxw
  obtain ⟨x_v, hxv, hwv, hdv⟩ := dist_cosetGraph_eq_hammingDist_of_cosetLT hw.2 hxw
  refine ⟨x_u, hxu, x_v, hxv, hwu, hwv,
    dist_cosetGraph_le_add_hammingDist_of_common_descendant hxu hxv hxw hwu.1 hwv.1, ?_⟩
  rw [hammingDist_comm x_u x_w, ← hdu, ← hdv,
    dist_cosetGraph_eq_sub_cosetWeight_of_cosetLE hw.1.1,
    dist_cosetGraph_eq_sub_cosetWeight_of_cosetLE hw.2.1]

end GraphDistance

/-! ### Section 3: Diameter lower bound (Corollary 3.2) -/

section DiameterBound

variable {ι : Type*} [Fintype ι]

/-- **Corollary 3.2**: For any binary linear code `C`, the diameter of `cosetGraph C` is at least
the covering radius `coveringRadius C`. -/
theorem coveringRadius_le_diam_cosetGraph (C : LinearCode (ZMod 2) ι) :
    coveringRadius (C : Set (ι → ZMod 2)) ≤ (cosetGraph C).diam := by
  classical
  obtain ⟨u, hu⟩ := exists_cosetWeight_eq_coveringRadius C
  have hediam : (cosetGraph C).ediam ≠ ⊤ :=
    (SimpleGraph.connected_iff_ediam_ne_top.mp (connected_cosetGraph C))
  rw [← hu, ← dist_cosetGraph_zero_left C u]
  exact SimpleGraph.dist_le_diam hediam

end DiameterBound

/-! ### Section 3: Triangle-freeness (Theorem 3.2) and Bipartiteness (Theorem 3.3) -/

section TriangleFreeAndBipartite

variable {ι : Type*} [Fintype ι]

/-- **Theorem 3.2**: For any binary linear code `C`, `cosetGraph C` is
triangle-free. -/
theorem cliqueFree_cosetGraph_three (C : LinearCode (ZMod 2) ι) :
    (cosetGraph C).CliqueFree 3 :=
  (SimpleGraph.cliqueFree_hasse_three (α := CosetPoset C)).comap
    ⟨(cosetGraphIsoHasse C).toCopy⟩

/-- The set $U$ of cosets of `C` of odd Hamming weight. -/
def oddWeightCosets (C : LinearCode (ZMod 2) ι) : Set ((ι → ZMod 2) ⧸ C) :=
  {u : (ι → ZMod 2) ⧸ C | Odd (cosetWeight C u)}

/-- The set $V$ of cosets of `C` of even Hamming weight. -/
def evenWeightCosets (C : LinearCode (ZMod 2) ι) : Set ((ι → ZMod 2) ⧸ C) :=
  {u : (ι → ZMod 2) ⧸ C | Even (cosetWeight C u)}

/-- The odd-weight and even-weight cosets partition the vertex set `(ι → ZMod 2) ⧸ C`. -/
theorem oddWeightCosets_union_evenWeightCosets (C : LinearCode (ZMod 2) ι) :
    oddWeightCosets C ∪ evenWeightCosets C = Set.univ := by
  ext u
  simp only [oddWeightCosets, evenWeightCosets, Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ,
    iff_true]
  exact (Nat.even_or_odd (cosetWeight C u)).symm

/-- The odd-weight and even-weight cosets are disjoint. -/
theorem disjoint_oddWeightCosets_evenWeightCosets (C : LinearCode (ZMod 2) ι) :
    Disjoint (oddWeightCosets C) (evenWeightCosets C) := by
  rw [Set.disjoint_left]
  intro u hodd heven
  exact (Nat.not_even_iff_odd.mpr hodd) heven

/-- **Theorem 3.3 (explicit bipartition)**: For any binary linear code `C`, `cosetGraph C` is
bipartite with parts `oddWeightCosets C` and `evenWeightCosets C`. -/
theorem isBipartiteWith_cosetGraph (C : LinearCode (ZMod 2) ι) :
    (cosetGraph C).IsBipartiteWith (oddWeightCosets C) (evenWeightCosets C) where
  disjoint := disjoint_oddWeightCosets_evenWeightCosets C
  mem_of_adj u v hadj := by
    simp only [oddWeightCosets, evenWeightCosets, Set.mem_ofPred_eq]
    rcases cosetGraph_adj_iff_add_one.mp hadj with ⟨_, hw⟩ | ⟨_, hw⟩
    · rcases Nat.even_or_odd (cosetWeight C u) with hu | hu
      · exact Or.inr ⟨hu, by rw [hw]; exact hu.add_one⟩
      · exact Or.inl ⟨hu, by rw [hw]; exact hu.add_odd odd_one⟩
    · rcases Nat.even_or_odd (cosetWeight C v) with hv | hv
      · exact Or.inl ⟨by rw [hw]; exact hv.add_one, hv⟩
      · exact Or.inr ⟨by rw [hw]; exact hv.add_odd odd_one, hv⟩

/-- Explicit `2`-coloring of `cosetGraph C` by the parity of `cosetWeight C`. -/
noncomputable def cosetGraphParityColoring (C : LinearCode (ZMod 2) ι) :
    (cosetGraph C).Coloring (Fin 2) :=
  Coloring.mk (fun u ↦ ⟨cosetWeight C u % 2, Nat.mod_lt _ two_pos⟩) fun {u v} hadj ↦ by
    intro heq
    have hmod : cosetWeight C u % 2 = cosetWeight C v % 2 := congrArg Fin.val heq
    rcases cosetGraph_adj_iff_add_one.mp hadj with ⟨_, hw⟩ | ⟨_, hw⟩ <;> omega

/-- **Theorem 3.3**: For any binary linear code `C`, `cosetGraph C` is a bipartite graph. -/
theorem isBipartite_cosetGraph (C : LinearCode (ZMod 2) ι) :
    (cosetGraph C).IsBipartite :=
  ⟨cosetGraphParityColoring C⟩

/-- Every proper binary linear code `C ≠ ⊤` has at least one coset of weight `1`. -/
theorem exists_cosetWeight_eq_one_of_ne_top {C : LinearCode (ZMod 2) ι} (hC : C ≠ ⊤) :
    ∃ u : (ι → ZMod 2) ⧸ C, cosetWeight C u = 1 := by
  have hnot : ¬ ∀ x : ι → ZMod 2, x ∈ C := fun hall ↦ hC (Submodule.eq_top_iff'.mpr hall)
  push Not at hnot
  obtain ⟨x, hx⟩ := hnot
  have hne : (Submodule.Quotient.mk x : (ι → ZMod 2) ⧸ C) ≠ 0 := by
    intro h0
    rw [← Submodule.Quotient.mk_zero C, Submodule.Quotient.eq, sub_zero] at h0
    exact hx h0
  have hlt : cosetLT C 0 (Submodule.Quotient.mk x) := ⟨zero_cosetLE C _, hne.symm⟩
  obtain ⟨w, hchild, _⟩ := exists_isChild_of_cosetLT hlt
  have hw0 : cosetWeight C 0 < cosetWeight C w := cosetWeight_lt_of_cosetLT hchild.1
  have h1 := hchild.2
  rw [LinearCode.cosetWeight_zero] at hw0 h1
  exact ⟨w, by omega⟩

/-- For any proper binary linear code `C ≠ ⊤` ($\mathcal{C} \subsetneq \mathbb{F}_2^n$), the
chromatic number of `cosetGraph C` is `2`. -/
theorem chromaticNumber_cosetGraph_eq_two {C : LinearCode (ZMod 2) ι} (hC : C ≠ ⊤) :
    (cosetGraph C).chromaticNumber = 2 := by
  obtain ⟨u, hu⟩ := exists_cosetWeight_eq_one_of_ne_top hC
  have hadj : (cosetGraph C).Adj 0 u := by
    rw [cosetGraph_adj_iff_add_one]
    exact Or.inl ⟨zero_cosetLE C u, by rw [hu, LinearCode.cosetWeight_zero]⟩
  exact le_antisymm (isBipartite_cosetGraph C).chromaticNumber_le
    (SimpleGraph.two_le_chromaticNumber_of_adj hadj)

end TriangleFreeAndBipartite

/-! ### Section 3: Permutation-equivalent codes have isomorphic graphs (Theorem 3.4) -/

section PermutationEquivalence

variable {ι κ : Type*}

/-- Reindexing coordinates along `e : ι ≃ κ` preserves `wordSupportLE`. -/
theorem wordSupportLE_funCongrLeft (e : ι ≃ κ) {x y : ι → ZMod 2} :
    wordSupportLE (LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) e.symm x)
        (LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) e.symm y) ↔
      wordSupportLE x y := by
  rw [wordSupportLE_def, wordSupportLE_def]
  constructor
  · intro h i hi
    have hj : e i ∈ Function.support (LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) e.symm x) := by
      simpa [Function.mem_support] using hi
    have hj' := h hj
    simpa [Function.mem_support] using hj'
  · intro h j hj
    have hi : e.symm j ∈ Function.support x := by
      simpa [Function.mem_support] using hj
    have hi' := h hi
    simpa [Function.mem_support] using hi'

variable [Fintype ι] [Fintype κ]

/-- Reindexing coordinates along `e : ι ≃ κ` carrying `C` to `D` preserves coset leaders. -/
theorem isCosetLeader_funCongrLeft {C : LinearCode (ZMod 2) ι} {D : LinearCode (ZMod 2) κ}
    (e : ι ≃ κ)
    (he : C.map (LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) e.symm :
      (ι → ZMod 2) →ₗ[ZMod 2] (κ → ZMod 2)) = D)
    {x : ι → ZMod 2} :
    D.IsCosetLeader (LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) e.symm x) ↔
      C.IsCosetLeader x := by
  subst he
  rw [LinearCode.isCosetLeader_iff, LinearCode.isCosetLeader_iff]
  constructor
  · intro h c hc
    have h' := h (LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) e.symm c)
      (Submodule.mem_map_of_mem hc)
    rw [← map_add] at h'
    simpa only [LinearEquiv.funCongrLeft_apply, Equiv.hammingNorm_funLeft] using h'
  · rintro h _ ⟨c, hc, rfl⟩
    change hammingNorm (LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) e.symm x) ≤
      hammingNorm (LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) e.symm x +
        LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) e.symm c)
    rw [← map_add]
    simpa only [LinearEquiv.funCongrLeft_apply, Equiv.hammingNorm_funLeft] using h c hc

/-- The quotient linear equivalence `(ι → ZMod 2) ⧸ C ≃ₗ[ZMod 2] (κ → ZMod 2) ⧸ D` induced by a
coordinate permutation `e : ι ≃ κ` mapping `C` onto `D`. -/
def cosetQuotientEquivOfPerm {C : LinearCode (ZMod 2) ι} {D : LinearCode (ZMod 2) κ}
    (e : ι ≃ κ)
    (he : C.map (LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) e.symm :
      (ι → ZMod 2) →ₗ[ZMod 2] (κ → ZMod 2)) = D) :
    ((ι → ZMod 2) ⧸ C) ≃ₗ[ZMod 2] ((κ → ZMod 2) ⧸ D) :=
  Submodule.Quotient.equiv C D (LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) e.symm) he

/-- `cosetQuotientEquivOfPerm` preserves `cosetWeight`. -/
@[simp]
theorem cosetWeight_cosetQuotientEquivOfPerm {C : LinearCode (ZMod 2) ι}
    {D : LinearCode (ZMod 2) κ} (e : ι ≃ κ)
    (he : C.map (LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) e.symm :
      (ι → ZMod 2) →ₗ[ZMod 2] (κ → ZMod 2)) = D)
    (u : (ι → ZMod 2) ⧸ C) :
    cosetWeight D (cosetQuotientEquivOfPerm e he u) = cosetWeight C u := by
  obtain ⟨x, hx⟩ := cosetLeaders_nonempty C u
  have hx' : LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) e.symm x ∈
      cosetLeaders D (cosetQuotientEquivOfPerm e he u) := by
    refine ⟨?_, (isCosetLeader_funCongrLeft e he).mpr hx.2⟩
    rw [← hx.1]
    rfl
  rw [← hammingNorm_eq_cosetWeight_of_mem_cosetLeaders hx,
    ← hammingNorm_eq_cosetWeight_of_mem_cosetLeaders hx']
  simp

/-- `cosetQuotientEquivOfPerm` preserves `cosetLE`. -/
@[simp]
theorem cosetLE_cosetQuotientEquivOfPerm {C : LinearCode (ZMod 2) ι}
    {D : LinearCode (ZMod 2) κ} (e : ι ≃ κ)
    (he : C.map (LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) e.symm :
      (ι → ZMod 2) →ₗ[ZMod 2] (κ → ZMod 2)) = D)
    {u v : (ι → ZMod 2) ⧸ C} :
    cosetLE D (cosetQuotientEquivOfPerm e he u) (cosetQuotientEquivOfPerm e he v) ↔
      cosetLE C u v := by
  let f := LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) e.symm
  constructor
  · rintro ⟨y₁, hy₁, y₂, hy₂, h12⟩
    have hx₁ : f.symm y₁ ∈ cosetLeaders C u := by
      refine ⟨?_, ?_⟩
      · apply (cosetQuotientEquivOfPerm e he).injective
        rw [← hy₁.1]
        change Submodule.Quotient.mk (f (f.symm y₁)) = Submodule.Quotient.mk y₁
        rw [f.apply_symm_apply]
      · rw [← isCosetLeader_funCongrLeft e he]
        change D.IsCosetLeader (f (f.symm y₁))
        rw [f.apply_symm_apply]
        exact hy₁.2
    have hx₂ : f.symm y₂ ∈ cosetLeaders C v := by
      refine ⟨?_, ?_⟩
      · apply (cosetQuotientEquivOfPerm e he).injective
        rw [← hy₂.1]
        change Submodule.Quotient.mk (f (f.symm y₂)) = Submodule.Quotient.mk y₂
        rw [f.apply_symm_apply]
      · rw [← isCosetLeader_funCongrLeft e he]
        change D.IsCosetLeader (f (f.symm y₂))
        rw [f.apply_symm_apply]
        exact hy₂.2
    refine ⟨f.symm y₁, hx₁, f.symm y₂, hx₂, ?_⟩
    rw [← wordSupportLE_funCongrLeft e]
    change wordSupportLE (f (f.symm y₁)) (f (f.symm y₂))
    rw [f.apply_symm_apply, f.apply_symm_apply]
    exact h12
  · rintro ⟨x₁, hx₁, x₂, hx₂, h12⟩
    refine ⟨f x₁, ⟨by rw [← hx₁.1]; rfl, (isCosetLeader_funCongrLeft e he).mpr hx₁.2⟩,
      f x₂, ⟨by rw [← hx₂.1]; rfl, (isCosetLeader_funCongrLeft e he).mpr hx₂.2⟩,
      (wordSupportLE_funCongrLeft e).mpr h12⟩

/-- **Theorem 3.4 (, bundled graph isomorphism)**: A coordinate
equivalence `e : ι ≃ κ` carrying a binary linear code `C` onto `D` induces an explicit graph
isomorphism `cosetGraph C ≃g cosetGraph D`. -/
def cosetGraphIsoOfPermEquiv {C : LinearCode (ZMod 2) ι} {D : LinearCode (ZMod 2) κ}
    (e : ι ≃ κ)
    (he : C.map (LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) e.symm :
      (ι → ZMod 2) →ₗ[ZMod 2] (κ → ZMod 2)) = D) :
    cosetGraph C ≃g cosetGraph D where
  toEquiv := (cosetQuotientEquivOfPerm e he).toEquiv
  map_rel_iff' {u v} := by
    change (cosetGraph D).Adj (cosetQuotientEquivOfPerm e he u)
      (cosetQuotientEquivOfPerm e he v) ↔ (cosetGraph C).Adj u v
    rw [cosetGraph_adj_iff_add_one, cosetGraph_adj_iff_add_one,
      cosetLE_cosetQuotientEquivOfPerm, cosetLE_cosetQuotientEquivOfPerm,
      cosetWeight_cosetQuotientEquivOfPerm, cosetWeight_cosetQuotientEquivOfPerm]

/-- **Theorem 3.4**: If two binary linear codes `C` and `D` are
permutation equivalent, then their coset Hasse graphs are isomorphic
(`Nonempty (cosetGraph C ≃g cosetGraph D)`). -/
theorem nonempty_cosetGraph_iso_of_isPermutationEquivalent
    {C : LinearCode (ZMod 2) ι} {D : LinearCode (ZMod 2) κ}
    (h : TauCeti.IsPermutationEquivalent C D) :
    Nonempty (cosetGraph C ≃g cosetGraph D) := by
  obtain ⟨e, he⟩ := TauCeti.isPermutationEquivalent_iff.mp h
  exact ⟨cosetGraphIsoOfPermEquiv e he⟩

end PermutationEquivalence

/-! ### Section 3: Star graph characterization of covering radius $1$ (Theorem 3.5) -/

section StarGraph

variable {ι : Type*} [Fintype ι]

/-- A coset `u` of `C` is adjacent to the zero coset `0` in `cosetGraph C` if and only if
`cosetWeight C u = 1`. -/
theorem cosetGraph_adj_zero_iff {C : LinearCode (ZMod 2) ι} {u : (ι → ZMod 2) ⧸ C} :
    (cosetGraph C).Adj 0 u ↔ cosetWeight C u = 1 := by
  rw [cosetGraph_adj_iff_add_one]
  constructor
  · rintro (⟨_, hw⟩ | ⟨h0, _⟩)
    · rw [LinearCode.cosetWeight_zero, zero_add] at hw
      exact hw
    · rw [cosetLE_zero_iff.mp h0] at *
      omega
  · intro hu
    exact Or.inl ⟨zero_cosetLE C u, by rw [hu, LinearCode.cosetWeight_zero]⟩

/-- Every coset `w` of weight `2` has at least two distinct children of weight `1`. -/
theorem exists_two_children_of_cosetWeight_eq_two {C : LinearCode (ZMod 2) ι}
    {w : (ι → ZMod 2) ⧸ C} (hw : cosetWeight C w = 2) :
    ∃ u₁ u₂ : (ι → ZMod 2) ⧸ C,
      u₁ ≠ u₂ ∧ cosetWeight C u₁ = 1 ∧ cosetWeight C u₂ = 1 ∧
        (cosetGraph C).Adj w u₁ ∧ (cosetGraph C).Adj w u₂ := by
  classical
  obtain ⟨x, hx⟩ := cosetLeaders_nonempty C w
  have hwx : hammingNorm x = 2 := (hammingNorm_eq_cosetWeight_of_mem_cosetLeaders hx).trans hw
  have hcard : (Finset.univ.filter fun i : ι ↦ x i ≠ 0).card = 2 := hwx
  obtain ⟨i, j, hij, hset⟩ := Finset.card_eq_two.mp hcard
  have hi : i ∈ Function.support x := by
    have : i ∈ Finset.univ.filter fun k : ι ↦ x k ≠ 0 := by rw [hset]; simp
    exact (Finset.mem_filter.mp this).2
  have hj : j ∈ Function.support x := by
    have : j ∈ Finset.univ.filter fun k : ι ↦ x k ≠ 0 := by rw [hset]; simp
    exact (Finset.mem_filter.mp this).2
  let y₁ : ι → ZMod 2 := x + Pi.single i 1
  let y₂ : ι → ZMod 2 := x + Pi.single j 1
  obtain ⟨hy₁_le, hwy₁⟩ := wordSupportLE_add_single_of_mem_support hi
  obtain ⟨hy₂_le, hwy₂⟩ := wordSupportLE_add_single_of_mem_support hj
  change hammingNorm y₁ + 1 = hammingNorm x at hwy₁
  change hammingNorm y₂ + 1 = hammingNorm x at hwy₂
  have hy₁_leader : C.IsCosetLeader y₁ := isCosetLeader_of_wordSupportLE hx.2 hy₁_le
  have hy₂_leader : C.IsCosetLeader y₂ := isCosetLeader_of_wordSupportLE hx.2 hy₂_le
  let u₁ : (ι → ZMod 2) ⧸ C := Submodule.Quotient.mk y₁
  let u₂ : (ι → ZMod 2) ⧸ C := Submodule.Quotient.mk y₂
  have hy₁_mem : y₁ ∈ cosetLeaders C u₁ := ⟨rfl, hy₁_leader⟩
  have hy₂_mem : y₂ ∈ cosetLeaders C u₂ := ⟨rfl, hy₂_leader⟩
  have hwu₁ : cosetWeight C u₁ = 1 := by
    have := hammingNorm_eq_cosetWeight_of_mem_cosetLeaders hy₁_mem
    omega
  have hwu₂ : cosetWeight C u₂ = 1 := by
    have := hammingNorm_eq_cosetWeight_of_mem_cosetLeaders hy₂_mem
    omega
  have hadj₁ : (cosetGraph C).Adj w u₁ := by
    rw [cosetGraph_adj_iff_add_one]
    exact Or.inr ⟨⟨y₁, hy₁_mem, x, hx, hy₁_le⟩, by omega⟩
  have hadj₂ : (cosetGraph C).Adj w u₂ := by
    rw [cosetGraph_adj_iff_add_one]
    exact Or.inr ⟨⟨y₂, hy₂_mem, x, hx, hy₂_le⟩, by omega⟩
  have hne : u₁ ≠ u₂ := by
    intro heq
    have hsub : y₂ - y₁ ∈ C := (quotient_mk_eq_iff_sub_mem C y₁ y₂).mp heq
    have hz_mk : (Submodule.Quotient.mk (y₁ + Pi.single j 1) : (ι → ZMod 2) ⧸ C) = w := by
      have h1 : (Submodule.Quotient.mk (y₁ + Pi.single j 1) : (ι → ZMod 2) ⧸ C) =
          Submodule.Quotient.mk (y₂ + Pi.single j 1) := by
        rw [Submodule.Quotient.eq]
        have : (y₁ + Pi.single j 1) - (y₂ + Pi.single j 1) = y₁ - y₂ := by abel
        rw [this]
        simpa [neg_sub] using C.neg_mem hsub
      have h2 : y₂ + Pi.single j 1 = x := by
        ext k
        simp only [y₂, Pi.add_apply]
        rw [add_assoc]
        have hself (a : ZMod 2) : a + a = 0 := by fin_cases a <;> rfl
        rw [hself, add_zero]
      rw [h1, h2, hx.1]
    have hj_y₁ : j ∈ Function.support y₁ := by
      simp only [y₁, Function.mem_support, Pi.add_apply, Pi.single_eq_of_ne hij.symm, add_zero]
      exact hj
    obtain ⟨_, hwz⟩ := wordSupportLE_add_single_of_mem_support hj_y₁
    have hle_w : cosetWeight C w ≤ hammingNorm (y₁ + Pi.single j 1) := by
      rw [← hz_mk]
      exact LinearCode.cosetWeight_mk_le C (y₁ + Pi.single j 1)
    omega
  exact ⟨u₁, u₂, hne, hwu₁, hwu₂, hadj₁, hadj₂⟩

/-- If `2 ≤ coveringRadius C`, then `C` has at least one coset of weight `2`. -/
theorem exists_cosetWeight_eq_two_of_two_le_coveringRadius {C : LinearCode (ZMod 2) ι}
    (hρ : 2 ≤ coveringRadius (C : Set (ι → ZMod 2))) :
    ∃ w : (ι → ZMod 2) ⧸ C, cosetWeight C w = 2 := by
  obtain ⟨u, hu⟩ := exists_cosetWeight_eq_coveringRadius C
  have h2u : 2 ≤ cosetWeight C u := hu.symm ▸ hρ
  have h0u : cosetLT C 0 u := ⟨zero_cosetLE C u, fun heq ↦ by
    have : cosetWeight C 0 = cosetWeight C u := congrArg (cosetWeight C) heq
    rw [LinearCode.cosetWeight_zero] at this
    omega⟩
  obtain ⟨w₁, hw₁_child, hw₁_u⟩ := exists_isChild_of_cosetLT h0u
  have hw₁_pos : cosetWeight C 0 < cosetWeight C w₁ := cosetWeight_lt_of_cosetLT hw₁_child.1
  have hw₁_eq : cosetWeight C w₁ = 1 := by
    have := hw₁_child.2
    rw [LinearCode.cosetWeight_zero] at hw₁_pos this
    omega
  have hw₁_lt_u : cosetLT C w₁ u := ⟨hw₁_u, fun heq ↦ by
    have : cosetWeight C w₁ = cosetWeight C u := congrArg (cosetWeight C) heq
    omega⟩
  obtain ⟨w₂, hw₂_child, _⟩ := exists_isChild_of_cosetLT hw₁_lt_u
  have hw₂_gt : cosetWeight C w₁ < cosetWeight C w₂ := cosetWeight_lt_of_cosetLT hw₂_child.1
  have hw₂_eq : cosetWeight C w₂ = 2 := by
    have := hw₂_child.2
    omega
  exact ⟨w₂, hw₂_eq⟩

/-- The coset Hasse graph `cosetGraph C` equals the star graph `SimpleGraph.starGraph 0` centered
at the zero coset `0` if and only if `coveringRadius C ≤ 1`. -/
theorem cosetGraph_eq_starGraph_iff_coveringRadius_le_one (C : LinearCode (ZMod 2) ι) :
    cosetGraph C = SimpleGraph.starGraph (0 : (ι → ZMod 2) ⧸ C) ↔
      coveringRadius (C : Set (ι → ZMod 2)) ≤ 1 := by
  constructor
  · intro h
    by_contra hgt
    push Not at hgt
    obtain ⟨w, hw⟩ := exists_cosetWeight_eq_two_of_two_le_coveringRadius hgt
    have hne : w ≠ 0 := by
      intro h0
      rw [h0, LinearCode.cosetWeight_zero] at hw
      omega
    have hadj : (cosetGraph C).Adj 0 w := by
      rw [h, SimpleGraph.starGraph_adj]
      exact ⟨hne.symm, Or.inl rfl⟩
    have hw1 : cosetWeight C w = 1 := cosetGraph_adj_zero_iff.mp hadj
    omega
  · intro hle
    ext u v
    rw [SimpleGraph.starGraph_adj]
    have hu_le : cosetWeight C u ≤ 1 := (cosetWeight_le_coveringRadius C u).trans hle
    have hv_le : cosetWeight C v ≤ 1 := (cosetWeight_le_coveringRadius C v).trans hle
    constructor
    · intro hadj
      refine ⟨hadj.ne, ?_⟩
      rcases cosetGraph_adj_iff_add_one.mp hadj with ⟨_, hw⟩ | ⟨_, hw⟩
      · left
        exact cosetWeight_eq_zero_iff.mp (by omega)
      · right
        exact cosetWeight_eq_zero_iff.mp (by omega)
    · rintro ⟨hne, rfl | rfl⟩
      · rw [cosetGraph_adj_zero_iff]
        have hv0 : cosetWeight C v ≠ 0 := mt cosetWeight_eq_zero_iff.mp hne.symm
        omega
      · rw [SimpleGraph.adj_comm, cosetGraph_adj_zero_iff]
        have hu0 : cosetWeight C u ≠ 0 := mt cosetWeight_eq_zero_iff.mp hne
        omega

/-- The coset Hasse graph `cosetGraph C` is isomorphic to `SimpleGraph.starGraph 0` if and only if
`coveringRadius C ≤ 1`. -/
theorem nonempty_cosetGraph_iso_starGraph_iff_coveringRadius_le_one
    (C : LinearCode (ZMod 2) ι) :
    Nonempty (cosetGraph C ≃g SimpleGraph.starGraph (0 : (ι → ZMod 2) ⧸ C)) ↔
      coveringRadius (C : Set (ι → ZMod 2)) ≤ 1 := by
  constructor
  · rintro ⟨φ⟩
    by_contra hgt
    push Not at hgt
    obtain ⟨w, hw⟩ := exists_cosetWeight_eq_two_of_two_le_coveringRadius hgt
    obtain ⟨u₁, u₂, hu12, hwu₁, hwu₂, hadj_w1, hadj_w2⟩ :=
      exists_two_children_of_cosetWeight_eq_two hw
    have hadj_01 : (cosetGraph C).Adj 0 u₁ := cosetGraph_adj_zero_iff.mpr hwu₁
    have hadj_02 : (cosetGraph C).Adj 0 u₂ := cosetGraph_adj_zero_iff.mpr hwu₂
    have hw0 : w ≠ 0 := by
      intro h0
      rw [h0, LinearCode.cosetWeight_zero] at hw
      omega
    have h_01 : (SimpleGraph.starGraph (0 : (ι → ZMod 2) ⧸ C)).Adj (φ 0) (φ u₁) :=
      φ.map_rel_iff.mpr hadj_01
    have h_02 : (SimpleGraph.starGraph (0 : (ι → ZMod 2) ⧸ C)).Adj (φ 0) (φ u₂) :=
      φ.map_rel_iff.mpr hadj_02
    have h_w1 : (SimpleGraph.starGraph (0 : (ι → ZMod 2) ⧸ C)).Adj (φ w) (φ u₁) :=
      φ.map_rel_iff.mpr hadj_w1
    have h_w2 : (SimpleGraph.starGraph (0 : (ι → ZMod 2) ⧸ C)).Adj (φ w) (φ u₂) :=
      φ.map_rel_iff.mpr hadj_w2
    rw [SimpleGraph.starGraph_adj] at h_01 h_02 h_w1 h_w2
    have hφ0 : φ 0 = 0 := by
      by_contra hne0
      have h1 : φ u₁ = 0 := h_01.2.resolve_left hne0
      have h2 : φ u₂ = 0 := h_02.2.resolve_left hne0
      exact hu12 (φ.injective (h1.trans h2.symm))
    have hφw : φ w = 0 := by
      by_contra hnew
      have h1 : φ u₁ = 0 := h_w1.2.resolve_left hnew
      have h2 : φ u₂ = 0 := h_w2.2.resolve_left hnew
      exact hu12 (φ.injective (h1.trans h2.symm))
    exact hw0 (φ.injective (hφw.trans hφ0.symm))
  · intro hle
    rw [(cosetGraph_eq_starGraph_iff_coveringRadius_le_one C).mpr hle]
    exact ⟨SimpleGraph.Iso.refl⟩

/-- For a binary linear code `C`, `coveringRadius C = 0` if and only if `C = ⊤`. -/
theorem coveringRadius_eq_zero_iff_eq_top (C : LinearCode (ZMod 2) ι) :
    coveringRadius (C : Set (ι → ZMod 2)) = 0 ↔ C = ⊤ := by
  constructor
  · intro h0
    rw [Submodule.eq_top_iff']
    intro x
    have hle : cosetWeight C (Submodule.Quotient.mk x) ≤ 0 :=
      h0 ▸ cosetWeight_le_coveringRadius C (Submodule.Quotient.mk x)
    have hmk0 : (Submodule.Quotient.mk x : (ι → ZMod 2) ⧸ C) = 0 :=
      cosetWeight_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hle)
    rw [← Submodule.Quotient.mk_zero C, Submodule.Quotient.eq, sub_zero] at hmk0
    exact hmk0
  · rintro rfl
    apply Nat.eq_zero_of_le_zero
    obtain ⟨u, hu⟩ := exists_cosetWeight_eq_coveringRadius (⊤ : LinearCode (ZMod 2) ι)
    rw [← hu]
    have hu0 : u = 0 := Subsingleton.elim u 0
    rw [hu0, LinearCode.cosetWeight_zero]

/-- **Theorem 3.5**: For a proper binary linear code `C ≠ ⊤`, `cosetGraph C` is isomorphic to the
star graph `SimpleGraph.starGraph 0` on `(ι → ZMod 2) ⧸ C` if and only if
`coveringRadius C = 1`. -/
theorem nonempty_cosetGraph_iso_starGraph_iff_coveringRadius_eq_one
    {C : LinearCode (ZMod 2) ι} (hC : C ≠ ⊤) :
    Nonempty (cosetGraph C ≃g SimpleGraph.starGraph (0 : (ι → ZMod 2) ⧸ C)) ↔
      coveringRadius (C : Set (ι → ZMod 2)) = 1 := by
  rw [nonempty_cosetGraph_iso_starGraph_iff_coveringRadius_le_one]
  have hne0 : coveringRadius (C : Set (ι → ZMod 2)) ≠ 0 :=
    mt (coveringRadius_eq_zero_iff_eq_top C).mp hC
  omega

/-- **Theorem 3.5 (complete bipartite star $S_{2^{n-k}-1} = K_{1, 2^{n-k}-1}$ form)**: For a
proper binary linear code `C ≠ ⊤`, `cosetGraph C` is isomorphic to
`completeBipartiteGraph Unit (Fin (2 ^ (Fintype.card ι - Module.finrank (ZMod 2) C) - 1))`
if and only if `coveringRadius C = 1`. -/
theorem nonempty_cosetGraph_iso_completeBipartiteGraph_iff_coveringRadius_eq_one
    {C : LinearCode (ZMod 2) ι} (hC : C ≠ ⊤) :
    Nonempty (cosetGraph C ≃g
      completeBipartiteGraph Unit
        (Fin (2 ^ (Fintype.card ι - Module.finrank (ZMod 2) C) - 1))) ↔
      coveringRadius (C : Set (ι → ZMod 2)) = 1 := by
  classical
  have hpos : 0 < 2 ^ (Fintype.card ι - Module.finrank (ZMod 2) C) := pow_pos two_pos _
  have hcard : Fintype.card ((ι → ZMod 2) ⧸ C) =
      Fintype.card (Unit ⊕ Fin (2 ^ (Fintype.card ι - Module.finrank (ZMod 2) C) - 1)) := by
    rw [← Nat.card_eq_fintype_card, natCard_cosets, Fintype.card_sum, Fintype.card_unit,
      Fintype.card_fin]
    omega
  let e₀ : ((ι → ZMod 2) ⧸ C) ≃
      Unit ⊕ Fin (2 ^ (Fintype.card ι - Module.finrank (ZMod 2) C) - 1) :=
    Fintype.equivOfCardEq hcard
  let eVert : ((ι → ZMod 2) ⧸ C) ≃
      Unit ⊕ Fin (2 ^ (Fintype.card ι - Module.finrank (ZMod 2) C) - 1) :=
    e₀.trans (Equiv.swap (e₀ 0) (Sum.inl ()))
  have he0 : eVert 0 = Sum.inl () := by
    dsimp [eVert]
    exact Equiv.swap_apply_left (e₀ 0) (Sum.inl ())
  let starIso : SimpleGraph.starGraph (0 : (ι → ZMod 2) ⧸ C) ≃g
      completeBipartiteGraph Unit
        (Fin (2 ^ (Fintype.card ι - Module.finrank (ZMod 2) C) - 1)) :=
    { toEquiv := eVert
      map_rel_iff' := fun {u v} ↦ by
        rw [← SimpleGraph.starGraph_inl_unitMk, SimpleGraph.starGraph_adj,
          SimpleGraph.starGraph_adj, ← he0, eVert.injective.ne_iff, eVert.injective.eq_iff,
          eVert.injective.eq_iff] }
  rw [← nonempty_cosetGraph_iso_starGraph_iff_coveringRadius_eq_one hC]
  exact ⟨fun ⟨ψ⟩ ↦ ⟨starIso.symm.comp ψ⟩, fun ⟨φ⟩ ↦ ⟨starIso.comp φ⟩⟩

/-- **Disproof of the literal off-by-one star index in Theorem 3.5 (`Graph_Codes_Final.tex:429`)**:
Because `cosetGraph C` has $2^{n-k}$ vertices whereas $S_{2^{n-k}} = K_{1, 2^{n-k}}$ has
$2^{n-k} + 1$ vertices, `cosetGraph C` is never isomorphic to
`completeBipartiteGraph Unit (Fin (2 ^ (Fintype.card ι - Module.finrank (ZMod 2) C)))`. -/
theorem not_nonempty_cosetGraph_iso_completeBipartiteGraph_pow (C : LinearCode (ZMod 2) ι) :
    ¬ Nonempty (cosetGraph C ≃g
      completeBipartiteGraph Unit
        (Fin (2 ^ (Fintype.card ι - Module.finrank (ZMod 2) C)))) := by
  rintro ⟨φ⟩
  have hcard : Nat.card ((ι → ZMod 2) ⧸ C) =
      Nat.card (Unit ⊕ Fin (2 ^ (Fintype.card ι - Module.finrank (ZMod 2) C))) :=
    Nat.card_congr φ.toEquiv
  rw [natCard_cosets, Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_unit,
    Fintype.card_fin] at hcard
  omega

end StarGraph

end Papers.arxiv_2205_10574
