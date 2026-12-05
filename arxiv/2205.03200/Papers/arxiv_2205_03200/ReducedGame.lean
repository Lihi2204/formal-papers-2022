module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmet Batal, Neslihan Gügümcü, "K-color
   region select game", arXiv:2205.03200 (v1), https://arxiv.org/abs/2205.03200. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Data.Nat.Factorization.Basic
public import Papers.arxiv_2205_03200.Solvability
public import TauCeti.KnotTheory.BraidWord.PDCode

import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.Units
import Mathlib.Tactic.FinCases
import TauCeti.Data.ZMod.Units
import TauCeti.KnotTheory.BraidWord.Components

/-!
# Section 4.0: The $k$-Color Region Select Game on Reduced Knot Diagrams

This module formalizes the first part of Section 4 (, lines 534–599) of
Ahmet Batal and Neslihan Gügümcü, *K-color region select game* (`arXiv:2205.03200v1`), under
standard Lean axioms, together with negative and sharpness benchmarks on the $4$-crossing
figure-eight knot diagram $4_1$.

## Main declarations

* `checkerboardNullPattern`, `isNullPattern_checkerboardNullPattern`,
  `checkerboardNullPatternEquiv`: the four checkerboard push patterns $\boldsymbol{\ell}_0,
  \boldsymbol{\ell}_1, \boldsymbol{\ell}_2, \boldsymbol{\ell}_3$ over $\mathbb{Z}_2$ and their
  bijection with $\mathrm{Ker}_2(M)$ on any reduced knot diagram.
* `eq_zero_of_isNullPattern_zmod2_shaded_unshaded`,
  `card_unpushedNullPatterns_zmod2_mixed`, `card_unpushedNullPatterns_zmod2_shaded`,
  `card_unpushedNullPatterns_zmod2_unshaded`: exact unpushed null-pattern counts over
  $\mathbb{Z}_2$.
* `existsUnique_solvingPattern_zmod2_shaded_unshaded`,
  `card_solvableWithoutPushing_zmod2_mixed`, `card_solvableWithoutPushing_zmod2_shaded`,
  `card_solvableWithoutPushing_zmod2_unshaded`: unique solvability avoiding one shaded and one
  unshaded region and unpushed solvable configuration counts over $\mathbb{Z}_2$.
* `PlanarLinkDiagram.regionDist`, `PlanarLinkDiagram.even_regionDist_of_shaded_eq`,
  `PlanarLinkDiagram.odd_regionDist_of_shaded_ne`, `exists_int_nullPattern_eq_add_two_mul`:
  dual-graph region distance $d(r_1, r_2)$, checkerboard parity, and the $2 i s$ difference bound
  between equally shaded regions.
* `smallestOddPrimeFactor`, `eq_zero_of_isNullPattern_two_pow`,
  `eq_zero_of_isNullPattern_lt_smallestOddPrimeFactor`,
  `existsUnique_solvingPattern_two_pow_shaded_unshaded`,
  `existsUnique_solvingPattern_lt_smallestOddPrimeFactor`: unique solvability avoiding a shaded
  and an unshaded region for $k = 2^m$ and for general finite $k$ when $d(r_1, r_2) < p$.
* `figureEightPlanarDiagram`, `not_isAlternatingSignDiagram_figureEightPlanarDiagram`,
  `figureEightShading`, `figureEightSharpNullPattern`,
  `exists_sharpness_smallestOddPrimeFactor_figureEight`: canonical $4$-crossing diagram of $4_1$,
  proof that it is not an alternating sign diagram, and sharpness of $d(r_1, r_2) < p$ at
  $k = p = 3$ with $d(r_1, r_2) = 3$.

## Source correspondence

* Section 4 (, lines 534–599):
  * Definition (lines 538–542): `PlanarLinkDiagram.IsCheckerboardShading`,
    `PlanarLinkDiagram.exists_isCheckerboardShading` (in `AlternatingSign.lean`), together with
    `PlanarLinkDiagram.IsCheckerboardShading.eq_or_eq_flip`.
  * Theorem 4.1 (, lines 544–554): `checkerboardNullPattern`,
    `checkerboardNullPatternEquiv`, `card_unpushedNullPatterns_zmod2_mixed`,
    `card_unpushedNullPatterns_zmod2_shaded`, `card_unpushedNullPatterns_zmod2_unshaded`,
    `existsUnique_solvingPattern_zmod2_shaded_unshaded`,
    `card_solvableWithoutPushing_zmod2_mixed`, `card_solvableWithoutPushing_zmod2_shaded`,
    `card_solvableWithoutPushing_zmod2_unshaded`.
  * Definition (lines 556–558): `PlanarLinkDiagram.regionDist`.
  * Lemma 4.2 (, lines 560–568): `exists_int_nullPattern_eq_add_two_mul`.
  * Theorem 4.3 (, lines 571–591): `smallestOddPrimeFactor`,
    `smallestOddPrimeFactor_two_pow`,
    `not_exists_eq_two_pow_of_regionDist_lt_smallestOddPrimeFactor`,
    `eq_zero_of_isNullPattern_two_pow`, `eq_zero_of_isNullPattern_lt_smallestOddPrimeFactor`,
    `existsUnique_solvingPattern_two_pow_shaded_unshaded`,
    `existsUnique_solvingPattern_lt_smallestOddPrimeFactor`,
    `existsUnique_solvingPattern_two_pow_or_lt_smallestOddPrimeFactor`.
  * Sharpness and negative benchmark on $4_1$: `figureEightPlanarDiagram`,
    `not_isAlternatingSignDiagram_figureEightPlanarDiagram`,
    `exists_sharpness_smallestOddPrimeFactor_figureEight`.

## Formalization Notes

None for Section 4 (lines 534–599).
-/

public section

namespace Papers.arxiv_2205_03200

open Equiv Equiv.Perm Finset Matrix TauCeti

/-! ### Checkerboard shading uniqueness and region existence on knot diagrams -/

section CheckerboardPreliminaries

private theorem walk_shaded_parity {n : ℕ} {L : PlanarLinkDiagram n}
    {shaded : L.Region → Bool} (hSh : L.IsCheckerboardShading shaded)
    {r₁ r₂ : L.Region} (w : L.dualGraph.Walk r₁ r₂) :
    shaded r₂ = Bool.xor (decide (w.length % 2 = 1)) (shaded r₁) := by
  induction w with
  | nil => simp
  | @cons u v z hadj p ih =>
    have huv : shaded v = !shaded u := hSh.eq_not_of_adj (L.dualGraph_adj.mp hadj)
    have hmod : decide ((p.length + 1) % 2 = 1) = !decide (p.length % 2 = 1) := by
      rcases Nat.mod_two_eq_zero_or_one p.length with h | h <;> simp [Nat.add_mod, h]
    rw [ih, huv, SimpleGraph.Walk.length_cons, hmod]
    cases decide (p.length % 2 = 1) <;> cases shaded u <;> rfl

/-- Any two checkerboard shadings on a planar link diagram either agree everywhere or are
pointwise Boolean negations of one another, under standard Lean axioms. -/
theorem PlanarLinkDiagram.IsCheckerboardShading.eq_or_eq_flip {n : ℕ}
    {L : PlanarLinkDiagram n} {sh₁ sh₂ : L.Region → Bool}
    (h₁ : L.IsCheckerboardShading sh₁) (h₂ : L.IsCheckerboardShading sh₂) :
    sh₂ = sh₁ ∨ sh₂ = fun r ↦ !sh₁ r := by
  obtain ⟨r₀⟩ := L.nonempty_region
  by_cases h0 : sh₂ r₀ = sh₁ r₀
  · left; ext r; obtain ⟨w⟩ := L.dualGraph_connected r₀ r
    rw [walk_shaded_parity h₂ w, walk_shaded_parity h₁ w, h0]
  · right; ext r; obtain ⟨w⟩ := L.dualGraph_connected r₀ r
    have h0' : sh₂ r₀ = !sh₁ r₀ := by cases hs1 : sh₁ r₀ <;> cases hs2 : sh₂ r₀ <;> simp_all
    rw [walk_shaded_parity h₂ w, walk_shaded_parity h₁ w, h0']
    cases decide (w.length % 2 = 1) <;> cases sh₁ r₀ <;> rfl

/-- Every knot diagram equipped with a checkerboard shading has a pair of adjacent regions one of
which is shaded and the other unshaded, under standard Lean axioms. -/
theorem exists_regionAdj_shaded_unshaded {n : ℕ} {L : PlanarLinkDiagram n}
    {shaded : L.Region → Bool} (hKnot : L.IsKnotDiagram)
    (hSh : L.IsCheckerboardShading shaded) :
    ∃ r₁ r₂ : L.Region, L.RegionAdj r₁ r₂ ∧ shaded r₁ = true ∧ shaded r₂ = false := by
  have hex : ∃ a b : L.Region, L.RegionAdj a b := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have hc0 : L.code.crossinglessComponentCount = 1 := by
        simpa [PlanarLinkDiagram.isKnotDiagram_iff, PDCode.componentCount_eq] using hKnot
      let l₀ : Fin L.code.crossinglessComponentCount := ⟨0, by omega⟩
      exact ⟨L.regionOfLocal (.inr (l₀, false)), L.regionOfLocal (.inr (l₀, true)),
        .inr l₀, L.edgeRegions_inr l₀⟩
    · exact ⟨L.cornerRegion ⟨0, hn⟩ 0, L.cornerRegion ⟨0, hn⟩ 1,
        L.regionAdj_cornerRegion_succ ⟨0, hn⟩ 0⟩
  obtain ⟨a, b, hadj⟩ := hex
  have hb : shaded b = !shaded a := hSh.eq_not_of_adj hadj
  cases ha : shaded a <;> rw [ha] at hb
  · exact ⟨b, a, L.regionAdj_symm hadj, hb, ha⟩
  · exact ⟨a, b, hadj, ha, hb⟩

/-- Every knot diagram with a checkerboard shading has at least one shaded region. -/
theorem exists_shaded_eq_true_of_isKnotDiagram {n : ℕ} {L : PlanarLinkDiagram n}
    {shaded : L.Region → Bool} (hKnot : L.IsKnotDiagram)
    (hSh : L.IsCheckerboardShading shaded) : ∃ r : L.Region, shaded r = true := by
  obtain ⟨r₁, _, _, hr₁, _⟩ := exists_regionAdj_shaded_unshaded hKnot hSh; exact ⟨r₁, hr₁⟩

/-- Every knot diagram with a checkerboard shading has at least one unshaded region. -/
theorem exists_shaded_eq_false_of_isKnotDiagram {n : ℕ} {L : PlanarLinkDiagram n}
    {shaded : L.Region → Bool} (hKnot : L.IsKnotDiagram)
    (hSh : L.IsCheckerboardShading shaded) : ∃ r : L.Region, shaded r = false := by
  obtain ⟨_, r₂, _, _, hr₂⟩ := exists_regionAdj_shaded_unshaded hKnot hSh; exact ⟨r₂, hr₂⟩

/-- On an `n`-crossing knot diagram with a checkerboard shading, any finite set of shaded regions
has cardinality at most `n + 1`. -/
theorem card_le_add_one_of_forall_shaded {n : ℕ} {L : PlanarLinkDiagram n}
    {shaded : L.Region → Bool} (hKnot : L.IsKnotDiagram)
    (hSh : L.IsCheckerboardShading shaded) {S : Finset L.Region}
    (hS : ∀ r ∈ S, shaded r = true) : S.card ≤ n + 1 := by
  obtain ⟨r₂, hr₂⟩ := exists_shaded_eq_false_of_isKnotDiagram hKnot hSh
  have hnot : r₂ ∉ S := fun hm ↦ Bool.noConfusion (hr₂.symm.trans (hS r₂ hm))
  have hle := Finset.card_le_card (s := S) (t := Finset.univ.erase r₂) fun r hr ↦
    Finset.mem_erase.mpr ⟨fun heq ↦ hnot (heq ▸ hr), Finset.mem_univ r⟩
  rw [Finset.card_erase_of_mem (Finset.mem_univ r₂), Finset.card_univ,
    L.card_region_of_isKnotDiagram hKnot] at hle; omega

/-- On an `n`-crossing knot diagram with a checkerboard shading, any finite set of unshaded
regions has cardinality at most `n + 1`. -/
theorem card_le_add_one_of_forall_unshaded {n : ℕ} {L : PlanarLinkDiagram n}
    {shaded : L.Region → Bool} (hKnot : L.IsKnotDiagram)
    (hSh : L.IsCheckerboardShading shaded) {S : Finset L.Region}
    (hS : ∀ r ∈ S, shaded r = false) : S.card ≤ n + 1 :=
  card_le_add_one_of_forall_shaded hKnot hSh.flip fun r hr ↦ by simp [hS r hr]

end CheckerboardPreliminaries

/-! ### Checkerboard null patterns and the $2$-color game on reduced knot diagrams -/

section TwoColorReducedGame

/-- For a region shading `shaded : L.Region → Bool` and Boolean flags `b₁ b₂ : Bool`, the push
pattern over `GameRing 2` (`ZMod 2`) pushing shaded regions when `b₁ = true` and unshaded regions
when `b₂ = true`. -/
def checkerboardNullPattern {n : ℕ} {L : PlanarLinkDiagram n}
    (shaded : L.Region → Bool) (b₁ b₂ : Bool) : PushPattern L 2 :=
  fun r ↦ if shaded r then (if b₁ then 1 else 0) else (if b₂ then 1 else 0)

/-- Defining equation for `checkerboardNullPattern`. -/
theorem checkerboardNullPattern_def {n : ℕ} {L : PlanarLinkDiagram n}
    (shaded : L.Region → Bool) (b₁ b₂ : Bool) :
    checkerboardNullPattern shaded b₁ b₂ =
      fun r ↦ if shaded r then (if b₁ then 1 else 0) else (if b₂ then 1 else 0) := by rfl

/-- Pointwise evaluation of `checkerboardNullPattern`. -/
@[simp] theorem checkerboardNullPattern_apply {n : ℕ} {L : PlanarLinkDiagram n}
    (shaded : L.Region → Bool) (b₁ b₂ : Bool) (r : L.Region) :
    checkerboardNullPattern shaded b₁ b₂ r =
      if shaded r then (if b₁ then 1 else 0) else (if b₂ then 1 else 0) := by rfl

/-- Evaluation of `checkerboardNullPattern` on a shaded region. -/
theorem checkerboardNullPattern_of_shaded {n : ℕ} {L : PlanarLinkDiagram n}
    {shaded : L.Region → Bool} (b₁ b₂ : Bool) {r : L.Region} (hr : shaded r = true) :
    checkerboardNullPattern shaded b₁ b₂ r = if b₁ then 1 else 0 := by simp [hr]

/-- Evaluation of `checkerboardNullPattern` on an unshaded region. -/
theorem checkerboardNullPattern_of_unshaded {n : ℕ} {L : PlanarLinkDiagram n}
    {shaded : L.Region → Bool} (b₁ b₂ : Bool) {r : L.Region} (hr : shaded r = false) :
    checkerboardNullPattern shaded b₁ b₂ r = if b₂ then 1 else 0 := by simp [hr]

/-- When both flags are `false`, `checkerboardNullPattern` is the zero push pattern. -/
@[simp] theorem checkerboardNullPattern_false_false {n : ℕ} {L : PlanarLinkDiagram n}
    (shaded : L.Region → Bool) : checkerboardNullPattern shaded false false = 0 := by ext r; simp

private theorem zmod2_add_self_gameRing (x : GameRing 2) : x + x = 0 := by
  fin_cases x <;> decide

private theorem mulVec_gameMatrix_irreducible {n : ℕ} {L : PlanarLinkDiagram n} {k : ℕ∞}
    (G : GameVersion L k) (p : PushPattern L k) {v : Fin n} (hv : L.IsIrreducibleCrossing v) :
    ∃ a : GameRing k, (gameMatrix G *ᵥ p) v = a * ∑ s : Fin 4, p (L.cornerRegion v s) := by
  obtain ⟨a, _, _, hinc⟩ := G.irreducible_spec v hv
  refine ⟨a, ?_⟩
  rw [← Finset.sum_image (f := p) (s := Finset.univ)
      (fun _ _ _ _ h ↦ L.injective_cornerRegion_of_isIrreducibleCrossing hv h),
    ← L.vertexIncidentRegions_eq_image_cornerRegion]
  simp only [Matrix.mulVec, dotProduct, gameMatrix_apply, Finset.mul_sum]
  rw [← Finset.sum_subset (Finset.subset_univ (L.vertexIncidentRegions v))]
  · exact Finset.sum_congr rfl fun r hr ↦ by rw [hinc r (L.mem_vertexIncidentRegions.mp hr)]
  · intro r _ hr; rw [G.zero_of_not_incident v r (mt L.mem_vertexIncidentRegions.mpr hr), zero_mul]

/-- On any reduced planar link diagram with checkerboard shading `shaded`, each of the four push
patterns `checkerboardNullPattern shaded b₁ b₂` is a null pattern of any $2$-color game matrix
under standard Lean axioms. -/
theorem isNullPattern_checkerboardNullPattern {n : ℕ} {L : PlanarLinkDiagram n}
    {shaded : L.Region → Bool} (hRed : L.IsReduced) (hSh : L.IsCheckerboardShading shaded)
    (G : GameVersion L 2) (b₁ b₂ : Bool) :
    IsNullPattern (gameMatrix G) (checkerboardNullPattern shaded b₁ b₂) := by
  rw [isNullPattern_iff]; ext v
  let p := checkerboardNullPattern shaded b₁ b₂
  obtain ⟨a, ha⟩ := mulVec_gameMatrix_irreducible G p (L.isReduced_iff.mp hRed v)
  change (gameMatrix G *ᵥ p) v = 0
  have h02 : shaded (L.cornerRegion v 2) = shaded (L.cornerRegion v 0) :=
    hSh.cornerRegion_add_two v 0
  have h13 : shaded (L.cornerRegion v 3) = shaded (L.cornerRegion v 1) :=
    hSh.cornerRegion_add_two v 1
  have hp2 : p (L.cornerRegion v 2) = p (L.cornerRegion v 0) := by simp [p, h02]
  have hp3 : p (L.cornerRegion v 3) = p (L.cornerRegion v 1) := by simp [p, h13]
  rw [ha, Fin.sum_univ_four, hp2, hp3, show p (L.cornerRegion v 0) + p (L.cornerRegion v 1) +
      p (L.cornerRegion v 0) + p (L.cornerRegion v 1) =
      (p (L.cornerRegion v 0) + p (L.cornerRegion v 0)) +
      (p (L.cornerRegion v 1) + p (L.cornerRegion v 1)) by abel,
    zmod2_add_self_gameRing, zmod2_add_self_gameRing, add_zero, mul_zero]

/-- On a knot diagram with checkerboard shading `shaded`, the four patterns
`checkerboardNullPattern shaded b₁ b₂` are pairwise distinct. -/
theorem checkerboardNullPattern_injective {n : ℕ} {L : PlanarLinkDiagram n}
    {shaded : L.Region → Bool} (hKnot : L.IsKnotDiagram)
    (hSh : L.IsCheckerboardShading shaded) :
    Function.Injective (fun p : Bool × Bool ↦ checkerboardNullPattern shaded p.1 p.2) := by
  obtain ⟨r₁, r₂, _, hr₁, hr₂⟩ := exists_regionAdj_shaded_unshaded hKnot hSh
  rintro ⟨b₁, b₂⟩ ⟨b₁', b₂'⟩ heq
  have h1 : checkerboardNullPattern shaded b₁ b₂ r₁ =
      checkerboardNullPattern shaded b₁' b₂' r₁ := congrFun heq r₁
  have h2 : checkerboardNullPattern shaded b₁ b₂ r₂ =
      checkerboardNullPattern shaded b₁' b₂' r₂ := congrFun heq r₂
  rw [checkerboardNullPattern_of_shaded _ _ hr₁, checkerboardNullPattern_of_shaded _ _ hr₁] at h1
  rw [checkerboardNullPattern_of_unshaded _ _ hr₂,
    checkerboardNullPattern_of_unshaded _ _ hr₂] at h2
  refine Prod.ext ?_ ?_
  · cases b₁ <;> cases b₁' <;> first | rfl | exact absurd (congrArg ZMod.val h1) (by decide)
  · cases b₂ <;> cases b₂' <;> first | rfl | exact absurd (congrArg ZMod.val h2) (by decide)

/-- Canonical bijection between `Bool × Bool` and the subtype of null patterns of any $2$-color
game matrix on a reduced knot diagram, under standard Lean axioms. -/
noncomputable def checkerboardNullPatternEquiv {n : ℕ} {L : PlanarLinkDiagram n}
    {shaded : L.Region → Bool} (hKnot : L.IsKnotDiagram) (hRed : L.IsReduced)
    (hSh : L.IsCheckerboardShading shaded) (G : GameVersion L 2) :
    (Bool × Bool) ≃ {ℓ : PushPattern L 2 // IsNullPattern (gameMatrix G) ℓ} := by
  let f : Bool × Bool → {ℓ : PushPattern L 2 // IsNullPattern (gameMatrix G) ℓ} :=
    fun p ↦ ⟨checkerboardNullPattern shaded p.1 p.2,
      isNullPattern_checkerboardNullPattern hRed hSh G p.1 p.2⟩
  have hinj : Function.Injective f := fun _ _ h ↦
    checkerboardNullPattern_injective hKnot hSh (congrArg Subtype.val h)
  have hcard_ker : Nat.card {ℓ : PushPattern L 2 // IsNullPattern (gameMatrix G) ℓ} = 4 := by
    rw [Nat.card_congr (Equiv.subtypeEquivRight fun ℓ ↦ by rw [isNullPattern_def]),
      card_ker_gameMatrix_of_isKnotDiagram (by decide : 2 ≤ 2) hKnot G]; rfl
  have hcard_dom : Nat.card (Bool × Bool) = 4 := by simp
  exact Equiv.ofBijective f (hinj.bijective_of_nat_card_le (by omega))

/-- Applying `checkerboardNullPatternEquiv` returns `checkerboardNullPattern shaded p.1 p.2`. -/
@[simp] theorem checkerboardNullPatternEquiv_apply {n : ℕ} {L : PlanarLinkDiagram n}
    {shaded : L.Region → Bool} (hKnot : L.IsKnotDiagram) (hRed : L.IsReduced)
    (hSh : L.IsCheckerboardShading shaded) (G : GameVersion L 2) (p : Bool × Bool) :
    (checkerboardNullPatternEquiv hKnot hRed hSh G p).1 =
      checkerboardNullPattern shaded p.1 p.2 := by rfl

/-- Every null pattern of any $2$-color game matrix on a reduced knot diagram is one of the four
checkerboard patterns `checkerboardNullPattern shaded b₁ b₂`, under standard Lean axioms. -/
theorem eq_checkerboardNullPattern_of_isNullPattern {n : ℕ} {L : PlanarLinkDiagram n}
    {shaded : L.Region → Bool} (hKnot : L.IsKnotDiagram) (hRed : L.IsReduced)
    (hSh : L.IsCheckerboardShading shaded) (G : GameVersion L 2)
    {ℓ : PushPattern L 2} (hℓ : IsNullPattern (gameMatrix G) ℓ) :
    ∃ b₁ b₂ : Bool, ℓ = checkerboardNullPattern shaded b₁ b₂ := by
  obtain ⟨⟨b₁, b₂⟩, hp⟩ := (checkerboardNullPatternEquiv hKnot hRed hSh G).surjective ⟨ℓ, hℓ⟩
  exact ⟨b₁, b₂, (congrArg Subtype.val hp).symm⟩

/-- On a reduced knot diagram over $\mathbb{Z}_2$, the only null pattern vanishing on at least one
shaded region and at least one unshaded region is `0`, under standard Lean axioms. -/
theorem eq_zero_of_isNullPattern_zmod2_shaded_unshaded {n : ℕ} {L : PlanarLinkDiagram n}
    {shaded : L.Region → Bool} (hKnot : L.IsKnotDiagram) (hRed : L.IsReduced)
    (hSh : L.IsCheckerboardShading shaded) (G : GameVersion L 2)
    {ℓ : PushPattern L 2} (hℓ : IsNullPattern (gameMatrix G) ℓ)
    {r₁ r₂ : L.Region} (hr₁ : shaded r₁ = true) (hr₂ : shaded r₂ = false)
    (h0₁ : ℓ r₁ = 0) (h0₂ : ℓ r₂ = 0) : ℓ = 0 := by
  obtain ⟨b₁, b₂, rfl⟩ := eq_checkerboardNullPattern_of_isNullPattern hKnot hRed hSh G hℓ
  rw [checkerboardNullPattern_of_shaded b₁ b₂ hr₁] at h0₁
  rw [checkerboardNullPattern_of_unshaded b₁ b₂ hr₂] at h0₂
  have hb₁ : b₁ = false := by
    cases b₁ <;> [rfl; exact absurd (congrArg ZMod.val h0₁) (by decide)]
  have hb₂ : b₂ = false := by
    cases b₂ <;> [rfl; exact absurd (congrArg ZMod.val h0₂) (by decide)]
  rw [hb₁, hb₂, checkerboardNullPattern_false_false]

/-- Over $\mathbb{Z}_2$ on a reduced knot diagram, if `S` contains both a shaded region and an
unshaded region, then `UnpushedNullPatterns G S` has cardinality `1` under standard Lean axioms. -/
theorem card_unpushedNullPatterns_zmod2_mixed {n : ℕ} {L : PlanarLinkDiagram n}
    {shaded : L.Region → Bool} (hKnot : L.IsKnotDiagram) (hRed : L.IsReduced)
    (hSh : L.IsCheckerboardShading shaded) (G : GameVersion L 2) {S : Finset L.Region}
    (hsh : ∃ r₁ ∈ S, shaded r₁ = true) (hunsh : ∃ r₂ ∈ S, shaded r₂ = false) :
    Nat.card (UnpushedNullPatterns G S) = 1 := by
  obtain ⟨r₁, hr₁S, hr₁⟩ := hsh; obtain ⟨r₂, hr₂S, hr₂⟩ := hunsh
  have : Unique (UnpushedNullPatterns G S) :=
    { default := ⟨0, by simp, fun _ _ ↦ rfl⟩
      uniq := fun p ↦ Subtype.ext (eq_zero_of_isNullPattern_zmod2_shaded_unshaded
        hKnot hRed hSh G p.2.1 hr₁ hr₂ (p.2.2 r₁ hr₁S) (p.2.2 r₂ hr₂S)) }
  exact Nat.card_unique

/-- Over $\mathbb{Z}_2$ on a reduced knot diagram, if `S` is a nonempty set of shaded regions,
then `UnpushedNullPatterns G S` has cardinality `2` under standard Lean axioms. -/
theorem card_unpushedNullPatterns_zmod2_shaded {n : ℕ} {L : PlanarLinkDiagram n}
    {shaded : L.Region → Bool} (hKnot : L.IsKnotDiagram) (hRed : L.IsReduced)
    (hSh : L.IsCheckerboardShading shaded) (G : GameVersion L 2) {S : Finset L.Region}
    (hS : S.Nonempty) (hsh : ∀ r ∈ S, shaded r = true) :
    Nat.card (UnpushedNullPatterns G S) = 2 := by
  obtain ⟨r₀, hr₀S⟩ := hS
  let φ : Bool → UnpushedNullPatterns G S := fun b₂ ↦
    ⟨checkerboardNullPattern shaded false b₂,
      ⟨isNullPattern_checkerboardNullPattern hRed hSh G false b₂,
        fun r hr ↦ by rw [checkerboardNullPattern_of_shaded false b₂ (hsh r hr)]; rfl⟩⟩
  have hbij : Function.Bijective φ := ⟨fun a b hab ↦
      (Prod.mk.inj (@checkerboardNullPattern_injective _ _ _ hKnot hSh (false, a) (false, b)
        (congrArg Subtype.val hab))).2,
    fun ⟨ℓ, hℓ, hℓS⟩ ↦ by
      obtain ⟨b₁, b₂, rfl⟩ := eq_checkerboardNullPattern_of_isNullPattern hKnot hRed hSh G hℓ
      have h0 := hℓS r₀ hr₀S; rw [checkerboardNullPattern_of_shaded b₁ b₂ (hsh r₀ hr₀S)] at h0
      have hb₁ : b₁ = false := by
        cases b₁ <;> [rfl; exact absurd (congrArg ZMod.val h0) (by decide)]
      subst hb₁; exact ⟨b₂, rfl⟩⟩
  rw [← Nat.card_congr (Equiv.ofBijective φ hbij)]; simp

/-- Over $\mathbb{Z}_2$ on a reduced knot diagram, if `S` is a nonempty set of unshaded regions,
then `UnpushedNullPatterns G S` has cardinality `2` under standard Lean axioms. -/
theorem card_unpushedNullPatterns_zmod2_unshaded {n : ℕ} {L : PlanarLinkDiagram n}
    {shaded : L.Region → Bool} (hKnot : L.IsKnotDiagram) (hRed : L.IsReduced)
    (hSh : L.IsCheckerboardShading shaded) (G : GameVersion L 2) {S : Finset L.Region}
    (hS : S.Nonempty) (hunsh : ∀ r ∈ S, shaded r = false) :
    Nat.card (UnpushedNullPatterns G S) = 2 :=
  card_unpushedNullPatterns_zmod2_shaded hKnot hRed hSh.flip G hS fun r hr ↦ by simp [hunsh r hr]

/-- On a reduced knot diagram in any $2$-color game version, for any shaded region `r₁`, any
unshaded region `r₂`, and any initial color configuration `c`, there exists a unique solving push
pattern avoiding both `r₁` and `r₂`, under standard Lean axioms. -/
theorem existsUnique_solvingPattern_zmod2_shaded_unshaded {n : ℕ} {L : PlanarLinkDiagram n}
    {shaded : L.Region → Bool} (hKnot : L.IsKnotDiagram) (hRed : L.IsReduced)
    (hSh : L.IsCheckerboardShading shaded) (G : GameVersion L 2)
    {r₁ r₂ : L.Region} (hr₁ : shaded r₁ = true) (hr₂ : shaded r₂ = false)
    (c : ColorConfig L 2) :
    ∃! p : PushPattern L 2, IsSolvingPattern G c p ∧ p r₁ = 0 ∧ p r₂ = 0 := by
  have hne : r₁ ≠ r₂ := fun h ↦ Bool.noConfusion (hr₁.symm.trans (h ▸ hr₂))
  let S : Finset L.Region := {r₁, r₂}
  have hcard : S.card = Fintype.card L.Region - n := by
    rw [Finset.card_pair hne, L.card_region_of_isKnotDiagram hKnot]; omega
  have hu := (isAlwaysSolvable_and_unique_of_trivial_unpushed_ker (by decide : 2 ≤ 2) G S hcard
    (fun p hp hpS ↦ eq_zero_of_isNullPattern_zmod2_shaded_unshaded hKnot hRed hSh G hp hr₁ hr₂
      (hpS r₁ (by simp [S])) (hpS r₂ (by simp [S])))).2 c
  simpa only [show ∀ p : PushPattern L 2, (∀ r ∈ S, p r = 0) ↔ p r₁ = 0 ∧ p r₂ = 0 by simp [S]]
    using hu

/-- On an `n`-crossing reduced knot diagram over $\mathbb{Z}_2$, if `S` contains both a shaded
region and an unshaded region, there are exactly `2 ^ (n + 2 - S.card)` initial color
configurations solvable without pushing any region in `S`, under standard Lean axioms. -/
theorem card_solvableWithoutPushing_zmod2_mixed {n : ℕ} {L : PlanarLinkDiagram n}
    {shaded : L.Region → Bool} (hKnot : L.IsKnotDiagram) (hRed : L.IsReduced)
    (hSh : L.IsCheckerboardShading shaded) (G : GameVersion L 2) {S : Finset L.Region}
    (hsh : ∃ r₁ ∈ S, shaded r₁ = true) (hunsh : ∃ r₂ ∈ S, shaded r₂ = false) :
    Nat.card (SolvableWithoutPushing G S) = 2 ^ (n + 2 - S.card) := by
  rw [card_solvableWithoutPushing_eq (by decide : 2 ≤ 2) G S,
    L.card_region_of_isKnotDiagram hKnot,
    card_unpushedNullPatterns_zmod2_mixed hKnot hRed hSh G hsh hunsh, Nat.div_one]

/-- On an `n`-crossing reduced knot diagram over $\mathbb{Z}_2$, if `S` is a nonempty set of
shaded regions, there are exactly `2 ^ (n + 1 - S.card)` initial color configurations solvable
without pushing any region in `S` (with `S.card ≤ n + 1`), under standard Lean axioms. -/
theorem card_solvableWithoutPushing_zmod2_shaded {n : ℕ} {L : PlanarLinkDiagram n}
    {shaded : L.Region → Bool} (hKnot : L.IsKnotDiagram) (hRed : L.IsReduced)
    (hSh : L.IsCheckerboardShading shaded) (G : GameVersion L 2) {S : Finset L.Region}
    (hS : S.Nonempty) (hsh : ∀ r ∈ S, shaded r = true) :
    Nat.card (SolvableWithoutPushing G S) = 2 ^ (n + 1 - S.card) := by
  have hle : S.card ≤ n + 1 := card_le_add_one_of_forall_shaded hKnot hSh hsh
  rw [card_solvableWithoutPushing_eq (by decide : 2 ≤ 2) G S,
    L.card_region_of_isKnotDiagram hKnot,
    card_unpushedNullPatterns_zmod2_shaded hKnot hRed hSh G hS hsh,
    show n + 2 - S.card = (n + 1 - S.card) + 1 by omega, pow_succ,
    Nat.mul_div_cancel _ (by decide)]

/-- On an `n`-crossing reduced knot diagram over $\mathbb{Z}_2$, if `S` is a nonempty set of
unshaded regions, there are exactly `2 ^ (n + 1 - S.card)` initial color configurations solvable
without pushing any region in `S` (with `S.card ≤ n + 1`), under standard Lean axioms. -/
theorem card_solvableWithoutPushing_zmod2_unshaded {n : ℕ} {L : PlanarLinkDiagram n}
    {shaded : L.Region → Bool} (hKnot : L.IsKnotDiagram) (hRed : L.IsReduced)
    (hSh : L.IsCheckerboardShading shaded) (G : GameVersion L 2) {S : Finset L.Region}
    (hS : S.Nonempty) (hunsh : ∀ r ∈ S, shaded r = false) :
    Nat.card (SolvableWithoutPushing G S) = 2 ^ (n + 1 - S.card) :=
  card_solvableWithoutPushing_zmod2_shaded hKnot hRed hSh.flip G hS fun r hr ↦ by simp [hunsh r hr]

end TwoColorReducedGame

/-! ### Dual-graph region distance and the two-step null-pattern difference bound -/

section RegionDistance

/-- The distance $d(r_1, r_2)$ between two regions of a planar link diagram `L`, defined as the
shortest-walk distance between `r₁` and `r₂` in the connected dual graph `L.dualGraph`. -/
noncomputable def PlanarLinkDiagram.regionDist {n : ℕ} (L : PlanarLinkDiagram n)
    (r₁ r₂ : L.Region) : ℕ := L.dualGraph.dist r₁ r₂

/-- Defining equation for `PlanarLinkDiagram.regionDist`. -/
theorem PlanarLinkDiagram.regionDist_def {n : ℕ} (L : PlanarLinkDiagram n)
    (r₁ r₂ : L.Region) : L.regionDist r₁ r₂ = L.dualGraph.dist r₁ r₂ := by rfl

/-- Every region has distance `0` to itself. -/
@[simp] theorem PlanarLinkDiagram.regionDist_self {n : ℕ} (L : PlanarLinkDiagram n)
    (r : L.Region) : L.regionDist r r = 0 := by
  rw [PlanarLinkDiagram.regionDist_def, SimpleGraph.dist_self]

/-- Region distance is symmetric. -/
theorem PlanarLinkDiagram.regionDist_symm {n : ℕ} (L : PlanarLinkDiagram n)
    (r₁ r₂ : L.Region) : L.regionDist r₁ r₂ = L.regionDist r₂ r₁ := by
  rw [PlanarLinkDiagram.regionDist_def, PlanarLinkDiagram.regionDist_def, SimpleGraph.dist_comm]

/-- Because `L.dualGraph` is connected on $S^2$, `L.regionDist r₁ r₂ = 0` if and only if
`r₁ = r₂`, under standard Lean axioms. -/
@[simp] theorem PlanarLinkDiagram.regionDist_eq_zero_iff {n : ℕ} (L : PlanarLinkDiagram n)
    {r₁ r₂ : L.Region} : L.regionDist r₁ r₂ = 0 ↔ r₁ = r₂ := by
  rw [PlanarLinkDiagram.regionDist_def]; exact L.dualGraph_connected.dist_eq_zero_iff

/-- Distinct regions have strictly positive dual-graph distance. -/
theorem PlanarLinkDiagram.regionDist_pos_of_ne {n : ℕ} (L : PlanarLinkDiagram n)
    {r₁ r₂ : L.Region} (hne : r₁ ≠ r₂) : 0 < L.regionDist r₁ r₂ :=
  Nat.pos_of_ne_zero (mt L.regionDist_eq_zero_iff.mp hne)

/-- Two regions have distance `1` if and only if they are adjacent across an edge of `L`. -/
@[simp] theorem PlanarLinkDiagram.regionDist_eq_one_iff {n : ℕ} (L : PlanarLinkDiagram n)
    {r₁ r₂ : L.Region} : L.regionDist r₁ r₂ = 1 ↔ L.RegionAdj r₁ r₂ := by
  rw [PlanarLinkDiagram.regionDist_def, SimpleGraph.dist_eq_one_iff_adj, L.dualGraph_adj]

/-- Triangle inequality for `PlanarLinkDiagram.regionDist` on $S^2$. -/
theorem PlanarLinkDiagram.regionDist_triangle {n : ℕ} (L : PlanarLinkDiagram n)
    (r₁ r₂ r₃ : L.Region) :
    L.regionDist r₁ r₃ ≤ L.regionDist r₁ r₂ + L.regionDist r₂ r₃ := by
  rw [PlanarLinkDiagram.regionDist_def, PlanarLinkDiagram.regionDist_def,
    PlanarLinkDiagram.regionDist_def]
  exact L.dualGraph_connected.dist_triangle

/-- Under any checkerboard shading, two regions with the same shading have even dual-graph
distance, under standard Lean axioms. -/
theorem PlanarLinkDiagram.even_regionDist_of_shaded_eq {n : ℕ} (L : PlanarLinkDiagram n)
    {shaded : L.Region → Bool} (hSh : L.IsCheckerboardShading shaded)
    {r₁ r₂ : L.Region} (hsh : shaded r₁ = shaded r₂) : Even (L.regionDist r₁ r₂) := by
  obtain ⟨w, hw⟩ := L.dualGraph_connected.exists_walk_length_eq_dist r₁ r₂
  have hpar := walk_shaded_parity hSh w
  rw [hw, ← L.regionDist_def, ← hsh] at hpar
  rcases Nat.mod_two_eq_zero_or_one (L.regionDist r₁ r₂) with h0 | h1
  · exact Nat.even_iff.mpr h0
  · exfalso; rw [h1] at hpar; cases shaded r₁ <;> simp at hpar

/-- Under any checkerboard shading, two regions with opposite shadings have odd dual-graph
distance, under standard Lean axioms. -/
theorem PlanarLinkDiagram.odd_regionDist_of_shaded_ne {n : ℕ} (L : PlanarLinkDiagram n)
    {shaded : L.Region → Bool} (hSh : L.IsCheckerboardShading shaded)
    {r₁ r₂ : L.Region} (hsh : shaded r₁ ≠ shaded r₂) : Odd (L.regionDist r₁ r₂) := by
  obtain ⟨w, hw⟩ := L.dualGraph_connected.exists_walk_length_eq_dist r₁ r₂
  have hpar := walk_shaded_parity hSh w
  rw [hw, ← L.regionDist_def] at hpar
  rcases Nat.mod_two_eq_zero_or_one (L.regionDist r₁ r₂) with h0 | h1
  · exfalso; rw [h0] at hpar; exact hsh (by simpa using hpar.symm)
  · exact Nat.odd_iff.mpr h1

private theorem walk_even_nullPattern_diff {n : ℕ} {L : PlanarLinkDiagram n} {k : ℕ∞}
    (hKnot : L.IsKnotDiagram) (hRed : L.IsReduced) (G : GameVersion L k)
    {ℓ : PushPattern L k} (hℓ : IsNullPattern (gameMatrix G) ℓ) (e : DiagramEdge L.code) :
    ∀ {r₁ r₂ : L.Region} (w : L.dualGraph.Walk r₁ r₂), Even w.length →
      ∃ i : ℤ, (2 * i).natAbs ≤ w.length ∧
        ℓ r₁ = ℓ r₂ + ((2 * i : ℤ) : GameRing k) * edgePushNumber ℓ e
  | _, _, .nil, _ => ⟨0, by simp, by simp⟩
  | _, _, .cons _ .nil, hev => by
    simp only [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil] at hev
    exact absurd hev (by decide)
  | r₁, r₂, @SimpleGraph.Walk.cons _ _ _ r _ hadj₁
      (@SimpleGraph.Walk.cons _ _ _ r' _ hadj₂ q), hev => by
    have hev_q : Even q.length := by
      simp only [SimpleGraph.Walk.length_cons] at hev; obtain ⟨m, hm⟩ := hev
      exact ⟨m - 1, by omega⟩
    obtain ⟨j, hj_len, hj_eq⟩ := walk_even_nullPattern_diff hKnot hRed G hℓ e q hev_q
    obtain ⟨e₁, he₁⟩ := L.dualGraph_adj.mp hadj₁
    obtain ⟨e₂, he₂⟩ := L.regionAdj_symm (L.dualGraph_adj.mp hadj₂)
    have hpush := (edgePushNumber_eq_or_neg_of_edge hKnot hRed G hℓ e).1
    have hdiff : ℓ r₁ - ℓ r' = edgePushNumber ℓ e₁ - edgePushNumber ℓ e₂ := by
      rw [edgePushNumber_of_edgeRegions ℓ he₁, edgePushNumber_of_edgeRegions ℓ he₂]; abel
    have hstep : ∃ d : ℤ, d.natAbs ≤ 1 ∧
        ℓ r₁ = ℓ r' + ((2 * d : ℤ) : GameRing k) * edgePushNumber ℓ e := by
      rcases hpush e₁ with h1 | h1 <;> rcases hpush e₂ with h2 | h2
      · exact ⟨0, by decide, by
          have h0 : ℓ r₁ = ℓ r' := sub_eq_zero.mp (by rw [hdiff, h1, h2, sub_self])
          rw [h0]; simp⟩
      · exact ⟨1, by decide, by
          have h2s : ℓ r₁ - ℓ r' = 2 * edgePushNumber ℓ e := by
            rw [hdiff, h1, h2, sub_neg_eq_add, two_mul]
          calc ℓ r₁ = ℓ r' + (ℓ r₁ - ℓ r') := by abel
            _ = ℓ r' + ((2 * (1 : ℤ) : ℤ) : GameRing k) * edgePushNumber ℓ e := by
              rw [h2s]; push_cast; ring⟩
      · exact ⟨-1, by decide, by
          have h2s : ℓ r₁ - ℓ r' = -(2 * edgePushNumber ℓ e) := by rw [hdiff, h1, h2]; ring
          calc ℓ r₁ = ℓ r' + (ℓ r₁ - ℓ r') := by abel
            _ = ℓ r' + ((2 * (-1 : ℤ) : ℤ) : GameRing k) * edgePushNumber ℓ e := by
              rw [h2s]; push_cast; ring⟩
      · exact ⟨0, by decide, by
          have h0 : ℓ r₁ = ℓ r' := sub_eq_zero.mp (by rw [hdiff, h1, h2, sub_self])
          rw [h0]; simp⟩
    obtain ⟨d, hd_abs, hd_eq⟩ := hstep
    refine ⟨j + d, ?_, by rw [hd_eq, hj_eq]; push_cast; ring⟩
    simp only [SimpleGraph.Walk.length_cons]
    have htri : (2 * (j + d)).natAbs ≤ (2 * j).natAbs + (2 * d).natAbs := by
      rw [mul_add]; exact Int.natAbs_add_le (2 * j) (2 * d)
    have hd2 : (2 * d).natAbs ≤ 2 := by rw [Int.natAbs_mul]; change 2 * d.natAbs ≤ 2; omega
    omega

/-- On a reduced knot diagram over $\mathbb{Z}_k$ ($k \le \infty$), for any null pattern `ℓ` of
any game matrix, any edge `e`, any checkerboard shading `shaded`, and any two equally shaded
regions `r₁` and `r₂`, there exists `i : ℤ` with `|2 * i| ≤ d(r₁, r₂)` such that
`ℓ r₁ = ℓ r₂ + 2 * i * edgePushNumber ℓ e`, under standard Lean axioms. -/
theorem exists_int_nullPattern_eq_add_two_mul {n : ℕ} {L : PlanarLinkDiagram n} {k : ℕ∞}
    {shaded : L.Region → Bool} (hKnot : L.IsKnotDiagram) (hRed : L.IsReduced)
    (hSh : L.IsCheckerboardShading shaded) (G : GameVersion L k)
    {ℓ : PushPattern L k} (hℓ : IsNullPattern (gameMatrix G) ℓ)
    (e : DiagramEdge L.code) {r₁ r₂ : L.Region} (hsh : shaded r₁ = shaded r₂) :
    ∃ i : ℤ, (2 * i).natAbs ≤ L.regionDist r₁ r₂ ∧
      ℓ r₁ = ℓ r₂ + ((2 * i : ℤ) : GameRing k) * edgePushNumber ℓ e := by
  obtain ⟨w, hw⟩ := L.dualGraph_connected.exists_walk_length_eq_dist r₁ r₂
  rw [← L.regionDist_def] at hw
  obtain ⟨i, hi_len, hi_eq⟩ := walk_even_nullPattern_diff hKnot hRed G hℓ e w
    (hw ▸ L.even_regionDist_of_shaded_eq hSh hsh)
  exact ⟨i, hw ▸ hi_len, hi_eq⟩

end RegionDistance

/-! ### Smallest odd prime factor and unique solvability for $k = 2^m$ and $d(r_1, r_2) < p$ -/

section PrimeBoundSolvability

/-- The smallest prime factor of the odd part `k / 2 ^ (k.factorization 2)` of `k`; when `2 ≤ k`
is not a power of `2`, this is the smallest odd prime factor of `k`. -/
def smallestOddPrimeFactor (k : ℕ) : ℕ := (k / 2 ^ (k.factorization 2)).minFac

/-- Defining equation for `smallestOddPrimeFactor`. -/
theorem smallestOddPrimeFactor_def (k : ℕ) :
    smallestOddPrimeFactor k = (k / 2 ^ (k.factorization 2)).minFac := by rfl

private theorem oddPart_ne_one {k : ℕ} (hnot2 : ¬ ∃ m : ℕ, k = 2 ^ m) :
    k / 2 ^ (k.factorization 2) ≠ 1 := fun h1 ↦ hnot2 ⟨k.factorization 2, by
  have hmul := Nat.ordProj_mul_ordCompl_eq_self k 2; rw [h1, mul_one] at hmul; exact hmul.symm⟩

/-- On any power of `2`, `smallestOddPrimeFactor (2 ^ m) = 1`. -/
@[simp] theorem smallestOddPrimeFactor_two_pow (m : ℕ) :
    smallestOddPrimeFactor (2 ^ m) = 1 := by
  rw [smallestOddPrimeFactor_def, Nat.Prime.factorization_pow Nat.prime_two,
    Finsupp.single_eq_same, Nat.div_self (Nat.pos_of_ne_zero (by positivity)), Nat.minFac_one]

/-- When `k` is not a power of `2`, `smallestOddPrimeFactor k` is prime. -/
theorem smallestOddPrimeFactor_prime {k : ℕ} (hnot2 : ¬ ∃ m : ℕ, k = 2 ^ m) :
    (smallestOddPrimeFactor k).Prime := by
  rw [smallestOddPrimeFactor_def]; exact Nat.minFac_prime (oddPart_ne_one hnot2)

/-- `smallestOddPrimeFactor k` divides `k`. -/
theorem smallestOddPrimeFactor_dvd {k : ℕ} : smallestOddPrimeFactor k ∣ k := by
  rw [smallestOddPrimeFactor_def]; exact (Nat.minFac_dvd _).trans (Nat.ordCompl_dvd k 2)

/-- When `2 ≤ k` is not a power of `2`, `smallestOddPrimeFactor k` is odd. -/
theorem smallestOddPrimeFactor_odd {k : ℕ} (hk : 2 ≤ k) (hnot2 : ¬ ∃ m : ℕ, k = 2 ^ m) :
    Odd (smallestOddPrimeFactor k) :=
  (smallestOddPrimeFactor_prime hnot2).odd_of_ne_two fun h2 ↦ by
    have hdvd : smallestOddPrimeFactor k ∣ k / 2 ^ (k.factorization 2) := by
      rw [smallestOddPrimeFactor_def]; exact Nat.minFac_dvd _
    exact Nat.not_dvd_ordCompl Nat.prime_two (by omega : k ≠ 0) (h2 ▸ hdvd)

/-- When `2 ≤ k` is not a power of `2`, `3 ≤ smallestOddPrimeFactor k`. -/
theorem three_le_smallestOddPrimeFactor {k : ℕ} (hk : 2 ≤ k) (hnot2 : ¬ ∃ m : ℕ, k = 2 ^ m) :
    3 ≤ smallestOddPrimeFactor k := by
  have h2 := (smallestOddPrimeFactor_prime hnot2).two_le
  obtain ⟨m, hm⟩ := smallestOddPrimeFactor_odd hk hnot2; omega

/-- Every odd prime divisor of `k` is at least `smallestOddPrimeFactor k`. -/
theorem smallestOddPrimeFactor_le_of_prime_odd_dvd {k q : ℕ}
    (hq : q.Prime) (hodd : Odd q) (hdvd : q ∣ k) :
    smallestOddPrimeFactor k ≤ q := by
  have hne2 : q ≠ 2 := by obtain ⟨m, rfl⟩ := hodd; omega
  have hcop : Nat.Coprime q (2 ^ (k.factorization 2)) :=
    ((hq.coprime_iff_not_dvd).mpr fun h ↦
      hne2 ((Nat.dvd_prime Nat.prime_two).mp h |>.resolve_left hq.ne_one)).pow_right _
  have hmul := Nat.ordProj_mul_ordCompl_eq_self k 2
  rw [← hmul, mul_comm] at hdvd
  rw [smallestOddPrimeFactor_def]
  exact Nat.minFac_le_of_dvd hq.two_le (hcop.dvd_of_dvd_mul_right hdvd)

/-- If a shaded region `r₁` and an unshaded region `r₂` satisfy
`L.regionDist r₁ r₂ < smallestOddPrimeFactor k`, then `k` is not a power of `2`. -/
theorem not_exists_eq_two_pow_of_regionDist_lt_smallestOddPrimeFactor {n : ℕ}
    {L : PlanarLinkDiagram n} {shaded : L.Region → Bool} {r₁ r₂ : L.Region} {k : ℕ}
    (hr₁ : shaded r₁ = true) (hr₂ : shaded r₂ = false)
    (hdist : L.regionDist r₁ r₂ < smallestOddPrimeFactor k) :
    ¬ ∃ m : ℕ, k = 2 ^ m := by
  rintro ⟨m, rfl⟩
  have hpos : 0 < L.regionDist r₁ r₂ :=
    L.regionDist_pos_of_ne fun h ↦ Bool.noConfusion (hr₁.symm.trans (h ▸ hr₂))
  rw [smallestOddPrimeFactor_two_pow] at hdist
  omega

private theorem exists_adj_step_from_unshaded {n : ℕ} {L : PlanarLinkDiagram n}
    {shaded : L.Region → Bool} (hSh : L.IsCheckerboardShading shaded)
    {r₁ r₂ : L.Region} (hr₁ : shaded r₁ = true) (hr₂ : shaded r₂ = false) :
    ∃ r : L.Region, L.RegionAdj r₂ r ∧ shaded r = true ∧
      L.regionDist r₁ r + 1 = L.regionDist r₁ r₂ := by
  have hne : r₂ ≠ r₁ := fun h ↦ Bool.noConfusion (hr₂.symm.trans (h ▸ hr₁))
  obtain ⟨w, hw⟩ := L.dualGraph_connected.exists_walk_length_eq_dist r₂ r₁
  cases w with
  | nil => exact absurd rfl hne
  | @cons _ r _ hadj w' =>
    have hadj_reg : L.RegionAdj r₂ r := L.dualGraph_adj.mp hadj
    have hle1 : L.regionDist r₁ r ≤ w'.length := by
      rw [L.regionDist_symm, L.regionDist_def]; exact SimpleGraph.dist_le w'
    have hlen : w'.length + 1 = L.regionDist r₁ r₂ := by
      simpa only [SimpleGraph.Walk.length_cons, L.regionDist_symm r₁ r₂, L.regionDist_def] using hw
    have htri := L.regionDist_triangle r₁ r r₂
    have hadj_dist := L.regionDist_eq_one_iff.mpr (L.regionAdj_symm hadj_reg)
    exact ⟨r, hadj_reg, by rw [hSh.eq_not_of_adj hadj_reg, hr₂]; rfl, by omega⟩

private theorem odd_int_mul_eq_zero_step {n : ℕ} {L : PlanarLinkDiagram n} {k : ℕ}
    {shaded : L.Region → Bool} (hKnot : L.IsKnotDiagram) (hRed : L.IsReduced)
    (hSh : L.IsCheckerboardShading shaded) (G : GameVersion L (k : ℕ∞))
    {ℓ : PushPattern L (k : ℕ∞)} (hℓ : IsNullPattern (gameMatrix G) ℓ)
    {r₁ r₂ r : L.Region} (hr₁ : shaded r₁ = true) (hr : shaded r = true)
    (hadj : L.RegionAdj r₂ r) (h0₁ : ℓ r₁ = 0) (h0₂ : ℓ r₂ = 0) :
    ∃ i : ℤ, (2 * i).natAbs ≤ L.regionDist r₁ r ∧
      ((2 * i + 1 : ℤ) : ZMod k) * ℓ r = 0 := by
  obtain ⟨e, he⟩ := hadj
  obtain ⟨i, hi_abs, hi_eq⟩ := exists_int_nullPattern_eq_add_two_mul hKnot hRed hSh G hℓ e
    (hr₁.trans hr.symm)
  rw [h0₁, edgePushNumber_of_edgeRegions ℓ he, h0₂, zero_add] at hi_eq
  refine ⟨i, hi_abs, ?_⟩
  have hi_zmod : (0 : ZMod k) = ℓ r + ((2 * i : ℤ) : ZMod k) * ℓ r := hi_eq
  calc ((2 * i + 1 : ℤ) : ZMod k) * ℓ r
      = ℓ r + ((2 * i : ℤ) : ZMod k) * ℓ r := by push_cast; ring
    _ = 0 := hi_zmod.symm

/-- On a reduced knot diagram over $\mathbb{Z}_{2^m}$, any null pattern of any game matrix that
vanishes on one shaded region and one unshaded region is identically `0`, under standard Lean
axioms. -/
theorem eq_zero_of_isNullPattern_two_pow {n : ℕ} {L : PlanarLinkDiagram n}
    {shaded : L.Region → Bool} (hKnot : L.IsKnotDiagram) (hRed : L.IsReduced)
    (hSh : L.IsCheckerboardShading shaded) (m : ℕ) (G : GameVersion L ((2 ^ m : ℕ) : ℕ∞))
    {ℓ : PushPattern L ((2 ^ m : ℕ) : ℕ∞)} (hℓ : IsNullPattern (gameMatrix G) ℓ)
    {r₁ r₂ : L.Region} (hr₁ : shaded r₁ = true) (hr₂ : shaded r₂ = false)
    (h0₁ : ℓ r₁ = 0) (h0₂ : ℓ r₂ = 0) : ℓ = 0 := by
  obtain ⟨r, hadj, hsh_r, _⟩ := exists_adj_step_from_unshaded hSh hr₁ hr₂
  obtain ⟨i, _, hmul⟩ := odd_int_mul_eq_zero_step hKnot hRed hSh G hℓ hr₁ hsh_r hadj h0₁ h0₂
  have hunit : IsUnit ((2 * i + 1 : ℤ) : ZMod (2 ^ m)) :=
    ZMod.isUnit_intCast_two_pow_of_odd m ⟨i, rfl⟩
  exact eq_zero_of_isNullPattern_of_regionAdj hKnot G hℓ hadj h0₂ (hunit.mul_right_eq_zero.mp hmul)

private theorem isUnit_odd_intCast_of_natAbs_lt {k : ℕ} (i : ℤ)
    (hlt : (2 * i + 1).natAbs < smallestOddPrimeFactor k) :
    IsUnit ((2 * i + 1 : ℤ) : ZMod k) := by
  rw [Int.isUnit_intCast_iff_gcd_eq_one]
  by_contra hne1
  let g := Int.gcd (2 * i + 1) k
  let q := g.minFac
  have hq_prime : q.Prime := Nat.minFac_prime hne1
  have hq_dvd_g : q ∣ g := Nat.minFac_dvd g
  have hq_dvd_abs : q ∣ (2 * i + 1).natAbs := by
    have hd : (g : ℤ) ∣ 2 * i + 1 := Int.gcd_dvd_left (2 * i + 1) k
    exact hq_dvd_g.trans (Int.ofNat_dvd_left.mp hd)
  have hq_dvd_k : q ∣ k := by
    have hd : (g : ℤ) ∣ (k : ℤ) := Int.gcd_dvd_right (2 * i + 1) k
    exact hq_dvd_g.trans (Int.ofNat_dvd.mp hd)
  have hq_ne2 : q ≠ 2 := fun h2 ↦ by
    obtain ⟨t, ht⟩ := Int.ofNat_dvd_left.mpr (h2 ▸ hq_dvd_abs); omega
  have hmin_le := smallestOddPrimeFactor_le_of_prime_odd_dvd hq_prime
    (hq_prime.odd_of_ne_two hq_ne2) hq_dvd_k
  have hq_le := Nat.le_of_dvd (Int.natAbs_pos.mpr (by omega : (2 * i + 1 : ℤ) ≠ 0)) hq_dvd_abs
  omega

/-- On a reduced knot diagram over $\mathbb{Z}_k$, any null pattern of any game matrix vanishing
on a shaded region `r₁` and an unshaded region `r₂` with `d(r₁, r₂) < smallestOddPrimeFactor k`
is identically `0`, under standard Lean axioms. -/
theorem eq_zero_of_isNullPattern_lt_smallestOddPrimeFactor {n : ℕ} {L : PlanarLinkDiagram n}
    {shaded : L.Region → Bool} (hKnot : L.IsKnotDiagram) (hRed : L.IsReduced)
    (hSh : L.IsCheckerboardShading shaded) {k : ℕ} (G : GameVersion L (k : ℕ∞))
    {ℓ : PushPattern L (k : ℕ∞)} (hℓ : IsNullPattern (gameMatrix G) ℓ)
    {r₁ r₂ : L.Region} (hr₁ : shaded r₁ = true) (hr₂ : shaded r₂ = false)
    (hdist : L.regionDist r₁ r₂ < smallestOddPrimeFactor k)
    (h0₁ : ℓ r₁ = 0) (h0₂ : ℓ r₂ = 0) : ℓ = 0 := by
  obtain ⟨r, hadj, hsh_r, hstep_dist⟩ := exists_adj_step_from_unshaded hSh hr₁ hr₂
  obtain ⟨i, hi_abs, hmul⟩ := odd_int_mul_eq_zero_step hKnot hRed hSh G hℓ hr₁ hsh_r hadj h0₁ h0₂
  have habs_lt : (2 * i + 1).natAbs < smallestOddPrimeFactor k := by
    have htri := Int.natAbs_add_le (2 * i) 1; omega
  have hunit := isUnit_odd_intCast_of_natAbs_lt i habs_lt
  exact eq_zero_of_isNullPattern_of_regionAdj hKnot G hℓ hadj h0₂ (hunit.mul_right_eq_zero.mp hmul)

/-- Over $\mathbb{Z}_{2^m}$ on a reduced knot diagram, if `S` contains both a shaded region and an
unshaded region, then `UnpushedNullPatterns G S` has cardinality `1` under standard Lean axioms. -/
theorem card_unpushedNullPatterns_two_pow_mixed {n : ℕ} {L : PlanarLinkDiagram n}
    {shaded : L.Region → Bool} (hKnot : L.IsKnotDiagram) (hRed : L.IsReduced)
    (hSh : L.IsCheckerboardShading shaded) (m : ℕ) (G : GameVersion L ((2 ^ m : ℕ) : ℕ∞))
    {S : Finset L.Region} (hsh : ∃ r₁ ∈ S, shaded r₁ = true)
    (hunsh : ∃ r₂ ∈ S, shaded r₂ = false) :
    Nat.card (UnpushedNullPatterns G S) = 1 := by
  obtain ⟨r₁, hr₁S, hr₁⟩ := hsh; obtain ⟨r₂, hr₂S, hr₂⟩ := hunsh
  have : Unique (UnpushedNullPatterns G S) :=
    { default := ⟨0, by simp, fun _ _ ↦ rfl⟩
      uniq := fun p ↦ Subtype.ext (eq_zero_of_isNullPattern_two_pow hKnot hRed hSh m G p.2.1
        hr₁ hr₂ (p.2.2 r₁ hr₁S) (p.2.2 r₂ hr₂S)) }
  exact Nat.card_unique

/-- Over $\mathbb{Z}_k$ on a reduced knot diagram, if `S` contains a shaded region `r₁` and an
unshaded region `r₂` with `d(r₁, r₂) < smallestOddPrimeFactor k`, then `UnpushedNullPatterns G S`
has cardinality `1` under standard Lean axioms. -/
theorem card_unpushedNullPatterns_lt_smallestOddPrimeFactor {n : ℕ} {L : PlanarLinkDiagram n}
    {shaded : L.Region → Bool} (hKnot : L.IsKnotDiagram) (hRed : L.IsReduced)
    (hSh : L.IsCheckerboardShading shaded) {k : ℕ} (G : GameVersion L (k : ℕ∞))
    {S : Finset L.Region} (hpair : ∃ r₁ ∈ S, ∃ r₂ ∈ S,
      shaded r₁ = true ∧ shaded r₂ = false ∧ L.regionDist r₁ r₂ < smallestOddPrimeFactor k) :
    Nat.card (UnpushedNullPatterns G S) = 1 := by
  obtain ⟨r₁, hr₁S, r₂, hr₂S, hr₁, hr₂, hdist⟩ := hpair
  have : Unique (UnpushedNullPatterns G S) :=
    { default := ⟨0, by simp, fun _ _ ↦ rfl⟩
      uniq := fun p ↦ Subtype.ext (eq_zero_of_isNullPattern_lt_smallestOddPrimeFactor
        hKnot hRed hSh G p.2.1 hr₁ hr₂ hdist (p.2.2 r₁ hr₁S) (p.2.2 r₂ hr₂S)) }
  exact Nat.card_unique

/-- On a reduced knot diagram over $\mathbb{Z}_{2^m}$ (`1 ≤ m`), any initial color configuration
admits a unique solving push pattern avoiding one shaded region `r₁` and one unshaded region `r₂`,
under standard Lean axioms. -/
theorem existsUnique_solvingPattern_two_pow_shaded_unshaded {n : ℕ} {L : PlanarLinkDiagram n}
    {shaded : L.Region → Bool} (hKnot : L.IsKnotDiagram) (hRed : L.IsReduced)
    (hSh : L.IsCheckerboardShading shaded) {m : ℕ} (hm : 1 ≤ m)
    (G : GameVersion L ((2 ^ m : ℕ) : ℕ∞)) {r₁ r₂ : L.Region}
    (hr₁ : shaded r₁ = true) (hr₂ : shaded r₂ = false)
    (c : ColorConfig L ((2 ^ m : ℕ) : ℕ∞)) :
    ∃! p : PushPattern L ((2 ^ m : ℕ) : ℕ∞),
      IsSolvingPattern G c p ∧ p r₁ = 0 ∧ p r₂ = 0 := by
  have hk : 2 ≤ 2 ^ m := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hm
  have hne : r₁ ≠ r₂ := fun h ↦ Bool.noConfusion (hr₁.symm.trans (h ▸ hr₂))
  let S : Finset L.Region := {r₁, r₂}
  have hcard : S.card = Fintype.card L.Region - n := by
    rw [Finset.card_pair hne, L.card_region_of_isKnotDiagram hKnot]; omega
  have hu := (isAlwaysSolvable_and_unique_of_trivial_unpushed_ker hk G S hcard
    (fun p hp hpS ↦ eq_zero_of_isNullPattern_two_pow hKnot hRed hSh m G hp hr₁ hr₂
      (hpS r₁ (by simp [S])) (hpS r₂ (by simp [S])))).2 c
  simpa only [show ∀ p : PushPattern L ((2 ^ m : ℕ) : ℕ∞),
    (∀ r ∈ S, p r = 0) ↔ p r₁ = 0 ∧ p r₂ = 0 by simp [S]] using hu

/-- On a reduced knot diagram over $\mathbb{Z}_k$ (`2 ≤ k`), any initial color configuration
admits a unique solving push pattern avoiding a shaded region `r₁` and an unshaded region `r₂`
whenever `d(r₁, r₂) < smallestOddPrimeFactor k` (which in particular rules out `k = 2 ^ m` by
`not_exists_eq_two_pow_of_regionDist_lt_smallestOddPrimeFactor`), under standard Lean axioms. -/
theorem existsUnique_solvingPattern_lt_smallestOddPrimeFactor {n : ℕ} {L : PlanarLinkDiagram n}
    {shaded : L.Region → Bool} (hKnot : L.IsKnotDiagram) (hRed : L.IsReduced)
    (hSh : L.IsCheckerboardShading shaded) {k : ℕ} (hk : 2 ≤ k)
    (G : GameVersion L (k : ℕ∞))
    {r₁ r₂ : L.Region} (hr₁ : shaded r₁ = true) (hr₂ : shaded r₂ = false)
    (hdist : L.regionDist r₁ r₂ < smallestOddPrimeFactor k)
    (c : ColorConfig L (k : ℕ∞)) :
    ∃! p : PushPattern L (k : ℕ∞), IsSolvingPattern G c p ∧ p r₁ = 0 ∧ p r₂ = 0 := by
  have hne : r₁ ≠ r₂ := fun h ↦ Bool.noConfusion (hr₁.symm.trans (h ▸ hr₂))
  let S : Finset L.Region := {r₁, r₂}
  have hcard : S.card = Fintype.card L.Region - n := by
    rw [Finset.card_pair hne, L.card_region_of_isKnotDiagram hKnot]; omega
  have hu := (isAlwaysSolvable_and_unique_of_trivial_unpushed_ker hk G S hcard
    (fun p hp hpS ↦ eq_zero_of_isNullPattern_lt_smallestOddPrimeFactor
      hKnot hRed hSh G hp hr₁ hr₂ hdist
      (hpS r₁ (by simp [S])) (hpS r₂ (by simp [S])))).2 c
  simpa only [show ∀ p : PushPattern L (k : ℕ∞),
    (∀ r ∈ S, p r = 0) ↔ p r₁ = 0 ∧ p r₂ = 0 by simp [S]] using hu

/-- Unified finite-$k$ solvability theorem on reduced knot diagrams (`2 ≤ k`): if either `k` is a
power of `2` or `d(r₁, r₂) < smallestOddPrimeFactor k` between a shaded region `r₁` and an unshaded
region `r₂`, then every initial color configuration admits a unique solving push pattern avoiding
both `r₁` and `r₂`, under standard Lean axioms. -/
theorem existsUnique_solvingPattern_two_pow_or_lt_smallestOddPrimeFactor {n : ℕ}
    {L : PlanarLinkDiagram n} {shaded : L.Region → Bool}
    (hKnot : L.IsKnotDiagram) (hRed : L.IsReduced) (hSh : L.IsCheckerboardShading shaded)
    {k : ℕ} (hk : 2 ≤ k) (G : GameVersion L (k : ℕ∞))
    {r₁ r₂ : L.Region} (hr₁ : shaded r₁ = true) (hr₂ : shaded r₂ = false)
    (h : (∃ m : ℕ, k = 2 ^ m) ∨ L.regionDist r₁ r₂ < smallestOddPrimeFactor k)
    (c : ColorConfig L (k : ℕ∞)) :
    ∃! p : PushPattern L (k : ℕ∞), IsSolvingPattern G c p ∧ p r₁ = 0 ∧ p r₂ = 0 := by
  rcases h with ⟨m, rfl⟩ | hdist
  · have hm : 1 ≤ m := by rcases m with _ | m <;> [omega; omega]
    exact existsUnique_solvingPattern_two_pow_shaded_unshaded hKnot hRed hSh hm G hr₁ hr₂ c
  · exact existsUnique_solvingPattern_lt_smallestOddPrimeFactor hKnot hRed hSh hk G hr₁ hr₂ hdist c

end PrimeBoundSolvability

/-! ### Figure-eight ($4_1$) negative alternating-sign benchmark and $d(r_1, r_2) = p$ sharpness -/

section FigureEightSharpness

open BraidGroup

private abbrev fig8Word : BraidWord 3 := [(0, 1), (1, -1), (0, 1), (1, -1)]

/-- The standard $4$-crossing oriented planar-diagram code of the figure-eight knot $4_1$,
obtained as the closure of the three-strand braid word `[(0, 1), (1, -1), (0, 1), (1, -1)]`. -/
def figureEightCode : OrientedPDCode 4 := BraidWord.closure (n := 3) fig8Word

/-- Defining equation for `figureEightCode`. -/
theorem figureEightCode_def :
    figureEightCode = BraidWord.closure (n := 3) [(0, 1), (1, -1), (0, 1), (1, -1)] := by rfl

private def fig8MatchingMap : Fin 4 × Fin 4 → Fin 4 × Fin 4 := fun p ↦
  if p.1 = 0 then
    if p.2 = 0 then (3, 2) else if p.2 = 1 then (1, 3) else if p.2 = 2 then (2, 3) else (2, 2)
  else if p.1 = 1 then
    if p.2 = 0 then (3, 1) else if p.2 = 1 then (3, 0) else if p.2 = 2 then (2, 0) else (0, 1)
  else if p.1 = 2 then
    if p.2 = 0 then (1, 2) else if p.2 = 1 then (3, 3) else if p.2 = 2 then (0, 3) else (0, 2)
  else
    if p.2 = 0 then (1, 1) else if p.2 = 1 then (1, 0) else if p.2 = 2 then (0, 0) else (2, 1)

private theorem fig8_crossing (c : Fin 4) (s : Fin 4) :
    figureEightCode.toPDCode.crossing c s = PDCode.crossingSlotEquiv 4 (c, s) :=
  fig8Word.crossing_closure c s

private theorem fig8_crossingsAt :
    fig8Word.crossingsAt 0 = [0, 2] ∧ fig8Word.crossingsAt 1 = [0, 1, 2, 3] ∧
      fig8Word.crossingsAt 2 = [1, 3] := by
  refine ⟨?_, ?_, ?_⟩ <;>
    (rw [BraidWord.crossingsAt_cons, BraidWord.crossingsAt_cons, BraidWord.crossingsAt_cons,
       BraidWord.crossingsAt_cons, BraidWord.crossingsAt_nil]; simp [Fin.ext_iff])

private theorem fig8_crossinglessComponentCount :
    figureEightCode.crossinglessComponentCount = 0 := by
  obtain ⟨h0, h1, h2⟩ := fig8_crossingsAt
  rw [figureEightCode_def, BraidWord.crossinglessComponentCount_closure, Finset.card_eq_zero,
    Finset.filter_eq_empty_iff]
  intro p _; fin_cases p <;> simp [h0, h1, h2]

private def fig8MatchingPerm : Perm (Fin 4 × Fin 4) :=
  ⟨fig8MatchingMap, fig8MatchingMap, by decide, by decide⟩

private theorem fig8_edgePair_eq :
    figureEightCode.edgePair = PerfectMatching.congr (PDCode.crossingSlotEquiv 4)
      (PerfectMatching.mk fig8MatchingPerm (by decide) (by decide)) := by
  obtain ⟨h0, h1, h2⟩ := fig8_crossingsAt
  have hs0 (k : Fin 4) (hk : fig8Word[k.1].1 = 0) : strand fig8Word[k.1].1 = 0 :=
    Fin.ext (by simp [hk])
  have hs1 (k : Fin 4) (hk : fig8Word[k.1].1 = 1) : strand fig8Word[k.1].1 = 1 :=
    Fin.ext (by simp [hk])
  have hss0 (k : Fin 4) (hk : fig8Word[k.1].1 = 0) : strandSucc fig8Word[k.1].1 = 1 :=
    Fin.ext (by simp [hk])
  have hss1 (k : Fin 4) (hk : fig8Word[k.1].1 = 1) : strandSucc fig8Word[k.1].1 = 2 :=
    Fin.ext (by simp [hk])
  refine fig8Word.edgePair_closure_eq_of_outgoingSlot fun j p hj ↦ ?_
  have hlhs := fig8Word.edgePair_closure_outgoingSlot hj
  simp only [BraidWord.crossing_closure] at hlhs; rw [hlhs]
  change (PDCode.crossingSlotEquiv 4)
      ((fig8Word.nextCrossing p) j, fig8Word.incomingSlot ((fig8Word.nextCrossing p) j) p) =
    (PerfectMatching.congr (PDCode.crossingSlotEquiv 4)
      (PerfectMatching.mk fig8MatchingPerm (by decide) (by decide))).val
      ((PDCode.crossingSlotEquiv 4) (j, fig8Word.outgoingSlot j p))
  rw [PerfectMatching.congr_val_apply, Equiv.symm_apply_apply, PerfectMatching.val_mk]
  have hj_cases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by fin_cases j <;> simp
  rcases fig8Word.mem_crossingsAt.mp hj with rfl | rfl
  · rw [fig8Word.outgoingSlot_strand]
    rcases hj_cases with rfl | rfl | rfl | rfl
    · rw [hs0 0 rfl, show fig8Word.nextCrossing 0 0 = 2 by
        rw [BraidWord.nextCrossing_def, h0]; decide, ← hs0 2 rfl, fig8Word.incomingSlot_strand]; rfl
    · rw [hs1 1 rfl, show fig8Word.nextCrossing 1 1 = 2 by
        rw [BraidWord.nextCrossing_def, h1]; decide, ← hss0 2 rfl,
        fig8Word.incomingSlot_strandSucc]; rfl
    · rw [hs0 2 rfl, show fig8Word.nextCrossing 0 2 = 0 by
        rw [BraidWord.nextCrossing_def, h0]; decide, ← hs0 0 rfl, fig8Word.incomingSlot_strand]; rfl
    · rw [hs1 3 rfl, show fig8Word.nextCrossing 1 3 = 0 by
        rw [BraidWord.nextCrossing_def, h1]; decide, ← hss0 0 rfl,
        fig8Word.incomingSlot_strandSucc]; rfl
  · rw [fig8Word.outgoingSlot_strandSucc]
    rcases hj_cases with rfl | rfl | rfl | rfl
    · rw [hss0 0 rfl, show fig8Word.nextCrossing 1 0 = 1 by
        rw [BraidWord.nextCrossing_def, h1]; decide, ← hs1 1 rfl, fig8Word.incomingSlot_strand]; rfl
    · rw [hss1 1 rfl, show fig8Word.nextCrossing 2 1 = 3 by
        rw [BraidWord.nextCrossing_def, h2]; decide, ← hss1 3 rfl,
        fig8Word.incomingSlot_strandSucc]; rfl
    · rw [hss0 2 rfl, show fig8Word.nextCrossing 1 2 = 3 by
        rw [BraidWord.nextCrossing_def, h1]; decide, ← hs1 3 rfl, fig8Word.incomingSlot_strand]; rfl
    · rw [hss1 3 rfl, show fig8Word.nextCrossing 2 3 = 1 by
        rw [BraidWord.nextCrossing_def, h2]; decide, ← hss1 1 rfl,
        fig8Word.incomingSlot_strandSucc]; rfl

private theorem fig8_edgePair_apply (c : Fin 4) (s : Fin 4) :
    figureEightCode.toPDCode.edgePair.val (PDCode.crossingSlotEquiv 4 (c, s)) =
      PDCode.crossingSlotEquiv 4 (fig8MatchingMap (c, s)) := by
  rw [fig8_edgePair_eq, PerfectMatching.congr_val_apply, Equiv.symm_apply_apply,
    PerfectMatching.val_mk]; rfl

private theorem fig8_facePerm_apply (c : Fin 4) (s : Fin 4) :
    figureEightCode.toPDCode.facePerm (PDCode.crossingSlotEquiv 4 (c, s)) =
      PDCode.crossingSlotEquiv 4 (fig8MatchingMap (c, s + 1)) := by
  have hr : figureEightCode.toPDCode.crossingRotation (PDCode.crossingSlotEquiv 4 (c, s)) =
      PDCode.crossingSlotEquiv 4 (c, s + 1) := by
    rw [← fig8_crossing, ← fig8_crossing]
    exact figureEightCode.toPDCode.crossingRotation_apply_crossing c s
  rw [PDCode.facePerm_apply, hr, fig8_edgePair_apply]

private theorem fig8_componentPerm_apply (c : Fin 4) (s : Fin 4) :
    figureEightCode.toPDCode.componentPerm (PDCode.crossingSlotEquiv 4 (c, s)) =
      PDCode.crossingSlotEquiv 4 ((fig8MatchingMap (c, s)).1, (fig8MatchingMap (c, s)).2 + 2) := by
  rw [PDCode.componentPerm_apply, fig8_edgePair_apply]
  obtain ⟨c', s'⟩ := fig8MatchingMap (c, s)
  rw [← fig8_crossing, figureEightCode.toPDCode.crossingTurn_apply_crossing, fig8_crossing]

private def fig8CompMap (p : Fin 4 × Fin 4) : Fin 4 × Fin 4 :=
  ((fig8MatchingMap p).1, (fig8MatchingMap p).2 + 2)

/-- `figureEightCode` has `1` link component (it presents a knot). -/
theorem figureEightCode_componentCount : figureEightCode.toPDCode.componentCount = 1 := by
  have hpow (k : ℕ) (p : Fin 4 × Fin 4) :
      (figureEightCode.toPDCode.componentPerm ^ k) (PDCode.crossingSlotEquiv 4 p) =
        PDCode.crossingSlotEquiv 4 (fig8CompMap^[k] p) := by
    induction k generalizing p with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ', Perm.mul_apply, ih, fig8_componentPerm_apply, Function.iterate_succ_apply']
      rfl
  have hcov (p : Fin 4 × Fin 4) :
      ∃ k : Fin 8, fig8CompMap^[k.val] (0, 0) = p ∨ fig8CompMap^[k.val] (0, 2) = p := by
    rcases p with ⟨c, s⟩; fin_cases c <;> fin_cases s <;> decide
  let qMap : Bool → Quotient (SameCycle.setoid figureEightCode.toPDCode.componentPerm) :=
    fun b ↦ Quotient.mk _ (PDCode.crossingSlotEquiv 4 (if b then (0, 2) else (0, 0)))
  have hsurj : Function.Surjective qMap := Quotient.ind fun h ↦ by
    obtain ⟨p, rfl⟩ := (PDCode.crossingSlotEquiv 4).surjective h
    obtain ⟨k, hk | hk⟩ := hcov p
    · refine ⟨false, Quotient.sound ⟨k.val, ?_⟩⟩
      rw [zpow_natCast, hpow]
      simpa using congrArg (PDCode.crossingSlotEquiv 4) hk
    · refine ⟨true, Quotient.sound ⟨k.val, ?_⟩⟩
      rw [zpow_natCast, hpow]
      simpa using congrArg (PDCode.crossingSlotEquiv 4) hk
  have horb_le : orbitCount figureEightCode.toPDCode.componentPerm ≤ 2 := by
    rw [orbitCount_def, ← Fintype.card_bool, ← Nat.card_eq_fintype_card]
    exact Nat.card_le_card_of_surjective qMap hsurj
  have htwo := figureEightCode.toPDCode.two_mul_crossingComponentCount
  have hpos : 0 < figureEightCode.toPDCode.componentCount := fig8Word.componentCount_closure_pos
  rw [PDCode.componentCount_eq, fig8_crossinglessComponentCount, add_zero] at hpos ⊢
  omega

private def fig8SlotFaceId : Fin 4 × Fin 4 → Fin 6 := fun p ↦
  if p = (0, 0) ∨ p = (1, 3) ∨ p = (3, 1) then 0
  else if p = (0, 1) ∨ p = (2, 3) ∨ p = (1, 2) then 1
  else if p = (0, 2) ∨ p = (2, 2) then 2
  else if p = (0, 3) ∨ p = (3, 2) ∨ p = (2, 1) then 3
  else if p = (1, 0) ∨ p = (3, 0) then 4
  else 5

private def fig8FaceRep : Fin 6 → Fin 4 × Fin 4
  | 0 => (0, 0) | 1 => (0, 1) | 2 => (0, 2) | 3 => (0, 3) | 4 => (1, 0) | 5 => (1, 1)

private theorem fig8SlotFaceId_facePerm (h : Fin (4 * 4)) :
    fig8SlotFaceId ((PDCode.crossingSlotEquiv 4).symm (figureEightCode.toPDCode.facePerm h)) =
      fig8SlotFaceId ((PDCode.crossingSlotEquiv 4).symm h) := by
  obtain ⟨⟨c, s⟩, rfl⟩ := (PDCode.crossingSlotEquiv 4).surjective h
  rw [fig8_facePerm_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  fin_cases c <;> fin_cases s <;> decide

private noncomputable def fig8FaceLift : figureEightCode.toPDCode.Face → Fin 6 :=
  PDCode.faceLift figureEightCode.toPDCode
    (fun h ↦ fig8SlotFaceId ((PDCode.crossingSlotEquiv 4).symm h))
    (fun x y hxy ↦ by
      obtain ⟨m, hm⟩ := hxy.exists_nat_pow_eq
      clear hxy
      subst hm
      induction m generalizing x with
      | zero => rfl
      | succ m ih =>
        rw [pow_succ', Perm.mul_apply, fig8SlotFaceId_facePerm]
        exact ih x)

private theorem fig8FaceLift_bijective : Function.Bijective fig8FaceLift := by
  let inv : Fin 6 → figureEightCode.toPDCode.Face :=
    fun k ↦ figureEightCode.toPDCode.face (PDCode.crossingSlotEquiv 4 (fig8FaceRep k))
  have hright : Function.RightInverse inv fig8FaceLift := fun k ↦ by
    dsimp only [inv, fig8FaceLift]
    rw [PDCode.faceLift_face, Equiv.symm_apply_apply]; fin_cases k <;> decide
  have hleft : Function.LeftInverse inv fig8FaceLift :=
    figureEightCode.toPDCode.face_surjective.forall.mpr fun h ↦ by
      obtain ⟨⟨c, s⟩, rfl⟩ := (PDCode.crossingSlotEquiv 4).surjective h
      dsimp only [inv, fig8FaceLift]
      rw [PDCode.faceLift_face, Equiv.symm_apply_apply, PDCode.face_eq_face_iff]
      let fpMap (p : Fin 4 × Fin 4) : Fin 4 × Fin 4 := fig8MatchingMap (p.1, p.2 + 1)
      have hcyc : (c, s) = fig8FaceRep (fig8SlotFaceId (c, s)) ∨
          (c, s) = fpMap (fig8FaceRep (fig8SlotFaceId (c, s))) ∨
          (c, s) = fpMap (fpMap (fig8FaceRep (fig8SlotFaceId (c, s)))) := by
        fin_cases c <;> fin_cases s <;> decide
      rcases hcyc with heq | heq | heq
      · exact ⟨0, by simp [heq.symm]⟩
      · refine ⟨1, ?_⟩
        dsimp only [fpMap] at heq
        rw [zpow_one, fig8_facePerm_apply, ← heq]
      · refine ⟨2, ?_⟩
        dsimp only [fpMap] at heq
        rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast, sq, Perm.mul_apply,
          fig8_facePerm_apply, fig8_facePerm_apply, ← heq]
  exact ⟨hleft.injective, hright.surjective⟩

/-- `figureEightCode` is planar on $S^2$. -/
theorem figureEightCode_isPlanar : figureEightCode.toPDCode.IsPlanar := by
  have hc1 : figureEightCode.toPDCode.crossingComponentCount = 1 := by
    have h := figureEightCode_componentCount
    rw [PDCode.componentCount_eq, fig8_crossinglessComponentCount, add_zero] at h; exact h
  have hconn :=
    figureEightCode.toPDCode.isConnected_toPermutationTriple_of_crossingComponentCount_eq_one hc1
  refine (figureEightCode.toPDCode.isPlanar_iff_faceCount_eq_of_isConnected hconn).mpr ?_
  rw [← PDCode.card_face_eq_faceCount,
    Fintype.card_congr (Equiv.ofBijective _ fig8FaceLift_bijective), Fintype.card_fin]

/-- `figureEightCode` is reduced (has no nugatory crossings). -/
theorem figureEightCode_isReduced : figureEightCode.toPDCode.IsReduced := by
  rw [PDCode.isReduced_iff]; intro v
  rw [PDCode.isNugatoryCrossing_iff, ← fig8FaceLift_bijective.1.eq_iff,
    ← fig8FaceLift_bijective.1.eq_iff]
  simp only [fig8FaceLift, fig8_crossing, PDCode.faceLift_face, Equiv.symm_apply_apply]
  revert v; decide

/-- Canonical $4$-crossing planar knot diagram of the amphicheiral figure-eight knot $4_1$. -/
noncomputable def figureEightPlanarDiagram : PlanarLinkDiagram 4 :=
  PlanarLinkDiagram.ofPlanarKnot figureEightCode.toPDCode
    figureEightCode_isPlanar figureEightCode_componentCount

/-- Defining equation for `figureEightPlanarDiagram`. -/
theorem figureEightPlanarDiagram_def :
    figureEightPlanarDiagram =
      PlanarLinkDiagram.ofPlanarKnot figureEightCode.toPDCode
        figureEightCode_isPlanar figureEightCode_componentCount := by rfl

/-- `figureEightPlanarDiagram` is a knot diagram. -/
theorem figureEightPlanarDiagram_isKnotDiagram : figureEightPlanarDiagram.IsKnotDiagram :=
  PlanarLinkDiagram.isKnotDiagram_ofPlanarKnot _ _ _

/-- `figureEightPlanarDiagram` is a reduced diagram (all four crossings are irreducible). -/
theorem figureEightPlanarDiagram_isReduced : figureEightPlanarDiagram.IsReduced :=
  figureEightCode_isReduced

/-- `figureEightPlanarDiagram` divides $S^2$ into `6` regions. -/
theorem figureEightPlanarDiagram_card_region : Fintype.card figureEightPlanarDiagram.Region = 6 :=
  PlanarLinkDiagram.card_region_of_isKnotDiagram figureEightPlanarDiagram_isKnotDiagram

/-- Canonical bijection between the `6` regions of `figureEightPlanarDiagram` and `Fin 6`,
sending the two bigons to `2` and `4` and the four triangles to `0`, `1`, `3`, and `5`. -/
noncomputable def figureEightRegionEquiv : figureEightPlanarDiagram.Region ≃ Fin 6 :=
  (figureEightPlanarDiagram.faceEquivRegion_of_isKnotDiagram
    figureEightPlanarDiagram_isKnotDiagram (by decide)).symm.trans
    (Equiv.ofBijective fig8FaceLift fig8FaceLift_bijective)

private theorem figureEightRegionEquiv_regionOfLocal (h : Fin (4 * 4)) :
    figureEightRegionEquiv (figureEightPlanarDiagram.regionOfLocal
      (.inl (figureEightPlanarDiagram.code.face h))) =
      fig8SlotFaceId ((PDCode.crossingSlotEquiv 4).symm h) := by
  let eFR := figureEightPlanarDiagram.faceEquivRegion_of_isKnotDiagram
    figureEightPlanarDiagram_isKnotDiagram (by decide)
  change fig8FaceLift (eFR.symm (eFR (figureEightPlanarDiagram.code.face h))) = _
  rw [eFR.symm_apply_apply]
  exact PDCode.faceLift_face (n := 4) figureEightCode.toPDCode _ _ h

private theorem figureEightRegionEquiv_cornerRegion (c : Fin 4) (s : Fin 4) :
    figureEightRegionEquiv (figureEightPlanarDiagram.cornerRegion c s) = fig8SlotFaceId (c, s) := by
  rw [PlanarLinkDiagram.cornerRegion_def, figureEightRegionEquiv_regionOfLocal,
    show figureEightPlanarDiagram.code.crossing c s = PDCode.crossingSlotEquiv 4 (c, s) from
      fig8_crossing c s, Equiv.symm_apply_apply]

private theorem fig8_face_eq_iff (h₁ h₂ : Fin (4 * 4)) :
    figureEightPlanarDiagram.code.face h₁ = figureEightPlanarDiagram.code.face h₂ ↔
      fig8SlotFaceId ((PDCode.crossingSlotEquiv 4).symm h₁) =
        fig8SlotFaceId ((PDCode.crossingSlotEquiv 4).symm h₂) := by
  have heq : ∀ h : Fin (4 * 4),
      fig8FaceLift (figureEightCode.toPDCode.face h) =
        fig8SlotFaceId ((PDCode.crossingSlotEquiv 4).symm h) :=
    fun h ↦ PDCode.faceLift_face (n := 4) figureEightCode.toPDCode _ _ h
  change figureEightCode.toPDCode.face h₁ = figureEightCode.toPDCode.face h₂ ↔ _
  rw [← fig8FaceLift_bijective.1.eq_iff, heq h₁, heq h₂]

/-- Explicit checkerboard shading on `figureEightPlanarDiagram`, coloring the bigon at corner
`(0, 2)` and the two triangles at `(0, 0)` and `(1, 1)` with `true` (shaded), and the remaining
bigon and two triangles with `false` (unshaded). -/
noncomputable def figureEightShading (r : figureEightPlanarDiagram.Region) : Bool :=
  let id := figureEightRegionEquiv r
  decide (id = 0 ∨ id = 2 ∨ id = 5)

/-- Defining equation for `figureEightShading`. -/
theorem figureEightShading_def (r : figureEightPlanarDiagram.Region) :
    figureEightShading r =
      decide (figureEightRegionEquiv r = 0 ∨ figureEightRegionEquiv r = 2 ∨
        figureEightRegionEquiv r = 5) := by rfl

/-- `figureEightShading` is a checkerboard shading of `figureEightPlanarDiagram`, under standard
Lean axioms. -/
theorem figureEightPlanarDiagram_isCheckerboardShading :
    figureEightPlanarDiagram.IsCheckerboardShading figureEightShading := by
  rintro r₁ r₂ ⟨e, he⟩; rcases e with e' | l
  · obtain ⟨h, rfl⟩ := figureEightPlanarDiagram.code.edge_surjective e'
    obtain ⟨⟨c, s⟩, rfl⟩ := (PDCode.crossingSlotEquiv 4).surjective h
    have hep : figureEightPlanarDiagram.code.edgePair.val (PDCode.crossingSlotEquiv 4 (c, s)) =
        PDCode.crossingSlotEquiv 4 (fig8MatchingMap (c, s)) := fig8_edgePair_apply c s
    rw [PlanarLinkDiagram.edgeRegions_inl_edge, Sym2.eq_iff] at he
    rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      · rw [figureEightShading_def, figureEightShading_def, figureEightRegionEquiv_regionOfLocal,
          figureEightRegionEquiv_regionOfLocal, hep, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
        fin_cases c <;> fin_cases s <;> decide
  · exact Fin.elim0 (fig8_crossinglessComponentCount ▸ l)

private theorem card_halfEdges_fig8_face (c : Fin 4) (s : Fin 4) :
    Fintype.card {h : Fin (4 * 4) //
      figureEightPlanarDiagram.code.face h =
        figureEightPlanarDiagram.code.face (PDCode.crossingSlotEquiv 4 (c, s))} =
      Fintype.card {p : Fin 4 × Fin 4 // fig8SlotFaceId p = fig8SlotFaceId (c, s)} :=
  Fintype.card_congr
    { toFun h := ⟨(PDCode.crossingSlotEquiv 4).symm h.1, by
        simpa using (fig8_face_eq_iff h.1 (PDCode.crossingSlotEquiv 4 (c, s))).mp h.2⟩
      invFun p := ⟨PDCode.crossingSlotEquiv 4 p.1, by
        rw [fig8_face_eq_iff, Equiv.symm_apply_apply, Equiv.symm_apply_apply]; exact p.2⟩
      left_inv h := Subtype.ext ((PDCode.crossingSlotEquiv 4).apply_symm_apply h.1)
      right_inv p := Subtype.ext ((PDCode.crossingSlotEquiv 4).symm_apply_apply p.1) }

/-- The $4$-crossing reduced diagram `figureEightPlanarDiagram` of the figure-eight knot $4_1$ is
not an alternating sign diagram (each checkerboard class contains two triangular odd-degree
regions), under standard Lean axioms. -/
theorem not_isAlternatingSignDiagram_figureEightPlanarDiagram :
    ¬ figureEightPlanarDiagram.IsAlternatingSignDiagram := by
  have hnot_false : ¬ figureEightPlanarDiagram.IsAlternatingShadingSubset
      figureEightShading false := by
    rw [PlanarLinkDiagram.isAlternatingShadingSubset_false_iff_even_boundary
      figureEightPlanarDiagram_isCheckerboardShading]
    intro hall
    have hev := hall (figureEightPlanarDiagram.code.face (PDCode.crossingSlotEquiv 4 (0, 0))) (by
      rw [figureEightShading_def, figureEightRegionEquiv_regionOfLocal, Equiv.symm_apply_apply]
      decide)
    rw [card_halfEdges_fig8_face 0 0, show Fintype.card {p : Fin 4 × Fin 4 //
      fig8SlotFaceId p = fig8SlotFaceId (0, 0)} = 3 by decide] at hev
    exact absurd hev (by decide)
  have hnot_true : ¬ figureEightPlanarDiagram.IsAlternatingShadingSubset
      figureEightShading true := by
    rw [PlanarLinkDiagram.isAlternatingShadingSubset_true_iff_even_boundary
      figureEightPlanarDiagram_isCheckerboardShading]
    intro hall
    have hev := hall (figureEightPlanarDiagram.code.face (PDCode.crossingSlotEquiv 4 (0, 1))) (by
      rw [figureEightShading_def, figureEightRegionEquiv_regionOfLocal, Equiv.symm_apply_apply]
      decide)
    rw [card_halfEdges_fig8_face 0 1, show Fintype.card {p : Fin 4 × Fin 4 //
      fig8SlotFaceId p = fig8SlotFaceId (0, 1)} = 3 by decide] at hev
    exact absurd hev (by decide)
  rw [PlanarLinkDiagram.isAlternatingSignDiagram_iff]
  rintro ⟨shaded, target, hSh, hAlt⟩
  rcases figureEightPlanarDiagram_isCheckerboardShading.eq_or_eq_flip hSh with rfl | rfl
  · cases target <;> [exact hnot_false hAlt; exact hnot_true hAlt]
  · cases target
    · exact hnot_true ((figureEightPlanarDiagram.isAlternatingShadingSubset_flip_iff
        figureEightShading true).mp hAlt)
    · exact hnot_false ((figureEightPlanarDiagram.isAlternatingShadingSubset_flip_iff
        figureEightShading false).mp hAlt)

/-- Nonzero null pattern over $\mathbb{Z}_3$ on `figureEightPlanarDiagram` assigning `0` to the two
opposite-shaded bigon regions (at dual distance `3`) and `1` to the four triangular regions. -/
noncomputable def figureEightSharpNullPattern : PushPattern figureEightPlanarDiagram 3 :=
  fun r ↦ if figureEightRegionEquiv r = 2 ∨ figureEightRegionEquiv r = 4 then 0 else 1

/-- Defining equation for `figureEightSharpNullPattern`. -/
theorem figureEightSharpNullPattern_def (r : figureEightPlanarDiagram.Region) :
    figureEightSharpNullPattern r =
      if figureEightRegionEquiv r = 2 ∨ figureEightRegionEquiv r = 4 then 0 else 1 := by rfl

/-- Sharpness of the distance bound `L.regionDist r₁ r₂ < smallestOddPrimeFactor k` at `k = 3`
(`smallestOddPrimeFactor 3 = 3`) on `figureEightPlanarDiagram`: the shaded bigon `r₁` and unshaded
bigon `r₂` have `regionDist r₁ r₂ = 3` and admit the nonzero null pattern
`figureEightSharpNullPattern` vanishing on both `r₁` and `r₂` in every $3$-color game version
(in particular `GameVersion.standard figureEightPlanarDiagram 3`), under standard Lean axioms. -/
theorem exists_sharpness_smallestOddPrimeFactor_figureEight :
    smallestOddPrimeFactor 3 = 3 ∧
    ∃ (shaded : figureEightPlanarDiagram.Region → Bool)
      (r₁ r₂ : figureEightPlanarDiagram.Region)
      (ℓ : PushPattern figureEightPlanarDiagram 3),
      figureEightPlanarDiagram.IsCheckerboardShading shaded ∧
      shaded r₁ = true ∧ shaded r₂ = false ∧
      figureEightPlanarDiagram.regionDist r₁ r₂ = 3 ∧
      ℓ ≠ 0 ∧ ℓ r₁ = 0 ∧ ℓ r₂ = 0 ∧
      ∀ G : GameVersion figureEightPlanarDiagram 3,
        IsNullPattern (gameMatrix G) ℓ ∧
        ¬ (∃! p : PushPattern figureEightPlanarDiagram 3,
          IsSolvingPattern G (offColorConfig figureEightPlanarDiagram 3) p ∧
            p r₁ = 0 ∧ p r₂ = 0) := by
  have hp3 : smallestOddPrimeFactor 3 = 3 := by
    have hnot2 : ¬ ∃ m : ℕ, 3 = 2 ^ m := fun ⟨m, hm⟩ ↦ by
      rcases m with _ | _ | m
      · omega
      · omega
      · have hle := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : 2 ≤ m + 2)
        omega
    have hp := smallestOddPrimeFactor_prime hnot2
    exact (Nat.dvd_prime Nat.prime_three).mp smallestOddPrimeFactor_dvd |>.resolve_left hp.ne_one
  let r₁ : figureEightPlanarDiagram.Region := figureEightPlanarDiagram.cornerRegion 0 2
  let r₂ : figureEightPlanarDiagram.Region := figureEightPlanarDiagram.cornerRegion 1 0
  have hid₁ : figureEightRegionEquiv r₁ = 2 := by rw [figureEightRegionEquiv_cornerRegion]; decide
  have hid₂ : figureEightRegionEquiv r₂ = 4 := by rw [figureEightRegionEquiv_cornerRegion]; decide
  have hsh₁ : figureEightShading r₁ = true := by rw [figureEightShading_def, hid₁]; decide
  have hsh₂ : figureEightShading r₂ = false := by rw [figureEightShading_def, hid₂]; decide
  have hnadj : ¬ figureEightPlanarDiagram.RegionAdj r₁ r₂ := by
    rintro ⟨e, he⟩; rcases e with e' | l
    · obtain ⟨h, rfl⟩ := figureEightPlanarDiagram.code.edge_surjective e'
      obtain ⟨⟨c, s⟩, rfl⟩ := (PDCode.crossingSlotEquiv 4).surjective h
      have hep : figureEightPlanarDiagram.code.edgePair.val
          (PDCode.crossingSlotEquiv 4 (c, s)) =
          PDCode.crossingSlotEquiv 4 (fig8MatchingMap (c, s)) := fig8_edgePair_apply c s
      rw [PlanarLinkDiagram.edgeRegions_inl_edge, Sym2.eq_iff] at he
      rcases he with ⟨he1, he2⟩ | ⟨he1, he2⟩
      · have h1 := congrArg figureEightRegionEquiv he1
        have h2 := congrArg figureEightRegionEquiv he2
        rw [figureEightRegionEquiv_regionOfLocal, Equiv.symm_apply_apply, hid₁] at h1
        rw [hep, figureEightRegionEquiv_regionOfLocal, Equiv.symm_apply_apply, hid₂] at h2
        have hpair : fig8SlotFaceId (c, s) = 2 ∧ fig8SlotFaceId (fig8MatchingMap (c, s)) = 4 :=
          ⟨h1, h2⟩
        revert hpair; fin_cases c <;> fin_cases s <;> decide
      · have h1 := congrArg figureEightRegionEquiv he1
        have h2 := congrArg figureEightRegionEquiv he2
        rw [figureEightRegionEquiv_regionOfLocal, Equiv.symm_apply_apply, hid₂] at h1
        rw [hep, figureEightRegionEquiv_regionOfLocal, Equiv.symm_apply_apply, hid₁] at h2
        have hpair : fig8SlotFaceId (c, s) = 4 ∧ fig8SlotFaceId (fig8MatchingMap (c, s)) = 2 :=
          ⟨h1, h2⟩
        revert hpair; fin_cases c <;> fin_cases s <;> decide
    · exact Fin.elim0 (fig8_crossinglessComponentCount ▸ l)
  have hdist3 : figureEightPlanarDiagram.regionDist r₁ r₂ = 3 := by
    have hsh_ne : figureEightShading r₁ ≠ figureEightShading r₂ := by
      rw [hsh₁, hsh₂]; decide
    have hodd : Odd (figureEightPlanarDiagram.regionDist r₁ r₂) :=
      figureEightPlanarDiagram.odd_regionDist_of_shaded_ne
        figureEightPlanarDiagram_isCheckerboardShading hsh_ne
    have hne1 : figureEightPlanarDiagram.regionDist r₁ r₂ ≠ 1 :=
      mt figureEightPlanarDiagram.regionDist_eq_one_iff.mp hnadj
    have ha1 : figureEightPlanarDiagram.dualGraph.Adj r₁
        (figureEightPlanarDiagram.cornerRegion 0 1) :=
      figureEightPlanarDiagram.dualGraph_adj.mpr
        (figureEightPlanarDiagram.regionAdj_symm
          (figureEightPlanarDiagram.regionAdj_cornerRegion_succ 0 1))
    have ha2 : figureEightPlanarDiagram.dualGraph.Adj
        (figureEightPlanarDiagram.cornerRegion 0 1)
        (figureEightPlanarDiagram.cornerRegion 0 0) :=
      figureEightPlanarDiagram.dualGraph_adj.mpr
        (figureEightPlanarDiagram.regionAdj_symm
          (figureEightPlanarDiagram.regionAdj_cornerRegion_succ 0 0))
    have hu₀ : figureEightPlanarDiagram.cornerRegion 0 0 =
        figureEightPlanarDiagram.cornerRegion 1 3 :=
      figureEightRegionEquiv.injective (by
        rw [figureEightRegionEquiv_cornerRegion, figureEightRegionEquiv_cornerRegion]; decide)
    have ha3 : figureEightPlanarDiagram.dualGraph.Adj
        (figureEightPlanarDiagram.cornerRegion 0 0) r₂ := by
      rw [hu₀]
      exact figureEightPlanarDiagram.dualGraph_adj.mpr
        (figureEightPlanarDiagram.regionAdj_cornerRegion_succ 1 3)
    have hle3 : figureEightPlanarDiagram.regionDist r₁ r₂ ≤ 3 := by
      rw [figureEightPlanarDiagram.regionDist_def]
      exact SimpleGraph.dist_le (.cons ha1 (.cons ha2 (.cons ha3 .nil)))
    obtain ⟨m, hm⟩ := hodd
    omega
  have hℓ_ne : figureEightSharpNullPattern ≠ 0 := fun h0 ↦ by
    have hval := congrFun h0 (figureEightPlanarDiagram.cornerRegion 0 0)
    rw [figureEightSharpNullPattern_def, figureEightRegionEquiv_cornerRegion] at hval
    exact absurd (congrArg ZMod.val hval) (by decide)
  have hℓ₁ : figureEightSharpNullPattern r₁ = 0 := by
    rw [figureEightSharpNullPattern_def, hid₁]; simp
  have hℓ₂ : figureEightSharpNullPattern r₂ = 0 := by
    rw [figureEightSharpNullPattern_def, hid₂]; simp
  refine ⟨hp3, figureEightShading, r₁, r₂, figureEightSharpNullPattern,
    figureEightPlanarDiagram_isCheckerboardShading, hsh₁, hsh₂, hdist3, hℓ_ne, hℓ₁, hℓ₂, fun G ↦ ?_⟩
  have hnull : IsNullPattern (gameMatrix G) figureEightSharpNullPattern := by
    rw [isNullPattern_iff]; ext v
    obtain ⟨a, ha⟩ := mulVec_gameMatrix_irreducible G figureEightSharpNullPattern
      (figureEightPlanarDiagram.isReduced_iff.mp figureEightPlanarDiagram_isReduced v)
    change (gameMatrix G *ᵥ figureEightSharpNullPattern) v = 0
    have hcorners : ∑ s : Fin 4,
        figureEightSharpNullPattern (figureEightPlanarDiagram.cornerRegion v s) = 0 := by
      rw [Fin.sum_univ_four]
      simp only [figureEightSharpNullPattern_def, figureEightRegionEquiv_cornerRegion]
      change (_ : ZMod 3) = 0; fin_cases v <;> decide
    rw [ha, hcorners, mul_zero]
  refine ⟨hnull, fun ⟨p, _, hp_uniq⟩ ↦ hℓ_ne ?_⟩
  have hsol0 : IsSolvingPattern G (offColorConfig figureEightPlanarDiagram 3) 0 := by
    rw [isSolvingPattern_iff_mulVec_eq_neg, Matrix.mulVec_zero, offColorConfig_def, neg_zero]
  have hsolℓ : IsSolvingPattern G (offColorConfig figureEightPlanarDiagram 3)
      figureEightSharpNullPattern := by
    rw [isSolvingPattern_iff_mulVec_eq_neg, isNullPattern_iff.mp hnull, offColorConfig_def,
      neg_zero]
  exact (hp_uniq figureEightSharpNullPattern ⟨hsolℓ, hℓ₁, hℓ₂⟩).trans
    (hp_uniq 0 ⟨hsol0, rfl, rfl⟩).symm

end FigureEightSharpness

end Papers.arxiv_2205_03200
