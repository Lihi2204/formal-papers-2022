module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mateusz Kula, "Intersections of vertical
   lines with non-vertical lines", arXiv:2207.06230 (v1), https://arxiv.org/abs/2207.06230.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_06230.Duality
public import PaperLib.Geometry.Euclidean.SlopeDirections
public import Mathlib.Data.Set.Card

import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Parallel Line Covers `I(Q)` and Vertical-Line Intersection Duality

Formalizes the invariant $I(Q)$ from Mateusz Kula, *"Intersections of vertical lines with
non-vertical lines"* (`arXiv:2207.06230v1`, Problem at `main.tex:83-87`), together with its
normal-projection characterization, affine invariance, existence of an injective-`x` orthogonal
orientation for any finite point set, and the exact equivalence between $k \in I(Q)$ and the
existence of a vertical line meeting $\bigcup_{q \in Q} f(q)$ in $k$ points (`main.tex:99`).

## Main declarations

- `Papers.«arxiv-2207.06230».IsParallelCover`: predicate stating that `G` is a family of parallel
  lines covering `Q` such that every line in `G` intersects `Q`.
- `Papers.«arxiv-2207.06230».parallelCoverSizes`: the set `I(Q) ⊆ ℕ` of cardinalities `|G|` of
  parallel line covers of a finite set `Q : Finset (ℝ × ℝ)`.
- `Papers.«arxiv-2207.06230».mem_parallelCoverSizes_iff_exists_normal`: `k ∈ I(Q)` if and only
  if there exists a nonzero normal vector `(a, b) ≠ 0` whose projection `p ↦ a * p.1 + b * p.2`
  takes `k` distinct values on `Q`.
- `Papers.«arxiv-2207.06230».parallelCoverSizes_map_affineEquiv`: affine invariance
  `I(T(Q)) = I(Q)`.
- `Papers.«arxiv-2207.06230».rationalRotationEquiv_zero`,
  `Papers.«arxiv-2207.06230».rationalRotationEquiv_inner`,
  `Papers.«arxiv-2207.06230».rationalRotationEquiv_dist_sq`: origin preservation, inner-product
  preservation, and Euclidean distance preservation for `rationalRotationEquiv`.
- `Papers.«arxiv-2207.06230».exists_orthogonal_injOn_fst`: every finite `Q : Finset (ℝ × ℝ)` can
  be orthogonally transformed (fixing `(0, 0)` and preserving inner products) so that no two
  points lie on the same vertical line.
- `Papers.«arxiv-2207.06230».mem_parallelCoverSizes_iff_exists_vertical_inter`: when no two
  points of `Q` lie on one vertical line, `k ∈ I(Q)` if and only if some vertical line meets
  `⋃ l ∈ Q.map dualLineEmb, l` in `k` points.

## Source correspondence

- `main.tex:83-87` (Problem & definition of `I(Q)`): `IsParallelCover`, `parallelCoverSizes`,
  `mem_parallelCoverSizes_iff_set`.
- `main.tex:98-100` (Proof of Theorem): `mem_parallelCoverSizes_iff_exists_vertical_inter`,
  `parallelCoverSizes_map_affineEquiv`, `exists_orthogonal_injOn_fst`.

## Formalization notes

None in this module.
-/

public section

namespace Papers.arxiv_2207_06230

/-- A family `G` of lines in `ℝ × ℝ` is a *parallel cover* of `Q` if all lines in `G` are
pairwise parallel, their union covers `Q`, and every line in `G` meets `Q` (`main.tex:84-85`). -/
def IsParallelCover (Q : Set (ℝ × ℝ)) (G : Set PlaneLine) : Prop :=
  (∀ l₁ ∈ G, ∀ l₂ ∈ G, AffineSubspace.Parallel l₁.1 l₂.1) ∧
    (∀ q ∈ Q, ∃ l ∈ G, q ∈ l) ∧
    (∀ l ∈ G, ((l : Set (ℝ × ℝ)) ∩ Q).Nonempty)

lemma isParallelCover_iff {Q : Set (ℝ × ℝ)} {G : Set PlaneLine} :
    IsParallelCover Q G ↔
      (∀ l₁ ∈ G, ∀ l₂ ∈ G, AffineSubspace.Parallel l₁.1 l₂.1) ∧
        (∀ q ∈ Q, ∃ l ∈ G, q ∈ l) ∧
        (∀ l ∈ G, ((l : Set (ℝ × ℝ)) ∩ Q).Nonempty) := Iff.rfl

/-- Any parallel cover `G` of a finite set `Q` is finite. -/
theorem IsParallelCover.finite {Q : Set (ℝ × ℝ)} (hQ : Q.Finite) {G : Set PlaneLine}
    (hG : IsParallelCover Q G) : G.Finite := by
  choose f hf using hG.2.2
  have := hQ.to_subtype
  let φ : {l // l ∈ G} → {q // q ∈ Q} := fun l ↦ ⟨f l.1 l.2, (hf l.1 l.2).2⟩
  have hinj : Function.Injective φ := by
    intro l₁ l₂ heq
    have hval : f l₁.1 l₁.2 = f l₂.1 l₂.2 := congrArg Subtype.val heq
    have hpar := hG.1 l₁.1 l₁.2 l₂.1 l₂.2
    have hconf := (parallel_iff_configuration_parallel l₁.1 l₂.1).mp hpar
    have hm₁ : f l₁.1 l₁.2 ∈ l₁.1 := (hf l₁.1 l₁.2).1
    have hm₂ : f l₁.1 l₁.2 ∈ l₂.1 := by rw [hval]; exact (hf l₂.1 l₂.2).1
    exact Subtype.ext (hconf.eq_of_mem hm₁ hm₂)
  exact Set.finite_coe_iff.mp (Finite.of_injective φ hinj)

/-- The set `I(Q) ⊆ ℕ` of all cardinalities `|G|` of parallel line covers `G` of `Q`
(`main.tex:87`), identified with `EuclideanGeometry.parallelCoverCardinalities Q`. -/
abbrev parallelCoverSizes (Q : Finset (ℝ × ℝ)) : Set ℕ :=
  EuclideanGeometry.parallelCoverCardinalities Q

private lemma mem_parallelCoverSizes_iff_finset {Q : Finset (ℝ × ℝ)} {k : ℕ} :
    k ∈ parallelCoverSizes Q ↔
      ∃ G : Finset PlaneLine, IsParallelCover (Q : Set (ℝ × ℝ)) (G : Set PlaneLine) ∧
        G.card = k := by
  rw [EuclideanGeometry.mem_parallelCoverCardinalities_iff]
  refine exists_congr fun G ↦ ?_
  simp only [IsParallelCover, Finset.mem_coe, parallel_iff_configuration_parallel, and_assoc]

/-- Set-theoretic equivalence for `k ∈ parallelCoverSizes Q`: `k ∈ I(Q)` iff there exists a
(necessarily finite) set `G : Set PlaneLine` satisfying `IsParallelCover Q G` with `G.ncard = k`. -/
theorem mem_parallelCoverSizes_iff_set {Q : Finset (ℝ × ℝ)} {k : ℕ} :
    k ∈ parallelCoverSizes Q ↔
      ∃ G : Set PlaneLine, IsParallelCover (Q : Set (ℝ × ℝ)) G ∧ G.ncard = k := by
  classical
  rw [mem_parallelCoverSizes_iff_finset]
  refine ⟨?_, ?_⟩
  · rintro ⟨G, hG, rfl⟩
    exact ⟨(G : Set PlaneLine), hG, Set.ncard_coe_finset G⟩
  · rintro ⟨G, hG, rfl⟩
    have hfin : G.Finite := hG.finite Q.finite_toSet
    refine ⟨hfin.toFinset, ?_, ?_⟩
    · simpa using hG
    · rw [← Set.ncard_coe_finset, hfin.coe_toFinset]

/-- Characterization of `I(Q)` via normal projections (`main.tex:84-87`): `k ∈ I(Q)` iff there
exists a nonzero vector `u = (a, b) ≠ 0` such that `p ↦ a * p.1 + b * p.2` takes `k` distinct
values on `Q`. -/
theorem mem_parallelCoverSizes_iff_exists_normal {Q : Finset (ℝ × ℝ)} {k : ℕ} :
    k ∈ parallelCoverSizes Q ↔
      ∃ u : ℝ × ℝ, u ≠ 0 ∧ (Q.image (fun p ↦ u.1 * p.1 + u.2 * p.2)).card = k :=
  EuclideanGeometry.mem_parallelCoverCardinalities_iff_exists_normal

/-- Affine invariance of `parallelCoverSizes`: for any invertible affine transformation
`e : (ℝ × ℝ) ≃ᵃ[ℝ] (ℝ × ℝ)`, `I(e(Q)) = I(Q)` (`main.tex:99`). -/
theorem parallelCoverSizes_map_affineEquiv (e : (ℝ × ℝ) ≃ᵃ[ℝ] (ℝ × ℝ)) (Q : Finset (ℝ × ℝ)) :
    parallelCoverSizes (Q.map e.toEquiv.toEmbedding) = parallelCoverSizes Q := by
  classical
  ext k
  simp only [mem_parallelCoverSizes_iff_exists_normal]
  refine ⟨?_, ?_⟩
  · rintro ⟨u, hu, hcard⟩
    let L : (ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ) := e.linear
    let u' : ℝ × ℝ := (u.1 * (L (1, 0)).1 + u.2 * (L (1, 0)).2,
      u.1 * (L (0, 1)).1 + u.2 * (L (0, 1)).2)
    have hu' : u' ≠ 0 := by
      intro h0
      apply hu
      have h1 : u.1 * (L (1, 0)).1 + u.2 * (L (1, 0)).2 = 0 := congrArg Prod.fst h0
      have h2 : u.1 * (L (0, 1)).1 + u.2 * (L (0, 1)).2 = 0 := congrArg Prod.snd h0
      have hlin : ∀ v : ℝ × ℝ, u.1 * (L v).1 + u.2 * (L v).2 = 0 := by
        intro v
        have hv : v = v.1 • ((1, 0) : ℝ × ℝ) + v.2 • ((0, 1) : ℝ × ℝ) := by ext <;> simp
        rw [hv, map_add, map_smul, map_smul]
        simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        linear_combination v.1 * h1 + v.2 * h2
      have hw₁ := hlin (L.symm (1, 0))
      have hw₂ := hlin (L.symm (0, 1))
      simp only [LinearEquiv.apply_symm_apply, mul_one, mul_zero, add_zero, zero_add] at hw₁ hw₂
      exact Prod.ext hw₁ hw₂
    refine ⟨u', hu', ?_⟩
    have hshift : ∀ p : ℝ × ℝ,
        u.1 * (e p).1 + u.2 * (e p).2 =
          (u'.1 * p.1 + u'.2 * p.2) + (u.1 * (e 0).1 + u.2 * (e 0).2) := by
      intro p
      have he : e p = L (p.1 • ((1, 0) : ℝ × ℝ) + p.2 • ((0, 1) : ℝ × ℝ)) +ᵥ e 0 := by
        have hp : p = (p.1 • ((1, 0) : ℝ × ℝ) + p.2 • ((0, 1) : ℝ × ℝ)) +ᵥ (0 : ℝ × ℝ) := by
          ext <;> simp
        conv_lhs => rw [hp, AffineEquiv.map_vadd]
      rw [he, map_add, map_smul, map_smul]
      simp only [u', vadd_eq_add, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
        smul_eq_mul]
      ring
    let c₀ : ℝ := u.1 * (e 0).1 + u.2 * (e 0).2
    have himg : (Q.map e.toEquiv.toEmbedding).image (fun p ↦ u.1 * p.1 + u.2 * p.2) =
        (Q.image (fun p ↦ u'.1 * p.1 + u'.2 * p.2)).image (fun x ↦ x + c₀) := by
      ext z
      simp only [Finset.mem_image, Finset.mem_map, Function.Embedding.coeFn_mk,
        AffineEquiv.coe_toEquiv]
      refine ⟨?_, ?_⟩
      · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
        exact ⟨u'.1 * p.1 + u'.2 * p.2, ⟨p, hp, rfl⟩, (hshift p).symm⟩
      · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
        exact ⟨e p, ⟨p, hp, rfl⟩, hshift p⟩
    rw [himg, Finset.card_image_of_injective _ (add_left_injective c₀)] at hcard
    exact hcard
  · rintro ⟨u, hu, hcard⟩
    let L : (ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ) := e.linear.symm
    let u' : ℝ × ℝ := (u.1 * (L (1, 0)).1 + u.2 * (L (1, 0)).2,
      u.1 * (L (0, 1)).1 + u.2 * (L (0, 1)).2)
    have hu' : u' ≠ 0 := by
      intro h0
      apply hu
      have h1 : u.1 * (L (1, 0)).1 + u.2 * (L (1, 0)).2 = 0 := congrArg Prod.fst h0
      have h2 : u.1 * (L (0, 1)).1 + u.2 * (L (0, 1)).2 = 0 := congrArg Prod.snd h0
      have hlin : ∀ v : ℝ × ℝ, u.1 * (L v).1 + u.2 * (L v).2 = 0 := by
        intro v
        have hv : v = v.1 • ((1, 0) : ℝ × ℝ) + v.2 • ((0, 1) : ℝ × ℝ) := by ext <;> simp
        rw [hv, map_add, map_smul, map_smul]
        simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        linear_combination v.1 * h1 + v.2 * h2
      have hw₁ := hlin (L.symm (1, 0))
      have hw₂ := hlin (L.symm (0, 1))
      simp only [LinearEquiv.apply_symm_apply, mul_one, mul_zero, add_zero, zero_add] at hw₁ hw₂
      exact Prod.ext hw₁ hw₂
    refine ⟨u', hu', ?_⟩
    let c₀ : ℝ := u'.1 * (e 0).1 + u'.2 * (e 0).2
    have hshift : ∀ p : ℝ × ℝ,
        u'.1 * (e p).1 + u'.2 * (e p).2 = (u.1 * p.1 + u.2 * p.2) + c₀ := by
      intro p
      have he : e p = e.linear (p.1 • ((1, 0) : ℝ × ℝ) + p.2 • ((0, 1) : ℝ × ℝ)) +ᵥ e 0 := by
        have hp : p = (p.1 • ((1, 0) : ℝ × ℝ) + p.2 • ((0, 1) : ℝ × ℝ)) +ᵥ (0 : ℝ × ℝ) := by
          ext <;> simp
        conv_lhs => rw [hp, AffineEquiv.map_vadd]
      have hL1 : L (e.linear (1, 0)) = (1, 0) := L.apply_symm_apply (1, 0)
      have hL2 : L (e.linear (0, 1)) = (0, 1) := L.apply_symm_apply (0, 1)
      have hdot1 : u'.1 * (e.linear (1, 0)).1 + u'.2 * (e.linear (1, 0)).2 = u.1 := by
        have hv : e.linear (1, 0) =
            (e.linear (1, 0)).1 • ((1, 0) : ℝ × ℝ) +
              (e.linear (1, 0)).2 • ((0, 1) : ℝ × ℝ) := by ext <;> simp
        have hmap := congrArg L hv
        rw [hL1, map_add, map_smul, map_smul] at hmap
        have hm1 := congrArg Prod.fst hmap
        have hm2 := congrArg Prod.snd hmap
        simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
          at hm1 hm2
        dsimp [u']
        linear_combination -u.1 * hm1 - u.2 * hm2
      have hdot2 : u'.1 * (e.linear (0, 1)).1 + u'.2 * (e.linear (0, 1)).2 = u.2 := by
        have hv : e.linear (0, 1) =
            (e.linear (0, 1)).1 • ((1, 0) : ℝ × ℝ) +
              (e.linear (0, 1)).2 • ((0, 1) : ℝ × ℝ) := by ext <;> simp
        have hmap := congrArg L hv
        rw [hL2, map_add, map_smul, map_smul] at hmap
        have hm1 := congrArg Prod.fst hmap
        have hm2 := congrArg Prod.snd hmap
        simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
          at hm1 hm2
        dsimp [u']
        linear_combination -u.1 * hm1 - u.2 * hm2
      rw [he, map_add, map_smul, map_smul]
      simp only [c₀, vadd_eq_add, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
        smul_eq_mul]
      linear_combination p.1 * hdot1 + p.2 * hdot2
    have himg : (Q.map e.toEquiv.toEmbedding).image (fun p ↦ u'.1 * p.1 + u'.2 * p.2) =
        (Q.image (fun p ↦ u.1 * p.1 + u.2 * p.2)).image (fun x ↦ x + c₀) := by
      ext z
      simp only [Finset.mem_image, Finset.mem_map, Function.Embedding.coeFn_mk,
        AffineEquiv.coe_toEquiv]
      refine ⟨?_, ?_⟩
      · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
        exact ⟨u.1 * p.1 + u.2 * p.2, ⟨p, hp, rfl⟩, (hshift p).symm⟩
      · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
        exact ⟨e p, ⟨p, hp, rfl⟩, hshift p⟩
    rw [himg, Finset.card_image_of_injective _ (add_left_injective c₀), hcard]

/-- Rational orthogonal rotation `(x, y) ↦ (c * x - s * y, s * x + c * y)` with
`c = (1 - t^2) / (1 + t^2)` and `s = 2 * t / (1 + t^2)`. -/
noncomputable def rationalRotationEquiv (t : ℝ) : (ℝ × ℝ) ≃ᵃ[ℝ] (ℝ × ℝ) :=
  let c : ℝ := (1 - t ^ 2) / (1 + t ^ 2)
  let s : ℝ := (2 * t) / (1 + t ^ 2)
  { toFun := fun p ↦ (c * p.1 - s * p.2, s * p.1 + c * p.2)
    invFun := fun p ↦ (c * p.1 + s * p.2, -s * p.1 + c * p.2)
    left_inv := fun p ↦ by
      have hd : 1 + t ^ 2 ≠ 0 := by positivity
      ext <;> dsimp [c, s] <;> field_simp [hd] <;> ring
    right_inv := fun p ↦ by
      have hd : 1 + t ^ 2 ≠ 0 := by positivity
      ext <;> dsimp [c, s] <;> field_simp [hd] <;> ring
    linear :=
      { toFun := fun p ↦ (c * p.1 - s * p.2, s * p.1 + c * p.2)
        map_add' := fun p q ↦ by ext <;> dsimp <;> ring
        map_smul' := fun r p ↦ by ext <;> dsimp <;> ring
        invFun := fun p ↦ (c * p.1 + s * p.2, -s * p.1 + c * p.2)
        left_inv := fun p ↦ by
          have hd : 1 + t ^ 2 ≠ 0 := by positivity
          ext <;> dsimp [c, s] <;> field_simp [hd] <;> ring
        right_inv := fun p ↦ by
          have hd : 1 + t ^ 2 ≠ 0 := by positivity
          ext <;> dsimp [c, s] <;> field_simp [hd] <;> ring }
    map_vadd' := fun p v ↦ by ext <;> dsimp [vadd_eq_add] <;> ring }

/-- `rationalRotationEquiv t` fixes the origin `(0, 0)`. -/
@[simp] theorem rationalRotationEquiv_zero (t : ℝ) :
    rationalRotationEquiv t (0, 0) = (0, 0) := by
  simp [rationalRotationEquiv]

/-- `rationalRotationEquiv t` preserves the standard Euclidean inner product on `ℝ × ℝ`. -/
theorem rationalRotationEquiv_inner (t : ℝ) (p q : ℝ × ℝ) :
    (rationalRotationEquiv t p).1 * (rationalRotationEquiv t q).1 +
      (rationalRotationEquiv t p).2 * (rationalRotationEquiv t q).2 =
    p.1 * q.1 + p.2 * q.2 := by
  have hd : 1 + t ^ 2 ≠ 0 := by positivity
  dsimp [rationalRotationEquiv]
  field_simp [hd]
  ring

/-- `rationalRotationEquiv t` is a Euclidean isometry on `ℝ × ℝ`. -/
theorem rationalRotationEquiv_dist_sq (t : ℝ) (p q : ℝ × ℝ) :
    ((rationalRotationEquiv t p).1 - (rationalRotationEquiv t q).1) ^ 2 +
      ((rationalRotationEquiv t p).2 - (rationalRotationEquiv t q).2) ^ 2 =
    (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2 := by
  have hd : 1 + t ^ 2 ≠ 0 := by positivity
  dsimp [rationalRotationEquiv]
  field_simp [hd]
  ring

/-- Every finite point set `Q : Finset (ℝ × ℝ)` can be orthogonally rotated (fixing `(0, 0)` and
preserving the Euclidean inner product) so that no two distinct points lie on one vertical line
(`main.tex:73`, `99`). -/
theorem exists_orthogonal_injOn_fst (Q : Finset (ℝ × ℝ)) :
    ∃ e : (ℝ × ℝ) ≃ᵃ[ℝ] (ℝ × ℝ),
      e (0, 0) = (0, 0) ∧
      (∀ p q : ℝ × ℝ,
        (e p).1 * (e q).1 + (e p).2 * (e q).2 = p.1 * q.1 + p.2 * q.2) ∧
      Set.InjOn Prod.fst ((Q.map e.toEquiv.toEmbedding) : Set (ℝ × ℝ)) := by
  classical
  let badPair (pq : (ℝ × ℝ) × (ℝ × ℝ)) : Set ℝ :=
    {t : ℝ | (rationalRotationEquiv t pq.1).1 = (rationalRotationEquiv t pq.2).1}
  have hbad_fin : ∀ pq ∈ Q.offDiag, (badPair pq).Finite := by
    intro ⟨p, q⟩ hpq
    rw [Finset.mem_offDiag] at hpq
    obtain ⟨_, _, hne⟩ := hpq
    let a : ℝ := -(p.1 - q.1)
    let b : ℝ := -(2 * (p.2 - q.2))
    let c : ℝ := p.1 - q.1
    have hab : a ≠ 0 ∨ b ≠ 0 := by
      by_contra h0
      push Not at h0
      apply hne
      ext <;> linarith [h0.1, h0.2]
    have hsub : badPair (p, q) ⊆ {t : ℝ | a * (t * t) + b * t + c = 0} := by
      intro t ht
      simp only [badPair, Set.mem_ofPred_eq, rationalRotationEquiv, AffineEquiv.coe_mk] at ht
      dsimp at ht
      have hd : 1 + t ^ 2 ≠ 0 := by positivity
      field_simp [hd] at ht
      simp only [Set.mem_ofPred_eq, a, b, c]
      linear_combination ht
    refine Set.Finite.subset ?_ hsub
    by_cases ha : a = 0
    · have hb : b ≠ 0 := hab.resolve_left (not_not.mpr ha)
      refine Set.Finite.subset (Set.finite_singleton (-c / b)) fun t ht ↦ ?_
      simp only [Set.mem_ofPred_eq, ha, zero_mul, zero_add] at ht
      simp only [Set.mem_singleton_iff]
      rw [eq_div_iff hb]
      linear_combination ht
    · let r₁ : ℝ := (-b + Real.sqrt (discrim a b c)) / (2 * a)
      let r₂ : ℝ := (-b - Real.sqrt (discrim a b c)) / (2 * a)
      refine Set.Finite.subset ({r₁, r₂} : Set ℝ).toFinite fun t ht ↦ ?_
      simp only [Set.mem_ofPred_eq] at ht
      have hsq : discrim a b c = (2 * a * t + b) ^ 2 :=
        (quadratic_eq_zero_iff_discrim_eq_sq ha t).mp ht
      have hroot : Real.sqrt (discrim a b c) = 2 * a * t + b ∨
          Real.sqrt (discrim a b c) = -(2 * a * t + b) := by
        rw [hsq, Real.sqrt_sq_eq_abs]
        rcases abs_cases (2 * a * t + b) with ⟨h, _⟩ | ⟨h, _⟩
        · exact Or.inl h
        · exact Or.inr h
      have ha2 : 2 * a ≠ 0 := mul_ne_zero two_ne_zero ha
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, r₁, r₂]
      rcases hroot with hpos | hneg
      · left
        rw [eq_div_iff ha2]
        linear_combination -hpos
      · right
        rw [eq_div_iff ha2]
        linear_combination hneg
  have hunion_fin : (⋃ pq ∈ Q.offDiag, badPair pq).Finite :=
    Q.offDiag.finite_toSet.biUnion hbad_fin
  obtain ⟨t, ht⟩ := (Set.infinite_univ.sdiff hunion_fin).nonempty
  simp only [Set.mem_sdiff, Set.mem_univ, Set.mem_iUnion, Finset.mem_offDiag, exists_prop,
    true_and] at ht
  refine ⟨rationalRotationEquiv t, rationalRotationEquiv_zero t,
    rationalRotationEquiv_inner t, ?_⟩
  intro x hx y hy hfst
  simp only [Finset.coe_map, Function.Embedding.coeFn_mk, AffineEquiv.coe_toEquiv,
    Set.mem_image, Finset.mem_coe] at hx hy
  obtain ⟨p, hp, rfl⟩ := hx
  obtain ⟨q, hq, rfl⟩ := hy
  by_contra hne
  apply ht
  refine ⟨(p, q), ⟨hp, hq, fun hpq ↦ hne (congrArg _ hpq)⟩, hfst⟩

/-- Vertical-line intersection duality (`main.tex:99`): if no two points of `Q` lie on one
vertical line, then `k ∈ I(Q)` if and only if there exists a vertical line having `k`
intersections with `⋃ l ∈ Q.map dualLineEmb, l`. -/
theorem mem_parallelCoverSizes_iff_exists_vertical_inter {Q : Finset (ℝ × ℝ)}
    (hinj : Set.InjOn Prod.fst (Q : Set (ℝ × ℝ))) {k : ℕ} :
    k ∈ parallelCoverSizes Q ↔
      ∃ A : ℝ, ((verticalLine A : Set (ℝ × ℝ)) ∩
        (⋃ l ∈ Q.map dualLineEmb, (l : Set (ℝ × ℝ)))).ncard = k := by
  classical
  refine ⟨?_, ?_⟩
  · intro hk
    obtain ⟨G, hG, rfl⟩ := mem_parallelCoverSizes_iff_finset.mp hk
    by_cases hG_empty : G = ∅
    · subst hG_empty
      have hQ_empty : Q = ∅ := Finset.eq_empty_of_forall_notMem fun q hq ↦ by
        obtain ⟨l, hl, -⟩ := hG.2.1 q hq; exact Finset.notMem_empty l hl
      subst hQ_empty
      refine ⟨0, ?_⟩
      simp
    · obtain ⟨l₀, hl₀⟩ := Finset.nonempty_iff_ne_empty.mpr hG_empty
      by_cases hv : IsVertical l₀
      · have hG_card : G.card = Q.card := by
          choose f hf using hG.2.2
          refine Finset.card_bij (fun l hl ↦ f l hl) (fun l hl ↦ (hf l hl).2) ?_ ?_
          · intro l₁ hl₁ l₂ hl₂ heq
            have hconf := (parallel_iff_configuration_parallel l₁ l₂).mp (hG.1 l₁ hl₁ l₂ hl₂)
            exact hconf.eq_of_mem (hf l₁ hl₁).1 (heq ▸ (hf l₂ hl₂).1)
          · intro q hqQ
            obtain ⟨l, hlG, hql⟩ := hG.2.1 q hqQ
            refine ⟨l, hlG, ?_⟩
            obtain ⟨c₀, rfl⟩ := hv
            obtain ⟨w, hw⟩ := hG.1 (verticalLine c₀) hl₀ l hlG
            have hql' : q ∈ (verticalLine c₀).1.map (AffineEquiv.constVAdd ℝ (ℝ × ℝ) w) := hw ▸ hql
            have hfl' : f l hlG ∈ (verticalLine c₀).1.map (AffineEquiv.constVAdd ℝ (ℝ × ℝ) w) :=
              hw ▸ (hf l hlG).1
            obtain ⟨p₁, hp₁, hp₁_eq⟩ := hql'
            obtain ⟨p₂, hp₂, hp₂_eq⟩ := hfl'
            have hp₁' : p₁.1 = c₀ := hp₁
            have hp₂' : p₂.1 = c₀ := hp₂
            have hfst_eq : (f l hlG).1 = q.1 := by
              rw [← hp₁_eq, ← hp₂_eq]
              simp only [AffineEquiv.coe_toAffineMap, AffineEquiv.constVAdd_apply, vadd_eq_add,
                Prod.fst_add]
              linarith
            exact hinj (hf l hlG).2 hqQ hfst_eq
        let slopes : Finset ℝ :=
          Q.offDiag.image (fun pq ↦ -(pq.1.2 - pq.2.2) / (pq.1.1 - pq.2.1))
        obtain ⟨A, hA⟩ := Infinite.exists_notMem_finset slopes
        refine ⟨A, ?_⟩
        let T : Set ℝ := {y : ℝ | ((dualLine (A, y) : Set (ℝ × ℝ)) ∩ (Q : Set (ℝ × ℝ))).Nonempty}
        rw [hG_card, Set.ncard_congr (t := T) (fun p hp ↦ (verticalLineInterEquiv Q A ⟨p, hp⟩).1)
          (fun p hp ↦ (verticalLineInterEquiv Q A ⟨p, hp⟩).2) ?_ ?_]
        · have hset_eq : T = ((Q.image (fun q ↦ -q.2 - A * q.1)) : Set ℝ) := by
            ext y
            simp only [T, Set.mem_ofPred_eq, Set.Nonempty, Set.mem_inter_iff,
              SetLike.mem_coe, mem_dualLine_iff, Finset.mem_image]
            refine ⟨?_, ?_⟩
            · rintro ⟨q, hq_eq, hqQ⟩
              exact ⟨q, hqQ, by linear_combination -hq_eq⟩
            · rintro ⟨q, hqQ, rfl⟩
              exact ⟨q, by ring, hqQ⟩
          rw [hset_eq, Set.ncard_coe_finset, Finset.card_image_of_injOn]
          intro q₁ hq₁ q₂ hq₂ heq
          by_contra hne
          have hfst_ne : q₁.1 ≠ q₂.1 := fun hf ↦ hne (hinj hq₁ hq₂ hf)
          apply hA
          refine Finset.mem_image.mpr ⟨(q₁, q₂), Finset.mem_offDiag.mpr ⟨hq₁, hq₂, hne⟩, ?_⟩
          have hdiff : q₁.1 - q₂.1 ≠ 0 := sub_ne_zero.mpr hfst_ne
          rw [div_eq_iff hdiff]
          linear_combination heq
        · intro p₁ hp₁ p₂ hp₂ heq
          exact congrArg Subtype.val
            ((verticalLineInterEquiv Q A).injective (Subtype.ext heq))
        · intro y hy
          exact ⟨(verticalLineInterEquiv Q A).symm ⟨y, hy⟩,
            ((verticalLineInterEquiv Q A).symm ⟨y, hy⟩).2,
            congrArg Subtype.val ((verticalLineInterEquiv Q A).apply_symm_apply ⟨y, hy⟩)⟩
      · obtain ⟨⟨A, B₀⟩, rfl⟩ := exists_dualLine_of_not_isVertical hv
        refine ⟨A, ?_⟩
        let T : Set ℝ := {y : ℝ | ((dualLine (A, y) : Set (ℝ × ℝ)) ∩ (Q : Set (ℝ × ℝ))).Nonempty}
        rw [Set.ncard_congr (t := T) (fun p hp ↦ (verticalLineInterEquiv Q A ⟨p, hp⟩).1)
          (fun p hp ↦ (verticalLineInterEquiv Q A ⟨p, hp⟩).2) ?_ ?_]
        · let ψ : PlaneLine → ℝ := fun l ↦
            if hl : l ∈ G then
              -(Classical.choose (hG.2.2 l hl)).2 - A * (Classical.choose (hG.2.2 l hl)).1
            else 0
          have hset_eq : T = ((G.image ψ) : Set ℝ) := by
            ext y
            simp only [T, Set.mem_ofPred_eq, Set.Nonempty, Set.mem_inter_iff,
              SetLike.mem_coe, mem_dualLine_iff, Finset.mem_image]
            refine ⟨?_, ?_⟩
            · rintro ⟨q, hq_eq, hqQ⟩
              obtain ⟨l, hlG, hql⟩ := hG.2.1 q hqQ
              refine ⟨l, hlG, ?_⟩
              have hψ : ψ l = -(Classical.choose (hG.2.2 l hlG)).2 -
                  A * (Classical.choose (hG.2.2 l hlG)).1 := dite_eq_left hlG
              rw [hψ]
              obtain ⟨w, hw⟩ := hG.1 (dualLine (A, B₀)) hl₀ l hlG
              have hql' : q ∈ (dualLine (A, B₀)).1.map (AffineEquiv.constVAdd ℝ (ℝ × ℝ) w) :=
                hw ▸ hql
              have hfl' : Classical.choose (hG.2.2 l hlG) ∈
                  (dualLine (A, B₀)).1.map (AffineEquiv.constVAdd ℝ (ℝ × ℝ) w) :=
                hw ▸ (Classical.choose_spec (hG.2.2 l hlG)).1
              obtain ⟨p₁, hp₁, hp₁_eq⟩ := hql'
              obtain ⟨p₂, hp₂, hp₂_eq⟩ := hfl'
              have hp₁' : p₁.2 + A * p₁.1 + B₀ = 0 := hp₁
              have hp₂' : p₂.2 + A * p₂.1 + B₀ = 0 := hp₂
              rw [← hp₁_eq] at hq_eq
              rw [← hp₂_eq]
              simp only [AffineEquiv.coe_toAffineMap, AffineEquiv.constVAdd_apply, vadd_eq_add,
                Prod.fst_add, Prod.snd_add] at hq_eq ⊢
              linarith
            · rintro ⟨l, hlG, rfl⟩
              have hψ : ψ l = -(Classical.choose (hG.2.2 l hlG)).2 -
                  A * (Classical.choose (hG.2.2 l hlG)).1 := dite_eq_left hlG
              rw [hψ]
              exact ⟨Classical.choose (hG.2.2 l hlG), by ring,
                (Classical.choose_spec (hG.2.2 l hlG)).2⟩
          rw [hset_eq, Set.ncard_coe_finset, Finset.card_image_of_injOn]
          intro l₁ hl₁ l₂ hl₂ heq
          have hψ₁ : ψ l₁ = -(Classical.choose (hG.2.2 l₁ hl₁)).2 -
              A * (Classical.choose (hG.2.2 l₁ hl₁)).1 := dite_eq_left hl₁
          have hψ₂ : ψ l₂ = -(Classical.choose (hG.2.2 l₂ hl₂)).2 -
              A * (Classical.choose (hG.2.2 l₂ hl₂)).1 := dite_eq_left hl₂
          rw [hψ₁, hψ₂] at heq
          have hconf := (parallel_iff_configuration_parallel l₁ l₂).mp (hG.1 l₁ hl₁ l₂ hl₂)
          by_contra hne
          have hdisj : ∀ p : ℝ × ℝ, ¬ (p ∈ l₁ ∧ p ∈ l₂) := hconf.resolve_left hne
          obtain ⟨w, hw⟩ := hG.1 l₁ hl₁ l₂ hl₂
          let q₁ := Classical.choose (hG.2.2 l₁ hl₁)
          let q₂ := Classical.choose (hG.2.2 l₂ hl₂)
          have hq₁_l₁ : q₁ ∈ l₁ := (Classical.choose_spec (hG.2.2 l₁ hl₁)).1
          have hq₂_l₂ : q₂ ∈ l₂ := (Classical.choose_spec (hG.2.2 l₂ hl₂)).1
          have hq₂_map : q₂ ∈ l₁.1.map (AffineEquiv.constVAdd ℝ (ℝ × ℝ) w) := hw ▸ hq₂_l₂
          obtain ⟨p₀, hp₀, hp₀_eq⟩ := hq₂_map
          obtain ⟨w₁, hw₁⟩ := hG.1 (dualLine (A, B₀)) hl₀ l₁ hl₁
          have hq₁_map : q₁ ∈ (dualLine (A, B₀)).1.map (AffineEquiv.constVAdd ℝ (ℝ × ℝ) w₁) :=
            hw₁ ▸ hq₁_l₁
          have hp₀_map : p₀ ∈ (dualLine (A, B₀)).1.map (AffineEquiv.constVAdd ℝ (ℝ × ℝ) w₁) :=
            hw₁ ▸ hp₀
          obtain ⟨r₁, hr₁, hr₁_eq⟩ := hq₁_map
          obtain ⟨r₂, hr₂, hr₂_eq⟩ := hp₀_map
          have hr₁' : r₁.2 + A * r₁.1 + B₀ = 0 := hr₁
          have hr₂' : r₂.2 + A * r₂.1 + B₀ = 0 := hr₂
          have hA_eq : q₁.2 + A * q₁.1 = p₀.2 + A * p₀.1 := by
            rw [← hr₁_eq, ← hr₂_eq]
            simp only [AffineEquiv.coe_toAffineMap, AffineEquiv.constVAdd_apply, vadd_eq_add,
              Prod.fst_add, Prod.snd_add]
            linarith
          have hw_eq : w.2 + A * w.1 = 0 := by
            have hq₂_exp : q₂ = w +ᵥ p₀ := hp₀_eq.symm
            change -q₁.2 - A * q₁.1 = -q₂.2 - A * q₂.1 at heq
            rw [hq₂_exp] at heq
            simp only [vadd_eq_add, Prod.fst_add, Prod.snd_add] at heq
            linarith
          obtain ⟨⟨dirv, hdirv_mem⟩, hdirv₀, hdirv_span⟩ := finrank_eq_one_iff'.mp l₁.2
          have hdir₁ : l₁.1.direction = Submodule.span ℝ {dirv} := by
            ext x; rw [Submodule.mem_span_singleton]
            exact ⟨fun hx ↦ let ⟨c, hc⟩ := hdirv_span ⟨x, hx⟩; ⟨c, congrArg Subtype.val hc⟩,
              fun ⟨c, hc⟩ ↦ hc ▸ l₁.1.direction.smul_mem c hdirv_mem⟩
          have hdirv_eq : dirv.2 + A * dirv.1 = 0 := by
            have hd_mem : dirv +ᵥ q₁ ∈ l₁ :=
              AffineSubspace.vadd_mem_of_mem_direction hdirv_mem hq₁_l₁
            have hd_map : dirv +ᵥ q₁ ∈
                (dualLine (A, B₀)).1.map (AffineEquiv.constVAdd ℝ (ℝ × ℝ) w₁) := hw₁ ▸ hd_mem
            obtain ⟨r₃, hr₃, hr₃_eq⟩ := hd_map
            have hr₃' : r₃.2 + A * r₃.1 + B₀ = 0 := hr₃
            have h1 := congrArg (fun p : ℝ × ℝ ↦ p.2 + A * p.1) hr₃_eq
            have h2 := congrArg (fun p : ℝ × ℝ ↦ p.2 + A * p.1) hr₁_eq
            simp only [AffineEquiv.coe_toAffineMap, AffineEquiv.constVAdd_apply, vadd_eq_add,
              Prod.fst_add, Prod.snd_add] at h1 h2
            linarith
          have hdirv1 : dirv.1 ≠ 0 := by
            intro h1
            have h2 : dirv.2 = 0 := by linear_combination hdirv_eq - A * h1
            exact hdirv₀ (Subtype.ext (Prod.ext h1 h2))
          have hw_mem_dir : w ∈ l₁.1.direction := by
            rw [hdir₁, Submodule.mem_span_singleton]
            refine ⟨w.1 / dirv.1, ?_⟩
            ext
            · simp [div_mul_cancel₀ _ hdirv1]
            · simp only [Prod.smul_snd, smul_eq_mul]
              field_simp [hdirv1]
              linear_combination w.1 * hdirv_eq - dirv.1 * hw_eq
          have hq₂_l₁ : q₂ ∈ l₁ := by
            rw [← hp₀_eq]
            exact AffineSubspace.vadd_mem_of_mem_direction hw_mem_dir hp₀
          exact hdisj q₂ ⟨hq₂_l₁, hq₂_l₂⟩
        · intro p₁ hp₁ p₂ hp₂ heq
          exact congrArg Subtype.val
            ((verticalLineInterEquiv Q A).injective (Subtype.ext heq))
        · intro y hy
          exact ⟨(verticalLineInterEquiv Q A).symm ⟨y, hy⟩,
            ((verticalLineInterEquiv Q A).symm ⟨y, hy⟩).2,
            congrArg Subtype.val ((verticalLineInterEquiv Q A).apply_symm_apply ⟨y, hy⟩)⟩
  · rintro ⟨A, rfl⟩
    rw [mem_parallelCoverSizes_iff_exists_normal]
    refine ⟨(A, 1), by simp, ?_⟩
    let T : Set ℝ := {y : ℝ | ((dualLine (A, -y) : Set (ℝ × ℝ)) ∩ (Q : Set (ℝ × ℝ))).Nonempty}
    have hset_eq : ((Q.image (fun p ↦ A * p.1 + 1 * p.2) : Finset ℝ) : Set ℝ) = T := by
      ext y
      simp only [T, Finset.coe_image, Set.mem_image, Set.mem_ofPred_eq,
        Set.Nonempty, Set.mem_inter_iff, SetLike.mem_coe, mem_dualLine_iff]
      refine ⟨?_, ?_⟩
      · rintro ⟨q, hqQ, rfl⟩
        exact ⟨q, by ring, hqQ⟩
      · rintro ⟨q, hq_eq, hqQ⟩
        exact ⟨q, hqQ, by linear_combination hq_eq⟩
    rw [← Set.ncard_coe_finset, hset_eq]
    rw [Set.ncard_congr (t := T) (fun p hp ↦ -(verticalLineInterEquiv Q A ⟨p, hp⟩).1)
      (fun p hp ↦ by
        have hy := (verticalLineInterEquiv Q A ⟨p, hp⟩).2
        simp only [T, Set.mem_ofPred_eq, neg_neg] at hy ⊢
        exact hy) ?_ ?_]
    · intro p₁ hp₁ p₂ hp₂ heq
      have hneg := neg_inj.mp heq
      exact congrArg Subtype.val
        ((verticalLineInterEquiv Q A).injective (Subtype.ext hneg))
    · intro y hy
      have hy' : ((dualLine (A, -y) : Set (ℝ × ℝ)) ∩ (Q : Set (ℝ × ℝ))).Nonempty := hy
      refine ⟨(verticalLineInterEquiv Q A).symm ⟨-y, hy'⟩,
        ((verticalLineInterEquiv Q A).symm ⟨-y, hy'⟩).2, ?_⟩
      have h1 := congrArg Subtype.val ((verticalLineInterEquiv Q A).apply_symm_apply ⟨-y, hy'⟩)
      dsimp at h1 ⊢
      linarith

end Papers.arxiv_2207_06230

end
