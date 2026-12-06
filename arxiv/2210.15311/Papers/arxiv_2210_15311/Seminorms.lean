module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jitender Singh, "Round and sleek
   topological spaces", arXiv:2210.15311, https://arxiv.org/abs/2210.15311. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.LocallyConvex.WithSeminorms
public import Papers.arxiv_2210_15311.Defs

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Round and Sleek Properties for Seminorms and Topological Vector Spaces

This module formalizes Section 3 of Jitender Singh's *Round and sleek topological spaces*
(`arXiv:2210.15311`), concerning generalized open and closed balls induced by continuous real
seminorms on topological vector spaces, convex and ray-approximated subspaces, separating families
of seminorms, and the counterexample and repair for the Section 3 corollary.

## Main declarations

- `seminormDiff`: the nonnegative map $(x, y) \mapsto p(x - y)$ induced by a real seminorm $p$,
  together with `seminormDiff_def`, `seminormDiff_apply`, `seminormDiff_self`,
  `continuous_seminormDiff`, and `continuous_seminormDiff_of_withSeminorms`.
- `closure_roundOpenBall_seminormDiff_subspace_eq_of_convex`: in a convex subset $C$ of a real
  topological vector space equipped with a continuous seminorm $p$, the closure in $C$ of every
  non-degenerate open $p$-ball equals the corresponding closed $p$-ball in $C$.
- `interior_roundClosedBall_seminormDiff_subspace_eq`: under the external ray-approximation
  hypothesis on pairs of distinct points of $C$, the interior in $C$ of every non-degenerate
  closed $p$-ball equals the corresponding open $p$-ball in $C$.
- `closure_roundOpenBall_seminormDiff_convex_withSeminorms`,
  `interior_roundClosedBall_seminormDiff_withSeminorms`,
  `closure_roundOpenBall_seminormDiff_eq`, `interior_roundClosedBall_seminormDiff_eq`,
  `closure_roundOpenBall_seminormFamily_eq`, `interior_roundClosedBall_seminormFamily_eq`:
  specializations to `WithSeminorms` spaces, full spaces, and indexed seminorm families.
- `seminormFamily_separating_not_round_counterexample`: counterexample on $\mathbb{R} \times
  \mathbb{R}$ showing that a separating family of seminorms $(q_\alpha)$ inducing the topology
  need not make each $(x, y) \mapsto q_\alpha(x - y)$ a round map.
- `isRoundMap_seminormDiff_of_eq_zero`, `isRoundMap_seminormFamily_of_eq_zero`,
  `isSleekMap_seminormDiff_of_eq_zero`, `isSleekMap_seminormFamily_of_eq_zero`: repaired roundness
  and sleekness results when an individual continuous seminorm separates points from $0$.

## Source correspondence

- `main.tex`, Section 3 (lines 283–359):
  - Map $(x, y) \mapsto p(x - y)$ and continuity (lines 284–285): `seminormDiff`,
    `continuous_seminormDiff`, `continuous_seminormDiff_of_withSeminorms`.
  - Proposition 3.1(a) (`main.tex:308–312, 323–331`):
    `closure_roundOpenBall_seminormDiff_subspace_eq_of_convex`,
    `closure_roundOpenBall_seminormDiff_convex_withSeminorms`,
    `closure_roundOpenBall_seminormDiff_eq`.
  - Proposition 3.1(b) (`main.tex:313–318, 333–337`):
    `interior_roundClosedBall_seminormDiff_subspace_eq`,
    `interior_roundClosedBall_seminormDiff_withSeminorms`,
    `interior_roundClosedBall_seminormDiff_eq`.
  - Section 3 Corollary (`main.tex:349–359`):
    `closure_roundOpenBall_seminormFamily_eq`, `interior_roundClosedBall_seminormFamily_eq`,
    `seminormFamily_separating_not_round_counterexample`,
    `isRoundMap_seminormDiff_of_eq_zero`, `isSleekMap_seminormDiff_of_eq_zero`.

## Formalization Notes

- Section 3 Corollary (`main.tex:349–359`): the claim that a separating family
  $(p_\alpha)_{\alpha\in J}$ inducing the topology makes each $p_\alpha$ (intended as
  $(x, y) \mapsto p_\alpha(x - y)$) a round map is false on $\mathbb{R} \times \mathbb{R}$ with
  $q_{\mathrm{false}}(u, v) = |u|$ and $q_{\mathrm{true}}(u, v) = |v|$
  (`seminormFamily_separating_not_round_counterexample`). Both roundness and sleekness hold when
  the individual continuous seminorm is separating (`isRoundMap_seminormDiff_of_eq_zero`,
  `isSleekMap_seminormDiff_of_eq_zero`).
-/

public section

open Filter Set
open scoped NNReal Topology

namespace Papers.arxiv_2210_15311

/-! ### Seminorm difference map -/

/-- The nonnegative difference map `(x, y) ↦ p (x - y)` induced by a real seminorm `p`. -/
@[expose] def seminormDiff {X : Type*} [AddCommGroup X] [Module ℝ X] (p : Seminorm ℝ X) :
    X × X → ℝ≥0 :=
  fun xy ↦ NNReal.mk (p (xy.1 - xy.2)) (apply_nonneg p _)

/-- Definitional unfolding of `seminormDiff`. -/
lemma seminormDiff_def {X : Type*} [AddCommGroup X] [Module ℝ X] (p : Seminorm ℝ X) :
    seminormDiff p = fun xy ↦ NNReal.mk (p (xy.1 - xy.2)) (apply_nonneg p _) := rfl

/-- Evaluation formula for `seminormDiff`. -/
@[simp, grind =]
lemma seminormDiff_apply {X : Type*} [AddCommGroup X] [Module ℝ X] (p : Seminorm ℝ X)
    (xy : X × X) :
    seminormDiff p xy = NNReal.mk (p (xy.1 - xy.2)) (apply_nonneg p _) := rfl

/-- Real coercion of `seminormDiff p (x, y)` is `p (x - y)`. -/
lemma coe_seminormDiff {X : Type*} [AddCommGroup X] [Module ℝ X] (p : Seminorm ℝ X)
    (x y : X) : (seminormDiff p (x, y) : ℝ) = p (x - y) := rfl

/-- The seminorm difference map vanishes on the diagonal. -/
lemma seminormDiff_self {X : Type*} [AddCommGroup X] [Module ℝ X] (p : Seminorm ℝ X)
    (x : X) : seminormDiff p (x, x) = 0 := by
  ext
  simp

/-- For a continuous seminorm `p` on a topological additive group, `seminormDiff p` is
continuous. -/
lemma continuous_seminormDiff {X : Type*} [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]
    [IsTopologicalAddGroup X] {p : Seminorm ℝ X} (hp : Continuous p) :
    Continuous (seminormDiff p) :=
  (hp.comp continuous_sub).subtype_mk _

/-- When the topology of `X` is induced by a family of seminorms `q`, each `seminormDiff (q α)`
is continuous. -/
lemma continuous_seminormDiff_of_withSeminorms {X ι : Type*} [AddCommGroup X] [Module ℝ X]
    [TopologicalSpace X] {q : SeminormFamily ℝ X ι} (hq : WithSeminorms q) (α : ι) :
    Continuous (seminormDiff (q α)) :=
  have := hq.isTopologicalAddGroup
  continuous_seminormDiff (hq.continuous_seminorm α)

/-! ### Balls in subspaces of topological vector spaces -/

private lemma continuous_seminormDiff_subspace {X : Type*} [AddCommGroup X] [Module ℝ X]
    [TopologicalSpace X] [IsTopologicalAddGroup X] {p : Seminorm ℝ X} (hp : Continuous p)
    (C : Set X) :
    Continuous (fun xy : ↥C × ↥C ↦ seminormDiff p (xy.1, xy.2)) :=
  (continuous_seminormDiff hp).comp
    (continuous_subtype_val.comp continuous_fst |>.prodMk
      (continuous_subtype_val.comp continuous_snd))

/-- In a convex subset `C` of a real topological vector space, for any continuous seminorm `p`,
every `x ∈ C`, and every `r > 0`, the closure in the subspace `C` of the open `p`-ball centered
at `x` of radius `r` equals the corresponding closed `p`-ball in `C`. -/
theorem closure_roundOpenBall_seminormDiff_subspace_eq_of_convex {X : Type*} [AddCommGroup X]
    [Module ℝ X] [TopologicalSpace X] [IsTopologicalAddGroup X] [ContinuousSMul ℝ X]
    {p : Seminorm ℝ X} (hp : Continuous p) {C : Set X} (hC : Convex ℝ C)
    (x : ↥C) {r : ℝ} (hr : 0 < r) :
    closure (roundOpenBall (fun xy : ↥C × ↥C ↦ seminormDiff p (xy.1, xy.2)) x r) =
      roundClosedBall (fun xy : ↥C × ↥C ↦ seminormDiff p (xy.1, xy.2)) x r := by
  let fC : ↥C × ↥C → ℝ≥0 := fun xy ↦ seminormDiff p (xy.1, xy.2)
  have hfC : Continuous fC := continuous_seminormDiff_subspace hp C
  refine Subset.antisymm (closure_roundOpenBall_subset_roundClosedBall hfC x r) ?_
  intro y hy
  rw [mem_roundClosedBall_iff] at hy
  rcases lt_or_eq_of_le hy with hy_lt | hy_eq
  · exact subset_closure (mem_roundOpenBall_iff.mpr hy_lt)
  · have hy_p : p ((x : X) - (y : X)) = r := by
      simpa [fC] using hy_eq
    let a : ℕ → ℝ := fun n ↦ ((n : ℝ) + 2)⁻¹
    have ha_pos : ∀ n : ℕ, 0 < a n := fun n ↦ by positivity
    have ha_lt_one : ∀ n : ℕ, a n < 1 := fun n ↦
      inv_lt_one_of_one_lt₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
    let ySeq : ℕ → X := fun n ↦ (1 - a n) • (y : X) + a n • (x : X)
    have hySeq_mem : ∀ n : ℕ, ySeq n ∈ C := fun n ↦
      hC y.2 x.2 (sub_nonneg.mpr (ha_lt_one n).le) (ha_pos n).le (sub_add_cancel _ _)
    let uSeq : ℕ → ↥C := fun n ↦ ⟨ySeq n, hySeq_mem n⟩
    have hu_mem : ∀ n : ℕ, uSeq n ∈ roundOpenBall fC x r := by
      intro n
      rw [mem_roundOpenBall_iff]
      have hsub : (x : X) - ySeq n = (1 - a n) • ((x : X) - (y : X)) := by
        dsimp [ySeq]
        module
      have hnonneg : 0 ≤ 1 - a n := sub_nonneg.mpr (ha_lt_one n).le
      have hval : (fC (x, uSeq n) : ℝ) = (1 - a n) * r := by
        dsimp [fC, uSeq]
        rw [hsub, map_smul_eq_mul, Real.norm_of_nonneg hnonneg, hy_p]
      rw [hval]
      nlinarith [ha_pos n]
    have ha_tendsto : Tendsto a atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hySeq_tendsto : Tendsto ySeq atTop (𝓝 (y : X)) := by
      have h1 : Tendsto (fun n ↦ (1 - a n) • (y : X)) atTop (𝓝 ((1 - 0 : ℝ) • (y : X))) :=
        (tendsto_const_nhds.sub ha_tendsto).smul tendsto_const_nhds
      have h2 : Tendsto (fun n ↦ a n • (x : X)) atTop (𝓝 ((0 : ℝ) • (x : X))) :=
        ha_tendsto.smul tendsto_const_nhds
      simpa [ySeq] using h1.add h2
    have hu_tendsto : Tendsto uSeq atTop (𝓝 y) :=
      tendsto_subtype_rng.mpr hySeq_tendsto
    exact mem_closure_of_tendsto hu_tendsto (Eventually.of_forall hu_mem)

/-- In a subset `C` of a real topological vector space satisfying the external ray-approximation
condition on pairs of distinct points, for any continuous seminorm `p`, every `x ∈ C`, and every
`r > 0`, the interior in the subspace `C` of the closed `p`-ball centered at `x` of radius `r`
equals the corresponding open `p`-ball in `C`. -/
theorem interior_roundClosedBall_seminormDiff_subspace_eq {X : Type*} [AddCommGroup X]
    [Module ℝ X] [TopologicalSpace X] [IsTopologicalAddGroup X] {p : Seminorm ℝ X}
    (hp : Continuous p) {C : Set X}
    (hC : ∀ x y : ↥C, x ≠ y →
      ∃ (z : ℕ → ↥C) (t : ℕ → ℝ),
        (∀ n, 0 < t n ∧ t n < 1) ∧
        (∀ n, (z n : X) = (1 + t n) • (y : X) - t n • (x : X)) ∧
        Tendsto z atTop (𝓝 y))
    (x : ↥C) {r : ℝ} (hr : 0 < r) :
    interior (roundClosedBall (fun xy : ↥C × ↥C ↦ seminormDiff p (xy.1, xy.2)) x r) =
      roundOpenBall (fun xy : ↥C × ↥C ↦ seminormDiff p (xy.1, xy.2)) x r := by
  let fC : ↥C × ↥C → ℝ≥0 := fun xy ↦ seminormDiff p (xy.1, xy.2)
  have hfC : Continuous fC := continuous_seminormDiff_subspace hp C
  refine Subset.antisymm ?_ (roundOpenBall_subset_interior_roundClosedBall hfC x r)
  intro y hy
  by_contra hy_not
  have hy_le : (fC (x, y) : ℝ) ≤ r := mem_roundClosedBall_iff.mp (interior_subset hy)
  have hy_ge : r ≤ (fC (x, y) : ℝ) := not_lt.mp (mem_roundOpenBall_iff.not.mp hy_not)
  have hy_p : p ((x : X) - (y : X)) = r := by
    simpa [fC] using le_antisymm hy_le hy_ge
  have hxy : x ≠ y := by
    rintro rfl
    simp only [sub_self, map_zero] at hy_p
    linarith
  obtain ⟨z, t, ht, hz_eq, hz_tendsto⟩ := hC x y hxy
  have hz_not_mem : ∀ n : ℕ, z n ∉ roundClosedBall fC x r := by
    intro n hzn
    rw [mem_roundClosedBall_iff] at hzn
    have hsub : (x : X) - (z n : X) = (1 + t n) • ((x : X) - (y : X)) := by
      rw [hz_eq n]
      module
    have hpz : p ((x : X) - (z n : X)) = (1 + t n) * r := by
      rw [hsub, map_smul_eq_mul, Real.norm_of_nonneg (by linarith [(ht n).1]), hy_p]
    have hle : (1 + t n) * r ≤ r := by
      dsimp [fC] at hzn
      rwa [hpz] at hzn
    nlinarith [(ht n).1]
  have hev : ∀ᶠ n in atTop, z n ∈ interior (roundClosedBall fC x r) :=
    hz_tendsto (isOpen_interior.mem_nhds hy)
  obtain ⟨n, hn⟩ := hev.exists
  exact hz_not_mem n (interior_subset hn)

/-- Specialization of `closure_roundOpenBall_seminormDiff_subspace_eq_of_convex` when the
topology of `X` is induced by a single seminorm `p`. -/
theorem closure_roundOpenBall_seminormDiff_convex_withSeminorms {X : Type*} [AddCommGroup X]
    [Module ℝ X] [TopologicalSpace X] {p : Seminorm ℝ X}
    (hp : WithSeminorms (fun _ : Unit ↦ p)) {C : Set X} (hC : Convex ℝ C)
    (x : ↥C) {r : ℝ} (hr : 0 < r) :
    closure (roundOpenBall (fun xy : ↥C × ↥C ↦ seminormDiff p (xy.1, xy.2)) x r) =
      roundClosedBall (fun xy : ↥C × ↥C ↦ seminormDiff p (xy.1, xy.2)) x r :=
  have := hp.isTopologicalAddGroup
  have := hp.continuousSMul
  closure_roundOpenBall_seminormDiff_subspace_eq_of_convex (hp.continuous_seminorm ()) hC x hr

/-- Specialization of `interior_roundClosedBall_seminormDiff_subspace_eq` when the topology of `X`
is induced by a single seminorm `p`. -/
theorem interior_roundClosedBall_seminormDiff_withSeminorms {X : Type*} [AddCommGroup X]
    [Module ℝ X] [TopologicalSpace X] {p : Seminorm ℝ X}
    (hp : WithSeminorms (fun _ : Unit ↦ p)) {C : Set X}
    (hC : ∀ x y : ↥C, x ≠ y →
      ∃ (z : ℕ → ↥C) (t : ℕ → ℝ),
        (∀ n, 0 < t n ∧ t n < 1) ∧
        (∀ n, (z n : X) = (1 + t n) • (y : X) - t n • (x : X)) ∧
        Tendsto z atTop (𝓝 y))
    (x : ↥C) {r : ℝ} (hr : 0 < r) :
    interior (roundClosedBall (fun xy : ↥C × ↥C ↦ seminormDiff p (xy.1, xy.2)) x r) =
      roundOpenBall (fun xy : ↥C × ↥C ↦ seminormDiff p (xy.1, xy.2)) x r :=
  have := hp.isTopologicalAddGroup
  interior_roundClosedBall_seminormDiff_subspace_eq (hp.continuous_seminorm ()) hC x hr

/-- Full-space specialization of `closure_roundOpenBall_seminormDiff_subspace_eq_of_convex`: for a
continuous seminorm `p` on a real topological vector space, the closure of every non-degenerate
open `p`-ball equals the corresponding closed `p`-ball. -/
theorem closure_roundOpenBall_seminormDiff_eq {X : Type*} [AddCommGroup X] [Module ℝ X]
    [TopologicalSpace X] [IsTopologicalAddGroup X] [ContinuousSMul ℝ X]
    {p : Seminorm ℝ X} (hp : Continuous p) (x : X) {r : ℝ} (hr : 0 < r) :
    closure (roundOpenBall (seminormDiff p) x r) = roundClosedBall (seminormDiff p) x r := by
  let e : ↥(Set.univ : Set X) ≃ₜ X := Homeomorph.Set.univ X
  have hsub := closure_roundOpenBall_seminormDiff_subspace_eq_of_convex hp
    (convex_univ (𝕜 := ℝ)) (e.symm x) hr
  have hop : roundOpenBall (fun xy : ↥(Set.univ : Set X) × ↥(Set.univ : Set X) ↦
      seminormDiff p (xy.1, xy.2)) (e.symm x) r =
      e ⁻¹' roundOpenBall (seminormDiff p) x r := by
    ext u
    simp [mem_roundOpenBall_iff, e]
  have hcl : roundClosedBall (fun xy : ↥(Set.univ : Set X) × ↥(Set.univ : Set X) ↦
      seminormDiff p (xy.1, xy.2)) (e.symm x) r =
      e ⁻¹' roundClosedBall (seminormDiff p) x r := by
    ext u
    simp [mem_roundClosedBall_iff, e]
  rw [hop, hcl, ← e.preimage_closure] at hsub
  exact e.surjective.preimage_injective hsub

/-- Full-space specialization of `interior_roundClosedBall_seminormDiff_subspace_eq`: for a
continuous seminorm `p` on a real topological vector space, the interior of every non-degenerate
closed `p`-ball equals the corresponding open `p`-ball. -/
theorem interior_roundClosedBall_seminormDiff_eq {X : Type*} [AddCommGroup X] [Module ℝ X]
    [TopologicalSpace X] [IsTopologicalAddGroup X] [ContinuousSMul ℝ X]
    {p : Seminorm ℝ X} (hp : Continuous p) (x : X) {r : ℝ} (hr : 0 < r) :
    interior (roundClosedBall (seminormDiff p) x r) = roundOpenBall (seminormDiff p) x r := by
  let e : ↥(Set.univ : Set X) ≃ₜ X := Homeomorph.Set.univ X
  have hUniv : ∀ u v : ↥(Set.univ : Set X), u ≠ v →
      ∃ (z : ℕ → ↥(Set.univ : Set X)) (t : ℕ → ℝ),
        (∀ n, 0 < t n ∧ t n < 1) ∧
        (∀ n, (z n : X) = (1 + t n) • (v : X) - t n • (u : X)) ∧
        Tendsto z atTop (𝓝 v) := by
    intro u v _
    let t : ℕ → ℝ := fun n ↦ ((n : ℝ) + 2)⁻¹
    let z : ℕ → ↥(Set.univ : Set X) :=
      fun n ↦ ⟨(1 + t n) • (v : X) - t n • (u : X), mem_univ _⟩
    refine ⟨z, t, ?_, fun _ ↦ rfl, ?_⟩
    · intro n
      exact ⟨by positivity, inv_lt_one_of_one_lt₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])⟩
    · have ht : Tendsto t atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have hzX : Tendsto (fun n ↦ (z n : X)) atTop (𝓝 (v : X)) := by
        have h1 : Tendsto (fun n ↦ (1 + t n) • (v : X)) atTop (𝓝 ((1 + 0 : ℝ) • (v : X))) :=
          (tendsto_const_nhds.add ht).smul tendsto_const_nhds
        have h2 : Tendsto (fun n ↦ t n • (u : X)) atTop (𝓝 ((0 : ℝ) • (u : X))) :=
          ht.smul tendsto_const_nhds
        simpa [z] using h1.sub h2
      exact tendsto_subtype_rng.mpr hzX
  have hsub := interior_roundClosedBall_seminormDiff_subspace_eq hp hUniv (e.symm x) hr
  have hop : roundOpenBall (fun xy : ↥(Set.univ : Set X) × ↥(Set.univ : Set X) ↦
      seminormDiff p (xy.1, xy.2)) (e.symm x) r =
      e ⁻¹' roundOpenBall (seminormDiff p) x r := by
    ext u
    simp [mem_roundOpenBall_iff, e]
  have hcl : roundClosedBall (fun xy : ↥(Set.univ : Set X) × ↥(Set.univ : Set X) ↦
      seminormDiff p (xy.1, xy.2)) (e.symm x) r =
      e ⁻¹' roundClosedBall (seminormDiff p) x r := by
    ext u
    simp [mem_roundClosedBall_iff, e]
  rw [hop, hcl, ← e.preimage_interior] at hsub
  exact e.surjective.preimage_injective hsub

/-! ### Indexed seminorm families, erratum counterexample, and repaired theorems -/

/-- For a topology induced by a family of seminorms `q`, the closure of every non-degenerate
open `(q α)`-ball equals the corresponding closed `(q α)`-ball. -/
theorem closure_roundOpenBall_seminormFamily_eq {X ι : Type*} [AddCommGroup X] [Module ℝ X]
    [TopologicalSpace X] {q : SeminormFamily ℝ X ι} (hq : WithSeminorms q) (α : ι)
    (x : X) {r : ℝ} (hr : 0 < r) :
    closure (roundOpenBall (seminormDiff (q α)) x r) = roundClosedBall (seminormDiff (q α)) x r :=
  have := hq.isTopologicalAddGroup
  have := hq.continuousSMul
  closure_roundOpenBall_seminormDiff_eq (hq.continuous_seminorm α) x hr

/-- For a topology induced by a family of seminorms `q`, the interior of every non-degenerate
closed `(q α)`-ball equals the corresponding open `(q α)`-ball. -/
theorem interior_roundClosedBall_seminormFamily_eq {X ι : Type*} [AddCommGroup X] [Module ℝ X]
    [TopologicalSpace X] {q : SeminormFamily ℝ X ι} (hq : WithSeminorms q) (α : ι)
    (x : X) {r : ℝ} (hr : 0 < r) :
    interior (roundClosedBall (seminormDiff (q α)) x r) =
      roundOpenBall (seminormDiff (q α)) x r :=
  have := hq.isTopologicalAddGroup
  have := hq.continuousSMul
  interior_roundClosedBall_seminormDiff_eq (hq.continuous_seminorm α) x hr

/-- Counterexample refuting the claim that a separating family of seminorms inducing the topology
of a real vector space makes each individual seminorm's difference map a round map. On `ℝ × ℝ`
with its standard topology, `q false (u, v) = |u|` and `q true (u, v) = |v|` form a separating
family of nonzero seminorms inducing the topology, yet `seminormDiff (q false)` is not round. -/
theorem seminormFamily_separating_not_round_counterexample :
    ∃ q : SeminormFamily ℝ (ℝ × ℝ) Bool,
      (∀ u v, q false (u, v) = |u| ∧ q true (u, v) = |v|) ∧
      WithSeminorms q ∧
      (∀ x, (∀ b, q b x = 0) → x = 0) ∧
      (∀ b, q b ≠ 0) ∧
      ¬ IsRoundMap (seminormDiff (q false)) := by
  let q : SeminormFamily ℝ (ℝ × ℝ) Bool
    | false => (normSeminorm ℝ ℝ).comp (LinearMap.fst ℝ ℝ ℝ)
    | true => (normSeminorm ℝ ℝ).comp (LinearMap.snd ℝ ℝ ℝ)
  have hq_val : ∀ u v, q false (u, v) = |u| ∧ q true (u, v) = |v| := fun u v ↦ by
    simp [q, Real.norm_eq_abs]
  have hq_ws : WithSeminorms q := by
    refine (norm_withSeminorms ℝ (ℝ × ℝ)).congr ?_ ?_
    · intro b
      refine ⟨{()}, 1, fun x ↦ ?_⟩
      simp only [Seminorm.comp_apply, one_smul, Finset.sup_singleton, coe_normSeminorm]
      cases b
      · exact (hq_val x.1 x.2).1 ▸ (Real.norm_eq_abs x.1).symm ▸ le_max_left _ _
      · exact (hq_val x.1 x.2).2 ▸ (Real.norm_eq_abs x.2).symm ▸ le_max_right _ _
    · intro _
      refine ⟨Finset.univ, 1, fun x ↦ ?_⟩
      simp only [Seminorm.comp_apply, one_smul, coe_normSeminorm, LinearMap.id_apply,
        Prod.norm_def]
      have h1 : ‖x.1‖ ≤ (Finset.univ.sup q) x := by simp [q]
      have h2 : ‖x.2‖ ≤ (Finset.univ.sup q) x := by simp [q]
      exact max_le h1 h2
  have hq_sep : ∀ x, (∀ b, q b x = 0) → x = 0 := by
    rintro ⟨u, v⟩ hx
    have hu : |u| = 0 := (hq_val u v).1 ▸ hx false
    have hv : |v| = 0 := (hq_val u v).2 ▸ hx true
    ext <;> simp [abs_eq_zero.mp hu, abs_eq_zero.mp hv]
  have hq_ne : ∀ b, q b ≠ 0 := by
    intro b hb
    cases b
    · have h1 : q false (1, 0) = 0 := by rw [hb]; rfl
      have h2 : |(1 : ℝ)| = 0 := (hq_val 1 0).1 ▸ h1
      norm_num at h2
    · have h1 : q true (0, 1) = 0 := by rw [hb]; rfl
      have h2 : |(1 : ℝ)| = 0 := (hq_val 0 1).2 ▸ h1
      norm_num at h2
  have hnot_round : ¬ IsRoundMap (seminormDiff (q false)) := by
    intro hround
    let U : Set (ℝ × ℝ) := Set.univ ×ˢ Set.Ioo (0 : ℝ) 1
    have hU : IsOpen U := isOpen_univ.prod isOpen_Ioo
    have hx : ((0, 2) : ℝ × ℝ) ∉ U := by
      simp [U]
    have hy : ((0, (1 : ℝ) / 2) : ℝ × ℝ) ∈ U := by
      norm_num [U]
    obtain ⟨u, _, hu_lt⟩ := hround.exists_lt hU hx hy
    have hzero : seminormDiff (q false) ((0, 2), (0, (1 : ℝ) / 2)) = 0 := by
      ext
      simp [seminormDiff_apply, hq_val]
    rw [hzero] at hu_lt
    exact not_lt_zero hu_lt
  exact ⟨q, hq_val, hq_ws, hq_sep, hq_ne, hnot_round⟩

/-- Repaired roundness theorem: if a continuous real seminorm `p` on a real topological vector
space separates points from `0` (so `p` is a norm), then `seminormDiff p` is a round map. -/
theorem isRoundMap_seminormDiff_of_eq_zero {X : Type*} [AddCommGroup X] [Module ℝ X]
    [TopologicalSpace X] [IsTopologicalAddGroup X] [ContinuousSMul ℝ X]
    {p : Seminorm ℝ X} (hp : Continuous p) (hsep : ∀ x, p x = 0 → x = 0) :
    IsRoundMap (seminormDiff p) := by
  rw [isRoundMap_iff']
  refine ⟨continuous_seminormDiff hp, fun U hU x hx y hy ↦ ?_⟩
  have hxy : x ≠ y := fun h ↦ hx (h ▸ hy)
  have hr : 0 < p (x - y) :=
    lt_of_le_of_ne (apply_nonneg p _) fun h ↦ hxy (sub_eq_zero.mp (hsep _ h.symm))
  have hcl : closure (roundOpenBall (seminormDiff p) x (p (x - y))) =
      roundClosedBall (seminormDiff p) x (p (x - y)) :=
    closure_roundOpenBall_seminormDiff_eq hp x hr
  have hy_cl : y ∈ closure (roundOpenBall (seminormDiff p) x (p (x - y))) := by
    rw [hcl, mem_roundClosedBall_iff, coe_seminormDiff]
  obtain ⟨u, huU, huB⟩ := mem_closure_iff.mp hy_cl U hU hy
  rw [mem_roundOpenBall_iff, coe_seminormDiff] at huB
  exact ⟨u, huU, NNReal.coe_lt_coe.mp huB⟩

/-- Specialization of `isRoundMap_seminormDiff_of_eq_zero` to a separating member of a
`WithSeminorms` family. -/
theorem isRoundMap_seminormFamily_of_eq_zero {X ι : Type*} [AddCommGroup X] [Module ℝ X]
    [TopologicalSpace X] {q : SeminormFamily ℝ X ι} (hq : WithSeminorms q) (α : ι)
    (hsep : ∀ x, q α x = 0 → x = 0) :
    IsRoundMap (seminormDiff (q α)) :=
  have := hq.isTopologicalAddGroup
  have := hq.continuousSMul
  isRoundMap_seminormDiff_of_eq_zero (hq.continuous_seminorm α) hsep

/-- Repaired sleekness theorem: on a nontrivial real topological vector space, if a continuous
real seminorm `p` separates points from `0`, then `seminormDiff p` is a sleek map. -/
theorem isSleekMap_seminormDiff_of_eq_zero {X : Type*} [AddCommGroup X] [Module ℝ X]
    [TopologicalSpace X] [Nontrivial X] [IsTopologicalAddGroup X] [ContinuousSMul ℝ X]
    {p : Seminorm ℝ X} (hp : Continuous p) (hsep : ∀ x, p x = 0 → x = 0) :
    IsSleekMap (seminormDiff p) := by
  rw [isSleekMap_iff']
  refine ⟨continuous_seminormDiff hp, fun U hU x hx y hy ↦ ?_⟩
  rcases eq_or_ne x y with rfl | hxy
  · obtain ⟨v, hv⟩ := exists_ne (0 : X)
    let g : ℝ → X := fun t ↦ x + t • v
    have hg : Continuous g := continuous_const.add (continuous_id.smul continuous_const)
    have hg0 : g 0 = x := by simp [g]
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp (hU.preimage hg) 0 (by simpa [hg0] using hx)
    have ht_ball : δ / 2 ∈ Metric.ball (0 : ℝ) δ := by
      simp only [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos (half_pos hδ)]
      exact half_lt_self hδ
    have huU : g (δ / 2) ∈ U := hball ht_ball
    have hsub : x - g (δ / 2) ≠ 0 := by
      intro h0
      have hsmul : (δ / 2) • v = 0 := by
        simpa [g, sub_eq_zero, eq_comm] using h0
      exact (smul_ne_zero (ne_of_gt (half_pos hδ)) hv) hsmul
    have hpos : 0 < p (x - g (δ / 2)) :=
      lt_of_le_of_ne (apply_nonneg p _) fun h ↦ hsub (hsep _ h.symm)
    refine ⟨g (δ / 2), huU, NNReal.coe_lt_coe.mp ?_⟩
    rw [coe_seminormDiff, coe_seminormDiff, sub_self, map_zero]
    exact hpos
  · have hpos : 0 < p (x - y) :=
      lt_of_le_of_ne (apply_nonneg p _) fun h ↦ hxy (sub_eq_zero.mp (hsep _ h.symm))
    by_contra! hle
    have hsub : U ⊆ roundClosedBall (seminormDiff p) x (p (x - y)) := by
      intro u hu
      rw [mem_roundClosedBall_iff, coe_seminormDiff]
      exact NNReal.coe_le_coe.mpr (hle u hu)
    have hy_int : y ∈ interior (roundClosedBall (seminormDiff p) x (p (x - y))) :=
      interior_maximal hsub hU hy
    rw [interior_roundClosedBall_seminormDiff_eq hp x hpos, mem_roundOpenBall_iff,
      coe_seminormDiff] at hy_int
    exact lt_irrefl _ hy_int

/-- Specialization of `isSleekMap_seminormDiff_of_eq_zero` to a separating member of a
`WithSeminorms` family. -/
theorem isSleekMap_seminormFamily_of_eq_zero {X ι : Type*} [AddCommGroup X] [Module ℝ X]
    [TopologicalSpace X] [Nontrivial X] {q : SeminormFamily ℝ X ι} (hq : WithSeminorms q)
    (α : ι) (hsep : ∀ x, q α x = 0 → x = 0) :
    IsSleekMap (seminormDiff (q α)) :=
  have := hq.isTopologicalAddGroup
  have := hq.continuousSMul
  isSleekMap_seminormDiff_of_eq_zero (hq.continuous_seminorm α) hsep

end Papers.arxiv_2210_15311
