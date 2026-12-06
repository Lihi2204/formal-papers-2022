module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yukuan Hu, Xin Liu, "The Exactness of the
   $\ell_1$ Penalty Function for a Class of Mathematical Programs with Generalized
   Complementarity Constraints", arXiv:2206.04844, https://arxiv.org/abs/2206.04844, DOI:
   https://doi.org/10.1016/j.fmre.2023.04.006. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Geometry.Convex.Zonotope
public import Papers.arxiv_2206_04844.GeneralExactPenalty
import Papers.arxiv_2206_04844.PolyhedralProducts

/-!
# Optimal-Face Reduction and Full Multi-Affine Exact $\ell_1$ Penalty Theory

This module develops the optimal-face reduction, full exact $\ell_1$ penalty theorems, and
multi-constraint exactness extension over finite products `productSet P` of convex polyhedra in
finite-dimensional real normed spaces, continuing `GeneralExactPenalty` in the formalization of
Hu--Liu (`arXiv:2206.04844`), *The Exactness of the $\ell_1$ Penalty Function for a Class of
Mathematical Programs with Generalized Complementarity Constraints*:

1. **Non-extreme block tracking**: `nonExtremeBlocks` with its membership, extreme-point
   characterization `mem_extremePoints_productSet_iff_nonExtremeBlocks_eq_empty`, and block-update
   erasure `nonExtremeBlocks_blockUpdate_of_mem_extremePoints`.
2. **Inductive optimal-face elimination**: `mem_optSet_of_card_nonExtremeBlocks_le`, showing that
   every penalized minimizer in `penaltyOptSet P f p β` belongs to `optSet P f p` whenever
   `extremePenaltyOptSet P f p β ⊆ optSet P f p`.
3. **Full exactness theorems**: partial-to-full reductions `general_one_not_extreme_of_partial`
   and `exact_penalty_of_partial`, threshold and existential exactness
   `general_atMostOne_not_extreme`, `general_one_not_extreme`,
   `exact_penalty_of_exactPenaltyThreshold_le`, and `general_exact_penalty`, and the
   multi-constraint extension `general_multiaffine_penaltySum_exact`.
4. **Sanity witness**: `general_multiaffine_penaltySum_exact_fin2_witness` on a 2-block polytope
   product in `EuclideanSpace ℝ (Fin 2)`.

## Main declarations

- `Papers.arxiv_2206_04844.nonExtremeBlocks`,
  `Papers.arxiv_2206_04844.nonExtremeBlocks_def`,
  `Papers.arxiv_2206_04844.mem_nonExtremeBlocks_iff`,
  `Papers.arxiv_2206_04844.mem_extremePoints_productSet_iff_nonExtremeBlocks_eq_empty`,
  `Papers.arxiv_2206_04844.nonExtremeBlocks_blockUpdate_of_mem_extremePoints`
- `Papers.arxiv_2206_04844.mem_optSet_of_card_nonExtremeBlocks_le`
- `Papers.arxiv_2206_04844.general_atMostOne_not_extreme`,
  `Papers.arxiv_2206_04844.general_one_not_extreme`,
  `Papers.arxiv_2206_04844.general_one_not_extreme_of_partial`,
  `Papers.arxiv_2206_04844.exact_penalty_of_exactPenaltyThreshold_le`,
  `Papers.arxiv_2206_04844.exact_penalty_of_partial`,
  `Papers.arxiv_2206_04844.general_exact_penalty`,
  `Papers.arxiv_2206_04844.general_multiaffine_penaltySum_exact`
- `Papers.arxiv_2206_04844.general_multiaffine_penaltySum_exact_fin2_witness`

## Source correspondence

Source: `L1EP-submit.tex` (`arXiv:2206.04844v1`):
- Lemma 2 (`L1EP-submit.tex:372–382`): `general_one_not_extreme_of_partial`,
  `general_one_not_extreme`, `general_atMostOne_not_extreme`.
- Theorem 3 (`L1EP-submit.tex:386–401`): `nonExtremeBlocks`,
  `mem_optSet_of_card_nonExtremeBlocks_le`, `exact_penalty_of_partial`,
  `exact_penalty_of_exactPenaltyThreshold_le`, `general_exact_penalty`.
- Section 4 (`L1EP-submit.tex:409–415`, general multi-constraint exactness):
  `general_multiaffine_penaltySum_exact`.

## Formalization notes

- In Lemma 2, Theorem 3, and Section 4 (`L1EP-submit.tex`, `arXiv:2206.04844v1`), the full
  exactness and one-non-extreme-block theorems
  inherit nonemptiness of the feasible region `(feasibleSet P p).Nonempty` from partial exactness
  (and compactness of the product domain in the multi-constraint extension); the reductions
  `general_one_not_extreme_of_partial` and `exact_penalty_of_partial` isolate the face-induction
  step directly from the partial-exactness inclusions without needing a separate feasibility
  hypothesis.
-/

public section

namespace Papers.arxiv_2206_04844

open Optimization (productSet mem_productSet_iff)
open Set Finset Function
open scoped RealInnerProductSpace

/-! ### Non-extreme block tracking on product domains -/

section NonExtremeBlocks

variable {ι : Type*} [Fintype ι] {E : ι → Type*}
  [∀ i, AddCommGroup (E i)] [∀ i, Module ℝ (E i)]

/-- The finset of block indices `i : ι` at which `z i` is not an extreme point of `P i`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def nonExtremeBlocks (P : ∀ i, Set (E i)) (z : PiLp 2 E) : Finset ι :=
  @Finset.filter ι (fun i ↦ z i ∉ (P i).extremePoints ℝ) (Classical.decPred _) Finset.univ

/-- Definitional unfolding of `nonExtremeBlocks`. -/
theorem nonExtremeBlocks_def (P : ∀ i, Set (E i)) (z : PiLp 2 E) :
    nonExtremeBlocks P z =
      @Finset.filter ι (fun i ↦ z i ∉ (P i).extremePoints ℝ) (Classical.decPred _) Finset.univ :=
  rfl

/-- Membership characterization for `nonExtremeBlocks`. -/
@[simp, grind =]
theorem mem_nonExtremeBlocks_iff {P : ∀ i, Set (E i)} {z : PiLp 2 E} {i : ι} :
    i ∈ nonExtremeBlocks P z ↔ z i ∉ (P i).extremePoints ℝ := by
  rw [nonExtremeBlocks_def, @Finset.mem_filter]
  simp only [Finset.mem_univ, true_and]

/-- A point `z` is an extreme point of `productSet P` iff `nonExtremeBlocks P z = ∅`. -/
theorem mem_extremePoints_productSet_iff_nonExtremeBlocks_eq_empty
    {P : ∀ i, Set (E i)} {z : PiLp 2 E} :
    z ∈ (productSet P).extremePoints ℝ ↔ nonExtremeBlocks P z = ∅ := by
  classical
  rw [extremePoints_productSet, mem_productSet_iff, Finset.eq_empty_iff_forall_notMem]
  refine forall_congr' fun i ↦ ?_
  rw [mem_nonExtremeBlocks_iff, not_not]

/-- Updating block `i` of `z` by an extreme point `v ∈ (P i).extremePoints ℝ` removes `i` from
`nonExtremeBlocks P z`. -/
theorem nonExtremeBlocks_blockUpdate_of_mem_extremePoints [DecidableEq ι]
    {P : ∀ i, Set (E i)} {z : PiLp 2 E} {i : ι} {v : E i}
    (hv : v ∈ (P i).extremePoints ℝ) :
    nonExtremeBlocks P (blockUpdate z i v) = (nonExtremeBlocks P z).erase i := by
  ext j
  rw [mem_nonExtremeBlocks_iff, Finset.mem_erase, mem_nonExtremeBlocks_iff]
  rcases eq_or_ne j i with rfl | hji
  · simp only [blockUpdate_self, hv, not_true_eq_false, ne_eq, false_and]
  · simp only [blockUpdate_of_ne z hji, hji, ne_eq, not_false_eq_true, true_and]

end NonExtremeBlocks

/-! ### Inductive optimal-face elimination -/

section FaceInduction

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {E : ι → Type*}
  [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)] [∀ i, FiniteDimensional ℝ (E i)]

/-- **Inductive optimal-face elimination**: if every factor `P i` is a polytope, `f` and `p` are
multi-affine, `extremePenaltyOptSet P f p β ⊆ optSet P f p`, and `z ∈ penaltyOptSet P f p β` has
at most `r` non-extreme blocks, then `z ∈ optSet P f p`. -/
theorem mem_optSet_of_card_nonExtremeBlocks_le {P : ∀ i, Set (E i)}
    (hpoly : ∀ i, Convex.IsPolytope (P i))
    {f p : PiLp 2 E → ℝ} (hf : IsMultiAffineLp f) (hp : IsMultiAffineLp p) {β : ℝ}
    (hextreme : extremePenaltyOptSet P f p β ⊆ optSet P f p) :
    ∀ (r : ℕ) {z : PiLp 2 E},
      z ∈ penaltyOptSet P f p β → (nonExtremeBlocks P z).card ≤ r → z ∈ optSet P f p := by
  intro r
  induction r with
  | zero =>
    intro z hz hcard
    have hempty : nonExtremeBlocks P z = ∅ :=
      Finset.card_eq_zero.mp (Nat.le_zero.mp hcard)
    have hz_ext : z ∈ (productSet P).extremePoints ℝ :=
      mem_extremePoints_productSet_iff_nonExtremeBlocks_eq_empty.mpr hempty
    exact hextreme ⟨hz_ext, hz⟩
  | succ t ih =>
    intro z hz hcard
    by_cases hle : (nonExtremeBlocks P z).card ≤ t
    · exact ih hz hle
    · have hpos : 0 < (nonExtremeBlocks P z).card := by omega
      obtain ⟨k, hk⟩ := Finset.card_pos.mp hpos
      obtain ⟨hzP, hz_min⟩ := mem_penaltyOptSet_iff.mp hz
      let φ : E k →ᵃ[ℝ] ℝ := (hf.penaltyObj hp β).affineMap z k
      let ψ : E k →ᵃ[ℝ] ℝ := hp.affineMap z k
      have hφ_min : IsMinOn φ (P k) (z k) := fun u hu ↦ by
        have hzu : blockUpdate z k u ∈ productSet P :=
          (mem_productSet_blockUpdate hzP k u).mpr hu
        change φ (z k) ≤ φ u
        rw [IsMultiAffineLp.affineMap_apply, IsMultiAffineLp.affineMap_apply, blockUpdate_self_eq]
        exact hz_min hzu
      have hψ : ∀ v ∈ (P k).extremePoints ℝ, φ v = φ (z k) → ψ v = 0 := by
        intro v hv hvφ
        let z' : PiLp 2 E := blockUpdate z k v
        have hz'P : z' ∈ productSet P :=
          (mem_productSet_blockUpdate hzP k v).mpr (extremePoints_subset hv)
        have hz'_pen : z' ∈ penaltyOptSet P f p β := by
          refine ⟨hz'P, fun y hy ↦ ?_⟩
          have heq : penaltyObj f p β z' = penaltyObj f p β z := by
            simpa only [φ, z', IsMultiAffineLp.affineMap_apply, blockUpdate_self_eq] using hvφ
          rw [heq]
          exact hz_min hy
        have hcard' : (nonExtremeBlocks P z').card ≤ t := by
          have herase := nonExtremeBlocks_blockUpdate_of_mem_extremePoints (z := z) hv
          have hsub_one : (nonExtremeBlocks P z').card + 1 = (nonExtremeBlocks P z).card := by
            change (nonExtremeBlocks P (blockUpdate z k v)).card + 1 = _
            rw [herase, Finset.card_erase_add_one hk]
          omega
        have hz'_opt : z' ∈ optSet P f p := ih hz'_pen hcard'
        have hz'_p : p z' = 0 :=
          (mem_feasibleSet_iff.mp (optSet_subset_feasibleSet P f p hz'_opt)).2
        simpa only [ψ, z', IsMultiAffineLp.affineMap_apply] using hz'_p
      have hpz : p z = 0 := by
        have hψz := affine_eq_zero_of_mem_convexHull_extremePoints_isMinOn
          (hpoly k) φ ψ (mem_productSet_iff.mp hzP k) hφ_min hψ
        simpa only [ψ, IsMultiAffineLp.affineMap_apply, blockUpdate_self_eq] using hψz
      refine ⟨⟨hzP, hpz⟩, fun y hy ↦ ?_⟩
      obtain ⟨hyP, hyp⟩ := mem_feasibleSet_iff.mp hy
      have hle_pen : f z + β * p z ≤ f y + β * p y := hz_min hyP
      rw [hpz, hyp] at hle_pen
      change f z ≤ f y
      linarith

end FaceInduction

/-! ### Full exactness theorems -/

section PolytopeFactors

private lemma isPolytope_factors_of_isConvexPolyhedron {ι : Type*} {E : ι → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)] [∀ i, FiniteDimensional ℝ (E i)]
    {P : ∀ i, Set (E i)} (hne : (productSet P).Nonempty) (hcomp : IsCompact (productSet P))
    (hpoly : ∀ i, TauCeti.IsConvexPolyhedron (P i)) :
    ∀ i, Convex.IsPolytope (P i) :=
  fun i ↦ isPolytope_of_isConvexPolyhedron_isCompact (hpoly i)
    (isCompact_factor_of_isCompact_productSet hne hcomp i)

end PolytopeFactors

section ExactPenaltyTheorems

variable {ι : Type*} [Finite ι] [DecidableEq ι] {E : ι → Type*}
  [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)] [∀ i, FiniteDimensional ℝ (E i)]

/-- On a nonempty compact product of convex polyhedra with multi-affine `f`, nonnegative
multi-affine `p`, and nonempty feasible set, for any `β ≥ exactPenaltyThreshold P f p`, every
penalized optimal point `z ∈ penaltyOptSet P f p β` having at most one non-extreme block `k`
(every block `i ≠ k` is an extreme point of `P i`) belongs to `optSet P f p`. -/
theorem general_atMostOne_not_extreme {P : ∀ i, Set (E i)}
    (hne : (productSet P).Nonempty) (hcomp : IsCompact (productSet P))
    (hpoly : ∀ i, TauCeti.IsConvexPolyhedron (P i))
    {f p : PiLp 2 E → ℝ} (hf : IsMultiAffineLp f) (hp : IsMultiAffineLp p)
    (hp_nn : ∀ z ∈ productSet P, 0 ≤ p z) (hFeas : (feasibleSet P p).Nonempty)
    {β : ℝ} (hβ : exactPenaltyThreshold P f p ≤ β)
    {z : PiLp 2 E} (hz : z ∈ penaltyOptSet P f p β)
    (k : ι) (hk : ∀ i, i ≠ k → z i ∈ (P i).extremePoints ℝ) :
    z ∈ optSet P f p := by
  let _ := Fintype.ofFinite ι
  have htope : ∀ i, Convex.IsPolytope (P i) :=
    isPolytope_factors_of_isConvexPolyhedron hne hcomp hpoly
  have hextreme : extremePenaltyOptSet P f p β ⊆ optSet P f p :=
    (partial_exact_penalty_of_exactPenaltyThreshold_le hne hcomp hpoly hf hp hp_nn hFeas hβ).1
  have hsub : nonExtremeBlocks P z ⊆ {k} := fun i hi ↦ by
    rw [Finset.mem_singleton]
    by_contra hik
    exact (mem_nonExtremeBlocks_iff.mp hi) (hk i hik)
  have hcard : (nonExtremeBlocks P z).card ≤ 1 :=
    (Finset.card_le_card hsub).trans (Finset.card_singleton k).le
  exact mem_optSet_of_card_nonExtremeBlocks_le htope hf hp hextreme 1 hz hcard

/-- If `extremePenaltyOptSet P f p β ⊆ optSet P f p` on a compact product of convex polyhedra
for multi-affine `f` and `p`, then every penalized optimal point `z ∈ penaltyOptSet P f p β`
having a unique non-extreme block belongs to `optSet P f p`. -/
theorem general_one_not_extreme_of_partial {P : ∀ i, Set (E i)}
    (hcomp : IsCompact (productSet P))
    (hpoly : ∀ i, TauCeti.IsConvexPolyhedron (P i))
    {f p : PiLp 2 E → ℝ} (hf : IsMultiAffineLp f) (hp : IsMultiAffineLp p)
    {β : ℝ} (hextr : extremePenaltyOptSet P f p β ⊆ optSet P f p)
    {z : PiLp 2 E} (hz : z ∈ penaltyOptSet P f p β)
    (huniq : ∃! i : ι, z i ∉ (P i).extremePoints ℝ) :
    z ∈ optSet P f p := by
  let _ := Fintype.ofFinite ι
  have hne : (productSet P).Nonempty := ⟨z, (mem_penaltyOptSet_iff.mp hz).1⟩
  have htope : ∀ i, Convex.IsPolytope (P i) :=
    isPolytope_factors_of_isConvexPolyhedron hne hcomp hpoly
  obtain ⟨k, _, hk⟩ := huniq
  have hsub : nonExtremeBlocks P z ⊆ {k} := fun i hi ↦ by
    rw [Finset.mem_singleton]
    by_contra hik
    exact hik (hk i (mem_nonExtremeBlocks_iff.mp hi))
  have hcard : (nonExtremeBlocks P z).card ≤ 1 :=
    (Finset.card_le_card hsub).trans (Finset.card_singleton k).le
  exact mem_optSet_of_card_nonExtremeBlocks_le htope hf hp hextr 1 hz hcard

/-- On a nonempty compact product of convex polyhedra with multi-affine `f`, nonnegative
multi-affine `p`, and nonempty feasible set, for any `β ≥ exactPenaltyThreshold P f p`, every
penalized optimal point `z ∈ penaltyOptSet P f p β` having a unique non-extreme block belongs to
`optSet P f p`. -/
theorem general_one_not_extreme {P : ∀ i, Set (E i)}
    (hne : (productSet P).Nonempty) (hcomp : IsCompact (productSet P))
    (hpoly : ∀ i, TauCeti.IsConvexPolyhedron (P i))
    {f p : PiLp 2 E → ℝ} (hf : IsMultiAffineLp f) (hp : IsMultiAffineLp p)
    (hp_nn : ∀ z ∈ productSet P, 0 ≤ p z) (hFeas : (feasibleSet P p).Nonempty)
    {β : ℝ} (hβ : exactPenaltyThreshold P f p ≤ β)
    {z : PiLp 2 E} (hz : z ∈ penaltyOptSet P f p β)
    (huniq : ∃! i : ι, z i ∉ (P i).extremePoints ℝ) :
    z ∈ optSet P f p :=
  general_one_not_extreme_of_partial hcomp hpoly hf hp
    (partial_exact_penalty_of_exactPenaltyThreshold_le hne hcomp hpoly hf hp hp_nn hFeas hβ).1
    hz huniq

/-- **Partial-to-full exactness reduction**: on a compact product of convex polyhedra for
multi-affine `f` and `p`, if `extremePenaltyOptSet P f p β ⊆ optSet P f p` and
`optSet P f p ⊆ penaltyOptSet P f p β`, then `penaltyOptSet P f p β = optSet P f p`. -/
theorem exact_penalty_of_partial {P : ∀ i, Set (E i)}
    (hcomp : IsCompact (productSet P))
    (hpoly : ∀ i, TauCeti.IsConvexPolyhedron (P i))
    {f p : PiLp 2 E → ℝ} (hf : IsMultiAffineLp f) (hp : IsMultiAffineLp p)
    {β : ℝ} (hextr : extremePenaltyOptSet P f p β ⊆ optSet P f p)
    (hsub : optSet P f p ⊆ penaltyOptSet P f p β) :
    penaltyOptSet P f p β = optSet P f p := by
  let _ := Fintype.ofFinite ι
  refine Subset.antisymm (fun z hz ↦ ?_) hsub
  have hne : (productSet P).Nonempty := ⟨z, (mem_penaltyOptSet_iff.mp hz).1⟩
  have htope : ∀ i, Convex.IsPolytope (P i) :=
    isPolytope_factors_of_isConvexPolyhedron hne hcomp hpoly
  exact mem_optSet_of_card_nonExtremeBlocks_le htope hf hp hextr
    (Fintype.card ι) hz (Finset.card_le_univ _)

/-- **Threshold exact $\ell_1$ penalty theorem**: on a nonempty compact product of convex
polyhedra, for multi-affine `f` and `p` with `p ≥ 0` on `productSet P` and nonempty feasible set
`feasibleSet P p`, `penaltyOptSet P f p β = optSet P f p` holds for every
`β ≥ exactPenaltyThreshold P f p`. -/
theorem exact_penalty_of_exactPenaltyThreshold_le {P : ∀ i, Set (E i)}
    (hne : (productSet P).Nonempty) (hcomp : IsCompact (productSet P))
    (hpoly : ∀ i, TauCeti.IsConvexPolyhedron (P i))
    {f p : PiLp 2 E → ℝ} (hf : IsMultiAffineLp f) (hp : IsMultiAffineLp p)
    (hp_nn : ∀ z ∈ productSet P, 0 ≤ p z) (hFeas : (feasibleSet P p).Nonempty)
    {β : ℝ} (hβ : exactPenaltyThreshold P f p ≤ β) :
    penaltyOptSet P f p β = optSet P f p := by
  obtain ⟨hextreme, hsub⟩ :=
    partial_exact_penalty_of_exactPenaltyThreshold_le hne hcomp hpoly hf hp hp_nn hFeas hβ
  exact exact_penalty_of_partial hcomp hpoly hf hp hextreme hsub

/-- **General exact $\ell_1$ penalty theorem**: on a nonempty compact product of convex polyhedra,
for multi-affine `f` and `p` with `p ≥ 0` on `productSet P` and nonempty feasible set
`feasibleSet P p`, there exists `barBeta > 0` such that `penaltyOptSet P f p β = optSet P f p`
for every `β ≥ barBeta`. -/
theorem general_exact_penalty {P : ∀ i, Set (E i)}
    (hne : (productSet P).Nonempty) (hcomp : IsCompact (productSet P))
    (hpoly : ∀ i, TauCeti.IsConvexPolyhedron (P i))
    {f p : PiLp 2 E → ℝ} (hf : IsMultiAffineLp f) (hp : IsMultiAffineLp p)
    (hp_nn : ∀ z ∈ productSet P, 0 ≤ p z) (hFeas : (feasibleSet P p).Nonempty) :
    ∃ barBeta : ℝ, 0 < barBeta ∧
      ∀ β : ℝ, barBeta ≤ β → penaltyOptSet P f p β = optSet P f p :=
  ⟨exactPenaltyThreshold P f p, exactPenaltyThreshold_pos P f p, fun _ hβ ↦
    exact_penalty_of_exactPenaltyThreshold_le hne hcomp hpoly hf hp hp_nn hFeas hβ⟩

/-- **Multi-constraint exact $\ell_1$ penalty theorem**: specialization of `general_exact_penalty`
to `p = penaltySum h`, where each `h j` is multi-affine and nonnegative on `productSet P`. -/
theorem general_multiaffine_penaltySum_exact {κ : Type*} [Fintype κ] {P : ∀ i, Set (E i)}
    (hne : (productSet P).Nonempty) (hcomp : IsCompact (productSet P))
    (hpoly : ∀ i, TauCeti.IsConvexPolyhedron (P i))
    {f : PiLp 2 E → ℝ} (hf : IsMultiAffineLp f)
    {h : κ → PiLp 2 E → ℝ} (hh : ∀ j, IsMultiAffineLp (h j))
    (hh_nn : ∀ j, ∀ z ∈ productSet P, 0 ≤ h j z)
    (hFeas : ({z ∈ productSet P | ∀ j, h j z = 0}).Nonempty) :
    ∃ barBeta : ℝ, 0 < barBeta ∧
      ∀ β : ℝ, barBeta ≤ β → penaltyOptSet P f (penaltySum h) β = optSet P f (penaltySum h) := by
  have hp : IsMultiAffineLp (penaltySum h) := isMultiAffineLp_penaltySum hh
  have hp_nn : ∀ z ∈ productSet P, 0 ≤ penaltySum h z :=
    fun z hz ↦ penaltySum_nonneg hh_nn hz
  have hFeas' : (feasibleSet P (penaltySum h)).Nonempty := by
    rwa [feasibleSet_penaltySum_eq P hh_nn]
  exact general_exact_penalty hne hcomp hpoly hf hp hp_nn hFeas'

end ExactPenaltyTheorems

/-! ### Non-trivial sanity witness on a 2-block polytope product -/

section Witnesses

/-- Non-trivial sanity witness for `general_multiaffine_penaltySum_exact` on a 2-block polytope
product (`n = 2`, `m = 2`) with `P _ = [0, 1]²`, objective `z ↦ -(z 0 0 + z 1 0)`, and two
nonnegative multi-affine equality constraints `⟪z 0, z 1⟫ = 0` and `z 0 1 = 0`: verifies
nonemptiness, compactness, polyhedrality, multi-affinity, nonnegativity, a feasible point `z₀`,
an infeasible lower-objective point `z₁`, and the resulting exact penalty conclusion. -/
theorem general_multiaffine_penaltySum_exact_fin2_witness :
    let P : Fin 2 → Set (EuclideanSpace ℝ (Fin 2)) :=
      fun _ ↦ {x | ∀ k : Fin 2, 0 ≤ x k ∧ x k ≤ 1};
    let f : PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin 2)) → ℝ :=
      fun z ↦ -(z 0 0 + z 1 0);
    let h : Fin 2 → PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin 2)) → ℝ :=
      fun j z ↦ if j = 0 then ⟪z 0, z 1⟫ else z 0 1;
    let z₀ : PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin 2)) :=
      WithLp.toLp 2 ![!₂[(1 : ℝ), 0], !₂[(0 : ℝ), 1]];
    let z₁ : PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin 2)) :=
      WithLp.toLp 2 ![!₂[(1 : ℝ), 0], !₂[(1 : ℝ), 0]];
    z₀ ∈ {z ∈ productSet P | ∀ j, h j z = 0} ∧
      z₁ ∈ productSet P ∧ z₁ ∉ {z ∈ productSet P | ∀ j, h j z = 0} ∧ f z₁ < f z₀ ∧
      ∃ barBeta : ℝ, 0 < barBeta ∧
        ∀ β : ℝ, barBeta ≤ β → penaltyOptSet P f (penaltySum h) β = optSet P f (penaltySum h) := by
  intro P f h z₀ z₁
  let p0 := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0
  let p1 := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1
  let g : Fin 4 → (EuclideanSpace ℝ (Fin 2) →ᴬ[ℝ] ℝ) :=
    ![(-p0).toContinuousAffineMap,
      p0.toContinuousAffineMap - ContinuousAffineMap.const ℝ _ 1,
      (-p1).toContinuousAffineMap,
      p1.toContinuousAffineMap - ContinuousAffineMap.const ℝ _ 1]
  have hpoly : ∀ i, TauCeti.IsConvexPolyhedron (P i) := fun _ ↦ by
    rw [show P 0 = {y | ∀ k : Fin 4, g k y ≤ 0} from by
      ext y
      simp only [P, Set.mem_ofPred_eq, Fin.forall_fin_succ, Fin.succ_zero_eq_one,
        IsEmpty.forall_iff, and_true, g, Matrix.cons_val_zero, Matrix.cons_val_succ,
        ContinuousLinearMap.coe_toContinuousAffineMap, neg_apply, PiLp.proj_apply,
        ContinuousAffineMap.coe_sub, Pi.sub_apply, ContinuousAffineMap.coe_const,
        Function.const_apply, sub_nonpos, p0, p1]
      exact ⟨fun ⟨h0, h1⟩ ↦ ⟨by linarith, h0.2, by linarith, h1.2⟩,
        fun ⟨h0l, h0u, h1l, h1u⟩ ↦ ⟨⟨by linarith, h0u⟩, ⟨by linarith, h1u⟩⟩⟩]
    exact TauCeti.isConvexPolyhedron_setOf_forall g
  have hcomp_factor : ∀ i, IsCompact (P i) := fun i ↦ by
    have hsub : P i ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2 := by
      intro y hy
      rw [Metric.mem_closedBall, dist_zero_right, ← sq_le_sq₀ (norm_nonneg y) (by positivity),
        EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      have h0 : y.ofLp 0 ^ 2 ≤ 1 := by nlinarith [(hy 0).1, (hy 0).2]
      have h1 : y.ofLp 1 ^ 2 ≤ 1 := by nlinarith [(hy 1).1, (hy 1).2]
      linarith
    exact (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2).of_isClosed_subset
      (hpoly i).isClosed hsub
  have hcomp : IsCompact (productSet P) := isCompact_productSet hcomp_factor
  have hz₀_mem : z₀ ∈ {z ∈ productSet P | ∀ j, h j z = 0} := by
    refine ⟨fun i k ↦ by fin_cases i <;> fin_cases k <;> norm_num [z₀], fun j ↦ ?_⟩
    fin_cases j
    · simp only [h, PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial, z₀]
      norm_num
    · norm_num [h, z₀]
  have hz₁P : z₁ ∈ productSet P :=
    fun i k ↦ by fin_cases i <;> fin_cases k <;> norm_num [z₁]
  have hz₁_not : z₁ ∉ {z ∈ productSet P | ∀ j, h j z = 0} := by
    intro ⟨_, hzero⟩
    have hz10 := hzero 0
    simp only [h, ite_true, PiLp.inner_apply, Fin.sum_univ_two,
      RCLike.inner_apply, conj_trivial, z₁] at hz10
    norm_num at hz10
  have hf_lt : f z₁ < f z₀ := by norm_num [f, z₀, z₁]
  have hf_ma : IsMultiAffineLp f := by
    have mkLin : ∀ k : Fin 2, IsMultiAffineLp
        (fun z : PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin 2)) ↦ p0 (z k)) := fun k ↦ by
      simpa only [ContinuousLinearMap.coe_coe] using
        isMultiAffineLp_linearMap_apply
          (E := fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin 2)) k p0.toLinearMap
    simpa only [f, p0, PiLp.proj_apply] using ((mkLin 0).add (mkLin 1)).neg
  have hh_ma : ∀ j, IsMultiAffineLp (h j) := fun j ↦ by
    fin_cases j
    · change IsMultiAffineLp
          (fun z : PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin 2)) ↦ ⟪z 0, z 1⟫)
      exact isMultiAffineLp_inner_blocks (ι := Fin 2) (F := EuclideanSpace ℝ (Fin 2))
        (i := (0 : Fin 2)) (j := 1) (by decide)
    · change IsMultiAffineLp (fun z : PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin 2)) ↦ z 0 1)
      have hp1 : IsMultiAffineLp
          (fun z : PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin 2)) ↦ p1 (z 0)) := by
        simpa only [ContinuousLinearMap.coe_coe] using
          isMultiAffineLp_linearMap_apply
            (E := fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin 2)) 0 p1.toLinearMap
      simpa only [p1, PiLp.proj_apply] using hp1
  have hh_nn : ∀ j, ∀ z ∈ productSet P, 0 ≤ h j z := fun j z hz ↦ by
    have hz0 := mem_productSet_iff.mp hz 0
    have hz1 := mem_productSet_iff.mp hz 1
    fin_cases j
    · simp only [h, PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial]
      exact add_nonneg (mul_nonneg (hz1 0).1 (hz0 0).1) (mul_nonneg (hz1 1).1 (hz0 1).1)
    · change 0 ≤ z 0 1; exact (hz0 1).1
  exact ⟨hz₀_mem, hz₁P, hz₁_not, hf_lt,
    general_multiaffine_penaltySum_exact ⟨z₀, hz₀_mem.1⟩ hcomp hpoly hf_ma hh_ma hh_nn
      ⟨z₀, hz₀_mem⟩⟩

end Witnesses

end Papers.arxiv_2206_04844
