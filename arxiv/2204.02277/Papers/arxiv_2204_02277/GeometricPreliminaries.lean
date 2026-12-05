module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nick Dimou, "An Introduction to Complex
   Game Theory", arXiv:2204.02277 (v1), https://arxiv.org/abs/2204.02277, DOI:
   https://doi.org/10.48550/arXiv.2204.02277. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex
public import Papers.arxiv_2204_02277.Defs
public import TauCeti.Analysis.Complex.Euclidean.Space

import Mathlib.Analysis.Convex.Cone.InnerDual
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 2: Geometric Preliminaries (`arXiv:2204.02277v1`)

This module formalizes Section 2 (*Geometric Preliminaries*) of Nick Dimou, *An Introduction to
Complex Game Theory* (`arXiv:2204.02277v1`), under standard Lean axioms:

1. **Euclidean real inner product bridge**: identification of `realInner` on `Fin m → ℂ` with the
   real Hilbert inner product on `EuclideanSpace ℝ (Fin m ⊕ Fin m)` via
   `TauCeti.complexToRealEuclidean`, norm-square positivity, definiteness, and continuity.
2. **Dual cones and bipolar characterization**: closedness and convexity of `dualCone S`, and the
   bipolar theorem `dualCone (dualCone S) = S` characterizing nonempty closed convex cones.
3. **Convex combinations and convex polytopes**: convex-combination characterization of
   `S = convexHull ℝ A` (Theorem 2.1), segment characterization of extreme points, and
   extreme-point generation of convex polytopes.
4. **Compactness and supporting hyperplanes of convex polytopes**: standard-simplex continuous
   surjection and compactness of convex polytopes (Proposition 2.2), and attainment of supporting
   hyperplanes at extreme points (Theorem 2.3).
5. **Complex linear optimization over convex polytopes**: existence of optimal solutions, boundary
   localization and supporting hyperplanes for nonzero objective vectors `c ≠ 0` (Theorem 2.4), a
   genuine `c = 0` interior counterexample, attainment at an extreme point for every `c`
   (Corollary 2.5), and the corresponding maximization results (Remark 2.6).
6. **Dual sector cones and Complex LCP**: coordinatewise characterization of
   `dualCone (sectorCone m α)` for `0 ≤ α ≤ π / 2`, reformulation of constant-angle Complex LCP
   solutions, and a non-degenerate `p = 2` Complex LCP witness.

## Main declarations

- `Papers.arxiv_2204_02277.realInner_eq_inner_complexToRealEuclidean`,
  `Papers.arxiv_2204_02277.realInner_self_eq_norm_sq`,
  `Papers.arxiv_2204_02277.realInner_self_eq_zero_iff`
- `Papers.arxiv_2204_02277.isClosed_dualCone`, `Papers.arxiv_2204_02277.convex_dualCone`,
  `Papers.arxiv_2204_02277.dualCone_dualCone_eq_iff`
- `Papers.arxiv_2204_02277.eq_convexHull_iff_forall_mem_iff_convexCombination`,
  `Papers.arxiv_2204_02277.extremePoints_subset_of_eq_convexHull`,
  `Papers.arxiv_2204_02277.isPolytope_iff_eq_convexHull_extremePoints`
- `Papers.arxiv_2204_02277.exists_stdSimplex_continuous_surj_of_isPolytope`,
  `Papers.arxiv_2204_02277.isCompact_of_isPolytope`,
  `Papers.arxiv_2204_02277.exists_extremePoint_mem_hyperplane_of_isSupportingHyperplane`
- `Papers.arxiv_2204_02277.exists_isMinLPOptimal_of_isPolytope`,
  `Papers.arxiv_2204_02277.mem_frontier_of_isMinLPOptimal`,
  `Papers.arxiv_2204_02277.isSupportingHyperplane_of_isMinLPOptimal`,
  `Papers.arxiv_2204_02277.exists_convexPolytope_isMinLPOptimal_not_mem_frontier`,
  `Papers.arxiv_2204_02277.exists_extremePoint_isMinLPOptimal_of_isPolytope`
- `Papers.arxiv_2204_02277.exists_isMaxLPOptimal_of_isPolytope`,
  `Papers.arxiv_2204_02277.mem_frontier_of_isMaxLPOptimal`,
  `Papers.arxiv_2204_02277.isSupportingHyperplane_of_isMaxLPOptimal`,
  `Papers.arxiv_2204_02277.exists_extremePoint_isMaxLPOptimal_of_isPolytope`
- `Papers.arxiv_2204_02277.mem_dualCone_sectorCone_iff`,
  `Papers.arxiv_2204_02277.isComplexLCPSolution_const_iff_mem_sectorCone_and_dualCone`,
  `Papers.arxiv_2204_02277.exists_nontrivial_isComplexLCPSolution`

## Source correspondence

- `main.tex` line 87 & Footnote 1: `isClosed_dualCone`,
  `convex_dualCone`, `dualCone_dualCone_eq_iff`.
- `main.tex` lines 88–97:
  `mem_extremePoints_iff_not_exists_convex_pair`,
  `eq_convexHull_iff_forall_mem_iff_convexCombination`,
  `extremePoints_subset_of_eq_convexHull`, `isPolytope_iff_eq_convexHull_extremePoints`.
- `main.tex` lines 101–113:
  `exists_stdSimplex_continuous_surj_of_isPolytope`, `isCompact_of_isPolytope`,
  `exists_extremePoint_mem_hyperplane_of_isSupportingHyperplane`.
- `main.tex` lines 120–165:
  `exists_isMinLPOptimal_of_isPolytope`, `mem_frontier_of_isMinLPOptimal`,
  `isSupportingHyperplane_of_isMinLPOptimal`,
  `exists_extremePoint_isMinLPOptimal_of_isPolytope`, and Remark 2.6
  maximization counterparts.
- `main.tex` lines 166–177:
  `mem_dualCone_sectorCone_iff`, `isComplexLCPSolution_const_iff_mem_sectorCone_and_dualCone`,
  `exists_nontrivial_isComplexLCPSolution`.

## Formalization Notes

- In `main.tex` lines 133–134 ( parts 2–3) and Remark 2.6, the proof divides by
  $\|c\|^2$ when perturbing an interior point $\hat{z} = z^0 - \frac{\varepsilon}{2}
  \frac{c}{\|c\|^2}$; for $c = 0$, every $z^0 \in S$ is optimal and an interior point of a
  full-dimensional convex polytope in $\mathbb{C}^1$ need not lie on $\partial S$
  (`exists_convexPolytope_isMinLPOptimal_not_mem_frontier`). Parts 2–3 include the sharp
  hypothesis `c ≠ 0`, while Part 1 and Corollary 2.5 hold for all `c`.
  See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2204_02277

open scoped ComplexConjugate Matrix

/-! ### Real inner product bridge to `EuclideanSpace` -/

/-- `realInner z w` agrees with the real Hilbert inner product after identifying `Fin m → ℂ` with
`EuclideanSpace ℝ (Fin m ⊕ Fin m)` via `TauCeti.complexToRealEuclidean`. -/
theorem realInner_eq_inner_complexToRealEuclidean {m : ℕ} (z w : Fin m → ℂ) :
    realInner z w =
      @inner ℝ _ _ (TauCeti.complexToRealEuclidean (Fin m) z)
        (TauCeti.complexToRealEuclidean (Fin m) w) := by
  rw [realInner_def, TauCeti.inner_complexToRealEuclidean]

/-- `realInner z z` equals the squared Euclidean norm of `z` under
`TauCeti.complexToRealEuclidean`. -/
theorem realInner_self_eq_norm_sq {m : ℕ} (z : Fin m → ℂ) :
    realInner z z = ‖TauCeti.complexToRealEuclidean (Fin m) z‖ ^ 2 := by
  rw [realInner_eq_inner_complexToRealEuclidean, real_inner_self_eq_norm_sq]

/-- `realInner z z` is always nonnegative. -/
theorem realInner_self_nonneg {m : ℕ} (z : Fin m → ℂ) : 0 ≤ realInner z z := by
  rw [realInner_self_eq_norm_sq]
  positivity

/-- `realInner z z` vanishes if and only if `z = 0`. -/
@[simp]
theorem realInner_self_eq_zero_iff {m : ℕ} {z : Fin m → ℂ} :
    realInner z z = 0 ↔ z = 0 := by
  rw [realInner_self_eq_norm_sq, sq_eq_zero_iff, norm_eq_zero]
  exact (TauCeti.complexToRealEuclidean (Fin m)).map_eq_zero_iff

private theorem realInner_self_pos_of_ne_zero {m : ℕ} {z : Fin m → ℂ} (hz : z ≠ 0) :
    0 < realInner z z :=
  (realInner_self_nonneg z).lt_of_ne' (realInner_self_eq_zero_iff.not.mpr hz)

/-- Continuity of `realInner` in its first argument. -/
theorem continuous_realInner_left {m : ℕ} (w : Fin m → ℂ) :
    Continuous fun z : Fin m → ℂ ↦ realInner z w := by
  simp_rw [realInner_eq_inner_complexToRealEuclidean]
  exact Continuous.inner (TauCeti.complexToRealEuclidean (Fin m)).continuous continuous_const

/-- Continuity of `realInner` in its second argument. -/
theorem continuous_realInner_right {m : ℕ} (z : Fin m → ℂ) :
    Continuous fun w : Fin m → ℂ ↦ realInner z w := by
  simp_rw [realInner_eq_inner_complexToRealEuclidean]
  exact Continuous.inner continuous_const (TauCeti.complexToRealEuclidean (Fin m)).continuous

private theorem realInner_sum_right {m : ℕ} {ι : Type*} (s : Finset ι) (c : Fin m → ℂ)
    (w : ι → ℝ) (z : ι → Fin m → ℂ) :
    realInner c (∑ i ∈ s, w i • z i) = ∑ i ∈ s, w i * realInner c (z i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, realInner_add_right, realInner_smul_right, ih,
      Finset.sum_insert ha]

/-! ### Dual cones and the bipolar theorem (`main.tex` line 87) -/

/-- The zero vector belongs to `dualCone S` for every subset `S`. -/
theorem zero_mem_dualCone {m : ℕ} (S : Set (Fin m → ℂ)) :
    (0 : Fin m → ℂ) ∈ dualCone S := by
  rw [mem_dualCone_iff]; intro z _; simp

/-- The dual cone `dualCone S` is closed in `Fin m → ℂ`. -/
theorem isClosed_dualCone {m : ℕ} (S : Set (Fin m → ℂ)) :
    IsClosed (dualCone S) := by
  have h_eq : dualCone S = ⋂ z ∈ S, {w : Fin m → ℂ | 0 ≤ realInner z w} := by
    ext w; simp [mem_dualCone_iff]
  rw [h_eq]
  exact isClosed_biInter fun z _ ↦ isClosed_le continuous_const (continuous_realInner_right z)

/-- The dual cone `dualCone S` is convex over `ℝ`. -/
theorem convex_dualCone {m : ℕ} (S : Set (Fin m → ℂ)) :
    Convex ℝ (dualCone S) := by
  intro w₁ hw₁ w₂ hw₂ a b ha hb _
  rw [mem_dualCone_iff] at hw₁ hw₂ ⊢
  intro z hz
  rw [realInner_add_right, realInner_smul_right, realInner_smul_right]
  exact add_nonneg (mul_nonneg ha (hw₁ z hz)) (mul_nonneg hb (hw₂ z hz))

/-- Bipolar cone theorem on `Fin m → ℂ`: `dualCone (dualCone S) = S` if and only if `S` is a
nonempty closed convex cone (closed under nonnegative real scaling and vector addition). -/
theorem dualCone_dualCone_eq_iff {m : ℕ} {S : Set (Fin m → ℂ)} :
    dualCone (dualCone S) = S ↔
      S.Nonempty ∧ IsClosed S ∧ (∀ (r : ℝ), 0 ≤ r → ∀ z ∈ S, r • z ∈ S) ∧
        ∀ z₁ ∈ S, ∀ z₂ ∈ S, z₁ + z₂ ∈ S := by
  constructor
  · intro h
    rw [← h]
    refine ⟨⟨0, zero_mem_dualCone _⟩, isClosed_dualCone _, ?_, ?_⟩
    · intro r hr z hz
      rw [mem_dualCone_iff] at hz ⊢
      intro w hw; rw [realInner_smul_right]; exact mul_nonneg hr (hz w hw)
    · intro z₁ hz₁ z₂ hz₂
      rw [mem_dualCone_iff] at hz₁ hz₂ ⊢
      intro w hw; rw [realInner_add_right]; exact add_nonneg (hz₁ w hw) (hz₂ w hw)
  · rintro ⟨⟨z₀, hz₀⟩, hclosed, hsmul, hadd⟩
    let e := TauCeti.complexToRealEuclidean (Fin m)
    have hzero : (0 : Fin m → ℂ) ∈ S := by simpa using hsmul 0 le_rfl z₀ hz₀
    let K : ProperCone ℝ (EuclideanSpace ℝ (Fin m ⊕ Fin m)) :=
      { carrier := e.symm ⁻¹' S
        zero_mem' := by simp [hzero]
        add_mem' ha hb := by simp only [Set.mem_preimage, map_add]; exact hadd _ ha _ hb
        smul_mem' c _ ha := by
          simp only [Set.mem_preimage]; change e.symm ((c : ℝ) • _) ∈ S
          rw [map_smul]; exact hsmul (c : ℝ) c.2 _ ha
        isClosed' := hclosed.preimage e.symm.continuous }
    let Kset : Set (EuclideanSpace ℝ (Fin m ⊕ Fin m)) := K
    let D : ProperCone ℝ (EuclideanSpace ℝ (Fin m ⊕ Fin m)) := ProperCone.innerDual Kset
    have hK_mem : ∀ x, x ∈ Kset ↔ e.symm x ∈ S := fun _ ↦ Iff.rfl
    have hdual : ∀ y, y ∈ (D : Set _) ↔ e.symm y ∈ dualCone S := by
      intro y
      rw [SetLike.mem_coe, ProperCone.mem_innerDual, mem_dualCone_iff]
      refine ⟨fun hy z hz ↦ ?_, fun hy x hx ↦ ?_⟩
      · have h1 := hy (show e z ∈ Kset by rw [hK_mem, e.symm_apply_apply]; exact hz)
        rwa [← e.apply_symm_apply y, ← realInner_eq_inner_complexToRealEuclidean] at h1
      · have h1 := hy (e.symm x) (hK_mem x |>.mp hx)
        rwa [realInner_eq_inner_complexToRealEuclidean, e.apply_symm_apply,
          e.apply_symm_apply] at h1
    ext u
    rw [mem_dualCone_iff]
    have hbipolar : e u ∈ ProperCone.innerDual (D : Set _) ↔ u ∈ S := by
      dsimp [D, Kset]; rw [ProperCone.innerDual_innerDual]
      change e u ∈ Kset ↔ u ∈ S; rw [hK_mem, e.symm_apply_apply]
    rw [← hbipolar, ProperCone.mem_innerDual]
    refine ⟨fun hu y hy ↦ ?_, fun hu w hw ↦ ?_⟩
    · have h1 := hu (e.symm y) ((hdual y).mp hy)
      rwa [realInner_eq_inner_complexToRealEuclidean, e.apply_symm_apply] at h1
    · have h1 := hu ((hdual (e w)).mpr (by rwa [e.symm_apply_apply]))
      rwa [← realInner_eq_inner_complexToRealEuclidean] at h1

/-! ### Convex combinations, extreme points, and convex polytopes (`main.tex` lines 88–97) -/

/-- A point `a` is an `ℝ`-extreme point of `S` if and only if `a ∈ S` and `a` cannot be written as
a strict convex combination `t • b + (1 - t) • c` of two distinct points `b, c ∈ S` with
`t ∈ (0, 1)`. -/
theorem mem_extremePoints_iff_not_exists_convex_pair {m : ℕ} {S : Set (Fin m → ℂ)}
    {a : Fin m → ℂ} :
    a ∈ S.extremePoints ℝ ↔
      a ∈ S ∧ ¬ ∃ b ∈ S, ∃ c ∈ S, ∃ t ∈ Set.Ioo (0 : ℝ) 1,
        b ≠ c ∧ t • b + (1 - t) • c = a := by
  rw [mem_extremePoints]
  refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro hex ⟨b, hb, c, hc, t, ⟨ht0, ht1⟩, hbc, hcomb⟩
    obtain ⟨rfl, rfl⟩ :=
      hex b hb c hc ⟨t, 1 - t, ht0, sub_pos.mpr ht1, add_sub_cancel t 1, hcomb⟩
    exact hbc rfl
  · intro hnot b hb c hc hseg
    rcases eq_or_ne b c with rfl | hbc
    · obtain ⟨t₁, t₂, _, _, ht12, hcomb⟩ := hseg
      rw [← add_smul, ht12, one_smul] at hcomb
      exact ⟨hcomb, hcomb⟩
    · obtain ⟨t₁, t₂, ht₁, ht₂, ht12, hcomb⟩ := hseg
      have ht₂_eq : t₂ = 1 - t₁ := by linarith
      rw [ht₂_eq] at hcomb
      exact False.elim (hnot ⟨b, hb, c, hc, t₁, ⟨ht₁, by linarith⟩, hbc, hcomb⟩)

/-- Membership in `convexHull ℝ A` is equivalent to representation as a `Fin n`-indexed convex
combination of points of `A`. -/
theorem mem_convexHull_iff_exists_convexCombination {m : ℕ} {A : Set (Fin m → ℂ)}
    {z : Fin m → ℂ} :
    z ∈ convexHull ℝ A ↔
      ∃ (n : ℕ) (w : Fin n → ℝ) (p : Fin n → Fin m → ℂ),
        (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧ (∀ i, p i ∈ A) ∧ ∑ i, w i • p i = z := by
  rw [mem_convexHull_iff_exists_fintype]
  constructor
  · rintro ⟨ι, hfin, w', p', hw0, hw1, hp, hsum⟩
    let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
    refine ⟨Fintype.card ι, w' ∘ e, p' ∘ e, fun i ↦ hw0 (e i), ?_, fun i ↦ hp (e i), ?_⟩
    · simpa [Function.comp_def] using Equiv.sum_comp e w' |>.trans hw1
    · simpa [Function.comp_def] using Equiv.sum_comp e (fun x ↦ w' x • p' x) |>.trans hsum
  · rintro ⟨n, w, p, hw0, hw1, hp, hsum⟩
    exact ⟨Fin n, inferInstance, w, p, hw0, hw1, hp, hsum⟩

/-- Characterization of the convex hull: `S = convexHull ℝ A` if and only if `S` consists
precisely of all finite convex combinations of elements of `A`. -/
theorem eq_convexHull_iff_forall_mem_iff_convexCombination {m : ℕ} {S A : Set (Fin m → ℂ)} :
    S = convexHull ℝ A ↔
      ∀ z, z ∈ S ↔
        ∃ (n : ℕ) (w : Fin n → ℝ) (p : Fin n → Fin m → ℂ),
          (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧ (∀ i, p i ∈ A) ∧ ∑ i, w i • p i = z := by
  rw [Set.ext_iff]
  exact forall_congr' fun _ ↦ iff_congr Iff.rfl mem_convexHull_iff_exists_convexCombination

/-- Every `ℝ`-extreme point of `S = convexHull ℝ F` belongs to the finite generating set `F`. -/
theorem extremePoints_subset_of_eq_convexHull {m : ℕ} {S : Set (Fin m → ℂ)}
    {F : Finset (Fin m → ℂ)} (hS : S = convexHull ℝ (F : Set (Fin m → ℂ))) :
    S.extremePoints ℝ ⊆ (F : Set (Fin m → ℂ)) := by
  rw [hS]; exact extremePoints_convexHull_subset

/-- A subset `S ⊆ Fin m → ℂ` is a convex polytope if and only if `S` is convex, has finitely many
extreme points, and equals the convex hull of its extreme points. -/
theorem isPolytope_iff_eq_convexHull_extremePoints {m : ℕ} {S : Set (Fin m → ℂ)} :
    Convex.IsPolytope S ↔
      Convex ℝ S ∧ (S.extremePoints ℝ).Finite ∧ S = convexHull ℝ (S.extremePoints ℝ) := by
  constructor
  · intro hP
    obtain ⟨F, hF⟩ := Convex.isPolytope_iff.mp hP
    have hfin : (S.extremePoints ℝ).Finite :=
      F.finite_toSet.subset (extremePoints_subset_of_eq_convexHull hF.symm)
    have hcl : closure (convexHull ℝ (S.extremePoints ℝ)) = S :=
      closure_convexHull_extremePoints hP.isCompact hP.convex
    rw [(hfin.isClosed_convexHull ℝ).closure_eq] at hcl
    exact ⟨hP.convex, hfin, hcl.symm⟩
  · rintro ⟨_, hfin, hS⟩
    rw [Convex.isPolytope_iff]
    exact ⟨hfin.toFinset, by rw [hfin.coe_toFinset, ← hS]⟩

/-! ### Compactness and supporting hyperplanes (`main.tex` lines 101–113) -/

/-- Every nonempty convex polytope `S ⊆ Fin m → ℂ` is the continuous image of a finite-dimensional
standard simplex `Convexity.StdSimplex ℝ (Fin n)` under a convex-combination map `w ↦ ∑ i, w_i z_i`
with generators `z_i ∈ S`. -/
theorem exists_stdSimplex_continuous_surj_of_isPolytope {m : ℕ} {S : Set (Fin m → ℂ)}
    (hS : Convex.IsPolytope S) (hne : S.Nonempty) :
    ∃ (n : ℕ) (z : Fin n → Fin m → ℂ),
      0 < n ∧ (∀ i, z i ∈ S) ∧
      Continuous (fun w : Convexity.StdSimplex ℝ (Fin n) ↦ ∑ i, w.weights i • z i) ∧
      Set.range (fun w : Convexity.StdSimplex ℝ (Fin n) ↦ ∑ i, w.weights i • z i) = S := by
  obtain ⟨F, hF⟩ := Convex.isPolytope_iff.mp hS
  have hFne : F.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]; rintro rfl; simp [← hF] at hne
  let e : Fin F.card ≃ F := F.equivFin.symm
  let z : Fin F.card → Fin m → ℂ := fun i ↦ (e i).1
  have hzF : ∀ i, z i ∈ (F : Set (Fin m → ℂ)) := fun i ↦ (e i).2
  have hzS : ∀ i, z i ∈ S := fun i ↦ hF ▸ subset_convexHull ℝ _ (hzF i)
  refine ⟨F.card, z, F.card_pos.mpr hFne, hzS, by fun_prop, ?_⟩
  ext x
  rw [Set.mem_range, (eq_convexHull_iff_forall_mem_iff_convexCombination (S := S)
    (A := (F : Set (Fin m → ℂ)))).mp hF.symm]
  constructor
  · rintro ⟨w, rfl⟩
    exact ⟨F.card, fun i ↦ w.weights i, z, w.weights_nonneg, w.total_of_fintype, hzF, rfl⟩
  · intro hx
    obtain ⟨u, hu0, hu1, husum⟩ :=
      Finset.mem_convexHull'.mp (mem_convexHull_iff_exists_convexCombination.mpr hx)
    let w₀ : Fin F.card → ℝ := fun i ↦ u (e i).1
    have hw₀_nonneg : ∀ i, 0 ≤ w₀ i := fun i ↦ hu0 (e i).1 (e i).2
    have hw₀_sum : ∑ i, w₀ i = 1 := by
      have h1 : ∑ i, u (e i).1 = ∑ y : F, u y.1 := Equiv.sum_comp e fun y : F ↦ u y.1
      rwa [Finset.univ_eq_attach, Finset.sum_attach F u, hu1] at h1
    let w : Convexity.StdSimplex ℝ (Fin F.card) :=
      { weights := Finsupp.equivFunOnFinite.symm w₀
        nonneg i := by simpa using hw₀_nonneg i
        total := by simpa [Finsupp.sum_fintype] using hw₀_sum }
    refine ⟨w, ?_⟩
    have hsum : ∑ i, w.weights i • z i = ∑ y : F, u y.1 • y.1 :=
      Equiv.sum_comp e fun y : F ↦ u y.1 • y.1
    rwa [Finset.univ_eq_attach, Finset.sum_attach F (fun y ↦ u y • y), husum] at hsum

/-- Every convex polytope `S` in `Fin m → ℂ` is compact. -/
theorem isCompact_of_isPolytope {m : ℕ} {S : Set (Fin m → ℂ)}
    (hS : Convex.IsPolytope S) : IsCompact S := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · exact isCompact_empty
  · obtain ⟨_, _, _, _, hcont, hrange⟩ := exists_stdSimplex_continuous_surj_of_isPolytope hS hne
    rw [← hrange]; exact isCompact_range hcont

/-- Every convex polytope `S` in `Fin m → ℂ` is closed. -/
theorem isClosed_of_isPolytope {m : ℕ} {S : Set (Fin m → ℂ)}
    (hS : Convex.IsPolytope S) : IsClosed S :=
  (isCompact_of_isPolytope hS).isClosed

/-- Every supporting hyperplane `hyperplane c a` of a convex polytope `S ⊆ Fin m → ℂ` contains at
least one extreme point of `S`. -/
theorem exists_extremePoint_mem_hyperplane_of_isSupportingHyperplane {m : ℕ}
    {S : Set (Fin m → ℂ)} {c : Fin m → ℂ} {a : ℝ}
    (hS : Convex.IsPolytope S) (hH : IsSupportingHyperplane S c a) :
    ∃ z₀ ∈ S.extremePoints ℝ, z₀ ∈ hyperplane c a := by
  obtain ⟨⟨w, hw_front, hw_hyp⟩, hside⟩ := isSupportingHyperplane_iff.mp hH
  have hwS : w ∈ S := (isClosed_of_isPolytope hS).frontier_subset hw_front
  have hw_eq : realInner c w = a := mem_hyperplane_iff.mp hw_hyp
  obtain ⟨_, _, hS_ext⟩ := isPolytope_iff_eq_convexHull_extremePoints.mp hS
  obtain ⟨n, lam, z, hlam0, hlam1, hz_ext, hw_sum⟩ :=
    (eq_convexHull_iff_forall_mem_iff_convexCombination.mp hS_ext w).mp hwS
  have hsum_inner : ∑ i, lam i * realInner c (z i) = a := by
    rw [← realInner_sum_right, hw_sum, hw_eq]
  obtain ⟨i₀, _, hlam_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hlam1.trans_ne one_ne_zero)
  have hlam_pos : 0 < lam i₀ := (hlam0 i₀).lt_of_ne' hlam_ne
  by_contra! hno
  have hne_a : ∀ i, realInner c (z i) ≠ a := fun i ↦
    mem_hyperplane_iff.not.mp (hno (z i) (hz_ext i))
  rcases hside with hge | hle
  · have hlt : ∀ i, a < realInner c (z i) := fun i ↦
      (hge (z i) (extremePoints_subset (hz_ext i))).lt_of_ne' (hne_a i)
    have hstrict : ∑ i, lam i * a < ∑ i, lam i * realInner c (z i) :=
      Finset.sum_lt_sum (fun i _ ↦ mul_le_mul_of_nonneg_left (hlt i).le (hlam0 i))
        ⟨i₀, Finset.mem_univ i₀, mul_lt_mul_of_pos_left (hlt i₀) hlam_pos⟩
    rw [← Finset.sum_mul, hlam1, one_mul, hsum_inner] at hstrict
    exact lt_irrefl a hstrict
  · have hlt : ∀ i, realInner c (z i) < a := fun i ↦
      (hle (z i) (extremePoints_subset (hz_ext i))).lt_of_ne (hne_a i)
    have hstrict : ∑ i, lam i * realInner c (z i) < ∑ i, lam i * a :=
      Finset.sum_lt_sum (fun i _ ↦ mul_le_mul_of_nonneg_left (hlt i).le (hlam0 i))
        ⟨i₀, Finset.mem_univ i₀, mul_lt_mul_of_pos_left (hlt i₀) hlam_pos⟩
    rw [← Finset.sum_mul, hlam1, one_mul, hsum_inner] at hstrict
    exact lt_irrefl a hstrict

/-! ### Complex linear minimization and maximization (`main.tex` lines 120–165) -/

/-- For every nonempty convex polytope `S ⊆ Fin m → ℂ` and every vector `c`, the linear
minimization problem `min_{z ∈ S} realInner c z` admits an optimal feasible solution. -/
theorem exists_isMinLPOptimal_of_isPolytope {m : ℕ} {S : Set (Fin m → ℂ)}
    (hS : Convex.IsPolytope S) (hne : S.Nonempty) (c : Fin m → ℂ) :
    ∃ z₀, IsMinLPOptimal S c z₀ := by
  obtain ⟨z₀, hz₀S, hmin⟩ :=
    (isCompact_of_isPolytope hS).exists_isMinOn hne (continuous_realInner_right c).continuousOn
  exact ⟨z₀, isMinLPOptimal_iff.mpr ⟨hz₀S, isMinOn_iff.mp hmin⟩⟩

/-- When `c ≠ 0`, every optimal feasible solution `z₀` of `min_{z ∈ S} realInner c z` over a
convex polytope `S` lies in `frontier S`. -/
theorem mem_frontier_of_isMinLPOptimal {m : ℕ} {S : Set (Fin m → ℂ)} {c z₀ : Fin m → ℂ}
    (hS : Convex.IsPolytope S) (hc : c ≠ 0) (hz₀ : IsMinLPOptimal S c z₀) :
    z₀ ∈ frontier S := by
  obtain ⟨hz₀S, hopt⟩ := isMinLPOptimal_iff.mp hz₀
  rw [(isClosed_of_isPolytope hS).frontier_eq]
  refine ⟨hz₀S, fun hz₀_int ↦ ?_⟩
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hz₀_int)
  have hc_inner : 0 < realInner c c := realInner_self_pos_of_ne_zero hc
  have hc_norm : 0 < ‖c‖ := norm_pos_iff.mpr hc
  let ε : ℝ := r * realInner c c / ‖c‖
  have hε : 0 < ε := by positivity
  let s : ℝ := ε / (2 * realInner c c)
  have hs_pos : 0 < s := by positivity
  let zHat : Fin m → ℂ := z₀ - s • c
  have hzHat_mem : zHat ∈ S := by
    apply hball
    rw [Metric.mem_ball, dist_eq_norm, show zHat - z₀ = -(s • c) by dsimp [zHat]; abel,
      norm_neg, norm_smul, Real.norm_of_nonneg hs_pos.le]
    have hs_mul : s * ‖c‖ = r / 2 := by dsimp [s, ε]; field_simp [hc_inner.ne', hc_norm.ne']
    linarith
  have hval : realInner c zHat = realInner c z₀ - ε / 2 := by
    dsimp [zHat, s]; rw [realInner_sub_right, realInner_smul_right]
    rw [show ε / (2 * realInner c c) * realInner c c = ε / 2 by field_simp [hc_inner.ne']]
  linarith [hopt zHat hzHat_mem]

/-- When `c ≠ 0` and `z₀` is optimal for `min_{z ∈ S} realInner c z` over a convex polytope `S`,
`hyperplane c (realInner c z₀)` is a supporting hyperplane of `S`. -/
theorem isSupportingHyperplane_of_isMinLPOptimal {m : ℕ} {S : Set (Fin m → ℂ)}
    {c z₀ : Fin m → ℂ} (hS : Convex.IsPolytope S) (hc : c ≠ 0)
    (hz₀ : IsMinLPOptimal S c z₀) :
    IsSupportingHyperplane S c (realInner c z₀) := by
  rw [isSupportingHyperplane_iff]
  exact ⟨⟨z₀, mem_frontier_of_isMinLPOptimal hS hc hz₀, mem_hyperplane_iff.mpr rfl⟩,
    Or.inl (isMinLPOptimal_iff.mp hz₀).2⟩

/-- Genuine `c = 0` counterexample on `Fin 1 → ℂ`: the square `[-1, 1] + [-1, 1] i` is a nonempty
convex polytope for which `z₀ = 0` is optimal for `min_{z ∈ S} realInner 0 z` yet lies strictly in
`interior S` (`z₀ ∉ frontier S`). -/
theorem exists_convexPolytope_isMinLPOptimal_not_mem_frontier :
    ∃ (S : Set (Fin 1 → ℂ)) (z₀ : Fin 1 → ℂ),
      Convex.IsPolytope S ∧ S.Nonempty ∧ IsMinLPOptimal S 0 z₀ ∧ z₀ ∉ frontier S := by
  classical
  let p : Fin 4 → Fin 1 → ℂ :=
    ![fun _ ↦ 1 + Complex.I, fun _ ↦ 1 - Complex.I,
      fun _ ↦ -1 + Complex.I, fun _ ↦ -1 - Complex.I]
  let F : Finset (Fin 1 → ℂ) := Finset.univ.image p
  let S : Set (Fin 1 → ℂ) := convexHull ℝ (F : Set (Fin 1 → ℂ))
  have hball : Metric.ball (0 : Fin 1 → ℂ) 1 ⊆ S := by
    intro z hz
    rw [Metric.mem_ball, dist_zero_right] at hz
    have hz0 : ‖z 0‖ < 1 := (norm_le_pi_norm z 0).trans_lt hz
    obtain ⟨hre_lo, hre_hi⟩ := abs_le.mp ((Complex.abs_re_le_norm (z 0)).trans hz0.le)
    obtain ⟨him_lo, him_hi⟩ := abs_le.mp ((Complex.abs_im_le_norm (z 0)).trans hz0.le)
    let x : ℝ := (z 0).re
    let y : ℝ := (z 0).im
    let w : Fin 4 → ℝ :=
      ![(1 + x) * (1 + y) / 4, (1 + x) * (1 - y) / 4,
        (1 - x) * (1 + y) / 4, (1 - x) * (1 - y) / 4]
    refine mem_convexHull_of_exists_fintype w p ?_ ?_ ?_ ?_
    · intro i; fin_cases i <;> simp [w, x, y] <;> nlinarith
    · simp [Fin.sum_univ_four, w]; ring
    · intro i; exact Finset.mem_coe.mpr (Finset.mem_image_of_mem p (Finset.mem_univ i))
    · ext j; fin_cases j; apply Complex.ext
      · simp [Fin.sum_univ_four, p, w, x]; ring
      · simp [Fin.sum_univ_four, p, w, y]; ring
  have h0_int : (0 : Fin 1 → ℂ) ∈ interior S :=
    mem_interior.mpr ⟨Metric.ball 0 1, hball, Metric.isOpen_ball, Metric.mem_ball_self zero_lt_one⟩
  have h0_mem : (0 : Fin 1 → ℂ) ∈ S := interior_subset h0_int
  refine ⟨S, 0, Convex.isPolytope_convexHull_finset F, ⟨0, h0_mem⟩,
    isMinLPOptimal_iff.mpr ⟨h0_mem, fun z _ ↦ by simp⟩, fun hfront ↦ hfront.2 h0_int⟩

/-- For every nonempty convex polytope `S ⊆ Fin m → ℂ` and every objective vector `c` (including
`c = 0`), `min_{z ∈ S} realInner c z` attains its minimum at an extreme point of `S`. -/
theorem exists_extremePoint_isMinLPOptimal_of_isPolytope {m : ℕ} {S : Set (Fin m → ℂ)}
    (hS : Convex.IsPolytope S) (hne : S.Nonempty) (c : Fin m → ℂ) :
    ∃ z₀ ∈ S.extremePoints ℝ, IsMinLPOptimal S c z₀ := by
  by_cases hc : c = 0
  · subst hc
    obtain ⟨z₀, hz₀⟩ := (isCompact_of_isPolytope hS).extremePoints_nonempty hne
    exact ⟨z₀, hz₀, isMinLPOptimal_iff.mpr ⟨extremePoints_subset hz₀, fun z _ ↦ by simp⟩⟩
  · obtain ⟨w, hw⟩ := exists_isMinLPOptimal_of_isPolytope hS hne c
    obtain ⟨z₀, hz₀_ext, hz₀_hyp⟩ :=
      exists_extremePoint_mem_hyperplane_of_isSupportingHyperplane hS
        (isSupportingHyperplane_of_isMinLPOptimal hS hc hw)
    refine ⟨z₀, hz₀_ext, isMinLPOptimal_iff.mpr ⟨extremePoints_subset hz₀_ext, fun z hz ↦ ?_⟩⟩
    rw [mem_hyperplane_iff.mp hz₀_hyp]
    exact (isMinLPOptimal_iff.mp hw).2 z hz

/-- Maximizing `realInner c z` over `S` is equivalent to minimizing `realInner (-c) z` over `S`. -/
theorem isMaxLPOptimal_iff_isMinLPOptimal_neg {m : ℕ} {S : Set (Fin m → ℂ)}
    {c z₀ : Fin m → ℂ} :
    IsMaxLPOptimal S c z₀ ↔ IsMinLPOptimal S (-c) z₀ := by
  rw [isMaxLPOptimal_iff, isMinLPOptimal_iff]
  refine and_congr_right fun _ ↦ forall₂_congr fun z _ ↦ ?_
  rw [realInner_neg_left, realInner_neg_left, neg_le_neg_iff]

/-- For every nonempty convex polytope `S ⊆ Fin m → ℂ` and every vector `c`, the linear
maximization problem `max_{z ∈ S} realInner c z` admits an optimal feasible solution. -/
theorem exists_isMaxLPOptimal_of_isPolytope {m : ℕ} {S : Set (Fin m → ℂ)}
    (hS : Convex.IsPolytope S) (hne : S.Nonempty) (c : Fin m → ℂ) :
    ∃ z₀, IsMaxLPOptimal S c z₀ := by
  obtain ⟨z₀, hz₀⟩ := exists_isMinLPOptimal_of_isPolytope hS hne (-c)
  exact ⟨z₀, isMaxLPOptimal_iff_isMinLPOptimal_neg.mpr hz₀⟩

/-- When `c ≠ 0`, every optimal feasible solution `z₀` of `max_{z ∈ S} realInner c z` over a
convex polytope `S` lies in `frontier S`. -/
theorem mem_frontier_of_isMaxLPOptimal {m : ℕ} {S : Set (Fin m → ℂ)} {c z₀ : Fin m → ℂ}
    (hS : Convex.IsPolytope S) (hc : c ≠ 0) (hz₀ : IsMaxLPOptimal S c z₀) :
    z₀ ∈ frontier S :=
  mem_frontier_of_isMinLPOptimal hS (neg_ne_zero.mpr hc)
    (isMaxLPOptimal_iff_isMinLPOptimal_neg.mp hz₀)

/-- When `c ≠ 0` and `z₀` is optimal for `max_{z ∈ S} realInner c z` over a convex polytope `S`,
`hyperplane c (realInner c z₀)` is a supporting hyperplane of `S`. -/
theorem isSupportingHyperplane_of_isMaxLPOptimal {m : ℕ} {S : Set (Fin m → ℂ)}
    {c z₀ : Fin m → ℂ} (hS : Convex.IsPolytope S) (hc : c ≠ 0)
    (hz₀ : IsMaxLPOptimal S c z₀) :
    IsSupportingHyperplane S c (realInner c z₀) := by
  rw [isSupportingHyperplane_iff]
  exact ⟨⟨z₀, mem_frontier_of_isMaxLPOptimal hS hc hz₀, mem_hyperplane_iff.mpr rfl⟩,
    Or.inr (isMaxLPOptimal_iff.mp hz₀).2⟩

/-- Genuine `c = 0` maximization counterexample on `Fin 1 → ℂ`: an interior point of a
full-dimensional convex polytope is optimal for `max_{z ∈ S} realInner 0 z` yet does not belong
to `frontier S`. -/
theorem exists_convexPolytope_isMaxLPOptimal_not_mem_frontier :
    ∃ (S : Set (Fin 1 → ℂ)) (z₀ : Fin 1 → ℂ),
      Convex.IsPolytope S ∧ S.Nonempty ∧ IsMaxLPOptimal S 0 z₀ ∧ z₀ ∉ frontier S := by
  obtain ⟨S, z₀, hP, hne, hmin, hnf⟩ := exists_convexPolytope_isMinLPOptimal_not_mem_frontier
  exact ⟨S, z₀, hP, hne, isMaxLPOptimal_iff_isMinLPOptimal_neg.mpr (by simpa using hmin), hnf⟩

/-- For every nonempty convex polytope `S ⊆ Fin m → ℂ` and every objective vector `c` (including
`c = 0`), `max_{z ∈ S} realInner c z` attains its maximum at an extreme point of `S`. -/
theorem exists_extremePoint_isMaxLPOptimal_of_isPolytope {m : ℕ} {S : Set (Fin m → ℂ)}
    (hS : Convex.IsPolytope S) (hne : S.Nonempty) (c : Fin m → ℂ) :
    ∃ z₀ ∈ S.extremePoints ℝ, IsMaxLPOptimal S c z₀ := by
  obtain ⟨z₀, hz₀_ext, hz₀_min⟩ := exists_extremePoint_isMinLPOptimal_of_isPolytope hS hne (-c)
  exact ⟨z₀, hz₀_ext, isMaxLPOptimal_iff_isMinLPOptimal_neg.mpr hz₀_min⟩

/-! ### Dual sector cone and Complex LCP (`main.tex` lines 166–177) -/

private theorem conj_mul_re_eq_norm_mul_cos_arg_sub (u v : ℂ) :
    (conj u * v).re = ‖u‖ * ‖v‖ * Real.cos (v.arg - u.arg) := by
  rw [Complex.mul_re, Complex.conj_re, Complex.conj_im, ← Complex.norm_mul_cos_arg u,
    ← Complex.norm_mul_cos_arg v, ← Complex.norm_mul_sin_arg u, ← Complex.norm_mul_sin_arg v,
    Real.cos_sub]
  ring

/-- For `0 ≤ α ≤ π / 2`, the dual cone of the sector cone `sectorCone m α` is the complementary
sector cone `{w | ∀ i, |(w i).arg| ≤ π / 2 - α}`. -/
theorem mem_dualCone_sectorCone_iff {m : ℕ} {α : ℝ} (hα0 : 0 ≤ α) (hα : α ≤ Real.pi / 2)
    {w : Fin m → ℂ} :
    w ∈ dualCone (sectorCone m α) ↔ ∀ i, |(w i).arg| ≤ Real.pi / 2 - α := by
  rw [mem_dualCone_iff]
  constructor
  · intro hw i
    have htest : ∀ u : ℂ, |u.arg| ≤ α → 0 ≤ (conj u * w i).re := by
      intro u hu
      let z : Fin m → ℂ := Pi.single i u
      have hz : z ∈ sectorCone m α := by
        rw [mem_sectorCone_iff]; intro j
        by_cases hji : j = i
        · subst hji; simpa [z] using hu
        · simp [z, Pi.single_eq_of_ne hji, hα0]
      have hinner := hw z hz
      rw [realInner_apply, Finset.sum_eq_single i (fun j _ hji ↦ by
        simp [z, Pi.single_eq_of_ne hji]) (fun hi ↦ False.elim (hi (Finset.mem_univ i)))] at hinner
      simpa [z] using hinner
    by_cases hwi : w i = 0
    · simp [hwi]; linarith
    · have hnorm : 0 < ‖w i‖ := norm_pos_iff.mpr hwi
      have hre_nonneg : 0 ≤ (w i).re := by simpa using htest 1 (by simp [hα0])
      obtain ⟨hθ_lo, hθ_hi⟩ := abs_le.mp (Complex.abs_arg_le_pi_div_two_iff.mpr hre_nonneg)
      have hcos_test : ∀ φ : ℝ, |φ| ≤ α → 0 ≤ Real.cos ((w i).arg - φ) := by
        intro φ hφ
        obtain ⟨hφ_lo, hφ_hi⟩ := abs_le.mp hφ
        have hπ : 0 < Real.pi := Real.pi_pos
        let u : ℂ := Complex.cos φ + Complex.sin φ * Complex.I
        have hu_arg : u.arg = φ := Complex.arg_cos_add_sin_mul_I ⟨by linarith, by linarith⟩
        have h1 := htest u (hu_arg.symm ▸ hφ)
        rw [conj_mul_re_eq_norm_mul_cos_arg_sub, Complex.norm_cos_add_sin_mul_I φ, hu_arg,
          one_mul] at h1
        exact nonneg_of_mul_nonneg_right h1 hnorm
      rw [abs_le]
      have hπ : 0 < Real.pi := Real.pi_pos
      refine ⟨?_, ?_⟩
      · by_contra! hlt
        have hcos := hcos_test α (by rw [abs_of_nonneg hα0])
        rw [← Real.cos_neg, neg_sub] at hcos
        linarith [Real.cos_neg_of_pi_div_two_lt_of_lt (x := α - (w i).arg)
          (by linarith) (by linarith)]
      · by_contra! hgt
        have hcos := hcos_test (-α) (by rw [abs_neg, abs_of_nonneg hα0])
        rw [sub_neg_eq_add] at hcos
        linarith [Real.cos_neg_of_pi_div_two_lt_of_lt (x := (w i).arg + α)
          (by linarith) (by linarith)]
  · intro hw z hz
    rw [mem_sectorCone_iff] at hz
    rw [realInner_apply]
    refine Finset.sum_nonneg fun i _ ↦ ?_
    rw [conj_mul_re_eq_norm_mul_cos_arg_sub]
    have hdiff : |(w i).arg - (z i).arg| ≤ Real.pi / 2 :=
      (abs_sub _ _).trans ((add_le_add (hw i) (hz i)).trans_eq (sub_add_cancel _ _))
    exact mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      (Real.cos_nonneg_of_mem_Icc (abs_le.mp hdiff))

/-- Constant-angle Complex LCP solutions (`γ = fun _ ↦ α` with `0 ≤ α ≤ π / 2`) are characterized
by conic membership `x ∈ sectorCone p α`, `q + M *ᵥ x ∈ dualCone (sectorCone p α)`, and
complementarity `realInner x (q + M *ᵥ x) = 0`. -/
theorem isComplexLCPSolution_const_iff_mem_sectorCone_and_dualCone {p : ℕ}
    {M : Matrix (Fin p) (Fin p) ℂ} {q : Fin p → ℂ} {α : ℝ}
    (hα0 : 0 ≤ α) (hα : α ≤ Real.pi / 2) {x : Fin p → ℂ} :
    IsComplexLCPSolution M q (fun _ ↦ α) x ↔
      x ∈ sectorCone p α ∧ q + M *ᵥ x ∈ dualCone (sectorCone p α) ∧
        realInner x (q + M *ᵥ x) = 0 := by
  rw [isComplexLCPSolution_iff, mem_sectorCone_iff, mem_dualCone_sectorCone_iff hα0 hα]

/-- Non-degenerate `p = 2` Complex LCP witness with `M ≠ 0`, `q ≠ 0`, `x ≠ 0`, `q + M *ᵥ x ≠ 0`,
and `0 ≤ γ k ≤ π / 2`, exhibiting genuine complex complementarity (`x 0 = 1` and
`(q + M *ᵥ x) 0 = i` both nonzero with `Re(conj 1 * i) = 0`). -/
theorem exists_nontrivial_isComplexLCPSolution :
    ∃ (M : Matrix (Fin 2) (Fin 2) ℂ) (q : Fin 2 → ℂ) (γ : Fin 2 → ℝ) (x : Fin 2 → ℂ),
      M ≠ 0 ∧ q ≠ 0 ∧ x ≠ 0 ∧ q + M *ᵥ x ≠ 0 ∧
      (∀ k, 0 ≤ γ k ∧ γ k ≤ Real.pi / 2) ∧
      IsComplexLCPSolution M q γ x := by
  let M : Matrix (Fin 2) (Fin 2) ℂ := !![Complex.I, 0; 1, 1]
  let q : Fin 2 → ℂ := ![0, 1]
  let γ : Fin 2 → ℝ := ![0, Real.pi / 4]
  let x : Fin 2 → ℂ := ![1, 0]
  have hy0 : (q + M *ᵥ x) 0 = Complex.I := by simp [M, q, x]
  have hy1 : (q + M *ᵥ x) 1 = 2 := by simp [M, q, x]; norm_num
  refine ⟨M, q, γ, x, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hM; have h00 : M 0 0 = 0 := by simp [hM]
    simp [M] at h00
  · intro hq; have hq1 : q 1 = 0 := by simp [hq]
    simp [q] at hq1
  · intro hx; have hx0 : x 0 = 0 := by simp [hx]
    simp [x] at hx0
  · intro hy; exact Complex.I_ne_zero (hy0.symm.trans (congr_fun hy 0))
  · intro k
    have hπ : 0 < Real.pi := Real.pi_pos
    fin_cases k <;> dsimp [γ] <;> constructor <;> linarith
  · rw [isComplexLCPSolution_iff]
    have hπ : 0 < Real.pi := Real.pi_pos
    refine ⟨?_, ?_, ?_⟩
    · intro k
      fin_cases k
      · simp [x, γ]
      · simp [x, γ]; linarith
    · intro k
      fin_cases k
      · simp [hy0, γ, abs_of_pos Real.pi_div_two_pos]
      · simp [hy1, γ]; linarith
    · rw [realInner_apply, Fin.sum_univ_two, hy0, hy1]; simp [x]

end Papers.arxiv_2204_02277
