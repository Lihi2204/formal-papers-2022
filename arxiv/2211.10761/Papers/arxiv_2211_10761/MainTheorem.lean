module

/- Source paper attribution (adapted work):
Author: Mykhailo Zarichnyi
Title: There is no universal proper metric spaces for asymptotic dimension 1
Source: arXiv:2211.10761 (2022-11-19), https://arxiv.org/abs/2211.10761
Copyright © 2022 Mykhailo Zarichnyi (retained under the license).
License: Creative Commons Attribution 4.0 International (CC BY 4.0),
https://creativecommons.org/licenses/by/4.0/
(legal code: https://creativecommons.org/licenses/by/4.0/legalcode).
Distributed without warranties (see Section 5 of CC BY 4.0).
Modifications: this Lean 4 module is an AI-generated formalization adapted from the source
preprint; no endorsement by the original author is implied. -/
public import Papers.arxiv_2211_10761.BranchingTree
public import Papers.arxiv_2211_10761.PackingGrowth
public import Papers.arxiv_2211_10761.Preliminaries

/-!
# Non-Universality of Proper Metric Spaces for Asymptotic Dimension $\ge 1$

This module completes the formalization of Mykhailo Zarichnyi, *There is no universal proper metric
spaces for asymptotic dimension 1* (`arXiv:2211.10761`, dated 2022-11-19,
https://arxiv.org/abs/2211.10761), assembling the preliminaries, ball-packing growth
diagonalization, and scaled branching trees into the main non-universality theorems and Section 4
bounded-geometry analysis:

1. **Universe-lifting transfers and exact dimension of `ZarichnyiTreeS`**:
   - Isometric and `ULift` permanence for `ProperSpace` (`properSpace_ulift`), `HasAsdimLE`
     (`hasAsdimLE_ulift_iff`), and `IsMetricCoarseEmbedding` (`isMetricCoarseEmbedding_of_isometry`,
     `IsMetricCoarseEmbedding.comp_isometry`, `isMetricCoarseEmbedding_uliftUp`,
     `isMetricCoarseEmbedding_uliftDown`, `isMetricCoarseEmbedding_comp_uliftUp_iff`).
   - Metric unboundedness (`not_boundedSpace_zarichnyiTreeS`), refutation of dimension `0`
     (`not_hasAsdimLE_zero_zarichnyiTreeS`), exact Gromov asymptotic dimension `1`
     (`asymptoticDim_zarichnyiTreeS`), and a bundled non-vacuity witness on `ℝ`
     (`zarichnyiTreeS_dominating_real_witness`).
2. **Main theorem for asymptotic dimension `1` (Section 3)**:
   - `not_exists_isMetricCoarseEmbedding_zarichnyiTreeS_dominating`: for any proper metric space
     `X` with basepoint `x₀ : X`, the diagonalizing tree `ZarichnyiTreeS (dominatingGrowthSeq x₀)`
     admits no metric coarse embedding into `X`.
   - `no_universal_proper_metric_space_asdim_one` and
     `no_universal_proper_metric_space_asdim_one_coarse`: no proper metric space `X : Type v`
     coarsely embeds all proper metric spaces `Y : Type u` of asymptotic dimension at most `1`.
3. **Non-universality for all `n ≥ 1` (Abstract and Section 1)**:
   - `no_universal_proper_metric_space_asdim_ge_one`,
     `no_universal_proper_metric_space_in_class_asdim_ge_one`,
     `no_universal_proper_metric_space_asdim_ge_one_coarse`, and
     `no_universal_proper_metric_space_in_class_asdim_ge_one_coarse`: negative resolution of the
     Ma–Siegert–Dydak question for every dimension bound `n ≥ 1`.
4. **Bounded-geometry obstruction and open question (Section 4)**:
   - `not_hasBoundedGeometryAtOne_treeOneSpace_of_unbounded`,
     `not_hasBoundedGeometryAtOne_zarichnyiTreeS_of_unbounded`,
     `not_hasBoundedGeometryAtOne_treeOneSpace_dominating`, and
     `not_hasBoundedGeometryAtOne_zarichnyiTreeS_dominating`: unbounded branching destroys
     unit-scale bounded geometry on both $T_1(\Psi)$ and $S(\Psi)$.
   - `ZarichnyiBoundedGeometryQuestion`, `zarichnyiBoundedGeometryQuestion_def`, and
     `ZarichnyiBoundedGeometryQuestion.mono`: formal statement and dimension monotonicity of
     Zarichnyi's Section 4 open question for proper metric spaces of bounded geometry.

## Main declarations

- `properSpace_ulift`, `isMetricCoarseEmbedding_of_isometry`,
  `IsMetricCoarseEmbedding.comp_isometry`, `isMetricCoarseEmbedding_uliftUp`,
  `isMetricCoarseEmbedding_uliftDown`, `hasAsdimLE_ulift_iff`,
  `isMetricCoarseEmbedding_comp_uliftUp_iff`.
- `isGeodesicMetricSpace_zarichnyiTreeS`, `hasAsdimLE_one_zarichnyiTreeS`,
  `not_boundedSpace_zarichnyiTreeS`, `not_hasAsdimLE_zero_zarichnyiTreeS`,
  `asymptoticDim_zarichnyiTreeS`, `zarichnyiTreeS_dominating_real_witness`.
- `not_exists_isMetricCoarseEmbedding_zarichnyiTreeS_dominating`,
  `no_universal_proper_metric_space_asdim_one`,
  `no_universal_proper_metric_space_asdim_one_coarse`.
- `no_universal_proper_metric_space_asdim_ge_one`,
  `no_universal_proper_metric_space_in_class_asdim_ge_one`,
  `no_universal_proper_metric_space_asdim_ge_one_coarse`,
  `no_universal_proper_metric_space_in_class_asdim_ge_one_coarse`.
- `not_hasBoundedGeometryAtOne_treeOneSpace_of_unbounded`,
  `not_hasBoundedGeometryAtOne_zarichnyiTreeS_of_unbounded`,
  `not_hasBoundedGeometryAtOne_treeOneSpace_dominating`,
  `not_hasBoundedGeometryAtOne_zarichnyiTreeS_dominating`,
  `ZarichnyiBoundedGeometryQuestion`, `zarichnyiBoundedGeometryQuestion_def`,
  `ZarichnyiBoundedGeometryQuestion.mono`.

## Source correspondence

References to `arXiv:2211.10761` (dated 2022-11-19, `main.tex`):
- Abstract and Section 1 (`main.tex`, lines 81–82, 101–103):
  `no_universal_proper_metric_space_asdim_ge_one`,
  `no_universal_proper_metric_space_in_class_asdim_ge_one`,
  `no_universal_proper_metric_space_asdim_ge_one_coarse`,
  `no_universal_proper_metric_space_in_class_asdim_ge_one_coarse`.
- Section 3 main theorem and proof (`main.tex`, lines 133–156):
  `not_exists_isMetricCoarseEmbedding_zarichnyiTreeS_dominating`,
  `no_universal_proper_metric_space_asdim_one`,
  `no_universal_proper_metric_space_asdim_one_coarse`,
  `asymptoticDim_zarichnyiTreeS`,
  `zarichnyiTreeS_dominating_real_witness`.
- Section 4 bounded geometry remarks and question (`main.tex`, lines 162–166):
  `not_hasBoundedGeometryAtOne_treeOneSpace_of_unbounded`,
  `not_hasBoundedGeometryAtOne_zarichnyiTreeS_of_unbounded`,
  `not_hasBoundedGeometryAtOne_treeOneSpace_dominating`,
  `not_hasBoundedGeometryAtOne_zarichnyiTreeS_dominating`,
  `ZarichnyiBoundedGeometryQuestion`,
  `ZarichnyiBoundedGeometryQuestion.mono`.

## Formalization notes

Notational clarifications on Sections 3 and 4 of `arXiv:2211.10761` (dated 2022-11-19):
1. In `main.tex` lines 144 and 146, segments and rescaled trees are attached at
   $n - 1 \in \mathbb{R}_+$ for $n \in \mathbb{N}$ (using the positive-integer convention
   $\mathbb{N} = \{1, 2, \dots\}$); with $0 \in \mathbb{N}$ in Lean, attachment levels carry the
   explicit hypothesis `1 ≤ n` (`1 ≤ k`).
2. In `main.tex` line 151, the displayed triangle-inequality estimate writes $d_X(x_0, f(n_{T_k}))$
   in place of $d_X(x_0, f(0_{T_k}))$ and $d_X(f(0_{T_k}), n_{T_k})$ in place of
   $d_X(f(0_{T_k}), f(n_{T_k}))$. Moreover, because $\Phi(r)$ is taken over open balls $B_r(x_0)$,
   choosing $m = \lceil d_X(x_0, f(0_{T_k})) + \lambda k + s \rceil_+ + 1$ guarantees the strict
   inclusion $f(a) \in B_{m n + m}(x_0)$ for every level-$n$ leaf $a$ of $T_k$.
3. In `main.tex` line 165, "proper metric into which" omits the noun "space" ("proper metric space
   into which").
-/

public section

open Filter Set Metric

namespace Papers.arxiv_2211_10761

/-! ### 1. `ULift` Permanence and Exact Asymptotic Dimension of `ZarichnyiTreeS` -/

section ULiftAndZarichnyiTreeS

private lemma isometry_uliftUp.{u, v} {β : Type v} [PseudoMetricSpace β] :
    Isometry (ULift.up : β → ULift.{u} β) :=
  Isometry.of_dist_eq fun _ _ ↦ rfl

private lemma isometry_uliftDown.{u, v} {β : Type v} [PseudoMetricSpace β] :
    Isometry (ULift.down : ULift.{u} β → β) :=
  Isometry.of_dist_eq fun _ _ ↦ rfl

/-- Universe lifting preserves `ProperSpace` on pseudometric spaces. -/
theorem properSpace_ulift.{u, v} {β : Type v} [PseudoMetricSpace β] (hβ : ProperSpace β) :
    ProperSpace (ULift.{u} β) := by
  let _ : ProperSpace β := hβ
  refine ⟨fun x r ↦ ?_⟩
  have hcb : closedBall x r = (ULift.up : β → ULift.{u} β) '' closedBall x.down r := by
    ext y
    refine ⟨fun hy ↦ ⟨y.down, hy, rfl⟩, ?_⟩
    rintro ⟨z, hz, rfl⟩
    exact hz
  rw [hcb]
  exact (isCompact_closedBall x.down r).image isometry_uliftUp.continuous

/-- Every isometric embedding between pseudometric spaces is a metric coarse embedding. -/
theorem isMetricCoarseEmbedding_of_isometry {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] {f : X → Y} (hf : Isometry f) :
    IsMetricCoarseEmbedding f := by
  rw [isMetricCoarseEmbedding_def, isCoarselyUniform_def]
  exact ⟨⟨id, monotoneOn_id, mapsTo_id _, tendsto_id, fun x y ↦ (hf.dist_eq x y).le⟩,
    ⟨id, monotoneOn_id, mapsTo_id _, tendsto_id, fun x y ↦ (hf.dist_eq x y).ge⟩⟩

/-- Precomposing a metric coarse embedding with an isometry preserves
`IsMetricCoarseEmbedding`. -/
theorem IsMetricCoarseEmbedding.comp_isometry {X Y Z : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] [PseudoMetricSpace Z] {f : Y → Z} {g : X → Y}
    (hf : IsMetricCoarseEmbedding f) (hg : Isometry g) :
    IsMetricCoarseEmbedding (f ∘ g) := by
  rw [isMetricCoarseEmbedding_def, isCoarselyUniform_def] at hf ⊢
  rcases hf with ⟨⟨φ, hφm, hφi, hφt, hφb⟩, ⟨ψ, hψm, hψi, hψt, hψb⟩⟩
  refine ⟨⟨φ, hφm, hφi, hφt, fun x y ↦ ?_⟩, ⟨ψ, hψm, hψi, hψt, fun x y ↦ ?_⟩⟩
  · simpa only [Function.comp_apply, hg.dist_eq] using hφb (g x) (g y)
  · simpa only [Function.comp_apply, hg.dist_eq] using hψb (g x) (g y)

/-- `ULift.up` is a metric coarse embedding into `ULift.{u} β`. -/
theorem isMetricCoarseEmbedding_uliftUp.{u, v} (β : Type v) [PseudoMetricSpace β] :
    IsMetricCoarseEmbedding (ULift.up : β → ULift.{u} β) :=
  isMetricCoarseEmbedding_of_isometry isometry_uliftUp.{u, v}

/-- `ULift.down` is a metric coarse embedding out of `ULift.{u} β`. -/
theorem isMetricCoarseEmbedding_uliftDown.{u, v} (β : Type v) [PseudoMetricSpace β] :
    IsMetricCoarseEmbedding (ULift.down : ULift.{u} β → β) :=
  isMetricCoarseEmbedding_of_isometry isometry_uliftDown.{u, v}

/-- Universe lifting preserves and reflects `HasAsdimLE n`. -/
@[simp, grind =]
theorem hasAsdimLE_ulift_iff.{u, v} {n : ℕ} {β : Type v} [PseudoMetricSpace β] :
    HasAsdimLE n (ULift.{u} β) ↔ HasAsdimLE n β :=
  ⟨fun h ↦ (isMetricCoarseEmbedding_uliftUp.{u, v} β).hasAsdimLE h,
    fun h ↦ (isMetricCoarseEmbedding_uliftDown.{u, v} β).hasAsdimLE h⟩

/-- Precomposing `f : ULift.{u} β → X` with `ULift.up` preserves and reflects
`IsMetricCoarseEmbedding`. -/
@[simp, grind =]
theorem isMetricCoarseEmbedding_comp_uliftUp_iff.{u, v} {β : Type v} {X : Type*}
    [PseudoMetricSpace β] [PseudoMetricSpace X] {f : ULift.{u} β → X} :
    IsMetricCoarseEmbedding (f ∘ ULift.up) ↔ IsMetricCoarseEmbedding f :=
  ⟨fun h ↦ h.comp_isometry isometry_uliftDown.{u, v},
    fun h ↦ h.comp_isometry isometry_uliftUp.{u, v}⟩

/-- `ZarichnyiTreeS ψ` satisfies `IsGeodesicMetricSpace` for every multiplicity sequence
`ψ : ℕ → ℕ`. -/
theorem isGeodesicMetricSpace_zarichnyiTreeS (ψ : ℕ → ℕ) :
    IsGeodesicMetricSpace (ZarichnyiTreeS ψ) :=
  isGeodesicMetricSpace_iff_tauCeti.mpr (isGeodesicSpace_zarichnyiTreeS ψ)

/-- `ZarichnyiTreeS ψ` satisfies `HasAsdimLE 1` for every multiplicity sequence `ψ : ℕ → ℕ`. -/
theorem hasAsdimLE_one_zarichnyiTreeS (ψ : ℕ → ℕ) :
    HasAsdimLE 1 (ZarichnyiTreeS ψ) :=
  hasAsdimLE_iff_hasAsymptoticDimLE.mpr (hasAsymptoticDimLE_one_zarichnyiTreeS ψ)

private lemma dist_zarichnyiTreeS_mainSpine_zero (ψ : ℕ → ℕ) (m : ℕ) :
    dist (TreeGluedSpace.piecePt (D := zarichnyiSGluing ψ) (.mainSpine 0) PUnit.unit)
      (TreeGluedSpace.piecePt (.mainSpine m) PUnit.unit) = (m : ℝ) := by
  induction m with
  | zero => simp only [Nat.cast_zero, dist_self]
  | succ m ih =>
    have hne : (ZarichnyiSIdx.mainSpine (m + 1) : ZarichnyiSIdx ψ) ≠
        (zarichnyiSGluing ψ).tree.root := fun h ↦ by cases h
    have hd := TreeGluedSpace.dist_rootOrigin_piecePt_of_ne_root (zarichnyiSGluing ψ) hne
      ((zarichnyiSGluing ψ).attachChild (.mainSpine (m + 1)))
    rw [dist_self, add_zero, zarichnyiSGluing_tree, zarichnyiSRootedTree_root,
      zarichnyiSRootedTree_parent_mainSpine_succ, zarichnyiSGluing_edgeLen_mainSpine] at hd
    change dist (TreeGluedSpace.piecePt (D := zarichnyiSGluing ψ) (.mainSpine 0) PUnit.unit)
        (TreeGluedSpace.piecePt (.mainSpine (m + 1)) PUnit.unit) =
      dist (TreeGluedSpace.piecePt (D := zarichnyiSGluing ψ) (.mainSpine 0) PUnit.unit)
        (TreeGluedSpace.piecePt (.mainSpine m) PUnit.unit) + 1 at hd
    rw [hd, ih]
    push_cast
    ring

/-- `ZarichnyiTreeS ψ` is metrically unbounded for every multiplicity sequence `ψ : ℕ → ℕ`,
witnessed by the main-ray vertices `.mainSpine m` at distance `m` from `.mainSpine 0`. -/
theorem not_boundedSpace_zarichnyiTreeS (ψ : ℕ → ℕ) :
    ¬ BoundedSpace (ZarichnyiTreeS ψ) := by
  intro hbdd
  obtain ⟨C, hC⟩ := isBounded_iff.mp hbdd.bounded_univ
  obtain ⟨m, hm⟩ := exists_nat_gt C
  have hle := hC
    (mem_univ (TreeGluedSpace.piecePt (D := zarichnyiSGluing ψ) (.mainSpine 0) PUnit.unit))
    (mem_univ (TreeGluedSpace.piecePt (D := zarichnyiSGluing ψ) (.mainSpine m) PUnit.unit))
  rw [dist_zarichnyiTreeS_mainSpine_zero] at hle
  linarith

/-- `ZarichnyiTreeS ψ` does not have asymptotic dimension `0` for any `ψ : ℕ → ℕ`. -/
theorem not_hasAsdimLE_zero_zarichnyiTreeS (ψ : ℕ → ℕ) :
    ¬ HasAsdimLE 0 (ZarichnyiTreeS ψ) := by
  rw [hasAsdimLE_iff_hasAsymptoticDimLE]
  intro h0
  let _ : TauCeti.IsGeodesicSpace (ZarichnyiTreeS ψ) := isGeodesicSpace_zarichnyiTreeS ψ
  have hdim0 :
      @CoarseSpace.asymptoticDim (ZarichnyiTreeS ψ) (CoarseSpace.ofPseudoMetricSpace _) = 0 :=
    (@CoarseSpace.asymptoticDim_eq_zero_iff (ZarichnyiTreeS ψ)
      (CoarseSpace.ofPseudoMetricSpace _)).mpr h0
  exact not_boundedSpace_zarichnyiTreeS ψ
    (CoarseSpace.asymptoticDim_ofPseudoMetricSpace_eq_zero_iff_boundedSpace_of_isLengthSpace.mp
      hdim0)

/-- For every multiplicity sequence `ψ : ℕ → ℕ`, the glued scaled branching tree
`ZarichnyiTreeS ψ` has exact Gromov asymptotic dimension `1`. -/
theorem asymptoticDim_zarichnyiTreeS (ψ : ℕ → ℕ) :
    @CoarseSpace.asymptoticDim (ZarichnyiTreeS ψ) (CoarseSpace.ofPseudoMetricSpace _) = 1 := by
  refine (@CoarseSpace.asymptoticDim_eq_one_iff (ZarichnyiTreeS ψ)
    (CoarseSpace.ofPseudoMetricSpace _)).mpr ⟨hasAsymptoticDimLE_one_zarichnyiTreeS ψ, ?_⟩
  intro h0
  exact not_hasAsdimLE_zero_zarichnyiTreeS ψ (hasAsdimLE_iff_hasAsymptoticDimLE.mpr h0)

/-- Concrete intended-domain witness on `ℝ` at basepoint `(0 : ℝ)`: the diagonalizing branching tree
`ZarichnyiTreeS (dominatingGrowthSeq (0 : ℝ))` simultaneously satisfies `ProperSpace`,
`IsGeodesicMetricSpace`, `IsRealTree`, `HasAsdimLE 1`, `Nontrivial`, and `asymptoticDim = 1`. -/
theorem zarichnyiTreeS_dominating_real_witness :
    ProperSpace (ZarichnyiTreeS (dominatingGrowthSeq (0 : ℝ))) ∧
      IsGeodesicMetricSpace (ZarichnyiTreeS (dominatingGrowthSeq (0 : ℝ))) ∧
      IsRealTree (ZarichnyiTreeS (dominatingGrowthSeq (0 : ℝ))) ∧
      HasAsdimLE 1 (ZarichnyiTreeS (dominatingGrowthSeq (0 : ℝ))) ∧
      Nontrivial (ZarichnyiTreeS (dominatingGrowthSeq (0 : ℝ))) ∧
      @CoarseSpace.asymptoticDim (ZarichnyiTreeS (dominatingGrowthSeq (0 : ℝ)))
        (CoarseSpace.ofPseudoMetricSpace _) = 1 :=
  ⟨properSpace_zarichnyiTreeS _,
    isGeodesicMetricSpace_zarichnyiTreeS _,
    isRealTree_zarichnyiTreeS _,
    hasAsdimLE_one_zarichnyiTreeS _,
    nontrivial_zarichnyiTreeS _,
    asymptoticDim_zarichnyiTreeS _⟩

end ULiftAndZarichnyiTreeS

/-! ### 2. Section 3 Main Theorem: Non-Universality for Asymptotic Dimension `1` -/

section MainTheoremAsdimOne

/-- Core diagonal obstruction of Section 3: for any proper metric space `X` and basepoint `x₀ : X`,
the proper geodesic metric tree `ZarichnyiTreeS (dominatingGrowthSeq x₀)` of asymptotic dimension
`1` admits no metric coarse embedding into `X`. -/
theorem not_exists_isMetricCoarseEmbedding_zarichnyiTreeS_dominating
    {X : Type*} [MetricSpace X] [ProperSpace X] (x₀ : X) :
    ¬ ∃ g : ZarichnyiTreeS (dominatingGrowthSeq x₀) → X, IsMetricCoarseEmbedding g := by
  set ψ : ℕ → ℕ := dominatingGrowthSeq x₀
  rintro ⟨g, hg⟩
  obtain ⟨lam, s, hlam, hs, hlip⟩ :=
    (isAsymptoticallyLipschitz_def g).mp
      (dranishnikov_geodesic_coarselyUniform_isAsymptoticallyLipschitz
        (isGeodesicMetricSpace_zarichnyiTreeS ψ) hg.isCoarselyUniform)
  obtain ⟨k, hk, hsep_k⟩ := hg.exists_nat_dist_ge_one
  let yk : ZarichnyiTreeS ψ := branchRoot ψ k hk
  let m : ℕ := ⌈dist x₀ (g yk) + lam * (k : ℝ) + s⌉₊ + 1
  have hm : 1 ≤ m := Nat.le_add_left 1 _
  have hm_gt : dist x₀ (g yk) + lam * (k : ℝ) + s < (m : ℝ) := by
    have hceil : dist x₀ (g yk) + lam * (k : ℝ) + s ≤
        (⌈dist x₀ (g yk) + lam * (k : ℝ) + s⌉₊ : ℝ) := Nat.le_ceil _
    dsimp only [m]
    push_cast
    linarith
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hlamk_pos : 0 < lam * (k : ℝ) := mul_pos hlam hk_pos
  have hd₀_nn : 0 ≤ dist x₀ (g yk) := dist_nonneg
  have hlamk_le_m : lam * (k : ℝ) ≤ (m : ℝ) := by linarith
  have hconst_lt_m : dist x₀ (g yk) + s < (m : ℝ) := by linarith
  have hbound : ∀ n : ℕ, 1 ≤ n → ψ n ≤ packingPhiShift x₀ m n := by
    intro n hn
    let φ : Fin (ψ n) → X := fun a ↦ g (branchLeaf ψ k hk n hn a)
    have hpair_sep : ∀ {a b : Fin (ψ n)}, a ≠ b → 1 ≤ dist (φ a) (φ b) := by
      intro a b hab
      refine hsep_k _ _ ?_
      rw [dist_branchLeaf_ne hab]
      linarith
    have hφ_inj : Function.Injective φ := by
      intro a b heq
      by_contra hab
      have h1 : (1 : ℝ) ≤ dist (φ a) (φ b) := hpair_sep hab
      rw [heq, dist_self] at h1
      linarith
    have hA_sub : Set.range φ ⊆ ball x₀ ((m : ℝ) * (n : ℝ) + m) := by
      rintro _ ⟨a, rfl⟩
      rw [mem_ball, dist_comm]
      have htri : dist x₀ (φ a) ≤ dist x₀ (g yk) + dist (g yk) (φ a) :=
        dist_triangle x₀ (g yk) (φ a)
      have haff : dist (g yk) (φ a) ≤ lam * ((k : ℝ) * (n : ℝ)) + s := by
        simpa only [φ, yk, dist_branchRoot_branchLeaf] using hlip yk (branchLeaf ψ k hk n hn a)
      have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      have hmul_le : (lam * (k : ℝ)) * (n : ℝ) ≤ (m : ℝ) * (n : ℝ) :=
        mul_le_mul_of_nonneg_right hlamk_le_m hn_nn
      linarith
    have hA_sep : IsSeparatedBy 1 (Set.range φ) := by
      rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ hne
      exact hpair_sep fun hab ↦ hne (congrArg φ hab)
    have hcard_le := (ncard_le_packingPhiShift (x₀ := x₀) (n := m) (r := (n : ℝ)) hA_sub hA_sep).2
    have hcard_eq : (Set.range φ).ncard = ψ n := by
      rw [Set.ncard_range_of_injective hφ_inj, Nat.card_eq_fintype_card, Fintype.card_fin]
    rwa [hcard_eq] at hcard_le
  exact not_forall_dominatingGrowthSeq_le_packingPhiShift x₀ hm hbound

/-- **Zarichnyi's theorem**: there is no proper metric space `X : Type v` into which every proper
metric space `Y : Type u` of asymptotic dimension at most `1` admits a metric coarse embedding. -/
theorem no_universal_proper_metric_space_asdim_one.{u, v} :
    ¬ ∃ (X : Type v) (_ : MetricSpace X) (_ : ProperSpace X),
      ∀ (Y : Type u) [MetricSpace Y] [ProperSpace Y],
        HasAsdimLE 1 Y → ∃ f : Y → X, IsMetricCoarseEmbedding f := by
  rintro ⟨X, instMetX, instPropX, hUniv⟩
  let _ : MetricSpace X := instMetX
  let _ : ProperSpace X := instPropX
  rcases isEmpty_or_nonempty X with hEmpty | hne
  · let Y : Type u := ULift.{u} (ZarichnyiTreeS (fun _ ↦ 1))
    let _ : ProperSpace Y := properSpace_ulift (properSpace_zarichnyiTreeS (fun _ ↦ 1))
    have hY : HasAsdimLE 1 Y :=
      hasAsdimLE_ulift_iff.mpr (hasAsdimLE_one_zarichnyiTreeS (fun _ ↦ 1))
    obtain ⟨f, _⟩ := hUniv Y hY
    exact hEmpty.false (f (ULift.up (branchRoot (fun _ ↦ 1) 1 le_rfl)))
  · obtain ⟨x₀⟩ := hne
    set ψ : ℕ → ℕ := dominatingGrowthSeq x₀
    let Y : Type u := ULift.{u} (ZarichnyiTreeS ψ)
    let _ : ProperSpace Y := properSpace_ulift (properSpace_zarichnyiTreeS ψ)
    have hY : HasAsdimLE 1 Y := hasAsdimLE_ulift_iff.mpr (hasAsdimLE_one_zarichnyiTreeS ψ)
    obtain ⟨f, hf⟩ := hUniv Y hY
    exact not_exists_isMetricCoarseEmbedding_zarichnyiTreeS_dominating x₀
      ⟨f ∘ ULift.up, isMetricCoarseEmbedding_comp_uliftUp_iff.mpr hf⟩

/-- `CoarseSpace` formulation of **Zarichnyi's theorem**: there is no proper metric space
`X : Type v` into which every proper metric space `Y : Type u` satisfying
`CoarseSpace.HasAsymptoticDimLE 1 Y` admits a `CoarseSpace.IsCoarseEmbedding`. -/
theorem no_universal_proper_metric_space_asdim_one_coarse.{u, v} :
    ¬ ∃ (X : Type v) (_ : MetricSpace X) (_ : ProperSpace X),
      ∀ (Y : Type u) [MetricSpace Y] [ProperSpace Y],
        @CoarseSpace.HasAsymptoticDimLE 1 Y (CoarseSpace.ofPseudoMetricSpace Y) →
          ∃ f : Y → X,
            @CoarseSpace.IsCoarseEmbedding Y X (CoarseSpace.ofPseudoMetricSpace Y)
              (CoarseSpace.ofPseudoMetricSpace X) f := by
  rintro ⟨X, instMetX, instPropX, hUniv⟩
  let _ : MetricSpace X := instMetX
  refine no_universal_proper_metric_space_asdim_one.{u, v} ⟨X, instMetX, instPropX, ?_⟩
  intro Y instMetY instPropY hY
  let _ : MetricSpace Y := instMetY
  obtain ⟨f, hf⟩ := hUniv Y (hasAsdimLE_iff_hasAsymptoticDimLE.mp hY)
  exact ⟨f, isMetricCoarseEmbedding_iff_isCoarseEmbedding.mpr hf⟩

end MainTheoremAsdimOne

/-! ### 3. Abstract & Introduction Non-Universality for `n ≥ 1` -/

section NonUniversalityAsdimGeOne

/-- For every `n ≥ 1`, there is no proper metric space `X : Type v` into which every proper metric
space `Y : Type u` of asymptotic dimension at most `n` (`HasAsdimLE n Y`) admits a metric coarse
embedding. -/
theorem no_universal_proper_metric_space_asdim_ge_one.{u, v} {n : ℕ} (hn : 1 ≤ n) :
    ¬ ∃ (X : Type v) (_ : MetricSpace X) (_ : ProperSpace X),
      ∀ (Y : Type u) [MetricSpace Y] [ProperSpace Y],
        HasAsdimLE n Y → ∃ f : Y → X, IsMetricCoarseEmbedding f := by
  rintro ⟨X, instMetX, instPropX, hUniv⟩
  refine no_universal_proper_metric_space_asdim_one.{u, v} ⟨X, instMetX, instPropX, ?_⟩
  intro Y _ _ hY
  exact hUniv Y (hY.mono hn)

/-- Negative answer to the Ma–Siegert–Dydak question within the class of proper metric spaces of
asymptotic dimension at most `n`: for every `n ≥ 1`, no proper metric space `X : Type v` with
`HasAsdimLE n X` coarsely embeds every proper metric space `Y : Type u` with `HasAsdimLE n Y`. -/
theorem no_universal_proper_metric_space_in_class_asdim_ge_one.{u, v} {n : ℕ} (hn : 1 ≤ n) :
    ¬ ∃ (X : Type v) (_ : MetricSpace X) (_ : ProperSpace X),
      HasAsdimLE n X ∧
        ∀ (Y : Type u) [MetricSpace Y] [ProperSpace Y],
          HasAsdimLE n Y → ∃ f : Y → X, IsMetricCoarseEmbedding f := by
  rintro ⟨X, instMetX, instPropX, _, hUniv⟩
  exact no_universal_proper_metric_space_asdim_ge_one.{u, v} hn ⟨X, instMetX, instPropX, hUniv⟩

/-- `CoarseSpace` formulation of non-universality for `n ≥ 1`: there is no proper metric space
`X : Type v` into which every proper metric space `Y : Type u` satisfying
`CoarseSpace.HasAsymptoticDimLE n Y` admits a `CoarseSpace.IsCoarseEmbedding`. -/
theorem no_universal_proper_metric_space_asdim_ge_one_coarse.{u, v} {n : ℕ} (hn : 1 ≤ n) :
    ¬ ∃ (X : Type v) (_ : MetricSpace X) (_ : ProperSpace X),
      ∀ (Y : Type u) [MetricSpace Y] [ProperSpace Y],
        @CoarseSpace.HasAsymptoticDimLE n Y (CoarseSpace.ofPseudoMetricSpace Y) →
          ∃ f : Y → X,
            @CoarseSpace.IsCoarseEmbedding Y X (CoarseSpace.ofPseudoMetricSpace Y)
              (CoarseSpace.ofPseudoMetricSpace X) f := by
  rintro ⟨X, instMetX, instPropX, hUniv⟩
  let _ : MetricSpace X := instMetX
  refine no_universal_proper_metric_space_asdim_ge_one.{u, v} hn ⟨X, instMetX, instPropX, ?_⟩
  intro Y instMetY instPropY hY
  let _ : MetricSpace Y := instMetY
  obtain ⟨f, hf⟩ := hUniv Y (hasAsdimLE_iff_hasAsymptoticDimLE.mp hY)
  exact ⟨f, isMetricCoarseEmbedding_iff_isCoarseEmbedding.mpr hf⟩

/-- `CoarseSpace` formulation of the negative answer to the Ma–Siegert–Dydak question within the
class of proper metric spaces of asymptotic dimension at most `n` (`n ≥ 1`). -/
theorem no_universal_proper_metric_space_in_class_asdim_ge_one_coarse.{u, v} {n : ℕ}
    (hn : 1 ≤ n) :
    ¬ ∃ (X : Type v) (_ : MetricSpace X) (_ : ProperSpace X),
      @CoarseSpace.HasAsymptoticDimLE n X (CoarseSpace.ofPseudoMetricSpace X) ∧
        ∀ (Y : Type u) [MetricSpace Y] [ProperSpace Y],
          @CoarseSpace.HasAsymptoticDimLE n Y (CoarseSpace.ofPseudoMetricSpace Y) →
            ∃ f : Y → X,
              @CoarseSpace.IsCoarseEmbedding Y X (CoarseSpace.ofPseudoMetricSpace Y)
                (CoarseSpace.ofPseudoMetricSpace X) f := by
  rintro ⟨X, instMetX, instPropX, _, hUniv⟩
  exact no_universal_proper_metric_space_asdim_ge_one_coarse.{u, v} hn
    ⟨X, instMetX, instPropX, hUniv⟩

end NonUniversalityAsdimGeOne

/-! ### 4. Section 4 Bounded-Geometry Obstruction and Open Question -/

section BoundedGeometryRemarks

/-- Whenever `ψ : ℕ → ℕ` is unbounded on positive integers (`∀ C, ∃ n ≥ 1, C < ψ n`), the unit-edge
branching tree `TreeOneSpace ψ` fails unit-scale bounded geometry (`HasBoundedGeometryAtOne`),
since the `ψ n` leaves attached at `.spine (n - 1)` all lie in the open ball of radius `2` and are
mutually at distance `2 ≥ 1`. -/
theorem not_hasBoundedGeometryAtOne_treeOneSpace_of_unbounded {ψ : ℕ → ℕ}
    (hψ : ∀ C : ℕ, ∃ n : ℕ, 1 ≤ n ∧ C < ψ n) :
    ¬ HasBoundedGeometryAtOne (TreeOneSpace ψ) := by
  rw [hasBoundedGeometryAtOne_iff_ncard]
  intro hbg
  obtain ⟨C, hC⟩ := hbg 2 zero_lt_two
  obtain ⟨n, hn, hnC⟩ := hψ C
  let x : TreeOneSpace ψ := TreeGluedSpace.piecePt (.spine (n - 1)) PUnit.unit
  let A : Set (TreeOneSpace ψ) := Set.range (treeOneLeaf ψ hn)
  have hA_sub : A ⊆ ball x 2 := by
    rintro _ ⟨a, rfl⟩
    rw [mem_ball, dist_treeOneSpine_leaf]
    exact one_lt_two
  have hA_sep : IsSeparatedBy 1 A := by
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ hne
    have hab : a ≠ b := fun h ↦ hne (congrArg (treeOneLeaf ψ hn) h)
    rw [dist_treeOneLeaf_ne hab]
    exact one_le_two
  have hinj : Function.Injective (treeOneLeaf ψ hn) := by
    intro a b heq
    by_contra hab
    have h2 : dist (treeOneLeaf ψ hn a) (treeOneLeaf ψ hn b) = 2 := dist_treeOneLeaf_ne hab
    rw [heq, dist_self] at h2
    norm_num at h2
  have hcard_eq : A.ncard = ψ n := by
    dsimp only [A]
    rw [Set.ncard_range_of_injective hinj, Nat.card_eq_fintype_card, Fintype.card_fin]
  have hle : A.ncard ≤ C := (hC x A hA_sub hA_sep).2
  omega

/-- Whenever `ψ : ℕ → ℕ` is unbounded on positive integers, Zarichnyi's glued tree
`ZarichnyiTreeS ψ` fails `HasBoundedGeometryAtOne`, as it contains an isometric copy of
`TreeOneSpace ψ` via the `k = 1` branch embedding `embedScaledTree ψ 1 le_rfl`. -/
theorem not_hasBoundedGeometryAtOne_zarichnyiTreeS_of_unbounded {ψ : ℕ → ℕ}
    (hψ : ∀ C : ℕ, ∃ n : ℕ, 1 ≤ n ∧ C < ψ n) :
    ¬ HasBoundedGeometryAtOne (ZarichnyiTreeS ψ) := by
  intro hS
  let _ : Fact (0 < ((1 : ℕ) : ℝ)) := ⟨Nat.cast_pos.mpr zero_lt_one⟩
  have he : Isometry (fun z : TreeOneSpace ψ ↦ embedScaledTree ψ 1 le_rfl (toWithScaledDist z)) :=
    Isometry.of_dist_eq fun x y ↦ by
      rw [(isometry_embedScaledTree ψ 1 le_rfl).dist_eq, dist_toWithScaledDist, Nat.cast_one,
        one_mul]
  exact not_hasBoundedGeometryAtOne_treeOneSpace_of_unbounded hψ (hS.of_isometry he)

/-- For any metric space `X` and basepoint `x₀ : X`, the diagonalizing branching tree
`TreeOneSpace (dominatingGrowthSeq x₀)` fails `HasBoundedGeometryAtOne`. -/
theorem not_hasBoundedGeometryAtOne_treeOneSpace_dominating {X : Type*} [MetricSpace X] (x₀ : X) :
    ¬ HasBoundedGeometryAtOne (TreeOneSpace (dominatingGrowthSeq x₀)) :=
  not_hasBoundedGeometryAtOne_treeOneSpace_of_unbounded (unbounded_dominatingGrowthSeq x₀)

/-- For any metric space `X` and basepoint `x₀ : X`, Zarichnyi's diagonalizing branching tree
`ZarichnyiTreeS (dominatingGrowthSeq x₀)` fails `HasBoundedGeometryAtOne`. -/
theorem not_hasBoundedGeometryAtOne_zarichnyiTreeS_dominating {X : Type*} [MetricSpace X]
    (x₀ : X) : ¬ HasBoundedGeometryAtOne (ZarichnyiTreeS (dominatingGrowthSeq x₀)) :=
  not_hasBoundedGeometryAtOne_zarichnyiTreeS_of_unbounded (unbounded_dominatingGrowthSeq x₀)

/-- Zarichnyi's open question from Section 4: whether there exists a proper metric space
`X : Type v` into which every proper metric space `Y : Type u` of unit-scale bounded geometry
(`HasBoundedGeometryAtOne Y`) and asymptotic dimension at most `n` (`HasAsdimLE n Y`) admits a
metric coarse embedding (`IsMetricCoarseEmbedding`). -/
def ZarichnyiBoundedGeometryQuestion.{u, v} (n : ℕ) : Prop :=
  ∃ (X : Type v) (_ : MetricSpace X) (_ : ProperSpace X),
    ∀ (Y : Type u) [MetricSpace Y] [ProperSpace Y],
      HasBoundedGeometryAtOne Y → HasAsdimLE n Y → ∃ f : Y → X, IsMetricCoarseEmbedding f

/-- Explicit equational unfolding of `ZarichnyiBoundedGeometryQuestion`. -/
theorem zarichnyiBoundedGeometryQuestion_def.{u, v} (n : ℕ) :
    ZarichnyiBoundedGeometryQuestion.{u, v} n ↔
      ∃ (X : Type v) (_ : MetricSpace X) (_ : ProperSpace X),
        ∀ (Y : Type u) [MetricSpace Y] [ProperSpace Y],
          HasBoundedGeometryAtOne Y → HasAsdimLE n Y →
            ∃ f : Y → X, IsMetricCoarseEmbedding f :=
  Iff.rfl

/-- Downward monotonicity of `ZarichnyiBoundedGeometryQuestion`: an affirmative answer at dimension
bound `n` implies an affirmative answer at every smaller dimension bound `m ≤ n`. -/
theorem ZarichnyiBoundedGeometryQuestion.mono.{u, v} {m n : ℕ} (hmn : m ≤ n)
    (h : ZarichnyiBoundedGeometryQuestion.{u, v} n) :
    ZarichnyiBoundedGeometryQuestion.{u, v} m := by
  rcases h with ⟨X, instMetX, instPropX, hUniv⟩
  exact ⟨X, instMetX, instPropX, fun Y _ _ hBG hYm ↦ hUniv Y hBG (hYm.mono hmn)⟩

end BoundedGeometryRemarks

end Papers.arxiv_2211_10761

end
