module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Manuj Verma, Amit Priyadarshi, and
Saurabh Verma, "Fractal dimension for a class of complex-valued fractal interpolation
functions", arXiv:2204.03622 (v1), https://arxiv.org/abs/2204.03622. Original paper
copyright (c) 2022 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.MeasureTheory.Geometric.PackingMeasure
public import PaperLib.Topology.MetricSpace.LowerBoxDimension

import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Box Dimension, Diameter Coverings, and Graph Dimensions of Complex-Valued Functions

This module formalizes the foundational fractal-dimension preliminaries and the general graph
dimension comparison theory for real-valued, pair-valued, and complex-valued functions from
Sections 2 and 3 of Verma, Priyadarshi, and Verma (`arXiv:2204.03622v1`).

Specifically, we introduce the two-sided box-counting dimension predicate `Metric.HasBoxDim` and the
finite diameter-covering number `Metric.diamCoverNumber`, prove the logarithmic `liminf`, `limsup`,
and `Filter.Tendsto` characterizations on totally bounded sets, establish Lipschitz monotonicity of
upper and lower box-counting dimensions and subset bi-Lipschitz invariance of Hausdorff dimension,
prove bi-Lipschitz invariance of fractal dimensions across product and `WithLp` norms, evaluate
all four fractal dimensions on non-degenerate closed intervals `[a, b]` together with universal
graph lower bounds `1 ≤ dim(G(g))`, prove the componentwise Hölder equivalence for `f₁ + i f₂` and
the `2 - σ` upper box dimension bound for graphs of `σ`-Hölder real functions, and formalize the
projection inequalities and bi-Lipschitz graph dimension identities relating `g + i h`, `g + h`,
`(g, h)`, and `g`.

## Main declarations

- `Metric.HasBoxDim`, `Metric.hasBoxDim_def`, `Metric.hasBoxDim_iff`,
  `Metric.HasBoxDim.lowerBoxDim_eq`, `Metric.HasBoxDim.upperBoxDim_eq`,
  `BiLipschitzOnWith.hasBoxDim_image`, `Metric.hasBoxDim_Icc_zero_one`: exact box-counting
  dimension predicate and basic invariance properties.
- `Metric.diamCoverNumber`, `Metric.diamCoverNumber_def`, `Metric.diamCoverNumber_pos`,
  `Metric.coveringNumber_le_diamCoverNumber`, `Metric.packingNumber_two_mul_le_diamCoverNumber`,
  `Metric.diamCoverNumber_le_coveringNumber_half`, `Metric.lowerBoxDim_eq_liminf_diamCoverNumber`,
  `Metric.upperBoxDim_eq_limsup_diamCoverNumber`, `Metric.HasBoxDim.tendsto_diamCoverNumber`,
  `Metric.hasBoxDim_ofReal_iff_tendsto_diamCoverNumber`: minimum finite `δ`-diameter cover counts
  and logarithmic `liminf`/`limsup`/`Tendsto` characterizations on totally bounded sets.
- `LipschitzOnWith.upperBoxDim_image_le`, `LipschitzOnWith.lowerBoxDim_image_le`,
  `LipschitzWith.upperBoxDim_image_le`, `LipschitzWith.lowerBoxDim_image_le`,
  `AntilipschitzOnWith.le_dimH_image`, `BiLipschitzOnWith.dimH_image`,
  `BiLipschitzWith.dimH_image`: Lipschitz monotonicity of box dimensions and subset bi-Lipschitz
  invariance of Hausdorff dimension.
- `Metric.biLipschitzWith_toLp_prod`, `Metric.biLipschitzWith_toLp_one_prod`,
  `Metric.biLipschitzWith_toLp_two_prod`, `Metric.dimH_image_toLp_prod`,
  `Metric.dimH_image_toLp_one_prod`, `Metric.dimH_image_toLp_two_prod`,
  `Metric.lowerBoxDim_image_toLp_prod`, `Metric.lowerBoxDim_image_toLp_one_prod`,
  `Metric.lowerBoxDim_image_toLp_two_prod`, `Metric.upperBoxDim_image_toLp_prod`,
  `Metric.upperBoxDim_image_toLp_one_prod`, `Metric.upperBoxDim_image_toLp_two_prod`,
  `Metric.hasBoxDim_image_toLp_one_prod_iff`, `Metric.hasBoxDim_image_toLp_two_prod_iff`,
  `Metric.packingDim_image_toLp_prod`, `Metric.packingDim_image_toLp_one_prod`,
  `Metric.packingDim_image_toLp_two_prod`: global bi-Lipschitz equivalence and fractal-dimension
  invariance between `X × Y`, `WithLp 1 (X × Y)`, and `WithLp 2 (X × Y)`.
- `Metric.dimH_Icc_eq_one`, `Metric.lowerBoxDim_Icc_eq_one`, `Metric.upperBoxDim_Icc_eq_one`,
  `Metric.hasBoxDim_Icc_one`, `Metric.packingDim_Icc_eq_one`, `Metric.dimH_le_dimH_graphOn`,
  `Metric.lowerBoxDim_le_lowerBoxDim_graphOn`, `Metric.upperBoxDim_le_upperBoxDim_graphOn`,
  `Metric.packingDim_le_packingDim_graphOn`, `Metric.one_le_dimH_graphOn_Icc`,
  `Metric.one_le_lowerBoxDim_graphOn_Icc`, `Metric.one_le_upperBoxDim_graphOn_Icc`,
  `Metric.one_le_packingDim_graphOn_Icc`: closed-interval evaluations and `1 ≤ dim(G(g))` graph
  lower bounds for `a < b`.
- `Complex.exists_holderOnWith_add_mul_I_iff`, `Complex.exists_holderOnWith_iff_re_and_im`,
  `HolderOnWith.upperBoxDim_graphOn_Icc_le`, `Metric.upperBoxDim_graphOn_Icc_zero_one_le_two_sub`:
  componentwise Hölder equivalence for complex-valued functions and the `2 - σ` upper box dimension
  bound for `σ`-Hölder real graphs.
- `Complex.max_dimH_graphOn_le`, `Complex.dimH_graphOn_eq_of_lipschitzOnWith`,
  `Complex.max_packingDim_graphOn_le`, `Complex.max_upperBoxDim_graphOn_le`,
  `Complex.max_lowerBoxDim_graphOn_le`, `Complex.packingDim_graphOn_eq_of_lipschitzOnWith`,
  `Complex.upperBoxDim_graphOn_eq_of_lipschitzOnWith`,
  `Complex.lowerBoxDim_graphOn_eq_of_lipschitzOnWith`,
  `Complex.biLipschitzOnWith_graphOn_add_sub`, `Complex.biLipschitzOnWith_graphOn_prod_fst`,
  `Complex.dimensions_graphOn_eq_of_lipschitzOnWith`,
  `Complex.continuousOn_and_dimH_graphOn_eq_prod`, `Complex.dimH_graphOn_eq_prod`,
  `Complex.upperBoxDim_graphOn_eq_prod`, `Complex.lowerBoxDim_graphOn_eq_prod`,
  `Complex.packingDim_graphOn_eq_prod`: graph dimension inequalities and identities across
  `g + i h`, `g + h`, `(g, h)`, and `g`.

## Source correspondence

Formalizes `arXiv:2204.03622v1` (`main.tex`, lines 108–156 and 229–340):
- Section 2, Definition 2.1 (`dimH`), Definition 2.2 (`Metric.HasBoxDim`,
  `Metric.diamCoverNumber`, `Metric.lowerBoxDim_eq_liminf_diamCoverNumber`,
  `Metric.upperBoxDim_eq_limsup_diamCoverNumber`, `Metric.HasBoxDim.tendsto_diamCoverNumber`,
  `Metric.hasBoxDim_ofReal_iff_tendsto_diamCoverNumber`), Definition 2.3 (`Metric.packingDim`).
- Section 2, Remark 2.4 (lines 132–134): `Complex.exists_holderOnWith_add_mul_I_iff`,
  `Complex.exists_holderOnWith_iff_re_and_im`.
- Section 2, Theorem 2.5 (lines 142–145): `HolderOnWith.upperBoxDim_graphOn_Icc_le`,
  `Metric.upperBoxDim_graphOn_Icc_zero_one_le_two_sub`.
- Section 3, Lemma 3.1 (lines 231–277):
  `Complex.max_dimH_graphOn_le`, `Complex.dimH_graphOn_eq_of_lipschitzOnWith`.
- Section 3, Proposition 3.2 (lines 280–286): `Complex.max_packingDim_graphOn_le`,
  `Complex.max_upperBoxDim_graphOn_le`, `Complex.max_lowerBoxDim_graphOn_le`.
- Section 3, Proposition 3.3 (lines 288–295): `Complex.packingDim_graphOn_eq_of_lipschitzOnWith`,
  `Complex.upperBoxDim_graphOn_eq_of_lipschitzOnWith`,
  `Complex.lowerBoxDim_graphOn_eq_of_lipschitzOnWith`.
- Section 3, Lemma 3.4 (lines 296–316): `Complex.biLipschitzOnWith_graphOn_add_sub`,
  `Complex.biLipschitzOnWith_graphOn_prod_fst`, `Complex.dimensions_graphOn_eq_of_lipschitzOnWith`.
- Section 3, Lemma 3.5 (lines 317–334):
  `Complex.continuousOn_and_dimH_graphOn_eq_prod`, `Complex.dimH_graphOn_eq_prod`,
  `Complex.upperBoxDim_graphOn_eq_prod`, `Complex.lowerBoxDim_graphOn_eq_prod`,
  `Complex.packingDim_graphOn_eq_prod`.

## Formalization Notes

- In Lemma 3.4 (`arXiv:2204.03622v1`, `main.tex` line 297), for functions `g, h : [a, b] → ℝ` the
  hypothesis writes "`h` is a Lipschitz function on `[0, 1]`" where Lipschitz continuity of `h` on
  the domain `[a, b]` (or general `s ⊆ ℝ`) is required for the projection `(x, g(x) + h(x)) ↦
  (x, g(x))` on line 304 to be bi-Lipschitz and for the graph dimensions over `[a, b]` to coincide;
  see `Complex.dimensions_graphOn_eq_of_lipschitzOnWith` for the repaired statement on `s` and
  `Complex.not_biLipschitzOnWith_graphOn_sub_of_lipschitzOnWith_Icc_zero_one` for an explicit
  witness on `[2, 3]` showing that Lipschitz continuity on `[0, 1]` alone does not make the sum
  projection bi-Lipschitz on `[a, b]`.
-/

public section

open Bornology Filter Function Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2204_03622

/-! ### 1. Exact Box Dimension and Diameter-Covering Asymptotics -/

namespace Metric

open _root_.Metric

section BoxDimAndDiamCover

variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]

/-- A subset `A ⊆ X` of a pseudometric space has exact box-counting dimension `d ∈ [0, ∞]` if both
its lower and upper box-counting dimensions equal `d`. -/
@[expose] def HasBoxDim (A : Set X) (d : ℝ≥0∞) : Prop :=
  lowerBoxDim A = d ∧ upperBoxDim A = d

/-- Definitional unfolding of `Metric.HasBoxDim`. -/
theorem hasBoxDim_def {A : Set X} {d : ℝ≥0∞} :
    HasBoxDim A d = (lowerBoxDim A = d ∧ upperBoxDim A = d) :=
  rfl

/-- Logical characterization of `Metric.HasBoxDim`. -/
@[simp, grind =]
theorem hasBoxDim_iff {A : Set X} {d : ℝ≥0∞} :
    HasBoxDim A d ↔ lowerBoxDim A = d ∧ upperBoxDim A = d :=
  Iff.rfl

/-- Extracts `lowerBoxDim A = d` from `HasBoxDim A d`. -/
theorem HasBoxDim.lowerBoxDim_eq {A : Set X} {d : ℝ≥0∞} (h : HasBoxDim A d) :
    lowerBoxDim A = d :=
  h.1

/-- Extracts `upperBoxDim A = d` from `HasBoxDim A d`. -/
theorem HasBoxDim.upperBoxDim_eq {A : Set X} {d : ℝ≥0∞} (h : HasBoxDim A d) :
    upperBoxDim A = d :=
  h.2

/-- Bi-Lipschitz invariance of `Metric.HasBoxDim` on subsets. -/
theorem BiLipschitzOnWith.hasBoxDim_image {K₁ K₂ : ℝ≥0} {f : X → Y} {A : Set X}
    {d : ℝ≥0∞} (hf : BiLipschitzOnWith K₁ K₂ f A) (hA : HasBoxDim A d) :
    HasBoxDim (f '' A) d :=
  ⟨hf.lowerBoxDim_image.trans hA.1, hf.upperBoxDim_image.trans hA.2⟩

/-- Equivalence form of subset bi-Lipschitz invariance for `Metric.HasBoxDim`. -/
theorem BiLipschitzOnWith.hasBoxDim_image_iff {K₁ K₂ : ℝ≥0} {f : X → Y} {A : Set X}
    {d : ℝ≥0∞} (hf : BiLipschitzOnWith K₁ K₂ f A) :
    HasBoxDim (f '' A) d ↔ HasBoxDim A d := by
  simp only [hasBoxDim_iff, hf.lowerBoxDim_image, hf.upperBoxDim_image]

/-- Global bi-Lipschitz invariance of `Metric.HasBoxDim`. -/
theorem BiLipschitzWith.hasBoxDim_image {K₁ K₂ : ℝ≥0} {f : X → Y} {A : Set X} {d : ℝ≥0∞}
    (hf : BiLipschitzWith K₁ K₂ f) (hA : HasBoxDim A d) :
    HasBoxDim (f '' A) d :=
  BiLipschitzOnWith.hasBoxDim_image hf.biLipschitzOnWith hA

/-- The unit interval `[0, 1] ⊆ ℝ` has exact box-counting dimension `1`. -/
theorem hasBoxDim_Icc_zero_one : HasBoxDim (Icc (0 : ℝ) 1) 1 :=
  ⟨lowerBoxDim_Icc_zero_one, upperBoxDim_Icc_zero_one⟩

/-- The minimum number `N_δ(A)` of subsets of extended diameter at most `ENNReal.ofReal δ` needed
to cover `A ⊆ X` (defaulting to `0` if no such finite cover exists). -/
@[expose] noncomputable def diamCoverNumber (δ : ℝ) (A : Set X) : ℕ :=
  sInf {n : ℕ | ∃ C : Finset (Set X),
    C.card = n ∧ A ⊆ ⋃ U ∈ C, U ∧ ∀ U ∈ C, ediam U ≤ ENNReal.ofReal δ}

/-- Definitional unfolding of `Metric.diamCoverNumber`. -/
theorem diamCoverNumber_def (δ : ℝ) (A : Set X) :
    diamCoverNumber δ A =
      sInf {n : ℕ | ∃ C : Finset (Set X),
        C.card = n ∧ A ⊆ ⋃ U ∈ C, U ∧ ∀ U ∈ C, ediam U ≤ ENNReal.ofReal δ} :=
  rfl

private lemma ediam_closedBall_le_two_mul_coe (x : X) (ε : ℝ≥0) :
    ediam (closedBall x (ε : ℝ)) ≤ ENNReal.ofReal (2 * (ε : ℝ)) := by
  refine ediam_le fun a ha b hb ↦ ?_
  rw [mem_closedBall] at ha hb
  calc
    edist a b ≤ edist a x + edist x b := edist_triangle a x b
    _ = ENNReal.ofReal (dist a x) + ENNReal.ofReal (dist b x) := by
      rw [edist_dist, edist_dist, dist_comm x b]
    _ ≤ ENNReal.ofReal (ε : ℝ) + ENNReal.ofReal (ε : ℝ) :=
      add_le_add (ENNReal.ofReal_le_ofReal ha) (ENNReal.ofReal_le_ofReal hb)
    _ = ENNReal.ofReal (2 * (ε : ℝ)) := by
      rw [← ENNReal.ofReal_add ε.coe_nonneg ε.coe_nonneg, two_mul]

private lemma coveringNumber_ne_top_of_totallyBounded_pos {A : Set X} (hA : TotallyBounded A)
    {ε : ℝ≥0} (hε : 0 < ε) : coveringNumber ε A ≠ ⊤ := by
  obtain ⟨t, htA, ht_fin, ht_cov⟩ := finite_approx_of_totallyBounded hA (ε : ℝ) hε
  have hcov : IsCover ε A t := by
    rw [isCover_iff_subset_iUnion_closedBall]
    exact ht_cov.trans (iUnion₂_mono fun x _ ↦ ball_subset_closedBall)
  exact ((hcov.coveringNumber_le_encard htA).trans_lt ht_fin.encard_lt_top).ne

private lemma exists_finset_ediam_le_of_totallyBounded {A : Set X} (hA : TotallyBounded A)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : Finset (Set X), (C.card : ℕ∞) ≤ coveringNumber (Real.toNNReal (δ / 2)) A ∧
      A ⊆ ⋃ U ∈ C, U ∧ ∀ U ∈ C, ediam U ≤ ENNReal.ofReal δ := by
  classical
  let ε : ℝ≥0 := Real.toNNReal (δ / 2)
  have hfin : coveringNumber ε A ≠ ⊤ :=
    coveringNumber_ne_top_of_totallyBounded_pos hA (Real.toNNReal_pos.mpr (half_pos hδ))
  let F : Finset X := (finite_minimalCover (ε := ε) (A := A)).toFinset
  refine ⟨F.image fun x ↦ closedBall x (ε : ℝ), ?_, ?_, ?_⟩
  · have hF_enc : (F.card : ℕ∞) = coveringNumber ε A := by
      rw [← encard_minimalCover hfin, ← Set.encard_coe_eq_coe_finsetCard, Set.Finite.coe_toFinset]
    exact (Nat.cast_le.mpr Finset.card_image_le).trans_eq hF_enc
  · intro a ha
    rcases mem_iUnion₂.mp
      (isCover_iff_subset_iUnion_closedBall.mp (isCover_minimalCover hfin) ha) with ⟨x, hx, hax⟩
    exact mem_iUnion₂.mpr ⟨closedBall x (ε : ℝ),
      Finset.mem_image_of_mem _ ((Set.Finite.mem_toFinset _).mpr hx), hax⟩
  · intro U hU
    rcases Finset.mem_image.mp hU with ⟨x, _, rfl⟩
    have h2ε : 2 * (ε : ℝ) = δ := by
      rw [Real.coe_toNNReal (δ / 2) (half_pos hδ).le]
      ring
    exact (ediam_closedBall_le_two_mul_coe x ε).trans_eq (congrArg ENNReal.ofReal h2ε)

/-- Every internal `(δ / 2)`-ball cover yields sets of extended diameter at most `δ`, bounding
`Metric.diamCoverNumber δ A` above by `Metric.coveringNumber (Real.toNNReal (δ / 2)) A` on any
totally bounded set `A` for `δ > 0`. -/
theorem diamCoverNumber_le_coveringNumber_half {A : Set X} (hA : TotallyBounded A) {δ : ℝ}
    (hδ : 0 < δ) :
    (diamCoverNumber δ A : ℕ∞) ≤ coveringNumber (Real.toNNReal (δ / 2)) A := by
  obtain ⟨C, hcard, hcov, hdiam⟩ := exists_finset_ediam_le_of_totallyBounded hA hδ
  rw [diamCoverNumber_def]
  exact (Nat.cast_le.mpr (Nat.sInf_le (s := {n : ℕ | ∃ C' : Finset (Set X),
    C'.card = n ∧ A ⊆ ⋃ U ∈ C', U ∧ ∀ U ∈ C', ediam U ≤ ENNReal.ofReal δ})
    ⟨C, rfl, hcov, hdiam⟩)).trans hcard

private lemma exists_finset_diamCoverNumber {A : Set X} (hA : TotallyBounded A) {δ : ℝ}
    (hδ : 0 < δ) :
    ∃ C : Finset (Set X), C.card = diamCoverNumber δ A ∧
      A ⊆ ⋃ U ∈ C, U ∧ ∀ U ∈ C, ediam U ≤ ENNReal.ofReal δ := by
  obtain ⟨C₀, _, hcov, hdiam⟩ := exists_finset_ediam_le_of_totallyBounded hA hδ
  rw [diamCoverNumber_def]
  exact Nat.sInf_mem (s := {n : ℕ | ∃ C' : Finset (Set X),
    C'.card = n ∧ A ⊆ ⋃ U ∈ C', U ∧ ∀ U ∈ C', ediam U ≤ ENNReal.ofReal δ})
    ⟨C₀.card, C₀, rfl, hcov, hdiam⟩

/-- Selecting one point from each nonempty intersection `U ∩ A` of a minimal `δ`-diameter cover
yields an internal `δ`-ball cover of `A`, so `coveringNumber (Real.toNNReal δ) A ≤
diamCoverNumber δ A` for any totally bounded `A` and `δ > 0`. -/
theorem coveringNumber_le_diamCoverNumber {A : Set X} (hA : TotallyBounded A) {δ : ℝ}
    (hδ : 0 < δ) :
    coveringNumber (Real.toNNReal δ) A ≤ diamCoverNumber δ A := by
  classical
  obtain ⟨C, hcard, hcov, hdiam⟩ := exists_finset_diamCoverNumber hA hδ
  let C' : Finset (Set X) := C.filter fun U ↦ (U ∩ A).Nonempty
  have hex : ∀ u : C', ∃ x ∈ A, x ∈ u.1 := fun u ↦ by
    obtain ⟨x, hxU, hxA⟩ := (Finset.mem_filter.mp u.2).2
    exact ⟨x, hxA, hxU⟩
  choose g hgA hgU using hex
  have hD_sub : range g ⊆ A := range_subset_iff.mpr hgA
  have hD_cov : IsCover (Real.toNNReal δ) A (range g) := by
    intro a ha
    rcases mem_iUnion₂.mp (hcov ha) with ⟨U, hUC, haU⟩
    let u : C' := ⟨U, Finset.mem_filter.mpr ⟨hUC, ⟨a, haU, ha⟩⟩⟩
    refine ⟨g u, mem_range_self u, ?_⟩
    calc
      edist a (g u) ≤ ediam U := edist_le_ediam_of_mem haU (hgU u)
      _ ≤ ENNReal.ofReal δ := hdiam U hUC
      _ = ↑(Real.toNNReal δ) := rfl
  have henc : (range g).encard ≤ C.card := by
    calc
      (range g).encard = (g '' (univ : Set C')).encard := by rw [image_univ]
      _ ≤ (univ : Set C').encard := encard_image_le g univ
      _ = C'.card := by simp
      _ ≤ C.card := Nat.cast_le.mpr (Finset.card_filter_le _ _)
  exact (hD_cov.coveringNumber_le_encard hD_sub).trans (henc.trans_eq (by rw [hcard]))

/-- Any `(2 * δ)`-separated subset of `A` injects into a minimal `δ`-diameter cover of `A`, so
`packingNumber (Real.toNNReal (2 * δ)) A ≤ diamCoverNumber δ A` for totally bounded `A` and
`δ > 0`. -/
theorem packingNumber_two_mul_le_diamCoverNumber {A : Set X} (hA : TotallyBounded A) {δ : ℝ}
    (hδ : 0 < δ) :
    packingNumber (Real.toNNReal (2 * δ)) A ≤ diamCoverNumber δ A := by
  have h2δ : Real.toNNReal (2 * δ) = 2 * Real.toNNReal δ := by
    ext
    rw [Real.coe_toNNReal _ (by positivity), NNReal.coe_mul, NNReal.coe_ofNat,
      Real.coe_toNNReal _ hδ.le]
  rw [h2δ]
  exact (packingNumber_two_mul_le_externalCoveringNumber _ A).trans
    ((externalCoveringNumber_le_coveringNumber _ A).trans
      (coveringNumber_le_diamCoverNumber hA hδ))

/-- For any nonempty totally bounded subset `A ⊆ X` and scale `δ > 0`, the minimum `δ`-diameter
cover number `diamCoverNumber δ A` is strictly positive. -/
theorem diamCoverNumber_pos {A : Set X} (hA : TotallyBounded A) (hAne : A.Nonempty) {δ : ℝ}
    (hδ : 0 < δ) :
    0 < diamCoverNumber δ A := by
  have hpos : 0 < coveringNumber (Real.toNNReal δ) A := coveringNumber_pos_iff.mpr hAne
  exact Nat.cast_pos.mp (hpos.trans_le (coveringNumber_le_diamCoverNumber hA hδ))

/-- On any totally bounded subset `A ⊆ X`, `Metric.lowerBoxDim A` coincides with the small-scale
`liminf` of `log (diamCoverNumber δ A) / (-log δ)` as `δ → 0⁺`. -/
theorem lowerBoxDim_eq_liminf_diamCoverNumber {A : Set X} (hA : TotallyBounded A) :
    lowerBoxDim A =
      liminf (fun δ : ℝ ↦ ENNReal.ofReal (Real.log (diamCoverNumber δ A : ℝ) / (-Real.log δ)))
        (𝓝[>] 0) := by
  refine lowerBoxDim_eq_liminf_log_div_neg_log hA.isBounded (c₁ := 1 / 2) (c₂ := 1) (r₀ := 1)
    (by norm_num) zero_lt_one zero_lt_one ?_ ?_
  · intro ρ hρ
    simpa only [one_mul] using coveringNumber_le_diamCoverNumber hA hρ.1
  · intro ρ hρ
    have hhalf : Real.toNNReal (1 / 2 * ρ) = Real.toNNReal (ρ / 2) := by ring_nf
    rw [hhalf]
    exact (diamCoverNumber_le_coveringNumber_half hA hρ.1).trans
      (coveringNumber_le_packingNumber _ A)

/-- On any totally bounded subset `A ⊆ X`, `Metric.upperBoxDim A` coincides with the small-scale
`limsup` of `log (diamCoverNumber δ A) / (-log δ)` as `δ → 0⁺`. -/
theorem upperBoxDim_eq_limsup_diamCoverNumber {A : Set X} (hA : TotallyBounded A) :
    upperBoxDim A =
      limsup (fun δ : ℝ ↦ ENNReal.ofReal (Real.log (diamCoverNumber δ A : ℝ) / (-Real.log δ)))
        (𝓝[>] 0) := by
  refine upperBoxDim_eq_limsup_log_div_neg_log hA.isBounded (c₁ := 1 / 2) (c₂ := 1) (r₀ := 1)
    (by norm_num) zero_lt_one zero_lt_one ?_ ?_
  · intro ρ hρ
    simpa only [one_mul] using coveringNumber_le_diamCoverNumber hA hρ.1
  · intro ρ hρ
    have hhalf : Real.toNNReal (1 / 2 * ρ) = Real.toNNReal (ρ / 2) := by ring_nf
    rw [hhalf]
    exact (diamCoverNumber_le_coveringNumber_half hA hρ.1).trans
      (coveringNumber_le_packingNumber _ A)

private lemma log_natCast_nonneg (n : ℕ) : 0 ≤ Real.log (n : ℝ) := by
  rcases n.eq_zero_or_pos with rfl | hn
  · simp
  · exact Real.log_nonneg (by exact_mod_cast hn)

/-- If a totally bounded subset `A ⊆ X` has exact box-counting dimension `ENNReal.ofReal d` with
`0 ≤ d`, then `log (diamCoverNumber δ A) / (-log δ) → d` as `δ → 0⁺`. -/
theorem HasBoxDim.tendsto_diamCoverNumber {A : Set X} {d : ℝ} (hA : TotallyBounded A)
    (hd : 0 ≤ d) (hdim : HasBoxDim A (ENNReal.ofReal d)) :
    Tendsto (fun δ : ℝ ↦ Real.log (diamCoverNumber δ A : ℝ) / (-Real.log δ)) (𝓝[>] 0) (𝓝 d) := by
  let q : ℝ → ℝ := fun δ ↦ Real.log (diamCoverNumber δ A : ℝ) / (-Real.log δ)
  have hliminf : liminf (fun δ ↦ ENNReal.ofReal (q δ)) (𝓝[>] 0) = ENNReal.ofReal d :=
    (lowerBoxDim_eq_liminf_diamCoverNumber hA).symm.trans hdim.1
  have hlimsup : limsup (fun δ ↦ ENNReal.ofReal (q δ)) (𝓝[>] 0) = ENNReal.ofReal d :=
    (upperBoxDim_eq_limsup_diamCoverNumber hA).symm.trans hdim.2
  have htend_enn : Tendsto (fun δ ↦ ENNReal.ofReal (q δ)) (𝓝[>] 0) (𝓝 (ENNReal.ofReal d)) :=
    tendsto_of_liminf_eq_limsup hliminf hlimsup
  have htend_real :
      Tendsto (fun δ ↦ (ENNReal.ofReal (q δ)).toReal) (𝓝[>] 0)
        (𝓝 (ENNReal.ofReal d).toReal) :=
    (ENNReal.continuousAt_toReal ENNReal.ofReal_ne_top).tendsto.comp htend_enn
  rw [ENNReal.toReal_ofReal hd] at htend_real
  refine htend_real.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with δ hδ
  have hq_nonneg : 0 ≤ q δ :=
    div_nonneg (log_natCast_nonneg _) (neg_pos.mpr (Real.log_neg hδ.1 hδ.2)).le
  exact ENNReal.toReal_ofReal hq_nonneg

/-- Exact characterization of `HasBoxDim A (ENNReal.ofReal d)` (`0 ≤ d`) on totally bounded sets via
the convergence of `log (diamCoverNumber δ A) / (-log δ)` to `d` as `δ → 0⁺`. -/
theorem hasBoxDim_ofReal_iff_tendsto_diamCoverNumber {A : Set X} {d : ℝ} (hA : TotallyBounded A)
    (hd : 0 ≤ d) :
    HasBoxDim A (ENNReal.ofReal d) ↔
      Tendsto (fun δ : ℝ ↦ Real.log (diamCoverNumber δ A : ℝ) / (-Real.log δ)) (𝓝[>] 0) (𝓝 d) := by
  refine ⟨HasBoxDim.tendsto_diamCoverNumber hA hd, fun htend ↦ ?_⟩
  have htend_enn :
      Tendsto (fun δ : ℝ ↦ ENNReal.ofReal (Real.log (diamCoverNumber δ A : ℝ) / (-Real.log δ)))
        (𝓝[>] 0) (𝓝 (ENNReal.ofReal d)) :=
    (ENNReal.continuous_ofReal.tendsto d).comp htend
  exact ⟨(lowerBoxDim_eq_liminf_diamCoverNumber hA).trans htend_enn.liminf_eq,
    (upperBoxDim_eq_limsup_diamCoverNumber hA).trans htend_enn.limsup_eq⟩

end BoxDimAndDiamCover

end Metric

/-! ### 2. Lipschitz Monotonicity of Box Dimensions and Subset Bi-Lipschitz `dimH` Invariance -/

section LipschitzDimension

section PseudoMetric

variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]

private lemma isBounded_image_of_lipschitzOnWith {K : ℝ≥0} {f : X → Y} {A : Set X}
    (hf : LipschitzOnWith K f A) (hA : Bornology.IsBounded A) :
    Bornology.IsBounded (f '' A) := by
  rcases Metric.isBounded_iff.mp hA with ⟨D, hD⟩
  refine Metric.isBounded_iff.mpr ⟨K * max D 0, ?_⟩
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  exact (hf.dist_le_mul x hx y hy).trans
    (mul_le_mul_of_nonneg_left ((hD hx hy).trans (le_max_left D 0)) K.coe_nonneg)

/-- Subset Lipschitz maps do not increase upper box-counting dimension: if `f : X → Y` is
`K`-Lipschitz on `A`, then `Metric.upperBoxDim (f '' A) ≤ Metric.upperBoxDim A`. -/
theorem LipschitzOnWith.upperBoxDim_image_le {K : ℝ≥0} {f : X → Y} {A : Set X}
    (hf : LipschitzOnWith K f A) :
    Metric.upperBoxDim (f '' A) ≤ Metric.upperBoxDim A := by
  by_cases hA_bdd : Bornology.IsBounded A
  · let L : ℝ≥0 := max K 1
    have hL1 : (1 : ℝ≥0) ≤ L := le_max_right K 1
    have hL_pos : 0 < L := zero_lt_one.trans_le hL1
    have hfL : LipschitzOnWith L f A := hf.weaken (le_max_left K 1)
    have hfA_bdd : Bornology.IsBounded (f '' A) := isBounded_image_of_lipschitzOnWith hf hA_bdd
    rw [Metric.upperBoxDim_def A]
    refine le_iInf₂ fun s ⟨C, hC⟩ ↦ ?_
    refine Metric.upperBoxDim_le_of_hasBoxScaling (C := C * L ^ (s : ℝ)) ?_
    rw [Metric.hasBoxScaling_iff] at hC ⊢
    refine ⟨hfA_bdd, fun ε hε0 hε1 ↦ ?_⟩
    let ε' : ℝ≥0 := ε / L
    have hε'0 : 0 < ε' := div_pos hε0 hL_pos
    have hε'1 : ε' ≤ 1 := (div_le_self zero_le hL1).trans hε1
    have hε_eq : ε = L * ε' := by
      dsimp [ε']
      exact (mul_div_cancel₀ ε hL_pos.ne').symm
    have hcov : Metric.coveringNumber ε (f '' A) ≤ Metric.coveringNumber ε' A := by
      rw [hε_eq]
      exact Metric.coveringNumber_image_le_of_lipschitzOnWith hfL
    have hscale : C * ε'⁻¹ ^ (s : ℝ) = (C * L ^ (s : ℝ)) * ε⁻¹ ^ (s : ℝ) := by
      dsimp [ε']
      rw [inv_div, div_eq_mul_inv, NNReal.mul_rpow, ← mul_assoc]
    exact (ENat.toENNReal_mono hcov).trans
      ((hC.2 hε'0 hε'1).trans_eq (congrArg ENNReal.ofNNReal hscale))
  · rw [Metric.upperBoxDim_eq_top_of_not_isBounded hA_bdd]
    exact le_top

/-- Subset Lipschitz maps do not increase lower box-counting dimension: if `f : X → Y` is
`K`-Lipschitz on `A`, then `Metric.lowerBoxDim (f '' A) ≤ Metric.lowerBoxDim A`. -/
theorem LipschitzOnWith.lowerBoxDim_image_le {K : ℝ≥0} {f : X → Y} {A : Set X}
    (hf : LipschitzOnWith K f A) :
    Metric.lowerBoxDim (f '' A) ≤ Metric.lowerBoxDim A := by
  by_cases hA_bdd : Bornology.IsBounded A
  · let L : ℝ≥0 := max K 1
    have hL_pos : 0 < L := zero_lt_one.trans_le (le_max_right K 1)
    have hfL : LipschitzOnWith L f A := hf.weaken (le_max_left K 1)
    have hfA_bdd : Bornology.IsBounded (f '' A) := isBounded_image_of_lipschitzOnWith hf hA_bdd
    rw [Metric.lowerBoxDim_def A]
    refine le_iInf₂ fun s ⟨C, hC⟩ ↦ ?_
    refine Metric.lowerBoxDim_le_of_hasLowerBoxScaling (C := L ^ (s : ℝ) * C) ?_
    rw [Metric.hasLowerBoxScaling_iff] at hC ⊢
    refine ⟨hfA_bdd, fun δ hδ ↦ ?_⟩
    obtain ⟨ε', hε'0, hε'δ, hcov'⟩ := hC.2 (div_pos hδ hL_pos)
    refine ⟨L * ε', mul_pos hL_pos hε'0,
      (mul_le_mul_of_nonneg_left hε'δ zero_le).trans_eq (mul_div_cancel₀ δ hL_pos.ne'), ?_⟩
    have hcov := Metric.coveringNumber_image_le_of_lipschitzOnWith (ε := ε') hfL
    have hscale : C * ε'⁻¹ ^ (s : ℝ) = (L ^ (s : ℝ) * C) * (L * ε')⁻¹ ^ (s : ℝ) := by
      rw [mul_inv, NNReal.mul_rpow, NNReal.inv_rpow, NNReal.inv_rpow]
      calc
        C * (ε' ^ (s : ℝ))⁻¹ = 1 * (C * (ε' ^ (s : ℝ))⁻¹) := (one_mul _).symm
        _ = (L ^ (s : ℝ) * (L ^ (s : ℝ))⁻¹) * (C * (ε' ^ (s : ℝ))⁻¹) := by
          rw [mul_inv_cancel₀ (NNReal.rpow_pos hL_pos).ne']
        _ = (L ^ (s : ℝ) * C) * ((L ^ (s : ℝ))⁻¹ * (ε' ^ (s : ℝ))⁻¹) := by ring
    exact (ENat.toENNReal_mono hcov).trans (hcov'.trans_eq (congrArg ENNReal.ofNNReal hscale))
  · rw [Metric.lowerBoxDim_eq_top_of_not_isBounded hA_bdd]
    exact le_top

/-- Global Lipschitz maps do not increase upper box-counting dimension. -/
theorem LipschitzWith.upperBoxDim_image_le {K : ℝ≥0} {f : X → Y} (hf : LipschitzWith K f)
    (A : Set X) :
    Metric.upperBoxDim (f '' A) ≤ Metric.upperBoxDim A :=
  LipschitzOnWith.upperBoxDim_image_le hf.lipschitzOnWith

/-- Global Lipschitz maps do not increase lower box-counting dimension. -/
theorem LipschitzWith.lowerBoxDim_image_le {K : ℝ≥0} {f : X → Y} (hf : LipschitzWith K f)
    (A : Set X) :
    Metric.lowerBoxDim (f '' A) ≤ Metric.lowerBoxDim A :=
  LipschitzOnWith.lowerBoxDim_image_le hf.lipschitzOnWith

end PseudoMetric

section EMetric

variable {X Y : Type*} [EMetricSpace X] [EMetricSpace Y]

/-- Subset `K`-antilipschitz maps do not decrease Hausdorff dimension:
`dimH s ≤ dimH (f '' s)`. -/
theorem AntilipschitzOnWith.le_dimH_image {K : ℝ≥0} {f : X → Y} {s : Set X}
    (hf : AntilipschitzOnWith K f s) :
    dimH s ≤ dimH (f '' s) := by
  have himg_coe : ((Subtype.val : s → X) '' (univ : Set s)) = s := Subtype.coe_image_univ s
  have himg_res : (s.domRestrict f '' (univ : Set s)) = f '' s := by
    ext y
    simp [Set.domRestrict]
  calc
    dimH s = dimH ((Subtype.val : s → X) '' (univ : Set s)) := by rw [himg_coe]
    _ = dimH (univ : Set s) := isometry_subtype_coe.dimH_image univ
    _ ≤ dimH (s.domRestrict f '' (univ : Set s)) :=
      (antilipschitzOnWith_iff_restrict.mp hf).le_dimH_image univ
    _ = dimH (f '' s) := by rw [himg_res]

/-- Bi-Lipschitz invariance of Hausdorff dimension on subsets: if `f : X → Y` is
`(K₁, K₂)`-bi-Lipschitz on `s`, then `dimH (f '' s) = dimH s`. -/
theorem BiLipschitzOnWith.dimH_image {K₁ K₂ : ℝ≥0} {f : X → Y} {s : Set X}
    (hf : BiLipschitzOnWith K₁ K₂ f s) :
    dimH (f '' s) = dimH s :=
  le_antisymm hf.lipschitzOnWith.dimH_image_le
    (AntilipschitzOnWith.le_dimH_image hf.antilipschitzOnWith)

/-- Global bi-Lipschitz maps preserve Hausdorff dimension on all subsets. -/
theorem BiLipschitzWith.dimH_image {K₁ K₂ : ℝ≥0} {f : X → Y} (hf : BiLipschitzWith K₁ K₂ f)
    (s : Set X) :
    dimH (f '' s) = dimH s :=
  BiLipschitzOnWith.dimH_image hf.biLipschitzOnWith

end EMetric

end LipschitzDimension

open _root_.Metric

/-! ### 3. Product vs `WithLp 1` vs `WithLp 2` Bi-Lipschitz Equivalence -/

namespace Metric

open _root_.Metric

section WithLpEquivalence

section PseudoEMetric

variable {X Y : Type*} [PseudoEMetricSpace X] [PseudoEMetricSpace Y]

/-- For every `1 ≤ p ≤ ∞`, `WithLp.toLp p : X × Y → WithLp p (X × Y)` is globally
`(1, 2 ^ (1 / p))`-bi-Lipschitz with respect to the product metric. -/
theorem biLipschitzWith_toLp_prod (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    BiLipschitzWith 1 ((2 : ℝ≥0) ^ (1 / p).toReal) (WithLp.toLp p : X × Y → WithLp p (X × Y)) :=
  biLipschitzWith_iff.mpr
    ⟨WithLp.prod_antilipschitzWith_toLp p X Y, WithLp.prod_lipschitzWith_toLp p X Y⟩

/-- The `ℓ¹` product adapter `WithLp.toLp 1 : X × Y → WithLp 1 (X × Y)` is globally
`(1, 2)`-bi-Lipschitz. -/
theorem biLipschitzWith_toLp_one_prod :
    BiLipschitzWith 1 2 (WithLp.toLp 1 : X × Y → WithLp 1 (X × Y)) := by
  simpa using biLipschitzWith_toLp_prod (X := X) (Y := Y) 1

/-- The Euclidean `ℓ²` product adapter `WithLp.toLp 2 : X × Y → WithLp 2 (X × Y)` is globally
`(1, 2 ^ (1 / 2))`-bi-Lipschitz. -/
theorem biLipschitzWith_toLp_two_prod :
    BiLipschitzWith 1 ((2 : ℝ≥0) ^ (1 / 2 : ℝ)) (WithLp.toLp 2 : X × Y → WithLp 2 (X × Y)) := by
  simpa using biLipschitzWith_toLp_prod (X := X) (Y := Y) 2

end PseudoEMetric

section EMetric

variable {X Y : Type*} [EMetricSpace X] [EMetricSpace Y]

/-- Invariance of Hausdorff dimension under `WithLp.toLp p` (`1 ≤ p`). -/
theorem dimH_image_toLp_prod (p : ℝ≥0∞) [Fact (1 ≤ p)] (S : Set (X × Y)) :
    dimH (WithLp.toLp p '' S) = dimH S :=
  BiLipschitzWith.dimH_image (biLipschitzWith_toLp_prod p) S

/-- Invariance of Hausdorff dimension between `X × Y` and `WithLp 1 (X × Y)`. -/
@[simp]
theorem dimH_image_toLp_one_prod (S : Set (X × Y)) :
    dimH (WithLp.toLp 1 '' S) = dimH S :=
  BiLipschitzWith.dimH_image biLipschitzWith_toLp_one_prod S

/-- Invariance of Hausdorff dimension between `X × Y` and `WithLp 2 (X × Y)`. -/
@[simp]
theorem dimH_image_toLp_two_prod (S : Set (X × Y)) :
    dimH (WithLp.toLp 2 '' S) = dimH S :=
  BiLipschitzWith.dimH_image biLipschitzWith_toLp_two_prod S

end EMetric

section PseudoMetric

variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]

/-- Invariance of lower box-counting dimension under `WithLp.toLp p` (`1 ≤ p`). -/
theorem lowerBoxDim_image_toLp_prod (p : ℝ≥0∞) [Fact (1 ≤ p)] (S : Set (X × Y)) :
    lowerBoxDim (WithLp.toLp p '' S) = lowerBoxDim S :=
  BiLipschitzOnWith.lowerBoxDim_image (biLipschitzWith_toLp_prod p).biLipschitzOnWith

/-- Invariance of lower box-counting dimension between `X × Y` and `WithLp 1 (X × Y)`. -/
@[simp]
theorem lowerBoxDim_image_toLp_one_prod (S : Set (X × Y)) :
    lowerBoxDim (WithLp.toLp 1 '' S) = lowerBoxDim S :=
  BiLipschitzOnWith.lowerBoxDim_image biLipschitzWith_toLp_one_prod.biLipschitzOnWith

/-- Invariance of lower box-counting dimension between `X × Y` and `WithLp 2 (X × Y)`. -/
@[simp]
theorem lowerBoxDim_image_toLp_two_prod (S : Set (X × Y)) :
    lowerBoxDim (WithLp.toLp 2 '' S) = lowerBoxDim S :=
  BiLipschitzOnWith.lowerBoxDim_image biLipschitzWith_toLp_two_prod.biLipschitzOnWith

/-- Invariance of upper box-counting dimension under `WithLp.toLp p` (`1 ≤ p`). -/
theorem upperBoxDim_image_toLp_prod (p : ℝ≥0∞) [Fact (1 ≤ p)] (S : Set (X × Y)) :
    upperBoxDim (WithLp.toLp p '' S) = upperBoxDim S :=
  BiLipschitzOnWith.upperBoxDim_image (biLipschitzWith_toLp_prod p).biLipschitzOnWith

/-- Invariance of upper box-counting dimension between `X × Y` and `WithLp 1 (X × Y)`. -/
@[simp]
theorem upperBoxDim_image_toLp_one_prod (S : Set (X × Y)) :
    upperBoxDim (WithLp.toLp 1 '' S) = upperBoxDim S :=
  BiLipschitzOnWith.upperBoxDim_image biLipschitzWith_toLp_one_prod.biLipschitzOnWith

/-- Invariance of upper box-counting dimension between `X × Y` and `WithLp 2 (X × Y)`. -/
@[simp]
theorem upperBoxDim_image_toLp_two_prod (S : Set (X × Y)) :
    upperBoxDim (WithLp.toLp 2 '' S) = upperBoxDim S :=
  BiLipschitzOnWith.upperBoxDim_image biLipschitzWith_toLp_two_prod.biLipschitzOnWith

/-- Invariance of `Metric.HasBoxDim` under `WithLp.toLp p` (`1 ≤ p`). -/
theorem hasBoxDim_image_toLp_prod_iff (p : ℝ≥0∞) [Fact (1 ≤ p)] (S : Set (X × Y)) (d : ℝ≥0∞) :
    HasBoxDim (WithLp.toLp p '' S) d ↔ HasBoxDim S d :=
  BiLipschitzOnWith.hasBoxDim_image_iff (biLipschitzWith_toLp_prod p).biLipschitzOnWith

/-- Invariance of `Metric.HasBoxDim` between `X × Y` and `WithLp 1 (X × Y)`. -/
theorem hasBoxDim_image_toLp_one_prod_iff (S : Set (X × Y)) (d : ℝ≥0∞) :
    HasBoxDim (WithLp.toLp 1 '' S) d ↔ HasBoxDim S d :=
  BiLipschitzOnWith.hasBoxDim_image_iff biLipschitzWith_toLp_one_prod.biLipschitzOnWith

/-- Invariance of `Metric.HasBoxDim` between `X × Y` and `WithLp 2 (X × Y)`. -/
theorem hasBoxDim_image_toLp_two_prod_iff (S : Set (X × Y)) (d : ℝ≥0∞) :
    HasBoxDim (WithLp.toLp 2 '' S) d ↔ HasBoxDim S d :=
  BiLipschitzOnWith.hasBoxDim_image_iff biLipschitzWith_toLp_two_prod.biLipschitzOnWith

/-- Invariance of packing dimension under `WithLp.toLp p` (`1 ≤ p`). -/
theorem packingDim_image_toLp_prod (p : ℝ≥0∞) [Fact (1 ≤ p)] (S : Set (X × Y)) :
    packingDim (WithLp.toLp p '' S) = packingDim S :=
  BiLipschitzWith.packingDim_image (biLipschitzWith_toLp_prod p) S

/-- Invariance of packing dimension between `X × Y` and `WithLp 1 (X × Y)`. -/
@[simp]
theorem packingDim_image_toLp_one_prod (S : Set (X × Y)) :
    packingDim (WithLp.toLp 1 '' S) = packingDim S :=
  BiLipschitzWith.packingDim_image biLipschitzWith_toLp_one_prod S

/-- Invariance of packing dimension between `X × Y` and `WithLp 2 (X × Y)`. -/
@[simp]
theorem packingDim_image_toLp_two_prod (S : Set (X × Y)) :
    packingDim (WithLp.toLp 2 '' S) = packingDim S :=
  BiLipschitzWith.packingDim_image biLipschitzWith_toLp_two_prod S

end PseudoMetric

end WithLpEquivalence

/-! ### 4. Closed-Interval Dimensions and Graph Projection Lower Bounds -/

section IntervalAndGraphLowerBounds

private lemma biLipschitzWith_affine_Icc {a b : ℝ} (hab : a < b) :
    BiLipschitzWith (Real.toNNReal (b - a))⁻¹ (Real.toNNReal (b - a))
      (fun t : ℝ ↦ a + (b - a) * t) ∧
      (fun t : ℝ ↦ a + (b - a) * t) '' Icc (0 : ℝ) 1 = Icc a b := by
  have hba : 0 < b - a := sub_pos.mpr hab
  refine ⟨biLipschitzWith_iff_dist.mpr fun x y ↦ ?_, ?_⟩
  · have hdist : dist (a + (b - a) * x) (a + (b - a) * y) = (b - a) * dist x y := by
      rw [Real.dist_eq, Real.dist_eq]
      calc
        |(a + (b - a) * x) - (a + (b - a) * y)| = |(b - a) * (x - y)| := by ring_nf
        _ = |b - a| * |x - y| := abs_mul _ _
        _ = (b - a) * |x - y| := by rw [abs_of_pos hba]
    rw [hdist, NNReal.coe_inv, Real.coe_toNNReal _ hba.le]
    refine ⟨?_, le_rfl⟩
    rw [← mul_assoc, inv_mul_cancel₀ hba.ne', one_mul]
  · ext x
    simp only [mem_image, mem_Icc]
    constructor
    · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
      exact ⟨by nlinarith, by nlinarith⟩
    · rintro ⟨hax, hxb⟩
      refine ⟨(x - a) / (b - a), ⟨div_nonneg (sub_nonneg.mpr hax) hba.le,
        (div_le_one hba).mpr (by linarith)⟩, ?_⟩
      field_simp [hba.ne']
      ring

/-- Every non-degenerate closed interval `[a, b] ⊆ ℝ` (`a < b`) has Hausdorff dimension `1`. -/
theorem dimH_Icc_eq_one {a b : ℝ} (hab : a < b) : dimH (Icc a b) = 1 := by
  obtain ⟨hbi, himg⟩ := biLipschitzWith_affine_Icc hab
  have h01 : dimH (Icc (0 : ℝ) 1) = 1 := by
    rw [← segment_eq_Icc zero_le_one]
    exact Real.dimH_segment zero_ne_one
  rw [← himg, BiLipschitzWith.dimH_image hbi, h01]

/-- Every non-degenerate closed interval `[a, b] ⊆ ℝ` (`a < b`) has lower box-counting dimension
`1`. -/
theorem lowerBoxDim_Icc_eq_one {a b : ℝ} (hab : a < b) : lowerBoxDim (Icc a b) = 1 := by
  obtain ⟨hbi, himg⟩ := biLipschitzWith_affine_Icc hab
  rw [← himg, BiLipschitzOnWith.lowerBoxDim_image hbi.biLipschitzOnWith, lowerBoxDim_Icc_zero_one]

/-- Every non-degenerate closed interval `[a, b] ⊆ ℝ` (`a < b`) has upper box-counting dimension
`1`. -/
theorem upperBoxDim_Icc_eq_one {a b : ℝ} (hab : a < b) : upperBoxDim (Icc a b) = 1 := by
  obtain ⟨hbi, himg⟩ := biLipschitzWith_affine_Icc hab
  rw [← himg, BiLipschitzOnWith.upperBoxDim_image hbi.biLipschitzOnWith, upperBoxDim_Icc_zero_one]

/-- Every non-degenerate closed interval `[a, b] ⊆ ℝ` (`a < b`) has exact box-counting dimension
`1`. -/
theorem hasBoxDim_Icc_one {a b : ℝ} (hab : a < b) : HasBoxDim (Icc a b) 1 :=
  ⟨lowerBoxDim_Icc_eq_one hab, upperBoxDim_Icc_eq_one hab⟩

/-- Every non-degenerate closed interval `[a, b] ⊆ ℝ` (`a < b`) has packing dimension `1`. -/
theorem packingDim_Icc_eq_one {a b : ℝ} (hab : a < b) : packingDim (Icc a b) = 1 := by
  obtain ⟨hbi, himg⟩ := biLipschitzWith_affine_Icc hab
  rw [← himg, BiLipschitzWith.packingDim_image hbi, packingDim_Icc_zero_one]

private lemma fst_image_graphOn {α β : Type*} (g : α → β) (s : Set α) :
    Prod.fst '' s.graphOn g = s := by
  ext x
  simp [Set.graphOn]

/-- First-coordinate projection bounds the Hausdorff dimension of any graph `s.graphOn g` from
below by `dimH s`. -/
theorem dimH_le_dimH_graphOn {X Y : Type*} [EMetricSpace X] [EMetricSpace Y] (g : X → Y)
    (s : Set X) :
    dimH s ≤ dimH (s.graphOn g) := by
  simpa only [fst_image_graphOn] using LipschitzWith.prod_fst.dimH_image_le (s.graphOn g)

/-- First-coordinate projection bounds the lower box-counting dimension of any graph `s.graphOn g`
from below by `lowerBoxDim s`. -/
theorem lowerBoxDim_le_lowerBoxDim_graphOn {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] (g : X → Y) (s : Set X) :
    lowerBoxDim s ≤ lowerBoxDim (s.graphOn g) := by
  simpa only [fst_image_graphOn] using
    LipschitzWith.lowerBoxDim_image_le LipschitzWith.prod_fst (s.graphOn g)

/-- First-coordinate projection bounds the upper box-counting dimension of any graph `s.graphOn g`
from below by `upperBoxDim s`. -/
theorem upperBoxDim_le_upperBoxDim_graphOn {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] (g : X → Y) (s : Set X) :
    upperBoxDim s ≤ upperBoxDim (s.graphOn g) := by
  simpa only [fst_image_graphOn] using
    LipschitzWith.upperBoxDim_image_le LipschitzWith.prod_fst (s.graphOn g)

/-- First-coordinate projection bounds the packing dimension of any graph `s.graphOn g` from below
by `packingDim s`. -/
theorem packingDim_le_packingDim_graphOn {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] (g : X → Y) (s : Set X) :
    packingDim s ≤ packingDim (s.graphOn g) := by
  simpa only [fst_image_graphOn] using LipschitzWith.prod_fst.packingDim_image_le (s.graphOn g)

/-- For `a < b` and any `g : ℝ → Y`, the graph of `g` over `[a, b]` has Hausdorff dimension at
least `1`. -/
theorem one_le_dimH_graphOn_Icc {Y : Type*} [EMetricSpace Y] {a b : ℝ} (hab : a < b)
    (g : ℝ → Y) :
    1 ≤ dimH (Set.graphOn g (Icc a b)) :=
  (dimH_Icc_eq_one hab).symm.trans_le (dimH_le_dimH_graphOn g (Icc a b))

/-- For `a < b` and any `g : ℝ → Y`, the graph of `g` over `[a, b]` has lower box-counting
dimension at least `1`. -/
theorem one_le_lowerBoxDim_graphOn_Icc {Y : Type*} [PseudoMetricSpace Y] {a b : ℝ} (hab : a < b)
    (g : ℝ → Y) :
    1 ≤ lowerBoxDim (Set.graphOn g (Icc a b)) :=
  (lowerBoxDim_Icc_eq_one hab).symm.trans_le (lowerBoxDim_le_lowerBoxDim_graphOn g (Icc a b))

/-- For `a < b` and any `g : ℝ → Y`, the graph of `g` over `[a, b]` has upper box-counting
dimension at least `1`. -/
theorem one_le_upperBoxDim_graphOn_Icc {Y : Type*} [PseudoMetricSpace Y] {a b : ℝ} (hab : a < b)
    (g : ℝ → Y) :
    1 ≤ upperBoxDim (Set.graphOn g (Icc a b)) :=
  (upperBoxDim_Icc_eq_one hab).symm.trans_le (upperBoxDim_le_upperBoxDim_graphOn g (Icc a b))

/-- For `a < b` and any `g : ℝ → Y`, the graph of `g` over `[a, b]` has packing dimension at
least `1`. -/
theorem one_le_packingDim_graphOn_Icc {Y : Type*} [PseudoMetricSpace Y] {a b : ℝ} (hab : a < b)
    (g : ℝ → Y) :
    1 ≤ packingDim (Set.graphOn g (Icc a b)) :=
  (packingDim_Icc_eq_one hab).symm.trans_le (packingDim_le_packingDim_graphOn g (Icc a b))

end IntervalAndGraphLowerBounds

end Metric

open _root_.Metric

/-! ### 5. Componentwise Hölder Continuity of Complex-Valued Functions -/

section ComplexHolder

private lemma norm_complex_add_mul_I_sub_le (x₁ x₂ y₁ y₂ : ℝ) :
    ‖((x₁ : ℂ) + (y₁ : ℂ) * Complex.I) - ((x₂ : ℂ) + (y₂ : ℂ) * Complex.I)‖ ≤
      |x₁ - x₂| + |y₁ - y₂| := by
  have hsub :
      ((x₁ : ℂ) + (y₁ : ℂ) * Complex.I) - ((x₂ : ℂ) + (y₂ : ℂ) * Complex.I) =
        ((x₁ - x₂ : ℝ) : ℂ) + ((y₁ - y₂ : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [hsub]
  calc
    ‖((x₁ - x₂ : ℝ) : ℂ) + ((y₁ - y₂ : ℝ) : ℂ) * Complex.I‖
        ≤ ‖((x₁ - x₂ : ℝ) : ℂ)‖ + ‖((y₁ - y₂ : ℝ) : ℂ) * Complex.I‖ := norm_add_le _ _
    _ = |x₁ - x₂| + |y₁ - y₂| := by
      rw [Complex.norm_real, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
        Real.norm_eq_abs, Real.norm_eq_abs]

/-- Taking the real part preserves `(C, σ)`-Hölder continuity on any subset `s`. -/
theorem HolderOnWith.complex_re {X : Type*} [PseudoEMetricSpace X] {C σ : ℝ≥0} {f : X → ℂ}
    {s : Set X} (hf : HolderOnWith C σ f s) :
    HolderOnWith C σ (fun x ↦ (f x).re) s := by
  intro x hx y hy
  have hre : edist (f x).re (f y).re ≤ edist (f x) (f y) := by
    rw [edist_dist, edist_dist]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [Real.dist_eq, dist_eq_norm, ← Complex.sub_re]
    exact Complex.abs_re_le_norm (f x - f y)
  exact hre.trans (hf.edist_le hx hy)

/-- Taking the imaginary part preserves `(C, σ)`-Hölder continuity on any subset `s`. -/
theorem HolderOnWith.complex_im {X : Type*} [PseudoEMetricSpace X] {C σ : ℝ≥0} {f : X → ℂ}
    {s : Set X} (hf : HolderOnWith C σ f s) :
    HolderOnWith C σ (fun x ↦ (f x).im) s := by
  intro x hx y hy
  have him : edist (f x).im (f y).im ≤ edist (f x) (f y) := by
    rw [edist_dist, edist_dist]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [Real.dist_eq, dist_eq_norm, ← Complex.sub_im]
    exact Complex.abs_im_le_norm (f x - f y)
  exact him.trans (hf.edist_le hx hy)

/-- Combining `(C₁, σ)`-Hölder and `(C₂, σ)`-Hölder real functions into `f₁ + i f₂` yields a
`(C₁ + C₂, σ)`-Hölder complex-valued function on `s`. -/
theorem HolderOnWith.complex_add_mul_I {X : Type*} [PseudoEMetricSpace X] {C₁ C₂ σ : ℝ≥0}
    {f₁ f₂ : X → ℝ} {s : Set X} (hf₁ : HolderOnWith C₁ σ f₁ s) (hf₂ : HolderOnWith C₂ σ f₂ s) :
    HolderOnWith (C₁ + C₂) σ (fun x ↦ (f₁ x : ℂ) + (f₂ x : ℂ) * Complex.I) s := by
  intro x hx y hy
  have hle : edist ((f₁ x : ℂ) + (f₂ x : ℂ) * Complex.I) ((f₁ y : ℂ) + (f₂ y : ℂ) * Complex.I) ≤
      edist (f₁ x) (f₁ y) + edist (f₂ x) (f₂ y) := by
    rw [edist_dist, edist_dist, edist_dist,
      ← ENNReal.ofReal_add dist_nonneg dist_nonneg]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [dist_eq_norm, Real.dist_eq, Real.dist_eq]
    exact norm_complex_add_mul_I_sub_le (f₁ x) (f₁ y) (f₂ x) (f₂ y)
  calc
    edist ((f₁ x : ℂ) + (f₂ x : ℂ) * Complex.I) ((f₁ y : ℂ) + (f₂ y : ℂ) * Complex.I)
        ≤ edist (f₁ x) (f₁ y) + edist (f₂ x) (f₂ y) := hle
    _ ≤ C₁ * edist x y ^ (σ : ℝ) + C₂ * edist x y ^ (σ : ℝ) :=
        add_le_add (hf₁.edist_le hx hy) (hf₂.edist_le hx hy)
    _ = ↑(C₁ + C₂) * edist x y ^ (σ : ℝ) := by rw [ENNReal.coe_add, add_mul]

namespace Complex

/-- A complex-valued function `x ↦ f₁ x + i f₂ x` on `s ⊆ ℝ` is `σ`-Hölder continuous if and only
if both real coordinate functions `f₁` and `f₂` are `σ`-Hölder continuous on `s`. -/
theorem exists_holderOnWith_add_mul_I_iff {s : Set ℝ} {σ : ℝ≥0} {f₁ f₂ : ℝ → ℝ} :
    (∃ C : ℝ≥0, HolderOnWith C σ (fun x ↦ (f₁ x : ℂ) + (f₂ x : ℂ) * Complex.I) s) ↔
      (∃ C₁ : ℝ≥0, HolderOnWith C₁ σ f₁ s) ∧ (∃ C₂ : ℝ≥0, HolderOnWith C₂ σ f₂ s) := by
  constructor
  · rintro ⟨C, hC⟩
    refine ⟨⟨C, ?_⟩, ⟨C, ?_⟩⟩
    · simpa using HolderOnWith.complex_re hC
    · simpa using HolderOnWith.complex_im hC
  · rintro ⟨⟨C₁, hC₁⟩, ⟨C₂, hC₂⟩⟩
    exact ⟨C₁ + C₂, HolderOnWith.complex_add_mul_I hC₁ hC₂⟩

/-- A complex-valued function `f : ℝ → ℂ` is `σ`-Hölder continuous on `s ⊆ ℝ` if and only if both
`x ↦ (f x).re` and `x ↦ (f x).im` are `σ`-Hölder continuous on `s`. -/
theorem exists_holderOnWith_iff_re_and_im {s : Set ℝ} {σ : ℝ≥0} {f : ℝ → ℂ} :
    (∃ C : ℝ≥0, HolderOnWith C σ f s) ↔
      (∃ C₁ : ℝ≥0, HolderOnWith C₁ σ (fun x ↦ (f x).re) s) ∧
        (∃ C₂ : ℝ≥0, HolderOnWith C₂ σ (fun x ↦ (f x).im) s) := by
  have hf_eq : (fun x ↦ ((f x).re : ℂ) + ((f x).im : ℂ) * Complex.I) = f :=
    funext fun x ↦ Complex.re_add_im (f x)
  simpa only [hf_eq] using
    exists_holderOnWith_add_mul_I_iff (s := s) (σ := σ)
      (f₁ := fun x ↦ (f x).re) (f₂ := fun x ↦ (f x).im)

end Complex

end ComplexHolder

/-! ### 6. Upper Box Dimension Bound `2 - σ` for Graphs of `σ`-Hölder Real Functions -/

section HolderGraphUpperBoxDim

/-- For any `a ≤ b`, exponent `0 < σ ≤ 1`, and `(C, σ)`-Hölder function `f : ℝ → ℝ` on `[a, b]`,
the upper box-counting dimension of the graph of `f` over `[a, b]` is at most `2 - σ`. -/
theorem HolderOnWith.upperBoxDim_graphOn_Icc_le {a b σ : ℝ} {C : ℝ≥0} {f : ℝ → ℝ}
    (hab : a ≤ b) (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) (hf : HolderOnWith C ⟨σ, hσ0.le⟩ f (Icc a b)) :
    Metric.upperBoxDim (Set.graphOn f (Icc a b)) ≤ ENNReal.ofReal (2 - σ) := by
  have h2σ_nonneg : 0 ≤ 2 - σ := by linarith
  let s : ℝ≥0 := ⟨2 - σ, h2σ_nonneg⟩
  have hs_coe : ENNReal.ofReal (2 - σ) = (s : ℝ≥0∞) := ENNReal.ofReal_eq_coe_nnreal h2σ_nonneg
  rw [hs_coe]
  have hba_nonneg : 0 ≤ b - a := sub_nonneg.mpr hab
  let K_real : ℝ := (b - a + 1) * ((C : ℝ) + 1) * (2 : ℝ) ^ (2 - σ)
  have hK_nonneg : 0 ≤ K_real := by positivity
  refine Metric.upperBoxDim_le_of_hasBoxScaling (C := Real.toNNReal K_real) ?_
  rw [Metric.hasBoxScaling_iff]
  refine ⟨?_, fun ε hε0 hε1 ↦ ?_⟩
  · refine Metric.isBounded_iff.mpr ⟨max (b - a) ((C : ℝ) * (b - a) ^ σ), ?_⟩
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    rw [Prod.dist_eq]
    have hxy : dist x y ≤ b - a := by
      rw [Real.dist_eq]
      exact abs_sub_le_iff.mpr ⟨by linarith [hx.1, hx.2, hy.1, hy.2],
        by linarith [hx.1, hx.2, hy.1, hy.2]⟩
    have hfxy : dist (f x) (f y) ≤ (C : ℝ) * (b - a) ^ σ := hf.dist_le_of_le hx hy hxy
    exact max_le_max hxy hfxy
  · let δ_nn : ℝ≥0 := ε / 2
    let δ : ℝ := (δ_nn : ℝ)
    have hδ_eq : δ = (ε : ℝ) / 2 := NNReal.coe_div ε 2
    have hδ_pos : 0 < δ := by
      rw [hδ_eq]
      exact half_pos (NNReal.coe_pos.mpr hε0)
    have h2δ_pos : 0 < 2 * δ := by linarith
    have hδ_le_half : δ ≤ 1 / 2 := by
      rw [hδ_eq]
      have hε_le : (ε : ℝ) ≤ 1 := hε1
      linarith
    let Nx : ℕ := ⌊(b - a) / δ⌋₊ + 1
    let Ny : ℕ := ⌊(C : ℝ) * δ ^ (σ - 1)⌋₊ + 1
    let xPt : ℕ → ℝ := fun i ↦ a + (i : ℝ) * δ
    let yPt : ℕ × ℕ → ℝ := fun p ↦ (f (xPt p.1) - (C : ℝ) * δ ^ σ) + (2 * (p.2 : ℝ) + 1) * δ
    let grid : Finset (ℝ × ℝ) :=
      (Finset.range Nx ×ˢ Finset.range Ny).image fun p ↦ (xPt p.1, yPt p)
    have hcov_ext : Metric.IsCover δ_nn (Set.graphOn f (Icc a b)) (grid : Set (ℝ × ℝ)) := by
      rw [Metric.isCover_iff_subset_iUnion_closedBall]
      rintro _ ⟨x, hx, rfl⟩
      let i : ℕ := ⌊(x - a) / δ⌋₊
      have hi_le : i ≤ ⌊(b - a) / δ⌋₊ :=
        Nat.floor_mono (div_le_div_of_nonneg_right (by linarith [hx.2]) hδ_pos.le)
      have hi_mem : i ∈ Finset.range Nx := Finset.mem_range.mpr (Nat.lt_succ_of_le hi_le)
      have hxi_mem : xPt i ∈ Icc a b := by
        have hi_bound : (i : ℝ) ≤ (b - a) / δ :=
          (Nat.cast_le.mpr hi_le).trans (Nat.floor_le (div_nonneg hba_nonneg hδ_pos.le))
        have hi_mul : (i : ℝ) * δ ≤ b - a := (le_div_iff₀ hδ_pos).mp hi_bound
        have hi_nonneg : 0 ≤ (i : ℝ) * δ := mul_nonneg (Nat.cast_nonneg i) hδ_pos.le
        exact ⟨by dsimp [xPt]; linarith, by dsimp [xPt]; linarith⟩
      have hx_dist : dist x (xPt i) ≤ δ := by
        have hfl_le : (i : ℝ) * δ ≤ x - a :=
          (le_div_iff₀ hδ_pos).mp (Nat.floor_le (div_nonneg (sub_nonneg.mpr hx.1) hδ_pos.le))
        have hlt_fl : x - a < ((i : ℝ) + 1) * δ :=
          (div_lt_iff₀ hδ_pos).mp (Nat.lt_floor_add_one _)
        rw [Real.dist_eq]
        dsimp [xPt]
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      have hfx_dist : |f x - f (xPt i)| ≤ (C : ℝ) * δ ^ σ := by
        rw [← Real.dist_eq]
        exact hf.dist_le_of_le hx hxi_mem hx_dist
      have hfx_lo : 0 ≤ f x - (f (xPt i) - (C : ℝ) * δ ^ σ) := by
        linarith [(abs_le.mp hfx_dist).1]
      have hfx_hi : f x - (f (xPt i) - (C : ℝ) * δ ^ σ) ≤ 2 * (C : ℝ) * δ ^ σ := by
        linarith [(abs_le.mp hfx_dist).2]
      let j : ℕ := ⌊(f x - (f (xPt i) - (C : ℝ) * δ ^ σ)) / (2 * δ)⌋₊
      have hj_quot : (f x - (f (xPt i) - (C : ℝ) * δ ^ σ)) / (2 * δ) ≤ (C : ℝ) * δ ^ (σ - 1) := by
        calc
          (f x - (f (xPt i) - (C : ℝ) * δ ^ σ)) / (2 * δ)
              ≤ (2 * (C : ℝ) * δ ^ σ) / (2 * δ) := div_le_div_of_nonneg_right hfx_hi h2δ_pos.le
          _ = (C : ℝ) * (δ ^ σ / δ) := by field_simp [hδ_pos.ne']
          _ = (C : ℝ) * δ ^ (σ - 1) := by rw [← Real.rpow_sub_one hδ_pos.ne']
      have hj_mem : j ∈ Finset.range Ny :=
        Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_mono hj_quot))
      have hgrid_mem : (xPt i, yPt (i, j)) ∈ grid :=
        Finset.mem_image.mpr ⟨(i, j), Finset.mem_product.mpr ⟨hi_mem, hj_mem⟩, rfl⟩
      refine mem_iUnion₂.mpr ⟨(xPt i, yPt (i, j)), Finset.mem_coe.mpr hgrid_mem, ?_⟩
      rw [Metric.mem_closedBall, Prod.dist_eq]
      refine max_le hx_dist ?_
      have hj_lo : (j : ℝ) * (2 * δ) ≤ f x - (f (xPt i) - (C : ℝ) * δ ^ σ) :=
        (le_div_iff₀ h2δ_pos).mp (Nat.floor_le (div_nonneg hfx_lo h2δ_pos.le))
      have hj_hi : f x - (f (xPt i) - (C : ℝ) * δ ^ σ) < ((j : ℝ) + 1) * (2 * δ) :=
        (div_lt_iff₀ h2δ_pos).mp (Nat.lt_floor_add_one _)
      rw [Real.dist_eq]
      dsimp [yPt]
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hcov_num : Metric.coveringNumber ε (Set.graphOn f (Icc a b)) ≤ (Nx * Ny : ℕ) := by
      have h2δ_nn : 2 * δ_nn = ε := mul_div_cancel₀ ε two_ne_zero
      calc
        Metric.coveringNumber ε (Set.graphOn f (Icc a b))
            = Metric.coveringNumber (2 * δ_nn) (Set.graphOn f (Icc a b)) := by rw [h2δ_nn]
        _ ≤ Metric.externalCoveringNumber δ_nn (Set.graphOn f (Icc a b)) :=
            Metric.coveringNumber_two_mul_le_externalCoveringNumber δ_nn _
        _ ≤ (grid : Set (ℝ × ℝ)).encard := hcov_ext.externalCoveringNumber_le_encard
        _ = grid.card := Set.encard_coe_eq_coe_finsetCard grid
        _ ≤ (Nx * Ny : ℕ) := by
            exact_mod_cast Finset.card_image_le.trans_eq (by simp [Finset.card_product])
    have hδ_inv_ge_one : 1 ≤ δ⁻¹ := by
      rw [inv_eq_one_div, one_le_div hδ_pos]
      linarith
    have hNx_le : (Nx : ℝ) ≤ (b - a + 1) * δ⁻¹ := by
      dsimp [Nx]
      push_cast
      have hfl : (⌊(b - a) / δ⌋₊ : ℝ) ≤ (b - a) * δ⁻¹ := by
        rw [← div_eq_mul_inv]
        exact Nat.floor_le (div_nonneg hba_nonneg hδ_pos.le)
      linarith
    have hNy_le : (Ny : ℝ) ≤ ((C : ℝ) + 1) * (δ⁻¹) ^ (1 - σ) := by
      dsimp [Ny]
      push_cast
      have hpow_eq : δ ^ (σ - 1) = (δ⁻¹) ^ (1 - σ) := by
        rw [Real.inv_rpow hδ_pos.le, ← Real.rpow_neg hδ_pos.le, neg_sub]
      have hfl : (⌊(C : ℝ) * δ ^ (σ - 1)⌋₊ : ℝ) ≤ (C : ℝ) * (δ⁻¹) ^ (1 - σ) := by
        rw [← hpow_eq]
        exact Nat.floor_le (by positivity)
      have hone_le_pow : 1 ≤ (δ⁻¹) ^ (1 - σ) :=
        Real.one_le_rpow hδ_inv_ge_one (sub_nonneg.mpr hσ1)
      nlinarith
    have hprod_le : ((Nx * Ny : ℕ) : ℝ) ≤ K_real * ((ε : ℝ)⁻¹) ^ (2 - σ) := by
      push_cast
      have h1 : (Nx : ℝ) * (Ny : ℝ) ≤
          ((b - a + 1) * ((C : ℝ) + 1)) * (δ⁻¹ * (δ⁻¹) ^ (1 - σ)) := by
        calc
          (Nx : ℝ) * (Ny : ℝ) ≤ ((b - a + 1) * δ⁻¹) * (((C : ℝ) + 1) * (δ⁻¹) ^ (1 - σ)) :=
            mul_le_mul hNx_le hNy_le (by positivity) (by positivity)
          _ = ((b - a + 1) * ((C : ℝ) + 1)) * (δ⁻¹ * (δ⁻¹) ^ (1 - σ)) := by ring
      have hδ_pow : δ⁻¹ * (δ⁻¹) ^ (1 - σ) = (2 : ℝ) ^ (2 - σ) * ((ε : ℝ)⁻¹) ^ (2 - σ) := by
        have hinv_pos : 0 < δ⁻¹ := inv_pos.mpr hδ_pos
        have hδ_inv_eq : δ⁻¹ = 2 * (ε : ℝ)⁻¹ := by
          rw [hδ_eq, inv_div, div_eq_mul_inv]
        calc
          δ⁻¹ * (δ⁻¹) ^ (1 - σ) = (δ⁻¹) ^ (1 : ℝ) * (δ⁻¹) ^ (1 - σ) := by rw [Real.rpow_one]
          _ = (δ⁻¹) ^ (1 + (1 - σ)) := (Real.rpow_add hinv_pos 1 (1 - σ)).symm
          _ = (2 * (ε : ℝ)⁻¹) ^ (2 - σ) := by
            rw [hδ_inv_eq]
            ring_nf
          _ = (2 : ℝ) ^ (2 - σ) * ((ε : ℝ)⁻¹) ^ (2 - σ) :=
            Real.mul_rpow zero_le_two (inv_nonneg.mpr ε.coe_nonneg)
      calc
        (Nx : ℝ) * (Ny : ℝ) ≤ ((b - a + 1) * ((C : ℝ) + 1)) * (δ⁻¹ * (δ⁻¹) ^ (1 - σ)) := h1
        _ = K_real * ((ε : ℝ)⁻¹) ^ (2 - σ) := by
          rw [hδ_pow]
          dsimp [K_real]
          ring
    have hnnreal_le : ((Nx * Ny : ℕ) : ℝ≥0) ≤ Real.toNNReal K_real * ε⁻¹ ^ (s : ℝ) := by
      rw [← NNReal.coe_le_coe]
      push_cast at hprod_le ⊢
      rw [Real.coe_toNNReal _ hK_nonneg]
      exact hprod_le
    calc
      (Metric.coveringNumber ε (Set.graphOn f (Icc a b)) : ℝ≥0∞)
          ≤ ((Nx * Ny : ℕ) : ℝ≥0∞) := ENat.toENNReal_mono hcov_num
      _ = ↑((Nx * Ny : ℕ) : ℝ≥0) := by simp
      _ ≤ ↑(Real.toNNReal K_real * ε⁻¹ ^ (s : ℝ)) := ENNReal.coe_le_coe.mpr hnnreal_le

/-- If `f : ℝ → ℝ` is Hölder continuous on `[0, 1]` with exponent `σ ∈ (0, 1)`, then the upper
box-counting dimension of its graph over `[0, 1]` is at most `2 - σ`. -/
theorem Metric.upperBoxDim_graphOn_Icc_zero_one_le_two_sub {f : ℝ → ℝ} {σ : ℝ} (hσ : σ ∈ Ioo 0 1)
    (hf : ∃ C : ℝ≥0, HolderOnWith C ⟨σ, hσ.1.le⟩ f (Icc 0 1)) :
    Metric.upperBoxDim (Set.graphOn f (Icc 0 1)) ≤ ENNReal.ofReal (2 - σ) := by
  rcases hf with ⟨C, hC⟩
  exact HolderOnWith.upperBoxDim_graphOn_Icc_le zero_le_one hσ.1 hσ.2.le hC

end HolderGraphUpperBoxDim

/-! ### 7. Graph Dimensions of Complex-Valued, Sum, and Pair Functions -/

namespace Complex

open _root_.Complex

section ComplexGraphDimensions

private lemma lipschitzWith_prod_re :
    LipschitzWith 1 (fun p : ℝ × ℂ ↦ (p.1, p.2.re)) := by
  refine LipschitzWith.of_dist_le_mul fun p q ↦ ?_
  rw [NNReal.coe_one, one_mul, Prod.dist_eq, Prod.dist_eq]
  refine max_le_max le_rfl ?_
  rw [Real.dist_eq, dist_eq_norm, ← sub_re]
  exact abs_re_le_norm (p.2 - q.2)

private lemma lipschitzWith_prod_im :
    LipschitzWith 1 (fun p : ℝ × ℂ ↦ (p.1, p.2.im)) := by
  refine LipschitzWith.of_dist_le_mul fun p q ↦ ?_
  rw [NNReal.coe_one, one_mul, Prod.dist_eq, Prod.dist_eq]
  refine max_le_max le_rfl ?_
  rw [Real.dist_eq, dist_eq_norm, ← sub_im]
  exact abs_im_le_norm (p.2 - q.2)

private lemma image_prod_re_graphOn {s : Set ℝ} (g h : ℝ → ℝ) :
    (fun p : ℝ × ℂ ↦ (p.1, p.2.re)) ''
        Set.graphOn (fun x ↦ (g x : ℂ) + (h x : ℂ) * Complex.I) s =
      Set.graphOn g s := by
  ext ⟨x, y⟩
  simp [Set.graphOn]

private lemma image_prod_im_graphOn {s : Set ℝ} (g h : ℝ → ℝ) :
    (fun p : ℝ × ℂ ↦ (p.1, p.2.im)) ''
        Set.graphOn (fun x ↦ (g x : ℂ) + (h x : ℂ) * Complex.I) s =
      Set.graphOn h s := by
  ext ⟨x, y⟩
  simp [Set.graphOn]

/-- The Hausdorff dimension of the graph of `g + i h` over `s ⊆ ℝ` is at least the maximum of the
Hausdorff dimensions of the graphs of `g` and `h` over `s`. -/
theorem max_dimH_graphOn_le {s : Set ℝ} (g h : ℝ → ℝ) :
    max (dimH (Set.graphOn g s)) (dimH (Set.graphOn h s)) ≤
      dimH (Set.graphOn (fun x ↦ (g x : ℂ) + (h x : ℂ) * Complex.I) s) := by
  refine max_le ?_ ?_
  · simpa only [image_prod_re_graphOn] using
      lipschitzWith_prod_re.dimH_image_le
        (Set.graphOn (fun x ↦ (g x : ℂ) + (h x : ℂ) * Complex.I) s)
  · simpa only [image_prod_im_graphOn] using
      lipschitzWith_prod_im.dimH_image_le
        (Set.graphOn (fun x ↦ (g x : ℂ) + (h x : ℂ) * Complex.I) s)

/-- The packing dimension of the graph of `g + i h` over `s ⊆ ℝ` is at least the maximum of the
packing dimensions of the graphs of `g` and `h` over `s`. -/
theorem max_packingDim_graphOn_le {s : Set ℝ} (g h : ℝ → ℝ) :
    max (Metric.packingDim (Set.graphOn g s)) (Metric.packingDim (Set.graphOn h s)) ≤
      Metric.packingDim (Set.graphOn (fun x ↦ (g x : ℂ) + (h x : ℂ) * Complex.I) s) := by
  refine max_le ?_ ?_
  · simpa only [image_prod_re_graphOn] using
      lipschitzWith_prod_re.packingDim_image_le
        (Set.graphOn (fun x ↦ (g x : ℂ) + (h x : ℂ) * Complex.I) s)
  · simpa only [image_prod_im_graphOn] using
      lipschitzWith_prod_im.packingDim_image_le
        (Set.graphOn (fun x ↦ (g x : ℂ) + (h x : ℂ) * Complex.I) s)

/-- The upper box-counting dimension of the graph of `g + i h` over `s ⊆ ℝ` is at least the
maximum of the upper box-counting dimensions of the graphs of `g` and `h` over `s`. -/
theorem max_upperBoxDim_graphOn_le {s : Set ℝ} (g h : ℝ → ℝ) :
    max (Metric.upperBoxDim (Set.graphOn g s)) (Metric.upperBoxDim (Set.graphOn h s)) ≤
      Metric.upperBoxDim (Set.graphOn (fun x ↦ (g x : ℂ) + (h x : ℂ) * Complex.I) s) := by
  refine max_le ?_ ?_
  · simpa only [image_prod_re_graphOn] using
      LipschitzWith.upperBoxDim_image_le lipschitzWith_prod_re
        (Set.graphOn (fun x ↦ (g x : ℂ) + (h x : ℂ) * Complex.I) s)
  · simpa only [image_prod_im_graphOn] using
      LipschitzWith.upperBoxDim_image_le lipschitzWith_prod_im
        (Set.graphOn (fun x ↦ (g x : ℂ) + (h x : ℂ) * Complex.I) s)

/-- The lower box-counting dimension of the graph of `g + i h` over `s ⊆ ℝ` is at least the
maximum of the lower box-counting dimensions of the graphs of `g` and `h` over `s`. -/
theorem max_lowerBoxDim_graphOn_le {s : Set ℝ} (g h : ℝ → ℝ) :
    max (Metric.lowerBoxDim (Set.graphOn g s)) (Metric.lowerBoxDim (Set.graphOn h s)) ≤
      Metric.lowerBoxDim (Set.graphOn (fun x ↦ (g x : ℂ) + (h x : ℂ) * Complex.I) s) := by
  refine max_le ?_ ?_
  · simpa only [image_prod_re_graphOn] using
      LipschitzWith.lowerBoxDim_image_le lipschitzWith_prod_re
        (Set.graphOn (fun x ↦ (g x : ℂ) + (h x : ℂ) * Complex.I) s)
  · simpa only [image_prod_im_graphOn] using
      LipschitzWith.lowerBoxDim_image_le lipschitzWith_prod_im
        (Set.graphOn (fun x ↦ (g x : ℂ) + (h x : ℂ) * Complex.I) s)

/-- If `h` is `K`-Lipschitz on `s ⊆ ℝ`, then `(x, z) ↦ (x, z.re)` is `(1 + K, 1)`-bi-Lipschitz on
the graph of `g + i h` over `s`. -/
theorem biLipschitzOnWith_graphOn_re {s : Set ℝ} {K : ℝ≥0} (g : ℝ → ℝ) {h : ℝ → ℝ}
    (hh : LipschitzOnWith K h s) :
    BiLipschitzOnWith (1 + K) 1 (fun p : ℝ × ℂ ↦ (p.1, p.2.re))
      (Set.graphOn (fun x ↦ (g x : ℂ) + (h x : ℂ) * Complex.I) s) := by
  rw [biLipschitzOnWith_iff]
  refine ⟨antilipschitzOnWith_iff_le_mul_dist.mpr ?_, lipschitzWith_prod_re.lipschitzOnWith⟩
  rintro _ ⟨x₁, hx₁, rfl⟩ _ ⟨x₂, hx₂, rfl⟩
  have hh_dist : |h x₁ - h x₂| ≤ (K : ℝ) * |x₁ - x₂| := by
    simpa only [Real.dist_eq] using hh.dist_le_mul x₁ hx₁ x₂ hx₂
  have hc_norm :
      ‖((g x₁ : ℂ) + (h x₁ : ℂ) * Complex.I) - ((g x₂ : ℂ) + (h x₂ : ℂ) * Complex.I)‖ ≤
        |g x₁ - g x₂| + |h x₁ - h x₂| :=
    norm_complex_add_mul_I_sub_le (g x₁) (g x₂) (h x₁) (h x₂)
  rw [Prod.dist_eq, Prod.dist_eq]
  simp only [dist_eq_norm, Real.norm_eq_abs, add_re, ofReal_re, mul_re, I_re, mul_zero,
    ofReal_im, I_im, mul_one, sub_self, add_zero, NNReal.coe_add, NNReal.coe_one]
  set d := max |x₁ - x₂| |g x₁ - g x₂|
  have hx_le : |x₁ - x₂| ≤ d := le_max_left _ _
  have hg_le : |g x₁ - g x₂| ≤ d := le_max_right _ _
  have hd_nonneg : 0 ≤ d := (abs_nonneg _).trans hx_le
  have hK_nonneg : (0 : ℝ) ≤ K := K.coe_nonneg
  refine max_le (by nlinarith) ?_
  nlinarith

/-- If the imaginary part `h` is `K`-Lipschitz on `s ⊆ ℝ`, then the graph of `g + i h` over `s`
has the same Hausdorff dimension as the graph of `g` over `s`. -/
theorem dimH_graphOn_eq_of_lipschitzOnWith {s : Set ℝ} {K : ℝ≥0} (g : ℝ → ℝ) {h : ℝ → ℝ}
    (hh : LipschitzOnWith K h s) :
    dimH (Set.graphOn (fun x ↦ (g x : ℂ) + (h x : ℂ) * Complex.I) s) =
      dimH (Set.graphOn g s) := by
  simpa only [image_prod_re_graphOn] using
    (BiLipschitzOnWith.dimH_image (biLipschitzOnWith_graphOn_re g hh)).symm

/-- If the imaginary part `h` is `K`-Lipschitz on `s ⊆ ℝ`, then the graph of `g + i h` over `s`
has the same packing dimension as the graph of `g` over `s`. -/
theorem packingDim_graphOn_eq_of_lipschitzOnWith {s : Set ℝ} {K : ℝ≥0} (g : ℝ → ℝ) {h : ℝ → ℝ}
    (hh : LipschitzOnWith K h s) :
    Metric.packingDim (Set.graphOn (fun x ↦ (g x : ℂ) + (h x : ℂ) * Complex.I) s) =
      Metric.packingDim (Set.graphOn g s) := by
  simpa only [image_prod_re_graphOn] using
    (biLipschitzOnWith_graphOn_re g hh).packingDim_image.symm

/-- If the imaginary part `h` is `K`-Lipschitz on `s ⊆ ℝ`, then the graph of `g + i h` over `s`
has the same upper box-counting dimension as the graph of `g` over `s`. -/
theorem upperBoxDim_graphOn_eq_of_lipschitzOnWith {s : Set ℝ} {K : ℝ≥0} (g : ℝ → ℝ) {h : ℝ → ℝ}
    (hh : LipschitzOnWith K h s) :
    Metric.upperBoxDim (Set.graphOn (fun x ↦ (g x : ℂ) + (h x : ℂ) * Complex.I) s) =
      Metric.upperBoxDim (Set.graphOn g s) := by
  simpa only [image_prod_re_graphOn] using
    (biLipschitzOnWith_graphOn_re g hh).upperBoxDim_image.symm

/-- If the imaginary part `h` is `K`-Lipschitz on `s ⊆ ℝ`, then the graph of `g + i h` over `s`
has the same lower box-counting dimension as the graph of `g` over `s`. -/
theorem lowerBoxDim_graphOn_eq_of_lipschitzOnWith {s : Set ℝ} {K : ℝ≥0} (g : ℝ → ℝ) {h : ℝ → ℝ}
    (hh : LipschitzOnWith K h s) :
    Metric.lowerBoxDim (Set.graphOn (fun x ↦ (g x : ℂ) + (h x : ℂ) * Complex.I) s) =
      Metric.lowerBoxDim (Set.graphOn g s) := by
  simpa only [image_prod_re_graphOn] using
    (biLipschitzOnWith_graphOn_re g hh).lowerBoxDim_image.symm

/-- If `h` is `K`-Lipschitz on `s ⊆ ℝ`, then `(x, y) ↦ (x, y - h x)` is
`(1 + K, 1 + K)`-bi-Lipschitz on `Set.graphOn (g + h) s` and maps `Set.graphOn (g + h) s` onto
`Set.graphOn g s`. -/
theorem biLipschitzOnWith_graphOn_add_sub {s : Set ℝ} {K : ℝ≥0} (g : ℝ → ℝ) {h : ℝ → ℝ}
    (hh : LipschitzOnWith K h s) :
    BiLipschitzOnWith (1 + K) (1 + K) (fun p : ℝ × ℝ ↦ (p.1, p.2 - h p.1))
        (Set.graphOn (g + h) s) ∧
      (fun p : ℝ × ℝ ↦ (p.1, p.2 - h p.1)) '' Set.graphOn (g + h) s = Set.graphOn g s := by
  refine ⟨biLipschitzOnWith_iff_dist.mpr ?_, ?_⟩
  · rintro _ ⟨x₁, hx₁, rfl⟩ _ ⟨x₂, hx₂, rfl⟩
    have hh_dist : |h x₁ - h x₂| ≤ (K : ℝ) * |x₁ - x₂| := by
      simpa only [Real.dist_eq] using hh.dist_le_mul x₁ hx₁ x₂ hx₂
    simp only [Pi.add_apply, add_sub_cancel_right, Prod.dist_eq, Real.dist_eq, NNReal.coe_add,
      NNReal.coe_one]
    have hK_nonneg : (0 : ℝ) ≤ K := K.coe_nonneg
    have hsum_le : |(g x₁ + h x₁) - (g x₂ + h x₂)| ≤ |g x₁ - g x₂| + |h x₁ - h x₂| := by
      simpa [show (g x₁ + h x₁) - (g x₂ + h x₂) = (g x₁ - g x₂) + (h x₁ - h x₂) by ring] using
        abs_add_le (g x₁ - g x₂) (h x₁ - h x₂)
    have hdiff_le : |g x₁ - g x₂| ≤ |(g x₁ + h x₁) - (g x₂ + h x₂)| + |h x₁ - h x₂| := by
      simpa [show g x₁ - g x₂ = ((g x₁ + h x₁) - (g x₂ + h x₂)) - (h x₁ - h x₂) by ring] using
        abs_sub ((g x₁ + h x₁) - (g x₂ + h x₂)) (h x₁ - h x₂)
    constructor
    · set d₁ := max |x₁ - x₂| |g x₁ - g x₂|
      have hx_le : |x₁ - x₂| ≤ d₁ := le_max_left _ _
      have hg_le : |g x₁ - g x₂| ≤ d₁ := le_max_right _ _
      have hd₁_pos : 0 ≤ d₁ := (abs_nonneg _).trans hx_le
      exact max_le (by nlinarith) (by nlinarith)
    · set d₂ := max |x₁ - x₂| |(g x₁ + h x₁) - (g x₂ + h x₂)|
      have hx_le : |x₁ - x₂| ≤ d₂ := le_max_left _ _
      have hgh_le : |(g x₁ + h x₁) - (g x₂ + h x₂)| ≤ d₂ := le_max_right _ _
      have hd₂_pos : 0 ≤ d₂ := (abs_nonneg _).trans hx_le
      exact max_le (by nlinarith) (by nlinarith)
  · ext ⟨x, y⟩
    simp [Set.graphOn]

/-- If `h` is `K`-Lipschitz on `s ⊆ ℝ`, then `(x, (y, z)) ↦ (x, y)` is `(max 1 K, 1)`-bi-Lipschitz
on `Set.graphOn (fun x ↦ (g x, h x)) s` and maps it onto `Set.graphOn g s`. -/
theorem biLipschitzOnWith_graphOn_prod_fst {s : Set ℝ} {K : ℝ≥0} (g : ℝ → ℝ) {h : ℝ → ℝ}
    (hh : LipschitzOnWith K h s) :
    BiLipschitzOnWith (max 1 K) 1 (fun p : ℝ × (ℝ × ℝ) ↦ (p.1, p.2.1))
        (Set.graphOn (fun x ↦ (g x, h x)) s) ∧
      (fun p : ℝ × (ℝ × ℝ) ↦ (p.1, p.2.1)) '' Set.graphOn (fun x ↦ (g x, h x)) s =
        Set.graphOn g s := by
  have hlip : LipschitzWith 1 (fun p : ℝ × (ℝ × ℝ) ↦ (p.1, p.2.1)) := by
    refine LipschitzWith.of_dist_le_mul fun p q ↦ ?_
    rw [NNReal.coe_one, one_mul, Prod.dist_eq, Prod.dist_eq, Prod.dist_eq]
    exact max_le_max le_rfl (le_max_left _ _)
  refine ⟨biLipschitzOnWith_iff.mpr ⟨antilipschitzOnWith_iff_le_mul_dist.mpr ?_,
    hlip.lipschitzOnWith⟩, ?_⟩
  · rintro _ ⟨x₁, hx₁, rfl⟩ _ ⟨x₂, hx₂, rfl⟩
    have hh_dist : |h x₁ - h x₂| ≤ (K : ℝ) * |x₁ - x₂| := by
      simpa only [Real.dist_eq] using hh.dist_le_mul x₁ hx₁ x₂ hx₂
    rw [Prod.dist_eq, Prod.dist_eq, Prod.dist_eq]
    simp only [Real.dist_eq, NNReal.coe_max, NNReal.coe_one]
    set d := max |x₁ - x₂| |g x₁ - g x₂|
    have hx_le : |x₁ - x₂| ≤ d := le_max_left _ _
    have hg_le : |g x₁ - g x₂| ≤ d := le_max_right _ _
    have hd_pos : 0 ≤ d := (abs_nonneg _).trans hx_le
    have h1_le : (1 : ℝ) ≤ max (1 : ℝ) (K : ℝ) := le_max_left _ _
    have hK_le : (K : ℝ) ≤ max (1 : ℝ) (K : ℝ) := le_max_right _ _
    refine max_le (by nlinarith) (max_le (by nlinarith) ?_)
    calc
      |h x₁ - h x₂| ≤ (K : ℝ) * |x₁ - x₂| := hh_dist
      _ ≤ max (1 : ℝ) (K : ℝ) * d := mul_le_mul hK_le hx_le (abs_nonneg _) (by positivity)
  · ext ⟨x, y⟩
    simp [Set.graphOn]

/-- If `h` is `K`-Lipschitz on `s ⊆ ℝ`, then the graphs of `g + i h`, `g + h`, `(g, h)`, and `g`
over `s` all share the same Hausdorff, upper box-counting, packing, and lower box-counting
dimensions. -/
theorem dimensions_graphOn_eq_of_lipschitzOnWith {s : Set ℝ} {K : ℝ≥0} (g : ℝ → ℝ) {h : ℝ → ℝ}
    (hh : LipschitzOnWith K h s) :
    (dimH (Set.graphOn (fun x ↦ (g x : ℂ) + (h x : ℂ) * Complex.I) s) =
        dimH (Set.graphOn (g + h) s) ∧
      dimH (Set.graphOn (g + h) s) = dimH (Set.graphOn (fun x ↦ (g x, h x)) s) ∧
      dimH (Set.graphOn (fun x ↦ (g x, h x)) s) = dimH (Set.graphOn g s)) ∧
    (Metric.upperBoxDim (Set.graphOn (fun x ↦ (g x : ℂ) + (h x : ℂ) * Complex.I) s) =
        Metric.upperBoxDim (Set.graphOn (g + h) s) ∧
      Metric.upperBoxDim (Set.graphOn (g + h) s) =
        Metric.upperBoxDim (Set.graphOn (fun x ↦ (g x, h x)) s) ∧
      Metric.upperBoxDim (Set.graphOn (fun x ↦ (g x, h x)) s) =
        Metric.upperBoxDim (Set.graphOn g s)) ∧
    (Metric.packingDim (Set.graphOn (fun x ↦ (g x : ℂ) + (h x : ℂ) * Complex.I) s) =
        Metric.packingDim (Set.graphOn (g + h) s) ∧
      Metric.packingDim (Set.graphOn (g + h) s) =
        Metric.packingDim (Set.graphOn (fun x ↦ (g x, h x)) s) ∧
      Metric.packingDim (Set.graphOn (fun x ↦ (g x, h x)) s) =
        Metric.packingDim (Set.graphOn g s)) ∧
    (Metric.lowerBoxDim (Set.graphOn (fun x ↦ (g x : ℂ) + (h x : ℂ) * Complex.I) s) =
        Metric.lowerBoxDim (Set.graphOn (g + h) s) ∧
      Metric.lowerBoxDim (Set.graphOn (g + h) s) =
        Metric.lowerBoxDim (Set.graphOn (fun x ↦ (g x, h x)) s) ∧
      Metric.lowerBoxDim (Set.graphOn (fun x ↦ (g x, h x)) s) =
        Metric.lowerBoxDim (Set.graphOn g s)) := by
  obtain ⟨hbi_add, himg_add⟩ := biLipschitzOnWith_graphOn_add_sub g hh
  obtain ⟨hbi_prod, himg_prod⟩ := biLipschitzOnWith_graphOn_prod_fst g hh
  have hH_add : dimH (Set.graphOn (g + h) s) = dimH (Set.graphOn g s) := by
    rw [← himg_add, BiLipschitzOnWith.dimH_image hbi_add]
  have hH_prod : dimH (Set.graphOn (fun x ↦ (g x, h x)) s) = dimH (Set.graphOn g s) := by
    rw [← himg_prod, BiLipschitzOnWith.dimH_image hbi_prod]
  have hU_add :
      Metric.upperBoxDim (Set.graphOn (g + h) s) = Metric.upperBoxDim (Set.graphOn g s) := by
    rw [← himg_add, hbi_add.upperBoxDim_image]
  have hU_prod :
      Metric.upperBoxDim (Set.graphOn (fun x ↦ (g x, h x)) s) =
        Metric.upperBoxDim (Set.graphOn g s) := by
    rw [← himg_prod, hbi_prod.upperBoxDim_image]
  have hP_add :
      Metric.packingDim (Set.graphOn (g + h) s) = Metric.packingDim (Set.graphOn g s) := by
    rw [← himg_add, hbi_add.packingDim_image]
  have hP_prod :
      Metric.packingDim (Set.graphOn (fun x ↦ (g x, h x)) s) =
        Metric.packingDim (Set.graphOn g s) := by
    rw [← himg_prod, hbi_prod.packingDim_image]
  have hL_add :
      Metric.lowerBoxDim (Set.graphOn (g + h) s) = Metric.lowerBoxDim (Set.graphOn g s) := by
    rw [← himg_add, hbi_add.lowerBoxDim_image]
  have hL_prod :
      Metric.lowerBoxDim (Set.graphOn (fun x ↦ (g x, h x)) s) =
        Metric.lowerBoxDim (Set.graphOn g s) := by
    rw [← himg_prod, hbi_prod.lowerBoxDim_image]
  exact ⟨⟨(dimH_graphOn_eq_of_lipschitzOnWith g hh).trans hH_add.symm,
      hH_add.trans hH_prod.symm, hH_prod⟩,
    ⟨(upperBoxDim_graphOn_eq_of_lipschitzOnWith g hh).trans hU_add.symm,
      hU_add.trans hU_prod.symm, hU_prod⟩,
    ⟨(packingDim_graphOn_eq_of_lipschitzOnWith g hh).trans hP_add.symm,
      hP_add.trans hP_prod.symm, hP_prod⟩,
    ⟨(lowerBoxDim_graphOn_eq_of_lipschitzOnWith g hh).trans hL_add.symm,
      hL_add.trans hL_prod.symm, hL_prod⟩⟩

/-- Explicit witness on `[2, 3]` showing why Lipschitz continuity of `h` on `[0, 1]` alone does
not suffice on `[a, b]`: for `g = 0` and `h x = √(max (x - 2) 0)`, both `g` and `h` are continuous
on `[2, 3]` and `h` is `0`-Lipschitz on `[0, 1]`, yet `(x, y) ↦ (x, y - h x)` fails to be
bi-Lipschitz on `Set.graphOn (g + h) (Icc 2 3)` for any constants `K₁, K₂`. -/
theorem not_biLipschitzOnWith_graphOn_sub_of_lipschitzOnWith_Icc_zero_one :
    ∃ g h : ℝ → ℝ, ContinuousOn g (Icc 2 3) ∧ ContinuousOn h (Icc 2 3) ∧
      LipschitzOnWith 0 h (Icc 0 1) ∧
      ∀ K₁ K₂ : ℝ≥0,
        ¬ BiLipschitzOnWith K₁ K₂ (fun p : ℝ × ℝ ↦ (p.1, p.2 - h p.1))
            (Set.graphOn (g + h) (Icc 2 3)) := by
  let g : ℝ → ℝ := fun _ ↦ 0
  let h : ℝ → ℝ := fun x ↦ √(max (x - 2) 0)
  refine ⟨g, h, continuousOn_const, ?_, ?_, fun K₁ K₂ hbi ↦ ?_⟩
  · fun_prop
  · refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
    have hx0 : h x = 0 := by
      dsimp [h]
      rw [max_eq_right (by linarith [hx.2]), Real.sqrt_zero]
    have hy0 : h y = 0 := by
      dsimp [h]
      rw [max_eq_right (by linarith [hy.2]), Real.sqrt_zero]
    simp [hx0, hy0]
  · let ε : ℝ := ((K₁ : ℝ) + 2)⁻¹ ^ 2
    have hK2_pos : 0 < (K₁ : ℝ) + 2 := by positivity
    have hε_pos : 0 < ε := by positivity
    have hp₀ : ((2 : ℝ), (g + h) 2) ∈ Set.graphOn (g + h) (Icc 2 3) :=
      ⟨2, ⟨le_rfl, by norm_num⟩, rfl⟩
    have hp₁ : (2 + ε, (g + h) (2 + ε)) ∈ Set.graphOn (g + h) (Icc 2 3) := by
      have hε_le_one : ε ≤ 1 := by
        dsimp [ε]
        have hinv_le : ((K₁ : ℝ) + 2)⁻¹ ≤ 1 :=
          inv_le_one_of_one_le₀ (by linarith [K₁.coe_nonneg])
        nlinarith [inv_nonneg.mpr hK2_pos.le]
      exact ⟨2 + ε, ⟨by linarith, by linarith⟩, rfl⟩
    have hanti := (biLipschitzOnWith_iff_dist.mp hbi _ hp₁ _ hp₀).1
    have hh2 : h 2 = 0 := by
      dsimp [h]
      simp
    have hhε : h (2 + ε) = ((K₁ : ℝ) + 2)⁻¹ := by
      dsimp [h, ε]
      rw [add_sub_cancel_left, max_eq_left (by positivity),
        Real.sqrt_sq (inv_nonneg.mpr hK2_pos.le)]
    simp only [g, Pi.add_apply, zero_add, hh2, hhε, sub_self, Prod.dist_eq, Real.dist_eq,
      sub_zero, abs_zero] at hanti
    have habs_ε : |(2 + ε) - 2| = ε := by
      rw [add_sub_cancel_left, abs_of_pos hε_pos]
    have habs_inv : |((K₁ : ℝ) + 2)⁻¹| = ((K₁ : ℝ) + 2)⁻¹ :=
      abs_of_pos (inv_pos.mpr hK2_pos)
    rw [habs_ε, habs_inv, max_eq_left hε_pos.le] at hanti
    have hineq : ((K₁ : ℝ) + 2)⁻¹ ≤ (K₁ : ℝ) * ε := (le_max_right _ _).trans hanti
    have hmul := mul_le_mul_of_nonneg_right hineq (sq_nonneg ((K₁ : ℝ) + 2))
    dsimp [ε] at hmul
    field_simp [hK2_pos.ne'] at hmul
    linarith

/-- Splitting the complex coordinate into real and imaginary parts `(x, z) ↦ (x, (z.re, z.im))`
is globally `(2, 1)`-bi-Lipschitz from `ℝ × ℂ` to `ℝ × (ℝ × ℝ)`. -/
theorem biLipschitzWith_prod_re_im :
    BiLipschitzWith 2 1 (fun p : ℝ × ℂ ↦ (p.1, (p.2.re, p.2.im))) := by
  refine biLipschitzWith_iff_dist.mpr fun p q ↦ ?_
  rw [Prod.dist_eq, Prod.dist_eq, Prod.dist_eq]
  simp only [dist_eq_norm, Real.norm_eq_abs, NNReal.coe_ofNat, NNReal.coe_one, one_mul]
  have hre : |p.2.re - q.2.re| ≤ ‖p.2 - q.2‖ := by
    rw [← sub_re]
    exact abs_re_le_norm (p.2 - q.2)
  have him : |p.2.im - q.2.im| ≤ ‖p.2 - q.2‖ := by
    rw [← sub_im]
    exact abs_im_le_norm (p.2 - q.2)
  have hnorm_le : ‖p.2 - q.2‖ ≤ |p.2.re - q.2.re| + |p.2.im - q.2.im| := by
    have hpq : p.2 - q.2 = ((p.2.re : ℂ) + (p.2.im : ℂ) * Complex.I) -
        ((q.2.re : ℂ) + (q.2.im : ℂ) * Complex.I) := by
      rw [re_add_im, re_add_im]
    rw [hpq]
    exact norm_complex_add_mul_I_sub_le p.2.re q.2.re p.2.im q.2.im
  constructor
  · set m := max |p.1 - q.1| (max |p.2.re - q.2.re| |p.2.im - q.2.im|)
    have hm1 : |p.1 - q.1| ≤ m := le_max_left _ _
    have hm_re : |p.2.re - q.2.re| ≤ m := (le_max_left _ _).trans (le_max_right _ _)
    have hm_im : |p.2.im - q.2.im| ≤ m := (le_max_right _ _).trans (le_max_right _ _)
    have hm_pos : 0 ≤ m := (abs_nonneg _).trans hm1
    exact max_le (by linarith) (by linarith)
  · exact max_le_max le_rfl (max_le hre him)

private lemma image_prod_re_im_graphOn {s : Set ℝ} (g h : ℝ → ℝ) :
    (fun p : ℝ × ℂ ↦ (p.1, (p.2.re, p.2.im))) ''
        Set.graphOn (fun x ↦ (g x : ℂ) + (h x : ℂ) * Complex.I) s =
      Set.graphOn (fun x ↦ (g x, h x)) s := by
  ext ⟨x, y, z⟩
  simp [Set.graphOn]

/-- For any `s ⊆ ℝ` and `g, h : ℝ → ℝ`, the graph of `g + i h` over `s` has the same Hausdorff
dimension as the graph of `(g, h)` over `s`. -/
theorem dimH_graphOn_eq_prod {s : Set ℝ} (g h : ℝ → ℝ) :
    dimH (Set.graphOn (fun x ↦ (g x : ℂ) + (h x : ℂ) * Complex.I) s) =
      dimH (Set.graphOn (fun x ↦ (g x, h x)) s) := by
  simpa only [image_prod_re_im_graphOn] using
    (BiLipschitzWith.dimH_image biLipschitzWith_prod_re_im
      (Set.graphOn (fun x ↦ (g x : ℂ) + (h x : ℂ) * Complex.I) s)).symm

/-- For any `s ⊆ ℝ` and `g, h : ℝ → ℝ`, the graph of `g + i h` over `s` has the same upper
box-counting dimension as the graph of `(g, h)` over `s`. -/
theorem upperBoxDim_graphOn_eq_prod {s : Set ℝ} (g h : ℝ → ℝ) :
    Metric.upperBoxDim (Set.graphOn (fun x ↦ (g x : ℂ) + (h x : ℂ) * Complex.I) s) =
      Metric.upperBoxDim (Set.graphOn (fun x ↦ (g x, h x)) s) := by
  simpa only [image_prod_re_im_graphOn] using
    (biLipschitzWith_prod_re_im.biLipschitzOnWith.upperBoxDim_image
      (A := Set.graphOn (fun x ↦ (g x : ℂ) + (h x : ℂ) * Complex.I) s)).symm

/-- For any `s ⊆ ℝ` and `g, h : ℝ → ℝ`, the graph of `g + i h` over `s` has the same lower
box-counting dimension as the graph of `(g, h)` over `s`. -/
theorem lowerBoxDim_graphOn_eq_prod {s : Set ℝ} (g h : ℝ → ℝ) :
    Metric.lowerBoxDim (Set.graphOn (fun x ↦ (g x : ℂ) + (h x : ℂ) * Complex.I) s) =
      Metric.lowerBoxDim (Set.graphOn (fun x ↦ (g x, h x)) s) := by
  simpa only [image_prod_re_im_graphOn] using
    (biLipschitzWith_prod_re_im.biLipschitzOnWith.lowerBoxDim_image
      (A := Set.graphOn (fun x ↦ (g x : ℂ) + (h x : ℂ) * Complex.I) s)).symm

/-- For any `s ⊆ ℝ` and `g, h : ℝ → ℝ`, the graph of `g + i h` over `s` has the same packing
dimension as the graph of `(g, h)` over `s`. -/
theorem packingDim_graphOn_eq_prod {s : Set ℝ} (g h : ℝ → ℝ) :
    Metric.packingDim (Set.graphOn (fun x ↦ (g x : ℂ) + (h x : ℂ) * Complex.I) s) =
      Metric.packingDim (Set.graphOn (fun x ↦ (g x, h x)) s) := by
  simpa only [image_prod_re_im_graphOn] using
    (biLipschitzWith_prod_re_im.packingDim_image
      (Set.graphOn (fun x ↦ (g x : ℂ) + (h x : ℂ) * Complex.I) s)).symm

/-- If `g, h : ℝ → ℝ` are continuous on `[a, b]`, then `g + i h : ℝ → ℂ` and `(g, h) : ℝ → ℝ × ℝ`
are continuous on `[a, b]`, and their graphs over `[a, b]` have equal Hausdorff dimension. -/
theorem continuousOn_and_dimH_graphOn_eq_prod {a b : ℝ} {g h : ℝ → ℝ}
    (hg : ContinuousOn g (Icc a b)) (hh : ContinuousOn h (Icc a b)) :
    ContinuousOn (fun x ↦ (g x : ℂ) + (h x : ℂ) * Complex.I) (Icc a b) ∧
      ContinuousOn (fun x ↦ (g x, h x)) (Icc a b) ∧
      dimH (Set.graphOn (fun x ↦ (g x : ℂ) + (h x : ℂ) * Complex.I) (Icc a b)) =
        dimH (Set.graphOn (fun x ↦ (g x, h x)) (Icc a b)) :=
  ⟨(continuous_ofReal.comp_continuousOn hg).add
      ((continuous_ofReal.comp_continuousOn hh).mul continuousOn_const),
    hg.prodMk hh,
    dimH_graphOn_eq_prod g h⟩

end ComplexGraphDimensions

end Complex

end Papers.arxiv_2204_03622

end
