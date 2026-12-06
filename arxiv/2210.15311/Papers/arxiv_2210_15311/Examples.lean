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

public import Papers.arxiv_2210_15311.Defs
public import PaperLib.Topology.Separation.MysiorPlane
public import PaperLib.Topology.Order.SorgenfreyLine
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.Topology.Constructions

import Papers.arxiv_2210_15311.BasicProperties
import Papers.arxiv_2210_15311.BallsAndConstructions
import Papers.arxiv_2210_15311.Seminorms
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Topology.MetricSpace.Basic

/-!
# Examples of Round and Sleek Topological Spaces

This module formalizes Section 4 of Jitender Singh's *Round and sleek topological spaces*
(`arXiv:2210.15311`), covering five examples distinguishing roundness, sleekness, products,
non-$T_1$ spaces, cofinite spaces, and a Novak-type $T_3$ space on which every continuous
real-valued function is constant.

## Main declarations

- **Example 4.1 ($\mathbb{R}_{\ge 0}$)**:
  `nnreal_absDist_isRoundMap`, `isRoundSpace_nnreal`, `nnreal_absDist_not_isSleekMap`,
  `nnreal_absDist_zero_not_isMaxOn_one`, `nnreal_snd_isSleekMap`, `isSleekSpace_nnreal`,
  `nnreal_snd_not_isRoundMap`.
- **Example 4.2 ($\mathbb{R}_D \times \mathbb{R}_u$)**:
  `realDiscrete_not_isRoundSpace_not_isSleekSpace`, `real_dist_isRoundMap_and_isSleekMap`,
  `isRoundSpace_real`, `isSleekSpace_real`, `realDiscrete_prod_real_isSleekSpace`.
- **Example 4.3 ($\mathbb{R}_u$, $\mathbb{R}_K$, $\mathbb{R}_\ell$)**:
  `absSndReal`, `absSndRealK`, `absSndSorgenfrey`, `continuous_absSnd_real`,
  `continuous_absSnd_realK`, `continuous_absSnd_sorgenfrey`, `absSnd_isSleekMap_realK`,
  `absSnd_not_isRoundMap_realK`, `realK_absDiff_isRoundMap`,
  `realK_isRoundSpace_and_isSleekSpace`.
- **Example 4.4 (non-$T_1$ sleek space)**:
  `ex44Fn`, `ex44Top`, `Ex44Space`, `toEx44`, `continuous_ex44Fn_ex44Top`,
  `ex44Top_le_of_continuous`, `ex44Space_no_closed_singleton`, `ex44Space_not_t1Space`,
  `ex44Space_infinite_rat_of_isOpen`, `ex44Map`, `ex44Map_isSleekMap`, `isSleekSpace_ex44Space`,
  `ex44Map_not_isRoundMap`.
- **Example 4.5 (cofinite $\mathbb{R}$ and Novak-type $T_3$ space `MysiorSpiral`)**:
  `cofiniteReal_continuous_apply_const`, `cofiniteReal_not_isRoundSpace_not_isSleekSpace`,
  `not_isRoundSpace_not_isSleekSpace_of_t1_continuous_const`,
  `not_isRoundSpace_not_isSleekSpace_of_t3_continuous_const`,
  `indiscreteBool_regular_const_isRoundSpace`, `SpiralNonRoot`, `MysiorSpiral`, `spiralEmbed`,
  `instTopologicalSpaceMysiorSpiral`, `instT1SpaceMysiorSpiral`, `instRegularSpaceMysiorSpiral`,
  `instT3SpaceMysiorSpiral`, `mysiorSpiral_continuous_real_const`,
  `mysiorSpiral_not_isRoundSpace_not_isSleekSpace`,
  `exists_nontrivial_t3Space_continuous_real_const_not_round_not_sleek`.

## Source correspondence

- `main.tex`, Section 4 (lines 360–404):
  - Example 4.1 (lines 361–367): `nnreal_absDist_isRoundMap` through `nnreal_snd_not_isRoundMap`.
  - Example 4.2 (lines 368–370): `realDiscrete_not_isRoundSpace_not_isSleekSpace` through
    `realDiscrete_prod_real_isSleekSpace`.
  - Example 4.3 (lines 371–383): `absSndReal` through `realK_isRoundSpace_and_isSleekSpace`.
  - Example 4.4 (lines 384–399): `ex44Fn` through `ex44Map_not_isRoundMap`.
  - Example 4.5 (lines 400–404): `cofiniteReal_continuous_apply_const` through
    `exists_nontrivial_t3Space_continuous_real_const_not_round_not_sleek`.

## Formalization Notes

- Example 4.1 (line 364): the source states that $d(0, \cdot) : [0, 2) \to \mathbb{R}_0$ attains
  the maximum $d(0, 1) = 1$, whereas $d(0, \cdot)$ is unbounded above on $[0, 2)$
  (`nnreal_absDist_zero_not_isMaxOn_one`). Using $d(1, \cdot)$ on $[0, 2)$ attains maximum
  $d(1, 0) = 1$, confirming `nnreal_absDist_not_isSleekMap`. In line 366, the proof of sleekness
  for $(x, y) \mapsto y$ checks $z \in (y - \epsilon, y) \cap U$ ($z < y$) instead of
  $z \in (y, y + \epsilon) \cap U$ ($z > y$).
- Example 4.3 (lines 376–382): the source claims $f(a, b) = |b|$ is a round map for
  $\mathbb{R}_K$ by inferring $0 \notin U$ from $(-|y|, |y|) \cap U = \emptyset$. When $y = 0$
  and $U = (-1, 1)$, $(-|y|, |y|) = \emptyset$ and $0 \in U$, so $f(2, \cdot)$ attains minimum $0$
  at $0 \in U$ (`absSnd_not_isRoundMap_realK`). Nevertheless $\mathbb{R}_K$ is round (witnessed by
  $(a, b) \mapsto |a - b|$, `realK_absDiff_isRoundMap`) and sleek
  (`realK_isRoundSpace_and_isSleekSpace`).
-/

public section

open Set Topology
open scoped NNReal

namespace Papers.arxiv_2210_15311

/-! ### Example 4.1: Nonnegative reals `ℝ≥0` -/

/-- The Euclidean metric on `ℝ≥0` is a round map for `ℝ≥0`. -/
theorem nnreal_absDist_isRoundMap :
    IsRoundMap (fun p : ℝ≥0 × ℝ≥0 ↦ ⟨|(p.1 : ℝ) - (p.2 : ℝ)|, abs_nonneg _⟩) := by
  let d : ℝ≥0 × ℝ≥0 → ℝ≥0 := fun p ↦ ⟨|(p.1 : ℝ) - (p.2 : ℝ)|, abs_nonneg _⟩
  have hcont : Continuous d :=
    ((NNReal.continuous_coe.comp continuous_fst).sub
      (NNReal.continuous_coe.comp continuous_snd)).abs.subtype_mk _
  refine isRoundMap_iff'.mpr ⟨hcont, fun U hU x hx y hy ↦ ?_⟩
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hU y hy
  have hne : (x : ℝ) ≠ (y : ℝ) := fun heq ↦ hx (NNReal.coe_injective heq ▸ hy)
  have hdist_pos : 0 < |(x : ℝ) - (y : ℝ)| := abs_pos.mpr (sub_ne_zero.mpr hne)
  let t : ℝ := min (1 / 2) (δ / (2 * |(x : ℝ) - (y : ℝ)|))
  have ht_pos : 0 < t := lt_min (by norm_num) (div_pos hδ (mul_pos two_pos hdist_pos))
  have ht_le : t ≤ 1 / 2 := min_le_left _ _
  have hu_nonneg : 0 ≤ (1 - t) * (y : ℝ) + t * (x : ℝ) :=
    add_nonneg (mul_nonneg (by linarith) y.coe_nonneg) (mul_nonneg ht_pos.le x.coe_nonneg)
  let u : ℝ≥0 := ⟨(1 - t) * (y : ℝ) + t * (x : ℝ), hu_nonneg⟩
  have hu_coe : (u : ℝ) = (1 - t) * (y : ℝ) + t * (x : ℝ) := rfl
  have hu_ball : u ∈ Metric.ball y δ := by
    rw [Metric.mem_ball, NNReal.dist_eq, hu_coe]
    have hdiff : (1 - t) * (y : ℝ) + t * (x : ℝ) - (y : ℝ) = t * ((x : ℝ) - (y : ℝ)) := by ring
    rw [hdiff, abs_mul, abs_of_pos ht_pos]
    have ht_le2 : t ≤ δ / (2 * |(x : ℝ) - (y : ℝ)|) := min_le_right _ _
    have hmul :
        t * |(x : ℝ) - (y : ℝ)| ≤ (δ / (2 * |(x : ℝ) - (y : ℝ)|)) * |(x : ℝ) - (y : ℝ)| :=
      mul_le_mul_of_nonneg_right ht_le2 (abs_nonneg _)
    have hsimp : (δ / (2 * |(x : ℝ) - (y : ℝ)|)) * |(x : ℝ) - (y : ℝ)| = δ / 2 := by
      field_simp [hdist_pos.ne']
    linarith
  refine ⟨u, hball hu_ball, NNReal.coe_lt_coe.mp ?_⟩
  change |(x : ℝ) - (u : ℝ)| < |(x : ℝ) - (y : ℝ)|
  rw [hu_coe]
  have hdiff : (x : ℝ) - ((1 - t) * (y : ℝ) + t * (x : ℝ)) = (1 - t) * ((x : ℝ) - (y : ℝ)) := by
    ring
  rw [hdiff, abs_mul, abs_of_pos (by linarith)]
  exact mul_lt_of_lt_one_left hdist_pos (by linarith)

/-- `ℝ≥0` is a round topological space. -/
theorem isRoundSpace_nnreal : IsRoundSpace ℝ≥0 :=
  isRoundSpace_iff.mpr ⟨_, nnreal_absDist_isRoundMap⟩

/-- The Euclidean metric on `ℝ≥0` is not a sleek map for `ℝ≥0`, witnessed by `U = [0, 2)`,
`x = 1`, and `y = 0`. -/
theorem nnreal_absDist_not_isSleekMap :
    ¬ IsSleekMap (fun p : ℝ≥0 × ℝ≥0 ↦ ⟨|(p.1 : ℝ) - (p.2 : ℝ)|, abs_nonneg _⟩) := by
  intro hsleek
  let U : Set ℝ≥0 := {y : ℝ≥0 | (y : ℝ) < 2}
  have hU : IsOpen U := isOpen_Iio.preimage NNReal.continuous_coe
  have hx : (1 : ℝ≥0) ∈ U := by change ((1 : ℝ≥0) : ℝ) < 2; norm_num
  have hy : (0 : ℝ≥0) ∈ U := by change ((0 : ℝ≥0) : ℝ) < 2; norm_num
  obtain ⟨u, huU, hlt⟩ := hsleek.exists_gt hU hx hy
  have hlt' : |(1 : ℝ) - (0 : ℝ)| < |(1 : ℝ) - (u : ℝ)| := NNReal.coe_lt_coe.mpr hlt
  have hu2 : (u : ℝ) < 2 := huU
  have hu0 : (0 : ℝ) ≤ (u : ℝ) := u.coe_nonneg
  rw [sub_zero, abs_one, lt_abs] at hlt'
  rcases hlt' with h | h <;> linarith

/-- Counterexample to the source claim that `d(0, ·)` attains a maximum at `1` on
`[0, 2) ⊆ ℝ≥0`. -/
theorem nnreal_absDist_zero_not_isMaxOn_one :
    ¬ IsMaxOn (fun u : ℝ≥0 ↦ |(0 : ℝ) - (u : ℝ)|) {y : ℝ≥0 | (y : ℝ) < 2} 1 := by
  intro hmax
  let u : ℝ≥0 := ⟨3 / 2, by norm_num⟩
  have hu : u ∈ {y : ℝ≥0 | (y : ℝ) < 2} := by change (3 / 2 : ℝ) < 2; norm_num
  have hle : |(0 : ℝ) - (u : ℝ)| ≤ |(0 : ℝ) - ((1 : ℝ≥0) : ℝ)| := hmax hu
  have hu_coe : (u : ℝ) = 3 / 2 := rfl
  rw [hu_coe] at hle
  norm_num at hle

/-- The second projection `(x, y) ↦ y` is a sleek map for `ℝ≥0`. -/
theorem nnreal_snd_isSleekMap : IsSleekMap (fun p : ℝ≥0 × ℝ≥0 ↦ p.2) := by
  refine isSleekMap_iff'.mpr ⟨continuous_snd, fun U hU _ _ y hy ↦ ?_⟩
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hU y hy
  let u : ℝ≥0 := ⟨(y : ℝ) + δ / 2, add_nonneg y.coe_nonneg (half_pos hδ).le⟩
  have hu_coe : (u : ℝ) = (y : ℝ) + δ / 2 := rfl
  have hu_ball : u ∈ Metric.ball y δ := by
    rw [Metric.mem_ball, NNReal.dist_eq, hu_coe]
    have hdiff : (y : ℝ) + δ / 2 - (y : ℝ) = δ / 2 := by ring
    rw [hdiff, abs_of_pos (half_pos hδ)]
    linarith
  refine ⟨u, hball hu_ball, NNReal.coe_lt_coe.mp ?_⟩
  rw [hu_coe]
  linarith

/-- `ℝ≥0` is a sleek topological space. -/
theorem isSleekSpace_nnreal : IsSleekSpace ℝ≥0 :=
  isSleekSpace_iff.mpr ⟨_, nnreal_snd_isSleekMap⟩

/-- The second projection `(x, y) ↦ y` is not a round map for `ℝ≥0`, witnessed by `U = [0, 1)`,
`x = 2`, and `y = 0`. -/
theorem nnreal_snd_not_isRoundMap : ¬ IsRoundMap (fun p : ℝ≥0 × ℝ≥0 ↦ p.2) := by
  intro hround
  let U : Set ℝ≥0 := {y : ℝ≥0 | (y : ℝ) < 1}
  have hU : IsOpen U := isOpen_Iio.preimage NNReal.continuous_coe
  have hx : (2 : ℝ≥0) ∉ U := by change ¬ ((2 : ℝ≥0) : ℝ) < 1; norm_num
  have hy : (0 : ℝ≥0) ∈ U := by change ((0 : ℝ≥0) : ℝ) < 1; norm_num
  obtain ⟨u, _, hlt⟩ := hround.exists_lt hU hx hy
  exact not_lt_of_ge u.coe_nonneg (NNReal.coe_lt_coe.mp hlt)

/-! ### Example 4.2: Product of discrete `ℝ` and Euclidean `ℝ` -/

/-- The discrete real line `WithTopology ℝ ⊥` is neither round nor sleek. -/
theorem realDiscrete_not_isRoundSpace_not_isSleekSpace :
    ¬ IsRoundSpace (WithTopology ℝ ⊥) ∧ ¬ IsSleekSpace (WithTopology ℝ ⊥) := by
  have hnt : Nontrivial (WithTopology ℝ ⊥) :=
    ⟨⟨WithTopology.toTopology ⊥ 0, WithTopology.toTopology ⊥ 1,
      fun h ↦ zero_ne_one (congrArg WithTopology.ofTopology h)⟩⟩
  have hopen : IsOpen ({WithTopology.toTopology ⊥ (0 : ℝ)} : Set (WithTopology ℝ ⊥)) := by
    rw [WithTopology.isOpen_iff]
    trivial
  exact ⟨not_isRoundSpace_of_isOpen_singleton hopen, not_isSleekSpace_of_isOpen_singleton hopen⟩

/-- The Euclidean metric `(x, y) ↦ |x - y|` is both a round map and a sleek map for `ℝ`. -/
theorem real_dist_isRoundMap_and_isSleekMap :
    let d : ℝ × ℝ → ℝ≥0 := fun p ↦ ⟨|p.1 - p.2|, abs_nonneg _⟩
    IsRoundMap d ∧ IsSleekMap d := by
  dsimp only
  let p : Seminorm ℝ ℝ := normSeminorm ℝ ℝ
  have hp : Continuous p := continuous_norm
  have hsep : ∀ x : ℝ, p x = 0 → x = 0 := fun x hx ↦ norm_eq_zero.mp hx
  have heq : (fun xy : ℝ × ℝ ↦ (⟨|xy.1 - xy.2|, abs_nonneg _⟩ : ℝ≥0)) = seminormDiff p := by
    funext xy
    ext
    simp [seminormDiff_apply, p, Real.norm_eq_abs]
  rw [heq]
  exact ⟨isRoundMap_seminormDiff_of_eq_zero hp hsep, isSleekMap_seminormDiff_of_eq_zero hp hsep⟩

/-- Euclidean `ℝ` is a round topological space. -/
theorem isRoundSpace_real : IsRoundSpace ℝ :=
  isRoundSpace_iff.mpr ⟨_, real_dist_isRoundMap_and_isSleekMap.1⟩

/-- Euclidean `ℝ` is a sleek topological space. -/
theorem isSleekSpace_real : IsSleekSpace ℝ :=
  isSleekSpace_iff.mpr ⟨_, real_dist_isRoundMap_and_isSleekMap.2⟩

/-- The product space `WithTopology ℝ ⊥ × ℝ` is a sleek topological space. -/
theorem realDiscrete_prod_real_isSleekSpace : IsSleekSpace (WithTopology ℝ ⊥ × ℝ) := by
  let X : Fin 2 → Type
    | 0 => WithTopology ℝ ⊥
    | 1 => ℝ
  let _ : ∀ i, TopologicalSpace (X i)
    | 0 => inferInstanceAs (TopologicalSpace (WithTopology ℝ ⊥))
    | 1 => inferInstanceAs (TopologicalSpace ℝ)
  have hpi : IsSleekSpace (∀ i : Fin 2, X i) := isSleekSpace_pi (1 : Fin 2) isSleekSpace_real
  exact (Homeomorph.isSleekSpace_iff (_root_.Homeomorph.piFinTwo X)).mp hpi

/-! ### Example 4.3: Euclidean `ℝ`, Smirnov $K$-topology `ℝ_K`, and Sorgenfrey line `ℝ_ℓ` -/

/-- The map `(a, b) ↦ |b|` on `ℝ × ℝ`. -/
@[expose] noncomputable def absSndReal (p : ℝ × ℝ) : ℝ≥0 :=
  ⟨|p.2|, abs_nonneg _⟩

/-- Definitional unfolding of `absSndReal`. -/
lemma absSndReal_def :
    absSndReal = fun p : ℝ × ℝ ↦ (⟨|p.2|, abs_nonneg _⟩ : ℝ≥0) := rfl

/-- Evaluation formula for `absSndReal`. -/
@[simp, grind =]
lemma absSndReal_apply (p : ℝ × ℝ) :
    absSndReal p = ⟨|p.2|, abs_nonneg _⟩ := rfl

/-- The map `(a, b) ↦ |b|` on `WithTopology ℝ TopologicalSpace.realKTopology`. -/
@[expose] noncomputable def absSndRealK
    (p : WithTopology ℝ TopologicalSpace.realKTopology ×
      WithTopology ℝ TopologicalSpace.realKTopology) : ℝ≥0 :=
  ⟨|p.2.ofTopology|, abs_nonneg _⟩

/-- Definitional unfolding of `absSndRealK`. -/
lemma absSndRealK_def :
    absSndRealK =
      fun p : WithTopology ℝ TopologicalSpace.realKTopology ×
          WithTopology ℝ TopologicalSpace.realKTopology ↦
        (⟨|p.2.ofTopology|, abs_nonneg _⟩ : ℝ≥0) := rfl

/-- Evaluation formula for `absSndRealK`. -/
@[simp, grind =]
lemma absSndRealK_apply
    (p : WithTopology ℝ TopologicalSpace.realKTopology ×
      WithTopology ℝ TopologicalSpace.realKTopology) :
    absSndRealK p = ⟨|p.2.ofTopology|, abs_nonneg _⟩ := rfl

/-- The map `(a, b) ↦ |b|` on `TopologicalSpace.SorgenfreyLine`. -/
@[expose] noncomputable def absSndSorgenfrey
    (p : TopologicalSpace.SorgenfreyLine × TopologicalSpace.SorgenfreyLine) : ℝ≥0 :=
  ⟨|p.2.toReal|, abs_nonneg _⟩

/-- Definitional unfolding of `absSndSorgenfrey`. -/
lemma absSndSorgenfrey_def :
    absSndSorgenfrey =
      fun p : TopologicalSpace.SorgenfreyLine × TopologicalSpace.SorgenfreyLine ↦
        (⟨|p.2.toReal|, abs_nonneg _⟩ : ℝ≥0) := rfl

/-- Evaluation formula for `absSndSorgenfrey`. -/
@[simp, grind =]
lemma absSndSorgenfrey_apply
    (p : TopologicalSpace.SorgenfreyLine × TopologicalSpace.SorgenfreyLine) :
    absSndSorgenfrey p = ⟨|p.2.toReal|, abs_nonneg _⟩ := rfl

private lemma continuous_ofTopology_realK :
    Continuous (WithTopology.ofTopology (t := TopologicalSpace.realKTopology)) := by
  rw [continuous_def]
  intro U hU
  rw [WithTopology.isOpen_iff, TopologicalSpace.isOpen_realKTopology_iff]
  exact ⟨U, ∅, hU, isOpen_empty, by ext; simp⟩

private lemma not_mem_realKSeq_of_irrational {r : ℝ} (hr : Irrational r) :
    r ∉ TopologicalSpace.realKSeq := by
  rw [TopologicalSpace.mem_realKSeq]
  rintro ⟨n, rfl⟩
  have hrat : ((((n : ℚ) + 1)⁻¹ : ℚ) : ℝ) = ((n : ℝ) + 1)⁻¹ := by push_cast; rfl
  exact hr.ne_rat (((n : ℚ) + 1)⁻¹) hrat.symm

/-- `(a, b) ↦ |b|` is continuous on Euclidean `ℝ × ℝ`. -/
theorem continuous_absSnd_real : Continuous absSndReal :=
  (continuous_snd.abs).subtype_mk _

/-- `(a, b) ↦ |b|` is continuous on `ℝ_K × ℝ_K`. -/
theorem continuous_absSnd_realK : Continuous absSndRealK :=
  ((continuous_ofTopology_realK.comp continuous_snd).abs).subtype_mk _

/-- `(a, b) ↦ |b|` is continuous on `ℝ_ℓ × ℝ_ℓ`. -/
theorem continuous_absSnd_sorgenfrey : Continuous absSndSorgenfrey :=
  ((TopologicalSpace.SorgenfreyLine.continuous_toReal.comp continuous_snd).abs).subtype_mk _

/-- The map `(a, b) ↦ |b|` is a sleek map for Smirnov's $K$-topology `ℝ_K`. -/
theorem absSnd_isSleekMap_realK :
    IsSleekMap (fun p : WithTopology ℝ TopologicalSpace.realKTopology ×
      WithTopology ℝ TopologicalSpace.realKTopology ↦ ⟨|p.2.ofTopology|, abs_nonneg _⟩) := by
  refine isSleekMap_iff'.mpr ⟨continuous_absSnd_realK, fun U hU _ _ y hy ↦ ?_⟩
  rw [WithTopology.isOpen_iff, TopologicalSpace.isOpen_realKTopology_iff] at hU
  rcases hU with ⟨U₀, V₀, hU₀, hV₀, hU_eq⟩
  have hy_mem : y.ofTopology ∈ U₀ ∪ V₀ := by
    have hy_pre : y.ofTopology ∈
        WithTopology.toTopology TopologicalSpace.realKTopology ⁻¹' U := hy
    rw [hU_eq] at hy_pre
    exact hy_pre.imp_right And.left
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp (hU₀.union hV₀) y.ofTopology hy_mem
  have hmem_U : ∀ r ∈ Metric.ball y.ofTopology δ, Irrational r →
      WithTopology.toTopology TopologicalSpace.realKTopology r ∈ U := by
    intro r hr_ball hr_irr
    have hpre : r ∈ U₀ ∪ (V₀ \ TopologicalSpace.realKSeq) :=
      (hball hr_ball).imp_right fun hrV ↦ ⟨hrV, not_mem_realKSeq_of_irrational hr_irr⟩
    rw [← hU_eq] at hpre
    exact hpre
  by_cases hy0 : 0 ≤ y.ofTopology
  · obtain ⟨r, hr_irr, hyr, hrδ⟩ :=
      exists_irrational_btwn (by linarith : y.ofTopology < y.ofTopology + δ)
    have hr_ball : r ∈ Metric.ball y.ofTopology δ := by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (by linarith)]
      linarith
    refine ⟨WithTopology.toTopology TopologicalSpace.realKTopology r,
      hmem_U r hr_ball hr_irr, NNReal.coe_lt_coe.mp ?_⟩
    change |y.ofTopology| < |r|
    rw [abs_of_nonneg hy0, abs_of_pos (by linarith)]
    exact hyr
  · obtain ⟨r, hr_irr, hrδ, hry⟩ :=
      exists_irrational_btwn (by linarith : y.ofTopology - δ < y.ofTopology)
    have hr_ball : r ∈ Metric.ball y.ofTopology δ := by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (by linarith)]
      linarith
    refine ⟨WithTopology.toTopology TopologicalSpace.realKTopology r,
      hmem_U r hr_ball hr_irr, NNReal.coe_lt_coe.mp ?_⟩
    change |y.ofTopology| < |r|
    rw [abs_of_neg (not_le.mp hy0), abs_of_neg (by linarith)]
    linarith

/-- Counterexample refuting the claim that `(a, b) ↦ |b|` is a round map for `ℝ_K`:
on `U = (-1, 1)` with `x = 2 ∉ U` and `y = 0 ∈ U`, `|b|` attains minimum `0` at `y = 0`. -/
theorem absSnd_not_isRoundMap_realK :
    ¬ IsRoundMap (fun p : WithTopology ℝ TopologicalSpace.realKTopology ×
      WithTopology ℝ TopologicalSpace.realKTopology ↦ ⟨|p.2.ofTopology|, abs_nonneg _⟩) := by
  intro hround
  let U : Set (WithTopology ℝ TopologicalSpace.realKTopology) :=
    WithTopology.ofTopology ⁻¹' Set.Ioo (-1 : ℝ) 1
  have hU : IsOpen U := isOpen_Ioo.preimage continuous_ofTopology_realK
  let x : WithTopology ℝ TopologicalSpace.realKTopology :=
    WithTopology.toTopology TopologicalSpace.realKTopology 2
  let y : WithTopology ℝ TopologicalSpace.realKTopology :=
    WithTopology.toTopology TopologicalSpace.realKTopology 0
  have hx : x ∉ U := by
    simp only [U, Set.mem_preimage, Set.mem_Ioo, x]
    norm_num
  have hy : y ∈ U := by
    simp only [U, Set.mem_preimage, Set.mem_Ioo, y]
    norm_num
  obtain ⟨u, _, hlt⟩ := hround.exists_lt hU hx hy
  have hy0 : (⟨|y.ofTopology|, abs_nonneg _⟩ : ℝ≥0) = 0 := by
    ext
    simp [y]
  rw [hy0] at hlt
  exact not_lt_of_ge (abs_nonneg u.ofTopology) (NNReal.coe_lt_coe.mp hlt)

/-- The Euclidean difference map `(a, b) ↦ |a - b|` is a round map for `ℝ_K`. -/
theorem realK_absDiff_isRoundMap :
    IsRoundMap (fun p : WithTopology ℝ TopologicalSpace.realKTopology ×
      WithTopology ℝ TopologicalSpace.realKTopology ↦
      ⟨|p.1.ofTopology - p.2.ofTopology|, abs_nonneg _⟩) := by
  have hcont : Continuous (fun p : WithTopology ℝ TopologicalSpace.realKTopology ×
      WithTopology ℝ TopologicalSpace.realKTopology ↦
      (⟨|p.1.ofTopology - p.2.ofTopology|, abs_nonneg _⟩ : ℝ≥0)) :=
    ((continuous_ofTopology_realK.comp continuous_fst).sub
      (continuous_ofTopology_realK.comp continuous_snd)).abs.subtype_mk _
  refine isRoundMap_iff'.mpr ⟨hcont, fun U hU x hx y hy ↦ ?_⟩
  rw [WithTopology.isOpen_iff, TopologicalSpace.isOpen_realKTopology_iff] at hU
  rcases hU with ⟨U₀, V₀, hU₀, hV₀, hU_eq⟩
  have hy_mem : y.ofTopology ∈ U₀ ∪ V₀ := by
    have hy_pre : y.ofTopology ∈
        WithTopology.toTopology TopologicalSpace.realKTopology ⁻¹' U := hy
    rw [hU_eq] at hy_pre
    exact hy_pre.imp_right And.left
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp (hU₀.union hV₀) y.ofTopology hy_mem
  have hne : x.ofTopology ≠ y.ofTopology := fun heq ↦
    hx ((WithTopology.ofTopology_injective _ heq) ▸ hy)
  have hmem_U : ∀ r ∈ Metric.ball y.ofTopology δ, Irrational r →
      WithTopology.toTopology TopologicalSpace.realKTopology r ∈ U := by
    intro r hr_ball hr_irr
    have hpre : r ∈ U₀ ∪ (V₀ \ TopologicalSpace.realKSeq) :=
      (hball hr_ball).imp_right fun hrV ↦ ⟨hrV, not_mem_realKSeq_of_irrational hr_irr⟩
    rw [← hU_eq] at hpre
    exact hpre
  rcases lt_or_gt_of_ne hne with hxy | hyx
  · obtain ⟨r, hr_irr, har, hry⟩ :=
      exists_irrational_btwn (max_lt hxy (by linarith : y.ofTopology - δ < y.ofTopology))
    have hxr : x.ofTopology < r := (le_max_left _ _).trans_lt har
    have hr_ball : r ∈ Metric.ball y.ofTopology δ := by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (by linarith)]
      have h1 : y.ofTopology - δ < r := (le_max_right _ _).trans_lt har
      linarith
    refine ⟨WithTopology.toTopology TopologicalSpace.realKTopology r,
      hmem_U r hr_ball hr_irr, NNReal.coe_lt_coe.mp ?_⟩
    change |x.ofTopology - r| < |x.ofTopology - y.ofTopology|
    rw [abs_of_neg (by linarith), abs_of_neg (by linarith)]
    linarith
  · obtain ⟨r, hr_irr, hyr, hrb⟩ :=
      exists_irrational_btwn (lt_min hyx (by linarith : y.ofTopology < y.ofTopology + δ))
    have hrx : r < x.ofTopology := hrb.trans_le (min_le_left _ _)
    have hr_ball : r ∈ Metric.ball y.ofTopology δ := by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (by linarith)]
      have h1 : r < y.ofTopology + δ := hrb.trans_le (min_le_right _ _)
      linarith
    refine ⟨WithTopology.toTopology TopologicalSpace.realKTopology r,
      hmem_U r hr_ball hr_irr, NNReal.coe_lt_coe.mp ?_⟩
    change |x.ofTopology - r| < |x.ofTopology - y.ofTopology|
    rw [abs_of_pos (by linarith), abs_of_pos (by linarith)]
    linarith

/-- Smirnov's $K$-topology `ℝ_K` is both round and sleek. -/
theorem realK_isRoundSpace_and_isSleekSpace :
    IsRoundSpace (WithTopology ℝ TopologicalSpace.realKTopology) ∧
      IsSleekSpace (WithTopology ℝ TopologicalSpace.realKTopology) :=
  ⟨isRoundSpace_iff.mpr ⟨_, realK_absDiff_isRoundMap⟩,
    isSleekSpace_iff.mpr ⟨_, absSnd_isSleekMap_realK⟩⟩

/-! ### Example 4.4: Non-$T_1$ sleek space -/

/-- The auxiliary function `f(x, y) = |y|` for `y ∈ ℚ` and `0` for `y ∉ ℚ` on `ℝ`. -/
@[expose] noncomputable def ex44Fn (y : ℝ) : ℝ≥0 := by
  classical
  exact if y ∈ Set.range ((↑) : ℚ → ℝ) then ⟨|y|, abs_nonneg _⟩ else 0

/-- Definitional unfolding of `ex44Fn`. -/
lemma ex44Fn_def :
    ex44Fn = fun y : ℝ ↦
      by classical exact if y ∈ Set.range ((↑) : ℚ → ℝ) then ⟨|y|, abs_nonneg _⟩ else 0 := rfl

/-- Evaluation of `ex44Fn` at a rational number. -/
@[simp, grind =]
lemma ex44Fn_apply_rat (q : ℚ) : ex44Fn (q : ℝ) = ⟨|(q : ℝ)|, abs_nonneg _⟩ := by
  classical
  ext
  simp [ex44Fn]

/-- Evaluation of `ex44Fn` outside the rationals. -/
lemma ex44Fn_apply_not_rat {y : ℝ} (hy : y ∉ Set.range ((↑) : ℚ → ℝ)) :
    ex44Fn y = 0 := by
  classical
  simp [ex44Fn, hy]

/-- Evaluation of `ex44Fn` at an irrational number. -/
lemma ex44Fn_apply_irrational {y : ℝ} (hy : Irrational y) : ex44Fn y = 0 :=
  ex44Fn_apply_not_rat fun ⟨q, hq⟩ ↦ hy.ne_rat q hq.symm

private lemma ex44Fn_zero : ex44Fn 0 = 0 := by
  rw [← Rat.cast_zero, ex44Fn_apply_rat 0]
  ext
  change |((0 : ℚ) : ℝ)| = 0
  norm_num

/-- The coarsest topology on `ℝ` making `(x, y) ↦ ex44Fn y` continuous. -/
@[expose, instance_reducible]
noncomputable def ex44Top : TopologicalSpace ℝ :=
  TopologicalSpace.induced ex44Fn inferInstance

/-- Definitional unfolding of `ex44Top`. -/
lemma ex44Top_def : ex44Top = TopologicalSpace.induced ex44Fn inferInstance := rfl

/-- Open-set characterization for `ex44Top`. -/
lemma isOpen_ex44Top_iff {U : Set ℝ} :
    @IsOpen ℝ ex44Top U ↔ ∃ V : Set ℝ≥0, IsOpen V ∧ ex44Fn ⁻¹' V = U :=
  isOpen_induced_iff

/-- The real line equipped with `ex44Top`. -/
abbrev Ex44Space : Type :=
  WithTopology ℝ ex44Top

/-- Canonical embedding of `ℝ` into `Ex44Space`. -/
abbrev toEx44 (x : ℝ) : Ex44Space :=
  WithTopology.toTopology ex44Top x

/-- `ex44Top` makes `(x, y) ↦ ex44Fn y` continuous on `ℝ × ℝ`. -/
theorem continuous_ex44Fn_ex44Top :
    @Continuous (ℝ × ℝ) ℝ≥0 (@instTopologicalSpaceProd ℝ ℝ ex44Top ex44Top) inferInstance
      (fun p ↦ ex44Fn p.2) :=
  @continuous_def (ℝ × ℝ) ℝ≥0 (@instTopologicalSpaceProd ℝ ℝ ex44Top ex44Top)
      inferInstance _ |>.mpr fun V hV ↦ by
    have heq : (fun p : ℝ × ℝ ↦ ex44Fn p.2) ⁻¹' V = Set.univ ×ˢ (ex44Fn ⁻¹' V) := by
      ext ⟨_, _⟩
      simp
    rw [heq]
    exact @IsOpen.prod ℝ ℝ ex44Top ex44Top Set.univ (ex44Fn ⁻¹' V)
      (@isOpen_univ ℝ ex44Top) ⟨V, hV, rfl⟩

/-- `ex44Top` is the coarsest topology on `ℝ` making `(x, y) ↦ ex44Fn y` continuous on `ℝ × ℝ`:
every `ex44Top`-open set is open in any topology `t` making `(x, y) ↦ ex44Fn y` continuous. -/
theorem ex44Top_le_of_continuous {t : TopologicalSpace ℝ}
    (ht : @Continuous (ℝ × ℝ) ℝ≥0 (@instTopologicalSpaceProd ℝ ℝ t t) inferInstance
      (fun p ↦ ex44Fn p.2)) :
    t ≤ ex44Top := by
  let _ : TopologicalSpace ℝ := t
  have hcont_snd : Continuous (fun y : ℝ ↦ ex44Fn y) :=
    ht.comp ((continuous_const (y := (0 : ℝ))).prodMk continuous_id)
  exact continuous_iff_le_induced.mp hcont_snd

/-- No singleton in `Ex44Space` is closed. -/
theorem ex44Space_no_closed_singleton (x : Ex44Space) :
    ¬ IsClosed ({x} : Set Ex44Space) := by
  intro hclosed
  have hex : ∃ w : Ex44Space, w ≠ x ∧ ex44Fn w.ofTopology = ex44Fn x.ofTopology := by
    by_cases hy0 : x.ofTopology = 0
    · obtain ⟨r, hr_irr, -, -⟩ := exists_irrational_btwn zero_lt_one
      refine ⟨toEx44 r, fun h ↦ ?_, ?_⟩
      · have hr0 : r = 0 := by
          have := congrArg WithTopology.ofTopology h
          simpa [toEx44, hy0] using this
        exact hr_irr.ne_rat 0 (by simpa using hr0)
      · rw [WithTopology.ofTopology_toTopology, ex44Fn_apply_irrational hr_irr, hy0, ex44Fn_zero]
    · by_cases hrat : x.ofTopology ∈ Set.range ((↑) : ℚ → ℝ)
      · rcases hrat with ⟨q, hq⟩
        refine ⟨toEx44 ((-q : ℚ) : ℝ), fun h ↦ ?_, ?_⟩
        · have heq : ((-q : ℚ) : ℝ) = (q : ℝ) := by
            have := congrArg WithTopology.ofTopology h
            simpa [toEx44, hq] using this
          have hq0 : (q : ℝ) = 0 := by push_cast at heq; linarith
          exact hy0 (hq.symm.trans hq0)
        · rw [WithTopology.ofTopology_toTopology, ← hq, ex44Fn_apply_rat (-q), ex44Fn_apply_rat q]
          ext
          simp
      · refine ⟨toEx44 0, fun h ↦ ?_, ?_⟩
        · have h0 : (0 : ℝ) = x.ofTopology := by
            have := congrArg WithTopology.ofTopology h
            simpa [toEx44] using this
          exact hrat ⟨0, by simpa using h0⟩
        · rw [WithTopology.ofTopology_toTopology, ex44Fn_apply_not_rat hrat, ex44Fn_zero]
  obtain ⟨w, hwx, hfw⟩ := hex
  have hopen : IsOpen ({x}ᶜ : Set Ex44Space) := hclosed.isOpen_compl
  rw [WithTopology.isOpen_iff, isOpen_ex44Top_iff] at hopen
  rcases hopen with ⟨V, _, hV⟩
  have hw_pre : w.ofTopology ∈ WithTopology.toTopology ex44Top ⁻¹' ({x}ᶜ : Set Ex44Space) := by
    simp only [Set.mem_preimage, WithTopology.toTopology_ofTopology, Set.mem_compl_iff,
      Set.mem_singleton_iff]
    exact hwx
  rw [← hV] at hw_pre
  have hx_pre : x.ofTopology ∈ ex44Fn ⁻¹' V := by
    simpa [Set.mem_preimage, hfw] using hw_pre
  rw [hV] at hx_pre
  simp [WithTopology.toTopology_ofTopology] at hx_pre

/-- `Ex44Space` is not a $T_1$-space. -/
theorem ex44Space_not_t1Space : ¬ T1Space Ex44Space :=
  fun _ ↦ ex44Space_no_closed_singleton (toEx44 0) isClosed_singleton

private noncomputable def ex44RatSeq (a b : ℝ) (hab : a < b) :
    ℕ → {q : ℚ // a < (q : ℝ) ∧ (q : ℝ) < b}
  | 0 =>
      let h := exists_rat_btwn hab
      ⟨h.choose, h.choose_spec.1, h.choose_spec.2⟩
  | n + 1 =>
      let prev := ex44RatSeq a b hab n
      let h := exists_rat_btwn prev.2.2
      ⟨h.choose, prev.2.1.trans h.choose_spec.1, h.choose_spec.2⟩

private lemma ex44RatSeq_strictMono {a b : ℝ} (hab : a < b) :
    StrictMono (fun n ↦ (ex44RatSeq a b hab n).1) := by
  refine strictMono_nat_of_lt_succ fun n ↦ ?_
  exact Rat.cast_lt.mp (exists_rat_btwn (ex44RatSeq a b hab n).2.2).choose_spec.1

/-- Every nonempty open subset of `Ex44Space` contains infinitely many rational points. -/
theorem ex44Space_infinite_rat_of_isOpen (U : Set Ex44Space) (hU : IsOpen U) (hUne : U.Nonempty) :
    {x ∈ U | x.ofTopology ∈ Set.range ((↑) : ℚ → ℝ)}.Infinite := by
  rw [WithTopology.isOpen_iff, isOpen_ex44Top_iff] at hU
  rcases hU with ⟨V, hV, hVU⟩
  obtain ⟨x₀, hx₀⟩ := hUne
  have hr₀ : ex44Fn x₀.ofTopology ∈ V := by
    have : x₀.ofTopology ∈ ex44Fn ⁻¹' V := by
      rw [hVU]
      simpa [Set.mem_preimage, WithTopology.toTopology_ofTopology] using hx₀
    exact this
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hV (ex44Fn x₀.ofTopology) hr₀
  let r₀ : ℝ := (ex44Fn x₀.ofTopology : ℝ)
  have hr₀_nonneg : 0 ≤ r₀ := (ex44Fn x₀.ofTopology).coe_nonneg
  have hlt : r₀ < r₀ + δ := by linarith
  let emb : ℕ → Ex44Space := fun n ↦ toEx44 ((ex44RatSeq r₀ (r₀ + δ) hlt n).1 : ℝ)
  have hemb_inj : Function.Injective emb := by
    intro m n hmn
    have h1 : ((ex44RatSeq r₀ (r₀ + δ) hlt m).1 : ℝ) =
        ((ex44RatSeq r₀ (r₀ + δ) hlt n).1 : ℝ) := by
      simpa [emb, toEx44] using congrArg WithTopology.ofTopology hmn
    exact (ex44RatSeq_strictMono hlt).injective (Rat.cast_injective h1)
  refine (Set.infinite_range_of_injective hemb_inj).mono ?_
  rintro _ ⟨n, rfl⟩
  have hqn1 : r₀ < ((ex44RatSeq r₀ (r₀ + δ) hlt n).1 : ℝ) := (ex44RatSeq r₀ (r₀ + δ) hlt n).2.1
  have hqn2 : ((ex44RatSeq r₀ (r₀ + δ) hlt n).1 : ℝ) < r₀ + δ :=
    (ex44RatSeq r₀ (r₀ + δ) hlt n).2.2
  have hball_q :
      ex44Fn ((ex44RatSeq r₀ (r₀ + δ) hlt n).1 : ℝ) ∈ Metric.ball (ex44Fn x₀.ofTopology) δ := by
    rw [Metric.mem_ball, NNReal.dist_eq, ex44Fn_apply_rat]
    have hq_pos : 0 < ((ex44RatSeq r₀ (r₀ + δ) hlt n).1 : ℝ) := hr₀_nonneg.trans_lt hqn1
    change abs (|((ex44RatSeq r₀ (r₀ + δ) hlt n).1 : ℝ)| - r₀) < δ
    rw [abs_of_pos hq_pos, abs_of_pos (sub_pos.mpr hqn1)]
    linarith
  have hmemU : emb n ∈ U := by
    have : ((ex44RatSeq r₀ (r₀ + δ) hlt n).1 : ℝ) ∈ WithTopology.toTopology ex44Top ⁻¹' U := by
      rw [← hVU]
      exact hball hball_q
    exact this
  exact ⟨hmemU, ⟨(ex44RatSeq r₀ (r₀ + δ) hlt n).1, rfl⟩⟩

/-- The sleekness witness `(x, y) ↦ ex44Fn y` on `Ex44Space × Ex44Space`. -/
@[expose] noncomputable def ex44Map (p : Ex44Space × Ex44Space) : ℝ≥0 :=
  ex44Fn p.2.ofTopology

/-- Definitional unfolding of `ex44Map`. -/
lemma ex44Map_def :
    ex44Map = fun p : Ex44Space × Ex44Space ↦ ex44Fn p.2.ofTopology := rfl

/-- Evaluation formula for `ex44Map`. -/
@[simp, grind =]
lemma ex44Map_apply (p : Ex44Space × Ex44Space) :
    ex44Map p = ex44Fn p.2.ofTopology := rfl

/-- The map `ex44Map` is a sleek map for `Ex44Space`. -/
theorem ex44Map_isSleekMap : IsSleekMap ex44Map := by
  have hcont_ex44Fn : Continuous (fun z : Ex44Space ↦ ex44Fn z.ofTopology) := by
    let _ : TopologicalSpace ℝ := ex44Top
    exact continuous_induced_dom.comp (WithTopology.continuous_ofTopology (t := ex44Top))
  have hcont : Continuous ex44Map := hcont_ex44Fn.comp continuous_snd
  refine isSleekMap_iff'.mpr ⟨hcont, fun U hU x _ y hy ↦ ?_⟩
  rw [WithTopology.isOpen_iff, isOpen_ex44Top_iff] at hU
  rcases hU with ⟨V, hV, hVU⟩
  have hyV : ex44Fn y.ofTopology ∈ V := by
    have : y.ofTopology ∈ ex44Fn ⁻¹' V := by
      rw [hVU]
      simpa [Set.mem_preimage, WithTopology.toTopology_ofTopology] using hy
    exact this
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hV (ex44Fn y.ofTopology) hyV
  obtain ⟨q, hq1, hq2⟩ :=
    exists_rat_btwn (by linarith : (ex44Fn y.ofTopology : ℝ) < (ex44Fn y.ofTopology : ℝ) + δ)
  have hq_pos : 0 < (q : ℝ) := (ex44Fn y.ofTopology).coe_nonneg.trans_lt hq1
  have hq_ball : ex44Fn (q : ℝ) ∈ Metric.ball (ex44Fn y.ofTopology) δ := by
    rw [Metric.mem_ball, NNReal.dist_eq, ex44Fn_apply_rat]
    change abs (|(q : ℝ)| - (ex44Fn y.ofTopology : ℝ)) < δ
    rw [abs_of_pos hq_pos, abs_of_pos (sub_pos.mpr hq1)]
    linarith
  have huU : toEx44 (q : ℝ) ∈ U := by
    have : (q : ℝ) ∈ WithTopology.toTopology ex44Top ⁻¹' U := by
      rw [← hVU]
      exact hball hq_ball
    exact this
  refine ⟨toEx44 (q : ℝ), huU, NNReal.coe_lt_coe.mp ?_⟩
  rw [ex44Map_apply, ex44Map_apply, WithTopology.ofTopology_toTopology, ex44Fn_apply_rat]
  change (ex44Fn y.ofTopology : ℝ) < |(q : ℝ)|
  rw [abs_of_pos hq_pos]
  exact hq1

/-- `Ex44Space` is a sleek topological space. -/
theorem isSleekSpace_ex44Space : IsSleekSpace Ex44Space :=
  isSleekSpace_iff.mpr ⟨ex44Map, ex44Map_isSleekMap⟩

/-- The map `ex44Map` is not a round map for `Ex44Space`. -/
theorem ex44Map_not_isRoundMap : ¬ IsRoundMap ex44Map := by
  intro hround
  let U : Set Ex44Space := (fun z : Ex44Space ↦ ex44Fn z.ofTopology) ⁻¹' Set.Iio (1 : ℝ≥0)
  have hcont_ex44Fn : Continuous (fun z : Ex44Space ↦ ex44Fn z.ofTopology) := by
    let _ : TopologicalSpace ℝ := ex44Top
    exact continuous_induced_dom.comp (WithTopology.continuous_ofTopology (t := ex44Top))
  have hU : IsOpen U := isOpen_Iio.preimage hcont_ex44Fn
  have hx : toEx44 2 ∉ U := by
    simp only [U, Set.mem_preimage, Set.mem_Iio]
    rw [show (2 : ℝ) = ((2 : ℚ) : ℝ) by norm_num, ex44Fn_apply_rat 2]
    intro hlt
    have : |((2 : ℚ) : ℝ)| < 1 := NNReal.coe_lt_coe.mp hlt
    norm_num at this
  have hy : toEx44 (Real.sqrt 2) ∈ U := by
    simp only [U, Set.mem_preimage, Set.mem_Iio]
    rw [ex44Fn_apply_irrational irrational_sqrt_two]
    exact zero_lt_one
  obtain ⟨u, _, hlt⟩ := hround.exists_lt hU hx hy
  have hy0 : ex44Map (toEx44 2, toEx44 (Real.sqrt 2)) = 0 := by
    rw [ex44Map_apply, WithTopology.ofTopology_toTopology,
      ex44Fn_apply_irrational irrational_sqrt_two]
  rw [hy0] at hlt
  exact not_lt_of_ge (ex44Map (toEx44 2, u)).coe_nonneg (NNReal.coe_lt_coe.mp hlt)

/-! ### Example 4.5: Cofinite `ℝ` and Novak-type $T_3$ space `MysiorSpiral` -/

/-- Every continuous map `(CofiniteTopology ℝ) × (CofiniteTopology ℝ) → ℝ≥0` is constant in its
second coordinate. -/
theorem cofiniteReal_continuous_apply_const
    {f : CofiniteTopology ℝ × CofiniteTopology ℝ → ℝ≥0} (hf : Continuous f)
    (x y z : CofiniteTopology ℝ) : f (x, y) = f (x, z) := by
  by_contra hne
  obtain ⟨U, V, hU, hV, hyU, hzV, hdisj⟩ := t2_separation hne
  have hg : Continuous (fun w : CofiniteTopology ℝ ↦ f (x, w)) :=
    hf.comp (continuous_const.prodMk continuous_id)
  let A : Set (CofiniteTopology ℝ) := (fun w ↦ f (x, w)) ⁻¹' U
  let B : Set (CofiniteTopology ℝ) := (fun w ↦ f (x, w)) ⁻¹' V
  have hAc_fin : Aᶜ.Finite := (CofiniteTopology.isOpen_iff.mp (hU.preimage hg)) ⟨y, hyU⟩
  have hBc_fin : Bᶜ.Finite := (CofiniteTopology.isOpen_iff.mp (hV.preimage hg)) ⟨z, hzV⟩
  have hcompl_fin : (A ∩ B)ᶜ.Finite := by
    rw [Set.compl_inter]
    exact hAc_fin.union hBc_fin
  have hinf : (Set.univ : Set (CofiniteTopology ℝ)).Infinite :=
    Set.infinite_univ_iff.mpr (Infinite.of_injective CofiniteTopology.of.symm
      CofiniteTopology.of.symm.injective)
  obtain ⟨w, -, hw⟩ := (hinf.sdiff hcompl_fin).nonempty
  have hwAB : w ∈ A ∩ B := by simpa using hw
  exact Set.disjoint_left.mp hdisj hwAB.1 hwAB.2

/-- The cofinite topology on `ℝ` is neither round nor sleek. -/
theorem cofiniteReal_not_isRoundSpace_not_isSleekSpace :
    ¬ IsRoundSpace (CofiniteTopology ℝ) ∧ ¬ IsSleekSpace (CofiniteTopology ℝ) := by
  constructor
  · rintro ⟨f, hf⟩
    let x := CofiniteTopology.of (0 : ℝ)
    let y := CofiniteTopology.of (1 : ℝ)
    have hne : x ≠ y := fun h ↦ zero_ne_one (CofiniteTopology.of.injective h)
    obtain ⟨u, _, hlt⟩ := hf.exists_lt isOpen_compl_singleton (fun h ↦ h rfl) (fun h ↦ hne h.symm)
    rw [cofiniteReal_continuous_apply_const hf.continuous x u y] at hlt
    exact lt_irrefl _ hlt
  · rintro ⟨f, hf⟩
    let x := CofiniteTopology.of (0 : ℝ)
    obtain ⟨u, _, hlt⟩ := hf.exists_gt isOpen_univ (Set.mem_univ x) (Set.mem_univ x)
    rw [cofiniteReal_continuous_apply_const hf.continuous x x u] at hlt
    exact lt_irrefl _ hlt

/-- Any nontrivial $T_1$-space on which every continuous real-valued map is constant is neither
round nor sleek. -/
theorem not_isRoundSpace_not_isSleekSpace_of_t1_continuous_const
    {X : Type*} [TopologicalSpace X] [Nontrivial X] [T1Space X]
    (hconst : ∀ g : X → ℝ, Continuous g → ∀ x y : X, g x = g y) :
    ¬ IsRoundSpace X ∧ ¬ IsSleekSpace X := by
  constructor
  · rintro ⟨f, hf⟩
    obtain ⟨x, y, hxy⟩ := exists_pair_ne X
    obtain ⟨u, _, hlt⟩ := hf.exists_lt isOpen_compl_singleton (fun h ↦ h rfl) (fun h ↦ hxy h.symm)
    have hcont : Continuous (fun z : X ↦ (f (x, z) : ℝ)) :=
      NNReal.continuous_coe.comp (hf.continuous.comp (continuous_const.prodMk continuous_id))
    have heq : (f (x, u) : ℝ) = (f (x, y) : ℝ) := hconst _ hcont u y
    exact lt_irrefl _ ((NNReal.coe_lt_coe.mpr hlt).trans_eq heq.symm)
  · rintro ⟨f, hf⟩
    obtain ⟨x, _, _⟩ := exists_pair_ne X
    obtain ⟨u, _, hlt⟩ := hf.exists_gt isOpen_univ (Set.mem_univ x) (Set.mem_univ x)
    have hcont : Continuous (fun z : X ↦ (f (x, z) : ℝ)) :=
      NNReal.continuous_coe.comp (hf.continuous.comp (continuous_const.prodMk continuous_id))
    have heq : (f (x, x) : ℝ) = (f (x, u) : ℝ) := hconst _ hcont x u
    exact lt_irrefl _ (heq.symm ▸ NNReal.coe_lt_coe.mpr hlt)

/-- Any nontrivial $T_3$-space on which every continuous real-valued map is constant is neither
round nor sleek. -/
theorem not_isRoundSpace_not_isSleekSpace_of_t3_continuous_const
    {X : Type*} [TopologicalSpace X] [Nontrivial X] [T3Space X]
    (hconst : ∀ g : X → ℝ, Continuous g → ∀ x y : X, g x = g y) :
    ¬ IsRoundSpace X ∧ ¬ IsSleekSpace X :=
  not_isRoundSpace_not_isSleekSpace_of_t1_continuous_const hconst

/-- Without $T_1$, regularity plus constancy of all continuous real-valued maps does not preclude
roundness: the two-point indiscrete space `WithTopology Bool ⊤` is nontrivial, regular, has only
constant continuous real-valued functions, and is round. -/
theorem indiscreteBool_regular_const_isRoundSpace :
    Nontrivial (WithTopology Bool ⊤) ∧
      RegularSpace (WithTopology Bool ⊤) ∧
      (∀ g : WithTopology Bool ⊤ → ℝ, Continuous g → ∀ x y : WithTopology Bool ⊤, g x = g y) ∧
      IsRoundSpace (WithTopology Bool ⊤) := by
  have hnt : Nontrivial (WithTopology Bool ⊤) :=
    ⟨⟨WithTopology.toTopology ⊤ false, WithTopology.toTopology ⊤ true,
      fun h ↦ Bool.false_ne_true (congrArg WithTopology.ofTopology h)⟩⟩
  have hreg : RegularSpace (WithTopology Bool ⊤) := by
    refine RegularSpace.of_exists_mem_nhds_isClosed_subset fun _ O hO ↦ ?_
    obtain ⟨U, hUO, hUo, hxU⟩ := mem_nhds_iff.mp hO
    rcases (IndiscreteTopology.isOpen_iff U).mp hUo with rfl | rfl
    · exact False.elim hxU
    · exact ⟨Set.univ, Filter.univ_mem, isClosed_univ, hUO⟩
  have hconst : ∀ g : WithTopology Bool ⊤ → ℝ, Continuous g →
      ∀ x y : WithTopology Bool ⊤, g x = g y := fun g hg x y ↦ by
    by_contra hne
    obtain ⟨U, V, hU, hV, hxU, hyV, hdisj⟩ := t2_separation hne
    rcases (IndiscreteTopology.isOpen_iff _).mp (hU.preimage hg) with hU0 | hU1
    · have hx' : x ∈ g ⁻¹' U := hxU
      rw [hU0] at hx'
      exact hx'
    · rcases (IndiscreteTopology.isOpen_iff _).mp (hV.preimage hg) with hV0 | hV1
      · have hy' : y ∈ g ⁻¹' V := hyV
        rw [hV0] at hy'
        exact hy'
      · have hxV : x ∈ g ⁻¹' V := by rw [hV1]; trivial
        exact Set.disjoint_left.mp hdisj hxU hxV
  exact ⟨hnt, hreg, hconst, isRoundSpace_of_indiscreteTopology⟩

/-! #### Novak-type $T_3$ space `MysiorSpiral` -/

private abbrev MysiorSpace : Type :=
  WithTopology ((ℝ × ℝ) ⊕ Bool) TopologicalSpace.mysiorTopology

private abbrev mysiorA : MysiorSpace :=
  WithTopology.toTopology TopologicalSpace.mysiorTopology (Sum.inr false)

private abbrev mysiorB : MysiorSpace :=
  WithTopology.toTopology TopologicalSpace.mysiorTopology (Sum.inr true)

private lemma mysiorA_ne_mysiorB : mysiorA ≠ mysiorB := by
  intro h
  exact Bool.false_ne_true (Sum.inr.inj (congrArg WithTopology.ofTopology h))

/-- Index tree of copies of the two-ended Mysior plane attached along a common root `mysiorA` to
construct `MysiorSpiral`. -/
inductive SpiralNonRoot : Type
  | rootTrue : SpiralNonRoot
  | spur (parent : SpiralNonRoot)
      (m : {m : WithTopology ((ℝ × ℝ) ⊕ Bool) TopologicalSpace.mysiorTopology //
        m ≠ WithTopology.toTopology TopologicalSpace.mysiorTopology (Sum.inr false) ∧
          m ≠ WithTopology.toTopology TopologicalSpace.mysiorTopology (Sum.inr true)}) :
      SpiralNonRoot

/-- A Novak-type $T_3$ topological space with at least two points on which every continuous
real-valued function is constant. -/
@[expose] def MysiorSpiral : Type :=
  Option SpiralNonRoot

/-- Canonical embedding of the `x`-th copy of the two-ended Mysior plane into `MysiorSpiral`,
gluing every `mysiorA` to `none` and every `mysiorB` to `some x`. -/
def spiralEmbed (x : SpiralNonRoot)
    (m : WithTopology ((ℝ × ℝ) ⊕ Bool) TopologicalSpace.mysiorTopology) : MysiorSpiral :=
  match h : m.ofTopology with
  | Sum.inr false => (none : MysiorSpiral)
  | Sum.inr true => (some x : MysiorSpiral)
  | Sum.inl _ =>
      (some (SpiralNonRoot.spur x ⟨m,
        fun hA ↦ by
          have := congrArg WithTopology.ofTopology hA
          simp [h] at this,
        fun hB ↦ by
          have := congrArg WithTopology.ofTopology hB
          simp [h] at this⟩) : MysiorSpiral)

private lemma spiralEmbed_mysiorA (x : SpiralNonRoot) : spiralEmbed x mysiorA = none := rfl

private lemma spiralEmbed_mysiorB (x : SpiralNonRoot) : spiralEmbed x mysiorB = some x := rfl

private lemma spiralEmbed_of_ne {x : SpiralNonRoot} {m : MysiorSpace}
    (hA : m ≠ mysiorA) (hB : m ≠ mysiorB) :
    spiralEmbed x m = some (SpiralNonRoot.spur x ⟨m, hA, hB⟩) := by
  dsimp only [spiralEmbed]
  split
  · rename_i h
    exact False.elim (hA (WithTopology.ofTopology_injective _ h))
  · rename_i h
    exact False.elim (hB (WithTopology.ofTopology_injective _ h))
  · rfl

private lemma spiralEmbed_injective (x : SpiralNonRoot) :
    Function.Injective (spiralEmbed x) := by
  intro m₁ m₂ hm
  by_cases hA₁ : m₁ = mysiorA
  · subst hA₁
    rw [spiralEmbed_mysiorA] at hm
    by_cases hA₂ : m₂ = mysiorA
    · exact hA₂.symm
    · by_cases hB₂ : m₂ = mysiorB
      · subst hB₂; rw [spiralEmbed_mysiorB] at hm; cases hm
      · rw [spiralEmbed_of_ne hA₂ hB₂] at hm; cases hm
  · by_cases hB₁ : m₁ = mysiorB
    · subst hB₁
      rw [spiralEmbed_mysiorB] at hm
      by_cases hA₂ : m₂ = mysiorA
      · subst hA₂; rw [spiralEmbed_mysiorA] at hm; cases hm
      · by_cases hB₂ : m₂ = mysiorB
        · exact hB₂.symm
        · rw [spiralEmbed_of_ne hA₂ hB₂] at hm; cases hm
    · rw [spiralEmbed_of_ne hA₁ hB₁] at hm
      by_cases hA₂ : m₂ = mysiorA
      · subst hA₂; rw [spiralEmbed_mysiorA] at hm; cases hm
      · by_cases hB₂ : m₂ = mysiorB
        · subst hB₂; rw [spiralEmbed_mysiorB] at hm; cases hm
        · rw [spiralEmbed_of_ne hA₂ hB₂] at hm
          cases hm
          rfl

/-- Weak (colimit) topology on `MysiorSpiral` coinduced by all copies `spiralEmbed x`. -/
@[expose, instance_reducible]
def instTopologicalSpaceMysiorSpiral : TopologicalSpace MysiorSpiral :=
  ⨆ x : SpiralNonRoot, TopologicalSpace.coinduced (spiralEmbed x) inferInstance

attribute [instance] instTopologicalSpaceMysiorSpiral

/-- Open-set characterization for `MysiorSpiral`. -/
lemma isOpen_mysiorSpiral_iff {U : Set MysiorSpiral} :
    IsOpen U ↔ ∀ x : SpiralNonRoot, IsOpen (spiralEmbed x ⁻¹' U) :=
  isOpen_iSup_iff.trans (forall_congr' fun _ ↦ isOpen_coinduced)

/-- Closed-set characterization for `MysiorSpiral`. -/
lemma isClosed_mysiorSpiral_iff {F : Set MysiorSpiral} :
    IsClosed F ↔ ∀ x : SpiralNonRoot, IsClosed (spiralEmbed x ⁻¹' F) :=
  isClosed_iSup_iff.trans (forall_congr' fun _ ↦ isClosed_coinduced)

/-- Continuity characterization for maps out of `MysiorSpiral`. -/
lemma continuous_mysiorSpiral_iff {Z : Type*} [TopologicalSpace Z] {g : MysiorSpiral → Z} :
    Continuous g ↔ ∀ x : SpiralNonRoot, Continuous (g ∘ spiralEmbed x) :=
  continuous_iSup_dom.trans (forall_congr' fun _ ↦ continuous_coinduced_dom)

/-- `MysiorSpiral` has at least two distinct points. -/
instance instNontrivialMysiorSpiral : Nontrivial MysiorSpiral :=
  ⟨⟨none, some SpiralNonRoot.rootTrue, fun h ↦ by cases h⟩⟩

/-- `MysiorSpiral` is a $T_1$-space. -/
instance instT1SpaceMysiorSpiral : T1Space MysiorSpiral := by
  let _ : T3Space MysiorSpace := TopologicalSpace.t3Space_mysior
  refine ⟨fun z ↦ isClosed_mysiorSpiral_iff.mpr fun x ↦ ?_⟩
  by_cases hz : ∃ m : MysiorSpace, spiralEmbed x m = z
  · obtain ⟨m, rfl⟩ := hz
    have hpre : spiralEmbed x ⁻¹' {spiralEmbed x m} = {m} := by
      ext m'
      exact (spiralEmbed_injective x).eq_iff
    rw [hpre]
    exact isClosed_singleton
  · have hpre : spiralEmbed x ⁻¹' {z} = ∅ := by
      ext m
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
      exact fun hm ↦ hz ⟨m, hm⟩
    rw [hpre]
    exact isClosed_empty

private structure RegularStepResult (W : Set MysiorSpace) (bAV bAF bBV bBF : Bool)
    (opt : Option MysiorSpace) where
  V : Set MysiorSpace
  F : Set MysiorSpace
  isOpen_V : IsOpen V
  isClosed_F : IsClosed F
  V_sub_F : V ⊆ F
  F_sub_W : F ⊆ W
  mem_A_V : mysiorA ∈ V ↔ bAV = true
  mem_A_F : mysiorA ∈ F ↔ bAF = true
  mem_B_V : mysiorB ∈ V ↔ bBV = true
  mem_B_F : mysiorB ∈ F ↔ bBF = true
  mem_opt_V : ∀ m, opt = some m → m ∈ V

private noncomputable def mysiorSepPair {W : Set MysiorSpace} (hW : IsOpen W)
    {C : Set MysiorSpace} (hC : IsClosed C) {p : MysiorSpace} (hpW : p ∈ W) (hpC : p ∉ C) :
    {pair : Set MysiorSpace × Set MysiorSpace //
      IsOpen pair.1 ∧ IsClosed pair.2 ∧ p ∈ pair.1 ∧ pair.1 ⊆ pair.2 ∧ pair.2 ⊆ W \ C} := by
  classical
  let _ : T3Space MysiorSpace := TopologicalSpace.t3Space_mysior
  have hmem : W \ C ∈ 𝓝 p := (hW.sdiff hC).mem_nhds ⟨hpW, hpC⟩
  have hex : ∃ K ∈ 𝓝 p, IsClosed K ∧ K ⊆ W \ C := exists_mem_nhds_isClosed_subset hmem
  let K : Set MysiorSpace := hex.choose
  have hK : K ∈ 𝓝 p ∧ IsClosed K ∧ K ⊆ W \ C := hex.choose_spec
  exact ⟨(interior K, K), isOpen_interior, hK.2.1, mem_interior_iff_mem_nhds.mpr hK.1,
    interior_subset, hK.2.2⟩

private noncomputable def mysiorOptPair (W : Set MysiorSpace) (hW : IsOpen W) :
    ∀ opt : Option MysiorSpace,
      (∀ m, opt = some m → m ≠ mysiorA ∧ m ≠ mysiorB ∧ m ∈ W) →
      {pair : Set MysiorSpace × Set MysiorSpace //
        IsOpen pair.1 ∧ IsClosed pair.2 ∧ pair.1 ⊆ pair.2 ∧
          pair.2 ⊆ W \ ({mysiorA, mysiorB} : Set MysiorSpace) ∧
          (∀ m, opt = some m → m ∈ pair.1)}
  | none, _ =>
      ⟨(∅, ∅), isOpen_empty, isClosed_empty, Subset.rfl, Set.empty_subset _,
        fun _ h ↦ by cases h⟩
  | some m, hm =>
      let _ : T3Space MysiorSpace := TopologicalSpace.t3Space_mysior
      let hC : IsClosed ({mysiorA, mysiorB} : Set MysiorSpace) :=
        isClosed_singleton.union isClosed_singleton
      let h := hm m rfl
      let sp := mysiorSepPair hW hC h.2.2 (by simp [h.1, h.2.1])
      ⟨sp.1, sp.2.1, sp.2.2.1, sp.2.2.2.2.1, sp.2.2.2.2.2, fun m' hm' ↦ by
        cases hm'
        exact sp.2.2.2.1⟩

private noncomputable def mkLocalStep (W : Set MysiorSpace) (hW : IsOpen W)
    (bAV bAF bBV bBF : Bool) (hA_le : bAV = true → bAF = true) (hA_W : bAF = true → mysiorA ∈ W)
    (hB_le : bBV = true → bBF = true) (hB_W : bBF = true → mysiorB ∈ W)
    (opt : Option MysiorSpace)
    (hopt : ∀ m, opt = some m → m ≠ mysiorA ∧ m ≠ mysiorB ∧ m ∈ W) :
    RegularStepResult W bAV bAF bBV bBF opt := by
  classical
  let _ : T3Space MysiorSpace := TopologicalSpace.t3Space_mysior
  let optPair := mysiorOptPair W hW opt hopt
  let aPair : {pair : Set MysiorSpace × Set MysiorSpace //
      IsOpen pair.1 ∧ IsClosed pair.2 ∧ pair.1 ⊆ pair.2 ∧ pair.2 ⊆ W ∧
        mysiorB ∉ pair.2 ∧ (mysiorA ∈ pair.1 ↔ bAV = true) ∧ (mysiorA ∈ pair.2 ↔ bAF = true)} :=
    if hAV : bAV = true then
      let hAF := hA_le hAV
      let sp := mysiorSepPair hW isClosed_singleton (hA_W hAF) mysiorA_ne_mysiorB
      ⟨sp.1, sp.2.1, sp.2.2.1, sp.2.2.2.2.1, sp.2.2.2.2.2.trans Set.sdiff_subset,
        fun hmem ↦ (sp.2.2.2.2.2 hmem).2 rfl,
        ⟨fun _ ↦ hAV, fun _ ↦ sp.2.2.2.1⟩,
        ⟨fun _ ↦ hAF, fun _ ↦ sp.2.2.2.2.1 sp.2.2.2.1⟩⟩
    else if hAF : bAF = true then
      ⟨(∅, {mysiorA}), isOpen_empty, isClosed_singleton, Set.empty_subset _,
        Set.singleton_subset_iff.mpr (hA_W hAF),
        fun hmem ↦ mysiorA_ne_mysiorB.symm (Set.mem_singleton_iff.mp hmem),
        ⟨fun h ↦ False.elim h, fun h ↦ absurd h hAV⟩,
        ⟨fun _ ↦ hAF, fun _ ↦ Set.mem_singleton mysiorA⟩⟩
    else
      ⟨(∅, ∅), isOpen_empty, isClosed_empty, Subset.rfl, Set.empty_subset _,
        Set.notMem_empty _,
        ⟨fun h ↦ False.elim h, fun h ↦ absurd h hAV⟩,
        ⟨fun h ↦ False.elim h, fun h ↦ absurd h hAF⟩⟩
  let bPair : {pair : Set MysiorSpace × Set MysiorSpace //
      IsOpen pair.1 ∧ IsClosed pair.2 ∧ pair.1 ⊆ pair.2 ∧ pair.2 ⊆ W ∧
        mysiorA ∉ pair.2 ∧ (mysiorB ∈ pair.1 ↔ bBV = true) ∧ (mysiorB ∈ pair.2 ↔ bBF = true)} :=
    if hBV : bBV = true then
      let hBF := hB_le hBV
      let sp := mysiorSepPair hW isClosed_singleton (hB_W hBF) mysiorA_ne_mysiorB.symm
      ⟨sp.1, sp.2.1, sp.2.2.1, sp.2.2.2.2.1, sp.2.2.2.2.2.trans Set.sdiff_subset,
        fun hmem ↦ (sp.2.2.2.2.2 hmem).2 rfl,
        ⟨fun _ ↦ hBV, fun _ ↦ sp.2.2.2.1⟩,
        ⟨fun _ ↦ hBF, fun _ ↦ sp.2.2.2.2.1 sp.2.2.2.1⟩⟩
    else if hBF : bBF = true then
      ⟨(∅, {mysiorB}), isOpen_empty, isClosed_singleton, Set.empty_subset _,
        Set.singleton_subset_iff.mpr (hB_W hBF),
        fun hmem ↦ mysiorA_ne_mysiorB (Set.mem_singleton_iff.mp hmem),
        ⟨fun h ↦ False.elim h, fun h ↦ absurd h hBV⟩,
        ⟨fun _ ↦ hBF, fun _ ↦ Set.mem_singleton mysiorB⟩⟩
    else
      ⟨(∅, ∅), isOpen_empty, isClosed_empty, Subset.rfl, Set.empty_subset _,
        Set.notMem_empty _,
        ⟨fun h ↦ False.elim h, fun h ↦ absurd h hBV⟩,
        ⟨fun h ↦ False.elim h, fun h ↦ absurd h hBF⟩⟩
  let V : Set MysiorSpace := optPair.1.1 ∪ aPair.1.1 ∪ bPair.1.1
  let F : Set MysiorSpace := optPair.1.2 ∪ aPair.1.2 ∪ bPair.1.2
  have hA_not_opt : mysiorA ∉ optPair.1.2 := fun h ↦ (optPair.2.2.2.2.1 h).2 (by simp)
  have hB_not_opt : mysiorB ∉ optPair.1.2 := fun h ↦ (optPair.2.2.2.2.1 h).2 (by simp)
  refine ⟨V, F, (optPair.2.1.union aPair.2.1).union bPair.2.1,
    (optPair.2.2.1.union aPair.2.2.1).union bPair.2.2.1, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro z ((hz | hz) | hz)
    · exact Or.inl (Or.inl (optPair.2.2.2.1 hz))
    · exact Or.inl (Or.inr (aPair.2.2.2.1 hz))
    · exact Or.inr (bPair.2.2.2.1 hz)
  · rintro z ((hz | hz) | hz)
    · exact (optPair.2.2.2.2.1 hz).1
    · exact aPair.2.2.2.2.1 hz
    · exact bPair.2.2.2.2.1 hz
  · refine ⟨?_, fun h ↦ Or.inl (Or.inr (aPair.2.2.2.2.2.2.1.mpr h))⟩
    rintro ((h | h) | h)
    · exact False.elim (hA_not_opt (optPair.2.2.2.1 h))
    · exact aPair.2.2.2.2.2.2.1.mp h
    · exact False.elim (bPair.2.2.2.2.2.1 (bPair.2.2.2.1 h))
  · refine ⟨?_, fun h ↦ Or.inl (Or.inr (aPair.2.2.2.2.2.2.2.mpr h))⟩
    rintro ((h | h) | h)
    · exact False.elim (hA_not_opt h)
    · exact aPair.2.2.2.2.2.2.2.mp h
    · exact False.elim (bPair.2.2.2.2.2.1 h)
  · refine ⟨?_, fun h ↦ Or.inr (bPair.2.2.2.2.2.2.1.mpr h)⟩
    rintro ((h | h) | h)
    · exact False.elim (hB_not_opt (optPair.2.2.2.1 h))
    · exact False.elim (aPair.2.2.2.2.2.1 (aPair.2.2.2.1 h))
    · exact bPair.2.2.2.2.2.2.1.mp h
  · refine ⟨?_, fun h ↦ Or.inr (bPair.2.2.2.2.2.2.2.mpr h)⟩
    rintro ((h | h) | h)
    · exact False.elim (hB_not_opt h)
    · exact False.elim (aPair.2.2.2.2.2.1 h)
    · exact bPair.2.2.2.2.2.2.2.mp h
  · intro m hm
    exact Or.inl (Or.inl (optPair.2.2.2.2.2 m hm))

private noncomputable def memBool (m : MysiorSpace) (S : Set MysiorSpace) : Bool := by
  classical
  exact decide (m ∈ S)

private lemma memBool_eq_true {m : MysiorSpace} {S : Set MysiorSpace} :
    memBool m S = true ↔ m ∈ S := by
  classical
  simp [memBool]

private def isRootBool : MysiorSpiral → Bool
  | none => true
  | some _ => false

private lemma isRootBool_eq_true {q : MysiorSpiral} :
    isRootBool q = true ↔ q = none := by
  cases q <;> constructor <;> intro h <;> first | rfl | cases h

private def isRootTrueBool : MysiorSpiral → Bool
  | some .rootTrue => true
  | _ => false

private lemma isRootTrueBool_eq_true {q : MysiorSpiral} :
    isRootTrueBool q = true ↔ q = some .rootTrue := by
  cases q with
  | none => constructor <;> intro h <;> cases h
  | some x => cases x <;> constructor <;> intro h <;> first | rfl | cases h

private noncomputable def spiralOpt (q : MysiorSpiral) (x : SpiralNonRoot) :
    Option MysiorSpace :=
  match q with
  | some (.spur p m) => by classical exact if p = x then some m.1 else none
  | _ => none

private lemma spiralOpt_spec {q : MysiorSpiral} {O : Set MysiorSpiral} (hq : q ∈ O)
    {x : SpiralNonRoot} (m : MysiorSpace) (hm : spiralOpt q x = some m) :
    m ≠ mysiorA ∧ m ≠ mysiorB ∧ m ∈ spiralEmbed x ⁻¹' O := by
  classical
  rcases q with _ | (_ | ⟨p, m₀⟩)
  · cases hm
  · cases hm
  · dsimp only [spiralOpt] at hm
    split_ifs at hm with hp
    subst hp
    cases hm
    refine ⟨m₀.2.1, m₀.2.2, ?_⟩
    rw [Set.mem_preimage, spiralEmbed_of_ne m₀.2.1 m₀.2.2]
    exact hq

private noncomputable def buildSpiralStep (q : MysiorSpiral) (O : Set MysiorSpiral) (hO : IsOpen O)
    (hq : q ∈ O) :
    ∀ x : SpiralNonRoot,
      {r : (bBV : Bool) × (bBF : Bool) ×
        RegularStepResult (spiralEmbed x ⁻¹' O) (isRootBool q) (isRootBool q) bBV bBF
          (spiralOpt q x) //
        (x = .rootTrue → r.1 = isRootTrueBool q ∧ r.2.1 = isRootTrueBool q)}
  | .rootTrue =>
      let hW : IsOpen (spiralEmbed .rootTrue ⁻¹' O) := isOpen_mysiorSpiral_iff.mp hO .rootTrue
      let bB : Bool := isRootTrueBool q
      let res := mkLocalStep (spiralEmbed .rootTrue ⁻¹' O) hW (isRootBool q) (isRootBool q) bB bB
        id (fun hA ↦ by
          have hqnone : q = none := isRootBool_eq_true.mp hA
          rw [Set.mem_preimage, spiralEmbed_mysiorA, ← hqnone]
          exact hq)
        id (fun hB ↦ by
          have hqroot : q = some .rootTrue := isRootTrueBool_eq_true.mp hB
          rw [Set.mem_preimage, spiralEmbed_mysiorB, ← hqroot]
          exact hq)
        (spiralOpt q .rootTrue) (spiralOpt_spec hq)
      ⟨⟨bB, bB, res⟩, fun _ ↦ ⟨rfl, rfl⟩⟩
  | .spur parent m =>
      let prev := buildSpiralStep q O hO hq parent
      let hW : IsOpen (spiralEmbed (.spur parent m) ⁻¹' O) :=
        isOpen_mysiorSpiral_iff.mp hO (.spur parent m)
      let bBV : Bool := memBool m.1 prev.1.2.2.V
      let bBF : Bool := memBool m.1 prev.1.2.2.F
      let res := mkLocalStep (spiralEmbed (.spur parent m) ⁻¹' O) hW
        (isRootBool q) (isRootBool q) bBV bBF
        id (fun hA ↦ by
          have hqnone : q = none := isRootBool_eq_true.mp hA
          rw [Set.mem_preimage, spiralEmbed_mysiorA, ← hqnone]
          exact hq)
        (fun h ↦ memBool_eq_true.mpr (prev.1.2.2.V_sub_F (memBool_eq_true.mp h)))
        (fun h ↦ by
          have hmF : m.1 ∈ prev.1.2.2.F := memBool_eq_true.mp h
          have hmO : m.1 ∈ spiralEmbed parent ⁻¹' O := prev.1.2.2.F_sub_W hmF
          rw [Set.mem_preimage, spiralEmbed_of_ne m.2.1 m.2.2] at hmO
          rw [Set.mem_preimage, spiralEmbed_mysiorB]
          exact hmO)
        (spiralOpt q (.spur parent m)) (spiralOpt_spec hq)
      ⟨⟨bBV, bBF, res⟩, fun h ↦ by cases h⟩

/-- `MysiorSpiral` is a regular topological space. -/
instance instRegularSpaceMysiorSpiral : RegularSpace MysiorSpiral := by
  refine RegularSpace.of_exists_mem_nhds_isClosed_subset fun q O hO ↦ ?_
  obtain ⟨O₀, hO₀O, hO₀_open, hqO₀⟩ := mem_nhds_iff.mp hO
  let step : ∀ x : SpiralNonRoot,
      RegularStepResult (spiralEmbed x ⁻¹' O₀) (isRootBool q) (isRootBool q)
        (buildSpiralStep q O₀ hO₀_open hqO₀ x).1.1
        (buildSpiralStep q O₀ hO₀_open hqO₀ x).1.2.1 (spiralOpt q x) :=
    fun x ↦ (buildSpiralStep q O₀ hO₀_open hqO₀ x).1.2.2
  let V : Set MysiorSpiral := {z | match z with
    | none => q = none
    | some x => mysiorB ∈ (step x).V}
  let F : Set MysiorSpiral := {z | match z with
    | none => q = none
    | some x => mysiorB ∈ (step x).F}
  have hpreV : ∀ x : SpiralNonRoot, spiralEmbed x ⁻¹' V = (step x).V := by
    intro x
    ext m
    rw [Set.mem_preimage]
    by_cases hA : m = mysiorA
    · subst hA
      rw [spiralEmbed_mysiorA]
      change (q = none) ↔ mysiorA ∈ (step x).V
      rw [(step x).mem_A_V, isRootBool_eq_true]
    · by_cases hB : m = mysiorB
      · subst hB
        rw [spiralEmbed_mysiorB]
        rfl
      · rw [spiralEmbed_of_ne hA hB]
        change mysiorB ∈ (step (.spur x ⟨m, hA, hB⟩)).V ↔ m ∈ (step x).V
        rw [(step (.spur x ⟨m, hA, hB⟩)).mem_B_V]
        exact memBool_eq_true
  have hpreF : ∀ x : SpiralNonRoot, spiralEmbed x ⁻¹' F = (step x).F := by
    intro x
    ext m
    rw [Set.mem_preimage]
    by_cases hA : m = mysiorA
    · subst hA
      rw [spiralEmbed_mysiorA]
      change (q = none) ↔ mysiorA ∈ (step x).F
      rw [(step x).mem_A_F, isRootBool_eq_true]
    · by_cases hB : m = mysiorB
      · subst hB
        rw [spiralEmbed_mysiorB]
        rfl
      · rw [spiralEmbed_of_ne hA hB]
        change mysiorB ∈ (step (.spur x ⟨m, hA, hB⟩)).F ↔ m ∈ (step x).F
        rw [(step (.spur x ⟨m, hA, hB⟩)).mem_B_F]
        exact memBool_eq_true
  have hV_open : IsOpen V := isOpen_mysiorSpiral_iff.mpr fun x ↦ by
    rw [hpreV x]; exact (step x).isOpen_V
  have hF_closed : IsClosed F := isClosed_mysiorSpiral_iff.mpr fun x ↦ by
    rw [hpreF x]; exact (step x).isClosed_F
  have hVF : V ⊆ F := by
    rintro (rfl | x) hx
    · exact hx
    · exact (step x).V_sub_F hx
  have hFO₀ : F ⊆ O₀ := by
    rintro (rfl | x) hx
    · exact (show (none : MysiorSpiral) = q from hx.symm) ▸ hqO₀
    · have hmem := (step x).F_sub_W hx
      rwa [Set.mem_preimage, spiralEmbed_mysiorB] at hmem
  have hqV : q ∈ V := by
    rcases hq_eq : q with _ | x
    · exact hq_eq
    · cases hx : x with
      | rootTrue =>
          change mysiorB ∈ (step .rootTrue).V
          rw [(step .rootTrue).mem_B_V,
            ((buildSpiralStep q O₀ hO₀_open hqO₀ .rootTrue).2 rfl).1]
          rw [isRootTrueBool_eq_true, hq_eq, hx]
      | spur p m =>
          change mysiorB ∈ (step (.spur p m)).V
          rw [(step (.spur p m)).mem_B_V]
          have hmV : m.1 ∈ (step p).V := by
            refine (step p).mem_opt_V m.1 ?_
            simp [spiralOpt, hq_eq, hx]
          exact memBool_eq_true.mpr hmV
  exact ⟨F, Filter.mem_of_superset (hV_open.mem_nhds hqV) hVF, hF_closed, hFO₀.trans hO₀O⟩

/-- `MysiorSpiral` is a $T_3$-space. -/
instance instT3SpaceMysiorSpiral : T3Space MysiorSpiral :=
  @T3Space.mk _ _ instT1SpaceMysiorSpiral.t0Space instRegularSpaceMysiorSpiral

/-- Every continuous real-valued function on `MysiorSpiral` is constant. -/
theorem mysiorSpiral_continuous_real_const (g : MysiorSpiral → ℝ) (hg : Continuous g)
    (x y : MysiorSpiral) : g x = g y := by
  have hconst_none : ∀ z : MysiorSpiral, g z = g none := by
    rintro (rfl | s)
    · rfl
    · have hcomp : Continuous (g ∘ spiralEmbed s) := continuous_mysiorSpiral_iff.mp hg s
      have heq := TopologicalSpace.continuous_apply_inr_eq_mysior hcomp
      change g (spiralEmbed s mysiorA) = g (spiralEmbed s mysiorB) at heq
      rw [spiralEmbed_mysiorA, spiralEmbed_mysiorB] at heq
      exact heq.symm
  exact (hconst_none x).trans (hconst_none y).symm

/-- `MysiorSpiral` is neither a round space nor a sleek space. -/
theorem mysiorSpiral_not_isRoundSpace_not_isSleekSpace :
    ¬ IsRoundSpace MysiorSpiral ∧ ¬ IsSleekSpace MysiorSpiral :=
  not_isRoundSpace_not_isSleekSpace_of_t3_continuous_const mysiorSpiral_continuous_real_const

/-- There exists a $T_3$ space with at least two points on which every continuous real-valued
function is constant, and hence which is neither round nor sleek. -/
theorem exists_nontrivial_t3Space_continuous_real_const_not_round_not_sleek :
    ∃ (X : Type) (_ : TopologicalSpace X),
      Nontrivial X ∧ T3Space X ∧
      (∀ g : X → ℝ, Continuous g → ∀ x y : X, g x = g y) ∧
      ¬ IsRoundSpace X ∧ ¬ IsSleekSpace X :=
  ⟨MysiorSpiral, inferInstance, inferInstance, inferInstance, mysiorSpiral_continuous_real_const,
    mysiorSpiral_not_isRoundSpace_not_isSleekSpace.1,
    mysiorSpiral_not_isRoundSpace_not_isSleekSpace.2⟩

end Papers.arxiv_2210_15311
