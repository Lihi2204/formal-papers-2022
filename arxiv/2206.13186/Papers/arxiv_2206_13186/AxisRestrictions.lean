module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vishal Agrawal, Megha Pandey, Tanmoy Som,
   "Box Dimension and Fractional Integrals of Multivariate Fractal Interpolation Functions",
   arXiv:2206.13186, https://arxiv.org/abs/2206.13186. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_13186.Defs
public import Papers.arxiv_2206_13186.FractalInterpolation
public import Papers.arxiv_2206_13186.GraphDimension
public import Papers.arxiv_2206_13186.HolderAndRestrictions
public import TauCeti.Analysis.Holder.Normed
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Coordinate-Axis Restrictions and Bivariate Dimension Examples

This module formalizes Section 4.1 of Agrawal, Pandey, and Som (2022), *Box Dimension and
Fractional Integrals of Multivariate Fractal Interpolation Functions* (`arXiv:2206.13186`):
coordinate-axis restrictions of multivariate `α`-fractal functions, concrete bivariate examples,
and univariate Hölder and dimension bounds for axis-restricted `α`-fractal functions.

## Main definitions and results
* `axisEmbed`, `axisGridNet`, `axisContractionNet`, `axisAlphaData`, `axisRestrict`:
  coordinate-axis embedding and induced univariate `α`-fractal data.
* `dim_graph_axisRestrict_le` and `theorem_4_12_axis_restriction`: self-referential identification
  and monotonicity of Hausdorff, lower box, and upper box dimensions under axis restriction.
* `example_4_13_general`, `example_4_13_quadratic`, `example_4_13_additive`,
  `example_4_13_product_zero`: concrete bivariate graph dimension examples.
* `theorem_4_14_axis_restriction_holder_and_dim`: Hölder regularity and univariate dimension
  bounds for coordinate-axis restrictions of `α`-fractal functions.
-/

namespace Papers.arxiv_2206_13186

open scoped NNReal ENNReal BoundedContinuousFunction
open Set Metric ContinuousMap

public section

private lemma holderWith_of_dist_le {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {K σ : ℝ≥0} {f : X → Y} (h : ∀ x y, dist (f x) (f y) ≤ (K : ℝ) * (dist x y) ^ (σ : ℝ)) :
    HolderWith K σ f := fun x y => by
  rw [edist_dist, edist_dist, ENNReal.ofReal_rpow_of_nonneg dist_nonneg σ.coe_nonneg,
    ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul K.coe_nonneg]
  exact ENNReal.ofReal_le_ofReal (h x y)

/-! ### Coordinate-Axis Embedding and Restrictions of `α`-Fractal Functions -/

/-- Coordinate-axis embedding `I^1 → I^q` sending `x ↦ (x_0, 0, ..., 0)` for `q > 0`. -/
def axisEmbed {q : ℕ} (hq : 0 < q) (x : UnitCube 1) : UnitCube q :=
  UnitCube.ofFn (fun k : Fin q => if k = ⟨0, hq⟩ then x.1 0 else 0) fun k => by
    split_ifs
    · exact x.2 0
    · exact ⟨le_rfl, zero_le_one⟩

lemma axisEmbed_def {q : ℕ} (hq : 0 < q) (x : UnitCube 1) :
    axisEmbed hq x = UnitCube.ofFn (fun k : Fin q => if k = ⟨0, hq⟩ then x.1 0 else 0) fun k => by
      split_ifs
      · exact x.2 0
      · exact ⟨le_rfl, zero_le_one⟩ := by
  rfl

@[simp] lemma axisEmbed_apply_zero {q : ℕ} (hq : 0 < q) (x : UnitCube 1) :
    (axisEmbed hq x).1 ⟨0, hq⟩ = x.1 0 := by
  simp [axisEmbed]

@[simp] lemma axisEmbed_apply_of_ne {q : ℕ} (hq : 0 < q) (x : UnitCube 1) {k : Fin q}
    (hk : k ≠ ⟨0, hq⟩) :
    (axisEmbed hq x).1 k = 0 := by
  simp [axisEmbed, hk]

/-- The coordinate-axis embedding `axisEmbed hq : I^1 → I^q` is an isometry. -/
lemma isometry_axisEmbed {q : ℕ} (hq : 0 < q) : Isometry (axisEmbed hq) := by
  refine Isometry.of_dist_eq fun x y => ?_
  rw [UnitCube.dist_eq, UnitCube.dist_eq]
  congr 1
  rw [Finset.sum_eq_single (⟨0, hq⟩ : Fin q)]
  · simp
  · intro k _ hk; simp [axisEmbed, hk]
  · exact fun h => absurd (Finset.mem_univ _) h

/-- Restriction of a function `h : I^q → ℝ` to the first coordinate axis `I^1`. -/
def axisRestrict {q : ℕ} (hq : 0 < q) (h : UnitCube q → ℝ) : UnitCube 1 → ℝ :=
  fun x => h (axisEmbed hq x)

lemma axisRestrict_def {q : ℕ} (hq : 0 < q) (h : UnitCube q → ℝ) :
    axisRestrict hq h = fun x => h (axisEmbed hq x) := by
  rfl

@[simp] lemma axisRestrict_apply {q : ℕ} (hq : 0 < q) (h : UnitCube q → ℝ) (x : UnitCube 1) :
    axisRestrict hq h x = h (axisEmbed hq x) := by
  rfl

/-- Every coordinate contraction on the first subinterval fixes `0` under both `toFun` and
`invFun`. -/
lemma u_first_zero {q : ℕ} {M : Fin q → ℕ} {Δ : GridNet q M} (U : ContractionNet Δ) (k : Fin q) :
    (U.coord k ⟨0, (Δ.part k).pos_M⟩).toFun 0 = 0 ∧
    (U.coord k ⟨0, (Δ.part k).pos_M⟩).invFun 0 = 0 := by
  let i0 : Fin (M k) := ⟨0, (Δ.part k).pos_M⟩
  have hto : (U.coord k i0).toFun 0 = 0 := by
    rw [(U.coord k i0).zero_eq, etaParity_zero_of_even (⟨0, rfl⟩ : Even i0.val)]
    exact (Δ.part k).zero_eq
  refine ⟨hto, ?_⟩
  have hleft := (U.coord k i0).left_inv 0 ⟨le_rfl, zero_le_one⟩
  rwa [hto] at hleft

/-- The restricted one-dimensional rectangular grid net along the first coordinate axis. -/
@[expose] def axisGridNet {q : ℕ} {M : Fin q → ℕ} (hq : 0 < q) (Δ : GridNet q M) :
    GridNet 1 (fun _ => M ⟨0, hq⟩) where
  part _ := Δ.part ⟨0, hq⟩

@[simp] lemma axisGridNet_part {q : ℕ} {M : Fin q → ℕ} (hq : 0 < q) (Δ : GridNet q M)
    (k : Fin 1) :
    (axisGridNet hq Δ).part k = Δ.part ⟨0, hq⟩ := by
  rfl

/-- The restricted one-dimensional contraction net along the first coordinate axis. -/
def axisContractionNet {q : ℕ} {M : Fin q → ℕ} {Δ : GridNet q M} (hq : 0 < q)
    (U : ContractionNet Δ) : ContractionNet (axisGridNet hq Δ) where
  coord _ i := U.coord ⟨0, hq⟩ i

@[simp] lemma axisContractionNet_coord {q : ℕ} {M : Fin q → ℕ} {Δ : GridNet q M} (hq : 0 < q)
    (U : ContractionNet Δ) (k : Fin 1) (i : Fin (M ⟨0, hq⟩)) :
    (axisContractionNet hq U).coord k i = U.coord ⟨0, hq⟩ i := by
  rfl

/-- Restricted one-dimensional `α`-fractal data `(g, α^g, s^g)` obtained by evaluating
`A : AlphaFractalData U` along the first coordinate axis. -/
def axisAlphaData {q : ℕ} {M : Fin q → ℕ} {Δ : GridNet q M} {U : ContractionNet Δ}
    (hq : 0 < q) (A : AlphaFractalData U) : AlphaFractalData (axisContractionNet hq U) where
  f := A.f.comp ⟨axisEmbed hq, (isometry_axisEmbed hq).continuous⟩
  alpha := A.alpha.comp ⟨axisEmbed hq, (isometry_axisEmbed hq).continuous⟩
  s := A.s.comp ⟨axisEmbed hq, (isometry_axisEmbed hq).continuous⟩
  norm_alpha_lt_one := by
    have hle : ‖A.alpha.comp ⟨axisEmbed hq, (isometry_axisEmbed hq).continuous⟩‖ ≤ ‖A.alpha‖ :=
      (ContinuousMap.norm_le _ (norm_nonneg A.alpha)).mpr fun x =>
        ContinuousMap.norm_coe_le_norm A.alpha (axisEmbed hq x)
    exact lt_of_le_of_lt hle A.norm_alpha_lt_one
  s_eq_f_on_corners j hj := by
    rw [isCornerIdx_def] at hj
    let j' : NodeIdx M := fun k => if hk : k = ⟨0, hq⟩ then hk ▸ j 0 else 0
    have hj' : IsCornerIdx j' := by
      rw [isCornerIdx_def]
      intro k
      by_cases hk : k = ⟨0, hq⟩
      · subst hk; simpa only [j', dite_eq_left_iff.mpr (fun h => absurd rfl h)] using hj 0
      · left; simp [j', hk]
    have hpt : axisEmbed hq ((axisGridNet hq Δ).gridPoint j) = Δ.gridPoint j' := by
      ext k
      rw [GridNet.gridPoint_apply]
      by_cases hk : k = ⟨0, hq⟩
      · subst hk; simp [j']
      · simp [j', hk, (Δ.part k).zero_eq]
    simpa only [ContinuousMap.comp_apply, ContinuousMap.coe_mk, hpt] using
      A.s_eq_f_on_corners j' hj'

@[simp] lemma axisAlphaData_f_apply {q : ℕ} {M : Fin q → ℕ} {Δ : GridNet q M}
    {U : ContractionNet Δ} (hq : 0 < q) (A : AlphaFractalData U) (x : UnitCube 1) :
    (axisAlphaData hq A).f x = A.f (axisEmbed hq x) := by
  rfl

@[simp] lemma axisAlphaData_alpha_apply {q : ℕ} {M : Fin q → ℕ} {Δ : GridNet q M}
    {U : ContractionNet Δ} (hq : 0 < q) (A : AlphaFractalData U) (x : UnitCube 1) :
    (axisAlphaData hq A).alpha x = A.alpha (axisEmbed hq x) := by
  rfl

@[simp] lemma axisAlphaData_s_apply {q : ℕ} {M : Fin q → ℕ} {Δ : GridNet q M}
    {U : ContractionNet Δ} (hq : 0 < q) (A : AlphaFractalData U) (x : UnitCube 1) :
    (axisAlphaData hq A).s x = A.s (axisEmbed hq x) := by
  rfl

private def graphAxisEmbed {q : ℕ} (hq : 0 < q) :
    EuclideanSpace ℝ (Fin 1) × ℝ → EuclideanSpace ℝ (Fin q) × ℝ :=
  fun p => (WithLp.toLp 2 (fun k : Fin q => if k = ⟨0, hq⟩ then p.1 0 else 0), p.2)

private lemma isometry_graphAxisEmbed {q : ℕ} (hq : 0 < q) : Isometry (graphAxisEmbed hq) := by
  refine Isometry.of_dist_eq fun p₁ p₂ => ?_
  rw [Prod.dist_eq, Prod.dist_eq]
  congr 1
  rw [EuclideanSpace.dist_eq, EuclideanSpace.dist_eq]
  congr 1
  rw [Finset.sum_eq_single (⟨0, hq⟩ : Fin q)]
  · simp [graphAxisEmbed]
  · intro k _ hk; simp [graphAxisEmbed, hk]
  · exact fun h => absurd (Finset.mem_univ _) h

/-- Restricting any real-valued function on `I^q` (`q > 0`) to the first coordinate axis `I^1`
does not increase the Hausdorff, lower box, or upper box dimension of its graph. -/
theorem dim_graph_axisRestrict_le {q : ℕ} (hq : 0 < q) (h : UnitCube q → ℝ) :
    dimH (graph (axisRestrict hq h)) ≤ dimH (graph h) ∧
    Metric.lowerBoxDim (graph (axisRestrict hq h)) ≤ Metric.lowerBoxDim (graph h) ∧
    Metric.upperBoxDim (graph (axisRestrict hq h)) ≤ Metric.upperBoxDim (graph h) := by
  have hiso := isometry_graphAxisEmbed hq
  have hbi : BiLipschitzOnWith 1 1 (graphAxisEmbed hq) (graph (axisRestrict hq h)) :=
    ⟨hiso.antilipschitzWith.antilipschitzOnWith, hiso.lipschitzWith.lipschitzOnWith⟩
  have hsub : graphAxisEmbed hq '' graph (axisRestrict hq h) ⊆ graph h := by
    rintro _ ⟨p, hp, rfl⟩
    rw [mem_graph_iff] at hp
    obtain ⟨x, rfl⟩ := hp
    rw [mem_graph_iff]
    refine ⟨axisEmbed hq x, Prod.ext ?_ rfl⟩
    ext k
    by_cases hk : k = ⟨0, hq⟩ <;> simp [graphAxisEmbed, axisEmbed, hk]
  refine ⟨?_, ?_, ?_⟩
  · rw [← hiso.dimH_image (graph (axisRestrict hq h))]
    exact dimH_mono hsub
  · rw [← hbi.lowerBoxDim_image]
    exact Metric.lowerBoxDim_mono hsub
  · rw [← hbi.upperBoxDim_image]
    exact Metric.upperBoxDim_mono hsub

/-- The restriction of a multivariate `α`-fractal function to the first coordinate axis coincides
with the univariate `α`-fractal function of the restricted data, and its graph has Hausdorff,
lower box, and upper box dimension at most those of the multivariate graph. -/
theorem theorem_4_12_axis_restriction {q : ℕ} {M : Fin q → ℕ} {Δ : GridNet q M}
    {U : ContractionNet Δ} (hq : 0 < q) (A : AlphaFractalData U) :
    axisRestrict hq A.alphaFractal = (axisAlphaData hq A).alphaFractal ∧
    dimH (graph (axisRestrict hq A.alphaFractal)) ≤ dimH (graph A.alphaFractal) ∧
    Metric.lowerBoxDim (graph (axisRestrict hq A.alphaFractal)) ≤
      Metric.lowerBoxDim (graph A.alphaFractal) ∧
    Metric.upperBoxDim (graph (axisRestrict hq A.alphaFractal)) ≤
      Metric.upperBoxDim (graph A.alphaFractal) := by
  let gC : C(UnitCube 1, ℝ) :=
    A.alphaFractal.comp ⟨axisEmbed hq, (isometry_axisEmbed hq).continuous⟩
  have hgC_eq : gC = (axisAlphaData hq A).alphaFractal := by
    refine (axisAlphaData hq A).alphaFractal_unique_of_selfRef fun i x hx => ?_
    let i' : MultiIdx M := fun k =>
      if hk : k = ⟨0, hq⟩ then hk ▸ i 0 else ⟨0, (Δ.part k).pos_M⟩
    have hx' : axisEmbed hq x ∈ Δ.cellBox i' := by
      rw [GridNet.mem_cellBox_iff]
      intro k
      by_cases hk : k = ⟨0, hq⟩
      · subst hk
        simpa only [i', dite_eq_left_iff.mpr (fun h => absurd rfl h), axisEmbed_apply_zero,
          axisGridNet_part] using (GridNet.mem_cellBox_iff (axisGridNet hq Δ) i).mp hx 0
      · have hi'k : i' k = ⟨0, (Δ.part k).pos_M⟩ := by simp [i', hk]
        rw [hi'k, axisEmbed_apply_of_ne hq x hk, GridPartition.mem_subinterval_iff]
        have hnode0 : (Δ.part k).node (⟨0, (Δ.part k).pos_M⟩ : Fin (M k)).castSucc = 0 :=
          (Δ.part k).zero_eq
        rw [hnode0]
        exact ⟨le_rfl, (Δ.part k).node_mem_Icc _ |>.1⟩
    have hinv : U.invBox i' (axisEmbed hq x) =
        axisEmbed hq ((axisContractionNet hq U).invBox i x) := by
      ext k
      rw [U.invBox_apply_of_mem hx' k]
      by_cases hk : k = ⟨0, hq⟩
      · subst hk
        have hi'0 : i' ⟨0, hq⟩ = i 0 := by simp [i']
        rw [hi'0, axisEmbed_apply_zero, axisEmbed_apply_zero,
          (axisContractionNet hq U).invBox_apply_of_mem hx 0, axisContractionNet_coord]
      · have hi'k : i' k = ⟨0, (Δ.part k).pos_M⟩ := by simp [i', hk]
        rw [hi'k, axisEmbed_apply_of_ne hq x hk, axisEmbed_apply_of_ne hq _ hk]
        exact (u_first_zero U k).2
    have hself := A.alphaFractal_selfRef i' hx'
    rw [hinv] at hself
    exact hself
  have hfun : axisRestrict hq A.alphaFractal = (axisAlphaData hq A).alphaFractal :=
    funext fun x => congrArg (fun h : C(UnitCube 1, ℝ) => h x) hgC_eq
  have hdims := dim_graph_axisRestrict_le hq A.alphaFractal
  exact ⟨hfun, hdims.1, hdims.2.1, hdims.2.2⟩

/-! ### Bivariate Restriction Examples -/

/-- General bivariate axis-restriction dimension monotonicity for any `f : I^2 → ℝ`. -/
theorem example_4_13_general (f : UnitCube 2 → ℝ) :
    let g := axisRestrict (by omega : 0 < 2) f
    dimH (graph g) ≤ dimH (graph f) ∧
    Metric.lowerBoxDim (graph g) ≤ Metric.lowerBoxDim (graph f) ∧
    Metric.upperBoxDim (graph g) ≤ Metric.upperBoxDim (graph f) :=
  dim_graph_axisRestrict_le (by omega : 0 < 2) f

private lemma sq_coord_lipschitz {q : ℕ} (k : Fin q) (x y : UnitCube q) :
    |(x.1 k) ^ 2 - (y.1 k) ^ 2| ≤ 2 * dist x y := by
  have hxk := x.2 k; have hyk := y.2 k
  rw [show (x.1 k) ^ 2 - (y.1 k) ^ 2 = (x.1 k + y.1 k) * (x.1 k - y.1 k) by ring, abs_mul,
    abs_of_nonneg (by linarith [hxk.1, hyk.1])]
  calc (x.1 k + y.1 k) * |x.1 k - y.1 k|
      ≤ 2 * |x.1 k - y.1 k| :=
        mul_le_mul_of_nonneg_right (by linarith [hxk.2, hyk.2]) (abs_nonneg _)
    _ ≤ 2 * dist x y := mul_le_mul_of_nonneg_left (UnitCube.abs_sub_le_dist x y k) zero_le_two

/-- Concrete quadratic bivariate example `f(x, y) = x^2 + y^2` and its restriction `g(x) = x^2`:
the graph of `f` has dimension `2` and the graph of `g` has dimension `1`. -/
theorem example_4_13_quadratic :
    let f : UnitCube 2 → ℝ := fun x => (x.1 0) ^ 2 + (x.1 1) ^ 2
    let g : UnitCube 1 → ℝ := fun x => (x.1 0) ^ 2
    axisRestrict (by omega : 0 < 2) f = g ∧
    (dimH (graph f) = 2 ∧ Metric.lowerBoxDim (graph f) = 2 ∧ Metric.upperBoxDim (graph f) = 2) ∧
    (dimH (graph g) = 1 ∧ Metric.lowerBoxDim (graph g) = 1 ∧
      Metric.upperBoxDim (graph g) = 1) := by
  intro f g
  have hrest : axisRestrict (by omega : 0 < 2) f = g := by
    funext x
    have h0 : (axisEmbed (by omega : 0 < 2) x).1 0 = x.1 0 :=
      axisEmbed_apply_zero (by omega : 0 < 2) x
    have h1 : (axisEmbed (by omega : 0 < 2) x).1 1 = 0 :=
      axisEmbed_apply_of_ne (by omega : 0 < 2) x (by decide)
    simp only [axisRestrict_apply, f, g, h0, h1, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, add_zero]
  have hf_hold : HolderWith 4 1 f := by
    refine holderWith_of_dist_le fun x y => ?_
    rw [Real.dist_eq, NNReal.coe_one, Real.rpow_one, NNReal.coe_ofNat]
    calc |f x - f y|
        = |((x.1 0) ^ 2 - (y.1 0) ^ 2) + ((x.1 1) ^ 2 - (y.1 1) ^ 2)| := by dsimp [f]; ring_nf
      _ ≤ |(x.1 0) ^ 2 - (y.1 0) ^ 2| + |(x.1 1) ^ 2 - (y.1 1) ^ 2| := abs_add_le _ _
      _ ≤ 4 * dist x y := by linarith [sq_coord_lipschitz 0 x y, sq_coord_lipschitz 1 x y]
  have hg_hold : HolderWith 2 1 g := by
    refine holderWith_of_dist_le fun x y => ?_
    rw [Real.dist_eq, NNReal.coe_one, Real.rpow_one, NNReal.coe_ofNat]
    exact sq_coord_lipschitz 0 x y
  obtain ⟨hf1, hf2, hf3, hf4⟩ := upperBoxDim_graph_le_of_holder zero_lt_one le_rfl hf_hold
  have hf_top : ENNReal.ofReal (((2 : ℕ) : ℝ) + 1 - ((1 : ℝ≥0) : ℝ)) = (2 : ℝ≥0∞) := by norm_num
  rw [hf_top] at hf4
  obtain ⟨hg1, hg2, hg3, hg4⟩ := upperBoxDim_graph_le_of_holder_one zero_lt_one le_rfl hg_hold
  have hg_top : ENNReal.ofReal (2 - ((1 : ℝ≥0) : ℝ)) = (1 : ℝ≥0∞) := by norm_num
  rw [hg_top] at hg4
  exact ⟨hrest,
    ⟨le_antisymm (le_trans hf2 (le_trans hf3 hf4)) hf1,
      le_antisymm (le_trans hf3 hf4) (le_trans hf1 hf2),
      le_antisymm hf4 (le_trans hf1 (le_trans hf2 hf3))⟩,
    ⟨le_antisymm (le_trans hg2 (le_trans hg3 hg4)) hg1,
      le_antisymm (le_trans hg3 hg4) (le_trans hg1 hg2),
      le_antisymm hg4 (le_trans hg1 (le_trans hg2 hg3))⟩⟩

private lemma coveringNumber_Icc_zero_one_le {ε : ℝ≥0} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    (Metric.coveringNumber ε (Icc (0 : ℝ) 1) : ℝ≥0∞) ≤ ↑((3 : ℝ≥0) * ε⁻¹) := by
  let N : ℕ := Nat.ceil ((ε : ℝ)⁻¹)
  have hNpos : 0 < N := Nat.ceil_pos.mpr (inv_pos.mpr hε0)
  have hNr : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hNpos
  have hNge : (ε : ℝ)⁻¹ ≤ (N : ℝ) := Nat.le_ceil _
  let C : Set ℝ := (fun k : Fin (N + 1) => (k.val : ℝ) / (N : ℝ)) '' Set.univ
  have hCsub : C ⊆ Icc (0 : ℝ) 1 := by
    rintro _ ⟨k, _, rfl⟩
    exact ⟨div_nonneg (Nat.cast_nonneg _) (le_of_lt hNr),
      (div_le_one hNr).mpr (by exact_mod_cast Nat.le_of_lt_succ k.isLt)⟩
  have hCcov : Metric.IsCover ε (Icc (0 : ℝ) 1) C := by
    intro y hy
    let k : ℕ := Nat.floor (y * (N : ℝ))
    have hk_le : k ≤ N := by
      have h1 : y * (N : ℝ) ≤ (N : ℝ) := by nlinarith [hy.2]
      exact Nat.floor_le_of_le (by exact_mod_cast h1)
    let k' : Fin (N + 1) := ⟨k, Nat.lt_succ_of_le hk_le⟩
    refine ⟨(k'.val : ℝ) / (N : ℝ), ⟨k', mem_univ _, rfl⟩, ?_⟩
    change edist y ((k'.val : ℝ) / (N : ℝ)) ≤ (ε : ℝ≥0∞)
    rw [edist_dist, ← ENNReal.ofReal_coe_nnreal]
    refine ENNReal.ofReal_le_ofReal ?_
    change dist y ((k : ℝ) / (N : ℝ)) ≤ (ε : ℝ)
    rw [Real.dist_eq]
    have hlo : (k : ℝ) ≤ y * (N : ℝ) := Nat.floor_le (mul_nonneg hy.1 (le_of_lt hNr))
    have hhi : y * (N : ℝ) < (k : ℝ) + 1 := Nat.lt_floor_add_one _
    have hdiff : |y - (k : ℝ) / (N : ℝ)| ≤ 1 / (N : ℝ) := by
      rw [abs_le]
      constructor
      · have : (k : ℝ) / (N : ℝ) ≤ y := (div_le_iff₀ hNr).mpr hlo
        linarith [div_pos one_pos hNr]
      · have : y - (k : ℝ) / (N : ℝ) ≤ 1 / (N : ℝ) := by
          rw [show y - (k : ℝ) / (N : ℝ) = (y * (N : ℝ) - (k : ℝ)) / (N : ℝ) by field_simp]
          exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hNr)
        exact this
    have hinv : 1 / (N : ℝ) ≤ (ε : ℝ) := by
      rw [one_div]
      exact (inv_le_comm₀ hNr hε0).mpr hNge
    exact le_trans hdiff hinv
  have hcard : C.encard ≤ ((N + 1 : ℕ) : ℕ∞) := by
    calc C.encard ≤ (Set.univ : Set (Fin (N + 1))).encard := Set.encard_image_le _ _
      _ = ((N + 1 : ℕ) : ℕ∞) := by simp [Set.encard_univ, ENat.card_eq_coe_fintype_card]
  have hle : Metric.coveringNumber ε (Icc (0 : ℝ) 1) ≤ ((N + 1 : ℕ) : ℕ∞) :=
    le_trans (hCcov.coveringNumber_le_encard hCsub) hcard
  have hN_lt : (N : ℝ) < (ε : ℝ)⁻¹ + 1 := Nat.ceil_lt_add_one (inv_nonneg.mpr ε.coe_nonneg)
  have h1le : (1 : ℝ) ≤ (ε : ℝ)⁻¹ := one_le_inv₀ hε0 |>.mpr hε1
  have hcast : (((N + 1 : ℕ) : ℕ∞) : ℝ≥0∞) ≤ ↑((3 : ℝ≥0) * ε⁻¹) := by
    have hnat : ((N + 1 : ℕ) : ℝ) ≤ (((3 : ℝ≥0) * ε⁻¹ : ℝ≥0) : ℝ) := by
      push_cast; linarith
    have hnn : ((N + 1 : ℕ) : ℝ≥0) ≤ (3 : ℝ≥0) * ε⁻¹ := by exact_mod_cast hnat
    rw [ENat.toENNReal_coe, ← ENNReal.coe_natCast]
    exact ENNReal.coe_le_coe.mpr hnn
  exact le_trans (ENat.toENNReal_mono hle) hcast

private lemma packingNumber_Icc_zero_one_ge {ε : ℝ≥0} (hε0 : 0 < ε) (hεhalf : ε ≤ 1 / 2) :
    ENNReal.ofReal ((4 * (ε : ℝ))⁻¹) ≤ (Metric.packingNumber ε (Icc (0 : ℝ) 1) : ℝ≥0∞) := by
  have h2ε : (0 : ℝ) < 2 * (ε : ℝ) := by positivity
  let N : ℕ := Nat.floor ((2 * (ε : ℝ))⁻¹)
  have hN1 : 1 ≤ N := by
    have hεr : (ε : ℝ) ≤ 1 / 2 := by exact_mod_cast hεhalf
    have hge1 : (1 : ℝ) ≤ (2 * (ε : ℝ))⁻¹ :=
      one_le_inv₀ h2ε |>.mpr (by linarith)
    exact Nat.one_le_iff_ne_zero.mpr (Nat.floor_pos.mpr hge1).ne'
  let f : Fin (N + 1) → ℝ := fun k => (k.val : ℝ) * (2 * (ε : ℝ))
  have hfinj : Function.Injective f := by
    intro a b hab
    ext
    have hmul : (a.val : ℝ) = (b.val : ℝ) := mul_right_cancel₀ h2ε.ne' hab
    exact_mod_cast hmul
  let S : Set ℝ := Set.range f
  have hSsub : S ⊆ Icc (0 : ℝ) 1 := by
    rintro _ ⟨k, rfl⟩
    refine ⟨mul_nonneg (Nat.cast_nonneg _) (le_of_lt h2ε), ?_⟩
    have hk : (k.val : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.le_of_lt_succ k.isLt
    have hNle : (N : ℝ) ≤ (2 * (ε : ℝ))⁻¹ := Nat.floor_le (inv_nonneg.mpr (le_of_lt h2ε))
    calc (k.val : ℝ) * (2 * (ε : ℝ)) ≤ (2 * (ε : ℝ))⁻¹ * (2 * (ε : ℝ)) :=
          mul_le_mul_of_nonneg_right (le_trans hk hNle) (le_of_lt h2ε)
      _ = 1 := inv_mul_cancel₀ h2ε.ne'
  have hSsep : Metric.IsSeparated ε S := by
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ hab
    have hne : a ≠ b := fun h => hab (congrArg f h)
    have hdiff : (1 : ℝ) ≤ |(a.val : ℝ) - (b.val : ℝ)| := by
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with h | h
      · rw [abs_of_neg (sub_neg.mpr (Nat.cast_lt.mpr h)), neg_sub]
        have : a.val + 1 ≤ b.val := h
        have : (a.val : ℝ) + 1 ≤ (b.val : ℝ) := by exact_mod_cast this
        linarith
      · rw [abs_of_pos (sub_pos.mpr (Nat.cast_lt.mpr h))]
        have : b.val + 1 ≤ a.val := h
        have : (b.val : ℝ) + 1 ≤ (a.val : ℝ) := by exact_mod_cast this
        linarith
    rw [edist_dist, show (ε : ℝ≥0∞) = ENNReal.ofReal (ε : ℝ) from (ENNReal.ofReal_coe_nnreal).symm]
    refine ENNReal.ofReal_lt_ofReal_iff (dist_pos.mpr hab) |>.mpr ?_
    rw [Real.dist_eq, show f a - f b = ((a.val : ℝ) - (b.val : ℝ)) * (2 * (ε : ℝ)) by
      dsimp [f]; ring, abs_mul, abs_of_pos h2ε]
    have hεpos : (0 : ℝ) < (ε : ℝ) := hε0
    nlinarith
  have hcard : S.encard = ((N + 1 : ℕ) : ℕ∞) := by
    rw [show S = f '' Set.univ by simp [S], hfinj.injOn.encard_image, Set.encard_univ,
      ENat.card_eq_coe_fintype_card, Fintype.card_fin]
  have hpack : ((N + 1 : ℕ) : ℕ∞) ≤ Metric.packingNumber ε (Icc (0 : ℝ) 1) := by
    rw [← hcard]
    exact hSsep.encard_le_packingNumber hSsub
  have hreal : (4 * (ε : ℝ))⁻¹ ≤ ((N + 1 : ℕ) : ℝ) := by
    have hgt : (2 * (ε : ℝ))⁻¹ < (N : ℝ) + 1 := Nat.lt_floor_add_one _
    have hhalf : (4 * (ε : ℝ))⁻¹ ≤ (2 * (ε : ℝ))⁻¹ :=
      inv_anti₀ h2ε (by linarith [ε.coe_nonneg])
    push_cast; linarith
  calc ENNReal.ofReal ((4 * (ε : ℝ))⁻¹)
      ≤ ENNReal.ofReal ((N + 1 : ℕ) : ℝ) := ENNReal.ofReal_le_ofReal hreal
    _ = (((N + 1 : ℕ) : ℕ∞) : ℝ≥0∞) := by
        rw [ENNReal.ofReal_natCast, ENat.toENNReal_coe]
    _ ≤ (Metric.packingNumber ε (Icc (0 : ℝ) 1) : ℝ≥0∞) := ENat.toENNReal_mono hpack

private lemma coveringNumber_prod_le {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (ε : ℝ≥0) (A : Set X) (B : Set Y) :
    Metric.coveringNumber ε (A ×ˢ B) ≤ Metric.coveringNumber ε A * Metric.coveringNumber ε B := by
  by_cases hA : Metric.coveringNumber ε A = ⊤
  · rw [hA]
    by_cases hB : B = ∅
    · simp [hB]
    · have hBpos : 0 < Metric.coveringNumber ε B :=
        Metric.coveringNumber_pos_iff.mpr (Set.nonempty_iff_ne_empty.mpr hB)
      rw [ENat.top_mul hBpos.ne']
      exact le_top
  · by_cases hB : Metric.coveringNumber ε B = ⊤
    · rw [hB]
      by_cases hA0 : A = ∅
      · simp [hA0]
      · have hApos : 0 < Metric.coveringNumber ε A :=
          Metric.coveringNumber_pos_iff.mpr (Set.nonempty_iff_ne_empty.mpr hA0)
        rw [ENat.mul_top hApos.ne']
        exact le_top
    · obtain ⟨CA, hCAsub, _, hCAcov, hCAcard⟩ := Metric.exists_set_encard_eq_coveringNumber hA
      obtain ⟨CB, hCBsub, _, hCBcov, hCBcard⟩ := Metric.exists_set_encard_eq_coveringNumber hB
      have hcov : Metric.IsCover ε (A ×ˢ B) (CA ×ˢ CB) := by
        rintro ⟨a, b⟩ ⟨ha, hb⟩
        obtain ⟨ca, hca, hda⟩ := hCAcov ha
        obtain ⟨cb, hcb, hdb⟩ := hCBcov hb
        change edist a ca ≤ (ε : ℝ≥0∞) at hda
        change edist b cb ≤ (ε : ℝ≥0∞) at hdb
        refine ⟨(ca, cb), ⟨hca, hcb⟩, ?_⟩
        change edist (a, b) (ca, cb) ≤ (ε : ℝ≥0∞)
        exact max_le hda hdb
      calc Metric.coveringNumber ε (A ×ˢ B)
          ≤ (CA ×ˢ CB).encard := hcov.coveringNumber_le_encard (Set.prod_mono hCAsub hCBsub)
        _ = CA.encard * CB.encard := Set.encard_prod
        _ = Metric.coveringNumber ε A * Metric.coveringNumber ε B := by rw [hCAcard, hCBcard]

private lemma packingNumber_mul_le_prod {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (ε : ℝ≥0) (A : Set X) (B : Set Y) :
    Metric.packingNumber ε A * Metric.packingNumber ε B ≤ Metric.packingNumber ε (A ×ˢ B) := by
  by_cases hA0 : A = ∅
  · simp [hA0]
  by_cases hB0 : B = ∅
  · simp [hB0]
  have hpack_sub : ∀ (SA : Set X) (SB : Set Y), SA ⊆ A → SB ⊆ B →
      Metric.IsSeparated ε SA → Metric.IsSeparated ε SB →
      SA.encard * SB.encard ≤ Metric.packingNumber ε (A ×ˢ B) := by
    intro SA SB hSA hSB hsepA hsepB
    have hsep : Metric.IsSeparated ε (SA ×ˢ SB) := by
      rintro ⟨a₁, b₁⟩ ⟨ha₁, hb₁⟩ ⟨a₂, b₂⟩ ⟨ha₂, hb₂⟩ hne
      by_cases ha : a₁ = a₂
      · have hb : b₁ ≠ b₂ := fun h => hne (Prod.ext ha h)
        exact lt_of_lt_of_le (hsepB hb₁ hb₂ hb) (le_max_right _ _)
      · exact lt_of_lt_of_le (hsepA ha₁ ha₂ ha) (le_max_left _ _)
    rw [← Set.encard_prod]
    exact hsep.encard_le_packingNumber (Set.prod_mono hSA hSB)
  by_cases hA : Metric.packingNumber ε A = ⊤
  · by_contra hlt
    push Not at hlt
    have hfin : Metric.packingNumber ε (A ×ˢ B) ≠ ⊤ := (lt_of_lt_of_le hlt le_top).ne
    obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hfin
    obtain ⟨b₀, hb₀⟩ := Set.nonempty_iff_ne_empty.mpr hB0
    have hB1 : Metric.IsSeparated ε ({b₀} : Set Y) := by
      intro x hx y hy hne; exact absurd (hx.trans hy.symm) hne
    have hA_le : Metric.packingNumber ε A ≤ (n : ℕ∞) := by
      rw [Metric.packingNumber]
      refine iSup₂_le fun SA hSA => iSup_le fun hsepA => ?_
      have := hpack_sub SA {b₀} hSA (Set.singleton_subset_iff.mpr hb₀) hsepA hB1
      simpa [hn] using this
    rw [hA] at hA_le
    exact (ENat.natCast_lt_top n).not_ge hA_le
  by_cases hB : Metric.packingNumber ε B = ⊤
  · by_contra hlt
    push Not at hlt
    have hfin : Metric.packingNumber ε (A ×ˢ B) ≠ ⊤ := (lt_of_lt_of_le hlt le_top).ne
    obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hfin
    obtain ⟨a₀, ha₀⟩ := Set.nonempty_iff_ne_empty.mpr hA0
    have hA1 : Metric.IsSeparated ε ({a₀} : Set X) := by
      intro x hx y hy hne; exact absurd (hx.trans hy.symm) hne
    have hB_le : Metric.packingNumber ε B ≤ (n : ℕ∞) := by
      rw [Metric.packingNumber]
      refine iSup₂_le fun SB hSB => iSup_le fun hsepB => ?_
      have := hpack_sub {a₀} SB (Set.singleton_subset_iff.mpr ha₀) hSB hA1 hsepB
      simpa [hn] using this
    rw [hB] at hB_le
    exact (ENat.natCast_lt_top n).not_ge hB_le
  obtain ⟨SA, hSA, _, hsepA, hSAcard⟩ := Metric.exists_set_encard_eq_packingNumber hA
  obtain ⟨SB, hSB, _, hsepB, hSBcard⟩ := Metric.exists_set_encard_eq_packingNumber hB
  rw [← hSAcard, ← hSBcard]
  exact hpack_sub SA SB hSA hSB hsepA hsepB

private lemma upperBoxDim_prod_Icc_zero_one {X : Type*} [PseudoMetricSpace X] {A : Set X}
    (hAne : A.Nonempty) (hAbdd : Bornology.IsBounded A) :
    Metric.upperBoxDim (A ×ˢ Icc (0 : ℝ) 1) = 1 + Metric.upperBoxDim A := by
  have hBbdd : Bornology.IsBounded (Icc (0 : ℝ) 1) := isBounded_Icc 0 1
  have hPBbdd : Bornology.IsBounded (A ×ˢ Icc (0 : ℝ) 1) := hAbdd.prod hBbdd
  apply le_antisymm
  · refine le_of_forall_gt fun t ht => ?_
    have ht1 : (1 : ℝ≥0∞) < t := lt_of_le_of_lt le_self_add ht
    have hlt : Metric.upperBoxDim A < t - 1 := by
      rcases eq_or_ne t ⊤ with rfl | htne
      · rw [ENNReal.top_sub ENNReal.one_ne_top, lt_top_iff_ne_top]
        intro htop
        rw [htop] at ht; simp at ht
      · have h1t : 1 + (t - 1) = t := add_tsub_cancel_of_le (le_of_lt ht1)
        exact (ENNReal.add_lt_add_iff_left ENNReal.one_ne_top).mp (h1t.symm ▸ ht)
    obtain ⟨s, hs, C, hC⟩ := Metric.exists_hasBoxScaling_of_upperBoxDim_lt hlt
    have hC' : Metric.HasBoxScaling (3 * C) (s + 1) (A ×ˢ Icc (0 : ℝ) 1) := by
      rw [Metric.hasBoxScaling_iff] at hC ⊢
      refine ⟨hPBbdd, fun ε hε0 hε1 => ?_⟩
      calc (Metric.coveringNumber ε (A ×ˢ Icc (0 : ℝ) 1) : ℝ≥0∞)
          ≤ (Metric.coveringNumber ε A : ℝ≥0∞) *
              (Metric.coveringNumber ε (Icc (0 : ℝ) 1) : ℝ≥0∞) := by
            simpa only [ENat.toENNReal_mul] using
              ENat.toENNReal_mono (coveringNumber_prod_le ε A (Icc (0 : ℝ) 1))
        _ ≤ ↑(C * ε⁻¹ ^ (s : ℝ)) * ↑((3 : ℝ≥0) * ε⁻¹) :=
            mul_le_mul' (hC.2 hε0 hε1) (coveringNumber_Icc_zero_one_le hε0 hε1)
        _ = ↑((3 * C) * ε⁻¹ ^ ((s + 1 : ℝ≥0) : ℝ)) := by
            rw [← ENNReal.coe_mul]; congr 1
            rw [NNReal.coe_add, NNReal.coe_one, NNReal.rpow_add (inv_pos.mpr hε0).ne',
              NNReal.rpow_one]
            ring
    have hle := Metric.upperBoxDim_le_of_hasBoxScaling hC'
    have hst : ((s + 1 : ℝ≥0) : ℝ≥0∞) < t := by
      rcases eq_or_ne t ⊤ with rfl | htne
      · exact ENNReal.coe_lt_top
      · have h1t : 1 + (t - 1) = t := add_tsub_cancel_of_le (le_of_lt ht1)
        rw [ENNReal.coe_add, ENNReal.coe_one, add_comm, ← h1t]
        exact (ENNReal.add_lt_add_iff_left ENNReal.one_ne_top).mpr hs
    exact lt_of_le_of_lt hle hst
  · refine le_of_forall_gt fun t ht => ?_
    obtain ⟨s, hs, C, hC⟩ := Metric.exists_hasBoxScaling_of_upperBoxDim_lt ht
    have h1le : (1 : ℝ≥0∞) ≤ Metric.upperBoxDim (A ×ˢ Icc (0 : ℝ) 1) := by
      obtain ⟨a₀, ha₀⟩ := hAne
      have hiso : Isometry (fun y : ℝ => (a₀, y)) :=
        Isometry.of_dist_eq fun y₁ y₂ => by simp [Prod.dist_eq]
      have hbi : BiLipschitzOnWith 1 1 (fun y : ℝ => (a₀, y)) (Icc (0 : ℝ) 1) :=
        ⟨hiso.antilipschitzWith.antilipschitzOnWith, hiso.lipschitzWith.lipschitzOnWith⟩
      have hsub : (fun y : ℝ => (a₀, y)) '' Icc (0 : ℝ) 1 ⊆ A ×ˢ Icc (0 : ℝ) 1 := by
        rintro _ ⟨y, hy, rfl⟩; exact ⟨ha₀, hy⟩
      calc (1 : ℝ≥0∞) = Metric.upperBoxDim (Icc (0 : ℝ) 1) := Metric.upperBoxDim_Icc_zero_one.symm
        _ = Metric.upperBoxDim ((fun y : ℝ => (a₀, y)) '' Icc (0 : ℝ) 1) :=
            hbi.upperBoxDim_image.symm
        _ ≤ Metric.upperBoxDim (A ×ˢ Icc (0 : ℝ) 1) := Metric.upperBoxDim_mono hsub
    have h1le_s : (1 : ℝ≥0) ≤ s := by
      exact_mod_cast le_trans h1le (Metric.upperBoxDim_le_of_hasBoxScaling hC)
    let s' : ℝ≥0 := s - 1
    have hs_eq : s' + 1 = s := tsub_add_cancel_of_le h1le_s
    rw [Metric.hasBoxScaling_iff] at hC
    have hle_half : ∀ η : ℝ≥0, 0 < η → η ≤ 1 / 2 →
        (Metric.coveringNumber η A : ℝ≥0∞) ≤
          ↑(4 * C * (2 : ℝ≥0) ^ (s : ℝ) * η⁻¹ ^ (s' : ℝ)) := by
      intro η hη0 hηhalf
      let ε : ℝ≥0 := η / 2
      have hε0 : 0 < ε := by positivity
      have hε1 : ε ≤ 1 := by
        have hηr : (η : ℝ) ≤ 1 / 2 := by exact_mod_cast hηhalf
        exact_mod_cast (show (η : ℝ) / 2 ≤ 1 by linarith)
      have hεq : 2 * ε = η := mul_div_cancel₀ η two_ne_zero
      have h2ε_half : 2 * ε ≤ 1 / 2 := by rwa [hεq]
      have hprod : (Metric.coveringNumber (2 * ε) A : ℝ≥0∞) *
          ENNReal.ofReal ((4 * (2 * (ε : ℝ)))⁻¹) ≤
          (Metric.coveringNumber ε (A ×ˢ Icc (0 : ℝ) 1) : ℝ≥0∞) := by
        calc (Metric.coveringNumber (2 * ε) A : ℝ≥0∞) *
              ENNReal.ofReal ((4 * (2 * (ε : ℝ)))⁻¹)
            ≤ (Metric.packingNumber (2 * ε) A : ℝ≥0∞) *
              (Metric.packingNumber (2 * ε) (Icc (0 : ℝ) 1) : ℝ≥0∞) := by
              refine mul_le_mul'
                (ENat.toENNReal_mono (Metric.coveringNumber_le_packingNumber _ _)) ?_
              simpa only [NNReal.coe_mul, NNReal.coe_ofNat] using
                packingNumber_Icc_zero_one_ge (ε := 2 * ε) (by positivity) h2ε_half
          _ ≤ (Metric.packingNumber (2 * ε) (A ×ˢ Icc (0 : ℝ) 1) : ℝ≥0∞) := by
              simpa only [ENat.toENNReal_mul] using
                ENat.toENNReal_mono (packingNumber_mul_le_prod (2 * ε) A (Icc (0 : ℝ) 1))
          _ ≤ (Metric.coveringNumber ε (A ×ˢ Icc (0 : ℝ) 1) : ℝ≥0∞) :=
              ENat.toENNReal_mono
                (le_trans (Metric.packingNumber_two_mul_le_externalCoveringNumber _ _)
                  (Metric.externalCoveringNumber_le_coveringNumber _ _))
      have hstep := le_trans hprod (hC.2 hε0 hε1)
      have hinv_eq : ENNReal.ofReal ((4 * (2 * (ε : ℝ)))⁻¹) =
          ((4 * η : ℝ≥0)⁻¹ : ℝ≥0∞) := by
        have : (2 * (ε : ℝ)) = (η : ℝ) := by exact_mod_cast hεq
        rw [this, show ((4 * η : ℝ≥0)⁻¹ : ℝ≥0∞) = ↑((4 * η)⁻¹ : ℝ≥0) from
          (ENNReal.coe_inv (by positivity)).symm, ← ENNReal.ofReal_coe_nnreal]
        simp
      rw [hεq, hinv_eq] at hstep
      have hmul := mul_le_mul' hstep (le_refl ((4 * η : ℝ≥0) : ℝ≥0∞))
      rw [mul_assoc, ENNReal.inv_mul_cancel (by positivity) ENNReal.coe_ne_top, mul_one] at hmul
      calc (Metric.coveringNumber η A : ℝ≥0∞)
          ≤ ↑(C * ε⁻¹ ^ (s : ℝ)) * ↑(4 * η) := hmul
        _ = ↑(4 * C * (2 : ℝ≥0) ^ (s : ℝ) * η⁻¹ ^ (s' : ℝ)) := by
            rw [← ENNReal.coe_mul]; congr 1
            have hεinv : ε⁻¹ = 2 * η⁻¹ := by
              dsimp [ε]; rw [inv_div, div_eq_mul_inv, mul_comm]
            rw [hεinv, NNReal.mul_rpow, ← hs_eq, NNReal.coe_add, NNReal.coe_one,
              NNReal.rpow_add (inv_pos.mpr hη0).ne', NNReal.rpow_one]
            have hηne : η ≠ 0 := hη0.ne'
            calc C * ((2 : ℝ≥0) ^ (s' + 1 : ℝ) * (η⁻¹ ^ (s' : ℝ) * η⁻¹)) * (4 * η)
                = 4 * C * (2 : ℝ≥0) ^ ((s' : ℝ) + 1) * η⁻¹ ^ (s' : ℝ) * (η⁻¹ * η) := by ring
              _ = 4 * C * (2 : ℝ≥0) ^ ((s' : ℝ) + 1) * η⁻¹ ^ (s' : ℝ) := by
                  rw [inv_mul_cancel₀ hηne, mul_one]
    let C' : ℝ≥0 := 4 * C * (2 : ℝ≥0) ^ (s : ℝ) * (2 : ℝ≥0) ^ (s' : ℝ)
    have hC' : Metric.HasBoxScaling C' s' A := by
      rw [Metric.hasBoxScaling_iff]
      refine ⟨hAbdd, fun η hη0 hη1 => ?_⟩
      by_cases hηhalf : η ≤ 1 / 2
      · refine le_trans (hle_half η hη0 hηhalf) (ENNReal.coe_le_coe.mpr ?_)
        refine mul_le_mul' ?_ le_rfl
        have h1le2 : (1 : ℝ≥0) ≤ (2 : ℝ≥0) ^ (s' : ℝ) :=
          NNReal.one_le_rpow (by norm_num) s'.coe_nonneg
        calc 4 * C * (2 : ℝ≥0) ^ (s : ℝ)
            = 4 * C * (2 : ℝ≥0) ^ (s : ℝ) * 1 := (mul_one _).symm
          _ ≤ C' := mul_le_mul' le_rfl h1le2
      · push Not at hηhalf
        have hanti : Metric.coveringNumber η A ≤ Metric.coveringNumber (1 / 2 : ℝ≥0) A :=
          Metric.coveringNumber_anti (le_of_lt hηhalf)
        have h1le_pow : (1 : ℝ≥0) ≤ η⁻¹ ^ (s' : ℝ) :=
          NNReal.one_le_rpow (one_le_inv₀ hη0 |>.mpr hη1) s'.coe_nonneg
        calc (Metric.coveringNumber η A : ℝ≥0∞)
            ≤ (Metric.coveringNumber (1 / 2 : ℝ≥0) A : ℝ≥0∞) := ENat.toENNReal_mono hanti
          _ ≤ ↑(4 * C * (2 : ℝ≥0) ^ (s : ℝ) * ((1 / 2 : ℝ≥0)⁻¹) ^ (s' : ℝ)) :=
              hle_half (1 / 2) (by positivity) le_rfl
          _ = ↑C' := by simp [C']
          _ ≤ ↑(C' * η⁻¹ ^ (s' : ℝ)) := by
              refine ENNReal.coe_le_coe.mpr ?_
              calc C' = C' * 1 := (mul_one _).symm
                _ ≤ C' * η⁻¹ ^ (s' : ℝ) := mul_le_mul' le_rfl h1le_pow
    have hle := Metric.upperBoxDim_le_of_hasBoxScaling hC'
    have : 1 + Metric.upperBoxDim A ≤ (s : ℝ≥0∞) := by
      calc 1 + Metric.upperBoxDim A ≤ 1 + (s' : ℝ≥0∞) := add_le_add le_rfl hle
        _ = (s : ℝ≥0∞) := by rw [← hs_eq, ENNReal.coe_add, ENNReal.coe_one, add_comm]
    exact lt_of_le_of_lt this hs

private lemma lowerBoxDim_prod_Icc_zero_one {X : Type*} [PseudoMetricSpace X] {A : Set X}
    (hAne : A.Nonempty) (hAbdd : Bornology.IsBounded A) :
    Metric.lowerBoxDim (A ×ˢ Icc (0 : ℝ) 1) = 1 + Metric.lowerBoxDim A := by
  have hBbdd : Bornology.IsBounded (Icc (0 : ℝ) 1) := isBounded_Icc 0 1
  have hPBbdd : Bornology.IsBounded (A ×ˢ Icc (0 : ℝ) 1) := hAbdd.prod hBbdd
  apply le_antisymm
  · refine le_of_forall_gt fun t ht => ?_
    have ht1 : (1 : ℝ≥0∞) < t := lt_of_le_of_lt le_self_add ht
    have hlt : Metric.lowerBoxDim A < t - 1 := by
      rcases eq_or_ne t ⊤ with rfl | htne
      · rw [ENNReal.top_sub ENNReal.one_ne_top, lt_top_iff_ne_top]
        intro htop
        rw [htop] at ht; simp at ht
      · have h1t : 1 + (t - 1) = t := add_tsub_cancel_of_le (le_of_lt ht1)
        exact (ENNReal.add_lt_add_iff_left ENNReal.one_ne_top).mp (h1t.symm ▸ ht)
    obtain ⟨s, hs, C, hC⟩ := Metric.exists_hasLowerBoxScaling_of_lowerBoxDim_lt hlt
    have hC' : Metric.HasLowerBoxScaling (3 * C) (s + 1) (A ×ˢ Icc (0 : ℝ) 1) := by
      rw [Metric.hasLowerBoxScaling_iff] at hC ⊢
      refine ⟨hPBbdd, fun δ hδ0 => ?_⟩
      obtain ⟨ε, hε0, hεle, hcov⟩ := hC.2 (lt_min hδ0 zero_lt_one)
      have hε1 : ε ≤ 1 := le_trans hεle (min_le_right _ _)
      refine ⟨ε, hε0, le_trans hεle (min_le_left _ _), ?_⟩
      calc (Metric.coveringNumber ε (A ×ˢ Icc (0 : ℝ) 1) : ℝ≥0∞)
          ≤ (Metric.coveringNumber ε A : ℝ≥0∞) *
              (Metric.coveringNumber ε (Icc (0 : ℝ) 1) : ℝ≥0∞) := by
            simpa only [ENat.toENNReal_mul] using
              ENat.toENNReal_mono (coveringNumber_prod_le ε A (Icc (0 : ℝ) 1))
        _ ≤ ↑(C * ε⁻¹ ^ (s : ℝ)) * ↑((3 : ℝ≥0) * ε⁻¹) :=
            mul_le_mul' hcov (coveringNumber_Icc_zero_one_le hε0 hε1)
        _ = ↑((3 * C) * ε⁻¹ ^ ((s + 1 : ℝ≥0) : ℝ)) := by
            rw [← ENNReal.coe_mul]; congr 1
            rw [NNReal.coe_add, NNReal.coe_one, NNReal.rpow_add (inv_pos.mpr hε0).ne',
              NNReal.rpow_one]
            ring
    have hle := Metric.lowerBoxDim_le_of_hasLowerBoxScaling hC'
    have hst : ((s + 1 : ℝ≥0) : ℝ≥0∞) < t := by
      rcases eq_or_ne t ⊤ with rfl | htne
      · exact ENNReal.coe_lt_top
      · have h1t : 1 + (t - 1) = t := add_tsub_cancel_of_le (le_of_lt ht1)
        rw [ENNReal.coe_add, ENNReal.coe_one, add_comm, ← h1t]
        exact (ENNReal.add_lt_add_iff_left ENNReal.one_ne_top).mpr hs
    exact lt_of_le_of_lt hle hst
  · refine le_of_forall_gt fun t ht => ?_
    obtain ⟨s, hs, C, hC⟩ := Metric.exists_hasLowerBoxScaling_of_lowerBoxDim_lt ht
    have h1le : (1 : ℝ≥0∞) ≤ Metric.lowerBoxDim (A ×ˢ Icc (0 : ℝ) 1) := by
      obtain ⟨a₀, ha₀⟩ := hAne
      have hiso : Isometry (fun y : ℝ => (a₀, y)) :=
        Isometry.of_dist_eq fun y₁ y₂ => by simp [Prod.dist_eq]
      have hbi : BiLipschitzOnWith 1 1 (fun y : ℝ => (a₀, y)) (Icc (0 : ℝ) 1) :=
        ⟨hiso.antilipschitzWith.antilipschitzOnWith, hiso.lipschitzWith.lipschitzOnWith⟩
      have hsub : (fun y : ℝ => (a₀, y)) '' Icc (0 : ℝ) 1 ⊆ A ×ˢ Icc (0 : ℝ) 1 := by
        rintro _ ⟨y, hy, rfl⟩; exact ⟨ha₀, hy⟩
      calc (1 : ℝ≥0∞) = Metric.lowerBoxDim (Icc (0 : ℝ) 1) := Metric.lowerBoxDim_Icc_zero_one.symm
        _ = Metric.lowerBoxDim ((fun y : ℝ => (a₀, y)) '' Icc (0 : ℝ) 1) :=
            hbi.lowerBoxDim_image.symm
        _ ≤ Metric.lowerBoxDim (A ×ˢ Icc (0 : ℝ) 1) := Metric.lowerBoxDim_mono hsub
    have h1le_s : (1 : ℝ≥0) ≤ s := by
      exact_mod_cast le_trans h1le (Metric.lowerBoxDim_le_of_hasLowerBoxScaling hC)
    let s' : ℝ≥0 := s - 1
    have hs_eq : s' + 1 = s := tsub_add_cancel_of_le h1le_s
    let C' : ℝ≥0 := 4 * C * (2 : ℝ≥0) ^ (s : ℝ)
    have hC' : Metric.HasLowerBoxScaling C' s' A := by
      rw [Metric.hasLowerBoxScaling_iff] at hC ⊢
      refine ⟨hAbdd, fun δ hδ0 => ?_⟩
      obtain ⟨ε, hε0, hεle, hcov⟩ := hC.2 (lt_min (half_pos hδ0) (by norm_num : (0 : ℝ≥0) < 1 / 4))
      let η : ℝ≥0 := 2 * ε
      have hη0 : 0 < η := by positivity
      have hηle : η ≤ δ := by
        have h1 : (ε : ℝ) ≤ (δ : ℝ) / 2 := by
          exact_mod_cast le_trans hεle (min_le_left _ _)
        exact_mod_cast (show 2 * (ε : ℝ) ≤ (δ : ℝ) by linarith)
      have h2ε_half : 2 * ε ≤ 1 / 2 := by
        have h1 : (ε : ℝ) ≤ 1 / 4 := by
          exact_mod_cast le_trans hεle (min_le_right _ _)
        exact_mod_cast (show 2 * (ε : ℝ) ≤ 1 / 2 by linarith)
      refine ⟨η, hη0, hηle, ?_⟩
      have hprod : (Metric.coveringNumber η A : ℝ≥0∞) *
          ENNReal.ofReal ((4 * (η : ℝ))⁻¹) ≤
          (Metric.coveringNumber ε (A ×ˢ Icc (0 : ℝ) 1) : ℝ≥0∞) := by
        calc (Metric.coveringNumber (2 * ε) A : ℝ≥0∞) *
              ENNReal.ofReal ((4 * (2 * (ε : ℝ)))⁻¹)
            ≤ (Metric.packingNumber (2 * ε) A : ℝ≥0∞) *
              (Metric.packingNumber (2 * ε) (Icc (0 : ℝ) 1) : ℝ≥0∞) := by
              refine mul_le_mul'
                (ENat.toENNReal_mono (Metric.coveringNumber_le_packingNumber _ _)) ?_
              simpa only [NNReal.coe_mul, NNReal.coe_ofNat] using
                packingNumber_Icc_zero_one_ge (ε := 2 * ε) (by positivity) h2ε_half
          _ ≤ (Metric.packingNumber (2 * ε) (A ×ˢ Icc (0 : ℝ) 1) : ℝ≥0∞) := by
              simpa only [ENat.toENNReal_mul] using
                ENat.toENNReal_mono (packingNumber_mul_le_prod (2 * ε) A (Icc (0 : ℝ) 1))
          _ ≤ (Metric.coveringNumber ε (A ×ˢ Icc (0 : ℝ) 1) : ℝ≥0∞) :=
              ENat.toENNReal_mono
                (le_trans (Metric.packingNumber_two_mul_le_externalCoveringNumber _ _)
                  (Metric.externalCoveringNumber_le_coveringNumber _ _))
      have hstep := le_trans hprod hcov
      have hinv_eq : ENNReal.ofReal ((4 * (η : ℝ))⁻¹) = ((4 * η : ℝ≥0)⁻¹ : ℝ≥0∞) := by
        rw [show ((4 * η : ℝ≥0)⁻¹ : ℝ≥0∞) = ↑((4 * η)⁻¹ : ℝ≥0) from
          (ENNReal.coe_inv (by positivity)).symm, ← ENNReal.ofReal_coe_nnreal]
        simp
      rw [hinv_eq] at hstep
      have hmul := mul_le_mul' hstep (le_refl ((4 * η : ℝ≥0) : ℝ≥0∞))
      rw [mul_assoc, ENNReal.inv_mul_cancel (by positivity) ENNReal.coe_ne_top, mul_one] at hmul
      calc (Metric.coveringNumber η A : ℝ≥0∞)
          ≤ ↑(C * ε⁻¹ ^ (s : ℝ)) * ↑(4 * η) := hmul
        _ = ↑(C' * η⁻¹ ^ (s' : ℝ)) := by
            rw [← ENNReal.coe_mul]; congr 1
            have hεinv : ε⁻¹ = 2 * η⁻¹ := by
              dsimp [η]
              rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ (two_ne_zero : (2 : ℝ≥0) ≠ 0), one_mul]
            rw [hεinv, NNReal.mul_rpow, ← hs_eq, NNReal.coe_add, NNReal.coe_one,
              NNReal.rpow_add (inv_pos.mpr hη0).ne', NNReal.rpow_one]
            have hηne : η ≠ 0 := hη0.ne'
            dsimp [C']
            calc C * ((2 : ℝ≥0) ^ (s' + 1 : ℝ) * (η⁻¹ ^ (s' : ℝ) * η⁻¹)) * (4 * η)
                = 4 * C * (2 : ℝ≥0) ^ ((s' : ℝ) + 1) * η⁻¹ ^ (s' : ℝ) * (η⁻¹ * η) := by ring
              _ = 4 * C * (2 : ℝ≥0) ^ ((s' : ℝ) + 1) * η⁻¹ ^ (s' : ℝ) := by
                  rw [inv_mul_cancel₀ hηne, mul_one]
              _ = 4 * C * (2 : ℝ≥0) ^ (s : ℝ) * η⁻¹ ^ (s' : ℝ) := by
                  rw [← hs_eq, NNReal.coe_add, NNReal.coe_one]
    have hle := Metric.lowerBoxDim_le_of_hasLowerBoxScaling hC'
    have : 1 + Metric.lowerBoxDim A ≤ (s : ℝ≥0∞) := by
      calc 1 + Metric.lowerBoxDim A ≤ 1 + (s' : ℝ≥0∞) := add_le_add le_rfl hle
        _ = (s : ℝ≥0∞) := by rw [← hs_eq, ENNReal.coe_add, ENNReal.coe_one, add_comm]
    exact lt_of_le_of_lt this hs

/-- Additive bivariate example `f(x, y) = W(x) + y` for any continuous `W : I → ℝ`: its
coordinate-axis restriction recovers `g(x) = W(x)`, its lower and upper box dimensions satisfy
`dim_B(𝒢(f)) = 1 + dim_B(𝒢(W))`, and every dimension satisfies `dim(𝒢(g)) ≤ dim(𝒢(f))`. -/
theorem example_4_13_additive {W : UnitCube 1 → ℝ} (hW : Continuous W) :
    let f : UnitCube 2 → ℝ := fun x =>
      W (UnitCube.ofFn (fun _ => x.1 0) (fun _ => x.2 0)) + x.1 1
    let g := axisRestrict (by omega : 0 < 2) f
    g = W ∧
    Metric.lowerBoxDim (graph f) = 1 + Metric.lowerBoxDim (graph W) ∧
    Metric.upperBoxDim (graph f) = 1 + Metric.upperBoxDim (graph W) ∧
    dimH (graph g) ≤ dimH (graph f) ∧
    Metric.lowerBoxDim (graph g) ≤ Metric.lowerBoxDim (graph f) ∧
    Metric.upperBoxDim (graph g) ≤ Metric.upperBoxDim (graph f) := by
  intro f g
  have hgW : g = W := by
    funext x
    have h0 : (axisEmbed (by omega : 0 < 2) x).1 0 = x.1 0 :=
      axisEmbed_apply_zero (by omega : 0 < 2) x
    have h1 : (axisEmbed (by omega : 0 < 2) x).1 1 = 0 :=
      axisEmbed_apply_of_ne (by omega : 0 < 2) x (by decide)
    simp only [g, axisRestrict_apply, f, h1, add_zero]
    congr 1; ext k; fin_cases k; rw [UnitCube.ofFn_apply]; exact h0
  let Φ : ((EuclideanSpace ℝ (Fin 1) × ℝ) × ℝ) ≃L[ℝ] (EuclideanSpace ℝ (Fin 2) × ℝ) :=
    LinearEquiv.toContinuousLinearEquiv
      { toFun := fun p => (WithLp.toLp 2 ![p.1.1 0, p.2], p.1.2 + p.2)
        invFun := fun q => ((WithLp.toLp 2 ![q.1 0], q.2 - q.1 1), q.1 1)
        map_add' := fun p₁ p₂ => by
          ext k
          · fin_cases k <;> simp
          · simp; ring
        map_smul' := fun c p => by
          ext k
          · fin_cases k <;> simp
          · simp; ring
        left_inv := fun p => by
          ext k
          · fin_cases k; simp
          · simp
          · simp
        right_inv := fun q => by
          ext k
          · fin_cases k <;> simp
          · simp }
  have hbi : ∃ K₁ K₂ : ℝ≥0, BiLipschitzOnWith K₁ K₂ Φ Set.univ :=
    ⟨‖Φ.symm.toContinuousLinearMap‖₊, ‖Φ.toContinuousLinearMap‖₊,
      Φ.antilipschitzWith.antilipschitzOnWith,
      Φ.toContinuousLinearMap.lipschitzWith.lipschitzOnWith⟩
  have himg : Φ '' (graph W ×ˢ Icc (0 : ℝ) 1) = graph f := by
    ext ⟨v, z⟩
    simp only [mem_image, mem_prod, mem_graph_iff]
    constructor
    · rintro ⟨⟨⟨u, w⟩, y⟩, ⟨⟨x₁, hxw⟩, hy⟩, hΦ⟩
      have hu : u = x₁.1 := congrArg Prod.fst hxw
      have hw : w = W x₁ := congrArg Prod.snd hxw
      let x₂ : UnitCube 2 := UnitCube.ofFn ![x₁.1 0, y] fun k => by
        fin_cases k
        · exact x₁.2 0
        · exact hy
      refine ⟨x₂, ?_⟩
      rw [← hΦ]
      apply Prod.ext
      · ext k; fin_cases k <;> simp [Φ, x₂, hu]
      · simp only [Φ, LinearEquiv.coe_toContinuousLinearEquiv',
          LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, f, hw]
        have hx1 : UnitCube.ofFn (fun _ : Fin 1 => x₂.1 0) (fun _ => x₂.2 0) = x₁ := by
          ext k; fin_cases k; simp [x₂]
        rw [hx1]; simp [x₂]
    · rintro ⟨x₂, hxz⟩
      let x₁ : UnitCube 1 := UnitCube.ofFn (fun _ => x₂.1 0) (fun _ => x₂.2 0)
      refine ⟨((x₁.1, W x₁), x₂.1 1), ⟨⟨x₁, rfl⟩, x₂.2 1⟩, ?_⟩
      rw [hxz]
      apply Prod.ext
      · ext k; fin_cases k <;> simp [Φ, x₁]
      · simp [Φ, f, x₁]
  obtain ⟨K₁, K₂, hΦbi⟩ := hbi
  have hlo : Metric.lowerBoxDim (graph f) = 1 + Metric.lowerBoxDim (graph W) := by
    rw [← himg, (hΦbi.mono (subset_univ _)).lowerBoxDim_image,
      lowerBoxDim_prod_Icc_zero_one (graph_nonempty W) (isBounded_graph hW)]
  have hup : Metric.upperBoxDim (graph f) = 1 + Metric.upperBoxDim (graph W) := by
    rw [← himg, (hΦbi.mono (subset_univ _)).upperBoxDim_image,
      upperBoxDim_prod_Icc_zero_one (graph_nonempty W) (isBounded_graph hW)]
  have hmono := dim_graph_axisRestrict_le (by omega : 0 < 2) f
  exact ⟨hgW, hlo, hup, hmono.1, hmono.2.1, hmono.2.2⟩

/-- Product example `f(x, y) = W(x) * y`: its coordinate-axis restriction vanishes identically
and therefore has graph dimension `1`. -/
theorem example_4_13_product_zero (W : UnitCube 1 → ℝ) :
    let f : UnitCube 2 → ℝ := fun x =>
      W (UnitCube.ofFn (fun _ => x.1 0) (fun _ => x.2 0)) * x.1 1
    let g := axisRestrict (by omega : 0 < 2) f
    g = 0 ∧
    dimH (graph g) = 1 ∧ Metric.lowerBoxDim (graph g) = 1 ∧ Metric.upperBoxDim (graph g) = 1 := by
  intro f g
  have hg0 : g = 0 := by
    funext x
    have h1 : (axisEmbed (by omega : 0 < 2) x).1 1 = 0 :=
      axisEmbed_apply_of_ne (by omega : 0 < 2) x (by decide)
    simp only [g, axisRestrict_apply, f, h1, mul_zero, Pi.zero_apply]
  have hg_hold : HolderWith 0 1 g := hg0 ▸ HolderWith.zero
  obtain ⟨h1, h2, h3, h4⟩ := upperBoxDim_graph_le_of_holder_one zero_lt_one le_rfl hg_hold
  have htop : ENNReal.ofReal (2 - ((1 : ℝ≥0) : ℝ)) = (1 : ℝ≥0∞) := by norm_num
  rw [htop] at h4
  exact ⟨hg0,
    le_antisymm (le_trans h2 (le_trans h3 h4)) h1,
    le_antisymm (le_trans h3 h4) (le_trans h1 h2),
    le_antisymm h4 (le_trans h1 (le_trans h2 h3))⟩

/-! ### Hölder Regularity and Dimension Bounds for Axis-Restricted `α`-Fractal Functions -/

/-- Under the multivariate Hölder hypotheses, the axis-restricted `α`-fractal function
`g^α = (axisAlphaData hq A).alphaFractal` is `σ`-Hölder continuous and its graph satisfies
`1 ≤ dim_H ≤ lowerBoxDim ≤ upperBoxDim ≤ 2 - σ`. -/
theorem theorem_4_14_axis_restriction_holder_and_dim {q : ℕ} {M : Fin q → ℕ} {Δ : GridNet q M}
    (hq : 0 < q) (A : AlphaFractalData (affineContractionNet Δ))
    {σ : ℝ≥0} (hσ₀ : (0 : ℝ≥0) < σ) (hσ₁ : σ ≤ 1)
    (fH αH sH : TauCeti.HolderSpace σ (UnitCube q) ℝ)
    (hf : (fH : UnitCube q → ℝ) = A.f)
    (hα : (αH : UnitCube q → ℝ) = A.alpha)
    (hs : (sH : UnitCube q → ℝ) = A.s)
    (hmax : max (‖A.alpha‖ / (minAffineWidth hq Δ) ^ (σ : ℝ)) ‖αH‖ < 1) :
    let gAlpha := (axisAlphaData hq A).alphaFractal
    MemHolder σ (gAlpha : UnitCube 1 → ℝ) ∧
    (∃ gH : TauCeti.HolderSpace σ (UnitCube 1) ℝ, (gH : UnitCube 1 → ℝ) = gAlpha) ∧
    ((1 : ℝ≥0∞) ≤ dimH (graph gAlpha) ∧
      dimH (graph gAlpha) ≤ Metric.lowerBoxDim (graph gAlpha) ∧
      Metric.lowerBoxDim (graph gAlpha) ≤ Metric.upperBoxDim (graph gAlpha) ∧
      Metric.upperBoxDim (graph gAlpha) ≤ ENNReal.ofReal (2 - (σ : ℝ))) := by
  intro gAlpha
  have h49 := theorem_4_9_holder_and_dim hq A hσ₀ hσ₁ fH αH sH hf hα hs hmax
  have h412 := theorem_4_12_axis_restriction hq A
  have hhold_f := memHolder_iff_holderWith.mp h49.1
  have hhold_g : HolderWith (nnHolderNorm σ (A.alphaFractal : UnitCube q → ℝ)) σ
      (gAlpha : UnitCube 1 → ℝ) := by
    refine holderWith_of_dist_le fun x y => ?_
    have hfun : (gAlpha : UnitCube 1 → ℝ) = axisRestrict hq A.alphaFractal := h412.1.symm
    rw [hfun, axisRestrict_apply, axisRestrict_apply, ← (isometry_axisEmbed hq).dist_eq x y]
    exact hhold_f.dist_le (axisEmbed hq x) (axisEmbed hq y)
  have hmem_g : MemHolder σ (gAlpha : UnitCube 1 → ℝ) := hhold_g.memHolder
  let gB : UnitCube 1 →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact gAlpha
  have hgB_coe : (gB : UnitCube 1 → ℝ) = gAlpha :=
    funext fun x => BoundedContinuousFunction.mkOfCompact_apply gAlpha x
  let gH : TauCeti.HolderSpace σ (UnitCube 1) ℝ :=
    TauCeti.HolderSpace.ofBoundedContinuousFunction gB (hgB_coe.symm ▸ hmem_g)
  have hgH_coe : (gH : UnitCube 1 → ℝ) = gAlpha := by
    funext x
    rw [TauCeti.HolderSpace.ofBoundedContinuousFunction_apply]
    exact BoundedContinuousFunction.mkOfCompact_apply gAlpha x
  exact ⟨hmem_g, ⟨gH, hgH_coe⟩, upperBoxDim_graph_le_of_holder_one hσ₀ hσ₁ hhold_g⟩

end

end Papers.arxiv_2206_13186
