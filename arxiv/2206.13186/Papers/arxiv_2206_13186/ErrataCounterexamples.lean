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
public import Papers.arxiv_2206_13186.BoxDimensionBounds
public import Papers.arxiv_2206_13186.HolderAndRestrictions
public import Papers.arxiv_2206_13186.FractionalIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Set.Card
import Mathlib.Topology.Order.IntermediateValue

/-!
# Genuine-Carrier Counterexamples for Errata 1-5

This module constructs explicit counterexamples on the canonical carriers of the formalization
(`GridPartition`, `UnitCube`, `uniformAffineNet`, `AlphaFractalData`, `oscillation`, `dimH`,
`Metric.upperBoxDim`, `affineSlope`, and `affineMap`) for each of the five mathematical
discrepancies documented in `README.md#formalization-notes`.

## Main results
* `printedNote32Map` and `erratum_1_note_3_2_counterexample`: the printed affine intercept
  formula violates endpoint interpolation and subinterval invariance.
* `erratum_2_eq_3_5_counterexample`: evaluating `α` at `Q_i(x)` instead of `x` breaks the
  self-referential functional equation for non-constant `α`.
* `erratum_3_lemma_4_6_counterexample`: dividing by the largest subdivision count `M_1` instead
  of the smallest violates the one-step oscillation inequality.
* `erratum_4a_theorem_4_7_i_counterexample` and `erratum_4b_theorem_4_7_iii_counterexample`:
  the printed upper box dimension bounds in parts (i) and (iii) fail on anisotropic grids.
* `erratum_5_theorem_5_2_even_index_domain_obstruction`: negative affine slopes on even 1-based
  sub-intervals obstruct real fractional powers and reverse integration limits.
-/

namespace Papers.arxiv_2206_13186

open scoped NNReal ENNReal
open Set Metric ContinuousMap

public section

private lemma holderWith_of_dist_le {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {K σ : ℝ≥0} {f : X → Y} (h : ∀ x y, dist (f x) (f y) ≤ (K : ℝ) * (dist x y) ^ (σ : ℝ)) :
    HolderWith K σ f := fun x y => by
  rw [edist_dist, edist_dist, ENNReal.ofReal_rpow_of_nonneg dist_nonneg σ.coe_nonneg,
    ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul K.coe_nonneg]
  exact ENNReal.ofReal_le_ofReal (h x y)

private lemma holderWith_const_one {q : ℕ} (c : ℝ) (K : ℝ≥0) :
    HolderWith K 1 (ContinuousMap.const (UnitCube q) c : UnitCube q → ℝ) :=
  holderWith_of_dist_le fun _ _ => by
    simp only [ContinuousMap.const_apply, dist_self, NNReal.coe_one, Real.rpow_one]
    exact mul_nonneg K.coe_nonneg dist_nonneg

private lemma continuous_unitCube_coord {q : ℕ} (k : Fin q) :
    Continuous (fun x : UnitCube q => x.1 k) :=
  (PiLp.continuous_apply 2 (fun _ : Fin q => ℝ) k).comp continuous_subtype_val

private lemma one_le_abs_nat_sub {a b : ℕ} (h : a ≠ b) : (1 : ℝ) ≤ |(a : ℝ) - (b : ℝ)| := by
  rcases lt_or_gt_of_ne h with hlt | hgt
  · rw [abs_sub_comm, abs_of_pos (sub_pos.mpr (Nat.cast_lt.mpr hlt))]
    have : (a : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
    linarith
  · rw [abs_of_pos (sub_pos.mpr (Nat.cast_lt.mpr hgt))]
    have : (b : ℝ) + 1 ≤ (a : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
    linarith

/-! ### Erratum 1: Printed Affine Formula in Note 3.2 -/

/-- The affine map formula printed with swapped intercept nodes `x_{i+1} x_M - x_i x_0`
(for odd 1-based index, i.e. `Even i.val`) and `x_i x_M - x_{i+1} x_0` (for even 1-based index). -/
noncomputable def printedNote32Map {M : ℕ} (P : GridPartition M) (i : Fin M) (x : ℝ) : ℝ :=
  let den := P.node ⟨M, Nat.lt_succ_self M⟩ - P.node 0
  if Even i.val then
    ((P.node i.succ - P.node i.castSucc) / den) * x +
      (P.node i.succ * P.node ⟨M, Nat.lt_succ_self M⟩ - P.node i.castSucc * P.node 0) / den
  else
    ((P.node i.castSucc - P.node i.succ) / den) * x +
      (P.node i.castSucc * P.node ⟨M, Nat.lt_succ_self M⟩ - P.node i.succ * P.node 0) / den

lemma printedNote32Map_def {M : ℕ} (P : GridPartition M) (i : Fin M) (x : ℝ) :
    printedNote32Map P i x =
      let den := P.node ⟨M, Nat.lt_succ_self M⟩ - P.node 0
      if Even i.val then
        ((P.node i.succ - P.node i.castSucc) / den) * x +
          (P.node i.succ * P.node ⟨M, Nat.lt_succ_self M⟩ - P.node i.castSucc * P.node 0) / den
      else
        ((P.node i.castSucc - P.node i.succ) / den) * x +
          (P.node i.castSucc * P.node ⟨M, Nat.lt_succ_self M⟩ -
            P.node i.succ * P.node 0) / den := by
  rfl

/-- Counterexample showing that the printed affine formula fails both endpoint interpolation
at `0` and invariance of the subinterval `[0, 1/2]` on the uniform two-piece partition. -/
theorem erratum_1_note_3_2_counterexample :
    let P := uniformPartition 2 (by omega)
    let i : Fin 2 := ⟨0, by omega⟩
    printedNote32Map P i 0 ≠ P.node (etaParity i 0) ∧
      printedNote32Map P i 1 ∉ P.subinterval i := by
  intro P i
  have he : Even i.val := ⟨0, rfl⟩
  have h0 : printedNote32Map P i 0 = 1 / 2 := by
    rw [printedNote32Map_def, ite_eq_left_iff.mpr fun h => absurd he h]; simp [P, i]
  have h1 : printedNote32Map P i 1 = 1 := by
    rw [printedNote32Map_def, ite_eq_left_iff.mpr fun h => absurd he h]; simp [P, i]; norm_num
  refine ⟨by rw [h0, etaParity_zero_of_even he]; simp [P, i], ?_⟩
  rw [h1, GridPartition.mem_subinterval_iff]
  simp only [P, i, uniformPartition_node, Fin.val_castSucc, Fin.val_succ, Nat.cast_zero,
    Nat.cast_ofNat, zero_div, not_and_or, not_le]
  right; norm_num

/-! ### Erratum 2: Scaling Argument in the Self-Referential Equation -/

/-- Counterexample showing that evaluating the scaling function `α` at `u_i⁻¹(x)` instead of `x`
violates the self-referential equation of an `α`-fractal function when `α` is non-constant. -/
theorem erratum_2_eq_3_5_counterexample :
    let M : Fin 1 → ℕ := fun _ => 2
    let hM : ∀ k, 2 ≤ M k := fun _ => le_rfl
    let Δ := uniformNet M hM
    let U := uniformAffineNet M hM
    ∃ (A : AlphaFractalData U) (i : MultiIdx M) (x : UnitCube 1),
      x ∈ Δ.cellBox i ∧
      A.alphaFractal x ≠
        A.f x + A.alpha (U.invBox i x) * (A.alphaFractal (U.invBox i x) - A.s (U.invBox i x)) := by
  intro M hM Δ U
  let f : C(UnitCube 1, ℝ) :=
    ⟨fun x => x.1 0 * (1 - x.1 0),
      (continuous_unitCube_coord 0).mul (continuous_const.sub (continuous_unitCube_coord 0))⟩
  let alpha : C(UnitCube 1, ℝ) :=
    ⟨fun x => (1 / 2 : ℝ) * x.1 0, continuous_const.mul (continuous_unitCube_coord 0)⟩
  let s : C(UnitCube 1, ℝ) := ContinuousMap.const (UnitCube 1) 0
  have hnorm : ‖alpha‖ < 1 := by
    have hle : ‖alpha‖ ≤ (1 / 2 : ℝ) :=
      (ContinuousMap.norm_le alpha (by norm_num)).mpr fun x => by
        change |(1 / 2 : ℝ) * x.1 0| ≤ 1 / 2
        rw [abs_of_nonneg (by nlinarith [(x.2 0).1])]; linarith [(x.2 0).2]
    linarith
  have hcorn : ∀ j : NodeIdx M, IsCornerIdx j → s (Δ.gridPoint j) = f (Δ.gridPoint j) := by
    intro j hj
    rw [isCornerIdx_def] at hj
    change (0 : ℝ) = (Δ.gridPoint j).1 0 * (1 - (Δ.gridPoint j).1 0)
    rw [GridNet.gridPoint_apply, uniformNet_part, uniformPartition_node]
    rcases hj 0 with h0 | h2
    · rw [h0]; norm_num
    · rw [h2]; simp [M]
  let A : AlphaFractalData U :=
    { f := f, alpha := alpha, s := s, norm_alpha_lt_one := hnorm, s_eq_f_on_corners := hcorn }
  let i₀ : MultiIdx M := fun _ => ⟨0, by decide⟩
  let x : UnitCube 1 := UnitCube.ofFn (fun _ => (1 / 4 : ℝ)) (fun _ => by norm_num)
  have hx : x ∈ Δ.cellBox i₀ := by
    rw [GridNet.mem_cellBox_iff]; intro k; rw [Fin.eq_zero k]
    rw [GridPartition.mem_subinterval_iff, uniformNet_part, uniformPartition_node,
      uniformPartition_node, UnitCube.ofFn_apply]
    simp [i₀, M]; norm_num
  have hinv : U.invBox i₀ x = Δ.gridPoint (fun _ => ⟨1, by decide⟩) := by
    ext k; rw [Fin.eq_zero k]
    rw [U.invBox_apply_of_mem hx 0, GridNet.gridPoint_apply]
    dsimp only [U, Δ]
    rw [uniformAffineNet_def, affineContractionNet_coord, affineContractionMap_invFun,
      affineIntercept_def, affineSlope_def, uniformNet_part]
    have he : Even (i₀ 0).val := ⟨0, rfl⟩
    rw [ite_eq_left_iff.mpr fun h => absurd he h, ite_eq_left_iff.mpr fun h => absurd he h]
    simp [x, i₀, M]; norm_num
  have hval_inv : A.alphaFractal (U.invBox i₀ x) = 1 / 4 := by
    rw [hinv, A.alphaFractal_interpolates]
    change (Δ.gridPoint (fun _ => ⟨1, by decide⟩)).1 0 *
      (1 - (Δ.gridPoint (fun _ => ⟨1, by decide⟩)).1 0) = 1 / 4
    rw [GridNet.gridPoint_apply, uniformNet_part, uniformPartition_node]; simp [M]; norm_num
  have hval_x : A.alphaFractal x = 7 / 32 := by
    rw [A.alphaFractal_selfRef i₀ hx, hval_inv]
    change x.1 0 * (1 - x.1 0) + ((1 / 2 : ℝ) * x.1 0) * ((1 / 4 : ℝ) - 0) = 7 / 32
    simp [x]; norm_num
  have hrhs : A.f x + A.alpha (U.invBox i₀ x) *
      (A.alphaFractal (U.invBox i₀ x) - A.s (U.invBox i₀ x)) = 1 / 4 := by
    rw [hval_inv, hinv]
    change x.1 0 * (1 - x.1 0) +
      ((1 / 2 : ℝ) * (Δ.gridPoint (fun _ => ⟨1, by decide⟩)).1 0) * ((1 / 4 : ℝ) - 0) = 1 / 4
    rw [GridNet.gridPoint_apply, uniformNet_part, uniformPartition_node]; simp [x, M]; norm_num
  exact ⟨A, i₀, x, hx, by rw [hval_x, hrhs]; norm_num⟩

/-! ### Erratum 3: Anisotropic Subdivision Ordering in the One-Step Oscillation Bound -/

/-- Counterexample showing that using the largest subdivision count `M 0 = 100` instead of the
smallest `M 1 = 2` violates the one-step oscillation bound when `M 1 < M 0`, with strictly
positive Hölder constants `K_f = K_α = K_s = 1` (`K^* = 1 * (‖f‖_∞ + ‖s‖_∞) + 1 = 3`). -/
theorem erratum_3_lemma_4_6_counterexample :
    let M : Fin 2 → ℕ := ![100, 2]
    let hM : ∀ k, 2 ≤ M k := fun k => by fin_cases k <;> decide
    let U := uniformAffineNet M hM
    M 1 < M 0 ∧
    ∃ (A : AlphaFractalData U) (i : MultiIdx M),
      HolderWith 1 1 (A.f : UnitCube 2 → ℝ) ∧
      HolderWith 1 1 (A.alpha : UnitCube 2 → ℝ) ∧
      HolderWith 1 1 (A.s : UnitCube 2 → ℝ) ∧
      A.alphaFractal = A.f ∧
      alphaBar A i = 0 ∧
      ‖A.f‖ = 1 ∧
      ‖A.s‖ = 1 ∧
      oscillation (fun x => A.alphaH i (x, A.alphaFractal x)) Set.univ = 1 / 2 ∧
      let K_star := (1 : ℝ) * (‖A.f‖ + ‖A.s‖) + 1
      alphaBar A i * oscillation A.alphaFractal Set.univ +
        ((K_star / (M 0 : ℝ) ^ (1 : ℝ) + alphaBar A i * 1 / (M 0 : ℝ) ^ (0 : ℝ)) *
          (2 : ℝ) ^ ((1 : ℝ) / 2)) <
        oscillation (fun x => A.alphaH i (x, A.alphaFractal x)) Set.univ := by
  intro M hM U
  have hMlt : M 1 < M 0 := by decide
  let f : C(UnitCube 2, ℝ) := ⟨fun x => x.1 1, continuous_unitCube_coord 1⟩
  let alpha : C(UnitCube 2, ℝ) := ContinuousMap.const (UnitCube 2) 0
  have hnorm : ‖alpha‖ < 1 := by
    have hle : ‖alpha‖ ≤ 0 := (ContinuousMap.norm_le alpha le_rfl).mpr fun _ => by simp [alpha]
    linarith
  let A : AlphaFractalData U :=
    { f := f, alpha := alpha, s := f, norm_alpha_lt_one := hnorm,
      s_eq_f_on_corners := fun _ _ => rfl }
  have hf_hold : HolderWith 1 1 (A.f : UnitCube 2 → ℝ) :=
    holderWith_of_dist_le fun x y => by
      simp only [NNReal.coe_one, one_mul, Real.rpow_one, Real.dist_eq]
      exact UnitCube.abs_sub_le_dist x y 1
  have hnorm_f : ‖A.f‖ = 1 := by
    apply le_antisymm
    · refine (ContinuousMap.norm_le A.f zero_le_one).mpr fun x => ?_
      change |x.1 1| ≤ 1
      rw [abs_of_nonneg (x.2 1).1]
      exact (x.2 1).2
    · let y₀ : UnitCube 2 := UnitCube.ofFn (fun _ => 1) (fun _ => mem_Icc.mpr ⟨zero_le_one, le_rfl⟩)
      have h1 : ‖A.f y₀‖ ≤ ‖A.f‖ := ContinuousMap.norm_coe_le_norm A.f y₀
      have hval : ‖A.f y₀‖ = 1 := by
        change |(y₀.1 1)| = 1
        dsimp only [y₀]
        rw [UnitCube.ofFn_apply, abs_one]
      linarith
  have hAf : A.alphaFractal = A.f :=
    (A.alphaFractal_unique_of_selfRef fun i x _ => by
      change A.f x = A.f x + (0 : ℝ) * (A.f (U.invBox i x) - A.f (U.invBox i x)); ring).symm
  let i₀ : MultiIdx M := fun k => ⟨0, by fin_cases k <;> decide⟩
  have hαbar : alphaBar A i₀ = 0 := by
    rw [alphaBar_def]
    have himg : ((fun x => |A.alpha x|) '' (uniformNet M hM).cellBox i₀) = {0} := by
      ext r; simp only [mem_image, mem_singleton_iff]
      exact ⟨by rintro ⟨x, _, rfl⟩; simp [A, alpha],
        by rintro rfl; exact ⟨U.mapBox i₀ (UnitCube.origin 2), U.mapBox_mem_cellBox i₀ _,
          by simp [A, alpha]⟩⟩
    rw [himg, csSup_singleton]
  have hH_eq : ∀ x : UnitCube 2, A.alphaH i₀ (x, A.alphaFractal x) = (1 / 2 : ℝ) * x.1 1 := by
    intro x
    rw [A.alphaH_apply]
    change (U.mapBox i₀ x).1 1 + (0 : ℝ) * _ = (1 / 2 : ℝ) * x.1 1
    rw [zero_mul, add_zero, U.mapBox_apply, uniformAffineNet_toFun, affineMap_apply,
      affineSlope_def, affineIntercept_def]
    have he : Even (i₀ 1).val := ⟨0, rfl⟩
    rw [ite_eq_left_iff.mpr fun h => absurd he h, ite_eq_left_iff.mpr fun h => absurd he h]
    simp only [uniformPartition_node, Fin.val_succ, Fin.val_castSucc]
    simp only [i₀, M, Matrix.cons_val_one, Matrix.cons_val_zero, Nat.cast_zero, Nat.cast_ofNat]
    push_cast; ring
  have hosc : oscillation (fun x => A.alphaH i₀ (x, A.alphaFractal x)) Set.univ = 1 / 2 := by
    apply le_antisymm
    · refine oscillation_le (by norm_num) fun x _ y _ => ?_
      rw [hH_eq x, hH_eq y,
        show (1 / 2 : ℝ) * x.1 1 - (1 / 2 : ℝ) * y.1 1 = (1 / 2 : ℝ) * (x.1 1 - y.1 1) by ring,
        abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      have habs : |x.1 1 - y.1 1| ≤ 1 :=
        abs_le.mpr ⟨by linarith [(x.2 1).1, (y.2 1).2], by linarith [(x.2 1).2, (y.2 1).1]⟩
      linarith
    · have hbdd : BddAbove {r : ℝ | ∃ x ∈ (Set.univ : Set (UnitCube 2)),
          ∃ y ∈ (Set.univ : Set (UnitCube 2)),
            r = |A.alphaH i₀ (x, A.alphaFractal x) - A.alphaH i₀ (y, A.alphaFractal y)|} :=
        bddAbove_oscillation_set_of_bounded (B := 1) fun x _ => by
          rw [hH_eq x, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
            abs_of_nonneg (x.2 1).1]
          linarith [(x.2 1).2]
      let x₀ : UnitCube 2 := UnitCube.origin 2
      let y₀ : UnitCube 2 := UnitCube.ofFn (fun _ => 1) (fun _ => mem_Icc.mpr ⟨zero_le_one, le_rfl⟩)
      have hdiff : |A.alphaH i₀ (y₀, A.alphaFractal y₀) - A.alphaH i₀ (x₀, A.alphaFractal x₀)| =
          1 / 2 := by
        rw [hH_eq y₀, hH_eq x₀]
        dsimp only [x₀, y₀]
        rw [UnitCube.ofFn_apply, UnitCube.origin_apply]; norm_num
      exact hdiff ▸ abs_sub_le_oscillation hbdd (mem_univ y₀) (mem_univ x₀)
  have hlt : alphaBar A i₀ * oscillation A.alphaFractal Set.univ +
      ((((1 : ℝ) * (‖A.f‖ + ‖A.s‖) + 1) / (M 0 : ℝ) ^ (1 : ℝ) +
          alphaBar A i₀ * 1 / (M 0 : ℝ) ^ (0 : ℝ)) *
        (2 : ℝ) ^ ((1 : ℝ) / 2)) <
      oscillation (fun x => A.alphaH i₀ (x, A.alphaFractal x)) Set.univ := by
    rw [hαbar, hosc, hnorm_f,
      show (M 0 : ℝ) = 100 by simp [M], Real.rpow_one, ← Real.sqrt_eq_rpow]
    have hsqrt : √(2 : ℝ) < 16 := by
      have hsq : √(2 : ℝ) ^ 2 < (16 : ℝ) ^ 2 := by
        rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
      nlinarith [Real.sqrt_nonneg 2]
    linarith
  have hα_hold : HolderWith 1 1 (A.alpha : UnitCube 2 → ℝ) := by
    intro x y; simp [A, alpha]
  exact ⟨hMlt, A, i₀, hf_hold, hα_hold, hf_hold, hAf, hαbar, hnorm_f, hnorm_f,
    hosc, hlt⟩

/-! ### Erratum 4a: Anisotropic Upper Bound Failure in Part (i) -/

/-- Counterexample showing that on an anisotropic net with `M = ![2, 3]` and `M_v = 4`, the
printed upper bound `1 + log(γ̄) / log(M_v)` drops strictly below the Hausdorff dimension `2`
of the graph even when `1 / M_0 < α_min`. -/
theorem erratum_4a_theorem_4_7_i_counterexample :
    let M : Fin 2 → ℕ := ![2, 3]
    let M_v : ℕ := 4
    let hM : ∀ k, 2 ≤ M k := fun k => by fin_cases k <;> decide
    let U := uniformAffineNet M hM
    (2 ≤ M 0 ∧ M 0 < M 1 ∧ M 1 < M_v) ∧
    ∃ A : AlphaFractalData U,
      HolderWith 1 1 (A.f : UnitCube 2 → ℝ) ∧
      HolderWith 1 1 (A.alpha : UnitCube 2 → ℝ) ∧
      HolderWith 1 1 (A.s : UnitCube 2 → ℝ) ∧
      1 / (M 0 : ℝ) ^ (1 : ℝ) < alphaMin A ∧
      gammaBar A = 18 / 5 ∧
      ENNReal.ofReal (1 + Real.log (gammaBar A) / Real.log (M_v : ℝ)) <
        dimH (graph A.alphaFractal) ∧
      ENNReal.ofReal (1 + Real.log (gammaBar A) / Real.log (M_v : ℝ)) <
        Metric.upperBoxDim (graph A.alphaFractal) := by
  intro M M_v hM U
  have hord : 2 ≤ M 0 ∧ M 0 < M 1 ∧ M 1 < M_v := by decide
  let f : C(UnitCube 2, ℝ) := ContinuousMap.const (UnitCube 2) 0
  let alpha : C(UnitCube 2, ℝ) := ContinuousMap.const (UnitCube 2) (3 / 5 : ℝ)
  have hnorm : ‖alpha‖ < 1 := by
    have hle : ‖alpha‖ ≤ (3 / 5 : ℝ) :=
      (ContinuousMap.norm_le alpha (by norm_num)).mpr fun _ => by simp [alpha]
    linarith
  let A : AlphaFractalData U :=
    { f := f, alpha := alpha, s := f, norm_alpha_lt_one := hnorm,
      s_eq_f_on_corners := fun _ _ => rfl }
  have hmin : alphaMin A = 3 / 5 := by
    rw [alphaMin_def]
    have himg : ((fun x => |A.alpha x|) '' (Set.univ : Set (UnitCube 2))) = {3 / 5} := by
      ext r; simp only [mem_image, mem_univ, true_and, mem_singleton_iff]
      exact ⟨by rintro ⟨_, rfl⟩; simp [A, alpha]; norm_num,
        by rintro rfl; exact ⟨UnitCube.origin 2, by simp [A, alpha]; norm_num⟩⟩
    rw [himg, csInf_singleton]
  have hbar : ∀ i : MultiIdx M, alphaBar A i = 3 / 5 := fun i => by
    rw [alphaBar_def]
    have himg : ((fun x => |A.alpha x|) '' (uniformNet M hM).cellBox i) = {3 / 5} := by
      ext r; simp only [mem_image, mem_singleton_iff]
      exact ⟨by rintro ⟨_, _, rfl⟩; simp [A, alpha]; norm_num,
        by rintro rfl; exact ⟨U.mapBox i (UnitCube.origin 2), U.mapBox_mem_cellBox i _,
          by simp [A, alpha]; norm_num⟩⟩
    rw [himg, csSup_singleton]
  have hgamma : gammaBar A = 18 / 5 := by
    rw [gammaBar_def]; simp_rw [hbar]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_pi, Fin.prod_univ_two,
      Fintype.card_fin, Fintype.card_fin]
    simp [M]; norm_num
  have hmin_gt : 1 / (M 0 : ℝ) ^ (1 : ℝ) < alphaMin A := by
    rw [hmin, Real.rpow_one]; simp [M]; norm_num
  have hlt_two : 1 + Real.log (gammaBar A) / Real.log (M_v : ℝ) < 2 := by
    rw [hgamma]
    have hdiv_lt : Real.log (18 / 5 : ℝ) / Real.log (M_v : ℝ) < 1 :=
      (div_lt_one (Real.log_pos (by simp [M_v]))).mpr
        (Real.log_lt_log (by norm_num) (by simp [M_v]; norm_num))
    linarith
  have hdimH : ENNReal.ofReal (1 + Real.log (gammaBar A) / Real.log (M_v : ℝ)) <
      dimH (graph A.alphaFractal) := by
    have hlt_enn : ENNReal.ofReal (1 + Real.log (gammaBar A) / Real.log (M_v : ℝ)) <
        (2 : ℝ≥0∞) := by
      simpa using (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr hlt_two
    exact lt_of_lt_of_le hlt_enn (lemma_4_1_dimH_graph_ge (q := 2))
  exact ⟨hord, A, holderWith_const_one 0 1, holderWith_const_one (3 / 5) 1,
    holderWith_const_one 0 1, hmin_gt, hgamma, hdimH,
    lt_of_lt_of_le hdimH (le_trans (Metric.dimH_le_lowerBoxDim _)
      (Metric.lowerBoxDim_le_upperBoxDim _))⟩

/-! ### Erratum 4b: Anisotropic Upper Bound Failure in Part (iii) -/

private def tentFun (t : ℝ) : ℝ := min t (1 - t)

private lemma abs_tentFun_sub_le (u v : ℝ) : |tentFun u - tentFun v| ≤ |u - v| := by
  dsimp only [tentFun]
  rcases le_total u (1 - u) with hu | hu <;> rcases le_total v (1 - v) with hv | hv
  · rw [min_eq_left hu, min_eq_left hv]
  · rw [min_eq_left hu, min_eq_right hv, abs_sub_comm u v,
      abs_of_nonneg (show 0 ≤ v - u by linarith), abs_le]
    exact ⟨by linarith, by linarith⟩
  · rw [min_eq_right hu, min_eq_left hv,
      abs_of_nonneg (show 0 ≤ u - v by linarith), abs_le]
    exact ⟨by linarith, by linarith⟩
  · rw [min_eq_right hu, min_eq_right hv,
      show 1 - u - (1 - v) = -(u - v) by ring, abs_neg]

private lemma iterAffineMap_mem_Icc {N : ℕ} (P : GridPartition N) :
    ∀ {m : ℕ} (w : Fin m → Fin N) {t : ℝ}, t ∈ Icc (0 : ℝ) 1 →
      iterAffineMap P w t ∈ Icc (0 : ℝ) 1
  | 0, _, _, ht => by rw [iterAffineMap_zero]; exact ht
  | _ + 1, w, _, ht => by
    rw [iterAffineMap_succ]
    have hmem := (affineContractionMap P (w 0)).mapsTo
      (iterAffineMap_mem_Icc P (Fin.tail w) ht)
    rw [affineContractionMap_toFun_eq, GridPartition.mem_subinterval_iff] at hmem
    exact ⟨le_trans (P.node_mem_Icc _).1 hmem.1, le_trans hmem.2 (P.node_mem_Icc _).2⟩

private lemma abs_iterAffineMap_uniform_sub {N : ℕ} (hN : 2 ≤ N) :
    ∀ {m : ℕ} (w : Fin m → Fin N) (s t : ℝ),
      |iterAffineMap (uniformPartition N hN) w s - iterAffineMap (uniformPartition N hN) w t| =
        (1 / (N : ℝ)) ^ m * |s - t|
  | 0, _, s, t => by simp
  | m + 1, w, s, t => by
    rw [iterAffineMap_succ, iterAffineMap_succ, affineMap_apply, affineMap_apply,
      show affineSlope (uniformPartition N hN) (w 0) *
          iterAffineMap (uniformPartition N hN) (Fin.tail w) s +
          affineIntercept (uniformPartition N hN) (w 0) -
        (affineSlope (uniformPartition N hN) (w 0) *
          iterAffineMap (uniformPartition N hN) (Fin.tail w) t +
          affineIntercept (uniformPartition N hN) (w 0)) =
        affineSlope (uniformPartition N hN) (w 0) *
          (iterAffineMap (uniformPartition N hN) (Fin.tail w) s -
            iterAffineMap (uniformPartition N hN) (Fin.tail w) t) by ring,
      abs_mul, abs_affineSlope, uniformPartition_width,
      abs_iterAffineMap_uniform_sub hN (Fin.tail w) s t, pow_succ', mul_assoc]

private lemma iterMapBox_one_apply {N : ℕ} (hN : 2 ≤ N) :
    ∀ {m : ℕ} (w : Fin m → MultiIdx (fun _ : Fin 1 => N)) (x : UnitCube 1),
      (iterMapBox (uniformAffineNet (fun _ : Fin 1 => N) (fun _ => hN)) w x).1 0 =
        iterAffineMap (uniformPartition N hN) (fun r => w r 0) (x.1 0)
  | 0, _, _ => by rw [iterMapBox_zero, iterAffineMap_zero]
  | _ + 1, w, x => by
    rw [iterMapBox_succ, ContractionNet.mapBox_apply, uniformAffineNet_toFun,
      iterMapBox_one_apply hN (w ∘ Fin.succ) x, iterAffineMap_succ]
    rfl

private lemma erratum4b_word_osc_lower {H : ℝ → ℝ}
    (h0 : H 0 = 0) (h12 : H (1 / 2) = 1 / 2)
    (hstep : ∀ (i : Fin 10) (t : ℝ), t ∈ Icc (0 : ℝ) 1 →
      H (affineMap (uniformPartition 10 (by decide)) i t) =
        tentFun (affineMap (uniformPartition 10 (by decide)) i t) + (1 / 2 : ℝ) * H t) :
    ∀ {m : ℕ} (w : Fin m → Fin 10),
      |(H (iterAffineMap (uniformPartition 10 (by decide)) w (1 / 2)) -
          H (iterAffineMap (uniformPartition 10 (by decide)) w 0)) -
          (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ m| ≤
        (1 / 8 : ℝ) * (1 / 2 : ℝ) ^ m * (1 - (1 / 5 : ℝ) ^ m)
  | 0, _ => by rw [iterAffineMap_zero, iterAffineMap_zero, h0, h12]; norm_num
  | m + 1, w => by
    let P := uniformPartition 10 (by decide)
    let w' := Fin.tail w
    let u := iterAffineMap P w' (1 / 2)
    let v := iterAffineMap P w' 0
    have hsplit :
        (H (iterAffineMap P w (1 / 2)) - H (iterAffineMap P w 0)) -
          (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (m + 1) =
        (tentFun (iterAffineMap P w (1 / 2)) - tentFun (iterAffineMap P w 0)) +
          (1 / 2 : ℝ) * ((H u - H v) - (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ m) := by
      rw [iterAffineMap_succ, iterAffineMap_succ,
        hstep (w 0) u (iterAffineMap_mem_Icc P w' (by norm_num)),
        hstep (w 0) v (iterAffineMap_mem_Icc P w' (by norm_num)), pow_succ']
      ring
    have htent : |tentFun (iterAffineMap P w (1 / 2)) - tentFun (iterAffineMap P w 0)| ≤
        (1 / 10 : ℝ) ^ (m + 1) * (1 / 2 : ℝ) := by
      calc |tentFun (iterAffineMap P w (1 / 2)) - tentFun (iterAffineMap P w 0)|
          ≤ |iterAffineMap P w (1 / 2) - iterAffineMap P w 0| := abs_tentFun_sub_le _ _
        _ = (1 / (10 : ℝ)) ^ (m + 1) * |(1 / 2 : ℝ) - 0| :=
            abs_iterAffineMap_uniform_sub (by decide) w (1 / 2) 0
        _ = (1 / 10 : ℝ) ^ (m + 1) * (1 / 2 : ℝ) := by norm_num
    have hih := erratum4b_word_osc_lower h0 h12 hstep w'
    have h10 : (1 / 10 : ℝ) ^ (m + 1) = (1 / 2 : ℝ) ^ (m + 1) * (1 / 5 : ℝ) ^ (m + 1) := by
      rw [← mul_pow]; norm_num
    rw [hsplit]
    calc |(tentFun (iterAffineMap P w (1 / 2)) - tentFun (iterAffineMap P w 0)) +
            (1 / 2 : ℝ) * ((H u - H v) - (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ m)|
        ≤ |tentFun (iterAffineMap P w (1 / 2)) - tentFun (iterAffineMap P w 0)| +
            |(1 / 2 : ℝ) * ((H u - H v) - (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ m)| := abs_add_le _ _
      _ ≤ (1 / 10 : ℝ) ^ (m + 1) * (1 / 2 : ℝ) +
            (1 / 2 : ℝ) * ((1 / 8 : ℝ) * (1 / 2 : ℝ) ^ m * (1 - (1 / 5 : ℝ) ^ m)) := by
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; gcongr
      _ = (1 / 8 : ℝ) * (1 / 2 : ℝ) ^ (m + 1) * (1 - (1 / 5 : ℝ) ^ (m + 1)) := by
          rw [h10, pow_succ' (1 / 2 : ℝ) m, pow_succ' (1 / 5 : ℝ) m]; ring

/-- Counterexample showing that on an anisotropic net with `M = ![2, 10]`, an `α`-fractal
function with Lipschitz data (`σ = 1`) and `α_max = 1 / 2 ≤ 1 / M_0` can have upper box
dimension strictly exceeding `q + 1 - σ = 2`. -/
theorem erratum_4b_theorem_4_7_iii_counterexample :
    let M : Fin 2 → ℕ := ![2, 10]
    let hM : ∀ k, 2 ≤ M k := fun k => by fin_cases k <;> decide
    let U := uniformAffineNet M hM
    (2 ≤ M 0 ∧ M 0 < M 1) ∧
    ∃ A : AlphaFractalData U,
      HolderWith 1 1 (A.f : UnitCube 2 → ℝ) ∧
      HolderWith 1 1 (A.alpha : UnitCube 2 → ℝ) ∧
      HolderWith 1 1 (A.s : UnitCube 2 → ℝ) ∧
      alphaMax A ≤ 1 / (M 0 : ℝ) ^ (1 : ℝ) ∧
      ENNReal.ofReal ((2 : ℝ) + 1 - 1) < Metric.upperBoxDim (graph A.alphaFractal) := by
  classical
  intro M hM U
  have hord : 2 ≤ M 0 ∧ M 0 < M 1 := by decide
  let M₁ : Fin 1 → ℕ := fun _ => 10
  let hM₁ : ∀ k, 2 ≤ M₁ k := fun _ => by decide
  let Δ₁ := uniformNet M₁ hM₁
  let U₁ := uniformAffineNet M₁ hM₁
  let f₁ : C(UnitCube 1, ℝ) :=
    ⟨fun t => tentFun (t.1 0),
      (continuous_unitCube_coord 0).min (continuous_const.sub (continuous_unitCube_coord 0))⟩
  let alpha₁ : C(UnitCube 1, ℝ) := ContinuousMap.const (UnitCube 1) (1 / 2 : ℝ)
  let s₁ : C(UnitCube 1, ℝ) := ContinuousMap.const (UnitCube 1) 0
  have hnorm₁ : ‖alpha₁‖ < 1 := by
    have hle : ‖alpha₁‖ ≤ (1 / 2 : ℝ) :=
      (ContinuousMap.norm_le alpha₁ (by norm_num)).mpr fun _ => by simp [alpha₁]
    linarith
  let A₁ : AlphaFractalData U₁ :=
    { f := f₁, alpha := alpha₁, s := s₁, norm_alpha_lt_one := hnorm₁,
      s_eq_f_on_corners := fun j hj => by
        rw [isCornerIdx_def] at hj
        change (0 : ℝ) = tentFun ((Δ₁.gridPoint j).1 0)
        rw [GridNet.gridPoint_apply, uniformNet_part, uniformPartition_node]
        rcases hj 0 with h0 | h10
        · rw [h0]; simp [tentFun]
        · rw [h10]; simp [M₁, tentFun] }
  let proj₂ : C(UnitCube 2, UnitCube 1) :=
    ⟨fun x => clampCube fun _ => x.1 1,
      (continuous_clampCube 1).comp (continuous_pi fun _ => continuous_unitCube_coord 1)⟩
  have hproj₂_val : ∀ x : UnitCube 2, (proj₂ x).1 0 = x.1 1 := fun x =>
    clampCube_apply_of_mem_Icc (x.2 1)
  let alpha : C(UnitCube 2, ℝ) := ContinuousMap.const (UnitCube 2) (1 / 2 : ℝ)
  have hnorm : ‖alpha‖ < 1 := by
    have hle : ‖alpha‖ ≤ (1 / 2 : ℝ) :=
      (ContinuousMap.norm_le alpha (by norm_num)).mpr fun _ => by simp [alpha]
    linarith
  let A : AlphaFractalData U :=
    { f := f₁.comp proj₂, alpha := alpha, s := ContinuousMap.const (UnitCube 2) 0,
      norm_alpha_lt_one := hnorm,
      s_eq_f_on_corners := fun j hj => by
        rw [isCornerIdx_def] at hj
        change (0 : ℝ) = tentFun ((proj₂ ((uniformNet M hM).gridPoint j)).1 0)
        rw [hproj₂_val, GridNet.gridPoint_apply, uniformNet_part, uniformPartition_node]
        rcases hj 1 with h0 | h10
        · rw [h0]; simp [tentFun]
        · rw [h10]; simp [M, tentFun] }
  have hf_hold : HolderWith 1 1 (A.f : UnitCube 2 → ℝ) :=
    holderWith_of_dist_le fun x y => by
      simp only [NNReal.coe_one, one_mul, Real.rpow_one, Real.dist_eq]
      change |tentFun ((proj₂ x).1 0) - tentFun ((proj₂ y).1 0)| ≤ dist x y
      rw [hproj₂_val x, hproj₂_val y]
      exact le_trans (abs_tentFun_sub_le (x.1 1) (y.1 1)) (UnitCube.abs_sub_le_dist x y 1)
  have hαmax : alphaMax A ≤ 1 / (M 0 : ℝ) ^ (1 : ℝ) := by
    rw [alphaMax_eq_norm, Real.rpow_one]
    have hle : ‖A.alpha‖ ≤ (1 / 2 : ℝ) :=
      (ContinuousMap.norm_le A.alpha (by norm_num)).mpr fun _ => by simp [A, alpha]
    simpa [M] using hle
  have hcomp_eq : A₁.alphaFractal.comp proj₂ = A.alphaFractal := by
    refine A.alphaFractal_unique_of_selfRef fun i x hx => ?_
    let i₁ : MultiIdx M₁ := fun _ => i 1
    have hx₁ : proj₂ x ∈ Δ₁.cellBox i₁ := by
      rw [GridNet.mem_cellBox_iff]; intro k; rw [Fin.eq_zero k, hproj₂_val x]
      have h1 := (GridNet.mem_cellBox_iff (uniformNet M hM) i).mp hx 1
      dsimp only [Δ₁]
      rw [GridPartition.mem_subinterval_iff, uniformNet_part, uniformPartition_node,
        uniformPartition_node, Fin.val_castSucc, Fin.val_succ] at h1 ⊢
      simpa only [i₁, M, Matrix.cons_val_one, Matrix.cons_val_zero] using h1
    have hinv_eq : proj₂ (U.invBox i x) = U₁.invBox i₁ (proj₂ x) := by
      ext k; rw [Fin.eq_zero k, hproj₂_val, U₁.invBox_apply_of_mem hx₁ 0,
        U.invBox_apply_of_mem hx 1, hproj₂_val]
      have hL : (U.coord 1 (i 1)).invFun (x.1 1) =
          (x.1 1 - affineIntercept (uniformPartition (M 1) (hM 1)) (i 1)) /
            affineSlope (uniformPartition (M 1) (hM 1)) (i 1) := by
        dsimp only [U]
        rw [uniformAffineNet_def, affineContractionNet_coord, affineContractionMap_invFun,
          uniformNet_part]
      have hR : (U₁.coord 0 (i₁ 0)).invFun (x.1 1) =
          (x.1 1 - affineIntercept (uniformPartition (M₁ 0) (hM₁ 0)) (i₁ 0)) /
            affineSlope (uniformPartition (M₁ 0) (hM₁ 0)) (i₁ 0) := by
        dsimp only [U₁]
        rw [uniformAffineNet_def, affineContractionNet_coord, affineContractionMap_invFun,
          uniformNet_part]
      rw [hL, hR, affineIntercept_def, affineIntercept_def, affineSlope_def, affineSlope_def]
      simp only [uniformPartition_node, Fin.val_castSucc, Fin.val_succ]
      simp only [i₁, M, Matrix.cons_val_one, Matrix.cons_val_zero]
      rfl
    have hsr := A₁.alphaFractal_selfRef i₁ hx₁
    rw [← hinv_eq] at hsr; exact hsr
  let H : ℝ → ℝ := fun t => A₁.alphaFractal (clampCube fun _ => t)
  have hH_cont : Continuous H :=
    A₁.alphaFractal.continuous.comp
      ((continuous_clampCube 1).comp (continuous_pi fun _ => continuous_id))
  have hAF_eq : ∀ x : UnitCube 2, A.alphaFractal x = H (x.1 1) := fun x => by
    rw [← hcomp_eq]; rfl
  have hH0 : H 0 = 0 := by
    have hpt : clampCube (fun _ : Fin 1 => (0 : ℝ)) = Δ₁.gridPoint (fun _ => ⟨0, by decide⟩) := by
      ext k; rw [Fin.eq_zero k, clampCube_apply_of_mem_Icc ⟨le_rfl, zero_le_one⟩,
        GridNet.gridPoint_apply, uniformNet_part, uniformPartition_node]; simp
    change A₁.alphaFractal (clampCube fun _ => 0) = 0
    rw [hpt, A₁.alphaFractal_interpolates]
    change tentFun ((Δ₁.gridPoint (fun _ => ⟨0, by decide⟩)).1 0) = 0
    rw [GridNet.gridPoint_apply, uniformNet_part, uniformPartition_node]; simp [tentFun]
  have hH12 : H (1 / 2) = 1 / 2 := by
    have hpt : clampCube (fun _ : Fin 1 => (1 / 2 : ℝ)) =
        Δ₁.gridPoint (fun _ => ⟨5, by decide⟩) := by
      ext k; rw [Fin.eq_zero k, clampCube_apply_of_mem_Icc (by norm_num),
        GridNet.gridPoint_apply, uniformNet_part, uniformPartition_node]; simp [M₁]; norm_num
    change A₁.alphaFractal (clampCube fun _ => 1 / 2) = 1 / 2
    rw [hpt, A₁.alphaFractal_interpolates]
    change tentFun ((Δ₁.gridPoint (fun _ => ⟨5, by decide⟩)).1 0) = 1 / 2
    rw [GridNet.gridPoint_apply, uniformNet_part, uniformPartition_node]; simp [M₁, tentFun]
    norm_num
  have hHstep : ∀ (i : Fin 10) (t : ℝ), t ∈ Icc (0 : ℝ) 1 →
      H (affineMap (uniformPartition 10 (by decide)) i t) =
        tentFun (affineMap (uniformPartition 10 (by decide)) i t) + (1 / 2 : ℝ) * H t := by
    intro i t ht
    have hmap : clampCube (fun _ : Fin 1 => affineMap (uniformPartition 10 (by decide)) i t) =
        U₁.mapBox (fun _ => i) (clampCube fun _ => t) := by
      ext k; rw [Fin.eq_zero k]
      have hmem := (affineContractionMap (uniformPartition 10 (by decide)) i).mapsTo ht
      rw [affineContractionMap_toFun_eq, GridPartition.mem_subinterval_iff] at hmem
      have h01 : affineMap (uniformPartition 10 (by decide)) i t ∈ Icc (0 : ℝ) 1 :=
        ⟨le_trans ((uniformPartition 10 (by decide)).node_mem_Icc _).1 hmem.1,
          le_trans hmem.2 ((uniformPartition 10 (by decide)).node_mem_Icc _).2⟩
      rw [clampCube_apply_of_mem_Icc h01, U₁.mapBox_apply, uniformAffineNet_toFun,
        clampCube_apply_of_mem_Icc ht]
    change A₁.alphaFractal (clampCube fun _ => affineMap _ i t) = _
    rw [hmap, A₁.alphaFractal_mapBox]
    change tentFun ((U₁.mapBox (fun _ => i) (clampCube fun _ => t)).1 0) +
      (1 / 2 : ℝ) * (H t - 0) = _
    rw [U₁.mapBox_apply, uniformAffineNet_toFun, clampCube_apply_of_mem_Icc ht, sub_zero]
  have hdim_gt : ENNReal.ofReal ((2 : ℝ) + 1 - 1) < Metric.upperBoxDim (graph A.alphaFractal) := by
    by_contra hle; push Not at hle
    have hlt52 : Metric.upperBoxDim (graph A.alphaFractal) < ENNReal.ofReal (5 / 2) :=
      lt_of_le_of_lt hle ((ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num))
    obtain ⟨s₀, hs₀_lt, C, hbox⟩ := Metric.exists_hasBoxScaling_of_upperBoxDim_lt hlt52
    have hs₀_real : (s₀ : ℝ) < 5 / 2 := by
      rw [← ENNReal.ofReal_coe_nnreal] at hs₀_lt
      exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mp hs₀_lt
    have h10s_lt : (10 : ℝ) ^ (s₀ : ℝ) < 500 := by
      have hsq : ((10 : ℝ) ^ (s₀ : ℝ)) ^ 2 < (500 : ℝ) ^ 2 := by
        rw [← Real.rpow_natCast ((10 : ℝ) ^ (s₀ : ℝ)) 2,
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 10)]
        calc (10 : ℝ) ^ ((s₀ : ℝ) * (2 : ℕ))
            < (10 : ℝ) ^ (5 : ℝ) := Real.rpow_lt_rpow_of_exponent_lt (by norm_num)
              (by push_cast; linarith)
          _ = (10 : ℝ) ^ (5 : ℕ) := by norm_cast
          _ < (500 : ℝ) ^ 2 := by norm_num
      nlinarith [Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 10) (s₀ : ℝ)]
    have h10s_pos : (0 : ℝ) < (10 : ℝ) ^ (s₀ : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
    let ρ : ℝ := 500 / (10 : ℝ) ^ (s₀ : ℝ)
    have hρ_gt1 : 1 < ρ := (one_lt_div h10s_pos).mpr h10s_lt
    have hbound_all : ∀ m : ℕ, 1 ≤ m → ρ ^ m ≤ 8 * (C : ℝ) * (10 : ℝ) ^ (s₀ : ℝ) := by
      intro m hm
      have h10m_pos : (0 : ℝ) < (10 : ℝ) ^ m := pow_pos (by norm_num) m
      let P₁₀ := uniformPartition 10 (by decide)
      let baseWord : Fin (10 ^ m / 3) → Fin m → Fin 10 := fun j₂ a =>
        ((wordEquivGridCell M₁ hM₁ m).symm
          (fun _ => ⟨3 * j₂.val, by change 3 * j₂.val < 10 ^ m; omega⟩)) a 0
      have hpts : ∀ j₂ : Fin (10 ^ m / 3), ∃ y : Fin (5 ^ m) → ℝ, ∀ r : Fin (5 ^ m),
          y r ∈ Icc (((3 * j₂.val : ℕ) : ℝ) / (10 : ℝ) ^ m)
            ((((3 * j₂.val : ℕ) : ℝ) + 1) / (10 : ℝ) ^ m) ∧
          H (y r) = H (iterAffineMap P₁₀ (baseWord j₂) 0) +
            (r.val : ℝ) * ((1 / 4 : ℝ) / (10 : ℝ) ^ m) := by
        intro j₂
        let k : Fin (10 ^ m) := ⟨3 * j₂.val, by omega⟩
        let W : Fin m → MultiIdx M₁ := (wordEquivGridCell M₁ hM₁ m).symm (fun _ => k)
        let u := iterAffineMap P₁₀ (baseWord j₂) (1 / 2)
        let v := iterAffineMap P₁₀ (baseWord j₂) 0
        have hmem_cell : ∀ t ∈ Icc (0 : ℝ) 1,
            iterAffineMap P₁₀ (baseWord j₂) t ∈
              Icc ((k.val : ℝ) / (10 : ℝ) ^ m) (((k.val : ℝ) + 1) / (10 : ℝ) ^ m) := by
          intro t ht
          have hmem : iterMapBox U₁ W (clampCube fun _ => t) ∈ gridCell M₁ m (fun _ => k) := by
            have hcell := iterCell_uniformAffineNet_eq_gridCell M₁ hM₁ m W
            rw [Equiv.apply_symm_apply] at hcell
            rw [← hcell, iterCell_def]
            exact ⟨clampCube fun _ => t, rfl⟩
          have hcoord := (mem_gridCell_iff.mp hmem) 0
          rw [iterMapBox_one_apply (by decide) W, clampCube_apply_of_mem_Icc ht] at hcoord
          simpa [M₁] using hcoord
        have hu_cell := hmem_cell (1 / 2) (by norm_num)
        have hv_cell := hmem_cell 0 (by norm_num)
        have hdiff_ge : (3 / 8 : ℝ) * (1 / 2 : ℝ) ^ m ≤ H u - H v := by
          have hlo := (abs_le.mp (erratum4b_word_osc_lower hH0 hH12 hHstep (baseWord j₂))).1
          nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 5) m,
            pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) m]
        have hex_r : ∀ r : Fin (5 ^ m), ∃ yr ∈ Icc ((k.val : ℝ) / (10 : ℝ) ^ m)
            (((k.val : ℝ) + 1) / (10 : ℝ) ^ m),
            H yr = H v + (r.val : ℝ) * ((1 / 4 : ℝ) / (10 : ℝ) ^ m) := by
          intro r
          let target := H v + (r.val : ℝ) * ((1 / 4 : ℝ) / (10 : ℝ) ^ m)
          have ht_ge : H v ≤ target := by
            have : (0 : ℝ) ≤ (r.val : ℝ) * ((1 / 4 : ℝ) / (10 : ℝ) ^ m) := by positivity
            linarith
          have ht_le : target ≤ H u := by
            have hr_le : (r.val : ℝ) ≤ (5 : ℝ) ^ m := by exact_mod_cast le_of_lt r.isLt
            have h510 : (5 : ℝ) ^ m / (10 : ℝ) ^ m = (1 / 2 : ℝ) ^ m := by rw [← div_pow]; norm_num
            have hstep_le : (r.val : ℝ) * ((1 / 4 : ℝ) / (10 : ℝ) ^ m) ≤
                (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ m := by
              calc (r.val : ℝ) * ((1 / 4 : ℝ) / (10 : ℝ) ^ m)
                  ≤ (5 : ℝ) ^ m * ((1 / 4 : ℝ) / (10 : ℝ) ^ m) := by gcongr
                _ = (1 / 4 : ℝ) * ((5 : ℝ) ^ m / (10 : ℝ) ^ m) := by ring
                _ = (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ m := by rw [h510]
            linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) m]
          rcases le_total v u with hvu | huv
          · obtain ⟨yr, hyr, hHyr⟩ :=
              intermediate_value_Icc hvu hH_cont.continuousOn ⟨ht_ge, ht_le⟩
            exact ⟨yr, ⟨le_trans hv_cell.1 hyr.1, le_trans hyr.2 hu_cell.2⟩, hHyr⟩
          · obtain ⟨yr, hyr, hHyr⟩ :=
              intermediate_value_Icc' huv hH_cont.continuousOn ⟨ht_ge, ht_le⟩
            exact ⟨yr, ⟨le_trans hu_cell.1 hyr.1, le_trans hyr.2 hv_cell.2⟩, hHyr⟩
        choose y hy using hex_r; exact ⟨y, hy⟩
      choose y hy using hpts
      let Idx := Fin (10 ^ m / 2) × Fin (10 ^ m / 3) × Fin (5 ^ m)
      let xpt : Idx → UnitCube 2 := fun p =>
        UnitCube.ofFn ![((2 * p.1.val : ℕ) : ℝ) / (10 : ℝ) ^ m, y p.2.1 p.2.2] fun k => by
          fin_cases k
          · exact ⟨div_nonneg (Nat.cast_nonneg _) h10m_pos.le,
              (div_le_one h10m_pos).mpr (by exact_mod_cast show 2 * p.1.val ≤ 10 ^ m by omega)⟩
          · have hmem := (hy p.2.1 p.2.2).1
            exact ⟨le_trans (div_nonneg (Nat.cast_nonneg _) h10m_pos.le) hmem.1,
              le_trans hmem.2 ((div_le_one h10m_pos).mpr
                (by exact_mod_cast show 3 * p.2.1.val + 1 ≤ 10 ^ m by omega))⟩
      let Φ : Idx → EuclideanSpace ℝ (Fin 2) × ℝ := fun p => ((xpt p).1, A.alphaFractal (xpt p))
      let ε : ℝ≥0 := Real.toNNReal ((1 / 10 : ℝ) / (10 : ℝ) ^ m)
      have hε_coe : (ε : ℝ) = (1 / 10 : ℝ) / (10 : ℝ) ^ m := Real.coe_toNNReal _ (by positivity)
      have hε_pos : 0 < ε := by rw [← NNReal.coe_pos, hε_coe]; positivity
      have hε_le1 : ε ≤ 1 := by
        rw [← NNReal.coe_le_coe, hε_coe, NNReal.coe_one, div_le_one h10m_pos]
        linarith [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 10) (n := m)]
      have hsep_pair : ∀ p₁ p₂ : Idx, p₁ ≠ p₂ → ((2 * ε : ℝ≥0) : ℝ) < dist (Φ p₁) (Φ p₂) := by
        intro p₁ p₂ hne
        rw [show ((2 * ε : ℝ≥0) : ℝ) = (1 / 5 : ℝ) / (10 : ℝ) ^ m by
          rw [NNReal.coe_mul, NNReal.coe_ofNat, hε_coe]; ring]
        by_cases h1 : p₁.1 ≠ p₂.1
        · have hdiff : (2 : ℝ) / (10 : ℝ) ^ m ≤ |(xpt p₁).1 0 - (xpt p₂).1 0| := by
            have habs := one_le_abs_nat_sub (fun h => h1 (Fin.ext h))
            rw [show (xpt p₁).1 0 - (xpt p₂).1 0 =
              (2 / (10 : ℝ) ^ m) * ((p₁.1.val : ℝ) - (p₂.1.val : ℝ)) by simp [xpt]; ring,
              abs_mul, abs_of_pos (div_pos (by norm_num) h10m_pos)]
            nlinarith [div_pos (by norm_num : (0 : ℝ) < 2) h10m_pos]
          have hle_d : |(xpt p₁).1 0 - (xpt p₂).1 0| ≤ dist (Φ p₁) (Φ p₂) :=
            le_trans (UnitCube.abs_sub_le_dist (xpt p₁) (xpt p₂) 0) (le_max_left _ _)
          linarith [div_lt_div_of_pos_right (by norm_num : (1 / 5 : ℝ) < 2) h10m_pos]
        · push Not at h1
          by_cases h2 : p₁.2.1 ≠ p₂.2.1
          · have hdiff : (2 : ℝ) / (10 : ℝ) ^ m ≤ |(xpt p₁).1 1 - (xpt p₂).1 1| := by
              have hm1 := (hy p₁.2.1 p₁.2.2).1; have hm2 := (hy p₂.2.1 p₂.2.2).1
              have h2pos : (0 : ℝ) < 2 / (10 : ℝ) ^ m := div_pos (by norm_num) h10m_pos
              dsimp only [xpt]
              rw [UnitCube.ofFn_apply, UnitCube.ofFn_apply]
              simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one]
              rcases lt_or_gt_of_ne (fun h => h2 (Fin.ext h)) with hlt | hgt
              · have hdiv := div_le_div_of_nonneg_right
                  (show (((3 * p₁.2.1.val : ℕ) : ℝ) + 1) + 2 ≤
                    ((3 * p₂.2.1.val : ℕ) : ℝ) by exact_mod_cast (by omega)) h10m_pos.le
                rw [add_div] at hdiv
                rw [abs_sub_comm, abs_of_nonneg (by linarith [hm1.2, hm2.1])]
                linarith [hm1.2, hm2.1]
              · have hdiv := div_le_div_of_nonneg_right
                  (show (((3 * p₂.2.1.val : ℕ) : ℝ) + 1) + 2 ≤
                    ((3 * p₁.2.1.val : ℕ) : ℝ) by exact_mod_cast (by omega)) h10m_pos.le
                rw [add_div] at hdiv
                rw [abs_of_nonneg (by linarith [hm1.1, hm2.2])]
                linarith [hm1.1, hm2.2]
            have hle_d : |(xpt p₁).1 1 - (xpt p₂).1 1| ≤ dist (Φ p₁) (Φ p₂) :=
              le_trans (UnitCube.abs_sub_le_dist (xpt p₁) (xpt p₂) 1) (le_max_left _ _)
            linarith [div_lt_div_of_pos_right (by norm_num : (1 / 5 : ℝ) < 2) h10m_pos]
          · push Not at h2
            have habs := one_le_abs_nat_sub (fun h => hne (Prod.ext h1 (Prod.ext h2 (Fin.ext h))))
            have hvdiff : (1 / 4 : ℝ) / (10 : ℝ) ^ m ≤
                |A.alphaFractal (xpt p₁) - A.alphaFractal (xpt p₂)| := by
              rw [hAF_eq (xpt p₁), hAF_eq (xpt p₂)]
              dsimp only [xpt]
              rw [UnitCube.ofFn_apply, UnitCube.ofFn_apply]
              simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one]
              rw [h2, (hy p₂.2.1 p₁.2.2).2, (hy p₂.2.1 p₂.2.2).2,
                show H (iterAffineMap P₁₀ (baseWord p₂.2.1) 0) +
                    (p₁.2.2.val : ℝ) * ((1 / 4 : ℝ) / (10 : ℝ) ^ m) -
                    (H (iterAffineMap P₁₀ (baseWord p₂.2.1) 0) +
                    (p₂.2.2.val : ℝ) * ((1 / 4 : ℝ) / (10 : ℝ) ^ m)) =
                    ((p₁.2.2.val : ℝ) - (p₂.2.2.val : ℝ)) * ((1 / 4 : ℝ) / (10 : ℝ) ^ m) by ring,
                abs_mul, abs_of_pos (div_pos (by norm_num) h10m_pos)]
              nlinarith [div_pos (by norm_num : (0 : ℝ) < 1 / 4) h10m_pos]
            have hle_d : |A.alphaFractal (xpt p₁) - A.alphaFractal (xpt p₂)| ≤
                dist (Φ p₁) (Φ p₂) := by rw [Prod.dist_eq, Real.dist_eq]; exact le_max_right _ _
            linarith [div_lt_div_of_pos_right (by norm_num : (1 / 5 : ℝ) < 1 / 4) h10m_pos]
      have hΦ_inj : Function.Injective Φ := fun p₁ p₂ heq => by
        by_contra hne; have hlt := hsep_pair p₁ p₂ hne; rw [heq, dist_self] at hlt
        exact not_lt_of_ge (NNReal.coe_nonneg _) hlt
      let S : Set (EuclideanSpace ℝ (Fin 2) × ℝ) := (Finset.univ.image Φ : Set _)
      have hS_sub : S ⊆ graph A.alphaFractal := by
        rintro _ hp
        simp only [S, Finset.mem_coe, Finset.mem_image, Finset.mem_univ, true_and] at hp
        obtain ⟨p, rfl⟩ := hp; exact mk_mem_graph A.alphaFractal (xpt p)
      have hS_sep : Metric.IsSeparated ((2 * ε : ℝ≥0) : ℝ≥0∞) S := by
        rintro a ha b hb hab
        simp only [S, Finset.mem_coe, Finset.mem_image, Finset.mem_univ, true_and] at ha hb
        obtain ⟨p₁, rfl⟩ := ha; obtain ⟨p₂, rfl⟩ := hb
        have hlt := hsep_pair p₁ p₂ fun h => hab (congrArg Φ h)
        rw [edist_dist, ← ENNReal.ofReal_coe_nnreal]
        exact (ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt (NNReal.coe_nonneg _) hlt)).mpr hlt
      have hS_card : S.encard = (((10 ^ m / 2) * (10 ^ m / 3) * 5 ^ m : ℕ) : ℕ∞) := by
        rw [Set.encard_coe_eq_coe_finsetCard, Finset.card_image_of_injective _ hΦ_inj,
          Finset.card_univ]
        simp [Idx, mul_assoc]
      have hcov_chain : S.encard ≤ Metric.coveringNumber ε (graph A.alphaFractal) :=
        le_trans (hS_sep.encard_le_packingNumber hS_sub)
          (le_trans (Metric.packingNumber_two_mul_le_externalCoveringNumber ε _)
            (Metric.externalCoveringNumber_le_coveringNumber ε _))
      have henn_le : ((((10 ^ m / 2) * (10 ^ m / 3) * 5 ^ m : ℕ) : ℝ≥0∞)) ≤
          ↑(C * ε⁻¹ ^ (s₀ : ℝ)) := by
        calc ((((10 ^ m / 2) * (10 ^ m / 3) * 5 ^ m : ℕ) : ℝ≥0∞))
            = ((S.encard : ℕ∞) : ℝ≥0∞) := by rw [hS_card]; simp
          _ ≤ ((Metric.coveringNumber ε (graph A.alphaFractal) : ℕ∞) : ℝ≥0∞) := by
              exact_mod_cast hcov_chain
          _ ≤ ↑(C * ε⁻¹ ^ (s₀ : ℝ)) := (Metric.hasBoxScaling_iff.mp hbox).2 hε_pos hε_le1
      have hreal_le : (((10 ^ m / 2) * (10 ^ m / 3) * 5 ^ m : ℕ) : ℝ) ≤
          ((C : ℝ) * (10 : ℝ) ^ (s₀ : ℝ)) * ((10 : ℝ) ^ (s₀ : ℝ)) ^ m := by
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_coe_nnreal] at henn_le
        have h1 := (ENNReal.ofReal_le_ofReal_iff (NNReal.coe_nonneg _)).mp henn_le
        have hε_inv : ((ε : ℝ)⁻¹) = (10 : ℝ) * (10 : ℝ) ^ m := by
          rw [hε_coe]; field_simp
        rw [NNReal.coe_mul, NNReal.coe_rpow, NNReal.coe_inv, hε_inv,
          Real.mul_rpow (by norm_num) h10m_pos.le,
          ← Real.rpow_natCast (10 : ℝ) m, ← Real.rpow_mul (by norm_num), mul_comm (m : ℝ),
          Real.rpow_mul (by norm_num), Real.rpow_natCast, ← mul_assoc] at h1
        exact h1
      have hdiv2 : 10 ^ m ≤ 2 * (10 ^ m / 2) :=
        le_of_eq (Nat.mul_div_cancel' (dvd_pow (by decide) (by omega))).symm
      have hdiv3 : 10 ^ m ≤ 4 * (10 ^ m / 3) := by
        have h10ge : 10 ≤ 10 ^ m := le_trans (by norm_num) (Nat.pow_le_pow_right (by decide) hm)
        omega
      have hlhs_ge : (1 / 8 : ℝ) * (500 : ℝ) ^ m ≤
          (((10 ^ m / 2) * (10 ^ m / 3) * 5 ^ m : ℕ) : ℝ) := by
        have h2r : (10 : ℝ) ^ m ≤ 2 * ((10 ^ m / 2 : ℕ) : ℝ) := by exact_mod_cast hdiv2
        have h3r : (10 : ℝ) ^ m ≤ 4 * ((10 ^ m / 3 : ℕ) : ℝ) := by exact_mod_cast hdiv3
        have hprod : (10 : ℝ) ^ m * (10 : ℝ) ^ m ≤
            (2 * ((10 ^ m / 2 : ℕ) : ℝ)) * (4 * ((10 ^ m / 3 : ℕ) : ℝ)) :=
          mul_le_mul h2r h3r h10m_pos.le (by positivity)
        have hprod5 := mul_le_mul_of_nonneg_right hprod
          (pow_nonneg (by norm_num : (0 : ℝ) ≤ 5) m)
        push_cast
        rw [show (500 : ℝ) ^ m = (10 : ℝ) ^ m * (10 : ℝ) ^ m * (5 : ℝ) ^ m by
          rw [← mul_pow, ← mul_pow]; norm_num]
        linarith
      rw [show ρ ^ m = (500 : ℝ) ^ m / ((10 : ℝ) ^ (s₀ : ℝ)) ^ m by rw [div_pow]]
      exact (div_le_iff₀ (pow_pos h10s_pos m)).mpr (by linarith)
    obtain ⟨m, hm⟩ := exists_nat_gt ((8 * (C : ℝ) * (10 : ℝ) ^ (s₀ : ℝ)) / (ρ - 1))
    have hbern : 1 + ((m + 1 : ℕ) : ℝ) * (ρ - 1) ≤ ρ ^ (m + 1) := by
      simpa only [add_sub_cancel] using one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ ρ - 1) (m + 1)
    have hgt : 8 * (C : ℝ) * (10 : ℝ) ^ (s₀ : ℝ) < (m : ℝ) * (ρ - 1) :=
      (div_lt_iff₀ (sub_pos.mpr hρ_gt1)).mp hm
    have hcast : (m : ℝ) < ((m + 1 : ℕ) : ℝ) := by push_cast; linarith
    have hle_m1 := hbound_all (m + 1) (Nat.succ_le_succ (Nat.zero_le m))
    nlinarith [sub_pos.mpr hρ_gt1]
  exact ⟨hord, A, hf_hold, holderWith_const_one (1 / 2) 1, holderWith_const_one 0 1,
    hαmax, hdim_gt⟩

/-! ### Erratum 5: Negative Slope Domain Obstruction for Fractional Integrals -/

/-- Counterexample showing that for an even 1-based sub-interval (`i = ⟨1, _⟩` on the uniform
two-piece partition), the affine slope is negative (so `a^(1/2)` does not exist in `ℝ`) and the
fractional integral upper limit satisfies `u(1/2) < u(0)`, making `u(1/2) - t < 0` on
`(u(1/2), u(0))`. -/
theorem erratum_5_theorem_5_2_even_index_domain_obstruction :
    let P := uniformPartition 2 (by omega)
    let i : Fin 2 := ⟨1, by omega⟩
    affineSlope P i = -(1 / 2 : ℝ) ∧
    affineSlope P i < 0 ∧
    (¬ ∃ r : ℝ, r ^ 2 = affineSlope P i) ∧
    affineMap P i (1 / 2) = 3 / 4 ∧
    affineMap P i 0 = 1 ∧
    affineMap P i (1 / 2) < affineMap P i 0 ∧
    ∀ t ∈ Ioo (affineMap P i (1 / 2)) (affineMap P i 0), affineMap P i (1 / 2) - t < 0 := by
  intro P i
  have hnot_even : ¬ Even i.val := by simp [i]
  have hslope : affineSlope P i = -(1 / 2 : ℝ) := by
    rw [affineSlope_def, ite_eq_right_iff.mpr fun h => absurd h hnot_even]; simp [P, i]; norm_num
  have hintercept : affineIntercept P i = 1 := by
    rw [affineIntercept_def, ite_eq_right_iff.mpr fun h => absurd h hnot_even]; simp [P, i]
  have hu12 : affineMap P i (1 / 2) = 3 / 4 := by
    rw [affineMap_apply, hslope, hintercept]; norm_num
  have hu0 : affineMap P i 0 = 1 := by
    rw [affineMap_apply, hslope, hintercept]; norm_num
  refine ⟨hslope, by rw [hslope]; norm_num, ?_, hu12, hu0, by rw [hu12, hu0]; norm_num,
    fun t ht => by linarith [ht.1]⟩
  rintro ⟨r, hr⟩; rw [hslope] at hr; nlinarith [sq_nonneg r]

end

end Papers.arxiv_2206_13186
