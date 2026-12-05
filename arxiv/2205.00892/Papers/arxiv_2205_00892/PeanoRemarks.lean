module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manuj Verma, Amit Priyadarshi, Saurabh
   Verma, "Vector-valued fractal functions: Fractal dimension and Fractional calculus",
   arXiv:2205.00892, https://arxiv.org/abs/2205.00892. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_00892.Setup

import PaperLib.MeasureTheory.Geometric.AhlforsRegular
import PaperLib.MeasureTheory.Geometric.PointwiseFrostman

/-!
# Peano Curve Remarks on Vector-Valued Graph Dimensions

Formalizes the two Peano space-filling curve remarks in Section 3 of Manuj Verma, Amit Priyadarshi,
and Saurabh Verma, *"Vector-valued fractal functions: Fractal dimension and Fractional calculus"*
(`arXiv:2205.00892`):

- `peanoCurve`: the classical 9-branch serpentine Peano space-filling curve
  $\Theta : \mathbb{R} \to \mathbb{R}^2$ (`EuclideanSpace ℝ (Fin 2)`), constructed via its
  decoupled 9-branch univariate fractal interpolation coordinate functions on $[0, 1]$, together
  with $(1/2)$-Hölder continuity (`holderOnWith_peanoCurve`) and surjectivity onto $[0, 1]^2$
  (`image_peanoCurve_Icc`).
- `peano_coord_dims`: each coordinate graph $G(\Theta_i)$ ($i \in \{0, 1\}$) on $[0, 1]$ has exact
  Hausdorff and upper box-counting dimensions $3/2$, whereas the vector-valued graph $G(\Theta)$ on
  $[0, 1]$ has exact Hausdorff and upper box-counting dimensions $2$.
- `remark_3_17_boxDim_not_subadditive`: for $\mathbf{f}(t) = (\Theta_0(t), 0)$ and
  $\mathbf{g}(t) = (0, \Theta_1(t))$ on $[0, 1]$,
  $\overline{\dim}_B(G(\mathbf{f})) = \overline{\dim}_B(G(\mathbf{g})) = 3/2$ while
  $\overline{\dim}_B(G(\mathbf{f} + \mathbf{g})) = 2 > 3/2$, showing that upper box-counting
  dimension of vector-valued graphs fails finite-sum subadditivity in dimension $M \ge 2$.

## Main declarations

- `Papers.«arxiv-2205.00892».peanoCurve`
- `Papers.«arxiv-2205.00892».holderOnWith_peanoCurve`
- `Papers.«arxiv-2205.00892».image_peanoCurve_Icc`
- `Papers.«arxiv-2205.00892».peano_coord_dims`
- `Papers.«arxiv-2205.00892».remark_3_17_boxDim_not_subadditive`

## Source correspondence

- `main.tex`:
  - Section 3, Remark `\label{new9987}` (lines 389–393): `peanoCurve`, `holderOnWith_peanoCurve`,
    `image_peanoCurve_Icc`, `peano_coord_dims`.
  - Section 3, Remark (lines 875–883): `remark_3_17_boxDim_not_subadditive`.

-/

public section

namespace Papers.arxiv_2205_00892

open Dynamics Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal Topology

/-! ### 9-Branch Serpentine Peano Coordinate FIFs -/

private noncomputable def peanoNodes : Fin 10 → ℝ := fun k ↦ (k : ℝ) / 9

private lemma peanoNodes_zero : peanoNodes 0 = 0 := by simp [peanoNodes]

private lemma peanoNodes_last : peanoNodes (Fin.last 9) = 1 := by norm_num [peanoNodes, Fin.last]

private lemma strictMono_peanoNodes : StrictMono peanoNodes := fun i j hij ↦ by
  dsimp [peanoNodes]
  have hij' : (i : ℝ) < (j : ℝ) := Nat.cast_lt.mpr hij
  linarith

private lemma fifScaleCoeff_peanoNodes (k : Fin 9) : fifScaleCoeff peanoNodes k = 1 / 9 := by
  rw [fifScaleCoeff_apply, peanoNodes_zero, peanoNodes_last]
  simp [peanoNodes, Fin.val_succ, Fin.val_castSucc]
  ring

private lemma fifSubMap_peanoNodes (k : Fin 9) (t : ℝ) :
    fifSubMap peanoNodes k t = (t + (k : ℝ)) / 9 := by
  rw [fifSubMap_apply, fifShiftCoeff_apply, fifScaleCoeff_peanoNodes, peanoNodes_zero]
  simp [peanoNodes, Fin.val_castSucc]
  ring

private noncomputable def peanoOrd0 : Fin 10 → ℝ :=
  ![0, 1 / 3, 0, 1 / 3, 2 / 3, 1 / 3, 2 / 3, 1, 2 / 3, 1]

private noncomputable def peanoOrd1 : Fin 10 → ℝ :=
  ![0, 1 / 3, 2 / 3, 1, 2 / 3, 1 / 3, 0, 1 / 3, 2 / 3, 1]

private def peanoCell0 : Fin 9 → Fin 3 := ![0, 0, 0, 1, 1, 1, 2, 2, 2]

private def peanoCell1 : Fin 9 → Fin 3 := ![0, 1, 2, 2, 1, 0, 0, 1, 2]

private structure IsPeanoCoordSpec (q : Fin 10 → ℝ) (c : Fin 9 → Fin 3) : Prop where
  zero_eq : q 0 = 0
  last_eq : q (Fin.last 9) = 1
  cell_endpoints : ∀ k : Fin 9,
    (q k.castSucc = (c k : ℝ) / 3 ∧ q k.succ = ((c k : ℝ) + 1) / 3) ∨
      (q k.castSucc = ((c k : ℝ) + 1) / 3 ∧ q k.succ = (c k : ℝ) / 3)
  card_cell : ∀ m : Fin 3, ((Finset.univ : Finset (Fin 9)).filter (fun k ↦ c k = m)).card = 3

private lemma isPeanoCoordSpec_0 : IsPeanoCoordSpec peanoOrd0 peanoCell0 := by
  refine ⟨by norm_num [peanoOrd0], by norm_num [peanoOrd0, Fin.last], fun k ↦ ?_, fun m ↦ ?_⟩
  · fin_cases k <;> norm_num [peanoOrd0, peanoCell0]
  · fin_cases m <;> decide

private lemma isPeanoCoordSpec_1 : IsPeanoCoordSpec peanoOrd1 peanoCell1 := by
  refine ⟨by norm_num [peanoOrd1], by norm_num [peanoOrd1, Fin.last], fun k ↦ ?_, fun m ↦ ?_⟩
  · fin_cases k <;> norm_num [peanoOrd1, peanoCell1]
  · fin_cases m <;> decide

private noncomputable def peanoScale (q : Fin 10 → ℝ) (k : Fin 9) : ℝ :=
  q k.succ - q k.castSucc

private noncomputable def peanoPerturb (q : Fin 10 → ℝ) (k : Fin 9) : ℝ → ℝ :=
  fun _ ↦ q k.castSucc

private lemma abs_peanoScale_eq {q : Fin 10 → ℝ} {c : Fin 9 → Fin 3}
    (hq : IsPeanoCoordSpec q c) (k : Fin 9) : |peanoScale q k| = 1 / 3 := by
  dsimp [peanoScale]
  rcases hq.cell_endpoints k with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
  · rw [show ((c k : ℝ) + 1) / 3 - (c k : ℝ) / 3 = 1 / 3 by ring]; norm_num
  · rw [show (c k : ℝ) / 3 - ((c k : ℝ) + 1) / 3 = -(1 / 3) by ring]; norm_num

private lemma isRBVerticallyContractive_peanoScale {q : Fin 10 → ℝ} {c : Fin 9 → Fin 3}
    (hq : IsPeanoCoordSpec q c) : IsRBVerticallyContractive (peanoScale q) := by
  rw [isRBVerticallyContractive_iff]
  intro k; rw [abs_peanoScale_eq hq k]; norm_num

private lemma isBanachFIFEndpointJoined_peano {q : Fin 10 → ℝ} {c : Fin 9 → Fin 3}
    (hq : IsPeanoCoordSpec q c) :
    IsBanachFIFEndpointJoined peanoNodes q (peanoScale q) (peanoPerturb q) := by
  refine ⟨fun _ ↦ by simp [hq.zero_eq, peanoPerturb], fun k ↦ ?_⟩
  rw [hq.last_eq]; simp [peanoScale, peanoPerturb]

private noncomputable def peanoModelFIF {q : Fin 10 → ℝ} {c : Fin 9 → Fin 3}
    (hq : IsPeanoCoordSpec q c) : ℝ → ℝ :=
  univariateBanachFIF strictMono_peanoNodes (isRBVerticallyContractive_peanoScale hq)
    (fun _ ↦ continuousOn_const) (isBanachFIFEndpointJoined_peano hq)

private lemma continuous_peanoModelFIF {q : Fin 10 → ℝ} {c : Fin 9 → Fin 3}
    (hq : IsPeanoCoordSpec q c) : Continuous (peanoModelFIF hq) :=
  continuous_univariateBanachFIF strictMono_peanoNodes (isRBVerticallyContractive_peanoScale hq)
    (fun _ ↦ continuousOn_const) (isBanachFIFEndpointJoined_peano hq)

private lemma peanoModelFIF_subMap {q : Fin 10 → ℝ} {c : Fin 9 → Fin 3}
    (hq : IsPeanoCoordSpec q c) (k : Fin 9) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    peanoModelFIF hq ((t + (k : ℝ)) / 9) = peanoScale q k * peanoModelFIF hq t + q k.castSucc := by
  have ht' : t ∈ Icc (peanoNodes 0) (peanoNodes (Fin.last 9)) := by
    rwa [peanoNodes_zero, peanoNodes_last]
  simpa [peanoModelFIF, fifSubMap_peanoNodes, peanoPerturb, smul_eq_mul] using
    univariateBanachFIF_fifSubMap_eq strictMono_peanoNodes (isRBVerticallyContractive_peanoScale hq)
      (fun _ ↦ continuousOn_const) (isBanachFIFEndpointJoined_peano hq) k ht'

private lemma peanoModelFIF_zero {q : Fin 10 → ℝ} {c : Fin 9 → Fin 3}
    (hq : IsPeanoCoordSpec q c) : peanoModelFIF hq 0 = 0 := by
  have h : peanoModelFIF hq (peanoNodes 0) = q 0 :=
    univariateBanachFIF_node strictMono_peanoNodes (isRBVerticallyContractive_peanoScale hq)
      (fun _ ↦ continuousOn_const) (isBanachFIFEndpointJoined_peano hq) 0
  rwa [peanoNodes_zero, hq.zero_eq] at h

private lemma peanoModelFIF_one {q : Fin 10 → ℝ} {c : Fin 9 → Fin 3}
    (hq : IsPeanoCoordSpec q c) : peanoModelFIF hq 1 = 1 := by
  have h : peanoModelFIF hq (peanoNodes (Fin.last 9)) = q (Fin.last 9) :=
    univariateBanachFIF_node strictMono_peanoNodes (isRBVerticallyContractive_peanoScale hq)
      (fun _ ↦ continuousOn_const) (isBanachFIFEndpointJoined_peano hq) (Fin.last 9)
  rwa [peanoNodes_last, hq.last_eq] at h

private lemma peanoBranch_mem_cell {q : Fin 10 → ℝ} {c : Fin 9 → Fin 3}
    (hq : IsPeanoCoordSpec q c) (k : Fin 9) {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) :
    peanoScale q k * y + q k.castSucc ∈ Icc ((c k : ℝ) / 3) (((c k : ℝ) + 1) / 3) := by
  dsimp [peanoScale]
  rcases hq.cell_endpoints k with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] <;>
    exact ⟨by linarith [hy.1, hy.2], by linarith [hy.1, hy.2]⟩

private lemma peanoCell_subset_Icc (m : Fin 3) :
    Icc ((m : ℝ) / 3) (((m : ℝ) + 1) / 3) ⊆ Icc (0 : ℝ) 1 := fun _ hx ↦ by
  have hm : (m : ℝ) ≤ 2 := by exact_mod_cast Nat.le_of_lt_succ m.2
  exact ⟨by linarith [hx.1, Nat.cast_nonneg (α := ℝ) m.1], by linarith [hx.2]⟩

private lemma exists_peanoBranch_decomp {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ∃ (k : Fin 9) (s : ℝ), s ∈ Icc (0 : ℝ) 1 ∧ t = (s + (k : ℝ)) / 9 := by
  have ht' : t ∈ ⋃ k : Fin 9, Icc (peanoNodes k.castSucc) (peanoNodes k.succ) := by
    rw [iUnion_Icc_eq_Icc strictMono_peanoNodes.monotone, peanoNodes_zero, peanoNodes_last]
    exact ht
  obtain ⟨k, hk⟩ := mem_iUnion.mp ht'
  rw [← image_fifSubMap_Icc strictMono_peanoNodes k, peanoNodes_zero, peanoNodes_last] at hk
  rcases hk with ⟨s, hs, rfl⟩
  exact ⟨k, s, hs, fifSubMap_peanoNodes k s⟩

private lemma peanoModelFIF_mem_Icc {q : Fin 10 → ℝ} {c : Fin 9 → Fin 3}
    (hq : IsPeanoCoordSpec q c) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    peanoModelFIF hq t ∈ Icc (0 : ℝ) 1 := by
  let d : ℝ → ℝ := fun y ↦ |y - min 1 (max 0 y)|
  have hd_le_of_mem : ∀ z w : ℝ, w ∈ Icc (0 : ℝ) 1 → d z ≤ |z - w| := fun z w hw ↦ by
    dsimp [d]
    rcases lt_trichotomy z 0 with hz0 | rfl | hz_pos
    · rw [max_eq_left hz0.le, min_eq_right zero_le_one, abs_of_neg (by linarith),
        abs_of_neg (by linarith [hw.1])]; linarith [hw.1]
    · simp
    · rcases le_or_gt z 1 with hz1 | hz1
      · rw [max_eq_right hz_pos.le, min_eq_right hz1, sub_self, abs_zero]; exact abs_nonneg _
      · rw [max_eq_right hz_pos.le, min_eq_left hz1.le, abs_of_pos (by linarith),
          abs_of_pos (by linarith [hw.2])]; linarith [hw.2]
  have hd_cont : ContinuousOn (fun s ↦ d (peanoModelFIF hq s)) (Icc 0 1) :=
    (continuous_abs.comp ((continuous_peanoModelFIF hq).sub
      (continuous_const.min (continuous_const.max (continuous_peanoModelFIF hq))))).continuousOn
  obtain ⟨t₀, ht₀, hmax⟩ :=
    isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one) hd_cont
  obtain ⟨k, s₀, hs₀, rfl⟩ := exists_peanoBranch_decomp ht₀
  let y' : ℝ := min 1 (max 0 (peanoModelFIF hq s₀))
  have hy' : y' ∈ Icc (0 : ℝ) 1 := ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩
  have hw_mem : peanoScale q k * y' + q k.castSucc ∈ Icc (0 : ℝ) 1 :=
    peanoCell_subset_Icc (c k) (peanoBranch_mem_cell hq k hy')
  have hstep : d (peanoModelFIF hq ((s₀ + (k : ℝ)) / 9)) ≤
      (1 / 3) * d (peanoModelFIF hq s₀) := by
    rw [peanoModelFIF_subMap hq k hs₀]
    refine (hd_le_of_mem _ _ hw_mem).trans_eq ?_
    rw [show peanoScale q k * peanoModelFIF hq s₀ + q k.castSucc -
        (peanoScale q k * y' + q k.castSucc) =
        peanoScale q k * (peanoModelFIF hq s₀ - y') by ring,
      abs_mul, abs_peanoScale_eq hq k]
  have hs₀_le : d (peanoModelFIF hq s₀) ≤ d (peanoModelFIF hq ((s₀ + (k : ℝ)) / 9)) :=
    isMaxOn_iff.mp hmax s₀ hs₀
  have ht_le : d (peanoModelFIF hq t) ≤ d (peanoModelFIF hq ((s₀ + (k : ℝ)) / 9)) :=
    isMaxOn_iff.mp hmax t ht
  have hd_nn : 0 ≤ d (peanoModelFIF hq t) := abs_nonneg _
  have h0 : d (peanoModelFIF hq t) = 0 := by linarith
  have heq : peanoModelFIF hq t = min 1 (max 0 (peanoModelFIF hq t)) :=
    sub_eq_zero.mp (abs_eq_zero.mp h0)
  rw [heq]
  exact ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩

/-! ### `(1/2)`-Hölder Continuity of Peano Coordinates -/

private lemma one_ninth_pow_succ_le (n : ℕ) : (1 / 9 : ℝ) ^ (n + 1) ≤ 1 / 9 := by
  simpa using pow_le_pow_of_le_one (by positivity : (0 : ℝ) ≤ 1 / 9) (by norm_num) (Nat.succ_pos n)

private lemma peanoModelFIF_le_of_le_pow {q : Fin 10 → ℝ} {c : Fin 9 → Fin 3}
    (hq : IsPeanoCoordSpec q c) :
    ∀ (n : ℕ) {t : ℝ}, t ∈ Icc (0 : ℝ) 1 → t ≤ (1 / 9 : ℝ) ^ n →
      peanoModelFIF hq t ≤ (1 / 3 : ℝ) ^ n := by
  intro n; induction n with
  | zero => intro t ht _; simpa using (peanoModelFIF_mem_Icc hq ht).2
  | succ n ih =>
    intro t ht htn
    have hs_mem : 9 * t ∈ Icc (0 : ℝ) 1 :=
      ⟨by linarith [ht.1], by linarith [htn.trans (one_ninth_pow_succ_le n)]⟩
    have hs_le : 9 * t ≤ (1 / 9 : ℝ) ^ n := by rw [pow_succ] at htn; linarith
    have ht_eq : t = (9 * t + ((0 : Fin 9) : ℝ)) / 9 := by simp
    have hscale0 : peanoScale q 0 = 1 / 3 := by
      have hcast0 : (0 : Fin 9).castSucc = 0 := rfl
      rcases hq.cell_endpoints 0 with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [peanoScale, h1, h2]; ring
      · exfalso
        rw [hcast0, hq.zero_eq] at h1
        linarith [Nat.cast_nonneg (α := ℝ) (c 0).1]
    rw [ht_eq, peanoModelFIF_subMap hq 0 hs_mem, hscale0,
      show q ((0 : Fin 9).castSucc) = 0 from hq.zero_eq, add_zero, pow_succ]
    linarith [ih hs_mem hs_le]

private lemma one_sub_peanoModelFIF_le_of_le_pow {q : Fin 10 → ℝ} {c : Fin 9 → Fin 3}
    (hq : IsPeanoCoordSpec q c) :
    ∀ (n : ℕ) {t : ℝ}, t ∈ Icc (0 : ℝ) 1 → 1 - t ≤ (1 / 9 : ℝ) ^ n →
      1 - peanoModelFIF hq t ≤ (1 / 3 : ℝ) ^ n := by
  intro n; induction n with
  | zero => intro t ht _; have h := (peanoModelFIF_mem_Icc hq ht).1; norm_num; linarith
  | succ n ih =>
    intro t ht htn
    let k₈ : Fin 9 := ⟨8, by decide⟩
    have hs_mem : 9 * t - 8 ∈ Icc (0 : ℝ) 1 :=
      ⟨by linarith [htn.trans (one_ninth_pow_succ_le n)], by linarith [ht.2]⟩
    have hs_le : 1 - (9 * t - 8) ≤ (1 / 9 : ℝ) ^ n := by rw [pow_succ] at htn; linarith
    have ht_eq : t = ((9 * t - 8) + (k₈ : ℝ)) / 9 := by simp [k₈]
    have hk8_succ : k₈.succ = Fin.last 9 := rfl
    have h8 : peanoScale q k₈ = 1 / 3 ∧ q k₈.castSucc = 2 / 3 := by
      rcases hq.cell_endpoints k₈ with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · have hb' : ((c k₈ : ℝ) + 1) / 3 = 1 := by rw [← hb, hk8_succ, hq.last_eq]
        have ha' : q k₈.castSucc = 2 / 3 := by rw [ha]; linarith
        refine ⟨?_, ha'⟩
        rw [peanoScale, hk8_succ, hq.last_eq, ha']; ring
      · exfalso
        rw [hk8_succ, hq.last_eq] at hb
        have hc_lt : (c k₈ : ℝ) ≤ 2 := by exact_mod_cast Nat.le_of_lt_succ (c k₈).2
        linarith
    rw [ht_eq, peanoModelFIF_subMap hq k₈ hs_mem, h8.1, h8.2, pow_succ]
    linarith [ih hs_mem hs_le]

private lemma peanoModelFIF_diff_le_of_le_pow {q : Fin 10 → ℝ} {c : Fin 9 → Fin 3}
    (hq : IsPeanoCoordSpec q c) :
    ∀ (n : ℕ) {t₁ t₂ : ℝ}, t₁ ∈ Icc (0 : ℝ) 1 → t₂ ∈ Icc (0 : ℝ) 1 →
      |t₁ - t₂| ≤ (1 / 9 : ℝ) ^ n →
      |peanoModelFIF hq t₁ - peanoModelFIF hq t₂| ≤ 2 * (1 / 3 : ℝ) ^ n := by
  intro n; induction n with
  | zero =>
    intro t₁ t₂ ht₁ ht₂ _
    have h1 := peanoModelFIF_mem_Icc hq ht₁
    have h2 := peanoModelFIF_mem_Icc hq ht₂
    rw [pow_zero, mul_one, abs_le]
    exact ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩
  | succ n ih =>
    have hwlog : ∀ {u v : ℝ}, u ∈ Icc (0 : ℝ) 1 → v ∈ Icc (0 : ℝ) 1 → u ≤ v →
        v - u ≤ (1 / 9 : ℝ) ^ (n + 1) →
        |peanoModelFIF hq u - peanoModelFIF hq v| ≤ 2 * (1 / 3 : ℝ) ^ (n + 1) := by
      intro u v hu hv huv hdiff
      have hdiff_19 : v - u ≤ 1 / 9 := hdiff.trans (one_ninth_pow_succ_le n)
      let m : ℕ := min 8 ⌊9 * u⌋₊
      have hm_lt9 : m < 9 := Nat.lt_succ_of_le (min_le_left 8 _)
      let km : Fin 9 := ⟨m, hm_lt9⟩
      have hu_lo : (m : ℝ) / 9 ≤ u := by
        rcases le_total 8 ⌊9 * u⌋₊ with h8 | hlt8
        · have hm8 : m = 8 := min_eq_left h8
          have hfl := Nat.floor_le (mul_nonneg (by norm_num) hu.1 : 0 ≤ 9 * u)
          have h8' : (8 : ℝ) ≤ 9 * u := (by exact_mod_cast h8 : (8 : ℝ) ≤ ⌊9 * u⌋₊).trans hfl
          rw [hm8]; linarith
        · rw [show m = ⌊9 * u⌋₊ from min_eq_right hlt8]
          have hfl := Nat.floor_le (mul_nonneg (by norm_num) hu.1 : 0 ≤ 9 * u)
          linarith
      have hu_hi : u ≤ ((m : ℝ) + 1) / 9 := by
        rcases le_total 8 ⌊9 * u⌋₊ with h8 | hlt8
        · rw [show m = 8 from min_eq_left h8]; linarith [hu.2]
        · rw [show m = ⌊9 * u⌋₊ from min_eq_right hlt8]
          have hlt := Nat.lt_floor_add_one (9 * u)
          linarith
      by_cases hv_same : v ≤ ((m : ℝ) + 1) / 9
      · let s₁ : ℝ := 9 * u - (m : ℝ)
        let s₂ : ℝ := 9 * v - (m : ℝ)
        have hs₁ : s₁ ∈ Icc (0 : ℝ) 1 := ⟨by dsimp [s₁]; linarith, by dsimp [s₁]; linarith⟩
        have hs₂ : s₂ ∈ Icc (0 : ℝ) 1 := ⟨by dsimp [s₂]; linarith, by dsimp [s₂]; linarith⟩
        have hs_diff : |s₁ - s₂| ≤ (1 / 9 : ℝ) ^ n := by
          rw [show s₁ - s₂ = -(9 * (v - u)) by dsimp [s₁, s₂]; ring, abs_neg,
            abs_of_nonneg (by linarith)]
          rw [pow_succ] at hdiff; linarith
        have hu_eq : u = (s₁ + (km : ℝ)) / 9 := by dsimp [s₁, km]; ring
        have hv_eq : v = (s₂ + (km : ℝ)) / 9 := by dsimp [s₂, km]; ring
        rw [hu_eq, hv_eq, peanoModelFIF_subMap hq km hs₁, peanoModelFIF_subMap hq km hs₂,
          show peanoScale q km * peanoModelFIF hq s₁ + q km.castSucc -
              (peanoScale q km * peanoModelFIF hq s₂ + q km.castSucc) =
              peanoScale q km * (peanoModelFIF hq s₁ - peanoModelFIF hq s₂) by ring,
          abs_mul, abs_peanoScale_eq hq km, pow_succ]
        linarith [ih hs₁ hs₂ hs_diff]
      · push Not at hv_same
        have hm_lt8 : m < 8 := by
          by_contra hge8
          have hm8 : m = 8 := by omega
          rw [hm8] at hv_same; linarith [hv.2]
        let km1 : Fin 9 := ⟨m + 1, by omega⟩
        let p : ℝ := ((m : ℝ) + 1) / 9
        let s₁ : ℝ := 9 * u - (m : ℝ)
        let s₂ : ℝ := 9 * v - ((m : ℝ) + 1)
        have hs₁ : s₁ ∈ Icc (0 : ℝ) 1 := ⟨by dsimp [s₁]; linarith, by dsimp [s₁]; linarith⟩
        have hs₂ : s₂ ∈ Icc (0 : ℝ) 1 :=
          ⟨by dsimp [s₂]; linarith, by dsimp [s₂]; linarith [hu_hi, hdiff_19]⟩
        have hs₁_end : 1 - s₁ ≤ (1 / 9 : ℝ) ^ n := by
          rw [pow_succ] at hdiff; dsimp [s₁]; linarith
        have hs₂_end : s₂ ≤ (1 / 9 : ℝ) ^ n := by
          rw [pow_succ] at hdiff; dsimp [s₂]; linarith
        have hu_eq : u = (s₁ + (km : ℝ)) / 9 := by dsimp [s₁, km]; ring
        have hp_eq1 : p = (1 + (km : ℝ)) / 9 := by dsimp [p, km]; ring
        have hp_eq2 : p = (0 + (km1 : ℝ)) / 9 := by simp [p, km1]
        have hv_eq : v = (s₂ + (km1 : ℝ)) / 9 := by dsimp [s₂, km1]; push_cast; ring
        have hb1 : |peanoModelFIF hq u - peanoModelFIF hq p| ≤ (1 / 3 : ℝ) ^ (n + 1) := by
          rw [hu_eq, hp_eq1, peanoModelFIF_subMap hq km hs₁,
            peanoModelFIF_subMap hq km ⟨zero_le_one, le_rfl⟩, peanoModelFIF_one hq,
            show peanoScale q km * peanoModelFIF hq s₁ + q km.castSucc -
                (peanoScale q km * 1 + q km.castSucc) =
                -(peanoScale q km * (1 - peanoModelFIF hq s₁)) by ring,
            abs_neg, abs_mul, abs_peanoScale_eq hq km,
            abs_of_nonneg (sub_nonneg.mpr (peanoModelFIF_mem_Icc hq hs₁).2), pow_succ]
          linarith [one_sub_peanoModelFIF_le_of_le_pow hq n hs₁ hs₁_end]
        have hb2 : |peanoModelFIF hq p - peanoModelFIF hq v| ≤ (1 / 3 : ℝ) ^ (n + 1) := by
          rw [hp_eq2, hv_eq, peanoModelFIF_subMap hq km1 ⟨le_rfl, zero_le_one⟩,
            peanoModelFIF_subMap hq km1 hs₂, peanoModelFIF_zero hq,
            show peanoScale q km1 * 0 + q km1.castSucc -
                (peanoScale q km1 * peanoModelFIF hq s₂ + q km1.castSucc) =
                -(peanoScale q km1 * peanoModelFIF hq s₂) by ring,
            abs_neg, abs_mul, abs_peanoScale_eq hq km1,
            abs_of_nonneg (peanoModelFIF_mem_Icc hq hs₂).1, pow_succ]
          linarith [peanoModelFIF_le_of_le_pow hq n hs₂ hs₂_end]
        have htri := abs_sub_le (peanoModelFIF hq u) (peanoModelFIF hq p) (peanoModelFIF hq v)
        linarith
    intro t₁ t₂ ht₁ ht₂ hdiff
    rcases le_total t₁ t₂ with h12 | h21
    · exact hwlog ht₁ ht₂ h12 (by rwa [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h12)] at hdiff)
    · rw [abs_sub_comm]
      exact hwlog ht₂ ht₁ h21 (by rwa [abs_of_nonneg (sub_nonneg.mpr h21)] at hdiff)

private lemma holderOnWith_of_dist_le_real {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] {C r : ℝ≥0} {f : X → Y} {s : Set X}
    (h : ∀ x ∈ s, ∀ y ∈ s, dist (f x) (f y) ≤ (C : ℝ) * dist x y ^ (r : ℝ)) :
    HolderOnWith C r f s := fun x hx y hy ↦ by
  rw [edist_dist, edist_dist]
  refine (ENNReal.ofReal_le_ofReal (h x hx y hy)).trans_eq ?_
  rw [ENNReal.ofReal_mul C.coe_nonneg, ENNReal.ofReal_coe_nnreal,
    ENNReal.ofReal_rpow_of_nonneg dist_nonneg r.coe_nonneg]

private lemma holderOnWith_peanoModelFIF {q : Fin 10 → ℝ} {c : Fin 9 → Fin 3}
    (hq : IsPeanoCoordSpec q c) :
    HolderOnWith 6 (1 / 2 : ℝ≥0) (peanoModelFIF hq) (Icc (0 : ℝ) 1) := by
  classical
  refine holderOnWith_of_dist_le_real fun t₁ ht₁ t₂ ht₂ ↦ ?_
  rw [Real.dist_eq, Real.dist_eq]
  rcases eq_or_ne t₁ t₂ with rfl | hne
  · simp
  · set d : ℝ := |t₁ - t₂|
    have hd_pos : 0 < d := abs_pos.mpr (sub_ne_zero.mpr hne)
    have hd_le1 : d ≤ 1 := abs_le.mpr ⟨by linarith [ht₁.1, ht₂.2], by linarith [ht₁.2, ht₂.1]⟩
    have hex : ∃ m : ℕ, (1 / 9 : ℝ) ^ m < d :=
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 9)
        (by norm_num : (1 / 9 : ℝ) < 1)).eventually (gt_mem_nhds hd_pos)).exists
    let m : ℕ := Nat.find hex
    have hm_lt : (1 / 9 : ℝ) ^ m < d := Nat.find_spec hex
    have hm_ne0 : m ≠ 0 := fun h0 ↦ by rw [h0, pow_zero] at hm_lt; linarith
    let n : ℕ := m - 1
    have hm_eq : n + 1 = m := Nat.sub_add_cancel (Nat.pos_of_ne_zero hm_ne0)
    have hn_lt : n < Nat.find hex := by change n < m; omega
    have hn_ge : d ≤ (1 / 9 : ℝ) ^ n := not_lt.mp (Nat.find_min hex hn_lt)
    have hdiff := peanoModelFIF_diff_le_of_le_pow hq n ht₁ ht₂ hn_ge
    have hpow_le : (1 / 3 : ℝ) ^ (n + 1) ≤ d ^ (1 / 2 : ℝ) := by
      have hsq : ((1 / 3 : ℝ) ^ (n + 1)) ^ 2 ≤ (d ^ (1 / 2 : ℝ)) ^ 2 := by
        have h1 : ((1 / 3 : ℝ) ^ (n + 1)) ^ 2 = (1 / 9 : ℝ) ^ (n + 1) := by
          rw [← pow_mul, mul_comm, pow_mul]; norm_num
        have h2 : (d ^ (1 / 2 : ℝ)) ^ 2 = d := by
          rw [← Real.rpow_natCast (d ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul hd_pos.le]; norm_num
        rw [h1, h2, hm_eq]; exact hm_lt.le
      exact le_of_sq_le_sq hsq (Real.rpow_nonneg hd_pos.le _)
    calc |peanoModelFIF hq t₁ - peanoModelFIF hq t₂|
        ≤ 2 * (1 / 3 : ℝ) ^ n := hdiff
      _ = 6 * (1 / 3 : ℝ) ^ (n + 1) := by rw [pow_succ]; ring
      _ ≤ (6 : ℝ≥0) * d ^ ((1 / 2 : ℝ≥0) : ℝ) := by push_cast; linarith

/-! ### Pushforward Lebesgue Measure Bounds & Exact Coordinate Dimension `3 / 2` -/

private lemma volume_peanoSubMap_image (k : Fin 9) (A : Set ℝ) :
    volume ((fun s : ℝ ↦ (s + (k : ℝ)) / 9) '' A) = ENNReal.ofReal (1 / 9) * volume A := by
  have heq : (fun s : ℝ ↦ (s + (k : ℝ)) / 9) '' A =
      (9 * ·) ⁻¹' ((· + (-(k : ℝ))) ⁻¹' A) := by
    ext x; simp only [mem_image, mem_preimage]
    exact ⟨fun ⟨s, hs, hx⟩ ↦ by rw [← hx]; ring_nf; simpa using hs,
      fun hx ↦ ⟨9 * x + -(k : ℝ), hx, by ring⟩⟩
  rw [heq, Real.volume_preimage_mul_left (by norm_num : (9 : ℝ) ≠ 0), measure_preimage_add_right]
  norm_num

private lemma volume_levelSet_peanoModelFIF_eq_zero {q : Fin 10 → ℝ} {c : Fin 9 → Fin 3}
    (hq : IsPeanoCoordSpec q c) (y : ℝ) :
    volume {s ∈ Icc (0 : ℝ) 1 | peanoModelFIF hq s = y} = 0 := by
  have hpow : ∀ n : ℕ, ∀ z : ℝ,
      volume {s ∈ Icc (0 : ℝ) 1 | peanoModelFIF hq s = z} ≤
        ENNReal.ofReal ((2 / 3 : ℝ) ^ n) := by
    intro n; induction n with
    | zero =>
      intro z
      calc volume {s ∈ Icc (0 : ℝ) 1 | peanoModelFIF hq s = z}
          ≤ volume (Icc (0 : ℝ) 1) := measure_mono fun _ h ↦ h.1
        _ = ENNReal.ofReal ((2 / 3 : ℝ) ^ 0) := by rw [Real.volume_Icc]; norm_num
    | succ n ih =>
      intro z
      obtain ⟨m₀, hm₀⟩ : ∃ m₀ : Fin 3, z ∉ Icc ((m₀ : ℝ) / 3) (((m₀ : ℝ) + 1) / 3) := by
        by_cases hz : z < 1 / 2
        · refine ⟨2, fun h ↦ ?_⟩; norm_num at h; linarith [h.1]
        · refine ⟨0, fun h ↦ ?_⟩; norm_num at h; linarith [h.2]
      let S : Finset (Fin 9) := (Finset.univ : Finset (Fin 9)).filter fun k ↦ c k ≠ m₀
      have hcard_S : S.card = 6 := by
        have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin 9)))
          (fun k : Fin 9 ↦ c k = m₀)
        have hc3 := hq.card_cell m₀
        simp only [Finset.card_univ, Fintype.card_fin] at hpart
        dsimp [S]; omega
      have hcov : {s ∈ Icc (0 : ℝ) 1 | peanoModelFIF hq s = z} ⊆
          ⋃ k ∈ S, (fun t : ℝ ↦ (t + (k : ℝ)) / 9) ''
            {t ∈ Icc (0 : ℝ) 1 |
              peanoModelFIF hq t = (z - q k.castSucc) / peanoScale q k} := by
        rintro s ⟨hs, hfs⟩
        obtain ⟨k, t, ht, rfl⟩ := exists_peanoBranch_decomp hs
        rw [peanoModelFIF_subMap hq k ht] at hfs
        have hck_ne : c k ≠ m₀ := fun heq ↦ hm₀ (heq ▸ hfs ▸
          peanoBranch_mem_cell hq k (peanoModelFIF_mem_Icc hq ht))
        have hscale_ne : peanoScale q k ≠ 0 := by
          intro h0; have := abs_peanoScale_eq hq k; rw [h0, abs_zero] at this; norm_num at this
        refine mem_iUnion₂.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hck_ne⟩, t,
          ⟨ht, ?_⟩, rfl⟩
        field_simp [hscale_ne]; linarith
      calc volume {s ∈ Icc (0 : ℝ) 1 | peanoModelFIF hq s = z}
          ≤ ∑ k ∈ S, volume ((fun t : ℝ ↦ (t + (k : ℝ)) / 9) ''
              {t ∈ Icc (0 : ℝ) 1 |
                peanoModelFIF hq t = (z - q k.castSucc) / peanoScale q k}) :=
            (measure_mono hcov).trans (measure_biUnion_finset_le _ _)
        _ ≤ ∑ _k ∈ S, ENNReal.ofReal (1 / 9) * ENNReal.ofReal ((2 / 3 : ℝ) ^ n) :=
            Finset.sum_le_sum fun k _ ↦ by
              rw [volume_peanoSubMap_image]; exact mul_le_mul_of_nonneg_left (ih _) zero_le
        _ = ENNReal.ofReal ((2 / 3 : ℝ) ^ (n + 1)) := by
            rw [Finset.sum_const, hcard_S, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
              ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num), pow_succ]
            push_cast; congr 1; ring
  have htend : Tendsto (fun n : ℕ ↦ ENNReal.ofReal ((2 / 3 : ℝ) ^ n)) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 2 / 3)
        (by norm_num : (2 / 3 : ℝ) < 1))
  exact le_antisymm (ge_of_tendsto htend (Eventually.of_forall fun n ↦ hpow n y)) zero_le

private lemma volume_preimage_ternary_Ioo_le {q : Fin 10 → ℝ} {c : Fin 9 → Fin 3}
    (hq : IsPeanoCoordSpec q c) :
    ∀ (n : ℕ) (m : ℤ),
      volume {s ∈ Icc (0 : ℝ) 1 |
          peanoModelFIF hq s ∈ Ioo ((m : ℝ) / 3 ^ n) (((m : ℝ) + 1) / 3 ^ n)} ≤
        ENNReal.ofReal ((1 / 3 : ℝ) ^ n) := by
  intro n; induction n with
  | zero =>
    intro m
    calc volume {s ∈ Icc (0 : ℝ) 1 | peanoModelFIF hq s ∈ Ioo ((m : ℝ) / 3 ^ 0) _}
        ≤ volume (Icc (0 : ℝ) 1) := measure_mono fun _ h ↦ h.1
      _ = ENNReal.ofReal ((1 / 3 : ℝ) ^ 0) := by rw [Real.volume_Icc]; norm_num
  | succ n ih =>
    intro m
    have h3n_pos : (0 : ℝ) < (3 : ℝ) ^ n := by positivity
    have h3n1_pos : (0 : ℝ) < (3 : ℝ) ^ (n + 1) := by positivity
    by_cases hm_range : 0 ≤ m ∧ m < (3 : ℤ) ^ (n + 1)
    · obtain ⟨hm0, hm_hi⟩ := hm_range
      let m_nat : ℕ := m.toNat
      have hm_nat_eq : (m_nat : ℤ) = m := Int.toNat_of_nonneg hm0
      have hm_nat_lt : m_nat < 3 ^ (n + 1) := by
        zify at hm_hi ⊢; rwa [hm_nat_eq]
      have h3n_nat : 0 < 3 ^ n := Nat.pow_pos (by decide)
      let q_div : ℕ := m_nat / 3 ^ n
      have hq_lt3 : q_div < 3 := by
        dsimp [q_div]; rw [Nat.div_lt_iff_lt_mul h3n_nat, ← pow_succ']; exact hm_nat_lt
      let c₀ : Fin 3 := ⟨q_div, hq_lt3⟩
      let r_nat : ℕ := m_nat % 3 ^ n
      let r_mod : ℤ := r_nat
      have hr0 : 0 ≤ r_mod := Nat.cast_nonneg _
      have hr_nat_lt : r_nat < 3 ^ n := Nat.mod_lt m_nat h3n_nat
      have hr_lt : r_mod < (3 : ℤ) ^ n := by dsimp [r_mod]; exact_mod_cast hr_nat_lt
      have hm_decomp : (m : ℝ) = (c₀ : ℝ) * (3 : ℝ) ^ n + (r_mod : ℝ) := by
        have hdiv : m_nat = 3 ^ n * q_div + r_nat := (Nat.div_add_mod m_nat (3 ^ n)).symm
        have hcast : (m_nat : ℝ) = (3 : ℝ) ^ n * (q_div : ℝ) + (r_nat : ℝ) := by
          exact_mod_cast hdiv
        have hm_real : (m : ℝ) = (m_nat : ℝ) := by exact_mod_cast hm_nat_eq.symm
        have hr_real : (r_mod : ℝ) = (r_nat : ℝ) := Int.cast_natCast r_nat
        rw [hm_real, hr_real, hcast]; dsimp [c₀]; ring
      let S : Finset (Fin 9) := (Finset.univ : Finset (Fin 9)).filter fun k ↦ c k = c₀
      have hcard_S : S.card = 3 := hq.card_cell c₀
      let idxOf : Fin 9 → ℤ := fun k ↦
        if 0 ≤ peanoScale q k then r_mod else (3 : ℤ) ^ n - 1 - r_mod
      have hcov : {s ∈ Icc (0 : ℝ) 1 |
            peanoModelFIF hq s ∈ Ioo ((m : ℝ) / 3 ^ (n + 1)) (((m : ℝ) + 1) / 3 ^ (n + 1))} ⊆
          ⋃ k ∈ S, (fun t : ℝ ↦ (t + (k : ℝ)) / 9) ''
            {t ∈ Icc (0 : ℝ) 1 | peanoModelFIF hq t ∈
              Ioo ((idxOf k : ℝ) / 3 ^ n) (((idxOf k : ℝ) + 1) / 3 ^ n)} := by
        rintro s ⟨hs, hfs⟩
        obtain ⟨k, t, ht, rfl⟩ := exists_peanoBranch_decomp hs
        rw [peanoModelFIF_subMap hq k ht] at hfs
        have hcell_t := peanoBranch_mem_cell hq k (peanoModelFIF_mem_Icc hq ht)
        have hJ_sub : Ioo ((m : ℝ) / 3 ^ (n + 1)) (((m : ℝ) + 1) / 3 ^ (n + 1)) ⊆
            Ioo ((c₀ : ℝ) / 3) (((c₀ : ℝ) + 1) / 3) := fun y hy ↦ by
          have hr0' : (0 : ℝ) ≤ r_mod := by exact_mod_cast hr0
          have hr1' : (r_mod : ℝ) + 1 ≤ (3 : ℝ) ^ n := by exact_mod_cast hr_lt
          refine ⟨?_, ?_⟩
          · calc (c₀ : ℝ) / 3 = ((c₀ : ℝ) * (3 : ℝ) ^ n) / (3 : ℝ) ^ (n + 1) := by
                  rw [pow_succ]; field_simp [h3n_pos.ne']
              _ ≤ (m : ℝ) / (3 : ℝ) ^ (n + 1) := by gcongr; linarith [hm_decomp]
              _ < y := hy.1
          · calc y < ((m : ℝ) + 1) / (3 : ℝ) ^ (n + 1) := hy.2
              _ ≤ (((c₀ : ℝ) + 1) * (3 : ℝ) ^ n) / (3 : ℝ) ^ (n + 1) := by
                  gcongr; linarith [hm_decomp]
              _ = ((c₀ : ℝ) + 1) / 3 := by rw [pow_succ]; field_simp [h3n_pos.ne']
        have hfs_c0 := hJ_sub hfs
        have hck_eq : c k = c₀ := by
          ext; by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have hle : (c k : ℝ) + 1 ≤ (c₀ : ℝ) := by exact_mod_cast hlt
            linarith [hcell_t.2, hfs_c0.1]
          · have hle : (c₀ : ℝ) + 1 ≤ (c k : ℝ) := by exact_mod_cast hgt
            linarith [hcell_t.1, hfs_c0.2]
        refine mem_iUnion₂.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hck_eq⟩,
          t, ⟨ht, ?_⟩, rfl⟩
        rcases hq.cell_endpoints k with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · have hidx : idxOf k = r_mod := by
            dsimp only [idxOf]; split_ifs with hcond
            · rfl
            · exfalso; rw [peanoScale, ha, hb] at hcond; linarith
          rw [hidx]
          rw [peanoScale, ha, hb, hck_eq] at hfs
          have hlo : (r_mod : ℝ) / 3 ^ n < peanoModelFIF hq t := by
            have := (div_lt_iff₀ h3n1_pos).mp hfs.1
            rw [pow_succ, hm_decomp] at this
            rw [div_lt_iff₀ h3n_pos]; linarith
          have hhi : peanoModelFIF hq t < ((r_mod : ℝ) + 1) / 3 ^ n := by
            have := (lt_div_iff₀ h3n1_pos).mp hfs.2
            rw [pow_succ, hm_decomp] at this
            rw [lt_div_iff₀ h3n_pos]; linarith
          exact ⟨hlo, hhi⟩
        · have hidx : idxOf k = (3 : ℤ) ^ n - 1 - r_mod := by
            dsimp only [idxOf]; split_ifs with hcond
            · exfalso; rw [peanoScale, ha, hb] at hcond; linarith
            · rfl
          rw [hidx]
          rw [peanoScale, ha, hb, hck_eq] at hfs
          push_cast
          have hlo : ((3 : ℝ) ^ n - 1 - (r_mod : ℝ)) / 3 ^ n < peanoModelFIF hq t := by
            have := (lt_div_iff₀ h3n1_pos).mp hfs.2
            rw [pow_succ, hm_decomp] at this
            rw [div_lt_iff₀ h3n_pos]; linarith
          have hhi : peanoModelFIF hq t < ((3 : ℝ) ^ n - 1 - (r_mod : ℝ) + 1) / 3 ^ n := by
            have := (div_lt_iff₀ h3n1_pos).mp hfs.1
            rw [pow_succ, hm_decomp] at this
            rw [lt_div_iff₀ h3n_pos]; linarith
          exact ⟨hlo, hhi⟩
      calc volume {s ∈ Icc (0 : ℝ) 1 |
            peanoModelFIF hq s ∈ Ioo ((m : ℝ) / 3 ^ (n + 1)) (((m : ℝ) + 1) / 3 ^ (n + 1))}
          ≤ ∑ k ∈ S, volume ((fun t : ℝ ↦ (t + (k : ℝ)) / 9) ''
              {t ∈ Icc (0 : ℝ) 1 | peanoModelFIF hq t ∈
                Ioo ((idxOf k : ℝ) / 3 ^ n) (((idxOf k : ℝ) + 1) / 3 ^ n)}) :=
            (measure_mono hcov).trans (measure_biUnion_finset_le _ _)
        _ ≤ ∑ _k ∈ S, ENNReal.ofReal (1 / 9) * ENNReal.ofReal ((1 / 3 : ℝ) ^ n) :=
            Finset.sum_le_sum fun k _ ↦ by
              rw [volume_peanoSubMap_image]; exact mul_le_mul_of_nonneg_left (ih _) zero_le
        _ = ENNReal.ofReal ((1 / 3 : ℝ) ^ (n + 1)) := by
            rw [Finset.sum_const, hcard_S, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
              ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num), pow_succ]
            push_cast; congr 1; ring
    · have hemp : {s ∈ Icc (0 : ℝ) 1 |
          peanoModelFIF hq s ∈ Ioo ((m : ℝ) / 3 ^ (n + 1)) (((m : ℝ) + 1) / 3 ^ (n + 1))} = ∅ := by
        ext s; simp only [mem_empty_iff_false, iff_false]
        rintro ⟨hs, hfs⟩
        have hmem := peanoModelFIF_mem_Icc hq hs
        by_cases hm0 : 0 ≤ m
        · have hm_ge : (3 : ℤ) ^ (n + 1) ≤ m := not_lt.mp fun hlt ↦ hm_range ⟨hm0, hlt⟩
          have hm_ge' : (3 : ℝ) ^ (n + 1) ≤ (m : ℝ) := by exact_mod_cast hm_ge
          have h1 : (1 : ℝ) ≤ (m : ℝ) / 3 ^ (n + 1) := (one_le_div h3n1_pos).mpr hm_ge'
          linarith [hmem.2, hfs.1]
        · have hm_le : m + 1 ≤ 0 := by omega
          have hm_le' : (m : ℝ) + 1 ≤ 0 := by exact_mod_cast hm_le
          have h0 : ((m : ℝ) + 1) / 3 ^ (n + 1) ≤ 0 := div_nonpos_of_nonpos_of_nonneg hm_le'
            h3n1_pos.le
          linarith [hmem.1, hfs.2]
      rw [hemp, measure_empty]; exact zero_le

private lemma volume_preimage_abs_sub_le {q : Fin 10 → ℝ} {c : Fin 9 → Fin 3}
    (hq : IsPeanoCoordSpec q c) (n : ℕ) (u₀ : ℝ) :
    volume {s ∈ Icc (0 : ℝ) 1 | |peanoModelFIF hq s - u₀| ≤ (1 / 3 : ℝ) ^ n} ≤
      ENNReal.ofReal (3 * (1 / 3 : ℝ) ^ n) := by
  have h3n_pos : (0 : ℝ) < (3 : ℝ) ^ n := by positivity
  have hcell_Icc : ∀ j : ℤ,
      volume {s ∈ Icc (0 : ℝ) 1 |
          peanoModelFIF hq s ∈ Icc ((j : ℝ) / 3 ^ n) (((j : ℝ) + 1) / 3 ^ n)} ≤
        ENNReal.ofReal ((1 / 3 : ℝ) ^ n) := fun j ↦ by
    have hsub : {s ∈ Icc (0 : ℝ) 1 |
          peanoModelFIF hq s ∈ Icc ((j : ℝ) / 3 ^ n) (((j : ℝ) + 1) / 3 ^ n)} ⊆
        {s ∈ Icc (0 : ℝ) 1 |
            peanoModelFIF hq s ∈ Ioo ((j : ℝ) / 3 ^ n) (((j : ℝ) + 1) / 3 ^ n)} ∪
          ({s ∈ Icc (0 : ℝ) 1 | peanoModelFIF hq s = (j : ℝ) / 3 ^ n} ∪
            {s ∈ Icc (0 : ℝ) 1 | peanoModelFIF hq s = ((j : ℝ) + 1) / 3 ^ n}) := by
      rintro s ⟨hs, hlo, hhi⟩
      rcases eq_or_lt_of_le hlo with heq1 | hlt1
      · exact Or.inr (Or.inl ⟨hs, heq1.symm⟩)
      · rcases eq_or_lt_of_le hhi with heq2 | hlt2
        · exact Or.inr (Or.inr ⟨hs, heq2⟩)
        · exact Or.inl ⟨hs, hlt1, hlt2⟩
    calc volume _ ≤ volume _ + (volume _ + volume _) :=
          (measure_mono hsub).trans ((measure_union_le _ _).trans
            (add_le_add le_rfl (measure_union_le _ _)))
      _ ≤ ENNReal.ofReal ((1 / 3 : ℝ) ^ n) + (0 + 0) :=
          add_le_add (volume_preimage_ternary_Ioo_le hq n j)
            (add_le_add (volume_levelSet_peanoModelFIF_eq_zero hq _).le
              (volume_levelSet_peanoModelFIF_eq_zero hq _).le)
      _ = ENNReal.ofReal ((1 / 3 : ℝ) ^ n) := by simp
  let m₀ : ℤ := ⌊(3 : ℝ) ^ n * u₀⌋
  let F : Finset ℤ := {m₀ - 1, m₀, m₀ + 1}
  have hcov : {s ∈ Icc (0 : ℝ) 1 | |peanoModelFIF hq s - u₀| ≤ (1 / 3 : ℝ) ^ n} ⊆
      ⋃ j ∈ F, {s ∈ Icc (0 : ℝ) 1 |
        peanoModelFIF hq s ∈ Icc ((j : ℝ) / 3 ^ n) (((j : ℝ) + 1) / 3 ^ n)} := by
    rintro s ⟨hs, habs⟩
    rw [abs_le] at habs
    have hpow_inv : (1 / 3 : ℝ) ^ n = 1 / (3 : ℝ) ^ n := one_div_pow 3 n
    have hfl_le : (m₀ : ℝ) ≤ (3 : ℝ) ^ n * u₀ := Int.floor_le _
    have hfl_lt : (3 : ℝ) ^ n * u₀ < (m₀ : ℝ) + 1 := Int.lt_floor_add_one _
    have hy_lo : ((m₀ - 1 : ℤ) : ℝ) / 3 ^ n ≤ peanoModelFIF hq s := by
      rw [hpow_inv] at habs; push_cast
      rw [div_le_iff₀ h3n_pos]
      linarith [mul_le_mul_of_nonneg_left habs.1 h3n_pos.le, mul_one_div_cancel h3n_pos.ne']
    have hy_hi : peanoModelFIF hq s ≤ (((m₀ + 1 : ℤ) : ℝ) + 1) / 3 ^ n := by
      rw [hpow_inv] at habs; push_cast
      rw [le_div_iff₀ h3n_pos]
      linarith [mul_le_mul_of_nonneg_left habs.2 h3n_pos.le, mul_one_div_cancel h3n_pos.ne']
    rcases le_total (peanoModelFIF hq s) ((m₀ : ℝ) / 3 ^ n) with h1 | h1
    · refine mem_iUnion₂.mpr ⟨m₀ - 1, by simp [F], hs, hy_lo, ?_⟩
      push_cast; ring_nf at h1 ⊢; exact h1
    · rcases le_total (peanoModelFIF hq s) (((m₀ : ℝ) + 1) / 3 ^ n) with h2 | h2
      · exact mem_iUnion₂.mpr ⟨m₀, by simp [F], hs, h1, h2⟩
      · exact mem_iUnion₂.mpr ⟨m₀ + 1, by simp [F], hs, by push_cast; exact h2, hy_hi⟩
  have hcard_F : F.card ≤ 3 :=
    (Finset.card_insert_le _ _).trans (Nat.add_le_add_right (Finset.card_insert_le _ _) 1)
  calc volume {s ∈ Icc (0 : ℝ) 1 | |peanoModelFIF hq s - u₀| ≤ (1 / 3 : ℝ) ^ n}
      ≤ ∑ j ∈ F, volume {s ∈ Icc (0 : ℝ) 1 |
          peanoModelFIF hq s ∈ Icc ((j : ℝ) / 3 ^ n) (((j : ℝ) + 1) / 3 ^ n)} :=
        (measure_mono hcov).trans (measure_biUnion_finset_le _ _)
    _ ≤ ∑ _j ∈ F, ENNReal.ofReal ((1 / 3 : ℝ) ^ n) := Finset.sum_le_sum fun j _ ↦ hcell_Icc j
    _ ≤ ENNReal.ofReal (3 * (1 / 3 : ℝ) ^ n) := by
        rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        exact ENNReal.ofReal_le_ofReal
          (mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_F) (by positivity))

private lemma volume_nonaryCell_preimage_le {q : Fin 10 → ℝ} {c : Fin 9 → Fin 3}
    (hq : IsPeanoCoordSpec q c) :
    ∀ (n k : ℕ) (m : ℤ) (y₀ : ℝ),
      volume {t ∈ Icc (0 : ℝ) 1 |
          t ∈ Icc ((m : ℝ) / 9 ^ n) (((m : ℝ) + 1) / 9 ^ n) ∧
            |peanoModelFIF hq t - y₀| ≤ (1 / 3 : ℝ) ^ (n + k)} ≤
        ENNReal.ofReal (3 * (1 / 9 : ℝ) ^ n * (1 / 3 : ℝ) ^ k) := by
  intro n; induction n with
  | zero =>
    intro k m y₀
    have hsub : {t ∈ Icc (0 : ℝ) 1 |
          t ∈ Icc ((m : ℝ) / 9 ^ 0) (((m : ℝ) + 1) / 9 ^ 0) ∧
            |peanoModelFIF hq t - y₀| ≤ (1 / 3 : ℝ) ^ (0 + k)} ⊆
        {t ∈ Icc (0 : ℝ) 1 | |peanoModelFIF hq t - y₀| ≤ (1 / 3 : ℝ) ^ k} :=
      fun t ht ↦ ⟨ht.1, by simpa using ht.2.2⟩
    simpa using (measure_mono hsub).trans (volume_preimage_abs_sub_le hq k y₀)
  | succ n ih =>
    intro k m y₀
    have h9n_pos : (0 : ℝ) < (9 : ℝ) ^ n := by positivity
    have h9n1_pos : (0 : ℝ) < (9 : ℝ) ^ (n + 1) := by positivity
    by_cases hm_range : 0 ≤ m ∧ m < (9 : ℤ) ^ (n + 1)
    · obtain ⟨hm0, hm_hi⟩ := hm_range
      let m_nat : ℕ := m.toNat
      have hm_nat_eq : (m_nat : ℤ) = m := Int.toNat_of_nonneg hm0
      have hm_nat_lt : m_nat < 9 ^ (n + 1) := by zify at hm_hi ⊢; rwa [hm_nat_eq]
      have h9n_nat : 0 < 9 ^ n := Nat.pow_pos (by decide)
      let j_div : ℕ := m_nat / 9 ^ n
      have hj_lt9 : j_div < 9 := by
        dsimp [j_div]; rw [Nat.div_lt_iff_lt_mul h9n_nat, ← pow_succ']; exact hm_nat_lt
      let kj : Fin 9 := ⟨j_div, hj_lt9⟩
      let r_nat : ℕ := m_nat % 9 ^ n
      let r_mod : ℤ := r_nat
      have hr_nat_lt : r_nat < 9 ^ n := Nat.mod_lt m_nat h9n_nat
      have hm_decomp : (m : ℝ) = (kj : ℝ) * (9 : ℝ) ^ n + (r_mod : ℝ) := by
        have hdiv : m_nat = 9 ^ n * j_div + r_nat := (Nat.div_add_mod m_nat (9 ^ n)).symm
        have hcast : (m_nat : ℝ) = (9 : ℝ) ^ n * (j_div : ℝ) + (r_nat : ℝ) := by
          exact_mod_cast hdiv
        have hm_real : (m : ℝ) = (m_nat : ℝ) := by exact_mod_cast hm_nat_eq.symm
        have hr_real : (r_mod : ℝ) = (r_nat : ℝ) := Int.cast_natCast r_nat
        rw [hm_real, hr_real, hcast]; dsimp [kj]; ring
      let y' : ℝ := (y₀ - q kj.castSucc) / peanoScale q kj
      have hscale_ne : peanoScale q kj ≠ 0 := by
        intro h0; have := abs_peanoScale_eq hq kj; rw [h0, abs_zero] at this; norm_num at this
      have hsub : {t ∈ Icc (0 : ℝ) 1 |
            t ∈ Icc ((m : ℝ) / 9 ^ (n + 1)) (((m : ℝ) + 1) / 9 ^ (n + 1)) ∧
              |peanoModelFIF hq t - y₀| ≤ (1 / 3 : ℝ) ^ (n + 1 + k)} ⊆
          (fun s : ℝ ↦ (s + (kj : ℝ)) / 9) ''
            {s ∈ Icc (0 : ℝ) 1 |
              s ∈ Icc ((r_mod : ℝ) / 9 ^ n) (((r_mod : ℝ) + 1) / 9 ^ n) ∧
                |peanoModelFIF hq s - y'| ≤ (1 / 3 : ℝ) ^ (n + k)} := by
        rintro t ⟨_, ⟨ht_lo, ht_hi⟩, hft⟩
        let s : ℝ := 9 * t - (kj : ℝ)
        have hs_lo : (r_mod : ℝ) / 9 ^ n ≤ s := by
          have := (div_le_iff₀ h9n1_pos).mp ht_lo
          rw [pow_succ, hm_decomp] at this
          rw [div_le_iff₀ h9n_pos]; dsimp [s]; linarith
        have hs_hi : s ≤ ((r_mod : ℝ) + 1) / 9 ^ n := by
          have := (le_div_iff₀ h9n1_pos).mp ht_hi
          rw [pow_succ, hm_decomp] at this
          rw [le_div_iff₀ h9n_pos]; dsimp [s]; linarith
        have hr0 : (0 : ℝ) ≤ (r_mod : ℝ) / 9 ^ n := by positivity
        have hr1 : ((r_mod : ℝ) + 1) / 9 ^ n ≤ 1 := by
          have hr_lt : r_mod < (9 : ℤ) ^ n := by dsimp [r_mod]; exact_mod_cast hr_nat_lt
          have hr_le : (r_mod : ℝ) + 1 ≤ (9 : ℝ) ^ n := by exact_mod_cast hr_lt
          exact (div_le_one h9n_pos).mpr hr_le
        have hs_Icc : s ∈ Icc (0 : ℝ) 1 := ⟨hr0.trans hs_lo, hs_hi.trans hr1⟩
        have ht_eq : t = (s + (kj : ℝ)) / 9 := by dsimp [s]; ring
        refine ⟨s, ⟨hs_Icc, ⟨hs_lo, hs_hi⟩, ?_⟩, ht_eq.symm⟩
        rw [ht_eq, peanoModelFIF_subMap hq kj hs_Icc] at hft
        have hid : peanoScale q kj * peanoModelFIF hq s + q kj.castSucc - y₀ =
            peanoScale q kj * (peanoModelFIF hq s - y') := by
          dsimp [y']; field_simp [hscale_ne]; ring
        rw [hid, abs_mul, abs_peanoScale_eq hq kj,
          show n + 1 + k = (n + k) + 1 by omega, pow_succ] at hft
        linarith
      calc volume _
          ≤ volume ((fun s : ℝ ↦ (s + (kj : ℝ)) / 9) '' _) := measure_mono hsub
        _ = ENNReal.ofReal (1 / 9) * volume _ := volume_peanoSubMap_image kj _
        _ ≤ ENNReal.ofReal (1 / 9) * ENNReal.ofReal (3 * (1 / 9 : ℝ) ^ n * (1 / 3 : ℝ) ^ k) :=
            mul_le_mul_of_nonneg_left (ih k r_mod y') zero_le
        _ = ENNReal.ofReal (3 * (1 / 9 : ℝ) ^ (n + 1) * (1 / 3 : ℝ) ^ k) := by
            rw [← ENNReal.ofReal_mul (by norm_num), pow_succ]; congr 1; ring
    · have hsing : {t ∈ Icc (0 : ℝ) 1 |
          t ∈ Icc ((m : ℝ) / 9 ^ (n + 1)) (((m : ℝ) + 1) / 9 ^ (n + 1)) ∧
            |peanoModelFIF hq t - y₀| ≤ (1 / 3 : ℝ) ^ (n + 1 + k)} ⊆ ({0, 1} : Set ℝ) := by
        rintro t ⟨ht, ⟨ht_lo, ht_hi⟩, _⟩
        by_cases hm0 : 0 ≤ m
        · have hm_ge : (9 : ℤ) ^ (n + 1) ≤ m := not_lt.mp fun hlt ↦ hm_range ⟨hm0, hlt⟩
          have hm_ge' : (9 : ℝ) ^ (n + 1) ≤ (m : ℝ) := by exact_mod_cast hm_ge
          have h1 : (1 : ℝ) ≤ (m : ℝ) / 9 ^ (n + 1) := (one_le_div h9n1_pos).mpr hm_ge'
          exact Or.inr (le_antisymm ht.2 (h1.trans ht_lo))
        · have hm_le : m + 1 ≤ 0 := by omega
          have hm_le' : (m : ℝ) + 1 ≤ 0 := by exact_mod_cast hm_le
          have h0 : ((m : ℝ) + 1) / 9 ^ (n + 1) ≤ 0 :=
            div_nonpos_of_nonpos_of_nonneg hm_le' h9n1_pos.le
          exact Or.inl (le_antisymm (ht_hi.trans h0) ht.1)
      have h0 : volume ({0, 1} : Set ℝ) = 0 := Set.Finite.measure_zero (by simp) volume
      exact ((measure_mono hsing).trans_eq h0).trans zero_le

private lemma dimH_and_upperBoxDim_peanoModelFIF {q : Fin 10 → ℝ} {c : Fin 9 → Fin 3}
    (hq : IsPeanoCoordSpec q c) :
    dimH (Set.graphOn (peanoModelFIF hq) (Icc (0 : ℝ) 1)) = ENNReal.ofReal (3 / 2) ∧
      Metric.upperBoxDim (Set.graphOn (peanoModelFIF hq) (Icc (0 : ℝ) 1)) =
        ENNReal.ofReal (3 / 2) := by
  classical
  let f := peanoModelFIF hq
  let G : Set (ℝ × ℝ) := Set.graphOn f (Icc (0 : ℝ) 1)
  have hbox_le : Metric.upperBoxDim G ≤ ENNReal.ofReal (3 / 2) := by
    have h := upperBoxDim_graphOn_Icc_le_of_holderOnWith (by norm_num) (by norm_num)
      (holderOnWith_peanoModelFIF hq)
    exact h.trans_eq (by norm_num)
  let g_map : ℝ → ℝ × ℝ := fun t ↦ (t, f t)
  have hg_meas : Measurable g_map := continuous_id.measurable.prodMk
    (continuous_peanoModelFIF hq).measurable
  let μ : Measure (ℝ × ℝ) := (volume.restrict (Icc (0 : ℝ) 1)).map g_map
  have hμG_ne : μ G ≠ 0 := by
    have hG_comp : IsCompact G :=
      graphOn_Icc_compact (continuous_peanoModelFIF hq).continuousOn
    rw [Measure.map_apply hg_meas hG_comp.isClosed.measurableSet,
      Measure.restrict_apply' measurableSet_Icc]
    have hinter : g_map ⁻¹' G ∩ Icc (0 : ℝ) 1 = Icc (0 : ℝ) 1 := by
      ext t; simp [G, g_map, Set.mem_graphOn]
    rw [hinter, Real.volume_Icc]; norm_num
  have hdimH_ge : ENNReal.ofReal (3 / 2) ≤ dimH G := by
    refine ofReal_le_dimH_of_eventually_measure_ball_le_mul (μ := μ) hμG_ne fun p _ ↦ ?_
    refine ⟨243, by norm_num, ?_⟩
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with r hr
    rw [Measure.map_apply hg_meas measurableSet_ball,
      Measure.restrict_apply (hg_meas measurableSet_ball)]
    have hex : ∃ m : ℕ, (1 / 9 : ℝ) ^ m ≤ r := by
      obtain ⟨m, hm⟩ :=
        ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 9)
          (by norm_num : (1 / 9 : ℝ) < 1)).eventually (gt_mem_nhds hr.1)).exists
      exact ⟨m, hm.le⟩
    let m : ℕ := Nat.find hex
    have hm_le : (1 / 9 : ℝ) ^ m ≤ r := Nat.find_spec hex
    have hm_ne0 : m ≠ 0 := fun h0 ↦ by rw [h0, pow_zero] at hm_le; linarith [hr.2]
    let n : ℕ := m - 1
    have hm_eq : n + 1 = m := Nat.sub_add_cancel (Nat.pos_of_ne_zero hm_ne0)
    have hn_lt : n < Nat.find hex := by change n < m; omega
    have hn_gt : r < (1 / 9 : ℝ) ^ n := not_le.mp (Nat.find_min hex hn_lt)
    have h9n_pos : (0 : ℝ) < (9 : ℝ) ^ n := by positivity
    let j₀ : ℤ := ⌊(9 : ℝ) ^ n * p.1⌋
    let F : Finset ℤ := {j₀ - 1, j₀, j₀ + 1}
    have hcov : g_map ⁻¹' Metric.ball p r ∩ Icc (0 : ℝ) 1 ⊆
        ⋃ j ∈ F, {t ∈ Icc (0 : ℝ) 1 |
          t ∈ Icc ((j : ℝ) / 9 ^ n) (((j : ℝ) + 1) / 9 ^ n) ∧
            |f t - p.2| ≤ (1 / 3 : ℝ) ^ (n + n)} := by
      rintro t ⟨ht_ball, ht_Icc⟩
      rw [mem_preimage, Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq,
        Real.dist_eq] at ht_ball
      have ht_R : |t - p.1| ≤ 1 / (9 : ℝ) ^ n :=
        ht_ball.1.le.trans (hn_gt.le.trans_eq (one_div_pow 9 n))
      have hf_R : |f t - p.2| ≤ (1 / 3 : ℝ) ^ (n + n) := by
        refine ht_ball.2.le.trans (hn_gt.le.trans_eq ?_)
        rw [← two_mul, pow_mul]; norm_num
      rw [abs_le] at ht_R
      have hfl_le : (j₀ : ℝ) ≤ (9 : ℝ) ^ n * p.1 := Int.floor_le _
      have hfl_lt : (9 : ℝ) ^ n * p.1 < (j₀ : ℝ) + 1 := Int.lt_floor_add_one _
      have ht_lo : ((j₀ - 1 : ℤ) : ℝ) / 9 ^ n ≤ t := by
        push_cast; rw [div_le_iff₀ h9n_pos]
        linarith [mul_le_mul_of_nonneg_left ht_R.1 h9n_pos.le, mul_one_div_cancel h9n_pos.ne']
      have ht_hi : t ≤ (((j₀ + 1 : ℤ) : ℝ) + 1) / 9 ^ n := by
        push_cast; rw [le_div_iff₀ h9n_pos]
        linarith [mul_le_mul_of_nonneg_left ht_R.2 h9n_pos.le, mul_one_div_cancel h9n_pos.ne']
      rcases le_total t ((j₀ : ℝ) / 9 ^ n) with h1 | h1
      · refine mem_iUnion₂.mpr ⟨j₀ - 1, by simp [F], ht_Icc, ⟨ht_lo, ?_⟩, hf_R⟩
        push_cast; ring_nf at h1 ⊢; exact h1
      · rcases le_total t (((j₀ : ℝ) + 1) / 9 ^ n) with h2 | h2
        · exact mem_iUnion₂.mpr ⟨j₀, by simp [F], ht_Icc, ⟨h1, h2⟩, hf_R⟩
        · exact mem_iUnion₂.mpr ⟨j₀ + 1, by simp [F], ht_Icc, ⟨by push_cast; exact h2, ht_hi⟩,
            hf_R⟩
    have hcard_F : F.card ≤ 3 :=
      (Finset.card_insert_le _ _).trans (Nat.add_le_add_right (Finset.card_insert_le _ _) 1)
    have hpow27 : (1 / 9 : ℝ) ^ (n + 1) * (1 / 3 : ℝ) ^ (n + 1) ≤ r ^ (3 / 2 : ℝ) := by
      have h1 : (1 / 9 : ℝ) ^ (n + 1) * (1 / 3 : ℝ) ^ (n + 1) =
          ((1 / 9 : ℝ) ^ (n + 1)) ^ (3 / 2 : ℝ) := by
        let u : ℝ := (1 / 3 : ℝ) ^ (n + 1)
        have hu_nn : 0 ≤ u := by positivity
        have h9 : (1 / 9 : ℝ) ^ (n + 1) = u ^ 2 := by
          dsimp [u]; rw [sq, ← mul_pow]; norm_num
        change (1 / 9 : ℝ) ^ (n + 1) * u = ((1 / 9 : ℝ) ^ (n + 1)) ^ (3 / 2 : ℝ)
        rw [h9, ← Real.rpow_natCast u 2, ← Real.rpow_mul hu_nn,
          show ((2 : ℕ) : ℝ) * (3 / 2) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
          Real.rpow_natCast]
        exact (pow_succ u 2).symm
      rw [h1, hm_eq]
      exact Real.rpow_le_rpow (by positivity) hm_le (by norm_num)
    calc volume (g_map ⁻¹' Metric.ball p r ∩ Icc (0 : ℝ) 1)
        ≤ ∑ j ∈ F, volume {t ∈ Icc (0 : ℝ) 1 |
            t ∈ Icc ((j : ℝ) / 9 ^ n) (((j : ℝ) + 1) / 9 ^ n) ∧
              |f t - p.2| ≤ (1 / 3 : ℝ) ^ (n + n)} :=
          (measure_mono hcov).trans (measure_biUnion_finset_le _ _)
      _ ≤ ∑ _j ∈ F, ENNReal.ofReal (3 * (1 / 9 : ℝ) ^ n * (1 / 3 : ℝ) ^ n) :=
          Finset.sum_le_sum fun j _ ↦ volume_nonaryCell_preimage_le hq n n j p.2
      _ ≤ ENNReal.ofReal (243 * r ^ (3 / 2 : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
            ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
          refine ENNReal.ofReal_le_ofReal ?_
          have hcard' : (F.card : ℝ) ≤ 3 := by exact_mod_cast hcard_F
          calc (F.card : ℝ) * (3 * (1 / 9 : ℝ) ^ n * (1 / 3 : ℝ) ^ n)
              ≤ 3 * (3 * (1 / 9 : ℝ) ^ n * (1 / 3 : ℝ) ^ n) :=
                mul_le_mul_of_nonneg_right hcard' (by positivity)
            _ = 243 * ((1 / 9 : ℝ) ^ (n + 1) * (1 / 3 : ℝ) ^ (n + 1)) := by
                rw [pow_succ, pow_succ]; ring
            _ ≤ 243 * r ^ (3 / 2 : ℝ) := mul_le_mul_of_nonneg_left hpow27 (by norm_num)
  have hdim_le_box : dimH G ≤ Metric.upperBoxDim G := Metric.dimH_le_upperBoxDim G
  exact ⟨le_antisymm (hdim_le_box.trans hbox_le) hdimH_ge,
    le_antisymm hbox_le (hdimH_ge.trans hdim_le_box)⟩

/-! ### Planar Peano Space-Filling Curve and Main Dimension Results -/

/-- The classical 9-branch serpentine Peano space-filling curve
$\Theta : \mathbb{R} \to \mathbb{R}^2$ (`EuclideanSpace ℝ (Fin 2)`). -/
noncomputable def peanoCurve (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![peanoModelFIF isPeanoCoordSpec_0 t, peanoModelFIF isPeanoCoordSpec_1 t]

private lemma peanoCurve_apply_zero (t : ℝ) :
    peanoCurve t 0 = peanoModelFIF isPeanoCoordSpec_0 t := rfl

private lemma peanoCurve_apply_one (t : ℝ) :
    peanoCurve t 1 = peanoModelFIF isPeanoCoordSpec_1 t := rfl

/-- Left endpoint value $\Theta(0) = (0, 0)$ of `peanoCurve`. -/
@[simp]
theorem peanoCurve_zero : peanoCurve 0 = 0 := by
  ext i; fin_cases i
  · exact peanoModelFIF_zero isPeanoCoordSpec_0
  · exact peanoModelFIF_zero isPeanoCoordSpec_1

/-- Right endpoint value $\Theta(1) = (1, 1)$ of `peanoCurve`. -/
@[simp]
theorem peanoCurve_one : peanoCurve 1 = WithLp.toLp 2 ![1, 1] := by
  ext i; fin_cases i
  · exact peanoModelFIF_one isPeanoCoordSpec_0
  · exact peanoModelFIF_one isPeanoCoordSpec_1

/-- Continuity of `peanoCurve` on $\mathbb{R}$. -/
theorem continuous_peanoCurve : Continuous peanoCurve := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
  fin_cases i
  · exact continuous_peanoModelFIF isPeanoCoordSpec_0
  · exact continuous_peanoModelFIF isPeanoCoordSpec_1

/-- `peanoCurve` is $(1/2)$-Hölder continuous on $[0, 1]$ with constant $12$. -/
theorem holderOnWith_peanoCurve :
    HolderOnWith 12 (1 / 2 : ℝ≥0) peanoCurve (Icc (0 : ℝ) 1) := by
  refine holderOnWith_of_dist_le_real fun t₁ ht₁ t₂ ht₂ ↦ ?_
  have h0 : dist (peanoCurve t₁ 0) (peanoCurve t₂ 0) ≤
      (6 : ℝ) * dist t₁ t₂ ^ ((1 / 2 : ℝ≥0) : ℝ) :=
    (holderOnWith_peanoModelFIF isPeanoCoordSpec_0).dist_le_of_le ht₁ ht₂ le_rfl
  have h1 : dist (peanoCurve t₁ 1) (peanoCurve t₂ 1) ≤
      (6 : ℝ) * dist t₁ t₂ ^ ((1 / 2 : ℝ≥0) : ℝ) :=
    (holderOnWith_peanoModelFIF isPeanoCoordSpec_1).dist_le_of_le ht₁ ht₂ le_rfl
  have hnorm : dist (peanoCurve t₁) (peanoCurve t₂) ≤
      dist (peanoCurve t₁ 0) (peanoCurve t₂ 0) + dist (peanoCurve t₁ 1) (peanoCurve t₂ 1) := by
    rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
    have hd0 : 0 ≤ dist (peanoCurve t₁ 0) (peanoCurve t₂ 0) := dist_nonneg
    have hd1 : 0 ≤ dist (peanoCurve t₁ 1) (peanoCurve t₂ 1) := dist_nonneg
    exact Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
  calc dist (peanoCurve t₁) (peanoCurve t₂)
      ≤ (6 : ℝ) * dist t₁ t₂ ^ ((1 / 2 : ℝ≥0) : ℝ) +
          (6 : ℝ) * dist t₁ t₂ ^ ((1 / 2 : ℝ≥0) : ℝ) := hnorm.trans (add_le_add h0 h1)
    _ = ((12 : ℝ≥0) : ℝ) * dist t₁ t₂ ^ ((1 / 2 : ℝ≥0) : ℝ) := by norm_num; ring

private noncomputable def peanoPlanarBranch (k : Fin 9) (z : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![peanoScale peanoOrd0 k * z 0 + peanoOrd0 k.castSucc,
    peanoScale peanoOrd1 k * z 1 + peanoOrd1 k.castSucc]

private lemma isHyperbolicIFS_peanoPlanarBranch : IsHyperbolicIFS peanoPlanarBranch := by
  have hw : IsHyperbolicIFSWith (1 / 3 : ℝ≥0) peanoPlanarBranch := by
    rw [isHyperbolicIFSWith_iff]
    refine ⟨by norm_num, fun k ↦ LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ ?_⟩
    rw [EuclideanSpace.dist_eq, EuclideanSpace.dist_eq, Fin.sum_univ_two, Fin.sum_univ_two]
    have hd0 : dist (peanoPlanarBranch k z₁ 0) (peanoPlanarBranch k z₂ 0) =
        (1 / 3 : ℝ) * dist (z₁ 0) (z₂ 0) := by
      change |peanoScale peanoOrd0 k * z₁ 0 + peanoOrd0 k.castSucc -
          (peanoScale peanoOrd0 k * z₂ 0 + peanoOrd0 k.castSucc)| =
        (1 / 3 : ℝ) * |z₁ 0 - z₂ 0|
      rw [show peanoScale peanoOrd0 k * z₁ 0 + peanoOrd0 k.castSucc -
          (peanoScale peanoOrd0 k * z₂ 0 + peanoOrd0 k.castSucc) =
          peanoScale peanoOrd0 k * (z₁ 0 - z₂ 0) by ring,
        abs_mul, abs_peanoScale_eq isPeanoCoordSpec_0 k]
    have hd1 : dist (peanoPlanarBranch k z₁ 1) (peanoPlanarBranch k z₂ 1) =
        (1 / 3 : ℝ) * dist (z₁ 1) (z₂ 1) := by
      change |peanoScale peanoOrd1 k * z₁ 1 + peanoOrd1 k.castSucc -
          (peanoScale peanoOrd1 k * z₂ 1 + peanoOrd1 k.castSucc)| =
        (1 / 3 : ℝ) * |z₁ 1 - z₂ 1|
      rw [show peanoScale peanoOrd1 k * z₁ 1 + peanoOrd1 k.castSucc -
          (peanoScale peanoOrd1 k * z₂ 1 + peanoOrd1 k.castSucc) =
          peanoScale peanoOrd1 k * (z₁ 1 - z₂ 1) by ring,
        abs_mul, abs_peanoScale_eq isPeanoCoordSpec_1 k]
    have heq : dist (peanoPlanarBranch k z₁ 0) (peanoPlanarBranch k z₂ 0) ^ 2 +
        dist (peanoPlanarBranch k z₁ 1) (peanoPlanarBranch k z₂ 1) ^ 2 =
        (1 / 3 : ℝ) ^ 2 * (dist (z₁ 0) (z₂ 0) ^ 2 + dist (z₁ 1) (z₂ 1) ^ 2) := by
      rw [hd0, hd1]; ring
    rw [heq, Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
    push_cast; rfl
  exact hw.isHyperbolicIFS

/-- Surjectivity of `peanoCurve` from $[0, 1]$ onto the Euclidean unit square $[0, 1]^2$. -/
theorem image_peanoCurve_Icc :
    peanoCurve '' Icc (0 : ℝ) 1 =
      {z : EuclideanSpace ℝ (Fin 2) | ∀ i, z i ∈ Icc (0 : ℝ) 1} := by
  let K_set : Set (EuclideanSpace ℝ (Fin 2)) := peanoCurve '' Icc (0 : ℝ) 1
  let Q_set : Set (EuclideanSpace ℝ (Fin 2)) :=
    {z : EuclideanSpace ℝ (Fin 2) | ∀ i, z i ∈ Icc (0 : ℝ) 1}
  have hK_comp : IsCompact K_set := isCompact_Icc.image continuous_peanoCurve
  have hQ_comp : IsCompact Q_set := by
    have heq : Q_set = (WithLp.toLp 2) '' (Set.univ.pi fun _ : Fin 2 ↦ Icc (0 : ℝ) 1) := by
      ext z
      simp only [Q_set, mem_image, mem_univ_pi]
      exact ⟨fun hz ↦ ⟨z.ofLp, hz, rfl⟩, fun ⟨x, hx, hxz⟩ i ↦ hxz ▸ hx i⟩
    rw [heq]
    exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).image (PiLp.continuous_toLp 2 _)
  let K : NonemptyCompacts (EuclideanSpace ℝ (Fin 2)) :=
    ⟨⟨K_set, hK_comp⟩, (nonempty_Icc.mpr zero_le_one).image peanoCurve⟩
  let Q : NonemptyCompacts (EuclideanSpace ℝ (Fin 2)) :=
    ⟨⟨Q_set, hQ_comp⟩, ⟨0, fun _ ↦ ⟨le_rfl, zero_le_one⟩⟩⟩
  have hK_inv : (⋃ k : Fin 9, peanoPlanarBranch k '' (K : Set _)) = (K : Set _) := by
    change (⋃ k : Fin 9, peanoPlanarBranch k '' K_set) = K_set
    ext z; simp only [mem_iUnion, mem_image, K_set]
    constructor
    · rintro ⟨k, _, ⟨s, hs, rfl⟩, rfl⟩
      refine ⟨(s + (k : ℝ)) / 9, ⟨by linarith [hs.1, Nat.cast_nonneg (α := ℝ) k.1], ?_⟩, ?_⟩
      · have hk8 : (k : ℝ) ≤ 8 := by exact_mod_cast Nat.le_of_lt_succ k.2
        linarith [hs.2]
      · ext i; fin_cases i
        · exact peanoModelFIF_subMap isPeanoCoordSpec_0 k hs
        · exact peanoModelFIF_subMap isPeanoCoordSpec_1 k hs
    · rintro ⟨t, ht, rfl⟩
      obtain ⟨k, s, hs, rfl⟩ := exists_peanoBranch_decomp ht
      refine ⟨k, peanoCurve s, ⟨s, hs, rfl⟩, ?_⟩
      ext i; fin_cases i
      · exact (peanoModelFIF_subMap isPeanoCoordSpec_0 k hs).symm
      · exact (peanoModelFIF_subMap isPeanoCoordSpec_1 k hs).symm
  have hQ_inv : (⋃ k : Fin 9, peanoPlanarBranch k '' (Q : Set _)) = (Q : Set _) := by
    change (⋃ k : Fin 9, peanoPlanarBranch k '' Q_set) = Q_set
    ext z
    constructor
    · intro hz i
      rcases mem_iUnion.mp hz with ⟨k, w, hw, rfl⟩
      fin_cases i
      · exact peanoCell_subset_Icc (peanoCell0 k)
          (peanoBranch_mem_cell isPeanoCoordSpec_0 k (hw 0))
      · exact peanoCell_subset_Icc (peanoCell1 k)
          (peanoBranch_mem_cell isPeanoCoordSpec_1 k (hw 1))
    · intro hz
      let cellOf : ℝ → Fin 3 := fun x ↦
        if x ≤ 1 / 3 then 0 else if x ≤ 2 / 3 then 1 else 2
      have hcellOf : ∀ x ∈ Icc (0 : ℝ) 1,
          x ∈ Icc ((cellOf x : ℝ) / 3) (((cellOf x : ℝ) + 1) / 3) := fun x hx ↦ by
        dsimp [cellOf]
        split_ifs with h1 h2 <;> norm_num <;> exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
      obtain ⟨k, hk0, hk1⟩ : ∃ k : Fin 9, peanoCell0 k = cellOf (z 0) ∧
          peanoCell1 k = cellOf (z 1) := by
        generalize cellOf (z 0) = a, cellOf (z 1) = b
        fin_cases a <;> fin_cases b
        · exact ⟨0, by decide, by decide⟩
        · exact ⟨1, by decide, by decide⟩
        · exact ⟨2, by decide, by decide⟩
        · exact ⟨5, by decide, by decide⟩
        · exact ⟨4, by decide, by decide⟩
        · exact ⟨3, by decide, by decide⟩
        · exact ⟨6, by decide, by decide⟩
        · exact ⟨7, by decide, by decide⟩
        · exact ⟨8, by decide, by decide⟩
      have hinv_coord : ∀ {q : Fin 10 → ℝ} {c : Fin 9 → Fin 3} (hq : IsPeanoCoordSpec q c)
          {x : ℝ}, x ∈ Icc ((c k : ℝ) / 3) (((c k : ℝ) + 1) / 3) →
          ∃ u ∈ Icc (0 : ℝ) 1, peanoScale q k * u + q k.castSucc = x := by
        intro q c hq x hx
        dsimp [peanoScale]
        rcases hq.cell_endpoints k with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · refine ⟨3 * x - (c k : ℝ), ⟨by linarith [hx.1], by linarith [hx.2]⟩, ?_⟩
          rw [ha, hb]; ring
        · refine ⟨(c k : ℝ) + 1 - 3 * x, ⟨by linarith [hx.2], by linarith [hx.1]⟩, ?_⟩
          rw [ha, hb]; ring
      obtain ⟨u₀, hu₀, heq0⟩ :=
        hinv_coord isPeanoCoordSpec_0 (hk0.symm ▸ hcellOf (z 0) (hz 0))
      obtain ⟨u₁, hu₁, heq1⟩ :=
        hinv_coord isPeanoCoordSpec_1 (hk1.symm ▸ hcellOf (z 1) (hz 1))
      refine mem_iUnion.mpr ⟨k, WithLp.toLp 2 ![u₀, u₁], fun i ↦ by fin_cases i <;> assumption, ?_⟩
      ext i; fin_cases i
      · exact heq0
      · exact heq1
  have hK_attr := eq_attractor_of_iUnion_image_eq isHyperbolicIFS_peanoPlanarBranch (B := K) hK_inv
  have hQ_attr := eq_attractor_of_iUnion_image_eq isHyperbolicIFS_peanoPlanarBranch (B := Q) hQ_inv
  exact congrArg SetLike.coe (hK_attr.trans hQ_attr.symm)

/-- **Section 3, Remark (`\ref{new9987}`)**: each scalar coordinate graph
$G(\Theta_i)$ ($i \in \mathrm{Fin}\,2$) of `peanoCurve` on $[0, 1]$ has exact Hausdorff and upper
box-counting dimensions $3/2$, while the vector-valued graph $G(\Theta)$ on $[0, 1]$ has exact
Hausdorff and upper box-counting dimensions $2$. -/
theorem peano_coord_dims :
    (∀ i : Fin 2,
      dimH (Set.graphOn (fun t ↦ peanoCurve t i) (Icc (0 : ℝ) 1)) = ENNReal.ofReal (3 / 2) ∧
        Metric.upperBoxDim (Set.graphOn (fun t ↦ peanoCurve t i) (Icc (0 : ℝ) 1)) =
          ENNReal.ofReal (3 / 2)) ∧
      dimH (Set.graphOn peanoCurve (Icc (0 : ℝ) 1)) = 2 ∧
      Metric.upperBoxDim (Set.graphOn peanoCurve (Icc (0 : ℝ) 1)) = 2 := by
  refine ⟨fun i ↦ ?_, ?_⟩
  · fin_cases i
    · exact dimH_and_upperBoxDim_peanoModelFIF isPeanoCoordSpec_0
    · exact dimH_and_upperBoxDim_peanoModelFIF isPeanoCoordSpec_1
  · let G : Set (ℝ × EuclideanSpace ℝ (Fin 2)) := Set.graphOn peanoCurve (Icc (0 : ℝ) 1)
    have hbox_le : Metric.upperBoxDim G ≤ 2 := by
      have h := upperBoxDim_graphOn_Icc_le_of_holderOnWith_euclidean (by norm_num) (by norm_num)
        holderOnWith_peanoCurve
      exact h.trans_eq (by norm_num)
    have hsnd_lip : LipschitzWith 1 (Prod.snd : ℝ × EuclideanSpace ℝ (Fin 2) → _) :=
      LipschitzWith.of_dist_le_mul fun p₁ p₂ ↦ by simp [Prod.dist_eq]
    have hsnd_img : Prod.snd '' G = peanoCurve '' Icc (0 : ℝ) 1 := by
      ext z; simp [G]
    have hdimH_ge : (2 : ℝ≥0∞) ≤ dimH G := by
      calc (2 : ℝ≥0∞)
          = dimH {z : EuclideanSpace ℝ (Fin 2) | ∀ i, z i ∈ Icc (0 : ℝ) 1} :=
            (dimH_euclideanUnitCube 2).symm
        _ = dimH (Prod.snd '' G) := by rw [hsnd_img, image_peanoCurve_Icc]
        _ ≤ dimH G := hsnd_lip.dimH_image_le G
    have hdim_le_box : dimH G ≤ Metric.upperBoxDim G := Metric.dimH_le_upperBoxDim G
    exact ⟨le_antisymm (hdim_le_box.trans hbox_le) hdimH_ge,
      le_antisymm hbox_le (hdimH_ge.trans hdim_le_box)⟩

/-- **Section 3, Remark (failure of finite-sum box-dimension subadditivity for $M \ge 2$)**:
for $\mathbf{f}(t) = (\Theta_0(t), 0)$ and $\mathbf{g}(t) = (0, \Theta_1(t))$ on $[0, 1]$,
$\overline{\dim}_B(G(\mathbf{f})) = 3/2$ and $\overline{\dim}_B(G(\mathbf{g})) = 3/2$, whereas
$\overline{\dim}_B(G(\mathbf{f} + \mathbf{g})) = 2 > 3/2$, refuting
$\overline{\dim}_B(G(\mathbf{f} + \mathbf{g})) \le
\max\{\overline{\dim}_B(G(\mathbf{f})), \overline{\dim}_B(G(\mathbf{g}))\}$ in $\mathbb{R}^2$. -/
theorem remark_3_17_boxDim_not_subadditive :
    let f : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ WithLp.toLp 2 ![peanoCurve t 0, 0]
    let g : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ WithLp.toLp 2 ![0, peanoCurve t 1]
    Metric.upperBoxDim (Set.graphOn f (Icc (0 : ℝ) 1)) = ENNReal.ofReal (3 / 2) ∧
      Metric.upperBoxDim (Set.graphOn g (Icc (0 : ℝ) 1)) = ENNReal.ofReal (3 / 2) ∧
      Metric.upperBoxDim (Set.graphOn (f + g) (Icc (0 : ℝ) 1)) = 2 ∧
      ¬ Metric.upperBoxDim (Set.graphOn (f + g) (Icc (0 : ℝ) 1)) ≤
          max (Metric.upperBoxDim (Set.graphOn f (Icc (0 : ℝ) 1)))
            (Metric.upperBoxDim (Set.graphOn g (Icc (0 : ℝ) 1))) := by
  intro f g
  obtain ⟨hcoords, _, hpeano_box⟩ := peano_coord_dims
  have hf_box : Metric.upperBoxDim (Set.graphOn f (Icc (0 : ℝ) 1)) = ENNReal.ofReal (3 / 2) := by
    have heq := upperBoxDim_graphOn_eq_coord (f := f) (s := Icc (0 : ℝ) 1) (i := 0)
      (L := fun _ ↦ 0) fun j hj ↦ by
        fin_cases j
        · exact absurd rfl hj
        · simp [f]
    exact heq.trans (hcoords 0).2
  have hg_box : Metric.upperBoxDim (Set.graphOn g (Icc (0 : ℝ) 1)) = ENNReal.ofReal (3 / 2) := by
    have heq := upperBoxDim_graphOn_eq_coord (f := g) (s := Icc (0 : ℝ) 1) (i := 1)
      (L := fun _ ↦ 0) fun j hj ↦ by
        fin_cases j
        · simp [g]
        · exact absurd rfl hj
    exact heq.trans (hcoords 1).2
  have hfg_eq : f + g = peanoCurve := by
    ext t i; fin_cases i <;> simp [f, g, peanoCurve_apply_zero, peanoCurve_apply_one]
  have hsum_box : Metric.upperBoxDim (Set.graphOn (f + g) (Icc (0 : ℝ) 1)) = 2 := by
    rw [hfg_eq]; exact hpeano_box
  refine ⟨hf_box, hg_box, hsum_box, ?_⟩
  rw [hf_box, hg_box, hsum_box, max_self, not_le]
  rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]
  exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num)

end Papers.arxiv_2205_00892
