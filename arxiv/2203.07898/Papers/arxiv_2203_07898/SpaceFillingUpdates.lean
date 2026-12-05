module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karl Bringmann, Sándor Kisfaludi-Bak,
   Marvin Künnemann, Dániel Marx, André Nusser, "Dynamic Time Warping Under Translation:
   Approximation Guided by Space-Filling Curves", arXiv:2203.07898,
   https://arxiv.org/abs/2203.07898. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_07898.DyadicZCurve
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Volume-Packing Analysis of Space-Filling Curve Updates

This module formalizes Section 3.2's volume-packing analysis of approximate weight updates along
the `d`-dimensional space-filling z-curve (`lem:few_updates` and `lem:explicit_updates`,
`main.tex:376-447`) in arbitrary dimension `d ≥ 1` and arbitrary `L_p` norm (`1 ≤ p ≤ ∞`).

## Main definitions

* `Papers.arxiv_2203_07898.shellCountConst`:
  explicit dimension-dependent volume-packing constant in `lem:few_updates`.

## Main results

* `Papers.arxiv_2203_07898.card_shell_cells_le`:
  each distance shell contains at most `O_d(1 / ε^(d - 1))` non-root DFS cells.
* `Papers.arxiv_2203_07898.card_none_cells_le_one`:
  at most one DFS cell has shell `none` (the unique cell at distance `0`).
* `Papers.arxiv_2203_07898.dfsPartition_length_le` (`lem:few_updates`, `main.tex:385-431`):
  at most `O_d((1 / ε^d) log (2^K))` updates per node.
* `Papers.arxiv_2203_07898.dfsUpdatesTimed_time_le` (`lem:explicit_updates`, `main.tex:434-447`):
  explicit z-order update generation runs in time `O_d((1 / ε^d) log (2^K))`.
-/

public section

namespace Papers.arxiv_2203_07898

open MeasureTheory
open scoped ENNReal Pointwise

/-! ### Volume-packing bound (`lem:few_updates`, `main.tex:408-431`) -/

/-- Closed `L_p` ball in `Fin d → ℝ` centered at `c` of radius `r`. -/
private def lpClosedBall (d : ℕ) (p : ℝ≥0∞) (c : Fin d → ℝ) (r : ℝ) : Set (Fin d → ℝ) :=
  { x | ‖(WithLp.toLp p (x - c) : LpPoint d p)‖ ≤ r }

/-- Open Voronoi cube `origin + R • x + (-R/2, R/2)^d` around integer grid point `x`. -/
private noncomputable def voronoiCube {d : ℕ} {p : ℝ≥0∞} (R : ℝ) (origin : LpPoint d p)
    (x : Fin d → ℕ) : Set (Fin d → ℝ) :=
  Set.univ.pi fun k => Set.Ioo (origin k + (x k : ℝ) * R - R / 2)
    (origin k + (x k : ℝ) * R + R / 2)

private theorem volume_voronoiCube {d : ℕ} {p : ℝ≥0∞} {R : ℝ} (hR : 0 < R)
    (origin : LpPoint d p) (x : Fin d → ℕ) :
    volume (voronoiCube R origin x) = ENNReal.ofReal (R ^ d) := by
  unfold voronoiCube
  rw [Real.volume_pi_Ioo]
  have h1 : ∀ k : Fin d,
      ENNReal.ofReal ((origin k + (x k : ℝ) * R + R / 2) - (origin k + (x k : ℝ) * R - R / 2)) =
      ENNReal.ofReal R := fun k => by congr 1; ring
  simp only [h1, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [← ENNReal.ofReal_pow hR.le]

private theorem pairwiseDisjoint_voronoiCube {d : ℕ} {p : ℝ≥0∞} {R : ℝ} (hR : 0 < R)
    (origin : LpPoint d p) :
    Pairwise fun x y : Fin d → ℕ => Disjoint (voronoiCube R origin x) (voronoiCube R origin y) := by
  intro x y hne
  rw [Set.disjoint_left]
  intro z hzx hzy
  have hk : ∃ k : Fin d, x k ≠ y k := by
    by_contra hall; push Not at hall; exact hne (funext hall)
  obtain ⟨k, hxk⟩ := hk
  have h1 := hzx k (Set.mem_univ k)
  have h2 := hzy k (Set.mem_univ k)
  simp only [Set.mem_Ioo] at h1 h2
  rcases lt_or_gt_of_ne hxk with hlt | hgt
  · have hle : (x k : ℝ) + 1 ≤ (y k : ℝ) := by exact_mod_cast hlt
    nlinarith
  · have hle : (y k : ℝ) + 1 ≤ (x k : ℝ) := by exact_mod_cast hgt
    nlinarith

private theorem volume_lpClosedBall_unit_le (d : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    volume (lpClosedBall d p 0 1) ≤ ENNReal.ofReal (2 ^ d) := by
  have hsub : lpClosedBall d p 0 1 ⊆ Set.univ.pi fun _ : Fin d => Set.Icc (-1 : ℝ) 1 := by
    intro x hx k _
    have h1 : |x k| ≤ 1 := by
      have hnorm : ‖(WithLp.toLp p x : LpPoint d p)‖ ≤ 1 := by simpa [lpClosedBall] using hx
      exact (abs_apply_le_norm_lp (WithLp.toLp p x) k).trans hnorm
    exact abs_le.mp h1
  calc
    volume (lpClosedBall d p 0 1) ≤ volume (Set.univ.pi fun _ : Fin d => Set.Icc (-1 : ℝ) 1) :=
      measure_mono hsub
    _ = ∏ _k : Fin d, volume (Set.Icc (-1 : ℝ) 1) := MeasureTheory.volume_pi_pi _
    _ = ENNReal.ofReal (2 ^ d) := by
      simp only [Real.volume_Icc, sub_neg_eq_add, one_add_one_eq_two, Finset.prod_const,
        Finset.card_univ, Fintype.card_fin]
      rw [← ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 2)]

private theorem volume_lpClosedBall_eq {d : ℕ} (hd : 0 < d) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (c : Fin d → ℝ) {r : ℝ} (hr : 0 ≤ r) :
    volume (lpClosedBall d p c r) = ENNReal.ofReal (r ^ d) * volume (lpClosedBall d p 0 1) := by
  rcases eq_or_lt_of_le hr with rfl | hr_pos
  · have h0 : lpClosedBall d p c 0 ⊆ Set.Icc c c := by
      intro x hx
      have hxeq : x = c := by
        ext k
        have hnorm : ‖(WithLp.toLp p (x - c) : LpPoint d p)‖ ≤ 0 := hx
        have habs : |x k - c k| ≤ 0 := (abs_apply_le_norm_lp _ k).trans hnorm
        exact sub_eq_zero.mp (abs_nonpos_iff.mp habs)
      subst hxeq
      exact ⟨le_rfl, le_rfl⟩
    have hvol0 : volume (lpClosedBall d p c 0) = 0 := by
      refine le_antisymm ?_ bot_le
      calc
        volume (lpClosedBall d p c 0) ≤ volume (Set.Icc c c) := measure_mono h0
        _ = ∏ k : Fin d, ENNReal.ofReal (c k - c k) := Real.volume_Icc_pi
        _ = 0 := by
          simp only [sub_self, ENNReal.ofReal_zero, Finset.prod_const,
            Finset.card_univ, Fintype.card_fin, zero_pow (by omega : d ≠ 0)]
    rw [hvol0, zero_pow (by omega : d ≠ 0), ENNReal.ofReal_zero, zero_mul]
  · have hshift : lpClosedBall d p c r = (fun x => x - c) ⁻¹' (r • lpClosedBall d p 0 1) := by
      ext x
      simp only [lpClosedBall, Set.mem_preimage, Set.mem_smul_set, Set.mem_ofPred_eq, sub_zero]
      constructor
      · intro hx
        refine ⟨r⁻¹ • (x - c), ?_, ?_⟩
        · have hsmul : (WithLp.toLp p (r⁻¹ • (x - c)) : LpPoint d p) =
              r⁻¹ • (WithLp.toLp p (x - c) : LpPoint d p) := rfl
          rw [hsmul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr_pos)]
          exact (inv_mul_le_iff₀ hr_pos).mpr (by linarith)
        · rw [smul_inv_smul₀ hr_pos.ne']
      · rintro ⟨y, hy, hxy⟩
        rw [← hxy]
        have hsmul : (WithLp.toLp p (r • y) : LpPoint d p) =
            r • (WithLp.toLp p y : LpPoint d p) := rfl
        rw [hsmul, norm_smul, Real.norm_eq_abs, abs_of_pos hr_pos]
        exact mul_le_of_le_one_right hr_pos.le hy
    rw [hshift]
    have htrans : volume ((fun x : Fin d → ℝ => x - c) ⁻¹' (r • lpClosedBall d p 0 1)) =
        volume (r • lpClosedBall d p 0 1) := by
      simp [sub_eq_add_neg]
    rw [htrans, Measure.addHaar_smul_of_nonneg volume hr_pos.le, Module.finrank_fin_fun]

private theorem volume_lpAnnulus_le {d : ℕ} (hd : 0 < d) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (c : Fin d → ℝ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    volume (lpClosedBall d p c b \ lpClosedBall d p c a) ≤
      ENNReal.ofReal (2 ^ d * (b ^ d - a ^ d)) := by
  have hsub : lpClosedBall d p c a ⊆ lpClosedBall d p c b :=
    fun x hx => hx.trans hab
  have hclosed : IsClosed (lpClosedBall d p c a) := by
    have hcont : Continuous fun x : Fin d → ℝ => ‖(WithLp.toLp p (x - c) : LpPoint d p)‖ := by
      have hlin : Continuous (fun x : Fin d → ℝ => (WithLp.toLp p (x - c) : LpPoint d p)) :=
        (WithLp.linearEquiv p ℝ (Fin d → ℝ)).symm.toContinuousLinearEquiv.continuous.comp
          (continuous_id.sub continuous_const)
      exact hlin.norm
    exact isClosed_le hcont continuous_const
  have hunit_fin : volume (lpClosedBall d p 0 1) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (volume_lpClosedBall_unit_le d p)
  have hfin : volume (lpClosedBall d p c a) ≠ ⊤ := by
    rw [volume_lpClosedBall_eq hd p c ha]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hunit_fin
  rw [measure_sdiff hsub hclosed.measurableSet.nullMeasurableSet hfin,
    volume_lpClosedBall_eq hd p c (ha.trans hab), volume_lpClosedBall_eq hd p c ha,
    ← ENNReal.sub_mul (fun _ _ => hunit_fin), ← ENNReal.ofReal_sub _ (pow_nonneg ha d)]
  have hpow_le : a ^ d ≤ b ^ d := pow_le_pow_left₀ ha hab d
  calc
    ENNReal.ofReal (b ^ d - a ^ d) * volume (lpClosedBall d p 0 1)
        ≤ ENNReal.ofReal (b ^ d - a ^ d) * ENNReal.ofReal (2 ^ d) := by
          gcongr
          exact volume_lpClosedBall_unit_le d p
    _ = ENNReal.ofReal (2 ^ d * (b ^ d - a ^ d)) := by
          rw [← ENNReal.ofReal_mul (sub_nonneg.mpr hpow_le), mul_comm]

/-- If cell `C` (not the root) was produced by `dfsPartition` with shell `some e`, then its
parent cell failed to stop, forcing `2^C.level * R > (1 + ε)^(e - 2) * ε / (2d)`. -/
private theorem cell_side_lower_of_nonroot {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {R ε : ℝ} (hR : 0 < R) (hε : 0 < ε) (q : Fin d → ℤ)
    (parent : DyadicCell d) (idx : Fin (2 ^ d)) (e : ℤ)
    (hparent_none : cellShell p R ε q parent = none)
    (hparent_pos : 0 < parent.level)
    (hchild_sub : ∀ x, (parent.child idx).contains x →
      (1 + ε) ^ (e - 1) ≤ ‖gridPoint R (0 : LpPoint d p) x - gridPointInt R (0 : LpPoint d p) q‖ ∧
      ‖gridPoint R (0 : LpPoint d p) x - gridPointInt R (0 : LpPoint d p) q‖ ≤
        (1 + ε) ^ (e + 1)) :
    (1 + ε) ^ (e - 2) * ε < 2 * (d : ℝ) * ((2 ^ (parent.child idx).level : ℕ) : ℝ) * R := by
  have hbase : 0 < 1 + ε := by linarith
  have h1ε : 1 < 1 + ε := by linarith
  set m := cellMinDist p R q parent
  set M := cellMaxDist p R q parent
  have hnot_shell : ∀ e' : ℤ, ¬ ((1 + ε) ^ (e' - 1) ≤ m ∧ M ≤ (1 + ε) ^ (e' + 1)) := by
    intro e' h
    have hsome : (cellShell p R ε q parent).isSome :=
      (cellShell_eq_some_iff hε q parent).mpr ⟨e', h⟩
    simp [hparent_none] at hsome
  let x₀ := cellMinCoord (parent.child idx) q
  have hx₀_child : (parent.child idx).contains x₀ := cellMinCoord_contains _ _
  have hx₀_parent : parent.contains x₀ := by
    rcases parent with ⟨ℓ, coord⟩
    cases ℓ with
    | zero => simp at hparent_pos
    | succ ℓ' => exact DyadicCell.contains_of_child hx₀_child
  have hx₀_bounds := hchild_sub x₀ hx₀_child
  have hx₀_mm := cellMinDist_le_and_le_cellMaxDist hR.le (0 : LpPoint d p) q parent hx₀_parent
  have hm_le : m ≤ (1 + ε) ^ (e + 1) := hx₀_mm.1.trans hx₀_bounds.2
  have hM_ge : (1 + ε) ^ (e - 1) ≤ M := hx₀_bounds.1.trans hx₀_mm.2
  have hgap : (1 + ε) ^ (e - 2) * ε < M - m := by
    have hfail_e := hnot_shell e
    have hfail_em1 := hnot_shell (e - 1)
    have hfail_ep1 := hnot_shell (e + 1)
    have hpow_step : ∀ k : ℤ, (1 + ε) ^ (k + 1) - (1 + ε) ^ k = (1 + ε) ^ k * ε := fun k => by
      rw [zpow_add_one₀ hbase.ne']; ring
    have hpow_mono : ∀ k₁ k₂ : ℤ, k₁ ≤ k₂ → (1 + ε) ^ k₁ * ε ≤ (1 + ε) ^ k₂ * ε :=
      fun k₁ k₂ hk => mul_le_mul_of_nonneg_right (zpow_le_zpow_right₀ h1ε.le hk) hε.le
    by_cases hm_lt : m < (1 + ε) ^ (e - 1)
    · by_cases hM_gt : (1 + ε) ^ e < M
      · have h1 : (1 + ε) ^ (e - 1) * ε < M - m := by
          have := hpow_step (e - 1); rw [sub_add_cancel] at this; linarith
        exact lt_of_le_of_lt (hpow_mono (e - 2) (e - 1) (by omega)) h1
      · push Not at hM_gt
        have hm_lt2 : m < (1 + ε) ^ (e - 2) := by
          by_contra hge
          push Not at hge
          exact hfail_em1 ⟨by simpa [sub_sub] using hge, by simpa [sub_add_cancel] using hM_gt⟩
        have := hpow_step (e - 2)
        rw [show e - 2 + 1 = e - 1 by omega] at this
        linarith
    · push Not at hm_lt
      have hM_gt : (1 + ε) ^ (e + 1) < M := by
        by_contra hle; push Not at hle; exact hfail_e ⟨hm_lt, hle⟩
      by_cases hm_lt2 : m < (1 + ε) ^ e
      · have h1 : (1 + ε) ^ e * ε < M - m := by
          have := hpow_step e; linarith
        exact lt_of_le_of_lt (hpow_mono (e - 2) e (by omega)) h1
      · push Not at hm_lt2
        have hM_gt2 : (1 + ε) ^ (e + 2) < M := by
          by_contra hle
          push Not at hle
          exact hfail_ep1 ⟨by simpa [add_sub_cancel_right] using hm_lt2,
            by simpa [add_assoc] using hle⟩
        have h1 : (1 + ε) ^ (e + 1) * ε < M - m := by
          have := hpow_step (e + 1); rw [show e + 1 + 1 = e + 2 by omega] at this; linarith
        exact lt_of_le_of_lt (hpow_mono (e - 2) (e + 1) (by omega)) h1
  let xMin := cellMinCoord parent q
  let xMax := cellMaxCoord parent q
  have hmin_eq : m = ‖gridPoint R (0 : LpPoint d p) xMin - gridPointInt R (0 : LpPoint d p) q‖ :=
    cellMinDist_eq_norm hR.le 0 q parent
  have hmax_eq : M = ‖gridPoint R (0 : LpPoint d p) xMax - gridPointInt R (0 : LpPoint d p) q‖ :=
    cellMaxDist_eq_norm hR.le 0 q parent
  have hdiam_ge : M - m ≤
      ‖gridPoint R (0 : LpPoint d p) xMax - gridPoint R (0 : LpPoint d p) xMin‖ := by
    rw [hmax_eq, hmin_eq]
    have hdiff : (gridPoint R (0 : LpPoint d p) xMax - gridPointInt R (0 : LpPoint d p) q) -
        (gridPoint R (0 : LpPoint d p) xMin - gridPointInt R (0 : LpPoint d p) q) =
        gridPoint R (0 : LpPoint d p) xMax - gridPoint R (0 : LpPoint d p) xMin := by abel
    calc
      ‖gridPoint R (0 : LpPoint d p) xMax - gridPointInt R (0 : LpPoint d p) q‖ -
          ‖gridPoint R (0 : LpPoint d p) xMin - gridPointInt R (0 : LpPoint d p) q‖
          ≤ ‖(gridPoint R (0 : LpPoint d p) xMax - gridPointInt R (0 : LpPoint d p) q) -
              (gridPoint R (0 : LpPoint d p) xMin - gridPointInt R (0 : LpPoint d p) q)‖ :=
            norm_sub_norm_le _ _
      _ = ‖gridPoint R (0 : LpPoint d p) xMax - gridPoint R (0 : LpPoint d p) xMin‖ := by
            rw [hdiff]
  have hdiam_le : ‖gridPoint R (0 : LpPoint d p) xMax - gridPoint R (0 : LpPoint d p) xMin‖ ≤
      (d : ℝ) * ((2 ^ parent.level : ℕ) : ℝ) * R := by
    rw [mul_assoc]
    refine norm_lp_le_mul_of_forall_abs_le fun k => ?_
    have h1 := cellMaxCoord_contains parent q k
    have h2 := cellMinCoord_contains parent q k
    simp only [PiLp.sub_apply, gridPoint_apply, PiLp.zero_apply, zero_add]
    rw [← sub_mul, abs_mul, abs_of_pos hR]
    refine mul_le_mul_of_nonneg_right ?_ hR.le
    rw [abs_le]
    have h1l : (parent.coord k * 2 ^ parent.level : ℝ) ≤ (xMax k : ℝ) := by exact_mod_cast h1.1
    have h1u : (xMax k : ℝ) ≤ ((parent.coord k + 1) * 2 ^ parent.level : ℝ) := by
      exact_mod_cast h1.2.le
    have h2l : (parent.coord k * 2 ^ parent.level : ℝ) ≤ (xMin k : ℝ) := by exact_mod_cast h2.1
    have h2u : (xMin k : ℝ) ≤ ((parent.coord k + 1) * 2 ^ parent.level : ℝ) := by
      exact_mod_cast h2.2.le
    push_cast at h1l h1u h2l h2u ⊢
    constructor <;> linarith
  have hpow_eq : ((2 ^ parent.level : ℕ) : ℝ) = 2 * ((2 ^ (parent.child idx).level : ℕ) : ℝ) := by
    rw [DyadicCell.child_level]
    have : 2 ^ parent.level = 2 * 2 ^ (parent.level - 1) := by
      cases h : parent.level with
      | zero => omega
      | succ l => simp [pow_succ']
    rw [this]; push_cast; ring
  rw [hpow_eq] at hdiam_le
  linarith

/-- Any cell `(C, some e)` emitted by `dfsPartition` on `root` satisfies:
either `C = root`, or `C` came from a failed parent so `2^C.level * R > (1 +
  ε)^(e - 2) * ε / (2d)`. -/
private theorem dfsPartition_side_lower {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {R ε : ℝ} (hR : 0 < R) (hε : 0 < ε) (q : Fin d → ℤ)
    (root : DyadicCell d) {C : DyadicCell d} {e : ℤ}
    (hmem : (C, some e) ∈ dfsPartition p R ε q root) (hne : C ≠ root) :
    (1 + ε) ^ (e - 2) * ε < 2 * (d : ℝ) * ((2 ^ C.level : ℕ) : ℝ) * R := by
  rcases root with ⟨ℓ, coord⟩
  induction ℓ generalizing coord with
  | zero =>
    rw [dfsPartition_zero] at hmem
    have heq := List.mem_singleton.mp hmem
    exact absurd (congrArg Prod.fst heq) hne
  | succ ℓ ih =>
    rw [dfsPartition_succ] at hmem
    cases hsh : cellShell p R ε q ⟨ℓ + 1, coord⟩ with
    | some e' =>
      rw [hsh] at hmem
      have heq := List.mem_singleton.mp hmem
      exact absurd (congrArg Prod.fst heq) hne
    | none =>
      rw [hsh] at hmem
      rcases List.mem_flatMap.mp hmem with ⟨idx, _, hchild⟩
      by_cases hC_eq : C = (DyadicCell.mk (ℓ + 1) coord).child idx
      · subst hC_eq
        refine cell_side_lower_of_nonroot hR hε q ⟨ℓ + 1, coord⟩ idx e hsh (by simp) ?_
        intro x hx
        have happrox := dfsPartition_approx hR hε (0 : LpPoint d p) q
          ((DyadicCell.mk (ℓ + 1) coord).child idx) hchild hx
        rw [shellWeight_some] at happrox
        have hbase : 0 < 1 + ε := by linarith
        constructor
        · have he1 : (1 + ε) ^ e = (1 + ε) * (1 + ε) ^ (e - 1) := by
            rw [mul_comm, ← zpow_add_one₀ hbase.ne', sub_add_cancel]
          rw [he1] at happrox
          exact le_of_mul_le_mul_left happrox.2 hbase
        · have he1 : (1 + ε) ^ (e + 1) = (1 + ε) ^ e * (1 + ε) := zpow_add_one₀ hbase.ne' e
          rw [he1]
          exact (div_le_iff₀ hbase).mp happrox.1
      · exact ih _ hchild hC_eq

/-- Distinct entries in `dfsPartition` correspond to pairwise disjoint point lists. -/
private theorem dfsPartition_nodup_flatMap_points {d : ℕ} (p : ℝ≥0∞) (R ε : ℝ) (q : Fin d → ℤ)
    (root : DyadicCell d) :
    ((dfsPartition p R ε q root).flatMap fun cw => cw.1.points).Nodup := by
  rw [dfsPartition_flatMap_points]
  exact root.nodup_points

/-- Number of non-root cells associated with a single distance shell `e ∈ ℤ` is at most
`2^d * 13 * 17^(d - 1) * d^(d + 1) / ε^(d - 1)` (`main.tex:419-428`). -/
theorem card_shell_cells_le {d : ℕ} (hd : 0 < d) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {R ε : ℝ} (hR : 0 < R) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (q : Fin d → ℤ) (root : DyadicCell d) (e : ℤ) :
    ((((dfsPartition p R ε q root).filter fun cw =>
        cw.2 = some e ∧ cw.1 ≠ root).length : ℕ) : ℝ) ≤
      (2 ^ d * 13 * 17 ^ (d - 1) * (d : ℝ) ^ (d + 1)) / ε ^ (d - 1) := by
  classical
  set L := (dfsPartition p R ε q root).filter fun cw => cw.2 = some e ∧ cw.1 ≠ root
  set M : ℝ := max R ((1 + ε) ^ (e - 2) * ε / (2 * (d : ℝ)))
  have hM_pos : 0 < M := lt_of_lt_of_le hR (le_max_left _ _)
  have hbase : 0 < 1 + ε := by linarith
  have h1ε2 : 1 + ε ≤ 2 := by linarith
  let pts : List (Fin d → ℕ) := L.flatMap fun cw => cw.1.points
  have hpts_nodup : pts.Nodup := by
    have hsub : List.Sublist L (dfsPartition p R ε q root) := List.filter_sublist
    have hsub_flat :
        List.Sublist pts ((dfsPartition p R ε q root).flatMap fun cw => cw.1.points) :=
      List.Sublist.flatMap (f := fun cw : DyadicCell d × Option ℤ => cw.1.points) hsub
    exact (dfsPartition_nodup_flatMap_points p R ε q root).sublist hsub_flat
  have hcell_pts_ge : ∀ cw ∈ L, M ^ d ≤ ((cw.1.points.length : ℕ) : ℝ) * R ^ d := by
    intro cw hcw
    have hfilt := List.mem_filter.mp hcw
    have hmem_dfs : cw ∈ dfsPartition p R ε q root := hfilt.1
    have hpred := of_decide_eq_true hfilt.2
    obtain ⟨he_eq, hne⟩ := hpred
    rcases cw with ⟨C, s⟩
    simp only at he_eq hne
    subst he_eq
    have hside1 : R ≤ ((2 ^ C.level : ℕ) : ℝ) * R := by
      have h1 : (1 : ℝ) ≤ ((2 ^ C.level : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_two_pow
      nlinarith
    have hside2 : (1 + ε) ^ (e - 2) * ε / (2 * (d : ℝ)) ≤ ((2 ^ C.level : ℕ) : ℝ) * R := by
      rw [div_le_iff₀ (by positivity)]
      have hlt := dfsPartition_side_lower hR hε q root hmem_dfs hne
      linarith
    have hM_le : M ≤ ((2 ^ C.level : ℕ) : ℝ) * R := max_le hside1 hside2
    calc
      M ^ d ≤ (((2 ^ C.level : ℕ) : ℝ) * R) ^ d := pow_le_pow_left₀ hM_pos.le hM_le d
      _ = (((2 ^ C.level : ℕ) : ℝ) ^ d) * R ^ d := mul_pow _ _ d
      _ = ((C.points.length : ℕ) : ℝ) * R ^ d := by
        rw [C.length_points]
        congr 1
        norm_cast
        rw [← pow_mul, ← pow_mul, mul_comm]
  have hvol_lower : (L.length : ℝ) * M ^ d ≤ (pts.length : ℝ) * R ^ d := by
    have hlen : (pts.length : ℝ) = (L.map fun cw => (cw.1.points.length : ℝ)).sum := by
      simp only [pts, List.length_flatMap]
      induction L with
      | nil => simp
      | cons a t ih => simp [ih]
    have hsum_mul : ∀ (l : List ℝ) (c : ℝ), l.sum * c = (l.map (· * c)).sum := by
      intro l c
      induction l with
      | nil => simp
      | cons x xs ih => simp [ih, add_mul]
    rw [hlen, hsum_mul]
    have hsum_le : ∀ (K : List (DyadicCell d × Option ℤ)),
        (∀ cw ∈ K, M ^ d ≤ (cw.1.points.length : ℝ) * R ^ d) →
        (K.length : ℝ) * M ^ d ≤ (K.map fun cw => (cw.1.points.length : ℝ) * R ^ d).sum := by
      intro K hK
      induction K with
      | nil => simp
      | cons a t ih =>
        simp only [List.length_cons, Nat.cast_add, Nat.cast_one, List.map_cons, List.sum_cons]
        have ha := hK a (List.mem_cons_self ..)
        have ht := ih fun cw hcw => hK cw (List.mem_cons_of_mem _ hcw)
        linarith
    rw [List.map_map]
    exact hsum_le L hcell_pts_ge
  let c_q : Fin d → ℝ := fun k => (q k : ℝ) * R
  set b : ℝ := (1 + ε) ^ (e + 1) + (d : ℝ) * (R / 2)
  set a : ℝ := max 0 ((1 + ε) ^ (e - 1) - (d : ℝ) * (R / 2))
  have ha_nonneg : 0 ≤ a := le_max_left _ _
  have hab : a ≤ b := by
    refine max_le (by positivity) ?_
    have hpow : (1 + ε) ^ (e - 1) ≤ (1 + ε) ^ (e + 1) :=
      zpow_le_zpow_right₀ (by linarith) (by omega)
    have hdR : 0 ≤ (d : ℝ) * (R / 2) := by positivity
    dsimp [b]
    linarith
  have hpts_vol : ENNReal.ofReal ((pts.length : ℝ) * R ^ d) ≤
      ENNReal.ofReal (2 ^ d * (b ^ d - a ^ d)) := by
    let S : Finset (Fin d → ℕ) := pts.toFinset
    have hS_card : S.card = pts.length := List.toFinset_card_of_nodup hpts_nodup
    have hsum_vol : volume (⋃ x ∈ S, voronoiCube R (0 : LpPoint d p) x) =
        ENNReal.ofReal ((pts.length : ℝ) * R ^ d) := by
      rw [measure_biUnion_finset]
      · simp only [volume_voronoiCube hR, Finset.sum_const, nsmul_eq_mul, hS_card]
        rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
      · intro x _ y _ hxy
        exact pairwiseDisjoint_voronoiCube hR (0 : LpPoint d p) hxy
      · intro x _
        exact MeasurableSet.univ_pi fun _ => measurableSet_Ioo
    rw [← hsum_vol]
    have hx_bounds : ∀ x ∈ S,
        (1 + ε) ^ (e - 1) ≤ ‖gridPoint R (0 : LpPoint d p) x - gridPointInt R (0 : LpPoint d p) q‖ ∧
        ‖gridPoint R (0 : LpPoint d p) x - gridPointInt R (0 : LpPoint d p) q‖ ≤
          (1 + ε) ^ (e + 1) := by
      intro x hx
      have hx_pts : x ∈ pts := List.mem_toFinset.mp hx
      rcases List.mem_flatMap.mp hx_pts with ⟨cw, hcw_L, hx_cw⟩
      have hfilt := List.mem_filter.mp hcw_L
      have he_eq : cw.2 = some e := (of_decide_eq_true hfilt.2).1
      have hcont : cw.1.contains x := (DyadicCell.mem_points_iff _ x).mp hx_cw
      have happrox := dfsPartition_approx hR hε (0 : LpPoint d p) q root hfilt.1 hcont
      rw [he_eq, shellWeight_some] at happrox
      constructor
      · have he1 : (1 + ε) ^ e = (1 + ε) * (1 + ε) ^ (e - 1) := by
          rw [mul_comm, ← zpow_add_one₀ hbase.ne', sub_add_cancel]
        rw [he1] at happrox
        exact le_of_mul_le_mul_left happrox.2 hbase
      · have he1 : (1 + ε) ^ (e + 1) = (1 + ε) ^ e * (1 + ε) := zpow_add_one₀ hbase.ne' e
        rw [he1]
        exact (div_le_iff₀ hbase).mp happrox.1
    have hcube_dist : ∀ (x : Fin d → ℕ) (z : Fin d → ℝ),
        z ∈ voronoiCube R (0 : LpPoint d p) x →
        ‖(WithLp.toLp p (z - WithLp.ofLp (gridPoint R (0 : LpPoint d p) x)) : LpPoint d p)‖ <
          (d : ℝ) * (R / 2) := by
      intro x z hz
      have hsum_lt : ∑ k : Fin d, |z k - (x k : ℝ) * R| < ∑ _k : Fin d, (R / 2) := by
        refine Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.mpr ⟨⟨0, hd⟩⟩) fun k _ => ?_
        have hk := hz k (Set.mem_univ k)
        simp only [Set.mem_Ioo, PiLp.zero_apply, zero_add] at hk
        exact abs_lt.mpr ⟨by linarith, by linarith⟩
      calc
        ‖(WithLp.toLp p (z - WithLp.ofLp (gridPoint R (0 : LpPoint d p) x)) : LpPoint d p)‖
            ≤ ∑ k : Fin d, |z k - (x k : ℝ) * R| := by
              simpa [gridPoint_apply] using norm_lp_le_sum_abs
                (WithLp.toLp p (z - WithLp.ofLp (gridPoint R (0 : LpPoint d p) x)) : LpPoint d p)
        _ < ∑ _k : Fin d, (R / 2) := hsum_lt
        _ = (d : ℝ) * (R / 2) := by simp
    by_cases ha_pos : 0 < (1 + ε) ^ (e - 1) - (d : ℝ) * (R / 2)
    · have hsub_ann : (⋃ x ∈ S, voronoiCube R (0 : LpPoint d p) x) ⊆
          lpClosedBall d p c_q b \ lpClosedBall d p c_q a := by
        intro z hz
        rcases Set.mem_iUnion₂.mp hz with ⟨x, hxS, hzx⟩
        obtain ⟨hx_lo, hx_hi⟩ := hx_bounds x hxS
        have hcd := hcube_dist x z hzx
        have htri1 : ‖(WithLp.toLp p (z - c_q) : LpPoint d p)‖ ≤
            ‖(WithLp.toLp p (z - WithLp.ofLp (gridPoint R (0 : LpPoint d p) x)) : LpPoint d p)‖ +
            ‖gridPoint R (0 : LpPoint d p) x - gridPointInt R (0 : LpPoint d p) q‖ := by
          have heq : (WithLp.toLp p (z - c_q) : LpPoint d p) =
              (WithLp.toLp p (z - WithLp.ofLp (gridPoint R (0 : LpPoint d p) x)) : LpPoint d p) +
              (gridPoint R (0 : LpPoint d p) x - gridPointInt R (0 : LpPoint d p) q) := by
            ext k; simp [c_q, gridPointInt_apply]
          rw [heq]; exact norm_add_le _ _
        have htri2 : ‖gridPoint R (0 : LpPoint d p) x - gridPointInt R (0 : LpPoint d p) q‖ ≤
            ‖(WithLp.toLp p (z - c_q) : LpPoint d p)‖ +
            ‖(WithLp.toLp p (z -
              WithLp.ofLp (gridPoint R (0 : LpPoint d p) x)) : LpPoint d p)‖ := by
          have heq : gridPoint R (0 : LpPoint d p) x - gridPointInt R (0 : LpPoint d p) q =
              (WithLp.toLp p (z - c_q) : LpPoint d p) -
              (WithLp.toLp p (z -
                WithLp.ofLp (gridPoint R (0 : LpPoint d p) x)) : LpPoint d p) := by
            ext k; simp [c_q, gridPoint_apply, gridPointInt_apply]
          rw [heq]; exact norm_sub_le _ _
        refine ⟨?_, ?_⟩
        · have hle_b : ‖(WithLp.toLp p (z - c_q) : LpPoint d p)‖ ≤
              (1 + ε) ^ (e + 1) + (d : ℝ) * (R / 2) := by linarith
          exact hle_b
        · change ¬ ‖(WithLp.toLp p (z - c_q) : LpPoint d p)‖ ≤ a
          have ha_eq : a = (1 + ε) ^ (e - 1) - (d : ℝ) * (R / 2) := max_eq_right ha_pos.le
          rw [ha_eq]; linarith
      exact (measure_mono hsub_ann).trans (volume_lpAnnulus_le hd p c_q ha_nonneg hab)
    · push Not at ha_pos
      have ha_zero : a = 0 := max_eq_left ha_pos
      have hsub_ball : (⋃ x ∈ S, voronoiCube R (0 : LpPoint d p) x) ⊆ lpClosedBall d p c_q b := by
        intro z hz
        rcases Set.mem_iUnion₂.mp hz with ⟨x, hxS, hzx⟩
        obtain ⟨_, hx_hi⟩ := hx_bounds x hxS
        have hcd := hcube_dist x z hzx
        have htri1 : ‖(WithLp.toLp p (z - c_q) : LpPoint d p)‖ ≤
            ‖(WithLp.toLp p (z - WithLp.ofLp (gridPoint R (0 : LpPoint d p) x)) : LpPoint d p)‖ +
            ‖gridPoint R (0 : LpPoint d p) x - gridPointInt R (0 : LpPoint d p) q‖ := by
          have heq : (WithLp.toLp p (z - c_q) : LpPoint d p) =
              (WithLp.toLp p (z - WithLp.ofLp (gridPoint R (0 : LpPoint d p) x)) : LpPoint d p) +
              (gridPoint R (0 : LpPoint d p) x - gridPointInt R (0 : LpPoint d p) q) := by
            ext k; simp [c_q, gridPointInt_apply]
          rw [heq]; exact norm_add_le _ _
        have hle_b : ‖(WithLp.toLp p (z - c_q) : LpPoint d p)‖ ≤
            (1 + ε) ^ (e + 1) + (d : ℝ) * (R / 2) := by linarith
        exact hle_b
      calc
        volume (⋃ x ∈ S, voronoiCube R (0 : LpPoint d p) x)
            ≤ volume (lpClosedBall d p c_q b) := measure_mono hsub_ball
        _ = ENNReal.ofReal (b ^ d) * volume (lpClosedBall d p 0 1) :=
          volume_lpClosedBall_eq hd p c_q (ha_nonneg.trans hab)
        _ ≤ ENNReal.ofReal (b ^ d) * ENNReal.ofReal (2 ^ d) := by
          gcongr
          exact volume_lpClosedBall_unit_le d p
        _ = ENNReal.ofReal (2 ^ d * (b ^ d - a ^ d)) := by
          rw [ha_zero, zero_pow (by omega : d ≠ 0), sub_zero,
            ← ENNReal.ofReal_mul (pow_nonneg (ha_nonneg.trans hab) d), mul_comm]
  have hreal_vol : (pts.length : ℝ) * R ^ d ≤ 2 ^ d * (b ^ d - a ^ d) := by
    have hnn : 0 ≤ 2 ^ d * (b ^ d - a ^ d) :=
      mul_nonneg (by positivity) (sub_nonneg.mpr (pow_le_pow_left₀ ha_nonneg hab d))
    exact (ENNReal.ofReal_le_ofReal_iff hnn).mp hpts_vol
  have hRM : R ≤ M := le_max_left _ _
  have hpowM : (1 + ε) ^ (e - 2) * ε ≤ 2 * (d : ℝ) * M := by
    have h1 : (1 + ε) ^ (e - 2) * ε / (2 * (d : ℝ)) ≤ M := le_max_right _ _
    have h2 : (1 + ε) ^ (e - 2) * ε ≤ M * (2 * (d : ℝ)) := (div_le_iff₀ (by positivity)).mp h1
    linarith
  have hpow_ep1 : (1 + ε) ^ (e + 1) ≤ 16 * (d : ℝ) * M / ε := by
    have hstep : (1 + ε) ^ (e + 1) = (1 + ε) ^ (3 : ℕ) * (1 + ε) ^ (e - 2) := by
      rw [← zpow_natCast, ← zpow_add₀ hbase.ne']
      congr 1; omega
    have h3 : (1 + ε) ^ (3 : ℕ) ≤ 8 := by
      calc (1 + ε) ^ (3 : ℕ) ≤ (2 : ℝ) ^ (3 : ℕ) := pow_le_pow_left₀ hbase.le h1ε2 3
        _ = 8 := by norm_num
    rw [le_div_iff₀ hε, hstep]
    have hmul : (1 + ε) ^ (3 : ℕ) * ((1 + ε) ^ (e - 2) * ε) ≤ 8 * (2 * (d : ℝ) * M) :=
      mul_le_mul h3 hpowM (by positivity) (by norm_num)
    linarith
  have hb_le : b ≤ 17 * (d : ℝ) * M / ε := by
    have hhalf : (d : ℝ) * (R / 2) ≤ (d : ℝ) * M / ε := by
      rw [le_div_iff₀ hε]
      calc (d : ℝ) * (R / 2) * ε ≤ (d : ℝ) * M * 1 := by gcongr; linarith
        _ = (d : ℝ) * M := mul_one _
    dsimp [b]
    rw [show 17 * (d : ℝ) * M / ε = 16 * (d : ℝ) * M / ε + (d : ℝ) * M / ε by ring]
    linarith
  have hba_le : b - a ≤ 13 * (d : ℝ) * M := by
    by_cases ha_pos : 0 ≤ (1 + ε) ^ (e - 1) - (d : ℝ) * (R / 2)
    · have ha_eq : a = (1 + ε) ^ (e - 1) - (d : ℝ) * (R / 2) := max_eq_right ha_pos
      have hdiff_pow : (1 + ε) ^ (e + 1) - (1 + ε) ^ (e - 1) =
          (1 + ε) * (2 + ε) * ((1 + ε) ^ (e - 2) * ε) := by
        have h1 : (1 + ε) ^ (e + 1) = (1 + ε) ^ (3 : ℕ) * (1 + ε) ^ (e - 2) := by
          rw [← zpow_natCast, ← zpow_add₀ hbase.ne']; congr 1; omega
        have h2 : (1 + ε) ^ (e - 1) = (1 + ε) * (1 + ε) ^ (e - 2) := by
          rw [mul_comm, ← zpow_add_one₀ hbase.ne']; congr 1; omega
        rw [h1, h2]; ring
      have hfac : (1 + ε) * (2 + ε) ≤ 6 := by nlinarith
      have hmul : (1 + ε) * (2 + ε) * ((1 + ε) ^ (e - 2) * ε) ≤ 6 * (2 * (d : ℝ) * M) :=
        mul_le_mul hfac hpowM (by positivity) (by norm_num)
      dsimp [b]; rw [ha_eq]
      nlinarith [show (0 : ℝ) ≤ (d : ℝ) by positivity]
    · push Not at ha_pos
      have ha_eq : a = 0 := max_eq_left ha_pos.le
      have h1 : (1 + ε) ^ (e + 1) = (1 + ε) ^ (2 : ℕ) * (1 + ε) ^ (e - 1) := by
        rw [← zpow_natCast, ← zpow_add₀ hbase.ne']; congr 1; omega
      have hsq : (1 + ε) ^ (2 : ℕ) ≤ 4 := by nlinarith
      have ha_le : (1 + ε) ^ (e - 1) ≤ (d : ℝ) * (R / 2) := by linarith
      have hupper : (1 + ε) ^ (e + 1) ≤ 2 * (d : ℝ) * R := by
        rw [h1]
        have := mul_le_mul hsq ha_le (zpow_nonneg hbase.le _) (by norm_num)
        linarith
      dsimp [b]; rw [ha_eq]
      nlinarith [show (0 : ℝ) ≤ (d : ℝ) by positivity]
  have hpow_diff : b ^ d - a ^ d ≤ (d : ℝ) * (b - a) * b ^ (d - 1) := by
    have hgeom : b ^ d - a ^ d = (b - a) * ∑ j ∈ Finset.range d, b ^ j * a ^ (d - 1 - j) := by
      have := geom_sum₂_mul b a d
      have hsym : (∑ j ∈ Finset.range d, b ^ j * a ^ (d - 1 - j)) * (b - a) = b ^ d - a ^ d :=
        this
      linarith
    rw [hgeom, mul_comm (d : ℝ) (b - a), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (sub_nonneg.mpr hab)
    calc
      ∑ j ∈ Finset.range d, b ^ j * a ^ (d - 1 - j)
          ≤ ∑ _j ∈ Finset.range d, b ^ (d - 1) := by
            refine Finset.sum_le_sum fun j hj => ?_
            have hjd : j < d := Finset.mem_range.mp hj
            calc
              b ^ j * a ^ (d - 1 - j) ≤ b ^ j * b ^ (d - 1 - j) :=
                mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha_nonneg hab _)
                  (pow_nonneg (ha_nonneg.trans hab) _)
              _ = b ^ (j + (d - 1 - j)) := (pow_add b j (d - 1 - j)).symm
              _ = b ^ (d - 1) := by congr 1; omega
      _ = (d : ℝ) * b ^ (d - 1) := by simp
  have hb_pow : b ^ (d - 1) ≤ (17 * (d : ℝ) * M / ε) ^ (d - 1) :=
    pow_le_pow_left₀ (ha_nonneg.trans hab) hb_le (d - 1)
  have hmain_ineq : (L.length : ℝ) * M ^ d ≤
      ((2 ^ d * 13 * 17 ^ (d - 1) * (d : ℝ) ^ (d + 1)) / ε ^ (d - 1)) * M ^ d := by
    have hMd : M ^ d = M * M ^ (d - 1) := by
      cases d with
      | zero => omega
      | succ d' => simp [pow_succ']
    have hdd : (d : ℝ) ^ (d + 1) = (d : ℝ) * (d : ℝ) * (d : ℝ) ^ (d - 1) := by
      cases d with
      | zero => omega
      | succ d' => simp [pow_succ]; ring
    calc
      (L.length : ℝ) * M ^ d ≤ (pts.length : ℝ) * R ^ d := hvol_lower
      _ ≤ 2 ^ d * (b ^ d - a ^ d) := hreal_vol
      _ ≤ 2 ^ d * ((d : ℝ) * (b - a) * b ^ (d - 1)) :=
        mul_le_mul_of_nonneg_left hpow_diff (by positivity)
      _ ≤ 2 ^ d * ((d : ℝ) * (13 * (d : ℝ) * M) * (17 * (d : ℝ) * M / ε) ^ (d - 1)) := by
        gcongr
      _ = ((2 ^ d * 13 * 17 ^ (d - 1) * (d : ℝ) ^ (d + 1)) / ε ^ (d - 1)) * M ^ d := by
        rw [div_pow, mul_pow, mul_pow, hMd, hdd]
        ring
  exact le_of_mul_le_mul_right hmain_ineq (pow_pos hM_pos d)

/-- At most `1` cell in `dfsPartition` can have `none` (the unique singleton cell
containing `q`). -/
theorem card_none_cells_le_one {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {R ε : ℝ} (hR : 0 < R) (hε : 0 < ε) (q : Fin d → ℤ) (root : DyadicCell d) :
    ((dfsPartition p R ε q root).filter fun cw => cw.2 = none).length ≤ 1 := by
  have hnodup : ((dfsPartition p R ε q root).filter fun cw => cw.2 = none).Nodup := by
    have hflat_nd := dfsPartition_nodup_flatMap_points p R ε q root
    have hsub : List.Sublist ((dfsPartition p R ε q root).filter fun cw => cw.2 = none)
        (dfsPartition p R ε q root) := List.filter_sublist
    have hsub_flat :=
      List.Sublist.flatMap (f := fun cw : DyadicCell d × Option ℤ => cw.1.points) hsub
    have hnd_pts := hflat_nd.sublist hsub_flat
    have haux : ∀ (K : List (DyadicCell d × Option ℤ)),
        (K.flatMap fun cw => cw.1.points).Nodup → K.Nodup := by
      intro K
      induction K with
      | nil => intro _; exact List.nodup_nil
      | cons a t ih =>
        intro hnd
        rw [List.flatMap_cons, List.nodup_append] at hnd
        rw [List.nodup_cons]
        refine ⟨fun ha => ?_, ih hnd.2.1⟩
        obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil a.1.points a.1.points_ne_nil
        exact hnd.2.2 x hx x (List.mem_flatMap.mpr ⟨a, ha, hx⟩) rfl
    exact haux _ hnd_pts
  have hall_eq : ∀ cw₁ ∈ (dfsPartition p R ε q root).filter (fun cw => cw.2 = none),
      ∀ cw₂ ∈ (dfsPartition p R ε q root).filter (fun cw => cw.2 = none), cw₁ = cw₂ := by
    have hcoord_of_none : ∀ cw ∈ dfsPartition p R ε q root, cw.2 = none →
        cw.1.level = 0 ∧ ∀ k : Fin d, (cw.1.coord k : ℤ) = q k := by
      intro cw hmem hnone
      have hlvl : cw.1.level = 0 := by
        clear hnodup
        rcases root with ⟨ℓ, coord⟩
        induction ℓ generalizing coord with
        | zero =>
          rw [dfsPartition_zero] at hmem
          have := List.mem_singleton.mp hmem; rw [this]
        | succ ℓ ih =>
          rw [dfsPartition_succ] at hmem
          cases hsh : cellShell p R ε q ⟨ℓ + 1, coord⟩ <;> rw [hsh] at hmem
          · rcases List.mem_flatMap.mp hmem with ⟨idx, _, hch⟩; exact ih _ hch
          · have := List.mem_singleton.mp hmem; rw [this] at hnone; simp at hnone
      have happrox := dfsPartition_approx hR hε (0 : LpPoint d p) q root hmem
        (show cw.1.contains cw.1.coord by intro k; simp [hlvl])
      rw [hnone, shellWeight_none] at happrox
      have hnorm0 : ‖gridPoint R (0 : LpPoint d p) cw.1.coord -
          gridPointInt R (0 : LpPoint d p) q‖ = 0 := by
        have hpos : 0 < 1 + ε := by linarith
        have hle0 : ‖gridPoint R (0 : LpPoint d p) cw.1.coord -
            gridPointInt R (0 : LpPoint d p) q‖ ≤ 0 := by
          have := (div_le_iff₀ hpos).mp happrox.1; linarith
        exact le_antisymm hle0 (norm_nonneg _)
      refine ⟨hlvl, fun k => ?_⟩
      have habs : |(cw.1.coord k : ℝ) * R - (q k : ℝ) * R| ≤ 0 := by
        have hle := abs_apply_le_norm_lp (gridPoint R (0 : LpPoint d p) cw.1.coord -
          gridPointInt R (0 : LpPoint d p) q) k
        rw [hnorm0] at hle
        simpa [gridPoint_apply, gridPointInt_apply] using hle
      have hmul0 : ((cw.1.coord k : ℝ) - (q k : ℝ)) * R = 0 := by
        rw [sub_mul]; exact abs_nonpos_iff.mp habs
      have hdiff0 : (cw.1.coord k : ℝ) = (q k : ℝ) :=
        sub_eq_zero.mp ((mul_eq_zero.mp hmul0).resolve_right hR.ne')
      exact_mod_cast hdiff0
    intro cw₁ h1 cw₂ h2
    have hf1 := List.mem_filter.mp h1
    have hf2 := List.mem_filter.mp h2
    have hn1 : cw₁.2 = none := of_decide_eq_true hf1.2
    have hn2 : cw₂.2 = none := of_decide_eq_true hf2.2
    obtain ⟨hl1, hc1⟩ := hcoord_of_none cw₁ hf1.1 hn1
    obtain ⟨hl2, hc2⟩ := hcoord_of_none cw₂ hf2.1 hn2
    ext
    · rw [hl1, hl2]
    · rename_i k
      have : (cw₁.1.coord k : ℤ) = (cw₂.1.coord k : ℤ) := (hc1 k).trans (hc2 k).symm
      exact_mod_cast this
    · rw [hn1, hn2]
  cases hlist : (dfsPartition p R ε q root).filter (fun cw => cw.2 = none) with
  | nil => simp
  | cons a t =>
    cases t with
    | nil => simp
    | cons b t' =>
      rw [hlist] at hnodup
      have hab : a = b := hall_eq a (by rw [hlist]; simp) b (by rw [hlist]; simp)
      subst hab
      simp at hnodup

/-- Helper bound: `ε / 2 ≤ Real.log (1 + ε)` for `0 < ε ≤ 1`. -/
theorem half_mul_le_log_one_add {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ε / 2 ≤ Real.log (1 + ε) := by
  have h1ε : 0 < 1 + ε := by linarith
  have hinv : 0 < (1 + ε)⁻¹ := inv_pos.mpr h1ε
  have hlog := Real.log_le_sub_one_of_pos hinv
  rw [Real.log_inv] at hlog
  have hfrac : ε / 2 ≤ 1 - (1 + ε)⁻¹ := by
    have h1 : 1 - (1 + ε)⁻¹ = ε / (1 + ε) := by field_simp [h1ε.ne']; ring
    rw [h1]
    exact div_le_div_of_nonneg_left hε.le h1ε (by linarith)
  linarith

/-- Explicit constant `C_d` in Lemma `lem:few_updates` (`main.tex:385-431`). -/
@[expose] noncomputable def shellCountConst (d : ℕ) : ℝ :=
  2 ^ d * 13 * 17 ^ (d - 1) * (d : ℝ) ^ (d + 1)

/-- Non-negativity of `shellCountConst d`. -/
theorem shellCountConst_nonneg (d : ℕ) : 0 ≤ shellCountConst d := by
  unfold shellCountConst; positivity

/-- **Lemma `lem:few_updates` (`main.tex:385-431`)**:
for a `2^K × ... × 2^K` grid (`d ≥ 1`), grid spacing `R > 0`, `0 < ε ≤ 1`, and any
integer grid point `q` within `[-2^K, 2 * 2^K]^d` (in particular any point inside the grid
`[0, 2^K)^d`), the recursive z-curve DFS produces at most
`2 + (2 / ε * log (2 * d * 2^K) + 5) * shellCountConst d / ε^(d - 1)` cells,
which is `O_d((1 / ε^d) log (2^K))` (for `d = 2` and `2^K =
  16 n / ε`: `O((1 / ε^2) log (n / ε))`). -/
theorem dfsPartition_length_le {d : ℕ} (hd : 0 < d) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {R ε : ℝ} (hR : 0 < R) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (K : ℕ) (q : Fin d → ℤ)
    (hq_box : ∀ k : Fin d, -(2 ^ K : ℤ) ≤ q k ∧ q k ≤ 2 * (2 ^ K : ℤ)) :
    let root : DyadicCell d := ⟨K, fun _ => 0⟩
    ((dfsPartition p R ε q root).length : ℝ) ≤
      2 + (2 / ε * Real.log (2 * (d : ℝ) * ((2 ^ K : ℕ) : ℝ)) + 5) *
        (shellCountConst d / ε ^ (d - 1)) := by
  classical
  dsimp only
  let root : DyadicCell d := ⟨K, fun _ => 0⟩
  let P := dfsPartition p R ε q root
  have hbase : 0 < 1 + ε := by linarith
  have h1ε : 1 < 1 + ε := by linarith
  have hlog_pos : 0 < Real.log (1 + ε) := Real.log_pos h1ε
  let eLo : ℤ := ⌊Real.log R / Real.log (1 + ε)⌋ - 1
  let eHi : ℤ := ⌈Real.log (2 * (d : ℝ) * ((2 ^ K : ℕ) : ℝ) * R) / Real.log (1 + ε)⌉ + 1
  have he_bounds : ∀ cw ∈ P, ∀ e : ℤ, cw.2 = some e → cw.1 ≠ root → eLo ≤ e ∧ e ≤ eHi := by
    intro cw hcw e he hne
    obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil cw.1.points cw.1.points_ne_nil
    have hcont_cw : cw.1.contains x := (DyadicCell.mem_points_iff _ x).mp hx
    have hcont_root : root.contains x := by
      rw [← DyadicCell.mem_points_iff, ← dfsPartition_flatMap_points p R ε q root]
      exact List.mem_flatMap.mpr ⟨cw, hcw, hx⟩
    have happrox := dfsPartition_approx hR hε (0 : LpPoint d p) q root hcw hcont_cw
    rw [he, shellWeight_some] at happrox
    set distX := ‖gridPoint R (0 : LpPoint d p) x - gridPointInt R (0 : LpPoint d p) q‖
    have hdist_lo : R ≤ distX := by
      have hpos_dist : 0 < distX := by
        have h1 : 0 < (1 + ε) ^ e := zpow_pos hbase e
        have h2 := happrox.2
        nlinarith
      have hne_q : ∃ k : Fin d, (x k : ℤ) ≠ q k := by
        by_contra hall
        push Not at hall
        have hzero :
            gridPoint R (0 : LpPoint d p) x - gridPointInt R (0 : LpPoint d p) q = 0 := by
          ext k
          simp [gridPoint_apply, gridPointInt_apply,
            show (x k : ℝ) = (q k : ℝ) by exact_mod_cast hall k]
        rw [show distX = 0 by simp [distX, hzero]] at hpos_dist
        exact lt_irrefl 0 hpos_dist
      obtain ⟨k, hxk⟩ := hne_q
      have h1 : (1 : ℝ) ≤ |(x k : ℝ) - (q k : ℝ)| := by
        have : (1 : ℤ) ≤ |(x k : ℤ) - q k| := Int.one_le_abs (sub_ne_zero.mpr hxk)
        exact_mod_cast this
      calc
        R = 1 * R := (one_mul R).symm
        _ ≤ |(x k : ℝ) - (q k : ℝ)| * R := mul_le_mul_of_nonneg_right h1 hR.le
        _ = |(x k : ℝ) * R - (q k : ℝ) * R| := by rw [← sub_mul, abs_mul, abs_of_pos hR]
        _ ≤ distX := by
          simpa [distX, gridPoint_apply, gridPointInt_apply] using abs_apply_le_norm_lp
            (gridPoint R (0 : LpPoint d p) x - gridPointInt R (0 : LpPoint d p) q) k
    have hdist_hi : distX ≤ 2 * (d : ℝ) * ((2 ^ K : ℕ) : ℝ) * R := by
      rw [show 2 * (d : ℝ) * ((2 ^ K : ℕ) : ℝ) * R = (d : ℝ) * (2 * ((2 ^ K : ℕ) : ℝ) * R) by ring]
      refine norm_lp_le_mul_of_forall_abs_le fun k => ?_
      simp only [PiLp.sub_apply, gridPoint_apply, gridPointInt_apply, PiLp.zero_apply, zero_add]
      rw [← sub_mul, abs_mul, abs_of_pos hR]
      refine mul_le_mul_of_nonneg_right ?_ hR.le
      have hx_lt : x k < 2 ^ K := by simpa [root] using (hcont_root k).2
      have hqk := hq_box k
      rw [abs_le]
      have hxR : (x k : ℝ) ≤ ((2 ^ K : ℕ) : ℝ) := by exact_mod_cast hx_lt.le
      have hx0 : (0 : ℝ) ≤ (x k : ℝ) := Nat.cast_nonneg _
      have hq1 : -((2 ^ K : ℕ) : ℝ) ≤ (q k : ℝ) := by exact_mod_cast hqk.1
      have hq2 : (q k : ℝ) ≤ 2 * ((2 ^ K : ℕ) : ℝ) := by exact_mod_cast hqk.2
      constructor <;> linarith
    have he_lo_real : Real.log R / Real.log (1 + ε) - 1 ≤ (e : ℝ) := by
      have h1 : R ≤ (1 + ε) ^ (e + 1) := by
        have hstep : (1 + ε) ^ (e + 1) = (1 + ε) ^ e * (1 + ε) := zpow_add_one₀ hbase.ne' e
        rw [hstep]
        exact hdist_lo.trans ((div_le_iff₀ hbase).mp happrox.1)
      have h2 := (Real.log_le_log_iff hR (zpow_pos hbase (e + 1))).mpr h1
      rw [Real.log_zpow] at h2
      have h3 := (div_le_iff₀ hlog_pos).mpr h2
      push_cast at h3; linarith
    have he_hi_real :
        (e : ℝ) ≤ Real.log (2 * (d : ℝ) * ((2 ^ K : ℕ) : ℝ) * R) / Real.log (1 + ε) + 1 := by
      have h1 : (1 + ε) ^ (e - 1) ≤ 2 * (d : ℝ) * ((2 ^ K : ℕ) : ℝ) * R := by
        have hstep : (1 + ε) ^ e = (1 + ε) * (1 + ε) ^ (e - 1) := by
          rw [mul_comm, ← zpow_add_one₀ hbase.ne', sub_add_cancel]
        rw [hstep] at happrox
        exact (le_of_mul_le_mul_left happrox.2 hbase).trans hdist_hi
      have h2 := (Real.log_le_log_iff (zpow_pos hbase (e - 1)) (by positivity)).mpr h1
      rw [Real.log_zpow] at h2
      have h3 := (le_div_iff₀ hlog_pos).mpr h2
      rw [Int.cast_sub, Int.cast_one] at h3
      linarith
    constructor
    · have hf : (⌊Real.log R / Real.log (1 + ε)⌋ : ℝ) ≤ Real.log R / Real.log (1 + ε) :=
        Int.floor_le _
      have : (eLo : ℝ) ≤ (e : ℝ) := by
        dsimp [eLo]
        rw [Int.cast_sub, Int.cast_one]
        linarith
      exact_mod_cast this
    · have hc : Real.log (2 * (d : ℝ) * ((2 ^ K : ℕ) : ℝ) * R) / Real.log (1 + ε) ≤
          (⌈Real.log (2 * (d : ℝ) * ((2 ^ K : ℕ) : ℝ) * R) / Real.log (1 + ε)⌉ : ℝ) :=
        Int.le_ceil _
      have : (e : ℝ) ≤ (eHi : ℝ) := by
        dsimp [eHi]
        rw [Int.cast_add, Int.cast_one]
        linarith
      exact_mod_cast this
  have hroot_le : (P.filter fun cw => cw.1 = root).length ≤ 1 := by
    dsimp only [P]
    rcases root with ⟨ℓ, coord⟩
    cases ℓ with
    | zero =>
      rw [dfsPartition_zero]; simp
    | succ ℓ' =>
      rw [dfsPartition_succ]
      cases hsh : cellShell p R ε q ⟨ℓ' + 1, coord⟩ with
      | some _ => simp
      | none =>
        have h0 : ∀ cw ∈ (List.finRange (2 ^ d)).flatMap
            (fun idx => dfsPartition p R ε q ((DyadicCell.mk (ℓ' + 1) coord).child idx)),
            cw.1 ≠ DyadicCell.mk (ℓ' + 1) coord := by
          intro cw hcw heq
          have hlvl_lt : ∀ (c : DyadicCell d) (cw' : DyadicCell d × Option ℤ),
              cw' ∈ dfsPartition p R ε q c → cw'.1.level ≤ c.level := by
            intro c
            rcases c with ⟨m, crd⟩
            induction m generalizing crd with
            | zero =>
              intro cw' h'
              rw [dfsPartition_zero] at h'
              have := List.mem_singleton.mp h'
              rw [this]
            | succ m' ihm =>
              intro cw' h'
              rw [dfsPartition_succ] at h'
              cases hsh' : cellShell p R ε q ⟨m' + 1, crd⟩ with
              | some _ =>
                rw [hsh'] at h'
                have := List.mem_singleton.mp h'
                rw [this]
              | none =>
                rw [hsh'] at h'
                rcases List.mem_flatMap.mp h' with ⟨idx, _, hch⟩
                exact (ihm _ cw' hch).trans (by simp)
          rcases List.mem_flatMap.mp hcw with ⟨idx, _, hch⟩
          have hle := hlvl_lt _ cw hch
          rw [heq] at hle
          simp only [DyadicCell.child_level, Nat.add_sub_cancel] at hle
          omega
        rw [List.filter_eq_nil_iff.mpr fun cw hcw => by simp [h0 cw hcw]]
        simp
  have hdecomp : P.length ≤
      (P.filter fun cw => cw.1 = root).length +
      (P.filter fun cw => cw.2 = none).length +
      ∑ e ∈ Finset.Icc eLo eHi, (P.filter fun cw => cw.2 = some e ∧ cw.1 ≠ root).length := by
    have hstep : ∀ (K : List (DyadicCell d × Option ℤ)),
        (∀ cw ∈ K, ∀ e : ℤ, cw.2 = some e → cw.1 ≠ root → e ∈ Finset.Icc eLo eHi) →
        K.length ≤
          (K.filter fun cw => cw.1 = root).length +
          (K.filter fun cw => cw.2 = none).length +
          ∑ e ∈ Finset.Icc eLo eHi, (K.filter fun cw => cw.2 = some e ∧ cw.1 ≠ root).length := by
      intro K hK
      induction K with
      | nil => simp
      | cons cw t ih =>
        have iht := ih fun x hx => hK x (List.mem_cons_of_mem _ hx)
        simp only [List.length_cons, List.filter_cons, apply_ite List.length]
        by_cases h1 : cw.1 = root
        · simp only [decide_eq_true h1, ↓reduceIte]
          have h3 : ∑ e ∈ Finset.Icc eLo eHi,
              (t.filter fun x => x.2 = some e ∧ x.1 ≠ root).length ≤
              ∑ e ∈ Finset.Icc eLo eHi,
              (if decide (cw.2 = some e ∧ cw.1 ≠ root) then
                (t.filter fun x => x.2 = some e ∧ x.1 ≠ root).length + 1
              else (t.filter fun x => x.2 = some e ∧ x.1 ≠ root).length) :=
            Finset.sum_le_sum fun e _ => by split_ifs <;> omega
          have h2 : (t.filter fun x => x.2 = none).length ≤
              (if decide (cw.2 = none) then (t.filter fun x => x.2 = none).length + 1
              else (t.filter fun x => x.2 = none).length) := by split_ifs <;> omega
          omega
        · rcases h2 : cw.2 with _ | e₀
          · simp only [decide_eq_false h1, Bool.false_eq_true, ↓reduceIte, decide_true]
            have h3 : ∑ e ∈ Finset.Icc eLo eHi,
                (t.filter fun x => x.2 = some e ∧ x.1 ≠ root).length ≤
                ∑ e ∈ Finset.Icc eLo eHi,
                (if decide (none = some e ∧ cw.1 ≠ root) then
                  (t.filter fun x => x.2 = some e ∧ x.1 ≠ root).length + 1
                else (t.filter fun x => x.2 = some e ∧ x.1 ≠ root).length) :=
              Finset.sum_le_sum fun e _ => by split_ifs <;> omega
            omega
          · have he₀_mem : e₀ ∈ Finset.Icc eLo eHi := hK cw (List.mem_cons_self ..) e₀ h2 h1
            have hsum_inc :
                (∑ e ∈ Finset.Icc eLo eHi,
                  (t.filter fun x => x.2 = some e ∧ x.1 ≠ root).length) + 1 ≤
                ∑ e ∈ Finset.Icc eLo eHi,
                  (if decide (some e₀ = some e ∧ cw.1 ≠ root) then
                    (t.filter fun x => x.2 = some e ∧ x.1 ≠ root).length + 1
                  else (t.filter fun x => x.2 = some e ∧ x.1 ≠ root).length) := by
              have hsplit : ∀ e ∈ Finset.Icc eLo eHi,
                  (if decide (some e₀ = some e ∧ cw.1 ≠ root) then
                    (t.filter fun x => x.2 = some e ∧ x.1 ≠ root).length + 1
                  else (t.filter fun x => x.2 = some e ∧ x.1 ≠ root).length) =
                  (t.filter fun x => x.2 = some e ∧ x.1 ≠ root).length +
                    if e = e₀ then 1 else 0 := fun e _ => by
                by_cases hee : e = e₀
                · subst hee; simp [h1]
                · simp [show e₀ ≠ e from Ne.symm hee, hee]
              rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq']
              simp [he₀_mem]
            simp only [decide_eq_false h1, Bool.false_eq_true, ↓reduceIte, reduceCtorEq,
              decide_false]
            omega
    exact hstep P fun cw hcw e he hne => Finset.mem_Icc.mpr (he_bounds cw hcw e he hne)
  have hicc_card : ((Finset.Icc eLo eHi).card : ℝ) ≤
      2 / ε * Real.log (2 * (d : ℝ) * ((2 ^ K : ℕ) : ℝ)) + 5 := by
    have hratio_ge : 1 ≤ 2 * (d : ℝ) * ((2 ^ K : ℕ) : ℝ) := by
      have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      have h2K : (1 : ℝ) ≤ ((2 ^ K : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_two_pow
      nlinarith
    have hlog_nn : 0 ≤ Real.log (2 * (d : ℝ) * ((2 ^ K : ℕ) : ℝ)) := Real.log_nonneg hratio_ge
    by_cases hle : eLo ≤ eHi
    · rw [Int.card_Icc]
      have hnn : 0 ≤ eHi + 1 - eLo := by omega
      have hcast : (((eHi + 1 - eLo).toNat : ℕ) : ℝ) = (eHi : ℝ) + 1 - (eLo : ℝ) := by
        have : ((eHi + 1 - eLo).toNat : ℤ) = eHi + 1 - eLo := Int.toNat_of_nonneg hnn
        exact_mod_cast this
      rw [hcast]
      have hlo_gt : Real.log R / Real.log (1 + ε) - 1 < (⌊Real.log R / Real.log (1 + ε)⌋ : ℝ) :=
        Int.sub_one_lt_floor _
      have hhi_lt :
          (⌈Real.log (2 * (d : ℝ) * ((2 ^ K : ℕ) : ℝ) * R) / Real.log (1 + ε)⌉ : ℝ) <
          Real.log (2 * (d : ℝ) * ((2 ^ K : ℕ) : ℝ) * R) / Real.log (1 + ε) + 1 :=
        Int.ceil_lt_add_one _
      have hlog_mul : Real.log (2 * (d : ℝ) * ((2 ^ K : ℕ) : ℝ) * R) =
          Real.log (2 * (d : ℝ) * ((2 ^ K : ℕ) : ℝ)) + Real.log R :=
        Real.log_mul (by positivity) hR.ne'
      have hdiff_eq : Real.log (2 * (d : ℝ) * ((2 ^ K : ℕ) : ℝ) * R) / Real.log (1 + ε) -
          Real.log R / Real.log (1 + ε) =
          Real.log (2 * (d : ℝ) * ((2 ^ K : ℕ) : ℝ)) / Real.log (1 + ε) := by
        rw [hlog_mul, add_div, add_sub_cancel_right]
      have hdiv_le : Real.log (2 * (d : ℝ) * ((2 ^ K : ℕ) : ℝ)) / Real.log (1 + ε) ≤
          2 / ε * Real.log (2 * (d : ℝ) * ((2 ^ K : ℕ) : ℝ)) := by
        have hhalf := half_mul_le_log_one_add hε hε1
        have hstep := div_le_div_of_nonneg_left hlog_nn (by positivity : 0 < ε / 2) hhalf
        have hrew : Real.log (2 * (d : ℝ) * ((2 ^ K : ℕ) : ℝ)) / (ε / 2) =
            2 / ε * Real.log (2 * (d : ℝ) * ((2 ^ K : ℕ) : ℝ)) := by
          field_simp [hε.ne']
        linarith
      dsimp only [eHi, eLo]
      rw [Int.cast_add, Int.cast_sub, Int.cast_one]
      linarith
    · rw [Finset.Icc_eq_empty hle, Finset.card_empty, Nat.cast_zero]
      positivity
  have hnone_le := card_none_cells_le_one (p := p) hR hε q root
  have hcast_decomp : (P.length : ℝ) ≤ 2 +
      ∑ e ∈ Finset.Icc eLo eHi,
        ((P.filter fun cw => cw.2 = some e ∧ cw.1 ≠ root).length : ℝ) := by
    have h1 : (P.length : ℝ) ≤ ((P.filter fun cw => cw.1 = root).length : ℝ) +
        ((P.filter fun cw => cw.2 = none).length : ℝ) +
        ∑ e ∈ Finset.Icc eLo eHi,
          ((P.filter fun cw => cw.2 = some e ∧ cw.1 ≠ root).length : ℝ) := by
      have := Nat.cast_le (α := ℝ).mpr hdecomp
      simpa only [Nat.cast_add, Nat.cast_sum] using this
    have hr1 : ((P.filter fun cw => cw.1 = root).length : ℝ) ≤ 1 := by exact_mod_cast hroot_le
    have hn1 : ((P.filter fun cw => cw.2 = none).length : ℝ) ≤ 1 := by exact_mod_cast hnone_le
    linarith
  have hshell_bound : ∀ e : ℤ,
      ((P.filter fun cw => cw.2 = some e ∧ cw.1 ≠ root).length : ℝ) ≤
        shellCountConst d / ε ^ (d - 1) :=
    fun e => card_shell_cells_le hd (p := p) hR hε hε1 q root e
  calc
    (P.length : ℝ) ≤ 2 + ∑ e ∈ Finset.Icc eLo eHi,
        ((P.filter fun cw => cw.2 = some e ∧ cw.1 ≠ root).length : ℝ) := hcast_decomp
    _ ≤ 2 + ∑ _e ∈ Finset.Icc eLo eHi, (shellCountConst d / ε ^ (d - 1)) := by
      gcongr with e _
      exact hshell_bound e
    _ = 2 + ((Finset.Icc eLo eHi).card : ℝ) * (shellCountConst d / ε ^ (d - 1)) := by
      rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 2 + (2 / ε * Real.log (2 * (d : ℝ) * ((2 ^ K : ℕ) : ℝ)) + 5) *
        (shellCountConst d / ε ^ (d - 1)) := by
      gcongr
      unfold shellCountConst
      positivity

/-- **Lemma `lem:explicit_updates` (`main.tex:434-447`)**:
`dfsUpdatesTimed` computes the sorted z-order update sequence in time
`≤ 2 * (dfsPartition).length`, i.e., `O_d((1 / ε^d) log (2^K))`. -/
theorem dfsUpdatesTimed_time_le {d : ℕ} (hd : 0 < d) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {R ε : ℝ} (hR : 0 < R) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (K : ℕ) (q : Fin d → ℤ)
    (hq_box : ∀ k : Fin d, -(2 ^ K : ℤ) ≤ q k ∧ q k ≤ 2 * (2 ^ K : ℤ)) :
    ((dfsUpdatesTimed p R ε q ⟨K, fun _ => 0⟩).time : ℝ) ≤
      2 * (2 + (2 / ε * Real.log (2 * (d : ℝ) * ((2 ^ K : ℕ) : ℝ)) + 5) *
        (shellCountConst d / ε ^ (d - 1))) := by
  have hnodes : ((dfsUpdatesTimed p R ε q ⟨K, fun _ => 0⟩).time : ℝ) ≤
      2 * ((dfsPartition p R ε q ⟨K, fun _ => 0⟩).length : ℝ) := by
    have h := dfsNodes_le_two_mul_length hd p R ε q ⟨K, fun _ => 0⟩
    rw [dfsUpdatesTimed_time]
    exact_mod_cast (show dfsNodes p R ε q ⟨K, fun _ => 0⟩ ≤
      2 * (dfsPartition p R ε q ⟨K, fun _ => 0⟩).length by omega)
  exact hnodes.trans (mul_le_mul_of_nonneg_left
    (dfsPartition_length_le hd hR hε hε1 K q hq_box) (by norm_num))

end Papers.arxiv_2203_07898
