/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Toru Kan, Rolando Magnanini, Michiaki
   Onodera, "The interior Backus problem: Local resolution in Hölder spaces", arXiv:2212.00413,
   https://arxiv.org/abs/2212.00413, DOI: https://doi.org/10.1016/j.jde.2023.10.050. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_00413.EquatorialDivision
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Uniform Norms, Hölder Seminorms, and Interior-to-Boundary Extension

This module defines the uniform supremum norm `supNormOn`, the Hölder seminorm `holderSeminormOn`,
and the $C^\alpha$ norm `holderNormOn` on subsets of metric spaces, proves Banach-algebra product
inequalities (`holderNormOn_mul_le` with sharp constant $1$), and constructs the canonical
continuous extension `closedBallExt` from `Metric.ball 0 1` to `Metric.closedBall 0 1`.

## Main declarations

* `Papers.arxiv_2212_00413.supNormOn`, `Papers.arxiv_2212_00413.holderSeminormOn`,
  `Papers.arxiv_2212_00413.holderNormOn`.
* `Papers.arxiv_2212_00413.holderSeminormOn_mul_le`,
  `Papers.arxiv_2212_00413.holderNormOn_mul_le`.
* `Papers.arxiv_2212_00413.closedBallExt`,
  `Papers.arxiv_2212_00413.eqOn_closedBallExt_of_continuousOn`,
  `Papers.arxiv_2212_00413.holderOnWith_closedBallExt_of_ball`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2212.00413`) Sections 1, 3, and 4
definitions of $|\cdot|_{0,\overline{B}}$, $[\cdot]_{\alpha,\overline{B}}$, and
$|\cdot|_{\alpha,\overline{B}}$ together with continuous boundary extension from $B$ to
$\overline{B}$.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2212_00413

open Filter Metric Set Topology
open scoped NNReal

/-! ### Uniform Norm and Hölder Seminorms on Sets -/

/-- Uniform supremum norm $|u|_{0,s} = \sup_{x \in s} |u(x)|$ on a set $s$. -/
def supNormOn {E : Type*} (s : Set E) (u : E → ℝ) : ℝ :=
  sSup ((fun x ↦ |u x|) '' s)

/-- Hölder seminorm $[u]_{\alpha,s} = \sup_{x,y \in s,\, x \neq y} |u(x) - u(y)| / d(x,y)^\alpha$.
-/
def holderSeminormOn {E : Type*} [PseudoMetricSpace E] (α : ℝ) (s : Set E) (u : E → ℝ) : ℝ :=
  sSup {q : ℝ | ∃ x ∈ s, ∃ y ∈ s, x ≠ y ∧ q = |u x - u y| / dist x y ^ α}

/-- $C^\alpha$ Hölder norm $|u|_{\alpha,s} = |u|_{0,s} + [u]_{\alpha,s}$. -/
def holderNormOn {E : Type*} [PseudoMetricSpace E] (α : ℝ) (s : Set E) (u : E → ℝ) : ℝ :=
  supNormOn s u + holderSeminormOn α s u

theorem supNormOn_def {E : Type*} (s : Set E) (u : E → ℝ) :
    supNormOn s u = sSup ((fun x ↦ |u x|) '' s) := by rfl

theorem holderSeminormOn_def {E : Type*} [PseudoMetricSpace E] (α : ℝ) (s : Set E) (u : E → ℝ) :
    holderSeminormOn α s u =
      sSup {q : ℝ | ∃ x ∈ s, ∃ y ∈ s, x ≠ y ∧ q = |u x - u y| / dist x y ^ α} := by rfl

theorem holderNormOn_def {E : Type*} [PseudoMetricSpace E] (α : ℝ) (s : Set E) (u : E → ℝ) :
    holderNormOn α s u = supNormOn s u + holderSeminormOn α s u := by rfl

theorem bddAbove_abs_image_of_continuousOn {E : Type*} [TopologicalSpace E] {s : Set E}
    (hs : IsCompact s) {u : E → ℝ} (hu : ContinuousOn u s) :
    BddAbove ((fun x ↦ |u x|) '' s) :=
  (hs.image_of_continuousOn hu.abs).bddAbove

theorem supNormOn_nonneg {E : Type*} (s : Set E) (u : E → ℝ) : 0 ≤ supNormOn s u :=
  Real.sSup_nonneg fun _ ⟨_, _, h⟩ ↦ h ▸ abs_nonneg _

theorem holderSeminormOn_nonneg {E : Type*} [PseudoMetricSpace E] (α : ℝ) (s : Set E)
    (u : E → ℝ) : 0 ≤ holderSeminormOn α s u :=
  Real.sSup_nonneg fun _ ⟨_, _, _, _, _, hq⟩ ↦
    hq ▸ div_nonneg (abs_nonneg _) (Real.rpow_nonneg dist_nonneg α)

theorem holderNormOn_nonneg {E : Type*} [PseudoMetricSpace E] (α : ℝ) (s : Set E) (u : E → ℝ) :
    0 ≤ holderNormOn α s u :=
  add_nonneg (supNormOn_nonneg s u) (holderSeminormOn_nonneg α s u)

theorem abs_le_supNormOn {E : Type*} {s : Set E} {u : E → ℝ}
    (hbdd : BddAbove ((fun x ↦ |u x|) '' s)) {x : E} (hx : x ∈ s) :
    |u x| ≤ supNormOn s u :=
  le_csSup hbdd ⟨x, hx, rfl⟩

theorem supNormOn_le_of_forall {E : Type*} {s : Set E} {u : E → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ x ∈ s, |u x| ≤ M) : supNormOn s u ≤ M := by
  rw [supNormOn_def]
  rcases s.eq_empty_or_nonempty with rfl | hne
  · simpa using hM
  · refine csSup_le (hne.image _) ?_
    rintro _ ⟨x, hx, rfl⟩
    exact h x hx

@[simp]
theorem supNormOn_zero {E : Type*} (s : Set E) : supNormOn s (fun _ ↦ (0 : ℝ)) = 0 :=
  le_antisymm (supNormOn_le_of_forall le_rfl fun _ _ ↦ by simp) (supNormOn_nonneg _ _)

@[simp]
theorem supNormOn_neg {E : Type*} (s : Set E) (u : E → ℝ) :
    supNormOn s (fun x ↦ -u x) = supNormOn s u := by
  simp [supNormOn_def]

theorem supNormOn_const {E : Type*} {s : Set E} (hs : s.Nonempty) (c : ℝ) :
    supNormOn s (fun _ ↦ c) = |c| := by
  rw [supNormOn_def, hs.image_const, csSup_singleton]

theorem supNormOn_smul {E : Type*} (s : Set E) (c : ℝ) (u : E → ℝ) :
    supNormOn s (fun x ↦ c * u x) = |c| * supNormOn s u := by
  by_cases hbdd : BddAbove ((fun x ↦ |u x|) '' s)
  · rcases s.eq_empty_or_nonempty with rfl | hne
    · simp [supNormOn_def]
    · refine le_antisymm ?_ ?_
      · refine supNormOn_le_of_forall (mul_nonneg (abs_nonneg c) (supNormOn_nonneg s u))
          fun x hx ↦ ?_
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (abs_le_supNormOn hbdd hx) (abs_nonneg c)
      · rcases eq_or_ne c 0 with rfl | hc
        · simp
        · have hpos : 0 < |c| := abs_pos.mpr hc
          have hbdd_c : BddAbove ((fun x ↦ |c * u x|) '' s) := by
            obtain ⟨B, hB⟩ := hbdd
            refine ⟨|c| * max B 0, ?_⟩
            rintro _ ⟨x, hx, rfl⟩
            dsimp only
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_left
              ((hB ⟨x, hx, rfl⟩).trans (le_max_left B 0)) (abs_nonneg c)
          rw [← le_div_iff₀' hpos]
          refine supNormOn_le_of_forall (div_nonneg (supNormOn_nonneg _ _) hpos.le) fun x hx ↦ ?_
          rw [le_div_iff₀' hpos, ← abs_mul]
          exact abs_le_supNormOn hbdd_c hx
  · rcases eq_or_ne c 0 with rfl | hc
    · simp
    · have hnb : ¬BddAbove ((fun x ↦ |c * u x|) '' s) := fun ⟨B, hB⟩ ↦ hbdd
        ⟨B / |c|, by
          rintro _ ⟨x, hx, rfl⟩
          dsimp only
          rw [le_div_iff₀' (abs_pos.mpr hc), ← abs_mul]
          exact hB ⟨x, hx, rfl⟩⟩
      rw [supNormOn_def, supNormOn_def, Real.sSup_of_not_bddAbove hnb,
        Real.sSup_of_not_bddAbove hbdd, mul_zero]

theorem supNormOn_add_le {E : Type*} {s : Set E} {u v : E → ℝ}
    (hu : BddAbove ((fun x ↦ |u x|) '' s)) (hv : BddAbove ((fun x ↦ |v x|) '' s)) :
    supNormOn s (fun x ↦ u x + v x) ≤ supNormOn s u + supNormOn s v :=
  supNormOn_le_of_forall (add_nonneg (supNormOn_nonneg s u) (supNormOn_nonneg s v)) fun x hx ↦
    (abs_add_le (u x) (v x)).trans (add_le_add (abs_le_supNormOn hu hx) (abs_le_supNormOn hv hx))

theorem supNormOn_sub_le {E : Type*} {s : Set E} {u v : E → ℝ}
    (hu : BddAbove ((fun x ↦ |u x|) '' s)) (hv : BddAbove ((fun x ↦ |v x|) '' s)) :
    supNormOn s (fun x ↦ u x - v x) ≤ supNormOn s u + supNormOn s v := by
  have hv_neg : BddAbove ((fun x ↦ |-v x|) '' s) := by simpa only [abs_neg] using hv
  have h := supNormOn_add_le hu hv_neg
  simpa only [sub_eq_add_neg, supNormOn_neg] using h

theorem supNormOn_mul_le {E : Type*} {s : Set E} {u v : E → ℝ}
    (hu : BddAbove ((fun x ↦ |u x|) '' s)) (hv : BddAbove ((fun x ↦ |v x|) '' s)) :
    supNormOn s (fun x ↦ u x * v x) ≤ supNormOn s u * supNormOn s v :=
  supNormOn_le_of_forall (mul_nonneg (supNormOn_nonneg s u) (supNormOn_nonneg s v)) fun x hx ↦ by
    rw [abs_mul]
    exact mul_le_mul (abs_le_supNormOn hu hx) (abs_le_supNormOn hv hx)
      (abs_nonneg _) (supNormOn_nonneg s u)

theorem supNormOn_mono_set {E : Type*} {s t : Set E} (hst : s ⊆ t) {u : E → ℝ}
    (ht : BddAbove ((fun x ↦ |u x|) '' t)) :
    supNormOn s u ≤ supNormOn t u :=
  supNormOn_le_of_forall (supNormOn_nonneg t u) fun _ hx ↦ abs_le_supNormOn ht (hst hx)

theorem holderSeminormOn_le_of_forall {E : Type*} [PseudoMetricSpace E] {α : ℝ} {s : Set E}
    {u : E → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → |u x - u y| / dist x y ^ α ≤ M) :
    holderSeminormOn α s u ≤ M := by
  rw [holderSeminormOn_def]
  set Q := {q : ℝ | ∃ x ∈ s, ∃ y ∈ s, x ≠ y ∧ q = |u x - u y| / dist x y ^ α}
  rcases Q.eq_empty_or_nonempty with hQ | hQ
  · simpa [hQ] using hM
  · exact csSup_le hQ fun _ ⟨x, hx, y, hy, hxy, hq⟩ ↦ hq ▸ h x hx y hy hxy

theorem bddAbove_holderQuotient_of_holderOnWith {E : Type*} [MetricSpace E] {α : ℝ≥0}
    {K : ℝ≥0} {s : Set E} {u : E → ℝ} (hH : HolderOnWith K α u s) :
    BddAbove {q : ℝ | ∃ x ∈ s, ∃ y ∈ s, x ≠ y ∧ q = |u x - u y| / dist x y ^ (α : ℝ)} := by
  refine ⟨K, fun _ ⟨x, hx, y, hy, hxy, hq⟩ ↦ ?_⟩
  rw [hq, div_le_iff₀ (Real.rpow_pos_of_pos (dist_pos.mpr hxy) (α : ℝ)), ← Real.dist_eq]
  exact hH.dist_le hx hy

theorem holderSeminormOn_le_of_holderOnWith {E : Type*} [MetricSpace E] {α : ℝ≥0} {K : ℝ≥0}
    {s : Set E} {u : E → ℝ} (hH : HolderOnWith K α u s) :
    holderSeminormOn (α : ℝ) s u ≤ K :=
  holderSeminormOn_le_of_forall K.coe_nonneg fun x hx y hy hxy ↦ by
    rw [div_le_iff₀ (Real.rpow_pos_of_pos (dist_pos.mpr hxy) (α : ℝ)), ← Real.dist_eq]
    exact hH.dist_le hx hy

theorem abs_sub_le_holderSeminormOn {E : Type*} [MetricSpace E] {α : ℝ≥0} (hα : 0 < (α : ℝ))
    {s : Set E} {u : E → ℝ} (hH : ∃ K : ℝ≥0, HolderOnWith K α u s)
    {x y : E} (hx : x ∈ s) (hy : y ∈ s) :
    |u x - u y| ≤ holderSeminormOn (α : ℝ) s u * dist x y ^ (α : ℝ) := by
  by_cases hxy : x = y
  · subst hxy; simp [Real.zero_rpow hα.ne']
  · obtain ⟨K, hHK⟩ := hH
    have hpos : 0 < dist x y ^ (α : ℝ) := Real.rpow_pos_of_pos (dist_pos.mpr hxy) (α : ℝ)
    rw [← div_le_iff₀ hpos]
    exact le_csSup (bddAbove_holderQuotient_of_holderOnWith hHK) ⟨x, hx, y, hy, hxy, rfl⟩

theorem holderOnWith_of_forall_abs_sub_le {E : Type*} [PseudoMetricSpace E] {α : ℝ≥0}
    {s : Set E} {u : E → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ x ∈ s, ∀ y ∈ s, |u x - u y| ≤ C * dist x y ^ (α : ℝ)) :
    HolderOnWith C.toNNReal α u s := by
  intro x hx y hy
  rw [edist_dist, edist_dist]
  have hd : dist (u x) (u y) ≤ C * dist x y ^ (α : ℝ) := by
    rw [Real.dist_eq]; exact h x hx y hy
  calc ENNReal.ofReal (dist (u x) (u y))
      ≤ ENNReal.ofReal (C * dist x y ^ (α : ℝ)) := ENNReal.ofReal_le_ofReal hd
    _ = (C.toNNReal : ENNReal) * ENNReal.ofReal (dist x y) ^ (α : ℝ) := by
        rw [ENNReal.ofReal_mul hC, ← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal C hC,
          ENNReal.ofReal_rpow_of_nonneg dist_nonneg α.coe_nonneg]

theorem holderOnWith_holderSeminormOn {E : Type*} [MetricSpace E] {α : ℝ≥0} (hα : 0 < (α : ℝ))
    {s : Set E} {u : E → ℝ} (hH : ∃ K : ℝ≥0, HolderOnWith K α u s) :
    HolderOnWith (holderSeminormOn (α : ℝ) s u).toNNReal α u s :=
  holderOnWith_of_forall_abs_sub_le (holderSeminormOn_nonneg _ _ _) fun _ hx _ hy ↦
    abs_sub_le_holderSeminormOn hα hH hx hy

@[simp]
theorem holderSeminormOn_const {E : Type*} [PseudoMetricSpace E] (α : ℝ) (s : Set E) (c : ℝ) :
    holderSeminormOn α s (fun _ ↦ c) = 0 :=
  le_antisymm (holderSeminormOn_le_of_forall le_rfl fun _ _ _ _ _ ↦ by simp)
    (holderSeminormOn_nonneg _ _ _)

@[simp]
theorem holderSeminormOn_neg {E : Type*} [PseudoMetricSpace E] (α : ℝ) (s : Set E) (u : E → ℝ) :
    holderSeminormOn α s (fun x ↦ -u x) = holderSeminormOn α s u := by
  rw [holderSeminormOn_def, holderSeminormOn_def]
  congr 1; ext q
  refine ⟨fun ⟨x, hx, y, hy, hxy, hq⟩ ↦ ⟨y, hy, x, hx, hxy.symm, ?_⟩,
    fun ⟨x, hx, y, hy, hxy, hq⟩ ↦ ⟨y, hy, x, hx, hxy.symm, ?_⟩⟩
  · rw [hq, show -u x - -u y = u y - u x by ring, dist_comm]
  · rw [hq, show -u y - -u x = u x - u y by ring, dist_comm]

theorem holderSeminormOn_smul {E : Type*} [MetricSpace E] {α : ℝ≥0} (hα : 0 < (α : ℝ))
    {s : Set E} (c : ℝ) {u : E → ℝ} (hH : ∃ K : ℝ≥0, HolderOnWith K α u s) :
    holderSeminormOn (α : ℝ) s (fun x ↦ c * u x) = |c| * holderSeminormOn (α : ℝ) s u := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  · refine le_antisymm ?_ ?_
    · refine holderSeminormOn_le_of_forall
        (mul_nonneg (abs_nonneg c) (holderSeminormOn_nonneg _ _ _)) fun x hx y hy hxy ↦ ?_
      have hpos : 0 < dist x y ^ (α : ℝ) := Real.rpow_pos_of_pos (dist_pos.mpr hxy) _
      rw [div_le_iff₀ hpos, ← mul_sub, abs_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left (abs_sub_le_holderSeminormOn hα hH hx hy) (abs_nonneg c)
    · obtain ⟨K, hHK⟩ := hH
      have hHc : ∃ K' : ℝ≥0, HolderOnWith K' α (fun x ↦ c * u x) s :=
        ⟨(|c| * K).toNNReal,
          holderOnWith_of_forall_abs_sub_le (mul_nonneg (abs_nonneg c) K.coe_nonneg)
            fun x hx y hy ↦ by
              rw [← mul_sub, abs_mul, mul_assoc]
              exact mul_le_mul_of_nonneg_left (by simpa [Real.dist_eq] using hHK.dist_le hx hy)
                (abs_nonneg c)⟩
      have hpos_c : 0 < |c| := abs_pos.mpr hc
      rw [← le_div_iff₀' hpos_c]
      refine holderSeminormOn_le_of_forall
        (div_nonneg (holderSeminormOn_nonneg _ _ _) hpos_c.le) fun x hx y hy hxy ↦ ?_
      have hpos : 0 < dist x y ^ (α : ℝ) := Real.rpow_pos_of_pos (dist_pos.mpr hxy) _
      rw [div_le_iff₀ hpos, div_mul_eq_mul_div, le_div_iff₀' hpos_c, ← abs_mul, mul_sub]
      exact abs_sub_le_holderSeminormOn hα hHc hx hy

theorem holderSeminormOn_add_le {E : Type*} [MetricSpace E] {α : ℝ≥0} (hα : 0 < (α : ℝ))
    {s : Set E} {u v : E → ℝ} (hu : ∃ K : ℝ≥0, HolderOnWith K α u s)
    (hv : ∃ K : ℝ≥0, HolderOnWith K α v s) :
    holderSeminormOn (α : ℝ) s (fun x ↦ u x + v x) ≤
      holderSeminormOn (α : ℝ) s u + holderSeminormOn (α : ℝ) s v :=
  holderSeminormOn_le_of_forall
    (add_nonneg (holderSeminormOn_nonneg _ _ _) (holderSeminormOn_nonneg _ _ _))
    fun x hx y hy hxy ↦ by
      have hpos : 0 < dist x y ^ (α : ℝ) := Real.rpow_pos_of_pos (dist_pos.mpr hxy) _
      rw [div_le_iff₀ hpos, add_mul,
        show u x + v x - (u y + v y) = (u x - u y) + (v x - v y) by ring]
      exact (abs_add_le _ _).trans (add_le_add
        (abs_sub_le_holderSeminormOn hα hu hx hy)
        (abs_sub_le_holderSeminormOn hα hv hx hy))

theorem holderSeminormOn_sub_le {E : Type*} [MetricSpace E] {α : ℝ≥0} (hα : 0 < (α : ℝ))
    {s : Set E} {u v : E → ℝ} (hu : ∃ K : ℝ≥0, HolderOnWith K α u s)
    (hv : ∃ K : ℝ≥0, HolderOnWith K α v s) :
    holderSeminormOn (α : ℝ) s (fun x ↦ u x - v x) ≤
      holderSeminormOn (α : ℝ) s u + holderSeminormOn (α : ℝ) s v := by
  obtain ⟨Kv, hKv⟩ := hv
  have hv_neg : ∃ K : ℝ≥0, HolderOnWith K α (fun x ↦ -v x) s :=
    ⟨(Kv : ℝ).toNNReal, holderOnWith_of_forall_abs_sub_le Kv.coe_nonneg fun x hx y hy ↦ by
      rw [show -v x - -v y = -(v x - v y) by ring, abs_neg, ← Real.dist_eq]
      exact hKv.dist_le hx hy⟩
  simpa [sub_eq_add_neg] using holderSeminormOn_add_le hα hu hv_neg

theorem holderSeminormOn_mul_le {E : Type*} [MetricSpace E] {α : ℝ≥0} (hα : 0 < (α : ℝ))
    {s : Set E} {u v : E → ℝ}
    (hu_b : BddAbove ((fun x ↦ |u x|) '' s)) (hv_b : BddAbove ((fun x ↦ |v x|) '' s))
    (hu_h : ∃ K : ℝ≥0, HolderOnWith K α u s) (hv_h : ∃ K : ℝ≥0, HolderOnWith K α v s) :
    holderSeminormOn (α : ℝ) s (fun x ↦ u x * v x) ≤
      supNormOn s u * holderSeminormOn (α : ℝ) s v +
        holderSeminormOn (α : ℝ) s u * supNormOn s v := by
  refine holderSeminormOn_le_of_forall
    (add_nonneg (mul_nonneg (supNormOn_nonneg s u) (holderSeminormOn_nonneg _ _ _))
      (mul_nonneg (holderSeminormOn_nonneg _ _ _) (supNormOn_nonneg s v)))
    fun x hx y hy hxy ↦ ?_
  have hpos : 0 < dist x y ^ (α : ℝ) := Real.rpow_pos_of_pos (dist_pos.mpr hxy) _
  rw [div_le_iff₀ hpos, show u x * v x - u y * v y = u x * (v x - v y) + (u x - u y) * v y by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, add_mul, mul_assoc, mul_assoc]
  refine add_le_add ?_ ?_
  · exact mul_le_mul (abs_le_supNormOn hu_b hx) (abs_sub_le_holderSeminormOn hα hv_h hx hy)
      (abs_nonneg _) (supNormOn_nonneg s u)
  · rw [mul_comm (supNormOn s v), ← mul_assoc]
    exact mul_le_mul (abs_sub_le_holderSeminormOn hα hu_h hx hy) (abs_le_supNormOn hv_b hy)
      (abs_nonneg _) (mul_nonneg (holderSeminormOn_nonneg _ _ _) hpos.le)

/-- Banach algebra bound $|u v|_{\alpha,s} \le |u|_{\alpha,s} |v|_{\alpha,s}$ with constant $1$. -/
theorem holderNormOn_mul_le {E : Type*} [MetricSpace E] {α : ℝ≥0} (hα : 0 < (α : ℝ))
    {s : Set E} {u v : E → ℝ}
    (hu_b : BddAbove ((fun x ↦ |u x|) '' s)) (hv_b : BddAbove ((fun x ↦ |v x|) '' s))
    (hu_h : ∃ K : ℝ≥0, HolderOnWith K α u s) (hv_h : ∃ K : ℝ≥0, HolderOnWith K α v s) :
    holderNormOn (α : ℝ) s (fun x ↦ u x * v x) ≤
      holderNormOn (α : ℝ) s u * holderNormOn (α : ℝ) s v := by
  rw [holderNormOn_def, holderNormOn_def, holderNormOn_def]
  have h1 := supNormOn_mul_le hu_b hv_b
  have h2 := holderSeminormOn_mul_le hα hu_b hv_b hu_h hv_h
  have hnn : 0 ≤ holderSeminormOn (α : ℝ) s u * holderSeminormOn (α : ℝ) s v :=
    mul_nonneg (holderSeminormOn_nonneg _ _ _) (holderSeminormOn_nonneg _ _ _)
  linarith

/-! ### Canonical Extension from Open Unit Ball to Closed Unit Ball -/

/-- Canonical extension of an interior function `f : E → ℝ` from `ball 0 1` to `closedBall 0 1`
via `limUnder (𝓝[ball 0 1] x) f` outside `ball 0 1`. -/
def closedBallExt {E : Type*} [NormedAddCommGroup E] (f : E → ℝ) (x : E) : ℝ :=
  @ite ℝ (x ∈ Metric.ball 0 1) (Classical.propDecidable _) (f x) (limUnder (𝓝[Metric.ball 0 1] x) f)

theorem closedBallExt_of_mem_ball {E : Type*} [NormedAddCommGroup E]
    (f : E → ℝ) {x : E} (hx : x ∈ Metric.ball 0 1) :
    closedBallExt f x = f x := by
  classical
  simp [closedBallExt, hx]

theorem closedBallExt_of_notMem_ball {E : Type*} [NormedAddCommGroup E]
    (f : E → ℝ) {x : E} (hx : x ∉ Metric.ball 0 1) :
    closedBallExt f x = limUnder (𝓝[Metric.ball 0 1] x) f := by
  classical
  simp [closedBallExt, hx]

theorem eqOn_closedBallExt_of_continuousOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f F : E → ℝ} (hF : ContinuousOn F (Metric.closedBall 0 1))
    (heq : Set.EqOn F f (Metric.ball 0 1)) :
    Set.EqOn (closedBallExt f) F (Metric.closedBall 0 1) := by
  intro x hx
  by_cases hxb : x ∈ Metric.ball 0 1
  · rw [closedBallExt_of_mem_ball f hxb, heq hxb]
  · rw [closedBallExt_of_notMem_ball f hxb]
    have hx_cl : x ∈ closure (Metric.ball 0 1) := (closure_ball (0 : E) one_ne_zero).symm ▸ hx
    have : (𝓝[Metric.ball 0 1] x).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hx_cl
    have htF : Tendsto F (𝓝[Metric.ball 0 1] x) (𝓝 (F x)) :=
      (hF x hx).mono_left (nhdsWithin_mono x ball_subset_closedBall)
    have htf : Tendsto f (𝓝[Metric.ball 0 1] x) (𝓝 (F x)) :=
      htF.congr' (eventually_nhdsWithin_of_forall fun y hy ↦ heq hy)
    exact htf.limUnder_eq

theorem closedBallExt_eq_self_of_continuousOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} (hf : ContinuousOn f (Metric.closedBall 0 1))
    {x : E} (hx : x ∈ Metric.closedBall 0 1) :
    closedBallExt f x = f x :=
  eqOn_closedBallExt_of_continuousOn hf (Set.eqOn_refl f _) hx

/-- Any function `α`-Hölder on `ball 0 1` (`0 < α`) extends via `closedBallExt` to a continuous
`α`-Hölder function on `closedBall 0 1` with the same Hölder constant, uniform norm, and Hölder
seminorm. -/
theorem holderOnWith_closedBallExt_of_ball {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {α : ℝ≥0} (hα : 0 < (α : ℝ)) {K : ℝ≥0} {f : E → ℝ}
    (hf : HolderOnWith K α f (Metric.ball 0 1)) :
    ContinuousOn (closedBallExt f) (Metric.closedBall 0 1) ∧
      HolderOnWith K α (closedBallExt f) (Metric.closedBall 0 1) ∧
      supNormOn (Metric.closedBall 0 1) (closedBallExt f) = supNormOn (Metric.ball 0 1) f ∧
      holderSeminormOn (α : ℝ) (Metric.closedBall 0 1) (closedBallExt f) =
        holderSeminormOn (α : ℝ) (Metric.ball 0 1) f := by
  have htend : ∀ x ∈ Metric.closedBall (0 : E) 1,
      Tendsto f (𝓝[Metric.ball 0 1] x) (𝓝 (closedBallExt f x)) := by
    intro x hx
    by_cases hxb : x ∈ Metric.ball 0 1
    · rw [closedBallExt_of_mem_ball f hxb]
      exact hf.continuousOn hα x hxb
    · rw [closedBallExt_of_notMem_ball f hxb]
      have hx_cl : x ∈ closure (Metric.ball 0 1) := (closure_ball (0 : E) one_ne_zero).symm ▸ hx
      have hne : (𝓝[Metric.ball 0 1] x).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hx_cl
      have hcau : Cauchy (Filter.map f (𝓝[Metric.ball 0 1] x)) := by
        rw [Metric.cauchy_iff]
        refine ⟨hne.map _, fun ε hε ↦ ?_⟩
        by_cases hK0 : (K : ℝ) = 0
        · refine ⟨f '' (Metric.ball 0 1), Filter.image_mem_map self_mem_nhdsWithin, ?_⟩
          rintro _ ⟨y₁, hy₁, rfl⟩ _ ⟨y₂, hy₂, rfl⟩
          have hd := hf.dist_le hy₁ hy₂
          rw [hK0, zero_mul] at hd
          exact lt_of_le_of_lt hd hε
        · have hKpos : 0 < (K : ℝ) := lt_of_le_of_ne K.coe_nonneg (Ne.symm hK0)
          set δ : ℝ := (ε / (2 * K)) ^ (1 / (α : ℝ)) / 2
          have hδ : 0 < δ := by positivity
          have hs_mem : Metric.ball 0 1 ∩ Metric.ball x δ ∈ 𝓝[Metric.ball 0 1] x :=
            inter_mem_nhdsWithin _ (Metric.ball_mem_nhds x hδ)
          refine ⟨f '' (Metric.ball 0 1 ∩ Metric.ball x δ), Filter.image_mem_map hs_mem, ?_⟩
          rintro _ ⟨y₁, hy₁, rfl⟩ _ ⟨y₂, hy₂, rfl⟩
          have hd12 : dist y₁ y₂ ≤ 2 * δ := by
            calc dist y₁ y₂ ≤ dist y₁ x + dist x y₂ := dist_triangle _ _ _
              _ ≤ δ + δ := add_le_add (mem_ball.mp hy₁.2).le (mem_ball'.mp hy₂.2).le
              _ = 2 * δ := (two_mul δ).symm
          have h2δ : 2 * δ = (ε / (2 * K)) ^ (1 / (α : ℝ)) := by dsimp only [δ]; ring
          have hrpow : dist y₁ y₂ ^ (α : ℝ) ≤ ε / (2 * K) := by
            calc dist y₁ y₂ ^ (α : ℝ) ≤ (2 * δ) ^ (α : ℝ) :=
                  Real.rpow_le_rpow dist_nonneg hd12 hα.le
              _ = ε / (2 * K) := by
                  rw [h2δ, ← Real.rpow_mul (by positivity), one_div_mul_cancel hα.ne',
                    Real.rpow_one]
          calc dist (f y₁) (f y₂) ≤ (K : ℝ) * dist y₁ y₂ ^ (α : ℝ) := hf.dist_le hy₁.1 hy₂.1
            _ ≤ (K : ℝ) * (ε / (2 * K)) := mul_le_mul_of_nonneg_left hrpow hKpos.le
            _ = ε / 2 := by field_simp
            _ < ε := half_lt_self hε
      obtain ⟨L, hL⟩ := CompleteSpace.complete hcau
      exact tendsto_nhds_limUnder ⟨L, hL⟩
  have hH_cl : HolderOnWith K α (closedBallExt f) (Metric.closedBall 0 1) := by
    have hK_eq : (K : ℝ).toNNReal = K := NNReal.coe_injective (Real.coe_toNNReal _ K.coe_nonneg)
    rw [← hK_eq]
    refine holderOnWith_of_forall_abs_sub_le K.coe_nonneg fun x hx y hy ↦ ?_
    have hx_cl : x ∈ closure (Metric.ball 0 1) := (closure_ball (0 : E) one_ne_zero).symm ▸ hx
    have hy_cl : y ∈ closure (Metric.ball 0 1) := (closure_ball (0 : E) one_ne_zero).symm ▸ hy
    have hnx : (𝓝[Metric.ball 0 1] x).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hx_cl
    have hny : (𝓝[Metric.ball 0 1] y).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hy_cl
    let F := (𝓝[Metric.ball 0 1] x) ×ˢ (𝓝[Metric.ball 0 1] y)
    have : F.NeBot := Filter.prod_neBot.mpr ⟨hnx, hny⟩
    have hlim_lhs : Tendsto (fun p : E × E ↦ |f p.1 - f p.2|) F
        (𝓝 |closedBallExt f x - closedBallExt f y|) :=
      (((htend x hx).comp tendsto_fst).sub ((htend y hy).comp tendsto_snd)).abs
    have hdist_tend : Tendsto (fun p : E × E ↦ dist p.1 p.2) F (𝓝 (dist x y)) := by
      have hc := (continuous_fst.dist continuous_snd).tendsto (x, y)
      rw [nhds_prod_eq] at hc
      exact hc.mono_left (Filter.prod_mono nhdsWithin_le_nhds nhdsWithin_le_nhds)
    have hlim_rhs : Tendsto (fun p : E × E ↦ (K : ℝ) * dist p.1 p.2 ^ (α : ℝ)) F
        (𝓝 ((K : ℝ) * dist x y ^ (α : ℝ))) :=
      tendsto_const_nhds.mul (hdist_tend.rpow_const (Or.inr hα.le))
    refine le_of_tendsto_of_tendsto hlim_lhs hlim_rhs ?_
    filter_upwards [Filter.prod_mem_prod self_mem_nhdsWithin self_mem_nhdsWithin] with p hp
    rw [← Real.dist_eq]
    exact hf.dist_le hp.1 hp.2
  have hcont_cl : ContinuousOn (closedBallExt f) (Metric.closedBall 0 1) :=
    hH_cl.continuousOn hα
  have hsup_eq : supNormOn (Metric.closedBall 0 1) (closedBallExt f) =
      supNormOn (Metric.ball 0 1) f := by
    have hbdd_cl : BddAbove ((fun x ↦ |closedBallExt f x|) '' Metric.closedBall 0 1) := by
      refine ⟨|closedBallExt f 0| + (K : ℝ), ?_⟩
      rintro _ ⟨x, hx, rfl⟩
      dsimp only
      have hd := hH_cl.dist_le hx (mem_closedBall_self zero_le_one)
      rw [Real.dist_eq, dist_zero_right] at hd
      have hr : ‖x‖ ^ (α : ℝ) ≤ 1 :=
        Real.rpow_le_one (norm_nonneg x) (by simpa [mem_closedBall_zero_iff] using hx) hα.le
      have h1 : |closedBallExt f x - closedBallExt f 0| ≤ K :=
        hd.trans ((mul_le_mul_of_nonneg_left hr K.coe_nonneg).trans_eq (mul_one _))
      linarith [abs_sub_abs_le_abs_sub (closedBallExt f x) (closedBallExt f 0)]
    have hbdd_b : BddAbove ((fun x ↦ |f x|) '' Metric.ball 0 1) := by
      refine ⟨supNormOn (Metric.closedBall 0 1) (closedBallExt f), ?_⟩
      rintro _ ⟨x, hx, rfl⟩
      dsimp only
      rw [← closedBallExt_of_mem_ball f hx]
      exact abs_le_supNormOn hbdd_cl (ball_subset_closedBall hx)
    refine le_antisymm ?_ ?_
    · refine supNormOn_le_of_forall (supNormOn_nonneg _ _) fun x hx ↦ ?_
      have hx_cl : x ∈ closure (Metric.ball 0 1) := (closure_ball (0 : E) one_ne_zero).symm ▸ hx
      have : (𝓝[Metric.ball 0 1] x).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hx_cl
      refine le_of_tendsto (htend x hx).abs ?_
      filter_upwards [self_mem_nhdsWithin] with y hy using abs_le_supNormOn hbdd_b hy
    · refine supNormOn_le_of_forall (supNormOn_nonneg _ _) fun x hx ↦ ?_
      rw [← closedBallExt_of_mem_ball f hx]
      exact abs_le_supNormOn hbdd_cl (ball_subset_closedBall hx)
  have hsemi_eq : holderSeminormOn (α : ℝ) (Metric.closedBall 0 1) (closedBallExt f) =
      holderSeminormOn (α : ℝ) (Metric.ball 0 1) f := by
    refine le_antisymm ?_ ?_
    · set M := holderSeminormOn (α : ℝ) (Metric.ball 0 1) f
      have hHb := holderOnWith_holderSeminormOn hα ⟨K, hf⟩
      have hH_M : HolderOnWith M.toNNReal α (closedBallExt f) (Metric.closedBall 0 1) := by
        refine holderOnWith_of_forall_abs_sub_le (holderSeminormOn_nonneg _ _ _) fun x hx y hy ↦ ?_
        have hx_cl : x ∈ closure (Metric.ball 0 1) := (closure_ball (0 : E) one_ne_zero).symm ▸ hx
        have hy_cl : y ∈ closure (Metric.ball 0 1) := (closure_ball (0 : E) one_ne_zero).symm ▸ hy
        have hnx : (𝓝[Metric.ball 0 1] x).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hx_cl
        have hny : (𝓝[Metric.ball 0 1] y).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hy_cl
        let F := (𝓝[Metric.ball 0 1] x) ×ˢ (𝓝[Metric.ball 0 1] y)
        have : F.NeBot := Filter.prod_neBot.mpr ⟨hnx, hny⟩
        have hdist_tend : Tendsto (fun p : E × E ↦ dist p.1 p.2) F (𝓝 (dist x y)) := by
          have hc := (continuous_fst.dist continuous_snd).tendsto (x, y)
          rw [nhds_prod_eq] at hc
          exact hc.mono_left (Filter.prod_mono nhdsWithin_le_nhds nhdsWithin_le_nhds)
        refine le_of_tendsto_of_tendsto
          ((((htend x hx).comp tendsto_fst).sub ((htend y hy).comp tendsto_snd)).abs)
          (tendsto_const_nhds.mul (hdist_tend.rpow_const (Or.inr hα.le))) ?_
        filter_upwards [Filter.prod_mem_prod self_mem_nhdsWithin self_mem_nhdsWithin] with p hp
        have hpt := hHb.dist_le hp.1 hp.2
        rwa [Real.dist_eq, Real.coe_toNNReal _ (holderSeminormOn_nonneg _ _ _)] at hpt
      exact (holderSeminormOn_le_of_holderOnWith hH_M).trans_eq
        (Real.coe_toNNReal _ (holderSeminormOn_nonneg _ _ _))
    · refine holderSeminormOn_le_of_forall (holderSeminormOn_nonneg _ _ _) fun x hx y hy hxy ↦ ?_
      rw [← closedBallExt_of_mem_ball f hx, ← closedBallExt_of_mem_ball f hy,
        div_le_iff₀ (Real.rpow_pos_of_pos (dist_pos.mpr hxy) _)]
      exact abs_sub_le_holderSeminormOn hα ⟨K, hH_cl⟩
        (ball_subset_closedBall hx) (ball_subset_closedBall hy)
  exact ⟨hcont_cl, hH_cl, hsup_eq, hsemi_eq⟩

end Papers.arxiv_2212_00413
