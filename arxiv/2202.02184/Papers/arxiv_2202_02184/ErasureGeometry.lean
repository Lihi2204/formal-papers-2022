module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manideep Mamindlapally, Andreas Winter,
   "Singleton Bounds for Entanglement-Assisted Classical and Quantum Error Correcting Codes",
   arXiv:2202.02184, https://arxiv.org/abs/2202.02184, DOI:
   https://doi.org/10.1109/TIT.2023.3277808. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Topology.Compactness.Compact

/-!
# Fourier–Motzkin elimination and geometry of the erasure rate region (Section 5)

This module defines the parameterized triple-tradeoff erasure rate region (`eq:erasure:C+2Q`–
`eq:erasure:C+Q-E`), proves **Theorem 7** (`thm:iid-erasure-eliminated`, `main.tex:737-757`) via
Fourier–Motzkin elimination of the parameter `t ∈ [0, log₂ q]` (both in the literal fraction form
for `0 ≤ δ < 1` and in cleared-denominator form for all `0 ≤ δ ≤ 1`), proves topological closedness
of the region, and establishes the complete Section 5 geometric analysis (`main.tex:760-795`):
simplicial cone decomposition `S_t = a_t + S'`, extremal rays `S' = TP + RC + DC`, convex hull
`⋃_{t ∈ [0, log₂ q]} S_t = convexHull (S_0 ∪ S_{log₂ q}) = [a_0, a_{log₂ q}] + S'`, and the exact
set of extreme points `{a_0, a_{log₂ q}}` for `0 < δ < 1` and `2 ≤ q`.

## Main definitions

* `erasureParamRegion`: parameterized erasure capacity region (`main.tex:645-652`).
* `erasureEliminatedRegion`: Fourier–Motzkin eliminated linear-inequality region
  (`main.tex:742-751`).
* `erasureEliminatedRegionCleared`: cleared-denominator form valid on all of `0 ≤ δ ≤ 1`.
* `erasureCone`, `erasureApex`, `simplicialConeS'`, `rayTP`, `rayRC`, `rayDC`: Section 5 geometric
  objects (`main.tex:762-793`).

## Main results

* `thm_iid_erasure_eliminated`: **Theorem 7** (`main.tex:737-757`), equivalence of
  `erasureParamRegion q δ` and `erasureEliminatedRegion q δ` for `1 ≤ q` and `0 ≤ δ < 1`.
* `thm_iid_erasure_eliminated_cleared`: cleared-denominator equivalence for all `0 ≤ δ ≤ 1`.
* `isClosed_erasureParamRegion`: topological closedness of `erasureParamRegion q δ`.
* `erasureCone_eq_apex_add_S'`, `simplicialConeS'_eq_rays`, `erasureParamRegion_eq_segment_add_S'`,
  `erasureParamRegion_eq_convexHull`, `extremePoints_erasureParamRegion`: geometric characterization
  of the erasure rate region (`main.tex:760-795`).
-/

public section

noncomputable section

namespace Papers.arxiv_2202_02184

open Set
open scoped Pointwise

/-! ### Parameterized and Fourier–Motzkin eliminated erasure rate regions -/

section ErasureRegions

/-- The single-letter triple-tradeoff capacity region of the erasure channel `𝓔_{q, δ}`
(`main.tex:645-652`): triples `(C, Q, E) ∈ ℝ³` for which there exists `t ∈ [0, log₂ q]` with
- `C + 2 Q ≤ (1 - δ) (log₂ q + t)`,
- `Q - E ≤ (1 - 2 δ) t`,
- `C + Q - E ≤ (1 - δ) log₂ q - δ t`. -/
@[expose] def erasureParamRegion (q : ℕ) (δ : ℝ) : Set (ℝ × ℝ × ℝ) :=
  { r | ∃ t : ℝ, 0 ≤ t ∧ t ≤ Real.logb 2 q ∧
      r.1 + 2 * r.2.1 ≤ (1 - δ) * (Real.logb 2 q + t) ∧
      r.2.1 - r.2.2 ≤ (1 - 2 * δ) * t ∧
      r.1 + r.2.1 - r.2.2 ≤ (1 - δ) * Real.logb 2 q - δ * t }

/-- The Fourier–Motzkin eliminated erasure rate region in the literal fraction form of
Theorem 7 (`main.tex:742-751`, valid for `0 ≤ δ < 1`). -/
@[expose] def erasureEliminatedRegion (q : ℕ) (δ : ℝ) : Set (ℝ × ℝ × ℝ) :=
  { r | r.1 + 2 * r.2.1 ≤ 2 * (1 - δ) * Real.logb 2 q ∧
      r.2.1 - r.2.2 ≤ max 0 (1 - 2 * δ) * Real.logb 2 q ∧
      r.1 + r.2.1 - r.2.2 ≤ (1 - δ) * Real.logb 2 q ∧
      r.1 + (1 + δ) * r.2.1 - (1 - δ) * r.2.2 ≤ (1 - δ) * Real.logb 2 q ∧
      (δ ≤ 1 / 2 → (1 - 2 * δ) / (1 - δ) * r.1 + r.2.1 - r.2.2 ≤ (1 - 2 * δ) * Real.logb 2 q) ∧
      (1 / 2 ≤ δ → (2 * δ - 1) / (1 - δ) * r.1 + (3 * δ - 1) / (1 - δ) * r.2.1 - r.2.2 ≤
        (2 * δ - 1) * Real.logb 2 q) }

/-- Cleared-denominator form of Theorem 7 valid for all `0 ≤ δ ≤ 1` (including `δ = 1`). -/
@[expose] def erasureEliminatedRegionCleared (q : ℕ) (δ : ℝ) : Set (ℝ × ℝ × ℝ) :=
  { r | r.1 + 2 * r.2.1 ≤ 2 * (1 - δ) * Real.logb 2 q ∧
      r.2.1 - r.2.2 ≤ max 0 (1 - 2 * δ) * Real.logb 2 q ∧
      r.1 + r.2.1 - r.2.2 ≤ (1 - δ) * Real.logb 2 q ∧
      r.1 + (1 + δ) * r.2.1 - (1 - δ) * r.2.2 ≤ (1 - δ) * Real.logb 2 q ∧
      (δ ≤ 1 / 2 →
        (1 - 2 * δ) * r.1 + (1 - δ) * r.2.1 - (1 - δ) * r.2.2 ≤
          (1 - 2 * δ) * (1 - δ) * Real.logb 2 q) ∧
      (1 / 2 ≤ δ →
        (2 * δ - 1) * r.1 + (3 * δ - 1) * r.2.1 - (1 - δ) * r.2.2 ≤
          (2 * δ - 1) * (1 - δ) * Real.logb 2 q) }

/-- **Theorem 7 (cleared-denominator form)** (`thm:iid-erasure-eliminated`, `main.tex:737-757`):
for all `1 ≤ q` and `0 ≤ δ ≤ 1`, `erasureParamRegion q δ = erasureEliminatedRegionCleared q δ`. -/
theorem thm_iid_erasure_eliminated_cleared {q : ℕ} {δ : ℝ} (hq : 1 ≤ q)
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    erasureParamRegion q δ = erasureEliminatedRegionCleared q δ := by
  set L := Real.logb 2 q
  have hL0 : 0 ≤ L := Real.logb_nonneg (by norm_num) (by exact_mod_cast hq)
  ext ⟨C, Q, E⟩
  constructor
  · rintro ⟨t, ht0, htL, h1, h2, h3⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · nlinarith
    · rcases le_total 0 (1 - 2 * δ) with hpos | hneg
      · rw [max_eq_right hpos]; nlinarith
      · rw [max_eq_left hneg, zero_mul]; nlinarith
    · nlinarith
    · have hm1 := mul_le_mul_of_nonneg_left h1 hδ0
      have hm3 := mul_le_mul_of_nonneg_left h3 (sub_nonneg.mpr hδ1)
      nlinarith
    · intro hle
      have hm2 := mul_le_mul_of_nonneg_left h2 hδ0
      have hm3 := mul_le_mul_of_nonneg_left h3 (by linarith : 0 ≤ 1 - 2 * δ)
      nlinarith
    · intro hge
      have hm1 := mul_le_mul_of_nonneg_left h1 (by linarith : 0 ≤ 2 * δ - 1)
      have hm2 := mul_le_mul_of_nonneg_left h2 (sub_nonneg.mpr hδ1)
      nlinarith
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    -- Handle boundary `δ = 1` first.
    rcases eq_or_lt_of_le hδ1 with rfl | hδlt1
    · refine ⟨0, le_rfl, hL0, ?_, ?_, ?_⟩
      · linarith
      · have : max 0 (1 - 2 * (1 : ℝ)) = 0 := by norm_num
        rw [this, zero_mul] at h2; linarith
      · linarith
    -- Now `0 ≤ δ < 1`, so `1 - δ > 0`.
    have h1d : 0 < 1 - δ := sub_pos.mpr hδlt1
    -- Split into the three regimes `δ < 1/2`, `δ = 1/2`, and `δ > 1/2`.
    rcases lt_trichotomy δ (1 / 2) with hlt | heq | hgt
    · -- Case 1: `0 ≤ δ < 1/2`.
      have h12d : 0 < 1 - 2 * δ := by linarith
      have h2' : Q - E ≤ (1 - 2 * δ) * L := by
        rwa [max_eq_right h12d.le] at h2
      have h5' := h5 hlt.le
      let t := max 0 (max ((C + 2 * Q) / (1 - δ) - L) ((Q - E) / (1 - 2 * δ)))
      have ht0 : 0 ≤ t := le_max_left _ _
      have htL : t ≤ L := by
        refine max_le hL0 (max_le ?_ ?_)
        · rw [sub_le_iff_le_add, div_le_iff₀ h1d]; linarith
        · rw [div_le_iff₀ h12d]; linarith
      have ht1 : (C + 2 * Q) / (1 - δ) - L ≤ t := (le_max_left _ _).trans (le_max_right _ _)
      have ht2 : (Q - E) / (1 - 2 * δ) ≤ t := (le_max_right _ _).trans (le_max_right _ _)
      refine ⟨t, ht0, htL, ?_, ?_, ?_⟩
      · have := mul_le_mul_of_nonneg_left ht1 h1d.le
        have hmul : (1 - δ) * ((C + 2 * Q) / (1 - δ) - L) = C + 2 * Q - (1 - δ) * L := by
          field_simp [h1d.ne']
        linarith
      · have := mul_le_mul_of_nonneg_left ht2 h12d.le
        have hmul : (1 - 2 * δ) * ((Q - E) / (1 - 2 * δ)) = Q - E := by
          field_simp [h12d.ne']
        linarith
      · suffices hδt : δ * t ≤ (1 - δ) * L - (C + Q - E) by linarith
        rcases eq_or_lt_of_le hδ0 with rfl | hδpos
        · linarith
        · have ht_ub : t ≤ ((1 - δ) * L - (C + Q - E)) / δ := by
            refine max_le (div_nonneg (by linarith) hδpos.le) (max_le ?_ ?_)
            · rw [le_div_iff₀ hδpos, sub_mul, div_mul_eq_mul_div, div_sub' h1d.ne',
                div_le_iff₀ h1d]
              linarith
            · rw [le_div_iff₀ hδpos, div_mul_eq_mul_div, div_le_iff₀ h12d]
              nlinarith
          have := mul_le_mul_of_nonneg_left ht_ub hδpos.le
          have hmul : δ * (((1 - δ) * L - (C + Q - E)) / δ) = (1 - δ) * L - (C + Q - E) := by
            field_simp [hδpos.ne']
          linarith
    · -- Case 2: `δ = 1/2`.
      subst heq
      have h2' : Q - E ≤ 0 := by
        have : max 0 (1 - 2 * (1 / 2 : ℝ)) = 0 := by norm_num
        rw [this, zero_mul] at h2; exact h2
      let t := max 0 (2 * (C + 2 * Q) - L)
      refine ⟨t, le_max_left _ _, max_le hL0 (by linarith), ?_, ?_, ?_⟩
      · have := le_max_right (0 : ℝ) (2 * (C + 2 * Q) - L)
        linarith
      · linarith
      · have htu : t ≤ L - 2 * (C + Q - E) := max_le (by linarith) (by linarith)
        linarith
    · -- Case 3: `1/2 < δ < 1`.
      have h2d1 : 0 < 2 * δ - 1 := by linarith
      have hδpos : 0 < δ := by linarith
      have h2' : Q - E ≤ 0 := by
        have : max 0 (1 - 2 * δ) = 0 := max_eq_left (by linarith)
        rw [this, zero_mul] at h2; exact h2
      have h6' := h6 hgt.le
      let t := max 0 ((C + 2 * Q) / (1 - δ) - L)
      have ht0 : 0 ≤ t := le_max_left _ _
      have htL : t ≤ L := max_le hL0 (by rw [sub_le_iff_le_add, div_le_iff₀ h1d]; linarith)
      have ht1 : (C + 2 * Q) / (1 - δ) - L ≤ t := le_max_right _ _
      refine ⟨t, ht0, htL, ?_, ?_, ?_⟩
      · have := mul_le_mul_of_nonneg_left ht1 h1d.le
        have hmul : (1 - δ) * ((C + 2 * Q) / (1 - δ) - L) = C + 2 * Q - (1 - δ) * L := by
          field_simp [h1d.ne']
        linarith
      · suffices hle : (2 * δ - 1) * t ≤ E - Q by linarith
        have ht_ub : t ≤ (E - Q) / (2 * δ - 1) := by
          refine max_le (div_nonneg (by linarith) h2d1.le) ?_
          rw [le_div_iff₀ h2d1, sub_mul, div_mul_eq_mul_div, div_sub' h1d.ne', div_le_iff₀ h1d]
          nlinarith
        have := mul_le_mul_of_nonneg_left ht_ub h2d1.le
        have hmul : (2 * δ - 1) * ((E - Q) / (2 * δ - 1)) = E - Q := by
          field_simp [h2d1.ne']
        linarith
      · suffices hδt : δ * t ≤ (1 - δ) * L - (C + Q - E) by linarith
        have ht_ub : t ≤ ((1 - δ) * L - (C + Q - E)) / δ := by
          refine max_le (div_nonneg (by linarith) hδpos.le) ?_
          rw [le_div_iff₀ hδpos, sub_mul, div_mul_eq_mul_div, div_sub' h1d.ne', div_le_iff₀ h1d]
          linarith
        have := mul_le_mul_of_nonneg_left ht_ub hδpos.le
        have hmul : δ * (((1 - δ) * L - (C + Q - E)) / δ) = (1 - δ) * L - (C + Q - E) := by
          field_simp [hδpos.ne']
        linarith

/-- **Theorem 7** (`thm:iid-erasure-eliminated`, `main.tex:737-757`):
for any `1 ≤ q` and `0 ≤ δ < 1`, the parameterized erasure rate region coincides with the
Fourier–Motzkin eliminated linear-inequality region `erasureEliminatedRegion q δ`. -/
theorem thm_iid_erasure_eliminated {q : ℕ} {δ : ℝ} (hq : 1 ≤ q)
    (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) :
    erasureParamRegion q δ = erasureEliminatedRegion q δ := by
  rw [thm_iid_erasure_eliminated_cleared hq hδ0 hδ1.le]
  have h1d : 0 < 1 - δ := sub_pos.mpr hδ1
  ext ⟨C, Q, E⟩
  simp only [erasureEliminatedRegionCleared, erasureEliminatedRegion, Set.mem_ofPred_eq]
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
    and_congr_right fun _ => and_congr ?_ ?_
  · refine imp_congr_right fun _ => ?_
    constructor
    · intro h
      have hmul := div_le_div_of_nonneg_right h h1d.le
      have hL : ((1 - 2 * δ) * C + (1 - δ) * Q - (1 - δ) * E) / (1 - δ) =
          (1 - 2 * δ) / (1 - δ) * C + Q - E := by field_simp [h1d.ne']
      have hR : (1 - 2 * δ) * (1 - δ) * Real.logb 2 q / (1 - δ) =
          (1 - 2 * δ) * Real.logb 2 q := by field_simp [h1d.ne']
      linarith
    · intro h
      have hmul := mul_le_mul_of_nonneg_right h h1d.le
      have hL : ((1 - 2 * δ) / (1 - δ) * C + Q - E) * (1 - δ) =
          (1 - 2 * δ) * C + (1 - δ) * Q - (1 - δ) * E := by field_simp [h1d.ne']
      linarith
  · refine imp_congr_right fun _ => ?_
    constructor
    · intro h
      have hmul := div_le_div_of_nonneg_right h h1d.le
      have hL : ((2 * δ - 1) * C + (3 * δ - 1) * Q - (1 - δ) * E) / (1 - δ) =
          (2 * δ - 1) / (1 - δ) * C + (3 * δ - 1) / (1 - δ) * Q - E := by field_simp [h1d.ne']
      have hR : (2 * δ - 1) * (1 - δ) * Real.logb 2 q / (1 - δ) =
          (2 * δ - 1) * Real.logb 2 q := by field_simp [h1d.ne']
      linarith
    · intro h
      have hmul := mul_le_mul_of_nonneg_right h h1d.le
      have hL : ((2 * δ - 1) / (1 - δ) * C + (3 * δ - 1) / (1 - δ) * Q - E) * (1 - δ) =
          (2 * δ - 1) * C + (3 * δ - 1) * Q - (1 - δ) * E := by field_simp [h1d.ne']
      linarith

/-- `erasureParamRegion q δ` is closed in `ℝ³` (for `1 ≤ q` and `0 ≤ δ ≤ 1`). -/
theorem isClosed_erasureParamRegion {q : ℕ} {δ : ℝ} (hq : 1 ≤ q)
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) : IsClosed (erasureParamRegion q δ) := by
  rw [thm_iid_erasure_eliminated_cleared hq hδ0 hδ1]
  have hc1 : IsClosed {r : ℝ × ℝ × ℝ | r.1 + 2 * r.2.1 ≤ 2 * (1 - δ) * Real.logb 2 q} :=
    isClosed_le (continuous_fst.add (continuous_const.mul continuous_snd.fst)) continuous_const
  have hc2 : IsClosed {r : ℝ × ℝ × ℝ | r.2.1 - r.2.2 ≤ max 0 (1 - 2 * δ) * Real.logb 2 q} :=
    isClosed_le (continuous_snd.fst.sub continuous_snd.snd) continuous_const
  have hc3 : IsClosed {r : ℝ × ℝ × ℝ | r.1 + r.2.1 - r.2.2 ≤ (1 - δ) * Real.logb 2 q} :=
    isClosed_le ((continuous_fst.add continuous_snd.fst).sub continuous_snd.snd) continuous_const
  have hc4 : IsClosed {r : ℝ × ℝ × ℝ |
      r.1 + (1 + δ) * r.2.1 - (1 - δ) * r.2.2 ≤ (1 - δ) * Real.logb 2 q} :=
    isClosed_le ((continuous_fst.add (continuous_const.mul continuous_snd.fst)).sub
      (continuous_const.mul continuous_snd.snd)) continuous_const
  have hc5 : IsClosed {r : ℝ × ℝ × ℝ | δ ≤ 1 / 2 →
      (1 - 2 * δ) * r.1 + (1 - δ) * r.2.1 - (1 - δ) * r.2.2 ≤
        (1 - 2 * δ) * (1 - δ) * Real.logb 2 q} := by
    by_cases h : δ ≤ 1 / 2
    · have heq : {r : ℝ × ℝ × ℝ | δ ≤ 1 / 2 →
          (1 - 2 * δ) * r.1 + (1 - δ) * r.2.1 - (1 - δ) * r.2.2 ≤
            (1 - 2 * δ) * (1 - δ) * Real.logb 2 q} =
        {r : ℝ × ℝ × ℝ | (1 - 2 * δ) * r.1 + (1 - δ) * r.2.1 - (1 - δ) * r.2.2 ≤
            (1 - 2 * δ) * (1 - δ) * Real.logb 2 q} :=
        Set.ext fun _ => ⟨fun hf => hf h, fun hf _ => hf⟩
      rw [heq]
      exact isClosed_le (((continuous_const.mul continuous_fst).add
        (continuous_const.mul continuous_snd.fst)).sub (continuous_const.mul continuous_snd.snd))
        continuous_const
    · have heq : {r : ℝ × ℝ × ℝ | δ ≤ 1 / 2 →
          (1 - 2 * δ) * r.1 + (1 - δ) * r.2.1 - (1 - δ) * r.2.2 ≤
            (1 - 2 * δ) * (1 - δ) * Real.logb 2 q} = Set.univ :=
        Set.ext fun _ => ⟨fun _ => trivial, fun _ h' => absurd h' h⟩
      rw [heq]; exact isClosed_univ
  have hc6 : IsClosed {r : ℝ × ℝ × ℝ | 1 / 2 ≤ δ →
      (2 * δ - 1) * r.1 + (3 * δ - 1) * r.2.1 - (1 - δ) * r.2.2 ≤
        (2 * δ - 1) * (1 - δ) * Real.logb 2 q} := by
    by_cases h : 1 / 2 ≤ δ
    · have heq : {r : ℝ × ℝ × ℝ | 1 / 2 ≤ δ →
          (2 * δ - 1) * r.1 + (3 * δ - 1) * r.2.1 - (1 - δ) * r.2.2 ≤
            (2 * δ - 1) * (1 - δ) * Real.logb 2 q} =
        {r : ℝ × ℝ × ℝ | (2 * δ - 1) * r.1 + (3 * δ - 1) * r.2.1 - (1 - δ) * r.2.2 ≤
            (2 * δ - 1) * (1 - δ) * Real.logb 2 q} :=
        Set.ext fun _ => ⟨fun hf => hf h, fun hf _ => hf⟩
      rw [heq]
      exact isClosed_le (((continuous_const.mul continuous_fst).add
        (continuous_const.mul continuous_snd.fst)).sub (continuous_const.mul continuous_snd.snd))
        continuous_const
    · have heq : {r : ℝ × ℝ × ℝ | 1 / 2 ≤ δ →
          (2 * δ - 1) * r.1 + (3 * δ - 1) * r.2.1 - (1 - δ) * r.2.2 ≤
            (2 * δ - 1) * (1 - δ) * Real.logb 2 q} = Set.univ :=
        Set.ext fun _ => ⟨fun _ => trivial, fun _ h' => absurd h' h⟩
      rw [heq]; exact isClosed_univ
  exact hc1.inter (hc2.inter (hc3.inter (hc4.inter (hc5.inter hc6))))

end ErasureRegions

/-! ### Geometric analysis of the erasure rate region (`main.tex:760-795`) -/

section ErasureGeometrySection

/-- Simplicial cone `S_t` at parameter `t` (`main.tex:762-766`). -/
@[expose] def erasureCone (q : ℕ) (δ t : ℝ) : Set (ℝ × ℝ × ℝ) :=
  { r | r.1 + 2 * r.2.1 ≤ (1 - δ) * (Real.logb 2 q + t) ∧
      r.2.1 - r.2.2 ≤ (1 - 2 * δ) * t ∧
      r.1 + r.2.1 - r.2.2 ≤ (1 - δ) * Real.logb 2 q - δ * t }

/-- Apex `a_t = ((1 - δ)(log₂ q - t), (1 - δ) t, δ t)` of the cone `S_t` (`main.tex:770-771`). -/
@[expose] def erasureApex (q : ℕ) (δ t : ℝ) : ℝ × ℝ × ℝ :=
  ((1 - δ) * (Real.logb 2 q - t), (1 - δ) * t, δ * t)

theorem erasureApex_zero (q : ℕ) (δ : ℝ) :
    erasureApex q δ 0 = ((1 - δ) * Real.logb 2 q, 0, 0) := by
  simp [erasureApex]

theorem erasureApex_logb (q : ℕ) (δ : ℝ) :
    erasureApex q δ (Real.logb 2 q) =
      (0, (1 - δ) * Real.logb 2 q, δ * Real.logb 2 q) := by
  simp [erasureApex]

/-- Origin-rooted simplicial cone `S' = { (C, Q, E) | C + 2Q ≤ 0, Q - E ≤ 0, C + Q - E ≤ 0 }`
(`main.tex:775-778`). -/
@[expose] def simplicialConeS' : Set (ℝ × ℝ × ℝ) :=
  { r | r.1 + 2 * r.2.1 ≤ 0 ∧ r.2.1 - r.2.2 ≤ 0 ∧ r.1 + r.2.1 - r.2.2 ≤ 0 }

/-- Quantum teleportation ray `TP = ℝ≥0 (-2, 1, 1)` (`main.tex:789`). -/
@[expose] def rayTP : Set (ℝ × ℝ × ℝ) := { v | ∃ x : ℝ, 0 ≤ x ∧ v = x • (-2, 1, 1) }

/-- Resource conversion ray `RC = ℝ≥0 (0, -1, -1)` (`main.tex:790`). -/
@[expose] def rayRC : Set (ℝ × ℝ × ℝ) := { v | ∃ y : ℝ, 0 ≤ y ∧ v = y • (0, -1, -1) }

/-- Dense coding ray `DC = ℝ≥0 (2, -1, 1)` (`main.tex:791`). -/
@[expose] def rayDC : Set (ℝ × ℝ × ℝ) := { v | ∃ z : ℝ, 0 ≤ z ∧ v = z • (2, -1, 1) }

/-- `S_t = a_t + S'` (`main.tex:773`). -/
theorem erasureCone_eq_apex_add_S' (q : ℕ) (δ t : ℝ) :
    erasureCone q δ t = {erasureApex q δ t} + simplicialConeS' := by
  ext ⟨C, Q, E⟩
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨erasureApex q δ t, rfl,
      (C - (1 - δ) * (Real.logb 2 q - t), Q - (1 - δ) * t, E - δ * t), ?_, ?_⟩
    · refine ⟨by linarith, by linarith, by linarith⟩
    · ext <;> simp [erasureApex]
  · rintro ⟨a, ha, ⟨s1, s2, s3⟩, ⟨hs1, hs2, hs3⟩, heq⟩
    rw [Set.mem_singleton_iff] at ha
    subst ha
    have hC : C = (1 - δ) * (Real.logb 2 q - t) + s1 := by
      simpa [erasureApex] using (congrArg Prod.fst heq).symm
    have hQ : Q = (1 - δ) * t + s2 := by
      simpa [erasureApex] using (congrArg (fun p => p.2.1) heq).symm
    have hE : E = δ * t + s3 := by
      simpa [erasureApex] using (congrArg (fun p => p.2.2) heq).symm
    exact ⟨by linarith, by linarith, by linarith⟩

/-- Extremal ray decomposition `S' = TP + RC + DC` (`main.tex:787-793`). -/
theorem simplicialConeS'_eq_rays :
    simplicialConeS' = rayTP + rayRC + rayDC := by
  ext ⟨C, Q, E⟩
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨(-(C + Q - E) / 2) • (-2, 1, 1) + (-(C + 2 * Q) / 2) • (0, -1, -1), ?_,
      (-(Q - E) / 2) • (2, -1, 1), ⟨-(Q - E) / 2, by linarith, rfl⟩, ?_⟩
    · exact ⟨(-(C + Q - E) / 2) • (-2, 1, 1), ⟨-(C + Q - E) / 2, by linarith, rfl⟩,
        (-(C + 2 * Q) / 2) • (0, -1, -1), ⟨-(C + 2 * Q) / 2, by linarith, rfl⟩, rfl⟩
    · ext <;> simp <;> ring
  · rintro ⟨_, ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩, _, ⟨z, hz, rfl⟩, heq⟩
    have hC : C = -2 * x + 2 * z := by have := congrArg Prod.fst heq; simp at this; linarith
    have hQ : Q = x - y - z := by have := congrArg (fun p => p.2.1) heq; simp at this; linarith
    have hE : E = x - y + z := by have := congrArg (fun p => p.2.2) heq; simp at this; linarith
    exact ⟨by linarith, by linarith, by linarith⟩

/-- The erasure rate region equals the Minkowski sum `[a_0, a_{log₂ q}] + S'`
(`main.tex:793`). -/
theorem erasureParamRegion_eq_segment_add_S' {q : ℕ} (hq : 1 ≤ q) (δ : ℝ) :
    erasureParamRegion q δ =
      segment ℝ (erasureApex q δ 0) (erasureApex q δ (Real.logb 2 q)) + simplicialConeS' := by
  set L := Real.logb 2 q
  have hL0 : 0 ≤ L := Real.logb_nonneg (by norm_num) (by exact_mod_cast hq)
  ext r
  constructor
  · rintro ⟨t, ht0, htL, h1, h2, h3⟩
    have hmem : r ∈ {erasureApex q δ t} + simplicialConeS' := by
      rw [← erasureCone_eq_apex_add_S']
      exact ⟨h1, h2, h3⟩
    rcases hmem with ⟨a, ha, s, hs, rfl⟩
    rw [Set.mem_singleton_iff] at ha; subst ha
    refine ⟨erasureApex q δ t, ?_, s, hs, rfl⟩
    rcases eq_or_lt_of_le hL0 with hLzero | hLpos
    · have ht0' : t = 0 := le_antisymm (hLzero ▸ htL) ht0
      subst ht0'
      exact left_mem_segment ℝ _ _
    · refine ⟨1 - t / L, t / L, by rw [sub_nonneg]; exact (div_le_one hLpos).mpr htL,
        div_nonneg ht0 hLpos.le, by ring, ?_⟩
      ext <;> simp only [erasureApex, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] <;>
        field_simp [hLpos.ne'] <;> ring
  · rintro ⟨a, ⟨u, v, hu, hv, huv, rfl⟩, s, hs, rfl⟩
    have hA : u • erasureApex q δ 0 + v • erasureApex q δ L = erasureApex q δ (v * L) := by
      ext <;> simp only [erasureApex, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]
      · have : u = 1 - v := by linarith
        rw [this]; ring
      · ring
      · ring
    rw [hA]
    have ht0 : 0 ≤ v * L := mul_nonneg hv hL0
    have htL : v * L ≤ L := by nlinarith
    have hcone : erasureApex q δ (v * L) + s ∈ erasureCone q δ (v * L) := by
      rw [erasureCone_eq_apex_add_S']
      exact ⟨erasureApex q δ (v * L), rfl, s, hs, rfl⟩
    exact ⟨v * L, ht0, htL, hcone.1, hcone.2.1, hcone.2.2⟩

/-- Convexity of the origin-rooted cone `S'`. -/
private theorem convex_simplicialConeS' : Convex ℝ simplicialConeS' := by
  rintro ⟨c1, q1, e1⟩ ⟨h11, h12, h13⟩ ⟨c2, q2, e2⟩ ⟨h21, h22, h23⟩ a b ha hb hab
  exact ⟨by simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]; nlinarith,
    by simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]; nlinarith,
    by simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]; nlinarith⟩

/-- The erasure rate region equals `convexHull ℝ (S_0 ∪ S_{log₂ q})` (`main.tex:785`). -/
theorem erasureParamRegion_eq_convexHull {q : ℕ} (hq : 1 ≤ q) (δ : ℝ) :
    erasureParamRegion q δ =
      convexHull ℝ (erasureCone q δ 0 ∪ erasureCone q δ (Real.logb 2 q)) := by
  set L := Real.logb 2 q
  have hL0 : 0 ≤ L := Real.logb_nonneg (by norm_num) (by exact_mod_cast hq)
  apply Set.Subset.antisymm
  · rw [erasureParamRegion_eq_segment_add_S' hq δ]
    rintro _ ⟨_, ⟨u, v, hu, hv, huv, rfl⟩, s, hs, rfl⟩
    have h0 : erasureApex q δ 0 + s ∈ erasureCone q δ 0 := by
      rw [erasureCone_eq_apex_add_S']; exact ⟨_, rfl, s, hs, rfl⟩
    have hL : erasureApex q δ L + s ∈ erasureCone q δ L := by
      rw [erasureCone_eq_apex_add_S']; exact ⟨_, rfl, s, hs, rfl⟩
    have hEq : u • erasureApex q δ 0 + v • erasureApex q δ L + s =
        u • (erasureApex q δ 0 + s) + v • (erasureApex q δ L + s) := by
      rw [smul_add, smul_add, add_add_add_comm, ← add_smul, huv, one_smul]
    change u • erasureApex q δ 0 + v • erasureApex q δ L + s ∈ _
    rw [hEq]
    exact (convex_convexHull ℝ _) (subset_convexHull ℝ _ (Or.inl h0))
      (subset_convexHull ℝ _ (Or.inr hL)) hu hv huv
  · refine convexHull_min ?_ ?_
    · rintro r (hr | hr)
      · exact ⟨0, le_rfl, hL0, hr.1, hr.2.1, hr.2.2⟩
      · exact ⟨L, hL0, le_rfl, hr.1, hr.2.1, hr.2.2⟩
    · rw [erasureParamRegion_eq_segment_add_S' hq δ]
      exact (convex_segment _ _).add convex_simplicialConeS'

/-- Helper: every point of `erasureParamRegion q δ` writes as
`a_t + x(-2,1,1) + y(0,-1,-1) + z(2,-1,1)`. -/
private theorem mem_erasureParamRegion_iff_coords {q : ℕ} {δ : ℝ} {r : ℝ × ℝ × ℝ} :
    r ∈ erasureParamRegion q δ ↔
      ∃ t x y z : ℝ, 0 ≤ t ∧ t ≤ Real.logb 2 q ∧ 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧
        r = erasureApex q δ t + x • (-2, 1, 1) + y • (0, -1, -1) + z • (2, -1, 1) := by
  constructor
  · rintro ⟨t, ht0, htL, h1, h2, h3⟩
    have hmem : r ∈ {erasureApex q δ t} + simplicialConeS' := by
      rw [← erasureCone_eq_apex_add_S']; exact ⟨h1, h2, h3⟩
    rcases hmem with ⟨_, rfl, s, hs, rfl⟩
    rw [simplicialConeS'_eq_rays] at hs
    rcases hs with ⟨_, ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩, _, ⟨z, hz, rfl⟩, rfl⟩
    refine ⟨t, x, y, z, ht0, htL, hx, hy, hz, ?_⟩
    ext <;> simp [erasureApex] <;> ring
  · rintro ⟨t, x, y, z, ht0, htL, hx, hy, hz, rfl⟩
    have hs : x • (-2, 1, 1) + y • (0, -1, -1) + z • (2, -1, 1) ∈ simplicialConeS' := by
      rw [simplicialConeS'_eq_rays]
      exact ⟨_, ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩, _, ⟨z, hz, rfl⟩, rfl⟩
    have hcone : erasureApex q δ t + (x • (-2, 1, 1) + y • (0, -1, -1) + z • (2, -1, 1)) ∈
        erasureCone q δ t := by
      rw [erasureCone_eq_apex_add_S']; exact ⟨_, rfl, _, hs, rfl⟩
    have heq : erasureApex q δ t + x • (-2, 1, 1) + y • (0, -1, -1) + z • (2, -1, 1) =
        erasureApex q δ t + (x • (-2, 1, 1) + y • (0, -1, -1) + z • (2, -1, 1)) := by abel
    rw [heq]
    exact ⟨t, ht0, htL, hcone.1, hcone.2.1, hcone.2.2⟩

/-- **Extreme points of the erasure rate region** (`main.tex:780-793, 918`):
for `2 ≤ q` and `0 < δ < 1`, the extreme points of `erasureParamRegion q δ` are precisely
`a_0 = ((1 - δ) log₂ q, 0, 0)` and `a_{log₂ q} = (0, (1 - δ) log₂ q, δ log₂ q)`. -/
theorem extremePoints_erasureParamRegion {q : ℕ} {δ : ℝ} (hq : 2 ≤ q)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    (erasureParamRegion q δ).extremePoints ℝ =
      {erasureApex q δ 0, erasureApex q δ (Real.logb 2 q)} := by
  set L := Real.logb 2 q
  have hLpos : 0 < L := Real.logb_pos (by norm_num) (by exact_mod_cast hq)
  have h1d : 0 < 1 - δ := sub_pos.mpr hδ1
  have ha0_mem : erasureApex q δ 0 ∈ erasureParamRegion q δ :=
    mem_erasureParamRegion_iff_coords.mpr ⟨0, 0, 0, 0, le_rfl, hLpos.le, le_rfl, le_rfl, le_rfl,
      by simp⟩
  have haL_mem : erasureApex q δ L ∈ erasureParamRegion q δ :=
    mem_erasureParamRegion_iff_coords.mpr ⟨L, 0, 0, 0, hLpos.le, le_rfl, le_rfl, le_rfl, le_rfl,
      by simp⟩
  ext r
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hr_mem, hr_ext⟩
    obtain ⟨t, x, y, z, ht0, htL, hx, hy, hz, rfl⟩ :=
      mem_erasureParamRegion_iff_coords.mp hr_mem
    -- First show `x = 0`, `y = 0`, `z = 0` (nonzero ray coordinate is a midpoint of two points).
    have hx0 : x = 0 := by
      by_contra hne
      have hxpos : 0 < x := lt_of_le_of_ne hx (Ne.symm hne)
      let p1 := erasureApex q δ t + (0 : ℝ) • (-2, 1, 1) + y • (0, -1, -1) + z • (2, -1, 1)
      let p2 := erasureApex q δ t + (2 * x) • (-2, 1, 1) + y • (0, -1, -1) + z • (2, -1, 1)
      have hp1 : p1 ∈ erasureParamRegion q δ :=
        mem_erasureParamRegion_iff_coords.mpr ⟨t, 0, y, z, ht0, htL, le_rfl, hy, hz, rfl⟩
      have hp2 : p2 ∈ erasureParamRegion q δ :=
        mem_erasureParamRegion_iff_coords.mpr ⟨t, 2 * x, y, z, ht0, htL, by linarith, hy, hz, rfl⟩
      have hseg : erasureApex q δ t + x • (-2, 1, 1) + y • (0, -1, -1) + z • (2, -1, 1) ∈
          openSegment ℝ p1 p2 :=
        ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by
          ext <;> simp [p1, p2, erasureApex] <;> ring⟩
      have heq := hr_ext hp1 hp2 hseg
      have hfst := congrArg Prod.fst heq
      simp [p1, erasureApex] at hfst
      linarith
    have hy0 : y = 0 := by
      by_contra hne
      have hypos : 0 < y := lt_of_le_of_ne hy (Ne.symm hne)
      let p1 := erasureApex q δ t + x • (-2, 1, 1) + (0 : ℝ) • (0, -1, -1) + z • (2, -1, 1)
      let p2 := erasureApex q δ t + x • (-2, 1, 1) + (2 * y) • (0, -1, -1) + z • (2, -1, 1)
      have hp1 : p1 ∈ erasureParamRegion q δ :=
        mem_erasureParamRegion_iff_coords.mpr ⟨t, x, 0, z, ht0, htL, hx, le_rfl, hz, rfl⟩
      have hp2 : p2 ∈ erasureParamRegion q δ :=
        mem_erasureParamRegion_iff_coords.mpr ⟨t, x, 2 * y, z, ht0, htL, hx, by linarith, hz, rfl⟩
      have hseg : erasureApex q δ t + x • (-2, 1, 1) + y • (0, -1, -1) + z • (2, -1, 1) ∈
          openSegment ℝ p1 p2 :=
        ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by
          ext <;> simp [p1, p2, erasureApex] <;> ring⟩
      have heq := hr_ext hp1 hp2 hseg
      have hsnd := congrArg (fun p => p.2.1) heq
      simp [p1, erasureApex] at hsnd
      linarith
    have hz0 : z = 0 := by
      by_contra hne
      have hzpos : 0 < z := lt_of_le_of_ne hz (Ne.symm hne)
      let p1 := erasureApex q δ t + x • (-2, 1, 1) + y • (0, -1, -1) + (0 : ℝ) • (2, -1, 1)
      let p2 := erasureApex q δ t + x • (-2, 1, 1) + y • (0, -1, -1) + (2 * z) • (2, -1, 1)
      have hp1 : p1 ∈ erasureParamRegion q δ :=
        mem_erasureParamRegion_iff_coords.mpr ⟨t, x, y, 0, ht0, htL, hx, hy, le_rfl, rfl⟩
      have hp2 : p2 ∈ erasureParamRegion q δ :=
        mem_erasureParamRegion_iff_coords.mpr ⟨t, x, y, 2 * z, ht0, htL, hx, hy, by linarith, rfl⟩
      have hseg : erasureApex q δ t + x • (-2, 1, 1) + y • (0, -1, -1) + z • (2, -1, 1) ∈
          openSegment ℝ p1 p2 :=
        ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by
          ext <;> simp [p1, p2, erasureApex] <;> ring⟩
      have heq := hr_ext hp1 hp2 hseg
      have hfst := congrArg Prod.fst heq
      simp [p1, erasureApex] at hfst
      linarith
    subst hx0; subst hy0; subst hz0
    simp only [zero_smul, add_zero]
    -- Show `t = 0` or `t = L`.
    by_cases ht_eq0 : t = 0
    · left; rw [ht_eq0]
    · by_cases ht_eqL : t = L
      · right; rw [ht_eqL]
      · exfalso
        have ht_gt0 : 0 < t := lt_of_le_of_ne ht0 (Ne.symm ht_eq0)
        have ht_ltL : t < L := lt_of_le_of_ne htL ht_eqL
        have hseg : erasureApex q δ t ∈ openSegment ℝ (erasureApex q δ 0) (erasureApex q δ L) :=
          ⟨1 - t / L, t / L, sub_pos.mpr ((div_lt_one hLpos).mpr ht_ltL),
            div_pos ht_gt0 hLpos, by ring, by
            ext <;> simp only [erasureApex, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] <;>
              field_simp [hLpos.ne'] <;> ring⟩
        have heq := hr_ext ha0_mem haL_mem (by simpa using hseg)
        have hQ : (1 - δ) * t = 0 := by
          simpa [erasureApex] using congrArg (fun p => p.2.1) heq
        have ht0' : t = 0 := (mul_eq_zero.mp hQ).resolve_left h1d.ne'
        exact ht_eq0 ht0'
  · rintro (rfl | rfl)
    · refine ⟨ha0_mem, fun p1 hp1 p2 hp2 hseg => ?_⟩
      obtain ⟨u, v, hu, hv, huv, heq⟩ := hseg
      obtain ⟨t1, x1, y1, z1, ht10, _, hx1, hy1, hz1, rfl⟩ :=
        mem_erasureParamRegion_iff_coords.mp hp1
      obtain ⟨t2, x2, y2, z2, ht20, _, hx2, hy2, hz2, rfl⟩ :=
        mem_erasureParamRegion_iff_coords.mp hp2
      have hC := congrArg Prod.fst heq
      have hQ := congrArg (fun p => p.2.1) heq
      have hE := congrArg (fun p => p.2.2) heq
      simp only [erasureApex, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at hC hQ hE
      have huvL : (u + v) * ((1 - δ) * Real.logb 2 q) = (1 - δ) * Real.logb 2 q := by
        rw [huv, one_mul]
      have hCQE : u * (δ * t1 + 2 * x1) + v * (δ * t2 + 2 * x2) = 0 := by
        linear_combination -(hC + hQ - hE) + huvL
      have h1_nn : 0 ≤ u * (δ * t1 + 2 * x1) := by positivity
      have h2_nn : 0 ≤ v * (δ * t2 + 2 * x2) := by positivity
      have h1_mul : u * (δ * t1 + 2 * x1) = 0 := by linarith
      have h2_mul : v * (δ * t2 + 2 * x2) = 0 := by linarith
      have h1_0 : δ * t1 + 2 * x1 = 0 := (mul_eq_zero.mp h1_mul).resolve_left hu.ne'
      have h2_0 : δ * t2 + 2 * x2 = 0 := (mul_eq_zero.mp h2_mul).resolve_left hv.ne'
      have ht1_mul : δ * t1 = 0 := by nlinarith
      have ht2_mul : δ * t2 = 0 := by nlinarith
      have ht1 : t1 = 0 := (mul_eq_zero.mp ht1_mul).resolve_left hδ0.ne'
      have ht2 : t2 = 0 := (mul_eq_zero.mp ht2_mul).resolve_left hδ0.ne'
      have hx1' : x1 = 0 := by linarith
      have hx2' : x2 = 0 := by linarith
      subst ht1; subst ht2; subst hx1'; subst hx2'
      have hC2Q : u * (2 * y1) + v * (2 * y2) = 0 := by
        linear_combination -(hC + 2 * hQ) + huvL
      have hy1_nn : 0 ≤ u * (2 * y1) := by positivity
      have hy2_nn : 0 ≤ v * (2 * y2) := by positivity
      have hy1_mul : u * (2 * y1) = 0 := by linarith
      have hy1' : y1 = 0 := by
        have := (mul_eq_zero.mp hy1_mul).resolve_left hu.ne'; linarith
      have hQE : u * (2 * z1) + v * (2 * z2) = 0 := by linear_combination -(hQ - hE)
      have hz1_nn : 0 ≤ u * (2 * z1) := by positivity
      have hz2_nn : 0 ≤ v * (2 * z2) := by positivity
      have hz1_mul : u * (2 * z1) = 0 := by linarith
      have hz1' : z1 = 0 := by
        have := (mul_eq_zero.mp hz1_mul).resolve_left hu.ne'; linarith
      subst hy1'; subst hz1'
      simp
    · refine ⟨haL_mem, fun p1 hp1 p2 hp2 hseg => ?_⟩
      obtain ⟨u, v, hu, hv, huv, heq⟩ := hseg
      obtain ⟨t1, x1, y1, z1, _, ht1L, hx1, hy1, hz1, rfl⟩ :=
        mem_erasureParamRegion_iff_coords.mp hp1
      obtain ⟨t2, x2, y2, z2, _, ht2L, hx2, hy2, hz2, rfl⟩ :=
        mem_erasureParamRegion_iff_coords.mp hp2
      have hC := congrArg Prod.fst heq
      have hQ := congrArg (fun p => p.2.1) heq
      have hE := congrArg (fun p => p.2.2) heq
      simp only [erasureApex, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at hC hQ hE
      have huv2L : (u + v) * (2 * (1 - δ) * Real.logb 2 q) = 2 * (1 - δ) * Real.logb 2 q := by
        rw [huv, one_mul]
      have hC2Q : u * ((1 - δ) * (Real.logb 2 q - t1) + 2 * y1) +
          v * ((1 - δ) * (Real.logb 2 q - t2) + 2 * y2) = 0 := by
        linear_combination -(hC + 2 * hQ) + huv2L
      have h1_nn : 0 ≤ u * ((1 - δ) * (Real.logb 2 q - t1) + 2 * y1) :=
        mul_nonneg hu.le (add_nonneg (mul_nonneg h1d.le (sub_nonneg.mpr ht1L)) (by linarith))
      have h2_nn : 0 ≤ v * ((1 - δ) * (Real.logb 2 q - t2) + 2 * y2) :=
        mul_nonneg hv.le (add_nonneg (mul_nonneg h1d.le (sub_nonneg.mpr ht2L)) (by linarith))
      have h1_mul : u * ((1 - δ) * (Real.logb 2 q - t1) + 2 * y1) = 0 := by linarith
      have h2_mul : v * ((1 - δ) * (Real.logb 2 q - t2) + 2 * y2) = 0 := by linarith
      have h1_0 : (1 - δ) * (Real.logb 2 q - t1) + 2 * y1 = 0 :=
        (mul_eq_zero.mp h1_mul).resolve_left hu.ne'
      have h2_0 : (1 - δ) * (Real.logb 2 q - t2) + 2 * y2 = 0 :=
        (mul_eq_zero.mp h2_mul).resolve_left hv.ne'
      have hLt1_nn : 0 ≤ (1 - δ) * (Real.logb 2 q - t1) :=
        mul_nonneg h1d.le (sub_nonneg.mpr ht1L)
      have hLt2_nn : 0 ≤ (1 - δ) * (Real.logb 2 q - t2) :=
        mul_nonneg h1d.le (sub_nonneg.mpr ht2L)
      have hLt1_mul : (1 - δ) * (Real.logb 2 q - t1) = 0 := by linarith
      have hLt2_mul : (1 - δ) * (Real.logb 2 q - t2) = 0 := by linarith
      have hLt1 : Real.logb 2 q - t1 = 0 := (mul_eq_zero.mp hLt1_mul).resolve_left h1d.ne'
      have hLt2 : Real.logb 2 q - t2 = 0 := (mul_eq_zero.mp hLt2_mul).resolve_left h1d.ne'
      have ht1 : t1 = Real.logb 2 q := by linarith
      have ht2 : t2 = Real.logb 2 q := by linarith
      have hy1' : y1 = 0 := by linarith
      have hy2' : y2 = 0 := by linarith
      subst ht1; subst ht2; subst hy1'; subst hy2'
      have huv12L : (u + v) * ((1 - 2 * δ) * Real.logb 2 q) = (1 - 2 * δ) * Real.logb 2 q := by
        rw [huv, one_mul]
      have hCQE : u * (2 * x1) + v * (2 * x2) = 0 := by
        linear_combination -(hC + hQ - hE) + huv12L
      have hx1_nn : 0 ≤ u * (2 * x1) := by positivity
      have hx2_nn : 0 ≤ v * (2 * x2) := by positivity
      have hx1_mul : u * (2 * x1) = 0 := by linarith
      have hx1' : x1 = 0 := by
        have := (mul_eq_zero.mp hx1_mul).resolve_left hu.ne'; linarith
      have hQE : u * (2 * z1) + v * (2 * z2) = 0 := by
        linear_combination -(hQ - hE) + huv12L
      have hz1_nn : 0 ≤ u * (2 * z1) := by positivity
      have hz2_nn : 0 ≤ v * (2 * z2) := by positivity
      have hz1_mul : u * (2 * z1) = 0 := by linarith
      have hz1' : z1 = 0 := by
        have := (mul_eq_zero.mp hz1_mul).resolve_left hu.ne'; linarith
      subst hx1'; subst hz1'
      simp [L]

end ErasureGeometrySection

end Papers.arxiv_2202_02184
