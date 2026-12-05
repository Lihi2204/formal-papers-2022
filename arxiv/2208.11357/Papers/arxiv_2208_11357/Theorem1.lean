module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jin-Hui Fang, Csaba Sándor, "On disjoint
   sets", arXiv:2208.11357, https://arxiv.org/abs/2208.11357. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2208_11357.Proposition2

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Int.Interval
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Asymptotic Growth of Disjoint Difference Sets on Scaled Intervals

This module formalizes the interior linear-growth, upper-threshold stability, doubled-threshold
`3 / 2` upper bound, and mixed-radix Cantor sharpness witness for disjoint difference sets
`A, B ⊆ ℕ` achieving extremal upper product density `2` along a strictly increasing positive
sequence `x : ℕ → ℕ`, all under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2208_11357.theorem1_i`, `Papers.arxiv_2208_11357.theorem1_i_seq`:
  uniform and sequential convergence `(A.realCount y * B.realCount y) / y → 1` on compact
  subintervals `[c₁ * x n, c₂ * x n]` with `0 < c₁ < c₂ < 1`.
- `Papers.arxiv_2208_11357.theorem1_ii`, `Papers.arxiv_2208_11357.theorem1_ii_seq`:
  uniform and sequential convergence `(A.realCount y * B.realCount y) / x n → 2` on compact
  subintervals `[c₃ * x n, c₄ * x n]` with `1 < c₃ < c₄ < 2`.
- `Papers.arxiv_2208_11357.theorem1_iii_eventually_le`,
  `Papers.arxiv_2208_11357.theorem1_iii_limsup_le`:
  four-interval sum- and difference-packing bound yielding
  `limsup_{n → ∞} (A.realCount (2 * x n) * B.realCount (2 * x n)) / (2 * x n) ≤ 3 / 2`.
- `Papers.arxiv_2208_11357.theorem1_iii_sharp`,
  `Papers.arxiv_2208_11357.theorem1_iii_sharp_limsup`:
  mixed-radix Cantor witness showing that the constant `3 / 2` is best possible.

## Source correspondence

Corresponds to `Theorem 1` (lines 269–282) and Section 2 (`Proof of Theorem 1`, lines 418–458)
of `main.tex`.

## Formalization Notes

None for the formalized statements; the proofs of parts (i) and (ii) combine subsequence
quarter-flatness extraction (`exists_subseq_proposition2`) with the left and right structural
decompositions (`proposition2_of_left_quarter_flat`, `proposition2_of_right_quarter_flat`).
-/

@[expose] public section

namespace Papers.arxiv_2208_11357

/-! ### 1. Subsequence extraction under quarter-flatness and interior growth -/

section InteriorGrowth

private lemma eventually_of_quarter_flat_subseq {A B : Set ℕ} (hAB : A.AreDisjointDiffSets B)
    {x : ℕ → ℕ} (hx_mono : StrictMono x) (hx_pos : ∀ n, 0 < x n)
    (hlim : Filter.Tendsto (fun n ↦ (A.realCount (x n) * B.realCount (x n) : ℝ) / (x n : ℝ))
      Filter.atTop (nhds 2))
    {P : ℕ → Prop}
    (hleft : ∀ φ : ℕ → ℕ, StrictMono φ → IsQuarterFlat A (x ∘ φ) →
      ∀ᶠ k in Filter.atTop, P (φ k))
    (hright : ∀ φ : ℕ → ℕ, StrictMono φ → IsQuarterFlat B (x ∘ φ) →
      ∀ᶠ k in Filter.atTop, P (φ k)) :
    ∀ᶠ n in Filter.atTop, P n := by
  by_contra hnot
  have hfreq : ∀ N : ℕ, ∃ n ≥ N, ¬ P n := by
    rw [Filter.not_eventually] at hnot
    exact Filter.frequently_atTop.mp hnot
  let step : ℕ → ℕ := fun N ↦ by classical exact Nat.find (hfreq N)
  have hstep : ∀ N, N ≤ step N ∧ ¬ P (step N) := fun N ↦ by
    classical exact Nat.find_spec (hfreq N)
  let φ : ℕ → ℕ := Nat.rec (step 0) fun _ prev ↦ step (prev + 1)
  have hφ : StrictMono φ := strictMono_nat_of_lt_succ fun k ↦
    Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (hstep (φ k + 1)).1
  have hP_neg : ∀ k, ¬ P (φ k) := fun k ↦ by
    cases k with
    | zero => exact (hstep 0).2
    | succ k => exact (hstep (φ k + 1)).2
  obtain ⟨ψ, hψ, hflat⟩ := exists_subseq_proposition2 hAB hx_mono hx_pos hlim φ hφ
  have hcomp : StrictMono (φ ∘ ψ) := hφ.comp hψ
  have hev : ∀ᶠ k in Filter.atTop, P ((φ ∘ ψ) k) := by
    rcases hflat with hA | hB
    · exact hleft (φ ∘ ψ) hcomp hA
    · exact hright (φ ∘ ψ) hcomp hB
  obtain ⟨k, hk⟩ := hev.exists
  exact hP_neg (ψ k) hk

private lemma theorem1_i_of_left_quarter_flat {A B : Set ℕ} (hAB : A.AreDisjointDiffSets B)
    {x : ℕ → ℕ} (hx_mono : StrictMono x) (hx_pos : ∀ n, 0 < x n)
    (hlim : Filter.Tendsto (fun n ↦ (A.realCount (x n) * B.realCount (x n) : ℝ) / (x n : ℝ))
      Filter.atTop (nhds 2))
    (hflat : IsQuarterFlat A x) {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : c₂ < 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in Filter.atTop, ∀ y : ℝ, c₁ * (x n : ℝ) ≤ y → y ≤ c₂ * (x n : ℝ) →
      |(A.realCount y * B.realCount y : ℝ) / y - 1| < ε := by
  obtain ⟨y₀, z₀, hyz, _, hy₀_div, hy₀_A, hzy_A, _, _⟩ :=
    proposition2_of_left_quarter_flat hAB hx_mono hx_pos hlim hflat
  have hA_ev := (tendsto_realCount_left_atTop hAB hx_mono hx_pos hlim) (Filter.Ici_mem_atTop 1)
  have hB_ev := (tendsto_realCount_right_atTop hAB hx_mono hx_pos hlim) (Filter.Ici_mem_atTop 1)
  let δ : ℝ := min (1 / 4) (ε / 16)
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ_quarter : δ ≤ 1 / 4 := min_le_left _ _
  have hδ_eps : δ ≤ ε / 16 := min_le_right _ _
  have hy_small : ∀ᶠ n in Filter.atTop, y₀ n / (x n : ℝ) < min c₁ (1 - c₂) :=
    hy₀_div (Iio_mem_nhds (lt_min hc₁ (sub_pos.mpr hc₂)))
  have hA_near : ∀ᶠ n in Filter.atTop,
      |(A.realCount (y₀ n) : ℝ) / (A.realCount (x n) : ℝ) - 1 / 2| < δ := by
    simpa [Real.dist_eq] using hy₀_A (Metric.ball_mem_nhds (1 / 2) hδ_pos)
  have hzy_near : ∀ᶠ n in Filter.atTop,
      |((A.realCount (z₀ n) : ℝ) - (A.realCount (y₀ n) : ℝ)) / (A.realCount (x n) : ℝ)| < δ := by
    simpa [Real.dist_eq] using hzy_A (Metric.ball_mem_nhds 0 hδ_pos)
  have hB_uni := tendsto_right_realCount_div_uniform_of_left_quarter_flat
    hAB hx_mono hx_pos hlim hflat (c₁ * δ) (mul_pos hc₁ hδ_pos)
  have hlim_near : ∀ᶠ n in Filter.atTop,
      |(A.realCount (x n) * B.realCount (x n) : ℝ) / (x n : ℝ) - 2| < δ := by
    simpa [Real.dist_eq] using hlim (Metric.ball_mem_nhds 2 hδ_pos)
  filter_upwards [hyz, hA_ev, hB_ev, hy_small, hA_near, hzy_near, hB_uni, hlim_near] with
    n ⟨hy0, hyz_lt, _, hz_eq⟩ ha hb hys hAn hzn hBn hln y hy_lo hy_hi
  have hxR : (0 : ℝ) < (x n : ℝ) := by exact_mod_cast hx_pos n
  have haR : (0 : ℝ) < (A.realCount (x n) : ℝ) := by exact_mod_cast ha
  have hbR : (0 : ℝ) < (B.realCount (x n) : ℝ) := by exact_mod_cast hb
  have hy_pos : 0 < y := lt_of_lt_of_le (mul_pos hc₁ hxR) hy_lo
  have hy_le_x : y ≤ (x n : ℝ) :=
    hy_hi.trans (mul_le_of_le_one_left hxR.le hc₂.le)
  have hy₀_lt_y : y₀ n ≤ y := by
    have h1 : y₀ n / (x n : ℝ) < c₁ := lt_of_lt_of_le hys (min_le_left _ _)
    have h2 : y₀ n < c₁ * (x n : ℝ) := (div_lt_iff₀ hxR).mp h1
    exact h2.le.trans hy_lo
  have hy_le_z₀ : y ≤ z₀ n := by
    have h1 : y₀ n / (x n : ℝ) < 1 - c₂ := lt_of_lt_of_le hys (min_le_right _ _)
    have h2 : y₀ n < (1 - c₂) * (x n : ℝ) := (div_lt_iff₀ hxR).mp h1
    have h3 : c₂ * (x n : ℝ) < z₀ n := by rw [hz_eq]; linarith
    exact hy_hi.trans h3.le
  let u : ℝ := (A.realCount y : ℝ) / (A.realCount (x n) : ℝ)
  let t : ℝ := y / (x n : ℝ)
  let v : ℝ := ((B.realCount y : ℝ) / (B.realCount (x n) : ℝ)) / t
  let w : ℝ := (A.realCount (x n) * B.realCount (x n) : ℝ) / (x n : ℝ)
  have ht_ge : c₁ ≤ t := (le_div_iff₀ hxR).mpr hy_lo
  have ht_pos : 0 < t := lt_of_lt_of_le hc₁ ht_ge
  have hu_lo : (A.realCount (y₀ n) : ℝ) / (A.realCount (x n) : ℝ) ≤ u :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr (A.realCount_mono hy₀_lt_y)) haR.le
  have hu_hi : u ≤ (A.realCount (z₀ n) : ℝ) / (A.realCount (x n) : ℝ) :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr (A.realCount_mono hy_le_z₀)) haR.le
  have hz_near : |(A.realCount (z₀ n) : ℝ) / (A.realCount (x n) : ℝ) - 1 / 2| < 2 * δ := by
    have hsplit : (A.realCount (z₀ n) : ℝ) / (A.realCount (x n) : ℝ) - 1 / 2 =
        ((A.realCount (y₀ n) : ℝ) / (A.realCount (x n) : ℝ) - 1 / 2) +
          ((A.realCount (z₀ n) : ℝ) - (A.realCount (y₀ n) : ℝ)) / (A.realCount (x n) : ℝ) := by
      ring
    rw [hsplit]
    exact (abs_add_le _ _).trans_lt (by linarith [hAn, hzn])
  have hu_near : |u - 1 / 2| < 2 * δ := by
    rw [abs_lt] at hAn hz_near ⊢
    constructor <;> linarith
  have hv_near : |v - 1| < δ := by
    have hB_y := hBn y hy_pos.le hy_le_x
    have hv_eq : v - 1 = ((B.realCount y : ℝ) / (B.realCount (x n) : ℝ) - t) / t := by
      dsimp only [v, t]
      field_simp
    rw [hv_eq, abs_div, abs_of_pos ht_pos]
    exact (div_lt_iff₀ ht_pos).mpr
      (hB_y.trans_le ((mul_le_mul_of_nonneg_right ht_ge hδ_pos.le).trans_eq (mul_comm _ _)))
  have hu_bd : |u| ≤ 1 := by
    rw [abs_lt] at hu_near
    rw [abs_le]
    constructor <;> linarith
  have hv_bd : |v| ≤ 5 / 4 := by
    rw [abs_lt] at hv_near
    rw [abs_le]
    constructor <;> linarith
  have hw_bd : |w| ≤ 9 / 4 := by
    rw [abs_lt] at hln
    rw [abs_le]
    constructor <;> linarith
  have hprod_eq : (A.realCount y * B.realCount y : ℝ) / y = u * v * w := by
    dsimp only [u, v, t, w]
    simp only [Set.realCount_natCast] at haR hbR ⊢
    field_simp
  have herr_id : u * v * w - 1 =
      (u - 1 / 2) * v * w + (1 / 2) * (v - 1) * w + (1 / 2) * (w - 2) := by
    ring
  rw [hprod_eq, herr_id]
  have htri1 : |(u - 1 / 2) * v * w| ≤ (2 * δ) * (5 / 4) * (9 / 4) := by
    rw [abs_mul, abs_mul]
    exact mul_le_mul (mul_le_mul hu_near.le hv_bd (abs_nonneg _) (by positivity))
      hw_bd (abs_nonneg _) (by positivity)
  have htri2 : |(1 / 2 : ℝ) * (v - 1) * w| ≤ (1 / 2) * δ * (9 / 4) := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hv_near.le (by norm_num))
      hw_bd (abs_nonneg _) (by positivity)
  have htri3 : |(1 / 2 : ℝ) * (w - 2)| ≤ (1 / 2) * δ := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    exact mul_le_mul_of_nonneg_left hln.le (by norm_num)
  have htri_sum : |(u - 1 / 2) * v * w + (1 / 2) * (v - 1) * w + (1 / 2) * (w - 2)| ≤
      |(u - 1 / 2) * v * w| + |(1 / 2) * (v - 1) * w| + |(1 / 2) * (w - 2)| := by
    linarith [abs_add_le ((u - 1 / 2) * v * w) ((1 / 2) * (v - 1) * w),
      abs_add_le ((u - 1 / 2) * v * w + (1 / 2) * (v - 1) * w) ((1 / 2) * (w - 2))]
  linarith

private lemma theorem1_i_of_right_quarter_flat {A B : Set ℕ} (hAB : A.AreDisjointDiffSets B)
    {x : ℕ → ℕ} (hx_mono : StrictMono x) (hx_pos : ∀ n, 0 < x n)
    (hlim : Filter.Tendsto (fun n ↦ (A.realCount (x n) * B.realCount (x n) : ℝ) / (x n : ℝ))
      Filter.atTop (nhds 2))
    (hflat : IsQuarterFlat B x) {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : c₂ < 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in Filter.atTop, ∀ y : ℝ, c₁ * (x n : ℝ) ≤ y → y ≤ c₂ * (x n : ℝ) →
      |(A.realCount y * B.realCount y : ℝ) / y - 1| < ε := by
  have hsymm := theorem1_i_of_left_quarter_flat hAB.symm hx_mono hx_pos
    (by simpa [mul_comm] using hlim) hflat hc₁ hc₂ hε
  filter_upwards [hsymm] with n hn y hy_lo hy_hi
  simpa [mul_comm] using hn y hy_lo hy_hi

/-- For disjoint difference sets `A, B ⊆ ℕ` with `A(x n) * B(x n) / x n → 2` along a strictly
increasing positive sequence `x`, `(A(y) * B(y)) / y → 1` uniformly on `[c₁ * x n, c₂ * x n]`
whenever `0 < c₁ < c₂ < 1`. -/
theorem theorem1_i {A B : Set ℕ} (hAB : A.AreDisjointDiffSets B)
    {x : ℕ → ℕ} (hx_mono : StrictMono x) (hx_pos : ∀ n, 0 < x n)
    (hlim : Filter.Tendsto (fun n ↦ (A.realCount (x n) * B.realCount (x n) : ℝ) / (x n : ℝ))
      Filter.atTop (nhds 2)) :
    ∀ ⦃c₁ c₂ : ℝ⦄, 0 < c₁ → c₁ < c₂ → c₂ < 1 → ∀ ε > 0,
      ∀ᶠ n in Filter.atTop, ∀ y : ℝ, c₁ * (x n : ℝ) ≤ y → y ≤ c₂ * (x n : ℝ) →
        |(A.realCount y * B.realCount y : ℝ) / y - 1| < ε := by
  intro c₁ c₂ hc₁ _ hc₂ ε hε
  refine eventually_of_quarter_flat_subseq hAB hx_mono hx_pos hlim ?_ ?_
  · intro φ hφ hflat
    exact theorem1_i_of_left_quarter_flat hAB (hx_mono.comp hφ) (fun k ↦ hx_pos (φ k))
      (hlim.comp hφ.tendsto_atTop) hflat hc₁ hc₂ hε
  · intro φ hφ hflat
    exact theorem1_i_of_right_quarter_flat hAB (hx_mono.comp hφ) (fun k ↦ hx_pos (φ k))
      (hlim.comp hφ.tendsto_atTop) hflat hc₁ hc₂ hε

/-- Sequential version of interior linear convergence: any sequence `y : ℕ → ℝ` eventually lying
in `[c₁ * x n, c₂ * x n]` with `0 < c₁ < c₂ < 1` satisfies
`(A.realCount (y n) * B.realCount (y n) : ℝ) / y n → 1`. -/
theorem theorem1_i_seq {A B : Set ℕ} (hAB : A.AreDisjointDiffSets B)
    {x : ℕ → ℕ} (hx_mono : StrictMono x) (hx_pos : ∀ n, 0 < x n)
    (hlim : Filter.Tendsto (fun n ↦ (A.realCount (x n) * B.realCount (x n) : ℝ) / (x n : ℝ))
      Filter.atTop (nhds 2))
    {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₁₂ : c₁ < c₂) (hc₂ : c₂ < 1)
    {y : ℕ → ℝ}
    (hy : ∀ᶠ n in Filter.atTop, c₁ * (x n : ℝ) ≤ y n ∧ y n ≤ c₂ * (x n : ℝ)) :
    Filter.Tendsto (fun n ↦ (A.realCount (y n) * B.realCount (y n) : ℝ) / y n)
      Filter.atTop (nhds 1) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have huni := theorem1_i hAB hx_mono hx_pos hlim hc₁ hc₁₂ hc₂ ε hε
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (huni.and hy)
  refine ⟨N, fun n hn ↦ ?_⟩
  obtain ⟨hu, hlo, hhi⟩ := hN n hn
  simpa [Real.dist_eq] using hu (y n) hlo hhi

end InteriorGrowth

/-! ### 2. Upper-threshold stability on `(x n, 2 * x n)` -/

section UpperThresholdStability

private lemma ncard_Ioc_mul_ncard_le_missingSumCount {A B : Set ℕ}
    (hAB : A.AreDisjointDiffSets B) (X : ℕ) {c : ℝ} (hc1 : 1 ≤ c) (hc2 : c < 2) :
    ((A.realCount (c * (X : ℝ)) - A.realCount (X : ℝ) : ℕ) : ℝ) *
        (B.realCount ((2 - c) * (X : ℝ)) : ℝ) ≤
      (missingSumCount A B X : ℝ) := by
  have hxnn : (0 : ℝ) ≤ (X : ℝ) := Nat.cast_nonneg X
  let SA : Set ℕ := {a : ℕ | a ∈ A ∧ (X : ℝ) < (a : ℝ) ∧ (a : ℝ) ≤ c * (X : ℝ)}
  let SB : Set ℕ := {b : ℕ | b ∈ B ∧ (b : ℝ) ≤ (2 - c) * (X : ℝ)}
  let M : Set ℕ := {m : ℕ | m ≤ 2 * X ∧ ¬ ∃ a ∈ A, ∃ b ∈ B, a ≤ X ∧ b ≤ X ∧ a + b = m}
  have hfinM : M.Finite := (Set.finite_Iic (2 * X)).subset fun _ hm ↦ hm.1
  have hfinSA : SA.Finite := (Set.finite_Iic (2 * X)).subset fun a ha ↦ by
    have haR : (a : ℝ) ≤ ((2 * X : ℕ) : ℝ) := by
      push_cast
      exact ha.2.2.trans (by nlinarith)
    exact_mod_cast haR
  have hfinSB : SB.Finite := (Set.finite_Iic X).subset fun b hb ↦ by
    have hbR : (b : ℝ) ≤ (X : ℝ) := hb.2.trans (by nlinarith)
    exact_mod_cast hbR
  have hmap : Set.MapsTo (fun p : ℕ × ℕ ↦ p.1 + p.2) (SA ×ˢ SB) M := by
    rintro ⟨a, b⟩ ⟨⟨haA, ha_gt, ha_le⟩, ⟨hbB, hb_le⟩⟩
    refine ⟨?_, ?_⟩
    · have hsumR : ((a + b : ℕ) : ℝ) ≤ ((2 * X : ℕ) : ℝ) := by
        push_cast
        linarith
      exact_mod_cast hsumR
    · rintro ⟨a', ha', b', hb', ha'X, _, heq⟩
      have ha_eq : a' = a := (hAB ha' haA hb' hbB heq).1
      have ha'R : (a' : ℝ) ≤ (X : ℝ) := by exact_mod_cast ha'X
      rw [ha_eq] at ha'R
      linarith
  have hinj : Set.InjOn (fun p : ℕ × ℕ ↦ p.1 + p.2) (SA ×ˢ SB) := by
    refine (Set.areDisjointDiffSets_iff_injOn_add.mp hAB).mono ?_
    rintro ⟨a, b⟩ ⟨⟨haA, _⟩, ⟨hbB, _⟩⟩
    exact ⟨haA, hbB⟩
  have hle : (SA ×ˢ SB).ncard ≤ M.ncard := by
    have hinj_eq : (SA ×ˢ SB).ncard = ((fun p : ℕ × ℕ ↦ p.1 + p.2) '' (SA ×ˢ SB)).ncard :=
      Set.ncard_congr (fun p _ ↦ p.1 + p.2) (fun _ hp ↦ Set.mem_image_of_mem _ hp)
        (fun _ _ ha hb heq ↦ hinj ha hb heq) (by rintro m ⟨p, hp, rfl⟩; exact ⟨p, hp, rfl⟩)
    rw [hinj_eq]
    exact Set.ncard_le_ncard hmap.image_subset hfinM
  rw [Set.ncard_prod] at hle
  have hSA_eq : SA.ncard = A.realCount (c * (X : ℝ)) - A.realCount (X : ℝ) := by
    simpa [SA, Set.realCount_natCast] using
      (Set.realCount_sub_realCount_eq_ncard_Ioc A (by nlinarith : (X : ℝ) ≤ c * (X : ℝ))).symm
  have hSB_eq : SB.ncard = B.realCount ((2 - c) * (X : ℝ)) := by
    rw [Set.realCount_def]
  have hM_eq : M.ncard = missingSumCount A B X := (missingSumCount_def A B X).symm
  rw [hSA_eq, hSB_eq, hM_eq] at hle
  exact_mod_cast hle

private lemma tendsto_upper_ratio_one_of_left_quarter_flat {A B : Set ℕ}
    (hAB : A.AreDisjointDiffSets B) {x : ℕ → ℕ} (hx_mono : StrictMono x) (hx_pos : ∀ n, 0 < x n)
    (hlim : Filter.Tendsto (fun n ↦ (A.realCount (x n) * B.realCount (x n) : ℝ) / (x n : ℝ))
      Filter.atTop (nhds 2))
    (hflat : IsQuarterFlat A x) {c : ℝ} (hc1 : 1 < c) (hc2 : c < 2) :
    Filter.Tendsto (fun n ↦ (A.realCount (c * (x n : ℝ)) : ℝ) / (A.realCount (x n) : ℝ))
        Filter.atTop (nhds 1) ∧
      Filter.Tendsto (fun n ↦ (B.realCount (c * (x n : ℝ)) : ℝ) / (B.realCount (x n) : ℝ))
        Filter.atTop (nhds 1) := by
  let d : ℝ := 2 - c
  have hd_pos : 0 < d := sub_pos.mpr hc2
  have hd_lt1 : d < 1 := by dsimp only [d]; linarith
  obtain ⟨y₀, z₀, hyz, _, hy₀_div, hy₀_A, _, _, hB_uni⟩ :=
    proposition2_of_left_quarter_flat hAB hx_mono hx_pos hlim hflat
  have hA_ev := (tendsto_realCount_left_atTop hAB hx_mono hx_pos hlim) (Filter.Ici_mem_atTop 1)
  have hB_ev := (tendsto_realCount_right_atTop hAB hx_mono hx_pos hlim) (Filter.Ici_mem_atTop 1)
  have hy_small : ∀ᶠ n in Filter.atTop, y₀ n / (x n : ℝ) < min d (1 - d) :=
    hy₀_div (Iio_mem_nhds (lt_min hd_pos (sub_pos.mpr hd_lt1)))
  have hA_half : ∀ᶠ n in Filter.atTop,
      1 / 3 ≤ (A.realCount (y₀ n) : ℝ) / (A.realCount (x n) : ℝ) :=
    hy₀_A (Ici_mem_nhds (by norm_num : (1 / 3 : ℝ) < 1 / 2))
  have hB_near := hB_uni (d / 2) (by positivity)
  have hA_low : ∀ᶠ n in Filter.atTop,
      1 / 3 ≤ (A.realCount (d * (x n : ℝ)) : ℝ) / (A.realCount (x n) : ℝ) := by
    filter_upwards [hA_ev, hy_small, hA_half] with n ha hys hAh
    have hxR : (0 : ℝ) < (x n : ℝ) := by exact_mod_cast hx_pos n
    have haR : (0 : ℝ) < (A.realCount (x n) : ℝ) := by exact_mod_cast ha
    have h1 : y₀ n / (x n : ℝ) < d := lt_of_lt_of_le hys (min_le_left _ _)
    have hy₀_d : y₀ n ≤ d * (x n : ℝ) := ((div_lt_iff₀ hxR).mp h1).le
    have hmono : (A.realCount (y₀ n) : ℝ) / (A.realCount (x n) : ℝ) ≤
        (A.realCount (d * (x n : ℝ)) : ℝ) / (A.realCount (x n) : ℝ) :=
      div_le_div_of_nonneg_right (Nat.cast_le.mpr (A.realCount_mono hy₀_d)) haR.le
    exact hAh.trans hmono
  have hB_low : ∀ᶠ n in Filter.atTop,
      d / 2 ≤ (B.realCount (d * (x n : ℝ)) : ℝ) / (B.realCount (x n) : ℝ) := by
    filter_upwards [hyz, hy_small, hB_near] with n ⟨_, _, _, hz_eq⟩ hys hBn
    have hxR : (0 : ℝ) < (x n : ℝ) := by exact_mod_cast hx_pos n
    have h1 : y₀ n / (x n : ℝ) < d := lt_of_lt_of_le hys (min_le_left _ _)
    have h2 : y₀ n / (x n : ℝ) < 1 - d := lt_of_lt_of_le hys (min_le_right _ _)
    have hy₀_d : y₀ n < d * (x n : ℝ) := (div_lt_iff₀ hxR).mp h1
    have hd_z₀ : d * (x n : ℝ) < z₀ n := by
      have hy₀_lt : y₀ n < (1 - d) * (x n : ℝ) := (div_lt_iff₀ hxR).mp h2
      rw [hz_eq]; linarith
    have hbd := hBn (d * (x n : ℝ)) hy₀_d hd_z₀
    have hdiv : (d * (x n : ℝ)) / (x n : ℝ) = d := mul_div_cancel_right₀ d hxR.ne'
    rw [hdiv, abs_lt] at hbd
    linarith
  let δ₀ : ℝ := min (1 / 3) (d / 2)
  have hδ₀_pos : 0 < δ₀ := lt_min (by norm_num) (by positivity)
  have hm_A : Filter.Tendsto (fun n ↦ (missingSumCount A B (x n) : ℝ) / (x n : ℝ))
      Filter.atTop (nhds 0) := tendsto_missingSumCount_div hAB hx_mono hx_pos hlim
  have hm_B : Filter.Tendsto (fun n ↦ (missingSumCount B A (x n) : ℝ) / (x n : ℝ))
      Filter.atTop (nhds 0) :=
    tendsto_missingSumCount_div hAB.symm hx_mono hx_pos (by simpa [mul_comm] using hlim)
  have hlim_ge : ∀ᶠ n in Filter.atTop,
      1 ≤ (A.realCount (x n) * B.realCount (x n) : ℝ) / (x n : ℝ) :=
    hlim (Ici_mem_nhds (by norm_num : (1 : ℝ) < 2))
  have hdiffA_lim : Filter.Tendsto
      (fun n ↦ ((A.realCount (c * (x n : ℝ)) - A.realCount (x n) : ℕ) : ℝ) /
        (A.realCount (x n) : ℝ)) Filter.atTop (nhds 0) := by
    have hhi : Filter.Tendsto
        (fun n ↦ ((missingSumCount A B (x n) : ℝ) / (x n : ℝ)) / δ₀) Filter.atTop (nhds 0) := by
      simpa using hm_A.div_const δ₀
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hhi
      (Filter.Eventually.of_forall fun _ ↦ by positivity) ?_
    filter_upwards [hA_ev, hB_ev, hB_low, hlim_ge] with n ha hb hBl hl
    have hxR : (0 : ℝ) < (x n : ℝ) := by exact_mod_cast hx_pos n
    have haR : (0 : ℝ) < (A.realCount (x n) : ℝ) := by exact_mod_cast ha
    have hbR : (0 : ℝ) < (B.realCount (x n) : ℝ) := by exact_mod_cast hb
    have hB_ge : δ₀ ≤ (B.realCount (d * (x n : ℝ)) : ℝ) / (B.realCount (x n) : ℝ) :=
      (min_le_right _ _).trans hBl
    have hpack := ncard_Ioc_mul_ncard_le_missingSumCount hAB (x n) hc1.le hc2
    have hpack_div : ((A.realCount (c * (x n : ℝ)) - A.realCount (x n) : ℕ) : ℝ) /
        (A.realCount (x n) : ℝ) *
        ((B.realCount (d * (x n : ℝ)) : ℝ) / (B.realCount (x n) : ℝ)) *
        ((A.realCount (x n) * B.realCount (x n) : ℝ) / (x n : ℝ)) ≤
        (missingSumCount A B (x n) : ℝ) / (x n : ℝ) := by
      have heq : ((A.realCount (c * (x n : ℝ)) - A.realCount (x n) : ℕ) : ℝ) /
          (A.realCount (x n) : ℝ) *
          ((B.realCount (d * (x n : ℝ)) : ℝ) / (B.realCount (x n) : ℝ)) *
          ((A.realCount (x n) * B.realCount (x n) : ℝ) / (x n : ℝ)) =
          (((A.realCount (c * (x n : ℝ)) - A.realCount (x n) : ℕ) : ℝ) *
            (B.realCount (d * (x n : ℝ)) : ℝ)) / (x n : ℝ) := by
        simp only [Set.realCount_natCast] at haR hbR ⊢
        field_simp
      rw [heq]
      exact div_le_div_of_nonneg_right hpack hxR.le
    have hnn : 0 ≤ ((A.realCount (c * (x n : ℝ)) - A.realCount (x n) : ℕ) : ℝ) /
        (A.realCount (x n) : ℝ) := by positivity
    have hmul_ge : ((A.realCount (c * (x n : ℝ)) - A.realCount (x n) : ℕ) : ℝ) /
        (A.realCount (x n) : ℝ) * δ₀ ≤
        ((A.realCount (c * (x n : ℝ)) - A.realCount (x n) : ℕ) : ℝ) /
          (A.realCount (x n) : ℝ) *
          ((B.realCount (d * (x n : ℝ)) : ℝ) / (B.realCount (x n) : ℝ)) *
          ((A.realCount (x n) * B.realCount (x n) : ℝ) / (x n : ℝ)) := by
      have h1 : δ₀ * 1 ≤ ((B.realCount (d * (x n : ℝ)) : ℝ) / (B.realCount (x n) : ℝ)) *
          ((A.realCount (x n) * B.realCount (x n) : ℝ) / (x n : ℝ)) :=
        mul_le_mul hB_ge hl (by norm_num) (by positivity)
      rw [mul_one] at h1
      calc _ = ((A.realCount (c * (x n : ℝ)) - A.realCount (x n) : ℕ) : ℝ) /
            (A.realCount (x n) : ℝ) * δ₀ := rfl
        _ ≤ ((A.realCount (c * (x n : ℝ)) - A.realCount (x n) : ℕ) : ℝ) /
            (A.realCount (x n) : ℝ) *
            (((B.realCount (d * (x n : ℝ)) : ℝ) / (B.realCount (x n) : ℝ)) *
              ((A.realCount (x n) * B.realCount (x n) : ℝ) / (x n : ℝ))) :=
            mul_le_mul_of_nonneg_left h1 hnn
        _ = _ := by ring
    exact (le_div_iff₀ hδ₀_pos).mpr (hmul_ge.trans hpack_div)
  have hdiffB_lim : Filter.Tendsto
      (fun n ↦ ((B.realCount (c * (x n : ℝ)) - B.realCount (x n) : ℕ) : ℝ) /
        (B.realCount (x n) : ℝ)) Filter.atTop (nhds 0) := by
    have hhi : Filter.Tendsto
        (fun n ↦ ((missingSumCount B A (x n) : ℝ) / (x n : ℝ)) / δ₀) Filter.atTop (nhds 0) := by
      simpa using hm_B.div_const δ₀
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hhi
      (Filter.Eventually.of_forall fun _ ↦ by positivity) ?_
    filter_upwards [hA_ev, hB_ev, hA_low, hlim_ge] with n ha hb hAl hl
    have hxR : (0 : ℝ) < (x n : ℝ) := by exact_mod_cast hx_pos n
    have haR : (0 : ℝ) < (A.realCount (x n) : ℝ) := by exact_mod_cast ha
    have hbR : (0 : ℝ) < (B.realCount (x n) : ℝ) := by exact_mod_cast hb
    have hA_ge : δ₀ ≤ (A.realCount (d * (x n : ℝ)) : ℝ) / (A.realCount (x n) : ℝ) :=
      (min_le_left _ _).trans hAl
    have hpack := ncard_Ioc_mul_ncard_le_missingSumCount hAB.symm (x n) hc1.le hc2
    have hpack_div : ((B.realCount (c * (x n : ℝ)) - B.realCount (x n) : ℕ) : ℝ) /
        (B.realCount (x n) : ℝ) *
        ((A.realCount (d * (x n : ℝ)) : ℝ) / (A.realCount (x n) : ℝ)) *
        ((A.realCount (x n) * B.realCount (x n) : ℝ) / (x n : ℝ)) ≤
        (missingSumCount B A (x n) : ℝ) / (x n : ℝ) := by
      have heq : ((B.realCount (c * (x n : ℝ)) - B.realCount (x n) : ℕ) : ℝ) /
          (B.realCount (x n) : ℝ) *
          ((A.realCount (d * (x n : ℝ)) : ℝ) / (A.realCount (x n) : ℝ)) *
          ((A.realCount (x n) * B.realCount (x n) : ℝ) / (x n : ℝ)) =
          (((B.realCount (c * (x n : ℝ)) - B.realCount (x n) : ℕ) : ℝ) *
            (A.realCount (d * (x n : ℝ)) : ℝ)) / (x n : ℝ) := by
        simp only [Set.realCount_natCast] at haR hbR ⊢
        field_simp
      rw [heq]
      exact div_le_div_of_nonneg_right hpack hxR.le
    have hnn : 0 ≤ ((B.realCount (c * (x n : ℝ)) - B.realCount (x n) : ℕ) : ℝ) /
        (B.realCount (x n) : ℝ) := by positivity
    have hmul_ge : ((B.realCount (c * (x n : ℝ)) - B.realCount (x n) : ℕ) : ℝ) /
        (B.realCount (x n) : ℝ) * δ₀ ≤
        ((B.realCount (c * (x n : ℝ)) - B.realCount (x n) : ℕ) : ℝ) /
          (B.realCount (x n) : ℝ) *
          ((A.realCount (d * (x n : ℝ)) : ℝ) / (A.realCount (x n) : ℝ)) *
          ((A.realCount (x n) * B.realCount (x n) : ℝ) / (x n : ℝ)) := by
      have h1 : δ₀ * 1 ≤ ((A.realCount (d * (x n : ℝ)) : ℝ) / (A.realCount (x n) : ℝ)) *
          ((A.realCount (x n) * B.realCount (x n) : ℝ) / (x n : ℝ)) :=
        mul_le_mul hA_ge hl (by norm_num) (by positivity)
      rw [mul_one] at h1
      calc _ = ((B.realCount (c * (x n : ℝ)) - B.realCount (x n) : ℕ) : ℝ) /
            (B.realCount (x n) : ℝ) * δ₀ := rfl
        _ ≤ ((B.realCount (c * (x n : ℝ)) - B.realCount (x n) : ℕ) : ℝ) /
            (B.realCount (x n) : ℝ) *
            (((A.realCount (d * (x n : ℝ)) : ℝ) / (A.realCount (x n) : ℝ)) *
              ((A.realCount (x n) * B.realCount (x n) : ℝ) / (x n : ℝ))) :=
            mul_le_mul_of_nonneg_left h1 hnn
        _ = _ := by ring
    exact (le_div_iff₀ hδ₀_pos).mpr (hmul_ge.trans hpack_div)
  refine ⟨?_, ?_⟩
  · have ht := (tendsto_const_nhds (x := (1 : ℝ))).add hdiffA_lim
    rw [add_zero] at ht
    refine ht.congr' ?_
    filter_upwards [hA_ev] with n ha
    have ha1 : 0 < A.realCount (x n) := ha
    have haR : (A.realCount (x n) : ℝ) ≠ 0 := by exact_mod_cast ha1.ne'
    have hle : A.realCount (x n) ≤ A.realCount (c * (x n : ℝ)) :=
      A.realCount_mono (le_mul_of_one_le_left (Nat.cast_nonneg _) hc1.le)
    rw [Nat.cast_sub hle]
    field_simp
    ring
  · have ht := (tendsto_const_nhds (x := (1 : ℝ))).add hdiffB_lim
    rw [add_zero] at ht
    refine ht.congr' ?_
    filter_upwards [hB_ev] with n hb
    have hb1 : 0 < B.realCount (x n) := hb
    have hbR : (B.realCount (x n) : ℝ) ≠ 0 := by exact_mod_cast hb1.ne'
    have hle : B.realCount (x n) ≤ B.realCount (c * (x n : ℝ)) :=
      B.realCount_mono (le_mul_of_one_le_left (Nat.cast_nonneg _) hc1.le)
    rw [Nat.cast_sub hle]
    field_simp
    ring

private lemma theorem1_ii_of_left_quarter_flat {A B : Set ℕ} (hAB : A.AreDisjointDiffSets B)
    {x : ℕ → ℕ} (hx_mono : StrictMono x) (hx_pos : ∀ n, 0 < x n)
    (hlim : Filter.Tendsto (fun n ↦ (A.realCount (x n) * B.realCount (x n) : ℝ) / (x n : ℝ))
      Filter.atTop (nhds 2))
    (hflat : IsQuarterFlat A x) {c₃ c₄ : ℝ} (hc₃ : 1 < c₃) (hc₃₄ : c₃ < c₄) (hc₄ : c₄ < 2)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in Filter.atTop, ∀ y : ℝ, c₃ * (x n : ℝ) ≤ y → y ≤ c₄ * (x n : ℝ) →
      |(A.realCount y * B.realCount y : ℝ) / (x n : ℝ) - 2| < ε := by
  have hc₄_gt1 : 1 < c₄ := hc₃.trans hc₃₄
  obtain ⟨hA_one, hB_one⟩ :=
    tendsto_upper_ratio_one_of_left_quarter_flat hAB hx_mono hx_pos hlim hflat hc₄_gt1 hc₄
  have hA_ev := (tendsto_realCount_left_atTop hAB hx_mono hx_pos hlim) (Filter.Ici_mem_atTop 1)
  have hB_ev := (tendsto_realCount_right_atTop hAB hx_mono hx_pos hlim) (Filter.Ici_mem_atTop 1)
  have htop_lim : Filter.Tendsto
      (fun n ↦ (A.realCount (c₄ * (x n : ℝ)) * B.realCount (c₄ * (x n : ℝ)) : ℝ) / (x n : ℝ))
      Filter.atTop (nhds 2) := by
    have hmul := (hA_one.mul hB_one).mul hlim
    rw [one_mul, one_mul] at hmul
    refine hmul.congr' ?_
    filter_upwards [hA_ev, hB_ev] with n ha hb
    have ha1 : 0 < A.realCount (x n) := ha
    have hb1 : 0 < B.realCount (x n) := hb
    have haR : (A.realCount (x n) : ℝ) ≠ 0 := by exact_mod_cast ha1.ne'
    have hbR : (B.realCount (x n) : ℝ) ≠ 0 := by exact_mod_cast hb1.ne'
    have hxR : (x n : ℝ) ≠ 0 := by exact_mod_cast (hx_pos n).ne'
    simp only [Set.realCount_natCast] at haR hbR ⊢
    field_simp
  have hlo_ball : ∀ᶠ n in Filter.atTop,
      |(A.realCount (x n) * B.realCount (x n) : ℝ) / (x n : ℝ) - 2| < ε := by
    simpa [Real.dist_eq] using hlim (Metric.ball_mem_nhds 2 hε)
  have hhi_ball : ∀ᶠ n in Filter.atTop,
      |(A.realCount (c₄ * (x n : ℝ)) * B.realCount (c₄ * (x n : ℝ)) : ℝ) / (x n : ℝ) - 2| < ε := by
    simpa [Real.dist_eq] using htop_lim (Metric.ball_mem_nhds 2 hε)
  filter_upwards [hlo_ball, hhi_ball] with n hlo hhi y hy_lo hy_hi
  have hxnn : (0 : ℝ) ≤ (x n : ℝ) := Nat.cast_nonneg _
  have hx_le_y : (x n : ℝ) ≤ y := (le_mul_of_one_le_left hxnn hc₃.le).trans hy_lo
  have hA_lo : A.realCount (x n) ≤ A.realCount y := A.realCount_mono hx_le_y
  have hB_lo : B.realCount (x n) ≤ B.realCount y := B.realCount_mono hx_le_y
  have hA_hi : A.realCount y ≤ A.realCount (c₄ * (x n : ℝ)) := A.realCount_mono hy_hi
  have hB_hi : B.realCount y ≤ B.realCount (c₄ * (x n : ℝ)) := B.realCount_mono hy_hi
  have hprod_lo : (A.realCount (x n) * B.realCount (x n) : ℝ) / (x n : ℝ) ≤
      (A.realCount y * B.realCount y : ℝ) / (x n : ℝ) :=
    div_le_div_of_nonneg_right
      (by exact_mod_cast Nat.mul_le_mul hA_lo hB_lo) hxnn
  have hprod_hi : (A.realCount y * B.realCount y : ℝ) / (x n : ℝ) ≤
      (A.realCount (c₄ * (x n : ℝ)) * B.realCount (c₄ * (x n : ℝ)) : ℝ) / (x n : ℝ) :=
    div_le_div_of_nonneg_right
      (by exact_mod_cast Nat.mul_le_mul hA_hi hB_hi) hxnn
  rw [abs_lt] at hlo hhi ⊢
  constructor <;> linarith

private lemma theorem1_ii_of_right_quarter_flat {A B : Set ℕ} (hAB : A.AreDisjointDiffSets B)
    {x : ℕ → ℕ} (hx_mono : StrictMono x) (hx_pos : ∀ n, 0 < x n)
    (hlim : Filter.Tendsto (fun n ↦ (A.realCount (x n) * B.realCount (x n) : ℝ) / (x n : ℝ))
      Filter.atTop (nhds 2))
    (hflat : IsQuarterFlat B x) {c₃ c₄ : ℝ} (hc₃ : 1 < c₃) (hc₃₄ : c₃ < c₄) (hc₄ : c₄ < 2)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in Filter.atTop, ∀ y : ℝ, c₃ * (x n : ℝ) ≤ y → y ≤ c₄ * (x n : ℝ) →
      |(A.realCount y * B.realCount y : ℝ) / (x n : ℝ) - 2| < ε := by
  have hsymm := theorem1_ii_of_left_quarter_flat hAB.symm hx_mono hx_pos
    (by simpa [mul_comm] using hlim) hflat hc₃ hc₃₄ hc₄ hε
  filter_upwards [hsymm] with n hn y hy_lo hy_hi
  simpa [mul_comm] using hn y hy_lo hy_hi

/-- For disjoint difference sets `A, B ⊆ ℕ` with `A(x n) * B(x n) / x n → 2` along a strictly
increasing positive sequence `x`, `(A(y) * B(y)) / x n → 2` uniformly on `[c₃ * x n, c₄ * x n]`
whenever `1 < c₃ < c₄ < 2`. -/
theorem theorem1_ii {A B : Set ℕ} (hAB : A.AreDisjointDiffSets B)
    {x : ℕ → ℕ} (hx_mono : StrictMono x) (hx_pos : ∀ n, 0 < x n)
    (hlim : Filter.Tendsto (fun n ↦ (A.realCount (x n) * B.realCount (x n) : ℝ) / (x n : ℝ))
      Filter.atTop (nhds 2)) :
    ∀ ⦃c₃ c₄ : ℝ⦄, 1 < c₃ → c₃ < c₄ → c₄ < 2 → ∀ ε > 0,
      ∀ᶠ n in Filter.atTop, ∀ y : ℝ, c₃ * (x n : ℝ) ≤ y → y ≤ c₄ * (x n : ℝ) →
        |(A.realCount y * B.realCount y : ℝ) / (x n : ℝ) - 2| < ε := by
  intro c₃ c₄ hc₃ hc₃₄ hc₄ ε hε
  refine eventually_of_quarter_flat_subseq hAB hx_mono hx_pos hlim ?_ ?_
  · intro φ hφ hflat
    exact theorem1_ii_of_left_quarter_flat hAB (hx_mono.comp hφ) (fun k ↦ hx_pos (φ k))
      (hlim.comp hφ.tendsto_atTop) hflat hc₃ hc₃₄ hc₄ hε
  · intro φ hφ hflat
    exact theorem1_ii_of_right_quarter_flat hAB (hx_mono.comp hφ) (fun k ↦ hx_pos (φ k))
      (hlim.comp hφ.tendsto_atTop) hflat hc₃ hc₃₄ hc₄ hε

/-- Sequential version of upper-threshold stability: any sequence `y : ℕ → ℝ` eventually lying
in `[c₃ * x n, c₄ * x n]` with `1 < c₃ < c₄ < 2` satisfies
`(A.realCount (y n) * B.realCount (y n) : ℝ) / (x n : ℝ) → 2`. -/
theorem theorem1_ii_seq {A B : Set ℕ} (hAB : A.AreDisjointDiffSets B)
    {x : ℕ → ℕ} (hx_mono : StrictMono x) (hx_pos : ∀ n, 0 < x n)
    (hlim : Filter.Tendsto (fun n ↦ (A.realCount (x n) * B.realCount (x n) : ℝ) / (x n : ℝ))
      Filter.atTop (nhds 2))
    {c₃ c₄ : ℝ} (hc₃ : 1 < c₃) (hc₃₄ : c₃ < c₄) (hc₄ : c₄ < 2)
    {y : ℕ → ℝ}
    (hy : ∀ᶠ n in Filter.atTop, c₃ * (x n : ℝ) ≤ y n ∧ y n ≤ c₄ * (x n : ℝ)) :
    Filter.Tendsto (fun n ↦ (A.realCount (y n) * B.realCount (y n) : ℝ) / (x n : ℝ))
      Filter.atTop (nhds 2) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have huni := theorem1_ii hAB hx_mono hx_pos hlim hc₃ hc₃₄ hc₄ ε hε
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (huni.and hy)
  refine ⟨N, fun n hn ↦ ?_⟩
  obtain ⟨hu, hlo, hhi⟩ := hN n hn
  simpa [Real.dist_eq] using hu (y n) hlo hhi

end UpperThresholdStability

/-! ### 3. The doubled-threshold `3 / 2` upper bound -/

section DoubledThresholdUpperBound

private def quarterBlock (S : Set ℕ) (X : ℕ) (i : Fin 4) : Set ℕ :=
  match i with
  | 0 => {a ∈ S | (a : ℝ) ≤ (X : ℝ) / 2}
  | 1 => {a ∈ S | (X : ℝ) / 2 < (a : ℝ) ∧ (a : ℝ) ≤ (X : ℝ)}
  | 2 => {a ∈ S | (X : ℝ) < (a : ℝ) ∧ (a : ℝ) ≤ 3 * (X : ℝ) / 2}
  | 3 => {a ∈ S | 3 * (X : ℝ) / 2 < (a : ℝ) ∧ (a : ℝ) ≤ 2 * (X : ℝ)}

private lemma quarterBlock_subset (S : Set ℕ) (X : ℕ) (i : Fin 4) :
    quarterBlock S X i ⊆ S := by
  fin_cases i <;> exact fun _ h ↦ h.1

private lemma quarterBlock_finite (S : Set ℕ) (X : ℕ) (i : Fin 4) :
    (quarterBlock S X i).Finite := by
  refine (Set.finite_Iic (2 * X)).subset fun a ha ↦ ?_
  have hle : (a : ℝ) ≤ 2 * (X : ℝ) := by
    fin_cases i
    · linarith [ha.2, Nat.cast_nonneg (α := ℝ) X]
    · linarith [ha.2.2, Nat.cast_nonneg (α := ℝ) X]
    · linarith [ha.2.2, Nat.cast_nonneg (α := ℝ) X]
    · exact ha.2.2
  have hcast : (a : ℝ) ≤ ((2 * X : ℕ) : ℝ) := by push_cast; exact hle
  exact_mod_cast hcast

private lemma quarterBlock_pairwiseDisjoint (S : Set ℕ) (X : ℕ) :
    Pairwise (Function.onFun Disjoint (quarterBlock S X)) := by
  intro i j hij
  rw [Function.onFun, Set.disjoint_left]
  intro a ha1 ha2
  fin_cases i <;> fin_cases j <;> simp only [quarterBlock, Set.mem_ofPred_eq] at ha1 ha2
  all_goals first | exact absurd rfl hij | linarith

private lemma quarterBlock_ncard_eq (S : Set ℕ) (X : ℕ) :
    (quarterBlock S X 0).ncard = S.realCount ((X : ℝ) / 2) ∧
    (quarterBlock S X 1).ncard = S.realCount (X : ℝ) - S.realCount ((X : ℝ) / 2) ∧
    (quarterBlock S X 2).ncard = S.realCount (3 * (X : ℝ) / 2) - S.realCount (X : ℝ) ∧
    (quarterBlock S X 3).ncard = S.realCount (2 * (X : ℝ)) - S.realCount (3 * (X : ℝ) / 2) := by
  have hxnn : (0 : ℝ) ≤ (X : ℝ) := Nat.cast_nonneg X
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Set.realCount_def]; rfl
  · exact (Set.realCount_sub_realCount_eq_ncard_Ioc S (by linarith)).symm
  · exact (Set.realCount_sub_realCount_eq_ncard_Ioc S (by linarith)).symm
  · exact (Set.realCount_sub_realCount_eq_ncard_Ioc S (by linarith)).symm

private lemma quarterBlock_sum_two (S : Set ℕ) (X : ℕ) :
    (quarterBlock S X 0).ncard + (quarterBlock S X 1).ncard = S.natCount X := by
  have hxnn : (0 : ℝ) ≤ (X : ℝ) := Nat.cast_nonneg X
  obtain ⟨h0, h1, _, _⟩ := quarterBlock_ncard_eq S X
  have hmono : S.realCount ((X : ℝ) / 2) ≤ S.realCount (X : ℝ) :=
    S.realCount_mono (by linarith)
  rw [h0, h1, Nat.add_sub_of_le hmono, Set.realCount_natCast]

private lemma quarterBlock_sum_four (S : Set ℕ) (X : ℕ) :
    ∑ i : Fin 4, (quarterBlock S X i).ncard = S.natCount (2 * X) := by
  have hxnn : (0 : ℝ) ≤ (X : ℝ) := Nat.cast_nonneg X
  obtain ⟨h0, h1, h2, h3⟩ := quarterBlock_ncard_eq S X
  have hm1 : S.realCount ((X : ℝ) / 2) ≤ S.realCount (X : ℝ) := S.realCount_mono (by linarith)
  have hm2 : S.realCount (X : ℝ) ≤ S.realCount (3 * (X : ℝ) / 2) := S.realCount_mono (by linarith)
  have hm3 : S.realCount (3 * (X : ℝ) / 2) ≤ S.realCount (2 * (X : ℝ)) :=
    S.realCount_mono (by linarith)
  have h2x : S.realCount (2 * (X : ℝ)) = S.natCount (2 * X) := by
    rw [show 2 * (X : ℝ) = ((2 * X : ℕ) : ℝ) by push_cast; ring, Set.realCount_natCast]
  rw [Fin.sum_univ_four, h0, h1, h2, h3, h2x]
  omega

private lemma quarterBlock_sum_mem_Icc {A B : Set ℕ} {X : ℕ} {p : Fin 4 × Fin 4}
    (hp : p.1.1 + p.2.1 ≤ 4) {a b : ℕ}
    (ha : a ∈ quarterBlock A X p.1) (hb : b ∈ quarterBlock B X p.2) :
    a + b ∈ Set.Icc 0 (3 * X) := by
  rcases p with ⟨i, j⟩
  dsimp only at hp
  fin_cases i <;> fin_cases j <;> simp only [quarterBlock, Set.mem_ofPred_eq] at ha hb
  all_goals first
    | omega
    | (have hsumR : ((a + b : ℕ) : ℝ) ≤ ((3 * X : ℕ) : ℝ) := by
        push_cast; linarith [Nat.cast_nonneg (α := ℝ) X]
       exact ⟨Nat.zero_le _, by exact_mod_cast hsumR⟩)

private lemma quarterBlock_le_of_le_one {S : Set ℕ} {X a : ℕ} {i : Fin 4}
    (hi : i.1 ≤ 1) (ha : a ∈ quarterBlock S X i) : (a : ℝ) ≤ (X : ℝ) := by
  match i with
  | ⟨0, _⟩ =>
    simp only [quarterBlock, Set.mem_ofPred_eq] at ha
    linarith [Nat.cast_nonneg (α := ℝ) X]
  | ⟨1, _⟩ =>
    simp only [quarterBlock, Set.mem_ofPred_eq] at ha
    exact ha.2.2
  | ⟨2, _⟩ => have h : 2 ≤ 1 := hi; omega
  | ⟨3, _⟩ => have h : 3 ≤ 1 := hi; omega

private lemma quarterBlock_mem_Icc_of_two_le {S : Set ℕ} {X a : ℕ} {i : Fin 4}
    (hi : 2 ≤ i.1) (ha : a ∈ quarterBlock S X i) :
    (X : ℝ) ≤ (a : ℝ) ∧ (a : ℝ) ≤ 2 * (X : ℝ) := by
  match i with
  | ⟨0, _⟩ => have h : 2 ≤ 0 := hi; omega
  | ⟨1, _⟩ => have h : 2 ≤ 1 := hi; omega
  | ⟨2, _⟩ =>
    simp only [quarterBlock, Set.mem_ofPred_eq] at ha
    exact ⟨ha.2.1.le, by linarith [Nat.cast_nonneg (α := ℝ) X]⟩
  | ⟨3, _⟩ =>
    simp only [quarterBlock, Set.mem_ofPred_eq] at ha
    exact ⟨by linarith [Nat.cast_nonneg (α := ℝ) X], ha.2.2⟩

private lemma quarterBlock_diff_mem_Icc {A B : Set ℕ} {X : ℕ} {p : Fin 4 × Fin 4}
    (hp : (p.1.1 ≤ 1 ∧ p.2.1 ≤ 1) ∨ 5 ≤ p.1.1 + p.2.1) {a b : ℕ}
    (ha : a ∈ quarterBlock A X p.1) (hb : b ∈ quarterBlock B X p.2) :
    (a : ℤ) - (b : ℤ) ∈ Set.Icc (-(X : ℤ)) (X : ℤ) := by
  have hd_real : -(X : ℝ) ≤ (a : ℝ) - (b : ℝ) ∧ (a : ℝ) - (b : ℝ) ≤ (X : ℝ) := by
    rcases hp with ⟨hi, hj⟩ | hij
    · have haX := quarterBlock_le_of_le_one hi ha
      have hbX := quarterBlock_le_of_le_one hj hb
      constructor <;> linarith [Nat.cast_nonneg (α := ℝ) a, Nat.cast_nonneg (α := ℝ) b]
    · have hi2 : 2 ≤ p.1.1 := by have := p.2.isLt; omega
      have hj2 : 2 ≤ p.2.1 := by have := p.1.isLt; omega
      have haB := quarterBlock_mem_Icc_of_two_le hi2 ha
      have hbB := quarterBlock_mem_Icc_of_two_le hj2 hb
      constructor <;> linarith
  have hlo : (-(X : ℤ) : ℝ) ≤ ((a : ℤ) - (b : ℤ) : ℝ) := by push_cast; exact hd_real.1
  have hhi : ((a : ℤ) - (b : ℤ) : ℝ) ≤ ((X : ℤ) : ℝ) := by push_cast; exact hd_real.2
  exact ⟨by exact_mod_cast hlo, by exact_mod_cast hhi⟩

private lemma natCount_two_mul_prod_le {A B : Set ℕ} (hAB : A.AreDisjointDiffSets B) (X : ℕ) :
    A.natCount (2 * X) * B.natCount (2 * X) ≤ 3 * X + 1 + missingSumCount A B X := by
  let blkA := quarterBlock A X
  let blkB := quarterBlock B X
  let f : Fin 4 × Fin 4 → ℕ := fun p ↦ (blkA p.1).ncard * (blkB p.2).ncard
  let sSum : Finset (Fin 4 × Fin 4) := Finset.univ.filter fun p ↦ p.1.1 + p.2.1 ≤ 4
  let sG1 : Finset (Fin 4 × Fin 4) := Finset.univ.filter fun p ↦ p.1.1 ≤ 1 ∧ p.2.1 ≤ 1
  let sG3 : Finset (Fin 4 × Fin 4) := Finset.univ.filter fun p ↦ 5 ≤ p.1.1 + p.2.1
  let sDiff : Finset (Fin 4 × Fin 4) := sG1 ∪ sG3
  have hdisj_all : ((Finset.univ : Finset (Fin 4 × Fin 4)) : Set (Fin 4 × Fin 4)).PairwiseDisjoint
      fun p ↦ blkA p.1 ×ˢ blkB p.2 := by
    intro p _ q _ hpq
    rw [Function.onFun, Set.disjoint_left]
    rintro ⟨a, b⟩ ⟨ha1, hb1⟩ ⟨ha2, hb2⟩
    rcases ne_or_eq p.1 q.1 with h1 | h1
    · exact Set.disjoint_left.mp (quarterBlock_pairwiseDisjoint A X h1) ha1 ha2
    · have h2 : p.2 ≠ q.2 := fun h2 ↦ hpq (Prod.ext h1 h2)
      exact Set.disjoint_left.mp (quarterBlock_pairwiseDisjoint B X h2) hb1 hb2
  have hsum_le : ∑ p ∈ sSum, f p ≤ 3 * X + 1 := by
    have h := hAB.sum_ncard_mul_ncard_le_of_sum_mem_Icc (s := sSum)
      (S_A := fun p ↦ blkA p.1) (S_B := fun p ↦ blkB p.2)
      (fun p _ ↦ quarterBlock_subset A X p.1) (fun p _ ↦ quarterBlock_subset B X p.2)
      (fun p _ ↦ quarterBlock_finite A X p.1) (fun p _ ↦ quarterBlock_finite B X p.2)
      (hdisj_all.subset fun _ _ ↦ Finset.mem_coe.mpr (Finset.mem_univ _))
      (L := 0) (R := 3 * X) (Nat.zero_le _) fun p hp a ha b hb ↦
        quarterBlock_sum_mem_Icc (Finset.mem_filter.mp hp).2 ha hb
    simpa [f] using h
  have hdiff_le : ∑ p ∈ sDiff, f p ≤ 2 * X + 1 := by
    have h := hAB.sum_ncard_mul_ncard_le_of_diff_mem_Icc (s := sDiff)
      (S_A := fun p ↦ blkA p.1) (S_B := fun p ↦ blkB p.2)
      (fun p _ ↦ quarterBlock_subset A X p.1) (fun p _ ↦ quarterBlock_subset B X p.2)
      (fun p _ ↦ quarterBlock_finite A X p.1) (fun p _ ↦ quarterBlock_finite B X p.2)
      (hdisj_all.subset fun _ _ ↦ Finset.mem_coe.mpr (Finset.mem_univ _))
      (L := -(X : ℤ)) (R := (X : ℤ)) (by omega) fun p hp a ha b hb ↦ by
        have hp' : (p.1.1 ≤ 1 ∧ p.2.1 ≤ 1) ∨ 5 ≤ p.1.1 + p.2.1 := by
          rcases Finset.mem_union.mp hp with hp1 | hp3
          · exact Or.inl (Finset.mem_filter.mp hp1).2
          · exact Or.inr (Finset.mem_filter.mp hp3).2
        exact quarterBlock_diff_mem_Icc hp' ha hb
    have hcast : ((∑ p ∈ sDiff, f p : ℕ) : ℤ) ≤ ((2 * X + 1 : ℕ) : ℤ) := by
      push_cast
      have h' : (∑ p ∈ sDiff, (f p : ℤ)) ≤ (X : ℤ) - -(X : ℤ) + 1 := by simpa [f] using h
      omega
    exact_mod_cast hcast
  have hpart_all : Disjoint sSum sG3 ∧ sSum ∪ sG3 = Finset.univ := by
    constructor
    · rw [Finset.disjoint_left]
      intro p hp1 hp2
      simp only [sSum, sG3, Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
      omega
    · ext p
      simp only [sSum, sG3, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        iff_true]
      omega
  have hdisj_diff : Disjoint sG1 sG3 := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [sG1, sG3, Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
    omega
  have hsum_univ : ∑ p : Fin 4 × Fin 4, f p = A.natCount (2 * X) * B.natCount (2 * X) := by
    dsimp only [f]
    rw [Fintype.sum_prod_type (fun p : Fin 4 × Fin 4 ↦ (blkA p.1).ncard * (blkB p.2).ncard)]
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    rw [quarterBlock_sum_four A X, quarterBlock_sum_four B X]
  have hsum_G1 : ∑ p ∈ sG1, f p = A.natCount X * B.natCount X := by
    have hs : sG1 = ({0, 1} : Finset (Fin 4)) ×ˢ ({0, 1} : Finset (Fin 4)) := by
      ext ⟨i, j⟩
      fin_cases i <;> fin_cases j <;> simp [sG1]
    rw [hs, Finset.sum_product]
    dsimp only [f]
    simp only [Finset.sum_insert (by decide : (0 : Fin 4) ∉ ({1} : Finset (Fin 4))),
      Finset.sum_singleton, ← mul_add, ← add_mul]
    rw [quarterBlock_sum_two A X, quarterBlock_sum_two B X]
  have hsplit_all : ∑ p : Fin 4 × Fin 4, f p = ∑ p ∈ sSum, f p + ∑ p ∈ sG3, f p := by
    rw [← hpart_all.2, Finset.sum_union hpart_all.1]
  have hsplit_diff : ∑ p ∈ sDiff, f p = ∑ p ∈ sG1, f p + ∑ p ∈ sG3, f p :=
    Finset.sum_union hdisj_diff
  have hmiss := missingSumCount_eq_sub hAB X
  have hprod_le := hAB.natCount_mul_natCount_le X
  omega

/-- Doubled-threshold eventual upper bound: under `A(x n) * B(x n) / x n → 2`, for every
`ε > 0`, eventually `(A.realCount (2 * x n) * B.realCount (2 * x n) : ℝ) / (2 * x n) ≤ 3 / 2 + ε`.
-/
theorem theorem1_iii_eventually_le {A B : Set ℕ} (hAB : A.AreDisjointDiffSets B)
    {x : ℕ → ℕ} (hx_mono : StrictMono x) (hx_pos : ∀ n, 0 < x n)
    (hlim : Filter.Tendsto (fun n ↦ (A.realCount (x n) * B.realCount (x n) : ℝ) / (x n : ℝ))
      Filter.atTop (nhds 2)) :
    ∀ ε > 0, ∀ᶠ n in Filter.atTop,
      (A.realCount (2 * x n : ℝ) * B.realCount (2 * x n : ℝ) : ℝ) / (2 * (x n : ℝ)) ≤
        3 / 2 + ε := by
  intro ε hε
  have hm := tendsto_missingSumCount_div hAB hx_mono hx_pos hlim
  have hinv : Filter.Tendsto (fun n ↦ (1 : ℝ) / (x n : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hx_mono.tendsto_atTop)
  have hm_ev := hm (Metric.ball_mem_nhds 0 (by positivity : 0 < ε))
  have hinv_ev := hinv (Metric.ball_mem_nhds 0 (by positivity : 0 < ε))
  filter_upwards [hm_ev, hinv_ev] with n hmn hin
  have hxR : (0 : ℝ) < (x n : ℝ) := by exact_mod_cast hx_pos n
  rw [Set.mem_preimage, Metric.mem_ball, Real.dist_eq, sub_zero,
    abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) hxR.le)] at hmn
  rw [Set.mem_preimage, Metric.mem_ball, Real.dist_eq, sub_zero,
    abs_of_nonneg (div_nonneg zero_le_one hxR.le)] at hin
  have hnat := natCount_two_mul_prod_le hAB (x n)
  have hreal : (A.realCount (2 * x n : ℝ) * B.realCount (2 * x n : ℝ) : ℝ) ≤
      3 * (x n : ℝ) + 1 + (missingSumCount A B (x n) : ℝ) := by
    have hrew : (A.realCount (2 * x n : ℝ) * B.realCount (2 * x n : ℝ) : ℝ) =
        (A.natCount (2 * x n) : ℝ) * (B.natCount (2 * x n) : ℝ) := by
      rw [show 2 * (x n : ℝ) = ((2 * x n : ℕ) : ℝ) by push_cast; ring,
        Set.realCount_natCast, Set.realCount_natCast]
    rw [hrew]
    have hle' : ((A.natCount (2 * x n) * B.natCount (2 * x n) : ℕ) : ℝ) ≤
        ((3 * x n + 1 + missingSumCount A B (x n) : ℕ) : ℝ) := by
      exact_mod_cast hnat
    push_cast at hle'
    exact hle'
  have hdiv := div_le_div_of_nonneg_right hreal (by positivity : 0 ≤ 2 * (x n : ℝ))
  have hrhs : (3 * (x n : ℝ) + 1 + (missingSumCount A B (x n) : ℝ)) / (2 * (x n : ℝ)) =
      3 / 2 + ((1 : ℝ) / (x n : ℝ) + (missingSumCount A B (x n) : ℝ) / (x n : ℝ)) / 2 := by
    field_simp
    ring
  linarith

/-- Doubled-threshold `limsup` upper bound: for disjoint difference sets `A, B ⊆ ℕ` with
`A(x n) * B(x n) / x n → 2`,
`Filter.limsup (fun n ↦ (A.realCount (2 * x n) * B.realCount (2 * x n)) / (2 * x n)) atTop ≤ 3 / 2`.
-/
theorem theorem1_iii_limsup_le {A B : Set ℕ} (hAB : A.AreDisjointDiffSets B)
    {x : ℕ → ℕ} (hx_mono : StrictMono x) (hx_pos : ∀ n, 0 < x n)
    (hlim : Filter.Tendsto (fun n ↦ (A.realCount (x n) * B.realCount (x n) : ℝ) / (x n : ℝ))
      Filter.atTop (nhds 2)) :
    Filter.limsup
      (fun n ↦ (A.realCount (2 * x n : ℝ) * B.realCount (2 * x n : ℝ) : ℝ) / (2 * (x n : ℝ)))
      Filter.atTop ≤ 3 / 2 := by
  let u : ℕ → ℝ := fun n ↦
    (A.realCount (2 * x n : ℝ) * B.realCount (2 * x n : ℝ) : ℝ) / (2 * (x n : ℝ))
  have hbd : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop u := by
    refine Filter.isBoundedUnder_of_eventually_le (a := 3 / 2 + 1) ?_
    exact theorem1_iii_eventually_le hAB hx_mono hx_pos hlim 1 one_pos
  have hcb : Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop u :=
    (Filter.isBoundedUnder_of ⟨0, fun n ↦ by dsimp only [u]; positivity⟩).isCobounded_le
  rw [Filter.limsup_le_iff' hcb hbd]
  intro r hr
  have hev := theorem1_iii_eventually_le hAB hx_mono hx_pos hlim (r - 3 / 2) (sub_pos.mpr hr)
  filter_upwards [hev] with n hn
  linarith

end DoubledThresholdUpperBound

/-! ### 4. Sharpness of the `3 / 2` constant via mixed-radix Cantor sets -/

section SharpnessWitness

private def sharpRadix (i : ℕ) : ℕ :=
  2 * Nat.factorial (i + 2)

private lemma four_le_sharpRadix (i : ℕ) : 4 ≤ sharpRadix i := by
  have hfac : 2 ≤ Nat.factorial (i + 2) := by
    simpa [Nat.factorial_two] using Nat.factorial_le (by omega : 2 ≤ i + 2)
  dsimp only [sharpRadix]
  omega

private lemma two_le_sharpRadix (i : ℕ) : 2 ≤ sharpRadix i :=
  le_trans (by decide) (four_le_sharpRadix i)

private lemma three_le_sharpRadix (i : ℕ) : 3 ≤ sharpRadix i :=
  le_trans (by decide) (four_le_sharpRadix i)

private lemma self_le_sharpRadix (i : ℕ) : i + 2 ≤ sharpRadix i := by
  have hfac : i + 2 ≤ Nat.factorial (i + 2) := Nat.self_le_factorial (i + 2)
  dsimp only [sharpRadix]
  omega

private lemma prod_even_mul_prod_odd (m : ℕ → ℕ) (k : ℕ) :
    (∏ i ∈ Finset.range k, m (2 * i)) * (∏ i ∈ Finset.range k, m (2 * i + 1)) =
      Nat.mixedRadixProd m (2 * k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ, Finset.prod_range_succ,
      show 2 * (k + 1) = (2 * k + 1) + 1 by omega,
      Nat.mixedRadixProd_succ, Nat.mixedRadixProd_succ, ← ih]
    ring

/-- Sharpness of the doubled-threshold bound: there exist disjoint difference sets `A, B ⊆ ℕ` and
a strictly increasing positive sequence `y : ℕ → ℕ` with `A(y n) * B(y n) / y n → 2` and
`A(2 * y n) * B(2 * y n) / (2 * y n) → 3 / 2`. -/
theorem theorem1_iii_sharp :
    ∃ (A B : Set ℕ) (y : ℕ → ℕ),
      A.AreDisjointDiffSets B ∧ StrictMono y ∧ (∀ n, 0 < y n) ∧
      Filter.Tendsto (fun n ↦ (A.realCount (y n) * B.realCount (y n) : ℝ) / (y n : ℝ))
        Filter.atTop (nhds 2) ∧
      Filter.Tendsto (fun n ↦ (A.realCount (2 * y n) * B.realCount (2 * y n) : ℝ) / (2 * (y n : ℝ)))
        Filter.atTop (nhds (3 / 2)) := by
  let A : Set ℕ := Set.mixedRadixEvenSet sharpRadix
  let B : Set ℕ := Set.mixedRadixOddSet sharpRadix
  let y : ℕ → ℕ := fun k ↦
    Nat.mixedRadixEvenPrefixMax sharpRadix (k + 1) + Nat.mixedRadixProd sharpRadix (2 * (k + 1))
  have hm2 : ∀ i, 2 ≤ sharpRadix i := two_le_sharpRadix
  have hm_pos : ∀ i, 0 < sharpRadix i := fun i ↦ lt_of_lt_of_le (by decide) (hm2 i)
  have hAB : A.AreDisjointDiffSets B := Set.areDisjointDiffSets_mixedRadixEvenSet_oddSet hm2
  have hy_pos : ∀ k, 0 < y k := fun k ↦
    lt_of_lt_of_le (Nat.mixedRadixProd_pos fun i _ ↦ hm_pos i) (Nat.le_add_left _ _)
  have hy_mono : StrictMono y := by
    refine strictMono_nat_of_lt_succ fun k ↦ ?_
    have hN_lt : Nat.mixedRadixEvenPrefixMax sharpRadix (k + 1) <
        Nat.mixedRadixProd sharpRadix (2 * (k + 1) - 1) :=
      Nat.mixedRadixEvenPrefixMax_lt_mixedRadixProd_pred hm2 (Nat.succ_pos k)
    have hP_le : Nat.mixedRadixProd sharpRadix (2 * (k + 1) - 1) ≤
        Nat.mixedRadixProd sharpRadix (2 * (k + 1)) :=
      Nat.mixedRadixProd_mono (fun i ↦ Nat.one_le_of_lt (hm2 i)) (by omega)
    have hy_lt : y k < 2 * Nat.mixedRadixProd sharpRadix (2 * (k + 1)) := by
      dsimp only [y]; omega
    have hstep_ge : 16 * Nat.mixedRadixProd sharpRadix (2 * (k + 1)) ≤
        Nat.mixedRadixProd sharpRadix (2 * (k + 2)) := by
      rw [show 2 * (k + 2) = 2 * (k + 1) + 1 + 1 by omega,
        Nat.mixedRadixProd_succ, Nat.mixedRadixProd_succ]
      have h1 := four_le_sharpRadix (2 * (k + 1))
      have h2 := four_le_sharpRadix (2 * (k + 1) + 1)
      have hmul : 16 ≤ sharpRadix (2 * (k + 1)) * sharpRadix (2 * (k + 1) + 1) :=
        Nat.mul_le_mul h1 h2
      calc 16 * Nat.mixedRadixProd sharpRadix (2 * (k + 1))
          = Nat.mixedRadixProd sharpRadix (2 * (k + 1)) * 16 := mul_comm _ _
        _ ≤ Nat.mixedRadixProd sharpRadix (2 * (k + 1)) *
              (sharpRadix (2 * (k + 1)) * sharpRadix (2 * (k + 1) + 1)) :=
            Nat.mul_le_mul_left _ hmul
        _ = Nat.mixedRadixProd sharpRadix (2 * (k + 1)) * sharpRadix (2 * (k + 1)) *
              sharpRadix (2 * (k + 1) + 1) := by ring
    have hP_pos : 0 < Nat.mixedRadixProd sharpRadix (2 * (k + 1)) :=
      Nat.mixedRadixProd_pos fun i _ ↦ hm_pos i
    have hy_next : Nat.mixedRadixProd sharpRadix (2 * (k + 2)) ≤ y (k + 1) := Nat.le_add_left _ _
    omega
  have h_ratio : Filter.Tendsto
      (fun k ↦ (y k : ℝ) / (Nat.mixedRadixProd sharpRadix (2 * (k + 1)) : ℝ))
      Filter.atTop (nhds 1) := by
    have hm_top : Filter.Tendsto (fun k ↦ (sharpRadix (2 * k + 1) : ℝ))
        Filter.atTop Filter.atTop := by
      rw [Filter.tendsto_atTop_atTop]
      intro M
      obtain ⟨K, hK⟩ := exists_nat_ge M
      refine ⟨K, fun k hk ↦ hK.trans ?_⟩
      exact_mod_cast (by have := self_le_sharpRadix (2 * k + 1); omega : K ≤ sharpRadix (2 * k + 1))
    have hhi : Filter.Tendsto (fun k ↦ (1 : ℝ) + 1 / (sharpRadix (2 * k + 1) : ℝ))
        Filter.atTop (nhds 1) := by
      simpa only [add_zero] using
        (tendsto_const_nhds (x := (1 : ℝ))).add (tendsto_const_nhds.div_atTop hm_top)
    have hP_pos : ∀ k, (0 : ℝ) < (Nat.mixedRadixProd sharpRadix (2 * (k + 1)) : ℝ) := fun k ↦ by
      exact_mod_cast Nat.mixedRadixProd_pos fun i _ ↦ hm_pos i
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hhi
      (fun k ↦ ?_) (fun k ↦ ?_)
    · rw [one_le_div₀ (hP_pos k)]
      exact_mod_cast (Nat.le_add_left _ _ :
        Nat.mixedRadixProd sharpRadix (2 * (k + 1)) ≤ y k)
    · have hP'_pos : (0 : ℝ) < (Nat.mixedRadixProd sharpRadix (2 * k + 1) : ℝ) := by
        exact_mod_cast Nat.mixedRadixProd_pos fun i _ ↦ hm_pos i
      have hm_k : (0 : ℝ) < (sharpRadix (2 * k + 1) : ℝ) := by
        exact_mod_cast hm_pos (2 * k + 1)
      have hP_succ : (Nat.mixedRadixProd sharpRadix (2 * (k + 1)) : ℝ) =
          (Nat.mixedRadixProd sharpRadix (2 * k + 1) : ℝ) * (sharpRadix (2 * k + 1) : ℝ) := by
        have hnat : Nat.mixedRadixProd sharpRadix (2 * (k + 1)) =
            Nat.mixedRadixProd sharpRadix (2 * k + 1) * sharpRadix (2 * k + 1) := by
          rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, Nat.mixedRadixProd_succ]
        exact_mod_cast hnat
      have hN_lt : (Nat.mixedRadixEvenPrefixMax sharpRadix (k + 1) : ℝ) ≤
          (Nat.mixedRadixProd sharpRadix (2 * k + 1) : ℝ) := by
        have hlt := Nat.mixedRadixEvenPrefixMax_lt_mixedRadixProd_pred hm2 (Nat.succ_pos k)
        rw [show 2 * (k + 1) - 1 = 2 * k + 1 by omega] at hlt
        exact_mod_cast hlt.le
      have hy_eq : (y k : ℝ) = (Nat.mixedRadixEvenPrefixMax sharpRadix (k + 1) : ℝ) +
          (Nat.mixedRadixProd sharpRadix (2 * (k + 1)) : ℝ) := by
        dsimp only [y]; push_cast; rfl
      rw [hy_eq, add_div, div_self (hP_pos k).ne', add_comm _ (1 : ℝ), add_le_add_iff_left,
        hP_succ, div_le_div_iff₀ (by positivity) hm_k, one_mul]
      exact mul_le_mul_of_nonneg_right hN_lt hm_k.le
  have hlim1 : Filter.Tendsto (fun n ↦ (A.realCount (y n) * B.realCount (y n) : ℝ) / (y n : ℝ))
      Filter.atTop (nhds 2) := by
    have hdiv : Filter.Tendsto
        (fun k ↦ (2 : ℝ) / ((y k : ℝ) / (Nat.mixedRadixProd sharpRadix (2 * (k + 1)) : ℝ)))
        Filter.atTop (nhds ((2 : ℝ) / 1)) := tendsto_const_nhds.div h_ratio one_ne_zero
    rw [div_one] at hdiv
    refine hdiv.congr fun k ↦ ?_
    have hA_cnt : A.realCount (y k) = 2 * ∏ i ∈ Finset.range (k + 1), sharpRadix (2 * i) := by
      rw [Set.realCount_natCast]
      exact Set.natCount_mixedRadixEvenSet_prefixMax_add_prod hm2 (k + 1)
    have hB_cnt : B.realCount (y k) = ∏ i ∈ Finset.range (k + 1), sharpRadix (2 * i + 1) := by
      rw [Set.realCount_natCast]
      exact Set.natCount_mixedRadixOddSet_prefixMax_add_prod hm2 (k + 1)
    have hprod_nat : A.realCount (y k) * B.realCount (y k) =
        2 * Nat.mixedRadixProd sharpRadix (2 * (k + 1)) := by
      rw [hA_cnt, hB_cnt, mul_assoc, prod_even_mul_prod_odd]
    have hprod_real : (A.realCount (y k) * B.realCount (y k) : ℝ) =
        2 * (Nat.mixedRadixProd sharpRadix (2 * (k + 1)) : ℝ) := by
      have : ((A.realCount (y k) * B.realCount (y k) : ℕ) : ℝ) =
          ((2 * Nat.mixedRadixProd sharpRadix (2 * (k + 1)) : ℕ) : ℝ) := by
        exact_mod_cast hprod_nat
      push_cast at this
      exact this
    have hP_pos : (Nat.mixedRadixProd sharpRadix (2 * (k + 1)) : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.mixedRadixProd_pos fun i _ ↦ hm_pos i).ne'
    have hy_ne : (y k : ℝ) ≠ 0 := by exact_mod_cast (hy_pos k).ne'
    rw [hprod_real]
    field_simp
  have hlim2 : Filter.Tendsto
      (fun n ↦ (A.realCount (2 * y n) * B.realCount (2 * y n) : ℝ) / (2 * (y n : ℝ)))
      Filter.atTop (nhds (3 / 2)) := by
    have hdiv : Filter.Tendsto
        (fun k ↦ (3 / 2 : ℝ) / ((y k : ℝ) / (Nat.mixedRadixProd sharpRadix (2 * (k + 1)) : ℝ)))
        Filter.atTop (nhds ((3 / 2 : ℝ) / 1)) := tendsto_const_nhds.div h_ratio one_ne_zero
    rw [div_one] at hdiv
    refine hdiv.congr fun k ↦ ?_
    have hmk : 3 ≤ sharpRadix (2 * (k + 1)) := three_le_sharpRadix (2 * (k + 1))
    have hA_cnt : A.realCount (2 * y k) =
        3 * ∏ i ∈ Finset.range (k + 1), sharpRadix (2 * i) := by
      rw [show (2 : ℝ) * (y k : ℝ) = ((2 * y k : ℕ) : ℝ) by push_cast; ring,
        Set.realCount_natCast]
      exact Set.natCount_mixedRadixEvenSet_two_mul_prefixMax_add_prod hm2 hmk
    have hB_cnt : B.realCount (2 * y k) =
        ∏ i ∈ Finset.range (k + 1), sharpRadix (2 * i + 1) := by
      rw [show (2 : ℝ) * (y k : ℝ) = ((2 * y k : ℕ) : ℝ) by push_cast; ring,
        Set.realCount_natCast]
      exact Set.natCount_mixedRadixOddSet_two_mul_prefixMax_add_prod hm2 hmk
    have hprod_nat : A.realCount (2 * y k) * B.realCount (2 * y k) =
        3 * Nat.mixedRadixProd sharpRadix (2 * (k + 1)) := by
      rw [hA_cnt, hB_cnt, mul_assoc, prod_even_mul_prod_odd]
    have hprod_real : (A.realCount (2 * y k) * B.realCount (2 * y k) : ℝ) =
        3 * (Nat.mixedRadixProd sharpRadix (2 * (k + 1)) : ℝ) := by
      have : ((A.realCount (2 * y k) * B.realCount (2 * y k) : ℕ) : ℝ) =
          ((3 * Nat.mixedRadixProd sharpRadix (2 * (k + 1)) : ℕ) : ℝ) := by
        exact_mod_cast hprod_nat
      push_cast at this
      exact this
    have hP_pos : (Nat.mixedRadixProd sharpRadix (2 * (k + 1)) : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.mixedRadixProd_pos fun i _ ↦ hm_pos i).ne'
    have hy_ne : (y k : ℝ) ≠ 0 := by exact_mod_cast (hy_pos k).ne'
    rw [hprod_real]
    field_simp
  exact ⟨A, B, y, hAB, hy_mono, hy_pos, hlim1, hlim2⟩

/-- Sharpness of the doubled-threshold `limsup` bound: there exist disjoint difference sets
`A, B ⊆ ℕ` and a strictly increasing positive sequence `y : ℕ → ℕ` with
`A(y n) * B(y n) / y n → 2` and
`Filter.limsup (fun n ↦ (A.realCount (2 * y n) * B.realCount (2 * y n)) / (2 * y n)) atTop = 3 / 2`.
-/
theorem theorem1_iii_sharp_limsup :
    ∃ (A B : Set ℕ) (y : ℕ → ℕ),
      A.AreDisjointDiffSets B ∧ StrictMono y ∧ (∀ n, 0 < y n) ∧
      Filter.Tendsto (fun n ↦ (A.realCount (y n) * B.realCount (y n) : ℝ) / (y n : ℝ))
        Filter.atTop (nhds 2) ∧
      Filter.limsup
        (fun n ↦ (A.realCount (2 * y n) * B.realCount (2 * y n) : ℝ) / (2 * (y n : ℝ)))
        Filter.atTop = 3 / 2 := by
  obtain ⟨A, B, y, hAB, hy_mono, hy_pos, hlim1, hlim2⟩ := theorem1_iii_sharp
  exact ⟨A, B, y, hAB, hy_mono, hy_pos, hlim1, hlim2.limsup_eq⟩

end SharpnessWitness

end Papers.arxiv_2208_11357
