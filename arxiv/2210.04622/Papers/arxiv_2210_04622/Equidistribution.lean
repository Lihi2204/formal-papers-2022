module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Raghavendra N. Bhat, "Sequences, Series and Uniform distribution of Square-Prime numbers",
arXiv:2210.04622, https://arxiv.org/abs/2210.04622. Original paper copyright (c) 2022
Raghavendra N. Bhat, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode, Section 5).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Mathlib.Data.Set.Card
public import Papers.arxiv_2210_04622.Counting

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Equidistribution of Normalized Square-Prime Sequences (Section 2)

This module formalizes Section 2 of `main.tex` (arXiv:2210.04622):

- `spScaledFinset`: the finite sets $U_j = \{sp_1/j, \dots, sp_{n_j}/j\} \subset (0, 1)$
  of SP numbers strictly less than $j$ normalized by $j$.
- `IsUnnormalizedUniformlyDistributed`: the literal definition printed on line 43 of
  `main.tex`, which omits the denominator $\# U_j = SP(j)$.
- `not_isUnnormalizedUniformlyDistributed_spScaledFinset`: refutation showing that $U$ does
  not satisfy the unnormalized condition (for $(\alpha, \beta) = (0, 1)$, $\#(U_j \cap (0, 1)) =
  SP(j) \to +\infty \neq 1$).
- `IsNormalizedUniformlyDistributed`: the standard normalized uniform distribution condition
  $\#(U_j \cap (\alpha, \beta)) / \# U_j \to \beta - \alpha$ used in the proof of Theorem 2.1.
- `isNormalizedUniformlyDistributed_spScaledFinset` and
  `tendsto_spScaledFinset_ncard_Icc_div`: proofs that $U$ is uniformly distributed on both
  open intervals $(\alpha, \beta)$ and closed intervals $[\alpha, \beta]$ for all
  $0 \le \alpha \le \beta \le 1$.

## Main declarations

- `spScaledFinset`, `mem_spScaledFinset`, `spScaledFinset_subset_Ioo`,
  `card_spScaledFinset`
- `IsUnnormalizedUniformlyDistributed`,
  `not_isUnnormalizedUniformlyDistributed_spScaledFinset`
- `IsNormalizedUniformlyDistributed`, `isNormalizedUniformlyDistributed_spScaledFinset`,
  `tendsto_spScaledFinset_ncard_Icc_div`

## Source correspondence

- `main.tex` (arXiv:2210.04622), Section 2 (lines 41–59,
  `Theorem 2.1`).

## Formalization Notes

- Line 43 of `main.tex` omits the normalizing denominator $\#U_j$ in the limit defining uniform
  distribution (`#{k ∈ (α, β) | k ∈ U_j}` instead of `#{k ∈ (α, β) | k ∈ U_j} / #U_j`), whereas
  line 48 divides by $SP(j) = \#U_j$. Refuted by
  `not_isUnnormalizedUniformlyDistributed_spScaledFinset` and repaired by
  `isNormalizedUniformlyDistributed_spScaledFinset`.
-/

@[expose] public section

open Filter Finset
open scoped Topology

namespace Papers.arxiv_2210_04622

/-! ### 1. The Scaled SP Sequence `U_j` -/

/-- The finite set `U_j = {s / j | s < j, s SP} ⊂ (0, 1)`. -/
noncomputable def spScaledFinset (j : ℕ) : Finset ℝ :=
  (spBelowFinset j).image (fun s : ℕ ↦ (s : ℝ) / (j : ℝ))

lemma spScaledFinset_def (j : ℕ) :
    spScaledFinset j = (spBelowFinset j).image (fun s : ℕ ↦ (s : ℝ) / (j : ℝ)) :=
  rfl

@[simp, grind =]
theorem mem_spScaledFinset {j : ℕ} {x : ℝ} :
    x ∈ spScaledFinset j ↔ ∃ s < j, IsSquarePrime s ∧ (s : ℝ) / (j : ℝ) = x := by
  simp only [spScaledFinset, Finset.mem_image, mem_spBelowFinset]
  exact ⟨fun ⟨s, ⟨hs1, hs2⟩, heq⟩ ↦ ⟨s, hs1, hs2, heq⟩,
    fun ⟨s, hs1, hs2, heq⟩ ↦ ⟨s, ⟨hs1, hs2⟩, heq⟩⟩

@[simp]
theorem spScaledFinset_zero : spScaledFinset 0 = ∅ := by
  simp [spScaledFinset]

/-- Every element of `spScaledFinset j` lies strictly inside `(0, 1)`. -/
theorem spScaledFinset_subset_Ioo (j : ℕ) : (spScaledFinset j : Set ℝ) ⊆ Set.Ioo 0 1 := by
  intro x hx
  rw [Finset.mem_coe, mem_spScaledFinset] at hx
  rcases hx with ⟨s, hs_lt, hs_sp, rfl⟩
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs_sp.pos
  have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast lt_trans hs_sp.pos hs_lt
  refine ⟨div_pos hs_pos hj_pos, (div_lt_one hj_pos).mpr ?_⟩
  exact_mod_cast hs_lt

/-- The cardinality of `spScaledFinset j` equals `spCountLT j`. -/
theorem card_spScaledFinset (j : ℕ) : (spScaledFinset j).card = spCountLT (j : ℝ) := by
  rw [spCountLT_natCast]
  rcases eq_or_ne j 0 with rfl | hj
  · simp
  · rw [spScaledFinset_def, Finset.card_image_of_injective]
    intro a b hab
    have hjR : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hj
    have hcast : (a : ℝ) = (b : ℝ) := (div_left_inj₀ hjR).mp hab
    exact Nat.cast_injective hcast

/-- Concrete cardinality witness at `j = 30`: `U_30` has `6` elements
(`8/30, 12/30, 18/30, 20/30, 27/30, 28/30`). -/
theorem card_spScaledFinset_30 : (spScaledFinset 30).card = 6 := by
  rw [card_spScaledFinset, spCountLT_natCast]
  decide

/-! ### 2. Unnormalized vs. Normalized Uniform Distribution Definitions -/

/-- Literal unnormalized condition: a sequence `U : ℕ → Finset ℝ` of finite subsets of `(0, 1)`
satisfies `#((U j : Set ℝ) ∩ Set.Ioo α β) → β - α` as `j → ∞` for all `0 ≤ α ≤ β ≤ 1`. -/
def IsUnnormalizedUniformlyDistributed (U : ℕ → Finset ℝ) : Prop :=
  (∀ j : ℕ, (U j : Set ℝ) ⊆ Set.Ioo 0 1) ∧
    ∀ α β : ℝ, 0 ≤ α → α ≤ β → β ≤ 1 →
      Tendsto (fun j : ℕ ↦ (((U j : Set ℝ) ∩ Set.Ioo α β).ncard : ℝ)) atTop (𝓝 (β - α))

/-- Definitional unfolding of `IsUnnormalizedUniformlyDistributed`. -/
theorem isUnnormalizedUniformlyDistributed_def (U : ℕ → Finset ℝ) :
    IsUnnormalizedUniformlyDistributed U ↔
      (∀ j : ℕ, (U j : Set ℝ) ⊆ Set.Ioo 0 1) ∧
        ∀ α β : ℝ, 0 ≤ α → α ≤ β → β ≤ 1 →
          Tendsto (fun j : ℕ ↦ (((U j : Set ℝ) ∩ Set.Ioo α β).ncard : ℝ)) atTop (𝓝 (β - α)) :=
  Iff.rfl

/-- Normalized uniform distribution (equidistribution): a sequence `U : ℕ → Finset ℝ` of finite
subsets of `(0, 1)` satisfies `#((U j : Set ℝ) ∩ Set.Ioo α β) / (U j).card → β - α` as `j → ∞`
for all `0 ≤ α ≤ β ≤ 1`. -/
def IsNormalizedUniformlyDistributed (U : ℕ → Finset ℝ) : Prop :=
  (∀ j : ℕ, (U j : Set ℝ) ⊆ Set.Ioo 0 1) ∧
    ∀ α β : ℝ, 0 ≤ α → α ≤ β → β ≤ 1 →
      Tendsto (fun j : ℕ ↦ (((U j : Set ℝ) ∩ Set.Ioo α β).ncard : ℝ) / ((U j).card : ℝ))
        atTop (𝓝 (β - α))

/-- Definitional unfolding of `IsNormalizedUniformlyDistributed`. -/
theorem isNormalizedUniformlyDistributed_def (U : ℕ → Finset ℝ) :
    IsNormalizedUniformlyDistributed U ↔
      (∀ j : ℕ, (U j : Set ℝ) ⊆ Set.Ioo 0 1) ∧
        ∀ α β : ℝ, 0 ≤ α → α ≤ β → β ≤ 1 →
          Tendsto (fun j : ℕ ↦ (((U j : Set ℝ) ∩ Set.Ioo α β).ncard : ℝ) / ((U j).card : ℝ))
            atTop (𝓝 (β - α)) :=
  Iff.rfl

/-! ### 3. Refutation of the Unnormalized Condition -/

private theorem tendsto_spCountLT_nat_atTop :
    Tendsto (fun j : ℕ ↦ (spCountLT (j : ℝ) : ℝ)) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro K
  obtain ⟨B, hB⟩ := exists_nat_gt K
  refine ⟨spNth B + 1, fun j hj ↦ ?_⟩
  rw [spCountLT_natCast, card_spBelowFinset_eq_count]
  have hlt : spNth B < j := by omega
  have hcnt : B < Nat.count IsSquarePrime j := by
    rw [← count_isSquarePrime_spNth B]
    exact Nat.count_strict_mono (isSquarePrime_spNth B) hlt
  have hBR : (B : ℝ) ≤ (Nat.count IsSquarePrime j : ℝ) := by exact_mod_cast hcnt.le
  linarith

/-- **Refutation of the unnormalized definition**: `spScaledFinset` does not satisfy
`IsUnnormalizedUniformlyDistributed`, because for `(α, β) = (0, 1)` the unnormalized count is
`spCountLT j`, which diverges to `+∞` instead of converging to `1`. -/
theorem not_isUnnormalizedUniformlyDistributed_spScaledFinset :
    ¬ IsUnnormalizedUniformlyDistributed spScaledFinset := by
  rintro ⟨_, hlim⟩
  have h01 := hlim 0 1 le_rfl zero_le_one le_rfl
  have heq : (fun j : ℕ ↦ (((spScaledFinset j : Set ℝ) ∩ Set.Ioo 0 1).ncard : ℝ)) =
      fun j : ℕ ↦ (spCountLT (j : ℝ) : ℝ) := by
    funext j
    have hinter : (spScaledFinset j : Set ℝ) ∩ Set.Ioo 0 1 = (spScaledFinset j : Set ℝ) :=
      Set.inter_eq_left.mpr (spScaledFinset_subset_Ioo j)
    rw [hinter, Set.ncard_coe_finset, card_spScaledFinset]
  rw [heq] at h01
  exact not_tendsto_atTop_of_tendsto_nhds h01 tendsto_spCountLT_nat_atTop

/-! ### 4. Proof of Normalized Equidistribution on `(α, β)` and `[α, β]` -/

private lemma spScaledFinset_ncard_Ioo {j : ℕ} (hj : 1 ≤ j) {α β : ℝ} (hα : 0 ≤ α)
    (hαβ : α < β) (hβ : β ≤ 1) :
    ((spScaledFinset j : Set ℝ) ∩ Set.Ioo α β).ncard =
      spCountLT (β * (j : ℝ)) - spCountLE (α * (j : ℝ)) := by
  classical
  have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj
  let f : ℕ → ℝ := fun s ↦ (s : ℝ) / (j : ℝ)
  have hinj : Function.Injective f := fun a b hab ↦ by
    have hcast : (a : ℝ) = (b : ℝ) := (div_left_inj₀ hj_pos.ne').mp hab
    exact Nat.cast_injective hcast
  let S : Finset ℕ := (spBelowFinset j).filter (fun s ↦ α < f s ∧ f s < β)
  have himg : ((S.image f : Finset ℝ) : Set ℝ) = (spScaledFinset j : Set ℝ) ∩ Set.Ioo α β := by
    ext x
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_filter,
      mem_spBelowFinset, Set.mem_inter_iff, mem_spScaledFinset, Set.mem_Ioo, S]
    constructor
    · rintro ⟨s, ⟨⟨hsj, hsp⟩, hαs, hsβ⟩, rfl⟩
      exact ⟨⟨s, hsj, hsp, rfl⟩, hαs, hsβ⟩
    · rintro ⟨⟨s, hsj, hsp, rfl⟩, hαs, hsβ⟩
      exact ⟨s, ⟨⟨hsj, hsp⟩, hαs, hsβ⟩, rfl⟩
  rw [← himg, Set.ncard_coe_finset, Finset.card_image_of_injective _ hinj]
  have hS_eq : S = spBelowFinset ⌈β * (j : ℝ)⌉₊ \ spLEFinset ⌊α * (j : ℝ)⌋₊ := by
    ext s
    simp only [S, Finset.mem_filter, Finset.mem_sdiff, mem_spBelowFinset, mem_spLEFinset, f]
    have hβj : (0 : ℝ) ≤ β * (j : ℝ) := mul_nonneg (hα.trans hαβ.le) hj_pos.le
    have hαj : (0 : ℝ) ≤ α * (j : ℝ) := mul_nonneg hα hj_pos.le
    constructor
    · rintro ⟨⟨hsj, hsp⟩, hαs, hsβ⟩
      have h1 : (s : ℝ) < β * (j : ℝ) := (div_lt_iff₀ hj_pos).mp hsβ
      have h2 : α * (j : ℝ) < (s : ℝ) := (lt_div_iff₀ hj_pos).mp hαs
      refine ⟨⟨Nat.lt_ceil.mpr h1, hsp⟩, ?_⟩
      intro ⟨hs_fl, _⟩
      have hle : (s : ℝ) ≤ α * (j : ℝ) := (Nat.le_floor_iff hαj).mp hs_fl
      linarith
    · rintro ⟨⟨hs_ceil, hsp⟩, hnot⟩
      have hsβ : (s : ℝ) < β * (j : ℝ) := Nat.lt_ceil.mp hs_ceil
      have hsj : s < j := by
        have h1 : (s : ℝ) < (j : ℝ) := lt_of_lt_of_le hsβ (mul_le_of_le_one_left hj_pos.le hβ)
        exact_mod_cast h1
      have hαs : α * (j : ℝ) < (s : ℝ) := by
        by_contra! hle
        exact hnot ⟨Nat.le_floor hle, hsp⟩
      exact ⟨⟨hsj, hsp⟩, (lt_div_iff₀ hj_pos).mpr hαs, (div_lt_iff₀ hj_pos).mpr hsβ⟩
  have hsub : spLEFinset ⌊α * (j : ℝ)⌋₊ ⊆ spBelowFinset ⌈β * (j : ℝ)⌉₊ := by
    intro s hs
    rw [mem_spLEFinset] at hs
    rw [mem_spBelowFinset]
    have hαj : (0 : ℝ) ≤ α * (j : ℝ) := mul_nonneg hα hj_pos.le
    have hle : (s : ℝ) ≤ α * (j : ℝ) := (Nat.le_floor_iff hαj).mp hs.1
    have hlt : (s : ℝ) < β * (j : ℝ) := lt_of_le_of_lt hle (mul_lt_mul_of_pos_right hαβ hj_pos)
    exact ⟨Nat.lt_ceil.mpr hlt, hs.2⟩
  rw [hS_eq, Finset.card_sdiff_of_subset hsub, spCountLT_def, spCountLE_def]

private lemma tendsto_spCountLT_scaled_div (c : ℝ) (hc : 0 ≤ c) :
    Tendsto (fun j : ℕ ↦ (spCountLT (c * (j : ℝ)) : ℝ) / (spCountLT (j : ℝ) : ℝ))
      atTop (𝓝 c) := by
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · simp only [zero_mul, spCountLT_eq_zero_of_le_eight (by norm_num : (0 : ℝ) ≤ 8),
      Nat.cast_zero, zero_div]
    exact tendsto_const_nhds
  · set L : ℝ := Real.pi ^ 2 / 6 - 1
    have hL_pos : 0 < L := by
      have := Real.pi_gt_three
      dsimp only [L]
      nlinarith
    have h1 : Tendsto
        (fun x : ℝ ↦ (spCountLT (c * x) : ℝ) / ((c * x) / Real.log (c * x))) atTop (𝓝 L) :=
      tendsto_spCountLT_div_div_log.comp (tendsto_id.const_mul_atTop hc_pos)
    have h2 : Tendsto (fun x : ℝ ↦ ((c * x) / Real.log (c * x)) / (x / Real.log x))
        atTop (𝓝 c) := by
      have hlog : Tendsto (fun x : ℝ ↦ Real.log x / Real.log (c * x)) atTop (𝓝 1) := by
        have ha : Tendsto (fun x : ℝ ↦ 1 + Real.log c / Real.log x) atTop (𝓝 (1 + 0)) :=
          tendsto_const_nhds.add (tendsto_const_nhds.div_atTop Real.tendsto_log_atTop)
        rw [add_zero] at ha
        have hinv := ha.inv₀ one_ne_zero
        rw [inv_one] at hinv
        refine hinv.congr' ?_
        filter_upwards [eventually_gt_atTop (max 1 (Real.exp 1 / c))] with x hx
        have hx1 : 1 < x := lt_of_le_of_lt (le_max_left _ _) hx
        have hcx : Real.exp 1 < c * x := by
          have : Real.exp 1 / c < x := lt_of_le_of_lt (le_max_right _ _) hx
          exact (div_lt_iff₀' hc_pos).mp this
        have hlogx : Real.log x ≠ 0 := (Real.log_pos hx1).ne'
        have hlogcx : Real.log (c * x) ≠ 0 :=
          (Real.log_pos (lt_trans (by linarith [Real.add_one_le_exp 1]) hcx)).ne'
        rw [Real.log_mul hc_pos.ne' (by linarith)]
        field_simp
        ring
      have hmul := hlog.const_mul c
      rw [mul_one] at hmul
      refine hmul.congr' ?_
      filter_upwards [eventually_gt_atTop (max 1 (Real.exp 1 / c))] with x hx
      have hx1 : 1 < x := lt_of_le_of_lt (le_max_left _ _) hx
      have hcx : Real.exp 1 < c * x := by
        have : Real.exp 1 / c < x := lt_of_le_of_lt (le_max_right _ _) hx
        exact (div_lt_iff₀' hc_pos).mp this
      have hlogx : Real.log x ≠ 0 := (Real.log_pos hx1).ne'
      have hlogcx : Real.log (c * x) ≠ 0 :=
        (Real.log_pos (lt_trans (by linarith [Real.add_one_le_exp 1]) hcx)).ne'
      field_simp
    have h3 : Tendsto (fun x : ℝ ↦ (spCountLT x : ℝ) / (x / Real.log x)) atTop (𝓝 L) :=
      tendsto_spCountLT_div_div_log
    have hdiv := (h1.mul h2).div h3 hL_pos.ne'
    rw [mul_div_cancel_left₀ c hL_pos.ne'] at hdiv
    have hreal : Tendsto (fun x : ℝ ↦ (spCountLT (c * x) : ℝ) / (spCountLT x : ℝ))
        atTop (𝓝 c) := by
      refine hdiv.congr' ?_
      filter_upwards [eventually_ge_atTop (max 9 (Real.exp 1 / c))] with x hx
      have hx9 : 9 ≤ x := le_trans (le_max_left _ _) hx
      have hx1 : 1 < x := by linarith
      have hcx : Real.exp 1 ≤ c * x := by
        have : Real.exp 1 / c ≤ x := le_trans (le_max_right _ _) hx
        exact (div_le_iff₀' hc_pos).mp this
      have hlogx : Real.log x ≠ 0 := (Real.log_pos hx1).ne'
      have hlogcx : Real.log (c * x) ≠ 0 :=
        (Real.log_pos (lt_of_lt_of_le (by linarith [Real.add_one_le_exp 1]) hcx)).ne'
      have h8x : (8 : ℝ) < x := by linarith
      have hsp_pos : (spCountLT x : ℝ) ≠ 0 := by
        have hmem : 8 ∈ spBelowFinset ⌈x⌉₊ :=
          mem_spBelowFinset.mpr ⟨Nat.lt_ceil.mpr h8x, isSquarePrime_8⟩
        have hc : 0 < spCountLT x := Finset.card_pos.mpr ⟨8, hmem⟩
        exact Nat.cast_ne_zero.mpr hc.ne'
      have hx_ne : x ≠ 0 := by linarith
      have hcx_ne : c * x ≠ 0 := (mul_pos hc_pos (by linarith)).ne'
      have hg_ne : (c * x) / Real.log (c * x) ≠ 0 := div_ne_zero hcx_ne hlogcx
      have hh_ne : x / Real.log x ≠ 0 := div_ne_zero hx_ne hlogx
      simp only [Pi.div_apply]
      field_simp
    exact hreal.comp tendsto_natCast_atTop_atTop

private lemma tendsto_spCountLE_scaled_div (c : ℝ) (hc : 0 ≤ c) :
    Tendsto (fun j : ℕ ↦ (spCountLE (c * (j : ℝ)) : ℝ) / (spCountLT (j : ℝ) : ℝ))
      atTop (𝓝 c) := by
  have hlt := tendsto_spCountLT_scaled_div c hc
  have hinv0 : Tendsto (fun j : ℕ ↦ (1 : ℝ) / (spCountLT (j : ℝ) : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_spCountLT_nat_atTop
  have hupper : Tendsto (fun j : ℕ ↦
      ((spCountLT (c * (j : ℝ)) : ℝ) + 1) / (spCountLT (j : ℝ) : ℝ)) atTop (𝓝 c) := by
    have hadd := hlt.add hinv0
    rw [add_zero] at hadd
    refine hadd.congr' ?_
    filter_upwards with j
    ring
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlt hupper ?_ ?_
  · intro j
    have hle : (spCountLT (c * (j : ℝ)) : ℝ) ≤ (spCountLE (c * (j : ℝ)) : ℝ) := by
      exact_mod_cast spCountLT_le_spCountLE _
    exact div_le_div_of_nonneg_right hle (Nat.cast_nonneg _)
  · intro j
    have hle : (spCountLE (c * (j : ℝ)) : ℝ) ≤ (spCountLT (c * (j : ℝ)) : ℝ) + 1 := by
      exact_mod_cast spCountLE_le_spCountLT_add_one _
    exact div_le_div_of_nonneg_right hle (Nat.cast_nonneg _)

/-- The normalized sequence `spScaledFinset` is uniformly distributed on `(0, 1)`. -/
theorem isNormalizedUniformlyDistributed_spScaledFinset :
    IsNormalizedUniformlyDistributed spScaledFinset := by
  refine ⟨spScaledFinset_subset_Ioo, fun α β hα hαβ hβ ↦ ?_⟩
  rcases eq_or_lt_of_le hαβ with rfl | hlt
  · simp only [Set.Ioo_self, Set.inter_empty, Set.ncard_empty, Nat.cast_zero, zero_div, sub_self]
    exact tendsto_const_nhds
  · have hlim : Tendsto (fun j : ℕ ↦
        (spCountLT (β * (j : ℝ)) : ℝ) / (spCountLT (j : ℝ) : ℝ) -
          (spCountLE (α * (j : ℝ)) : ℝ) / (spCountLT (j : ℝ) : ℝ))
        atTop (𝓝 (β - α)) :=
      (tendsto_spCountLT_scaled_div β (hα.trans hlt.le)).sub (tendsto_spCountLE_scaled_div α hα)
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with j hj
    have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj
    have hle : spCountLE (α * (j : ℝ)) ≤ spCountLT (β * (j : ℝ)) := by
      rw [spCountLE_def, spCountLT_def]
      refine Finset.card_le_card fun s hs ↦ ?_
      rw [mem_spLEFinset] at hs
      rw [mem_spBelowFinset]
      have hαj : 0 ≤ α * (j : ℝ) := mul_nonneg hα hj_pos.le
      have h1 : (s : ℝ) ≤ α * (j : ℝ) := (Nat.le_floor_iff hαj).mp hs.1
      have h2 : (s : ℝ) < β * (j : ℝ) := lt_of_le_of_lt h1 (mul_lt_mul_of_pos_right hlt hj_pos)
      exact ⟨Nat.lt_ceil.mpr h2, hs.2⟩
    rw [spScaledFinset_ncard_Ioo hj hα hlt hβ, card_spScaledFinset, Nat.cast_sub hle, sub_div]

/-- Closed-interval equidistribution variant: for all `0 ≤ α ≤ β ≤ 1`,
`#((spScaledFinset j : Set ℝ) ∩ Set.Icc α β) / (spScaledFinset j).card → β - α`. -/
theorem tendsto_spScaledFinset_ncard_Icc_div {α β : ℝ} (hα : 0 ≤ α) (hαβ : α ≤ β) (hβ : β ≤ 1) :
    Tendsto (fun j : ℕ ↦
        (((spScaledFinset j : Set ℝ) ∩ Set.Icc α β).ncard : ℝ) /
          ((spScaledFinset j).card : ℝ))
      atTop (𝓝 (β - α)) := by
  have hoo := isNormalizedUniformlyDistributed_spScaledFinset.2 α β hα hαβ hβ
  have h2lim : Tendsto (fun j : ℕ ↦ (2 : ℝ) / ((spScaledFinset j).card : ℝ)) atTop (𝓝 0) := by
    have h := tendsto_const_nhds (x := (2 : ℝ)) |>.div_atTop tendsto_spCountLT_nat_atTop
    refine h.congr fun j ↦ ?_
    rw [card_spScaledFinset]
  have hupper : Tendsto (fun j : ℕ ↦
      ((((spScaledFinset j : Set ℝ) ∩ Set.Ioo α β).ncard : ℝ) + 2) /
        ((spScaledFinset j).card : ℝ)) atTop (𝓝 (β - α)) := by
    have hadd := hoo.add h2lim
    rw [add_zero] at hadd
    refine hadd.congr' ?_
    filter_upwards with j
    ring
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hoo hupper ?_ ?_
  · intro j
    have hfin : ((spScaledFinset j : Set ℝ) ∩ Set.Icc α β).Finite :=
      (spScaledFinset j).finite_toSet.inter_of_left _
    have hsub : (spScaledFinset j : Set ℝ) ∩ Set.Ioo α β ⊆
        (spScaledFinset j : Set ℝ) ∩ Set.Icc α β :=
      Set.inter_subset_inter_right _ Set.Ioo_subset_Icc_self
    exact div_le_div_of_nonneg_right
      (Nat.cast_le.mpr (Set.ncard_le_ncard hsub hfin)) (Nat.cast_nonneg _)
  · intro j
    have hfin1 : ((spScaledFinset j : Set ℝ) ∩ Set.Ioo α β).Finite :=
      (spScaledFinset j).finite_toSet.inter_of_left _
    have hfin2 : ({α, β} : Set ℝ).Finite := (Set.finite_singleton β).insert α
    have hsub : (spScaledFinset j : Set ℝ) ∩ Set.Icc α β ⊆
        ((spScaledFinset j : Set ℝ) ∩ Set.Ioo α β) ∪ ({α, β} : Set ℝ) := by
      rintro x ⟨hxU, hxα, hxβ⟩
      rcases eq_or_lt_of_le hxα with rfl | hltα
      · exact Or.inr (Or.inl rfl)
      · rcases eq_or_lt_of_le hxβ with rfl | hltβ
        · exact Or.inr (Or.inr rfl)
        · exact Or.inl ⟨hxU, hltα, hltβ⟩
    have hnc1 := Set.ncard_le_ncard hsub (hfin1.union hfin2)
    have hnc2 := Set.ncard_union_le ((spScaledFinset j : Set ℝ) ∩ Set.Ioo α β) ({α, β} : Set ℝ)
    have hnc3 : ({α, β} : Set ℝ).ncard ≤ 2 := by
      calc ({α, β} : Set ℝ).ncard ≤ ({β} : Set ℝ).ncard + 1 := Set.ncard_insert_le _ _
        _ = 2 := by simp
    have hle : (((spScaledFinset j : Set ℝ) ∩ Set.Icc α β).ncard : ℝ) ≤
        (((spScaledFinset j : Set ℝ) ∩ Set.Ioo α β).ncard : ℝ) + 2 := by
      exact_mod_cast hnc1.trans (hnc2.trans (Nat.add_le_add_left hnc3 _))
    exact div_le_div_of_nonneg_right hle (Nat.cast_nonneg _)

end Papers.arxiv_2210_04622
