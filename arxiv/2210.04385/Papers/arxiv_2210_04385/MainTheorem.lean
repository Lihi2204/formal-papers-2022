module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Tamás Erdélyi, "On the oscillation of the modulus of the Rudin-Shapiro polynomials around the
   middle of their ranges", arXiv:2210.04385v3, https://arxiv.org/abs/2210.04385. Original paper
   copyright (c) 2022 the author, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original author is
   implied. See README.md. -/

public import Papers.arxiv_2210_04385.Lemmas

import Mathlib.Topology.Order.IntermediateValue

/-!
# Main Theorem: Oscillation Zeros of Rudin–Shapiro Polynomials (`arXiv:2210.04385v3`)

Formalization of the main oscillation zero-count theorem from Tamás Erdélyi's paper *On the
oscillation of the modulus of the Rudin-Shapiro polynomials around the middle of their ranges*
(`arXiv:2210.04385v3`):

For every integer `k ≥ 2` (`n := 2 ^ k`), every closed interval `[α, β] ⊆ [0, 2π]`, and either
`R_k = R_k^P` (`rudinShapiroModSqP k`) or `R_k = R_k^Q` (`rudinShapiroModSqQ k`), the zero set of
`R_k(t) - 2 ^ k` in `[α, β]` is finite and both the distinct-zero count `.ncard` and the
multiplicity-counted zero count `Real.trigZeroCount` satisfy
$$\frac{n(\beta - \alpha)}{8\pi} - \frac{2}{\pi}(2n\log n)^{1/2} - 1 \le N([\alpha, \beta], R_k - n)
  \le \frac{n(\beta - \alpha)}{\pi} + \frac{8}{\pi}(2n\log n)^{1/2}.$$

The proof splits into `k = 2` (where the lower bound is negative and holds immediately) and
`3 ≤ k` (using the dyadic sign-flip identities, the quarter-shifted zero bound for
`R_{k-2} - n / 4`, a parity partition of non-sign-change grid intervals, and the Intermediate
Value Theorem). Directly handling `k = 2` avoids invoking the quarter-shifted upper bound at
`k - 2 = 0`, where `R_0 - 1 ≡ 0`.

## Main declarations

- `Papers.«arxiv-2210.04385».rudinShapiroModSqP_sub_zeroSet_ncard_bounds`
- `Papers.«arxiv-2210.04385».rudinShapiroModSqQ_sub_zeroSet_ncard_bounds`
- `Papers.«arxiv-2210.04385».rudinShapiroModSqP_sub_trigZeroCount_bounds`
- `Papers.«arxiv-2210.04385».rudinShapiroModSqQ_sub_trigZeroCount_bounds`
- `Papers.«arxiv-2210.04385».witness_oscillation_k2_k3`

## Source correspondence

- `RS25.tex`:
  - Abstract, Section 2 (Theorem 2.1), and Section 4:
    `Papers.«arxiv-2210.04385».rudinShapiroModSqP_sub_zeroSet_ncard_bounds`,
    `Papers.«arxiv-2210.04385».rudinShapiroModSqQ_sub_zeroSet_ncard_bounds`,
    `Papers.«arxiv-2210.04385».rudinShapiroModSqP_sub_trigZeroCount_bounds`,
    `Papers.«arxiv-2210.04385».rudinShapiroModSqQ_sub_trigZeroCount_bounds`.
-/

@[expose] public section

noncomputable section

open scoped Real

namespace Papers.arxiv_2210_04385

private lemma exists_zero_Ioo_of_mul_neg {f : ℝ → ℝ} (hf : Continuous f) {a b : ℝ} (hab : a < b)
    (hneg : f a * f b < 0) : ∃ x ∈ Set.Ioo a b, f x = 0 := by
  rcases mul_neg_iff.mp hneg with ⟨ha_pos, hb_neg⟩ | ⟨ha_neg, hb_pos⟩
  · exact intermediate_value_Ioo' hab.le hf.continuousOn ⟨hb_neg, ha_pos⟩
  · exact intermediate_value_Ioo hab.le hf.continuousOn ⟨ha_neg, hb_pos⟩

private lemma exists_zero_Icc_of_mul_nonpos {f : ℝ → ℝ} (hf : Continuous f) {a b : ℝ} (hab : a ≤ b)
    (hnonpos : f a * f b ≤ 0) : ∃ x ∈ Set.Icc a b, f x = 0 := by
  rcases mul_nonpos_iff.mp hnonpos with ⟨ha_nonneg, hb_nonpos⟩ | ⟨ha_nonpos, hb_nonneg⟩
  · exact intermediate_value_Icc' hab hf.continuousOn ⟨hb_nonpos, ha_nonneg⟩
  · exact intermediate_value_Icc hab hf.continuousOn ⟨ha_nonpos, hb_nonneg⟩

private lemma rudinShapiroModSqP_dyadic_eval {k : ℕ} (hk : 3 ≤ k) (j : ℤ) :
    let t : ℝ := 2 * Real.pi * (j : ℝ) / (2 ^ k : ℝ)
    rudinShapiroModSqP k t - (2 ^ k : ℝ) =
      (if Even j then 4 else -4) *
        (rudinShapiroModSqP (k - 2) t - (2 ^ k : ℝ) / 4) := by
  intro t
  have hk2 : 2 ≤ k := by omega
  have h2pow : (2 ^ (k - 2) : ℝ) = (2 ^ k : ℝ) / 4 := by
    have hsplit : k = (k - 2) + 2 := by omega
    conv_rhs => rw [hsplit, pow_add]
    norm_num
  have ht_cast :
      (((2 * Real.pi * (j : ℝ) / (2 ^ k : ℕ) : ℝ) : ℂ) * Complex.I) =
        ((t : ℂ) * Complex.I) := by
    dsimp [t]
    push_cast
    rfl
  by_cases hj : Even j
  · have hev := rudinShapiroP_eval_dyadic_of_even hk2 hj
    rw [ht_cast] at hev
    have hnorm : rudinShapiroModSqP k t = 4 * rudinShapiroModSqP (k - 2) t := by
      rw [rudinShapiroModSqP_def, rudinShapiroModSqP_def, hev, norm_mul, mul_pow]
      norm_num
    rw [ite_eq_left hj, hnorm]
    ring
  · have hodd : Odd j := Int.not_even_iff_odd.mp hj
    have hev := rudinShapiroP_eval_dyadic_of_odd hk2 hodd
    rw [ht_cast] at hev
    have hc_norm : ‖(-1 : ℂ) ^ ((j - 1) / 2) * (2 * Complex.I)‖ = 2 := by
      rw [norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul, norm_mul,
        Complex.norm_ofNat, Complex.norm_I, mul_one]
    have hnorm : rudinShapiroModSqP k t = 4 * rudinShapiroModSqQ (k - 2) t := by
      rw [rudinShapiroModSqP_def, rudinShapiroModSqQ_def, hev, norm_mul, hc_norm, mul_pow]
      norm_num
    have hQ := rudinShapiroModSqQ_sub_eq_neg (k - 2) t
    rw [h2pow] at hQ
    rw [ite_eq_right hj, hnorm]
    linarith

private lemma rudinShapiroModSqP_dyadic_mul_nonpos {k : ℕ} (hk : 3 ≤ k) (j : ℤ)
    (hnonneg :
      0 ≤ (rudinShapiroModSqP (k - 2) (2 * Real.pi * (j : ℝ) / (2 ^ k : ℝ)) - (2 ^ k : ℝ) / 4) *
        (rudinShapiroModSqP (k - 2) (2 * Real.pi * ((j + 1 : ℤ) : ℝ) / (2 ^ k : ℝ)) -
          (2 ^ k : ℝ) / 4)) :
    (rudinShapiroModSqP k (2 * Real.pi * (j : ℝ) / (2 ^ k : ℝ)) - (2 ^ k : ℝ)) *
      (rudinShapiroModSqP k (2 * Real.pi * ((j + 1 : ℤ) : ℝ) / (2 ^ k : ℝ)) - (2 ^ k : ℝ)) ≤
      0 := by
  have h1 := rudinShapiroModSqP_dyadic_eval hk j
  have h2 := rudinShapiroModSqP_dyadic_eval hk (j + 1)
  by_cases hj : Even j
  · have hj1 : ¬ Even (j + 1) := Int.not_even_iff_odd.mpr hj.add_one
    rw [ite_eq_left hj] at h1
    rw [ite_eq_right hj1] at h2
    rw [h1, h2]
    nlinarith
  · have hj1 : Even (j + 1) := (Int.not_even_iff_odd.mp hj).add_one
    rw [ite_eq_right hj] at h1
    rw [ite_eq_left hj1] at h2
    rw [h1, h2]
    nlinarith

private lemma card_le_ncard_of_injOn {S : Set ℝ} (hS : S.Finite) (J : Finset ℤ) (g : ℤ → ℝ)
    (hg_mem : ∀ j ∈ J, g j ∈ S) (hg_inj : Set.InjOn g J) :
    J.card ≤ S.ncard := by
  rw [← Finset.card_image_of_injOn hg_inj, Set.ncard_eq_toFinset_card S hS]
  exact Finset.card_le_card fun x hx ↦ by
    rw [Finset.mem_image] at hx
    obtain ⟨j, hj, rfl⟩ := hx
    exact (Set.Finite.mem_toFinset hS).mpr (hg_mem j hj)

private lemma card_dyadic_signChanges_le {k : ℕ} (hk3 : 3 ≤ k) {α β : ℝ} (hα : 0 ≤ α)
    (hαβ : α ≤ β) (hβ : β ≤ 2 * Real.pi) (J : Finset ℤ)
    (hJ_mem_Icc : ∀ j ∈ J, α ≤ 2 * Real.pi * (j : ℝ) / (2 ^ k : ℝ) ∧
      2 * Real.pi * ((j + 1 : ℤ) : ℝ) / (2 ^ k : ℝ) ≤ β ∧
      2 * Real.pi * (j : ℝ) / (2 ^ k : ℝ) < 2 * Real.pi * ((j + 1 : ℤ) : ℝ) / (2 ^ k : ℝ)) :
    let t : ℤ → ℝ := fun j ↦ 2 * Real.pi * (j : ℝ) / (2 ^ k : ℝ)
    let A : ℤ → ℝ := fun j ↦ rudinShapiroModSqP (k - 2) (t j) - (2 ^ k : ℝ) / 4
    ((J.filter (fun j ↦ A j * A (j + 1) < 0)).card : ℝ) ≤
      (2 ^ k : ℝ) * (β - α) / (4 * Real.pi) +
        (4 / Real.pi) * Real.sqrt (2 * (2 ^ k : ℝ) * Real.log (2 ^ k : ℝ)) := by
  intro t A
  have h2k_pos : (0 : ℝ) < (2 ^ k : ℝ) := by positivity
  have ht_strictMono : StrictMono t := fun a b hab ↦ by dsimp [t]; gcongr
  let J_neg : Finset ℤ := J.filter (fun j ↦ A j * A (j + 1) < 0)
  let gA : ℝ → ℝ := fun x ↦ rudinShapiroModSqP (k - 2) x - (2 ^ k : ℝ) / 4
  have hgA_cont : Continuous gA := (continuous_rudinShapiroModSqP (k - 2)).sub continuous_const
  let SA : Set ℝ := {x ∈ Set.Icc α β | gA x = 0}
  have hSA_fin : SA.Finite := rudinShapiroModSqP_sub_quarter_finite_zeroSet hk3 α β
  have hξ_ex : ∀ j ∈ J_neg, ∃ x ∈ Set.Ioo (t j) (t (j + 1)), gA x = 0 := fun j hj ↦ by
    rw [Finset.mem_filter] at hj
    exact exists_zero_Ioo_of_mul_neg hgA_cont (hJ_mem_Icc j hj.1).2.2 hj.2
  let ξ : ℤ → ℝ := fun j ↦ if h : j ∈ J_neg then Classical.choose (hξ_ex j h) else 0
  have hξ_spec : ∀ j ∈ J_neg, ξ j ∈ Set.Ioo (t j) (t (j + 1)) ∧ gA (ξ j) = 0 := fun j hj ↦ by
    dsimp [ξ]; rw [dite_eq_left hj]; exact Classical.choose_spec (hξ_ex j hj)
  have hJ_neg_le_SA : J_neg.card ≤ SA.ncard := by
    refine card_le_ncard_of_injOn hSA_fin J_neg ξ (fun j hj ↦ ?_) ?_
    · have hsub := hJ_mem_Icc j (Finset.mem_filter.mp hj).1
      have hspec := hξ_spec j hj
      exact ⟨⟨hsub.1.trans hspec.1.1.le, hspec.1.2.le.trans hsub.2.1⟩, hspec.2⟩
    · intro j₁ hj₁ j₂ hj₂ heq
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · have hle : t (j₁ + 1) ≤ t j₂ := ht_strictMono.monotone (by omega : j₁ + 1 ≤ j₂)
        linarith [(hξ_spec j₁ hj₁).1.2, (hξ_spec j₂ hj₂).1.1]
      · have hle : t (j₂ + 1) ≤ t j₁ := ht_strictMono.monotone (by omega : j₂ + 1 ≤ j₁)
        linarith [(hξ_spec j₁ hj₁).1.1, (hξ_spec j₂ hj₂).1.2]
  have hSA_bnd : (SA.ncard : ℝ) ≤
      (2 ^ k : ℝ) * (β - α) / (4 * Real.pi) +
        (4 / Real.pi) * Real.sqrt (2 * (2 ^ k : ℝ) * Real.log (2 ^ k : ℝ)) := by
    linarith [rudinShapiroModSqP_sub_quarter_ncard_le hk3 hα hαβ hβ]
  exact ((Nat.cast_le (α := ℝ)).2 hJ_neg_le_SA).trans hSA_bnd

private lemma card_dyadic_sameSign_le_two_mul {k : ℕ} (hk3 : 3 ≤ k) {α β : ℝ} (J : Finset ℤ)
    (hJ_mem_Icc : ∀ j ∈ J, α ≤ 2 * Real.pi * (j : ℝ) / (2 ^ k : ℝ) ∧
      2 * Real.pi * ((j + 1 : ℤ) : ℝ) / (2 ^ k : ℝ) ≤ β ∧
      2 * Real.pi * (j : ℝ) / (2 ^ k : ℝ) < 2 * Real.pi * ((j + 1 : ℤ) : ℝ) / (2 ^ k : ℝ)) :
    let t : ℤ → ℝ := fun j ↦ 2 * Real.pi * (j : ℝ) / (2 ^ k : ℝ)
    let A : ℤ → ℝ := fun j ↦ rudinShapiroModSqP (k - 2) (t j) - (2 ^ k : ℝ) / 4
    (J.filter (fun j ↦ ¬ (A j * A (j + 1) < 0))).card ≤
      2 * {x ∈ Set.Icc α β | rudinShapiroModSqP k x - (2 ^ k : ℝ) = 0}.ncard := by
  intro t A
  have h2k_pos : (0 : ℝ) < (2 ^ k : ℝ) := by positivity
  have ht_strictMono : StrictMono t := fun a b hab ↦ by dsimp [t]; gcongr
  let J_nonneg : Finset ℤ := J.filter (fun j ↦ ¬ (A j * A (j + 1) < 0))
  let gf : ℝ → ℝ := fun x ↦ rudinShapiroModSqP k x - (2 ^ k : ℝ)
  have hgf_cont : Continuous gf := (continuous_rudinShapiroModSqP k).sub continuous_const
  let Sf : Set ℝ := {x ∈ Set.Icc α β | gf x = 0}
  have hSf_fin : Sf.Finite := rudinShapiroModSqP_sub_finite_zeroSet (by omega : 1 ≤ k) α β
  have hη_ex : ∀ j ∈ J_nonneg, ∃ x ∈ Set.Icc (t j) (t (j + 1)), gf x = 0 := fun j hj ↦ by
    rw [Finset.mem_filter] at hj
    have hmul : gf (t j) * gf (t (j + 1)) ≤ 0 :=
      rudinShapiroModSqP_dyadic_mul_nonpos hk3 j (not_lt.mp hj.2)
    exact exists_zero_Icc_of_mul_nonpos hgf_cont (hJ_mem_Icc j hj.1).2.2.le hmul
  let η : ℤ → ℝ := fun j ↦ if h : j ∈ J_nonneg then Classical.choose (hη_ex j h) else 0
  have hη_spec : ∀ j ∈ J_nonneg, η j ∈ Set.Icc (t j) (t (j + 1)) ∧ gf (η j) = 0 := fun j hj ↦ by
    dsimp [η]; rw [dite_eq_left hj]; exact Classical.choose_spec (hη_ex j hj)
  let J_even : Finset ℤ := J_nonneg.filter (fun j ↦ j % 2 = 0)
  let J_odd : Finset ℤ := J_nonneg.filter (fun j ↦ j % 2 ≠ 0)
  have hJ_nonneg_split : J_even.card + J_odd.card = J_nonneg.card :=
    Finset.card_filter_add_card_filter_not _
  have h_parity_le : ∀ (Jp : Finset ℤ), Jp ⊆ J_nonneg →
      (∀ j₁ ∈ Jp, ∀ j₂ ∈ Jp, j₁ < j₂ → j₁ + 1 < j₂) → Jp.card ≤ Sf.ncard := by
    intro Jp hJp_sub hgap
    refine card_le_ncard_of_injOn hSf_fin Jp η (fun j hj ↦ ?_) ?_
    · have hj_nonneg := hJp_sub hj
      have hsub := hJ_mem_Icc j (Finset.mem_filter.mp hj_nonneg).1
      have hspec := hη_spec j hj_nonneg
      exact ⟨⟨hsub.1.trans hspec.1.1, hspec.1.2.trans hsub.2.1⟩, hspec.2⟩
    · intro j₁ hj₁ j₂ hj₂ heq
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · have hlt_t : t (j₁ + 1) < t j₂ := ht_strictMono (hgap j₁ hj₁ j₂ hj₂ hlt)
        linarith [(hη_spec j₁ (hJp_sub hj₁)).1.2, (hη_spec j₂ (hJp_sub hj₂)).1.1]
      · have hlt_t : t (j₂ + 1) < t j₁ := ht_strictMono (hgap j₂ hj₂ j₁ hj₁ hlt)
        linarith [(hη_spec j₁ (hJp_sub hj₁)).1.1, (hη_spec j₂ (hJp_sub hj₂)).1.2]
  have hJ_even_le : J_even.card ≤ Sf.ncard :=
    h_parity_le J_even (Finset.filter_subset _ _) fun j₁ hj₁ j₂ hj₂ hlt ↦ by
      have h1 := (Finset.mem_filter.mp hj₁).2
      have h2 := (Finset.mem_filter.mp hj₂).2
      omega
  have hJ_odd_le : J_odd.card ≤ Sf.ncard :=
    h_parity_le J_odd (Finset.filter_subset _ _) fun j₁ hj₁ j₂ hj₂ hlt ↦ by
      have h1 := (Finset.mem_filter.mp hj₁).2
      have h2 := (Finset.mem_filter.mp hj₂).2
      omega
  change J_nonneg.card ≤ 2 * Sf.ncard
  omega

private lemma rudinShapiroModSqP_sub_lower_bound {k : ℕ} (hk : 2 ≤ k) {α β : ℝ} (hα : 0 ≤ α)
    (hαβ : α ≤ β) (hβ : β ≤ 2 * Real.pi) :
    (2 ^ k : ℝ) * (β - α) / (8 * Real.pi) -
        (2 / Real.pi) * Real.sqrt (2 * (2 ^ k : ℝ) * Real.log (2 ^ k : ℝ)) - 1 ≤
      ({t ∈ Set.Icc α β | rudinShapiroModSqP k t - (2 ^ k : ℝ) = 0}.ncard : ℝ) := by
  have h2k_pos : (0 : ℝ) < (2 ^ k : ℝ) := by positivity
  have hlog_nonneg : 0 ≤ Real.log (2 ^ k : ℝ) :=
    Real.log_nonneg (by exact_mod_cast Nat.one_le_two_pow (n := k))
  have hrhs_nonneg : 0 ≤ (2 / Real.pi) * Real.sqrt (2 * (2 ^ k : ℝ) * Real.log (2 ^ k : ℝ)) := by
    positivity
  rcases eq_or_lt_of_le hk with rfl | hk3
  · have hfrac : (2 ^ 2 : ℝ) * (β - α) / (8 * Real.pi) ≤ 1 := by
      rw [div_le_one (by positivity)]; norm_num; nlinarith [Real.pi_pos]
    have hneg : (2 ^ 2 : ℝ) * (β - α) / (8 * Real.pi) -
        (2 / Real.pi) * Real.sqrt (2 * (2 ^ 2 : ℝ) * Real.log (2 ^ 2 : ℝ)) - 1 ≤ 0 :=
      sub_nonpos.mpr ((sub_le_self _ hrhs_nonneg).trans hfrac)
    exact hneg.trans (Nat.cast_nonneg _)
  by_cases hshort : β - α < 4 * Real.pi / (2 ^ k : ℝ)
  · have hfrac : (2 ^ k : ℝ) * (β - α) / (8 * Real.pi) < 1 / 2 := by
      rw [div_lt_iff₀ (by positivity)]
      have hmul : (2 ^ k : ℝ) * (β - α) < 4 * Real.pi := by
        rwa [lt_div_iff₀ h2k_pos, mul_comm] at hshort
      linarith
    have hncard :
        (0 : ℝ) ≤ ({t ∈ Set.Icc α β | rudinShapiroModSqP k t - (2 ^ k : ℝ) = 0}.ncard : ℝ) :=
      Nat.cast_nonneg _
    linarith
  push Not at hshort
  let t : ℤ → ℝ := fun j ↦ 2 * Real.pi * (j : ℝ) / (2 ^ k : ℝ)
  have ht_strictMono : StrictMono t := fun a b hab ↦ by dsimp [t]; gcongr
  let j₀ : ℤ := ⌈(2 ^ k : ℝ) * α / (2 * Real.pi)⌉
  let j₁ : ℤ := ⌊(2 ^ k : ℝ) * β / (2 * Real.pi)⌋
  have hj₀_ge : α ≤ t j₀ := by
    have hceil := Int.le_ceil ((2 ^ k : ℝ) * α / (2 * Real.pi))
    dsimp [t]; rw [le_div_iff₀ h2k_pos, ← div_le_iff₀' Real.two_pi_pos]
    linarith [show (2 ^ k : ℝ) * α / (2 * Real.pi) = α * (2 ^ k : ℝ) / (2 * Real.pi) by ring]
  have hj₁_le : t j₁ ≤ β := by
    have hfloor := Int.floor_le ((2 ^ k : ℝ) * β / (2 * Real.pi))
    dsimp [t]; rw [div_le_iff₀ h2k_pos, ← le_div_iff₀' Real.two_pi_pos]
    linarith [show (2 ^ k : ℝ) * β / (2 * Real.pi) = β * (2 ^ k : ℝ) / (2 * Real.pi) by ring]
  have hM_gt : (2 ^ k : ℝ) * (β - α) / (2 * Real.pi) - 2 < (j₁ : ℝ) - (j₀ : ℝ) := by
    have h1 := Int.ceil_lt_add_one ((2 ^ k : ℝ) * α / (2 * Real.pi))
    have h2 := Int.lt_floor_add_one ((2 ^ k : ℝ) * β / (2 * Real.pi))
    have hsub : (2 ^ k : ℝ) * (β - α) / (2 * Real.pi) =
        (2 ^ k : ℝ) * β / (2 * Real.pi) - (2 ^ k : ℝ) * α / (2 * Real.pi) := by ring
    linarith
  have hj_lt : j₀ < j₁ := by
    have h2_le : 2 ≤ (2 ^ k : ℝ) * (β - α) / (2 * Real.pi) := by
      rw [le_div_iff₀ Real.two_pi_pos]
      have hmul : 4 * Real.pi ≤ (2 ^ k : ℝ) * (β - α) := by
        rw [div_le_iff₀ h2k_pos, mul_comm (β - α)] at hshort; exact hshort
      linarith
    have hpos_int : (0 : ℤ) < j₁ - j₀ := by exact_mod_cast (by linarith : (0 : ℝ) < j₁ - j₀)
    omega
  let J : Finset ℤ := Finset.Ico j₀ j₁
  have hJ_card : (J.card : ℝ) = (j₁ : ℝ) - (j₀ : ℝ) := by
    rw [Int.card_Ico, ← Int.cast_natCast, Int.toNat_of_nonneg (by omega : 0 ≤ j₁ - j₀),
      Int.cast_sub]
  let A : ℤ → ℝ := fun j ↦ rudinShapiroModSqP (k - 2) (t j) - (2 ^ k : ℝ) / 4
  let J_neg : Finset ℤ := J.filter (fun j ↦ A j * A (j + 1) < 0)
  let J_nonneg : Finset ℤ := J.filter (fun j ↦ ¬ (A j * A (j + 1) < 0))
  have hJ_split : J_neg.card + J_nonneg.card = J.card :=
    Finset.card_filter_add_card_filter_not _
  have hJ_mem_Icc : ∀ j ∈ J, α ≤ t j ∧ t (j + 1) ≤ β ∧ t j < t (j + 1) := fun j hj ↦ by
    rw [Finset.mem_Ico] at hj
    exact ⟨hj₀_ge.trans (ht_strictMono.monotone hj.1),
      (ht_strictMono.monotone (by omega : j + 1 ≤ j₁)).trans hj₁_le, ht_strictMono (by omega)⟩
  have hJ_neg_bnd := card_dyadic_signChanges_le hk3 hα hαβ hβ J hJ_mem_Icc
  have hnonneg_le_two_Sf : (J_nonneg.card : ℝ) ≤
      2 * ({t ∈ Set.Icc α β | rudinShapiroModSqP k t - (2 ^ k : ℝ) = 0}.ncard : ℝ) := by
    have hnat : J_nonneg.card ≤
        2 * {t ∈ Set.Icc α β | rudinShapiroModSqP k t - (2 ^ k : ℝ) = 0}.ncard :=
      card_dyadic_sameSign_le_two_mul hk3 J hJ_mem_Icc
    exact_mod_cast hnat
  have hJ_cast : (J_neg.card : ℝ) + (J_nonneg.card : ℝ) = (J.card : ℝ) := by exact_mod_cast hJ_split
  have hdiv2 : (2 ^ k : ℝ) * (β - α) / (2 * Real.pi) =
      4 * ((2 ^ k : ℝ) * (β - α) / (8 * Real.pi)) := by ring
  have hdiv4 : (2 ^ k : ℝ) * (β - α) / (4 * Real.pi) =
      2 * ((2 ^ k : ℝ) * (β - α) / (8 * Real.pi)) := by ring
  have hsqrt2 : (4 / Real.pi) * Real.sqrt (2 * (2 ^ k : ℝ) * Real.log (2 ^ k : ℝ)) =
      2 * ((2 / Real.pi) * Real.sqrt (2 * (2 ^ k : ℝ) * Real.log (2 ^ k : ℝ))) := by ring
  rw [hdiv2] at hM_gt
  rw [hdiv4, hsqrt2] at hJ_neg_bnd
  linarith

/-- Oscillation zero-count bounds (`ncard` of distinct zeros, with finiteness) for
`R_k^P(t) - 2 ^ k` on `[α, β] ⊆ [0, 2π]` when `2 ≤ k`. -/
theorem rudinShapiroModSqP_sub_zeroSet_ncard_bounds {k : ℕ} (hk : 2 ≤ k) {α β : ℝ} (hα : 0 ≤ α)
    (hαβ : α ≤ β) (hβ : β ≤ 2 * Real.pi) :
    {t ∈ Set.Icc α β | rudinShapiroModSqP k t - (2 ^ k : ℝ) = 0}.Finite ∧
      (2 ^ k : ℝ) * (β - α) / (8 * Real.pi) -
          (2 / Real.pi) * Real.sqrt (2 * (2 ^ k : ℝ) * Real.log (2 ^ k : ℝ)) - 1 ≤
        ({t ∈ Set.Icc α β | rudinShapiroModSqP k t - (2 ^ k : ℝ) = 0}.ncard : ℝ) ∧
      ({t ∈ Set.Icc α β | rudinShapiroModSqP k t - (2 ^ k : ℝ) = 0}.ncard : ℝ) ≤
        (2 ^ k : ℝ) * (β - α) / Real.pi +
          (8 / Real.pi) * Real.sqrt (2 * (2 ^ k : ℝ) * Real.log (2 ^ k : ℝ)) := by
  have hk1 : 1 ≤ k := by omega
  refine ⟨rudinShapiroModSqP_sub_finite_zeroSet hk1 α β,
    rudinShapiroModSqP_sub_lower_bound hk hα hαβ hβ, ?_⟩
  linarith [rudinShapiroModSqP_sub_ncard_le hk1 hα hαβ hβ]

/-- Oscillation zero-count bounds (`ncard` of distinct zeros, with finiteness) for
`R_k^Q(t) - 2 ^ k` on `[α, β] ⊆ [0, 2π]` when `2 ≤ k`. -/
theorem rudinShapiroModSqQ_sub_zeroSet_ncard_bounds {k : ℕ} (hk : 2 ≤ k) {α β : ℝ} (hα : 0 ≤ α)
    (hαβ : α ≤ β) (hβ : β ≤ 2 * Real.pi) :
    {t ∈ Set.Icc α β | rudinShapiroModSqQ k t - (2 ^ k : ℝ) = 0}.Finite ∧
      (2 ^ k : ℝ) * (β - α) / (8 * Real.pi) -
          (2 / Real.pi) * Real.sqrt (2 * (2 ^ k : ℝ) * Real.log (2 ^ k : ℝ)) - 1 ≤
        ({t ∈ Set.Icc α β | rudinShapiroModSqQ k t - (2 ^ k : ℝ) = 0}.ncard : ℝ) ∧
      ({t ∈ Set.Icc α β | rudinShapiroModSqQ k t - (2 ^ k : ℝ) = 0}.ncard : ℝ) ≤
        (2 ^ k : ℝ) * (β - α) / Real.pi +
          (8 / Real.pi) * Real.sqrt (2 * (2 ^ k : ℝ) * Real.log (2 ^ k : ℝ)) := by
  have hset :
      {t ∈ Set.Icc α β | rudinShapiroModSqQ k t - (2 ^ k : ℝ) = 0} =
        {t ∈ Set.Icc α β | rudinShapiroModSqP k t - (2 ^ k : ℝ) = 0} := by
    ext t
    simp only [Set.mem_sep_iff, rudinShapiroModSqQ_sub_eq_neg, neg_eq_zero]
  rw [hset]
  exact rudinShapiroModSqP_sub_zeroSet_ncard_bounds hk hα hαβ hβ

private lemma zeroSet_ofReal_sub_pow (f : ℝ → ℝ) (k : ℕ) (α β : ℝ) :
    {θ ∈ Set.Icc α β | (f θ - (2 ^ k : ℝ) : ℂ) = 0} =
      {t ∈ Set.Icc α β | f t - (2 ^ k : ℝ) = 0} := by
  ext t
  simp only [Set.mem_sep_iff, and_congr_right_iff]
  intro _
  rw [← Complex.ofReal_sub, Complex.ofReal_eq_zero]

/-- Oscillation zero-count bounds (`Real.trigZeroCount`, counted with analytic multiplicity) for
`R_k^P(t) - 2 ^ k` on `[α, β] ⊆ [0, 2π]` when `2 ≤ k`. -/
theorem rudinShapiroModSqP_sub_trigZeroCount_bounds {k : ℕ} (hk : 2 ≤ k) {α β : ℝ} (hα : 0 ≤ α)
    (hαβ : α ≤ β) (hβ : β ≤ 2 * Real.pi) :
    (2 ^ k : ℝ) * (β - α) / (8 * Real.pi) -
          (2 / Real.pi) * Real.sqrt (2 * (2 ^ k : ℝ) * Real.log (2 ^ k : ℝ)) - 1 ≤
        (Real.trigZeroCount
          (fun t : ℝ ↦ (rudinShapiroModSqP k t - (2 ^ k : ℝ) : ℂ)) α β : ℝ) ∧
      (Real.trigZeroCount
          (fun t : ℝ ↦ (rudinShapiroModSqP k t - (2 ^ k : ℝ) : ℂ)) α β : ℝ) ≤
        (2 ^ k : ℝ) * (β - α) / Real.pi +
          (8 / Real.pi) * Real.sqrt (2 * (2 ^ k : ℝ) * Real.log (2 ^ k : ℝ)) := by
  have hk1 : 1 ≤ k := by omega
  have hncard_le :
      ({t ∈ Set.Icc α β | rudinShapiroModSqP k t - (2 ^ k : ℝ) = 0}.ncard : ℝ) ≤
        Real.trigZeroCount (fun t : ℝ ↦ (rudinShapiroModSqP k t - (2 ^ k : ℝ) : ℂ)) α β := by
    rw [← zeroSet_ofReal_sub_pow (rudinShapiroModSqP k) k α β]
    exact_mod_cast (rudinShapiroModSqP_sub_isExtremalCosTrigPoly hk1).ncard_le_trigZeroCount α β
  have hlow := (rudinShapiroModSqP_sub_zeroSet_ncard_bounds hk hα hαβ hβ).2.1
  have hup := rudinShapiroModSqP_sub_trigZeroCount_le hk1 hα hαβ hβ
  exact ⟨hlow.trans hncard_le, by linarith⟩

/-- Oscillation zero-count bounds (`Real.trigZeroCount`, counted with analytic multiplicity) for
`R_k^Q(t) - 2 ^ k` on `[α, β] ⊆ [0, 2π]` when `2 ≤ k`. -/
theorem rudinShapiroModSqQ_sub_trigZeroCount_bounds {k : ℕ} (hk : 2 ≤ k) {α β : ℝ} (hα : 0 ≤ α)
    (hαβ : α ≤ β) (hβ : β ≤ 2 * Real.pi) :
    (2 ^ k : ℝ) * (β - α) / (8 * Real.pi) -
          (2 / Real.pi) * Real.sqrt (2 * (2 ^ k : ℝ) * Real.log (2 ^ k : ℝ)) - 1 ≤
        (Real.trigZeroCount
          (fun t : ℝ ↦ (rudinShapiroModSqQ k t - (2 ^ k : ℝ) : ℂ)) α β : ℝ) ∧
      (Real.trigZeroCount
          (fun t : ℝ ↦ (rudinShapiroModSqQ k t - (2 ^ k : ℝ) : ℂ)) α β : ℝ) ≤
        (2 ^ k : ℝ) * (β - α) / Real.pi +
          (8 / Real.pi) * Real.sqrt (2 * (2 ^ k : ℝ) * Real.log (2 ^ k : ℝ)) := by
  have hk1 : 1 ≤ k := by omega
  have hncard_le :
      ({t ∈ Set.Icc α β | rudinShapiroModSqQ k t - (2 ^ k : ℝ) = 0}.ncard : ℝ) ≤
        Real.trigZeroCount (fun t : ℝ ↦ (rudinShapiroModSqQ k t - (2 ^ k : ℝ) : ℂ)) α β := by
    rw [← zeroSet_ofReal_sub_pow (rudinShapiroModSqQ k) k α β]
    exact_mod_cast (rudinShapiroModSqQ_sub_isExtremalCosTrigPoly hk1).ncard_le_trigZeroCount α β
  have hlow := (rudinShapiroModSqQ_sub_zeroSet_ncard_bounds hk hα hαβ hβ).2.1
  have hup := rudinShapiroModSqQ_sub_trigZeroCount_le hk1 hα hαβ hβ
  exact ⟨hlow.trans hncard_le, by linarith⟩

/-- Concrete non-vacuity check instantiating the oscillation bounds on `R_k^P` and `R_k^Q` for
`k = 2` on `[0, 2π]` and `k = 3` on `[0, π]`. -/
theorem witness_oscillation_k2_k3 :
    ({t ∈ Set.Icc 0 (2 * Real.pi) | rudinShapiroModSqP 2 t - (2 ^ 2 : ℝ) = 0}.Finite ∧
      (2 ^ 2 : ℝ) * (2 * Real.pi - 0) / (8 * Real.pi) -
          (2 / Real.pi) * Real.sqrt (2 * (2 ^ 2 : ℝ) * Real.log (2 ^ 2 : ℝ)) - 1 ≤
        ({t ∈ Set.Icc 0 (2 * Real.pi) |
          rudinShapiroModSqP 2 t - (2 ^ 2 : ℝ) = 0}.ncard : ℝ)) ∧
    ({t ∈ Set.Icc 0 Real.pi | rudinShapiroModSqQ 3 t - (2 ^ 3 : ℝ) = 0}.Finite ∧
      ({t ∈ Set.Icc 0 Real.pi | rudinShapiroModSqQ 3 t - (2 ^ 3 : ℝ) = 0}.ncard : ℝ) ≤
        (2 ^ 3 : ℝ) * (Real.pi - 0) / Real.pi +
          (8 / Real.pi) * Real.sqrt (2 * (2 ^ 3 : ℝ) * Real.log (2 ^ 3 : ℝ))) := by
  have h2 := rudinShapiroModSqP_sub_zeroSet_ncard_bounds (k := 2) le_rfl le_rfl
    Real.two_pi_pos.le le_rfl
  have h3 := rudinShapiroModSqQ_sub_zeroSet_ncard_bounds (k := 3) (by decide) le_rfl
    Real.pi_nonneg (by linarith [Real.pi_pos])
  exact ⟨⟨h2.1, h2.2.1⟩, ⟨h3.1, h3.2.2⟩⟩

end Papers.arxiv_2210_04385

end
