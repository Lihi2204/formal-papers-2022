module

/- Source paper attribution (adapted work):
   Adapted from: Mumtaz Hussain, Bixuan Li, and Nikita Shulga, "A Hausdorff dimension analysis
   of sets with the product of consecutive vs single partial quotients in continued fractions",
   arXiv:2208.09091 (v1), https://arxiv.org/abs/2208.09091. Copyright (c) 2022 the authors,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5).
   Modifications: AI-generated Lean 4 formalization; no endorsement by the authors is implied.
-/

public import Papers.arxiv_2208_09091.CriticalExponents.Defs
public import Papers.arxiv_2208_09091.Preliminaries

import Papers.arxiv_2208_09091.CriticalExponents.Limits
import Papers.arxiv_2208_09091.SuperExponential
import Papers.arxiv_2208_09091.SupportingCantor.LowerBound
import Papers.arxiv_2208_09091.SupportingCantor.UpperBound

/-!
# Exponential Regime (Theorem 1.8) and Exponential Boundary Examples (Proposition 1.5)

Complete Hausdorff dimension analysis of the exponential consecutive-vs-single exceptional set
$\mathcal{F}_{B_1, B_2}$ (`expConsecVsSingleSet`) and the critical-boundary exponential sets
$E_1$ (`boundaryExpSetOne`) and $E_2$ (`boundaryExpSetTwo`) for `arXiv:2208.09091v1`
(Section 4, Theorem 1.8 `\label{specific}`, and Section 6.1, Proposition 1.5 `\label{Prop1}`):

1. **Exponential regime (Section 4, Theorem 1.8 `\label{specific}`)**:
   - Case $B_1^{s_0} \le B_2$:
     $\dim_H \mathcal{F}_{B_1, B_2} = s_0(B_1)$ (`dimH_expConsecVsSingleSet_of_rpow_le`).
   - Case $B_1^{1 / 2} < B_2 \le B_1^{s_0}$:
     $\dim_H \mathcal{F}_{B_1, B_2} = g_{B_1, B_2}$ (`dimH_expConsecVsSingleSet_of_rpow_half_lt`).
   - Case $B_2 \le B_1^{1 / 2}$:
     $\mathcal{F}_{B_1, B_2} = \emptyset$ (`expConsecVsSingleSet_eq_empty_of_rpow_half_ge`).
   - Unified Theorem 1.8 (`dimH_expConsecVsSingleSet`), sharp emptiness equivalence
     (`expConsecVsSingleSet_eq_empty_iff`), and concrete intended-domain non-vacuity witnesses
     (`nonvacuity_expConsecVsSingleSet`).
2. **Exponential boundary examples at $B_1 = B_2^2 < \infty$ (Section 6.1, Proposition 1.5
   `\label{Prop1}`)**:
   - Exact logarithmic growth rates for $E_2$ (`tendsto_expLogRate_boundaryExpSetTwo`).
   - Exact Hausdorff dimension $\dim_H E_2 = g_{B_2^2, B_2}$ (`dimH_boundaryExpSetTwo`).
   - Complete packaged Proposition 1.5 (`prop_boundaryExp`) and concrete intended-domain witness
     at $B_2 = 2$ (`nonvacuity_boundaryExp`).

## Main declarations

- Theorem 1.8 (`\label{specific}`): `dimH_expConsecVsSingleSet_of_rpow_le`,
  `dimH_expConsecVsSingleSet_of_rpow_half_lt`, `expConsecVsSingleSet_eq_empty_of_rpow_half_ge`,
  `dimH_expConsecVsSingleSet`, `expConsecVsSingleSet_nonempty_of_rpow_half_lt`,
  `expConsecVsSingleSet_eq_empty_iff`, `nonvacuity_expConsecVsSingleSet`.
- Proposition 1.5 (`\label{Prop1}`): `tendsto_expLogRate_boundaryExpSetTwo`,
  `dimH_boundaryExpSetTwo`, `prop_boundaryExp`, `nonvacuity_boundaryExp`.

## Source correspondence

- `arXiv:2208.09091v1`, Theorem 1.8 (`\label{specific}`, Section 1 lines 675–687 and Section 4
  lines 1433–1542): `dimH_expConsecVsSingleSet_of_rpow_le`,
  `dimH_expConsecVsSingleSet_of_rpow_half_lt`, `expConsecVsSingleSet_eq_empty_of_rpow_half_ge`,
  `dimH_expConsecVsSingleSet`.
- `arXiv:2208.09091v1`, Proposition 1.5 (`\label{Prop1}`, Section 1 lines 594–617 and Section 6.1
  lines 1799–1839): `tendsto_expLogRate_boundaryExpSetTwo`, `dimH_boundaryExpSetTwo`,
  `prop_boundaryExp`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2208_09091

open GenContFract

/-! ### Section 1: Exponential Regime (Section 4, Theorem 1.8 `\label{specific}`) -/

section ExponentialRegime

private lemma nonempty_of_dimH_pos {S : Set ℝ} (h : 0 < dimH S) : S.Nonempty := by
  by_contra hne
  rw [Set.not_nonempty_iff_eq_empty.mp hne, dimH_empty] at h
  exact lt_irrefl 0 h

private lemma sparseCantorSet_subset_expConsecVsSingleSet {nSeq : ℕ → ℕ} {N M : ℕ}
    {c₁ c₂ A₁ A₂ B₁ B₂ ε : ℝ} (hB₂ : 1 < B₂) (hc₂ : 0 ≤ c₂) (hc : 1 ≤ c₁ * c₂)
    (hA₁ : 0 < A₁) (hA₁_le : A₁ ≤ B₂) (hc₁A₁ : 2 * c₁ * A₁ ≤ 1)
    (hA₂ : 0 ≤ A₂) (hA₂_lt : A₂ < B₂) (hprod : A₁ * A₂ = B₁)
    (hs : IsSparseSeq nSeq N M c₁ c₂ A₁ A₂ ε) :
    sparseCantorSet nSeq N M c₁ c₂ A₁ A₂ ⊆ expConsecVsSingleSet B₁ B₂ := by
  have hB₂0 : 0 < B₂ := zero_lt_one.trans hB₂
  have hmono : StrictMono nSeq :=
    strictMono_nat_of_lt_succ fun k ↦ by have := hs.step_two k; omega
  intro x hx
  rw [mem_expConsecVsSingleSet_iff]
  refine ⟨hx.1, ?_, ?_⟩
  · rw [frequently_atTop]
    intro K
    refine ⟨nSeq K, hmono.id_le K, ?_⟩
    have hnk1 : 1 ≤ nSeq K := hs.one_le_zero.trans (hmono.monotone (Nat.zero_le K))
    have hd1 := hx.2 (nSeq K) hnk1
    rw [sparseDigitFinset_nSeq, mem_sparseBurstRange_iff] at hd1
    have hd2 := hx.2 (nSeq K + 1) (by omega)
    rw [sparseDigitFinset_nSeq_add_one hs.one_le_zero hs.step_two, mem_sparseBurstRange_iff] at hd2
    have hmul : (c₁ * A₁ ^ nSeq K) * (c₂ * A₂ ^ nSeq K) ≤
        (cfDigit x (nSeq K) : ℝ) * (cfDigit x (nSeq K + 1) : ℝ) :=
      mul_le_mul hd1.1 hd2.1 (by positivity) (Nat.cast_nonneg _)
    have hrewrite : (c₁ * A₁ ^ nSeq K) * (c₂ * A₂ ^ nSeq K) = (c₁ * c₂) * B₁ ^ nSeq K := by
      rw [← hprod, mul_pow]; ring
    have hB₁_nn : 0 ≤ B₁ ^ nSeq K := by rw [← hprod]; positivity
    calc B₁ ^ nSeq K = 1 * B₁ ^ nSeq K := (one_mul _).symm
      _ ≤ (c₁ * c₂) * B₁ ^ nSeq K := mul_le_mul_of_nonneg_right hc hB₁_nn
      _ = (c₁ * A₁ ^ nSeq K) * (c₂ * A₂ ^ nSeq K) := hrewrite.symm
      _ ≤ (cfDigit x (nSeq K) : ℝ) * (cfDigit x (nSeq K + 1) : ℝ) := hmul
  · have hev_small : ∀ᶠ m : ℕ in atTop, max (M : ℝ) 2 < B₂ ^ m :=
      (tendsto_pow_atTop_atTop_of_one_lt hB₂).eventually_gt_atTop (max (M : ℝ) 2)
    have hev_burst₂ : ∀ᶠ m : ℕ in atTop, 2 * c₂ * A₂ ^ m ≤ B₂ ^ m := by
      have hrat_nn : 0 ≤ A₂ / B₂ := div_nonneg hA₂ hB₂0.le
      have hrat_lt : A₂ / B₂ < 1 := (div_lt_one hB₂0).mpr hA₂_lt
      have htend : Tendsto (fun m : ℕ ↦ (2 * c₂) * (A₂ / B₂) ^ m) atTop (𝓝 0) := by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hrat_nn hrat_lt).const_mul (2 * c₂)
      filter_upwards [htend.eventually (gt_mem_nhds zero_lt_one)] with m hm
      have hB₂m : 0 < B₂ ^ m := pow_pos hB₂0 m
      have hmul := mul_le_mul_of_nonneg_right hm.le hB₂m.le
      have hlhs : (2 * c₂) * (A₂ / B₂) ^ m * B₂ ^ m = 2 * c₂ * A₂ ^ m := by
        rw [div_pow]; field_simp [hB₂m.ne']
      linarith
    filter_upwards [hev_small, hev_burst₂] with m hsmall hburst₂
    have hcases := sparseIndex_four_cases hs.one_le_zero hs.step_two N (m := m + 1) (by omega)
    generalize hk : sparseBlockIdx nSeq (m + 1) = k at hcases
    have hd := hx.2 (m + 1) (by omega)
    rcases hcases with ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩ | hm1 | hm2
    · rw [sparseDigitFinset_of_word hs.one_le_zero hs.step_two N M c₁ c₂ A₁ A₂ hlo hhi,
        Finset.mem_Icc] at hd
      have hleM : (cfDigit x (m + 1) : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr hd.2
      exact hleM.trans_lt ((le_max_left (M : ℝ) 2).trans_lt hsmall)
    · rw [sparseDigitFinset_of_pad hs.one_le_zero hs.step_two N M c₁ c₂ A₁ A₂ hlo hhi,
        Finset.mem_singleton] at hd
      rw [hd]; norm_num
      exact (le_max_right (M : ℝ) 2).trans_lt hsmall
    · have hfin : sparseDigitFinset nSeq N M c₁ c₂ A₁ A₂ (m + 1) =
          sparseBurstRange c₁ A₁ (m + 1) := by
        rw [hm1, sparseDigitFinset_nSeq]
      rw [hfin, mem_sparseBurstRange_iff] at hd
      calc (cfDigit x (m + 1) : ℝ) < 2 * c₁ * A₁ ^ (m + 1) := hd.2
        _ = (2 * c₁ * A₁) * A₁ ^ m := by rw [pow_succ]; ring
        _ ≤ 1 * B₂ ^ m :=
            mul_le_mul hc₁A₁ (pow_le_pow_left₀ hA₁.le hA₁_le m) (pow_nonneg hA₁.le m) zero_le_one
        _ = B₂ ^ m := one_mul _
    · have hnk : nSeq k = m := by omega
      have hfin : sparseDigitFinset nSeq N M c₁ c₂ A₁ A₂ (m + 1) =
          sparseBurstRange c₂ A₂ m := by
        rw [hm2, sparseDigitFinset_nSeq_add_one hs.one_le_zero hs.step_two, hnk]
      rw [hfin, mem_sparseBurstRange_iff] at hd
      exact hd.2.trans_le hburst₂

/-- For `1 < B₁` and `B₁ ^ (prodCritExp B₁) ≤ B₂`,
`dimH (expConsecVsSingleSet B₁ B₂) = ENNReal.ofReal (prodCritExp B₁)`. -/
theorem dimH_expConsecVsSingleSet_of_rpow_le {B₁ B₂ : ℝ} (hB₁ : 1 < B₁)
    (hB : B₁ ^ (prodCritExp B₁) ≤ B₂) :
    dimH (expConsecVsSingleSet B₁ B₂) = ENNReal.ofReal (prodCritExp B₁) := by
  refine le_antisymm (dimH_expConsecVsSingleSet_le_prodCritExp hB₁) ?_
  have hB₁0 : 0 < B₁ := zero_lt_one.trans hB₁
  obtain ⟨hs₀_half, hs₀_lt1⟩ := half_lt_prodCritExp_and_lt_one hB₁
  let A₁ : ℝ := B₁ ^ (prodCritExp B₁)
  let A₂ : ℝ := B₁ ^ (1 - prodCritExp B₁)
  have hA₁ : 1 < A₁ := Real.one_lt_rpow hB₁ (by linarith)
  have hA₂ : 1 < A₂ := Real.one_lt_rpow hB₁ (by linarith)
  have hB₂ : 1 < B₂ := hA₁.trans_le hB
  have hB₂0 : 0 < B₂ := zero_lt_one.trans hB₂
  have hA₂_lt_A₁ : A₂ < A₁ := Real.rpow_lt_rpow_of_exponent_lt hB₁ (by linarith)
  have hA₂_lt_B₂ : A₂ < B₂ := hA₂_lt_A₁.trans_le hB
  have hprod : A₁ * A₂ = B₁ := by
    dsimp only [A₁, A₂]
    rw [← Real.rpow_add hB₁0, add_sub_cancel, Real.rpow_one]
  let c₁ : ℝ := 1 / (4 * B₂)
  let c₂ : ℝ := 4 * B₂
  have hc₁ : 0 < c₁ := by positivity
  have hc₂ : 0 < c₂ := by positivity
  have hc : 1 ≤ c₁ * c₂ := by
    dsimp only [c₁, c₂]; field_simp [hB₂0.ne']; exact le_rfl
  have hc₁A₁ : 2 * c₁ * A₁ ≤ 1 := by
    dsimp only [c₁]
    rw [show 2 * (1 / (4 * B₂)) * A₁ = A₁ / (2 * B₂) by ring, div_le_one (by positivity)]
    linarith [hB]
  have hlow := le_dimH_of_forall_sparseCantorSet_subset (P := fun _ ↦ True)
    (Eventually.of_forall fun _ ↦ trivial).frequently hc₁ hc₂ hA₁ hA₂.le
    (fun h ↦ absurd h hA₂.ne')
    (fun _ _ _ hs _ ↦ sparseCantorSet_subset_expConsecVsSingleSet hB₂ hc₂.le hc
      (zero_lt_one.trans hA₁) hB hc₁A₁ (zero_lt_one.trans hA₂).le hA₂_lt_B₂ hprod hs)
  have hmin : min (singleCritExp A₁) (mixedCritExp (A₁ * A₂) A₁) = prodCritExp B₁ := by
    rw [hprod]
    dsimp only [A₁]
    rw [singleCritExp_rpow_prodCritExp hB₁, mixedCritExp_rpow_prodCritExp hB₁, min_self]
  rwa [hmin] at hlow

/-- For `1 < B₁`, `B₁ ^ (1 / 2 : ℝ) < B₂`, and `B₂ ≤ B₁ ^ (prodCritExp B₁)`,
`dimH (expConsecVsSingleSet B₁ B₂) = ENNReal.ofReal (mixedCritExp B₁ B₂)`. -/
theorem dimH_expConsecVsSingleSet_of_rpow_half_lt {B₁ B₂ : ℝ} (hB₁ : 1 < B₁)
    (hlo : B₁ ^ (1 / 2 : ℝ) < B₂) (hhi : B₂ ≤ B₁ ^ (prodCritExp B₁)) :
    dimH (expConsecVsSingleSet B₁ B₂) = ENNReal.ofReal (mixedCritExp B₁ B₂) := by
  have hB₁0 : 0 < B₁ := zero_lt_one.trans hB₁
  have hB₂ : 1 < B₂ :=
    (Real.one_lt_rpow hB₁ (by norm_num : (0 : ℝ) < 1 / 2)).trans hlo
  have hB₂0 : 0 < B₂ := zero_lt_one.trans hB₂
  refine le_antisymm (dimH_expConsecVsSingleSet_le_mixedCritExp hB₁ hB₂.le) ?_
  have hB₂_lt_B₁ : B₂ < B₁ :=
    hhi.trans_lt
      ((Real.rpow_lt_rpow_of_exponent_lt hB₁ (prodCritExp_lt_one hB₁)).trans_eq
        (Real.rpow_one B₁))
  let A₂ : ℝ := B₁ / B₂
  have hA₂ : 1 < A₂ := (one_lt_div hB₂0).mpr hB₂_lt_B₁
  have hB₁_lt_sq : B₁ < B₂ ^ 2 := by
    have hsq := pow_lt_pow_left₀ hlo (Real.rpow_nonneg hB₁0.le _) (by omega : 2 ≠ 0)
    have hhalf_sq : (B₁ ^ (1 / 2 : ℝ)) ^ 2 = B₁ := by
      rw [← Real.rpow_natCast (B₁ ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul hB₁0.le]; norm_num
    rwa [hhalf_sq] at hsq
  have hA₂_lt_B₂ : A₂ < B₂ := (div_lt_iff₀ hB₂0).mpr (by rwa [← sq])
  have hprod : B₂ * A₂ = B₁ := mul_div_cancel₀ B₁ hB₂0.ne'
  let c₁ : ℝ := 1 / (4 * B₂)
  let c₂ : ℝ := 4 * B₂
  have hc₁ : 0 < c₁ := by positivity
  have hc₂ : 0 < c₂ := by positivity
  have hc : 1 ≤ c₁ * c₂ := by
    dsimp only [c₁, c₂]; field_simp [hB₂0.ne']; exact le_rfl
  have hc₁A₁ : 2 * c₁ * B₂ ≤ 1 := by
    dsimp only [c₁]
    rw [show 2 * (1 / (4 * B₂)) * B₂ = 1 / 2 by field_simp [hB₂0.ne']; ring]
    norm_num
  have hlow := le_dimH_of_forall_sparseCantorSet_subset (P := fun _ ↦ True)
    (Eventually.of_forall fun _ ↦ trivial).frequently hc₁ hc₂ hB₂ hA₂.le
    (fun h ↦ absurd h hA₂.ne')
    (fun _ _ _ hs _ ↦ sparseCantorSet_subset_expConsecVsSingleSet hB₂ hc₂.le hc
      hB₂0 le_rfl hc₁A₁ (zero_lt_one.trans hA₂).le hA₂_lt_B₂ hprod hs)
  rw [hprod, (mixedCritExp_le_singleCritExp_of_le hB₁ hB₂ hhi).2.2.1] at hlow
  exact hlow

/-- For `1 < B₁`, `1 < B₂`, and `B₂ ≤ B₁ ^ (1 / 2 : ℝ)`, `expConsecVsSingleSet B₁ B₂ = ∅`. -/
theorem expConsecVsSingleSet_eq_empty_of_rpow_half_ge {B₁ B₂ : ℝ} (hB₁ : 1 < B₁) (hB₂ : 1 < B₂)
    (hB : B₂ ≤ B₁ ^ (1 / 2 : ℝ)) : expConsecVsSingleSet B₁ B₂ = ∅ :=
  expConsecVsSingleSet_eq_empty_of_le_rpow_half (zero_lt_one.trans hB₁).le hB₂.le hB

/-- Complete three-branch Hausdorff dimension trichotomy for `expConsecVsSingleSet B₁ B₂`
($\mathcal{F}_{B_1, B_2}$) when `1 < B₁` and `1 < B₂`. -/
theorem dimH_expConsecVsSingleSet {B₁ B₂ : ℝ} (hB₁ : 1 < B₁) (hB₂ : 1 < B₂) :
    (B₁ ^ (prodCritExp B₁) ≤ B₂ →
      dimH (expConsecVsSingleSet B₁ B₂) = ENNReal.ofReal (prodCritExp B₁)) ∧
    (B₁ ^ (1 / 2 : ℝ) < B₂ → B₂ ≤ B₁ ^ (prodCritExp B₁) →
      dimH (expConsecVsSingleSet B₁ B₂) = ENNReal.ofReal (mixedCritExp B₁ B₂)) ∧
    (B₂ ≤ B₁ ^ (1 / 2 : ℝ) → expConsecVsSingleSet B₁ B₂ = ∅) :=
  ⟨fun h ↦ dimH_expConsecVsSingleSet_of_rpow_le hB₁ h,
   fun hlo hhi ↦ dimH_expConsecVsSingleSet_of_rpow_half_lt hB₁ hlo hhi,
   fun h ↦ expConsecVsSingleSet_eq_empty_of_rpow_half_ge hB₁ hB₂ h⟩

/-- Strict `1 / 2` Hausdorff dimension lower bound and non-emptiness of `expConsecVsSingleSet`
throughout the entire non-degenerate regime `1 < B₁`, `B₁ ^ (1 / 2 : ℝ) < B₂`. -/
theorem expConsecVsSingleSet_nonempty_of_rpow_half_lt {B₁ B₂ : ℝ} (hB₁ : 1 < B₁)
    (hlo : B₁ ^ (1 / 2 : ℝ) < B₂) :
    ENNReal.ofReal (1 / 2) < dimH (expConsecVsSingleSet B₁ B₂) ∧
      (expConsecVsSingleSet B₁ B₂).Nonempty := by
  have hB₂ : 1 < B₂ :=
    (Real.one_lt_rpow hB₁ (by norm_num : (0 : ℝ) < 1 / 2)).trans hlo
  have hdim : ENNReal.ofReal (1 / 2) < dimH (expConsecVsSingleSet B₁ B₂) := by
    rcases le_total (B₁ ^ (prodCritExp B₁)) B₂ with hge | hle
    · rw [dimH_expConsecVsSingleSet_of_rpow_le hB₁ hge]
      exact (ENNReal.ofReal_lt_ofReal_iff (by linarith [half_lt_prodCritExp hB₁])).mpr
        (half_lt_prodCritExp hB₁)
    · rw [dimH_expConsecVsSingleSet_of_rpow_half_lt hB₁ hlo hle]
      have hgt := (half_lt_mixedCritExp_and_lt_one hB₁ (zero_lt_one.trans hB₂)
        (one_le_mul_of_one_le_of_one_le hB₁.le hB₂.le)).1
      exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr hgt
  have hpos : 0 < dimH (expConsecVsSingleSet B₁ B₂) :=
    (ENNReal.ofReal_pos.mpr (by norm_num : (0 : ℝ) < 1 / 2)).trans hdim
  exact ⟨hdim, nonempty_of_dimH_pos hpos⟩

/-- Sharp emptiness characterization for `expConsecVsSingleSet B₁ B₂` (`1 < B₁`, `1 < B₂`):
`expConsecVsSingleSet B₁ B₂ = ∅ ↔ B₂ ≤ B₁ ^ (1 / 2 : ℝ)`. -/
theorem expConsecVsSingleSet_eq_empty_iff {B₁ B₂ : ℝ} (hB₁ : 1 < B₁) (hB₂ : 1 < B₂) :
    expConsecVsSingleSet B₁ B₂ = ∅ ↔ B₂ ≤ B₁ ^ (1 / 2 : ℝ) := by
  refine ⟨fun hemp ↦ ?_, fun hle ↦ expConsecVsSingleSet_eq_empty_of_rpow_half_ge hB₁ hB₂ hle⟩
  by_contra hlt
  have hne := (expConsecVsSingleSet_nonempty_of_rpow_half_lt hB₁ (not_le.mp hlt)).2
  rw [hemp] at hne
  exact Set.not_nonempty_empty hne

/-- Concrete intended-domain non-vacuity check for `expConsecVsSingleSet` across all three
exponential regimes at `B₁ = 4`:
- Upper regime (`B₂ = 4`): `4 ^ prodCritExp 4 ≤ 4`, `dimH = ENNReal.ofReal (prodCritExp 4)`,
  nonempty;
- Intermediate regime (`B₂ = (2 + 4 ^ prodCritExp 4) / 2`): strictly in
  `(4 ^ (1 / 2), 4 ^ prodCritExp 4)`, `dimH = ENNReal.ofReal (mixedCritExp 4 B₂)`, nonempty;
- Explicit integer pair `(B₁, B₂) = (4, 3)`: `1 / 2 < mixedCritExp 4 3 < 1` and
  `(expConsecVsSingleSet 4 3).Nonempty`;
- Empty regime (`B₂ = 2`): `2 ≤ 4 ^ (1 / 2)` and `expConsecVsSingleSet 4 2 = ∅`. -/
theorem nonvacuity_expConsecVsSingleSet :
    let Bmid : ℝ := (2 + (4 : ℝ) ^ (prodCritExp 4)) / 2
    ((4 : ℝ) ^ (prodCritExp 4) ≤ 4 ∧
      dimH (expConsecVsSingleSet 4 4) = ENNReal.ofReal (prodCritExp 4) ∧
      (expConsecVsSingleSet 4 4).Nonempty) ∧
    ((4 : ℝ) ^ (1 / 2 : ℝ) < Bmid ∧ Bmid < (4 : ℝ) ^ (prodCritExp 4) ∧
      dimH (expConsecVsSingleSet 4 Bmid) = ENNReal.ofReal (mixedCritExp 4 Bmid) ∧
      (expConsecVsSingleSet 4 Bmid).Nonempty) ∧
    (1 / 2 < mixedCritExp 4 3 ∧ mixedCritExp 4 3 < 1 ∧
      (expConsecVsSingleSet 4 3).Nonempty) ∧
    ((2 : ℝ) ≤ (4 : ℝ) ^ (1 / 2 : ℝ) ∧ expConsecVsSingleSet 4 2 = ∅) := by
  dsimp only
  have h4 : (1 : ℝ) < 4 := by norm_num
  have hhalf4 : (4 : ℝ) ^ (1 / 2 : ℝ) = 2 := by
    have h2 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
    rw [h2, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  obtain ⟨hs₀_gt, hs₀_lt⟩ := half_lt_prodCritExp_and_lt_one h4
  have hpow_gt2 : (2 : ℝ) < (4 : ℝ) ^ (prodCritExp 4) := by
    rw [← hhalf4]; exact Real.rpow_lt_rpow_of_exponent_lt h4 hs₀_gt
  have hpow_le4 : (4 : ℝ) ^ (prodCritExp 4) ≤ 4 :=
    (Real.rpow_le_rpow_of_exponent_le h4.le hs₀_lt.le).trans_eq (Real.rpow_one 4)
  let Bmid : ℝ := (2 + (4 : ℝ) ^ (prodCritExp 4)) / 2
  have hmid_lo : (4 : ℝ) ^ (1 / 2 : ℝ) < Bmid := by dsimp [Bmid]; linarith
  have hmid_hi : Bmid < (4 : ℝ) ^ (prodCritExp 4) := by dsimp [Bmid]; linarith
  have h3_gt : (4 : ℝ) ^ (1 / 2 : ℝ) < 3 := by rw [hhalf4]; norm_num
  have h4_gt : (4 : ℝ) ^ (1 / 2 : ℝ) < 4 := by rw [hhalf4]; norm_num
  have hg43 := half_lt_mixedCritExp_and_lt_one h4 (by norm_num : (0 : ℝ) < 3) (by norm_num)
  exact
    ⟨⟨hpow_le4, dimH_expConsecVsSingleSet_of_rpow_le h4 hpow_le4,
        (expConsecVsSingleSet_nonempty_of_rpow_half_lt h4 h4_gt).2⟩,
     ⟨hmid_lo, hmid_hi, dimH_expConsecVsSingleSet_of_rpow_half_lt h4 hmid_lo hmid_hi.le,
        (expConsecVsSingleSet_nonempty_of_rpow_half_lt h4 hmid_lo).2⟩,
     ⟨hg43.1, hg43.2, (expConsecVsSingleSet_nonempty_of_rpow_half_lt h4 h3_gt).2⟩,
     ⟨hhalf4.symm.le,
        expConsecVsSingleSet_eq_empty_of_rpow_half_ge h4 (by norm_num) hhalf4.symm.le⟩⟩

end ExponentialRegime

/-! ### Section 2: Exponential Boundary Examples (Section 6.1, Proposition 1.5 `\label{Prop1}`) -/

section BoundaryExamples

/-- Exact exponential logarithmic growth rates for `boundaryExpSetTwo B₂` ($E_2$, `1 < B₂`):
`expLogRate (fun n ↦ B₂ ^ (2 * n - 1)) → Real.log (B₂ ^ 2)` and
`expLogRate (fun n ↦ 3 * B₂ ^ (n + 1)) → Real.log B₂`. -/
theorem tendsto_expLogRate_boundaryExpSetTwo {B₂ : ℝ} (hB₂ : 1 < B₂) :
    Tendsto (expLogRate fun n ↦ B₂ ^ (2 * n - 1)) atTop (𝓝 (Real.log (B₂ ^ 2))) ∧
      Tendsto (expLogRate fun n ↦ 3 * B₂ ^ (n + 1)) atTop (𝓝 (Real.log B₂)) := by
  have hB₂0 : 0 < B₂ := zero_lt_one.trans hB₂
  refine ⟨?_, ?_⟩
  · have hsub : Tendsto (fun n : ℕ ↦ 2 * Real.log B₂ - Real.log B₂ / (n : ℝ)) atTop
        (𝓝 (2 * Real.log B₂ - 0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
    rw [sub_zero, show 2 * Real.log B₂ = Real.log (B₂ ^ 2) by
      rw [Real.log_pow]; push_cast; ring] at hsub
    refine hsub.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [expLogRate_def, Real.log_pow B₂ 2, Real.log_pow B₂ (2 * n - 1),
      Nat.cast_sub (by omega : 1 ≤ 2 * n), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    field_simp [hn0]
  · have hadd : Tendsto (fun n : ℕ ↦ (Real.log 3 + Real.log B₂) / (n : ℝ) + Real.log B₂) atTop
        (𝓝 (0 + Real.log B₂)) :=
      (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).add tendsto_const_nhds
    rw [zero_add] at hadd
    refine hadd.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [expLogRate_def, Real.log_mul (by norm_num) (pow_pos hB₂0 (n + 1)).ne', Real.log_pow,
      Nat.cast_add, Nat.cast_one]
    field_simp [hn0]; ring

private lemma sparseCantorSet_subset_boundaryExpSetTwo {nSeq : ℕ → ℕ} {N M : ℕ} {B₂ ε : ℝ}
    (hB₂ : 1 < B₂) (hs : IsSparseSeq nSeq N M 1 1 B₂ B₂ ε) :
    sparseCantorSet nSeq N M 1 1 B₂ B₂ ⊆ boundaryExpSetTwo B₂ := by
  have hB₂0 : 0 < B₂ := zero_lt_one.trans hB₂
  have hmono : StrictMono nSeq :=
    strictMono_nat_of_lt_succ fun k ↦ by have := hs.step_two k; omega
  intro x hx
  rw [mem_boundaryExpSetTwo_iff]
  refine ⟨hx.1, ?_, ?_⟩
  · rw [frequently_atTop]
    intro K
    refine ⟨nSeq K, hmono.id_le K, ?_⟩
    have hnk1 : 1 ≤ nSeq K := hs.one_le_zero.trans (hmono.monotone (Nat.zero_le K))
    have hd1 := hx.2 (nSeq K) hnk1
    rw [sparseDigitFinset_nSeq, mem_sparseBurstRange_iff, one_mul] at hd1
    have hd2 := hx.2 (nSeq K + 1) (by omega)
    rw [sparseDigitFinset_nSeq_add_one hs.one_le_zero hs.step_two, mem_sparseBurstRange_iff,
      one_mul] at hd2
    calc B₂ ^ (2 * nSeq K - 1)
        ≤ B₂ ^ (2 * nSeq K) := pow_le_pow_right₀ hB₂.le (Nat.sub_le _ 1)
      _ = B₂ ^ nSeq K * B₂ ^ nSeq K := by rw [two_mul, pow_add]
      _ ≤ (cfDigit x (nSeq K) : ℝ) * (cfDigit x (nSeq K + 1) : ℝ) :=
          mul_le_mul hd1.1 hd2.1 (pow_nonneg hB₂0.le _) (Nat.cast_nonneg _)
  · filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt hB₂).eventually_gt_atTop (max (M : ℝ) 2)]
      with m hsmall
    have hpow_lt : B₂ ^ m < B₂ ^ (m + 1) := by
      rw [pow_succ]; nlinarith [pow_pos hB₂0 m]
    have hpow_pos : 0 < B₂ ^ (m + 1) := pow_pos hB₂0 (m + 1)
    have hcases := sparseIndex_four_cases hs.one_le_zero hs.step_two N (m := m + 1) (by omega)
    generalize hk : sparseBlockIdx nSeq (m + 1) = k at hcases
    have hd := hx.2 (m + 1) (by omega)
    rcases hcases with ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩ | hm1 | hm2
    · rw [sparseDigitFinset_of_word hs.one_le_zero hs.step_two N M 1 1 B₂ B₂ hlo hhi,
        Finset.mem_Icc] at hd
      have hleM : (cfDigit x (m + 1) : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr hd.2
      linarith [le_max_left (M : ℝ) 2]
    · rw [sparseDigitFinset_of_pad hs.one_le_zero hs.step_two N M 1 1 B₂ B₂ hlo hhi,
        Finset.mem_singleton] at hd
      rw [hd]; norm_num
      linarith [le_max_right (M : ℝ) 2]
    · have hfin : sparseDigitFinset nSeq N M 1 1 B₂ B₂ (m + 1) =
          sparseBurstRange 1 B₂ (m + 1) := by
        rw [hm1, sparseDigitFinset_nSeq]
      rw [hfin, mem_sparseBurstRange_iff] at hd
      linarith [hd.2]
    · have hnk : nSeq k = m := by omega
      have hfin : sparseDigitFinset nSeq N M 1 1 B₂ B₂ (m + 1) = sparseBurstRange 1 B₂ m := by
        rw [hm2, sparseDigitFinset_nSeq_add_one hs.one_le_zero hs.step_two, hnk]
      rw [hfin, mem_sparseBurstRange_iff] at hd
      linarith [hd.2]

/-- **Hausdorff dimension of `boundaryExpSetTwo B₂`** ($\dim_H E_2 = g_{B_2^2, B_2}$ for
`1 < B₂`). -/
theorem dimH_boundaryExpSetTwo {B₂ : ℝ} (hB₂ : 1 < B₂) :
    dimH (boundaryExpSetTwo B₂) = ENNReal.ofReal (mixedCritExp (B₂ ^ 2) B₂) := by
  have hB₂0 : 0 < B₂ := zero_lt_one.trans hB₂
  have hB₁ : 1 < B₂ ^ 2 := by nlinarith
  have hrates := tendsto_expLogRate_boundaryExpSetTwo hB₂
  refine le_antisymm ?_ ?_
  · rw [boundaryExpSetTwo_def]
    exact dimH_consecVsSingleSet_le_mixedCritExp
      (Eventually.of_forall fun _ ↦ pow_pos hB₂0 _) hB₁ hB₂
      (EReal.tendsto_coe.mpr hrates.1).liminf_eq.symm.le hrates.2
  · have hlow := le_dimH_of_forall_sparseCantorSet_subset (P := fun _ ↦ True)
      (Eventually.of_forall fun _ ↦ trivial).frequently zero_lt_one zero_lt_one hB₂ hB₂.le
      (fun _ ↦ le_rfl)
      (fun _ _ _ hs _ ↦ sparseCantorSet_subset_boundaryExpSetTwo hB₂ hs)
    have hB₂_le : B₂ ≤ (B₂ ^ 2) ^ (prodCritExp (B₂ ^ 2)) := by
      have hhalf : (B₂ ^ 2) ^ (1 / 2 : ℝ) = B₂ := by
        rw [← Real.rpow_natCast B₂ 2, ← Real.rpow_mul hB₂0.le]; norm_num
      exact hhalf.symm.trans_le
        (Real.rpow_le_rpow_of_exponent_le hB₁.le (half_lt_prodCritExp hB₁).le)
    rw [← sq B₂, (mixedCritExp_le_singleCritExp_of_le hB₁ hB₂ hB₂_le).2.2.1] at hlow
    exact hlow

/-- Exponential boundary dichotomy at $B_1 = B_2^2 < \infty$ (`1 < B₂`): both
`boundaryExpSetOne B₂` ($E_1$) and `boundaryExpSetTwo B₂` ($E_2$) share the exact exponential
growth rates $\log (B_2^2)$ and $\log B_2$, yet $E_1 = \emptyset$ whereas
$\dim_H E_2 = g_{B_2^2, B_2}$. -/
theorem prop_boundaryExp {B₂ : ℝ} (hB₂ : 1 < B₂) :
    Tendsto (expLogRate fun n ↦ B₂ ^ (2 * n)) atTop (𝓝 (Real.log (B₂ ^ 2))) ∧
      Tendsto (expLogRate fun n ↦ B₂ ^ n) atTop (𝓝 (Real.log B₂)) ∧
      Tendsto (expLogRate fun n ↦ B₂ ^ (2 * n - 1)) atTop (𝓝 (Real.log (B₂ ^ 2))) ∧
      Tendsto (expLogRate fun n ↦ 3 * B₂ ^ (n + 1)) atTop (𝓝 (Real.log B₂)) ∧
      boundaryExpSetOne B₂ = ∅ ∧
      dimH (boundaryExpSetTwo B₂) = ENNReal.ofReal (mixedCritExp (B₂ ^ 2) B₂) := by
  have h1 := tendsto_expLogRate_boundaryExpSetOne (zero_lt_one.trans hB₂)
  have h2 := tendsto_expLogRate_boundaryExpSetTwo hB₂
  exact ⟨h1.1, h1.2, h2.1, h2.2, boundaryExpSetOne_eq_empty hB₂.le, dimH_boundaryExpSetTwo hB₂⟩

/-- Concrete intended-domain non-vacuity check at the exponential boundary `B₂ = 2` (`B₁ = 4`):
`boundaryExpSetOne 2 = ∅`, `dimH (boundaryExpSetTwo 2) = ENNReal.ofReal (mixedCritExp 4 2)`,
`1 / 2 < mixedCritExp 4 2 < 1`, and `(boundaryExpSetTwo 2).Nonempty`. -/
theorem nonvacuity_boundaryExp :
    boundaryExpSetOne 2 = ∅ ∧
      dimH (boundaryExpSetTwo 2) = ENNReal.ofReal (mixedCritExp 4 2) ∧
      1 / 2 < mixedCritExp 4 2 ∧ mixedCritExp 4 2 < 1 ∧
      (boundaryExpSetTwo 2).Nonempty := by
  have h2 : (1 : ℝ) < 2 := by norm_num
  have hprop := prop_boundaryExp h2
  have hdim : dimH (boundaryExpSetTwo 2) = ENNReal.ofReal (mixedCritExp 4 2) := by
    simpa [show (2 : ℝ) ^ 2 = 4 by norm_num] using hprop.2.2.2.2.2
  have hg := half_lt_mixedCritExp_and_lt_one (by norm_num : (1 : ℝ) < 4)
    (by norm_num : (0 : ℝ) < 2) (by norm_num)
  have hpos : 0 < dimH (boundaryExpSetTwo 2) := by
    rw [hdim]
    exact ENNReal.ofReal_pos.mpr (by linarith [hg.1])
  exact ⟨hprop.2.2.2.2.1, hdim, hg.1, hg.2, nonempty_of_dimH_pos hpos⟩

end BoundaryExamples

end Papers.arxiv_2208_09091
