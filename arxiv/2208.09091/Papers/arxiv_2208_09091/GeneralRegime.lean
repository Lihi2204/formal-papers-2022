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

import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Papers.arxiv_2208_09091.CriticalExponents.Limits
import Papers.arxiv_2208_09091.SuperExponential
import Papers.arxiv_2208_09091.SupportingCantor.LowerBound
import Papers.arxiv_2208_09091.SupportingCantor.UpperBound

/-!
# General-Regime Hausdorff Dimension Theorems (`arXiv:2208.09091v1`)

Complete Hausdorff dimension formulas for general approximation functions $\Phi, \Phi_1, \Phi_2$
and super-exponential boundary examples for `arXiv:2208.09091v1` (Theorems 1.1–1.4, Section 5,
and Proposition 1.6):

1. **Auxiliary dimension and sparse-Cantor inclusion helpers**: `dimH_le_one_of_subset_Ico`,
   `singleCritExp_le_mixedCritExp_self`, and uniform sparse-Cantor subset inclusions into
   `singleQuotientSet`, `consecProductSet`, and `consecVsSingleSet`.
2. **Theorem 1.1 (`\label{WaWu}`, Wang–Wu)**: finite-$B$ Hausdorff dimension formulas and
   complete four-regime classification `dimH_singleQuotientSet_classification` for
   `singleQuotientSet Φ` ($\mathcal{E}_1(\Phi)$) across $B = 1$, $1 < B < \infty$, and
   $B = \infty$ ($1 \le b < \infty$ and $b = \infty$).
3. **Theorem 1.2 (`\label{HWXthm}`, Huang–Wu–Xu)**: finite-$B$ Hausdorff dimension formulas and
   complete four-regime classification `dimH_consecProductSet_classification` for
   `consecProductSet Φ` ($\mathcal{E}_2(\Phi)$) across $B = 1$, $1 < B < \infty$, and
   $B = \infty$ ($1 \le b < \infty$ and $b = \infty$).
4. **Theorem 1.3 (`\label{BBHthm}`, Bakhtawar–Bos–Hussain)**: finite-$B$ Hausdorff dimension
   formula and complete three-regime classification `dimH_sameRateConsecVsSingleSet_classification`
   for `sameRateConsecVsSingleSet Φ` ($\mathcal{F}(\Phi)$) across $1 < B < \infty$ and
   $B = \infty$ ($1 \le b < \infty$ and $b = \infty$).
5. **Theorem 1.4 (`\label{general}`, Section 5)**: complete six-case Hausdorff dimension
   classification of `consecVsSingleSet Φ₁ Φ₂` ($\mathcal{F}(\Phi_1, \Phi_2)$), including the
   sharp repaired Case 1b ($B_1 = 1$, $1 < B_2 \le \infty$) excluding only $(B_1, B_2) = (1, 1)$.
6. **Proposition 1.6 (`\label{Prop2}`) and non-vacuity**: packaged super-exponential boundary
   theorem `prop_boundarySuperExp` ($P_1, P_2$) together with concrete intended-domain witnesses.

## Main declarations

- Helpers: `dimH_le_one_of_subset_Ico`, `singleCritExp_le_mixedCritExp_self`.
- Theorem 1.1 (`\label{WaWu}`): `dimH_singleQuotientSet_of_liminf_expLogRate_eq_zero`,
  `dimH_singleQuotientSet_of_liminf_expLogRate_eq`, `dimH_singleQuotientSet_pow`,
  `dimH_singleQuotientSet_classification`.
- Theorem 1.2 (`\label{HWXthm}`): `dimH_consecProductSet_of_liminf_expLogRate_eq_zero`,
  `dimH_consecProductSet_of_liminf_expLogRate_eq`, `dimH_consecProductSet_pow`,
  `dimH_consecProductSet_classification`.
- Theorem 1.3 (`\label{BBHthm}`): `dimH_sameRateConsecVsSingleSet_of_liminf_expLogRate_eq`,
  `dimH_sameRateConsecVsSingleSet_pow`, `dimH_sameRateConsecVsSingleSet_classification`.
- Theorem 1.4 (`\label{general}`): `dimH_consecVsSingleSet_of_rpow_half_lt_and_le_rpow`,
  `dimH_consecVsSingleSet_of_rpow_le`,
  `dimH_consecVsSingleSet_of_liminf_expLogRate_and_tendsto_atTop`,
  `dimH_consecVsSingleSet_of_B1_one_of_one_lt_B2`,
  `dimH_consecVsSingleSet_of_B1_one_of_tendsto_atTop`,
  `dimH_consecVsSingleSet_of_superExpLogRate_tendsto_lt`,
  `dimH_consecVsSingleSet_of_superExpLogRate_tendsto_atTop`,
  `consecVsSingleSet_eq_empty_of_liminf_expLogRate_eq_top_and_superExpLogRate_lt`,
  `consecVsSingleSet_eq_empty_of_liminf_expLogRate_and_superExpLogRate_eq_top`,
  `consecVsSingleSet_case6_dichotomy`, `dimH_consecVsSingleSet_classification`.
- Proposition 1.6 (`\label{Prop2}`) and non-vacuity: `prop_boundarySuperExp`,
  `nonvacuity_generalRegime_witnesses`.

## Source correspondence

- `arXiv:2208.09091v1`, `\label{WaWu}` (lines 430–449): Section 2.
- `arXiv:2208.09091v1`, `\label{HWXthm}` (lines 460–477): Section 3.
- `arXiv:2208.09091v1`, `\label{BBHthm}` (lines 504–516): Section 4.
- `arXiv:2208.09091v1`, `\label{general}` and `\label{FPhi1Phi2}` (lines 544–589, 1548–1793):
  Section 5.
- `arXiv:2208.09091v1`, `\label{Prop2}` (lines 620–643, 1840–1866): Section 6.

## Formalization Notes

1. In `arXiv:2208.09091v1`, Theorem 1.4 (`\label{general}`, line 574) and Section 5 (Case 1,
   line 1561), the finite-$B_1$ branch $B_1^{s_0} \le B_2$ does not exclude $(B_1, B_2) = (1, 1)$,
   where $\mathcal{F}(n \mapsto n^4, n \mapsto n) = \emptyset$ has dimension $0$ rather than
   $s_0(1) = 1$ (see `erratum_consecVsSingleSet_empty_at_one_one` in `SuperExponential`).
   `dimH_consecVsSingleSet_of_B1_one_of_one_lt_B2` and
   `dimH_consecVsSingleSet_of_B1_one_of_tendsto_atTop` establish the sharp repaired Case 1b for
   all $1 < B_2 \le \infty$.
-/

@[expose] public section

open Filter Function MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2208_09091

open GenContFract

/-! ### Section 1: Auxiliary Dimension Bounds and Sparse-Cantor Inclusions -/

section GeneralRegimeHelpers

/-- Every subset of `[0, 1)` has Hausdorff dimension at most `1`. -/
theorem dimH_le_one_of_subset_Ico {S : Set ℝ} (hS : S ⊆ Set.Ico (0 : ℝ) 1) : dimH S ≤ 1 :=
  (dimH_mono hS).trans ((dimH_mono (Set.subset_univ _)).trans_eq Real.dimH_univ)

/-- For `1 < A₁`, the single-quotient critical exponent is bounded above by the diagonal mixed
critical exponent: `singleCritExp A₁ ≤ mixedCritExp A₁ A₁`. -/
theorem singleCritExp_le_mixedCritExp_self {A₁ : ℝ} (hA₁ : 1 < A₁) :
    singleCritExp A₁ ≤ mixedCritExp A₁ A₁ := by
  have hpow : A₁ ^ (prodCritExp A₁) ≤ A₁ :=
    (Real.rpow_le_rpow_of_exponent_le hA₁.le (prodCritExp_lt_one hA₁).le).trans_eq
      (Real.rpow_one A₁)
  have hcmp := prodCritExp_le_mixedCritExp_of_le hA₁ hpow
  exact hcmp.1.trans hcmp.2.1

private lemma eventually_mul_pow_lt_pow {C A B : ℝ} (hA : 0 < A) (hAB : A < B) :
    ∀ᶠ m : ℕ in atTop, C * A ^ m < B ^ m := by
  have hrat : 1 < B / A := (one_lt_div hA).mpr hAB
  filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt hrat).eventually_gt_atTop C] with m hm
  have hmul := mul_lt_mul_of_pos_right hm (pow_pos hA m)
  have hrhs : (B / A) ^ m * A ^ m = B ^ m := by
    rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero m hA.ne')]
  linarith

private lemma eventually_rpow_le_of_tendsto_expLogRate_atTop {Φ : ℕ → ℝ} {c : ℝ}
    (hΦ : ∀ᶠ n in atTop, 0 < Φ n) (hc : 0 < c) (htop : Tendsto (expLogRate Φ) atTop atTop) :
    ∀ᶠ n : ℕ in atTop, c ^ n ≤ Φ n := by
  have hlim : Filter.liminf (fun n ↦ (expLogRate Φ n : EReal)) atTop = ⊤ :=
    (EReal.tendsto_coe_nhds_top_iff.mpr htop).liminf_eq
  exact (eventually_rpow_le_of_liminf_expLogRate_eq_top hΦ hc hlim).mono fun _ hn ↦ by
    rwa [Real.rpow_natCast] at hn

private lemma eventually_one_lt_of_liminf_expLogRate_eq_top' {Φ : ℕ → ℝ}
    (hΦ : ∀ᶠ n in atTop, 0 < Φ n)
    (hB : Filter.liminf (fun n ↦ (expLogRate Φ n : EReal)) atTop = ⊤) :
    ∀ᶠ n : ℕ in atTop, 1 < Φ n := by
  filter_upwards [eventually_rpow_le_of_liminf_expLogRate_eq_top hΦ two_pos hB,
    eventually_ge_atTop 1] with n hn hn1
  rw [Real.rpow_natCast] at hn
  have h2 : (2 : ℝ) ≤ (2 : ℝ) ^ n := by
    simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hn1
  linarith

private lemma tendsto_expLogRate_pow (B : ℝ) :
    Tendsto (expLogRate fun n ↦ B ^ n) atTop (𝓝 (Real.log B)) ∧
      Filter.liminf (fun n ↦ (expLogRate (fun k ↦ B ^ k) n : EReal)) atTop =
        (Real.log B : EReal) := by
  have htend : Tendsto (expLogRate fun n ↦ B ^ n) atTop (𝓝 (Real.log B)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [expLogRate_def, Real.log_pow, mul_div_cancel_left₀ _ hn0]
  exact ⟨htend, (EReal.tendsto_coe.mpr htend).liminf_eq⟩

private lemma sparseCantorSet_subset_singleQuotientSet {Φ : ℕ → ℝ} {nSeq : ℕ → ℕ} {N M : ℕ}
    {A₁ ε : ℝ} (hs : IsSparseSeq nSeq N M 1 1 A₁ 1 ε)
    (hP : ∀ k, Φ (nSeq k) ≤ A₁ ^ (nSeq k)) :
    sparseCantorSet nSeq N M 1 1 A₁ 1 ⊆ singleQuotientSet Φ := by
  have hmono : StrictMono nSeq :=
    strictMono_nat_of_lt_succ fun j ↦ by have := hs.step_two j; omega
  intro x hx
  refine ⟨hx.1, frequently_atTop.mpr fun K ↦ ⟨nSeq K, hmono.id_le K, ?_⟩⟩
  have hmem := hx.2 (nSeq K) (hs.one_le_zero.trans (hmono.monotone (Nat.zero_le K)))
  rw [sparseDigitFinset_nSeq, mem_sparseBurstRange_iff, one_mul] at hmem
  exact (hP K).trans hmem.1

private lemma sparseCantorSet_subset_consecProductSet {Φ : ℕ → ℝ} {nSeq : ℕ → ℕ} {N M : ℕ}
    {A₁ A₂ ε : ℝ} (hA₂ : 0 ≤ A₂) (hs : IsSparseSeq nSeq N M 1 1 A₁ A₂ ε)
    (hP : ∀ k, Φ (nSeq k) ≤ (A₁ * A₂) ^ (nSeq k)) :
    sparseCantorSet nSeq N M 1 1 A₁ A₂ ⊆ consecProductSet Φ := by
  have hmono : StrictMono nSeq :=
    strictMono_nat_of_lt_succ fun j ↦ by have := hs.step_two j; omega
  intro x hx
  refine ⟨hx.1, frequently_atTop.mpr fun K ↦ ⟨nSeq K, hmono.id_le K, ?_⟩⟩
  have h1 := hx.2 (nSeq K) (hs.one_le_zero.trans (hmono.monotone (Nat.zero_le K)))
  rw [sparseDigitFinset_nSeq, mem_sparseBurstRange_iff, one_mul] at h1
  have h2 := hx.2 (nSeq K + 1) (by omega)
  rw [sparseDigitFinset_nSeq_add_one hs.one_le_zero hs.step_two, mem_sparseBurstRange_iff,
    one_mul] at h2
  have hmul : A₁ ^ (nSeq K) * A₂ ^ (nSeq K) ≤
      (cfDigit x (nSeq K) : ℝ) * (cfDigit x (nSeq K + 1) : ℝ) :=
    mul_le_mul h1.1 h2.1 (pow_nonneg hA₂ _) (Nat.cast_nonneg _)
  rw [← mul_pow] at hmul
  exact (hP K).trans hmul

private lemma sparseCantorSet_subset_consecVsSingleSet {Φ₁ Φ₂ : ℕ → ℝ} {nSeq : ℕ → ℕ} {N M : ℕ}
    {A₁ A₂ B₂' ε : ℝ} (hM : 2 ≤ M) (hA₁ : 1 < A₁) (hA₂ : 1 ≤ A₂) (hB₂' : 1 < B₂')
    (hA₁_lt : A₁ < B₂') (hA₂_lt : A₂ < B₂') (hev₂ : ∀ᶠ m : ℕ in atTop, B₂' ^ m ≤ Φ₂ m)
    (hs : IsSparseSeq nSeq N M 1 1 A₁ A₂ ε) (hP : ∀ k, Φ₁ (nSeq k) ≤ (A₁ * A₂) ^ (nSeq k)) :
    sparseCantorSet nSeq N M 1 1 A₁ A₂ ⊆ consecVsSingleSet Φ₁ Φ₂ := by
  have hA₁0 : 0 < A₁ := zero_lt_one.trans hA₁
  have hA₂0 : 0 < A₂ := zero_lt_one.trans_le hA₂
  intro x hx
  have hprod := sparseCantorSet_subset_consecProductSet hA₂0.le hs hP hx
  refine ⟨hx.1, hprod.2, ?_⟩
  have hevM : ∀ᶠ m : ℕ in atTop, (M : ℝ) < B₂' ^ m := by
    simpa using eventually_mul_pow_lt_pow (C := (M : ℝ)) zero_lt_one hB₂'
  have hevA₁ : ∀ᶠ m : ℕ in atTop, (2 * A₁) * A₁ ^ m < B₂' ^ m :=
    eventually_mul_pow_lt_pow hA₁0 hA₁_lt
  have hevA₂ : ∀ᶠ m : ℕ in atTop, 2 * A₂ ^ m < B₂' ^ m :=
    eventually_mul_pow_lt_pow hA₂0 hA₂_lt
  filter_upwards [hev₂, hevM, hevA₁, hevA₂] with m hΦ₂m hMm hA₁m hA₂m
  have hcases := sparseIndex_four_cases hs.one_le_zero hs.step_two N (m := m + 1) (by omega)
  generalize hk : sparseBlockIdx nSeq (m + 1) = k at hcases
  rcases hcases with ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩ | hm1 | hm2
  · have hmem := hx.2 (m + 1) (by omega)
    rw [sparseDigitFinset_of_word hs.one_le_zero hs.step_two N M 1 1 A₁ A₂ hlo hhi,
      Finset.mem_Icc] at hmem
    exact ((Nat.cast_le.mpr hmem.2).trans_lt hMm).trans_le hΦ₂m
  · have hmem := hx.2 (m + 1) (by omega)
    rw [sparseDigitFinset_of_pad hs.one_le_zero hs.step_two N M 1 1 A₁ A₂ hlo hhi,
      Finset.mem_singleton] at hmem
    have hle : (cfDigit x (m + 1) : ℝ) ≤ (M : ℝ) := by rw [hmem]; exact_mod_cast hM
    exact (hle.trans_lt hMm).trans_le hΦ₂m
  · have hmem := hx.2 (m + 1) (by omega)
    rw [hm1, sparseDigitFinset_nSeq, mem_sparseBurstRange_iff, mul_one, ← hm1] at hmem
    have hlt : (cfDigit x (m + 1) : ℝ) < (2 * A₁) * A₁ ^ m := by
      have hpow : 2 * A₁ ^ (m + 1) = (2 * A₁) * A₁ ^ m := by rw [pow_succ]; ring
      linarith [hmem.2]
    exact (hlt.trans hA₁m).trans_le hΦ₂m
  · have hmk : nSeq k = m := by omega
    have hmem := hx.2 (m + 1) (by omega)
    rw [hm2, sparseDigitFinset_nSeq_add_one hs.one_le_zero hs.step_two, mem_sparseBurstRange_iff,
      mul_one, hmk] at hmem
    exact (hmem.2.trans hA₂m).trans_le hΦ₂m

private lemma le_dimH_singleQuotientSet_of_liminf_expLogRate_lt {Φ : ℕ → ℝ} {A₁ : ℝ}
    (hA₁ : 1 < A₁)
    (hlt : Filter.liminf (fun n ↦ (expLogRate Φ n : EReal)) atTop < (Real.log A₁ : EReal)) :
    ENNReal.ofReal (singleCritExp A₁) ≤ dimH (singleQuotientSet Φ) := by
  have hfreq : ∃ᶠ n : ℕ in atTop, Φ n ≤ A₁ ^ n :=
    (frequently_le_rpow_of_liminf_expLogRate_lt (zero_lt_one.trans hA₁) hlt).mono fun _ hn ↦ by
      rwa [Real.rpow_natCast] at hn
  have hbound := le_dimH_of_forall_sparseCantorSet_subset hfreq zero_lt_one zero_lt_one hA₁ le_rfl
    (fun _ ↦ le_rfl) fun _ _ _ hs hP ↦ sparseCantorSet_subset_singleQuotientSet hs hP
  rwa [mul_one, min_eq_left (singleCritExp_le_mixedCritExp_self hA₁)] at hbound

private lemma le_dimH_consecVsSingleSet_of_bounds {Φ₁ Φ₂ : ℕ → ℝ} {A₁ A₂ B₂' : ℝ}
    (hA₁ : 1 < A₁) (hA₂ : 1 ≤ A₂) (hB₂' : 1 < B₂') (hA₁_lt : A₁ < B₂') (hA₂_lt : A₂ < B₂')
    (hfreq₁ : ∃ᶠ n : ℕ in atTop, Φ₁ n ≤ (A₁ * A₂) ^ n)
    (hev₂ : ∀ᶠ n : ℕ in atTop, B₂' ^ n ≤ Φ₂ n) :
    ENNReal.ofReal (min (singleCritExp A₁) (mixedCritExp (A₁ * A₂) A₁)) ≤
      dimH (consecVsSingleSet Φ₁ Φ₂) :=
  le_dimH_of_forall_sparseCantorSet_subset hfreq₁ zero_lt_one zero_lt_one hA₁ hA₂
    (fun _ ↦ le_rfl) fun _ hM _ hs hP ↦
      sparseCantorSet_subset_consecVsSingleSet hM hA₁ hA₂ hB₂' hA₁_lt hA₂_lt hev₂ hs hP

private lemma le_dimH_consecVsSingleSet_prodCritExp_of_gt {Φ₁ Φ₂ : ℕ → ℝ} {C B₂' : ℝ}
    (hC : 1 < C) (hB₂' : 1 < B₂') (hpow_lt : C ^ (prodCritExp C) < B₂')
    (hfreq₁ : ∃ᶠ n : ℕ in atTop, Φ₁ n ≤ C ^ n)
    (hev₂ : ∀ᶠ n : ℕ in atTop, B₂' ^ n ≤ Φ₂ n) :
    ENNReal.ofReal (prodCritExp C) ≤ dimH (consecVsSingleSet Φ₁ Φ₂) := by
  have hs₀ := half_lt_prodCritExp_and_lt_one hC
  let A₁ : ℝ := C ^ (prodCritExp C)
  let A₂ : ℝ := C ^ (1 - prodCritExp C)
  have hA₁ : 1 < A₁ := Real.one_lt_rpow hC (by linarith)
  have hA₂ : 1 ≤ A₂ := (Real.one_lt_rpow hC (by linarith)).le
  have hA₂_lt : A₂ < B₂' :=
    (Real.rpow_lt_rpow_of_exponent_lt hC (by linarith)).trans hpow_lt
  have hprod : A₁ * A₂ = C := by
    dsimp only [A₁, A₂]
    rw [← Real.rpow_add (zero_lt_one.trans hC), add_sub_cancel, Real.rpow_one]
  have hbound := le_dimH_consecVsSingleSet_of_bounds hA₁ hA₂ hB₂' hpow_lt hA₂_lt
    (hprod.symm ▸ hfreq₁) hev₂
  rwa [hprod, show min (singleCritExp A₁) (mixedCritExp C A₁) = prodCritExp C from
    (prodCritExp_le_mixedCritExp_of_le hC le_rfl).2.2] at hbound

private lemma le_dimH_consecVsSingleSet_prodCritExp_of_exists_rpow_le {Φ₁ Φ₂ : ℕ → ℝ} {B₁ B₂' : ℝ}
    (hB₁ : 1 < B₁)
    (hlim₁ : Filter.liminf (fun n ↦ (expLogRate Φ₁ n : EReal)) atTop ≤ (Real.log B₁ : EReal))
    (hB₂'_gt : B₁ ^ (prodCritExp B₁) < B₂') (hev₂ : ∀ᶠ n : ℕ in atTop, B₂' ^ n ≤ Φ₂ n) :
    ENNReal.ofReal (prodCritExp B₁) ≤ dimH (consecVsSingleSet Φ₁ Φ₂) := by
  have hB₁_pow : 1 < B₁ ^ (prodCritExp B₁) :=
    Real.one_lt_rpow hB₁ (by linarith [half_lt_prodCritExp hB₁])
  have hB₂' : 1 < B₂' := hB₁_pow.trans hB₂'_gt
  have hcont_s₀ : ContinuousAt prodCritExp B₁ :=
    (continuousOn_prodCritExp B₁ hB₁).continuousAt (Ioi_mem_nhds hB₁)
  have hcont_pow : ContinuousAt (fun B : ℝ ↦ B ^ (prodCritExp B)) B₁ :=
    continuousAt_id.rpow hcont_s₀ (Or.inl (zero_lt_one.trans hB₁).ne')
  have hcont_dim : ContinuousAt (fun B : ℝ ↦ ENNReal.ofReal (prodCritExp B)) B₁ :=
    ENNReal.continuous_ofReal.continuousAt.comp hcont_s₀
  refine le_of_tendsto (hcont_dim.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi B₁))) ?_
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (hcont_pow.eventually (gt_mem_nhds hB₂'_gt))] with C hC_gt hpow_lt
  have hC : 1 < C := hB₁.trans hC_gt
  have hlt : Filter.liminf (fun n ↦ (expLogRate Φ₁ n : EReal)) atTop < (Real.log C : EReal) :=
    hlim₁.trans_lt (EReal.coe_lt_coe_iff.mpr (Real.log_lt_log (zero_lt_one.trans hB₁) hC_gt))
  have hfreq₁ : ∃ᶠ n : ℕ in atTop, Φ₁ n ≤ C ^ n :=
    (frequently_le_rpow_of_liminf_expLogRate_lt (zero_lt_one.trans hC) hlt).mono fun _ hn ↦ by
      rwa [Real.rpow_natCast] at hn
  exact le_dimH_consecVsSingleSet_prodCritExp_of_gt hC hB₂' hpow_lt hfreq₁ hev₂

private lemma dimH_consecVsSingleSet_eq_one_of_B1_one_of_exists_rpow_le {Φ₁ Φ₂ : ℕ → ℝ} {B₂' : ℝ}
    (hlim₁ : Filter.liminf (fun n ↦ (expLogRate Φ₁ n : EReal)) atTop = 0)
    (hB₂' : 1 < B₂') (hev₂ : ∀ᶠ n : ℕ in atTop, B₂' ^ n ≤ Φ₂ n) :
    dimH (consecVsSingleSet Φ₁ Φ₂) = 1 := by
  refine le_antisymm (dimH_le_one_of_subset_Ico fun _ hx ↦ hx.1) ?_
  have htend : Tendsto (fun C : ℝ ↦ ENNReal.ofReal (prodCritExp C)) (𝓝[>] 1) (𝓝 1) := by
    simpa [Function.comp_def] using
      (ENNReal.continuous_ofReal.tendsto 1).comp tendsto_prodCritExp_nhdsGT_one
  refine le_of_tendsto htend ?_
  filter_upwards [Ioo_mem_nhdsGT hB₂'] with C ⟨hC1, hC_lt⟩
  have hpow_lt : C ^ (prodCritExp C) < B₂' :=
    ((Real.rpow_lt_rpow_of_exponent_lt hC1 (prodCritExp_lt_one hC1)).trans_eq
      (Real.rpow_one C)).trans hC_lt
  have hlt : Filter.liminf (fun n ↦ (expLogRate Φ₁ n : EReal)) atTop < (Real.log C : EReal) := by
    rw [hlim₁]; exact EReal.coe_pos.mpr (Real.log_pos hC1)
  have hfreq₁ : ∃ᶠ n : ℕ in atTop, Φ₁ n ≤ C ^ n :=
    (frequently_le_rpow_of_liminf_expLogRate_lt (zero_lt_one.trans hC1) hlt).mono fun _ hn ↦ by
      rwa [Real.rpow_natCast] at hn
  exact le_dimH_consecVsSingleSet_prodCritExp_of_gt hC1 hB₂' hpow_lt hfreq₁ hev₂

end GeneralRegimeHelpers

/-! ### Section 2: Theorem 1.1 (`\label{WaWu}`, Wang–Wu) -/

section WangWuTheorem

/-- Wang–Wu Hausdorff dimension formula in the sub-exponential regime (`B = 1`): if
`liminf (expLogRate Φ) = 0`, then `dimH (singleQuotientSet Φ) = 1`. -/
theorem dimH_singleQuotientSet_of_liminf_expLogRate_eq_zero {Φ : ℕ → ℝ}
    (hlim : Filter.liminf (fun n ↦ (expLogRate Φ n : EReal)) atTop = 0) :
    dimH (singleQuotientSet Φ) = 1 := by
  refine le_antisymm (dimH_le_one_of_subset_Ico fun _ hx ↦ hx.1) ?_
  have htend : Tendsto (fun A₁ : ℝ ↦ ENNReal.ofReal (singleCritExp A₁)) (𝓝[>] 1) (𝓝 1) := by
    simpa [Function.comp_def] using
      (ENNReal.continuous_ofReal.tendsto 1).comp tendsto_singleCritExp_nhdsGT_one
  refine le_of_tendsto htend ?_
  filter_upwards [self_mem_nhdsWithin] with A₁ hA₁
  refine le_dimH_singleQuotientSet_of_liminf_expLogRate_lt hA₁ ?_
  rw [hlim]; exact EReal.coe_pos.mpr (Real.log_pos hA₁)

/-- Wang–Wu Hausdorff dimension formula in the finite exponential regime (`1 < B < ∞`): if `Φ` is
eventually positive, `1 < B`, and `liminf (expLogRate Φ) = Real.log B`, then
`dimH (singleQuotientSet Φ) = ENNReal.ofReal (singleCritExp B)`. -/
theorem dimH_singleQuotientSet_of_liminf_expLogRate_eq {Φ : ℕ → ℝ} {B : ℝ}
    (hΦ : ∀ᶠ n in atTop, 0 < Φ n) (hB : 1 < B)
    (hlim : Filter.liminf (fun n ↦ (expLogRate Φ n : EReal)) atTop = (Real.log B : EReal)) :
    dimH (singleQuotientSet Φ) = ENNReal.ofReal (singleCritExp B) := by
  refine le_antisymm (dimH_singleQuotientSet_le_of_le_liminf_expLogRate hΦ hB hlim.symm.le) ?_
  have hcont : ContinuousAt (fun A₁ : ℝ ↦ ENNReal.ofReal (singleCritExp A₁)) B :=
    ENNReal.continuous_ofReal.continuousAt.comp
      ((continuousOn_singleCritExp B hB).continuousAt (Ioi_mem_nhds hB))
  refine le_of_tendsto (hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi B))) ?_
  filter_upwards [self_mem_nhdsWithin] with A₁ hA₁_gt
  refine le_dimH_singleQuotientSet_of_liminf_expLogRate_lt (hB.trans hA₁_gt) ?_
  rw [hlim]; exact EReal.coe_lt_coe_iff.mpr (Real.log_lt_log (zero_lt_one.trans hB) hA₁_gt)

/-- Exponential Wang–Wu formula: for `1 < B`,
`dimH (singleQuotientSet (fun n ↦ B ^ n)) = ENNReal.ofReal (singleCritExp B)`. -/
theorem dimH_singleQuotientSet_pow {B : ℝ} (hB : 1 < B) :
    dimH (singleQuotientSet (fun n ↦ B ^ n)) = ENNReal.ofReal (singleCritExp B) :=
  dimH_singleQuotientSet_of_liminf_expLogRate_eq
    (Eventually.of_forall fun _ ↦ pow_pos (zero_lt_one.trans hB) _) hB (tendsto_expLogRate_pow B).2

/-- Complete four-regime Hausdorff dimension classification of `singleQuotientSet Φ`
($\mathcal{E}_1(\Phi)$) for eventually positive `Φ`
(Wang–Wu, Theorem 1.1 `\label{WaWu}`). -/
theorem dimH_singleQuotientSet_classification {Φ : ℕ → ℝ} (hΦ : ∀ᶠ n in atTop, 0 < Φ n) :
    (Filter.liminf (fun n ↦ (expLogRate Φ n : EReal)) atTop = 0 →
      dimH (singleQuotientSet Φ) = 1) ∧
    (∀ {B : ℝ}, 1 < B →
      Filter.liminf (fun n ↦ (expLogRate Φ n : EReal)) atTop = (Real.log B : EReal) →
      dimH (singleQuotientSet Φ) = ENNReal.ofReal (singleCritExp B)) ∧
    (∀ {b : ℝ}, 1 ≤ b →
      Filter.liminf (fun n ↦ (expLogRate Φ n : EReal)) atTop = ⊤ →
      Filter.liminf (fun n ↦ (superExpLogRate Φ n : EReal)) atTop = (Real.log b : EReal) →
      dimH (singleQuotientSet Φ) = ENNReal.ofReal (1 / (1 + b))) ∧
    (Filter.liminf (fun n ↦ (expLogRate Φ n : EReal)) atTop = ⊤ →
      Filter.liminf (fun n ↦ (superExpLogRate Φ n : EReal)) atTop = ⊤ →
      dimH (singleQuotientSet Φ) = 0) :=
  ⟨fun hlim ↦ dimH_singleQuotientSet_of_liminf_expLogRate_eq_zero hlim,
   fun hB hlim ↦ dimH_singleQuotientSet_of_liminf_expLogRate_eq hΦ hB hlim,
   fun hb hB hlim ↦ dimH_singleQuotientSet_of_liminf_expLogRate_eq_top hΦ hB hb hlim,
   fun hB hb ↦ dimH_singleQuotientSet_eq_zero_of_liminf_superExpLogRate_eq_top hΦ hB hb⟩

end WangWuTheorem

/-! ### Section 3: Theorem 1.2 (`\label{HWXthm}`, Huang–Wu–Xu) -/

section HuangWuXuTheorem

/-- Huang–Wu–Xu Hausdorff dimension formula in the sub-exponential regime (`B = 1`): if
`liminf (expLogRate Φ) = 0`, then `dimH (consecProductSet Φ) = 1`. -/
theorem dimH_consecProductSet_of_liminf_expLogRate_eq_zero {Φ : ℕ → ℝ}
    (hlim : Filter.liminf (fun n ↦ (expLogRate Φ n : EReal)) atTop = 0) :
    dimH (consecProductSet Φ) = 1 := by
  refine le_antisymm (dimH_le_one_of_subset_Ico fun _ hx ↦ hx.1) ?_
  have htend : Tendsto (fun A₁ : ℝ ↦ ENNReal.ofReal (singleCritExp A₁)) (𝓝[>] 1) (𝓝 1) := by
    simpa [Function.comp_def] using
      (ENNReal.continuous_ofReal.tendsto 1).comp tendsto_singleCritExp_nhdsGT_one
  refine le_of_tendsto htend ?_
  filter_upwards [self_mem_nhdsWithin] with A₁ hA₁
  have hlt : Filter.liminf (fun n ↦ (expLogRate Φ n : EReal)) atTop < (Real.log A₁ : EReal) := by
    rw [hlim]; exact EReal.coe_pos.mpr (Real.log_pos hA₁)
  have hfreq : ∃ᶠ n : ℕ in atTop, Φ n ≤ (A₁ * 1) ^ n :=
    (frequently_le_rpow_of_liminf_expLogRate_lt (zero_lt_one.trans hA₁) hlt).mono fun _ hn ↦ by
      rw [mul_one]; rwa [Real.rpow_natCast] at hn
  have hbound := le_dimH_of_forall_sparseCantorSet_subset hfreq zero_lt_one zero_lt_one hA₁ le_rfl
    (fun _ ↦ le_rfl) fun _ _ _ hs hP ↦
      sparseCantorSet_subset_consecProductSet zero_le_one hs hP
  rwa [mul_one, min_eq_left (singleCritExp_le_mixedCritExp_self hA₁)] at hbound

/-- Huang–Wu–Xu Hausdorff dimension formula in the finite exponential regime (`1 < B < ∞`): if `Φ`
is eventually positive, `1 < B`, and `liminf (expLogRate Φ) = Real.log B`, then
`dimH (consecProductSet Φ) = ENNReal.ofReal (prodCritExp B)`. -/
theorem dimH_consecProductSet_of_liminf_expLogRate_eq {Φ : ℕ → ℝ} {B : ℝ}
    (hΦ : ∀ᶠ n in atTop, 0 < Φ n) (hB : 1 < B)
    (hlim : Filter.liminf (fun n ↦ (expLogRate Φ n : EReal)) atTop = (Real.log B : EReal)) :
    dimH (consecProductSet Φ) = ENNReal.ofReal (prodCritExp B) := by
  refine le_antisymm (dimH_consecProductSet_le_of_le_liminf_expLogRate hΦ hB hlim.symm.le) ?_
  have hcont : ContinuousAt (fun C : ℝ ↦ ENNReal.ofReal (prodCritExp C)) B :=
    ENNReal.continuous_ofReal.continuousAt.comp
      ((continuousOn_prodCritExp B hB).continuousAt (Ioi_mem_nhds hB))
  refine le_of_tendsto (hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi B))) ?_
  filter_upwards [self_mem_nhdsWithin] with C hC_gt
  have hC : 1 < C := hB.trans hC_gt
  have hs₀ := half_lt_prodCritExp_and_lt_one hC
  let A₁ : ℝ := C ^ (prodCritExp C)
  let A₂ : ℝ := C ^ (1 - prodCritExp C)
  have hA₁ : 1 < A₁ := Real.one_lt_rpow hC (by linarith)
  have hA₂ : 1 ≤ A₂ := (Real.one_lt_rpow hC (by linarith)).le
  have hprod : A₁ * A₂ = C := by
    dsimp only [A₁, A₂]
    rw [← Real.rpow_add (zero_lt_one.trans hC), add_sub_cancel, Real.rpow_one]
  have hlt : Filter.liminf (fun n ↦ (expLogRate Φ n : EReal)) atTop < (Real.log C : EReal) := by
    rw [hlim]; exact EReal.coe_lt_coe_iff.mpr (Real.log_lt_log (zero_lt_one.trans hB) hC_gt)
  have hfreq : ∃ᶠ n : ℕ in atTop, Φ n ≤ (A₁ * A₂) ^ n :=
    (frequently_le_rpow_of_liminf_expLogRate_lt (zero_lt_one.trans hC) hlt).mono fun _ hn ↦ by
      rw [hprod]; rwa [Real.rpow_natCast] at hn
  have hbound := le_dimH_of_forall_sparseCantorSet_subset hfreq zero_lt_one zero_lt_one hA₁ hA₂
    (fun _ ↦ le_rfl) fun _ _ _ hs hP ↦
      sparseCantorSet_subset_consecProductSet (zero_le_one.trans hA₂) hs hP
  rwa [hprod, show min (singleCritExp A₁) (mixedCritExp C A₁) = prodCritExp C from
    (prodCritExp_le_mixedCritExp_of_le hC le_rfl).2.2] at hbound

/-- Exponential Huang–Wu–Xu formula: for `1 < B`,
`dimH (consecProductSet (fun n ↦ B ^ n)) = ENNReal.ofReal (prodCritExp B)`. -/
theorem dimH_consecProductSet_pow {B : ℝ} (hB : 1 < B) :
    dimH (consecProductSet (fun n ↦ B ^ n)) = ENNReal.ofReal (prodCritExp B) :=
  dimH_consecProductSet_of_liminf_expLogRate_eq
    (Eventually.of_forall fun _ ↦ pow_pos (zero_lt_one.trans hB) _) hB (tendsto_expLogRate_pow B).2

/-- Complete four-regime Hausdorff dimension classification of `consecProductSet Φ`
($\mathcal{E}_2(\Phi)$) for eventually positive `Φ`
(Huang–Wu–Xu, Theorem 1.2 `\label{HWXthm}`). -/
theorem dimH_consecProductSet_classification {Φ : ℕ → ℝ} (hΦ : ∀ᶠ n in atTop, 0 < Φ n) :
    (Filter.liminf (fun n ↦ (expLogRate Φ n : EReal)) atTop = 0 →
      dimH (consecProductSet Φ) = 1) ∧
    (∀ {B : ℝ}, 1 < B →
      Filter.liminf (fun n ↦ (expLogRate Φ n : EReal)) atTop = (Real.log B : EReal) →
      dimH (consecProductSet Φ) = ENNReal.ofReal (prodCritExp B)) ∧
    (∀ {b : ℝ}, 1 ≤ b →
      Filter.liminf (fun n ↦ (expLogRate Φ n : EReal)) atTop = ⊤ →
      Filter.liminf (fun n ↦ (superExpLogRate Φ n : EReal)) atTop = (Real.log b : EReal) →
      dimH (consecProductSet Φ) = ENNReal.ofReal (1 / (1 + b))) ∧
    (Filter.liminf (fun n ↦ (expLogRate Φ n : EReal)) atTop = ⊤ →
      Filter.liminf (fun n ↦ (superExpLogRate Φ n : EReal)) atTop = ⊤ →
      dimH (consecProductSet Φ) = 0) :=
  ⟨fun hlim ↦ dimH_consecProductSet_of_liminf_expLogRate_eq_zero hlim,
   fun hB hlim ↦ dimH_consecProductSet_of_liminf_expLogRate_eq hΦ hB hlim,
   fun hb hB hlim ↦ dimH_consecProductSet_of_liminf_expLogRate_eq_top hΦ hB hb hlim,
   fun hB hb ↦ dimH_consecProductSet_eq_zero_of_liminf_superExpLogRate_eq_top hΦ hB hb⟩

end HuangWuXuTheorem

/-! ### Section 4: Theorem 1.3 (`\label{BBHthm}`, Bakhtawar–Bos–Hussain) -/

section BakhtawarBosHussainTheorem

/-- Bakhtawar–Bos–Hussain Hausdorff dimension formula in the finite exponential regime
(`1 < B < ∞`): if `Φ` is eventually positive, `1 < B`, and `liminf (expLogRate Φ) = Real.log B`,
then `dimH (sameRateConsecVsSingleSet Φ) = ENNReal.ofReal (prodCritExp B)`. -/
theorem dimH_sameRateConsecVsSingleSet_of_liminf_expLogRate_eq {Φ : ℕ → ℝ} {B : ℝ}
    (hΦ : ∀ᶠ n in atTop, 0 < Φ n) (hB : 1 < B)
    (hlim : Filter.liminf (fun n ↦ (expLogRate Φ n : EReal)) atTop = (Real.log B : EReal)) :
    dimH (sameRateConsecVsSingleSet Φ) = ENNReal.ofReal (prodCritExp B) := by
  rw [sameRateConsecVsSingleSet_def]
  refine le_antisymm (dimH_consecVsSingleSet_le_prodCritExp hΦ hB hlim.symm.le) ?_
  have hpow_lt : B ^ (prodCritExp B) < B :=
    (Real.rpow_lt_rpow_of_exponent_lt hB (prodCritExp_lt_one hB)).trans_eq (Real.rpow_one B)
  have hpow_gt1 : 1 < B ^ (prodCritExp B) :=
    Real.one_lt_rpow hB (by linarith [half_lt_prodCritExp hB])
  let B' : ℝ := (B ^ (prodCritExp B) + B) / 2
  have hB'_gt : B ^ (prodCritExp B) < B' := by dsimp [B']; linarith
  have hB'_lt : B' < B := by dsimp [B']; linarith
  have hB'_pos : 0 < B' := (zero_lt_one.trans hpow_gt1).trans hB'_gt
  have hlog : (Real.log B' : EReal) < Filter.liminf (fun n ↦ (expLogRate Φ n : EReal)) atTop := by
    rw [hlim]; exact EReal.coe_lt_coe_iff.mpr (Real.log_lt_log hB'_pos hB'_lt)
  have hev : ∀ᶠ n : ℕ in atTop, B' ^ n ≤ Φ n :=
    (eventually_rpow_le_of_lt_liminf_expLogRate hΦ hB'_pos hlog).mono fun _ hn ↦ by
      rwa [Real.rpow_natCast] at hn
  exact le_dimH_consecVsSingleSet_prodCritExp_of_exists_rpow_le hB hlim.le hB'_gt hev

/-- Exponential Bakhtawar–Bos–Hussain formula: for `1 < B`,
`dimH (sameRateConsecVsSingleSet (fun n ↦ B ^ n)) = ENNReal.ofReal (prodCritExp B)`. -/
theorem dimH_sameRateConsecVsSingleSet_pow {B : ℝ} (hB : 1 < B) :
    dimH (sameRateConsecVsSingleSet (fun n ↦ B ^ n)) = ENNReal.ofReal (prodCritExp B) :=
  dimH_sameRateConsecVsSingleSet_of_liminf_expLogRate_eq
    (Eventually.of_forall fun _ ↦ pow_pos (zero_lt_one.trans hB) _) hB (tendsto_expLogRate_pow B).2

/-- Complete three-regime Hausdorff dimension classification of `sameRateConsecVsSingleSet Φ`
($\mathcal{F}(\Phi)$) for eventually positive `Φ`
(Bakhtawar–Bos–Hussain, Theorem 1.3 `\label{BBHthm}`). -/
theorem dimH_sameRateConsecVsSingleSet_classification {Φ : ℕ → ℝ}
    (hΦ : ∀ᶠ n in atTop, 0 < Φ n) :
    (∀ {B : ℝ}, 1 < B →
      Filter.liminf (fun n ↦ (expLogRate Φ n : EReal)) atTop = (Real.log B : EReal) →
      dimH (sameRateConsecVsSingleSet Φ) = ENNReal.ofReal (prodCritExp B)) ∧
    (∀ {b : ℝ}, 1 ≤ b →
      Filter.liminf (fun n ↦ (expLogRate Φ n : EReal)) atTop = ⊤ →
      Filter.liminf (fun n ↦ (superExpLogRate Φ n : EReal)) atTop = (Real.log b : EReal) →
      dimH (sameRateConsecVsSingleSet Φ) = ENNReal.ofReal (1 / (1 + b))) ∧
    (Filter.liminf (fun n ↦ (expLogRate Φ n : EReal)) atTop = ⊤ →
      Filter.liminf (fun n ↦ (superExpLogRate Φ n : EReal)) atTop = ⊤ →
      dimH (sameRateConsecVsSingleSet Φ) = 0) :=
  ⟨fun hB hlim ↦ dimH_sameRateConsecVsSingleSet_of_liminf_expLogRate_eq hΦ hB hlim,
   fun hb hB hlim ↦ dimH_sameRateConsecVsSingleSet_of_liminf_expLogRate_eq_top hΦ hB hb hlim,
   fun hB hb ↦ dimH_sameRateConsecVsSingleSet_eq_zero_of_liminf_superExpLogRate_eq_top hΦ hB hb⟩

end BakhtawarBosHussainTheorem

/-! ### Section 5: Theorem 1.4 (`\label{general}`, Section 5 — All Six Regimes) -/

section GeneralRegimeTheorem

/-- Intermediate exponential regime: for `1 < B₁ < ∞` and $B_1^{1 / 2} < B_2 \le B_1^{s_0(B_1)}$,
`dimH (consecVsSingleSet Φ₁ Φ₂) = ENNReal.ofReal (mixedCritExp B₁ B₂)`. -/
theorem dimH_consecVsSingleSet_of_rpow_half_lt_and_le_rpow {Φ₁ Φ₂ : ℕ → ℝ} {B₁ B₂ : ℝ}
    (hΦ₁ : ∀ᶠ n in atTop, 0 < Φ₁ n) (hΦ₂ : ∀ᶠ n in atTop, 0 < Φ₂ n)
    (hB₁ : 1 < B₁) (hlo : B₁ ^ (1 / 2 : ℝ) < B₂) (hhi : B₂ ≤ B₁ ^ (prodCritExp B₁))
    (hlim₁ : Filter.liminf (fun n ↦ (expLogRate Φ₁ n : EReal)) atTop = (Real.log B₁ : EReal))
    (htend₂ : Tendsto (expLogRate Φ₂) atTop (𝓝 (Real.log B₂))) :
    dimH (consecVsSingleSet Φ₁ Φ₂) = ENNReal.ofReal (mixedCritExp B₁ B₂) := by
  have hB₁0 : 0 < B₁ := zero_lt_one.trans hB₁
  have hB₂ : 1 < B₂ := (Real.one_lt_rpow hB₁ (by norm_num)).trans hlo
  refine le_antisymm (dimH_consecVsSingleSet_le_mixedCritExp hΦ₁ hB₁ hB₂ hlim₁.symm.le htend₂) ?_
  let l : Filter (ℝ × ℝ) := (𝓝[>] B₁) ×ˢ (𝓝[<] B₂)
  have : l.NeBot := Filter.prod_neBot.mpr ⟨inferInstance, inferInstance⟩
  have hl_le : l ≤ 𝓝 (B₁, B₂) :=
    (Filter.prod_mono nhdsWithin_le_nhds nhdsWithin_le_nhds).trans_eq nhds_prod_eq.symm
  have hcont_s0 : ContinuousAt singleCritExp B₂ :=
    (continuousOn_singleCritExp B₂ hB₂).continuousAt (Ioi_mem_nhds hB₂)
  have hcont_s : ContinuousAt (fun p : ℝ × ℝ ↦ singleCritExp p.2) (B₁, B₂) :=
    ContinuousAt.comp (g := singleCritExp) (f := Prod.snd) hcont_s0 continuousAt_snd
  have hcont_g : ContinuousAt (fun p : ℝ × ℝ ↦ mixedCritExp p.1 p.2) (B₁, B₂) :=
    (continuousOn_mixedCritExp (B₁, B₂) ⟨hB₁, hB₂⟩).continuousAt
      ((isOpen_Ioi.prod isOpen_Ioi).mem_nhds ⟨hB₁, hB₂⟩)
  have hcont : ContinuousAt
      (fun p : ℝ × ℝ ↦ ENNReal.ofReal (min (singleCritExp p.2) (mixedCritExp p.1 p.2))) (B₁, B₂) :=
    ENNReal.continuous_ofReal.continuousAt.comp (hcont_s.min hcont_g)
  have hsq : B₁ < B₂ ^ 2 := by
    calc B₁ = (B₁ ^ (1 / 2 : ℝ)) ^ 2 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hB₁0.le]; norm_num
      _ < B₂ ^ 2 := pow_lt_pow_left₀ hlo (Real.rpow_nonneg hB₁0.le _) (by norm_num)
  have hcont_sub : ContinuousAt (fun p : ℝ × ℝ ↦ p.2 ^ 2 - p.1) (B₁, B₂) :=
    (continuousAt_snd.pow 2).sub continuousAt_fst
  have hev_sq : ∀ᶠ p : ℝ × ℝ in l, p.1 < p.2 ^ 2 :=
    ((hcont_sub.eventually (lt_mem_nhds (sub_pos.mpr hsq))).filter_mono hl_le).mono
      fun _ hp ↦ sub_pos.mp hp
  rw [← (mixedCritExp_le_singleCritExp_of_le hB₁ hB₂ hhi).2.2.1]
  refine le_of_tendsto (hcont.tendsto.mono_left hl_le) ?_
  filter_upwards [Filter.prod_mem_prod self_mem_nhdsWithin (Ioo_mem_nhdsLT hB₂), hev_sq] with
    ⟨C₁, A₁⟩ ⟨hC₁_gt, ⟨hA₁, hA₁_lt⟩⟩ hsq_p
  have hA₁0 : 0 < A₁ := zero_lt_one.trans hA₁
  have hC₁_gt1 : 1 < C₁ := hB₁.trans hC₁_gt
  have hA₁_lt_C₁ : A₁ < C₁ := by
    have hpow_lt : B₁ ^ (prodCritExp B₁) < B₁ :=
      (Real.rpow_lt_rpow_of_exponent_lt hB₁ (prodCritExp_lt_one hB₁)).trans_eq (Real.rpow_one B₁)
    exact (hA₁_lt.trans_le hhi).trans (hpow_lt.trans hC₁_gt)
  let A₂ : ℝ := C₁ / A₁
  have hA₂ : 1 ≤ A₂ := ((one_lt_div hA₁0).mpr hA₁_lt_C₁).le
  have hA₂_lt_A₁ : A₂ < A₁ := (div_lt_iff₀ hA₁0).mpr (by simpa [sq] using hsq_p)
  let B₂' : ℝ := (A₁ + B₂) / 2
  have hA₁_lt' : A₁ < B₂' := by dsimp [B₂']; linarith
  have hB₂'_lt : B₂' < B₂ := by dsimp [B₂']; linarith
  have hB₂' : 1 < B₂' := hA₁.trans hA₁_lt'
  have hprod : A₁ * A₂ = C₁ := mul_div_cancel₀ C₁ hA₁0.ne'
  have hlt₁ : Filter.liminf (fun n ↦ (expLogRate Φ₁ n : EReal)) atTop < (Real.log C₁ : EReal) := by
    rw [hlim₁]; exact EReal.coe_lt_coe_iff.mpr (Real.log_lt_log hB₁0 hC₁_gt)
  have hfreq₁ : ∃ᶠ n : ℕ in atTop, Φ₁ n ≤ (A₁ * A₂) ^ n :=
    (frequently_le_rpow_of_liminf_expLogRate_lt (zero_lt_one.trans hC₁_gt1) hlt₁).mono
      fun _ hn ↦ by rw [hprod]; rwa [Real.rpow_natCast] at hn
  have hev₂ : ∀ᶠ n : ℕ in atTop, B₂' ^ n ≤ Φ₂ n :=
    (eventually_rpow_le_of_tendsto_expLogRate hΦ₂ htend₂ (zero_lt_one.trans hB₂')
      (Real.log_lt_log (zero_lt_one.trans hB₂') hB₂'_lt)).mono fun _ hn ↦ by
        rwa [Real.rpow_natCast] at hn
  simpa only [hprod] using le_dimH_consecVsSingleSet_of_bounds hA₁ hA₂ hB₂' hA₁_lt'
    (hA₂_lt_A₁.trans hA₁_lt') hfreq₁ hev₂

/-- Upper exponential regime (finite $B_2$): for `1 < B₁ < ∞` and finite `B₂` with
$B_1^{s_0(B_1)} \le B_2$, `dimH (consecVsSingleSet Φ₁ Φ₂) = ENNReal.ofReal (prodCritExp B₁)`. -/
theorem dimH_consecVsSingleSet_of_rpow_le {Φ₁ Φ₂ : ℕ → ℝ} {B₁ B₂ : ℝ}
    (hΦ₁ : ∀ᶠ n in atTop, 0 < Φ₁ n) (hΦ₂ : ∀ᶠ n in atTop, 0 < Φ₂ n)
    (hB₁ : 1 < B₁) (hB : B₁ ^ (prodCritExp B₁) ≤ B₂)
    (hlim₁ : Filter.liminf (fun n ↦ (expLogRate Φ₁ n : EReal)) atTop = (Real.log B₁ : EReal))
    (htend₂ : Tendsto (expLogRate Φ₂) atTop (𝓝 (Real.log B₂))) :
    dimH (consecVsSingleSet Φ₁ Φ₂) = ENNReal.ofReal (prodCritExp B₁) := by
  rcases eq_or_lt_of_le hB with rfl | hlt
  · have hlo : B₁ ^ (1 / 2 : ℝ) < B₁ ^ (prodCritExp B₁) :=
      Real.rpow_lt_rpow_of_exponent_lt hB₁ (half_lt_prodCritExp hB₁)
    rw [dimH_consecVsSingleSet_of_rpow_half_lt_and_le_rpow hΦ₁ hΦ₂ hB₁ hlo le_rfl hlim₁ htend₂,
      mixedCritExp_rpow_prodCritExp hB₁]
  · refine le_antisymm (dimH_consecVsSingleSet_le_prodCritExp hΦ₁ hB₁ hlim₁.symm.le) ?_
    have hpow_gt1 : 1 < B₁ ^ (prodCritExp B₁) :=
      Real.one_lt_rpow hB₁ (by linarith [half_lt_prodCritExp hB₁])
    let B₂' : ℝ := (B₁ ^ (prodCritExp B₁) + B₂) / 2
    have hB₂'_gt : B₁ ^ (prodCritExp B₁) < B₂' := by dsimp [B₂']; linarith
    have hB₂'_lt : B₂' < B₂ := by dsimp [B₂']; linarith
    have hB₂'_pos : 0 < B₂' := (zero_lt_one.trans hpow_gt1).trans hB₂'_gt
    have hev₂ : ∀ᶠ n : ℕ in atTop, B₂' ^ n ≤ Φ₂ n :=
      (eventually_rpow_le_of_tendsto_expLogRate hΦ₂ htend₂ hB₂'_pos
        (Real.log_lt_log hB₂'_pos hB₂'_lt)).mono fun _ hn ↦ by rwa [Real.rpow_natCast] at hn
    exact le_dimH_consecVsSingleSet_prodCritExp_of_exists_rpow_le hB₁ hlim₁.le hB₂'_gt hev₂

/-- Upper exponential regime ($B_2 = \infty$): for `1 < B₁ < ∞` and
`Tendsto (expLogRate Φ₂) atTop atTop`,
`dimH (consecVsSingleSet Φ₁ Φ₂) = ENNReal.ofReal (prodCritExp B₁)`. -/
theorem dimH_consecVsSingleSet_of_liminf_expLogRate_and_tendsto_atTop {Φ₁ Φ₂ : ℕ → ℝ} {B₁ : ℝ}
    (hΦ₁ : ∀ᶠ n in atTop, 0 < Φ₁ n) (hΦ₂ : ∀ᶠ n in atTop, 0 < Φ₂ n) (hB₁ : 1 < B₁)
    (hlim₁ : Filter.liminf (fun n ↦ (expLogRate Φ₁ n : EReal)) atTop = (Real.log B₁ : EReal))
    (htend₂ : Tendsto (expLogRate Φ₂) atTop atTop) :
    dimH (consecVsSingleSet Φ₁ Φ₂) = ENNReal.ofReal (prodCritExp B₁) := by
  refine le_antisymm (dimH_consecVsSingleSet_le_prodCritExp hΦ₁ hB₁ hlim₁.symm.le) ?_
  have hpow_lt : B₁ ^ (prodCritExp B₁) < B₁ + 1 :=
    ((Real.rpow_lt_rpow_of_exponent_lt hB₁ (prodCritExp_lt_one hB₁)).trans_eq
      (Real.rpow_one B₁)).trans (by linarith)
  exact le_dimH_consecVsSingleSet_prodCritExp_of_exists_rpow_le hB₁ hlim₁.le hpow_lt
    (eventually_rpow_le_of_tendsto_expLogRate_atTop hΦ₂ (by linarith) htend₂)

/-- Sub-exponential lower-bound regime with finite $1 < B_2 < \infty$: when $B_1 = 1$ and
$1 < B_2 < \infty$ (excluding $(B_1, B_2) = (1, 1)$), `dimH (consecVsSingleSet Φ₁ Φ₂) = 1`. -/
theorem dimH_consecVsSingleSet_of_B1_one_of_one_lt_B2 {Φ₁ Φ₂ : ℕ → ℝ} {B₂ : ℝ}
    (hΦ₂ : ∀ᶠ n in atTop, 0 < Φ₂ n) (hB₂ : 1 < B₂)
    (hlim₁ : Filter.liminf (fun n ↦ (expLogRate Φ₁ n : EReal)) atTop = 0)
    (htend₂ : Tendsto (expLogRate Φ₂) atTop (𝓝 (Real.log B₂))) :
    dimH (consecVsSingleSet Φ₁ Φ₂) = 1 := by
  let B₂' : ℝ := (1 + B₂) / 2
  have hB₂' : 1 < B₂' := by dsimp [B₂']; linarith
  have hB₂'_lt : B₂' < B₂ := by dsimp [B₂']; linarith
  have hev₂ : ∀ᶠ n : ℕ in atTop, B₂' ^ n ≤ Φ₂ n :=
    (eventually_rpow_le_of_tendsto_expLogRate hΦ₂ htend₂ (zero_lt_one.trans hB₂')
      (Real.log_lt_log (zero_lt_one.trans hB₂') hB₂'_lt)).mono fun _ hn ↦ by
        rwa [Real.rpow_natCast] at hn
  exact dimH_consecVsSingleSet_eq_one_of_B1_one_of_exists_rpow_le hlim₁ hB₂' hev₂

/-- Sub-exponential lower-bound regime with $B_2 = \infty$: when $B_1 = 1$ and $B_2 = \infty$,
`dimH (consecVsSingleSet Φ₁ Φ₂) = 1`. -/
theorem dimH_consecVsSingleSet_of_B1_one_of_tendsto_atTop {Φ₁ Φ₂ : ℕ → ℝ}
    (hΦ₂ : ∀ᶠ n in atTop, 0 < Φ₂ n)
    (hlim₁ : Filter.liminf (fun n ↦ (expLogRate Φ₁ n : EReal)) atTop = 0)
    (htend₂ : Tendsto (expLogRate Φ₂) atTop atTop) :
    dimH (consecVsSingleSet Φ₁ Φ₂) = 1 :=
  dimH_consecVsSingleSet_eq_one_of_B1_one_of_exists_rpow_le hlim₁ (by norm_num : (1 : ℝ) < 2)
    (eventually_rpow_le_of_tendsto_expLogRate_atTop hΦ₂ two_pos htend₂)

/-- Super-exponential regime with finite $b_2$ (`Tendsto` form): when $B_1 = B_2 = \infty$ and
$1 \le b_1 < b_2 < \infty$, `dimH (consecVsSingleSet Φ₁ Φ₂) = ENNReal.ofReal (1 / (1 + b₁))`. -/
theorem dimH_consecVsSingleSet_of_superExpLogRate_tendsto_lt {Φ₁ Φ₂ : ℕ → ℝ} {b₁ b₂ : ℝ}
    (hΦ₁ : ∀ᶠ n in atTop, 0 < Φ₁ n) (hΦ₂ : ∀ᶠ n in atTop, 0 < Φ₂ n)
    (hB₁ : Filter.liminf (fun n ↦ (expLogRate Φ₁ n : EReal)) atTop = ⊤)
    (hB₂ : Tendsto (expLogRate Φ₂) atTop atTop) (hb₁ : 1 ≤ b₁) (hb₁₂ : b₁ < b₂)
    (hlim₁ : Filter.liminf (fun n ↦ (superExpLogRate Φ₁ n : EReal)) atTop = (Real.log b₁ : EReal))
    (htend₂ : Tendsto (superExpLogRate Φ₂) atTop (𝓝 (Real.log b₂))) :
    dimH (consecVsSingleSet Φ₁ Φ₂) = ENNReal.ofReal (1 / (1 + b₁)) :=
  dimH_consecVsSingleSet_of_superExpLogRate_lt hΦ₁ hΦ₂ hB₁
    (EReal.tendsto_coe_nhds_top_iff.mpr hB₂).liminf_eq hb₁ hb₁₂ hlim₁ htend₂

/-- Super-exponential regime with $b_2 = \infty$ (`Tendsto` form): when $B_1 = B_2 = \infty$,
$1 \le b_1 < \infty$, and $b_2 = \infty$,
`dimH (consecVsSingleSet Φ₁ Φ₂) = ENNReal.ofReal (1 / (1 + b₁))`. -/
theorem dimH_consecVsSingleSet_of_superExpLogRate_tendsto_atTop {Φ₁ Φ₂ : ℕ → ℝ} {b₁ : ℝ}
    (hΦ₁ : ∀ᶠ n in atTop, 0 < Φ₁ n) (hΦ₂ : ∀ᶠ n in atTop, 0 < Φ₂ n)
    (hB₁ : Filter.liminf (fun n ↦ (expLogRate Φ₁ n : EReal)) atTop = ⊤)
    (hB₂ : Tendsto (expLogRate Φ₂) atTop atTop) (hb₁ : 1 ≤ b₁)
    (hlim₁ : Filter.liminf (fun n ↦ (superExpLogRate Φ₁ n : EReal)) atTop = (Real.log b₁ : EReal))
    (htend₂ : Tendsto (superExpLogRate Φ₂) atTop atTop) :
    dimH (consecVsSingleSet Φ₁ Φ₂) = ENNReal.ofReal (1 / (1 + b₁)) :=
  dimH_consecVsSingleSet_of_liminf_superExpLogRate_eq_top_right hΦ₁ hΦ₂ hB₁
    (EReal.tendsto_coe_nhds_top_iff.mpr hB₂).liminf_eq hb₁ hlim₁
    (EReal.tendsto_coe_nhds_top_iff.mpr htend₂).liminf_eq

/-- Empty super-exponential regime (finite $b_1$): when $B_1 = \infty$ and
$1 \le b_2 < b_1 < \infty$, `consecVsSingleSet Φ₁ Φ₂ = ∅`. -/
theorem consecVsSingleSet_eq_empty_of_liminf_expLogRate_eq_top_and_superExpLogRate_lt
    {Φ₁ Φ₂ : ℕ → ℝ} {b₁ b₂ : ℝ} (hΦ₁ : ∀ᶠ n in atTop, 0 < Φ₁ n)
    (hB₁ : Filter.liminf (fun n ↦ (expLogRate Φ₁ n : EReal)) atTop = ⊤)
    (hb₂ : 1 ≤ b₂) (hb : b₂ < b₁)
    (hlim₁ : Filter.liminf (fun n ↦ (superExpLogRate Φ₁ n : EReal)) atTop = (Real.log b₁ : EReal))
    (htend₂ : Tendsto (superExpLogRate Φ₂) atTop (𝓝 (Real.log b₂))) :
    consecVsSingleSet Φ₁ Φ₂ = ∅ :=
  consecVsSingleSet_eq_empty_of_superExpLogRate_lt
    (eventually_one_lt_of_liminf_expLogRate_eq_top' hΦ₁ hB₁) hb₂ hb hlim₁.symm.le htend₂

/-- Empty super-exponential regime ($b_1 = \infty$): when $B_1 = \infty$, $b_1 = \infty$, and
$1 \le b_2 < \infty$, `consecVsSingleSet Φ₁ Φ₂ = ∅`. -/
theorem consecVsSingleSet_eq_empty_of_liminf_expLogRate_and_superExpLogRate_eq_top
    {Φ₁ Φ₂ : ℕ → ℝ} {b₂ : ℝ} (hΦ₁ : ∀ᶠ n in atTop, 0 < Φ₁ n)
    (hB₁ : Filter.liminf (fun n ↦ (expLogRate Φ₁ n : EReal)) atTop = ⊤) (hb₂ : 1 ≤ b₂)
    (htop₁ : Filter.liminf (fun n ↦ (superExpLogRate Φ₁ n : EReal)) atTop = ⊤)
    (htend₂ : Tendsto (superExpLogRate Φ₂) atTop (𝓝 (Real.log b₂))) :
    consecVsSingleSet Φ₁ Φ₂ = ∅ :=
  consecVsSingleSet_eq_empty_of_liminf_superExpLogRate_eq_top
    (eventually_one_lt_of_liminf_expLogRate_eq_top' hΦ₁ hB₁) hb₂ htop₁ htend₂

/-- Doubly super-exponential dichotomy: when $B_1 = \infty$ and $b_1 = \infty$, either
`consecVsSingleSet Φ₁ Φ₂ = ∅` or `consecVsSingleSet Φ₁ Φ₂` is nonempty with Hausdorff dimension
`0` (both outcomes occur under $B_1 = B_2 = \infty, b_1 = b_2 = \infty$, witnessed by
`consecVsSingleSet_doubleExp_empty` and `consecVsSingleSet_doubleExp_nonempty_and_dimH_zero`). -/
theorem consecVsSingleSet_case6_dichotomy {Φ₁ Φ₂ : ℕ → ℝ} (hΦ₁ : ∀ᶠ n in atTop, 0 < Φ₁ n)
    (hB₁ : Filter.liminf (fun n ↦ (expLogRate Φ₁ n : EReal)) atTop = ⊤)
    (hb₁ : Filter.liminf (fun n ↦ (superExpLogRate Φ₁ n : EReal)) atTop = ⊤) :
    consecVsSingleSet Φ₁ Φ₂ = ∅ ∨
      ((consecVsSingleSet Φ₁ Φ₂).Nonempty ∧ dimH (consecVsSingleSet Φ₁ Φ₂) = 0) := by
  rcases (consecVsSingleSet Φ₁ Φ₂).eq_empty_or_nonempty with hemp | hne
  · exact Or.inl hemp
  · exact Or.inr ⟨hne,
      dimH_consecVsSingleSet_eq_zero_of_liminf_superExpLogRate_eq_top Φ₂ hΦ₁ hB₁ hb₁⟩

/-- Complete six-regime Hausdorff dimension classification of `consecVsSingleSet Φ₁ Φ₂`
($\mathcal{F}(\Phi_1, \Phi_2)$) for eventually positive `Φ₁, Φ₂`, with the sharp sub-exponential
boundary condition excluding only $(B_1, B_2) = (1, 1)$. -/
theorem dimH_consecVsSingleSet_classification {Φ₁ Φ₂ : ℕ → ℝ}
    (hΦ₁ : ∀ᶠ n in atTop, 0 < Φ₁ n) (hΦ₂ : ∀ᶠ n in atTop, 0 < Φ₂ n) :
    ((∀ {B₁ B₂ : ℝ}, 1 < B₁ → B₁ ^ (prodCritExp B₁) ≤ B₂ →
        Filter.liminf (fun n ↦ (expLogRate Φ₁ n : EReal)) atTop = (Real.log B₁ : EReal) →
        Tendsto (expLogRate Φ₂) atTop (𝓝 (Real.log B₂)) →
        dimH (consecVsSingleSet Φ₁ Φ₂) = ENNReal.ofReal (prodCritExp B₁)) ∧
      (∀ {B₁ : ℝ}, 1 < B₁ →
        Filter.liminf (fun n ↦ (expLogRate Φ₁ n : EReal)) atTop = (Real.log B₁ : EReal) →
        Tendsto (expLogRate Φ₂) atTop atTop →
        dimH (consecVsSingleSet Φ₁ Φ₂) = ENNReal.ofReal (prodCritExp B₁))) ∧
    ((∀ {B₂ : ℝ}, 1 < B₂ →
        Filter.liminf (fun n ↦ (expLogRate Φ₁ n : EReal)) atTop = 0 →
        Tendsto (expLogRate Φ₂) atTop (𝓝 (Real.log B₂)) →
        dimH (consecVsSingleSet Φ₁ Φ₂) = 1) ∧
      (Filter.liminf (fun n ↦ (expLogRate Φ₁ n : EReal)) atTop = 0 →
        Tendsto (expLogRate Φ₂) atTop atTop →
        dimH (consecVsSingleSet Φ₁ Φ₂) = 1)) ∧
    (∀ {B₁ B₂ : ℝ}, 1 < B₁ → B₁ ^ (1 / 2 : ℝ) < B₂ → B₂ ≤ B₁ ^ (prodCritExp B₁) →
      Filter.liminf (fun n ↦ (expLogRate Φ₁ n : EReal)) atTop = (Real.log B₁ : EReal) →
      Tendsto (expLogRate Φ₂) atTop (𝓝 (Real.log B₂)) →
      dimH (consecVsSingleSet Φ₁ Φ₂) = ENNReal.ofReal (mixedCritExp B₁ B₂)) ∧
    ((∀ {B₁ B₂ : ℝ}, 0 < B₁ → 0 < B₂ → B₂ < B₁ ^ (1 / 2 : ℝ) →
        Filter.liminf (fun n ↦ (expLogRate Φ₁ n : EReal)) atTop = (Real.log B₁ : EReal) →
        Tendsto (expLogRate Φ₂) atTop (𝓝 (Real.log B₂)) → consecVsSingleSet Φ₁ Φ₂ = ∅) ∧
      (∀ {B₂ : ℝ}, 0 < B₂ → Filter.liminf (fun n ↦ (expLogRate Φ₁ n : EReal)) atTop = ⊤ →
        Tendsto (expLogRate Φ₂) atTop (𝓝 (Real.log B₂)) → consecVsSingleSet Φ₁ Φ₂ = ∅)) ∧
    ((∀ {b₁ b₂ : ℝ}, 1 ≤ b₁ → b₁ < b₂ →
        Filter.liminf (fun n ↦ (expLogRate Φ₁ n : EReal)) atTop = ⊤ →
        Tendsto (expLogRate Φ₂) atTop atTop →
        Filter.liminf (fun n ↦ (superExpLogRate Φ₁ n : EReal)) atTop = (Real.log b₁ : EReal) →
        Tendsto (superExpLogRate Φ₂) atTop (𝓝 (Real.log b₂)) →
        dimH (consecVsSingleSet Φ₁ Φ₂) = ENNReal.ofReal (1 / (1 + b₁))) ∧
      (∀ {b₁ : ℝ}, 1 ≤ b₁ → Filter.liminf (fun n ↦ (expLogRate Φ₁ n : EReal)) atTop = ⊤ →
        Tendsto (expLogRate Φ₂) atTop atTop →
        Filter.liminf (fun n ↦ (superExpLogRate Φ₁ n : EReal)) atTop = (Real.log b₁ : EReal) →
        Tendsto (superExpLogRate Φ₂) atTop atTop →
        dimH (consecVsSingleSet Φ₁ Φ₂) = ENNReal.ofReal (1 / (1 + b₁)))) ∧
    ((∀ {b₁ b₂ : ℝ}, 1 ≤ b₂ → b₂ < b₁ →
        Filter.liminf (fun n ↦ (expLogRate Φ₁ n : EReal)) atTop = ⊤ →
        Filter.liminf (fun n ↦ (superExpLogRate Φ₁ n : EReal)) atTop = (Real.log b₁ : EReal) →
        Tendsto (superExpLogRate Φ₂) atTop (𝓝 (Real.log b₂)) → consecVsSingleSet Φ₁ Φ₂ = ∅) ∧
      (∀ {b₂ : ℝ}, 1 ≤ b₂ → Filter.liminf (fun n ↦ (expLogRate Φ₁ n : EReal)) atTop = ⊤ →
        Filter.liminf (fun n ↦ (superExpLogRate Φ₁ n : EReal)) atTop = ⊤ →
        Tendsto (superExpLogRate Φ₂) atTop (𝓝 (Real.log b₂)) → consecVsSingleSet Φ₁ Φ₂ = ∅)) ∧
    (Filter.liminf (fun n ↦ (expLogRate Φ₁ n : EReal)) atTop = ⊤ →
      Filter.liminf (fun n ↦ (superExpLogRate Φ₁ n : EReal)) atTop = ⊤ →
      consecVsSingleSet Φ₁ Φ₂ = ∅ ∨
        ((consecVsSingleSet Φ₁ Φ₂).Nonempty ∧ dimH (consecVsSingleSet Φ₁ Φ₂) = 0)) :=
  ⟨⟨fun hB₁ hB hlim₁ htend₂ ↦ dimH_consecVsSingleSet_of_rpow_le hΦ₁ hΦ₂ hB₁ hB hlim₁ htend₂,
    fun hB₁ hlim₁ htend₂ ↦
      dimH_consecVsSingleSet_of_liminf_expLogRate_and_tendsto_atTop hΦ₁ hΦ₂ hB₁ hlim₁ htend₂⟩,
   ⟨fun hB₂ hlim₁ htend₂ ↦ dimH_consecVsSingleSet_of_B1_one_of_one_lt_B2 hΦ₂ hB₂ hlim₁ htend₂,
    fun hlim₁ htend₂ ↦ dimH_consecVsSingleSet_of_B1_one_of_tendsto_atTop hΦ₂ hlim₁ htend₂⟩,
   fun hB₁ hlo hhi hlim₁ htend₂ ↦
     dimH_consecVsSingleSet_of_rpow_half_lt_and_le_rpow hΦ₁ hΦ₂ hB₁ hlo hhi hlim₁ htend₂,
   ⟨fun hB₁ hB₂ hlt hlim₁ htend₂ ↦
      consecVsSingleSet_eq_empty_of_lt_rpow_half hΦ₁ hB₁ hB₂ hlim₁.symm.le htend₂ hlt,
    fun hB₂ htop₁ htend₂ ↦
      consecVsSingleSet_eq_empty_of_liminf_expLogRate_eq_top hΦ₁ hB₂ htop₁ htend₂⟩,
   ⟨fun hb₁ hb₁₂ hB₁ hB₂ hlim₁ htend₂ ↦
      dimH_consecVsSingleSet_of_superExpLogRate_tendsto_lt hΦ₁ hΦ₂ hB₁ hB₂ hb₁ hb₁₂ hlim₁ htend₂,
    fun hb₁ hB₁ hB₂ hlim₁ htend₂ ↦
      dimH_consecVsSingleSet_of_superExpLogRate_tendsto_atTop hΦ₁ hΦ₂ hB₁ hB₂ hb₁ hlim₁ htend₂⟩,
   ⟨fun hb₂ hb hB₁ hlim₁ htend₂ ↦
      consecVsSingleSet_eq_empty_of_liminf_expLogRate_eq_top_and_superExpLogRate_lt
        hΦ₁ hB₁ hb₂ hb hlim₁ htend₂,
    fun hb₂ hB₁ htop₁ htend₂ ↦
      consecVsSingleSet_eq_empty_of_liminf_expLogRate_and_superExpLogRate_eq_top
        hΦ₁ hB₁ hb₂ htop₁ htend₂⟩,
   fun hB₁ hb₁ ↦ consecVsSingleSet_case6_dichotomy hΦ₁ hB₁ hb₁⟩

end GeneralRegimeTheorem

/-! ### Section 6: Proposition 1.6 (`\label{Prop2}`) and Intended-Domain Non-Vacuity -/

section BoundarySuperExpAndNonVacuity

/-- Super-exponential boundary dichotomy at $B_1 = B_2 = \infty$ and $1 < b_1 = b_2 < \infty$:
for any `1 < b₁`, both `boundarySuperExpSetOne b₁` ($P_1$) and `boundarySuperExpSetTwo b₁` ($P_2$)
have super-exponential growth rates $B_1 = B_2 = \infty$ and $b_1 = b_2$, yet $P_2 = \emptyset$
while $\dim_H P_1 = 1 / (1 + b_1)$. -/
theorem prop_boundarySuperExp {b₁ : ℝ} (hb₁ : 1 < b₁) :
    Filter.liminf (fun n ↦ (expLogRate (fun k ↦ Real.exp (b₁ ^ k)) n : EReal)) atTop = ⊤ ∧
      Tendsto (expLogRate fun n ↦ Real.exp (b₁ ^ n)) atTop atTop ∧
      Filter.liminf (fun n ↦ (superExpLogRate (fun k ↦ Real.exp (b₁ ^ k)) n : EReal)) atTop =
        (Real.log b₁ : EReal) ∧
      Tendsto (superExpLogRate fun n ↦ Real.exp (b₁ ^ n)) atTop (𝓝 (Real.log b₁)) ∧
      Filter.liminf (fun n ↦ (expLogRate (fun k ↦ Real.exp (5 * b₁ ^ k)) n : EReal)) atTop = ⊤ ∧
      Tendsto (expLogRate fun n ↦ Real.exp (b₁ ^ (n - 1))) atTop atTop ∧
      Filter.liminf (fun n ↦ (superExpLogRate (fun k ↦ Real.exp (5 * b₁ ^ k)) n : EReal)) atTop =
        (Real.log b₁ : EReal) ∧
      Tendsto (superExpLogRate fun n ↦ Real.exp (b₁ ^ (n - 1))) atTop (𝓝 (Real.log b₁)) ∧
      boundarySuperExpSetTwo b₁ = ∅ ∧
      dimH (boundarySuperExpSetOne b₁) = ENNReal.ofReal (1 / (1 + b₁)) := by
  have hb₁0 : 0 < b₁ := zero_lt_one.trans hb₁
  obtain ⟨htop₁, hlim_top₁⟩ := liminf_expLogRate_exp_pow_eq_top hb₁
  obtain ⟨hsup₁, hlim_sup₁⟩ := tendsto_superExpLogRate_exp_pow hb₁0
  obtain ⟨hlim_top₂, htop₂⟩ := liminf_expLogRate_boundarySuperExpTwo_eq_top hb₁
  obtain ⟨hsup₂₁, hsup₂₂⟩ := tendsto_superExpLogRate_boundarySuperExpTwo hb₁0
  exact ⟨hlim_top₁, htop₁, hlim_sup₁, hsup₁, hlim_top₂, htop₂,
    (EReal.tendsto_coe.mpr hsup₂₁).liminf_eq, hsup₂₂,
    boundarySuperExpSetTwo_eq_empty hb₁.le, dimH_boundarySuperExpSetOne hb₁⟩

private lemma tendsto_expLogRate_nat_add_one :
    Tendsto (expLogRate fun n ↦ (n : ℝ) + 1) atTop (𝓝 0) := by
  have hshift : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have h1 : Tendsto (fun n : ℕ ↦ Real.log ((n : ℝ) + 1) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    (Real.isLittleO_log_id_atTop.comp_tendsto hshift).tendsto_div_nhds_zero
  have hrat : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) / (n : ℝ)) atTop (𝓝 1) := by
    have hadd : Tendsto (fun n : ℕ ↦ (1 : ℝ) + 1 / (n : ℝ)) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
    rw [add_zero] at hadd
    refine hadd.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hn0]
  have hmul := h1.mul hrat
  rw [zero_mul] at hmul
  refine hmul.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hpos : (n : ℝ) + 1 ≠ 0 := by positivity
  rw [expLogRate_def]; field_simp [hpos]

/-- Joint intended-domain non-vacuity check on non-degenerate unbounded functions
$\Phi_i : \mathbb{N} \to [1, \infty)$ with $\Phi_i(n) \to \infty$ across the upper exponential,
sub-exponential ($B_1 = 1 < B_2$), intermediate exponential, and super-exponential boundary
($b_1 = 2$) regimes. -/
theorem nonvacuity_generalRegime_witnesses :
    let B₂mid : ℝ := (4 : ℝ) ^ ((1 / 2 + prodCritExp 4) / 2)
    (dimH (consecVsSingleSet (fun n ↦ (4 : ℝ) ^ n) (fun n ↦ (5 : ℝ) ^ n)) =
        ENNReal.ofReal (prodCritExp 4) ∧
      1 / 2 < prodCritExp 4 ∧ prodCritExp 4 < 1) ∧
    (Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) atTop atTop ∧
      dimH (consecVsSingleSet (fun n ↦ (n : ℝ) + 1) (fun n ↦ (2 : ℝ) ^ n)) = 1) ∧
    ((4 : ℝ) ^ (1 / 2 : ℝ) < B₂mid ∧ B₂mid < (4 : ℝ) ^ (prodCritExp 4) ∧
      dimH (consecVsSingleSet (fun n ↦ (4 : ℝ) ^ n) (fun n ↦ B₂mid ^ n)) =
        ENNReal.ofReal (mixedCritExp 4 B₂mid) ∧
      1 / 2 < mixedCritExp 4 B₂mid ∧ mixedCritExp 4 B₂mid < 1) ∧
    (boundarySuperExpSetTwo 2 = ∅ ∧
      dimH (boundarySuperExpSetOne 2) = ENNReal.ofReal (1 / 3)) := by
  dsimp only
  have h4 : (1 : ℝ) < 4 := by norm_num
  have h2 : (1 : ℝ) < 2 := by norm_num
  have hs4 := half_lt_prodCritExp_and_lt_one h4
  have h4_le_5 : (4 : ℝ) ^ (prodCritExp 4) ≤ 5 :=
    ((Real.rpow_lt_rpow_of_exponent_lt h4 hs4.2).trans_eq (Real.rpow_one 4)).le.trans
      (by norm_num)
  have hcase1a : dimH (consecVsSingleSet (fun n ↦ (4 : ℝ) ^ n) (fun n ↦ (5 : ℝ) ^ n)) =
      ENNReal.ofReal (prodCritExp 4) :=
    dimH_consecVsSingleSet_of_rpow_le (Eventually.of_forall fun _ ↦ by positivity)
      (Eventually.of_forall fun _ ↦ by positivity) h4 h4_le_5
      (tendsto_expLogRate_pow 4).2 (tendsto_expLogRate_pow 5).1
  have hcase1b : dimH (consecVsSingleSet (fun n ↦ (n : ℝ) + 1) (fun n ↦ (2 : ℝ) ^ n)) = 1 :=
    dimH_consecVsSingleSet_of_B1_one_of_one_lt_B2 (Eventually.of_forall fun _ ↦ by positivity) h2
      (by simpa using (EReal.tendsto_coe.mpr tendsto_expLogRate_nat_add_one).liminf_eq)
      (tendsto_expLogRate_pow 2).1
  let B₂mid : ℝ := (4 : ℝ) ^ ((1 / 2 + prodCritExp 4) / 2)
  have hlo : (4 : ℝ) ^ (1 / 2 : ℝ) < B₂mid :=
    Real.rpow_lt_rpow_of_exponent_lt h4 (by linarith [hs4.1])
  have hhi : B₂mid < (4 : ℝ) ^ (prodCritExp 4) :=
    Real.rpow_lt_rpow_of_exponent_lt h4 (by linarith [hs4.1])
  have hB₂mid_gt1 : 1 < B₂mid := (Real.one_lt_rpow h4 (by norm_num)).trans hlo
  have hB₂mid_pos : 0 < B₂mid := zero_lt_one.trans hB₂mid_gt1
  have hcase2 : dimH (consecVsSingleSet (fun n ↦ (4 : ℝ) ^ n) (fun n ↦ B₂mid ^ n)) =
      ENNReal.ofReal (mixedCritExp 4 B₂mid) :=
    dimH_consecVsSingleSet_of_rpow_half_lt_and_le_rpow (Eventually.of_forall fun _ ↦ by positivity)
      (Eventually.of_forall fun _ ↦ pow_pos hB₂mid_pos _) h4 hlo hhi.le
      (tendsto_expLogRate_pow 4).2 (tendsto_expLogRate_pow B₂mid).1
  have hmix_bds := half_lt_mixedCritExp_and_lt_one h4 hB₂mid_pos
    (one_le_mul_of_one_le_of_one_le h4.le hB₂mid_gt1.le)
  have hprop := prop_boundarySuperExp h2
  refine ⟨⟨hcase1a, hs4.1, hs4.2⟩,
    ⟨tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds, hcase1b⟩,
    ⟨hlo, hhi, hcase2, hmix_bds.1, hmix_bds.2⟩,
    hprop.2.2.2.2.2.2.2.2.1, by simpa [show (1 : ℝ) + 2 = 3 by norm_num] using
      hprop.2.2.2.2.2.2.2.2.2⟩

end BoundarySuperExpAndNonVacuity

end Papers.arxiv_2208_09091
