module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Azam Imomov, "On conditioned limit
   structure of the Markov branching process without finite second moment", arXiv:2201.01941v1,
   https://arxiv.org/abs/2201.01941. Original paper copyright (c) 2021 Imomov A.A, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2201_01941.ProcessDefs

import PaperLib.Probability.Distributions.CountConvergence
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Monotone Ratio Limits and Multi-Ancestor Asymptotics

This module establishes the monotone ratio limit theory, integral representation on $[0, q)$, and
multi-ancestor ratio asymptotics for continuous-time monotype Markov branching processes under
finite branching mean alone (`ProbabilityTheory.HasFiniteBranchingMean`), formalizing Lemma 3 and
Eqs. (2.17)–(2.19) of Azam A. Imomov's paper
*"On conditioned limit structure of the Markov Branching Process without finite second moment"*
(`arXiv:2201.01941v1`), under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2201.01941».mbpRatioPGFTime_eq`,
  `Papers.«arxiv-2201.01941».mbpRatioPGFTime_one_eq`: closed-form generating-function identities
  for $\mathbf{M}_i(t; s)$ and $\mathbf{M}_1(t; s)$.
- `Papers.«arxiv-2201.01941».monotoneOn_mbpTransitionProb_div_one_one`,
  `Papers.«arxiv-2201.01941».mbpTransitionProb_div_one_one_le_mbpRatioLimit`,
  `Papers.«arxiv-2201.01941».mbpRatioLimit_one`, `Papers.«arxiv-2201.01941».mbpRatioLimit_pos`,
  `Papers.«arxiv-2201.01941».mbpRatioLimit_nonneg`, `Papers.«arxiv-2201.01941».lemma3`:
  monotonicity $P_{1j}(t) / P_{11}(t) \uparrow \mu_j \in (0, \infty)$ on $(0, \infty)$ with
  $\mu_1 = 1$.
- `Papers.«arxiv-2201.01941».hasDerivAt_and_mbpPGF_mbpIntegralTransform`,
  `Papers.«arxiv-2201.01941».tendsto_mbpTransitionProb_one_one_add`: differentiability and
  flow-time inverse $F(\mathcal{M}(s); 0) = s$ on $[0, q)$, and exponential scaling
  $P_{11}(t + \tau) / P_{11}(\tau) \to \beta^t$.
- `Papers.«arxiv-2201.01941».summable_mbpRatioLimit_mul_pow`,
  `Papers.«arxiv-2201.01941».tendsto_mbpRatioPGFTime_one`,
  `Papers.«arxiv-2201.01941».mbpRatioPGF_eq_integral`,
  `Papers.«arxiv-2201.01941».hasDerivAt_mbpRatioPGF_tsum`,
  `Papers.«arxiv-2201.01941».hasDerivAt_mbpRatioPGF`: convergence of
  $\mathbf{M}(s) = \sum_{j=1}^\infty \mu_j s^j$ on $[0, 1)$ and integral representation on
  $[0, q)$.
- `Papers.«arxiv-2201.01941».tendsto_mbpRatioPGFTime`,
  `Papers.«arxiv-2201.01941».tendsto_mbpTransitionProb_div_one_one`: multi-ancestor ratio limits
  $\mathbf{M}_i(t; s) \to i q^{i-1} \mathbf{M}(s)$ and $P_{ij}(t) / P_{11}(t) \to i q^{i-1}\mu_j$.

## Source correspondence

- `main.tex` (`arXiv:2201.01941v1`):
  - Section 2, Eqs. (2.4)–(2.6) and flow-time inversion on $[0, q)$:
    `hasDerivAt_and_mbpPGF_mbpIntegralTransform`.
  - Section 2, Lemma 3 (lines 532–536, Eq. (2.17)): `mbpRatioPGFTime_one_eq`,
    `monotoneOn_mbpTransitionProb_div_one_one`, `tendsto_mbpTransitionProb_one_one_add`,
    `mbpTransitionProb_div_one_one_le_mbpRatioLimit`, `mbpRatioLimit_one`, `mbpRatioLimit_pos`,
    `mbpRatioLimit_nonneg`, `lemma3`, `summable_mbpRatioLimit_mul_pow`,
    `tendsto_mbpRatioPGFTime_one`, `mbpRatioPGF_eq_integral`, `hasDerivAt_mbpRatioPGF_tsum`,
    `hasDerivAt_mbpRatioPGF`.
  - Section 2 (lines 538–558, Eqs. (2.18)–(2.19)): `mbpRatioPGFTime_eq`,
    `tendsto_mbpRatioPGFTime`, `tendsto_mbpTransitionProb_div_one_one`.

## Formalization notes

None.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology Asymptotics

namespace Papers.arxiv_2201_01941

/-! ### 1. Ratio generating-function identities and Chapman–Kolmogorov monotonicity -/

section MonotoneRatioIdentity

private lemma mbpTransitionProb_le_one_of_nonneg {a : ℕ → ℝ} (ha : HasFiniteBranchingMean a)
    (k j : ℕ) {t : ℝ} (ht : 0 ≤ t) : mbpTransitionProb a k j t ≤ 1 := by
  have : IsProbabilityMeasure (mbpTransitionMeasure a k t) :=
    isProbabilityMeasure_mbpTransitionMeasure ha k ht
  rw [mbpTransitionProb_def]
  exact (measureReal_mono (subset_univ _)).trans_eq probReal_univ

private lemma summable_mbpTransitionProb_row {a : ℕ → ℝ} (ha : HasFiniteBranchingMean a)
    (i : ℕ) {t : ℝ} (ht : 0 ≤ t) : Summable (fun j : ℕ ↦ mbpTransitionProb a i j t) := by
  have : IsProbabilityMeasure (mbpTransitionMeasure a i t) :=
    isProbabilityMeasure_mbpTransitionMeasure ha i ht
  simpa [mbpTransitionProb_def] using
    (TauCeti.Probability.hasSum_pgf (mbpTransitionMeasure a i t) (t := 1) (by norm_num)).summable

private lemma mbpTransitionProb_zero_right_eq_pow {a : ℕ → ℝ} (ha : HasFiniteBranchingMean a)
    (i : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    mbpTransitionProb a i 0 t = (mbpPGF a t 0) ^ i := by
  have h := tsum_mbpTransitionProb_mul_pow ha i ht (by norm_num : |(0 : ℝ)| ≤ 1)
  rw [tsum_eq_single 0] at h
  · simpa using h
  · intro j hj; simp [zero_pow hj]

/-- Multi-ancestor ratio generating-function identity: for $t > 0$ and $s \in [0, 1)$,
$\mathbf{M}_i(t; s) = \frac{F(t; s)^i - F(t; 0)^i}{P_{11}(t)}$. -/
theorem mbpRatioPGFTime_eq {a : ℕ → ℝ} (ha : HasFiniteBranchingMean a) (i : ℕ) {t s : ℝ}
    (ht : 0 < t) (hs0 : 0 ≤ s) (hs1 : s < 1) :
    mbpRatioPGFTime a i t s =
      ((mbpPGF a t s) ^ i - (mbpPGF a t 0) ^ i) / mbpTransitionProb a 1 1 t := by
  have har := ha.isMarkovBranchingRates
  have habs : |s| ≤ 1 := abs_le.mpr ⟨by linarith, hs1.le⟩
  have : IsFiniteMeasure (mbpTransitionMeasure a i t) :=
    isFiniteMeasure_mbpTransitionMeasure har i t
  have hsum_full : HasSum (fun j : ℕ ↦ mbpTransitionProb a i j t * s ^ j)
      ((mbpPGF a t s) ^ i) := by
    rw [← tsum_mbpTransitionProb_mul_pow ha i ht.le habs]
    simpa [mbpTransitionProb_def] using
      (TauCeti.Probability.hasSum_pgf (mbpTransitionMeasure a i t) habs).summable.hasSum
  have hsum_zero : HasSum
      (fun j : ℕ ↦ (if j = 0 then mbpTransitionProb a i 0 t else 0) * s ^ j)
      ((mbpPGF a t 0) ^ i) := by
    rw [← mbpTransitionProb_zero_right_eq_pow ha i ht.le]
    simpa using hasSum_single
      (f := fun j : ℕ ↦ (if j = 0 then mbpTransitionProb a i 0 t else 0) * s ^ j) 0
      fun j hj ↦ by simp [hj]
  rw [mbpRatioPGFTime_def]
  refine ((hsum_full.sub hsum_zero).div_const (mbpTransitionProb a 1 1 t)).congr_fun
    (fun j ↦ ?_) |>.tsum_eq
  by_cases hj : j = 0
  · subst hj; simp
  · simp [hj]; ring

/-- Single-ancestor ratio generating-function identity: for $t > 0$ and $s \in [0, 1)$,
$\mathbf{M}_1(t; s) = \frac{F(t; s) - F(t; 0)}{P_{11}(t)} =
\frac{a_0 (F(t; s) - F(t; 0))}{f(F(t; 0))}$. -/
theorem mbpRatioPGFTime_one_eq {a : ℕ → ℝ} (ha : HasFiniteBranchingMean a) {t s : ℝ}
    (ht : 0 < t) (hs0 : 0 ≤ s) (hs1 : s < 1) :
    mbpRatioPGFTime a 1 t s =
        (mbpPGF a t s - mbpPGF a t 0) / mbpTransitionProb a 1 1 t ∧
      mbpRatioPGFTime a 1 t s =
        a 0 * (mbpPGF a t s - mbpPGF a t 0) / mbpInfinitesimalPGF a (mbpPGF a t 0) := by
  have h1 : mbpRatioPGFTime a 1 t s =
      (mbpPGF a t s - mbpPGF a t 0) / mbpTransitionProb a 1 1 t := by
    simpa using mbpRatioPGFTime_eq ha 1 ht hs0 hs1
  refine ⟨h1, ?_⟩
  rw [h1, mbpTransitionProb_one_one_eq ha ht.le]
  field_simp [ha.isMarkovBranchingRates.a_zero_pos.ne']

private def mbpSingleTuple (k j : ℕ) (r₀ : Fin k) : Fin k → ℕ :=
  fun r ↦ if r = r₀ then j else 0

private lemma injective_mbpSingleTuple (k : ℕ) {j : ℕ} (hj : 1 ≤ j) :
    Function.Injective (mbpSingleTuple k j) := by
  intro r₁ r₂ heq
  have hval := congr_fun heq r₁
  simp only [mbpSingleTuple, ↓reduceIte] at hval
  by_contra hne
  simp only [hne, ↓reduceIte] at hval
  omega

private lemma prod_mbpSingleTuple {a : ℕ → ℝ} (k j : ℕ) (r₀ : Fin k) (t : ℝ) :
    (∏ r : Fin k, mbpTransitionProb a 1 (mbpSingleTuple k j r₀ r) t) =
      (mbpPGF a t 0) ^ (k - 1) * mbpTransitionProb a 1 j t := by
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r₀)]
  have herase : ∏ r ∈ Finset.univ.erase r₀, mbpTransitionProb a 1 (mbpSingleTuple k j r₀ r) t =
      ∏ _r ∈ Finset.univ.erase r₀, mbpPGF a t 0 :=
    Finset.prod_congr rfl fun r hr ↦ by
      simp only [Finset.mem_erase] at hr; simp [mbpSingleTuple, hr.1, mbpPGF_zero_right]
  rw [herase, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ r₀),
    Finset.card_univ, Fintype.card_fin]
  simp [mbpSingleTuple, mul_comm]

private lemma mbpTransitionProb_decomp {a : ℕ → ℝ} (ha : IsMarkovBranchingRates a)
    (k : ℕ) {j : ℕ} (hj : 1 ≤ j) (t : ℝ) :
    mbpTransitionProb a k j t =
      (k : ℝ) * (mbpPGF a t 0) ^ (k - 1) * mbpTransitionProb a 1 j t +
        ∑ x ∈ Finset.Nat.antidiagonalTuple k j \ Finset.univ.image (mbpSingleTuple k j),
          ∏ r : Fin k, mbpTransitionProb a 1 (x r) t := by
  have hsub : Finset.univ.image (mbpSingleTuple k j) ⊆ Finset.Nat.antidiagonalTuple k j := by
    intro x hx
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at hx
    rcases hx with ⟨r₀, rfl⟩
    rw [Finset.Nat.mem_antidiagonalTuple]; simp [mbpSingleTuple]
  rw [mbpTransitionProb_eq_sum_antidiagonalTuple ha, ← Finset.sum_sdiff hsub, add_comm]
  congr 1
  rw [Finset.sum_image (fun r₁ _ r₂ _ h ↦ injective_mbpSingleTuple k hj h)]
  simp_rw [prod_mbpSingleTuple]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]

private lemma mbpTransitionProb_right_one_eq {a : ℕ → ℝ} (ha : IsMarkovBranchingRates a)
    (k : ℕ) (t : ℝ) :
    mbpTransitionProb a k 1 t =
      (k : ℝ) * (mbpPGF a t 0) ^ (k - 1) * mbpTransitionProb a 1 1 t := by
  rw [mbpTransitionProb_decomp ha k le_rfl t]
  have hempty : Finset.Nat.antidiagonalTuple k 1 \ Finset.univ.image (mbpSingleTuple k 1) = ∅ := by
    rw [Finset.sdiff_eq_empty_iff_subset]
    intro x hx
    rw [Finset.Nat.mem_antidiagonalTuple] at hx
    have hne : ∃ r₀ : Fin k, x r₀ ≠ 0 := by
      by_contra! hall
      have h0 : ∑ r : Fin k, x r = 0 := Finset.sum_eq_zero fun r _ ↦ hall r
      omega
    obtain ⟨r₀, hr₀⟩ := hne
    have hsplit := (Finset.add_sum_erase Finset.univ x (Finset.mem_univ r₀)).trans hx
    have hxr₀ : x r₀ = 1 := by omega
    have hrest : ∑ r ∈ Finset.univ.erase r₀, x r = 0 := by omega
    rw [Finset.mem_image]
    refine ⟨r₀, Finset.mem_univ r₀, funext fun r ↦ ?_⟩
    by_cases hr : r = r₀
    · subst hr; simp [mbpSingleTuple, hxr₀]
    · have h0 := (Finset.sum_eq_zero_iff.mp hrest) r (Finset.mem_erase.mpr ⟨hr, Finset.mem_univ r⟩)
      simp [mbpSingleTuple, hr, h0]
  rw [hempty, Finset.sum_empty, add_zero]

/-- Monotonicity of the single-ancestor transition probability ratio
$t \mapsto P_{1j}(t) / P_{11}(t)$ on $(0, \infty)$ for all $j \ge 1$. -/
theorem monotoneOn_mbpTransitionProb_div_one_one {a : ℕ → ℝ} (ha : HasFiniteBranchingMean a)
    {j : ℕ} (hj : 1 ≤ j) :
    MonotoneOn (fun t : ℝ ↦ mbpTransitionProb a 1 j t / mbpTransitionProb a 1 1 t) (Ioi 0) := by
  have har := ha.isMarkovBranchingRates
  intro t₁ ht₁ t₂ ht₂ h₁₂
  have ht₁_pos : 0 < t₁ := ht₁
  have ht₂_pos : 0 < t₂ := ht₂
  have hh : 0 ≤ t₂ - t₁ := sub_nonneg.mpr h₁₂
  have hsub_le : t₂ - t₁ ≤ t₂ := by linarith
  have hsub : t₂ - (t₂ - t₁) = t₁ := by ring
  have hck_j := mbpTransitionProb_eq_tsum_mul ha 1 j hh hsub_le
  have hck_1 := mbpTransitionProb_eq_tsum_mul ha 1 1 hh hsub_le
  rw [hsub] at hck_j hck_1
  have hrow := summable_mbpTransitionProb_row ha 1 hh
  have hs_j : Summable (fun k : ℕ ↦ mbpTransitionProb a 1 k (t₂ - t₁) *
      mbpTransitionProb a k j t₁) :=
    Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (mbpTransitionProb_nonneg a 1 k _)
      (mbpTransitionProb_nonneg a k j _))
      (fun k ↦ mul_le_of_le_one_right (mbpTransitionProb_nonneg a 1 k _)
        (mbpTransitionProb_le_one_of_nonneg ha k j ht₁_pos.le)) hrow
  have hs_1 : Summable (fun k : ℕ ↦ mbpTransitionProb a 1 k (t₂ - t₁) *
      mbpTransitionProb a k 1 t₁) :=
    Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (mbpTransitionProb_nonneg a 1 k _)
      (mbpTransitionProb_nonneg a k 1 _))
      (fun k ↦ mul_le_of_le_one_right (mbpTransitionProb_nonneg a 1 k _)
        (mbpTransitionProb_le_one_of_nonneg ha k 1 ht₁_pos.le)) hrow
  have hcross : mbpTransitionProb a 1 j t₁ * mbpTransitionProb a 1 1 t₂ ≤
      mbpTransitionProb a 1 j t₂ * mbpTransitionProb a 1 1 t₁ := by
    rw [hck_1, hck_j, ← tsum_mul_left, ← tsum_mul_right]
    refine (hs_1.mul_left _).tsum_le_tsum (fun k ↦ ?_) (hs_j.mul_right _)
    have hge : (k : ℝ) * (mbpPGF a t₁ 0) ^ (k - 1) * mbpTransitionProb a 1 j t₁ ≤
        mbpTransitionProb a k j t₁ := by
      rw [mbpTransitionProb_decomp har k hj t₁]
      exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦
        Finset.prod_nonneg fun _ _ ↦ mbpTransitionProb_nonneg a 1 _ t₁)
    rw [mbpTransitionProb_right_one_eq har k t₁]
    have hp11_nn : 0 ≤ mbpTransitionProb a 1 1 t₁ := mbpTransitionProb_nonneg a 1 1 t₁
    have hp1k_nn : 0 ≤ mbpTransitionProb a 1 k (t₂ - t₁) := mbpTransitionProb_nonneg a 1 k _
    calc mbpTransitionProb a 1 j t₁ * (mbpTransitionProb a 1 k (t₂ - t₁) *
            ((k : ℝ) * (mbpPGF a t₁ 0) ^ (k - 1) * mbpTransitionProb a 1 1 t₁))
        = mbpTransitionProb a 1 k (t₂ - t₁) *
            ((k : ℝ) * (mbpPGF a t₁ 0) ^ (k - 1) * mbpTransitionProb a 1 j t₁) *
            mbpTransitionProb a 1 1 t₁ := by ring
      _ ≤ mbpTransitionProb a 1 k (t₂ - t₁) * mbpTransitionProb a k j t₁ *
            mbpTransitionProb a 1 1 t₁ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hge hp1k_nn) hp11_nn
  exact (div_le_div_iff₀ (mbpTransitionProb_pos ha le_rfl 1 ht₁_pos)
    (mbpTransitionProb_pos ha le_rfl 1 ht₂_pos)).mpr hcross

end MonotoneRatioIdentity

/-! ### 2. Integral representation on $[0, q)$, finiteness of $\mu_j$, and convergence of
$\mathbf{M}(s)$ on $[0, 1)$ -/

section IntegralRepresentationAndLemma3

/-- Nonnegativity, differentiability, and flow-time inversion of the auxiliary integral transform
$\mathcal{M}(s) = \int_0^s \frac{dx}{f(x)}$ on $[0, q)$: for $0 \le s < q$,
$\mathcal{M}(s) \ge 0$, $\mathcal{M}'(s) = 1 / f(s)$, and $F(\mathcal{M}(s); 0) = s$. -/
theorem hasDerivAt_and_mbpPGF_mbpIntegralTransform {a : ℕ → ℝ}
    (ha : HasFiniteBranchingMean a) {s : ℝ} (hs0 : 0 ≤ s) (hsq : s < mbpExtinctionProb a) :
    0 ≤ mbpIntegralTransform a s ∧
      HasDerivAt (mbpIntegralTransform a) (1 / mbpInfinitesimalPGF a s) s ∧
      mbpPGF a (mbpIntegralTransform a s) 0 = s := by
  have har := ha.isMarkovBranchingRates
  let q := mbpExtinctionProb a
  have hq1 : q ≤ 1 := mbpExtinctionProb_le_one har
  let U : Set ℝ := Ioo (-1 : ℝ) 1 ∩ {x : ℝ | mbpInfinitesimalPGF a x ≠ 0}
  have hU_open : IsOpen U := by
    have hcont_Ioo : ContinuousOn (mbpInfinitesimalPGF a) (Ioo (-1 : ℝ) 1) :=
      (continuousOn_mbpInfinitesimalPGF har).mono Ioo_subset_Icc_self
    have heq : U = Ioo (-1 : ℝ) 1 ∩ mbpInfinitesimalPGF a ⁻¹' {0}ᶜ := by
      ext x; simp only [U, mem_inter_iff, mem_Ioo, Set.mem_ofPred_eq, mem_preimage, mem_compl_iff,
        mem_singleton_iff]
    rw [heq]; exact hcont_Ioo.isOpen_inter_preimage isOpen_Ioo isOpen_compl_singleton
  have hsub_U : Ico (0 : ℝ) q ⊆ U := fun x hx ↦
    ⟨⟨by linarith [hx.1], hx.2.trans_le hq1⟩,
      (mbpInfinitesimalPGF_pos_of_lt_mbpExtinctionProb har hx.1 hx.2).ne'⟩
  have hcont_U : ContinuousOn (fun x : ℝ ↦ 1 / mbpInfinitesimalPGF a x) U :=
    continuousOn_const.div ((continuousOn_mbpInfinitesimalPGF har).mono
      fun x hx ↦ ⟨hx.1.1.le, hx.1.2.le⟩) fun _ hx ↦ hx.2
  have huIcc : uIcc (0 : ℝ) s ⊆ U := by
    rw [uIcc_of_le hs0]; exact fun x hx ↦ hsub_U ⟨hx.1, hx.2.trans_lt hsq⟩
  have hs_U : s ∈ U := hsub_U ⟨hs0, hsq⟩
  have hnn : 0 ≤ mbpIntegralTransform a s := by
    rw [mbpIntegralTransform_def]
    exact intervalIntegral.integral_nonneg hs0 fun x hx ↦
      div_nonneg zero_le_one
        (mbpInfinitesimalPGF_pos_of_lt_mbpExtinctionProb har hx.1 (hx.2.trans_lt hsq)).le
  have hd : HasDerivAt (mbpIntegralTransform a) (1 / mbpInfinitesimalPGF a s) s := by
    have hp := intervalIntegral.integral_hasDerivAt_right
      ((hcont_U.mono huIcc).intervalIntegrable)
      (hcont_U.stronglyMeasurableAtFilter hU_open _ hs_U)
      (hcont_U.continuousAt (hU_open.mem_nhds hs_U))
    exact hp.congr_of_eventuallyEq (Eventually.of_forall fun u ↦ mbpIntegralTransform_def a u)
  obtain ⟨r₁, hlt_r₁, hr₁_nn⟩ :=
    (((tendsto_mbpPGF_atTop ha le_rfl zero_lt_one).eventually (lt_mem_nhds hsq)).and
      (eventually_ge_atTop (0 : ℝ))).exists
  have hcont_F0 : ContinuousOn (fun r : ℝ ↦ mbpPGF a r 0) (Icc 0 r₁) :=
    (continuousOn_mbpPGF_Ici har (by norm_num)).mono fun _ hr ↦ hr.1
  obtain ⟨τ₀, hτ₀_mem, hF_τ₀⟩ := intermediate_value_Icc hr₁_nn hcont_F0
    ⟨by simpa [mbpPGF_zero_time] using hs0, hlt_r₁.le⟩
  have hτ₀_eq : mbpIntegralTransform a s = τ₀ := by
    rw [mbpIntegralTransform_def, ← hF_τ₀]
    exact integral_inv_mbpInfinitesimalPGF_eq ha hτ₀_mem.1 le_rfl zero_lt_one
      (mbpExtinctionProb_pos har).ne
  exact ⟨hnn, hd, hτ₀_eq.symm ▸ hF_τ₀⟩

private lemma mbpInfinitesimalPGF_mbpPGF_eq_exp {a : ℕ → ℝ} (ha : HasFiniteBranchingMean a)
    {t s : ℝ} (ht : 0 ≤ t) (hs0 : 0 ≤ s) (hs1 : s < 1) (hsq : s ≠ mbpExtinctionProb a) :
    mbpInfinitesimalPGF a (mbpPGF a t s) / mbpInfinitesimalPGF a s =
      Real.exp (∫ v in (0 : ℝ)..t, mbpInfinitesimalPGFDeriv a (mbpPGF a v s)) :=
  (hasDerivAt_mbpPGF_right ha ht hs0 hs1 hsq).unique
    (hasDerivAt_mbpPGF_right_eq_exp ha ht hs0 hs1 hsq)

private lemma infinitesimalPGF_mbpPGF_add_div_le_and_tendsto {a : ℕ → ℝ}
    (ha : HasFiniteBranchingMean a) {t : ℝ} (ht : 0 ≤ t) :
    (∀ τ ≥ 0, mbpInfinitesimalPGF a (mbpPGF a (t + τ) 0) /
        mbpInfinitesimalPGF a (mbpPGF a τ 0) ≤ mbpDecayBase a ^ t) ∧
      Tendsto (fun τ : ℝ ↦ mbpInfinitesimalPGF a (mbpPGF a (t + τ) 0) /
        mbpInfinitesimalPGF a (mbpPGF a τ 0)) atTop (𝓝 (mbpDecayBase a ^ t)) := by
  have har := ha.isMarkovBranchingRates
  let q := mbpExtinctionProb a
  have hq0 : 0 < q := mbpExtinctionProb_pos har
  have hq1 : q ≤ 1 := mbpExtinctionProb_le_one har
  have hbeta_eq : Real.exp (t * mbpInfinitesimalPGFDeriv a q) = mbpDecayBase a ^ t := by
    rw [mbpDecayBase_def, Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp, mul_comm]
  have hbounds : ∀ τ ≥ 0,
      Real.exp (t * mbpInfinitesimalPGFDeriv a (mbpPGF a τ 0)) ≤
          mbpInfinitesimalPGF a (mbpPGF a (t + τ) 0) /
            mbpInfinitesimalPGF a (mbpPGF a τ 0) ∧
        mbpInfinitesimalPGF a (mbpPGF a (t + τ) 0) /
            mbpInfinitesimalPGF a (mbpPGF a τ 0) ≤ mbpDecayBase a ^ t := by
    intro τ hτ
    let s₀ := mbpPGF a τ 0
    have hs₀_nn : 0 ≤ s₀ := mbpPGF_nonneg har τ ⟨le_rfl, zero_le_one⟩
    have hs₀_ltq : s₀ < q := mbpPGF_lt_extinctionProb ha hτ le_rfl hq0
    have hexp := mbpInfinitesimalPGF_mbpPGF_eq_exp ha ht hs₀_nn (hs₀_ltq.trans_le hq1) hs₀_ltq.ne
    rw [← mbpPGF_add ha ht hτ (by norm_num)] at hexp
    have hcont_int : ContinuousOn
        (fun v : ℝ ↦ mbpInfinitesimalPGFDeriv a (mbpPGF a v s₀)) (Icc 0 t) :=
      (continuousOn_mbpInfinitesimalPGFDeriv ha).comp
        ((continuousOn_mbpPGF_Ici har ⟨by linarith, (hs₀_ltq.trans_le hq1).le⟩).mono
          fun _ hv ↦ hv.1)
        fun v _ ↦ ⟨by linarith [mbpPGF_nonneg har v ⟨hs₀_nn, (hs₀_ltq.trans_le hq1).le⟩],
          mbpPGF_le_one har v ⟨hs₀_nn, (hs₀_ltq.trans_le hq1).le⟩⟩
    have hint : IntervalIntegrable
        (fun v : ℝ ↦ mbpInfinitesimalPGFDeriv a (mbpPGF a v s₀)) volume 0 t :=
      hcont_int.intervalIntegrable_of_Icc ht
    have hlow : t * mbpInfinitesimalPGFDeriv a s₀ ≤
        ∫ v in (0 : ℝ)..t, mbpInfinitesimalPGFDeriv a (mbpPGF a v s₀) := by
      have hm := intervalIntegral.integral_mono_on ht intervalIntegrable_const hint fun v hv ↦ by
        rw [← mbpPGF_add ha hv.1 hτ (by norm_num)]
        exact (strictMonoOn_mbpInfinitesimalPGFDeriv_Icc ha).monotoneOn
          ⟨hs₀_nn, (hs₀_ltq.trans_le hq1).le⟩
          ⟨mbpPGF_nonneg har _ ⟨le_rfl, zero_le_one⟩, mbpPGF_le_one har _ ⟨le_rfl, zero_le_one⟩⟩
          (monotoneOn_mbpPGF_time_of_le_extinctionProb ha le_rfl hq0.le hτ
            (add_nonneg hv.1 hτ) (le_add_of_nonneg_left hv.1))
      simpa [smul_eq_mul] using hm
    have hupp : ∫ v in (0 : ℝ)..t, mbpInfinitesimalPGFDeriv a (mbpPGF a v s₀) ≤
        t * mbpInfinitesimalPGFDeriv a q := by
      have hm := intervalIntegral.integral_mono_on ht hint intervalIntegrable_const fun v hv ↦ by
        rw [← mbpPGF_add ha hv.1 hτ (by norm_num)]
        exact (strictMonoOn_mbpInfinitesimalPGFDeriv_Icc ha).monotoneOn
          ⟨mbpPGF_nonneg har _ ⟨le_rfl, zero_le_one⟩, mbpPGF_le_one har _ ⟨le_rfl, zero_le_one⟩⟩
          ⟨hq0.le, hq1⟩ (mbpPGF_lt_extinctionProb ha (add_nonneg hv.1 hτ) le_rfl hq0).le
      simpa [smul_eq_mul] using hm
    rw [hexp, ← hbeta_eq]
    exact ⟨Real.exp_le_exp.mpr hlow, Real.exp_le_exp.mpr hupp⟩
  refine ⟨fun τ hτ ↦ (hbounds τ hτ).2, ?_⟩
  have hF_within : Tendsto (fun τ : ℝ ↦ mbpPGF a τ 0) atTop (𝓝[Icc (-1 : ℝ) 1] q) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (tendsto_mbpPGF_atTop ha le_rfl zero_lt_one)
      (Eventually.of_forall fun τ ↦ ⟨by linarith [mbpPGF_nonneg har τ ⟨le_rfl, zero_le_one⟩],
        mbpPGF_le_one har τ ⟨le_rfl, zero_le_one⟩⟩)
  have hf'_lim : Tendsto (fun τ : ℝ ↦ mbpInfinitesimalPGFDeriv a (mbpPGF a τ 0)) atTop
      (𝓝 (mbpInfinitesimalPGFDeriv a q)) :=
    ((continuousOn_mbpInfinitesimalPGFDeriv ha q ⟨by linarith, hq1⟩).tendsto).comp hF_within
  have hlow_lim : Tendsto (fun τ : ℝ ↦ Real.exp (t * mbpInfinitesimalPGFDeriv a (mbpPGF a τ 0)))
      atTop (𝓝 (mbpDecayBase a ^ t)) := by
    rw [← hbeta_eq]
    exact (Real.continuous_exp.tendsto _).comp (hf'_lim.const_mul t)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_lim tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with τ hτ using (hbounds τ hτ).1
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with τ hτ using (hbounds τ hτ).2

/-- Asymptotic exponential scaling of $P_{11}$: for every $t \ge 0$,
$P_{11}(t + \tau) / P_{11}(\tau) \to \beta^t$ as $\tau \to +\infty$. -/
theorem tendsto_mbpTransitionProb_one_one_add {a : ℕ → ℝ} (ha : HasFiniteBranchingMean a)
    {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun τ : ℝ ↦ mbpTransitionProb a 1 1 (t + τ) / mbpTransitionProb a 1 1 τ)
      atTop (𝓝 (mbpDecayBase a ^ t)) := by
  have ha0 : a 0 ≠ 0 := ha.isMarkovBranchingRates.a_zero_pos.ne'
  refine (infinitesimalPGF_mbpPGF_add_div_le_and_tendsto ha ht).2.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with τ hτ
  rw [mbpTransitionProb_one_one_eq ha (add_nonneg ht hτ), mbpTransitionProb_one_one_eq ha hτ,
    div_div_div_cancel_right₀ ha0]

private lemma continuousOn_mbpRatioIntegrand {a : ℕ → ℝ} (ha : HasFiniteBranchingMean a) :
    ContinuousOn (fun u : ℝ ↦ a 0 / mbpInfinitesimalPGF a u *
      mbpDecayBase a ^ mbpIntegralTransform a u) (Ico 0 (mbpExtinctionProb a)) := by
  have har := ha.isMarkovBranchingRates
  have hcont_M : ContinuousOn (mbpIntegralTransform a) (Ico 0 (mbpExtinctionProb a)) :=
    fun u hu ↦ (hasDerivAt_and_mbpPGF_mbpIntegralTransform ha hu.1
      hu.2).2.1.continuousAt.continuousWithinAt
  have hcont_f : ContinuousOn (mbpInfinitesimalPGF a) (Ico 0 (mbpExtinctionProb a)) :=
    (continuousOn_mbpInfinitesimalPGF har).mono fun u hu ↦
      ⟨by linarith [hu.1], (hu.2.trans_le (mbpExtinctionProb_le_one har)).le⟩
  exact (continuousOn_const.div hcont_f fun u hu ↦
    (mbpInfinitesimalPGF_pos_of_lt_mbpExtinctionProb har hu.1 hu.2).ne').mul
    (continuousOn_const.rpow hcont_M fun _ _ ↦ Or.inl (mbpDecayBase_pos a).ne')

private lemma continuousOn_mbpPGF_space {a : ℕ → ℝ} (ha : IsMarkovBranchingRates a)
    (t : ℝ) {s : ℝ} (hs1 : s ≤ 1) : ContinuousOn (mbpPGF a t) (Icc 0 s) := by
  have : IsFiniteMeasure (mbpSingleMeasure a t) := isFiniteMeasure_mbpSingleMeasure ha t
  exact ((ProbabilityTheory.continuousOn_pgf_Icc (mbpSingleMeasure a t)).mono
    (Icc_subset_Icc (by norm_num) hs1)).congr fun u _ ↦ mbpPGF_def a t u

private lemma mbpRatioPGFTime_one_le_and_tendsto_integral {a : ℕ → ℝ}
    (ha : HasFiniteBranchingMean a) {s : ℝ} (hs0 : 0 ≤ s) (hsq : s < mbpExtinctionProb a) :
    (∀ t > 0, mbpRatioPGFTime a 1 t s ≤ ∫ u in (0 : ℝ)..s,
        a 0 / mbpInfinitesimalPGF a u * mbpDecayBase a ^ mbpIntegralTransform a u) ∧
      Tendsto (fun t : ℝ ↦ mbpRatioPGFTime a 1 t s) atTop
        (𝓝 (∫ u in (0 : ℝ)..s,
          a 0 / mbpInfinitesimalPGF a u * mbpDecayBase a ^ mbpIntegralTransform a u)) := by
  have har := ha.isMarkovBranchingRates
  have hs1 : s < 1 := hsq.trans_le (mbpExtinctionProb_le_one har)
  let Ψ : ℝ → ℝ := fun u ↦
    a 0 / mbpInfinitesimalPGF a u * mbpDecayBase a ^ mbpIntegralTransform a u
  have hcont_Ψ : ContinuousOn Ψ (Icc 0 s) :=
    (continuousOn_mbpRatioIntegrand ha).mono fun u hu ↦ ⟨hu.1, hu.2.trans_lt hsq⟩
  let Φ : ℝ → ℝ → ℝ := fun t u ↦
    a 0 / mbpInfinitesimalPGF a u *
      (mbpInfinitesimalPGF a (mbpPGF a t u) / mbpInfinitesimalPGF a (mbpPGF a t 0))
  have hcont_f_Icc : ContinuousOn (mbpInfinitesimalPGF a) (Icc 0 s) :=
    (continuousOn_mbpInfinitesimalPGF har).mono
      fun u hu ↦ ⟨by linarith [hu.1], (hu.2.trans_lt hs1).le⟩
  have hcont_Φ : ∀ t ≥ 0, ContinuousOn (Φ t) (Icc 0 s) := fun t _ ↦
    (continuousOn_const.div hcont_f_Icc fun u hu ↦
      (mbpInfinitesimalPGF_pos_of_lt_mbpExtinctionProb har hu.1 (hu.2.trans_lt hsq)).ne').mul
      (((continuousOn_mbpInfinitesimalPGF har).comp (continuousOn_mbpPGF_space har t hs1.le)
        fun u hu ↦ ⟨by linarith [mbpPGF_nonneg har t ⟨hu.1, (hu.2.trans_lt hs1).le⟩],
          mbpPGF_le_one har t ⟨hu.1, (hu.2.trans_lt hs1).le⟩⟩).div_const _)
  have heq_int : ∀ t > 0, mbpRatioPGFTime a 1 t s = ∫ u in (0 : ℝ)..s, Φ t u := fun t ht ↦ by
    let G : ℝ → ℝ := fun u ↦
      a 0 * (mbpPGF a t u - mbpPGF a t 0) / mbpInfinitesimalPGF a (mbpPGF a t 0)
    have hcont_G : ContinuousOn G (Icc 0 s) :=
      (continuousOn_const.mul ((continuousOn_mbpPGF_space har t hs1.le).sub
        continuousOn_const)).div_const _
    have hderiv_G : ∀ u ∈ Ioo (0 : ℝ) s, HasDerivAt G (Φ t u) u := fun u hu ↦ by
      have hdF := hasDerivAt_mbpPGF_right ha ht.le hu.1.le (hu.2.trans hs1) (hu.2.trans hsq).ne
      exact (((hdF.sub_const (mbpPGF a t 0)).const_mul (a 0)).div_const _).congr_deriv
        (by dsimp [Φ]; ring)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs0 hcont_G hderiv_G
      ((hcont_Φ t ht.le).intervalIntegrable_of_Icc hs0)
    have hG0 : G 0 = 0 := by simp [G]
    rw [hftc, hG0, sub_zero, (mbpRatioPGFTime_one_eq ha ht hs0 hs1).2]
  have hΦ_le : ∀ t ≥ 0, ∀ u ∈ Icc (0 : ℝ) s, 0 ≤ Φ t u ∧ Φ t u ≤ Ψ u := fun t ht u hu ↦ by
    obtain ⟨hτ_nn, _, hF_τ⟩ :=
      hasDerivAt_and_mbpPGF_mbpIntegralTransform ha hu.1 (hu.2.trans_lt hsq)
    have hfu_pos : 0 < mbpInfinitesimalPGF a u :=
      mbpInfinitesimalPGF_pos_of_lt_mbpExtinctionProb har hu.1 (hu.2.trans_lt hsq)
    have hf0_pos : 0 < mbpInfinitesimalPGF a (mbpPGF a t 0) :=
      mbpInfinitesimalPGF_pos_of_lt_mbpExtinctionProb har
        (mbpPGF_nonneg har t ⟨le_rfl, zero_le_one⟩)
        (mbpPGF_lt_extinctionProb ha ht le_rfl (mbpExtinctionProb_pos har))
    have hf_tu_nn : 0 ≤ mbpInfinitesimalPGF a (mbpPGF a t u) :=
      (mbpInfinitesimalPGF_pos_of_lt_mbpExtinctionProb har
        (mbpPGF_nonneg har t ⟨hu.1, (hu.2.trans_lt hs1).le⟩)
        (mbpPGF_lt_extinctionProb ha ht hu.1 (hu.2.trans_lt hsq))).le
    refine ⟨mul_nonneg (div_nonneg har.a_zero_pos.le hfu_pos.le)
      (div_nonneg hf_tu_nn hf0_pos.le), ?_⟩
    dsimp only [Φ, Ψ]
    rw [show mbpPGF a t u = mbpPGF a (mbpIntegralTransform a u + t) 0 by
      rw [add_comm, mbpPGF_add ha ht hτ_nn (by norm_num), hF_τ]]
    exact mul_le_mul_of_nonneg_left
      ((infinitesimalPGF_mbpPGF_add_div_le_and_tendsto ha hτ_nn).1 t ht)
      (div_nonneg har.a_zero_pos.le hfu_pos.le)
  refine ⟨fun t ht ↦ ?_, ?_⟩
  · rw [heq_int t ht]
    exact intervalIntegral.integral_mono_on hs0
      ((hcont_Φ t ht.le).intervalIntegrable_of_Icc hs0)
      (hcont_Ψ.intervalIntegrable_of_Icc hs0) fun u hu ↦ (hΦ_le t ht.le u hu).2
  · have htend_int : Tendsto (fun t : ℝ ↦ ∫ u in (0 : ℝ)..s, Φ t u) atTop
        (𝓝 (∫ u in (0 : ℝ)..s, Ψ u)) := by
      refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence Ψ ?_ ?_
        (hcont_Ψ.intervalIntegrable_of_Icc hs0) ?_
      · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
        exact ((hcont_Φ t ht).mono (by rw [uIoc_of_le hs0]; exact Ioc_subset_Icc_self)
          ).aestronglyMeasurable measurableSet_uIoc
      · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
        refine ae_of_all _ fun u hu ↦ ?_
        rw [uIoc_of_le hs0] at hu
        have hb := hΦ_le t ht u ⟨hu.1.le, hu.2⟩
        rw [Real.norm_of_nonneg hb.1]; exact hb.2
      · refine ae_of_all _ fun u hu ↦ ?_
        rw [uIoc_of_le hs0] at hu
        obtain ⟨hτ_nn, _, hF_τ⟩ :=
          hasDerivAt_and_mbpPGF_mbpIntegralTransform ha hu.1.le (hu.2.trans_lt hsq)
        refine (((infinitesimalPGF_mbpPGF_add_div_le_and_tendsto ha hτ_nn).2).const_mul
          (a 0 / mbpInfinitesimalPGF a u)).congr' ?_
        filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
        dsimp only [Φ]; rw [add_comm, mbpPGF_add ha ht hτ_nn (by norm_num), hF_τ]
    refine htend_int.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht using (heq_int t ht).symm

private lemma summable_mbpRatioPGFTime_one_terms {a : ℕ → ℝ} (ha : HasFiniteBranchingMean a)
    {t s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) :
    Summable (fun m : ℕ ↦
      (if m = 0 then 0 else mbpTransitionProb a 1 m t / mbpTransitionProb a 1 1 t) * s ^ m) := by
  have har := ha.isMarkovBranchingRates
  have : IsFiniteMeasure (mbpSingleMeasure a t) := isFiniteMeasure_mbpSingleMeasure har t
  have hsum_pgf : Summable (fun m : ℕ ↦ mbpTransitionProb a 1 m t * s ^ m) := by
    simpa [mbpTransitionProb_def, mbpTransitionMeasure_one_ancestor] using
      (TauCeti.Probability.hasSum_pgf (mbpSingleMeasure a t)
        (abs_le.mpr ⟨by linarith, hs1.le⟩)).summable
  refine Summable.of_nonneg_of_le (fun m ↦ ?_) (fun m ↦ ?_)
    (hsum_pgf.div_const (mbpTransitionProb a 1 1 t))
  · split_ifs
    · simp
    · exact mul_nonneg (div_nonneg (mbpTransitionProb_nonneg a 1 m t)
        (mbpTransitionProb_nonneg a 1 1 t)) (pow_nonneg hs0 m)
  · split_ifs with hm
    · subst hm; simp only [pow_zero, mul_one]
      exact div_nonneg (mbpTransitionProb_nonneg a 1 0 t) (mbpTransitionProb_nonneg a 1 1 t)
    · exact le_of_eq (div_mul_eq_mul_div _ _ _)

private lemma bddAbove_mbpTransitionProb_div_one_one {a : ℕ → ℝ} (ha : HasFiniteBranchingMean a)
    {j : ℕ} (hj : 1 ≤ j) :
    BddAbove ((fun t : ℝ ↦ mbpTransitionProb a 1 j t / mbpTransitionProb a 1 1 t) '' Ioi 0) := by
  have har := ha.isMarkovBranchingRates
  let s₀ : ℝ := mbpExtinctionProb a / 2
  have hs₀_pos : 0 < s₀ := half_pos (mbpExtinctionProb_pos har)
  have hs₀_ltq : s₀ < mbpExtinctionProb a := half_lt_self (mbpExtinctionProb_pos har)
  have hs₀_lt1 : s₀ < 1 := hs₀_ltq.trans_le (mbpExtinctionProb_le_one har)
  refine ⟨(∫ u in (0 : ℝ)..s₀, a 0 / mbpInfinitesimalPGF a u *
    mbpDecayBase a ^ mbpIntegralTransform a u) / s₀ ^ j, ?_⟩
  rintro _ ⟨t, ht : 0 < t, rfl⟩
  have hB := (mbpRatioPGFTime_one_le_and_tendsto_integral ha hs₀_pos.le hs₀_ltq).1 t ht
  have hj0 : j ≠ 0 := by omega
  have hle_j : (mbpTransitionProb a 1 j t / mbpTransitionProb a 1 1 t) * s₀ ^ j ≤
      mbpRatioPGFTime a 1 t s₀ := by
    rw [mbpRatioPGFTime_def]
    simpa [hj0] using (summable_mbpRatioPGFTime_one_terms ha hs₀_pos.le hs₀_lt1).le_tsum j
      fun m _ ↦ by
        split_ifs
        · simp
        · exact mul_nonneg (div_nonneg (mbpTransitionProb_nonneg a 1 m t)
            (mbpTransitionProb_nonneg a 1 1 t)) (pow_nonneg hs₀_pos.le m)
  exact (le_div_iff₀ (pow_pos hs₀_pos j)).mpr (hle_j.trans hB)

/-- Pointwise upper bound $P_{1j}(t) / P_{11}(t) \le \mu_j$ for all $j \ge 1$ and $t > 0$. -/
theorem mbpTransitionProb_div_one_one_le_mbpRatioLimit {a : ℕ → ℝ}
    (ha : HasFiniteBranchingMean a) {j : ℕ} (hj : 1 ≤ j) {t : ℝ} (ht : 0 < t) :
    mbpTransitionProb a 1 j t / mbpTransitionProb a 1 1 t ≤ mbpRatioLimit a j := by
  rw [mbpRatioLimit_of_ne_zero a (by omega)]
  exact le_csSup (bddAbove_mbpTransitionProb_div_one_one ha hj) ⟨t, ht, rfl⟩

/-- Normalization $\mu_1 = 1$ of the first monotone ratio limit. -/
theorem mbpRatioLimit_one {a : ℕ → ℝ} (ha : HasFiniteBranchingMean a) :
    mbpRatioLimit a 1 = 1 := by
  rw [mbpRatioLimit_of_ne_zero a one_ne_zero]
  have himg : ((fun t : ℝ ↦ mbpTransitionProb a 1 1 t / mbpTransitionProb a 1 1 t) '' Ioi 0) =
      {(1 : ℝ)} := by
    ext y
    simp only [mem_image, mem_Ioi, mem_singleton_iff]
    refine ⟨?_, fun hy ↦ ⟨1, zero_lt_one, by
      rw [hy, div_self (mbpTransitionProb_pos ha le_rfl 1 zero_lt_one).ne']⟩⟩
    rintro ⟨t, ht, rfl⟩
    exact div_self (mbpTransitionProb_pos ha le_rfl 1 ht).ne'
  rw [himg, csSup_singleton]

/-- Strict positivity $\mu_j > 0$ of the monotone ratio limit for all $j \ge 1$. -/
theorem mbpRatioLimit_pos {a : ℕ → ℝ} (ha : HasFiniteBranchingMean a) {j : ℕ} (hj : 1 ≤ j) :
    0 < mbpRatioLimit a j :=
  (div_pos (mbpTransitionProb_pos ha le_rfl j zero_lt_one)
    (mbpTransitionProb_pos ha le_rfl 1 zero_lt_one)).trans_le
    (mbpTransitionProb_div_one_one_le_mbpRatioLimit ha hj zero_lt_one)

/-- Nonnegativity $\mu_j \ge 0$ for all $j \in \mathbb{N}$. -/
theorem mbpRatioLimit_nonneg {a : ℕ → ℝ} (ha : HasFiniteBranchingMean a) (j : ℕ) :
    0 ≤ mbpRatioLimit a j := by
  rcases eq_or_ne j 0 with rfl | hj
  · simp
  · exact (mbpRatioLimit_pos ha (Nat.one_le_iff_ne_zero.mpr hj)).le

/-- Monotone ratio limit property: for every $j \ge 1$, $t \mapsto P_{1j}(t) / P_{11}(t)$ is
monotone non-decreasing on $(0, \infty)$ and converges as $t \to +\infty$ to
$\mu_j \in (0, \infty)$, with $\mu_1 = 1$. -/
theorem lemma3 {a : ℕ → ℝ} (ha : HasFiniteBranchingMean a) {j : ℕ} (hj : 1 ≤ j) :
    MonotoneOn (fun t : ℝ ↦ mbpTransitionProb a 1 j t / mbpTransitionProb a 1 1 t) (Ioi 0) ∧
      0 < mbpRatioLimit a j ∧
      mbpRatioLimit a 1 = 1 ∧
      Tendsto (fun t : ℝ ↦ mbpTransitionProb a 1 j t / mbpTransitionProb a 1 1 t)
        atTop (𝓝 (mbpRatioLimit a j)) := by
  have hmono := monotoneOn_mbpTransitionProb_div_one_one ha hj
  refine ⟨hmono, mbpRatioLimit_pos ha hj, mbpRatioLimit_one ha, ?_⟩
  let φ : ℝ → ℝ := fun t ↦ mbpTransitionProb a 1 j t / mbpTransitionProb a 1 1 t
  have hmax_pos : ∀ t : ℝ, 0 < max t 1 := fun t ↦ zero_lt_one.trans_le (le_max_right t 1)
  have hmono_c : Monotone (fun t : ℝ ↦ φ (max t 1)) := fun t₁ t₂ h₁₂ ↦
    hmono (hmax_pos t₁) (hmax_pos t₂) (max_le_max_right 1 h₁₂)
  have hbdd_c : BddAbove (range fun t : ℝ ↦ φ (max t 1)) := by
    obtain ⟨B, hB⟩ := bddAbove_mbpTransitionProb_div_one_one ha hj
    exact ⟨B, by rintro _ ⟨t, rfl⟩; exact hB ⟨max t 1, hmax_pos t, rfl⟩⟩
  have hsup_eq : (⨆ t : ℝ, φ (max t 1)) = mbpRatioLimit a j := by
    refine le_antisymm (ciSup_le fun t ↦
      mbpTransitionProb_div_one_one_le_mbpRatioLimit ha hj (hmax_pos t)) ?_
    rw [mbpRatioLimit_of_ne_zero a (by omega)]
    refine csSup_le ⟨φ 1, ⟨1, zero_lt_one, rfl⟩⟩ ?_
    rintro _ ⟨t, ht : 0 < t, rfl⟩
    exact (hmono ht (hmax_pos t) (le_max_left t 1)).trans (le_ciSup hbdd_c t)
  rw [← hsup_eq]
  refine (tendsto_atTop_ciSup hmono_c hbdd_c).congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht using by rw [max_eq_left ht]

private lemma exists_bdd_mbpRatioPGFTime_one {a : ℕ → ℝ} (ha : HasFiniteBranchingMean a)
    {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) :
    ∃ B : ℝ, ∀ t > 0, mbpRatioPGFTime a 1 t s ≤ B := by
  have har := ha.isMarkovBranchingRates
  let q := mbpExtinctionProb a
  rcases lt_or_ge s q with hsq | hqs
  · exact ⟨_, (mbpRatioPGFTime_one_le_and_tendsto_integral ha hs0 hsq).1⟩
  · have hq0 : 0 < q := mbpExtinctionProb_pos har
    have hq_lt1 : q < 1 := hqs.trans_lt hs1
    let s₁ : ℝ := (s + 1) / 2
    have hs_le_s₁ : s ≤ s₁ := by dsimp [s₁]; linarith
    have hq_lt_s₁ : q < s₁ := hqs.trans_lt (by dsimp [s₁]; linarith)
    have hs₁_lt1 : s₁ < 1 := by dsimp [s₁]; linarith
    have hs₁_nn : 0 ≤ s₁ := hs0.trans hs_le_s₁
    let r₀ : ℝ := -mbpInfinitesimalPGFDeriv a q
    have hr₀_pos : 0 < r₀ := neg_pos.mpr
      ((mbpInfinitesimalPGFDeriv_mbpExtinctionProb_lt_zero_iff ha).mpr
        ((mbpExtinctionProb_lt_one_iff ha).mp hq_lt1).ne')
    let c : ℝ := -mbpInfinitesimalPGF a s₁ / (s₁ - q)
    have hfs₁_neg : mbpInfinitesimalPGF a s₁ < 0 :=
      mbpInfinitesimalPGF_neg_of_gt_mbpExtinctionProb har hq_lt_s₁ hs₁_lt1
    have hc_pos : 0 < c := div_pos (neg_pos.mpr hfs₁_neg) (sub_pos.mpr hq_lt_s₁)
    have hsec_q : ∀ x ∈ Icc q s₁, c * (x - q) ≤ -mbpInfinitesimalPGF a x := fun x hx ↦ by
      let θ : ℝ := (x - q) / (s₁ - q)
      have hθ0 : 0 ≤ θ := div_nonneg (sub_nonneg.mpr hx.1) (sub_pos.mpr hq_lt_s₁).le
      have h1mθ : 0 ≤ 1 - θ := by
        have heq : 1 - θ = (s₁ - x) / (s₁ - q) := by
          dsimp [θ]; field_simp [(sub_pos.mpr hq_lt_s₁).ne']; ring
        rw [heq]; exact div_nonneg (sub_nonneg.mpr hx.2) (sub_pos.mpr hq_lt_s₁).le
      have hcomb : (1 - θ) • q + θ • s₁ = x := by
        rw [smul_eq_mul, smul_eq_mul]; dsimp [θ]
        field_simp [(sub_pos.mpr hq_lt_s₁).ne']; ring
      have hconv := (strictConvexOn_mbpInfinitesimalPGF har).convexOn.2
        ⟨hq0.le, hq_lt1.le⟩ ⟨hs₁_nn, hs₁_lt1.le⟩ h1mθ hθ0 (sub_add_cancel 1 θ)
      rw [hcomb, mbpInfinitesimalPGF_mbpExtinctionProb har, smul_zero, zero_add,
        smul_eq_mul] at hconv
      have heq_c : -θ * mbpInfinitesimalPGF a s₁ = c * (x - q) := by dsimp [θ, c]; ring
      linarith
    let M₂ : ℝ := mbpInfinitesimalPGFDeriv2 a s₁
    have hlip_f' : ∀ x ∈ Icc 0 s₁, ∀ y ∈ Icc 0 s₁, x ≤ y →
        mbpInfinitesimalPGFDeriv a y - mbpInfinitesimalPGFDeriv a x ≤ M₂ * (y - x) := by
      intro x hx y hy hxy
      have hbd2 : ∀ z ∈ Icc 0 s₁, ‖mbpInfinitesimalPGFDeriv2 a z‖ ≤ M₂ := fun z hz ↦ by
        have hsum_z := summable_mbpInfinitesimalPGFDeriv2_of_abs_lt_one har
          (abs_lt.mpr ⟨by linarith [hz.1], hz.2.trans_lt hs₁_lt1⟩)
        have hsum_s₁ := summable_mbpInfinitesimalPGFDeriv2_of_abs_lt_one har
          (abs_lt.mpr ⟨by linarith, hs₁_lt1⟩)
        have hterm_nn : ∀ (w : ℝ), 0 ≤ w → ∀ j : ℕ,
            0 ≤ (j : ℝ) * ((j : ℝ) - 1) * a j * w ^ (j - 2) := fun w hw j ↦ by
          rcases j with _ | _ | k
          · simp
          · simp
          · have : (1 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ k + 2)
            exact mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (by linarith))
              (har.nonneg_of_ne_one (by omega))) (pow_nonneg hw _)
        have hnn_z : 0 ≤ mbpInfinitesimalPGFDeriv2 a z := by
          rw [mbpInfinitesimalPGFDeriv2_apply]; exact tsum_nonneg (hterm_nn z hz.1)
        rw [Real.norm_of_nonneg hnn_z]
        dsimp only [M₂]
        rw [mbpInfinitesimalPGFDeriv2_apply, mbpInfinitesimalPGFDeriv2_apply]
        refine hsum_z.tsum_le_tsum (fun j ↦ ?_) hsum_s₁
        rcases j with _ | _ | k
        · simp
        · simp
        · have : (1 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ k + 2)
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hz.1 hz.2 _)
            (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (by linarith))
              (har.nonneg_of_ne_one (by omega)))
      have hdiff_on : ∀ z ∈ Icc (0 : ℝ) s₁,
          HasDerivWithinAt (mbpInfinitesimalPGFDeriv a) (mbpInfinitesimalPGFDeriv2 a z)
            (Icc 0 s₁) z := fun z hz ↦
        (hasDerivAt_mbpInfinitesimalPGFDeriv har
          (abs_lt.mpr ⟨by linarith [hz.1], hz.2.trans_lt hs₁_lt1⟩)).hasDerivWithinAt
      have hmvt := (convex_Icc (0 : ℝ) s₁).norm_image_sub_le_of_norm_hasDerivWithin_le
        hdiff_on hbd2 hx hy
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hxy)] at hmvt
      exact (le_abs_self _).trans hmvt
    have hM₂_nn : 0 ≤ M₂ := by
      have h := hlip_f' 0 ⟨le_rfl, hs₁_nn⟩ s₁ ⟨hs₁_nn, le_rfl⟩ hs₁_nn
      have hgt := (strictMonoOn_mbpInfinitesimalPGFDeriv har ⟨le_rfl, zero_lt_one⟩
        ⟨hs₁_nn, hs₁_lt1⟩ (hq0.trans hq_lt_s₁)).le
      nlinarith [hq0.trans hq_lt_s₁]
    have hupp_s₁ : ∀ t ≥ 0, -mbpInfinitesimalPGF a (mbpPGF a t s₁) ≤
        (-mbpInfinitesimalPGF a s₁) *
          Real.exp (mbpInfinitesimalPGFDeriv a q * t + (M₂ / c) * (s₁ - q)) := by
      let g₁ : ℝ → ℝ := fun v ↦
        Real.log (-mbpInfinitesimalPGF a (mbpPGF a v s₁)) -
          mbpInfinitesimalPGFDeriv a q * v + (M₂ / c) * mbpPGF a v s₁
      have hF_mem : ∀ v ≥ 0, mbpPGF a v s₁ ∈ Ioo q 1 ∧ mbpPGF a v s₁ ≤ s₁ := fun v hv ↦
        ⟨⟨extinctionProb_lt_mbpPGF ha hv hq_lt_s₁ hs₁_lt1,
          mbpPGF_lt_one_of_lt_one ha hv hs₁_nn hs₁_lt1⟩, by
          simpa [mbpPGF_zero_time] using
            antitoneOn_mbpPGF_time_of_ge_extinctionProb ha hq_lt_s₁.le hs₁_lt1
              (le_rfl : (0 : ℝ) ∈ Ici 0) hv hv⟩
      have hd₁ : ∀ v ∈ Ici (0 : ℝ), HasDerivWithinAt g₁
          (mbpInfinitesimalPGFDeriv a (mbpPGF a v s₁) - mbpInfinitesimalPGFDeriv a q +
            (M₂ / c) * mbpInfinitesimalPGF a (mbpPGF a v s₁)) (Ici 0) v := fun v hv ↦ by
        have hm := hF_mem v hv
        have hf_neg : mbpInfinitesimalPGF a (mbpPGF a v s₁) < 0 :=
          mbpInfinitesimalPGF_neg_of_gt_mbpExtinctionProb har hm.1.1 hm.1.2
        have hdF := hasDerivWithinAt_mbpPGF_Ici har hv ⟨by linarith, hs₁_lt1.le⟩
        have hdf := hasDerivAt_mbpInfinitesimalPGF har
          (abs_lt.mpr ⟨by linarith [hq0, hm.1.1], hm.1.2⟩)
        have hcomp : HasDerivWithinAt (fun u : ℝ ↦ -mbpInfinitesimalPGF a (mbpPGF a u s₁))
            (-(mbpInfinitesimalPGFDeriv a (mbpPGF a v s₁) *
              mbpInfinitesimalPGF a (mbpPGF a v s₁))) (Ici 0) v :=
          (HasDerivAt.comp_hasDerivWithinAt (h₂ := mbpInfinitesimalPGF a) v hdf hdF).neg
        have hd_log := (hcomp.log (neg_pos.mpr hf_neg).ne').congr_deriv
          (by field_simp [hf_neg.ne])
        have hd_lin : HasDerivWithinAt (fun u : ℝ ↦ mbpInfinitesimalPGFDeriv a q * u)
            (mbpInfinitesimalPGFDeriv a q) (Ici 0) v := by
          simpa using ((hasDerivAt_id' v).const_mul (mbpInfinitesimalPGFDeriv a q)).hasDerivWithinAt
        exact ((hd_log.sub hd_lin).add (hdF.const_mul (M₂ / c))).congr_deriv (by ring)
      have hanti := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
        (fun v hv ↦ (hd₁ v hv).continuousWithinAt)
        (fun v hv ↦ (hd₁ v (interior_subset hv)).mono interior_subset) fun v hv ↦ by
          have hm := hF_mem v (interior_subset hv)
          have hl := hlip_f' q ⟨hq0.le, hq_lt_s₁.le⟩ (mbpPGF a v s₁)
            ⟨hq0.le.trans hm.1.1.le, hm.2⟩ hm.1.1.le
          have hs_q := hsec_q (mbpPGF a v s₁) ⟨hm.1.1.le, hm.2⟩
          have h1 : M₂ * (mbpPGF a v s₁ - q) ≤
              -(M₂ / c) * mbpInfinitesimalPGF a (mbpPGF a v s₁) := by
            rw [show -(M₂ / c) * mbpInfinitesimalPGF a (mbpPGF a v s₁) =
              M₂ * (-mbpInfinitesimalPGF a (mbpPGF a v s₁) / c) by ring]
            exact mul_le_mul_of_nonneg_left ((le_div_iff₀ hc_pos).mpr (by linarith)) hM₂_nn
          linarith
      intro t ht
      have hle := hanti (le_rfl : (0 : ℝ) ∈ Ici 0) ht ht
      simp only [g₁, mbpPGF_zero_time, mul_zero, sub_zero] at hle
      have hm := hF_mem t ht
      have hlog_le : Real.log (-mbpInfinitesimalPGF a (mbpPGF a t s₁)) ≤
          Real.log (-mbpInfinitesimalPGF a s₁) +
            (mbpInfinitesimalPGFDeriv a q * t + (M₂ / c) * (s₁ - q)) := by
        have hmc : (M₂ / c) * q ≤ (M₂ / c) * mbpPGF a t s₁ :=
          mul_le_mul_of_nonneg_left hm.1.1.le (div_nonneg hM₂_nn hc_pos.le)
        linarith
      have hexp_le := Real.exp_le_exp.mpr hlog_le
      rw [Real.exp_add, Real.exp_log (neg_pos.mpr (mbpInfinitesimalPGF_neg_of_gt_mbpExtinctionProb
        har hm.1.1 hm.1.2)), Real.exp_log (neg_pos.mpr hfs₁_neg)] at hexp_le
      exact hexp_le
    have hlow_0 : ∀ t ≥ 0, a 0 * Real.exp (mbpInfinitesimalPGFDeriv a q * t - (M₂ / r₀) * q) ≤
        mbpInfinitesimalPGF a (mbpPGF a t 0) := by
      let g₀ : ℝ → ℝ := fun v ↦
        Real.log (mbpInfinitesimalPGF a (mbpPGF a v 0)) -
          mbpInfinitesimalPGFDeriv a q * v + (M₂ / r₀) * mbpPGF a v 0
      have hF0_mem : ∀ v ≥ 0, mbpPGF a v 0 ∈ Ico 0 q := fun v hv ↦
        ⟨mbpPGF_nonneg har v ⟨le_rfl, zero_le_one⟩, mbpPGF_lt_extinctionProb ha hv le_rfl hq0⟩
      have hd₀ : ∀ v ∈ Ici (0 : ℝ), HasDerivWithinAt g₀
          (mbpInfinitesimalPGFDeriv a (mbpPGF a v 0) - mbpInfinitesimalPGFDeriv a q +
            (M₂ / r₀) * mbpInfinitesimalPGF a (mbpPGF a v 0)) (Ici 0) v := fun v hv ↦ by
        have hm := hF0_mem v hv
        have hf_pos : 0 < mbpInfinitesimalPGF a (mbpPGF a v 0) :=
          mbpInfinitesimalPGF_pos_of_lt_mbpExtinctionProb har hm.1 hm.2
        have hdF := hasDerivWithinAt_mbpPGF_Ici har hv (s := 0) (by norm_num)
        have hdf := hasDerivAt_mbpInfinitesimalPGF har
          (abs_lt.mpr ⟨by linarith [hm.1], hm.2.trans hq_lt1⟩)
        have hcomp : HasDerivWithinAt (fun u : ℝ ↦ mbpInfinitesimalPGF a (mbpPGF a u 0))
            (mbpInfinitesimalPGFDeriv a (mbpPGF a v 0) *
              mbpInfinitesimalPGF a (mbpPGF a v 0)) (Ici 0) v :=
          HasDerivAt.comp_hasDerivWithinAt (h₂ := mbpInfinitesimalPGF a) v hdf hdF
        have hd_log := (hcomp.log hf_pos.ne').congr_deriv (by field_simp [hf_pos.ne'])
        have hd_lin : HasDerivWithinAt (fun u : ℝ ↦ mbpInfinitesimalPGFDeriv a q * u)
            (mbpInfinitesimalPGFDeriv a q) (Ici 0) v := by
          simpa using ((hasDerivAt_id' v).const_mul (mbpInfinitesimalPGFDeriv a q)).hasDerivWithinAt
        exact ((hd_log.sub hd_lin).add (hdF.const_mul (M₂ / r₀))).congr_deriv (by ring)
      have hmono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
        (fun v hv ↦ (hd₀ v hv).continuousWithinAt)
        (fun v hv ↦ (hd₀ v (interior_subset hv)).mono interior_subset) fun v hv ↦ by
          have hm := hF0_mem v (interior_subset hv)
          have hl := hlip_f' (mbpPGF a v 0) ⟨hm.1, hm.2.le.trans hq_lt_s₁.le⟩ q
            ⟨hq0.le, hq_lt_s₁.le⟩ hm.2.le
          have hlow := neg_mbpInfinitesimalPGFDeriv_mul_sub_le_mbpInfinitesimalPGF ha
            ⟨hm.1, hm.2.le⟩
          have h1 : M₂ * (q - mbpPGF a v 0) ≤
              (M₂ / r₀) * mbpInfinitesimalPGF a (mbpPGF a v 0) := by
            rw [show (M₂ / r₀) * mbpInfinitesimalPGF a (mbpPGF a v 0) =
              M₂ * (mbpInfinitesimalPGF a (mbpPGF a v 0) / r₀) by ring]
            exact mul_le_mul_of_nonneg_left ((le_div_iff₀ hr₀_pos).mpr (by dsimp [r₀]; linarith))
              hM₂_nn
          linarith
      intro t ht
      have hle := hmono (le_rfl : (0 : ℝ) ∈ Ici 0) ht ht
      simp only [g₀, mbpPGF_zero_time, mbpInfinitesimalPGF_zero, mul_zero, sub_zero,
        add_zero] at hle
      have hm := hF0_mem t ht
      have hlog_ge : Real.log (a 0) + (mbpInfinitesimalPGFDeriv a q * t - (M₂ / r₀) * q) ≤
          Real.log (mbpInfinitesimalPGF a (mbpPGF a t 0)) := by
        have hmr : (M₂ / r₀) * mbpPGF a t 0 ≤ (M₂ / r₀) * q :=
          mul_le_mul_of_nonneg_left hm.2.le (div_nonneg hM₂_nn hr₀_pos.le)
        linarith
      have hexp_ge := Real.exp_le_exp.mpr hlog_ge
      rw [Real.exp_add, Real.exp_log har.a_zero_pos,
        Real.exp_log (mbpInfinitesimalPGF_pos_of_lt_mbpExtinctionProb har hm.1 hm.2)] at hexp_ge
      exact hexp_ge
    refine ⟨a 0 / r₀ + (s₁ - q) * Real.exp ((M₂ / c) * (s₁ - q) + (M₂ / r₀) * q), fun t ht ↦ ?_⟩
    have hf0_pos : 0 < mbpInfinitesimalPGF a (mbpPGF a t 0) :=
      mbpInfinitesimalPGF_pos_of_lt_mbpExtinctionProb har
        (mbpPGF_nonneg har t ⟨le_rfl, zero_le_one⟩) (mbpPGF_lt_extinctionProb ha ht.le le_rfl hq0)
    have hmono_s : mbpRatioPGFTime a 1 t s ≤ mbpRatioPGFTime a 1 t s₁ := by
      rw [(mbpRatioPGFTime_one_eq ha ht hs0 hs1).2,
        (mbpRatioPGFTime_one_eq ha ht hs₁_nn hs₁_lt1).2]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (sub_le_sub_right (monotoneOn_mbpPGF har t ⟨hs0, hs1.le⟩ ⟨hs₁_nn, hs₁_lt1.le⟩ hs_le_s₁) _)
        har.a_zero_pos.le) hf0_pos.le
    refine hmono_s.trans ?_
    rw [(mbpRatioPGFTime_one_eq ha ht hs₁_nn hs₁_lt1).2,
      show a 0 * (mbpPGF a t s₁ - mbpPGF a t 0) / mbpInfinitesimalPGF a (mbpPGF a t 0) =
        a 0 * (q - mbpPGF a t 0) / mbpInfinitesimalPGF a (mbpPGF a t 0) +
          a 0 * (mbpPGF a t s₁ - q) / mbpInfinitesimalPGF a (mbpPGF a t 0) by ring]
    have hterm0 : a 0 * (q - mbpPGF a t 0) / mbpInfinitesimalPGF a (mbpPGF a t 0) ≤ a 0 / r₀ := by
      have hlow := neg_mbpInfinitesimalPGFDeriv_mul_sub_le_mbpInfinitesimalPGF ha
        ⟨mbpPGF_nonneg har t ⟨le_rfl, zero_le_one⟩,
          (mbpPGF_lt_extinctionProb ha ht.le le_rfl hq0).le⟩
      rw [div_le_div_iff₀ hf0_pos hr₀_pos]
      have : r₀ * (q - mbpPGF a t 0) ≤ mbpInfinitesimalPGF a (mbpPGF a t 0) := hlow
      nlinarith [har.a_zero_pos]
    have hF_t : mbpPGF a t s₁ ∈ Icc q s₁ :=
      ⟨(extinctionProb_lt_mbpPGF ha ht.le hq_lt_s₁ hs₁_lt1).le, by
        simpa [mbpPGF_zero_time] using
          antitoneOn_mbpPGF_time_of_ge_extinctionProb ha hq_lt_s₁.le hs₁_lt1
            (le_rfl : (0 : ℝ) ∈ Ici 0) ht.le ht.le⟩
    have hFs₁_le : mbpPGF a t s₁ - q ≤ (s₁ - q) *
        Real.exp (mbpInfinitesimalPGFDeriv a q * t + (M₂ / c) * (s₁ - q)) := by
      have h1 := (hsec_q _ hF_t).trans (hupp_s₁ t ht.le)
      have hc_mul : -mbpInfinitesimalPGF a s₁ = c * (s₁ - q) :=
        (div_mul_cancel₀ _ (sub_pos.mpr hq_lt_s₁).ne').symm
      rw [hc_mul, mul_assoc] at h1
      exact le_of_mul_le_mul_left h1 hc_pos
    have hterm1 : a 0 * (mbpPGF a t s₁ - q) / mbpInfinitesimalPGF a (mbpPGF a t 0) ≤
        (s₁ - q) * Real.exp ((M₂ / c) * (s₁ - q) + (M₂ / r₀) * q) := by
      have hden := hlow_0 t ht.le
      have hexp_eq : Real.exp (mbpInfinitesimalPGFDeriv a q * t + (M₂ / c) * (s₁ - q)) =
          Real.exp ((M₂ / c) * (s₁ - q) + (M₂ / r₀) * q) *
            Real.exp (mbpInfinitesimalPGFDeriv a q * t - (M₂ / r₀) * q) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [div_le_iff₀ hf0_pos]
      calc a 0 * (mbpPGF a t s₁ - q)
          ≤ a 0 * ((s₁ - q) * Real.exp (mbpInfinitesimalPGFDeriv a q * t +
              (M₂ / c) * (s₁ - q))) := mul_le_mul_of_nonneg_left hFs₁_le har.a_zero_pos.le
        _ = (s₁ - q) * Real.exp ((M₂ / c) * (s₁ - q) + (M₂ / r₀) * q) *
              (a 0 * Real.exp (mbpInfinitesimalPGFDeriv a q * t - (M₂ / r₀) * q)) := by
            rw [hexp_eq]; ring
        _ ≤ (s₁ - q) * Real.exp ((M₂ / c) * (s₁ - q) + (M₂ / r₀) * q) *
              mbpInfinitesimalPGF a (mbpPGF a t 0) :=
            mul_le_mul_of_nonneg_left hden
              (mul_nonneg (sub_nonneg.mpr hq_lt_s₁.le) (Real.exp_pos _).le)
    exact add_le_add hterm0 hterm1

/-- Convergence of the monotone ratio power series $\mathbf{M}(s) = \sum_{j = 1}^\infty \mu_j s^j$
for all $s \in [0, 1)$. -/
theorem summable_mbpRatioLimit_mul_pow {a : ℕ → ℝ} (ha : HasFiniteBranchingMean a) {s : ℝ}
    (hs0 : 0 ≤ s) (hs1 : s < 1) :
    Summable (fun j : ℕ ↦ mbpRatioLimit a j * s ^ j) := by
  obtain ⟨B, hB⟩ := exists_bdd_mbpRatioPGFTime_one ha hs0 hs1
  refine summable_of_sum_le (c := B)
    (fun j ↦ mul_nonneg (mbpRatioLimit_nonneg ha j) (pow_nonneg hs0 j)) fun F ↦ ?_
  have htend_F : Tendsto (fun t : ℝ ↦ ∑ j ∈ F,
      (if j = 0 then 0 else mbpTransitionProb a 1 j t / mbpTransitionProb a 1 1 t) * s ^ j)
      atTop (𝓝 (∑ j ∈ F, mbpRatioLimit a j * s ^ j)) := by
    refine tendsto_finsetSum F fun j _ ↦ ?_
    rcases eq_or_ne j 0 with rfl | hj
    · simp
    · simp only [hj, ↓reduceIte]
      exact (lemma3 ha (Nat.one_le_iff_ne_zero.mpr hj)).2.2.2.mul_const (s ^ j)
  refine le_of_tendsto htend_F ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  have hle := (summable_mbpRatioPGFTime_one_terms ha hs0 hs1).sum_le_tsum F fun m _ ↦ by
    split_ifs
    · simp
    · exact mul_nonneg (div_nonneg (mbpTransitionProb_nonneg a 1 m t)
        (mbpTransitionProb_nonneg a 1 1 t)) (pow_nonneg hs0 m)
  rw [← mbpRatioPGFTime_def] at hle
  exact hle.trans (hB t ht)

/-- Pointwise convergence $\mathbf{M}_1(t; s) \to \mathbf{M}(s)$ as $t \to +\infty$ for all
$s \in [0, 1)$. -/
theorem tendsto_mbpRatioPGFTime_one {a : ℕ → ℝ} (ha : HasFiniteBranchingMean a) {s : ℝ}
    (hs0 : 0 ≤ s) (hs1 : s < 1) :
    Tendsto (fun t : ℝ ↦ mbpRatioPGFTime a 1 t s) atTop (𝓝 (mbpRatioPGF a s)) := by
  simp_rw [mbpRatioPGFTime_def, mbpRatioPGF_def]
  refine tendsto_tsum_of_dominated_convergence (summable_mbpRatioLimit_mul_pow ha hs0 hs1)
    (fun j ↦ ?_) ?_
  · rcases eq_or_ne j 0 with rfl | hj
    · simp
    · simp only [hj, ↓reduceIte]
      exact (lemma3 ha (Nat.one_le_iff_ne_zero.mpr hj)).2.2.2.mul_const (s ^ j)
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht j
    rcases eq_or_ne j 0 with rfl | hj
    · simp
    · simp only [hj, ↓reduceIte]
      rw [Real.norm_of_nonneg (mul_nonneg (div_nonneg (mbpTransitionProb_nonneg a 1 j t)
        (mbpTransitionProb_nonneg a 1 1 t)) (pow_nonneg hs0 j))]
      exact mul_le_mul_of_nonneg_right
        (mbpTransitionProb_div_one_one_le_mbpRatioLimit ha (Nat.one_le_iff_ne_zero.mpr hj) ht)
        (pow_nonneg hs0 j)

/-- Integral representation of $\mathbf{M}(s)$ on $[0, q)$: for $0 \le s < q$,
$\mathbf{M}(s) = \int_0^s \frac{a_0}{f(u)} \beta^{\mathcal{M}(u)}\,du$. -/
theorem mbpRatioPGF_eq_integral {a : ℕ → ℝ} (ha : HasFiniteBranchingMean a) {s : ℝ}
    (hs0 : 0 ≤ s) (hsq : s < mbpExtinctionProb a) :
    mbpRatioPGF a s = ∫ u in (0 : ℝ)..s,
      a 0 / mbpInfinitesimalPGF a u * mbpDecayBase a ^ mbpIntegralTransform a u :=
  tendsto_nhds_unique
    (tendsto_mbpRatioPGFTime_one ha hs0
      (hsq.trans_le (mbpExtinctionProb_le_one ha.isMarkovBranchingRates)))
    (mbpRatioPGFTime_one_le_and_tendsto_integral ha hs0 hsq).2

private lemma hasDerivAt_tsum_pow_of_nonneg {b : ℕ → ℝ} {R : ℝ} (hR : 0 < R)
    (hb : ∀ j, 0 ≤ b j) (hsum : ∀ r ∈ Ico (0 : ℝ) R, Summable (fun j : ℕ ↦ b j * r ^ j))
    {s : ℝ} (hs : |s| < R) :
    Summable (fun j : ℕ ↦ (j : ℝ) * b j * s ^ (j - 1)) ∧
      HasDerivAt (fun z : ℝ ↦ ∑' j : ℕ, b j * z ^ j)
        (∑' j : ℕ, (j : ℝ) * b j * s ^ (j - 1)) s := by
  set r₁ : ℝ := (|s| + R) / 2
  set r₂ : ℝ := (r₁ + R) / 2
  have hr₁_pos : 0 < r₁ := by positivity
  have hr₁_lt_r₂ : r₁ < r₂ := by dsimp [r₂, r₁]; linarith
  have hr₂_pos : 0 < r₂ := hr₁_pos.trans hr₁_lt_r₂
  have hr₂_lt_R : r₂ < R := by dsimp [r₂, r₁]; linarith
  have hs_mem : s ∈ Ioo (-r₁) r₁ := abs_lt.mp (by dsimp [r₁]; linarith)
  have hsum_r₂ := hsum r₂ ⟨hr₂_pos.le, hr₂_lt_R⟩
  let C : ℝ := ∑' k : ℕ, b k * r₂ ^ k
  have hC_nn : 0 ≤ C := tsum_nonneg fun k ↦ mul_nonneg (hb k) (pow_nonneg hr₂_pos.le k)
  have hnorm_ratio : ‖r₁ / r₂‖ < 1 := by
    rw [Real.norm_of_nonneg (div_nonneg hr₁_pos.le hr₂_pos.le)]
    exact (div_lt_one hr₂_pos).mpr hr₁_lt_r₂
  have hu := (summable_pow_mul_geometric_of_norm_lt_one 1 hnorm_ratio).mul_left (C * r₁⁻¹)
  have hbd : ∀ (j : ℕ) (y : ℝ), |y| ≤ r₁ →
      ‖(j : ℝ) * b j * y ^ (j - 1)‖ ≤ (C * r₁⁻¹) * ((j : ℝ) ^ 1 * (r₁ / r₂) ^ j) := by
    intro j y hy
    rcases j with _ | m
    · simp
    · have hbj' : b (m + 1) ≤ C / r₂ ^ (m + 1) :=
        (le_div_iff₀ (pow_pos hr₂_pos (m + 1))).mpr
          (hsum_r₂.le_tsum (m + 1) fun k _ ↦ mul_nonneg (hb k) (pow_nonneg hr₂_pos.le k))
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _),
        abs_of_nonneg (hb (m + 1)), abs_pow, Nat.add_sub_cancel, pow_one]
      have hpow : |y| ^ m ≤ r₁⁻¹ * r₁ ^ (m + 1) := by
        rw [pow_succ', ← mul_assoc, inv_mul_cancel₀ hr₁_pos.ne', one_mul]
        exact pow_le_pow_left₀ (abs_nonneg y) hy m
      calc ((m + 1 : ℕ) : ℝ) * b (m + 1) * |y| ^ m
          ≤ ((m + 1 : ℕ) : ℝ) * (C / r₂ ^ (m + 1)) * (r₁⁻¹ * r₁ ^ (m + 1)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hbj' (Nat.cast_nonneg _)) hpow
              (pow_nonneg (abs_nonneg y) m)
              (mul_nonneg (Nat.cast_nonneg _) (div_nonneg hC_nn (pow_pos hr₂_pos _).le))
        _ = (C * r₁⁻¹) * (((m + 1 : ℕ) : ℝ) * (r₁ / r₂) ^ (m + 1)) := by
            clear_value r₁ r₂
            rw [div_pow, div_eq_mul_inv, div_eq_mul_inv]; ring
  have hsum_s : Summable (fun j : ℕ ↦ b j * s ^ j) := by
    refine Summable.of_norm_bounded (hsum r₁ ⟨hr₁_pos.le, hr₁_lt_r₂.trans hr₂_lt_R⟩) fun j ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hb j), abs_pow]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (abs_nonneg s) (abs_lt.mpr hs_mem).le j) (hb j)
  exact ⟨Summable.of_norm_bounded hu fun j ↦ hbd j s (abs_lt.mpr hs_mem).le,
    hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioo isPreconnected_Ioo
      (fun j y _ ↦ ((hasDerivAt_pow j y).const_mul (b j)).congr_deriv (by ring))
      (fun j y hy ↦ hbd j y (abs_lt.mpr hy).le) hs_mem hsum_s hs_mem⟩

/-- Termwise derivative of $\mathbf{M}(s) = \sum_{j = 1}^\infty \mu_j s^j$ for $|s| < 1$. -/
theorem hasDerivAt_mbpRatioPGF_tsum {a : ℕ → ℝ} (ha : HasFiniteBranchingMean a) {s : ℝ}
    (hs : |s| < 1) :
    Summable (fun j : ℕ ↦ (j : ℝ) * mbpRatioLimit a j * s ^ (j - 1)) ∧
      HasDerivAt (mbpRatioPGF a)
        (∑' j : ℕ, (j : ℝ) * mbpRatioLimit a j * s ^ (j - 1)) s := by
  have hd := hasDerivAt_tsum_pow_of_nonneg zero_lt_one (mbpRatioLimit_nonneg ha)
    (fun r hr ↦ summable_mbpRatioLimit_mul_pow ha hr.1 hr.2) hs
  exact ⟨hd.1, hd.2.congr_of_eventuallyEq (Eventually.of_forall fun z ↦ mbpRatioPGF_def a z)⟩

/-- Derivative of $\mathbf{M}(s)$ on $[0, q)$: for $0 \le s < q$,
$\mathbf{M}'(s) = \frac{a_0}{f(s)} \beta^{\mathcal{M}(s)}$. -/
theorem hasDerivAt_mbpRatioPGF {a : ℕ → ℝ} (ha : HasFiniteBranchingMean a) {s : ℝ}
    (hs0 : 0 ≤ s) (hsq : s < mbpExtinctionProb a) :
    HasDerivAt (mbpRatioPGF a)
      (a 0 / mbpInfinitesimalPGF a s * mbpDecayBase a ^ mbpIntegralTransform a s) s := by
  have har := ha.isMarkovBranchingRates
  rcases eq_or_lt_of_le hs0 with rfl | hs_pos
  · have hd0 := (hasDerivAt_mbpRatioPGF_tsum ha (by norm_num : |(0 : ℝ)| < 1)).2
    have htsum0 : (∑' j : ℕ, (j : ℝ) * mbpRatioLimit a j * (0 : ℝ) ^ (j - 1)) = 1 := by
      rw [tsum_eq_single 1]
      · simp [mbpRatioLimit_one ha]
      · intro j hj1
        rcases eq_or_ne j 0 with rfl | hj0
        · simp
        · simp [zero_pow (by omega : j - 1 ≠ 0)]
    rw [htsum0] at hd0
    have hrhs0 : a 0 / mbpInfinitesimalPGF a 0 * mbpDecayBase a ^ mbpIntegralTransform a 0 = 1 := by
      rw [mbpInfinitesimalPGF_zero, div_self har.a_zero_pos.ne', mbpIntegralTransform_zero,
        Real.rpow_zero, mul_one]
    rwa [hrhs0]
  · have hcont_Ψ := continuousOn_mbpRatioIntegrand ha
    have hopen : Ioo (0 : ℝ) (mbpExtinctionProb a) ∈ 𝓝 s := isOpen_Ioo.mem_nhds ⟨hs_pos, hsq⟩
    have hd_int : HasDerivAt (fun w : ℝ ↦ ∫ u in (0 : ℝ)..w,
        a 0 / mbpInfinitesimalPGF a u * mbpDecayBase a ^ mbpIntegralTransform a u)
        (a 0 / mbpInfinitesimalPGF a s * mbpDecayBase a ^ mbpIntegralTransform a s) s :=
      intervalIntegral.integral_hasDerivAt_right
        ((hcont_Ψ.mono (by rw [uIcc_of_le hs0]; exact fun x hx ↦ ⟨hx.1, hx.2.trans_lt hsq⟩)
          ).intervalIntegrable)
        ((hcont_Ψ.mono Ioo_subset_Ico_self).stronglyMeasurableAtFilter isOpen_Ioo _ ⟨hs_pos, hsq⟩)
        ((hcont_Ψ.mono Ioo_subset_Ico_self).continuousAt hopen)
    refine hd_int.congr_of_eventuallyEq ?_
    filter_upwards [hopen] with w hw using mbpRatioPGF_eq_integral ha hw.1.le hw.2

end IntegralRepresentationAndLemma3

/-! ### 3. Multi-ancestor ratio limits -/

section MultiAncestorRatioLimits

private lemma pow_sub_pow_eq_mul_sum (x y : ℝ) : ∀ i : ℕ,
    x ^ i - y ^ i = (x - y) * ∑ r ∈ Finset.range i, x ^ r * y ^ (i - 1 - r)
  | 0 => by simp
  | i + 1 => by
    rw [Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one]
    have hcongr : ∑ r ∈ Finset.range i, x ^ r * y ^ (i - r) =
        y * ∑ r ∈ Finset.range i, x ^ r * y ^ (i - 1 - r) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      rw [Finset.mem_range] at hr
      rw [show i - r = (i - 1 - r) + 1 by omega, pow_succ]; ring
    rw [hcongr]
    have ih := pow_sub_pow_eq_mul_sum x y i
    calc x ^ (i + 1) - y ^ (i + 1)
        = y * (x ^ i - y ^ i) + (x - y) * x ^ i := by ring
      _ = y * ((x - y) * ∑ r ∈ Finset.range i, x ^ r * y ^ (i - 1 - r)) + (x - y) * x ^ i := by
          rw [ih]
      _ = (x - y) * (y * (∑ r ∈ Finset.range i, x ^ r * y ^ (i - 1 - r)) + x ^ i) := by ring

/-- Multi-ancestor ratio generating-function limit: for every $i \ge 1$ and $s \in [0, 1)$,
$\mathbf{M}_i(t; s) \to i q^{i - 1} \mathbf{M}(s)$ as $t \to +\infty$. -/
theorem tendsto_mbpRatioPGFTime {a : ℕ → ℝ} (ha : HasFiniteBranchingMean a) {i : ℕ}
    (hi : 1 ≤ i) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) :
    Tendsto (fun t : ℝ ↦ mbpRatioPGFTime a i t s) atTop
      (𝓝 ((i : ℝ) * mbpExtinctionProb a ^ (i - 1) * mbpRatioPGF a s)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hi)
  have hsum_lim : Tendsto (fun t : ℝ ↦
      ∑ r ∈ Finset.range (m + 1), (mbpPGF a t s) ^ r * (mbpPGF a t 0) ^ (m - r))
      atTop (𝓝 (((m + 1 : ℕ) : ℝ) * mbpExtinctionProb a ^ m)) := by
    have h1 := tendsto_finsetSum (Finset.range (m + 1)) fun r _ ↦
      ((tendsto_mbpPGF_atTop ha hs0 hs1).pow r).mul
        ((tendsto_mbpPGF_atTop ha le_rfl zero_lt_one).pow (m - r))
    have hlim_eq : (∑ r ∈ Finset.range (m + 1), mbpExtinctionProb a ^ r *
        mbpExtinctionProb a ^ (m - r)) = ((m + 1 : ℕ) : ℝ) * mbpExtinctionProb a ^ m := by
      have hcongr : ∑ r ∈ Finset.range (m + 1), mbpExtinctionProb a ^ r *
          mbpExtinctionProb a ^ (m - r) =
          ∑ _r ∈ Finset.range (m + 1), mbpExtinctionProb a ^ m :=
        Finset.sum_congr rfl fun r hr ↦ by
          rw [Finset.mem_range] at hr
          rw [← pow_add, show r + (m - r) = m by omega]
      rw [hcongr, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rwa [hlim_eq] at h1
  refine (hsum_lim.mul (tendsto_mbpRatioPGFTime_one ha hs0 hs1)).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  rw [mbpRatioPGFTime_eq ha (m + 1) ht hs0 hs1, (mbpRatioPGFTime_one_eq ha ht hs0 hs1).1,
    pow_sub_pow_eq_mul_sum (mbpPGF a t s) (mbpPGF a t 0) (m + 1)]
  simp only [Nat.add_sub_cancel]
  ring

/-- Multi-ancestor transition-probability ratio limit: for every $i \ge 1$ and $j \ge 1$,
$P_{ij}(t) / P_{11}(t) \to i q^{i - 1} \mu_j$ as $t \to +\infty$. -/
theorem tendsto_mbpTransitionProb_div_one_one {a : ℕ → ℝ} (ha : HasFiniteBranchingMean a)
    {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) :
    Tendsto (fun t : ℝ ↦ mbpTransitionProb a i j t / mbpTransitionProb a 1 1 t) atTop
      (𝓝 ((i : ℝ) * mbpExtinctionProb a ^ (i - 1) * mbpRatioLimit a j)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hi)
  let i := m + 1
  have har := ha.isMarkovBranchingRates
  let q := mbpExtinctionProb a
  have h11_lim : Tendsto (fun t : ℝ ↦ mbpTransitionProb a 1 1 t) atTop (𝓝 0) := by
    have hF_w : Tendsto (fun t : ℝ ↦ mbpPGF a t 0) atTop (𝓝[Icc (-1 : ℝ) 1] q) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (tendsto_mbpPGF_atTop ha le_rfl zero_lt_one)
        (Eventually.of_forall fun t ↦ ⟨by linarith [mbpPGF_nonneg har t ⟨le_rfl, zero_le_one⟩],
          mbpPGF_le_one har t ⟨le_rfl, zero_le_one⟩⟩)
    have hf_lim : Tendsto (fun t : ℝ ↦ mbpInfinitesimalPGF a (mbpPGF a t 0) / a 0) atTop (𝓝 0) := by
      have h := (((continuousOn_mbpInfinitesimalPGF har q
        ⟨by linarith [mbpExtinctionProb_pos har], mbpExtinctionProb_le_one har⟩).tendsto).comp
        hF_w).div_const (a 0)
      have hq0 : mbpInfinitesimalPGF a q / a 0 = 0 := by
        rw [show q = mbpExtinctionProb a from rfl, mbpInfinitesimalPGF_mbpExtinctionProb har,
          zero_div]
      rwa [hq0] at h
    refine hf_lim.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact (mbpTransitionProb_one_one_eq ha ht).symm
  let S_rest : Finset (Fin i → ℕ) :=
    Finset.Nat.antidiagonalTuple i j \ Finset.univ.image (mbpSingleTuple i j)
  have hrest_lim : Tendsto (fun t : ℝ ↦
      ∑ x ∈ S_rest, (∏ r : Fin i, mbpTransitionProb a 1 (x r) t) / mbpTransitionProb a 1 1 t)
      atTop (𝓝 0) := by
    have h0 : (0 : ℝ) = ∑ _x ∈ S_rest, (0 : ℝ) := by simp
    rw [h0]
    refine tendsto_finsetSum S_rest fun x hx ↦ ?_
    simp only [S_rest, Finset.mem_sdiff, Finset.Nat.mem_antidiagonalTuple, Finset.mem_image,
      Finset.mem_univ, true_and, not_exists] at hx
    have hr₁_ex : ∃ r₁ : Fin i, x r₁ ≠ 0 := by
      by_contra! hall
      have hsum0 : ∑ r : Fin i, x r = 0 := Finset.sum_eq_zero fun r _ ↦ hall r
      omega
    obtain ⟨r₁, hr₁⟩ := hr₁_ex
    have hr₂_ex : ∃ r₂ : Fin i, r₂ ≠ r₁ ∧ x r₂ ≠ 0 := by
      by_contra! hall
      have hsum_eq : ∑ r : Fin i, x r = x r₁ := by
        rw [← Finset.add_sum_erase Finset.univ x (Finset.mem_univ r₁)]
        have h0' : ∑ r ∈ Finset.univ.erase r₁, x r = 0 :=
          Finset.sum_eq_zero fun r hr ↦ hall r (Finset.mem_erase.mp hr).1
        omega
      refine hx.2 r₁ (funext fun r ↦ ?_)
      by_cases hrr : r = r₁
      · subst hrr; simp [mbpSingleTuple, hsum_eq.symm.trans hx.1]
      · simp [mbpSingleTuple, hrr, hall r hrr]
    obtain ⟨r₂, hr₂_ne, hr₂⟩ := hr₂_ex
    have hupp_lim : Tendsto (fun t : ℝ ↦
        (mbpTransitionProb a 1 (x r₁) t / mbpTransitionProb a 1 1 t) *
          (mbpTransitionProb a 1 (x r₂) t / mbpTransitionProb a 1 1 t) *
          mbpTransitionProb a 1 1 t) atTop (𝓝 0) := by
      have h := (((lemma3 ha (Nat.one_le_iff_ne_zero.mpr hr₁)).2.2.2).mul
        ((lemma3 ha (Nat.one_le_iff_ne_zero.mpr hr₂)).2.2.2)).mul h11_lim
      simpa using h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupp_lim
      (Eventually.of_forall fun t ↦ div_nonneg (Finset.prod_nonneg fun _ _ ↦
        mbpTransitionProb_nonneg a 1 _ t) (mbpTransitionProb_nonneg a 1 1 t)) ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    have hprod_split : (∏ r : Fin i, mbpTransitionProb a 1 (x r) t) =
        mbpTransitionProb a 1 (x r₁) t * (mbpTransitionProb a 1 (x r₂) t *
          ∏ r ∈ (Finset.univ.erase r₁).erase r₂, mbpTransitionProb a 1 (x r) t) := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r₁),
        ← Finset.mul_prod_erase (Finset.univ.erase r₁) _ (Finset.mem_erase.mpr
          ⟨hr₂_ne, Finset.mem_univ r₂⟩)]
    have hrest_le1 :
        (∏ r ∈ (Finset.univ.erase r₁).erase r₂, mbpTransitionProb a 1 (x r) t) ≤ 1 :=
      Finset.prod_le_one₀ (fun r _ ↦ mbpTransitionProb_nonneg a 1 (x r) t)
        (fun r _ ↦ mbpTransitionProb_le_one_of_nonneg ha 1 (x r) ht.le)
    have hp11_pos : 0 < mbpTransitionProb a 1 1 t := mbpTransitionProb_pos ha le_rfl 1 ht
    rw [hprod_split]
    calc mbpTransitionProb a 1 (x r₁) t * (mbpTransitionProb a 1 (x r₂) t *
            ∏ r ∈ (Finset.univ.erase r₁).erase r₂, mbpTransitionProb a 1 (x r) t) /
            mbpTransitionProb a 1 1 t
        ≤ mbpTransitionProb a 1 (x r₁) t * (mbpTransitionProb a 1 (x r₂) t * 1) /
            mbpTransitionProb a 1 1 t :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hrest_le1 (mbpTransitionProb_nonneg a 1 (x r₂) t))
            (mbpTransitionProb_nonneg a 1 (x r₁) t)) hp11_pos.le
      _ = (mbpTransitionProb a 1 (x r₁) t / mbpTransitionProb a 1 1 t) *
            (mbpTransitionProb a 1 (x r₂) t / mbpTransitionProb a 1 1 t) *
            mbpTransitionProb a 1 1 t := by field_simp [hp11_pos.ne']
  have hmain_lim : Tendsto (fun t : ℝ ↦
      ((i : ℝ) * (mbpPGF a t 0) ^ (i - 1)) *
        (mbpTransitionProb a 1 j t / mbpTransitionProb a 1 1 t))
      atTop (𝓝 ((i : ℝ) * q ^ (i - 1) * mbpRatioLimit a j)) :=
    (((tendsto_mbpPGF_atTop ha le_rfl zero_lt_one).pow (i - 1)).const_mul (i : ℝ)).mul
      (lemma3 ha hj).2.2.2
  have hcomb := hmain_lim.add hrest_lim
  rw [add_zero] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t _
  have h := mbpTransitionProb_decomp har i hj t
  rw [h, add_div, Finset.sum_div, mul_div_assoc]

end MultiAncestorRatioLimits

end Papers.arxiv_2201_01941
