module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergio I. López, Leandro P. R. Pimentel,
   "On the two-point function of the one-dimensional KPZ equation", arXiv:2208.14987 (v1),
   https://arxiv.org/abs/2208.14987. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_14987.HaarPaths

import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.UniformSpace.UniformApproximation

/-!
# Continuous Lévy–Ciesielski Two-Sided Brownian Motion

Constructs the continuous, linearly bounded Lévy–Ciesielski two-sided Brownian path
`piTwoSidedWiener` from the Haar orthonormal basis `haarHilbertBasis` of $L^2(\mathbb{R})$ on the
measurable, Cameron–Martin shift-invariant full-measure subspace `GoodHaarDomain ⊆ ℕ → ℝ`.

## Main declarations

* `piTwoSidedWiener`, `piTwoSidedWiener_def`, `piTwoSidedWiener_zero`: Haar-antiderivative series
  for two-sided Brownian motion.
* `continuous_piTwoSidedWiener`, `abs_piTwoSidedWiener_le`: uniform compact convergence (giving
  continuity on $\mathbb{R}$) and global linear growth bound `|piTwoSidedWiener ω y| ≤ C + |y|`.
* `piTwoSidedWiener_shift_eq`, `piTwoSidedWiener_ae_eq_isonormal`: exact Cameron–Martin shift
  covariance and almost-everywhere identification with `piLpIsonormal haarHilbertBasis`.

## Source correspondence

* `KPZEqTwoPtV2.tex` (`arXiv:2208.14987v1`):
  - Sections `1–2`: continuous, shift-covariant two-sided Brownian motion $(W(y), y \in \mathbb{R})$
    supporting the non-vacuity witness `exists_isSheGreenKernel_nontrivial` in
    `WienerNonVacuity.lean`.
-/

public section

namespace Papers.arxiv_2208_14987

open MeasureTheory Set Filter ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace Topology

/-! ### Continuous Lévy–Ciesielski Two-Sided Brownian Motion -/

section LevyCiesielskiWiener

/-- Continuous Lévy–Ciesielski two-sided Brownian path constructed by summing the Haar wavelet
antiderivative series `∑' n : ℕ, ω n * haarAntideriv (haarEquiv n) y`. -/
noncomputable def piTwoSidedWiener (ω : ℕ → ℝ) (y : ℝ) : ℝ :=
  ∑' n : ℕ, ω n * haarAntideriv (haarEquiv n) y

/-- Definitional expansion of `piTwoSidedWiener`. -/
lemma piTwoSidedWiener_def (ω : ℕ → ℝ) (y : ℝ) :
    piTwoSidedWiener ω y = ∑' n : ℕ, ω n * haarAntideriv (haarEquiv n) y := by
  unfold piTwoSidedWiener; rfl

/-- `piTwoSidedWiener ω` vanishes at `y = 0`. -/
@[simp] lemma piTwoSidedWiener_zero (ω : ℕ → ℝ) : piTwoSidedWiener ω 0 = 0 := by
  simp [piTwoSidedWiener]

private noncomputable def scalingTruncSum (ω : ℕ → ℝ) (K : ℕ) (y : ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc (-(K : ℤ) - 1) (K : ℤ),
    ω (haarEquiv.symm (.scaling k)) * haarAntideriv (.scaling k) y

private noncomputable def waveletTruncSum (ω : ℕ → ℝ) (K j : ℕ) (y : ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc (-(K : ℤ) - 1) (K : ℤ),
    ∑ m : Fin (2 ^ j),
      ω (haarEquiv.symm (.wavelet k j m)) * haarAntideriv (.wavelet k j m) y

private lemma continuous_scalingTruncSum (ω : ℕ → ℝ) (K : ℕ) :
    Continuous (scalingTruncSum ω K) := by
  unfold scalingTruncSum
  have hterm : ∀ k : ℤ, Continuous fun y : ℝ ↦
      ω (haarEquiv.symm (.scaling k)) * haarAntideriv (.scaling k) y := fun k ↦
    continuous_const.mul (continuous_haarAntideriv _)
  fun_prop

private lemma continuous_waveletTruncSum (ω : ℕ → ℝ) (K j : ℕ) :
    Continuous (waveletTruncSum ω K j) := by
  unfold waveletTruncSum
  have hterm : ∀ (k : ℤ) (m : Fin (2 ^ j)), Continuous fun y : ℝ ↦
      ω (haarEquiv.symm (.wavelet k j m)) * haarAntideriv (.wavelet k j m) y := fun k m ↦
    continuous_const.mul (continuous_haarAntideriv _)
  fun_prop

private lemma summable_haar_level_geom (A B : ℝ) :
    Summable (fun j : ℕ ↦ (A + 2 * (j : ℝ) + B) * ((1 / 2) * (2 : ℝ) ^ (-(j : ℝ) / 2))) := by
  let r : ℝ := (2 : ℝ) ^ (-(1 / 2 : ℝ))
  have hr_nn : 0 ≤ r := by positivity
  have hr_lt : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by norm_num)
  have hr_norm : ‖r‖ < 1 := by rwa [Real.norm_of_nonneg hr_nn]
  have hr_pow : ∀ j : ℕ, (2 : ℝ) ^ (-(j : ℝ) / 2) = r ^ j := fun j ↦ by
    dsimp only [r]
    rw [← Real.rpow_natCast ((2 : ℝ) ^ (-(1 / 2 : ℝ))) j, ← Real.rpow_mul (by norm_num)]
    congr 1; ring
  have h1 : Summable (fun j : ℕ ↦ (A + B) * (1 / 2 : ℝ) * r ^ j) :=
    (summable_geometric_of_lt_one hr_nn hr_lt).mul_left ((A + B) * (1 / 2))
  have h2 : Summable (fun j : ℕ ↦ (j : ℝ) * r ^ j) := by
    simpa only [pow_one] using summable_pow_mul_geometric_of_norm_lt_one 1 hr_norm
  exact (h1.add h2).congr fun j ↦ by rw [hr_pow j]; ring

private noncomputable def haarIndexSplitEquiv :
    HaarIndex ≃ ℤ ⊕ (Σ j : ℕ, ℤ × Fin (2 ^ j)) where
  toFun idx := match idx with
    | .scaling k => Sum.inl k
    | .wavelet k j m => Sum.inr ⟨j, (k, m)⟩
  invFun s := match s with
    | Sum.inl k => .scaling k
    | Sum.inr ⟨j, (k, m)⟩ => .wavelet k j m
  left_inv idx := by cases idx <;> rfl
  right_inv s := by rcases s with k | ⟨j, ⟨k, m⟩⟩ <;> rfl

/-- Summability of the Lévy–Ciesielski Haar series at every `y : ℝ` when `GoodHaarPath ω`. -/
theorem summable_haarSeries_of_good {ω : ℕ → ℝ} (hω : GoodHaarPath ω) (y : ℝ) :
    Summable (fun n : ℕ ↦ ω n * haarAntideriv (haarEquiv n) y) := by
  rw [← Equiv.summable_iff haarEquiv.symm, ← Equiv.summable_iff haarIndexSplitEquiv.symm]
  let K : ℕ := ⌈|y|⌉₊ + 1
  have hy_mem : y ∈ Set.Icc (-(K : ℝ)) (K : ℝ) := by
    have hK : |y| ≤ (K : ℝ) := (Nat.le_ceil |y|).trans (by dsimp [K]; push_cast; linarith)
    exact abs_le.mp hK
  refine Summable.sum _ ?_ ?_
  · refine summable_of_ne_finset_zero (s := Finset.Icc (-(K : ℤ) - 1) (K : ℤ)) fun k hk ↦ ?_
    simp [haarIndexSplitEquiv, haarAntideriv_scaling_zero_of_notMem_Icc hy_mem hk]
  · obtain ⟨Cw, hCw⟩ := goodHaarPath_wavelet hω
    refine Summable.of_abs ?_
    refine (summable_sigma_of_nonneg (fun _ ↦ abs_nonneg _)).mpr ⟨fun j ↦ ?_, ?_⟩
    · refine summable_of_ne_finset_zero
        (s := (Finset.Icc (-(K : ℤ) - 1) (K : ℤ)) ×ˢ (Finset.univ : Finset (Fin (2 ^ j))))
        fun q hq ↦ ?_
      rw [Finset.mem_product, not_and_or] at hq
      have hqk : q.1 ∉ Finset.Icc (-(K : ℤ) - 1) (K : ℤ) :=
        hq.resolve_right (fun h ↦ (h (Finset.mem_univ _)).elim)
      simp [haarIndexSplitEquiv, haarAntideriv_wavelet_zero_of_notMem_Icc hy_mem hqk]
    · have hle_j : ∀ j : ℕ,
          (∑' q : ℤ × Fin (2 ^ j),
            |ω (haarEquiv.symm (haarEquiv (haarEquiv.symm (haarIndexSplitEquiv.symm
              (Sum.inr ⟨j, q⟩))))) *
              haarAntideriv (haarEquiv (haarEquiv.symm (haarIndexSplitEquiv.symm
                (Sum.inr ⟨j, q⟩)))) y|) ≤
          ((Cw : ℝ) + 2 * (j : ℝ) + 2 * Real.log ((⌊y⌋.natAbs : ℝ) + 1)) *
            ((1 / 2) * (2 : ℝ) ^ (-(j : ℝ) / 2)) := fun j ↦ by
        simp only [Equiv.apply_symm_apply]
        by_cases hex : ∃ q₀ : ℤ × Fin (2 ^ j), haarAntideriv (.wavelet q₀.1 j q₀.2) y ≠ 0
        · obtain ⟨q₀, hq₀⟩ := hex
          have hzero : ∀ q : ℤ × Fin (2 ^ j), q ≠ q₀ →
              |ω (haarEquiv.symm (.wavelet q.1 j q.2)) *
                haarAntideriv (.wavelet q.1 j q.2) y| = 0 :=
            fun q hne ↦ by
              by_cases hz : haarAntideriv (.wavelet q.1 j q.2) y = 0
              · simp [hz]
              · exfalso
                have heq := eq_of_mem_Ioo_dyadic
                  (mem_Ioo_dyadic_of_haarAntideriv_wavelet_ne_zero hz)
                  (mem_Ioo_dyadic_of_haarAntideriv_wavelet_ne_zero hq₀)
                exact hne (Prod.ext heq.1 heq.2)
          have hsingle : (∑' q : ℤ × Fin (2 ^ j),
              |ω (haarEquiv.symm (haarIndexSplitEquiv.symm (Sum.inr ⟨j, q⟩))) *
                haarAntideriv (haarIndexSplitEquiv.symm (Sum.inr ⟨j, q⟩)) y|) =
              |ω (haarEquiv.symm (.wavelet q₀.1 j q₀.2)) *
                haarAntideriv (.wavelet q₀.1 j q₀.2) y| := by
            simpa [haarIndexSplitEquiv] using tsum_eq_single q₀ hzero
          rw [hsingle, abs_mul]
          have hfl : q₀.1 = ⌊y⌋ :=
            (floor_eq_of_mem_Ioo_dyadic
              (mem_Ioo_dyadic_of_haarAntideriv_wavelet_ne_zero hq₀)).symm
          have h1 : |ω (haarEquiv.symm (.wavelet q₀.1 j q₀.2))| ≤
              (Cw : ℝ) + 2 * (j : ℝ) + 2 * Real.log ((⌊y⌋.natAbs : ℝ) + 1) := by
            simpa [hfl] using hCw q₀.1 j q₀.2
          exact mul_le_mul h1 (abs_haarAntideriv_wavelet_le q₀.1 j q₀.2 y)
            (abs_nonneg _) (by
              have hlog : 0 ≤ Real.log ((⌊y⌋.natAbs : ℝ) + 1) :=
                Real.log_nonneg (by linarith [show (0 : ℝ) ≤ (⌊y⌋.natAbs : ℝ) by positivity])
              positivity)
        · push Not at hex
          have htsum0 : (∑' q : ℤ × Fin (2 ^ j),
              |ω (haarEquiv.symm (haarIndexSplitEquiv.symm (Sum.inr ⟨j, q⟩))) *
                haarAntideriv (haarIndexSplitEquiv.symm (Sum.inr ⟨j, q⟩)) y|) = 0 := by
            simp [haarIndexSplitEquiv, hex]
          rw [htsum0]
          have hlog : 0 ≤ Real.log ((⌊y⌋.natAbs : ℝ) + 1) :=
            Real.log_nonneg (by linarith [show (0 : ℝ) ≤ (⌊y⌋.natAbs : ℝ) by positivity])
          positivity
      exact (summable_haar_level_geom (Cw : ℝ)
          (2 * Real.log ((⌊y⌋.natAbs : ℝ) + 1))).of_nonneg_of_le
        (fun j ↦ tsum_nonneg fun _ ↦ abs_nonneg _) (fun j ↦ by
          simpa [Function.comp_def] using hle_j j)

private lemma piTwoSidedWiener_eq_truncSum {ω : ℕ → ℝ} (hω : GoodHaarPath ω) {K : ℕ} {y : ℝ}
    (hy : y ∈ Set.Icc (-(K : ℝ)) (K : ℝ)) :
    piTwoSidedWiener ω y = scalingTruncSum ω K y + ∑' j : ℕ, waveletTruncSum ω K j y := by
  have hs := summable_haarSeries_of_good hω y
  have hs_idx : Summable (fun idx : HaarIndex ↦ ω (haarEquiv.symm idx) * haarAntideriv idx y) :=
    ((Equiv.summable_iff haarEquiv.symm).mpr hs).congr fun idx ↦ by
      simp only [Function.comp_def, Equiv.apply_symm_apply]
  have hs_split : Summable (fun s : ℤ ⊕ (Σ j : ℕ, ℤ × Fin (2 ^ j)) ↦
      ω (haarEquiv.symm (haarIndexSplitEquiv.symm s)) *
        haarAntideriv (haarIndexSplitEquiv.symm s) y) :=
    ((Equiv.summable_iff haarIndexSplitEquiv.symm).mpr hs_idx).congr fun s ↦ by
      simp only [Function.comp_def]
  rw [piTwoSidedWiener_def, ← Equiv.tsum_eq haarEquiv.symm,
    ← Equiv.tsum_eq haarIndexSplitEquiv.symm]
  have hconv : (∑' s : ℤ ⊕ (Σ j : ℕ, ℤ × Fin (2 ^ j)),
      ω (haarEquiv.symm (haarIndexSplitEquiv.symm s)) *
        haarAntideriv (haarEquiv (haarEquiv.symm (haarIndexSplitEquiv.symm s))) y) =
      (∑' s : ℤ ⊕ (Σ j : ℕ, ℤ × Fin (2 ^ j)),
        ω (haarEquiv.symm (haarIndexSplitEquiv.symm s)) *
          haarAntideriv (haarIndexSplitEquiv.symm s) y) :=
    tsum_congr fun s ↦ by simp only [Equiv.apply_symm_apply]
  rw [hconv, (hs_split.comp_injective Sum.inl_injective).tsum_sum
    (hs_split.comp_injective Sum.inr_injective)]
  congr 1
  · rw [tsum_eq_sum (s := Finset.Icc (-(K : ℤ) - 1) (K : ℤ)) fun k hk ↦ by
      simp [haarIndexSplitEquiv, haarAntideriv_scaling_zero_of_notMem_Icc hy hk]]
    rfl
  · have hs_sig := hs_split.comp_injective Sum.inr_injective
    have hcomp_eq : (fun i : (Σ j : ℕ, ℤ × Fin (2 ^ j)) ↦
        ω (haarEquiv.symm (haarIndexSplitEquiv.symm (Sum.inr i))) *
          haarAntideriv (haarIndexSplitEquiv.symm (Sum.inr i)) y) =
        ((fun s ↦ ω (haarEquiv.symm (haarIndexSplitEquiv.symm s)) *
          haarAntideriv (haarIndexSplitEquiv.symm s) y) ∘ Sum.inr) := rfl
    rw [hcomp_eq, hs_sig.tsum_sigma' fun _ ↦ hs_sig.comp_injective sigma_mk_injective]
    refine tsum_congr fun j ↦ ?_
    rw [tsum_eq_sum
      (s := (Finset.Icc (-(K : ℤ) - 1) (K : ℤ)) ×ˢ (Finset.univ : Finset (Fin (2 ^ j))))
      fun q hq ↦ by
        rw [Finset.mem_product, not_and_or] at hq
        have hqk := hq.resolve_right fun h ↦ (h (Finset.mem_univ _)).elim
        simp [haarIndexSplitEquiv, haarAntideriv_wavelet_zero_of_notMem_Icc hy hqk]]
    rw [Finset.sum_product]
    rfl

private lemma abs_waveletTruncSum_le_floor {ω : ℕ → ℝ} {Cw : ℝ} (hCw_nn : 0 ≤ Cw)
    (hCw : ∀ (k : ℤ) (j : ℕ) (m : Fin (2 ^ j)),
      |ω (haarEquiv.symm (.wavelet k j m))| ≤
        Cw + 2 * (j : ℝ) + 2 * Real.log ((k.natAbs : ℝ) + 1))
    (K j : ℕ) (y : ℝ) :
    |waveletTruncSum ω K j y| ≤
      (Cw + 2 * (j : ℝ) + 2 * Real.log ((⌊y⌋.natAbs : ℝ) + 1)) *
        ((1 / 2) * (2 : ℝ) ^ (-(j : ℝ) / 2)) := by
  by_cases hex : ∃ k ∈ Finset.Icc (-(K : ℤ) - 1) (K : ℤ), ∃ m : Fin (2 ^ j),
      haarAntideriv (.wavelet k j m) y ≠ 0
  · obtain ⟨k₀, hk₀, m₀, hm₀⟩ := hex
    have hsum_k : waveletTruncSum ω K j y =
        ω (haarEquiv.symm (.wavelet k₀ j m₀)) * haarAntideriv (.wavelet k₀ j m₀) y := by
      unfold waveletTruncSum
      rw [Finset.sum_eq_single k₀
        (fun k _ hne ↦ Finset.sum_eq_zero fun m _ ↦ by
          by_cases hz : haarAntideriv (.wavelet k j m) y = 0
          · simp [hz]
          · exfalso
            have heq := eq_of_mem_Ioo_dyadic
              (mem_Ioo_dyadic_of_haarAntideriv_wavelet_ne_zero hz)
              (mem_Ioo_dyadic_of_haarAntideriv_wavelet_ne_zero hm₀)
            exact hne heq.1)
        (fun hnot ↦ (hnot hk₀).elim)]
      rw [Finset.sum_eq_single m₀
        (fun m _ hne ↦ by
          by_cases hz : haarAntideriv (.wavelet k₀ j m) y = 0
          · simp [hz]
          · exfalso
            have heq := eq_of_mem_Ioo_dyadic
              (mem_Ioo_dyadic_of_haarAntideriv_wavelet_ne_zero hz)
              (mem_Ioo_dyadic_of_haarAntideriv_wavelet_ne_zero hm₀)
            exact hne heq.2)
        (fun hnot ↦ (hnot (Finset.mem_univ m₀)).elim)]
    rw [hsum_k, abs_mul]
    have hfl : k₀ = ⌊y⌋ :=
      (floor_eq_of_mem_Ioo_dyadic (mem_Ioo_dyadic_of_haarAntideriv_wavelet_ne_zero hm₀)).symm
    have h1 : |ω (haarEquiv.symm (.wavelet k₀ j m₀))| ≤
        Cw + 2 * (j : ℝ) + 2 * Real.log ((⌊y⌋.natAbs : ℝ) + 1) := by
      simpa [hfl] using hCw k₀ j m₀
    exact mul_le_mul h1 (abs_haarAntideriv_wavelet_le k₀ j m₀ y) (abs_nonneg _) (by
      have hlog : 0 ≤ Real.log ((⌊y⌋.natAbs : ℝ) + 1) :=
        Real.log_nonneg (by linarith [show (0 : ℝ) ≤ (⌊y⌋.natAbs : ℝ) by positivity])
      positivity)
  · push Not at hex
    have h0 : waveletTruncSum ω K j y = 0 := by
      unfold waveletTruncSum
      exact Finset.sum_eq_zero fun k hk ↦ Finset.sum_eq_zero fun m _ ↦ by simp [hex k hk m]
    rw [h0, abs_zero]
    have hlog : 0 ≤ Real.log ((⌊y⌋.natAbs : ℝ) + 1) :=
      Real.log_nonneg (by linarith [show (0 : ℝ) ≤ (⌊y⌋.natAbs : ℝ) by positivity])
    positivity

/-- Every `ω` satisfying `GoodHaarPath ω` yields a continuous path `piTwoSidedWiener ω : ℝ → ℝ`. -/
theorem continuous_piTwoSidedWiener {ω : ℕ → ℝ} (hω : GoodHaarPath ω) :
    Continuous (piTwoSidedWiener ω) := by
  rw [continuous_iff_continuousAt]
  intro y₀
  let K : ℕ := ⌈|y₀|⌉₊ + 1
  have hK_pos : |y₀| < (K : ℝ) := by
    have h1 := Nat.le_ceil |y₀|
    dsimp [K]; push_cast; linarith
  have hnhds : Set.Icc (-(K : ℝ)) (K : ℝ) ∈ 𝓝 y₀ := by
    refine Icc_mem_nhds ?_ ?_
    · linarith [(abs_lt.mp hK_pos).1]
    · linarith [(abs_lt.mp hK_pos).2]
  have hcont_on : ContinuousOn (piTwoSidedWiener ω) (Set.Icc (-(K : ℝ)) (K : ℝ)) := by
    have heq_on : Set.EqOn (piTwoSidedWiener ω)
        (fun y ↦ scalingTruncSum ω K y + ∑' j : ℕ, waveletTruncSum ω K j y)
        (Set.Icc (-(K : ℝ)) (K : ℝ)) :=
      fun y hy ↦ piTwoSidedWiener_eq_truncSum hω hy
    refine ContinuousOn.congr ?_ heq_on
    refine (continuous_scalingTruncSum ω K).continuousOn.add ?_
    obtain ⟨Cw, hCw⟩ := goodHaarPath_wavelet hω
    let u : ℕ → ℝ := fun j ↦
      ((Cw : ℝ) + 2 * (j : ℝ) + 2 * Real.log ((K : ℝ) + 2)) *
        ((1 / 2) * (2 : ℝ) ^ (-(j : ℝ) / 2))
    have hu_sum : Summable u := summable_haar_level_geom (Cw : ℝ) (2 * Real.log ((K : ℝ) + 2))
    have hbound : ∀ j : ℕ, ∀ y ∈ Set.Icc (-(K : ℝ)) (K : ℝ), ‖waveletTruncSum ω K j y‖ ≤ u j := by
      intro j y hy
      rw [Real.norm_eq_abs]
      by_cases hex : ∃ k ∈ Finset.Icc (-(K : ℤ) - 1) (K : ℤ), ∃ m : Fin (2 ^ j),
          haarAntideriv (.wavelet k j m) y ≠ 0
      · obtain ⟨k₀, hk₀, m₀, hm₀⟩ := hex
        have hsum_k : waveletTruncSum ω K j y =
            ω (haarEquiv.symm (.wavelet k₀ j m₀)) * haarAntideriv (.wavelet k₀ j m₀) y := by
          unfold waveletTruncSum
          rw [Finset.sum_eq_single k₀
            (fun k _ hne ↦ Finset.sum_eq_zero fun m _ ↦ by
              by_cases hz : haarAntideriv (.wavelet k j m) y = 0
              · simp [hz]
              · exfalso
                have heq := eq_of_mem_Ioo_dyadic
                  (mem_Ioo_dyadic_of_haarAntideriv_wavelet_ne_zero hz)
                  (mem_Ioo_dyadic_of_haarAntideriv_wavelet_ne_zero hm₀)
                exact hne heq.1)
            (fun hnot ↦ (hnot hk₀).elim)]
          rw [Finset.sum_eq_single m₀
            (fun m _ hne ↦ by
              by_cases hz : haarAntideriv (.wavelet k₀ j m) y = 0
              · simp [hz]
              · exfalso
                have heq := eq_of_mem_Ioo_dyadic
                  (mem_Ioo_dyadic_of_haarAntideriv_wavelet_ne_zero hz)
                  (mem_Ioo_dyadic_of_haarAntideriv_wavelet_ne_zero hm₀)
                exact hne heq.2)
            (fun hnot ↦ (hnot (Finset.mem_univ m₀)).elim)]
        rw [hsum_k, abs_mul]
        have hk_abs : (k₀.natAbs : ℝ) + 1 ≤ (K : ℝ) + 2 := by
          rw [Finset.mem_Icc] at hk₀
          have h1 : k₀.natAbs ≤ K + 1 := by omega
          have h2 : (k₀.natAbs : ℝ) ≤ (K : ℝ) + 1 := by exact_mod_cast h1
          linarith
        have hlog_le : Real.log ((k₀.natAbs : ℝ) + 1) ≤ Real.log ((K : ℝ) + 2) :=
          Real.log_le_log (by positivity) hk_abs
        have hcoord : |ω (haarEquiv.symm (.wavelet k₀ j m₀))| ≤
            (Cw : ℝ) + 2 * (j : ℝ) + 2 * Real.log ((K : ℝ) + 2) := by
          linarith [hCw k₀ j m₀]
        refine mul_le_mul hcoord (abs_haarAntideriv_wavelet_le k₀ j m₀ y) (abs_nonneg _) ?_
        have hlog0 : 0 ≤ Real.log ((K : ℝ) + 2) :=
          Real.log_nonneg (by linarith [show (0 : ℝ) ≤ (K : ℝ) by positivity])
        positivity
      · push Not at hex
        have h0 : waveletTruncSum ω K j y = 0 := by
          unfold waveletTruncSum
          exact Finset.sum_eq_zero fun k hk ↦ Finset.sum_eq_zero fun m _ ↦ by simp [hex k hk m]
        rw [h0, abs_zero]
        have hlog0 : 0 ≤ Real.log ((K : ℝ) + 2) :=
          Real.log_nonneg (by linarith [show (0 : ℝ) ≤ (K : ℝ) by positivity])
        dsimp only [u]; positivity
    have hunif := tendstoUniformlyOn_tsum_nat hu_sum hbound
    exact hunif.continuousOn (Frequently.of_forall fun N ↦
      (by have hc := continuous_waveletTruncSum ω K; fun_prop :
        Continuous (fun y ↦ ∑ j ∈ Finset.range N, waveletTruncSum ω K j y)).continuousOn)
  exact hcont_on.continuousAt hnhds

/-- Constant offset from higher-frequency Haar levels in `abs_piTwoSidedWiener_le_of_bounds`. -/
noncomputable def haarWaveletOffset : ℝ :=
  (∑' j : ℕ, (j : ℝ) * ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ j) + 4 * |Real.log 16|

/-- Definitional expansion of `haarWaveletOffset`. -/
lemma haarWaveletOffset_def :
    haarWaveletOffset =
      (∑' j : ℕ, (j : ℝ) * ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ j) + 4 * |Real.log 16| := by
  unfold haarWaveletOffset; rfl

/-- Nonnegativity of `haarWaveletOffset`. -/
lemma haarWaveletOffset_nonneg : 0 ≤ haarWaveletOffset := by
  rw [haarWaveletOffset_def]
  exact add_nonneg (tsum_nonneg fun j ↦ by positivity) (by positivity)

/-- Quantitative linear bound on `piTwoSidedWiener ω y` from explicit wavelet/scaling constants
`(Cw, Cs)` and nonnegative scaling slope `α`. -/
theorem abs_piTwoSidedWiener_le_of_bounds {ω : ℕ → ℝ} (hω : GoodHaarPath ω)
    {Cw Cs α : ℝ} (hCw_nn : 0 ≤ Cw) (hα : 0 ≤ α)
    (hCw : ∀ (k : ℤ) (j : ℕ) (m : Fin (2 ^ j)),
      |ω (haarEquiv.symm (.wavelet k j m))| ≤
        Cw + 2 * (j : ℝ) + 2 * Real.log ((k.natAbs : ℝ) + 1))
    (hCs : ∀ n : ℕ,
      |scalingPrefixSum ω n| ≤ Cs + α * (n : ℝ) ∧
      |ω (haarEquiv.symm (.scaling n))| ≤ Cs + α * (n : ℝ) ∧
      |negScalingPrefixSum ω n| ≤ Cs + α * (n : ℝ) ∧
      |ω (haarEquiv.symm (.scaling (-((n : ℤ) + 1))))| ≤ Cs + α * (n : ℝ)) :
    ∀ y : ℝ, |piTwoSidedWiener ω y| ≤
      2 * Cs + 2 * Cw + haarWaveletOffset + (2 * α + 1 / 4) * |y| := by
  let r : ℝ := (2 : ℝ) ^ (-(1 / 2 : ℝ))
  have hr_nn : 0 ≤ r := by positivity
  have hr_lt : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by norm_num)
  have hr_norm : ‖r‖ < 1 := by rwa [Real.norm_of_nonneg hr_nn]
  have hr_pow : ∀ j : ℕ, (2 : ℝ) ^ (-(j : ℝ) / 2) = r ^ j := fun j ↦ by
    dsimp only [r]
    rw [← Real.rpow_natCast ((2 : ℝ) ^ (-(1 / 2 : ℝ))) j, ← Real.rpow_mul (by norm_num)]
    congr 1; ring
  let S₀ : ℝ := ∑' j : ℕ, (1 / 2 : ℝ) * r ^ j
  let S₁ : ℝ := ∑' j : ℕ, (j : ℝ) * r ^ j
  have hS₀_nonneg : 0 ≤ S₀ := tsum_nonneg fun j ↦ by positivity
  have hS₀_lt : S₀ < 2 := by
    have hsum0 : S₀ = (1 / 2 : ℝ) * (1 - r)⁻¹ := by
      dsimp only [S₀]
      rw [tsum_mul_left, tsum_geometric_of_lt_one hr_nn hr_lt]
    have hr_sq : r ^ 2 = 1 / 2 := by
      dsimp only [r]
      rw [← Real.rpow_natCast ((2 : ℝ) ^ (-(1 / 2 : ℝ))) 2, ← Real.rpow_mul (by norm_num)]
      norm_num [Real.rpow_neg_one]
    have hr_lt_57 : r < 5 / 7 := by nlinarith [hr_nn, hr_sq]
    have hinv : (1 - r)⁻¹ < 7 / 2 := by
      have hpos : 2 / 7 < 1 - r := by linarith
      rw [inv_lt_iff_one_lt_mul₀ (by linarith)]
      nlinarith
    linarith
  have hsum_0 : Summable (fun j : ℕ ↦ (1 / 2 : ℝ) * r ^ j) :=
    (summable_geometric_of_lt_one hr_nn hr_lt).mul_left (1 / 2)
  have hsum_1 : Summable (fun j : ℕ ↦ (j : ℝ) * r ^ j) := by
    simpa only [pow_one] using summable_pow_mul_geometric_of_norm_lt_one 1 hr_norm
  intro y
  let K : ℕ := ⌈|y|⌉₊ + 1
  have hy_mem : y ∈ Set.Icc (-(K : ℝ)) (K : ℝ) := by
    have hK : |y| ≤ (K : ℝ) := (Nat.le_ceil |y|).trans (by dsimp [K]; push_cast; linarith)
    exact abs_le.mp hK
  rw [piTwoSidedWiener_eq_truncSum hω hy_mem]
  have hscaling : |scalingTruncSum ω K y| ≤ 2 * Cs + 2 * α * |y| := by
    rcases le_or_gt 0 y with hy0 | hy0
    · let n : ℕ := ⌊y⌋₊
      have hn_le : (n : ℝ) ≤ y := Nat.floor_le hy0
      have hlt_n1 : y < (n : ℝ) + 1 := Nat.lt_floor_add_one y
      have hn_le_K : (n : ℤ) ≤ (K : ℤ) := by
        have h1 : (n : ℝ) ≤ (K : ℝ) := hn_le.trans (by linarith [hy_mem.2])
        exact_mod_cast h1
      have hsub : Finset.Icc (0 : ℤ) (n : ℤ) ⊆ Finset.Icc (-(K : ℤ) - 1) (K : ℤ) := by
        intro k hk
        rw [Finset.mem_Icc] at hk ⊢
        exact ⟨by omega, hk.2.trans hn_le_K⟩
      have hsum_eq : scalingTruncSum ω K y =
          scalingPrefixSum ω n + (y - (n : ℝ)) * ω (haarEquiv.symm (.scaling n)) := by
        unfold scalingTruncSum; rw [scalingPrefixSum_def]
        rw [← Finset.sum_subset hsub (fun k _ hk_not ↦ by
          rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hk_not
          rw [haarAntideriv_scaling_of_nonneg hy0]
          rcases hk_not with hneg | hgt
          · have hk0 : ¬ (0 ≤ k) := by omega
            simp [hk0]
          · have hk1 : ¬ ((k : ℝ) ≤ y) := by
              have : (n : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hgt
              linarith
            have hk2 : ¬ ((k : ℝ) + 1 ≤ y) := by linarith
            simp [hk1, hk2])]
        have hsplit : Finset.Icc (0 : ℤ) (n : ℤ) =
            insert (n : ℤ) (Finset.Icc (0 : ℤ) ((n : ℤ) - 1)) := by
          ext k; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
        have hn_not : (n : ℤ) ∉ Finset.Icc (0 : ℤ) ((n : ℤ) - 1) := by
          simp only [Finset.mem_Icc]; omega
        rw [hsplit, Finset.sum_insert hn_not]
        have hself : haarAntideriv (.scaling n) y = y - (n : ℝ) := by
          rw [haarAntideriv_scaling_of_nonneg hy0]
          have hn0 : (0 : ℤ) ≤ (n : ℤ) := Int.natCast_nonneg n
          have hn1 : ¬ ((n : ℝ) + 1 ≤ y) := not_le.mpr hlt_n1
          simp [hn0, hn1, hn_le]
        have hpref : ∑ k ∈ Finset.Icc (0 : ℤ) ((n : ℤ) - 1),
            ω (haarEquiv.symm (.scaling k)) * haarAntideriv (.scaling k) y =
            ∑ k ∈ Finset.range n, ω (haarEquiv.symm (.scaling k)) := by
          let emb : ℕ ↪ ℤ := ⟨Int.ofNat, fun _ _ h ↦ Int.ofNat.inj h⟩
          have himg : (Finset.range n).map emb = Finset.Icc (0 : ℤ) ((n : ℤ) - 1) := by
            ext k; simp only [Finset.mem_map, Finset.mem_range, Finset.mem_Icc, emb]
            constructor
            · rintro ⟨a, ha, rfl⟩; change 0 ≤ (a : ℤ) ∧ (a : ℤ) ≤ (n : ℤ) - 1; omega
            · intro ⟨h1, h2⟩; refine ⟨k.toNat, by omega, ?_⟩; change (k.toNat : ℤ) = k; omega
          rw [← himg, Finset.sum_map]
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          have hk_lt : (k : ℕ) < n := Finset.mem_range.mp hk
          have hk1 : ((k : ℤ) : ℝ) + 1 ≤ y := by
            have h1 : (k : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hk_lt
            push_cast
            linarith
          have hk0 : (0 : ℤ) ≤ (k : ℤ) := Int.natCast_nonneg k
          dsimp only [emb]
          change ω (haarEquiv.symm (.scaling (k : ℤ))) * haarAntideriv (.scaling (k : ℤ)) y =
            ω (haarEquiv.symm (.scaling k))
          rw [haarAntideriv_scaling_of_nonneg hy0]
          simp only [hk1, ↓reduceIte, hk0, mul_one]
        rw [hself, hpref]
        ring
      rw [hsum_eq]
      have hyn : |y - (n : ℝ)| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
      have h1 := (hCs n).1
      have h2 := (hCs n).2.1
      have hslope : α * (n : ℝ) ≤ α * |y| := by
        rw [abs_of_nonneg hy0]
        exact mul_le_mul_of_nonneg_left hn_le hα
      calc |scalingPrefixSum ω n + (y - (n : ℝ)) * ω (haarEquiv.symm (.scaling n))|
          ≤ |scalingPrefixSum ω n| + |y - (n : ℝ)| * |ω (haarEquiv.symm (.scaling n))| := by
            rw [← abs_mul]; exact abs_add_le _ _
        _ ≤ |scalingPrefixSum ω n| + 1 * |ω (haarEquiv.symm (.scaling n))| :=
            add_le_add le_rfl (mul_le_mul_of_nonneg_right hyn (abs_nonneg _))
        _ ≤ (Cs + α * (n : ℝ)) + (Cs + α * (n : ℝ)) := by linarith
        _ ≤ 2 * Cs + 2 * α * |y| := by linarith
    · let n : ℕ := ⌊-y⌋₊
      have hy_neg : 0 ≤ -y := by linarith
      have hn_le : (n : ℝ) ≤ -y := Nat.floor_le hy_neg
      have hlt_n1 : -y < (n : ℝ) + 1 := Nat.lt_floor_add_one (-y)
      have hn_le_K : -((n : ℤ) + 1) ∈ Finset.Icc (-(K : ℤ) - 1) (K : ℤ) := by
        rw [Finset.mem_Icc]
        have h1 : (n : ℝ) ≤ (K : ℝ) := hn_le.trans (by linarith [hy_mem.1])
        have h2 : (n : ℤ) ≤ (K : ℤ) := by exact_mod_cast h1
        omega
      have hsub : Finset.Icc (-((n : ℤ) + 1)) (-1 : ℤ) ⊆ Finset.Icc (-(K : ℤ) - 1) (K : ℤ) := by
        intro k hk
        rw [Finset.mem_Icc] at hk hn_le_K ⊢
        omega
      have hsum_eq : scalingTruncSum ω K y =
          -negScalingPrefixSum ω n +
            (y + (n : ℝ)) * ω (haarEquiv.symm (.scaling (-((n : ℤ) + 1)))) := by
        unfold scalingTruncSum; rw [negScalingPrefixSum_def]
        rw [← Finset.sum_subset hsub (fun k _ hk_not ↦ by
          rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hk_not
          rw [haarAntideriv_scaling_of_neg hy0]
          rcases hk_not with hlt | hgt
          · have hk0 : k < 0 := by omega
            have hk1 : (k : ℝ) + 1 < y := by
              have : k + 1 ≤ -((n : ℤ) + 1) := by omega
              have hcast : (k : ℝ) + 1 ≤ -((n : ℝ) + 1) := by exact_mod_cast this
              linarith
            simp [hk0, show ¬ (y ≤ (k : ℝ)) by linarith, show ¬ (y ≤ (k : ℝ) + 1) by linarith]
          · have hk0 : ¬ (k < 0) := by omega
            simp [hk0])]
        have hsplit : Finset.Icc (-((n : ℤ) + 1)) (-1 : ℤ) =
            insert (-((n : ℤ) + 1)) (Finset.Icc (-(n : ℤ)) (-1 : ℤ)) := by
          ext k; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
        have hn_not : -((n : ℤ) + 1) ∉ Finset.Icc (-(n : ℤ)) (-1 : ℤ) := by
          simp only [Finset.mem_Icc]; omega
        rw [hsplit, Finset.sum_insert hn_not]
        have hself : haarAntideriv (.scaling (-((n : ℤ) + 1))) y = y + (n : ℝ) := by
          rw [haarAntideriv_scaling_of_neg hy0]
          have hlt0 : -((n : ℤ) + 1) < 0 := by omega
          have hnot_le : ¬ (y ≤ ((-((n : ℤ) + 1) : ℤ) : ℝ)) := by push_cast; linarith
          have hle1 : y ≤ ((-((n : ℤ) + 1) : ℤ) : ℝ) + 1 := by push_cast; linarith
          simp only [hlt0, ↓reduceIte, hnot_le, hle1]
          push_cast; ring
        have hpref : ∑ k ∈ Finset.Icc (-(n : ℤ)) (-1 : ℤ),
            ω (haarEquiv.symm (.scaling k)) * haarAntideriv (.scaling k) y =
            -∑ k ∈ Finset.range n, ω (haarEquiv.symm (.scaling (-((k : ℤ) + 1)))) := by
          let emb : ℕ ↪ ℤ := ⟨fun k ↦ -((k : ℤ) + 1), fun a b h ↦ by dsimp at h; omega⟩
          have himg : (Finset.range n).map emb = Finset.Icc (-(n : ℤ)) (-1 : ℤ) := by
            ext k; simp only [Finset.mem_map, Finset.mem_range, Finset.mem_Icc, emb]
            constructor
            · rintro ⟨a, ha, rfl⟩; change -(n : ℤ) ≤ -((a : ℤ) + 1) ∧ -((a : ℤ) + 1) ≤ -1; omega
            · intro ⟨h1, h2⟩
              refine ⟨(-k - 1).toNat, by omega, ?_⟩
              change -((((-k - 1).toNat : ℤ)) + 1) = k; omega
          rw [← himg, Finset.sum_map, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          have hk_lt : k < n := Finset.mem_range.mp hk
          have hlt0 : -((k : ℤ) + 1) < 0 := by omega
          have hyk : y ≤ ((-((k : ℤ) + 1) : ℤ) : ℝ) := by
            have h1 : (k : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hk_lt
            push_cast; linarith
          change ω (haarEquiv.symm (.scaling (-((k : ℤ) + 1)))) *
              haarAntideriv (.scaling (-((k : ℤ) + 1))) y =
            -ω (haarEquiv.symm (.scaling (-((k : ℤ) + 1))))
          rw [haarAntideriv_scaling_of_neg hy0]
          simp only [hlt0, ↓reduceIte, hyk]
          ring
        rw [hself, hpref]
        ring
      rw [hsum_eq]
      have hyn : |y + (n : ℝ)| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
      have h1 := (hCs n).2.2.1
      have h2 := (hCs n).2.2.2
      have hslope : α * (n : ℝ) ≤ α * |y| := by
        rw [abs_of_neg hy0]
        exact mul_le_mul_of_nonneg_left hn_le hα
      calc |-negScalingPrefixSum ω n +
            (y + (n : ℝ)) * ω (haarEquiv.symm (.scaling (-((n : ℤ) + 1))))|
          ≤ |-negScalingPrefixSum ω n| +
              |y + (n : ℝ)| * |ω (haarEquiv.symm (.scaling (-((n : ℤ) + 1))))| := by
            rw [← abs_mul]; exact abs_add_le _ _
        _ ≤ |negScalingPrefixSum ω n| +
              1 * |ω (haarEquiv.symm (.scaling (-((n : ℤ) + 1))))| := by
            rw [abs_neg]
            exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hyn (abs_nonneg _))
        _ ≤ (Cs + α * (n : ℝ)) + (Cs + α * (n : ℝ)) := by linarith
        _ ≤ 2 * Cs + 2 * α * |y| := by linarith
  have hlog_floor :
      2 * Real.log ((⌊y⌋.natAbs : ℝ) + 1) ≤ (1 / 8 : ℝ) * |y| + 2 * |Real.log 16| := by
    have hfl_abs : (⌊y⌋.natAbs : ℝ) ≤ |y| + 1 := by
      rcases le_total 0 y with hy0 | hy0
      · have hfl0 : 0 ≤ ⌊y⌋ := Int.floor_nonneg.mpr hy0
        have heq : (⌊y⌋.natAbs : ℝ) = (⌊y⌋ : ℝ) := by
          have h := congrArg (Int.cast (R := ℝ)) (Int.natAbs_of_nonneg hfl0)
          simpa using h
        rw [heq, abs_of_nonneg hy0]
        linarith [Int.floor_le y]
      · have hfl_lt : ⌊y⌋ ≤ 0 := Int.floor_nonpos hy0
        have heq : (⌊y⌋.natAbs : ℝ) = -(⌊y⌋ : ℝ) := by
          have h := congrArg (Int.cast (R := ℝ)) (Int.ofNat_natAbs_of_nonpos hfl_lt)
          simpa using h
        rw [heq, abs_of_nonpos hy0]
        linarith [Int.lt_floor_add_one y]
    have hpos1 : (0 : ℝ) < (⌊y⌋.natAbs : ℝ) + 1 := by positivity
    have hpos2 : (0 : ℝ) < (|y| + 2) / 16 := by positivity
    have h1 := Real.log_le_log hpos1 (by linarith : (⌊y⌋.natAbs : ℝ) + 1 ≤ |y| + 2)
    have h2 : Real.log (|y| + 2) = Real.log ((|y| + 2) / 16) + Real.log 16 := by
      rw [← Real.log_mul hpos2.ne' (by norm_num : (16 : ℝ) ≠ 0)]
      congr 1; ring
    have h3 := Real.log_le_sub_one_of_pos hpos2
    have h4 : Real.log 16 ≤ |Real.log 16| := le_abs_self _
    linarith
  have hwavelet_sum : Summable (fun j : ℕ ↦ waveletTruncSum ω K j y) := by
    refine Summable.of_abs ?_
    have hu : Summable (fun j : ℕ ↦
        (Cw + 2 * (j : ℝ) + 2 * Real.log ((⌊y⌋.natAbs : ℝ) + 1)) *
          ((1 / 2) * (2 : ℝ) ^ (-(j : ℝ) / 2))) :=
      summable_haar_level_geom Cw (2 * Real.log ((⌊y⌋.natAbs : ℝ) + 1))
    exact hu.of_nonneg_of_le (fun _ ↦ abs_nonneg _)
      (fun j ↦ abs_waveletTruncSum_le_floor hCw_nn hCw K j y)
  have hwave_le : |∑' j : ℕ, waveletTruncSum ω K j y| ≤
      S₀ * Cw + S₁ + 4 * |Real.log 16| + (1 / 4 : ℝ) * |y| := by
    let u : ℕ → ℝ := fun j ↦
      (Cw + 2 * (j : ℝ) + 2 * Real.log ((⌊y⌋.natAbs : ℝ) + 1)) * ((1 / 2) * r ^ j)
    have hu_sum : Summable u := by
      have heq : u = fun j : ℕ ↦
          (Cw + 2 * (j : ℝ) + 2 * Real.log ((⌊y⌋.natAbs : ℝ) + 1)) *
            ((1 / 2) * (2 : ℝ) ^ (-(j : ℝ) / 2)) := funext fun j ↦ by
        dsimp only [u]; rw [hr_pow j]
      rw [heq]
      exact summable_haar_level_geom Cw (2 * Real.log ((⌊y⌋.natAbs : ℝ) + 1))
    have hpt : ∀ j : ℕ, |waveletTruncSum ω K j y| ≤ u j := fun j ↦ by
      dsimp only [u]
      rw [← hr_pow j]
      exact abs_waveletTruncSum_le_floor hCw_nn hCw K j y
    have hnorm_sum : |∑' j : ℕ, waveletTruncSum ω K j y| ≤ ∑' j : ℕ, u j := by
      have h1 : ‖∑' j : ℕ, waveletTruncSum ω K j y‖ ≤ ∑' j : ℕ, ‖waveletTruncSum ω K j y‖ :=
        norm_tsum_le_tsum_norm hwavelet_sum.abs
      rw [Real.norm_eq_abs] at h1
      refine h1.trans (Summable.tsum_le_tsum (fun j ↦ ?_) hwavelet_sum.abs hu_sum)
      rw [Real.norm_eq_abs]; exact hpt j
    have hu_eq : ∑' j : ℕ, u j = S₀ * (Cw + 2 * Real.log ((⌊y⌋.natAbs : ℝ) + 1)) + S₁ := by
      have heq : u = fun j : ℕ ↦ ((Cw + 2 * Real.log ((⌊y⌋.natAbs : ℝ) + 1)) *
            ((1 / 2 : ℝ) * r ^ j)) + ((j : ℝ) * r ^ j) := funext fun j ↦ by
        dsimp only [u]; ring
      rw [heq, Summable.tsum_add (hsum_0.mul_left _) hsum_1, tsum_mul_left]
      simp only [S₀, S₁, mul_comm]
    have hlog_nn : 0 ≤ 2 * Real.log ((⌊y⌋.natAbs : ℝ) + 1) := by
      have hlog : 0 ≤ Real.log ((⌊y⌋.natAbs : ℝ) + 1) :=
        Real.log_nonneg (by linarith [show (0 : ℝ) ≤ (⌊y⌋.natAbs : ℝ) by positivity])
      linarith
    have hS₀_mul : S₀ * (2 * Real.log ((⌊y⌋.natAbs : ℝ) + 1)) ≤
        2 * ((1 / 8 : ℝ) * |y| + 2 * |Real.log 16|) :=
      mul_le_mul hS₀_lt.le hlog_floor hlog_nn (by norm_num)
    rw [hu_eq] at hnorm_sum
    linarith
  have hS₀_Cw : S₀ * Cw ≤ 2 * Cw := mul_le_mul_of_nonneg_right hS₀_lt.le hCw_nn
  have hS₁_eq : S₁ + 4 * |Real.log 16| = haarWaveletOffset := by
    simp only [haarWaveletOffset, S₁, r]
  calc |scalingTruncSum ω K y + ∑' j : ℕ, waveletTruncSum ω K j y|
      ≤ |scalingTruncSum ω K y| + |∑' j : ℕ, waveletTruncSum ω K j y| := abs_add_le _ _
    _ ≤ (2 * Cs + 2 * α * |y|) + (S₀ * Cw + S₁ + 4 * |Real.log 16| + (1 / 4 : ℝ) * |y|) :=
        add_le_add hscaling hwave_le
    _ ≤ 2 * Cs + 2 * Cw + haarWaveletOffset + (2 * α + 1 / 4) * |y| := by
        linarith

/-- Linear growth bound `|piTwoSidedWiener ω y| ≤ C + |y|` for every good Haar path `ω`. -/
theorem abs_piTwoSidedWiener_le {ω : ℕ → ℝ} (hω : GoodHaarPath ω) :
    ∃ C : ℝ, ∀ y : ℝ, |piTwoSidedWiener ω y| ≤ C + |y| := by
  obtain ⟨Cw, hCw⟩ := goodHaarPath_wavelet hω
  obtain ⟨Cs, q, hCs⟩ := goodHaarPath_scaling hω
  refine ⟨2 * (Cs : ℝ) + 2 * (Cw : ℝ) + haarWaveletOffset, fun y ↦ ?_⟩
  have h := abs_piTwoSidedWiener_le_of_bounds hω (Nat.cast_nonneg Cw)
    (haarSlope_nonneg q) hCw hCs y
  have hslope : (2 * haarSlope q + 1 / 4) * |y| ≤ |y| := by
    have hlt := haarSlope_lt_one_third q
    nlinarith [abs_nonneg y]
  linarith

/-- Exact Cameron–Martin shift identity for `piTwoSidedWiener` at every `y : ℝ` when
`GoodHaarPath ω` holds. -/
theorem piTwoSidedWiener_shift_eq {ω : ℕ → ℝ} (hω : GoodHaarPath ω)
    (h : Lp ℝ 2 (volume : Measure ℝ)) (y : ℝ) :
    piTwoSidedWiener (piGaussianShift haarHilbertBasis h ω) y =
      piTwoSidedWiener ω y + inner ℝ (signedIndicatorLp y) h := by
  have hs₁ : Summable (fun n : ℕ ↦ ω n * haarAntideriv (haarEquiv n) y) :=
    summable_haarSeries_of_good hω y
  have hs₂ : HasSum (fun n : ℕ ↦ haarHilbertBasis.repr h n * haarAntideriv (haarEquiv n) y)
      (inner ℝ (signedIndicatorLp y) h) := by
    have hin : HasSum (fun n : ℕ ↦
        inner ℝ ((haarHilbertBasis.repr (signedIndicatorLp y)) n) ((haarHilbertBasis.repr h) n))
        (inner ℝ (haarHilbertBasis.repr (signedIndicatorLp y)) (haarHilbertBasis.repr h)) :=
      lp.hasSum_inner (haarHilbertBasis.repr (signedIndicatorLp y)) (haarHilbertBasis.repr h)
    rw [haarHilbertBasis.repr.inner_map_map] at hin
    refine hin.congr_fun fun n ↦ ?_
    rw [RCLike.inner_apply, conj_trivial, haarHilbertBasis.repr_apply_apply,
      haarHilbertBasis.repr_apply_apply]
    have hinner : inner ℝ (haarHilbertBasis n) (signedIndicatorLp y) =
        haarAntideriv (haarEquiv n) y := by
      have h' := haarAntideriv_eq_inner (haarEquiv n) y
      simpa [Equiv.symm_apply_apply] using h'.symm
    rw [hinner, mul_comm]
  rw [piTwoSidedWiener_def, piTwoSidedWiener_def]
  have hadd : (fun n : ℕ ↦ piGaussianShift haarHilbertBasis h ω n * haarAntideriv (haarEquiv n) y) =
      fun n ↦ ω n * haarAntideriv (haarEquiv n) y +
        haarHilbertBasis.repr h n * haarAntideriv (haarEquiv n) y := funext fun n ↦ by
    rw [piGaussianShift_apply, add_mul]
  rw [hadd, hs₁.tsum_add hs₂.summable, hs₂.tsum_eq]

/-- Almost-everywhere equality between `piTwoSidedWiener · y` and `piLpIsonormal haarHilbertBasis
(signedIndicatorLp y)` under `piGaussianMeasure`. -/
theorem piTwoSidedWiener_ae_eq_isonormal (y : ℝ) :
    (fun ω : ℕ → ℝ ↦ piTwoSidedWiener ω y) =ᵐ[piGaussianMeasure]
      piLpIsonormal haarHilbertBasis (signedIndicatorLp y) := by
  filter_upwards [goodHaarPath_ae,
    ae_tendsto_partialSum_piLpIsonormal haarHilbertBasis (signedIndicatorLp y)] with ω hω htend
  have hs := (summable_haarSeries_of_good hω y).hasSum.tendsto_sum_nat
  have hmatch : (fun N : ℕ ↦ ∑ n ∈ Finset.range N,
      haarHilbertBasis.repr (signedIndicatorLp y) n * ω n) =
      fun N : ℕ ↦ ∑ n ∈ Finset.range N, ω n * haarAntideriv (haarEquiv n) y := funext fun N ↦ by
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [haarHilbertBasis.repr_apply_apply]
    have hinner : inner ℝ (haarHilbertBasis n) (signedIndicatorLp y) =
        haarAntideriv (haarEquiv n) y := by
      have h := haarAntideriv_eq_inner (haarEquiv n) y
      simpa [Equiv.symm_apply_apply] using h.symm
    rw [hinner, mul_comm]
  rw [hmatch] at htend
  exact tendsto_nhds_unique hs htend

end LevyCiesielskiWiener

end Papers.arxiv_2208_14987
