/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. -R. Chazottes, P. Collet, S. Méléard,
   "Large population limit of the spectrum of killed birth-and-death processes",
   arXiv:2204.10748, https://arxiv.org/abs/2204.10748, DOI:
   https://doi.org/10.1016/j.jfa.2023.110092. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2204_10748.Defs
public import Papers.arxiv_2204_10748.DiscreteDirichlet
public import Papers.arxiv_2204_10748.DiscreteSpectrum
public import Papers.arxiv_2204_10748.EigenvectorDecay
public import Papers.arxiv_2204_10748.HarmonicDiscretization
public import Papers.arxiv_2204_10748.MaximumPrinciple
public import Papers.arxiv_2204_10748.Models

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Middle-Zone Eigenvector Decay and Kolmogorov–Fréchet–Riesz Compactness Bounds

Formalizes three analytical bounds from Chazottes–Collet–Méléard (`arXiv:2204.10748v1`) under
standard Lean axioms:
* **Proposition `\label{strucvp}`** (Section 4): uniform decay
  $\sup_{n_\ell(K) \le n \le n_r(K)} \|\phi(n)\| \le e^{-a (\log K)^2}$ and $\ell^2$-mass bounds.
* **Lemma `\label{unifint}`** (Section 5.1): repaired uniform $L^2$-tail decay
  $\int_{|x| > R} |Q_K \phi(x)|^2\,\mathrm{d}x \le C / R$ for $K \ge K_0$, $R \ge R_0$, the KFR
  tail corollary for $K_p \to \infty$, and `unifint_literal_counterexample` on `logisticRates`.
* **Lemma `\label{regu}`** (Section 5.1): uniform $L^2$-translation equicontinuity
  $\int_{\mathbb{R}} |Q_K \phi(x + h) - Q_K \phi(x)|^2\,\mathrm{d}x \le \tilde{C} |h|$ for
  $|h| \le 1$ and all $K \in \mathbb{Z}_{>0}$.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set Topology
open scoped ENNReal NNReal LinearPMap

namespace Papers.arxiv_2204_10748

section LocalHelpers

private def natEquivPNatC : ℕ ≃ ℕ+ :=
  ⟨fun k ↦ ⟨k + 1, Nat.succ_pos k⟩, fun n ↦ (n : ℕ) - 1, fun _ ↦ by simp,
    fun n ↦ PNat.eq (Nat.sub_add_cancel n.pos)⟩

private lemma tendsto_pnat_coe_realC : Tendsto (fun K : ℕ+ ↦ (K : ℝ)) atTop atTop :=
  tendsto_atTop_atTop.mpr fun b ↦ ⟨⟨Nat.ceil (max b 1), by positivity⟩, fun K hK ↦
    (le_max_left b 1).trans ((Nat.le_ceil _).trans (by exact_mod_cast hK))⟩

private lemma tendsto_log_sq_div_rpow_two_thirds :
    Tendsto (fun x : ℝ ↦ (Real.log x) ^ 2 / x ^ ((2 : ℝ) / 3)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun x : ℝ ↦ Real.log x / x ^ ((1 : ℝ) / 3)) atTop (𝓝 0) := by
    simpa only [Real.norm_eq_abs] using
      (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).tendsto_div_nhds_zero
  have h2 := h1.pow 2; rw [zero_pow two_ne_zero] at h2
  refine h2.congr' (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx; rw [div_pow,
    ← Real.rpow_natCast (x ^ (1 / 3 : ℝ)) 2, ← Real.rpow_mul hx.le]; norm_num)

private lemma pnat_sub_one_valC {n : ℕ+} (hn : 1 < n) : ((n - 1 : ℕ+) : ℕ) = (n : ℕ) - 1 := by
  simp [PNat.sub_coe, hn]

private lemma summable_norm_sq_l2Seq (v : l2Seq) : Summable (fun n : ℕ+ ↦ ‖v n‖ ^ 2) := by
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
    (memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)).mp (lp.memℓp v)

private lemma rpow_quarter_sq (K : ℕ+) : ((K : ℝ) ^ (1 / 4 : ℝ)) ^ 2 = Real.sqrt K := by
  rw [sq, ← Real.rpow_add (Nat.cast_pos.mpr K.pos), Real.sqrt_eq_rpow]; norm_num

private lemma norm_add_sq_le_two (a b : ℂ) : ‖a + b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
  nlinarith only [pow_le_pow_left₀ (norm_nonneg _) (norm_add_le a b) 2, sq_nonneg (‖a‖ - ‖b‖)]

private lemma norm_sub_shift_sq_le (f : ℤ → ℂ) (m : ℤ) (r : ℕ) :
    ‖f (m + r) - f m‖ ^ 2 ≤
      (r : ℝ) * ∑ j ∈ Finset.range r, ‖f (m + (j : ℤ) + 1) - f (m + (j : ℤ))‖ ^ 2 := by
  have hsum : f (m + r) - f m = ∑ j ∈ Finset.range r, (f (m + (j : ℤ) + 1) - f (m + (j : ℤ))) := by
    induction r with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ, ← ih, Nat.cast_add, Nat.cast_one, ← add_assoc]; ring
  exact (pow_le_pow_left₀ (norm_nonneg _) (hsum ▸ norm_sum_le _ _) 2).trans (by
    simpa only [Finset.card_range] using sq_sum_le_card_mul_sum_sq (s := Finset.range r)
      (f := fun j ↦ ‖f (m + (j : ℤ) + 1) - f (m + (j : ℤ))‖))

private lemma tsum_int_eq_tsum_nat_of_neg_zero {f : ℤ → ℝ} (hf : ∀ m : ℤ, m < 0 → f m = 0) :
    ∑' m : ℤ, f m = ∑' k : ℕ, f (k : ℤ) :=
  tsum_eq_tsum_of_ne_zero_bij (fun k : Function.support (fun k : ℕ ↦ f (k : ℤ)) ↦ (k.1 : ℤ))
    (fun _ _ h ↦ Subtype.ext (Nat.cast_injective h)) (fun m hm ↦ by
      have hm0 : 0 ≤ m := by by_contra! hlt; exact hm (hf m hlt)
      exact ⟨⟨m.toNat, by simpa only [Function.mem_support, Int.toNat_of_nonneg hm0] using hm⟩,
        Int.toNat_of_nonneg hm0⟩) (fun _ ↦ rfl)

private lemma integral_le_tsum_of_indicator {ι : Type*} [Countable ι]
    {f : ℝ → ℝ} (hf : Integrable f (volume : Measure ℝ)) (hf0 : ∀ x, 0 ≤ f x)
    {s : ι → Set ℝ} (hs : ∀ i, MeasurableSet (s i)) {c w : ι → ℝ} (hc0 : ∀ i, 0 ≤ c i)
    (hvol : ∀ i, volume (s i) = ENNReal.ofReal (w i)) (hsum : Summable (fun i ↦ c i * w i))
    (hcw0 : ∀ i, 0 ≤ c i * w i)
    (hpt : ∀ x, ENNReal.ofReal (f x) ≤ ∑' i, (s i).indicator (fun _ ↦ ENNReal.ofReal (c i)) x) :
    ∫ x, f x ≤ ∑' i, c i * w i := by
  refine (ENNReal.ofReal_le_ofReal_iff (tsum_nonneg hcw0)).mp ?_
  rw [ofReal_integral_eq_lintegral_ofReal hf (Eventually.of_forall hf0)]
  exact (lintegral_mono hpt).trans_eq (by
    rw [lintegral_tsum fun i ↦ (measurable_const.indicator (hs i)).aemeasurable,
      tsum_congr fun i ↦ by rw [lintegral_indicator_const (hs i), hvol i,
        ← ENNReal.ofReal_mul (hc0 i)], ← ENNReal.ofReal_tsum_of_nonneg hcw0 hsum])

private lemma subharmonic_up_decay {nStart nMid nEnd : ℕ}
    (hSM : nStart ≤ nMid) (hME : nMid ≤ nEnd) {A C B u : ℕ → ℝ} (hu0 : ∀ k, 0 ≤ u k)
    (hu_end : u nEnd ≤ 1) (hu_pos : 0 < u nStart) (hinc : u nStart ≤ u (nStart + 1))
    (hprev : nMid = nStart → u (nStart - 1) ≤ u nStart)
    (hA : ∀ k, nStart ≤ k → k < nEnd → 0 < A k) (hC : ∀ k, nStart ≤ k → k < nEnd → 0 < C k)
    (hdom : ∀ k, nStart ≤ k → k < nEnd → A k + C k < B k)
    (hrec : ∀ k, nStart ≤ k → k < nEnd → B k * u k ≤ A k * u (k - 1) + C k * u (k + 1))
    {q : ℝ} (hq0 : 0 ≤ q) (hright : ∀ k, nMid ≤ k → k < nEnd → C k / (B k - A k) ≤ q) :
    u nStart ≤ q ^ (nEnd - nMid) := by
  have hup : ∀ j : ℕ, nStart + j < nEnd →
      u (nStart + j) ≤ u (nStart + j + 1) ∧ 0 < u (nStart + j) := fun j ↦ by
    induction j with
    | zero => exact fun _ ↦ ⟨hinc, hu_pos⟩
    | succ j ih =>
      intro hj; obtain ⟨hle, hpos⟩ := ih (by omega); set m := nStart + (j + 1)
      have hpos1 : 0 < u m := by rw [show m = nStart + j + 1 by omega]; exact hpos.trans_le hle
      refine ⟨?_, hpos1⟩; by_contra! hlt
      exact (lt_max_of_pos_of_add_sub_nonneg (u := u (m - 1)) (v := u m) (w := u (m + 1))
        (hA m (by omega) hj) (hC m (by omega) hj) (hdom m (by omega) hj) hpos1
        (by linarith only [hrec m (by omega) hj])).not_ge
        (max_le (by rwa [show m - 1 = nStart + j by omega, show m = nStart + j + 1 by omega])
          hlt.le)
  have hstep_le : ∀ k, nStart ≤ k → k < nEnd → u k ≤ u (k + 1) := fun k h1 h2 ↦ by
    have h := (hup (k - nStart) (by omega)).1; rwa [show nStart + (k - nStart) = k by omega] at h
  have hmono : ∀ m, m ≤ nMid - nStart → u nStart ≤ u (nStart + m) := fun m ↦ by
    induction m with
    | zero => exact fun _ ↦ by simp
    | succ m ih => exact fun hm ↦ (ih (by omega)).trans (hstep_le _ (by omega) (by omega))
  have hchain : ∀ m : ℕ, m ≤ nEnd - nMid → u (nEnd - m) ≤ q ^ m * u nEnd := fun m ↦ by
    induction m with
    | zero => exact fun _ ↦ by simp
    | succ m ih =>
      intro hm; set k := nEnd - (m + 1)
      have hkm1 : u (k - 1) ≤ u k := by
        by_cases hkn : k = nStart
        · subst hkn; exact hprev (by omega)
        · have h := hstep_le (k - 1) (by omega) (by omega); rwa [show k - 1 + 1 = k by omega] at h
      have h1 := le_div_mul_of_antitone_of_add_sub_nonneg (b := B k) (u := u (k + 1)) (v := u k)
        (w := u (k - 1)) (hC k (by omega) (by omega)) (hA k (by omega) (by omega))
        (by linarith only [hdom k (by omega) (by omega)]) hkm1
        (by linarith only [hrec k (by omega) (by omega)])
      have hstep : u k ≤ q * u (nEnd - m) := by
        rw [show nEnd - m = k + 1 by omega]
        exact h1.trans (mul_le_mul_of_nonneg_right (hright k (by omega) (by omega)) (hu0 (k + 1)))
      exact (hstep.trans (mul_le_mul_of_nonneg_left (ih (by omega)) hq0)).trans_eq
        (by rw [pow_succ']; ring)
  have hm := hmono (nMid - nStart) le_rfl
  rw [show nStart + (nMid - nStart) = nMid by omega] at hm
  have hc := hchain (nEnd - nMid) le_rfl; rw [show nEnd - (nEnd - nMid) = nMid by omega] at hc
  exact hm.trans (hc.trans (mul_le_of_le_one_right (pow_nonneg hq0 _) hu_end))

private lemma subharmonic_boundary_decay {n₁ nL nR n₂ : ℕ}
    (h1L : n₁ + 1 ≤ nL) (hLR : nL ≤ nR) (hR2 : nR + 2 ≤ n₂) {A C B u : ℕ → ℝ}
    (hu0 : ∀ k, 0 ≤ u k) (hu_le1 : ∀ k, u k ≤ 1)
    (hA : ∀ k, n₁ + 1 ≤ k → k ≤ n₂ - 1 → 0 < A k) (hC : ∀ k, n₁ + 1 ≤ k → k ≤ n₂ - 1 → 0 < C k)
    (hdom : ∀ k, n₁ + 1 ≤ k → k ≤ n₂ - 1 → A k + C k < B k)
    (hrec : ∀ k, n₁ + 1 ≤ k → k ≤ n₂ - 1 → B k * u k ≤ A k * u (k - 1) + C k * u (k + 1))
    {r q : ℝ} (hr0 : 0 ≤ r) (hq0 : 0 ≤ q)
    (hleft : ∀ k, n₁ + 1 ≤ k → k ≤ nL → A k / (B k - C k) ≤ r)
    (hright : ∀ k, nR + 1 ≤ k → k ≤ n₂ - 1 → C k / (B k - A k) ≤ q)
    {n : ℕ} (hnL : nL ≤ n) (hnR : n ≤ nR) :
    u n ≤ max (r ^ (nL - n₁)) (q ^ (n₂ - nR - 1)) := by
  by_cases hun0 : u n = 0
  · rw [hun0]; exact (pow_nonneg hr0 _).trans (le_max_left _ _)
  have hun_pos : 0 < u n := lt_of_le_of_ne (hu0 n) (Ne.symm hun0)
  rcases le_or_gt (u n) (u (n + 1)) with hinc | hdec
  · refine (subharmonic_up_decay (nStart := n) (nMid := nR + 1) (nEnd := n₂) (by omega) (by omega)
      hu0 (hu_le1 n₂) hun_pos hinc (fun h ↦ by omega)
      (fun k h1 h2 ↦ hA k (by omega) (by omega)) (fun k h1 h2 ↦ hC k (by omega) (by omega))
      (fun k h1 h2 ↦ hdom k (by omega) (by omega)) (fun k h1 h2 ↦ hrec k (by omega) (by omega))
      hq0 (fun k h1 h2 ↦ hright k h1 (by omega))).trans ?_
    rw [show n₂ - (nR + 1) = n₂ - nR - 1 by omega]; exact le_max_right _ _
  · have hlt_prev : u n < u (n - 1) := by
      by_contra! hle
      exact (lt_max_of_pos_of_add_sub_nonneg (u := u (n - 1)) (v := u n) (w := u (n + 1))
        (hA n (by omega) (by omega)) (hC n (by omega) (by omega)) (hdom n (by omega) (by omega))
        hun_pos (by linarith only [hrec n (by omega) (by omega)])).not_ge (max_le hle hdec.le)
    have hrev := subharmonic_up_decay (nStart := n₂ - n) (nMid := n₂ - nL) (nEnd := n₂ - n₁)
      (A := fun j ↦ C (n₂ - j)) (C := fun j ↦ A (n₂ - j)) (B := fun j ↦ B (n₂ - j))
      (u := fun j ↦ u (n₂ - j)) (by omega) (by omega) (fun _ ↦ hu0 _) (hu_le1 _)
      (by rwa [show n₂ - (n₂ - n) = n by omega])
      (by rw [show n₂ - (n₂ - n) = n by omega, show n₂ - (n₂ - n + 1) = n - 1 by omega]
          exact hlt_prev.le)
      (fun _ ↦ by rw [show n₂ - (n₂ - n - 1) = n + 1 by omega,
        show n₂ - (n₂ - n) = n by omega]; exact hdec.le)
      (fun k h1 h2 ↦ hC _ (by omega) (by omega)) (fun k h1 h2 ↦ hA _ (by omega) (by omega))
      (fun k h1 h2 ↦ by linarith only [hdom (n₂ - k) (by omega) (by omega)])
      (fun k h1 h2 ↦ by
        rw [show n₂ - (k - 1) = n₂ - k + 1 by omega, show n₂ - (k + 1) = n₂ - k - 1 by omega]
        linarith only [hrec (n₂ - k) (by omega) (by omega)])
      hr0 (fun k h1 h2 ↦ hleft _ (by omega) (by omega))
    rw [show n₂ - (n₂ - n) = n by omega, show n₂ - n₁ - (n₂ - nL) = nL - n₁ by omega] at hrev
    exact hrev.trans (le_max_left _ _)

private lemma exists_tail_integral_le {g : ℝ → ℝ} (hg : Integrable g (volume : Measure ℝ))
    (hg0 : ∀ x, 0 ≤ g x) {ε : ℝ} (hε : 0 < ε) :
    ∃ M > (0 : ℝ), ∫ x in {x : ℝ | M < |x|}, g x ≤ ε := by
  have hopen : ∀ r : ℝ, MeasurableSet {x : ℝ | r < |x|} := fun _ ↦
    (isOpen_lt continuous_const continuous_abs).measurableSet
  have htend := tendsto_integral_of_dominated_convergence
    (F := fun k : ℕ ↦ ({x : ℝ | (k : ℝ) < |x|}).indicator g) (f := 0) g
    (fun k ↦ hg.aestronglyMeasurable.indicator (hopen k)) hg
    (fun k ↦ Eventually.of_forall fun x ↦ by
      by_cases hx : (k : ℝ) < |x| <;> simp [hx, abs_of_nonneg (hg0 x), hg0 x])
    (Eventually.of_forall fun x ↦ tendsto_const_nhds.congr' <|
      (eventually_ge_atTop (Nat.ceil |x|)).mono fun k hk ↦ by
        dsimp only; rw [Pi.zero_apply, Set.indicator_of_notMem
          (not_lt.mpr ((Nat.le_ceil |x|).trans (by exact_mod_cast hk)))])
  simp only [Pi.zero_apply, integral_zero] at htend
  obtain ⟨N, hN⟩ := (htend.eventually (Iio_mem_nhds hε)).exists_forall_of_atTop
  have hN' : ∫ x in {x : ℝ | (N : ℝ) < |x|}, g x ≤ ε := by
    have h := (hN N le_rfl).le; rwa [integral_indicator (hopen N)] at h
  exact ⟨max (N : ℝ) 1, zero_lt_one.trans_le (le_max_right _ _),
    (setIntegral_mono_set hg.integrableOn (Eventually.of_forall hg0)
      (Eventually.of_forall fun _ hx ↦ (le_max_left (N : ℝ) 1).trans_lt hx)).trans hN'⟩

end LocalHelpers

namespace BirthDeathRates

variable (R : BirthDeathRates)

/-! ### 0. Quantitative Potential Lower Bounds -/

section PotentialLowerBounds

private lemma lambdaRate_div_muRate_le_ratio0 (K n : ℕ+) :
    R.lambdaRate K n / R.muRate K n ≤
      derivWithin R.b (Set.Ici 0) 0 / derivWithin R.d (Set.Ici 0) 0 := by
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr K.pos
  have hx : 0 < (n : ℝ) / K := div_pos (Nat.cast_pos.mpr n.pos) hKpos
  have hpos0 : 0 < slope0 R.d 0 / slope0 R.b 0 :=
    div_pos (R.slope_d_pos 0 le_rfl) (R.slope_b_pos 0 le_rfl)
  have hle := (Real.log_le_log_iff hpos0
    (div_pos (R.slope_d_pos _ hx.le) (R.slope_b_pos _ hx.le))).mp
    (R.log_d_div_b_mono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx.le) hx.le)
  rw [slope0_zero, slope0_zero] at hpos0
  rw [slope0_zero, slope0_zero, slope0_of_ne_zero _ hx.ne', slope0_of_ne_zero _ hx.ne',
    div_div_div_cancel_right₀ hx.ne'] at hle
  have hinv := inv_anti₀ hpos0 hle; rw [inv_div, inv_div] at hinv
  rwa [R.lambdaRate_def, R.muRate_def, mul_div_mul_left _ _ hKpos.ne']

private lemma exists_potentialV_ge_sq_sqrt_sub_const (M : ℝ) :
    ∃ E ≥ (0 : ℝ), ∀ (K n : ℕ+), 1 < n → (n : ℝ) / K ≤ M →
      (K : ℝ) * (Real.sqrt (R.b ((n : ℝ) / K)) - Real.sqrt (R.d ((n : ℝ) / K))) ^ 2 - E ≤
        R.potentialV K n := by
  obtain ⟨D₀, hD₀⟩ := isCompact_Icc.bddAbove_image (R.differentiableOn_derivWithin_d.continuousOn
    |>.mono (Set.Icc_subset_Ici_self (a := M + 1) (b := 0)))
  let D : ℝ := max D₀ 0
  let ratio0 : ℝ := derivWithin R.b (Set.Ici 0) 0 / derivWithin R.d (Set.Ici 0) 0
  refine ⟨(1 / 2 : ℝ) * Real.sqrt ratio0 * D, by positivity, fun K n h1n hleM ↦ ?_⟩
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr K.pos
  have hl_pos := R.lambdaRate_pos K n; have hm_pos := R.muRate_pos K n
  have hmu_mono : R.muRate K n ≤ R.muRate K (n + 1) :=
    R.muRate_mono K (by change (n : ℕ) ≤ (n : ℕ) + 1; omega)
  have hV_ge : (Real.sqrt (R.lambdaRate K n) - Real.sqrt (R.muRate K n)) ^ 2 -
      Real.sqrt (R.lambdaRate K n) *
        (Real.sqrt (R.muRate K (n + 1)) - Real.sqrt (R.muRate K n)) ≤ R.potentialV K n := by
    rw [R.potentialV_of_one_lt K h1n, Real.sqrt_mul hl_pos.le]
    have h1 : Real.sqrt (R.lambdaRate K (n - 1) * R.muRate K n) ≤
        Real.sqrt (R.lambdaRate K n) * Real.sqrt (R.muRate K n) := by
      rw [← Real.sqrt_mul hl_pos.le]; exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right
        (R.lambdaRate_mono K (by rw [← PNat.coe_le_coe, pnat_sub_one_valC h1n]; omega)) hm_pos.le)
    nlinarith only [h1, Real.sq_sqrt hl_pos.le, Real.sq_sqrt hm_pos.le]
  have hmu_diff : R.muRate K (n + 1) - R.muRate K n ≤ D := by
    let x₁ : ℝ := (n : ℝ) / K; let x₂ : ℝ := ((n + 1 : ℕ+) : ℝ) / K
    have hx₁ : 0 < x₁ := div_pos (Nat.cast_pos.mpr n.pos) hKpos
    have hx_sub : x₂ - x₁ = (K : ℝ)⁻¹ := by
      dsimp only [x₁, x₂]; simp only [PNat.add_coe, PNat.val_ofNat, Nat.cast_add, Nat.cast_one]
      field_simp [hKpos.ne']; ring
    have hx_lt : x₁ < x₂ := by linarith only [hx_sub, inv_pos.mpr hKpos]
    have hx₂_le : x₂ ≤ M + 1 := by
      linarith only [hx_sub, hleM, inv_le_one_of_one_le₀ (by exact_mod_cast K.pos : (1 : ℝ) ≤ K)]
    obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope R.d hx_lt
      (R.continuousOn_d.mono fun _ ht ↦ hx₁.le.trans ht.1)
      (fun _ ht ↦ (R.differentiableAt_d (hx₁.trans ht.1)).differentiableWithinAt)
    have hc_pos : 0 < c := hx₁.trans hc.1
    have hdw : deriv R.d c = derivWithin R.d (Set.Ici 0) c :=
      ((R.differentiableAt_d hc_pos).hasDerivAt.hasDerivWithinAt.derivWithin
        (uniqueDiffOn_Ici 0 c hc_pos.le)).symm
    have hd_sub : R.d x₂ - R.d x₁ ≤ D * (K : ℝ)⁻¹ := hx_sub ▸ (div_le_iff₀ (sub_pos.mpr hx_lt)).mp
      (hslope ▸ ((hdw ▸ hD₀ ⟨c, ⟨hc_pos.le, hc.2.le.trans hx₂_le⟩, rfl⟩).trans (le_max_left D₀ 0)))
    rw [R.muRate_def, R.muRate_def, ← mul_sub]
    exact (mul_le_mul_of_nonneg_left hd_sub hKpos.le).trans_eq (by field_simp [hKpos.ne'])
  have herr_le : Real.sqrt (R.lambdaRate K n) *
      (Real.sqrt (R.muRate K (n + 1)) - Real.sqrt (R.muRate K n)) ≤
      (1 / 2 : ℝ) * Real.sqrt ratio0 * D := by
    have hdiff_sqrt : Real.sqrt (R.muRate K (n + 1)) - Real.sqrt (R.muRate K n) ≤
        (R.muRate K (n + 1) - R.muRate K n) / (2 * Real.sqrt (R.muRate K n)) := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith only [Real.sqrt_le_sqrt hmu_mono, Real.sq_sqrt (R.muRate_pos K (n + 1)).le,
        Real.sq_sqrt hm_pos.le]
    have hrat_sqrt : Real.sqrt (R.lambdaRate K n) / Real.sqrt (R.muRate K n) ≤ Real.sqrt ratio0 :=
      Real.sqrt_div hl_pos.le _ ▸ Real.sqrt_le_sqrt (R.lambdaRate_div_muRate_le_ratio0 K n)
    linarith only [mul_le_mul_of_nonneg_left hdiff_sqrt (Real.sqrt_nonneg (R.lambdaRate K n)),
      mul_le_mul (mul_le_mul_of_nonneg_left hrat_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 2))
        hmu_diff (sub_nonneg.mpr hmu_mono) (by positivity),
      show Real.sqrt (R.lambdaRate K n) *
        ((R.muRate K (n + 1) - R.muRate K n) / (2 * Real.sqrt (R.muRate K n))) =
        (1 / 2 : ℝ) * (Real.sqrt (R.lambdaRate K n) / Real.sqrt (R.muRate K n)) *
          (R.muRate K (n + 1) - R.muRate K n) by ring]
  have hsq_eq : (Real.sqrt (R.lambdaRate K n) - Real.sqrt (R.muRate K n)) ^ 2 =
      (K : ℝ) * (Real.sqrt (R.b ((n : ℝ) / K)) - Real.sqrt (R.d ((n : ℝ) / K))) ^ 2 := by
    rw [R.lambdaRate_def, R.muRate_def, Real.sqrt_mul hKpos.le, Real.sqrt_mul hKpos.le, ← mul_sub,
      mul_pow, Real.sq_sqrt hKpos.le]
  linarith only [hV_ge, herr_le, hsq_eq]

private lemma exists_sq_sqrt_sub_ge_quad {δ₁ M : ℝ} (hδ₁ : 0 < δ₁) (hδ₁_lt : δ₁ < R.xStar)
    (hM : R.xStar < M) :
    ∃ c > (0 : ℝ), ∀ x ∈ Set.Icc δ₁ M,
      c * (x - R.xStar) ^ 2 ≤ (Real.sqrt (R.b x) - Real.sqrt (R.d x)) ^ 2 := by
  let f : ℝ → ℝ := fun x ↦ Real.sqrt (R.b x) - Real.sqrt (R.d x)
  let L : ℝ := -R.rate1 / (2 * Real.sqrt (R.b R.xStar))
  have hbx : 0 < R.b R.xStar := R.b_pos R.xStar_pos
  have hf_deriv : HasDerivAt f L R.xStar := by
    have h1 := ((R.differentiableAt_b R.xStar_pos).hasDerivAt.sqrt hbx.ne').sub
      ((R.differentiableAt_d R.xStar_pos).hasDerivAt.sqrt (R.b_eq_d_xStar ▸ hbx).ne')
    convert h1 using 1; dsimp only [L]; rw [R.rate1_def, R.b_eq_d_xStar]; ring
  let g : ℝ → ℝ := fun x ↦ if x = R.xStar then L ^ 2 else (f x) ^ 2 / (x - R.xStar) ^ 2
  have hsub : Set.Icc δ₁ M ⊆ Set.Ici 0 := fun _ hx ↦ (hδ₁.trans_le hx.1).le
  have hg_cont : ContinuousOn g (Set.Icc δ₁ M) := fun x hx ↦ by
    by_cases hxe : x = R.xStar
    · subst hxe; refine (continuousAt_iff_punctured_nhds.mpr ?_).continuousWithinAt
      simp only [g, ↓reduceIte]
      refine ((hasDerivAt_iff_tendsto_slope.mp hf_deriv).pow 2).congr'
        (eventually_nhdsWithin_iff.mpr (Eventually.of_forall fun y (hy : y ≠ R.xStar) ↦ by
          simp only [slope_def_field, f, R.b_eq_d_xStar, sub_self, sub_zero, div_pow, hy,
            ↓reduceIte]))
    · have hcw : ContinuousWithinAt (fun y ↦ (f y) ^ 2 / (y - R.xStar) ^ 2) (Set.Icc δ₁ M) x :=
        ((((R.continuousOn_b x (hsub hx)).mono hsub).sqrt.sub
          (((R.continuousOn_d x (hsub hx)).mono hsub).sqrt)).pow 2).div
          ((continuousWithinAt_id.sub continuousWithinAt_const).pow 2)
          (pow_ne_zero 2 (sub_ne_zero.mpr hxe))
      exact hcw.congr_of_eventuallyEq (Filter.eventually_of_mem
        (nhdsWithin_le_nhds (isOpen_ne.mem_nhds hxe)) fun y (hy : y ≠ R.xStar) ↦ by
          simp only [g, hy, ↓reduceIte]) (by simp only [g, hxe, ↓reduceIte])
  obtain ⟨xm, hxm, hmin⟩ := isCompact_Icc.exists_isMinOn
    (Set.nonempty_Icc.mpr (hδ₁_lt.le.trans hM.le)) hg_cont
  have hgx_pos : 0 < g xm := by
    by_cases hxe : xm = R.xStar
    · simp only [g, hxe, ↓reduceIte]
      exact sq_pos_of_ne_zero (div_ne_zero (neg_ne_zero.mpr R.rate1_pos.ne') (by positivity))
    · simp only [g, hxe, ↓reduceIte]; have hx_pos : 0 < xm := hδ₁.trans_le hxm.1
      refine div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr fun heq ↦ ?_))
        (sq_pos_of_ne_zero (sub_ne_zero.mpr hxe))
      have hsq := congrArg (· ^ 2) heq
      rw [Real.sq_sqrt (R.b_pos hx_pos).le, Real.sq_sqrt (R.d_pos hx_pos).le] at hsq
      exact hxe (R.xStar_unique xm hx_pos hsq)
  refine ⟨g xm, hgx_pos, fun x hx ↦ ?_⟩
  by_cases hxe : x = R.xStar
  · simp [hxe, R.b_eq_d_xStar]
  · have hm : g xm ≤ g x := hmin hx
    exact (le_div_iff₀ (sq_pos_of_ne_zero (sub_ne_zero.mpr hxe))).mp
      (by simpa only [g, hxe, ↓reduceIte] using hm)

private lemma exists_potentialV_ge_quad_on_Icc {δ₁ M : ℝ} (hδ₁ : 0 < δ₁) (hδ₁_lt : δ₁ < R.xStar)
    (hM : R.xStar < M) :
    ∃ c > (0 : ℝ), ∃ E ≥ (0 : ℝ), ∀ (K n : ℕ+), 1 < n → δ₁ * K ≤ n → (n : ℝ) ≤ M * K →
      c * ((n : ℝ) - (K : ℝ) * R.xStar) ^ 2 / K - E ≤ R.potentialV K n := by
  obtain ⟨c, hc, hquad⟩ := R.exists_sq_sqrt_sub_ge_quad hδ₁ hδ₁_lt hM
  obtain ⟨E, hE, hV⟩ := R.exists_potentialV_ge_sq_sqrt_sub_const M
  refine ⟨c, hc, E, hE, fun K n h1n hlo hhi ↦ ?_⟩
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr K.pos
  have hx_mem : (n : ℝ) / K ∈ Set.Icc δ₁ M :=
    ⟨(le_div_iff₀ hKpos).mpr hlo, (div_le_iff₀ hKpos).mpr hhi⟩
  have h2 := mul_le_mul_of_nonneg_left (hquad ((n : ℝ) / K) hx_mem) hKpos.le
  rw [show (K : ℝ) * (c * ((n : ℝ) / K - R.xStar) ^ 2) =
    c * ((n : ℝ) - (K : ℝ) * R.xStar) ^ 2 / K by field_simp [hKpos.ne']] at h2
  linarith only [hV K n h1n hx_mem.2, h2]

private lemma exists_left_zone_potentialV_and_ratio :
    ∃ δ₁ ∈ Set.Ioo (0 : ℝ) (R.xStar / 2), ∃ M₀ : ℕ, 2 ≤ M₀ ∧ ∃ g₁ > (0 : ℝ), ∃ U₀ > (0 : ℝ),
      ∀ (K n : ℕ+), M₀ ≤ (n : ℕ) → (n : ℝ) / K ≤ δ₁ →
        g₁ * n ≤ R.potentialV K n ∧ Real.sqrt (R.lambdaRate K (n - 1) * R.muRate K n) ≤ U₀ * n := by
  let b0 : ℝ := derivWithin R.b (Set.Ici 0) 0; let d0 : ℝ := derivWithin R.d (Set.Ici 0) 0
  have hb0 := R.derivWithin_b_zero_pos; have hd0 := R.derivWithin_d_zero_pos
  have hdb : d0 < b0 := R.d_deriv0_lt_b_deriv0; let m0 : ℝ := (b0 + d0) / 2
  have hgap : 0 < Real.sqrt b0 - Real.sqrt m0 := sub_pos.mpr (Real.sqrt_lt_sqrt
    (by dsimp only [m0]; linarith only [hb0, hd0]) (by dsimp only [m0]; linarith only [hdb]))
  let g0 : ℝ := (Real.sqrt b0 - Real.sqrt m0) ^ 2; have hg0 : 0 < g0 := sq_pos_of_pos hgap
  obtain ⟨δ, hδ, hsd_lt⟩ := Metric.continuousWithinAt_iff.mp (R.continuousOn_slope_d 0 le_rfl)
    ((b0 - d0) / 2) (by linarith only [hdb])
  obtain ⟨E, hE, hV⟩ := R.exists_potentialV_ge_sq_sqrt_sub_const R.xStar
  let δ₁ : ℝ := min (R.xStar / 4) (δ / 2)
  have hδ₁_lt : δ₁ < R.xStar / 2 := (min_le_left _ _).trans_lt (by linarith [R.xStar_pos])
  let M₀ : ℕ := max 2 (Nat.ceil (2 * E / g0) + 1); let U₀ : ℝ := slope0 R.b R.xStar
  have hU₀_pos : 0 < U₀ := R.slope_b_pos R.xStar R.xStar_pos.le
  refine ⟨δ₁, ⟨lt_min (by linarith [R.xStar_pos]) (half_pos hδ), hδ₁_lt⟩, M₀, le_max_left _ _,
    g0 / 2, half_pos hg0, U₀, hU₀_pos, fun K n hnM hxle ↦ ?_⟩
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr K.pos
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr n.pos
  have h1n : (1 : ℕ+) < n := by change 1 < (n : ℕ); have : 2 ≤ M₀ := le_max_left _ _; omega
  have hx : 0 < (n : ℝ) / K := div_pos hnpos hKpos
  have hx_xS : (n : ℝ) / K ≤ R.xStar := hxle.trans (by linarith [hδ₁_lt, R.xStar_pos])
  have hsd_m0 : slope0 R.d ((n : ℝ) / K) ≤ m0 := by
    have h1 := hsd_lt hx.le (by rw [Real.dist_eq, sub_zero, abs_of_pos hx]
                                linarith [min_le_right (R.xStar / 4) (δ / 2)])
    rw [Real.dist_eq, slope0_zero] at h1; dsimp only [m0]; linarith [(abs_sub_le_iff.mp h1.le).1]
  have hsb_lo : b0 ≤ slope0 R.b ((n : ℝ) / K) := by
    simpa only [slope0_zero] using R.slope_b_mono le_rfl hx.le hx.le
  have hsqrt_ge : Real.sqrt ((n : ℝ) / K) * (Real.sqrt b0 - Real.sqrt m0) ≤
      Real.sqrt (R.b ((n : ℝ) / K)) - Real.sqrt (R.d ((n : ℝ) / K)) := by
    rw [R.b_eqOn_mul_slope0 hx.le, R.d_eqOn_mul_slope0 hx.le, Real.sqrt_mul hx.le,
      Real.sqrt_mul hx.le, ← mul_sub]
    exact mul_le_mul_of_nonneg_left (sub_le_sub (Real.sqrt_le_sqrt hsb_lo)
      (Real.sqrt_le_sqrt hsd_m0)) (Real.sqrt_nonneg _)
  have hsq_ge : g0 * n ≤
      (K : ℝ) * (Real.sqrt (R.b ((n : ℝ) / K)) - Real.sqrt (R.d ((n : ℝ) / K))) ^ 2 := by
    have hsq := pow_le_pow_left₀ (mul_nonneg (Real.sqrt_nonneg _) hgap.le) hsqrt_ge 2
    rw [mul_pow, Real.sq_sqrt hx.le] at hsq
    linarith only [mul_le_mul_of_nonneg_left hsq hKpos.le,
      show (K : ℝ) * ((n : ℝ) / K * g0) = g0 * n by field_simp [hKpos.ne']]
  have hE_le : E ≤ (g0 / 2) * n := by
    have hnat : Nat.ceil (2 * E / g0) ≤ (n : ℕ) := by
      have := le_trans (le_max_right 2 (Nat.ceil (2 * E / g0) + 1)) hnM; omega
    linarith only [(div_le_iff₀ hg0).mp ((Nat.le_ceil _).trans (by exact_mod_cast hnat) :
      2 * E / g0 ≤ (n : ℝ))]
  refine ⟨by linarith only [hV K n h1n hx_xS, hsq_ge, hE_le], ?_⟩
  have hsb_U0 : slope0 R.b ((n : ℝ) / K) ≤ U₀ := R.slope_b_mono hx.le R.xStar_pos.le hx_xS
  have hlam_le : R.lambdaRate K n ≤ U₀ * n := by
    rw [R.lambdaRate_def, R.b_eqOn_mul_slope0 hx.le, ← mul_assoc, mul_div_cancel₀ _ hKpos.ne',
      mul_comm U₀]; exact mul_le_mul_of_nonneg_left hsb_U0 hnpos.le
  have hmu_le : R.muRate K n ≤ U₀ * n := by
    rw [R.muRate_def, R.d_eqOn_mul_slope0 hx.le, ← mul_assoc, mul_div_cancel₀ _ hKpos.ne',
      mul_comm U₀]; exact mul_le_mul_of_nonneg_left
      (by dsimp only [m0] at hsd_m0; linarith only [hsd_m0, hdb, hsb_lo, hsb_U0]) hnpos.le
  have hlam_pred : R.lambdaRate K (n - 1) ≤ R.lambdaRate K n :=
    R.lambdaRate_mono K (by rw [← PNat.coe_le_coe, pnat_sub_one_valC h1n]; exact Nat.sub_le _ _)
  exact (Real.sqrt_le_sqrt (by
    nlinarith only [hlam_pred, hlam_le, hmu_le, R.lambdaRate_pos K (n - 1),
      R.muRate_pos K n])).trans_eq (Real.sqrt_sq (mul_nonneg hU₀_pos.le hnpos.le))

end PotentialLowerBounds

/-! ### 1. Uniform Middle-Zone Eigenvector Decay (Proposition `\label{strucvp}`) -/

section MiddleZoneDecay

private lemma gap_sq_div_K_ge {K : ℕ+} {x : ℝ}
    (hgap : (1 / 2 : ℝ) * (K : ℝ) ^ ((2 : ℝ) / 3) * Real.log K ≤ (K : ℝ) * R.xStar - x) :
    (1 / 4 : ℝ) * (K : ℝ) ^ ((1 : ℝ) / 3) * (Real.log K) ^ 2 ≤ (x - (K : ℝ) * R.xStar) ^ 2 / K := by
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr K.pos
  have hlog0 : 0 ≤ Real.log (K : ℝ) := Real.log_nonneg (by exact_mod_cast K.pos)
  have hsq1 : ((1 / 2 : ℝ) * (K : ℝ) ^ ((2 : ℝ) / 3) * Real.log K) ^ 2 ≤
      (x - (K : ℝ) * R.xStar) ^ 2 := by
    have h1 := pow_le_pow_left₀ (by positivity) hgap 2
    rwa [show ((K : ℝ) * R.xStar - x) ^ 2 = (x - (K : ℝ) * R.xStar) ^ 2 by ring] at h1
  have hpow : ((K : ℝ) ^ ((2 : ℝ) / 3)) ^ 2 / K = (K : ℝ) ^ ((1 : ℝ) / 3) := by
    rw [← Real.rpow_natCast ((K : ℝ) ^ ((2 : ℝ) / 3)) 2, ← Real.rpow_mul hKpos.le,
      ← Real.rpow_sub_one hKpos.ne']; norm_num
  refine (show (1 / 4 : ℝ) * (K : ℝ) ^ ((1 : ℝ) / 3) * (Real.log K) ^ 2 =
    ((1 / 2 : ℝ) * (K : ℝ) ^ ((2 : ℝ) / 3) * Real.log K) ^ 2 / K by rw [← hpow]; ring).le.trans
    (div_le_div_of_nonneg_right hsq1 hKpos.le)

private lemma calLK_norm_subharmonic (K : ℕ+) {ρ : ℝ} {φ : (R.calLK K).domain}
    (heig : R.calLK K φ = (-ρ : ℂ) • (φ : l2Seq)) {kp : ℕ+} (h1kp : 1 < kp)
    (hB_pos : 0 < R.lambdaRate K kp + R.muRate K kp - ρ) :
    (R.lambdaRate K kp + R.muRate K kp - ρ) * ‖(φ : l2Seq) kp‖ ≤
      Real.sqrt (R.lambdaRate K (kp - 1) * R.muRate K kp) * ‖(φ : l2Seq) (kp - 1)‖ +
      Real.sqrt (R.lambdaRate K kp * R.muRate K (kp + 1)) * ‖(φ : l2Seq) (kp + 1)‖ := by
  have hpt := congrArg (fun v : l2Seq ↦ v kp) heig
  simp only [R.calLK_apply, R.formalLK_of_one_lt K _ h1kp, lp.coeFn_smul, Pi.smul_apply,
    smul_eq_mul] at hpt
  have htri := (congrArg norm (show ((R.lambdaRate K kp + R.muRate K kp - ρ : ℝ) : ℂ) *
      (φ : l2Seq) kp =
      (Real.sqrt (R.lambdaRate K kp * R.muRate K (kp + 1)) : ℂ) * (φ : l2Seq) (kp + 1) +
      (Real.sqrt (R.lambdaRate K (kp - 1) * R.muRate K kp) : ℂ) * (φ : l2Seq) (kp - 1) by
        rw [Complex.ofReal_sub]; linear_combination -hpt)).le.trans (norm_add_le _ _)
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hB_pos,
    abs_of_nonneg (Real.sqrt_nonneg _)] at htri; linarith only [htri]

/-- **Proposition `\label{strucvp}` (Section 4).** For every $\eta > 0$, there exist $a > 0$ and
$K_0 \in \mathbb{Z}_{>0}$ such that for all $K \ge K_0$, every real $\rho < \eta$, and every
normalized eigenvector $\phi \in \mathrm{Dom}(\mathcal{L}_K)$ with
$\mathcal{L}_K \phi = -\rho \phi$,
$$\|\phi(n)\| \le e^{-a (\log K)^2} \qquad (n_\ell(K) \le n \le n_r(K)).$$ -/
theorem strucvp_bound {η : ℝ} (hη : 0 < η) :
    ∃ a > (0 : ℝ), ∃ K₀ : ℕ+, ∀ (K : ℕ+), K₀ ≤ K → ∀ {ρ : ℝ}, ρ < η →
      ∀ (φ : (R.calLK K).domain), ‖(φ : l2Seq)‖ = 1 →
        R.calLK K φ = (-ρ : ℂ) • (φ : l2Seq) →
        ∀ n : ℕ+, nLeft K ≤ (n : ℕ) → (n : ℕ) ≤ R.nRight K →
          ‖(φ : l2Seq) n‖ ≤ Real.exp (-a * (Real.log (K : ℝ)) ^ 2) := by
  obtain ⟨δ₁, ⟨hδ₁_pos, hδ₁_lt⟩, M₀, hM₀_ge2, g₁, hg₁, U₀, hU₀, hleft_zone⟩ :=
    R.exists_left_zone_potentialV_and_ratio
  obtain ⟨c_q, hc_q, E_q, hE_q, hquad_zone⟩ := R.exists_potentialV_ge_quad_on_Icc hδ₁_pos
    (hδ₁_lt.trans (half_lt_self R.xStar_pos)) (lt_add_one R.xStar)
  let r : ℝ := (1 + g₁ / (2 * U₀))⁻¹; have hr_pos : 0 < r := inv_pos.mpr (by positivity)
  have hlog_r_neg : Real.log r < 0 := Real.log_neg hr_pos
    (inv_lt_one_of_one_lt₀ (by linarith [div_pos hg₁ (by positivity : (0 : ℝ) < 2 * U₀)]))
  let U₁ : ℝ := Real.sqrt (R.b R.xStar * R.d (R.xStar + 1))
  have hU₁_pos : 0 < U₁ :=
    Real.sqrt_pos.mpr (mul_pos (R.b_pos R.xStar_pos) (R.d_pos (by linarith [R.xStar_pos])))
  let c' : ℝ := c_q / (2 * U₁); have hc'_pos : 0 < c' := by positivity
  let a : ℝ := min ((-Real.log r) / 4) (c' / 32)
  have hev_tK : ∀ᶠ K : ℕ+ in atTop,
      (c' / 4) * ((Real.log (K : ℝ)) ^ 2 / (K : ℝ) ^ ((2 : ℝ) / 3)) ≤ 1 :=
    (((by simpa only [Function.comp_def, mul_zero] using
      (tendsto_log_sq_div_rpow_two_thirds.comp tendsto_pnat_coe_realC).const_mul (c' / 4) :
        Tendsto (fun K : ℕ+ ↦ (c' / 4) * ((Real.log (K : ℝ)) ^ 2 / (K : ℝ) ^ ((2 : ℝ) / 3)))
          atTop (𝓝 0)).eventually (Iio_mem_nhds one_pos)).mono fun _ h ↦ h.le)
  have ht13 : Tendsto (fun x : ℝ ↦ x ^ ((1 : ℝ) / 3) * (Real.log x) ^ 2) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).atTop_mul_atTop₀
      (by simpa only [sq] using Real.tendsto_log_atTop.atTop_mul_atTop₀ Real.tendsto_log_atTop)
  obtain ⟨K₀, hK₀⟩ := (R.eventually_nLeft_lt_nRight.and
    ((tendsto_nLeft_atTop.eventually
      (eventually_ge_atTop (max (2 * M₀ + 4) (2 * Nat.ceil (2 * η / g₁) + 4)))).and
    (((eventually_nLeft_div_K_lt hδ₁_pos).mono fun _ h ↦ h.le).and
    ((R.eventually_nRight_div_K_tendsto.eventually
      (Ioi_mem_nhds (hδ₁_lt.trans (half_lt_self R.xStar_pos)))).and
    (((Real.tendsto_log_atTop.comp tendsto_pnat_coe_realC).eventually (eventually_ge_atTop 2)).and
    (((((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 2 / 3)).atTop_mul_atTop₀
      Real.tendsto_log_atTop).comp tendsto_pnat_coe_realC).eventually (eventually_ge_atTop 8)).and
    (((ht13.comp tendsto_pnat_coe_realC).eventually
      (eventually_gt_atTop (8 * (E_q + η) / c_q))).and hev_tK))))))).exists_forall_of_atTop
  refine ⟨a, lt_min (by linarith only [hlog_r_neg]) (by positivity), K₀,
    fun K hK ρ hρ φ hnorm heig n hnL hnR ↦ ?_⟩
  obtain ⟨⟨_, hnL_lt_nR, _⟩, hnL_big, hnL_div, hnR_div, hlog_ge2, hK23_ge8, hK13_gt, htK_le1⟩ :=
    hK₀ K hK
  dsimp only [Function.comp_apply] at hlog_ge2 hK23_ge8 hK13_gt
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr K.pos
  have hK_xStar : (K : ℝ) ^ ((2 : ℝ) / 3) * Real.log (K : ℝ) ≤ (K : ℝ) * R.xStar := by
    have hpos : (0 : ℝ) < (R.nRight K : ℝ) := by
      nlinarith only [(lt_div_iff₀ hKpos).mp hnR_div, hδ₁_pos, hKpos]
    by_contra! hgt
    have hz : R.nRight K = 0 := R.nRight_def K ▸ Nat.floor_eq_zero.mpr (by linarith only [hgt])
    rw [hz, Nat.cast_zero] at hpos; exact lt_irrefl _ hpos
  let n₁ : ℕ := nLeft K / 2
  let arg₂ : ℝ := (K : ℝ) * R.xStar - (1 / 2 : ℝ) * (K : ℝ) ^ ((2 : ℝ) / 3) * Real.log (K : ℝ)
  let n₂ : ℕ := Nat.floor arg₂
  have hn₁_ge_M0 : M₀ ≤ n₁ := by
    have : 2 * M₀ + 4 ≤ nLeft K := le_trans (le_max_left _ _) hnL_big; dsimp only [n₁]; omega
  have hn₁_lt_nL : n₁ + 1 ≤ nLeft K := by dsimp only [n₁]; omega
  have hn₂_le_arg : (n₂ : ℝ) ≤ arg₂ :=
    Nat.floor_le (by dsimp only [arg₂]; linarith only [hK23_ge8, hK_xStar])
  have hn₂_gt_arg : arg₂ - 1 < (n₂ : ℝ) := Nat.sub_one_lt_floor _
  have hnR_le_arg : (R.nRight K : ℝ) ≤ (K : ℝ) * R.xStar - (K : ℝ) ^ ((2 : ℝ) / 3) * Real.log K :=
    R.nRight_def K ▸ Nat.floor_le (by linarith only [hK_xStar])
  have hnR2_le_n2 : R.nRight K + 2 ≤ n₂ := by
    have : ((R.nRight K + 2 : ℕ) : ℝ) < (n₂ : ℝ) := by
      push_cast; dsimp only [arg₂] at hn₂_gt_arg; linarith only [hnR_le_arg, hn₂_gt_arg, hK23_ge8]
    exact_mod_cast this.le
  have hη_n1 : 2 * η ≤ g₁ * (n₁ : ℝ) := by
    have h1 : 2 * Nat.ceil (2 * η / g₁) + 4 ≤ nLeft K := le_trans (le_max_right _ _) hnL_big
    linarith only [(div_le_iff₀ hg₁).mp ((Nat.le_ceil _).trans
      (by exact_mod_cast (by dsimp only [n₁]; omega : Nat.ceil _ ≤ n₁)) : 2 * η / g₁ ≤ (n₁ : ℝ))]
  have hcq_big : 2 * (E_q + η) < c_q * ((1 / 4 : ℝ) * (K : ℝ) ^ ((1 : ℝ) / 3) * (Real.log K) ^ 2) :=
    by linarith only [(div_lt_iff₀ hc_q).mp hK13_gt]
  have hV_gt_η : ∀ (k : ℕ) (hk1 : n₁ + 1 ≤ k), k ≤ n₂ - 1 → η < R.potentialV K ⟨k, by omega⟩ := by
    intro k hk1 hk2; let kp : ℕ+ := ⟨k, by omega⟩
    by_cases hsmall : (k : ℝ) / K ≤ δ₁
    · have hge := (hleft_zone K kp (by change M₀ ≤ k; omega) hsmall).1
      have hnk : (n₁ : ℝ) < (kp : ℝ) := by exact_mod_cast (by omega : n₁ < k)
      change η < R.potentialV K kp; nlinarith only [hge, hnk, hη_n1, hg₁, hη]
    · push Not at hsmall; dsimp only [arg₂] at hn₂_le_arg
      have hkn2 : (kp : ℝ) ≤ (n₂ : ℝ) := by exact_mod_cast (by omega : k ≤ n₂)
      have hq := hquad_zone K kp (by change 1 < k; omega) ((lt_div_iff₀ hKpos).mp hsmall).le
        (by linarith only [hkn2, hn₂_le_arg, hK23_ge8, hKpos])
      have hsq := R.gap_sq_div_K_ge (K := K) (x := (kp : ℝ)) (by linarith only [hkn2, hn₂_le_arg])
      have hcq_ge : c_q * ((1 / 4 : ℝ) * (K : ℝ) ^ ((1 : ℝ) / 3) * (Real.log K) ^ 2) ≤
          c_q * ((kp : ℝ) - (K : ℝ) * R.xStar) ^ 2 / K :=
        mul_div_assoc c_q _ _ ▸ mul_le_mul_of_nonneg_left hsq hc_q.le
      linarith only [hq, hcq_ge, hcq_big, hE_q, hη]
  let u : ℕ → ℝ := fun k ↦ if h : 0 < k then ‖(φ : l2Seq) ⟨k, h⟩‖ else 0
  let A : ℕ → ℝ := fun k ↦
    if h : 1 < k then Real.sqrt (R.lambdaRate K (⟨k, by omega⟩ - 1) * R.muRate K ⟨k, by omega⟩)
    else 0
  let C : ℕ → ℝ := fun k ↦
    if h : 0 < k then Real.sqrt (R.lambdaRate K ⟨k, h⟩ * R.muRate K (⟨k, h⟩ + 1)) else 0
  let B : ℕ → ℝ := fun k ↦ if h : 0 < k then R.lambdaRate K ⟨k, h⟩ + R.muRate K ⟨k, h⟩ - ρ else 0
  let tK : ℝ := (c' / 4) * ((Real.log (K : ℝ)) ^ 2 / (K : ℝ) ^ ((2 : ℝ) / 3))
  let qK : ℝ := Real.exp (-(tK / 2)); have htK_nonneg : 0 ≤ tK := by positivity
  have hrec_u : ∀ k, n₁ + 1 ≤ k → k ≤ n₂ - 1 → B k * u k ≤ A k * u (k - 1) + C k * u (k + 1) := by
    intro k hk1 hk2; have ⟨h1k, h0k, h0m, h0p⟩ : 1 < k ∧ 0 < k ∧ 0 < k - 1 ∧ 0 < k + 1 := by omega
    let kp : ℕ+ := ⟨k, h0k⟩; have h1kp : (1 : ℕ+) < kp := h1k
    have hV := hV_gt_η k hk1 hk2; rw [R.potentialV_of_one_lt K h1kp] at hV
    have hsub1 : (⟨k - 1, h0m⟩ : ℕ+) = kp - 1 :=
      Subtype.ext (by change k - 1 = ((kp - 1 : ℕ+) : ℕ); rw [pnat_sub_one_valC h1kp]; rfl)
    have hadd1 : (⟨k + 1, h0p⟩ : ℕ+) = kp + (1 : ℕ+) := PNat.eq rfl
    simp only [A, C, B, u, h1k, h0k, h0m, h0p, ↓reduceDIte, hsub1, hadd1]
    exact R.calLK_norm_subharmonic K heig h1kp (by
      linarith only [hV, hρ, Real.sqrt_nonneg (R.lambdaRate K kp * R.muRate K (kp + 1)),
        Real.sqrt_nonneg (R.lambdaRate K (kp - 1) * R.muRate K kp)])
  have hleft_ratio : ∀ k, n₁ + 1 ≤ k → k ≤ nLeft K → A k / (B k - C k) ≤ r := by
    intro k hk1 hk2; have ⟨h1k, h0k⟩ : 1 < k ∧ 0 < k := by omega
    let kp : ℕ+ := ⟨k, h0k⟩
    obtain ⟨hV_ge, hA_le⟩ := hleft_zone K kp (by change M₀ ≤ k; omega)
      ((div_le_div_of_nonneg_right (by exact_mod_cast hk2) hKpos.le).trans hnL_div)
    have hη_le : η ≤ (g₁ / 2) * (kp : ℝ) := by
      have hnk : (n₁ : ℝ) ≤ (kp : ℝ) := by exact_mod_cast (by omega : n₁ ≤ k)
      nlinarith only [hη_n1, hnk, hg₁]
    have hA_pos : 0 < Real.sqrt (R.lambdaRate K (kp - 1) * R.muRate K kp) :=
      Real.sqrt_pos.mpr (mul_pos (R.lambdaRate_pos _ _) (R.muRate_pos _ _))
    have hBC : B k - C k =
        Real.sqrt (R.lambdaRate K (kp - 1) * R.muRate K kp) + (R.potentialV K kp - ρ) := by
      simp only [B, C, h0k, ↓reduceDIte]
      rw [R.potentialV_of_one_lt K (show (1 : ℕ+) < kp from h1k)]; ring
    simp only [A, h1k, ↓reduceDIte]; rw [hBC, div_le_iff₀ (by
      nlinarith only [hA_pos, hV_ge, hη_le, hρ, hg₁, (Nat.cast_pos.mpr kp.pos : (0 : ℝ) < kp)])]
    have hrat_ge : (g₁ / (2 * U₀)) * Real.sqrt (R.lambdaRate K (kp - 1) * R.muRate K kp) ≤
        R.potentialV K kp - ρ := by
      have h1 : (g₁ / (2 * U₀)) * (U₀ * (kp : ℝ)) = (g₁ / 2) * (kp : ℝ) := by field_simp [hU₀.ne']
      linarith only [h1, mul_le_mul_of_nonneg_left hA_le (by positivity : (0 : ℝ) ≤ g₁ / (2 * U₀)),
        hV_ge, hη_le, hρ]
    nlinarith only [hr_pos, (inv_mul_cancel₀ (by positivity) : r * (1 + g₁ / (2 * U₀)) = 1),
      hrat_ge, hA_pos]
  have hright_ratio : ∀ k, R.nRight K + 1 ≤ k → k ≤ n₂ - 1 → C k / (B k - A k) ≤ qK := by
    intro k hk1 hk2; have ⟨h1k, h0k⟩ : 1 < k ∧ 0 < k := by omega
    let kp : ℕ+ := ⟨k, h0k⟩; dsimp only [arg₂] at hn₂_le_arg
    have hkn2 : (kp : ℝ) ≤ (n₂ : ℝ) := by exact_mod_cast (by omega : k ≤ n₂)
    have hq := hquad_zone K kp (show (1 : ℕ+) < kp from h1k)
      (by have h2 : (R.nRight K : ℝ) ≤ (kp : ℝ) := by exact_mod_cast (by omega : R.nRight K ≤ k)
          linarith only [(lt_div_iff₀ hKpos).mp hnR_div, h2])
      (by linarith only [hkn2, hn₂_le_arg, hK23_ge8, hKpos])
    have hsq := R.gap_sq_div_K_ge (K := K) (x := (kp : ℝ)) (by linarith only [hkn2, hn₂_le_arg])
    have hV_sub_ge : (c_q / 2) * ((1 / 4 : ℝ) * (K : ℝ) ^ ((1 : ℝ) / 3) * (Real.log K) ^ 2) ≤
        R.potentialV K kp - ρ := by
      linarith only [hq, hcq_big, mul_le_mul_of_nonneg_left hsq hc_q.le, hρ,
        show c_q * (((kp : ℝ) - (K : ℝ) * R.xStar) ^ 2 / K) =
          c_q * ((kp : ℝ) - (K : ℝ) * R.xStar) ^ 2 / K by ring,
        show (c_q / 2) * ((1 / 4 : ℝ) * (K : ℝ) ^ ((1 : ℝ) / 3) * (Real.log K) ^ 2) =
          (c_q * ((1 / 4 : ℝ) * (K : ℝ) ^ ((1 : ℝ) / 3) * (Real.log K) ^ 2)) / 2 by ring]
    have hC_le : Real.sqrt (R.lambdaRate K kp * R.muRate K (kp + 1)) ≤ U₁ * K := by
      have hk_le : (kp : ℝ) / K ≤ R.xStar :=
        (div_le_iff₀ hKpos).mpr (by linarith only [hkn2, hn₂_le_arg, hK23_ge8])
      have hk1_le : ((kp + 1 : ℕ+) : ℝ) / K ≤ R.xStar + 1 := by
        simp only [PNat.add_coe, PNat.val_ofNat, Nat.cast_add, Nat.cast_one, add_div]
        linarith only [hk_le, div_le_one_of_le₀ (by exact_mod_cast K.pos : (1 : ℝ) ≤ K) hKpos.le]
      have hb_le : R.lambdaRate K kp ≤ (K : ℝ) * R.b R.xStar := R.lambdaRate_def K kp ▸
        mul_le_mul_of_nonneg_left (R.b_mono (div_nonneg (Nat.cast_nonneg _) hKpos.le)
          R.xStar_pos.le hk_le) hKpos.le
      have hd_le : R.muRate K (kp + 1) ≤ (K : ℝ) * R.d (R.xStar + 1) := R.muRate_def K (kp + 1) ▸
        mul_le_mul_of_nonneg_left (R.d_mono (div_nonneg (Nat.cast_nonneg _) hKpos.le)
          (Set.mem_Ici.mpr (by linarith [R.xStar_pos])) hk1_le) hKpos.le
      have hU1sq : U₁ ^ 2 = R.b R.xStar * R.d (R.xStar + 1) :=
        Real.sq_sqrt (mul_pos (R.b_pos R.xStar_pos) (R.d_pos (by linarith [R.xStar_pos]))).le
      exact (Real.sqrt_le_sqrt ((mul_le_mul hb_le hd_le (R.muRate_pos _ _).le
        (mul_nonneg hKpos.le (R.b_pos R.xStar_pos).le)).trans_eq
        (by rw [mul_pow, hU1sq]; ring))).trans_eq (Real.sqrt_sq (by positivity))
    have htK_C : tK * Real.sqrt (R.lambdaRate K kp * R.muRate K (kp + 1)) ≤
        R.potentialV K kp - ρ := by
      have hpow_eq : (K : ℝ) ^ ((1 : ℝ) / 3) = (K : ℝ) / (K : ℝ) ^ ((2 : ℝ) / 3) := by
        rw [eq_div_iff (Real.rpow_pos_of_pos hKpos _).ne', ← Real.rpow_add hKpos]; norm_num
      have htK_eq : tK * (U₁ * K) =
          (c_q / 2) * ((1 / 4 : ℝ) * (K : ℝ) ^ ((1 : ℝ) / 3) * (Real.log K) ^ 2) := by
        dsimp only [tK, c']; rw [hpow_eq]
        field_simp [hU₁_pos.ne', (Real.rpow_pos_of_pos hKpos ((2 : ℝ) / 3)).ne']
      exact (mul_le_mul_of_nonneg_left hC_le htK_nonneg).trans (htK_eq ▸ hV_sub_ge)
    have hBA : B k - A k =
        Real.sqrt (R.lambdaRate K kp * R.muRate K (kp + 1)) + (R.potentialV K kp - ρ) := by
      simp only [A, B, h1k, h0k, ↓reduceDIte]
      rw [R.potentialV_of_one_lt K (show (1 : ℕ+) < kp from h1k)]; ring
    have hC_pos : 0 < Real.sqrt (R.lambdaRate K kp * R.muRate K (kp + 1)) :=
      Real.sqrt_pos.mpr (mul_pos (R.lambdaRate_pos _ _) (R.muRate_pos _ _))
    simp only [C, h0k, ↓reduceDIte]; rw [hBA]
    have hstep1 : Real.sqrt (R.lambdaRate K kp * R.muRate K (kp + 1)) /
        (Real.sqrt (R.lambdaRate K kp * R.muRate K (kp + 1)) + (R.potentialV K kp - ρ)) ≤
        (1 + tK)⁻¹ := by
      rw [div_le_iff₀ (by linarith only [hC_pos, hV_gt_η k (by omega) hk2, hρ]),
        ← div_eq_inv_mul, le_div_iff₀ (by linarith only [htK_nonneg])]; linarith only [htK_C]
    have hinv_exp : (1 + tK)⁻¹ ≤ Real.exp (-(tK / (1 + tK))) := by
      have hpos : (0 : ℝ) < 1 + tK := by linarith
      rw [show (1 + tK)⁻¹ = -(tK / (1 + tK)) + 1 by field_simp [hpos.ne']; ring]
      exact Real.add_one_le_exp _
    refine hstep1.trans (hinv_exp.trans (Real.exp_le_exp.mpr ?_))
    have h1 : tK / 2 ≤ tK / (1 + tK) := by
      have htK1 : tK ≤ 1 := htK_le1; rw [div_le_div_iff₀ two_pos (by linarith only [htK_nonneg])]
      nlinarith only [htK1, htK_nonneg]
    linarith only [h1]
  have hsub := subharmonic_boundary_decay hn₁_lt_nL hnL_lt_nR.le hnR2_le_n2
    (A := A) (C := C) (B := B) (u := u) (fun _ ↦ by dsimp only [u]; split_ifs <;> positivity)
    (fun k ↦ by dsimp only [u]; split_ifs with hk
                · exact (lp.norm_apply_le_norm (by norm_num) (φ : l2Seq) ⟨k, hk⟩).trans hnorm.le
                · norm_num)
    (fun k hk1 _ ↦ by simp only [A, (by omega : 1 < k), ↓reduceDIte]
                      exact Real.sqrt_pos.mpr (mul_pos (R.lambdaRate_pos _ _) (R.muRate_pos _ _)))
    (fun k hk1 _ ↦ by simp only [C, (by omega : 0 < k), ↓reduceDIte]
                      exact Real.sqrt_pos.mpr (mul_pos (R.lambdaRate_pos _ _) (R.muRate_pos _ _)))
    (fun k hk1 hk2 ↦ by
      have ⟨h1k, h0k⟩ : 1 < k ∧ 0 < k := by omega
      simp only [A, C, B, h1k, h0k, ↓reduceDIte]; have hV := hV_gt_η k hk1 hk2
      rw [R.potentialV_of_one_lt K (show (1 : ℕ+) < ⟨k, h0k⟩ from h1k)] at hV
      linarith only [hV, hρ])
    hrec_u hr_pos.le (Real.exp_pos _).le hleft_ratio hright_ratio hnL hnR
  have hun : u (n : ℕ) = ‖(φ : l2Seq) n‖ := by simp only [u, n.pos, ↓reduceDIte]; rfl
  rw [hun] at hsub; refine hsub.trans (max_le ?_ ?_)
  · rw [← Real.exp_log (pow_pos hr_pos _), Real.log_pow]; refine Real.exp_le_exp.mpr ?_
    have hfl : (Real.log (K : ℝ)) ^ 2 - 1 < (nLeft K : ℝ) := nLeft_def K ▸ Nat.sub_one_lt_floor _
    have hreal : (nLeft K : ℝ) ≤ 2 * ((nLeft K - n₁ : ℕ) : ℝ) := by
      exact_mod_cast (by dsimp only [n₁]; omega : nLeft K ≤ 2 * (nLeft K - n₁))
    have hdiff_ge : (Real.log (K : ℝ)) ^ 2 / 4 ≤ ((nLeft K - n₁ : ℕ) : ℝ) := by
      nlinarith only [hfl, hreal, hlog_ge2]
    nlinarith only [hdiff_ge, (min_le_left _ _ : a ≤ (-Real.log r) / 4), hlog_r_neg,
      sq_nonneg (Real.log K)]
  · rw [show qK ^ (n₂ - R.nRight K - 1) =
      Real.exp (((n₂ - R.nRight K - 1 : ℕ) : ℝ) * (-(tK / 2))) from (Real.exp_nat_mul _ _).symm]
    refine Real.exp_le_exp.mpr ?_
    have hdiff_ge : (1 / 4 : ℝ) * (K : ℝ) ^ ((2 : ℝ) / 3) * Real.log K ≤
        ((n₂ - R.nRight K - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
      dsimp only [arg₂] at hn₂_gt_arg; linarith only [hn₂_gt_arg, hnR_le_arg, hK23_ge8]
    have hprod_eq : ((1 / 4 : ℝ) * (K : ℝ) ^ ((2 : ℝ) / 3) * Real.log K) * (tK / 2) =
        (c' / 32) * (Real.log K) ^ 3 := by
      dsimp only [tK]; field_simp [(Real.rpow_pos_of_pos hKpos ((2 : ℝ) / 3)).ne']; ring
    have hmul := hprod_eq ▸ mul_le_mul_of_nonneg_right hdiff_ge (by positivity : (0 : ℝ) ≤ tK / 2)
    have h1 : (Real.log (K : ℝ)) ^ 2 ≤ (Real.log (K : ℝ)) ^ 3 := by
      nlinarith only [show (Real.log (K : ℝ)) ^ 3 = (Real.log (K : ℝ)) ^ 2 * Real.log K by ring,
        hlog_ge2, sq_nonneg (Real.log K)]
    linarith only [mul_le_mul (min_le_right _ _ : a ≤ c' / 32) h1 (sq_nonneg _) (by positivity),
      hmul]

/-- Corollary of `strucvp_bound` for the canonical eigenbasis `R.phiVec K j`. -/
theorem strucvp_phiVec_bound {η : ℝ} (hη : 0 < η) :
    ∃ a > (0 : ℝ), ∃ K₀ : ℕ+, ∀ (K : ℕ+), K₀ ≤ K → ∀ (j : ℕ), R.rhoSeq K j < η →
      ∀ n : ℕ+, nLeft K ≤ (n : ℕ) → (n : ℕ) ≤ R.nRight K →
        ‖R.phiVec K j n‖ ≤ Real.exp (-a * (Real.log (K : ℝ)) ^ 2) := by
  obtain ⟨a, ha, K₀, hK₀⟩ := R.strucvp_bound hη
  exact ⟨a, ha, K₀, fun K hK j hj n hnL hnR ↦
    hK₀ K hK hj ⟨R.phiVec K j, R.phiVec_mem_calLK_domain K j⟩ (R.norm_phiVec K j)
      (by simpa only [Complex.ofReal_neg] using R.calLK_phiVec K j) n hnL hnR⟩

/-- Middle-zone $\ell^2$-mass decay on $n_\ell(K) \le n \le n_r(K)$ derived from
`strucvp_bound`. -/
theorem strucvp_middle_norm_sq_le {η : ℝ} (hη : 0 < η) :
    ∃ a > (0 : ℝ), ∃ K₀ : ℕ+, ∀ (K : ℕ+), K₀ ≤ K → ∀ {ρ : ℝ}, ρ < η →
      ∀ (φ : (R.calLK K).domain), ‖(φ : l2Seq)‖ = 1 →
        R.calLK K φ = (-ρ : ℂ) • (φ : l2Seq) →
        (∑' n : ℕ+, if nLeft K ≤ (n : ℕ) ∧ (n : ℕ) ≤ R.nRight K then
            ‖(φ : l2Seq) n‖ ^ 2 else 0) ≤
          (R.nRight K : ℝ) * Real.exp (-2 * a * (Real.log (K : ℝ)) ^ 2) := by
  obtain ⟨a, ha, K₀, hK₀⟩ := R.strucvp_bound hη
  refine ⟨a, ha, K₀, fun K hK ρ hρ φ hnorm heig ↦ ?_⟩
  let S : Finset ℕ+ := (Finset.range (R.nRight K)).image natEquivPNatC
  rw [tsum_eq_sum (s := S)]
  · refine (Finset.sum_le_sum fun n _ ↦ ?_).trans (by
      rw [Finset.sum_const, nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right
        (by exact_mod_cast (Finset.card_image_le.trans_eq (Finset.card_range (R.nRight K))))
        (Real.exp_pos _).le)
    split_ifs with h
    · have hsq := pow_le_pow_left₀ (norm_nonneg _) (hK₀ K hK hρ φ hnorm heig n h.1 h.2) 2
      rw [← Real.exp_nat_mul] at hsq
      simpa only [Nat.cast_ofNat, show (2 : ℝ) * (-a * (Real.log (K : ℝ)) ^ 2) =
        -2 * a * (Real.log (K : ℝ)) ^ 2 by ring] using hsq
    · exact (Real.exp_pos _).le
  · intro n hn; split_ifs with h
    · exact absurd (Finset.mem_image.mpr ⟨(n : ℕ) - 1,
        Finset.mem_range.mpr (by have := n.pos; omega), natEquivPNatC.right_inv n⟩) hn
    · rfl

/-- Strict-right variant of `strucvp_middle_norm_sq_le` on $n_\ell(K) \le n < n_r(K)$. -/
theorem strucvp_middle_norm_sq_lt_le {η : ℝ} (hη : 0 < η) :
    ∃ a > (0 : ℝ), ∃ K₀ : ℕ+, ∀ (K : ℕ+), K₀ ≤ K → ∀ {ρ : ℝ}, ρ < η →
      ∀ (φ : (R.calLK K).domain), ‖(φ : l2Seq)‖ = 1 →
        R.calLK K φ = (-ρ : ℂ) • (φ : l2Seq) →
        (∑' n : ℕ+, if nLeft K ≤ (n : ℕ) ∧ (n : ℕ) < R.nRight K then
            ‖(φ : l2Seq) n‖ ^ 2 else 0) ≤
          (R.nRight K : ℝ) * Real.exp (-2 * a * (Real.log (K : ℝ)) ^ 2) := by
  obtain ⟨a, ha, K₀, hK₀⟩ := R.strucvp_middle_norm_sq_le hη
  refine ⟨a, ha, K₀, fun K hK ρ hρ φ hnorm heig ↦ ?_⟩
  have hsum := summable_norm_sq_l2Seq (φ : l2Seq)
  exact ((Summable.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity)
      (fun _ ↦ by split_ifs <;> simp) hsum).tsum_le_tsum (fun n ↦ by
    split_ifs with h1 h2
    · exact le_rfl
    · exact absurd ⟨h1.1, h1.2.le⟩ h2
    · positivity
    · exact le_rfl) (Summable.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity)
      (fun _ ↦ by split_ifs <;> simp) hsum)).trans (hK₀ K hK hρ φ hnorm heig)

end MiddleZoneDecay

/-! ### 2. Uniform Tail Integrability (Lemma `\label{unifint}`) -/

section UniformTailIntegrability

private lemma integral_norm_sq_embedQ_tail_le_tsum (K : ℕ+) (φ : l2Seq) (R_rad : ℝ) :
    ∫ x in {x : ℝ | R_rad < |x|}, ‖(R.embedQ K φ : ℝ → ℂ) x‖ ^ 2 ≤
      ∑' n : ℕ+, if R_rad * Real.sqrt K - 1 < |(n : ℝ) - (K : ℝ) * R.xStar| then
        ‖φ n‖ ^ 2 else 0 := by
  let S : Set ℝ := {x : ℝ | R_rad < |x|}
  have hS_meas : MeasurableSet S := (isOpen_lt continuous_const continuous_abs).measurableSet
  have hsq_int : Integrable (fun x : ℝ ↦ ‖(R.embedQ K φ : ℝ → ℂ) x‖ ^ 2) (volume : Measure ℝ) :=
    (Lp.memLp (R.embedQ K φ)).integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top |>.congr
      (Eventually.of_forall fun _ ↦ by simp only [ENNReal.toReal_ofNat, Real.rpow_two])
  have hae : S.indicator (fun y ↦ ‖(R.embedQ K φ : ℝ → ℂ) y‖ ^ 2) =ᵐ[volume]
      S.indicator (fun y ↦ ‖R.embedQFun K φ y‖ ^ 2) := by
    filter_upwards [R.coeFn_embedQ_ae K φ] with x hx
    by_cases hxS : x ∈ S <;> simp only [Set.indicator_of_mem, Set.indicator_of_notMem, hxS, hx,
      not_false_eq_true]
  rw [← integral_indicator hS_meas, integral_congr_ae hae]
  have hs_pos : 0 < Real.sqrt K := Real.sqrt_pos.mpr (Nat.cast_pos.mpr K.pos)
  let c : ℕ+ → ℝ := fun n ↦
    if R_rad * Real.sqrt K - 1 < |(n : ℝ) - (K : ℝ) * R.xStar| then Real.sqrt K * ‖φ n‖ ^ 2 else 0
  have hcw : ∀ n : ℕ+, c n * (Real.sqrt K)⁻¹ =
      if R_rad * Real.sqrt K - 1 < |(n : ℝ) - (K : ℝ) * R.xStar| then ‖φ n‖ ^ 2 else 0 := fun n ↦ by
    dsimp only [c]; split_ifs
    · rw [mul_right_comm, mul_inv_cancel₀ hs_pos.ne', one_mul]
    · simp
  have hsum_P : Summable (fun n : ℕ+ ↦ c n * (Real.sqrt K)⁻¹) :=
    (Summable.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity)
      (fun _ ↦ by split_ifs <;> simp) (summable_norm_sq_l2Seq φ)).congr fun n ↦ (hcw n).symm
  refine (integral_le_tsum_of_indicator ((hsq_int.indicator hS_meas).congr hae)
    (fun x ↦ by by_cases hx : x ∈ S <;> simp [hx]) (R.measurableSet_cellInterval K)
    (fun _ ↦ by dsimp only [c]; split_ifs <;> positivity) (R.volume_cellInterval K) hsum_P
    (fun n ↦ by rw [hcw n]; split_ifs <;> positivity) fun x ↦ ?_).trans_eq (tsum_congr hcw)
  by_cases hxS : x ∈ S
  · rw [Set.indicator_of_mem hxS]
    by_cases hxI : ∃ n : ℕ+, x ∈ R.cellInterval K n
    · obtain ⟨n, hxn⟩ := hxI
      have hP : R_rad * Real.sqrt K - 1 < |(n : ℝ) - (K : ℝ) * R.xStar| := by
        have hxR : R_rad < |x| := hxS
        have hmul := mul_lt_mul_of_pos_right (by
          linarith only [R.cellInterval_abs_sub_center hxn,
            abs_sub_abs_le_abs_sub x ((n : ℝ) * (Real.sqrt K)⁻¹ - R.xStar * Real.sqrt K), hxR] :
          R_rad - (Real.sqrt K)⁻¹ / 2 < |(n : ℝ) * (Real.sqrt K)⁻¹ - R.xStar * Real.sqrt K|) hs_pos
        have hrew2 : |(n : ℝ) * (Real.sqrt K)⁻¹ - R.xStar * Real.sqrt K| * Real.sqrt K =
            |(n : ℝ) - (K : ℝ) * R.xStar| := by
          rw [show |(n : ℝ) * (Real.sqrt K)⁻¹ - R.xStar * Real.sqrt K| * Real.sqrt K =
            |((n : ℝ) * (Real.sqrt K)⁻¹ - R.xStar * Real.sqrt K) * Real.sqrt K| by
              rw [abs_mul, abs_of_pos hs_pos],
            sub_mul, mul_assoc, inv_mul_cancel₀ hs_pos.ne', mul_one, mul_assoc,
            Real.mul_self_sqrt (Nat.cast_nonneg _), mul_comm R.xStar]
        linarith only [hmul, hrew2, show (R_rad - (Real.sqrt K)⁻¹ / 2) * Real.sqrt K =
          R_rad * Real.sqrt K - 1 / 2 by field_simp [hs_pos.ne']]
      rw [R.embedQFun_of_mem K φ hxn, tsum_eq_single n]
      · rw [Set.indicator_of_mem hxn]; dsimp only [c]
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hP h), norm_mul, Complex.norm_real,
          Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos (Nat.cast_pos.mpr K.pos) _),
          mul_pow, rpow_quarter_sq K]
      · exact fun m hmn ↦ Set.indicator_of_notMem
          (Set.disjoint_right.mp (R.cellInterval_pairwiseDisjoint K hmn) hxn) _
    · push Not at hxI
      rw [R.embedQFun_of_notMem K φ hxI, norm_zero, zero_pow two_ne_zero, ENNReal.ofReal_zero]
      exact bot_le
  · rw [Set.indicator_of_notMem hxS, ENNReal.ofReal_zero]; exact bot_le

/-- **Lemma `\label{unifint}` (Section 5.1, repaired with thresholds $K_0, R_0$).** There exist
$K_0 \in \mathbb{Z}_{>0}$ and $R_0 > 1$ such that for all $C > 0$, $K \ge K_0$, $R_{\mathrm{rad}}
\ge R_0$, and normalized $\phi \in \ell^2(\mathbb{Z}_{>0})$ supported on $\{n \ge n_r(K)\}$ with
$\sum_n (1 \vee V_n(K)) \|\phi(n)\|^2 \le C$,
$$\int_{|x| > R_{\mathrm{rad}}} |(Q_K \phi)(x)|^2\,\mathrm{d}x \le \frac{C}{R_{\mathrm{rad}}}.$$ -/
theorem exists_unifint_bound :
    ∃ K₀ : ℕ+, ∃ R₀ > (1 : ℝ), ∀ {C : ℝ}, 0 < C →
      ∀ (K : ℕ+), K₀ ≤ K → ∀ {R_rad : ℝ}, R₀ ≤ R_rad →
        ∀ (φ : l2Seq), ‖φ‖ = 1 →
          (∀ n : ℕ+, (n : ℕ) < R.nRight K → φ n = 0) →
          Summable (fun n : ℕ+ ↦ max 1 (R.potentialV K n) * ‖φ n‖ ^ 2) →
          (∑' n : ℕ+, max 1 (R.potentialV K n) * ‖φ n‖ ^ 2) ≤ C →
          ∫ x in {x : ℝ | R_rad < |x|}, ‖(R.embedQ K φ : ℝ → ℂ) x‖ ^ 2 ≤ C / R_rad := by
  obtain ⟨x_lin, _, hlin⟩ := R.exists_potentialV_ge_linear
  let Γ₀ : ℝ := max x_lin (2 * R.xStar + 1); let Γ : ℝ := Γ₀ + 1
  have hΓ₀_gt_2x : 2 * R.xStar < Γ₀ := by linarith [le_max_right x_lin (2 * R.xStar + 1)]
  obtain ⟨c_q, hc_q, E_q, hE_q, hquad⟩ := R.exists_potentialV_ge_quad_on_Icc (half_pos R.xStar_pos)
    (half_lt_self R.xStar_pos) (by dsimp only [Γ]; linarith [R.xStar_pos, hΓ₀_gt_2x] : R.xStar < Γ)
  let d0 : ℝ := derivWithin R.d (Set.Ici 0) 0; have hd0 : 0 < d0 := R.derivWithin_d_zero_pos
  let C₂ : ℝ := min (1 / 2 : ℝ) (min (c_q / (1 + E_q)) (d0 / 2))
  have hC₂_pos : 0 < C₂ := lt_min (by norm_num) (lt_min (div_pos hc_q (by linarith)) (half_pos hd0))
  let N_big : ℕ := max (max 5 (Nat.ceil (4 / C₂ ^ 2) + 1)) (Nat.ceil (4 / R.xStar) + 1)
  obtain ⟨K₀, hK₀⟩ := ((R.eventually_nRight_div_K_tendsto.eventually
    (Ioi_mem_nhds (half_lt_self R.xStar_pos))).and
    (Filter.eventually_atTop.mpr ⟨⟨N_big, by omega⟩, fun _ h ↦ h⟩)).exists_forall_of_atTop
  refine ⟨K₀, max 2 (4 / C₂), one_lt_two.trans_le (le_max_left _ _),
    fun {C} hC K hK {R_rad} hR_rad φ _ hsupp hsum henergy ↦ ?_⟩
  obtain ⟨hnR_div, hKbig⟩ := hK₀ K hK; have hKbig' : N_big ≤ (K : ℕ) := hKbig
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr K.pos
  have hsK_pos : 0 < Real.sqrt K := Real.sqrt_pos.mpr hKpos
  have hsK_gt2 : 2 < Real.sqrt K := (Real.lt_sqrt (by norm_num)).mpr <|
    (by norm_num : (2 : ℝ) ^ 2 < 5).trans_le (by exact_mod_cast (by omega : 5 ≤ (K : ℕ)))
  have hC₂_sK : 2 ≤ C₂ * Real.sqrt K := le_of_sq_le_sq (by
    have h4 : 4 / C₂ ^ 2 ≤ (K : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (by omega : Nat.ceil (4 / C₂ ^ 2) ≤ (K : ℕ)))
    rw [mul_pow, Real.sq_sqrt hKpos.le]
    linarith only [(div_le_iff₀ (sq_pos_of_pos hC₂_pos)).mp h4]) (by positivity)
  have h4x_le : 4 ≤ (K : ℝ) * R.xStar := (div_le_iff₀ R.xStar_pos).mp <|
    (Nat.le_ceil _).trans (by exact_mod_cast (by omega : Nat.ceil (4 / R.xStar) ≤ (K : ℕ)))
  have hnR_gt1 : 1 < R.nRight K := by
    exact_mod_cast (by linarith only [(lt_div_iff₀ hKpos).mp hnR_div, h4x_le] :
      (1 : ℝ) < R.nRight K)
  have hR_pos : 0 < R_rad := lt_of_lt_of_le (by norm_num) ((le_max_left _ _).trans hR_rad)
  have h4_le : 4 ≤ C₂ * R_rad := by
    linarith only [(div_le_iff₀ hC₂_pos).mp ((le_max_right _ _).trans hR_rad)]
  let mStar : ℕ := Nat.ceil (Γ₀ * (K : ℝ)); have hmStar_ge : Γ₀ * (K : ℝ) ≤ mStar := Nat.le_ceil _
  have hmStar_le : (mStar : ℝ) ≤ Γ * (K : ℝ) := by
    dsimp only [Γ]; linarith only [Nat.ceil_lt_add_one (by positivity : 0 ≤ Γ₀ * (K : ℝ)),
      (by exact_mod_cast K.pos : (1 : ℝ) ≤ (K : ℝ))]
  let L : ℝ := R_rad * Real.sqrt K - 1; have hL_gt_half : R_rad * Real.sqrt K / 2 < L := by
    have hR1 : 1 ≤ R_rad := le_trans (by norm_num) ((le_max_left _ _).trans hR_rad)
    dsimp only [L]; nlinarith only [hsK_gt2, hR1]
  refine (R.integral_norm_sq_embedQ_tail_le_tsum K φ R_rad).trans ?_
  have hpt_le : ∀ n : ℕ+, (if L < |(n : ℝ) - (K : ℝ) * R.xStar| then ‖φ n‖ ^ 2 else 0) ≤
        R_rad⁻¹ * (max 1 (R.potentialV K n) * ‖φ n‖ ^ 2) := fun n ↦ by
    split_ifs with hP
    · by_cases hlow : (n : ℕ) < R.nRight K
      · rw [hsupp n hlow, norm_zero, zero_pow two_ne_zero, mul_zero, mul_zero]
      · push Not at hlow; have h1n : (1 : ℕ+) < n := by change 1 < (n : ℕ); omega
        suffices hmax_ge : R_rad ≤ max 1 (R.potentialV K n) by
          refine (show ‖φ n‖ ^ 2 = R_rad⁻¹ * (R_rad * ‖φ n‖ ^ 2) by
            field_simp [hR_pos.ne']).le.trans (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hmax_ge (sq_nonneg _)) (inv_nonneg.mpr hR_pos.le))
        by_cases hnm : (n : ℕ) ≤ mStar
        · have hq := hquad K n h1n (by
              have h2 : (R.nRight K : ℝ) ≤ (n : ℝ) := by exact_mod_cast hlow
              linarith only [(lt_div_iff₀ hKpos).mp hnR_div, h2])
            ((by exact_mod_cast hnm : (n : ℝ) ≤ (mStar : ℝ)).trans hmStar_le)
          have hmax1 : c_q / (1 + E_q) * (((n : ℝ) - (K : ℝ) * R.xStar) ^ 2 / K) ≤
              max 1 (R.potentialV K n) := by
            rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith only [hE_q])]
            linarith only [hq, le_max_right (1 : ℝ) (R.potentialV K n),
              le_mul_of_one_le_right hE_q (le_max_left (1 : ℝ) (R.potentialV K n)),
              show c_q * (((n : ℝ) - (K : ℝ) * R.xStar) ^ 2 / K) =
                c_q * ((n : ℝ) - (K : ℝ) * R.xStar) ^ 2 / K by ring]
          have hsq_ge : R_rad ^ 2 / 4 ≤ ((n : ℝ) - (K : ℝ) * R.xStar) ^ 2 / K := by
            have h1 : (R_rad * Real.sqrt K / 2) ^ 2 ≤ ((n : ℝ) - (K : ℝ) * R.xStar) ^ 2 := by
              simpa only [sq_abs] using pow_le_pow_left₀ (by positivity) (hL_gt_half.trans hP).le 2
            refine (show R_rad ^ 2 / 4 = (R_rad * Real.sqrt K / 2) ^ 2 / K by
              rw [div_pow, mul_pow, Real.sq_sqrt hKpos.le]; field_simp [hKpos.ne']; ring).le.trans
              (div_le_div_of_nonneg_right h1 hKpos.le)
          have hstep : R_rad ≤ C₂ * (R_rad ^ 2 / 4) := by
            linarith only [le_mul_of_one_le_left hR_pos.le ((one_le_div (by norm_num)).mpr h4_le),
              show C₂ * R_rad / 4 * R_rad = C₂ * (R_rad ^ 2 / 4) by ring]
          exact hstep.trans ((mul_le_mul ((min_le_right _ _).trans (min_le_left _ _)) hsq_ge
            (by positivity) (by positivity)).trans hmax1)
        · push Not at hnm; have hmn_r : (mStar : ℝ) < (n : ℝ) := by exact_mod_cast hnm
          have hVn := (hlin K n (le_trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hKpos.le)
            (hmStar_ge.trans hmn_r.le))).2
          have hn_gt_L : L < (n : ℝ) := by
            have hgt : (K : ℝ) * R.xStar < (n : ℝ) := by
              linarith only [hmn_r, hmStar_ge, mul_lt_mul_of_pos_right hΓ₀_gt_2x hKpos,
                mul_pos hKpos R.xStar_pos]
            rw [abs_of_pos (sub_pos.mpr hgt)] at hP; linarith only [hP, mul_pos hKpos R.xStar_pos]
          have hstep : R_rad ≤ C₂ * (R_rad * Real.sqrt K / 2) := by
            linarith only [le_mul_of_one_le_left hR_pos.le ((one_le_div two_pos).mpr hC₂_sK),
              show C₂ * Real.sqrt K / 2 * R_rad = C₂ * (R_rad * Real.sqrt K / 2) by ring]
          exact hstep.trans ((mul_le_mul_of_nonneg_left (hL_gt_half.trans hn_gt_L).le
            hC₂_pos.le).trans ((mul_le_mul ((min_le_right _ _).trans (min_le_right _ _)) le_rfl
              (Nat.cast_nonneg _) (by positivity)).trans (hVn.trans (le_max_right _ _))))
    · exact mul_nonneg (inv_nonneg.mpr hR_pos.le)
        (mul_nonneg (zero_le_one.trans (le_max_left _ _)) (sq_nonneg _))
  have htsum_le := (Summable.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity)
    (fun _ ↦ by split_ifs <;> simp) (summable_norm_sq_l2Seq φ)).tsum_le_tsum hpt_le
    (hsum.mul_left R_rad⁻¹)
  rw [tsum_mul_left] at htsum_le
  exact (htsum_le.trans (mul_le_mul_of_nonneg_left henergy (inv_nonneg.mpr hR_pos.le))).trans_eq
    (div_eq_inv_mul _ _).symm

/-- KFR tail condition with exact radius $R(\varepsilon) = C / \varepsilon$ for $K \ge K_0$ and
$\varepsilon \in (0, \varepsilon_0)$. -/
theorem unifint_kfr_tail_large_K {C : ℝ} (hC : 0 < C) :
    ∃ K₀ : ℕ+, ∃ ε₀ > (0 : ℝ), ∀ ε ∈ Set.Ioo (0 : ℝ) ε₀,
      ∀ (K : ℕ+), K₀ ≤ K → ∀ (φ : l2Seq), ‖φ‖ = 1 →
        (∀ n : ℕ+, (n : ℕ) < R.nRight K → φ n = 0) →
        Summable (fun n : ℕ+ ↦ max 1 (R.potentialV K n) * ‖φ n‖ ^ 2) →
        (∑' n : ℕ+, max 1 (R.potentialV K n) * ‖φ n‖ ^ 2) ≤ C →
        ∫ x in {x : ℝ | C / ε < |x|}, ‖(R.embedQ K φ : ℝ → ℂ) x‖ ^ 2 ≤ ε := by
  obtain ⟨K₀, R₀, hR₀, hbound⟩ := R.exists_unifint_bound
  have hR₀_pos : 0 < R₀ := zero_lt_one.trans hR₀
  refine ⟨K₀, min 1 (C / R₀), lt_min one_pos (div_pos hC hR₀_pos),
    fun ε hε K hK φ hnorm hsupp hsum henergy ↦ ?_⟩
  have hR_ge : R₀ ≤ C / ε := (le_div_iff₀ hε.1).mpr
    (by linarith only [(lt_div_iff₀ hR₀_pos).mp (hε.2.trans_le (min_le_right _ _))])
  simpa only [div_div_cancel₀ hC.ne'] using hbound hC K hK hR_ge φ hnorm hsupp hsum henergy

/-- KFR condition (i) for an arbitrary diverging sequence $K : \mathbb{N} \to \mathbb{Z}_{>0}$
and uniformly energy-bounded sequence $(\phi_p)_p$. -/
theorem unifint_kfr_tail {K : ℕ → ℕ+} (hK : Tendsto K atTop atTop)
    {φ : ℕ → l2Seq} {C : ℝ} (hC : 0 < C) (hnorm : ∀ p, ‖φ p‖ = 1)
    (hsupp : ∀ p (n : ℕ+), (n : ℕ) < R.nRight (K p) → φ p n = 0)
    (hsum : ∀ p, Summable (fun n : ℕ+ ↦ max 1 (R.potentialV (K p) n) * ‖φ p n‖ ^ 2))
    (henergy : ∀ p, ∑' n : ℕ+, max 1 (R.potentialV (K p) n) * ‖φ p n‖ ^ 2 ≤ C) :
    ∃ ε₀ > (0 : ℝ), ∃ R_fn : ℝ → ℝ, ∀ ε ∈ Set.Ioo (0 : ℝ) ε₀, 0 < R_fn ε ∧
      ∀ p, ∫ x in {x : ℝ | R_fn ε < |x|}, ‖(R.embedQ (K p) (φ p) : ℝ → ℂ) x‖ ^ 2 ≤ ε := by
  obtain ⟨K₀, R₀, hR₀, hbound⟩ := R.exists_unifint_bound
  have hR₀_pos : 0 < R₀ := zero_lt_one.trans hR₀
  obtain ⟨P₀, hP₀⟩ := (hK.eventually (eventually_ge_atTop K₀)).exists_forall_of_atTop
  have hint_p : ∀ p : ℕ, Integrable (fun x : ℝ ↦ ‖(R.embedQ (K p) (φ p) : ℝ → ℂ) x‖ ^ 2)
      (volume : Measure ℝ) := fun p ↦
    (Lp.memLp (R.embedQ (K p) (φ p))).integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top |>.congr
      (Eventually.of_forall fun _ ↦ by simp only [ENNReal.toReal_ofNat, Real.rpow_two])
  have hfin : ∀ (p : ℕ) (ε : ℝ), 0 < ε →
      ∃ M > (0 : ℝ), ∫ x in {x : ℝ | M < |x|}, ‖(R.embedQ (K p) (φ p) : ℝ → ℂ) x‖ ^ 2 ≤ ε :=
    fun p ε hε ↦ exists_tail_integral_le (hint_p p) (fun _ ↦ sq_nonneg _) hε
  let M_fin : ℕ → ℝ → ℝ := fun p ε ↦ if hε : 0 < ε then (hfin p ε hε).choose else 1
  let R_fn : ℝ → ℝ := fun ε ↦ if h : P₀ = 0 then C / ε
    else max (C / ε) ((Finset.range P₀).sup' (Finset.nonempty_range_iff.mpr h) (fun p ↦ M_fin p ε))
  refine ⟨min 1 (C / R₀), lt_min one_pos (div_pos hC hR₀_pos), R_fn, fun ε hε ↦ ?_⟩
  have hbase_le : C / ε ≤ R_fn ε := by
    dsimp only [R_fn]; split_ifs <;> [exact le_rfl; exact le_max_left _ _]
  have hR_ge : R₀ ≤ R_fn ε := ((le_div_iff₀ hε.1).mpr
    (by linarith only [(lt_div_iff₀ hR₀_pos).mp (hε.2.trans_le (min_le_right _ _))])).trans hbase_le
  refine ⟨hR₀_pos.trans_le hR_ge, fun p ↦ ?_⟩
  by_cases hp : P₀ ≤ p
  · exact (hbound hC (K p) (hP₀ p hp) hR_ge (φ p) (hnorm p) (hsupp p) (hsum p) (henergy p)).trans
      ((div_le_iff₀ (hR₀_pos.trans_le hR_ge)).mpr
        (by linarith only [(div_le_iff₀ hε.1).mp hbase_le]))
  · push Not at hp
    have hMp : M_fin p ε ≤ R_fn ε := by
      simp only [R_fn, show P₀ ≠ 0 by omega, ↓reduceDIte]
      exact (Finset.le_sup' (fun q ↦ M_fin q ε) (Finset.mem_range.mpr hp)).trans (le_max_right _ _)
    have hMspec : ∫ x in {x : ℝ | M_fin p ε < |x|}, ‖(R.embedQ (K p) (φ p) : ℝ → ℂ) x‖ ^ 2 ≤ ε := by
      simp only [M_fin, hε.1, ↓reduceDIte]; exact (hfin p ε hε.1).choose_spec.2
    exact (setIntegral_mono_set (hint_p p).integrableOn (Eventually.of_forall fun _ ↦ sq_nonneg _)
      (Eventually.of_forall fun _ hx ↦ hMp.trans_lt hx)).trans hMspec

/-- **Counterexample to the literal statement of Lemma `\label{unifint}`.** On `logisticRates`
($\lambda = 2$, $\mu = 1$, $x_* = 1$), for every $K_0 \in \mathbb{Z}_{>0}$ there exist $K \ge K_0$,
$C = 1$, $\varepsilon = 3/4 \in (0, 1)$, and $\phi \in \mathscr{F}_{C,K}$ such that
$\int_{|x| > C / \varepsilon} |(Q_K \phi)(x)|^2\,\mathrm{d}x = 1 > \varepsilon$. -/
theorem unifint_literal_counterexample :
    let R := logisticRates (by norm_num : (0 : ℝ) < 1) (by norm_num : (1 : ℝ) < 2)
    ∀ K₀ : ℕ+, ∃ K : ℕ+, K₀ ≤ K ∧ ∃ C > (0 : ℝ), ∃ ε ∈ Set.Ioo (0 : ℝ) 1,
      ∃ φ : l2Seq, ‖φ‖ = 1 ∧
        (∀ n : ℕ+, (n : ℕ) < R.nRight K → φ n = 0) ∧
        Summable (fun n : ℕ+ ↦ max 1 (R.potentialV K n) * ‖φ n‖ ^ 2) ∧
        (∑' n : ℕ+, max 1 (R.potentialV K n) * ‖φ n‖ ^ 2) ≤ C ∧
        ε < ∫ x in {x : ℝ | C / ε < |x|}, ‖(R.embedQ K φ : ℝ → ℂ) x‖ ^ 2 := by
  intro R K₀
  let m : ℕ := max 4 (K₀ : ℕ); have hm4 : 4 ≤ m := le_max_left _ _
  have hm_r : (4 : ℝ) ≤ m := by exact_mod_cast hm4
  let K : ℕ+ := ⟨m * m, by nlinarith⟩; let n₀ : ℕ+ := ⟨m * m + 2 * m, by nlinarith⟩
  let φ : l2Seq := lp.single 2 n₀ (1 : ℂ)
  have hK_r : (K : ℝ) = (m : ℝ) ^ 2 := by change ((m * m : ℕ) : ℝ) = _; push_cast; ring
  have hn0_r : (n₀ : ℝ) = (m : ℝ) ^ 2 + 2 * m := by
    change ((m * m + 2 * m : ℕ) : ℝ) = _; push_cast; ring
  refine ⟨K, by change (K₀ : ℕ) ≤ m * m; have : (K₀ : ℕ) ≤ m := le_max_right _ _; nlinarith,
    1, one_pos, 3 / 4, ⟨by norm_num, by norm_num⟩, φ, by simp [φ], ?_, ?_, ?_, ?_⟩
  · intro n hn
    have hnR_le : R.nRight K ≤ m * m := by
      rw [R.nRight_def, logisticRates_xStar]; exact Nat.floor_le_of_le (by
        have hKeq : (K : ℝ) = ((m * m : ℕ) : ℝ) := rfl
        nlinarith only [hKeq, Real.log_nonneg (by exact_mod_cast K.pos : (1 : ℝ) ≤ K),
          Real.rpow_nonneg (Nat.cast_nonneg (K : ℕ)) ((2 : ℝ) / 3)])
    simp [φ, lp.single_apply, show n ≠ n₀ from fun heq ↦ by
      subst heq; have : m * m + 2 * m < R.nRight K := hn; omega]
  · exact summable_of_ne_finset_zero (s := {n₀}) fun n hn ↦ by
      rw [Finset.mem_singleton] at hn; simp [φ, lp.single_apply, hn]
  · rw [tsum_eq_single n₀]
    · simp only [φ, lp.single_apply_self, norm_one, one_pow, mul_one, max_le_iff, le_refl, true_and]
      have h1n0 : (1 : ℕ+) < n₀ := by change 1 < m * m + 2 * m; nlinarith
      rw [R.potentialV_of_one_lt K h1n0, R.lambdaRate_def, R.lambdaRate_def,
        R.muRate_def, R.muRate_def, logisticRates_b, logisticRates_d]
      have hn0m1_r : ((n₀ - 1 : ℕ+) : ℝ) = (m : ℝ) ^ 2 + 2 * m - 1 := by
        rw [pnat_sub_one_valC h1n0, Nat.cast_sub n₀.pos, Nat.cast_one, hn0_r]
      have hn0p1_r : ((n₀ + 1 : ℕ+) : ℝ) = (m : ℝ) ^ 2 + 2 * m + 1 := by
        simp only [PNat.add_coe, PNat.val_ofNat, Nat.cast_add, Nat.cast_one, hn0_r]
      have hm_ne : (m : ℝ) ≠ 0 := by linarith only [hm_r]
      rw [show (K : ℝ) * (2 * ((n₀ : ℝ) / K)) = 2 * (m : ℝ) ^ 2 + 4 * m by
            rw [hK_r, hn0_r]; field_simp [hm_ne]; ring,
          show (K : ℝ) * (2 * (((n₀ - 1 : ℕ+) : ℝ) / K)) = 2 * (m : ℝ) ^ 2 + 4 * m - 2 by
            rw [hK_r, hn0m1_r]; field_simp [hm_ne]; ring,
          show (K : ℝ) * (((n₀ : ℝ) / K) * (1 + (n₀ : ℝ) / K)) = 2 * (m : ℝ) ^ 2 + 6 * m + 4 by
            rw [hK_r, hn0_r]; field_simp [hm_ne]; ring,
          show (K : ℝ) * ((((n₀ + 1 : ℕ+) : ℝ) / K) * (1 + ((n₀ + 1 : ℕ+) : ℝ) / K)) =
            2 * (m : ℝ) ^ 2 + 6 * m + 7 + 4 / m + 1 / (m : ℝ) ^ 2 by
              rw [hK_r, hn0p1_r]; field_simp [hm_ne]; ring]
      have hsqrt1 : 2 * (m : ℝ) ^ 2 + 5 * m + 5 / 2 ≤ Real.sqrt ((2 * (m : ℝ) ^ 2 + 4 * m) *
          (2 * (m : ℝ) ^ 2 + 6 * m + 7 + 4 / m + 1 / (m : ℝ) ^ 2)) := by
        rw [Real.le_sqrt (by positivity) (by positivity)]
        nlinarith only [hm_r, (by positivity : 0 ≤ 4 / (m : ℝ) + 1 / (m : ℝ) ^ 2)]
      have hsqrt2 : 2 * (m : ℝ) ^ 2 + 5 * m + 1 / 2 ≤
          Real.sqrt ((2 * (m : ℝ) ^ 2 + 4 * m - 2) * (2 * (m : ℝ) ^ 2 + 6 * m + 4)) := by
        rw [Real.le_sqrt (by positivity) (by nlinarith only [hm_r])]; nlinarith only [hm_r]
      linarith only [hsqrt1, hsqrt2]
    · intro n hn; simp [φ, lp.single_apply, hn]
  · have hsK : Real.sqrt (K : ℝ) = m := by rw [hK_r, Real.sqrt_sq (Nat.cast_nonneg m)]
    have hsub_cell : R.cellInterval K n₀ ⊆ {x : ℝ | (1 : ℝ) / (3 / 4 : ℝ) < |x|} := fun x hx ↦ by
      rw [R.cellInterval_mem_iff, logisticRates_xStar, hsK, hn0_r] at hx
      have h1 : ((m : ℝ) ^ 2 + 2 * m - 1 / 2) / m - (2 - 1) * m = 2 - 1 / (2 * m) := by
        field_simp [(by linarith only [hm_r] : (m : ℝ) ≠ 0)]; ring
      have h2 : 1 / (2 * (m : ℝ)) ≤ 1 / 8 :=
        (div_le_div_iff₀ (by positivity) (by norm_num)).mpr (by linarith only [hm_r])
      change (1 : ℝ) / (3 / 4 : ℝ) < |x|
      rw [abs_of_pos (by linarith only [hx.1, h1, h2])]; linarith only [hx.1, h1, h2]
    have hcongr : ∫ x in {x : ℝ | (1 : ℝ) / (3 / 4 : ℝ) < |x|}, ‖(R.embedQ K φ : ℝ → ℂ) x‖ ^ 2 =
        ∫ x in {x : ℝ | (1 : ℝ) / (3 / 4 : ℝ) < |x|},
          (R.cellInterval K n₀).indicator (fun _ ↦ Real.sqrt K) x := by
      rw [show R.embedQ K φ = R.basisFunE K n₀ from R.embedQ_single K n₀]
      refine setIntegral_congr_ae (isOpen_lt continuous_const continuous_abs).measurableSet ?_
      filter_upwards [R.coeFn_basisFunE_ae K n₀] with x hx _
      rw [hx]; by_cases hxc : x ∈ R.cellInterval K n₀
      · simp only [Set.indicator_of_mem hxc, mul_one, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (Real.rpow_pos_of_pos (Nat.cast_pos.mpr K.pos) _), rpow_quarter_sq K]
      · simp [Set.indicator_of_notMem hxc]
    rw [hcongr, setIntegral_indicator (R.measurableSet_cellInterval K n₀),
      Set.inter_eq_self_of_subset_right hsub_cell, setIntegral_const, smul_eq_mul,
      R.volume_real_cellInterval, inv_mul_cancel₀ (Real.sqrt_pos.mpr (Nat.cast_pos.mpr K.pos)).ne']
    norm_num

end UniformTailIntegrability

/-! ### 3. Uniform Translation Equicontinuity (Lemma `\label{regu}`) -/

section TranslationEquicontinuity

private def zCell (K : ℕ+) (m : ℤ) : Set ℝ :=
  Set.Ico (((m : ℝ) - 1 / 2) / Real.sqrt K - R.xStar * Real.sqrt K)
    (((m : ℝ) + 1 / 2) / Real.sqrt K - R.xStar * Real.sqrt K)

private def extSeq (φ : l2Seq) (m : ℤ) : ℂ :=
  if h : 0 < m then φ ⟨m.toNat, Int.lt_toNat.mpr h⟩ else 0

private lemma zCell_pairwiseDisjoint (K : ℕ+) :
    Pairwise (Disjoint on fun m : ℤ ↦ R.zCell K m) := fun a b hab ↦ by
  have step : ∀ {p q : ℤ}, p < q → Disjoint (R.zCell K p) (R.zCell K q) := fun {p q} hpq ↦
    Set.disjoint_left.mpr fun x hp hq ↦ by
      simp only [zCell, Set.mem_Ico] at hp hq
      have hs : 0 < Real.sqrt K := Real.sqrt_pos.mpr (Nat.cast_pos.mpr K.pos)
      have hr : (p : ℝ) + 1 ≤ (q : ℝ) := by exact_mod_cast (by omega : p + 1 ≤ q)
      linarith [div_le_div_of_nonneg_right (by linarith : (p : ℝ) + 1 / 2 ≤ (q : ℝ) - 1 / 2) hs.le]
  rcases lt_or_gt_of_ne hab with h | h <;> [exact step h; exact (step h).symm]

private lemma exists_mem_zCell (K : ℕ+) (x : ℝ) : ∃ m : ℤ, x ∈ R.zCell K m := by
  have hs : 0 < Real.sqrt K := Real.sqrt_pos.mpr (Nat.cast_pos.mpr K.pos)
  set y : ℝ := (x + R.xStar * Real.sqrt K) * Real.sqrt K + 1 / 2 with hy
  refine ⟨⌊y⌋, by linarith [(div_le_iff₀ hs).mpr (by linarith [Int.floor_le y, hy] :
      (⌊y⌋ : ℝ) - 1 / 2 ≤ (x + R.xStar * Real.sqrt K) * Real.sqrt K)],
    by linarith [(lt_div_iff₀ hs).mpr (by linarith [Int.lt_floor_add_one y, hy] :
      (x + R.xStar * Real.sqrt K) * Real.sqrt K < (⌊y⌋ : ℝ) + 1 / 2)]⟩

private lemma embedQFun_of_mem_zCell (K : ℕ+) (φ : l2Seq) {m : ℤ} {x : ℝ}
    (hx : x ∈ R.zCell K m) :
    R.embedQFun K φ x = Complex.ofReal ((K : ℝ) ^ (1 / 4 : ℝ)) * extSeq φ m := by
  by_cases hm : 0 < m
  · let n : ℕ+ := ⟨m.toNat, Int.lt_toNat.mpr hm⟩
    have hx' : x ∈ R.cellInterval K n := by
      have hz : R.zCell K (n : ℤ) = R.cellInterval K n := by
        simp only [zCell, R.cellInterval_def, Int.cast_natCast]
      rwa [← hz, show (n : ℤ) = m from Int.toNat_of_nonneg hm.le]
    rw [R.embedQFun_of_mem K φ hx']; simp only [extSeq, hm, ↓reduceDIte, n]
  · rw [R.embedQFun_of_notMem K φ]
    · simp only [extSeq, hm, ↓reduceDIte, mul_zero]
    · intro n hxn; have hn_pos : (0 : ℤ) < (n : ℤ) := Int.natCast_pos.mpr n.pos
      have hz : R.zCell K (n : ℤ) = R.cellInterval K n := by
        simp only [zCell, R.cellInterval_def, Int.cast_natCast]
      rw [← hz] at hxn
      exact Set.disjoint_left.mp (R.zCell_pairwiseDisjoint K (by omega : m ≠ (n : ℤ))) hx hxn

private lemma norm_embedQFun_sub_sq {K : ℕ+} {φ : l2Seq} {m₁ m₂ : ℤ} {x₁ x₂ : ℝ}
    (h₁ : x₁ ∈ R.zCell K m₁) (h₂ : x₂ ∈ R.zCell K m₂) :
    ‖R.embedQFun K φ x₁ - R.embedQFun K φ x₂‖ ^ 2 =
      Real.sqrt K * ‖extSeq φ m₁ - extSeq φ m₂‖ ^ 2 := by
  rw [R.embedQFun_of_mem_zCell K φ h₁, R.embedQFun_of_mem_zCell K φ h₂, ← mul_sub, norm_mul,
    Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.rpow_pos_of_pos (Nat.cast_pos.mpr K.pos) _), mul_pow, rpow_quarter_sq K]

private lemma summable_extSeq_diff (φ : l2Seq) :
    Summable (fun m : ℤ ↦ ‖extSeq φ (m + 1) - extSeq φ m‖ ^ 2) := by
  have h1 : Summable (fun m : ℤ ↦ ‖extSeq φ m‖ ^ 2) := by
    rw [summable_int_iff_summable_nat_and_neg]
    refine ⟨?_, summable_of_ne_finset_zero (s := ∅) fun k _ ↦ by simp [extSeq]⟩
    rw [← summable_nat_add_iff 1]
    exact ((natEquivPNatC.summable_iff (f := fun n : ℕ+ ↦ ‖φ n‖ ^ 2)).mpr
      (summable_norm_sq_l2Seq φ)).congr fun k ↦ by
        simp only [extSeq, (by omega : (0 : ℤ) < ((k + 1 : ℕ) : ℤ)), ↓reduceDIte]; rfl
  refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun m ↦ by
    simpa only [sub_eq_add_neg, norm_neg, Function.comp_apply, Equiv.coe_addRight] using
      norm_add_sq_le_two (extSeq φ (m + 1)) (-extSeq φ m))
    ((((Equiv.addRight (1 : ℤ)).summable_iff.mpr h1).mul_left 2).add (h1.mul_left 2))

private lemma tsum_extSeq_diff_eq (φ : l2Seq) :
    (∑' m : ℤ, ‖extSeq φ (m + 1) - extSeq φ m‖ ^ 2) =
      ‖φ 1‖ ^ 2 + ∑' n : ℕ+, ‖φ (n + 1) - φ n‖ ^ 2 := by
  rw [tsum_int_eq_tsum_nat_of_neg_zero (fun m hm ↦ by
      have ⟨h1, h2⟩ : ¬ (0 : ℤ) < m + 1 ∧ ¬ (0 : ℤ) < m := by omega
      simp [extSeq, h1, h2]),
    ((summable_int_iff_summable_nat_and_neg.mp (summable_extSeq_diff φ)).1).tsum_eq_zero_add]
  congr 1
  · simp [extSeq]
  · rw [← natEquivPNatC.tsum_eq]; refine tsum_congr fun k ↦ ?_
    have ⟨h1, h2⟩ : (0 : ℤ) < ((k + 1 : ℕ) : ℤ) + 1 ∧ (0 : ℤ) < ((k + 1 : ℕ) : ℤ) := by omega
    simp only [extSeq, h1, h2, ↓reduceDIte]; congr 2

private lemma integrable_embedQFun_translate_diff_sq (K : ℕ+) (φ : l2Seq) (h : ℝ) :
    Integrable (fun x : ℝ ↦ ‖R.embedQFun K φ (x + h) - R.embedQFun K φ x‖ ^ 2)
      (volume : Measure ℝ) :=
  (((R.memLp_embedQFun K φ).comp_measurePreserving (measurePreserving_add_right _ h)).sub
    (R.memLp_embedQFun K φ)).integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top |>.congr
    (Eventually.of_forall fun _ ↦ by
      simp only [Pi.sub_apply, Function.comp_apply, ENNReal.toReal_ofNat, Real.rpow_two])

private lemma integral_norm_sq_embedQFun_translate_small (K : ℕ+) (φ : l2Seq) {h : ℝ}
    (hh0 : 0 ≤ h) (hh_le : h ≤ (Real.sqrt K)⁻¹) :
    ∫ x : ℝ, ‖R.embedQFun K φ (x + h) - R.embedQFun K φ x‖ ^ 2 ≤
      h * Real.sqrt K * ∑' m : ℤ, ‖extSeq φ (m + 1) - extSeq φ m‖ ^ 2 := by
  have hs_pos : 0 < Real.sqrt K := Real.sqrt_pos.mpr (Nat.cast_pos.mpr K.pos)
  let rightSub : ℤ → Set ℝ := fun m ↦
    Set.Ico (((m : ℝ) + 1 / 2) / Real.sqrt K - R.xStar * Real.sqrt K - h)
      (((m : ℝ) + 1 / 2) / Real.sqrt K - R.xStar * Real.sqrt K)
  have hsub_in_cell : ∀ m : ℤ, rightSub m ⊆ R.zCell K m := fun m x hx ↦ by
    simp only [rightSub, zCell, Set.mem_Ico] at hx ⊢
    have : ((m : ℝ) + 1 / 2) / Real.sqrt K - ((m : ℝ) - 1 / 2) / Real.sqrt K =
        (Real.sqrt K)⁻¹ := by field_simp [hs_pos.ne']; ring
    exact ⟨by linarith, hx.2⟩
  refine (integral_le_tsum_of_indicator (s := rightSub)
    (c := fun m ↦ Real.sqrt K * ‖extSeq φ (m + 1) - extSeq φ m‖ ^ 2) (w := fun _ : ℤ ↦ h)
    (R.integrable_embedQFun_translate_diff_sq K φ h) (fun _ ↦ sq_nonneg _)
    (fun _ ↦ measurableSet_Ico) (fun _ ↦ by positivity)
    (fun m ↦ by rw [Real.volume_Ico]; congr 1; ring)
    (((summable_extSeq_diff φ).mul_left (h * Real.sqrt K)).congr fun _ ↦ by ring)
    (fun _ ↦ by positivity) fun x ↦ ?_).trans_eq
    (by rw [← tsum_mul_left]; exact tsum_congr fun _ ↦ by ring)
  obtain ⟨m, hxm⟩ := R.exists_mem_zCell K x
  by_cases hxr : x ∈ rightSub m
  · have hxh_mem : x + h ∈ R.zCell K (m + 1) := by
      simp only [rightSub, zCell, Set.mem_Ico, Int.cast_add, Int.cast_one] at hxr ⊢
      have : (((m : ℝ) + 1) + 1 / 2) / Real.sqrt K - ((m : ℝ) + 1 / 2) / Real.sqrt K =
          (Real.sqrt K)⁻¹ := by field_simp [hs_pos.ne']; ring
      exact ⟨by linarith [show (((m : ℝ) + 1) - 1 / 2) / Real.sqrt K =
        ((m : ℝ) + 1 / 2) / Real.sqrt K by ring], by linarith⟩
    rw [R.norm_embedQFun_sub_sq hxh_mem hxm, tsum_eq_single m]
    · rw [Set.indicator_of_mem hxr]
    · exact fun m' hm' ↦ Set.indicator_of_notMem (Set.disjoint_right.mp
        ((R.zCell_pairwiseDisjoint K hm').mono (hsub_in_cell m') (hsub_in_cell m)) hxr) _
  · have hxh_mem : x + h ∈ R.zCell K m := by
      simp only [rightSub, zCell, Set.mem_Ico, not_and_or, not_le, not_lt] at hxm hxr
      exact hxr.elim (fun hlt ↦ ⟨by linarith only [hxm.1, hh0], by linarith only [hlt]⟩)
        (fun hge ↦ absurd hge (not_le.mpr hxm.2))
    rw [R.norm_embedQFun_sub_sq hxh_mem hxm, sub_self, norm_zero, zero_pow two_ne_zero, mul_zero,
      ENNReal.ofReal_zero]; exact bot_le

private lemma integral_norm_sq_embedQFun_translate_grid (K : ℕ+) (φ : l2Seq) (r : ℕ) :
    ∫ x : ℝ, ‖R.embedQFun K φ (x + (r : ℝ) / Real.sqrt K) - R.embedQFun K φ x‖ ^ 2 ≤
      (r : ℝ) ^ 2 * ∑' m : ℤ, ‖extSeq φ (m + 1) - extSeq φ m‖ ^ 2 := by
  have hs_pos : 0 < Real.sqrt K := Real.sqrt_pos.mpr (Nat.cast_pos.mpr K.pos)
  have hs_j : ∀ j ∈ Finset.range r,
      Summable (fun m : ℤ ↦ ‖extSeq φ (m + (j : ℤ) + 1) - extSeq φ (m + (j : ℤ))‖ ^ 2) :=
    fun j _ ↦ (Equiv.addRight (j : ℤ)).summable_iff.mpr (summable_extSeq_diff φ)
  have hsum_r : Summable (fun m : ℤ ↦ ‖extSeq φ (m + r) - extSeq φ m‖ ^ 2) :=
    Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _)
      (fun m ↦ norm_sub_shift_sq_le (extSeq φ) m r) ((summable_sum hs_j).mul_left (r : ℝ))
  have hcw : ∀ m : ℤ, Real.sqrt K * ‖extSeq φ (m + r) - extSeq φ m‖ ^ 2 * (Real.sqrt K)⁻¹ =
      ‖extSeq φ (m + r) - extSeq φ m‖ ^ 2 :=
    fun _ ↦ by rw [mul_right_comm, mul_inv_cancel₀ hs_pos.ne', one_mul]
  have hle_tsum :
      ∫ x : ℝ, ‖R.embedQFun K φ (x + (r : ℝ) / Real.sqrt K) - R.embedQFun K φ x‖ ^ 2 ≤
        ∑' m : ℤ, ‖extSeq φ (m + r) - extSeq φ m‖ ^ 2 := by
    refine (integral_le_tsum_of_indicator (s := R.zCell K)
      (c := fun m ↦ Real.sqrt K * ‖extSeq φ (m + r) - extSeq φ m‖ ^ 2)
      (w := fun _ : ℤ ↦ (Real.sqrt K)⁻¹)
      (R.integrable_embedQFun_translate_diff_sq K φ ((r : ℝ) / Real.sqrt K))
      (fun _ ↦ sq_nonneg _) (fun _ ↦ measurableSet_Ico) (fun _ ↦ by positivity)
      (fun m ↦ by rw [zCell, Real.volume_Ico]; congr 1; field_simp [hs_pos.ne']; ring)
      (hsum_r.congr fun m ↦ (hcw m).symm) (fun m ↦ by rw [hcw m]; positivity) fun x ↦ ?_).trans_eq
      (tsum_congr hcw)
    obtain ⟨m, hxm⟩ := R.exists_mem_zCell K x
    have hxr : x + (r : ℝ) / Real.sqrt K ∈ R.zCell K (m + r) := by
      simp only [zCell, Set.mem_Ico, Int.cast_add, Int.cast_natCast] at hxm ⊢
      exact ⟨by rw [add_sub_right_comm, add_div]; linarith only [hxm.1],
        by rw [add_right_comm, add_div]; linarith only [hxm.2]⟩
    rw [R.norm_embedQFun_sub_sq hxr hxm, tsum_eq_single m]
    · rw [Set.indicator_of_mem hxm]
    · exact fun m' hm' ↦ Set.indicator_of_notMem
        (Set.disjoint_right.mp (R.zCell_pairwiseDisjoint K hm') hxm) _
  have htsum_le := hsum_r.tsum_le_tsum (fun m ↦ norm_sub_shift_sq_le (extSeq φ) m r)
    ((summable_sum hs_j).mul_left (r : ℝ))
  rw [tsum_mul_left, Summable.tsum_finsetSum hs_j] at htsum_le
  have hshift : ∀ j : ℕ, (∑' b : ℤ, ‖extSeq φ (b + (j : ℤ) + 1) - extSeq φ (b + (j : ℤ))‖ ^ 2) =
      ∑' m : ℤ, ‖extSeq φ (m + 1) - extSeq φ m‖ ^ 2 := fun j ↦
    (Equiv.addRight (j : ℤ)).tsum_eq (fun m : ℤ ↦ ‖extSeq φ (m + 1) - extSeq φ m‖ ^ 2)
  refine hle_tsum.trans (htsum_le.trans_eq ?_)
  rw [Finset.sum_congr rfl fun j _ ↦ hshift j, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  ring

private lemma exists_sqrt_lambda_mu_ge_const_mul_K :
    ∃ K₁ : ℕ+, ∃ ζ > (0 : ℝ), (∀ K : ℕ+, K₁ ≤ K → 2 ≤ R.nRight K) ∧
      ∀ (K n : ℕ+), R.nRight K ≤ (n : ℕ) + 1 →
        ζ * (K : ℝ) ≤ Real.sqrt (R.lambdaRate K n * R.muRate K (n + 1)) := by
  obtain ⟨K₁, hK₁⟩ :=
    ((R.eventually_nRight_div_K_tendsto.eventually (Ioi_mem_nhds (half_lt_self R.xStar_pos))).and
      (Filter.eventually_atTop.mpr
        ⟨⟨Nat.ceil (4 / R.xStar) + 1, by omega⟩, fun _ h ↦ h⟩)).exists_forall_of_atTop
  have hbig : ∀ K : ℕ+, K₁ ≤ K →
      R.xStar / 2 * (K : ℝ) < (R.nRight K : ℝ) ∧ 4 ≤ (K : ℝ) * R.xStar := fun K hK ↦
    ⟨(lt_div_iff₀ (Nat.cast_pos.mpr K.pos)).mp (hK₁ K hK).1, (div_le_iff₀ R.xStar_pos).mp
      ((Nat.le_ceil _).trans (by exact_mod_cast le_trans (Nat.le_succ _) (hK₁ K hK).2))⟩
  have hq4 : 0 < R.xStar / 4 := by linarith [R.xStar_pos]
  let ζ₁ : ℝ := Real.sqrt (R.b (R.xStar / 4) * R.d (R.xStar / 4))
  have hζ₁ : 0 < ζ₁ := Real.sqrt_pos.mpr (mul_pos (R.b_pos hq4) (R.d_pos hq4))
  let ζ₂ : ℝ := Real.sqrt (derivWithin R.b (Set.Ici 0) 0 * derivWithin R.d (Set.Ici 0) 0) / K₁
  have hζ₂ : 0 < ζ₂ := div_pos (Real.sqrt_pos.mpr (mul_pos R.derivWithin_b_zero_pos
    R.derivWithin_d_zero_pos)) (Nat.cast_pos.mpr K₁.pos)
  refine ⟨K₁, min ζ₁ ζ₂, lt_min hζ₁ hζ₂, fun K hK ↦ ?_, fun K n hn ↦ ?_⟩
  · obtain ⟨h1, hmul⟩ := hbig K hK
    exact_mod_cast (by linarith only [h1, hmul] : (2 : ℝ) ≤ (R.nRight K : ℝ))
  · have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr K.pos
    by_cases hK : K₁ ≤ K
    · obtain ⟨h1, hmul⟩ := hbig K hK
      have hn_ge : R.xStar / 4 ≤ (n : ℝ) / K := (le_div_iff₀ hKpos).mpr
        (by linarith only [h1, hmul, (by exact_mod_cast hn : (R.nRight K : ℝ) ≤ (n : ℝ) + 1)])
      have hn1_ge : R.xStar / 4 ≤ ((n + 1 : ℕ+) : ℝ) / K := hn_ge.trans (div_le_div_of_nonneg_right
        (by simp only [PNat.add_coe, PNat.val_ofNat, Nat.cast_add, Nat.cast_one]; linarith)
        hKpos.le)
      have hsq : (ζ₁ * K) ^ 2 ≤ R.lambdaRate K n * R.muRate K (n + 1) := by
        rw [mul_pow, Real.sq_sqrt (mul_pos (R.b_pos hq4) (R.d_pos hq4)).le, R.lambdaRate_def,
          R.muRate_def]
        have hbd := mul_le_mul (R.b_mono hq4.le (div_nonneg (Nat.cast_nonneg _) hKpos.le) hn_ge)
          (R.d_mono hq4.le (div_nonneg (Nat.cast_nonneg _) hKpos.le) hn1_ge) (R.d_pos hq4).le
          (R.b_pos (div_pos (Nat.cast_pos.mpr n.pos) hKpos)).le
        exact (mul_le_mul_of_nonneg_right hbd (sq_nonneg (K : ℝ))).trans_eq (by ring)
      exact (mul_le_mul_of_nonneg_right (min_le_left _ _) hKpos.le).trans
        ((Real.le_sqrt (mul_nonneg hζ₁.le hKpos.le)
          (mul_pos (R.lambdaRate_pos _ _) (R.muRate_pos _ _)).le).mpr hsq)
    · push Not at hK
      have hlam_ge : derivWithin R.b (Set.Ici 0) 0 ≤ R.lambdaRate K n := by
        have hx : 0 < (n : ℝ) / K := div_pos (Nat.cast_pos.mpr n.pos) hKpos
        have hm := R.slope_b_mono le_rfl hx.le hx.le
        rw [slope0_zero, slope0_of_ne_zero _ hx.ne', le_div_iff₀ hx] at hm
        have h1 := mul_le_mul_of_nonneg_left hm hKpos.le
        rw [mul_comm (derivWithin R.b (Set.Ici 0) 0), ← mul_assoc,
          mul_div_cancel₀ _ hKpos.ne', mul_comm, ← R.lambdaRate_def] at h1
        nlinarith only [h1, (by exact_mod_cast n.pos : (1 : ℝ) ≤ (n : ℝ)),
          R.derivWithin_b_zero_pos]
      have hmu_ge : derivWithin R.d (Set.Ici 0) 0 ≤ R.muRate K (n + 1) := by
        nlinarith only [R.derivWithin_d_zero_mul_le_muRate K (n + 1),
          (by exact_mod_cast (n + 1).pos : (1 : ℝ) ≤ ((n + 1 : ℕ+) : ℝ)), R.derivWithin_d_zero_pos]
      have hζ2K : ζ₂ * K ≤
          Real.sqrt (derivWithin R.b (Set.Ici 0) 0 * derivWithin R.d (Set.Ici 0) 0) := by
        dsimp only [ζ₂]; rw [div_mul_eq_mul_div, div_le_iff₀ (Nat.cast_pos.mpr K₁.pos)]
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast hK.le) (Real.sqrt_nonneg _)
      exact (mul_le_mul_of_nonneg_right (min_le_right _ _) hKpos.le).trans (hζ2K.trans
        (Real.sqrt_le_sqrt (mul_le_mul hlam_ge hmu_ge R.derivWithin_d_zero_pos.le
          (R.lambdaRate_pos _ _).le)))

/-- **Lemma `\label{regu}` (Section 5.1, strict-support form).** For every $C > 0$, there exists
$\tilde{C} > 0$ such that for all $K \in \mathbb{Z}_{>0}$, every normalized $\phi \in \ell^2$
supported on $\{n \ge n_r(K)\}$ with discrete Dirichlet energy
$\sum_n \sqrt{\lambda_n^{(K)} \mu_{n+1}^{(K)}} \|\phi(n+1) - \phi(n)\|^2 \le C$, and every
$|h| \le 1$,
$$\int_{\mathbb{R}} |(Q_K \phi)(x + h) - (Q_K \phi)(x)|^2\,\mathrm{d}x \le \tilde{C} |h|.$$ -/
theorem exists_regu_bound_strict {C : ℝ} (hC : 0 < C) :
    ∃ Ctilde > (0 : ℝ), ∀ (K : ℕ+) (φ : l2Seq), ‖φ‖ = 1 →
      (∀ n : ℕ+, (n : ℕ) < R.nRight K → φ n = 0) →
      Summable (fun n : ℕ+ ↦
        Real.sqrt (R.lambdaRate K n * R.muRate K (n + 1)) * ‖φ (n + 1) - φ n‖ ^ 2) →
      (∑' n : ℕ+,
        Real.sqrt (R.lambdaRate K n * R.muRate K (n + 1)) * ‖φ (n + 1) - φ n‖ ^ 2) ≤ C →
      ∀ h : ℝ, |h| ≤ 1 →
        ∫ x : ℝ, ‖(R.embedQ K φ : ℝ → ℂ) (x + h) - (R.embedQ K φ : ℝ → ℂ) x‖ ^ 2 ≤
          Ctilde * |h| := by
  obtain ⟨K₁, ζ, hζ, hK1_nR, hsqrt_ge⟩ := R.exists_sqrt_lambda_mu_ge_const_mul_K
  let M₀ : ℝ := (K₁ : ℝ) + C / ζ; have hM₀ : 0 < M₀ := by positivity
  refine ⟨4 * M₀, by positivity, fun K φ hnorm hsupp hsum henergy h hh ↦ ?_⟩
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr K.pos
  have hs_pos : 0 < Real.sqrt K := Real.sqrt_pos.mpr hKpos
  have hpt_diff : ∀ n : ℕ+, ‖φ (n + 1) - φ n‖ ^ 2 ≤ (ζ * K)⁻¹ *
        (Real.sqrt (R.lambdaRate K n * R.muRate K (n + 1)) * ‖φ (n + 1) - φ n‖ ^ 2) := fun n ↦ by
    by_cases hlow : (n : ℕ) + 1 < R.nRight K
    · rw [hsupp n (by omega), hsupp (n + 1) (by change (n : ℕ) + 1 < R.nRight K; exact hlow),
        sub_self, norm_zero, zero_pow two_ne_zero, mul_zero, mul_zero]
    · push Not at hlow; rw [← mul_assoc]
      exact ((by rw [inv_mul_cancel₀ (mul_pos hζ hKpos).ne', one_mul] :
        ‖φ (n + 1) - φ n‖ ^ 2 = ((ζ * K)⁻¹ * (ζ * K)) * ‖φ (n + 1) - φ n‖ ^ 2).le).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hsqrt_ge K n hlow)
          (inv_nonneg.mpr (mul_pos hζ hKpos).le)) (sq_nonneg _))
  have hEK_le : (∑' m : ℤ, ‖extSeq φ (m + 1) - extSeq φ m‖ ^ 2) ≤ M₀ / K := by
    rw [tsum_extSeq_diff_eq φ]
    have htail_le : (∑' n : ℕ+, ‖φ (n + 1) - φ n‖ ^ 2) ≤ C / (ζ * K) := by
      have h1 := (Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) hpt_diff
        (hsum.mul_left _)).tsum_le_tsum hpt_diff (hsum.mul_left _)
      rw [tsum_mul_left] at h1
      exact (h1.trans (mul_le_mul_of_nonneg_left henergy (by positivity))).trans_eq
        (div_eq_inv_mul _ _).symm
    have hphi1_le : ‖φ 1‖ ^ 2 ≤ (K₁ : ℝ) / K := by
      by_cases hK : K₁ ≤ K
      · rw [hsupp 1 (by change 1 < R.nRight K; have := hK1_nR K hK; omega),
          norm_zero, zero_pow two_ne_zero]; positivity
      · push Not at hK
        exact (by nlinarith only [(lp.norm_apply_le_norm (by norm_num) φ 1).trans hnorm.le,
          norm_nonneg (φ 1)] : ‖φ 1‖ ^ 2 ≤ 1).trans
          ((one_le_div hKpos).mpr (by exact_mod_cast hK.le))
    linarith only [htail_le, hphi1_le, show (K₁ : ℝ) / K + C / (ζ * K) = M₀ / K by
      dsimp only [M₀]; field_simp [hζ.ne', hKpos.ne']]
  have hnonneg : ∀ u : ℝ, 0 ≤ u → u ≤ 1 →
      ∫ x : ℝ, ‖R.embedQFun K φ (x + u) - R.embedQFun K φ x‖ ^ 2 ≤ 4 * M₀ * u := fun u hu0 hu1 ↦ by
    let r : ℕ := Nat.floor (u * Real.sqrt K); let u' : ℝ := u - (r : ℝ) / Real.sqrt K
    have hu'_nonneg : 0 ≤ u' :=
      sub_nonneg.mpr ((div_le_iff₀ hs_pos).mpr (Nat.floor_le (by positivity)))
    have hu'_le : u' ≤ (Real.sqrt K)⁻¹ := by
      have h1 := (lt_div_iff₀ hs_pos).mpr (Nat.lt_floor_add_one (u * Real.sqrt K))
      rw [add_div, ← sub_lt_iff_lt_add'] at h1; linarith only [h1, one_div (Real.sqrt K)]
    have hu'_le_u : u' ≤ u := sub_le_self u (div_nonneg (Nat.cast_nonneg r) hs_pos.le)
    have hr2_le : (r : ℝ) ^ 2 / K ≤ u := by
      have hsq := pow_le_pow_left₀ (Nat.cast_nonneg r)
        (Nat.floor_le (by positivity) : (r : ℝ) ≤ u * Real.sqrt K) 2
      rw [mul_pow, Real.sq_sqrt hKpos.le] at hsq
      nlinarith only [(div_le_iff₀ hKpos).mpr hsq, hu0, hu1]
    have hint1 :=
      (R.integrable_embedQFun_translate_diff_sq K φ u').comp_add_right ((r : ℝ) / Real.sqrt K)
    have hint2 := R.integrable_embedQFun_translate_diff_sq K φ ((r : ℝ) / Real.sqrt K)
    have hint_le : ∫ x : ℝ, ‖R.embedQFun K φ (x + u) - R.embedQFun K φ x‖ ^ 2 ≤
        2 * (∫ x : ℝ, ‖R.embedQFun K φ (x + u') - R.embedQFun K φ x‖ ^ 2) +
        2 * (∫ x : ℝ, ‖R.embedQFun K φ (x + (r : ℝ) / Real.sqrt K) - R.embedQFun K φ x‖ ^ 2) := by
      have h1 := integral_mono (R.integrable_embedQFun_translate_diff_sq K φ u)
        ((hint1.const_mul 2).add (hint2.const_mul 2)) fun x ↦ by
          rw [show x + u = (x + (r : ℝ) / Real.sqrt K) + u' by dsimp only [u']; ring]
          simpa only [sub_add_sub_cancel, Pi.add_apply] using norm_add_sq_le_two
            (R.embedQFun K φ ((x + (r : ℝ) / Real.sqrt K) + u') -
              R.embedQFun K φ (x + (r : ℝ) / Real.sqrt K))
            (R.embedQFun K φ (x + (r : ℝ) / Real.sqrt K) - R.embedQFun K φ x)
      simp only [Pi.add_apply] at h1
      rwa [integral_add (hint1.const_mul 2) (hint2.const_mul 2), integral_const_mul,
        integral_const_mul, integral_add_right_eq_self
          (fun x : ℝ ↦ ‖R.embedQFun K φ (x + u') - R.embedQFun K φ x‖ ^ 2)
          ((r : ℝ) / Real.sqrt K)] at h1
    have hb1 : ∫ x : ℝ, ‖R.embedQFun K φ (x + u') - R.embedQFun K φ x‖ ^ 2 ≤ M₀ * u := by
      have h1 := (R.integral_norm_sq_embedQFun_translate_small K φ hu'_nonneg hu'_le).trans
        (mul_le_mul_of_nonneg_left hEK_le (mul_nonneg hu'_nonneg hs_pos.le))
      have hrew : u' * Real.sqrt K * (M₀ / K) = M₀ * u' * (Real.sqrt K)⁻¹ := by
        field_simp [hs_pos.ne', hKpos.ne']; rw [Real.sq_sqrt hKpos.le]
      exact ((hrew ▸ h1).trans (mul_le_of_le_one_right (mul_nonneg hM₀.le hu'_nonneg)
        (inv_le_one_of_one_le₀ (Real.sqrt_one ▸ Real.sqrt_le_sqrt
          (by exact_mod_cast K.pos))))).trans (mul_le_mul_of_nonneg_left hu'_le_u hM₀.le)
    have hb2 : ∫ x : ℝ, ‖R.embedQFun K φ (x + (r : ℝ) / Real.sqrt K) - R.embedQFun K φ x‖ ^ 2 ≤
        M₀ * u :=
      ((R.integral_norm_sq_embedQFun_translate_grid K φ r).trans
        (mul_le_mul_of_nonneg_left hEK_le (sq_nonneg (r : ℝ)))).trans
        ((show (r : ℝ) ^ 2 * (M₀ / K) = M₀ * ((r : ℝ) ^ 2 / K) by ring).le.trans
          (mul_le_mul_of_nonneg_left hr2_le hM₀.le))
    linarith only [hint_le, hb1, hb2]
  have heq : ∫ x : ℝ, ‖(R.embedQ K φ : ℝ → ℂ) (x + h) - (R.embedQ K φ : ℝ → ℂ) x‖ ^ 2 =
      ∫ x : ℝ, ‖R.embedQFun K φ (x + h) - R.embedQFun K φ x‖ ^ 2 := by
    refine integral_congr_ae ?_
    filter_upwards [(measurePreserving_add_right (volume : Measure ℝ) h).quasiMeasurePreserving
      |>.ae_eq_comp (R.coeFn_embedQ_ae K φ), R.coeFn_embedQ_ae K φ] with x hx1 hx2
    dsimp only [Function.comp_apply] at hx1; rw [hx1, hx2]
  rw [heq]; rcases le_total 0 h with hh0 | hh0
  · rw [abs_of_nonneg hh0] at hh ⊢; exact hnonneg h hh0 hh
  · rw [abs_of_nonpos hh0] at hh ⊢
    rw [show ∫ x : ℝ, ‖R.embedQFun K φ (x + h) - R.embedQFun K φ x‖ ^ 2 =
        ∫ x : ℝ, ‖R.embedQFun K φ (x + (-h)) - R.embedQFun K φ x‖ ^ 2 by
      rw [← integral_add_right_eq_self
        (fun x : ℝ ↦ ‖R.embedQFun K φ (x + (-h)) - R.embedQFun K φ x‖ ^ 2) h]
      exact integral_congr_ae (Eventually.of_forall fun x ↦ by
        dsimp only; rw [show x + h + -h = x by ring, norm_sub_rev])]
    exact hnonneg (-h) (neg_nonneg.mpr hh0) hh

/-- **Lemma `\label{regu}` (Section 5.1).** Same uniform $L^2$-translation equicontinuity bound
under the support assumption $\phi(n) = 0$ for $n \le n_r(K)$. -/
theorem exists_regu_bound {C : ℝ} (hC : 0 < C) :
    ∃ Ctilde > (0 : ℝ), ∀ (K : ℕ+) (φ : l2Seq), ‖φ‖ = 1 →
      (∀ n : ℕ+, (n : ℕ) ≤ R.nRight K → φ n = 0) →
      Summable (fun n : ℕ+ ↦
        Real.sqrt (R.lambdaRate K n * R.muRate K (n + 1)) * ‖φ (n + 1) - φ n‖ ^ 2) →
      (∑' n : ℕ+,
        Real.sqrt (R.lambdaRate K n * R.muRate K (n + 1)) * ‖φ (n + 1) - φ n‖ ^ 2) ≤ C →
      ∀ h : ℝ, |h| ≤ 1 →
        ∫ x : ℝ, ‖(R.embedQ K φ : ℝ → ℂ) (x + h) - (R.embedQ K φ : ℝ → ℂ) x‖ ^ 2 ≤
          Ctilde * |h| := by
  obtain ⟨Ctilde, hCt, hbound⟩ := R.exists_regu_bound_strict hC
  exact ⟨Ctilde, hCt, fun K φ hnorm hsupp hsum henergy h hh ↦
    hbound K φ hnorm (fun n hn ↦ hsupp n hn.le) hsum henergy h hh⟩

end TranslationEquicontinuity

end BirthDeathRates

end Papers.arxiv_2204_10748

end
