module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qinghui Liu, Zhiyi Tang, "The Hausdorff
   dimension of spectrum of a class of gerneralized Thue-Morse Hamiltonians", arXiv:2202.08592,
   https://arxiv.org/abs/2202.08592. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_08592.GtTwoDimensionBound

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Algebra.Polynomial

/-!
# Section 4 ($m = 2$) and Main Hausdorff Dimension Theorems

This module formalizes Section 4, Theorem 1, Corollary 2,
the level-1 $m = 2$ source discrepancy counterexample, and joint intended-domain non-vacuity
witnesses
of Qinghui Liu and Zhiyi Tang, *"The Hausdorff dimension of spectrum of a class of gerneralized
Thue-Morse Hamiltonians"* (`arXiv:2202.08592`), under standard Lean axioms:

- **Section 4 ($m = 2$) & level-1 errata** (`errata_m_eq_two_level_one_counterexample`,
  `errata_m_eq_two_lam_one_concrete_counterexample`, `gtmTwoShiftedSNS`,
  `gtm_dimH_lower_bound_two`): proof that for $\lambda > 0$, $x_1(t) = 2 \implies
  x_2(t) = 2 - 64\lambda^2 t^2 < 2$; repaired two-child SNS starting at $n = 2$; second-order
  derivative recurrence $|x_{k+1}'| \le 80|x_k'| + 256|x_{k-1}'|$; and
  $\dim_H \sigma(H_{2,\lambda}) \ge \log \Lambda_2 / \log \gamma_2 > \log 2 / \log 88$.
- **Headline theorems & non-vacuity**: `gtm_spectrum_dimH_lower_bound`,
  `gtm_spectrum_toReal_dimH_lower_bound`, `tendsto_dimH_spectrum_gtmHamiltonian`, and
  `exists_gtm_spectrum_dimH_witness`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Polynomial Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2202_08592

/-! ### 1. Section 4 ($m = 2$) Level-1 Errata Counterexample and Shifted SNS -/

/-- Exact closed-form evaluation $x_1(t) = (t^2 - \lambda^2)^2 - 4t^2 + 2$ for $m = 2$. -/
theorem traceX_two_one (lam t : ℝ) :
    traceX 2 lam t 1 = (t ^ 2 - lam ^ 2) ^ 2 - 4 * t ^ 2 + 2 := by
  rw [traceX_eq_trace_matM, matM_succ, matM_zero, matN_zero]
  simp only [sq, Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace_fin_two, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]; ring

/-- Exact evaluation $x_2(t) = 2 - 64\lambda^2 t^2$ whenever $m = 2$ and $x_1(t) = 2$. -/
theorem traceX_two_two_of_traceX_two_one_eq_two {lam t : ℝ} (hx1 : traceX 2 lam t 1 = 2) :
    traceX 2 lam t 2 = 2 - 64 * lam ^ 2 * t ^ 2 := by
  have hsq : (t ^ 2 - lam ^ 2) ^ 2 = 4 * t ^ 2 := by
    have h1 := traceX_two_one lam t; rw [hx1] at h1; linarith
  have hy1 : traceY 2 lam t 1 - 2 = -16 * lam ^ 2 * t ^ 2 := by
    have hy := traceY_one_sub_two 2 lam t
    rw [hx1, chebD_two, Polynomial.eval_X, Polynomial.eval_X] at hy
    have hmul : 4 * lam ^ 2 * (t - lam) ^ 2 * (t + lam) ^ 2 =
        4 * lam ^ 2 * (t ^ 2 - lam ^ 2) ^ 2 := by ring
    rw [hmul, hsq] at hy; linarith
  rw [show (2 : ℕ) = 1 + 1 from rfl, traceX_two_succ lam t le_rfl, hx1, hy1]; ring

/-- **Section 4 level-1 errata counterexample**: in `arXiv:2202.08592v1` Section 4, starting the
$m = 2$ inductive band splitting at $n = 1$ claims that for $t_0 < t_1$ in a level-1 band $I \in
\mathscr{F}_1$ with $x_1(t_i) \in \{0, 2\}$, both $x_2(t_0) = 2$ and $x_2(t_1) = 2$. In fact, for
every $\lambda > 0$, one of $t_0, t_1$ has $x_1(t_i) = 2$, and at that point $x_2(t_i) = 2 -
64\lambda^2 t_i^2 < 2$. -/
theorem errata_m_eq_two_level_one_counterexample {lam : ℝ} (hlam : 0 < lam)
    {I : Set ℝ} (hI : I ∈ monotoneBandSet (tracePolyX 2 lam 1))
    {t₀ t₁ : ℝ} (ht₀I : t₀ ∈ I) (ht₁I : t₁ ∈ I) (hlt : t₀ < t₁)
    (ht₀_val : traceX 2 lam t₀ 1 = 0 ∨ traceX 2 lam t₀ 1 = 2)
    (ht₁_val : traceX 2 lam t₁ 1 = 0 ∨ traceX 2 lam t₁ 1 = 2) :
    ¬ (traceX 2 lam t₀ 2 = 2 ∧ traceX 2 lam t₁ 2 = 2) := by
  obtain ⟨u, v, _, hI_eq, _, hcases⟩ := mem_monotoneBandSet_iff_strict.mp hI
  rw [hI_eq] at ht₀I ht₁I
  have hne : traceX 2 lam t₀ 1 ≠ traceX 2 lam t₁ 1 := by
    rcases hcases with ⟨_, _, hmono⟩ | ⟨_, _, hanti⟩
    · exact (hmono ht₀I ht₁I hlt).ne
    · exact (hanti ht₀I ht₁I hlt).ne'
  intro ⟨h0, h1⟩
  have hex2 : ∃ s : ℝ, traceX 2 lam s 1 = 2 ∧ traceX 2 lam s 2 = 2 := by
    rcases ht₀_val with h00 | h02 <;> rcases ht₁_val with h10 | h12
    · exact absurd (h00.trans h10.symm) hne
    · exact ⟨t₁, h12, h1⟩
    · exact ⟨t₀, h02, h0⟩
    · exact absurd (h02.trans h12.symm) hne
  obtain ⟨s, hs1, hs2⟩ := hex2
  have hs_ne0 : s ≠ 0 := by
    rintro rfl
    have h0 := traceX_two_one lam 0
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_sub, even_two,
      Even.neg_pow, mul_zero, sub_zero] at h0
    linarith [pow_pos hlam 4]
  have hs2_eq := traceX_two_two_of_traceX_two_one_eq_two hs1
  have hpos : 0 < 64 * lam ^ 2 * s ^ 2 := by positivity
  linarith

/-- Concrete numerical instance of the Section 4 level-1 counterexample at $\lambda = 1$ and
$t = \sqrt{2} - 1$: $x_1(\sqrt{2} - 1) = 2$, while $x_2(\sqrt{2} - 1) = 2 - 64(\sqrt{2} - 1)^2 <
2$. -/
theorem errata_m_eq_two_lam_one_concrete_counterexample :
    traceX 2 1 (Real.sqrt 2 - 1) 1 = 2 ∧
    traceX 2 1 (Real.sqrt 2 - 1) 2 = 2 - 64 * (Real.sqrt 2 - 1) ^ 2 ∧
    traceX 2 1 (Real.sqrt 2 - 1) 2 < 2 := by
  have hx1 : traceX 2 1 (Real.sqrt 2 - 1) 1 = 2 := by
    have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    rw [traceX_two_one]; linear_combination (Real.sqrt 2 ^ 2 - 4 * Real.sqrt 2 + 2) * hsq
  have hx2 := traceX_two_two_of_traceX_two_one_eq_two hx1
  rw [one_pow, mul_one] at hx2
  have hpos : 0 < Real.sqrt 2 - 1 := by
    linarith [(Real.lt_sqrt (by norm_num)).mpr (by norm_num : (1 : ℝ) ^ 2 < 2)]
  exact ⟨hx1, hx2, by nlinarith [sq_pos_of_ne_zero hpos.ne']⟩

private lemma traceX_two_succ_eq_two_of_zero_or_two (lam t : ℝ) {n : ℕ} (hn : 2 ≤ n)
    (hx : traceX 2 lam t n = 0 ∨ traceX 2 lam t n = 2) :
    traceX 2 lam t (n + 1) = 2 := by
  have heq : (n - 1) + 2 = n + 1 := by omega
  have heq1 : (n - 1) + 1 = n := by omega
  rw [← heq, traceX_two_add_two lam t (by omega : 1 ≤ n - 1), heq1]
  rcases hx with h0 | h2
  · simp [h0]
  · simp [h2]

private lemma deriv_tracePolyX_two_succ_eq_zero_of_zero (lam t : ℝ) {n : ℕ} (hn : 2 ≤ n)
    (hx : traceX 2 lam t n = 0) :
    (Polynomial.derivative (tracePolyX 2 lam (n + 1))).eval t = 0 := by
  have heq : (n - 1) + 2 = n + 1 := by omega
  have heq1 : (n - 1) + 1 = n := by omega
  rw [← heq, tracePolyX_two_add_two lam (by omega : 1 ≤ n - 1)]
  simp only [Polynomial.derivative_add, Polynomial.derivative_ofNat, add_zero,
    Polynomial.derivative_mul, Polynomial.derivative_pow, Nat.cast_ofNat, Nat.reduceSub, pow_one,
    Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, ← traceX_def, heq1, hx]; ring

private lemma deriv_tracePolyX_two_succ_eq_four_mul_of_two (lam t : ℝ) {n : ℕ} (hn : 2 ≤ n)
    (hx : traceX 2 lam t n = 2) :
    (Polynomial.derivative (tracePolyX 2 lam (n + 1))).eval t =
      4 * (traceX 2 lam t (n - 1) ^ 2 - 2) ^ 2 *
        (Polynomial.derivative (tracePolyX 2 lam n)).eval t := by
  have heq : (n - 1) + 2 = n + 1 := by omega
  have heq1 : (n - 1) + 1 = n := by omega
  rw [← heq, tracePolyX_two_add_two lam (by omega : 1 ≤ n - 1)]
  simp only [Polynomial.derivative_add, Polynomial.derivative_ofNat, add_zero,
    Polynomial.derivative_mul, Polynomial.derivative_pow, Nat.cast_ofNat, Nat.reduceSub, pow_one,
    Polynomial.derivative_sub, sub_zero, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_ofNat, Polynomial.eval_pow, Polynomial.eval_sub,
    ← traceX_def, heq1, hx]; ring

/-- Band-splitting step for $m = 2$ and $n \ge 2$ inside $J \in \mathscr{F}_n$. -/
theorem exists_two_band_splitting (lam : ℝ) {n : ℕ} (hn : 2 ≤ n)
    {J : Set ℝ} (hJ : J ∈ monotoneBandSet (tracePolyX 2 lam n)) :
    ∃ t₀ t₁ t0_hat t1_hat : ℝ,
      t₀ < t0_hat ∧ t0_hat < t₁ ∧ t₀ < t1_hat ∧ t1_hat < t₁ ∧
      Set.Icc t₀ t0_hat ⊆ J ∧ Set.Icc t1_hat t₁ ⊆ J ∧
      Set.Icc t₀ t0_hat ∈ monotoneBandSet (tracePolyX 2 lam (n + 1)) ∧
      Set.Icc t1_hat t₁ ∈ monotoneBandSet (tracePolyX 2 lam (n + 1)) ∧
      Set.Icc t₀ t0_hat ≠ Set.Icc t1_hat t₁ := by
  obtain ⟨u, v, huv, rfl, _, hcases⟩ := mem_monotoneBandSet_iff_strict.mp hJ
  obtain ⟨s, ⟨hsI, hxs0⟩, _⟩ :=
    existsUnique_mem_of_mem_monotoneBandSet hJ
      (show (0 : ℝ) ∈ Set.Icc (-2 : ℝ) 2 from ⟨by norm_num, by norm_num⟩)
  have hp_s : (wordTracePoly (gtmWordPotential 2 lam (n + 1))).eval s = 2 := by
    rw [← tracePolyX_eq_wordTracePoly, ← traceX_def,
      traceX_two_succ_eq_two_of_zero_or_two lam s hn (Or.inl hxs0)]
  have hd_s : (Polynomial.derivative (wordTracePoly (gtmWordPotential 2 lam (n + 1)))).eval s =
      0 := by
    rw [← tracePolyX_eq_wordTracePoly]
    exact deriv_tracePolyX_two_succ_eq_zero_of_zero lam s hn hxs0
  obtain ⟨u_s, v_s, hu_lt, hv_gt, hu_band, _, _, _, hv_band, _, _, _, _, henc_u, _, henc_v, _, _⟩ :=
    exists_adjacent_bands_of_eval_eq_two_deriv_eq_zero
      (by rw [length_gtmWordPotential]; exact Nat.one_le_pow _ _ (by omega)) hp_s hd_s
  rw [← tracePolyX_eq_wordTracePoly] at hu_band hv_band henc_u henc_v
  rcases hcases with ⟨hxu, hxv, hmono⟩ | ⟨hxu, hxv, hanti⟩
  · have hus : u < s := lt_of_le_of_ne hsI.1 fun hus_eq ↦ by
      rw [← hus_eq] at hxs0; linarith
    have hsv : s < v := lt_of_le_of_ne hsI.2 fun hsv_eq ↦ by
      rw [hsv_eq] at hxs0; linarith
    have hdv_nn : 0 ≤ (Polynomial.derivative (tracePolyX 2 lam n)).eval v := by
      have htend : Tendsto (slope (fun x ↦ (tracePolyX 2 lam n).eval x) v) (𝓝[<] v)
          (𝓝 ((Polynomial.derivative (tracePolyX 2 lam n)).eval v)) :=
        ((tracePolyX 2 lam n).hasDerivAt v).tendsto_slope.mono_left (nhdsLT_le_nhdsNE v)
      refine ge_of_tendsto htend ?_
      filter_upwards [Ioo_mem_nhdsLT huv] with x hx
      rw [slope_def_field]
      exact div_nonneg_of_nonpos (sub_nonpos.mpr (hmono.monotoneOn
        ⟨hx.1.le, hx.2.le⟩ (Set.right_mem_Icc.mpr huv.le) hx.2.le)) (sub_neg.mpr hx.2).le
    have hdv_succ :
        0 ≤ (Polynomial.derivative (wordTracePoly (gtmWordPotential 2 lam (n + 1)))).eval v := by
      rw [← tracePolyX_eq_wordTracePoly, deriv_tracePolyX_two_succ_eq_four_mul_of_two lam v hn hxv]
      positivity
    have hpv_succ : (wordTracePoly (gtmWordPotential 2 lam (n + 1))).eval v = 2 := by
      rw [← tracePolyX_eq_wordTracePoly, ← traceX_def,
        traceX_two_succ_eq_two_of_zero_or_two lam v hn (Or.inr hxv)]
    obtain ⟨u_v, huv_lt, huv_band, _, _, _, _, henc_uv, _⟩ :=
      exists_left_band_of_eval_eq_two
        (by rw [length_gtmWordPotential]; exact Nat.one_le_pow _ _ (by omega)) hpv_succ hdv_succ
    rw [← tracePolyX_eq_wordTracePoly] at huv_band henc_uv
    have hv_s_lt_v : v_s < v := henc_v v hsv (Or.inl (by
      rw [← traceX_def]; exact traceX_two_succ_eq_two_of_zero_or_two lam v hn (Or.inr hxv)))
    have hs_lt_uv : s < u_v := henc_uv s hsv (Or.inl (by
      rw [← traceX_def]; exact traceX_two_succ_eq_two_of_zero_or_two lam s hn (Or.inl hxs0)))
    refine ⟨s, v, v_s, u_v, hv_gt, hv_s_lt_v, hs_lt_uv, huv_lt,
      Set.Icc_subset_Icc hus.le hv_s_lt_v.le, Set.Icc_subset_Icc (hus.trans hs_lt_uv).le le_rfl,
      hv_band, huv_band, fun heq ↦ hs_lt_uv.ne ((Set.Icc_eq_Icc_iff hv_gt.le).mp heq).1⟩
  · have hus : u < s := lt_of_le_of_ne hsI.1 fun hus_eq ↦ by
      rw [← hus_eq] at hxs0; linarith
    have hsv : s < v := lt_of_le_of_ne hsI.2 fun hsv_eq ↦ by
      rw [hsv_eq] at hxs0; linarith
    have hdu_np : (Polynomial.derivative (tracePolyX 2 lam n)).eval u ≤ 0 := by
      have htend : Tendsto (slope (fun x ↦ (tracePolyX 2 lam n).eval x) u) (𝓝[>] u)
          (𝓝 ((Polynomial.derivative (tracePolyX 2 lam n)).eval u)) :=
        ((tracePolyX 2 lam n).hasDerivAt u).tendsto_slope.mono_left (nhdsGT_le_nhdsNE u)
      refine le_of_tendsto htend ?_
      filter_upwards [Ioo_mem_nhdsGT huv] with x hx
      rw [slope_def_field]
      exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hanti.antitoneOn
        (Set.left_mem_Icc.mpr huv.le) ⟨hx.1.le, hx.2.le⟩ hx.1.le)) (sub_pos.mpr hx.1).le
    have hdu_succ :
        (Polynomial.derivative (wordTracePoly (gtmWordPotential 2 lam (n + 1)))).eval u ≤ 0 := by
      rw [← tracePolyX_eq_wordTracePoly, deriv_tracePolyX_two_succ_eq_four_mul_of_two lam u hn hxu]
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hdu_np
    have hpu_succ : (wordTracePoly (gtmWordPotential 2 lam (n + 1))).eval u = 2 := by
      rw [← tracePolyX_eq_wordTracePoly, ← traceX_def,
        traceX_two_succ_eq_two_of_zero_or_two lam u hn (Or.inr hxu)]
    obtain ⟨v_u, hvu_gt, hvu_band, _, _, _, _, henc_vu, _⟩ :=
      exists_right_band_of_eval_eq_two
        (by rw [length_gtmWordPotential]; exact Nat.one_le_pow _ _ (by omega)) hpu_succ hdu_succ
    rw [← tracePolyX_eq_wordTracePoly] at hvu_band henc_vu
    have hvu_lt_s : v_u < s := henc_vu s hus (Or.inl (by
      rw [← traceX_def]; exact traceX_two_succ_eq_two_of_zero_or_two lam s hn (Or.inl hxs0)))
    have hu_lt_us : u < u_s := henc_u u hus (Or.inl (by
      rw [← traceX_def]; exact traceX_two_succ_eq_two_of_zero_or_two lam u hn (Or.inr hxu)))
    refine ⟨u, s, v_u, u_s, hvu_gt, hvu_lt_s, hu_lt_us, hu_lt,
      Set.Icc_subset_Icc le_rfl (hvu_lt_s.trans hsv).le, Set.Icc_subset_Icc hu_lt_us.le hsv.le,
      hvu_band, hu_band, fun heq ↦ hu_lt_us.ne ((Set.Icc_eq_Icc_iff hvu_gt.le).mp heq).1⟩

/-- Repaired two-child band pair $P_J = \{[t_0, \hat{t}_0], [\hat{t}_1, t_1]\} \subset
\mathscr{F}_{n+1}$ inside $J \in \mathscr{F}_n$ for $m = 2$ and $n \ge 2$. -/
def gtmTwoChildren (lam : ℝ) (n : ℕ) (J : Set ℝ) : Set (Set ℝ) := by
  classical
  exact if hn : 2 ≤ n then
    if hJ : J ∈ monotoneBandSet (tracePolyX 2 lam n) then
      let sp := exists_two_band_splitting lam hn hJ
      let t₀ := Classical.choose sp
      let t₁ := Classical.choose (Classical.choose_spec sp)
      let t0_hat := Classical.choose (Classical.choose_spec (Classical.choose_spec sp))
      let t1_hat := Classical.choose
        (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec sp)))
      {Set.Icc t₀ t0_hat, Set.Icc t1_hat t₁}
    else ∅
  else ∅

private lemma gtmTwoChildren_spec (lam : ℝ) {n : ℕ} (hn : 2 ≤ n)
    {J : Set ℝ} (hJ : J ∈ monotoneBandSet (tracePolyX 2 lam n)) :
    (gtmTwoChildren lam n J).Finite ∧
    (gtmTwoChildren lam n J).Nonempty ∧
    (gtmTwoChildren lam n J).ncard = 2 ∧
    (∀ K ∈ gtmTwoChildren lam n J, K ∈ monotoneBandSet (tracePolyX 2 lam (n + 1)) ∧ K ⊆ J) := by
  classical
  have hdef : gtmTwoChildren lam n J =
      let sp := exists_two_band_splitting lam hn hJ
      let t₀ := Classical.choose sp
      let t₁ := Classical.choose (Classical.choose_spec sp)
      let t0_hat := Classical.choose (Classical.choose_spec (Classical.choose_spec sp))
      let t1_hat := Classical.choose
        (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec sp)))
      {Set.Icc t₀ t0_hat, Set.Icc t1_hat t₁} := by
    unfold gtmTwoChildren; rw [dite_eq_left hn, dite_eq_left hJ]
  set sp := exists_two_band_splitting lam hn hJ
  set t₀ := Classical.choose sp
  set t₁ := Classical.choose (Classical.choose_spec sp)
  set t0_hat := Classical.choose (Classical.choose_spec (Classical.choose_spec sp))
  set t1_hat := Classical.choose
    (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec sp)))
  obtain ⟨_, _, _, _, hsub0, hsub1, hb0, hb1, hne⟩ :=
    Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec sp)))
  rw [hdef]
  refine ⟨(Set.finite_singleton _).insert _, Set.insert_nonempty _ _, Set.ncard_pair hne, ?_⟩
  rintro K (rfl | hK)
  · exact ⟨hb0, hsub0⟩
  · rw [Set.mem_singleton_iff.mp hK]; exact ⟨hb1, hsub1⟩

/-- Unshifted levels $(\mathscr{G}_n)_{n \ge 2}$ for $m = 2$, initialized at $n = 2$. -/
def gtmTwoRawLevel (lam : ℝ) : ℕ → Set (Set ℝ)
  | 0 => ∅
  | 1 => ∅
  | 2 => {Classical.choose (gtm_monotoneBandSet_properties (by omega : 1 ≤ 2) lam 2).2.1}
  | n + 3 => ⋃ J ∈ gtmTwoRawLevel lam (n + 2), gtmTwoChildren lam (n + 2) J

/-- Level-shifted separating nested structure $k \mapsto \mathscr{G}_{k+1}$ ($k \ge 1$) for
$m = 2$, initialized at a level-2 Floquet band $I_2 \in \mathscr{F}_2$. -/
def gtmTwoShiftedSNS (lam : ℝ) (k : ℕ) : Set (Set ℝ) :=
  if k = 0 then ∅ else gtmTwoRawLevel lam (k + 1)

private lemma gtmTwoShiftedSNS_properties (lam : ℝ) :
    IsSeparatingNestedStructure (gtmTwoShiftedSNS lam) ∧
    (gtmTwoShiftedSNS lam 1).ncard = 1 ∧
    (∀ k : ℕ, 1 ≤ k → ∀ J ∈ gtmTwoShiftedSNS lam k,
      {K ∈ gtmTwoShiftedSNS lam (k + 1) | K ⊆ J}.ncard = 2) ∧
    (∀ k : ℕ, 1 ≤ k → ∀ J ∈ gtmTwoShiftedSNS lam k,
      J ∈ monotoneBandSet (tracePolyX 2 lam (k + 1))) :=
  monotoneBand_sns_properties (by omega : 1 ≤ 2) lam 1 2
    (gtmTwoShiftedSNS lam) (fun k J ↦ gtmTwoChildren lam (k + 1) J)
    ⟨_, by rw [gtmTwoShiftedSNS, ite_eq_right_iff.mpr fun h ↦ absurd h one_ne_zero, gtmTwoRawLevel],
      Classical.choose_spec (gtm_monotoneBandSet_properties (by omega : 1 ≤ 2) lam 2).2.1⟩
    (fun k ↦ by
      rw [gtmTwoShiftedSNS, ite_eq_right_iff.mpr fun h ↦ absurd h (by omega),
        gtmTwoShiftedSNS, ite_eq_right_iff.mpr fun h ↦ absurd h (by omega),
        show k + 2 + 1 = k + 3 by omega, gtmTwoRawLevel])
    (fun k hk J hJ ↦ gtmTwoChildren_spec lam (by omega) hJ)

private lemma deriv_tracePolyX_two_add_two (lam t : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    (Polynomial.derivative (tracePolyX 2 lam (k + 2))).eval t =
      traceX 2 lam t (k + 1) * (3 * traceX 2 lam t (k + 1) - 4) *
        (traceX 2 lam t k ^ 2 - 2) ^ 2 *
        (Polynomial.derivative (tracePolyX 2 lam (k + 1))).eval t +
      4 * traceX 2 lam t k * traceX 2 lam t (k + 1) ^ 2 *
        (traceX 2 lam t (k + 1) - 2) * (traceX 2 lam t k ^ 2 - 2) *
        (Polynomial.derivative (tracePolyX 2 lam k)).eval t := by
  rw [tracePolyX_two_add_two lam hk]
  simp only [Polynomial.derivative_add, Polynomial.derivative_ofNat, add_zero,
    Polynomial.derivative_mul, Polynomial.derivative_pow, Nat.cast_ofNat, Nat.reduceSub, pow_one,
    Polynomial.derivative_sub, sub_zero, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_ofNat, Polynomial.eval_pow, Polynomial.eval_sub,
    ← traceX_def]; ring

private lemma two_deriv_step_bound (lam t : ℝ) {k : ℕ} (hk : 1 ≤ k)
    (hxk : |traceX 2 lam t k| ≤ 2) (hxk1 : |traceX 2 lam t (k + 1)| ≤ 2) :
    |(Polynomial.derivative (tracePolyX 2 lam (k + 2))).eval t| ≤
      80 * |(Polynomial.derivative (tracePolyX 2 lam (k + 1))).eval t| +
        256 * |(Polynomial.derivative (tracePolyX 2 lam k)).eval t| := by
  have h1 : |3 * traceX 2 lam t (k + 1) - 4| ≤ 10 := by
    rw [abs_le]; constructor <;> linarith [(abs_le.mp hxk1).1, (abs_le.mp hxk1).2]
  have h2 : |traceX 2 lam t (k + 1) - 2| ≤ 4 := by
    rw [abs_le]; constructor <;> linarith [(abs_le.mp hxk1).1, (abs_le.mp hxk1).2]
  have hxk_sq : traceX 2 lam t k ^ 2 ≤ 4 := by
    have := pow_le_pow_left₀ (abs_nonneg _) hxk 2; rw [sq_abs] at this; linarith
  have hxk1_sq : traceX 2 lam t (k + 1) ^ 2 ≤ 4 := by
    have := pow_le_pow_left₀ (abs_nonneg _) hxk1 2; rw [sq_abs] at this; linarith
  have h3 : |traceX 2 lam t k ^ 2 - 2| ≤ 2 := by
    rw [abs_le]; constructor <;> linarith [sq_nonneg (traceX 2 lam t k)]
  have h3_sq : (traceX 2 lam t k ^ 2 - 2) ^ 2 ≤ 4 := by
    have := pow_le_pow_left₀ (abs_nonneg _) h3 2; rw [sq_abs] at this; linarith
  have hc1 : |traceX 2 lam t (k + 1)| * |3 * traceX 2 lam t (k + 1) - 4| *
      (traceX 2 lam t k ^ 2 - 2) ^ 2 ≤ 80 := by
    calc _ ≤ ((2 : ℝ) * 10) * 4 := by gcongr
      _ = 80 := by norm_num
  have hc2 : 4 * |traceX 2 lam t k| * traceX 2 lam t (k + 1) ^ 2 *
      |traceX 2 lam t (k + 1) - 2| * |traceX 2 lam t k ^ 2 - 2| ≤ 256 := by
    calc _ ≤ ((((4 : ℝ) * 2) * 4) * 4) * 2 := by gcongr
      _ = 256 := by norm_num
  rw [deriv_tracePolyX_two_add_two lam t hk]
  calc _ ≤ |traceX 2 lam t (k + 1) * (3 * traceX 2 lam t (k + 1) - 4) *
            (traceX 2 lam t k ^ 2 - 2) ^ 2 *
            (Polynomial.derivative (tracePolyX 2 lam (k + 1))).eval t| +
          |4 * traceX 2 lam t k * traceX 2 lam t (k + 1) ^ 2 *
            (traceX 2 lam t (k + 1) - 2) * (traceX 2 lam t k ^ 2 - 2) *
            (Polynomial.derivative (tracePolyX 2 lam k)).eval t| := abs_add_le _ _
    _ = |traceX 2 lam t (k + 1)| * |3 * traceX 2 lam t (k + 1) - 4| *
          (traceX 2 lam t k ^ 2 - 2) ^ 2 *
          |(Polynomial.derivative (tracePolyX 2 lam (k + 1))).eval t| +
        4 * |traceX 2 lam t k| * traceX 2 lam t (k + 1) ^ 2 *
          |traceX 2 lam t (k + 1) - 2| * |traceX 2 lam t k ^ 2 - 2| *
          |(Polynomial.derivative (tracePolyX 2 lam k)).eval t| := by
        simp only [abs_mul, abs_pow, sq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]
    _ ≤ 80 * |(Polynomial.derivative (tracePolyX 2 lam (k + 1))).eval t| +
          256 * |(Polynomial.derivative (tracePolyX 2 lam k)).eval t| := by gcongr

private lemma exists_two_diam_lower_bound (lam : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 1 ≤ k → ∀ J ∈ gtmTwoShiftedSNS lam k,
      C * (gtmGamma 2)⁻¹ ^ k ≤ Metric.diam J := by
  obtain ⟨hSNS, _, _, hsub_band⟩ := gtmTwoShiftedSNS_properties lam
  let γ := gtmGamma 2
  have hγ_pos : 0 < γ := zero_lt_one.trans (one_lt_gtmGamma (by omega))
  let β : ℝ := 256 / γ
  have hβ_pos : 0 < β := div_pos (by norm_num) hγ_pos
  have hβ_eq1 : 80 + β = γ := by
    have hquad : γ ^ 2 - 80 * γ - 256 = 0 := gtmGamma_two_quad
    dsimp only [β]; field_simp [hγ_pos.ne']; linear_combination -hquad
  have hβ_eq2 : 256 = γ * β := by dsimp only [β]; field_simp [hγ_pos.ne']
  refine exists_diam_lower_bound_of_lyapunov lam 1 hSNS
    (by rw [gtmTwoShiftedSNS, ite_eq_right_iff.mpr fun h ↦ absurd h one_ne_zero, gtmTwoRawLevel])
    hsub_band hγ_pos hβ_pos
    (fun k t ↦ |(Polynomial.derivative (tracePolyX 2 lam k)).eval t|)
    (fun _ _ ↦ abs_nonneg _)
    (continuous_abs.comp (Polynomial.derivative (tracePolyX 2 lam 2)).continuous)
    fun n hn3 r hr J hJ t htJ ↦ ?_
  have hband_le2 : ∀ q : ℕ, 2 ≤ q → q ≤ n + 1 → |traceX 2 lam t q| ≤ 2 := by
    intro q hq2 hqn1
    have hlev : 1 ≤ q - 1 := by omega
    have heq_q : (q - 1) + 1 = q := by omega
    have hn_eq : (q - 1) + (n - (q - 1)) = n := by omega
    have hJ' : J ∈ gtmTwoShiftedSNS lam ((q - 1) + (n - (q - 1))) := by rwa [hn_eq]
    obtain ⟨Im, hIm, hJIm⟩ := nested_ancestor_exists hSNS hlev (n - (q - 1)) hJ'
    have hmem : (tracePolyX 2 lam q).eval t ∈ (fun s ↦ (tracePolyX 2 lam q).eval s) '' Im :=
      ⟨t, hJIm htJ, rfl⟩
    have hIm_band : Im ∈ monotoneBandSet (tracePolyX 2 lam q) := by
      have := hsub_band (q - 1) hlev Im hIm; rwa [heq_q] at this
    rw [hIm_band.2.2] at hmem; exact abs_le.mpr hmem
  have hstep := two_deriv_step_bound lam t (by omega : 1 ≤ 2 + r)
    (hband_le2 (2 + r) (by omega) (by omega))
    (hband_le2 ((2 + r) + 1) (by omega) (by omega))
  have heq1 : (2 + r) + 2 = 2 + (r + 1) + 1 := by omega
  have heq2 : (2 + r) + 1 = 2 + (r + 1) := by omega
  rw [heq1, heq2] at hstep
  calc |(Polynomial.derivative (tracePolyX 2 lam (2 + (r + 1) + 1))).eval t| +
          β * |(Polynomial.derivative (tracePolyX 2 lam (2 + (r + 1)))).eval t|
      ≤ (80 * |(Polynomial.derivative (tracePolyX 2 lam (2 + (r + 1)))).eval t| +
          256 * |(Polynomial.derivative (tracePolyX 2 lam (2 + r))).eval t|) +
        β * |(Polynomial.derivative (tracePolyX 2 lam (2 + (r + 1)))).eval t| :=
        add_le_add_left hstep _
    _ = γ * (|(Polynomial.derivative (tracePolyX 2 lam (2 + r + 1))).eval t| +
          β * |(Polynomial.derivative (tracePolyX 2 lam (2 + r))).eval t|) := by
        calc _ = (80 + β) * |(Polynomial.derivative (tracePolyX 2 lam (2 + r + 1))).eval t| +
                256 * |(Polynomial.derivative (tracePolyX 2 lam (2 + r))).eval t| := by
              rw [heq2]; ring
          _ = _ := by rw [hβ_eq1, hβ_eq2]; ring

/-- **Section 4 Hausdorff dimension lower bound ($m = 2$)**: for any $\lambda \in \mathbb{R}$,
the limit set of `gtmTwoShiftedSNS lam` lies in $\sigma(H_{2,\lambda})$ and satisfies
$\log 2 / \log 88 < \log \Lambda_2 / \log \gamma_2 \le \dim_H(\text{snsLimitSet})$. -/
theorem gtm_dimH_lower_bound_two (lam : ℝ) :
    snsLimitSet (gtmTwoShiftedSNS lam) ⊆ spectrum ℝ (gtmHamiltonian 2 lam) ∧
    Real.log 2 / Real.log 88 < Real.log (gtmLambda 2) / Real.log (gtmGamma 2) ∧
    ENNReal.ofReal (Real.log (gtmLambda 2) / Real.log (gtmGamma 2)) ≤
      dimH (snsLimitSet (gtmTwoShiftedSNS lam)) := by
  obtain ⟨hSNS, hcard1, hbranch, hsub_band⟩ := gtmTwoShiftedSNS_properties lam
  obtain ⟨C, hC_pos, hlen⟩ := exists_two_diam_lower_bound lam
  have hstrict : Real.log 2 / Real.log 88 < Real.log (gtmLambda 2) / Real.log (gtmGamma 2) := by
    rw [gtmLambda_two, Nat.cast_ofNat]
    exact div_lt_div_of_pos_left (Real.log_pos (by norm_num))
      (Real.log_pos (one_lt_gtmGamma (by omega)))
      (Real.log_lt_log (zero_lt_one.trans (one_lt_gtmGamma (by omega))) gtmGamma_two_lt_88)
  refine ⟨snsLimitSet_subset_spectrum_of_subset_sigmaSet (by omega) lam fun n hn I hI ↦ ?_,
    hstrict, ?_⟩
  · refine ⟨n + 1, Nat.le_succ n, ?_⟩
    rw [← (gtm_monotoneBandSet_properties (by omega : 1 ≤ 2) lam (n + 1)).2.2.2]
    exact Set.subset_sUnion_of_mem (hsub_band n hn I hI)
  · simpa [gtmLambda_two] using sns_dimH_lower_bound_of_uniform_branching hSNS hcard1
      (by omega : 1 ≤ 2) hbranch (one_lt_gtmGamma (by omega)) hC_pos hlen

/-! ### 2. Headline Theorems and Non-Vacuity -/

private lemma gtm_log_ratio_strict_gt {m : ℕ} (hm : 2 ≤ m) :
    Real.log (gtmLambda m) / Real.log (64 * (m : ℝ) + 4) <
      Real.log (gtmLambda m) / Real.log (gtmGamma m) := by
  have hlam2 : (2 : ℝ) ≤ (gtmLambda m : ℝ) := Nat.cast_le.mpr (two_le_gtmLambda hm)
  exact div_lt_div_of_pos_left (Real.log_pos (by linarith))
    (Real.log_pos (one_lt_gtmGamma hm))
    (Real.log_lt_log (zero_lt_one.trans (one_lt_gtmGamma hm)) (gtmGamma_lt hm))

/-- **Theorem 1 (, `ℝ≥0∞` form)**: for every integer $m \ge 2$ and coupling
$\lambda > 0$,
$$\dim_H \sigma(H_{m,\lambda}) \ge \frac{\log \Lambda_m}{\log \gamma_m} >
  \frac{\log \Lambda_m}{\log(64m + 4)}.$$ -/
theorem gtm_spectrum_dimH_lower_bound {m : ℕ} (hm : 2 ≤ m) {lam : ℝ} (hlam : 0 < lam) :
    Real.log (gtmLambda m) / Real.log (64 * (m : ℝ) + 4) <
      Real.log (gtmLambda m) / Real.log (gtmGamma m) ∧
    ENNReal.ofReal (Real.log (gtmLambda m) / Real.log (gtmGamma m)) ≤
      dimH (spectrum ℝ (gtmHamiltonian m lam)) := by
  have _ := hlam
  refine ⟨gtm_log_ratio_strict_gt hm, ?_⟩
  rcases eq_or_lt_of_le hm with rfl | hgt
  · obtain ⟨hsub, _, hdim⟩ := gtm_dimH_lower_bound_two lam
    exact hdim.trans (dimH_mono hsub)
  · obtain ⟨hsub, hdim⟩ := gtm_dimH_lower_bound_of_gt_two hgt lam
    exact hdim.trans (dimH_mono hsub)

/-- **Theorem 1 (, real-valued form)**: for every integer $m \ge 2$ and coupling
$\lambda > 0$,
$$\frac{\log \Lambda_m}{\log(64m + 4)} < \frac{\log \Lambda_m}{\log \gamma_m} \le
  (\dim_H \sigma(H_{m,\lambda})).\mathrm{toReal}.$$ -/
theorem gtm_spectrum_toReal_dimH_lower_bound {m : ℕ} (hm : 2 ≤ m) {lam : ℝ} (hlam : 0 < lam) :
    Real.log (gtmLambda m) / Real.log (64 * (m : ℝ) + 4) <
      Real.log (gtmLambda m) / Real.log (gtmGamma m) ∧
    Real.log (gtmLambda m) / Real.log (gtmGamma m) ≤
      (dimH (spectrum ℝ (gtmHamiltonian m lam))).toReal := by
  obtain ⟨hstrict, hdim⟩ := gtm_spectrum_dimH_lower_bound hm hlam
  have hnonneg : 0 ≤ Real.log (gtmLambda m) / Real.log (gtmGamma m) := by
    have hlam2 : (2 : ℝ) ≤ (gtmLambda m : ℝ) := Nat.cast_le.mpr (two_le_gtmLambda hm)
    exact div_nonneg (Real.log_nonneg (by linarith)) (Real.log_pos (one_lt_gtmGamma hm)).le
  have h_ne_top : dimH (spectrum ℝ (gtmHamiltonian m lam)) ≠ ⊤ := by
    have hle1 : dimH (spectrum ℝ (gtmHamiltonian m lam)) ≤ 1 := by
      simpa only [Real.dimH_univ] using
        dimH_mono (Set.subset_univ (spectrum ℝ (gtmHamiltonian m lam)))
    exact (hle1.trans_lt ENNReal.one_lt_top).ne
  have htoReal := ENNReal.toReal_mono h_ne_top hdim
  rw [ENNReal.toReal_ofReal hnonneg] at htoReal
  exact ⟨hstrict, htoReal⟩

private lemma tendsto_log_sub_three_div_log_linear :
    Tendsto (fun m : ℕ ↦ Real.log ((m - 3 : ℕ) : ℝ) / Real.log (64 * (m : ℝ) + 4))
      atTop (𝓝 1) := by
  have hlogm : Tendsto (fun m : ℕ ↦ Real.log (m : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hinv : Tendsto (fun m : ℕ ↦ (m : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hnum_arg : Tendsto (fun m : ℕ ↦ (1 : ℝ) - 3 * (m : ℝ)⁻¹) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (hinv.const_mul 3)
  have hden_arg : Tendsto (fun m : ℕ ↦ (64 : ℝ) + 4 * (m : ℝ)⁻¹) atTop (𝓝 64) := by
    simpa using (tendsto_const_nhds (x := (64 : ℝ))).add (hinv.const_mul 4)
  have hnum_log : Tendsto (fun m : ℕ ↦ Real.log (1 - 3 * (m : ℝ)⁻¹) / Real.log (m : ℝ))
      atTop (𝓝 0) :=
    (Real.continuousAt_log one_ne_zero).tendsto.comp hnum_arg |>.div_atTop hlogm
  have hden_log : Tendsto (fun m : ℕ ↦ Real.log (64 + 4 * (m : ℝ)⁻¹) / Real.log (m : ℝ))
      atTop (𝓝 0) :=
    (Real.continuousAt_log (by norm_num)).tendsto.comp hden_arg |>.div_atTop hlogm
  have hquot : Tendsto
      (fun m : ℕ ↦ (1 + Real.log (1 - 3 * (m : ℝ)⁻¹) / Real.log (m : ℝ)) /
        (1 + Real.log (64 + 4 * (m : ℝ)⁻¹) / Real.log (m : ℝ)))
      atTop (𝓝 1) := by
    have h1 : Tendsto (fun m : ℕ ↦ (1 : ℝ) + Real.log (1 - 3 * (m : ℝ)⁻¹) / Real.log (m : ℝ))
        atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add hnum_log
    have h2 : Tendsto (fun m : ℕ ↦ (1 : ℝ) + Real.log (64 + 4 * (m : ℝ)⁻¹) / Real.log (m : ℝ))
        atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add hden_log
    simpa only [div_one, Pi.div_def] using Tendsto.div h1 h2 one_ne_zero
  refine Tendsto.congr' ?_ hquot
  filter_upwards [Filter.Ici_mem_atTop 4] with m (hm : 4 ≤ m)
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlogm_ne : Real.log (m : ℝ) ≠ 0 :=
    (Real.log_pos (by exact_mod_cast (by omega : 1 < m))).ne'
  have hsub_cast : ((m - 3 : ℕ) : ℝ) = (m : ℝ) * (1 - 3 * (m : ℝ)⁻¹) := by
    rw [Nat.cast_sub (by omega : 3 ≤ m), Nat.cast_ofNat]; field_simp [hm_pos.ne']
  have hden_cast : 64 * (m : ℝ) + 4 = (m : ℝ) * (64 + 4 * (m : ℝ)⁻¹) := by
    field_simp [hm_pos.ne']
  have hnum_pos : 0 < 1 - 3 * (m : ℝ)⁻¹ := by
    have : 3 * (m : ℝ)⁻¹ < 1 := by
      rw [mul_inv_lt_iff₀ hm_pos]; exact_mod_cast (by omega : 3 < 1 * m)
    linarith
  have hden_pos : 0 < 64 + 4 * (m : ℝ)⁻¹ := by positivity
  rw [hsub_cast, hden_cast, Real.log_mul hm_pos.ne' hnum_pos.ne',
    Real.log_mul hm_pos.ne' hden_pos.ne']
  have h1 : (Real.log (m : ℝ) + Real.log (1 - 3 * (m : ℝ)⁻¹)) / Real.log (m : ℝ) =
      1 + Real.log (1 - 3 * (m : ℝ)⁻¹) / Real.log (m : ℝ) := by
    rw [add_div, div_self hlogm_ne]
  have h2 : (Real.log (m : ℝ) + Real.log (64 + 4 * (m : ℝ)⁻¹)) / Real.log (m : ℝ) =
      1 + Real.log (64 + 4 * (m : ℝ)⁻¹) / Real.log (m : ℝ) := by
    rw [add_div, div_self hlogm_ne]
  rw [← h1, ← h2]
  exact div_div_div_cancel_right₀ hlogm_ne
    (Real.log (m : ℝ) + Real.log (1 - 3 * (m : ℝ)⁻¹))
    (Real.log (m : ℝ) + Real.log (64 + 4 * (m : ℝ)⁻¹))

/-- **Corollary 2**: for every coupling $\lambda > 0$, the Hausdorff
dimension of the spectrum of the generalized Thue–Morse Hamiltonian $H_{m,\lambda}$ tends to $1$
as $m \to \infty$:
$$\lim_{m \to \infty} \dim_H \sigma(H_{m,\lambda}) = 1.$$ -/
theorem tendsto_dimH_spectrum_gtmHamiltonian {lam : ℝ} (hlam : 0 < lam) :
    Tendsto (fun m : ℕ ↦ (dimH (spectrum ℝ (gtmHamiltonian m lam))).toReal) atTop (𝓝 1) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_log_sub_three_div_log_linear
    tendsto_const_nhds ?_ ?_
  · filter_upwards [Filter.Ici_mem_atTop 4] with m (hm : 4 ≤ m)
    obtain ⟨hstrict, hdim⟩ := gtm_spectrum_toReal_dimH_lower_bound (by omega : 2 ≤ m) hlam
    have hm3_pos : (0 : ℝ) < ((m - 3 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlam_ge : ((m - 3 : ℕ) : ℝ) ≤ (gtmLambda m : ℝ) :=
      Nat.cast_le.mpr (sub_three_le_gtmLambda (by omega))
    have hden_pos : 0 < Real.log (64 * (m : ℝ) + 4) :=
      Real.log_pos (by have : (4 : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm; linarith)
    have hlog_le : Real.log ((m - 3 : ℕ) : ℝ) / Real.log (64 * (m : ℝ) + 4) ≤
        Real.log (gtmLambda m) / Real.log (64 * (m : ℝ) + 4) :=
      div_le_div_of_nonneg_right (Real.log_le_log hm3_pos hlam_ge) hden_pos.le
    linarith
  · filter_upwards with m
    have hle1 : dimH (spectrum ℝ (gtmHamiltonian m lam)) ≤ 1 := by
      simpa only [Real.dimH_univ] using
        dimH_mono (Set.subset_univ (spectrum ℝ (gtmHamiltonian m lam)))
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top hle1

/-- **Joint intended-domain non-vacuity witness**: concrete verification at $(m = 3, \lambda = 1)$
and $(m = 2, \lambda = 1)$ that $\sigma(H_{m,\lambda})$ is compact, nonempty, and satisfies the
exact strict and non-strict Hausdorff dimension lower bounds of Theorem 1. -/
theorem exists_gtm_spectrum_dimH_witness :
    (IsCompact (spectrum ℝ (gtmHamiltonian 3 1)) ∧
      (spectrum ℝ (gtmHamiltonian 3 1)).Nonempty ∧
      Real.log (gtmLambda 3) / Real.log (64 * (3 : ℝ) + 4) <
        Real.log (gtmLambda 3) / Real.log (gtmGamma 3) ∧
      Real.log (gtmLambda 3) / Real.log (gtmGamma 3) ≤
        (dimH (spectrum ℝ (gtmHamiltonian 3 1))).toReal) ∧
    (IsCompact (spectrum ℝ (gtmHamiltonian 2 1)) ∧
      (spectrum ℝ (gtmHamiltonian 2 1)).Nonempty ∧
      Real.log 2 / Real.log 88 < Real.log (gtmLambda 2) / Real.log (gtmGamma 2) ∧
      Real.log (gtmLambda 2) / Real.log (gtmGamma 2) ≤
        (dimH (spectrum ℝ (gtmHamiltonian 2 1))).toReal) := by
  obtain ⟨h3_lt, h3_le⟩ := gtm_spectrum_toReal_dimH_lower_bound (m := 3) (by omega) zero_lt_one
  obtain ⟨h2_lt, h2_le⟩ := gtm_spectrum_toReal_dimH_lower_bound (m := 2) (by omega) zero_lt_one
  have h2_88 : Real.log 2 / Real.log 88 < Real.log (gtmLambda 2) / Real.log (gtmGamma 2) := by
    rw [gtmLambda_two, Nat.cast_ofNat]
    exact div_lt_div_of_pos_left (Real.log_pos (by norm_num))
      (Real.log_pos (one_lt_gtmGamma (by omega)))
      (Real.log_lt_log (zero_lt_one.trans (one_lt_gtmGamma (by omega))) gtmGamma_two_lt_88)
  exact ⟨⟨isCompact_spectrum_gtmHamiltonian 3 1, spectrum_gtmHamiltonian_nonempty 3 1,
      by simpa using h3_lt, h3_le⟩,
    ⟨isCompact_spectrum_gtmHamiltonian 2 1, spectrum_gtmHamiltonian_nonempty 2 1,
      h2_88, h2_le⟩⟩

end Papers.arxiv_2202_08592
