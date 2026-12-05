module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Sinan Ozkan, İbrahim Adalar, "Inverse
   nodal problems for Sturm-Liouville equation with nonlocal boundary conditions",
   arXiv:2202.03336, https://arxiv.org/abs/2202.03336, DOI:
   https://doi.org/10.1016/j.jmaa.2022.126904. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2202_03336.Nodal

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Counterexamples to Source Statement Discrepancies (`arXiv:2202.03336`)

This module constructs compiling Lean 4 counterexamples on genuine Sturm–Liouville operators
satisfying every standing and local assumption of `main.tex`
(`q ∈ C¹([0, 1])`, `∫₀¹ q = 0` for Section 3 results, `γ₀ ≠ 0`, `γ₁ ≠ 0`, `ξ₀, ξ₁ ∈ (0, 1) ∩ ℚ`,
and `h ≠ ⊤ ∨ H ≠ ⊤`) refuting literal un-repaired source statements.

## Main declarations

* `Papers.arxiv_2202_03336.erratum_lemma2_caseTwo_sign`: refutes the `+sin(k_n x)/k_n` sign in
  Lemma 2 Case (ii) (`main.tex:417`) using `q = 0, H = 0, γ₀ = γ₁ = 1, ξ₀ = ξ₁ = 1/2`.
* `Papers.arxiv_2202_03336.erratum_lemma2_caseThree_normalization`: refutes the unnormalized
  Lemma 2 Case (iii) asymptotic (`main.tex:425`) at `x = 0` on `q = 0, h = 0, γ₀ = γ₁ = 1,
  ξ₀ = ξ₁ = 1/2`.
* `Papers.arxiv_2202_03336.erratum_lemma2_caseThree_Q_const`: refutes the `Q(x)` second-order
  constant (vs `Q(x) - Q(1)`) in Lemma 2 Case (iii) (`main.tex:425`) for `q ≡ 1` at `x = 1/2`
  along even indices `n = 2 m`.
* `Papers.arxiv_2202_03336.erratum_nodalCount_caseOne`,
  `Papers.arxiv_2202_03336.erratum_nodalCount_caseTwo`,
  `Papers.arxiv_2202_03336.erratum_nodalCount_caseThree`: refute the `n - 1` interior nodal
  zero count (`main.tex:441–443`) across Cases (i)–(iii).
* `Papers.arxiv_2202_03336.erratum_eq15_j_div_m_diverges`,
  `Papers.arxiv_2202_03336.erratum_ex3_j_div_m_diverges`: show divergence to `+∞` for the
  unshifted `j / m` offset in Equation (15) / Example 1 (`main.tex:586, 737`) and Example 3
  (`main.tex:910`).
* `Papers.arxiv_2202_03336.erratum_theorem1_dense_mod_zero`,
  `Papers.arxiv_2202_03336.erratum_theorem2_dense_mod_zero`,
  `Papers.arxiv_2202_03336.erratum_theorem3_dense_mod_zero`: exhibit distinct nonlocal
  problems sharing literally identical dense nodal subsets in `[0, 1]` along `n ≡ 0 [MOD M]`
  (`main.tex:565, 784, 865`).
* `Papers.arxiv_2202_03336.erratum_step2_cos_sq_vanishes`: shows identical vanishing of the
  Step 2 trigonometric equation (`main.tex:643`) at `ξ₀ = 1/2` for all odd `n`.
* `Papers.arxiv_2202_03336.erratum_step3_vanishes_identically`: shows identical vanishing for
  every `n : ℕ` of the Step 3 Equation (16) reduction (`main.tex:680`) at `ξ₀ = ξ₁ = 1/2` for
  `(h, H, γ₀, γ₁) = (1, 2, 3, 1)` and `(1, 3, 3, 2)`.

## Source correspondence

* `main.tex` (`arXiv:2202.03336`), `lines 417, 425, 441–443,
  565, 586, 643, 680, 737, 784, 865, 910`.

## Formalization Notes

Each theorem in this module gives a compiling witness to one of the source discrepancies
documented in `README.md#formalization-notes`.
-/

@[expose] public section

noncomputable section

open Filter Metric Set Topology
open scoped Real

namespace Papers.arxiv_2202_03336

/-! ### Shared Asymptotic, Trigonometric, and Eigenvalue Helpers -/

section Helpers

private lemma sturmHalfInt_zero_pot (x : ℝ) : ODE.sturmHalfInt (0 : ℝ → ℝ) x = 0 := by
  rw [ODE.sturmHalfInt_def]
  simp

private lemma sturmHalfInt_one_pot (x : ℝ) :
    ODE.sturmHalfInt (fun _ : ℝ ↦ (1 : ℝ)) x = x / 2 := by
  rw [ODE.sturmHalfInt_def]
  simp [intervalIntegral.integral_const, smul_eq_mul]
  ring

private lemma freq_close_and_le {k k₀ κ : ℕ → ℝ} {C M ε : ℝ} {N₀ : ℕ}
    (hε : 0 < ε) (hk₀ : ∀ n : ℕ, (n : ℝ) * π ≤ k₀ n ∧ k₀ n ≤ ((n : ℝ) + 1 / 2) * π)
    (hκ : ∀ n : ℕ, |κ n| ≤ M)
    (hk : ∀ n ≥ N₀, |k n - (k₀ n + κ n / k₀ n)| ≤ C / (n : ℝ) ^ 2) :
    ∀ᶠ n : ℕ in atTop, 0 < k n ∧ |k n - k₀ n| ≤ ε ∧ k n ≤ 5 * (n : ℝ) := by
  have hM : 0 ≤ M := (abs_nonneg _).trans (hκ 0)
  let B : ℝ := M / π + max C 0
  let δ : ℝ := min ε 1
  have hδ_pos : 0 < δ := lt_min hε zero_lt_one
  let N_cut : ℕ := max 3 (max N₀ (Nat.ceil (B / δ) + 1))
  refine (eventually_ge_atTop N_cut).mono fun n hn ↦ ?_
  have hn3 : 3 ≤ n := (le_max_left _ _).trans hn
  have hnN₀ : N₀ ≤ n := (le_max_left _ _).trans ((le_max_right _ _).trans hn)
  have hnc : Nat.ceil (B / δ) + 1 ≤ n := (le_max_right _ _).trans ((le_max_right _ _).trans hn)
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn1
  have hn1_r : (1 : ℝ) ≤ n := Nat.one_le_cast.2 hn1
  have hn3_r : (3 : ℝ) ≤ n := by exact_mod_cast hn3
  have hk₀n := hk₀ n
  have hk₀_pos : 0 < k₀ n := lt_of_lt_of_le (mul_pos hn_pos Real.pi_pos) hk₀n.1
  have hκ_le : |κ n / k₀ n| ≤ (M / π) / (n : ℝ) := by
    rw [abs_div, abs_of_pos hk₀_pos]
    exact (div_le_div₀ hM (hκ n) (mul_pos hn_pos Real.pi_pos) hk₀n.1).trans_eq (by ring)
  have hC_le : C / (n : ℝ) ^ 2 ≤ max C 0 / (n : ℝ) :=
    (div_le_div_of_nonneg_right (le_max_left C 0) (sq_nonneg _)).trans
      (div_le_div_of_nonneg_left (le_max_right C 0) hn_pos (by nlinarith))
  have hdiff_B : |k n - k₀ n| ≤ B / (n : ℝ) := by
    rw [show k n - k₀ n = (k n - (k₀ n + κ n / k₀ n)) + κ n / k₀ n by ring]
    exact (abs_add_le _ _).trans ((add_le_add ((hk n hnN₀).trans hC_le) hκ_le).trans_eq
      (by dsimp only [B]; ring))
  have hceil : B / δ ≤ (n : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_of_succ_le hnc)
  have hB_le : B / (n : ℝ) ≤ δ := by
    rw [div_le_iff₀ hn_pos]
    have hmul : B ≤ (n : ℝ) * δ := (div_le_iff₀ hδ_pos).1 hceil
    linarith
  have hdiff_δ : |k n - k₀ n| ≤ δ := hdiff_B.trans hB_le
  have hdiff_1 : |k n - k₀ n| ≤ 1 := hdiff_δ.trans (min_le_right _ _)
  have hk_gt : 0 < k n := by
    have hk₀_ge9 : 9 ≤ k₀ n := by nlinarith [Real.pi_gt_three]
    linarith [(abs_le.1 hdiff_1).1]
  have hk_ub : k n ≤ 5 * (n : ℝ) := by
    have hup : k n ≤ k₀ n + 1 := by linarith [(abs_le.1 hdiff_1).2]
    have hk₀_ub : k₀ n ≤ ((n : ℝ) + 1 / 2) * 4 := by
      have hhalf_nn : 0 ≤ (n : ℝ) + 1 / 2 := by positivity
      exact hk₀n.2.trans (mul_le_mul_of_nonneg_left Real.pi_lt_four.le hhalf_nn)
    linarith
  exact ⟨hk_gt, hdiff_δ.trans (min_le_left _ _), hk_ub⟩

private lemma half_pi_dist_abs_sin_ge_half {k : ℝ} {n : ℕ}
    (hk : |k - ((n : ℝ) + 1 / 2) * π| ≤ π / 3) : 1 / 2 ≤ |Real.sin k| := by
  set θ : ℝ := k - ((n : ℝ) + 1 / 2) * π
  have hsin_eq : Real.sin k = (-1 : ℝ) ^ n * Real.cos θ := by
    conv_lhs =>
      rw [show k = (θ + π / 2) + (n : ℝ) * π by dsimp only [θ]; ring,
        Real.sin_add_nat_mul_pi, Real.sin_add_pi_div_two]
  have hcos_lb : 1 / 2 ≤ Real.cos θ := by
    have hc := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg θ) (by linarith [Real.pi_pos]) hk
    rwa [Real.cos_abs, Real.cos_pi_div_three] at hc
  rw [hsin_eq, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  exact hcos_lb.trans (le_abs_self _)

private lemma half_pi_even_abs_cos_half_ge_half {k : ℝ} {m : ℕ}
    (hk : |k - ((2 * m : ℝ) + 1 / 2) * π| ≤ π / 6) : 1 / 2 ≤ |Real.cos (k / 2)| := by
  set θ : ℝ := k - ((2 * m : ℝ) + 1 / 2) * π
  have hcos_eq : Real.cos (k / 2) = (-1 : ℝ) ^ m * Real.cos (π / 4 + θ / 2) := by
    have hid : k / 2 = (π / 4 + θ / 2) + (m : ℝ) * π := by dsimp only [θ]; ring
    rw [hid, Real.cos_add_nat_mul_pi, mul_comm]
  have hθ_lo : π / 6 ≤ π / 4 + θ / 2 := by linarith [(abs_le.1 hk).1]
  have hθ_hi : π / 4 + θ / 2 ≤ π / 3 := by linarith [(abs_le.1 hk).2]
  have hcos_lb : 1 / 2 ≤ Real.cos (π / 4 + θ / 2) := by
    have hc := Real.cos_le_cos_of_nonneg_of_le_pi (by linarith [Real.pi_pos])
      (by linarith [Real.pi_pos]) hθ_hi
    rwa [Real.cos_pi_div_three] at hc
  rw [hcos_eq, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  exact hcos_lb.trans (le_abs_self _)

private lemma not_exists_nodal_fin_sub_one {q : ℝ → ℝ} (hq : ContDiffOn ℝ 1 q (Icc 0 1))
    (h H : WithTop ℝ) (hCase : h ≠ ⊤ ∨ H ≠ ⊤) (γ₀ γ₁ : ℝ)
    {ξ₀ ξ₁ : ℝ} (hξ₀ : ξ₀ ∈ Icc (0 : ℝ) 1) (hξ₁ : ξ₁ ∈ Icc (0 : ℝ) 1) :
    ∀ᶠ n : ℕ in atTop, ¬ ∃ x : Fin (n - 1) → ℝ, ∀ y ∈ Ioo (0 : ℝ) 1,
      eigenfn q h γ₀ ξ₀ y (eigenvalSeq q h H γ₀ γ₁ ξ₀ ξ₁ n) = 0 ↔ ∃ j, x j = y := by
  filter_upwards [eventually_isNodalZeroSeq hq h H hCase γ₀ γ₁ hξ₀ hξ₁,
    eventually_ge_atTop 1] with n hnod hn1 ⟨x, hx⟩
  have hmap : ∀ i : Fin n, ∃ j : Fin (n - 1), x j = nodalZeroSeq q h H γ₀ γ₁ ξ₀ ξ₁ n i :=
    fun i ↦ (hx _ (hnod.2.1 i)).1 ((hnod.2.2 _ (hnod.2.1 i)).2 ⟨i, rfl⟩)
  let f : Fin n → Fin (n - 1) := fun i ↦ (hmap i).choose
  have hf_inj : Function.Injective f := by
    intro i₁ i₂ hi
    apply hnod.1.injective
    calc nodalZeroSeq q h H γ₀ γ₁ ξ₀ ξ₁ n i₁ = x (f i₁) := (hmap i₁).choose_spec.symm
      _ = x (f i₂) := by rw [hi]
      _ = nodalZeroSeq q h H γ₀ γ₁ ξ₀ ξ₁ n i₂ := (hmap i₂).choose_spec
  have hcard := Fintype.card_le_of_injective f hf_inj
  simp only [Fintype.card_fin] at hcard
  omega

private lemma tendsto_zero_and_diverges_of_bounds {m : ℕ → ℕ} {x s : ℕ → ℝ}
    (hm : Tendsto (fun k ↦ (m k : ℝ)) atTop atTop)
    (hx : ∀ᶠ k in atTop, |x k| ≤ (1 : ℝ) / (m k : ℝ))
    (hs : ∀ᶠ k in atTop, (m k : ℝ) * π ^ 2 / 4 ≤ s k) :
    Tendsto x atTop (𝓝 0) ∧ Tendsto s atTop atTop ∧ ¬ ∃ L : ℝ, Tendsto s atTop (𝓝 L) := by
  have hx0 : Tendsto x atTop (𝓝 0) := by
    have hinv : Tendsto (fun k ↦ (1 : ℝ) / (m k : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hm
    exact squeeze_zero_norm' (hx.mono fun k hk ↦ by simpa only [Real.norm_eq_abs] using hk) hinv
  have hs_top : Tendsto s atTop atTop := by
    have hlin : Tendsto (fun k ↦ (m k : ℝ) * (π ^ 2 / 4)) atTop atTop :=
      hm.atTop_mul_const (by positivity)
    exact tendsto_atTop_mono' atTop
      (hs.mono fun k hk ↦ by simpa only [mul_div_assoc] using hk) hlin
  refine ⟨hx0, hs_top, ?_⟩
  rintro ⟨L, hL⟩
  have h1 : ∀ᶠ k in atTop, s k < L + 1 := hL (Iio_mem_nhds (by linarith))
  have h2 : ∀ᶠ k in atTop, L + 1 ≤ s k := Filter.tendsto_atTop.1 hs_top (L + 1)
  obtain ⟨k, hk1, hk2⟩ := (h1.and h2).exists
  linarith

private lemma eigenvalSeq_eq_of_charFun_eq_zero {q : ℝ → ℝ} (hq : ContDiffOn ℝ 1 q (Icc 0 1))
    (h H : WithTop ℝ) (hCase : h ≠ ⊤ ∨ H ≠ ⊤) (γ₀ γ₁ : ℝ)
    {ξ₀ ξ₁ : ℝ} (hξ₀ : ξ₀ ∈ Icc (0 : ℝ) 1) (hξ₁ : ξ₁ ∈ Icc (0 : ℝ) 1) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ k : ℝ,
      |k - lemma1BaseFreq h H n| < 1 / 4 →
      charFun q h H γ₀ γ₁ ξ₀ ξ₁ ((k : ℂ) ^ 2) = 0 →
      eigenvalSeq q h H γ₀ γ₁ ξ₀ ξ₁ n = ((k : ℝ) : ℂ) ^ 2 := by
  have hqc := hq.continuousOn
  let Δ := charFun q h H γ₀ γ₁ ξ₀ ξ₁
  have hΔ : AnalyticOnNhd ℂ Δ univ := analyticOnNhd_charFun hqc _ _ _ _ _ _
  have hconj : ∀ z : ℂ, Δ (star z) = star (Δ z) := charFun_conj hqc _ _ _ _ _ _
  obtain ⟨N₁, C₁, _, hL1⟩ := lemma1 hq h H hCase γ₀ γ₁ hξ₀ hξ₁
  have hloc_ex : ∃ N₂ : ℕ, ∀ n ≥ N₂,
      ∀ w ∈ ball ((lemma1BaseFreq h H n : ℝ) : ℂ) (1 / 4),
        Δ (w ^ 2) = 0 → ∃ k₀ : ℝ, w = (k₀ : ℂ) ∧
        ∀ v ∈ ball ((lemma1BaseFreq h H n : ℝ) : ℂ) (1 / 4), Δ (v ^ 2) = 0 → v = (k₀ : ℂ) := by
    induction h using WithTop.recTopCoe with
    | top =>
      induction H using WithTop.recTopCoe with
      | top => exact absurd hCase (by simp)
      | coe H₀ =>
        obtain ⟨K₀, hK₀, hcoarse⟩ := charFun_top_coe_sub_cos_le hq H₀ γ₀ γ₁ ξ₀ hξ₁
        obtain ⟨N₂, _, hloc⟩ := exists_unique_real_root_sq_near_cos
          hΔ hconj hK₀ hcoarse (ε := 1 / 4) (by norm_num) le_rfl
        refine ⟨N₂, fun n hn w hw h0 ↦ ?_⟩
        obtain ⟨k₀, _, _, hu, _⟩ := hloc n hn
        exact ⟨k₀, hu w hw h0, hu⟩
    | coe h₀ =>
      induction H using WithTop.recTopCoe with
      | top =>
        obtain ⟨K₀, hK₀, hcoarse⟩ := charFun_coe_top_add_cos_le hq h₀ γ₀ γ₁ hξ₀ ξ₁
        obtain ⟨N₂, _, hloc⟩ := exists_unique_real_root_sq_near_neg_cos
          hΔ hconj hK₀ hcoarse (ε := 1 / 4) (by norm_num) le_rfl
        refine ⟨N₂, fun n hn w hw h0 ↦ ?_⟩
        obtain ⟨k₀, _, _, hu, _⟩ := hloc n hn
        exact ⟨k₀, hu w hw h0, hu⟩
      | coe H₀ =>
        obtain ⟨_, _, hcoarse⟩ := charFun_coe_coe_sub_mul_sin_le hq h₀ H₀ γ₀ γ₁ hξ₀ hξ₁
        obtain ⟨N₂, _, hloc⟩ := exists_unique_real_root_sq_near_sin
          hΔ hconj hcoarse (ε := 1 / 4) (by norm_num) le_rfl
        refine ⟨N₂, fun n hn w hw h0 ↦ ?_⟩
        obtain ⟨k₀, _, _, hu, _⟩ := hloc n hn
        exact ⟨k₀, hu w hw h0, hu⟩
  obtain ⟨N₂, hloc2⟩ := hloc_ex
  have hk₀_bd : ∀ n : ℕ, (n : ℝ) * π ≤ lemma1BaseFreq h H n ∧
      lemma1BaseFreq h H n ≤ ((n : ℝ) + 1 / 2) * π := by
    intro n
    induction h using WithTop.recTopCoe with
    | top =>
      induction H using WithTop.recTopCoe with
      | top => exact absurd hCase (by simp)
      | coe H₀ =>
        simp only [lemma1BaseFreq_top_coe]
        exact ⟨by nlinarith [Real.pi_pos], le_rfl⟩
    | coe h₀ =>
      induction H using WithTop.recTopCoe with
      | top =>
        simp only [lemma1BaseFreq_coe_top]
        exact ⟨by nlinarith [Real.pi_pos], le_rfl⟩
      | coe H₀ =>
        simp only [lemma1BaseFreq_coe_coe]
        exact ⟨le_rfl, by nlinarith [Real.pi_pos]⟩
  have hκ_ex : ∃ M : ℝ, ∀ n : ℕ, |lemma1Kappa q h H γ₀ γ₁ ξ₀ ξ₁ n| ≤ M := by
    induction h using WithTop.recTopCoe with
    | top =>
      induction H using WithTop.recTopCoe with
      | top => exact absurd hCase (by simp)
      | coe H₀ => exact ⟨_, fun n ↦ by simpa using abs_kappaCaseTwo_le q H₀ γ₁ ξ₁ n⟩
    | coe h₀ =>
      induction H using WithTop.recTopCoe with
      | top => exact ⟨_, fun n ↦ by simpa using abs_kappaCaseThree_le q h₀ γ₀ ξ₀ n⟩
      | coe H₀ => exact ⟨_, fun n ↦ by simpa using abs_kappaCaseOne_le q h₀ H₀ γ₀ γ₁ ξ₀ ξ₁ n⟩
  obtain ⟨M, hκ_bd⟩ := hκ_ex
  have hclose := freq_close_and_le (ε := 1 / 8) (by norm_num) hk₀_bd hκ_bd
    (fun n hn ↦ (hL1 n hn).2.2.2.2)
  obtain ⟨N₃, hN₃⟩ := eventually_atTop.1 hclose
  refine ⟨max N₁ (max N₂ N₃), fun n hn k hk_lt hΔk ↦ ?_⟩
  have hn1 : N₁ ≤ n := (le_max_left _ _).trans hn
  have hn2 : N₂ ≤ n := (le_max_left _ _).trans ((le_max_right _ _).trans hn)
  have hn3 : N₃ ≤ n := (le_max_right _ _).trans ((le_max_right _ _).trans hn)
  have hk_ball : (k : ℂ) ∈ ball ((lemma1BaseFreq h H n : ℝ) : ℂ) (1 / 4) := by
    rw [mem_ball_iff_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    exact hk_lt
  have hfreq_ball : (eigenFreq q h H γ₀ γ₁ ξ₀ ξ₁ n : ℂ) ∈
      ball ((lemma1BaseFreq h H n : ℝ) : ℂ) (1 / 4) := by
    rw [mem_ball_iff_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    exact (hN₃ n hn3).2.1.trans_lt (by norm_num)
  have hfreq_zero : Δ ((eigenFreq q h H γ₀ γ₁ ξ₀ ξ₁ n : ℂ) ^ 2) = 0 := by
    rw [← (hL1 n hn1).2.1]
    exact apply_eq_zero_of_analyticOrderNatAt_ne_zero (by rw [(hL1 n hn1).2.2.2.1]; omega)
  obtain ⟨k₀, hwk₀, huniq⟩ := hloc2 n hn2 (k : ℂ) hk_ball hΔk
  have heq_w : (k : ℂ) = (eigenFreq q h H γ₀ γ₁ ξ₀ ξ₁ n : ℂ) :=
    hwk₀.trans (huniq _ hfreq_ball hfreq_zero).symm
  rw [(hL1 n hn1).2.1, ← heq_w]

private lemma isDenseNodalMod_of_univ_tail {q : ℝ → ℝ} (hq : ContDiffOn ℝ 1 q (Icc 0 1))
    (h H : WithTop ℝ) (hCase : h ≠ ⊤ ∨ H ≠ ⊤) (γ₀ γ₁ : ℝ)
    {ξ₀ ξ₁ : ℝ} (hξ₀ : ξ₀ ∈ Icc (0 : ℝ) 1) (hξ₁ : ξ₁ ∈ Icc (0 : ℝ) 1)
    {M : ℕ} (hM : 0 < M) (N_cut : ℕ) :
    IsDenseNodalMod (fun n ↦ if n % M = 0 ∧ N_cut ≤ n then univ else ∅)
      q h H γ₀ γ₁ ξ₀ ξ₁ M 0 := by
  have huniv := isDenseNodalMod_univ hq h H hCase γ₀ γ₁ hξ₀ hξ₁ hM 0
  refine ⟨hM, fun x hx ε hε N ↦ ?_⟩
  obtain ⟨n, hn, hmod, j, _, hdist⟩ := huniv.2 x hx ε hε (max N N_cut)
  have hmod0 : n % M = 0 := by simpa using hmod
  have hS : (if n % M = 0 ∧ N_cut ≤ n then (univ : Set (Fin n)) else ∅) = univ :=
    ite_eq_left_iff.2 fun hnot ↦ absurd ⟨hmod0, (le_max_right _ _).trans hn⟩ hnot
  refine ⟨n, (le_max_left _ _).trans hn, hmod, j, ?_, hdist⟩
  dsimp only
  rw [hS]
  trivial

private lemma subset_closure_of_isDenseNodalMod {S : ∀ n : ℕ, Set (Fin n)} {q : ℝ → ℝ}
    {h H : WithTop ℝ} {γ₀ γ₁ ξ₀ ξ₁ : ℝ} {M r : ℕ}
    (hd : IsDenseNodalMod S q h H γ₀ γ₁ ξ₀ ξ₁ M r) :
    Icc (0 : ℝ) 1 ⊆ closure {x : ℝ | ∃ n, ∃ j ∈ S n, nodalZeroSeq q h H γ₀ γ₁ ξ₀ ξ₁ n j = x} := by
  intro x hx
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨n, _, _, j, hjS, hdist⟩ := hd.2 x hx ε hε 0
  refine ⟨nodalZeroSeq q h H γ₀ γ₁ ξ₀ ξ₁ n j, ⟨n, j, hjS, rfl⟩, ?_⟩
  simpa only [Real.dist_eq, abs_sub_comm] using hdist

private lemma dense_mod_zero_counterexample_bundle {q₁ q₂ : ℝ → ℝ}
    (hq₁ : ContDiffOn ℝ 1 q₁ (Icc 0 1)) (hq₂ : ContDiffOn ℝ 1 q₂ (Icc 0 1))
    {h₁ H₁ h₂ H₂ : WithTop ℝ} (hCase₁ : h₁ ≠ ⊤ ∨ H₁ ≠ ⊤) (hCase₂ : h₂ ≠ ⊤ ∨ H₂ ≠ ⊤)
    (γ₀₁ γ₁₁ γ₀₂ γ₁₂ : ℝ) {ξ₀₁ ξ₁₁ ξ₀₂ ξ₁₂ : ℝ}
    (hξ₀₁ : ξ₀₁ ∈ Icc (0 : ℝ) 1) (hξ₁₁ : ξ₁₁ ∈ Icc (0 : ℝ) 1)
    (hξ₀₂ : ξ₀₂ ∈ Icc (0 : ℝ) 1) (hξ₁₂ : ξ₁₂ ∈ Icc (0 : ℝ) 1)
    {M : ℕ} (hM : 0 < M)
    (hzero_iff : ∃ N₀ : ℕ, ∀ n ≥ N₀, n % M = 0 → ∀ y ∈ Ioo (0 : ℝ) 1,
      eigenfn q₁ h₁ γ₀₁ ξ₀₁ y (eigenvalSeq q₁ h₁ H₁ γ₀₁ γ₁₁ ξ₀₁ ξ₁₁ n) = 0 ↔
        eigenfn q₂ h₂ γ₀₂ ξ₀₂ y (eigenvalSeq q₂ h₂ H₂ γ₀₂ γ₁₂ ξ₀₂ ξ₁₂ n) = 0) :
    ∃ S : ∀ n : ℕ, Set (Fin n),
      IsDenseNodalMod S q₁ h₁ H₁ γ₀₁ γ₁₁ ξ₀₁ ξ₁₁ M 0 ∧
      IsDenseNodalMod S q₂ h₂ H₂ γ₀₂ γ₁₂ ξ₀₂ ξ₁₂ M 0 ∧
      (∀ n, ∀ j ∈ S n,
        nodalZeroSeq q₁ h₁ H₁ γ₀₁ γ₁₁ ξ₀₁ ξ₁₁ n j =
          nodalZeroSeq q₂ h₂ H₂ γ₀₂ γ₁₂ ξ₀₂ ξ₁₂ n j) ∧
      (∀ n, ∀ j ∈ S n,
        nodalZeroSeq q₁ h₁ H₁ γ₀₁ γ₁₁ ξ₀₁ ξ₁₁ n j ∈ Ioo (0 : ℝ) 1 ∧
        eigenfn q₁ h₁ γ₀₁ ξ₀₁ (nodalZeroSeq q₁ h₁ H₁ γ₀₁ γ₁₁ ξ₀₁ ξ₁₁ n j)
          (eigenvalSeq q₁ h₁ H₁ γ₀₁ γ₁₁ ξ₀₁ ξ₁₁ n) = 0) ∧
      {x : ℝ | ∃ n, ∃ j ∈ S n, nodalZeroSeq q₁ h₁ H₁ γ₀₁ γ₁₁ ξ₀₁ ξ₁₁ n j = x} =
        {x : ℝ | ∃ n, ∃ j ∈ S n, nodalZeroSeq q₂ h₂ H₂ γ₀₂ γ₁₂ ξ₀₂ ξ₁₂ n j = x} ∧
      Icc (0 : ℝ) 1 ⊆
        closure {x : ℝ | ∃ n, ∃ j ∈ S n, nodalZeroSeq q₁ h₁ H₁ γ₀₁ γ₁₁ ξ₀₁ ξ₁₁ n j = x} := by
  obtain ⟨N₀, hiff⟩ := hzero_iff
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 (eventually_isNodalZeroSeq hq₁ h₁ H₁ hCase₁ γ₀₁ γ₁₁
    hξ₀₁ hξ₁₁)
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.1 (eventually_isNodalZeroSeq hq₂ h₂ H₂ hCase₂ γ₀₂ γ₁₂
    hξ₀₂ hξ₁₂)
  let N_cut : ℕ := max N₀ (max N₁ N₂)
  let S : ∀ n : ℕ, Set (Fin n) := fun n ↦ if n % M = 0 ∧ M * N_cut ≤ n then univ else ∅
  have hN_le : ∀ {n}, M * N_cut ≤ n → N₀ ≤ n ∧ N₁ ≤ n ∧ N₂ ≤ n := fun {n} hn ↦ by
    have h1 : N_cut ≤ M * N_cut := Nat.le_mul_of_pos_left N_cut hM
    have hNc : N_cut ≤ n := h1.trans hn
    exact ⟨(le_max_left _ _).trans hNc,
      (le_max_left _ _).trans ((le_max_right _ _).trans hNc),
      (le_max_right _ _).trans ((le_max_right _ _).trans hNc)⟩
  have hS_cond : ∀ {n} {j : Fin n}, j ∈ S n → n % M = 0 ∧ M * N_cut ≤ n := by
    intro n j hj
    dsimp only [S] at hj
    by_cases hc : n % M = 0 ∧ M * N_cut ≤ n
    · exact hc
    · rw [ite_eq_right_iff.2 fun h ↦ False.elim (hc h)] at hj
      exact False.elim hj
  have hnod₁ : ∀ n, ∀ j ∈ S n,
      IsNodalZeroSeq q₁ h₁ H₁ γ₀₁ γ₁₁ ξ₀₁ ξ₁₁ n
        (nodalZeroSeq q₁ h₁ H₁ γ₀₁ γ₁₁ ξ₀₁ ξ₁₁ n) :=
    fun n _ hj ↦ hN₁ n (hN_le (hS_cond hj).2).2.1
  have heq_S : ∀ n, ∀ j ∈ S n,
      nodalZeroSeq q₁ h₁ H₁ γ₀₁ γ₁₁ ξ₀₁ ξ₁₁ n j =
        nodalZeroSeq q₂ h₂ H₂ γ₀₂ γ₁₂ ξ₀₂ ξ₁₂ n j := by
    intro n j hj
    obtain ⟨hmod, hm_ge⟩ := hS_cond hj
    obtain ⟨hn0, hn1, hn2⟩ := hN_le hm_ge
    have hnd₁ := hN₁ n hn1
    have hnd₂ := hN₂ n hn2
    have hnd₁' : IsNodalZeroSeq q₁ h₁ H₁ γ₀₁ γ₁₁ ξ₀₁ ξ₁₁ n
        (nodalZeroSeq q₂ h₂ H₂ γ₀₂ γ₁₂ ξ₀₂ ξ₁₂ n) := by
      refine ⟨hnd₂.1, hnd₂.2.1, fun y hy ↦ ?_⟩
      rw [hiff n hn0 hmod y hy]
      exact hnd₂.2.2 y hy
    have heq_fn := (nodalZeroSeq_eq_of_isNodalZeroSeq hnd₁').symm
    exact congrFun heq_fn j
  have hd₁ : IsDenseNodalMod S q₁ h₁ H₁ γ₀₁ γ₁₁ ξ₀₁ ξ₁₁ M 0 :=
    isDenseNodalMod_of_univ_tail hq₁ h₁ H₁ hCase₁ γ₀₁ γ₁₁ hξ₀₁ hξ₁₁ hM (M * N_cut)
  have hd₂ : IsDenseNodalMod S q₂ h₂ H₂ γ₀₂ γ₁₂ ξ₀₂ ξ₁₂ M 0 :=
    isDenseNodalMod_of_eventually_eq hd₁ (Eventually.of_forall heq_S)
  have hmem : ∀ n, ∀ j ∈ S n,
      nodalZeroSeq q₁ h₁ H₁ γ₀₁ γ₁₁ ξ₀₁ ξ₁₁ n j ∈ Ioo (0 : ℝ) 1 ∧
      eigenfn q₁ h₁ γ₀₁ ξ₀₁ (nodalZeroSeq q₁ h₁ H₁ γ₀₁ γ₁₁ ξ₀₁ ξ₁₁ n j)
        (eigenvalSeq q₁ h₁ H₁ γ₀₁ γ₁₁ ξ₀₁ ξ₁₁ n) = 0 := by
    intro n j hj
    have hnd := hnod₁ n j hj
    exact ⟨hnd.2.1 j, (hnd.2.2 _ (hnd.2.1 j)).2 ⟨j, rfl⟩⟩
  have hset : {x : ℝ | ∃ n, ∃ j ∈ S n, nodalZeroSeq q₁ h₁ H₁ γ₀₁ γ₁₁ ξ₀₁ ξ₁₁ n j = x} =
      {x : ℝ | ∃ n, ∃ j ∈ S n, nodalZeroSeq q₂ h₂ H₂ γ₀₂ γ₁₂ ξ₀₂ ξ₁₂ n j = x} := by
    ext x
    constructor <;> rintro ⟨n, j, hj, rfl⟩
    · exact ⟨n, j, hj, (heq_S n j hj).symm⟩
    · exact ⟨n, j, hj, heq_S n j hj⟩
  exact ⟨S, hd₁, hd₂, heq_S, hmem, hset, subset_closure_of_isDenseNodalMod hd₁⟩

end Helpers

/-! ### Lemma 2 Discrepancies (`main.tex:417, 425`) -/

section Lemma2Counterexamples

/-- **Erratum (`main.tex:417`)**: in Case (ii) (`h = ∞, H ∈ ℝ`), `φ(x, λ_n) = -S(x, λ_n)` rather
than `+S(x, λ_n)`, so the literal `+sin(k_n x)/k_n - Q(x) cos(k_n x)/k_n^2` expansion in
`main.tex:417` fails on `q = 0, H = 0, γ₀ = 1, γ₁ = 1, ξ₀ = 1/2, ξ₁ = 1/2` at `x = 1`. -/
theorem erratum_lemma2_caseTwo_sign :
    ¬ ∃ N₀ : ℕ, ∃ C ≥ 0, ∀ n ≥ N₀, ∀ x ∈ Icc (0 : ℝ) 1,
      let k_n := eigenFreq (0 : ℝ → ℝ) ⊤ ((0 : ℝ) : WithTop ℝ) 1 1 (1 / 2) (1 / 2) n
      let lam_n := eigenvalSeq (0 : ℝ → ℝ) ⊤ ((0 : ℝ) : WithTop ℝ) 1 1 (1 / 2) (1 / 2) n
      ‖eigenfn (0 : ℝ → ℝ) ⊤ 1 (1 / 2) x lam_n -
          (Complex.sin ((k_n : ℂ) * x) / (k_n : ℂ) -
            (ODE.sturmHalfInt (0 : ℝ → ℝ) x : ℂ) * Complex.cos ((k_n : ℂ) * x) /
              (k_n : ℂ) ^ 2)‖ ≤ C / (n : ℝ) ^ 3 := by
  rintro ⟨N₀, C, hC, h⟩
  have hq : ContDiffOn ℝ 1 (0 : ℝ → ℝ) (Icc 0 1) := contDiffOn_const
  have hξ : (1 / 2 : ℝ) ∈ Icc 0 1 := ⟨by norm_num, by norm_num⟩
  obtain ⟨N₁, C₁, _, hL1⟩ := lemma1_caseTwo hq 0 1 1 (1 / 2) hξ
  obtain ⟨N₂, K, _, _, _, hL2⟩ := lemma2_caseTwo_neg hq 0 1 1 (1 / 2) hξ
  have hfreq := freq_close_and_le (k₀ := fun n ↦ ((n : ℝ) + 1 / 2) * π) (ε := π / 3)
    (by positivity) (fun n ↦ ⟨by nlinarith [Real.pi_pos], le_rfl⟩)
    (abs_kappaCaseTwo_le (0 : ℝ → ℝ) 0 1 (1 / 2)) (fun n hn ↦ (hL1 n hn).2.2.2.2)
  obtain ⟨N₃, hN₃⟩ := eventually_atTop.1 hfreq
  let n : ℕ := max 1 (max N₀ (max N₁ (max N₂ (max N₃ (Nat.ceil (5 * (K + C)) + 1)))))
  have hn1 : 1 ≤ n := le_max_left _ _
  have hn0 : N₀ ≤ n := (le_max_left _ _).trans (le_max_right _ _)
  have hn2 : N₂ ≤ n := (le_max_left _ _).trans ((le_max_right _ _).trans
    ((le_max_right _ _).trans (le_max_right _ _)))
  have hn3 : N₃ ≤ n := (le_max_left _ _).trans ((le_max_right _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))
  have hn_big : Nat.ceil (5 * (K + C)) + 1 ≤ n := (le_max_right _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans (le_max_right _ _))))
  obtain ⟨hk_pos, hk_close, hk_ub⟩ := hN₃ n hn3
  have h1_mem : (1 : ℝ) ∈ Icc 0 1 := ⟨zero_le_one, le_rfl⟩
  have hpos_bd := h n hn0 1 h1_mem
  have hneg_bd := (hL2 n hn2 1 h1_mem).1
  set k_n := eigenFreq (0 : ℝ → ℝ) ⊤ ((0 : ℝ) : WithTop ℝ) 1 1 (1 / 2) (1 / 2) n
  set lam_n := eigenvalSeq (0 : ℝ → ℝ) ⊤ ((0 : ℝ) : WithTop ℝ) 1 1 (1 / 2) (1 / 2) n
  set L_n : ℂ := Complex.sin ((k_n : ℂ) * (1 : ℝ)) / (k_n : ℂ) -
    (ODE.sturmHalfInt (0 : ℝ → ℝ) 1 : ℂ) * Complex.cos ((k_n : ℂ) * (1 : ℝ)) / (k_n : ℂ) ^ 2
  have h2L : 2 * ‖L_n‖ ≤ (K + C) / (n : ℝ) ^ 3 := by
    have hid : (2 : ℂ) * L_n =
        (eigenfn (0 : ℝ → ℝ) ⊤ 1 (1 / 2) 1 lam_n - L_n) * (-1) +
          (-eigenfn (0 : ℝ → ℝ) ⊤ 1 (1 / 2) 1 lam_n - L_n) * (-1) := by ring
    calc 2 * ‖L_n‖ = ‖(2 : ℂ) * L_n‖ := by rw [norm_mul, Complex.norm_ofNat]
      _ ≤ ‖(eigenfn (0 : ℝ → ℝ) ⊤ 1 (1 / 2) 1 lam_n - L_n) * (-1)‖ +
            ‖(-eigenfn (0 : ℝ → ℝ) ⊤ 1 (1 / 2) 1 lam_n - L_n) * (-1)‖ := by
          rw [hid]; exact norm_add_le _ _
      _ = ‖eigenfn (0 : ℝ → ℝ) ⊤ 1 (1 / 2) 1 lam_n - L_n‖ +
            ‖-eigenfn (0 : ℝ → ℝ) ⊤ 1 (1 / 2) 1 lam_n - L_n‖ := by
          simp only [norm_mul, norm_neg, norm_one, mul_one]
      _ ≤ C / (n : ℝ) ^ 3 + K / (n : ℝ) ^ 3 := add_le_add hpos_bd hneg_bd
      _ = (K + C) / (n : ℝ) ^ 3 := by ring
  have hL_norm : ‖L_n‖ = |Real.sin k_n| / k_n := by
    dsimp only [L_n]
    rw [sturmHalfInt_zero_pot, Complex.ofReal_zero, zero_mul, zero_div, sub_zero,
      Complex.ofReal_one, mul_one, ← Complex.ofReal_sin, ← Complex.ofReal_div,
      Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hk_pos]
  have hsin_lb := half_pi_dist_abs_sin_ge_half hk_close
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn1
  have hL_lb : 1 / (10 * (n : ℝ)) ≤ ‖L_n‖ := by
    rw [hL_norm]
    calc 1 / (10 * (n : ℝ)) = (1 / 2) / (5 * (n : ℝ)) := by ring
      _ ≤ |Real.sin k_n| / k_n := div_le_div₀ (by positivity) hsin_lb hk_pos hk_ub
  have hceil : 5 * (K + C) < (n : ℝ) := by
    have hc : 5 * (K + C) ≤ (Nat.ceil (5 * (K + C)) : ℝ) := Nat.le_ceil _
    have hn_r : (Nat.ceil (5 * (K + C)) : ℝ) + 1 ≤ n := by exact_mod_cast hn_big
    linarith
  have hsq_pos : 0 < (n : ℝ) ^ 2 := sq_pos_of_pos hn_pos
  have h1 : (n : ℝ) ^ 2 ≤ 5 * (K + C) := by
    have h2L_lb : 2 / (10 * (n : ℝ)) ≤ 2 * ‖L_n‖ := by
      calc 2 / (10 * (n : ℝ)) = 2 * (1 / (10 * (n : ℝ))) := by ring
        _ ≤ 2 * ‖L_n‖ := mul_le_mul_of_nonneg_left hL_lb (by norm_num)
    have hmul : 2 / (10 * (n : ℝ)) ≤ (K + C) / (n : ℝ) ^ 3 := h2L_lb.trans h2L
    have hmul' := (mul_le_mul_iff_of_pos_right (pow_pos hn_pos 3)).2 hmul
    have h1a : 2 / (10 * (n : ℝ)) * (n : ℝ) ^ 3 = (n : ℝ) ^ 2 / 5 := by
      field_simp [hn_pos.ne']; ring
    have h1b : (K + C) / (n : ℝ) ^ 3 * (n : ℝ) ^ 3 = K + C := by field_simp [hn_pos.ne']
    rw [h1a, h1b] at hmul'
    linarith
  have hn1_r : (1 : ℝ) ≤ n := Nat.one_le_cast.2 hn1
  have hnsq : (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
  linarith

/-- **Erratum (`main.tex:425`)**: in Case (iii) (`h ∈ ℝ, H = ∞`), `eigenfn` itself satisfies
`φ(0, λ_n) = 1 + O(n⁻¹)` rather than vanishing at `O(n⁻¹)` like `sin(k_n(1 - x))/k_n`, so the
literal `main.tex:425` formula fails on `φ` at `x = 0` for `q = 0, h = 0, γ₀ = 1, γ₁ = 1,
ξ₀ = 1/2, ξ₁ = 1/2`. -/
theorem erratum_lemma2_caseThree_normalization :
    ¬ ∃ N₀ : ℕ, ∃ C ≥ 0, ∀ n ≥ N₀, ∀ x ∈ Icc (0 : ℝ) 1,
      let k_n := eigenFreq (0 : ℝ → ℝ) ((0 : ℝ) : WithTop ℝ) ⊤ 1 1 (1 / 2) (1 / 2) n
      let lam_n := eigenvalSeq (0 : ℝ → ℝ) ((0 : ℝ) : WithTop ℝ) ⊤ 1 1 (1 / 2) (1 / 2) n
      ‖eigenfn (0 : ℝ → ℝ) ((0 : ℝ) : WithTop ℝ) 1 (1 / 2) x lam_n -
          (Complex.sin ((k_n : ℂ) * (1 - x)) / (k_n : ℂ) +
            (ODE.sturmHalfInt (0 : ℝ → ℝ) x : ℂ) * Complex.cos ((k_n : ℂ) * (1 - x)) /
              (k_n : ℂ) ^ 2)‖ ≤ C / (n : ℝ) ^ 3 := by
  rintro ⟨N₀, C, hC, h⟩
  have hq : ContDiffOn ℝ 1 (0 : ℝ → ℝ) (Icc 0 1) := contDiffOn_const
  have hξ : (1 / 2 : ℝ) ∈ Icc 0 1 := ⟨by norm_num, by norm_num⟩
  obtain ⟨N₁, C₁, _, hL1⟩ := lemma1_caseThree hq 0 1 1 hξ (1 / 2)
  have hfreq := freq_close_and_le (k₀ := fun n ↦ ((n : ℝ) + 1 / 2) * π) (ε := 1)
    zero_lt_one (fun n ↦ ⟨by nlinarith [Real.pi_pos], le_rfl⟩)
    (abs_kappaCaseThree_le (0 : ℝ → ℝ) 0 1 (1 / 2)) (fun n hn ↦ (hL1 n hn).2.2.2.2)
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.1 hfreq
  let n : ℕ := max 4 (max N₀ (max N₁ (max N₂ (Nat.ceil (2 * C) + 1))))
  have hn4 : 4 ≤ n := le_max_left _ _
  have hn0 : N₀ ≤ n := (le_max_left _ _).trans (le_max_right _ _)
  have hn1 : N₁ ≤ n := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hn2 : N₂ ≤ n := (le_max_left _ _).trans ((le_max_right _ _).trans
    ((le_max_right _ _).trans (le_max_right _ _)))
  have hnc : Nat.ceil (2 * C) + 1 ≤ n := (le_max_right _ _).trans ((le_max_right _ _).trans
    ((le_max_right _ _).trans (le_max_right _ _)))
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hL1n := hL1 n hn1
  obtain ⟨hk_pos, hk_close, _⟩ := hN₂ n hn2
  have hk_ge4 : 4 ≤ eigenFreq (0 : ℝ → ℝ) ((0 : ℝ) : WithTop ℝ) ⊤ 1 1 (1 / 2) (1 / 2) n := by
    have hlow : ((n : ℝ) + 1 / 2) * π - 1 ≤
        eigenFreq (0 : ℝ → ℝ) ((0 : ℝ) : WithTop ℝ) ⊤ 1 1 (1 / 2) (1 / 2) n := by
      linarith [(abs_le.1 hk_close).1]
    have hn4_r : (4 : ℝ) ≤ n := by exact_mod_cast hn4
    nlinarith [Real.pi_gt_three]
  set k_n := eigenFreq (0 : ℝ → ℝ) ((0 : ℝ) : WithTop ℝ) ⊤ 1 1 (1 / 2) (1 / 2) n
  set lam_n := eigenvalSeq (0 : ℝ → ℝ) ((0 : ℝ) : WithTop ℝ) ⊤ 1 1 (1 / 2) (1 / 2) n
  have h0_mem : (0 : ℝ) ∈ Icc 0 1 := ⟨le_rfl, zero_le_one⟩
  have hbd := h n hn0 0 h0_mem
  dsimp only at hbd
  rw [Complex.ofReal_zero, sub_zero, mul_one] at hbd
  have hk_ne : (k_n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hk_pos.ne'
  have hphi0 : eigenfn (0 : ℝ → ℝ) ((0 : ℝ) : WithTop ℝ) 1 (1 / 2) 0 lam_n =
      1 - Complex.sin ((k_n : ℂ) * (1 / 2 : ℝ)) / (k_n : ℂ) := by
    rw [eigenfn_zero, bdryLeft_coe, bdryLeftFinite_apply, ODE.sturmSinDeriv_zero,
      ODE.sturmSin_zero, Complex.ofReal_zero, mul_zero, add_zero, Complex.ofReal_one, one_mul,
      hL1n.2.1, ODE.sturmSin_zero_pot (1 / 2) hk_ne]
  have hsin1_le : ‖Complex.sin (k_n : ℂ) / (k_n : ℂ)‖ ≤ 1 / k_n := by
    rw [← Complex.ofReal_sin, ← Complex.ofReal_div,
      Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hk_pos]
    exact div_le_div_of_nonneg_right (Real.abs_sin_le_one _) hk_pos.le
  have hsin2_le : ‖Complex.sin ((k_n : ℂ) * (1 / 2 : ℝ)) / (k_n : ℂ)‖ ≤ 1 / k_n := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_sin, ← Complex.ofReal_div, Complex.norm_real,
      Real.norm_eq_abs, abs_div, abs_of_pos hk_pos]
    exact div_le_div_of_nonneg_right (Real.abs_sin_le_one _) hk_pos.le
  rw [hphi0, sturmHalfInt_zero_pot, Complex.ofReal_zero, zero_mul, zero_div, add_zero] at hbd
  have hbd' : ‖1 - Complex.sin ((k_n : ℂ) * (1 / 2 : ℝ)) / (k_n : ℂ) -
      Complex.sin (k_n : ℂ) / (k_n : ℂ)‖ ≤ C / (n : ℝ) ^ 3 := hbd
  have h1_sub : 1 - (1 / k_n + 1 / k_n) ≤
      ‖1 - Complex.sin ((k_n : ℂ) * (1 / 2 : ℝ)) / (k_n : ℂ) -
        Complex.sin (k_n : ℂ) / (k_n : ℂ)‖ := by
    have htri := norm_add_le
      (1 - Complex.sin ((k_n : ℂ) * (1 / 2 : ℝ)) / (k_n : ℂ) -
        Complex.sin (k_n : ℂ) / (k_n : ℂ))
      (Complex.sin ((k_n : ℂ) * (1 / 2 : ℝ)) / (k_n : ℂ) +
        Complex.sin (k_n : ℂ) / (k_n : ℂ))
    have hid : 1 - Complex.sin ((k_n : ℂ) * (1 / 2 : ℝ)) / (k_n : ℂ) -
        Complex.sin (k_n : ℂ) / (k_n : ℂ) +
        (Complex.sin ((k_n : ℂ) * (1 / 2 : ℝ)) / (k_n : ℂ) +
          Complex.sin (k_n : ℂ) / (k_n : ℂ)) = (1 : ℂ) := by ring
    rw [hid, norm_one] at htri
    have hsum := (norm_add_le _ _).trans (add_le_add hsin2_le hsin1_le)
    linarith
  have h2k : 1 / k_n + 1 / k_n ≤ 1 / 2 := by
    have h14 : 1 / k_n ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) hk_ge4
    linarith
  have hceil : 2 * C < (n : ℝ) := by
    have hc : 2 * C ≤ (Nat.ceil (2 * C) : ℝ) := Nat.le_ceil _
    have hn_r : (Nat.ceil (2 * C) : ℝ) + 1 ≤ n := by exact_mod_cast hnc
    linarith
  have hn1_r : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hC_lt : C / (n : ℝ) ^ 3 < 1 / 2 := by
    have hle1 : C / (n : ℝ) ^ 3 ≤ C / (n : ℝ) :=
      div_le_div_of_nonneg_left hC hn_pos (by nlinarith)
    have hlt2 : C / (n : ℝ) < 1 / 2 := (div_lt_iff₀ hn_pos).2 (by linarith)
    exact hle1.trans_lt hlt2
  linarith [hbd']

/-- **Erratum (`main.tex:425`)**: in Case (iii) (`h ∈ ℝ, H = ∞`), even for the Dirichlet-at-`1`
normalized solution `S_{q_rev}(1 - x, λ_n)` (Section 2 precedes `∫₀¹ q = 0` at `main.tex:444`),
the second-order term is `(Q(x) - Q(1)) cos(k_n(1 - x)) / k_n²` rather than
`Q(x) cos(k_n(1 - x)) / k_n²`; for `q ≡ 1` (`Q(1) = 1/2`), the two differ by `Ω(n⁻²)` at
`x = 1/2` along even `n = 2 m`. -/
theorem erratum_lemma2_caseThree_Q_const :
    let q : ℝ → ℝ := fun _ ↦ 1
    ¬ ∃ N₀ : ℕ, ∃ C ≥ 0, ∀ n ≥ N₀, ∀ x ∈ Icc (0 : ℝ) 1,
      let k_n := eigenFreq q ((0 : ℝ) : WithTop ℝ) ⊤ 1 1 (1 / 2) (1 / 2) n
      let lam_n := eigenvalSeq q ((0 : ℝ) : WithTop ℝ) ⊤ 1 1 (1 / 2) (1 / 2) n
      ‖ODE.sturmSin (reflectedPot q) (1 - x) lam_n -
          (Complex.sin ((k_n : ℂ) * (1 - x)) / (k_n : ℂ) +
            (ODE.sturmHalfInt q x : ℂ) * Complex.cos ((k_n : ℂ) * (1 - x)) /
              (k_n : ℂ) ^ 2)‖ ≤ C / (n : ℝ) ^ 3 := by
  intro q
  rintro ⟨N₀, C, hC, h⟩
  have hq : ContDiffOn ℝ 1 q (Icc 0 1) := contDiffOn_const
  have hξ : (1 / 2 : ℝ) ∈ Icc 0 1 := ⟨by norm_num, by norm_num⟩
  obtain ⟨N₁, C₁, _, hL1⟩ := lemma1_caseThree hq 0 1 1 hξ (1 / 2)
  obtain ⟨N₂, K, _, _, _, hL2⟩ := lemma2_caseThree_reflected hq 0 1 1 hξ (1 / 2)
  have hfreq := freq_close_and_le (k₀ := fun n ↦ ((n : ℝ) + 1 / 2) * π) (ε := π / 6)
    (by positivity) (fun n ↦ ⟨by nlinarith [Real.pi_pos], le_rfl⟩)
    (abs_kappaCaseThree_le q 0 1 (1 / 2)) (fun n hn ↦ (hL1 n hn).2.2.2.2)
  obtain ⟨N₃, hN₃⟩ := eventually_atTop.1 hfreq
  let m : ℕ := max 1 (max N₀ (max N₁ (max N₂ (max N₃ (Nat.ceil (100 * (K + C)) + 1)))))
  let n : ℕ := 2 * m
  have hn_ge_m : m ≤ n := by omega
  have hn1 : 1 ≤ n := (le_max_left _ _).trans hn_ge_m
  have hn0 : N₀ ≤ n := ((le_max_left _ _).trans (le_max_right _ _)).trans hn_ge_m
  have hn2 : N₂ ≤ n := ((le_max_left _ _).trans ((le_max_right _ _).trans
    ((le_max_right _ _).trans (le_max_right _ _)))).trans hn_ge_m
  have hn3 : N₃ ≤ n := ((le_max_left _ _).trans ((le_max_right _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))).trans hn_ge_m
  have hn_big : Nat.ceil (100 * (K + C)) + 1 ≤ n := ((le_max_right _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans (le_max_right _ _))))).trans hn_ge_m
  obtain ⟨hk_pos, hk_close, hk_ub⟩ := hN₃ n hn3
  have hpos_bd := h n hn0 (1 / 2) hξ
  have href_bd := ((hL2 n hn2).2 (1 / 2) hξ).2.2.1
  set k_n := eigenFreq q ((0 : ℝ) : WithTop ℝ) ⊤ 1 1 (1 / 2) (1 / 2) n
  set lam_n := eigenvalSeq q ((0 : ℝ) : WithTop ℝ) ⊤ 1 1 (1 / 2) (1 / 2) n
  let S_n := ODE.sturmSin (reflectedPot q) (1 - (1 / 2 : ℝ)) lam_n
  let A_n : ℂ := Complex.sin ((k_n : ℂ) * (1 - (1 / 2 : ℝ))) / (k_n : ℂ) +
    (ODE.sturmHalfInt q (1 / 2) : ℂ) * Complex.cos ((k_n : ℂ) * (1 - (1 / 2 : ℝ))) /
      (k_n : ℂ) ^ 2
  let B_n : ℂ := Complex.sin ((k_n : ℂ) * (1 - (1 / 2 : ℝ))) / (k_n : ℂ) +
    ((ODE.sturmHalfInt q (1 / 2) - ODE.sturmHalfInt q 1 : ℝ) : ℂ) *
      Complex.cos ((k_n : ℂ) * (1 - (1 / 2 : ℝ))) / (k_n : ℂ) ^ 2
  have hdiff_le : ‖A_n - B_n‖ ≤ (K + C) / (n : ℝ) ^ 3 := by
    have hid : A_n - B_n = (S_n - B_n) - (S_n - A_n) := by ring
    rw [hid]
    exact (norm_sub_le _ _).trans ((add_le_add href_bd hpos_bd).trans_eq (by ring))
  have hAB_eq : A_n - B_n =
      (ODE.sturmHalfInt q 1 : ℂ) * Complex.cos ((k_n : ℂ) * (1 / 2 : ℝ)) / (k_n : ℂ) ^ 2 := by
    dsimp only [A_n, B_n]
    push_cast
    ring_nf
  have hk_close_even : |k_n - ((2 * m : ℝ) + 1 / 2) * π| ≤ π / 6 := by
    simpa only [n, Nat.cast_mul, Nat.cast_ofNat] using hk_close
  have hcos_lb := half_pi_even_abs_cos_half_ge_half hk_close_even
  have hAB_norm : ‖A_n - B_n‖ = (1 / 2 : ℝ) * |Real.cos (k_n / 2)| / k_n ^ 2 := by
    rw [hAB_eq, show ODE.sturmHalfInt q 1 = 1 / 2 by
        simpa [q] using (sturmHalfInt_one_pot 1).trans (by norm_num)]
    have hcast : ((1 / 2 : ℝ) : ℂ) * Complex.cos ((k_n : ℂ) * (1 / 2 : ℝ)) / (k_n : ℂ) ^ 2 =
        (((1 / 2 : ℝ) * Real.cos (k_n / 2) / k_n ^ 2 : ℝ) : ℂ) := by
      push_cast; simp [div_eq_mul_inv]
    rw [hcast, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_mul, abs_pow,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), abs_of_pos hk_pos]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn1
  have hAB_lb : 1 / (100 * (n : ℝ) ^ 2) ≤ ‖A_n - B_n‖ := by
    rw [hAB_norm]
    have hksq_ub : k_n ^ 2 ≤ (5 * (n : ℝ)) ^ 2 :=
      pow_le_pow_left₀ hk_pos.le hk_ub 2
    calc 1 / (100 * (n : ℝ) ^ 2) = ((1 / 2 : ℝ) * (1 / 2)) / (5 * (n : ℝ)) ^ 2 := by ring
      _ ≤ (1 / 2 : ℝ) * |Real.cos (k_n / 2)| / k_n ^ 2 :=
          div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hcos_lb (by norm_num))
            (sq_pos_of_pos hk_pos) hksq_ub
  have hceil : 100 * (K + C) < (n : ℝ) := by
    have hc : 100 * (K + C) ≤ (Nat.ceil (100 * (K + C)) : ℝ) := Nat.le_ceil _
    have hn_r : (Nat.ceil (100 * (K + C)) : ℝ) + 1 ≤ n := by exact_mod_cast hn_big
    linarith
  have h1 : (n : ℝ) ≤ 100 * (K + C) := by
    have hmul : 1 / (100 * (n : ℝ) ^ 2) ≤ (K + C) / (n : ℝ) ^ 3 := hAB_lb.trans hdiff_le
    have hmul' := (mul_le_mul_iff_of_pos_right (pow_pos hn_pos 3)).2 hmul
    have h1a : 1 / (100 * (n : ℝ) ^ 2) * (n : ℝ) ^ 3 = (n : ℝ) / 100 := by
      field_simp [hn_pos.ne']
    have h1b : (K + C) / (n : ℝ) ^ 3 * (n : ℝ) ^ 3 = K + C := by field_simp [hn_pos.ne']
    rw [h1a, h1b] at hmul'
    linarith
  linarith

end Lemma2Counterexamples

/-! ### Interior Nodal Zero Count Discrepancy (`main.tex:441–443`) -/

section NodalCountCounterexamples

/-- **Erratum (`main.tex:441–443`, Case (i))**: `φ(·, λ_n)` has `n` interior zeros in `(0, 1)`
rather than `n - 1`, so eventually no `Fin (n - 1)` family enumerates `{y ∈ (0, 1) | φ(y, λ_n)
= 0}`. Witnessed on `q = 0, h = 1, H = 1, γ₀ = 1, γ₁ = 1, ξ₀ = 1/2, ξ₁ = 1/2`. -/
theorem erratum_nodalCount_caseOne :
    ∀ᶠ n : ℕ in atTop, ¬ ∃ x : Fin (n - 1) → ℝ, ∀ y ∈ Ioo (0 : ℝ) 1,
      eigenfn (0 : ℝ → ℝ) ((1 : ℝ) : WithTop ℝ) 1 (1 / 2) y
          (eigenvalSeq (0 : ℝ → ℝ) ((1 : ℝ) : WithTop ℝ) ((1 : ℝ) : WithTop ℝ)
            1 1 (1 / 2) (1 / 2) n) = 0 ↔ ∃ j, x j = y :=
  not_exists_nodal_fin_sub_one contDiffOn_const ((1 : ℝ) : WithTop ℝ) ((1 : ℝ) : WithTop ℝ)
    (Or.inl WithTop.coe_ne_top) 1 1 ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩

/-- **Erratum (`main.tex:441–443`, Case (ii))**: eventually no `Fin (n - 1)` family enumerates
`{y ∈ (0, 1) | φ(y, λ_n) = 0}` in Case (ii). Witnessed on `q = 0, h = ∞, H = 1, γ₀ = 1,
γ₁ = 1, ξ₀ = 1/2, ξ₁ = 1/2`. -/
theorem erratum_nodalCount_caseTwo :
    ∀ᶠ n : ℕ in atTop, ¬ ∃ x : Fin (n - 1) → ℝ, ∀ y ∈ Ioo (0 : ℝ) 1,
      eigenfn (0 : ℝ → ℝ) ⊤ 1 (1 / 2) y
          (eigenvalSeq (0 : ℝ → ℝ) ⊤ ((1 : ℝ) : WithTop ℝ) 1 1 (1 / 2) (1 / 2) n) = 0 ↔
        ∃ j, x j = y :=
  not_exists_nodal_fin_sub_one contDiffOn_const ⊤ ((1 : ℝ) : WithTop ℝ)
    (Or.inr WithTop.coe_ne_top) 1 1 ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩

/-- **Erratum (`main.tex:441–443`, Case (iii))**: eventually no `Fin (n - 1)` family enumerates
`{y ∈ (0, 1) | φ(y, λ_n) = 0}` in Case (iii). Witnessed on `q = 0, h = 1, H = ∞, γ₀ = 1,
γ₁ = 1, ξ₀ = 1/2, ξ₁ = 1/2`. -/
theorem erratum_nodalCount_caseThree :
    ∀ᶠ n : ℕ in atTop, ¬ ∃ x : Fin (n - 1) → ℝ, ∀ y ∈ Ioo (0 : ℝ) 1,
      eigenfn (0 : ℝ → ℝ) ((1 : ℝ) : WithTop ℝ) 1 (1 / 2) y
          (eigenvalSeq (0 : ℝ → ℝ) ((1 : ℝ) : WithTop ℝ) ⊤ 1 1 (1 / 2) (1 / 2) n) = 0 ↔
        ∃ j, x j = y :=
  not_exists_nodal_fin_sub_one contDiffOn_const ((1 : ℝ) : WithTop ℝ) ⊤
    (Or.inl WithTop.coe_ne_top) 1 1 ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩

end NodalCountCounterexamples

/-! ### Divergent `j / m` Offset Discrepancies (`main.tex:586, 737, 910`) -/

section OffsetDivergenceCounterexamples

/-- **Erratum (`main.tex:586, 737`)**: using `j / m` instead of `(j + 1/2) / m` in Equation (15)
and Example 1 shifts the limit by `m π² / 2 → +∞`. Witnessed on `q = 0, h = 1, H = 1, γ₀ = 1,
γ₁ = 1, ξ₀ = 2/5, ξ₁ = 6/7` along `m_k = 70 (k + 1)` and `j_k = 0`: `x_{m_k}^0 → 0`, while
`m_k² π² (x_{m_k}^0 - 0 / m_k) → +∞` and has no finite limit. -/
theorem erratum_eq15_j_div_m_diverges :
    let m : ℕ → ℕ := fun k ↦ 70 * (k + 1)
    let x : ℕ → ℝ := fun k ↦
      nodalZeroSeq (0 : ℝ → ℝ) ((1 : ℝ) : WithTop ℝ) ((1 : ℝ) : WithTop ℝ)
        1 1 (2 / 5) (6 / 7) (m k) ⟨0, Nat.mul_pos (by norm_num) (Nat.succ_pos k)⟩
    let s : ℕ → ℝ := fun k ↦ ((m k : ℝ) ^ 2 * π ^ 2) * (x k - (0 : ℝ) / (m k : ℝ))
    Tendsto x atTop (𝓝 0) ∧ Tendsto s atTop atTop ∧ ¬ ∃ L : ℝ, Tendsto s atTop (𝓝 L) := by
  intro m x s
  have hq : ContDiffOn ℝ 1 (0 : ℝ → ℝ) (Icc 0 1) := contDiffOn_const
  obtain ⟨N₀, C, hC, hL3⟩ := lemma3_caseOne hq 1 1 1 1
    (⟨by norm_num, by norm_num⟩ : (2 / 5 : ℝ) ∈ Icc 0 1)
    (⟨by norm_num, by norm_num⟩ : (6 / 7 : ℝ) ∈ Icc 0 1)
  let B : ℝ := 4 / π ^ 2 + C
  have hB : 0 ≤ B := by positivity
  have hm_top : Tendsto (fun k ↦ (m k : ℝ)) atTop atTop := by
    have h1 : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    simpa [m, mul_comm] using h1.atTop_mul_const (by norm_num : (0 : ℝ) < 70)
  have h_err : ∀ᶠ k in atTop, |x k - 1 / (2 * (m k : ℝ))| ≤ B / (m k : ℝ) ^ 2 := by
    refine (eventually_ge_atTop (max 1 N₀)).mono fun k hk ↦ ?_
    have hm_ge : m k ≥ max 1 N₀ := by
      have : k ≤ m k := by dsimp only [m]; omega
      exact hk.trans this
    have hm1 : 1 ≤ m k := (le_max_left _ _).trans hm_ge
    have hmN₀ : N₀ ≤ m k := (le_max_right _ _).trans hm_ge
    have hm_pos : (0 : ℝ) < m k := Nat.cast_pos.2 hm1
    have h1 := (hL3 (m k) hmN₀).2 ⟨0, Nat.mul_pos (by norm_num) (Nat.succ_pos k)⟩
    dsimp only [Fin.val_mk] at h1
    change |x k - _| ≤ _ at h1
    rw [Nat.cast_zero, zero_add] at h1
    set e1 : ℝ := ((1 - 1 - ODE.sturmHalfInt (0 : ℝ → ℝ) 1 + (-1 : ℝ) ^ (m k) *
        (1 * Real.cos ((m k : ℝ) * π * (6 / 7)) - 1 * Real.cos ((m k : ℝ) * π * (1 - 2 / 5)))) /
          ((m k : ℝ) ^ 2 * π ^ 2)) * ((1 / 2 : ℝ) / (m k : ℝ))
    set e2 : ℝ := (ODE.sturmHalfInt (0 : ℝ → ℝ) (x k) - 1 +
        1 * Real.cos ((m k : ℝ) * π * (2 / 5))) / ((m k : ℝ) ^ 2 * π ^ 2)
    have hnum1 : |1 - 1 - ODE.sturmHalfInt (0 : ℝ → ℝ) 1 + (-1 : ℝ) ^ (m k) *
        (1 * Real.cos ((m k : ℝ) * π * (6 / 7)) - 1 * Real.cos ((m k : ℝ) * π * (1 - 2 / 5)))| ≤
        2 := by
      rw [sturmHalfInt_zero_pot, sub_self, zero_sub, neg_zero, zero_add, abs_mul, abs_pow,
        abs_neg, abs_one, one_pow, one_mul, one_mul, one_mul]
      have hc1 : |Real.cos ((m k : ℝ) * π * (6 / 7))| ≤ 1 := Real.abs_cos_le_one _
      have hc2 : |Real.cos ((m k : ℝ) * π * (1 - 2 / 5))| ≤ 1 := Real.abs_cos_le_one _
      exact (abs_sub _ _).trans (by linarith)
    have hnum2 : |ODE.sturmHalfInt (0 : ℝ → ℝ) (x k) - 1 + 1 * Real.cos ((m k : ℝ) * π * (2 / 5))| ≤
        2 := by
      rw [sturmHalfInt_zero_pot, zero_sub, one_mul]
      have hc : |Real.cos ((m k : ℝ) * π * (2 / 5))| ≤ 1 := Real.abs_cos_le_one _
      have h1_abs : |(-1 : ℝ)| = 1 := by norm_num
      exact (abs_add_le _ _).trans (by linarith)
    have ht1 : |e1| ≤ (2 / π ^ 2) / (m k : ℝ) ^ 2 := by
      have hhalf_le : (1 / 2 : ℝ) / (m k : ℝ) ≤ 1 := by
        rw [div_le_one hm_pos]; exact (by norm_num : (1 / 2 : ℝ) ≤ 1).trans (Nat.one_le_cast.2 hm1)
      dsimp only [e1]
      rw [abs_mul, abs_div, abs_of_pos (by positivity : 0 < (m k : ℝ) ^ 2 * π ^ 2),
        abs_of_nonneg (by positivity : 0 ≤ (1 / 2 : ℝ) / (m k : ℝ))]
      calc |_| / ((m k : ℝ) ^ 2 * π ^ 2) * ((1 / 2 : ℝ) / (m k : ℝ))
          ≤ (2 / ((m k : ℝ) ^ 2 * π ^ 2)) * 1 :=
            mul_le_mul (div_le_div_of_nonneg_right hnum1 (by positivity)) hhalf_le
              (by positivity) (by positivity)
        _ = (2 / π ^ 2) / (m k : ℝ) ^ 2 := by ring
    have ht2 : |e2| ≤ (2 / π ^ 2) / (m k : ℝ) ^ 2 := by
      dsimp only [e2]
      rw [abs_div, abs_of_pos (by positivity : 0 < (m k : ℝ) ^ 2 * π ^ 2)]
      exact (div_le_div_of_nonneg_right hnum2 (by positivity)).trans_eq (by ring)
    have hC_le : C / (m k : ℝ) ^ 3 ≤ C / (m k : ℝ) ^ 2 :=
      div_le_div_of_nonneg_left hC (sq_pos_of_pos hm_pos)
        (by nlinarith [show (1 : ℝ) ≤ m k from Nat.one_le_cast.2 hm1])
    have hid : x k - 1 / (2 * (m k : ℝ)) =
        (x k - ((1 / 2 : ℝ) / (m k : ℝ) + e1 + e2)) + e1 + e2 := by
      ring
    rw [hid]
    calc |(x k - ((1 / 2 : ℝ) / (m k : ℝ) + e1 + e2)) + e1 + e2|
        ≤ |(x k - ((1 / 2 : ℝ) / (m k : ℝ) + e1 + e2)) + e1| + |e2| := abs_add_le _ _
      _ ≤ (|x k - ((1 / 2 : ℝ) / (m k : ℝ) + e1 + e2)| + |e1|) + |e2| :=
          add_le_add (abs_add_le _ _) le_rfl
      _ ≤ (C / (m k : ℝ) ^ 2 + (2 / π ^ 2) / (m k : ℝ) ^ 2) + (2 / π ^ 2) / (m k : ℝ) ^ 2 :=
          add_le_add (add_le_add (h1.trans hC_le) ht1) ht2
      _ = B / (m k : ℝ) ^ 2 := by dsimp only [B]; ring
  have hx_bound : ∀ᶠ k in atTop, |x k| ≤ 1 / (m k : ℝ) := by
    refine (h_err.and (eventually_ge_atTop (max 1 (Nat.ceil (2 * B))))).mono fun k ⟨hk, hkb⟩ ↦ ?_
    have hm_ge : max 1 (Nat.ceil (2 * B)) ≤ m k := by
      have : k ≤ m k := by dsimp only [m]; omega
      exact hkb.trans this
    have hm_pos : (0 : ℝ) < m k := Nat.cast_pos.2 ((le_max_left _ _).trans hm_ge)
    have hceil : 2 * B ≤ (m k : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.2 ((le_max_right _ _).trans hm_ge))
    have hB_le : B / (m k : ℝ) ^ 2 ≤ 1 / (2 * (m k : ℝ)) := by
      rw [div_le_div_iff₀ (sq_pos_of_pos hm_pos) (by positivity)]
      nlinarith
    calc |x k| ≤ |x k - 1 / (2 * (m k : ℝ))| + |1 / (2 * (m k : ℝ))| := by
          simpa only [sub_add_cancel] using abs_add_le (x k - 1 / (2 * (m k : ℝ)))
            (1 / (2 * (m k : ℝ)))
      _ ≤ B / (m k : ℝ) ^ 2 + 1 / (2 * (m k : ℝ)) := by
          rw [abs_of_pos (by positivity : 0 < 1 / (2 * (m k : ℝ)))]; exact add_le_add hk le_rfl
      _ ≤ 1 / (2 * (m k : ℝ)) + 1 / (2 * (m k : ℝ)) := add_le_add hB_le le_rfl
      _ = 1 / (m k : ℝ) := by ring
  have hs_bound : ∀ᶠ k in atTop, (m k : ℝ) * π ^ 2 / 4 ≤ s k := by
    refine (h_err.and (eventually_ge_atTop (max 1 (Nat.ceil (4 * B))))).mono fun k ⟨hk, hkb⟩ ↦ ?_
    have hm_ge : max 1 (Nat.ceil (4 * B)) ≤ m k := by
      have : k ≤ m k := by dsimp only [m]; omega
      exact hkb.trans this
    have hm_pos : (0 : ℝ) < m k := Nat.cast_pos.2 ((le_max_left _ _).trans hm_ge)
    have hceil : 4 * B ≤ (m k : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.2 ((le_max_right _ _).trans hm_ge))
    have hx_lo : 1 / (2 * (m k : ℝ)) - B / (m k : ℝ) ^ 2 ≤ x k := by linarith [(abs_le.1 hk).1]
    have hs_eq : s k = ((m k : ℝ) ^ 2 * π ^ 2) * x k := by dsimp only [s]; simp
    rw [hs_eq]
    have hmul := mul_le_mul_of_nonneg_left hx_lo (by positivity : 0 ≤ (m k : ℝ) ^ 2 * π ^ 2)
    have hid1 : (m k : ℝ) ^ 2 * π ^ 2 * (1 / (2 * (m k : ℝ)) - B / (m k : ℝ) ^ 2) =
        ((m k : ℝ) / 2 - B) * π ^ 2 := by
      field_simp [hm_pos.ne']
    have hid2 : (m k : ℝ) * π ^ 2 / 4 ≤ ((m k : ℝ) / 2 - B) * π ^ 2 := by
      have hpi2 : 0 ≤ π ^ 2 := sq_nonneg π
      nlinarith
    exact hid2.trans (hid1 ▸ hmul)
  exact tendsto_zero_and_diverges_of_bounds hm_top hx_bound hs_bound

/-- **Erratum (`main.tex:910`)**: in Example 3 (Case (iii)), using `j / m` instead of
`(j + 1/2) / (m + 1/2)` causes `(m + 1/2)² π² (x_m^j - j / m)` to diverge to `+∞` at `x = 0`.
Witnessed on `q = 0, h = 1, H = ∞, γ₀ = 2, γ₁ = 1, ξ₀ = 2/3, ξ₁ = 1/2` along `m_k = 6 (k + 1)`
and `j_k = 0`. -/
theorem erratum_ex3_j_div_m_diverges :
    let m : ℕ → ℕ := fun k ↦ 6 * (k + 1)
    let x : ℕ → ℝ := fun k ↦
      nodalZeroSeq (0 : ℝ → ℝ) ((1 : ℝ) : WithTop ℝ) ⊤
        2 1 (2 / 3) (1 / 2) (m k) ⟨0, Nat.mul_pos (by norm_num) (Nat.succ_pos k)⟩
    let s : ℕ → ℝ := fun k ↦ ((m k : ℝ) + 1 / 2) ^ 2 * π ^ 2 * (x k - (0 : ℝ) / (m k : ℝ))
    Tendsto x atTop (𝓝 0) ∧ Tendsto s atTop atTop ∧ ¬ ∃ L : ℝ, Tendsto s atTop (𝓝 L) := by
  intro m x s
  have hq : ContDiffOn ℝ 1 (0 : ℝ → ℝ) (Icc 0 1) := contDiffOn_const
  obtain ⟨N₀, C, hC, hL3⟩ := lemma3_caseThree hq 1 2 1
    (⟨by norm_num, by norm_num⟩ : (2 / 3 : ℝ) ∈ Icc 0 1) (1 / 2)
  let B : ℝ := 6 / π ^ 2 + C
  have hB : 0 ≤ B := by positivity
  have hm_top : Tendsto (fun k ↦ (m k : ℝ)) atTop atTop := by
    have h1 : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    simpa [m, mul_comm] using h1.atTop_mul_const (by norm_num : (0 : ℝ) < 6)
  have h_err : ∀ᶠ k in atTop,
      |x k - (1 / 2 : ℝ) / ((m k : ℝ) + 1 / 2)| ≤ B / (m k : ℝ) ^ 2 := by
    refine (eventually_ge_atTop (max 1 N₀)).mono fun k hk ↦ ?_
    have hm_ge : m k ≥ max 1 N₀ := by
      have : k ≤ m k := by dsimp only [m]; omega
      exact hk.trans this
    have hm1 : 1 ≤ m k := (le_max_left _ _).trans hm_ge
    have hmN₀ : N₀ ≤ m k := (le_max_right _ _).trans hm_ge
    have hm_pos : (0 : ℝ) < m k := Nat.cast_pos.2 hm1
    have h1 := (hL3 (m k) hmN₀).2 ⟨0, Nat.mul_pos (by norm_num) (Nat.succ_pos k)⟩
    dsimp only [Fin.val_mk] at h1
    change |x k - _| ≤ _ at h1
    rw [Nat.cast_zero, zero_add] at h1
    set e1 : ℝ := ((1 - ODE.sturmHalfInt (0 : ℝ → ℝ) 1 -
        2 * Real.cos (((m k : ℝ) + 1 / 2) * π * (2 / 3))) /
          (((m k : ℝ) + 1 / 2) ^ 2 * π ^ 2)) * ((1 / 2 : ℝ) / ((m k : ℝ) + 1 / 2))
    set e2 : ℝ := (ODE.sturmHalfInt (0 : ℝ → ℝ) (x k) - 1 +
        2 * Real.cos (((m k : ℝ) + 1 / 2) * π * (2 / 3))) /
          (((m k : ℝ) + 1 / 2) ^ 2 * π ^ 2)
    have hden_ge : (m k : ℝ) ^ 2 * π ^ 2 ≤ ((m k : ℝ) + 1 / 2) ^ 2 * π ^ 2 := by
      gcongr; linarith
    have hnum1 : |1 - ODE.sturmHalfInt (0 : ℝ → ℝ) 1 -
        2 * Real.cos (((m k : ℝ) + 1 / 2) * π * (2 / 3))| ≤ 3 := by
      rw [sturmHalfInt_zero_pot, sub_zero]
      have hc : |2 * Real.cos (((m k : ℝ) + 1 / 2) * π * (2 / 3))| ≤ 2 := by
        rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
        exact mul_le_of_le_one_right (by norm_num) (Real.abs_cos_le_one _)
      have h1_abs : |(1 : ℝ)| = 1 := abs_one
      exact (abs_sub _ _).trans (by linarith)
    have hnum2 : |ODE.sturmHalfInt (0 : ℝ → ℝ) (x k) - 1 +
        2 * Real.cos (((m k : ℝ) + 1 / 2) * π * (2 / 3))| ≤ 3 := by
      rw [sturmHalfInt_zero_pot, zero_sub]
      have hc : |2 * Real.cos (((m k : ℝ) + 1 / 2) * π * (2 / 3))| ≤ 2 := by
        rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
        exact mul_le_of_le_one_right (by norm_num) (Real.abs_cos_le_one _)
      have h1_abs : |(-1 : ℝ)| = 1 := by norm_num
      exact (abs_add_le _ _).trans (by linarith)
    have ht1 : |e1| ≤ (3 / π ^ 2) / (m k : ℝ) ^ 2 := by
      have hhalf_le : (1 / 2 : ℝ) / ((m k : ℝ) + 1 / 2) ≤ 1 := by
        rw [div_le_one (by positivity)]
        linarith [show (1 : ℝ) ≤ m k from Nat.one_le_cast.2 hm1]
      dsimp only [e1]
      rw [abs_mul, abs_div, abs_of_pos (by positivity : 0 < ((m k : ℝ) + 1 / 2) ^ 2 * π ^ 2),
        abs_of_nonneg (by positivity : 0 ≤ (1 / 2 : ℝ) / ((m k : ℝ) + 1 / 2))]
      calc |_| / (((m k : ℝ) + 1 / 2) ^ 2 * π ^ 2) * ((1 / 2 : ℝ) / ((m k : ℝ) + 1 / 2))
          ≤ (3 / ((m k : ℝ) ^ 2 * π ^ 2)) * 1 :=
            mul_le_mul (div_le_div₀ (by norm_num) hnum1 (by positivity) hden_ge) hhalf_le
              (by positivity) (by positivity)
        _ = (3 / π ^ 2) / (m k : ℝ) ^ 2 := by ring
    have ht2 : |e2| ≤ (3 / π ^ 2) / (m k : ℝ) ^ 2 := by
      dsimp only [e2]
      rw [abs_div, abs_of_pos (by positivity : 0 < ((m k : ℝ) + 1 / 2) ^ 2 * π ^ 2)]
      exact (div_le_div₀ (by norm_num) hnum2 (by positivity) hden_ge).trans_eq (by ring)
    have hC_le : C / (m k : ℝ) ^ 3 ≤ C / (m k : ℝ) ^ 2 :=
      div_le_div_of_nonneg_left hC (sq_pos_of_pos hm_pos)
        (by nlinarith [show (1 : ℝ) ≤ m k from Nat.one_le_cast.2 hm1])
    have hid : x k - (1 / 2 : ℝ) / ((m k : ℝ) + 1 / 2) =
        (x k - ((1 / 2 : ℝ) / ((m k : ℝ) + 1 / 2) + e1 + e2)) + e1 + e2 := by
      ring
    rw [hid]
    calc |(x k - ((1 / 2 : ℝ) / ((m k : ℝ) + 1 / 2) + e1 + e2)) + e1 + e2|
        ≤ |(x k - ((1 / 2 : ℝ) / ((m k : ℝ) + 1 / 2) + e1 + e2)) + e1| + |e2| := abs_add_le _ _
      _ ≤ (|x k - ((1 / 2 : ℝ) / ((m k : ℝ) + 1 / 2) + e1 + e2)| + |e1|) + |e2| :=
          add_le_add (abs_add_le _ _) le_rfl
      _ ≤ (C / (m k : ℝ) ^ 2 + (3 / π ^ 2) / (m k : ℝ) ^ 2) + (3 / π ^ 2) / (m k : ℝ) ^ 2 :=
          add_le_add (add_le_add (h1.trans hC_le) ht1) ht2
      _ = B / (m k : ℝ) ^ 2 := by dsimp only [B]; ring
  have hx_bound : ∀ᶠ k in atTop, |x k| ≤ 1 / (m k : ℝ) := by
    refine (h_err.and (eventually_ge_atTop (max 1 (Nat.ceil (2 * B))))).mono fun k ⟨hk, hkb⟩ ↦ ?_
    have hm_ge : max 1 (Nat.ceil (2 * B)) ≤ m k := by
      have : k ≤ m k := by dsimp only [m]; omega
      exact hkb.trans this
    have hm_pos : (0 : ℝ) < m k := Nat.cast_pos.2 ((le_max_left _ _).trans hm_ge)
    have hceil : 2 * B ≤ (m k : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.2 ((le_max_right _ _).trans hm_ge))
    have hhalf_le : (1 / 2 : ℝ) / ((m k : ℝ) + 1 / 2) ≤ 1 / (2 * (m k : ℝ)) :=
      (div_le_div_of_nonneg_left (by norm_num) hm_pos (by linarith)).trans_eq (by ring)
    have hB_le : B / (m k : ℝ) ^ 2 ≤ 1 / (2 * (m k : ℝ)) := by
      rw [div_le_div_iff₀ (sq_pos_of_pos hm_pos) (by positivity)]
      nlinarith
    calc |x k| ≤ |x k - (1 / 2 : ℝ) / ((m k : ℝ) + 1 / 2)| +
            |(1 / 2 : ℝ) / ((m k : ℝ) + 1 / 2)| := by
          simpa only [sub_add_cancel] using abs_add_le
            (x k - (1 / 2 : ℝ) / ((m k : ℝ) + 1 / 2)) ((1 / 2 : ℝ) / ((m k : ℝ) + 1 / 2))
      _ ≤ B / (m k : ℝ) ^ 2 + 1 / (2 * (m k : ℝ)) := by
          rw [abs_of_pos (by positivity : 0 < (1 / 2 : ℝ) / ((m k : ℝ) + 1 / 2))]
          exact add_le_add hk hhalf_le
      _ ≤ 1 / (2 * (m k : ℝ)) + 1 / (2 * (m k : ℝ)) := add_le_add hB_le le_rfl
      _ = 1 / (m k : ℝ) := by ring
  have hs_bound : ∀ᶠ k in atTop, (m k : ℝ) * π ^ 2 / 4 ≤ s k := by
    refine (h_err.and (eventually_ge_atTop (max 1 (Nat.ceil (16 * B))))).mono fun k ⟨hk, hkb⟩ ↦ ?_
    have hm_ge : max 1 (Nat.ceil (16 * B)) ≤ m k := by
      have : k ≤ m k := by dsimp only [m]; omega
      exact hkb.trans this
    have hm1 : 1 ≤ m k := (le_max_left _ _).trans hm_ge
    have hm_pos : (0 : ℝ) < m k := Nat.cast_pos.2 hm1
    have hceil : 16 * B ≤ (m k : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.2 ((le_max_right _ _).trans hm_ge))
    have hx_lo : (1 / 2 : ℝ) / ((m k : ℝ) + 1 / 2) - B / (m k : ℝ) ^ 2 ≤ x k := by
      linarith [(abs_le.1 hk).1]
    have hs_eq : s k = ((m k : ℝ) + 1 / 2) ^ 2 * π ^ 2 * x k := by dsimp only [s]; simp
    rw [hs_eq]
    have hmul := mul_le_mul_of_nonneg_left hx_lo (by positivity :
      0 ≤ ((m k : ℝ) + 1 / 2) ^ 2 * π ^ 2)
    have hratio : ((m k : ℝ) + 1 / 2) ^ 2 / (m k : ℝ) ^ 2 ≤ 4 := by
      rw [div_le_iff₀ (sq_pos_of_pos hm_pos)]
      have hn1_r : (1 : ℝ) ≤ m k := Nat.one_le_cast.2 hm1
      nlinarith
    have hB_term : (((m k : ℝ) + 1 / 2) ^ 2 / (m k : ℝ) ^ 2) * B ≤ 4 * B :=
      mul_le_mul_of_nonneg_right hratio hB
    have hid1 : ((m k : ℝ) + 1 / 2) ^ 2 * π ^ 2 *
          ((1 / 2 : ℝ) / ((m k : ℝ) + 1 / 2) - B / (m k : ℝ) ^ 2) =
        (((m k : ℝ) + 1 / 2) / 2 - (((m k : ℝ) + 1 / 2) ^ 2 / (m k : ℝ) ^ 2) * B) * π ^ 2 := by
      field_simp [hm_pos.ne', (by positivity : (m k : ℝ) + 1 / 2 ≠ 0)]
    have hid2 : (m k : ℝ) * π ^ 2 / 4 ≤
        (((m k : ℝ) + 1 / 2) / 2 - (((m k : ℝ) + 1 / 2) ^ 2 / (m k : ℝ) ^ 2) * B) * π ^ 2 := by
      have hpi2 : 0 ≤ π ^ 2 := sq_nonneg π
      have hbase : (m k : ℝ) / 4 ≤
          ((m k : ℝ) + 1 / 2) / 2 - (((m k : ℝ) + 1 / 2) ^ 2 / (m k : ℝ) ^ 2) * B := by
        linarith
      nlinarith
    exact hid2.trans (hid1 ▸ hmul)
  exact tendsto_zero_and_diverges_of_bounds hm_top hx_bound hs_bound

end OffsetDivergenceCounterexamples

/-! ### Theorems 1–3 Nodal Subset Density Discrepancies (`main.tex:565, 784, 865`) -/

section UniquenessCounterexamples

/-- **Erratum (`main.tex:565`, Case (i))**: an arbitrary dense subset `X₀ ⊂ X` (without
congruence-class control modulo `2 r₀ r₁`) does not uniquely determine `(h, H, γ₀, γ₁)`: the two
distinct problems `L₁ = (0, 1, 1, 1, 1, 1/2, 1/2)` and `L₂ = (0, 2, 2, 2, 2, 1/2, 1/2)` share
literally identical dense nodal subsets in `[0, 1]` along `n ≡ 0 [MOD 8]`. -/
theorem erratum_theorem1_dense_mod_zero :
    ∃ S : ∀ n : ℕ, Set (Fin n),
      IsDenseNodalMod S (0 : ℝ → ℝ) ((1 : ℝ) : WithTop ℝ) ((1 : ℝ) : WithTop ℝ)
        1 1 (1 / 2) (1 / 2) 8 0 ∧
      IsDenseNodalMod S (0 : ℝ → ℝ) ((2 : ℝ) : WithTop ℝ) ((2 : ℝ) : WithTop ℝ)
        2 2 (1 / 2) (1 / 2) 8 0 ∧
      (∀ n, ∀ j ∈ S n,
        nodalZeroSeq (0 : ℝ → ℝ) ((1 : ℝ) : WithTop ℝ) ((1 : ℝ) : WithTop ℝ)
          1 1 (1 / 2) (1 / 2) n j =
        nodalZeroSeq (0 : ℝ → ℝ) ((2 : ℝ) : WithTop ℝ) ((2 : ℝ) : WithTop ℝ)
          2 2 (1 / 2) (1 / 2) n j) ∧
      (∀ n, ∀ j ∈ S n,
        nodalZeroSeq (0 : ℝ → ℝ) ((1 : ℝ) : WithTop ℝ) ((1 : ℝ) : WithTop ℝ)
          1 1 (1 / 2) (1 / 2) n j ∈ Ioo (0 : ℝ) 1 ∧
        eigenfn (0 : ℝ → ℝ) ((1 : ℝ) : WithTop ℝ) 1 (1 / 2)
          (nodalZeroSeq (0 : ℝ → ℝ) ((1 : ℝ) : WithTop ℝ) ((1 : ℝ) : WithTop ℝ)
            1 1 (1 / 2) (1 / 2) n j)
          (eigenvalSeq (0 : ℝ → ℝ) ((1 : ℝ) : WithTop ℝ) ((1 : ℝ) : WithTop ℝ)
            1 1 (1 / 2) (1 / 2) n) = 0) ∧
      {x : ℝ | ∃ n, ∃ j ∈ S n,
        nodalZeroSeq (0 : ℝ → ℝ) ((1 : ℝ) : WithTop ℝ) ((1 : ℝ) : WithTop ℝ)
          1 1 (1 / 2) (1 / 2) n j = x} =
      {x : ℝ | ∃ n, ∃ j ∈ S n,
        nodalZeroSeq (0 : ℝ → ℝ) ((2 : ℝ) : WithTop ℝ) ((2 : ℝ) : WithTop ℝ)
          2 2 (1 / 2) (1 / 2) n j = x} ∧
      Icc (0 : ℝ) 1 ⊆ closure {x : ℝ | ∃ n, ∃ j ∈ S n,
        nodalZeroSeq (0 : ℝ → ℝ) ((1 : ℝ) : WithTop ℝ) ((1 : ℝ) : WithTop ℝ)
          1 1 (1 / 2) (1 / 2) n j = x} ∧
      ((1 : ℝ), (1 : ℝ), (1 : ℝ), (1 : ℝ)) ≠ (2, 2, 2, 2) := by
  have hq : ContDiffOn ℝ 1 (0 : ℝ → ℝ) (Icc 0 1) := contDiffOn_const
  have hξ : (1 / 2 : ℝ) ∈ Icc 0 1 := ⟨by norm_num, by norm_num⟩
  have hparam : ∀ c : ℝ, ∃ N₀ : ℕ, ∀ n ≥ N₀, n % 8 = 0 →
      (eigenvalSeq (0 : ℝ → ℝ) (c : WithTop ℝ) (c : WithTop ℝ) c c (1 / 2) (1 / 2) n =
          (((n : ℝ) * π : ℝ) : ℂ) ^ 2 ∧
        ∀ y : ℝ, eigenfn (0 : ℝ → ℝ) (c : WithTop ℝ) c (1 / 2) y
          (eigenvalSeq (0 : ℝ → ℝ) (c : WithTop ℝ) (c : WithTop ℝ) c c (1 / 2) (1 / 2) n) =
          Complex.cos (((n : ℝ) * π : ℂ) * y)) := by
    intro c
    obtain ⟨N₁, hloc⟩ := eigenvalSeq_eq_of_charFun_eq_zero hq (c : WithTop ℝ) (c : WithTop ℝ)
      (Or.inl WithTop.coe_ne_top) c c hξ hξ
    refine ⟨max 1 N₁, fun n hn hmod ↦ ?_⟩
    have hn1 : 1 ≤ n := (le_max_left _ _).trans hn
    have hnN₁ : N₁ ≤ n := (le_max_right _ _).trans hn
    let k : ℝ := (n : ℝ) * π
    have hk_pos : 0 < k := mul_pos (Nat.cast_pos.2 hn1) Real.pi_pos
    have hk_ne : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hk_pos.ne'
    obtain ⟨m, hm⟩ := Nat.dvd_of_mod_eq_zero hmod
    have hsin1 : Complex.sin ((k : ℂ) * (1 : ℝ)) = 0 := by
      rw [Complex.ofReal_one, mul_one, ← Complex.ofReal_sin,
        show k = (n : ℝ) * π from rfl, Real.sin_nat_mul_pi, Complex.ofReal_zero]
    have hcos1 : Complex.cos ((k : ℂ) * (1 : ℝ)) = 1 := by
      have hm_even : Even n := ⟨4 * m, by omega⟩
      rw [Complex.ofReal_one, mul_one, ← Complex.ofReal_cos,
        show k = (n : ℝ) * π from rfl, Real.cos_nat_mul_pi, hm_even.neg_one_pow, Complex.ofReal_one]
    have hsin_half : Complex.sin ((k : ℂ) * (1 / 2 : ℝ)) = 0 := by
      have hmul : k * (1 / 2 : ℝ) = ((4 * m : ℕ) : ℝ) * π := by
        dsimp only [k]; rw [hm]; push_cast; ring
      rw [← Complex.ofReal_mul, hmul, ← Complex.ofReal_sin, Real.sin_nat_mul_pi,
        Complex.ofReal_zero]
    have hcos_half : Complex.cos ((k : ℂ) * (1 / 2 : ℝ)) = 1 := by
      have hmul : k * (1 / 2 : ℝ) = ((4 * m : ℕ) : ℝ) * π := by
        dsimp only [k]; rw [hm]; push_cast; ring
      have h4m_even : Even (4 * m) := ⟨2 * m, by omega⟩
      rw [← Complex.ofReal_mul, hmul, ← Complex.ofReal_cos, Real.cos_nat_mul_pi,
        h4m_even.neg_one_pow, Complex.ofReal_one]
    have hΔ0 : charFun (0 : ℝ → ℝ) (c : WithTop ℝ) (c : WithTop ℝ) c c (1 / 2) (1 / 2)
        ((k : ℂ) ^ 2) = 0 := by
      simp only [charFun_coe_coe, ODE.sturmCos_zero_pot, ODE.sturmSin_zero_pot _ hk_ne,
        ODE.sturmCosDeriv_zero_pot, ODE.sturmSinDeriv_zero_pot, hsin1, hcos1, hsin_half,
        hcos_half]
      ring
    have hlam : eigenvalSeq (0 : ℝ → ℝ) (c : WithTop ℝ) (c : WithTop ℝ) c c (1 / 2) (1 / 2) n =
        ((k : ℝ) : ℂ) ^ 2 := by
      refine hloc n hnN₁ k ?_ hΔ0
      simp [k]
    refine ⟨hlam, fun y ↦ ?_⟩
    rw [hlam]
    simp only [eigenfn_coe, ODE.sturmCos_zero_pot, ODE.sturmSin_zero_pot _ hk_ne,
      hsin_half, hcos_half]
    simp [k]
  obtain ⟨N₁, hN₁⟩ := hparam 1
  obtain ⟨N₂, hN₂⟩ := hparam 2
  have hzero_iff : ∃ N₀ : ℕ, ∀ n ≥ N₀, n % 8 = 0 → ∀ y ∈ Ioo (0 : ℝ) 1,
      eigenfn (0 : ℝ → ℝ) ((1 : ℝ) : WithTop ℝ) 1 (1 / 2) y
          (eigenvalSeq (0 : ℝ → ℝ) ((1 : ℝ) : WithTop ℝ) ((1 : ℝ) : WithTop ℝ)
            1 1 (1 / 2) (1 / 2) n) = 0 ↔
        eigenfn (0 : ℝ → ℝ) ((2 : ℝ) : WithTop ℝ) 2 (1 / 2) y
          (eigenvalSeq (0 : ℝ → ℝ) ((2 : ℝ) : WithTop ℝ) ((2 : ℝ) : WithTop ℝ)
            2 2 (1 / 2) (1 / 2) n) = 0 := by
    refine ⟨max N₁ N₂, fun n hn hmod y _ ↦ ?_⟩
    rw [(hN₁ n ((le_max_left _ _).trans hn) hmod).2 y,
      (hN₂ n ((le_max_right _ _).trans hn) hmod).2 y]
  obtain ⟨S, h1, h2, h3, h4, h5, h6⟩ := dense_mod_zero_counterexample_bundle hq hq
    (Or.inl WithTop.coe_ne_top) (Or.inl WithTop.coe_ne_top) 1 1 2 2 hξ hξ hξ hξ
    (by norm_num : 0 < 8) hzero_iff
  exact ⟨S, h1, h2, h3, h4, h5, h6, by norm_num⟩

/-- **Erratum (`main.tex:784`, Case (ii))**: an arbitrary dense subset `X₀ ⊂ X` does not uniquely
determine `(H, γ₁)` in Case (ii): `L₁ = (0, ∞, 1, 1, 2, 1/2, 1/3)` and
`L₂ = (0, ∞, 2, 1, 4, 1/2, 1/3)` share literally identical dense nodal subsets in `[0, 1]` along
`n ≡ 0 [MOD 6]`. -/
theorem erratum_theorem2_dense_mod_zero :
    ∃ S : ∀ n : ℕ, Set (Fin n),
      IsDenseNodalMod S (0 : ℝ → ℝ) ⊤ ((1 : ℝ) : WithTop ℝ) 1 2 (1 / 2) (1 / 3) 6 0 ∧
      IsDenseNodalMod S (0 : ℝ → ℝ) ⊤ ((2 : ℝ) : WithTop ℝ) 1 4 (1 / 2) (1 / 3) 6 0 ∧
      (∀ n, ∀ j ∈ S n,
        nodalZeroSeq (0 : ℝ → ℝ) ⊤ ((1 : ℝ) : WithTop ℝ) 1 2 (1 / 2) (1 / 3) n j =
        nodalZeroSeq (0 : ℝ → ℝ) ⊤ ((2 : ℝ) : WithTop ℝ) 1 4 (1 / 2) (1 / 3) n j) ∧
      (∀ n, ∀ j ∈ S n,
        nodalZeroSeq (0 : ℝ → ℝ) ⊤ ((1 : ℝ) : WithTop ℝ) 1 2 (1 / 2) (1 / 3) n j ∈
          Ioo (0 : ℝ) 1 ∧
        eigenfn (0 : ℝ → ℝ) ⊤ 1 (1 / 2)
          (nodalZeroSeq (0 : ℝ → ℝ) ⊤ ((1 : ℝ) : WithTop ℝ) 1 2 (1 / 2) (1 / 3) n j)
          (eigenvalSeq (0 : ℝ → ℝ) ⊤ ((1 : ℝ) : WithTop ℝ) 1 2 (1 / 2) (1 / 3) n) = 0) ∧
      {x : ℝ | ∃ n, ∃ j ∈ S n,
        nodalZeroSeq (0 : ℝ → ℝ) ⊤ ((1 : ℝ) : WithTop ℝ) 1 2 (1 / 2) (1 / 3) n j = x} =
      {x : ℝ | ∃ n, ∃ j ∈ S n,
        nodalZeroSeq (0 : ℝ → ℝ) ⊤ ((2 : ℝ) : WithTop ℝ) 1 4 (1 / 2) (1 / 3) n j = x} ∧
      Icc (0 : ℝ) 1 ⊆ closure {x : ℝ | ∃ n, ∃ j ∈ S n,
        nodalZeroSeq (0 : ℝ → ℝ) ⊤ ((1 : ℝ) : WithTop ℝ) 1 2 (1 / 2) (1 / 3) n j = x} ∧
      ((1 : ℝ), (2 : ℝ)) ≠ (2, 4) := by
  have hq : ContDiffOn ℝ 1 (0 : ℝ → ℝ) (Icc 0 1) := contDiffOn_const
  have hξ₀ : (1 / 2 : ℝ) ∈ Icc 0 1 := ⟨by norm_num, by norm_num⟩
  have hξ₁ : (1 / 3 : ℝ) ∈ Icc 0 1 := ⟨by norm_num, by norm_num⟩
  have hparam : ∀ H : ℝ, ∃ N₀ : ℕ, ∀ n ≥ N₀, n % 6 = 0 →
      eigenvalSeq (0 : ℝ → ℝ) ⊤ (H : WithTop ℝ) 1 (2 * H) (1 / 2) (1 / 3) n =
        ((((n : ℝ) + 1 / 2) * π : ℝ) : ℂ) ^ 2 := by
    intro H
    obtain ⟨N₁, hloc⟩ := eigenvalSeq_eq_of_charFun_eq_zero hq ⊤ (H : WithTop ℝ)
      (Or.inr WithTop.coe_ne_top) 1 (2 * H) hξ₀ hξ₁
    refine ⟨N₁, fun n hn hmod ↦ ?_⟩
    let k : ℝ := ((n : ℝ) + 1 / 2) * π
    have hk_pos : 0 < k := by positivity
    have hk_ne : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hk_pos.ne'
    obtain ⟨m, hm⟩ := Nat.dvd_of_mod_eq_zero hmod
    have hm_even : Even n := ⟨3 * m, by omega⟩
    have hcos1 : Complex.cos ((k : ℂ) * (1 : ℝ)) = 0 := by
      rw [Complex.ofReal_one, mul_one, ← Complex.ofReal_cos,
        show k = (π / 2) + (n : ℝ) * π by dsimp only [k]; ring,
        Real.cos_add_nat_mul_pi, Real.cos_pi_div_two, mul_zero, Complex.ofReal_zero]
    have hsin1 : Complex.sin ((k : ℂ) * (1 : ℝ)) = 1 := by
      rw [Complex.ofReal_one, mul_one, ← Complex.ofReal_sin,
        show k = (π / 2) + (n : ℝ) * π by dsimp only [k]; ring,
        Real.sin_add_nat_mul_pi, Real.sin_pi_div_two, hm_even.neg_one_pow, one_mul,
        Complex.ofReal_one]
    have hsin_third : Complex.sin ((k : ℂ) * (1 / 3 : ℝ)) = 1 / 2 := by
      have hmul : k * (1 / 3 : ℝ) = π / 6 + ((2 * m : ℕ) : ℝ) * π := by
        dsimp only [k]; rw [hm]; push_cast; ring
      have h2m_even : Even (2 * m) := ⟨m, by omega⟩
      rw [← Complex.ofReal_mul, hmul, ← Complex.ofReal_sin, Real.sin_add_nat_mul_pi,
        Real.sin_pi_div_six, h2m_even.neg_one_pow, one_mul]
      push_cast; ring
    have hΔ0 : charFun (0 : ℝ → ℝ) ⊤ (H : WithTop ℝ) 1 (2 * H) (1 / 2) (1 / 3)
        ((k : ℂ) ^ 2) = 0 := by
      simp only [charFun_top_coe, ODE.sturmSinDeriv_zero_pot, ODE.sturmSin_zero_pot _ hk_ne,
        hcos1, hsin1, hsin_third]
      push_cast; ring
    refine hloc n hn k ?_ hΔ0
    simp [k]
  obtain ⟨N₁, hN₁⟩ := hparam 1
  obtain ⟨N₂, hN₂⟩ := hparam 2
  have hzero_iff : ∃ N₀ : ℕ, ∀ n ≥ N₀, n % 6 = 0 → ∀ y ∈ Ioo (0 : ℝ) 1,
      eigenfn (0 : ℝ → ℝ) ⊤ 1 (1 / 2) y
          (eigenvalSeq (0 : ℝ → ℝ) ⊤ ((1 : ℝ) : WithTop ℝ) 1 2 (1 / 2) (1 / 3) n) = 0 ↔
        eigenfn (0 : ℝ → ℝ) ⊤ 1 (1 / 2) y
          (eigenvalSeq (0 : ℝ → ℝ) ⊤ ((2 : ℝ) : WithTop ℝ) 1 4 (1 / 2) (1 / 3) n) = 0 := by
    refine ⟨max N₁ N₂, fun n hn hmod y _ ↦ ?_⟩
    have h1 := hN₁ n ((le_max_left _ _).trans hn) hmod
    have h2 := hN₂ n ((le_max_right _ _).trans hn) hmod
    rw [show (2 * (1 : ℝ)) = 2 by norm_num] at h1
    rw [show (2 * (2 : ℝ)) = 4 by norm_num] at h2
    rw [h1, h2]
  obtain ⟨S, h1, h2, h3, h4, h5, h6⟩ := dense_mod_zero_counterexample_bundle hq hq
    (Or.inr WithTop.coe_ne_top) (Or.inr WithTop.coe_ne_top) 1 2 1 4 hξ₀ hξ₁ hξ₀ hξ₁
    (by norm_num : 0 < 6) hzero_iff
  exact ⟨S, h1, h2, h3, h4, h5, h6, by norm_num⟩

/-- **Erratum (`main.tex:865`, Case (iii))**: an arbitrary dense subset `X₀ ⊂ X` does not
uniquely determine `(h, γ₀)` in Case (iii): `L₁ = (0, 1, ∞, 2, 1, 2/3, 1/2)` and
`L₂ = (0, 2, ∞, 4, 1, 2/3, 1/2)` share literally identical dense nodal subsets in `[0, 1]` along
`n ≡ 0 [MOD 6]`. -/
theorem erratum_theorem3_dense_mod_zero :
    ∃ S : ∀ n : ℕ, Set (Fin n),
      IsDenseNodalMod S (0 : ℝ → ℝ) ((1 : ℝ) : WithTop ℝ) ⊤ 2 1 (2 / 3) (1 / 2) 6 0 ∧
      IsDenseNodalMod S (0 : ℝ → ℝ) ((2 : ℝ) : WithTop ℝ) ⊤ 4 1 (2 / 3) (1 / 2) 6 0 ∧
      (∀ n, ∀ j ∈ S n,
        nodalZeroSeq (0 : ℝ → ℝ) ((1 : ℝ) : WithTop ℝ) ⊤ 2 1 (2 / 3) (1 / 2) n j =
        nodalZeroSeq (0 : ℝ → ℝ) ((2 : ℝ) : WithTop ℝ) ⊤ 4 1 (2 / 3) (1 / 2) n j) ∧
      (∀ n, ∀ j ∈ S n,
        nodalZeroSeq (0 : ℝ → ℝ) ((1 : ℝ) : WithTop ℝ) ⊤ 2 1 (2 / 3) (1 / 2) n j ∈
          Ioo (0 : ℝ) 1 ∧
        eigenfn (0 : ℝ → ℝ) ((1 : ℝ) : WithTop ℝ) 2 (2 / 3)
          (nodalZeroSeq (0 : ℝ → ℝ) ((1 : ℝ) : WithTop ℝ) ⊤ 2 1 (2 / 3) (1 / 2) n j)
          (eigenvalSeq (0 : ℝ → ℝ) ((1 : ℝ) : WithTop ℝ) ⊤ 2 1 (2 / 3) (1 / 2) n) = 0) ∧
      {x : ℝ | ∃ n, ∃ j ∈ S n,
        nodalZeroSeq (0 : ℝ → ℝ) ((1 : ℝ) : WithTop ℝ) ⊤ 2 1 (2 / 3) (1 / 2) n j = x} =
      {x : ℝ | ∃ n, ∃ j ∈ S n,
        nodalZeroSeq (0 : ℝ → ℝ) ((2 : ℝ) : WithTop ℝ) ⊤ 4 1 (2 / 3) (1 / 2) n j = x} ∧
      Icc (0 : ℝ) 1 ⊆ closure {x : ℝ | ∃ n, ∃ j ∈ S n,
        nodalZeroSeq (0 : ℝ → ℝ) ((1 : ℝ) : WithTop ℝ) ⊤ 2 1 (2 / 3) (1 / 2) n j = x} ∧
      ((1 : ℝ), (2 : ℝ)) ≠ (2, 4) := by
  have hq : ContDiffOn ℝ 1 (0 : ℝ → ℝ) (Icc 0 1) := contDiffOn_const
  have hξ₀ : (2 / 3 : ℝ) ∈ Icc 0 1 := ⟨by norm_num, by norm_num⟩
  have hξ₁ : (1 / 2 : ℝ) ∈ Icc 0 1 := ⟨by norm_num, by norm_num⟩
  have hparam : ∀ h₀ : ℝ, |h₀| ≤ 2 → ∃ N₀ : ℕ, ∀ n ≥ N₀, n % 6 = 0 →
      (eigenvalSeq (0 : ℝ → ℝ) (h₀ : WithTop ℝ) ⊤ (2 * h₀) 1 (2 / 3) (1 / 2) n =
          ((((n : ℝ) + 1 / 2) * π : ℝ) : ℂ) ^ 2 ∧
        ∀ y : ℝ, eigenfn (0 : ℝ → ℝ) (h₀ : WithTop ℝ) (2 * h₀) (2 / 3) y
          (eigenvalSeq (0 : ℝ → ℝ) (h₀ : WithTop ℝ) ⊤ (2 * h₀) 1 (2 / 3) (1 / 2) n) = 0 ↔
          Complex.cos (((((n : ℝ) + 1 / 2) * π : ℝ) : ℂ) * y) = 0) := by
    intro h₀ hh₀
    obtain ⟨N₁, hloc⟩ := eigenvalSeq_eq_of_charFun_eq_zero hq (h₀ : WithTop ℝ) ⊤
      (Or.inl WithTop.coe_ne_top) (2 * h₀) 1 hξ₀ hξ₁
    refine ⟨max 2 N₁, fun n hn hmod ↦ ?_⟩
    have hn2 : 2 ≤ n := (le_max_left _ _).trans hn
    have hnN₁ : N₁ ≤ n := (le_max_right _ _).trans hn
    let k : ℝ := ((n : ℝ) + 1 / 2) * π
    have hk_pos : 0 < k := by positivity
    have hk_ne : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hk_pos.ne'
    have hcos1 : Complex.cos ((k : ℂ) * (1 : ℝ)) = 0 := by
      rw [Complex.ofReal_one, mul_one, ← Complex.ofReal_cos,
        show k = (π / 2) + (n : ℝ) * π by dsimp only [k]; ring,
        Real.cos_add_nat_mul_pi, Real.cos_pi_div_two, mul_zero, Complex.ofReal_zero]
    have hcos_two_thirds : Complex.cos ((k : ℂ) * (2 / 3 : ℝ)) = 1 / 2 := by
      obtain ⟨m, hm⟩ := Nat.dvd_of_mod_eq_zero hmod
      have hmul : k * (2 / 3 : ℝ) = π / 3 + ((4 * m : ℕ) : ℝ) * π := by
        dsimp only [k]; rw [hm]; push_cast; ring
      have h4m_even : Even (4 * m) := ⟨2 * m, by omega⟩
      rw [← Complex.ofReal_mul, hmul, ← Complex.ofReal_cos, Real.cos_add_nat_mul_pi,
        Real.cos_pi_div_three, h4m_even.neg_one_pow, one_mul]
      push_cast; ring
    have hΔ0 : charFun (0 : ℝ → ℝ) (h₀ : WithTop ℝ) ⊤ (2 * h₀) 1 (2 / 3) (1 / 2)
        ((k : ℂ) ^ 2) = 0 := by
      simp only [charFun_coe_top, ODE.sturmCos_zero_pot, ODE.sturmSin_zero_pot _ hk_ne,
        hcos1, hcos_two_thirds]
      push_cast; ring
    have hlam : eigenvalSeq (0 : ℝ → ℝ) (h₀ : WithTop ℝ) ⊤ (2 * h₀) 1 (2 / 3) (1 / 2) n =
        ((k : ℝ) : ℂ) ^ 2 := by
      refine hloc n hnN₁ k ?_ hΔ0
      simp [k]
    refine ⟨hlam, fun y ↦ ?_⟩
    rw [hlam]
    simp only [eigenfn_coe, ODE.sturmCos_zero_pot, ODE.sturmSin_zero_pot _ hk_ne, hcos_two_thirds]
    have hkill : ((h₀ : ℂ) - ((2 * h₀ : ℝ) : ℂ) * (1 / 2)) = 0 := by push_cast; ring
    rw [hkill, zero_mul, sub_zero]
    have hfac_ne : (1 - ((2 * h₀ : ℝ) : ℂ) * (Complex.sin ((k : ℂ) * (2 / 3 : ℝ)) / (k : ℂ))) ≠
        0 := by
      have hreal : ((1 - 2 * h₀ * Real.sin (k * (2 / 3 : ℝ)) / k : ℝ) : ℂ) =
          1 - ((2 * h₀ : ℝ) : ℂ) * (Complex.sin ((k : ℂ) * (2 / 3 : ℝ)) / (k : ℂ)) := by
        push_cast; simp [mul_div_assoc]
      rw [← hreal, Complex.ofReal_ne_zero]
      have hk_gt4 : 4 < k := by
        have hn2_r : (2 : ℝ) ≤ n := by exact_mod_cast hn2
        dsimp only [k]; nlinarith [Real.pi_gt_three]
      have hbd : |2 * h₀ * Real.sin (k * (2 / 3 : ℝ)) / k| < 1 := by
        rw [abs_div, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_of_pos hk_pos,
          div_lt_one hk_pos]
        calc 2 * |h₀| * |Real.sin (k * (2 / 3 : ℝ))| ≤ 2 * 2 * 1 := by
              gcongr; exact Real.abs_sin_le_one _
          _ = 4 := by norm_num
          _ < k := hk_gt4
      linarith [(abs_lt.1 hbd).2]
    rw [mul_eq_zero, or_iff_right hfac_ne]
  obtain ⟨N₁, hN₁⟩ := hparam 1 (by norm_num)
  obtain ⟨N₂, hN₂⟩ := hparam 2 (by norm_num)
  have hzero_iff : ∃ N₀ : ℕ, ∀ n ≥ N₀, n % 6 = 0 → ∀ y ∈ Ioo (0 : ℝ) 1,
      eigenfn (0 : ℝ → ℝ) ((1 : ℝ) : WithTop ℝ) 2 (2 / 3) y
          (eigenvalSeq (0 : ℝ → ℝ) ((1 : ℝ) : WithTop ℝ) ⊤ 2 1 (2 / 3) (1 / 2) n) = 0 ↔
        eigenfn (0 : ℝ → ℝ) ((2 : ℝ) : WithTop ℝ) 4 (2 / 3) y
          (eigenvalSeq (0 : ℝ → ℝ) ((2 : ℝ) : WithTop ℝ) ⊤ 4 1 (2 / 3) (1 / 2) n) = 0 := by
    refine ⟨max N₁ N₂, fun n hn hmod y _ ↦ ?_⟩
    have h1 := (hN₁ n ((le_max_left _ _).trans hn) hmod).2 y
    have h2 := (hN₂ n ((le_max_right _ _).trans hn) hmod).2 y
    rw [show (2 * (1 : ℝ)) = 2 by norm_num] at h1
    rw [show (2 * (2 : ℝ)) = 4 by norm_num] at h2
    rw [h1, h2]
  obtain ⟨S, h1, h2, h3, h4, h5, h6⟩ := dense_mod_zero_counterexample_bundle hq hq
    (Or.inl WithTop.coe_ne_top) (Or.inl WithTop.coe_ne_top) 2 1 4 1 hξ₀ hξ₁ hξ₀ hξ₁
    (by norm_num : 0 < 6) hzero_iff
  exact ⟨S, h1, h2, h3, h4, h5, h6, by norm_num⟩

end UniquenessCounterexamples

/-! ### Step 2 and Step 3 Eq. (16) Algebraic Reductions (`main.tex:643, 680`) -/

section Eq16AlgebraicCounterexamples

/-- **Erratum (`main.tex:643`)**: at `ξ₀ = 1/2`, along all odd indices `n`, `cos(n π ξ₀) = 0`,
so the Step 2 trigonometric equation `(h' - h) cos²(n π ξ₀) + (γ₀ - γ₀') cos(n π ξ₀) = 0` holds
identically for arbitrary `h, h', γ₀, γ₀'`. -/
theorem erratum_step2_cos_sq_vanishes (h h' γ₀ γ₀' : ℝ) {n : ℕ} (hn : Odd n) :
    (h' - h) * Real.cos ((n : ℝ) * π * (1 / 2)) ^ 2 +
      (γ₀ - γ₀') * Real.cos ((n : ℝ) * π * (1 / 2)) = 0 := by
  obtain ⟨m, rfl⟩ := hn
  have hid : ((2 * m + 1 : ℕ) : ℝ) * π * (1 / 2) = π / 2 + (m : ℝ) * π := by
    push_cast; ring
  rw [hid, Real.cos_add_nat_mul_pi, Real.cos_pi_div_two, mul_zero]
  ring

/-- **Erratum (`main.tex:680`)**: at `ξ₀ = 1/2, ξ₁ = 1/2`, the Step 3 Equation (16) reduction for
`(h, H, γ₀, γ₁) = (1, 2, 3, 1)` and `(h, H', γ₀, γ₁') = (1, 3, 3, 2)` (which also satisfy the
Step 1 relation `γ₁ - H = -1 = γ₁' - H'`) vanishes identically for every `n : ℕ`, showing that
`main.tex:680` alone cannot separate `(H, γ₁)` from `(H', γ₁')`. -/
theorem erratum_step3_vanishes_identically (n : ℕ) :
    let h : ℝ := 1
    let H : ℝ := 2
    let H' : ℝ := 3
    let γ₀ : ℝ := 3
    let γ₁ : ℝ := 1
    let γ₁' : ℝ := 2
    let ξ₀ : ℝ := 1 / 2
    let ξ₁ : ℝ := 1 / 2
    Real.sin ((n : ℝ) * π * ξ₁) *
      ((-1 : ℝ) ^ n * ((H - h) / γ₁ - (H' - h) / γ₁') +
        γ₀ * (1 / γ₁ - 1 / γ₁') * Real.cos ((n : ℝ) * π * (1 - ξ₀))) = 0 := by
  dsimp only
  have hfirst : ((2 : ℝ) - 1) / 1 - ((3 : ℝ) - 1) / 2 = 0 := by norm_num
  rw [hfirst, mul_zero, zero_add]
  rcases Nat.even_or_odd n with ⟨m, hm⟩ | ⟨m, hm⟩
  · have hsin : Real.sin ((n : ℝ) * π * (1 / 2)) = 0 := by
      rw [hm]
      have hid : ((m + m : ℕ) : ℝ) * π * (1 / 2) = (m : ℝ) * π := by push_cast; ring
      rw [hid, Real.sin_nat_mul_pi]
    rw [hsin, zero_mul]
  · have hcos : Real.cos ((n : ℝ) * π * (1 - 1 / 2)) = 0 := by
      rw [hm]
      have hid : ((2 * m + 1 : ℕ) : ℝ) * π * (1 - 1 / 2) = π / 2 + (m : ℝ) * π := by
        push_cast; ring
      rw [hid, Real.cos_add_nat_mul_pi, Real.cos_pi_div_two, mul_zero]
    rw [hcos, mul_zero, mul_zero]

end Eq16AlgebraicCounterexamples

end Papers.arxiv_2202_03336
