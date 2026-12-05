module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Natalia Kopteva, Martin Stynes, "A
   Posteriori Error Analysis for Variable-Coefficient Multiterm Time-Fractional Subdiffusion
   Equations", arXiv:2202.13357, https://arxiv.org/abs/2202.13357, DOI:
   https://doi.org/10.1007/s10915-022-01936-2. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.MultinomialMittagLeffler.Basic
public import Papers.arxiv_2202_13357.Defs

import PaperLib.Analysis.SpecialFunctions.MultinomialMittagLeffler.Resolvent
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Appendix A: Sign-Change Lemma, Multinomial Mittag-Leffler Positivity, and Homogeneous IVP

Formalizes Appendix A (`\S\ref{sec:app}`) of Kopteva and Stynes (`arXiv:2202.13357`, DOI
`10.1007/s10915-022-01936-2`):

1. **Unique positive root of sign-switching fractional power sums**: for $0 = \gamma_0 < \gamma_1
   < \dots < \gamma_n$ and coefficients $k_j > 0$ ($0 \le j \le m$) and $k_j < 0$ ($m < j \le n$)
   with $m < n$, the sum $S(s) = \sum_{j=0}^n k_j s^{\gamma_j}$ satisfies $S'(t) < \gamma_{m+1}
   t^{-1} S(t)$ on $(0, \infty)$ and admits a unique positive root $s_0 \in (0, \infty)$, with
   $S(s) > 0$ on $[0, s_0)$ and $S(s) < 0$ on $(s_0, \infty)$.
2. **Strict positivity of the multinomial Mittag-Leffler function for $\beta > 1$**: for all
   $\beta > 1$, $0 < \alpha_\ell < \dots < \alpha_1 \le 1$, $q_i \ge 0$, $\lambda \ge 0$, and
   $t > 0$, $E_{\mu, \beta}(-\lambda t^{\alpha_1}, -q_\ell t^{\alpha_1 - \alpha_\ell}, \dots,
   -q_2 t^{\alpha_1 - \alpha_2}) > 0$.
3. **Homogeneous constant-coefficient multi-term fractional initial-value problem**: explicit
   solution $y = \mathrm{homogIVPSoln}\,\alpha\,q\,\lambda$ in `TimeContLipOn T (α 0)` satisfying
   $y(0) = 1$, $D_t^{\bar\alpha} y(t) + \lambda y(t) = 0$ on $(0, T]$, and $y(t) \ge 0$ on
   $[0, T]$.

## Main declarations

- `Papers.«arxiv-2202.13357».signSwitchSum`,
  `Papers.«arxiv-2202.13357».deriv_signSwitchSum_lt_mul`,
  `Papers.«arxiv-2202.13357».deriv_signSwitchSum_neg_of_nonpos`,
  `Papers.«arxiv-2202.13357».lem_S_existsUnique_root`,
  `Papers.«arxiv-2202.13357».lem_S_unique_root`
- `Papers.«arxiv-2202.13357».multinomialMittagLeffler_neg_rpow_pos_of_one_lt`,
  `Papers.«arxiv-2202.13357».lem_beta_gt_one`,
  `Papers.«arxiv-2202.13357».lem_beta_gt_one_rev`
- `Papers.«arxiv-2202.13357».homogIVPSoln`,
  `Papers.«arxiv-2202.13357».homogIVPSoln_timeContLipOn`,
  `Papers.«arxiv-2202.13357».homogIVPSoln_ode`,
  `Papers.«arxiv-2202.13357».homogIVPSoln_nonneg`,
  `Papers.«arxiv-2202.13357».lem_IVPhomog`,
  `Papers.«arxiv-2202.13357».lem_IVPhomog_of_pos_lead`

## Source correspondence

* `MultitermL1_apostR3.tex` (`arXiv:2202.13357v2`, Appendix A):
  Lemma A.1 (`signSwitchSum`, `lem_S_existsUnique_root`, `lem_S_unique_root`),
  Eq. (A.1) (`deriv_signSwitchSum_lt_mul`, `deriv_signSwitchSum_neg_of_nonpos`),
  Lemma A.2 (`multinomialMittagLeffler_neg_rpow_pos_of_one_lt`, `lem_beta_gt_one`,
  `lem_beta_gt_one_rev`), and Lemma A.3 / Eq. (A.6) (`homogIVPSoln`,
  `homogIVPSoln_timeContLipOn`, `homogIVPSoln_ode`, `homogIVPSoln_nonneg`, `lem_IVPhomog`,
  `lem_IVPhomog_of_pos_lead`).
* In the contour-integral proof of Lemma A.2 (`MultitermL1_apostR3.tex`), shrinking the Hankel
  contour to radius zero writes $\alpha_1 \pi < \pi$ even though standing assumption `(1.2)`
  permits $\alpha_1 \le 1$, and writes $s^2 + \xi^2$ in place of
  $\lvert s + \xi \rvert^2 = (s + \xi)(s + \bar\xi)$. The statement itself holds unconditionally
  for all $0 < \alpha_1 \le 1$ and all $\beta > 1$; we prove it via Riemann–Liouville fractional
  integration of the nonnegative order-$1$ multinomial Mittag-Leffler kernel.
-/

public section

namespace Papers.arxiv_2202_13357

open Filter MeasureTheory Set
open scoped NNReal Topology

/-! ### Sign-Switching Fractional Power Sum -/

section SignSwitchSum

/-- Sign-switching fractional power sum $S(s) = \sum_{j=0}^n k_j s^{\gamma_j}$. -/
noncomputable def signSwitchSum {n : ℕ} (γ k : Fin (n + 1) → ℝ) (s : ℝ) : ℝ :=
  ∑ j : Fin (n + 1), k j * s ^ (γ j)

/-- Definitional unfolding of `signSwitchSum`. -/
lemma signSwitchSum_def {n : ℕ} (γ k : Fin (n + 1) → ℝ) :
    signSwitchSum γ k = fun s ↦ ∑ j : Fin (n + 1), k j * s ^ (γ j) := by
  unfold signSwitchSum; rfl

/-- Pointwise evaluation of `signSwitchSum`. -/
@[simp, grind =] theorem signSwitchSum_apply {n : ℕ} (γ k : Fin (n + 1) → ℝ) (s : ℝ) :
    signSwitchSum γ k s = ∑ j : Fin (n + 1), k j * s ^ (γ j) := by
  unfold signSwitchSum; rfl

/-- Evaluation at the origin: when $\gamma_0 = 0$ and $\gamma$ is strictly increasing,
$S(0) = k_0$. -/
theorem signSwitchSum_zero {n : ℕ} {γ : Fin (n + 1) → ℝ} (hγ_mono : StrictMono γ)
    (hγ0 : γ 0 = 0) (k : Fin (n + 1) → ℝ) : signSwitchSum γ k 0 = k 0 := by
  rw [signSwitchSum_apply, Fin.sum_univ_succ, hγ0, Real.rpow_zero, mul_one]
  have hrest : ∑ i : Fin n, k i.succ * (0 : ℝ) ^ γ i.succ = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by
      rw [Real.zero_rpow (hγ0 ▸ hγ_mono (Fin.succ_pos i)).ne', mul_zero]
  rw [hrest, add_zero]

/-- Continuity of `signSwitchSum γ k` on $\mathbb{R}$ when $\gamma_0 = 0$ and $\gamma$ is
strictly increasing. -/
theorem continuous_signSwitchSum {n : ℕ} {γ : Fin (n + 1) → ℝ} (hγ_mono : StrictMono γ)
    (hγ0 : γ 0 = 0) (k : Fin (n + 1) → ℝ) : Continuous (signSwitchSum γ k) := by
  rw [signSwitchSum_def]
  exact continuous_finsetSum _ fun j _ ↦
    continuous_const.mul (Real.continuous_rpow_const (hγ0 ▸ hγ_mono.monotone (Fin.zero_le j)))

/-- Pointwise derivative of `signSwitchSum γ k` on $(0, \infty)$. -/
theorem hasDerivAt_signSwitchSum {n : ℕ} (γ k : Fin (n + 1) → ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (signSwitchSum γ k) (∑ j : Fin (n + 1), k j * (γ j * t ^ (γ j - 1))) t := by
  rw [signSwitchSum_def]
  exact HasDerivAt.fun_sum fun j _ ↦
    ((Real.hasDerivAt_rpow_const (p := γ j) (Or.inl ht.ne')).congr_deriv
      (by ring)).const_mul (k j)

/-- Differential inequality $S'(t) < \gamma_{m+1} t^{-1} S(t)$ for $t > 0$ when $0 = \gamma_0 <
\gamma_1 < \dots < \gamma_n$, $k_j > 0$ for $j \le m$, and $k_j < 0$ for $j > m$. -/
theorem deriv_signSwitchSum_lt_mul {m n : ℕ} (hmn : m < n) {γ : Fin (n + 1) → ℝ}
    (hγ_mono : StrictMono γ) (hγ0 : γ 0 = 0) {k : Fin (n + 1) → ℝ}
    (hk_pos : ∀ j : Fin (n + 1), j.1 ≤ m → 0 < k j)
    (hk_neg : ∀ j : Fin (n + 1), m < j.1 → k j < 0) {t : ℝ} (ht : 0 < t) :
    deriv (signSwitchSum γ k) t <
      γ ⟨m + 1, Nat.succ_lt_succ hmn⟩ * t⁻¹ * signSwitchSum γ k t := by
  let j₁ : Fin (n + 1) := ⟨m + 1, Nat.succ_lt_succ hmn⟩
  have hj₁_pos : 0 < γ j₁ := hγ0 ▸ hγ_mono (show (0 : Fin (n + 1)) < j₁ from Nat.succ_pos m)
  rw [(hasDerivAt_signSwitchSum γ k ht).deriv, signSwitchSum_apply, Fin.sum_univ_succ,
    Fin.sum_univ_succ, mul_add]
  have h0_lhs : k 0 * (γ 0 * t ^ (γ 0 - 1)) = 0 := by rw [hγ0, zero_mul, mul_zero]
  have h0_rhs : 0 < γ j₁ * t⁻¹ * (k 0 * t ^ γ 0) := by
    rw [hγ0, Real.rpow_zero, mul_one]
    exact mul_pos (mul_pos hj₁_pos (inv_pos.mpr ht)) (hk_pos 0 (Nat.zero_le m))
  have hsum_le : ∑ i : Fin n, k i.succ * (γ i.succ * t ^ (γ i.succ - 1)) ≤
      γ j₁ * t⁻¹ * ∑ i : Fin n, k i.succ * t ^ γ i.succ := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i _ ↦ ?_
    have hpow : t ^ (γ i.succ - 1) = t⁻¹ * t ^ γ i.succ := by
      rw [sub_eq_add_neg, Real.rpow_add ht, Real.rpow_neg_one, mul_comm]
    have ht_pos : 0 < t⁻¹ * t ^ γ i.succ := mul_pos (inv_pos.mpr ht) (Real.rpow_pos_of_pos ht _)
    have hkγ : k i.succ * γ i.succ ≤ k i.succ * γ j₁ := by
      rcases le_or_gt i.succ.1 m with hle | hgt
      · exact mul_le_mul_of_nonneg_left
          (hγ_mono.monotone (Fin.le_def.mpr (Nat.le_succ_of_le hle))) (hk_pos i.succ hle).le
      · exact mul_le_mul_of_nonpos_left
          (hγ_mono.monotone (Fin.le_def.mpr hgt)) (hk_neg i.succ hgt).le
    calc k i.succ * (γ i.succ * t ^ (γ i.succ - 1))
        = (k i.succ * γ i.succ) * (t⁻¹ * t ^ γ i.succ) := by rw [hpow]; ring
      _ ≤ (k i.succ * γ j₁) * (t⁻¹ * t ^ γ i.succ) := mul_le_mul_of_nonneg_right hkγ ht_pos.le
      _ = γ j₁ * t⁻¹ * (k i.succ * t ^ γ i.succ) := by ring
  linarith

/-- Whenever $t > 0$ and $S(t) \le 0$, the derivative satisfies $S'(t) < 0$. -/
theorem deriv_signSwitchSum_neg_of_nonpos {m n : ℕ} (hmn : m < n) {γ : Fin (n + 1) → ℝ}
    (hγ_mono : StrictMono γ) (hγ0 : γ 0 = 0) {k : Fin (n + 1) → ℝ}
    (hk_pos : ∀ j : Fin (n + 1), j.1 ≤ m → 0 < k j)
    (hk_neg : ∀ j : Fin (n + 1), m < j.1 → k j < 0) {t : ℝ} (ht : 0 < t)
    (hSt : signSwitchSum γ k t ≤ 0) : deriv (signSwitchSum γ k) t < 0 := by
  have hlt := deriv_signSwitchSum_lt_mul hmn hγ_mono hγ0 hk_pos hk_neg ht
  have hj₁_pos : 0 < γ ⟨m + 1, Nat.succ_lt_succ hmn⟩ :=
    hγ0 ▸ hγ_mono (show (0 : Fin (n + 1)) < ⟨m + 1, Nat.succ_lt_succ hmn⟩ from Nat.succ_pos m)
  linarith [mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hj₁_pos.le (inv_nonneg.mpr ht.le)) hSt]

private lemma exists_pos_signSwitchSum_neg {m n : ℕ} (hmn : m < n) {γ : Fin (n + 1) → ℝ}
    (hγ_mono : StrictMono γ) {k : Fin (n + 1) → ℝ}
    (hk_neg : ∀ j : Fin (n + 1), m < j.1 → k j < 0) :
    ∃ R : ℝ, 0 < R ∧ signSwitchSum γ k R < 0 := by
  let jₙ : Fin (n + 1) := Fin.last n
  have hkn : k jₙ < 0 := hk_neg jₙ hmn
  have hlim : Tendsto
      (fun s : ℝ ↦ k jₙ + ∑ i : Fin n, k i.castSucc * s ^ (γ i.castSucc - γ jₙ))
      atTop (𝓝 (k jₙ + ∑ _ : Fin n, (0 : ℝ))) := by
    refine tendsto_const_nhds.add (tendsto_finsetSum _ fun i _ ↦ ?_)
    have hrpow : Tendsto (fun s : ℝ ↦ s ^ (γ i.castSucc - γ jₙ)) atTop (𝓝 0) := by
      rw [show γ i.castSucc - γ jₙ = -(γ jₙ - γ i.castSucc) by ring]
      exact tendsto_rpow_neg_atTop (sub_pos.mpr (hγ_mono (Fin.castSucc_lt_last i)))
    simpa only [mul_zero] using hrpow.const_mul (k i.castSucc)
  rw [Finset.sum_const_zero, add_zero] at hlim
  obtain ⟨R, hR_pos, hR_lt⟩ :=
    ((eventually_gt_atTop (0 : ℝ)).and (hlim.eventually (gt_mem_nhds hkn))).exists
  refine ⟨R, hR_pos, ?_⟩
  have hfact : signSwitchSum γ k R =
      R ^ γ jₙ * (k jₙ + ∑ i : Fin n, k i.castSucc * R ^ (γ i.castSucc - γ jₙ)) := by
    rw [signSwitchSum_apply, Fin.sum_univ_castSucc, add_comm, mul_add, Finset.mul_sum]
    congr 1
    · dsimp only [jₙ]; ring
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hpow : R ^ γ jₙ * R ^ (γ i.castSucc - γ jₙ) = R ^ γ i.castSucc := by
        rw [← Real.rpow_add hR_pos]; congr 1; ring
      rw [← hpow]; ring
  rw [hfact]
  exact mul_neg_of_pos_of_neg (Real.rpow_pos_of_pos hR_pos _) hR_lt

/-- Strict sign persistence: once $S(a) \le 0$ at $a > 0$, $S(b) < 0$ for all $b > a$. -/
theorem signSwitchSum_neg_of_nonpos_of_lt {m n : ℕ} (hmn : m < n) {γ : Fin (n + 1) → ℝ}
    (hγ_mono : StrictMono γ) (hγ0 : γ 0 = 0) {k : Fin (n + 1) → ℝ}
    (hk_pos : ∀ j : Fin (n + 1), j.1 ≤ m → 0 < k j)
    (hk_neg : ∀ j : Fin (n + 1), m < j.1 → k j < 0) {a b : ℝ} (ha : 0 < a)
    (hSa : signSwitchSum γ k a ≤ 0) (hab : a < b) : signSwitchSum γ k b < 0 := by
  by_contra hnot
  have hSb : 0 ≤ signSwitchSum γ k b := le_of_not_gt hnot
  let S := signSwitchSum γ k
  have hS_cont : Continuous S := continuous_signSwitchSum hγ_mono hγ0 k
  have hda_neg : deriv S a < 0 :=
    deriv_signSwitchSum_neg_of_nonpos hmn hγ_mono hγ0 hk_pos hk_neg ha hSa
  have hda : HasDerivAt S (deriv S a) a :=
    (hasDerivAt_signSwitchSum γ k ha).differentiableAt.hasDerivAt
  have hslope_a : Tendsto (slope S a) (𝓝[>] a) (𝓝 (deriv S a)) :=
    (hasDerivAt_iff_tendsto_slope.mp hda).mono_left
      (nhdsWithin_mono a fun x (hx : a < x) ↦ hx.ne')
  obtain ⟨c, ⟨hac, hcb⟩, hslope_c⟩ :=
    ((eventually_mem_set.mpr (Ioo_mem_nhdsGT hab)).and
      (hslope_a.eventually (gt_mem_nhds hda_neg))).exists
  have hSc_neg : S c < 0 := by
    rw [slope_def_field, div_lt_iff₀ (sub_pos.mpr hac), zero_mul] at hslope_c
    linarith [hSa]
  let A : Set ℝ := Icc c b ∩ {x | 0 ≤ S x}
  have hA_bdd : BddBelow A := ⟨c, fun _ hx ↦ hx.1.1⟩
  have hA_closed : IsClosed A := isClosed_Icc.inter (isClosed_le continuous_const hS_cont)
  let x₀ : ℝ := sInf A
  have hx₀_mem : x₀ ∈ A := hA_closed.csInf_mem ⟨b, ⟨hcb.le, le_rfl⟩, hSb⟩ hA_bdd
  have hcx₀ : c < x₀ := lt_of_le_of_ne hx₀_mem.1.1 fun heq ↦ by
    rw [← heq] at hx₀_mem
    exact not_lt_of_ge hx₀_mem.2 hSc_neg
  have hx₀_pos : 0 < x₀ := (ha.trans hac).trans hcx₀
  have hleft_neg : ∀ x ∈ Ioo c x₀, S x < 0 := fun x hx ↦ by
    by_contra hge
    exact not_le_of_gt hx.2
      (csInf_le hA_bdd ⟨⟨hx.1.le, hx.2.le.trans hx₀_mem.1.2⟩, le_of_not_gt hge⟩)
  have hSx₀_le : S x₀ ≤ 0 :=
    le_of_tendsto (hS_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (eventually_of_mem (Ioo_mem_nhdsLT hcx₀) fun x hx ↦ (hleft_neg x hx).le)
  have hSx₀_eq : S x₀ = 0 := le_antisymm hSx₀_le hx₀_mem.2
  have hdx₀_neg : deriv S x₀ < 0 :=
    deriv_signSwitchSum_neg_of_nonpos hmn hγ_mono hγ0 hk_pos hk_neg hx₀_pos hSx₀_le
  have hdx₀ : HasDerivAt S (deriv S x₀) x₀ :=
    (hasDerivAt_signSwitchSum γ k hx₀_pos).differentiableAt.hasDerivAt
  have hslope_x₀ : Tendsto (slope S x₀) (𝓝[<] x₀) (𝓝 (deriv S x₀)) :=
    (hasDerivAt_iff_tendsto_slope.mp hdx₀).mono_left
      (nhdsWithin_mono x₀ fun x (hx : x < x₀) ↦ hx.ne)
  have hdx₀_nonneg : 0 ≤ deriv S x₀ := by
    refine ge_of_tendsto hslope_x₀ (eventually_of_mem (Ioo_mem_nhdsLT hcx₀) fun x hx ↦ ?_)
    rw [slope_def_field, hSx₀_eq, sub_zero]
    exact div_nonneg_of_nonpos (hleft_neg x hx).le (sub_neg.mpr hx.2).le
  linarith

/-- Before a root $s_0$ of $S$, one has $S(s) > 0$ on $[0, s_0)$. -/
theorem signSwitchSum_pos_of_lt {m n : ℕ} (hmn : m < n) {γ : Fin (n + 1) → ℝ}
    (hγ_mono : StrictMono γ) (hγ0 : γ 0 = 0) {k : Fin (n + 1) → ℝ}
    (hk_pos : ∀ j : Fin (n + 1), j.1 ≤ m → 0 < k j)
    (hk_neg : ∀ j : Fin (n + 1), m < j.1 → k j < 0) {s₀ s : ℝ}
    (hs₀ : signSwitchSum γ k s₀ = 0) (hs : s ∈ Ico 0 s₀) : 0 < signSwitchSum γ k s := by
  rcases hs.1.eq_or_lt with rfl | hs_pos
  · rw [signSwitchSum_zero hγ_mono hγ0]; exact hk_pos 0 (Nat.zero_le m)
  · by_contra hle
    linarith [hs₀,
      signSwitchSum_neg_of_nonpos_of_lt hmn hγ_mono hγ0 hk_pos hk_neg hs_pos (le_of_not_gt hle)
        hs.2]

/-- Beyond a positive root $s_0 > 0$ of $S$, one has $S(s) < 0$ on $(s_0, \infty)$. -/
theorem signSwitchSum_neg_of_gt {m n : ℕ} (hmn : m < n) {γ : Fin (n + 1) → ℝ}
    (hγ_mono : StrictMono γ) (hγ0 : γ 0 = 0) {k : Fin (n + 1) → ℝ}
    (hk_pos : ∀ j : Fin (n + 1), j.1 ≤ m → 0 < k j)
    (hk_neg : ∀ j : Fin (n + 1), m < j.1 → k j < 0) {s₀ s : ℝ}
    (hs₀_pos : 0 < s₀) (hs₀ : signSwitchSum γ k s₀ = 0) (hs : s ∈ Ioi s₀) :
    signSwitchSum γ k s < 0 :=
  signSwitchSum_neg_of_nonpos_of_lt hmn hγ_mono hγ0 hk_pos hk_neg hs₀_pos hs₀.le hs

/-- Existence and uniqueness of a positive root $s_0 \in (0, \infty)$ of
$S(s) = \sum_{j=0}^n k_j s^{\gamma_j}$. -/
theorem lem_S_existsUnique_root {m n : ℕ} (hmn : m < n) {γ : Fin (n + 1) → ℝ}
    (hγ_mono : StrictMono γ) (hγ0 : γ 0 = 0) {k : Fin (n + 1) → ℝ}
    (hk_pos : ∀ j : Fin (n + 1), j.1 ≤ m → 0 < k j)
    (hk_neg : ∀ j : Fin (n + 1), m < j.1 → k j < 0) :
    ∃! s₀ : ℝ, 0 < s₀ ∧ signSwitchSum γ k s₀ = 0 := by
  obtain ⟨R, hR_pos, hSR_neg⟩ := exists_pos_signSwitchSum_neg hmn hγ_mono hk_neg
  have hS0_pos : 0 < signSwitchSum γ k 0 := by
    rw [signSwitchSum_zero hγ_mono hγ0]; exact hk_pos 0 (Nat.zero_le m)
  obtain ⟨s₀, hs₀_mem, hs₀_eq⟩ := intermediate_value_Icc' hR_pos.le
    (continuous_signSwitchSum hγ_mono hγ0 k).continuousOn ⟨hSR_neg.le, hS0_pos.le⟩
  have hs₀_pos : 0 < s₀ := lt_of_le_of_ne hs₀_mem.1 fun h0 ↦ by rw [← h0] at hs₀_eq; linarith
  refine ⟨s₀, ⟨hs₀_pos, hs₀_eq⟩, fun s₁ ⟨hs₁_pos, hs₁_eq⟩ ↦ ?_⟩
  rcases lt_trichotomy s₁ s₀ with hlt | rfl | hgt
  · linarith [signSwitchSum_neg_of_gt hmn hγ_mono hγ0 hk_pos hk_neg hs₁_pos hs₁_eq hlt]
  · rfl
  · linarith [signSwitchSum_neg_of_gt hmn hγ_mono hγ0 hk_pos hk_neg hs₀_pos hs₀_eq hgt]

/-- Unique positive root $s_0 \in (0, \infty)$ of $S(s) = \sum_{j=0}^n k_j s^{\gamma_j}$ together
with strict positivity on $[0, s_0)$ and strict negativity on $(s_0, \infty)$. -/
theorem lem_S_unique_root {m n : ℕ} (hmn : m < n) {γ : Fin (n + 1) → ℝ}
    (hγ_mono : StrictMono γ) (hγ0 : γ 0 = 0) {k : Fin (n + 1) → ℝ}
    (hk_pos : ∀ j : Fin (n + 1), j.1 ≤ m → 0 < k j)
    (hk_neg : ∀ j : Fin (n + 1), m < j.1 → k j < 0) :
    ∃! s₀ : ℝ, 0 < s₀ ∧ signSwitchSum γ k s₀ = 0 ∧
      (∀ s ∈ Ico (0 : ℝ) s₀, 0 < signSwitchSum γ k s) ∧
      (∀ s ∈ Ioi s₀, signSwitchSum γ k s < 0) := by
  obtain ⟨s₀, ⟨hs₀_pos, hs₀_eq⟩, huniq⟩ := lem_S_existsUnique_root hmn hγ_mono hγ0 hk_pos hk_neg
  refine ⟨s₀, ⟨hs₀_pos, hs₀_eq,
    fun s hs ↦ signSwitchSum_pos_of_lt hmn hγ_mono hγ0 hk_pos hk_neg hs₀_eq hs,
    fun s hs ↦ signSwitchSum_neg_of_gt hmn hγ_mono hγ0 hk_pos hk_neg hs₀_pos hs₀_eq hs⟩,
    fun s₁ ⟨hs₁_pos, hs₁_eq, _, _⟩ ↦ huniq s₁ ⟨hs₁_pos, hs₁_eq⟩⟩

/-- Concrete three-term benchmark check: $S(s) = 1 + s^{1/2} - 2 s$ ($m = 1, n = 2$,
$\gamma = (0, 1/2, 1)$) has unique positive root $s_0 = 1$, is strictly positive on $[0, 1)$,
and is strictly negative on $(1, \infty)$. -/
theorem signSwitchSum_benchmark_root :
    let γ : Fin 3 → ℝ := ![0, 1 / 2, 1]
    let k : Fin 3 → ℝ := ![1, 1, -2]
    signSwitchSum γ k 1 = 0 ∧
      (∀ s ∈ Ico (0 : ℝ) 1, 0 < signSwitchSum γ k s) ∧
      (∀ s ∈ Ioi (1 : ℝ), signSwitchSum γ k s < 0) := by
  intro γ k
  have hγ_mono : StrictMono γ := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | norm_num [γ]
  have hk_pos : ∀ j : Fin 3, j.1 ≤ 1 → 0 < k j := fun j hj ↦ by fin_cases j <;> simp [k] at hj ⊢
  have hk_neg : ∀ j : Fin 3, 1 < j.1 → k j < 0 := fun j hj ↦ by fin_cases j <;> simp [k] at hj ⊢
  have h1 : signSwitchSum γ k 1 = 0 := by
    rw [signSwitchSum_apply, Fin.sum_univ_three]; norm_num [γ, k]
  exact ⟨h1,
    fun s hs ↦ signSwitchSum_pos_of_lt Nat.one_lt_two hγ_mono rfl hk_pos hk_neg h1 hs,
    fun s hs ↦ signSwitchSum_neg_of_gt Nat.one_lt_two hγ_mono rfl hk_pos hk_neg zero_lt_one h1 hs⟩

end SignSwitchSum

/-! ### Strict Positivity of Multinomial Mittag-Leffler Functions for $\beta > 1$ -/

section BetaGtOne

private lemma multiterm_snoc_pos {n : ℕ} {α : Fin (n + 1) → ℝ} (hα_anti : StrictAnti α)
    (hα_pos : ∀ i, 0 < α i) (j : Fin (n + 1)) :
    0 < Fin.snoc (α := fun _ ↦ ℝ) (fun i : Fin n ↦ α 0 - α i.succ) (α 0) j :=
  j.lastCases (by simpa using hα_pos 0) fun i ↦ by
    rw [Fin.snoc_castSucc]; exact sub_pos.mpr (hα_anti (Fin.succ_pos i))

private lemma multiterm_snoc_le_one {n : ℕ} {α : Fin (n + 1) → ℝ} (hα_pos : ∀ i, 0 < α i)
    (hα_le : α 0 ≤ 1) (j : Fin (n + 1)) :
    Fin.snoc (α := fun _ ↦ ℝ) (fun i : Fin n ↦ α 0 - α i.succ) (α 0) j ≤ 1 :=
  j.lastCases (by simpa using hα_le) fun i ↦ by
    rw [Fin.snoc_castSucc]; linarith [hα_pos i.succ]

/-- **Strict positivity of the multinomial Mittag-Leffler function for $\beta > 1$**: for
$m \ge 1$, $0 < \mu_j \le 1$, $a_j \ge 0$, $\beta > 1$, and $t > 0$,
$E_{\mu, \beta}(-a_1 t^{\mu_1}, \dots, -a_m t^{\mu_m}) > 0$. -/
theorem multinomialMittagLeffler_neg_rpow_pos_of_one_lt {m : ℕ} (hm : 0 < m)
    {μ : Fin m → ℝ} (hμ_pos : ∀ j, 0 < μ j) (hμ_le : ∀ j, μ j ≤ 1)
    {a : Fin m → ℝ} (ha : ∀ j, 0 ≤ a j) {β t : ℝ} (hβ1 : 1 < β) (ht : 0 < t) :
    0 < Real.multinomialMittagLeffler μ β (fun j ↦ -a j * t ^ μ j) := by
  let γ : ℝ := β - 1
  have hγ : 0 < γ := sub_pos.mpr hβ1
  let K : ℝ → ℝ := fun s ↦ Real.multinomialMittagLefflerKernel μ 1 s a
  have hK_eq : K = fun s ↦ s ^ (0 : ℝ) *
      Real.multinomialMittagLeffler μ 1 (fun j ↦ -a j * s ^ μ j) := by
    ext s; simp [K, Real.multinomialMittagLefflerKernel_def]
  have hK_cont : ContinuousOn K (Ici 0) :=
    hK_eq ▸ Real.continuousOn_rpow_mul_multinomialMittagLeffler hμ_pos le_rfl 1 a
  have hK0 : K 0 = 1 := by
    have hzero_arg : (fun j : Fin m ↦ -a j * (0 : ℝ) ^ μ j) = 0 := by
      ext j; simp [Real.zero_rpow (hμ_pos j).ne']
    rw [congrFun hK_eq 0, hzero_arg]; simp
  obtain ⟨δ₁, hδ₁_pos, hball⟩ :=
    Metric.continuousWithinAt_iff.mp (hK_cont 0 (mem_Ici.mpr le_rfl)) (1 / 2) (by norm_num)
  let δ : ℝ := min (t / 2) (δ₁ / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos ht) (half_pos hδ₁_pos)
  have hδ_le_half : δ ≤ t / 2 := min_le_left _ _
  have hδ_lt_t : δ < t := lt_of_le_of_lt hδ_le_half (half_lt_self ht)
  have hK_half : ∀ s ∈ Ioo 0 δ, (1 / 2 : ℝ) ≤ K s := fun s hs ↦ by
    have hdist : dist s 0 < δ₁ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hs.1]
      linarith [hs.2, min_le_right (t / 2) (δ₁ / 2)]
    have hlt := hball (mem_Ici.mpr hs.1.le) hdist
    rw [hK0, Real.dist_eq] at hlt; linarith [abs_lt.mp hlt]
  have hrl_int : MeasureTheory.RiemannLiouvilleIntegrable γ 0 K t :=
    MeasureTheory.ContinuousOn.riemannLiouvilleIntegrable hγ (hK_cont.mono Icc_subset_Ici_self)
  rw [MeasureTheory.riemannLiouvilleIntegrable_iff] at hrl_int
  let Φ : ℝ → ℝ := fun s ↦ ((t - s) ^ (γ - 1) / Real.Gamma γ) * K s
  have hΦ_int : IntegrableOn Φ (Ioo 0 t) := by simpa [Φ, smul_eq_mul] using hrl_int
  have hG : 0 < Real.Gamma γ := Real.Gamma_pos_of_pos hγ
  have hΦ_nn : ∀ s ∈ Ioo 0 t, 0 ≤ Φ s := fun s hs ↦
    mul_nonneg (div_nonneg (Real.rpow_nonneg (sub_pos.mpr hs.2).le _) hG.le)
      (Real.multinomialMittagLefflerKernel_nonneg hm hμ_pos hμ_le le_rfl ha hs.1)
  let m₀ : ℝ := min (t ^ (γ - 1)) ((t / 2) ^ (γ - 1))
  have hm₀_pos : 0 < m₀ :=
    lt_min (Real.rpow_pos_of_pos ht _) (Real.rpow_pos_of_pos (half_pos ht) _)
  let c₀ : ℝ := (m₀ / Real.Gamma γ) * (1 / 2)
  have hΦ_lower : ∀ s ∈ Ioo 0 δ, c₀ ≤ Φ s := fun s hs ↦ by
    have hts_lo : t / 2 ≤ t - s := by linarith [hs.2, hδ_le_half]
    have hm₀_le : m₀ ≤ (t - s) ^ (γ - 1) := by
      rcases le_total 0 (γ - 1) with hge | hle
      · exact (min_le_right _ _).trans (Real.rpow_le_rpow (half_pos ht).le hts_lo hge)
      · exact (min_le_left _ _).trans
          (Real.rpow_le_rpow_of_nonpos ((half_pos ht).trans_le hts_lo) (by linarith [hs.1]) hle)
    exact mul_le_mul (div_le_div_of_nonneg_right hm₀_le hG.le) (hK_half s hs) (by norm_num)
      (div_nonneg (Real.rpow_nonneg (sub_pos.mpr (hs.2.trans hδ_lt_t)).le _) hG.le)
  have hint_δ : δ * c₀ ≤ ∫ s in Ioo 0 δ, Φ s := by
    rw [← show ∫ _ in Ioo 0 δ, c₀ = δ * c₀ by
      rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioo, sub_zero,
        ENNReal.toReal_ofReal hδ_pos.le]]
    exact setIntegral_mono_on (integrableOn_const measure_Ioo_lt_top.ne)
      (hΦ_int.mono_set (Ioo_subset_Ioo_right hδ_lt_t.le)) measurableSet_Ioo hΦ_lower
  have hint_t : ∫ s in Ioo 0 δ, Φ s ≤ ∫ s in Ioo 0 t, Φ s :=
    setIntegral_mono_set hΦ_int ((ae_restrict_iff' measurableSet_Ioo).mpr (.of_forall hΦ_nn))
      (Eventually.of_forall (Ioo_subset_Ioo_right hδ_lt_t.le))
  have hrl_pos : 0 < MeasureTheory.riemannLiouvilleIntegral γ 0 K t := by
    rw [show MeasureTheory.riemannLiouvilleIntegral γ 0 K t = ∫ s in Ioo 0 t, Φ s by
      simp [MeasureTheory.riemannLiouvilleIntegral_def, Φ, smul_eq_mul]]
    exact (mul_pos hδ_pos (by positivity : 0 < c₀)).trans_le (hint_δ.trans hint_t)
  rw [Real.riemannLiouvilleIntegral_multinomialMittagLefflerKernel hμ_pos hγ zero_lt_one a ht,
    show 1 + γ = β from add_sub_cancel 1 β, Real.multinomialMittagLefflerKernel_def] at hrl_pos
  exact pos_of_mul_pos_right hrl_pos (Real.rpow_pos_of_pos ht _).le

/-- Strict positivity of the multi-term multinomial Mittag-Leffler function in `Fin.snoc`
parameter order for $0 < \alpha_\ell < \dots < \alpha_1 \le 1$, $q_i \ge 0$, $\lambda \ge 0$,
$\beta > 1$, and $t > 0$. -/
theorem lem_beta_gt_one {n : ℕ} {α : Fin (n + 1) → ℝ} (hα_anti : StrictAnti α)
    (hα_pos : ∀ i, 0 < α i) (hα_le : α 0 ≤ 1) {q : Fin n → ℝ} (hq : ∀ i, 0 ≤ q i)
    {lam β t : ℝ} (hlam : 0 ≤ lam) (hβ1 : 1 < β) (ht : 0 < t) :
    let μ : Fin (n + 1) → ℝ := Fin.snoc (fun i : Fin n ↦ α 0 - α i.succ) (α 0)
    let c : Fin (n + 1) → ℝ := Fin.snoc q lam
    0 < Real.multinomialMittagLeffler μ β (fun j ↦ -c j * t ^ μ j) :=
  multinomialMittagLeffler_neg_rpow_pos_of_one_lt (Nat.succ_pos n)
    (multiterm_snoc_pos hα_anti hα_pos) (multiterm_snoc_le_one hα_pos hα_le)
    (fun j ↦ j.lastCases (by simpa using hlam) fun i ↦ by simpa using hq i) hβ1 ht

/-- Strict positivity of the multi-term multinomial Mittag-Leffler function in the reversed
`Fin.cons` tuple order
$E_{(\alpha_1, \alpha_1 - \alpha_\ell, \dots, \alpha_1 - \alpha_2), \beta}
(-\lambda t^{\alpha_1}, -q_\ell t^{\alpha_1 - \alpha_\ell}, \dots, -q_2 t^{\alpha_1 - \alpha_2})
> 0$ for $\beta > 1$ and $t > 0$. -/
theorem lem_beta_gt_one_rev {n : ℕ} {α : Fin (n + 1) → ℝ} (hα_anti : StrictAnti α)
    (hα_pos : ∀ i, 0 < α i) (hα_le : α 0 ≤ 1) {q : Fin n → ℝ} (hq : ∀ i, 0 ≤ q i)
    {lam β t : ℝ} (hlam : 0 ≤ lam) (hβ1 : 1 < β) (ht : 0 < t) :
    let μ_rev : Fin (n + 1) → ℝ := Fin.cons (α 0) (fun i : Fin n ↦ α 0 - α (Fin.rev i).succ)
    let c_rev : Fin (n + 1) → ℝ := Fin.cons lam (q ∘ Fin.rev)
    0 < Real.multinomialMittagLeffler μ_rev β (fun j ↦ -c_rev j * t ^ μ_rev j) := by
  intro μ_rev c_rev
  let μ : Fin (n + 1) → ℝ := Fin.snoc (fun i : Fin n ↦ α 0 - α i.succ) (α 0)
  let c : Fin (n + 1) → ℝ := Fin.snoc q lam
  have hμ_rev : μ_rev = μ ∘ Fin.rev := by
    ext j; exact Fin.cases (by simp [μ_rev, μ]) (fun i ↦ by simp [μ_rev, μ, Fin.rev_succ]) j
  have hc_rev : c_rev = c ∘ Fin.rev := by
    ext j; exact Fin.cases (by simp [c_rev, c]) (fun i ↦ by simp [c_rev, c, Fin.rev_succ]) j
  have harg : (fun j ↦ -c_rev j * t ^ μ_rev j) = (fun j ↦ -c j * t ^ μ j) ∘ Fin.rev := by
    ext j; simp [hμ_rev, hc_rev]
  rw [harg, hμ_rev, Real.multinomialMittagLeffler_rev]
  exact lem_beta_gt_one hα_anti hα_pos hα_le hq hlam hβ1 ht

end BetaGtOne

/-! ### Homogeneous Multi-Term Fractional Initial-Value Problem -/

section HomogIVP

/-- Explicit multinomial Mittag-Leffler solution of the constant-coefficient homogeneous
multi-term fractional initial-value problem $D_t^{\bar\alpha} y(t) + \lambda y(t) = 0$
(normalized to $q_0 = 1$), clamped by $\max(t, 0)$ for $t \le 0$:
$y(t) = 1 - \lambda (\max(t, 0))^{\alpha_0} E_{\mu, 1 + \alpha_0}(-c (\max(t, 0))^\mu)$. -/
noncomputable def homogIVPSoln {n : ℕ} (α q : Fin (n + 1) → ℝ) (lam t : ℝ) : ℝ :=
  let μ := Fin.snoc (fun i : Fin n ↦ α 0 - α i.succ) (α 0)
  let c := Fin.snoc (fun i : Fin n ↦ q i.succ) lam
  1 - lam * (max t 0) ^ (α 0) *
    Real.multinomialMittagLeffler μ (1 + α 0) (fun j ↦ -c j * (max t 0) ^ μ j)

/-- Definitional unfolding of `homogIVPSoln`. -/
lemma homogIVPSoln_def {n : ℕ} (α q : Fin (n + 1) → ℝ) (lam : ℝ) :
    homogIVPSoln α q lam = fun t ↦
      let μ := Fin.snoc (fun i : Fin n ↦ α 0 - α i.succ) (α 0)
      let c := Fin.snoc (fun i : Fin n ↦ q i.succ) lam
      1 - lam * (max t 0) ^ (α 0) *
        Real.multinomialMittagLeffler μ (1 + α 0) (fun j ↦ -c j * (max t 0) ^ μ j) := by
  unfold homogIVPSoln; rfl

/-- Pointwise evaluation of `homogIVPSoln`. -/
@[simp, grind =] theorem homogIVPSoln_apply {n : ℕ} (α q : Fin (n + 1) → ℝ) (lam t : ℝ) :
    homogIVPSoln α q lam t =
      let μ := Fin.snoc (fun i : Fin n ↦ α 0 - α i.succ) (α 0)
      let c := Fin.snoc (fun i : Fin n ↦ q i.succ) lam
      1 - lam * (max t 0) ^ (α 0) *
        Real.multinomialMittagLeffler μ (1 + α 0) (fun j ↦ -c j * (max t 0) ^ μ j) := by
  unfold homogIVPSoln; rfl

/-- For $t \le 0$ and $\alpha_0 > 0$, `homogIVPSoln α q lam t = 1`. -/
theorem homogIVPSoln_of_nonpos {n : ℕ} {α : Fin (n + 1) → ℝ} (hα0 : 0 < α 0)
    (q : Fin (n + 1) → ℝ) (lam : ℝ) {t : ℝ} (ht : t ≤ 0) : homogIVPSoln α q lam t = 1 := by
  rw [homogIVPSoln_apply, max_eq_right ht, Real.zero_rpow hα0.ne']; simp

/-- Initial value `homogIVPSoln α q lam 0 = 1` when $\alpha_0 > 0$. -/
theorem homogIVPSoln_zero {n : ℕ} {α : Fin (n + 1) → ℝ} (hα0 : 0 < α 0)
    (q : Fin (n + 1) → ℝ) (lam : ℝ) : homogIVPSoln α q lam 0 = 1 :=
  homogIVPSoln_of_nonpos hα0 q lam le_rfl

/-- For $t \ge 0$, `homogIVPSoln` evaluates without `max`. -/
theorem homogIVPSoln_of_nonneg {n : ℕ} (α q : Fin (n + 1) → ℝ) (lam : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    homogIVPSoln α q lam t =
      let μ := Fin.snoc (fun i : Fin n ↦ α 0 - α i.succ) (α 0)
      let c := Fin.snoc (fun i : Fin n ↦ q i.succ) lam
      1 - lam * t ^ (α 0) *
        Real.multinomialMittagLeffler μ (1 + α 0) (fun j ↦ -c j * t ^ μ j) := by
  rw [homogIVPSoln_apply, max_eq_left ht]

private noncomputable def homogIVPRaw {n : ℕ} (α q : Fin (n + 1) → ℝ) (lam s : ℝ) : ℝ :=
  let μ : Fin (n + 1) → ℝ := Fin.snoc (fun i : Fin n ↦ α 0 - α i.succ) (α 0)
  let c : Fin (n + 1) → ℝ := Fin.snoc (fun i : Fin n ↦ q i.succ) lam
  1 - lam * s ^ (α 0) * Real.multinomialMittagLeffler μ (1 + α 0) (fun j ↦ -c j * s ^ μ j)

private lemma continuousOn_homogIVPRaw {n : ℕ} {α : Fin (n + 1) → ℝ}
    (hα_anti : StrictAnti α) (hα_pos : ∀ i, 0 < α i) (q : Fin (n + 1) → ℝ) (lam : ℝ) :
    ContinuousOn (homogIVPRaw α q lam) (Ici 0) := by
  let μ : Fin (n + 1) → ℝ := Fin.snoc (fun i : Fin n ↦ α 0 - α i.succ) (α 0)
  let c : Fin (n + 1) → ℝ := Fin.snoc (fun i : Fin n ↦ q i.succ) lam
  have h1 := Real.continuousOn_rpow_mul_multinomialMittagLeffler
    (multiterm_snoc_pos hα_anti hα_pos) (hα_pos 0).le (1 + α 0) c
  have heq : (fun s : ℝ ↦ 1 - lam * (s ^ α 0 *
      Real.multinomialMittagLeffler μ (1 + α 0) (fun j ↦ -c j * s ^ μ j))) =
      homogIVPRaw α q lam := by ext s; dsimp only [homogIVPRaw, μ, c]; ring
  exact heq ▸ continuousOn_const.sub (continuousOn_const.mul h1)

private lemma norm_kernel_snoc_le {n : ℕ} {α : Fin (n + 1) → ℝ}
    (hα_anti : StrictAnti α) (hα_pos : ∀ i, 0 < α i) (q : Fin (n + 1) → ℝ) (lam : ℝ)
    {b : ℝ} (hb : 0 ≤ b) :
    let μ : Fin (n + 1) → ℝ := Fin.snoc (fun i : Fin n ↦ α 0 - α i.succ) (α 0)
    let c : Fin (n + 1) → ℝ := Fin.snoc (fun i : Fin n ↦ q i.succ) lam
    ∃ M ≥ 0, ∀ s ∈ Ioo 0 b,
      ‖Real.multinomialMittagLefflerKernel μ (α 0) s c‖ ≤ M * s ^ (α 0 - 1) := by
  intro μ c
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((Real.continuousOn_rpow_mul_multinomialMittagLeffler (multiterm_snoc_pos hα_anti hα_pos)
      le_rfl (α 0) c).mono (Icc_subset_Ici_self : Icc 0 b ⊆ Ici 0))
  refine ⟨M, (norm_nonneg _).trans (hM 0 ⟨le_rfl, hb⟩), fun s hs ↦ ?_⟩
  rw [Real.multinomialMittagLefflerKernel_def, norm_mul,
    Real.norm_of_nonneg (Real.rpow_nonneg hs.1.le _), mul_comm]
  exact mul_le_mul_of_nonneg_right (by simpa using hM s (Ioo_subset_Icc_self hs))
    (Real.rpow_nonneg hs.1.le _)

private lemma integrableOn_kernel_snoc {n : ℕ} {α : Fin (n + 1) → ℝ}
    (hα_anti : StrictAnti α) (hα_pos : ∀ i, 0 < α i) (q : Fin (n + 1) → ℝ) (lam : ℝ)
    {b : ℝ} (hb : 0 ≤ b) :
    let μ : Fin (n + 1) → ℝ := Fin.snoc (fun i : Fin n ↦ α 0 - α i.succ) (α 0)
    let c : Fin (n + 1) → ℝ := Fin.snoc (fun i : Fin n ↦ q i.succ) lam
    IntegrableOn (fun s ↦ Real.multinomialMittagLefflerKernel μ (α 0) s c) (Ioo 0 b) := by
  intro μ c
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · simp
  · obtain ⟨M, _, hM⟩ := norm_kernel_snoc_le hα_anti hα_pos q lam hb
    have hpow : IntegrableOn (fun s : ℝ ↦ M * s ^ (α 0 - 1)) (Ioo 0 b) :=
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le hb).mp
        (intervalIntegral.intervalIntegrable_rpow' (by linarith [hα_pos 0]))).const_mul M
    exact hpow.mono'
      (((Real.continuousOn_multinomialMittagLefflerKernel (multiterm_snoc_pos hα_anti hα_pos)
        (α 0) c).mono Ioo_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioo)
      ((ae_restrict_iff' measurableSet_Ioo).mpr (.of_forall hM))

private lemma hasDerivAt_homogIVPRaw {n : ℕ} {α : Fin (n + 1) → ℝ}
    (hα_anti : StrictAnti α) (hα_pos : ∀ i, 0 < α i) (q : Fin (n + 1) → ℝ) (lam : ℝ)
    {t : ℝ} (ht : 0 < t) :
    let μ : Fin (n + 1) → ℝ := Fin.snoc (fun i : Fin n ↦ α 0 - α i.succ) (α 0)
    let c : Fin (n + 1) → ℝ := Fin.snoc (fun i : Fin n ↦ q i.succ) lam
    HasDerivAt (homogIVPRaw α q lam)
      (-lam * Real.multinomialMittagLefflerKernel μ (α 0) t c) t := by
  intro μ c
  let K : ℝ → ℝ := fun s ↦ Real.multinomialMittagLefflerKernel μ (α 0) s c
  let a : ℝ := t / 2
  have ha : 0 < a := half_pos ht
  have hat : a < t := half_lt_self ht
  have hK_int := integrableOn_kernel_snoc hα_anti hα_pos q lam (by linarith : 0 ≤ 2 * t)
  have hK_int_0a : IntervalIntegrable K volume 0 a :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le ha.le).mpr
      (hK_int.mono_set (Ioo_subset_Ioo_right (by linarith)))
  have hK_cont :=
    Real.continuousOn_multinomialMittagLefflerKernel (multiterm_snoc_pos hα_anti hα_pos) (α 0) c
  have hsub_at : Icc a t ⊆ Ioi 0 := fun _ hx ↦ ha.trans_le hx.1
  have hK_int_at : IntervalIntegrable K volume a t :=
    (hK_cont.mono hsub_at).intervalIntegrable_of_Icc hat.le
  have hd_full : HasDerivAt
      (fun r ↦ 1 - lam * ((∫ u in (0 : ℝ)..a, K u) + ∫ u in a..r, K u)) (-lam * K t) t := by
    simpa [neg_mul] using
      ((((intervalIntegral.integral_hasDerivAt_right hK_int_at
        (hK_cont.stronglyMeasurableAtFilter isOpen_Ioi t ht)
        (hK_cont.continuousAt (isOpen_Ioi.mem_nhds ht))).const_add
        (∫ u in (0 : ℝ)..a, K u)).const_mul lam).const_sub (1 : ℝ))
  refine hd_full.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hat (by linarith : t < 2 * t)] with r hr
  have hr_pos : 0 < r := ha.trans hr.1
  have hr_int : IntervalIntegrable K volume a r :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hr.1.le).mpr
      (hK_int.mono_set (Ioo_subset_Ioo ha.le hr.2.le))
  dsimp only [homogIVPRaw]
  rw [Real.homog_eq_one_sub_mul_riemannLiouvilleIntegral hα_anti hα_pos
      (fun i ↦ q i.succ) lam hr_pos.le,
    MeasureTheory.riemannLiouvilleIntegral_one, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hr_pos.le,
    ← intervalIntegral.integral_add_adjacent_intervals hK_int_0a hr_int]

private lemma contDiffOn_homogIVPRaw {n : ℕ} {α : Fin (n + 1) → ℝ}
    (hα_anti : StrictAnti α) (hα_pos : ∀ i, 0 < α i) (q : Fin (n + 1) → ℝ) (lam : ℝ) :
    ContDiffOn ℝ 1 (homogIVPRaw α q lam) (Ioi 0) := by
  let μ : Fin (n + 1) → ℝ := Fin.snoc (fun i : Fin n ↦ α 0 - α i.succ) (α 0)
  let c : Fin (n + 1) → ℝ := Fin.snoc (fun i : Fin n ↦ q i.succ) lam
  rw [show (1 : WithTop ℕ∞) = (0 : WithTop ℕ∞) + 1 from rfl,
    contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
  refine ⟨fun t ht ↦ (hasDerivAt_homogIVPRaw hα_anti hα_pos q lam ht).differentiableAt
    |>.differentiableWithinAt, fun h ↦ by simp at h, ?_⟩
  rw [contDiffOn_zero]
  exact (continuousOn_const.mul (Real.continuousOn_multinomialMittagLefflerKernel
    (multiterm_snoc_pos hα_anti hα_pos) (α 0) c)).congr fun t ht ↦
      (hasDerivAt_homogIVPRaw hα_anti hα_pos q lam ht).deriv

/-- `homogIVPSoln α q lam` satisfies the temporal regularity condition `TimeContLipOn T (α 0)`
for all $T \in \mathbb{R}$. -/
theorem homogIVPSoln_timeContLipOn {n : ℕ} (T : ℝ) {α : Fin (n + 1) → ℝ}
    (hα_anti : StrictAnti α) (hα_pos : ∀ i, 0 < α i) (q : Fin (n + 1) → ℝ) (lam : ℝ) :
    TimeContLipOn T (α 0) (homogIVPSoln α q lam) := by
  have hcont : ContinuousOn (homogIVPSoln α q lam) (Icc 0 T) :=
    ((continuousOn_homogIVPRaw hα_anti hα_pos q lam).mono Icc_subset_Ici_self).congr
      fun s hs ↦ homogIVPSoln_of_nonneg α q lam hs.1
  have hcd_Ioi : ContDiffOn ℝ 1 (homogIVPSoln α q lam) (Ioi 0) :=
    (contDiffOn_homogIVPRaw hα_anti hα_pos q lam).congr
      fun s hs ↦ homogIVPSoln_of_nonneg α q lam (mem_Ioi.mp hs).le
  exact timeContLipOn_of_continuousOn_of_contDiffOn hcont (hcd_Ioi.mono Ioc_subset_Ioi_self)

private lemma riemannLiouvilleIntegrable_deriv_homogIVPRaw {n : ℕ} {α : Fin (n + 1) → ℝ}
    (hα_anti : StrictAnti α) (hα_pos : ∀ i, 0 < α i) (q : Fin (n + 1) → ℝ) (lam : ℝ)
    {γ t : ℝ} (hγ1 : γ < 1) (ht : 0 < t) :
    MeasureTheory.RiemannLiouvilleIntegrable (1 - γ) 0 (deriv (homogIVPRaw α q lam)) t := by
  let μ : Fin (n + 1) → ℝ := Fin.snoc (fun i : Fin n ↦ α 0 - α i.succ) (α 0)
  let c : Fin (n + 1) → ℝ := Fin.snoc (fun i : Fin n ↦ q i.succ) lam
  rw [MeasureTheory.riemannLiouvilleIntegrable_iff]
  obtain ⟨M, _, hM⟩ := norm_kernel_snoc_le hα_anti hα_pos q lam ht.le
  have hG : 0 < Real.Gamma (1 - γ) := Real.Gamma_pos_of_pos (sub_pos.mpr hγ1)
  have hI : IntervalIntegrable
      (fun s : ℝ ↦ |s - 0| ^ (α 0 - 1) * |s - t| ^ (-γ)) volume 0 t :=
    TauCeti.intervalIntegrable_abs_sub_rpow_mul_abs_sub_rpow
      (by linarith [hα_pos 0]) (by linarith)
  have hpow : IntegrableOn (fun s : ℝ ↦ (t - s) ^ (-γ) * s ^ (α 0 - 1)) (Ioo 0 t) :=
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le ht.le).mp hI).congr_fun
      (fun s hs ↦ by
        dsimp only
        rw [sub_zero, abs_of_pos hs.1, abs_of_neg (sub_neg.mpr hs.2), neg_sub, mul_comm])
      measurableSet_Ioo
  have hdom : IntegrableOn
      (fun s : ℝ ↦ (|lam| * M / Real.Gamma (1 - γ)) * ((t - s) ^ (-γ) * s ^ (α 0 - 1)))
      (Ioo 0 t) := hpow.const_mul _
  have hderiv_cont : ContinuousOn
      (fun s : ℝ ↦ ((t - s) ^ (1 - γ - 1) / Real.Gamma (1 - γ)) •
        (-lam * Real.multinomialMittagLefflerKernel μ (α 0) s c)) (Ioo 0 t) :=
    ((ContinuousOn.rpow_const ((continuousOn_const (s := Ioo 0 t)).sub continuousOn_id)
      fun s hs ↦ Or.inl (sub_pos.mpr hs.2).ne').div_const _).smul
      (continuousOn_const.mul ((Real.continuousOn_multinomialMittagLefflerKernel
        (multiterm_snoc_pos hα_anti hα_pos) (α 0) c).mono Ioo_subset_Ioi_self))
  have hmeas : AEStronglyMeasurable
      (fun s : ℝ ↦ ((t - s) ^ (1 - γ - 1) / Real.Gamma (1 - γ)) •
        deriv (homogIVPRaw α q lam) s) (volume.restrict (Ioo 0 t)) :=
    (hderiv_cont.aestronglyMeasurable measurableSet_Ioo).congr
      ((ae_restrict_iff' measurableSet_Ioo).mpr (.of_forall fun s hs ↦ by
        dsimp only; rw [(hasDerivAt_homogIVPRaw hα_anti hα_pos q lam hs.1).deriv]))
  refine hdom.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  have hts : 0 < t - s := sub_pos.mpr hs.2
  rw [(hasDerivAt_homogIVPRaw hα_anti hα_pos q lam hs.1).deriv, norm_smul, norm_mul,
    norm_neg, Real.norm_eq_abs, Real.norm_eq_abs, show 1 - γ - 1 = -γ by ring,
    abs_div, abs_of_pos (Real.rpow_pos_of_pos hts _), abs_of_pos hG]
  calc (t - s) ^ (-γ) / Real.Gamma (1 - γ) *
        (|lam| * ‖Real.multinomialMittagLefflerKernel μ (α 0) s c‖)
      ≤ (t - s) ^ (-γ) / Real.Gamma (1 - γ) * (|lam| * (M * s ^ (α 0 - 1))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (hM s hs) (abs_nonneg lam)) (by positivity)
    _ = (|lam| * M / Real.Gamma (1 - γ)) * ((t - s) ^ (-γ) * s ^ (α 0 - 1)) := by ring

private lemma timeFracDeriv_homogIVPSoln_of_lt_one {n : ℕ} {α : Fin (n + 1) → ℝ}
    (hα_anti : StrictAnti α) (hα_pos : ∀ i, 0 < α i) (q : Fin (n + 1) → ℝ) (lam : ℝ)
    {γ t : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) (ht : 0 < t) :
    timeFracDeriv γ (homogIVPSoln α q lam) t =
      MeasureTheory.caputoDeriv γ 0 (homogIVPRaw α q lam) t := by
  have hcongr : timeFracDeriv γ (homogIVPSoln α q lam) t =
      timeFracDeriv γ (homogIVPRaw α q lam) t :=
    timeFracDeriv_congr ht
      (by rw [homogIVPSoln_of_nonneg α q lam le_rfl]; rfl)
      (by rw [homogIVPSoln_of_nonneg α q lam ht.le]; rfl)
      (fun s hs ↦ by rw [homogIVPSoln_of_nonneg α q lam hs.1.le]; rfl)
  rw [hcongr, timeFracDeriv_of_ne_one hγ1.ne]
  obtain ⟨K, hK⟩ := ((contDiffOn_homogIVPRaw hα_anti hα_pos q lam).mono fun s (hs : s ∈ Icc _ t) ↦
    lt_of_lt_of_le (half_pos ht) hs.1).exists_lipschitzOnWith one_ne_zero
    (convex_Icc (t / 2) t) isCompact_Icc
  exact MeasureTheory.marchaudCaputoZeroDeriv_eq_caputoDeriv_of_holderOnWith hγ0 hγ1
    (by simpa using hγ1) ht
    ((continuousOn_homogIVPRaw hα_anti hα_pos q lam).mono Icc_subset_Ici_self) hK.holderOnWith
    (fun s hs ↦ (hasDerivAt_homogIVPRaw hα_anti hα_pos q lam hs.1).differentiableAt)
    (riemannLiouvilleIntegrable_deriv_homogIVPRaw hα_anti hα_pos q lam hγ1 ht)

/-- Pointwise homogeneous multi-term fractional differential equation satisfied by
`homogIVPSoln α q lam` on $(0, T]$ when $q_0 = 1$:
$D_t^{\bar\alpha} y(t) + \lambda y(t) = 0$. -/
theorem homogIVPSoln_ode {n : ℕ} {T : ℝ} {α : Fin (n + 1) → ℝ}
    (hα_anti : StrictAnti α) (hα_pos : ∀ i, 0 < α i) (hα_le : α 0 ≤ 1)
    {q : Fin (n + 1) → ℝ} (hq0 : q 0 = 1) (lam : ℝ) :
    ∀ t ∈ Ioc 0 T,
      multitermCaputoDeriv α (fun i _ ↦ q i) (homogIVPSoln α q lam) t +
        lam * homogIVPSoln α q lam t = 0 := by
  intro t ht
  rw [multitermCaputoDeriv_apply, Fin.sum_univ_succ, hq0, one_smul]
  have htail : ∑ i : Fin n, q i.succ • timeFracDeriv (α i.succ) (homogIVPSoln α q lam) t =
      ∑ i : Fin n, q i.succ * MeasureTheory.caputoDeriv (α i.succ) 0 (homogIVPRaw α q lam) t :=
    Finset.sum_congr rfl fun i _ ↦ by
      rw [smul_eq_mul, timeFracDeriv_homogIVPSoln_of_lt_one hα_anti hα_pos q lam
        (hα_pos i.succ) ((hα_anti (Fin.succ_pos i)).trans_le hα_le) ht.1]
  rw [htail, show homogIVPSoln α q lam t = homogIVPRaw α q lam t from
    homogIVPSoln_of_nonneg α q lam ht.1.le]
  rcases hα_le.lt_or_eq with hα_lt | hα_eq
  · rw [timeFracDeriv_homogIVPSoln_of_lt_one hα_anti hα_pos q lam (hα_pos 0) hα_lt ht.1]
    exact Real.homog_caputo_ode_of_lt_one hα_anti hα_pos hα_lt (fun i ↦ q i.succ) lam ht.1
  · have hcongr : timeFracDeriv 1 (homogIVPSoln α q lam) t =
        timeFracDeriv 1 (homogIVPRaw α q lam) t :=
      timeFracDeriv_congr ht.1
        (by rw [homogIVPSoln_of_nonneg α q lam le_rfl]; rfl)
        (by rw [homogIVPSoln_of_nonneg α q lam ht.1.le]; rfl)
        (fun s hs ↦ by rw [homogIVPSoln_of_nonneg α q lam hs.1.le]; rfl)
    have hd := hasDerivAt_homogIVPRaw hα_anti hα_pos q lam ht.1
    rw [hα_eq, hcongr, timeFracDeriv_one,
      hd.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iic t), ← hd.deriv]
    exact Real.homog_caputo_ode_of_eq_one hα_anti hα_pos hα_eq (fun i ↦ q i.succ) lam ht.1

/-- Nonnegativity of `homogIVPSoln α q lam` on $[0, T]$ for
$0 < \alpha_\ell < \dots < \alpha_1 \le 1$, $q_{i+1} \ge 0$, and $\lambda \ge 0$. -/
theorem homogIVPSoln_nonneg {n : ℕ} {T : ℝ} {α : Fin (n + 1) → ℝ}
    (hα_anti : StrictAnti α) (hα_pos : ∀ i, 0 < α i) (hα_le : α 0 ≤ 1)
    {q : Fin (n + 1) → ℝ} (hq : ∀ i : Fin n, 0 ≤ q i.succ) {lam : ℝ} (hlam : 0 ≤ lam) :
    ∀ t ∈ Icc 0 T, 0 ≤ homogIVPSoln α q lam t := by
  intro t ht
  rcases ht.1.eq_or_lt with rfl | ht_pos
  · rw [homogIVPSoln_zero (hα_pos 0)]; exact zero_le_one
  · rcases hlam.eq_or_lt with rfl | hlam_pos
    · rw [homogIVPSoln_of_nonneg α q 0 ht_pos.le]; simp
    · rw [homogIVPSoln_of_nonneg α q lam ht_pos.le]; dsimp only
      rw [Real.homog_eq_multinomialMittagLeffler_add_sum hα_anti hα_pos (fun i ↦ q i.succ) lam t]
      let μ : Fin (n + 1) → ℝ := Fin.snoc (fun i : Fin n ↦ α 0 - α i.succ) (α 0)
      let c : Fin (n + 1) → ℝ := Fin.snoc (fun i : Fin n ↦ q i.succ) lam
      have hterm0 : 0 ≤ Real.multinomialMittagLeffler μ 1 (fun j ↦ -c j * t ^ μ j) :=
        Real.multinomialMittagLeffler_neg_rpow_nonneg (Nat.succ_pos n)
          (multiterm_snoc_pos hα_anti hα_pos) (multiterm_snoc_le_one hα_pos hα_le) le_rfl
          (fun j ↦ j.lastCases (by simpa [c] using hlam_pos.le) fun i ↦ by simpa [c] using hq i)
          ht_pos
      refine add_nonneg hterm0 (Finset.sum_nonneg fun i _ ↦ ?_)
      have hE_pos := lem_beta_gt_one hα_anti hα_pos hα_le hq hlam_pos.le
        (by linarith [hα_anti (Fin.succ_pos i)] : 1 < 1 + (α 0 - α i.succ)) ht_pos
      exact mul_nonneg (mul_nonneg (hq i) (Real.rpow_nonneg ht_pos.le _)) hE_pos.le

/-- Existence of a nonnegative solution $y$ in `TimeContLipOn T (α 0)` to the constant-coefficient
homogeneous multi-term fractional initial-value problem $D_t^{\bar\alpha} y(t) + \lambda y(t) = 0$
on $(0, T]$ with $y(0) = 1$, under $q_0 = 1$, $q_{i+1} \ge 0$, and $\lambda \ge 0$. -/
theorem lem_IVPhomog {n : ℕ} (T : ℝ) {α : Fin (n + 1) → ℝ}
    (hα_anti : StrictAnti α) (hα_pos : ∀ i, 0 < α i) (hα_le : α 0 ≤ 1)
    {q : Fin (n + 1) → ℝ} (hq0 : q 0 = 1) (hq : ∀ i : Fin n, 0 ≤ q i.succ)
    {lam : ℝ} (hlam : 0 ≤ lam) :
    ∃ y : ℝ → ℝ, TimeContLipOn T (α 0) y ∧ y 0 = 1 ∧
      (∀ t ∈ Ioc 0 T, multitermCaputoDeriv α (fun i _ ↦ q i) y t + lam * y t = 0) ∧
      (∀ t ∈ Icc 0 T, 0 ≤ y t) :=
  ⟨homogIVPSoln α q lam,
    homogIVPSoln_timeContLipOn T hα_anti hα_pos q lam,
    homogIVPSoln_zero (hα_pos 0) q lam,
    homogIVPSoln_ode hα_anti hα_pos hα_le hq0 lam,
    homogIVPSoln_nonneg hα_anti hα_pos hα_le hq hlam⟩

/-- Unnormalized leading-coefficient form of `lem_IVPhomog`: for any $q_0 > 0$, $q_{i+1} \ge 0$,
and $\lambda \ge 0$, the homogeneous multi-term fractional initial-value problem
$D_t^{\bar\alpha} y(t) + \lambda y(t) = 0$ on $(0, T]$ with $y(0) = 1$ admits a nonnegative
solution $y$ in `TimeContLipOn T (α 0)`. -/
theorem lem_IVPhomog_of_pos_lead {n : ℕ} (T : ℝ) {α : Fin (n + 1) → ℝ}
    (hα_anti : StrictAnti α) (hα_pos : ∀ i, 0 < α i) (hα_le : α 0 ≤ 1)
    {q : Fin (n + 1) → ℝ} (hq0 : 0 < q 0) (hq : ∀ i : Fin n, 0 ≤ q i.succ)
    {lam : ℝ} (hlam : 0 ≤ lam) :
    ∃ y : ℝ → ℝ, TimeContLipOn T (α 0) y ∧ y 0 = 1 ∧
      (∀ t ∈ Ioc 0 T, multitermCaputoDeriv α (fun i _ ↦ q i) y t + lam * y t = 0) ∧
      (∀ t ∈ Icc 0 T, 0 ≤ y t) := by
  let qNorm : Fin (n + 1) → ℝ := fun i ↦ q i / q 0
  let lamNorm : ℝ := lam / q 0
  obtain ⟨y, hy_reg, hy0, hy_ode, hy_nn⟩ :=
    lem_IVPhomog T hα_anti hα_pos hα_le (q := qNorm) (div_self hq0.ne')
      (fun i ↦ div_nonneg (hq i) hq0.le) (lam := lamNorm) (div_nonneg hlam hq0.le)
  refine ⟨y, hy_reg, hy0, fun t ht ↦ ?_, hy_nn⟩
  have hscale : multitermCaputoDeriv α (fun i _ ↦ q i) y t + lam * y t =
      q 0 * (multitermCaputoDeriv α (fun i _ ↦ qNorm i) y t + lamNorm * y t) := by
    simp only [multitermCaputoDeriv_apply, smul_eq_mul, qNorm, lamNorm]
    rw [mul_add, Finset.mul_sum]
    congr 1
    · exact Finset.sum_congr rfl fun i _ ↦ by rw [← mul_assoc, mul_div_cancel₀ _ hq0.ne']
    · rw [← mul_assoc, mul_div_cancel₀ _ hq0.ne']
  rw [hscale, hy_ode t ht, mul_zero]

/-- Intended-domain two-term non-vacuity witness on $[0, 1]$ with $\alpha = (1, 1/2)$,
$q = (1, 1)$, and $\lambda = 1$ (exercising the $\alpha_1 = 1$ left-derivative branch). -/
theorem exists_twoTerm_homogIVP_witness :
    let α : Fin 2 → ℝ := ![1, 1 / 2]
    let q : Fin 2 → ℝ := ![1, 1]
    ∃ y : ℝ → ℝ, TimeContLipOn 1 (α 0) y ∧ y 0 = 1 ∧
      (∀ t ∈ Ioc (0 : ℝ) 1, multitermCaputoDeriv α (fun i _ ↦ q i) y t + 1 * y t = 0) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ y t) := by
  intro α q
  have hα_anti : StrictAnti α := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | norm_num [α]
  have hα_pos : ∀ i, 0 < α i := fun i ↦ by fin_cases i <;> simp [α]
  exact lem_IVPhomog 1 hα_anti hα_pos le_rfl rfl
    (fun i ↦ by fin_cases i; norm_num [q]) zero_le_one

end HomogIVP

end Papers.arxiv_2202_13357
