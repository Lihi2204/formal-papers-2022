module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laurentiu Leustean, Pedro Pinto, "Rates of
   asymptotic regularity for the alternating Halpern-Mann iteration", arXiv:2206.02226,
   https://arxiv.org/abs/2206.02226. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.MetricSpace.Bounded
public import Papers.arxiv_2206_02226.IterationBounds

/-!
# Asymptotic Regularity Rates in $W$-Hyperbolic Spaces

This module formalizes Section 3.1 of Leuștean--Pinto (`arXiv:2206.02226`):

- **Proposition 3.1** (`rate_asymptotic_regularity_x`, `rate_asymptotic_regularity_y`): general
  uniform rates of asymptotic regularity $\Gamma_1$ and $\Gamma_2$ of $(x_n)$ and $(y_n)$ in
  $W$-hyperbolic spaces under hypotheses `(Q2)`, `(Q3)`, and `(Q4)`.
- **Remark 3.2** (`boundMp_le_diam`, `rate_asymptotic_regularity_bounded`): diameter bound for
  bounded convex subsets $C$.
- **Remark 3.3** (`isSeriesCauchyModulus_maxPrefix`, `rateGamma2_eq_rateGamma1_of_monotone`):
  simplification $\Gamma_2(k) = \Gamma_1(2k + 1)$ when $\sigma_3$ is monotone.
- **Proposition 3.4** (`linear_bound_x`, `linear_bound_y`,
  `linear_rate_asymptotic_regularity_x`, `linear_rate_asymptotic_regularity_y`): linear rates
  $\Sigma_1(k) = 4 K (k + 1) - 2$ and $\Sigma_2(k) = 4 K (k + 1) - 3$ for
  $\alpha_n = 2 / (n + 2)$ and constant $\beta_n = \beta \in (0, 1)$.
-/

public section
noncomputable section

namespace Papers.arxiv_2206_02226

open Set

/-! ### 1. General Rates in $W$-Hyperbolic Spaces (Proposition 3.1, Remarks 3.2--3.3) -/

section GeneralRates

variable {X : Type*} [PseudoMetricSpace X]

private lemma isRateOfDivergence_shift_one {α : ℕ → ℝ} {σ₂ : ℕ → ℕ}
    (hα : ∀ n, α n ∈ Icc (0 : ℝ) 1) (hQ2 : IsRateOfDivergence α σ₂) :
    IsRateOfDivergence (fun n ↦ α (n + 1)) (fun n ↦ σ₂ (n + 1)) := by
  rw [isRateOfDivergence_iff] at hQ2 ⊢
  intro n
  have h1 : ((n + 1 : ℕ) : ℝ) ≤ ∑ i ∈ Finset.range (σ₂ (n + 1) + 1), α i := hQ2 (n + 1)
  have hsplit : ∑ i ∈ Finset.range (σ₂ (n + 1) + 1 + 1), α i =
      α 0 + ∑ i ∈ Finset.range (σ₂ (n + 1) + 1), α (i + 1) := by
    rw [Finset.sum_range_succ']
    ring
  have hlast : 0 ≤ α (σ₂ (n + 1) + 1) := (hα _).1
  have hge : ∑ i ∈ Finset.range (σ₂ (n + 1) + 1), α i ≤
      ∑ i ∈ Finset.range (σ₂ (n + 1) + 1 + 1), α i := by
    calc ∑ i ∈ Finset.range (σ₂ (n + 1) + 1), α i
        ≤ ∑ i ∈ Finset.range (σ₂ (n + 1) + 1), α i + α (σ₂ (n + 1) + 1) :=
          le_add_of_nonneg_right hlast
      _ = ∑ i ∈ Finset.range (σ₂ (n + 1) + 1 + 1), α i :=
          (Finset.sum_range_succ _ _).symm
  have hα0 : α 0 ≤ 1 := (hα 0).2
  push_cast at h1
  linarith

private lemma isSeriesCauchyModulus_rateChi {α β : ℕ → ℝ} {σ₃ σ₄ : ℕ → ℕ} {K : ℕ} (hK : 1 ≤ K)
    (hQ3 : IsSeriesCauchyModulus (fun n ↦ |α (n + 1) - α n|) σ₃)
    (hQ4 : IsSeriesCauchyModulus (fun n ↦ |β (n + 1) - β n|) σ₄) :
    IsSeriesCauchyModulus
      (fun n ↦ 2 * (K : ℝ) * (|α (n + 1) - α n| + |β (n + 1) - β n|))
      (rateChi K σ₃ σ₄) := by
  rw [isSeriesCauchyModulus_iff]
  intro k n p hn
  rw [rateChi_apply] at hn
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  have hsub : 4 * K * (k + 1) - 1 + 1 = 4 * K * (k + 1) := by
    have : 1 ≤ 4 * K * (k + 1) := by nlinarith
    omega
  have hα_sum : ∑ i ∈ Finset.Icc (n + 1) (n + p), |α (i + 1) - α i| ≤
      1 / (4 * (K : ℝ) * ((k : ℝ) + 1)) := by
    have h := sum_Icc_le_of_isSeriesCauchyModulus (fun _ ↦ abs_nonneg _) hQ3
      (le_trans (le_max_left _ _) hn) p
    have hcast : (((4 * K * (k + 1) - 1 : ℕ) : ℝ) + 1) = 4 * (K : ℝ) * ((k : ℝ) + 1) := by
      exact_mod_cast hsub
    rwa [hcast] at h
  have hβ_sum : ∑ i ∈ Finset.Icc (n + 1) (n + p), |β (i + 1) - β i| ≤
      1 / (4 * (K : ℝ) * ((k : ℝ) + 1)) := by
    have h := sum_Icc_le_of_isSeriesCauchyModulus (fun _ ↦ abs_nonneg _) hQ4
      (le_trans (le_max_right _ _) hn) p
    have hcast : (((4 * K * (k + 1) - 1 : ℕ) : ℝ) + 1) = 4 * (K : ℝ) * ((k : ℝ) + 1) := by
      exact_mod_cast hsub
    rwa [hcast] at h
  set c : ℕ → ℝ := fun i ↦ 2 * (K : ℝ) * (|α (i + 1) - α i| + |β (i + 1) - β i|)
  have hc_nonneg : ∀ i, 0 ≤ c i := fun i ↦ by positivity
  have hdiff : ∑ i ∈ Finset.range (n + p + 1), c i - ∑ i ∈ Finset.range (n + 1), c i =
      ∑ i ∈ Finset.Icc (n + 1) (n + p), c i := by
    have hle : n + 1 ≤ n + p + 1 := by omega
    rw [← Finset.sum_Ico_eq_sub _ hle]
    refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
    ext x
    simp only [Finset.mem_Ico, Finset.mem_Icc]
    omega
  rw [hdiff, abs_of_nonneg (Finset.sum_nonneg fun i _ ↦ hc_nonneg i)]
  have hfact : ∑ i ∈ Finset.Icc (n + 1) (n + p), c i =
      2 * (K : ℝ) * (∑ i ∈ Finset.Icc (n + 1) (n + p), |α (i + 1) - α i| +
        ∑ i ∈ Finset.Icc (n + 1) (n + p), |β (i + 1) - β i|) := by
    simp only [c, ← Finset.mul_sum, Finset.sum_add_distrib]
  rw [hfact]
  calc 2 * (K : ℝ) * (∑ i ∈ Finset.Icc (n + 1) (n + p), |α (i + 1) - α i| +
          ∑ i ∈ Finset.Icc (n + 1) (n + p), |β (i + 1) - β i|)
      ≤ 2 * (K : ℝ) * (1 / (4 * (K : ℝ) * ((k : ℝ) + 1)) +
          1 / (4 * (K : ℝ) * ((k : ℝ) + 1))) := by
        gcongr
    _ = 1 / ((k : ℝ) + 1) := by
        field_simp
        ring

/-- **Proposition 3.1(i)** (`As-reg-W-prop`, `xn-as-reg`): under `(Q2)`, `(Q3)`, and `(Q4)`,
$(x_n)$ is asymptotically regular with rate $\Gamma_1$. -/
theorem rate_asymptotic_regularity_x (W : Metric.WHyperbolicSpace X) {C : Set X}
    (hC : W.toConicalBicombing.IsConvex C) {T U : C → C}
    (hT : LipschitzWith 1 T) (hU : LipschitzWith 1 U)
    {α β : ℕ → ℝ} (hα : ∀ n, α n ∈ Icc (0 : ℝ) 1) (hβ : ∀ n, β n ∈ Icc (0 : ℝ) 1)
    (x₀ u : C) {p : C} (hpT : T p = p) (hpU : U p = p)
    {K : ℕ} (hK : 1 ≤ K) (hKM : boundMp x₀ u p ≤ K)
    {σ₂ σ₃ σ₄ : ℕ → ℕ}
    (hQ2 : IsRateOfDivergence α σ₂)
    (hQ3 : IsSeriesCauchyModulus (fun n ↦ |α (n + 1) - α n|) σ₃)
    (hQ4 : IsSeriesCauchyModulus (fun n ↦ |β (n + 1) - β n|) σ₄) :
    IsRateOfAsymptoticRegularity (altHM_x W hC T U α β x₀ u) (rateGamma1 K σ₂ σ₃ σ₄) := by
  set x := altHM_x W hC T U α β x₀ u
  set s : ℕ → ℝ := fun n ↦ dist (x (n + 1)) (x n)
  set c : ℕ → ℝ := fun n ↦ 2 * (K : ℝ) * (|α (n + 1) - α n| + |β (n + 1) - β n|)
  have hL : 1 ≤ 2 * K := by omega
  have hsL : ∀ n, s n ≤ ((2 * K : ℕ) : ℝ) := fun n ↦ by
    have h := dist_x_succ_le_two_mul_boundMp W hC hT hU hα hβ x₀ u hpT hpU n
    push_cast
    linarith
  have hrec : ∀ n, s (n + 1) ≤ (1 - α (n + 1)) * s n + c n := fun n ↦ by
    have h := dist_x_succ_succ_le_boundMp W hC hT hU hα hβ x₀ u hpT hpU n
    have hnn : 0 ≤ |α (n + 1) - α n| + |β (n + 1) - β n| := by positivity
    have hmul : 2 * boundMp x₀ u p * (|α (n + 1) - α n| + |β (n + 1) - β n|) ≤ c n := by
      dsimp only [c]
      nlinarith
    exact le_trans h (by linarith)
  have hxu := xu_lemma_quantitative hL (fun n ↦ hα (n + 1)) (fun n ↦ by positivity)
    (fun _ ↦ dist_nonneg) hsL (isRateOfDivergence_shift_one hα hQ2)
    (isSeriesCauchyModulus_rateChi hK hQ3 hQ4) hrec
  rw [isRateOfAsymptoticRegularity_iff]
  rw [isRateOfConvergence_iff] at hxu
  intro k n hn
  have hrate : rateGamma1 K σ₂ σ₃ σ₄ k =
      σ₂ (rateChi K σ₃ σ₄ (2 * k + 1) + 1 +
        Nat.ceil (Real.log (2 * ((2 * K : ℕ) : ℝ) * ((k : ℝ) + 1))) + 1) + 1 := by
    rw [rateGamma1_apply]
    congr 2
    have hlog : 2 * ((2 * K : ℕ) : ℝ) * ((k : ℝ) + 1) = 4 * (K : ℝ) * ((k : ℝ) + 1) := by
      push_cast; ring
    rw [hlog]
    omega
  rw [hrate] at hn
  have hres := hxu k n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg] at hres
  rwa [dist_comm]

/-- **Proposition 3.1(ii)** (`As-reg-W-prop`, `yn-as-reg`): under `(Q2)`, `(Q3)`, and `(Q4)`,
$(y_n)$ is asymptotically regular with rate $\Gamma_2$. -/
theorem rate_asymptotic_regularity_y (W : Metric.WHyperbolicSpace X) {C : Set X}
    (hC : W.toConicalBicombing.IsConvex C) {T U : C → C}
    (hT : LipschitzWith 1 T) (hU : LipschitzWith 1 U)
    {α β : ℕ → ℝ} (hα : ∀ n, α n ∈ Icc (0 : ℝ) 1) (hβ : ∀ n, β n ∈ Icc (0 : ℝ) 1)
    (x₀ u : C) {p : C} (hpT : T p = p) (hpU : U p = p)
    {K : ℕ} (hK : 1 ≤ K) (hKM : boundMp x₀ u p ≤ K)
    {σ₂ σ₃ σ₄ : ℕ → ℕ}
    (hQ2 : IsRateOfDivergence α σ₂)
    (hQ3 : IsSeriesCauchyModulus (fun n ↦ |α (n + 1) - α n|) σ₃)
    (hQ4 : IsSeriesCauchyModulus (fun n ↦ |β (n + 1) - β n|) σ₄) :
    IsRateOfAsymptoticRegularity (altHM_y W hC T U α β x₀ u) (rateGamma2 K σ₂ σ₃ σ₄) := by
  have hx := rate_asymptotic_regularity_x W hC hT hU hα hβ x₀ u hpT hpU hK hKM hQ2 hQ3 hQ4
  rw [isRateOfAsymptoticRegularity_iff] at hx ⊢
  intro k n hn
  rw [rateGamma2_apply] at hn
  have h1 : dist (altHM_x W hC T U α β x₀ u n) (altHM_x W hC T U α β x₀ u (n + 1)) ≤
      1 / (2 * ((k : ℝ) + 1)) := by
    have h := hx (2 * k + 1) n (le_trans (le_max_left _ _) hn)
    have hcast : ((2 * k + 1 : ℕ) : ℝ) + 1 = 2 * ((k : ℝ) + 1) := by push_cast; ring
    rwa [hcast] at h
  have hn_ge : σ₃ (4 * K * (k + 1) - 1) + 1 ≤ n := le_trans (le_max_right _ _) hn
  have hm_ge : σ₃ (4 * K * (k + 1) - 1) ≤ n - 1 := by omega
  have hsingle := sum_Icc_le_of_isSeriesCauchyModulus (fun _ ↦ abs_nonneg _) hQ3 hm_ge 1
  have hIcc : Finset.Icc (n - 1 + 1) (n - 1 + 1) = {n} := by
    have : n - 1 + 1 = n := by omega
    rw [this, Finset.Icc_self]
  rw [hIcc, Finset.sum_singleton] at hsingle
  have hsub : 4 * K * (k + 1) - 1 + 1 = 4 * K * (k + 1) := by
    have : 1 ≤ 4 * K * (k + 1) := by nlinarith
    omega
  have hcast : (((4 * K * (k + 1) - 1 : ℕ) : ℝ) + 1) = 4 * (K : ℝ) * ((k : ℝ) + 1) := by
    exact_mod_cast hsub
  rw [hcast] at hsingle
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  have h2 : 2 * (K : ℝ) * |α (n + 1) - α n| ≤ 1 / (2 * ((k : ℝ) + 1)) := by
    calc 2 * (K : ℝ) * |α (n + 1) - α n|
        ≤ 2 * (K : ℝ) * (1 / (4 * (K : ℝ) * ((k : ℝ) + 1))) := by gcongr
      _ = 1 / (2 * ((k : ℝ) + 1)) := by field_simp; ring
  have hstep := dist_y_succ_le_boundMp W hC hT hU hα hβ x₀ u hpT hpU n
  have h1_le : (1 - α (n + 1)) *
      dist (altHM_x W hC T U α β x₀ u (n + 1)) (altHM_x W hC T U α β x₀ u n) ≤
      dist (altHM_x W hC T U α β x₀ u (n + 1)) (altHM_x W hC T U α β x₀ u n) := by
    have hαnn : 0 ≤ α (n + 1) := (hα (n + 1)).1
    nlinarith [dist_nonneg (x := altHM_x W hC T U α β x₀ u (n + 1))
      (y := altHM_x W hC T U α β x₀ u n)]
  have h2_le : 2 * boundMp x₀ u p * |α (n + 1) - α n| ≤ 2 * (K : ℝ) * |α (n + 1) - α n| :=
    mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
  have hhalf_sum : 1 / (2 * ((k : ℝ) + 1)) + 1 / (2 * ((k : ℝ) + 1)) = 1 / ((k : ℝ) + 1) := by
    field_simp; ring
  rw [dist_comm]
  rw [dist_comm] at h1
  linarith

/-- **Remark 3.2**: if $C$ is bounded, then $M_p \le \mathrm{diam}(C)$. -/
theorem boundMp_le_diam {C : Set X} (hCbdd : Bornology.IsBounded C) (x₀ u p : C) :
    boundMp x₀ u p ≤ Metric.diam C := by
  rw [boundMp_def]
  exact max_le
    (Metric.dist_le_diam_of_mem hCbdd x₀.2 p.2)
    (Metric.dist_le_diam_of_mem hCbdd u.2 p.2)

/-- **Remark 3.2**: when $C$ is bounded with $\mathrm{diam}(C) > 0$, one can take
$K = \lceil \mathrm{diam}(C) \rceil$ in Proposition 3.1. -/
theorem rate_asymptotic_regularity_bounded (W : Metric.WHyperbolicSpace X) {C : Set X}
    (hC : W.toConicalBicombing.IsConvex C) (hCbdd : Bornology.IsBounded C)
    (hdiam : 0 < Metric.diam C) {T U : C → C}
    (hT : LipschitzWith 1 T) (hU : LipschitzWith 1 U)
    {α β : ℕ → ℝ} (hα : ∀ n, α n ∈ Icc (0 : ℝ) 1) (hβ : ∀ n, β n ∈ Icc (0 : ℝ) 1)
    (x₀ u : C) {p : C} (hpT : T p = p) (hpU : U p = p)
    {σ₂ σ₃ σ₄ : ℕ → ℕ}
    (hQ2 : IsRateOfDivergence α σ₂)
    (hQ3 : IsSeriesCauchyModulus (fun n ↦ |α (n + 1) - α n|) σ₃)
    (hQ4 : IsSeriesCauchyModulus (fun n ↦ |β (n + 1) - β n|) σ₄) :
    IsRateOfAsymptoticRegularity (altHM_x W hC T U α β x₀ u)
      (rateGamma1 (Nat.ceil (Metric.diam C)) σ₂ σ₃ σ₄) ∧
    IsRateOfAsymptoticRegularity (altHM_y W hC T U α β x₀ u)
      (rateGamma2 (Nat.ceil (Metric.diam C)) σ₂ σ₃ σ₄) := by
  have hK : 1 ≤ Nat.ceil (Metric.diam C) := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hdiam).ne'
  have hKM : boundMp x₀ u p ≤ (Nat.ceil (Metric.diam C) : ℝ) :=
    le_trans (boundMp_le_diam hCbdd x₀ u p) (Nat.le_ceil _)
  exact ⟨rate_asymptotic_regularity_x W hC hT hU hα hβ x₀ u hpT hpU hK hKM hQ2 hQ3 hQ4,
    rate_asymptotic_regularity_y W hC hT hU hα hβ x₀ u hpT hpU hK hKM hQ2 hQ3 hQ4⟩

/-- **Remark 3.3 (monotonicity reduction)**: replacing $\sigma_3$ by its monotone majorant
`maxPrefix σ₃` preserves the series Cauchy modulus property. -/
theorem isSeriesCauchyModulus_maxPrefix {a : ℕ → ℝ} {φ : ℕ → ℕ}
    (hφ : IsSeriesCauchyModulus a φ) :
    IsSeriesCauchyModulus a (maxPrefix φ) := by
  rw [isSeriesCauchyModulus_iff] at hφ ⊢
  intro k n p hn
  exact hφ k n p (le_trans (self_le_maxPrefix φ k) hn)

/-- **Remark 3.3, equation `(12)`** (`yn-as-reg-increasing`): if $\sigma_3$ is monotone, then
$\Gamma_2(k) = \Gamma_1(2k + 1)$ for all $k \in \mathbb{N}$. -/
theorem rateGamma2_eq_rateGamma1_of_monotone {α : ℕ → ℝ} {σ₂ σ₃ σ₄ : ℕ → ℕ}
    (hα : ∀ n, α n ∈ Icc (0 : ℝ) 1) (hQ2 : IsRateOfDivergence α σ₂)
    (hσ₃ : Monotone σ₃) {K : ℕ} (hK : 1 ≤ K) (k : ℕ) :
    rateGamma2 K σ₂ σ₃ σ₄ k = rateGamma1 K σ₂ σ₃ σ₄ (2 * k + 1) := by
  rw [rateGamma2_apply]
  refine max_eq_left ?_
  rw [rateGamma1_apply]
  have hsub := hQ2.sub_one_le hα
    (rateChi K σ₃ σ₄ (2 * (2 * k + 1) + 1) + 2 +
      Nat.ceil (Real.log (4 * (K : ℝ) * (((2 * k + 1 : ℕ) : ℝ) + 1))))
  have hchi_ge : σ₃ (16 * K * (k + 1) - 1) ≤ rateChi K σ₃ σ₄ (2 * (2 * k + 1) + 1) := by
    rw [rateChi_apply]
    have hidx : 4 * K * (2 * (2 * k + 1) + 1 + 1) - 1 = 16 * K * (k + 1) - 1 := by
      congr 1; ring
    rw [hidx]
    exact le_max_left _ _
  have hmono : σ₃ (4 * K * (k + 1) - 1) ≤ σ₃ (16 * K * (k + 1) - 1) := by
    apply hσ₃
    have : 4 * K * (k + 1) ≤ 16 * K * (k + 1) := by nlinarith
    omega
  omega

end GeneralRates

/-! ### 2. Linear Rates in $W$-Hyperbolic Spaces (Proposition 3.4) -/

section LinearRates

variable {X : Type*} [PseudoMetricSpace X]

private lemma linear_alpha_mem_Icc (n : ℕ) : (2 : ℝ) / ((n : ℝ) + 2) ∈ Icc (0 : ℝ) 1 := by
  constructor
  · positivity
  · rw [div_le_one (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) n]

/-- **Proposition 3.4 (first inequality)** (`linear-rate-as-reg`): for $\alpha_n = 2/(n + 2)$ and
constant $\beta_n = \beta \in (0, 1)$, $d(x_n, x_{n+1}) \le 4 K / (n + 2)$ for all $n$. -/
theorem linear_bound_x (W : Metric.WHyperbolicSpace X) {C : Set X}
    (hC : W.toConicalBicombing.IsConvex C) {T U : C → C}
    (hT : LipschitzWith 1 T) (hU : LipschitzWith 1 U)
    {β : ℝ} (hβ : β ∈ Ioo (0 : ℝ) 1) (x₀ u : C) {p : C} (hpT : T p = p) (hpU : U p = p)
    {K : ℕ} (hK : 1 ≤ K) (hKM : boundMp x₀ u p ≤ K) (n : ℕ) :
    dist (altHM_x W hC T U (fun m ↦ 2 / ((m : ℝ) + 2)) (fun _ ↦ β) x₀ u n)
      (altHM_x W hC T U (fun m ↦ 2 / ((m : ℝ) + 2)) (fun _ ↦ β) x₀ u (n + 1)) ≤
      4 * (K : ℝ) / ((n : ℝ) + 2) := by
  set α : ℕ → ℝ := fun m ↦ 2 / ((m : ℝ) + 2)
  have hβ_Icc : ∀ _ : ℕ, β ∈ Icc (0 : ℝ) 1 := fun _ ↦ ⟨hβ.1.le, hβ.2.le⟩
  set s : ℕ → ℝ := fun m ↦
    dist (altHM_x W hC T U α (fun _ ↦ β) x₀ u m) (altHM_x W hC T U α (fun _ ↦ β) x₀ u (m + 1))
  have hLpos : (0 : ℝ) < 2 * (K : ℝ) := by
    have : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
    linarith
  have hs0 : s 0 ≤ 2 * (K : ℝ) := by
    dsimp only [s]
    rw [dist_comm]
    have h := dist_x_succ_le_two_mul_boundMp W hC hT hU linear_alpha_mem_Icc hβ_Icc x₀ u hpT hpU 0
    linarith
  have hrec : ∀ m, s (m + 1) ≤
      (1 - (1 : ℝ) * ((2 : ℕ) / ((1 : ℝ) * (((m + 1 : ℕ) : ℝ) + (2 : ℕ))))) * s m +
        ((2 : ℕ) / ((1 : ℝ) * ((m : ℝ) + (2 : ℕ))) -
          (2 : ℕ) / ((1 : ℝ) * (((m + 1 : ℕ) : ℝ) + (2 : ℕ)))) * (2 * (K : ℝ)) := by
    intro m
    have hstep := dist_x_succ_succ_le_boundMp W hC hT hU linear_alpha_mem_Icc hβ_Icc x₀ u hpT hpU m
    have habs_α : |α (m + 1) - α m| = α m - α (m + 1) := by
      have hle : α (m + 1) ≤ α m := by
        dsimp only [α]
        gcongr
        norm_num
      rw [abs_of_nonpos (sub_nonpos.mpr hle), neg_sub]
    have habs_β : |β - β| = 0 := by simp
    have hdiff_nn : 0 ≤ α m - α (m + 1) := by
      rw [← habs_α]; exact abs_nonneg _
    rw [habs_α, habs_β, add_zero] at hstep
    have hM_le : 2 * boundMp x₀ u p * (α m - α (m + 1)) ≤ (α m - α (m + 1)) * (2 * (K : ℝ)) := by
      rw [mul_comm (α m - α (m + 1))]
      exact mul_le_mul_of_nonneg_right (by linarith) hdiff_nn
    have hcomm : s (m + 1) = dist (altHM_x W hC T U α (fun _ ↦ β) x₀ u (m + 2))
        (altHM_x W hC T U α (fun _ ↦ β) x₀ u (m + 1)) := dist_comm _ _
    have hcomm' : s m = dist (altHM_x W hC T U α (fun _ ↦ β) x₀ u (m + 1))
        (altHM_x W hC T U α (fun _ ↦ β) x₀ u m) := dist_comm _ _
    have hα_eq : ∀ j : ℕ, ((2 : ℕ) : ℝ) / ((1 : ℝ) * ((j : ℝ) + ((2 : ℕ) : ℝ))) = α j := by
      intro j; dsimp only [α]; push_cast; simp
    rw [hα_eq (m + 1), hα_eq m, one_mul, hcomm, hcomm']
    linarith
  have hss := sabachShtern_lemma (s := s) (c := fun _ ↦ 2 * (K : ℝ)) (L := 2 * (K : ℝ))
    (γ := 1) (J := 2) (N := 2) hLpos le_rfl le_rfl zero_lt_one le_rfl (fun _ ↦ le_rfl) hs0 hrec n
  have hrhs : ((2 : ℕ) : ℝ) * (2 * (K : ℝ)) / (1 * ((n : ℝ) + ((2 : ℕ) : ℝ))) =
      4 * (K : ℝ) / ((n : ℝ) + 2) := by
    push_cast; ring
  rwa [hrhs] at hss

/-- **Proposition 3.4 (second inequality)** (`linear-rate-as-reg`): for $\alpha_n = 2/(n + 2)$ and
constant $\beta_n = \beta \in (0, 1)$, $d(y_n, y_{n+1}) \le 4 K / (n + 3)$ for all $n$. -/
theorem linear_bound_y (W : Metric.WHyperbolicSpace X) {C : Set X}
    (hC : W.toConicalBicombing.IsConvex C) {T U : C → C}
    (hT : LipschitzWith 1 T) (hU : LipschitzWith 1 U)
    {β : ℝ} (hβ : β ∈ Ioo (0 : ℝ) 1) (x₀ u : C) {p : C} (hpT : T p = p) (hpU : U p = p)
    {K : ℕ} (hK : 1 ≤ K) (hKM : boundMp x₀ u p ≤ K) (n : ℕ) :
    dist (altHM_y W hC T U (fun m ↦ 2 / ((m : ℝ) + 2)) (fun _ ↦ β) x₀ u n)
      (altHM_y W hC T U (fun m ↦ 2 / ((m : ℝ) + 2)) (fun _ ↦ β) x₀ u (n + 1)) ≤
      4 * (K : ℝ) / ((n : ℝ) + 3) := by
  set α : ℕ → ℝ := fun m ↦ 2 / ((m : ℝ) + 2)
  have hβ_Icc : ∀ _ : ℕ, β ∈ Icc (0 : ℝ) 1 := fun _ ↦ ⟨hβ.1.le, hβ.2.le⟩
  have hstep := dist_y_succ_le_boundMp W hC hT hU linear_alpha_mem_Icc hβ_Icc x₀ u hpT hpU n
  have hx := linear_bound_x W hC hT hU hβ x₀ u hpT hpU hK hKM n
  rw [dist_comm] at hx
  have habs : |α (n + 1) - α n| = α n - α (n + 1) := by
    have hle : α (n + 1) ≤ α n := by
      dsimp only [α]
      gcongr
      norm_num
    rw [abs_of_nonpos (sub_nonpos.mpr hle), neg_sub]
  have h1_nn : 0 ≤ 1 - α (n + 1) := sub_nonneg.mpr (linear_alpha_mem_Icc (n + 1)).2
  have hdiff_nn : 0 ≤ α n - α (n + 1) := by rw [← habs]; exact abs_nonneg _
  have hbound : (1 - α (n + 1)) * (4 * (K : ℝ) / ((n : ℝ) + 2)) +
      2 * (K : ℝ) * (α n - α (n + 1)) = 4 * (K : ℝ) / ((n : ℝ) + 3) := by
    dsimp only [α]
    push_cast
    have hn2 : (n : ℝ) + 2 ≠ 0 := by positivity
    have hn3 : (n : ℝ) + 1 + 2 ≠ 0 := by positivity
    have hn3' : (n : ℝ) + 3 ≠ 0 := by positivity
    field_simp
    ring
  rw [dist_comm]
  calc dist (altHM_y W hC T U α (fun _ ↦ β) x₀ u (n + 1)) (altHM_y W hC T U α (fun _ ↦ β) x₀ u n)
      ≤ (1 - α (n + 1)) *
          dist (altHM_x W hC T U α (fun _ ↦ β) x₀ u (n + 1))
            (altHM_x W hC T U α (fun _ ↦ β) x₀ u n) +
          2 * boundMp x₀ u p * |α (n + 1) - α n| := hstep
    _ ≤ (1 - α (n + 1)) * (4 * (K : ℝ) / ((n : ℝ) + 2)) +
          2 * (K : ℝ) * (α n - α (n + 1)) := by
        rw [habs]
        have h1 : (1 - α (n + 1)) *
            dist (altHM_x W hC T U α (fun _ ↦ β) x₀ u (n + 1))
              (altHM_x W hC T U α (fun _ ↦ β) x₀ u n) ≤
            (1 - α (n + 1)) * (4 * (K : ℝ) / ((n : ℝ) + 2)) :=
          mul_le_mul_of_nonneg_left hx h1_nn
        have h2 : 2 * boundMp x₀ u p * (α n - α (n + 1)) ≤ 2 * (K : ℝ) * (α n - α (n + 1)) :=
          mul_le_mul_of_nonneg_right (by linarith) hdiff_nn
        linarith
    _ = 4 * (K : ℝ) / ((n : ℝ) + 3) := hbound

/-- **Proposition 3.4 (rate $\Sigma_1$)** (`linear-rate-as-reg`): for $\alpha_n = 2/(n + 2)$ and
constant $\beta_n = \beta \in (0, 1)$, $(x_n)$ is asymptotically regular with linear rate
$\Sigma_1(k) = 4 K (k + 1) - 2$. -/
theorem linear_rate_asymptotic_regularity_x (W : Metric.WHyperbolicSpace X) {C : Set X}
    (hC : W.toConicalBicombing.IsConvex C) {T U : C → C}
    (hT : LipschitzWith 1 T) (hU : LipschitzWith 1 U)
    {β : ℝ} (hβ : β ∈ Ioo (0 : ℝ) 1) (x₀ u : C) {p : C} (hpT : T p = p) (hpU : U p = p)
    {K : ℕ} (hK : 1 ≤ K) (hKM : boundMp x₀ u p ≤ K) :
    IsRateOfAsymptoticRegularity
      (altHM_x W hC T U (fun m ↦ 2 / ((m : ℝ) + 2)) (fun _ ↦ β) x₀ u) (rateSigma1 K) := by
  rw [isRateOfAsymptoticRegularity_iff]
  intro k n hn
  rw [rateSigma1_apply] at hn
  have hle := linear_bound_x W hC hT hU hβ x₀ u hpT hpU hK hKM n
  have hge : 4 * K * (k + 1) ≤ n + 2 := by
    have : 2 ≤ 4 * K * (k + 1) := by nlinarith
    omega
  have hgeR : 4 * (K : ℝ) * ((k : ℝ) + 1) ≤ (n : ℝ) + 2 := by exact_mod_cast hge
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  calc dist (altHM_x W hC T U (fun m ↦ 2 / ((m : ℝ) + 2)) (fun _ ↦ β) x₀ u n)
        (altHM_x W hC T U (fun m ↦ 2 / ((m : ℝ) + 2)) (fun _ ↦ β) x₀ u (n + 1))
      ≤ 4 * (K : ℝ) / ((n : ℝ) + 2) := hle
    _ ≤ 4 * (K : ℝ) / (4 * (K : ℝ) * ((k : ℝ) + 1)) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hgeR
    _ = 1 / ((k : ℝ) + 1) := by field_simp

/-- **Proposition 3.4 (rate $\Sigma_2$)** (`linear-rate-as-reg`): for $\alpha_n = 2/(n + 2)$ and
constant $\beta_n = \beta \in (0, 1)$, $(y_n)$ is asymptotically regular with linear rate
$\Sigma_2(k) = 4 K (k + 1) - 3$. -/
theorem linear_rate_asymptotic_regularity_y (W : Metric.WHyperbolicSpace X) {C : Set X}
    (hC : W.toConicalBicombing.IsConvex C) {T U : C → C}
    (hT : LipschitzWith 1 T) (hU : LipschitzWith 1 U)
    {β : ℝ} (hβ : β ∈ Ioo (0 : ℝ) 1) (x₀ u : C) {p : C} (hpT : T p = p) (hpU : U p = p)
    {K : ℕ} (hK : 1 ≤ K) (hKM : boundMp x₀ u p ≤ K) :
    IsRateOfAsymptoticRegularity
      (altHM_y W hC T U (fun m ↦ 2 / ((m : ℝ) + 2)) (fun _ ↦ β) x₀ u) (rateSigma2 K) := by
  rw [isRateOfAsymptoticRegularity_iff]
  intro k n hn
  rw [rateSigma2_apply] at hn
  have hle := linear_bound_y W hC hT hU hβ x₀ u hpT hpU hK hKM n
  have hge : 4 * K * (k + 1) ≤ n + 3 := by
    have : 3 ≤ 4 * K * (k + 1) := by nlinarith
    omega
  have hgeR : 4 * (K : ℝ) * ((k : ℝ) + 1) ≤ (n : ℝ) + 3 := by exact_mod_cast hge
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  calc dist (altHM_y W hC T U (fun m ↦ 2 / ((m : ℝ) + 2)) (fun _ ↦ β) x₀ u n)
        (altHM_y W hC T U (fun m ↦ 2 / ((m : ℝ) + 2)) (fun _ ↦ β) x₀ u (n + 1))
      ≤ 4 * (K : ℝ) / ((n : ℝ) + 3) := hle
    _ ≤ 4 * (K : ℝ) / (4 * (K : ℝ) * ((k : ℝ) + 1)) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hgeR
    _ = 1 / ((k : ℝ) + 1) := by field_simp

end LinearRates

end Papers.arxiv_2206_02226
