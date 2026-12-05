module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Kohler, Adam Krzyżak, "Analysis of
   the Rate of Convergence of an Over-Parametrized Deep Neural Network Estimate Learned by
   Gradient Descent", arXiv:2210.01443, https://arxiv.org/abs/2210.01443, DOI:
   https://doi.org/10.1109/tit.2025.3541181. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2210_01443.GeneralConvergenceHelpers

/-!
# Truncation Contraction, Embedding Sums, and Covering-Rate Asymptotics

Deterministic `truncBeta` distance contraction, `Function.Embedding` outer-weight sum identities,
uniform covering-number exponential decay (`u₀`, `M_cov`), and finite-threshold constant boosting
used by both parallel (`GeneralConvergence`) and interaction (`InteractionConvergence`) theorems
under standard Lean axioms for Kohler and Krzyżak (`arXiv:2210.01443`,
`main.tex`).

## Main declarations

* `sq_truncBeta_sub_le_sq_sub`
* `sum_filter_embedding_mul`, `sum_filter_embedding_sq`, `abs_sum_filter_embedding_le`
* `covering_rpow_bound_le`, `boost_eventually_to_all_pos`

## Source correspondence

* `main.tex` (`arXiv:2210.01443`), `\label{se4sub2}`
  (lines 1551–2013) and `\label{se4sub6}` (lines 2731–2785).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2210_01443

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators

section TruncBetaContraction

/-- Squared truncation contraction: for `|b| ≤ β`, `(truncBeta β a - b) ^ 2 ≤ (a - b) ^ 2`. -/
theorem sq_truncBeta_sub_le_sq_sub {β : ℝ} (a : ℝ) {b : ℝ} (hb : |b| ≤ β) :
    (truncBeta β a - b) ^ 2 ≤ (a - b) ^ 2 := by
  rw [← sq_abs (truncBeta β a - b), ← sq_abs (a - b)]
  exact (sq_le_sq₀ (abs_nonneg _) (abs_nonneg _)).mpr (abs_truncBeta_sub_le hb)

end TruncBetaContraction

section EmbeddingSums

/-- Sum over `k : Fin K` weighted by filtered indicators along an embedding `ι : Fin M ↪ Fin K`
collapses to `∑ u : Fin M, g u * h (ι u)`. -/
theorem sum_filter_embedding_mul {M K : ℕ} (ι : Fin M ↪ Fin K) (g : Fin M → ℝ) (h : Fin K → ℝ) :
    ∑ k : Fin K, (∑ u ∈ Finset.univ.filter (fun u : Fin M ↦ ι u = k), g u) * h k =
      ∑ u : Fin M, g u * h (ι u) := by
  have h1 : ∀ k : Fin K,
      (∑ u ∈ Finset.univ.filter (fun u : Fin M ↦ ι u = k), g u) * h k =
        ∑ u : Fin M, if ι u = k then g u * h k else 0 := fun k ↦ by
    rw [Finset.sum_mul, Finset.sum_filter]
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [Finset.sum_eq_single (ι u) (fun k _ hk ↦ by simp [Ne.symm hk])
    (fun hu ↦ absurd (Finset.mem_univ (ι u)) hu)]
  simp

/-- Sum of squares of filtered indicators along an embedding `ι : Fin M ↪ Fin K` equals
`∑ u : Fin M, (g u) ^ 2`. -/
theorem sum_filter_embedding_sq {M K : ℕ} (ι : Fin M ↪ Fin K) (g : Fin M → ℝ) :
    ∑ k : Fin K, (∑ u ∈ Finset.univ.filter (fun u : Fin M ↦ ι u = k), g u) ^ 2 =
      ∑ u : Fin M, (g u) ^ 2 := by
  have h1 : ∀ k : Fin K,
      (∑ u ∈ Finset.univ.filter (fun u : Fin M ↦ ι u = k), g u) ^ 2 =
        ∑ u : Fin M, if ι u = k then (g u) ^ 2 else 0 := fun k ↦ by
    rcases (Finset.univ.filter (fun u : Fin M ↦ ι u = k)).eq_empty_or_nonempty
      with h_empty | ⟨u₀, hu₀⟩
    · rw [h_empty, Finset.sum_empty, sq, mul_zero]
      symm
      refine Finset.sum_eq_zero fun u _ ↦ ?_
      have hne : ι u ≠ k := by
        intro h
        have hm : u ∈ Finset.univ.filter (fun u : Fin M ↦ ι u = k) := by simp [h]
        rw [h_empty] at hm; exact Finset.notMem_empty u hm
      simp [hne]
    · have hcard : (Finset.univ.filter (fun u : Fin M ↦ ι u = k)).card ≤ 1 :=
        Finset.card_le_one.mpr fun a ha b hb ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
          exact ι.injective (ha.trans hb.symm)
      have h_sing : Finset.univ.filter (fun u : Fin M ↦ ι u = k) = {u₀} := by
        ext x
        simp only [Finset.mem_singleton]
        exact ⟨fun hx ↦ Finset.card_le_one.mp hcard x hx u₀ hu₀, fun hx ↦ hx ▸ hu₀⟩
      have hu0_mem : ι u₀ = k := (Finset.mem_filter.mp hu₀).2
      rw [h_sing, Finset.sum_singleton]
      symm
      rw [Finset.sum_eq_single u₀]
      · simp [hu0_mem]
      · intro u _ hne
        have : ι u ≠ k := fun h ↦ hne (ι.injective (h.trans hu0_mem.symm))
        simp [this]
      · intro h; exact absurd (Finset.mem_univ u₀) h
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [Finset.sum_eq_single (ι u) (fun k _ hk ↦ by simp [Ne.symm hk])
    (fun hu ↦ absurd (Finset.mem_univ (ι u)) hu)]
  simp

/-- Pointwise coordinate magnitude bound for a filtered embedding indicator sum. -/
theorem abs_sum_filter_embedding_le {M K : ℕ} (ι : Fin M ↪ Fin K) (g : Fin M → ℝ)
    {B : ℝ} (hB : 0 ≤ B) (hg : ∀ u, |g u| ≤ B) (k : Fin K) :
    |∑ u ∈ Finset.univ.filter (fun u : Fin M ↦ ι u = k), g u| ≤ B := by
  have hcard : (Finset.univ.filter (fun u : Fin M ↦ ι u = k)).card ≤ 1 :=
    Finset.card_le_one.mpr fun a ha b hb ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
      exact ι.injective (ha.trans hb.symm)
  calc |∑ u ∈ Finset.univ.filter (fun u : Fin M ↦ ι u = k), g u|
      ≤ ∑ _u ∈ Finset.univ.filter (fun u : Fin M ↦ ι u = k), B :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun u _ ↦ hg u)
    _ = ((Finset.univ.filter (fun u : Fin M ↦ ι u = k)).card : ℝ) * B := by
        simp [nsmul_eq_mul]
    _ ≤ 1 * B := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hB
    _ = B := one_mul B

end EmbeddingSums

section CoveringRateBounds

private lemma eventually_log_pow_mul_le_rpow (C : ℝ) (k : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, C * Real.log n ^ k ≤ (n : ℝ) ^ δ := by
  have hC : ∀ᶠ n : ℕ in atTop, max C 0 ≤ (n : ℝ) ^ (δ / 2) :=
    ((tendsto_rpow_atTop (half_pos hδ)).comp
      (tendsto_natCast_atTop_atTop : Tendsto ((↑) : ℕ → ℝ) atTop atTop)).eventually_ge_atTop _
  have hl := eventually_log_pow_le_rpow k (half_pos hδ)
  filter_upwards [hC, hl, eventually_ge_atTop 2] with n hnC hnl hn2
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog_nn : 0 ≤ Real.log n := Real.log_nonneg (Nat.one_le_cast.mpr (by omega))
  calc C * Real.log n ^ k ≤ max C 0 * Real.log n ^ k :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hlog_nn _)
    _ ≤ (n : ℝ) ^ (δ / 2) * (n : ℝ) ^ (δ / 2) :=
        mul_le_mul hnC hnl (pow_nonneg hlog_nn _) (by positivity)
    _ = (n : ℝ) ^ δ := by rw [← Real.rpow_add hn_pos]; congr 1; ring

private lemma eventually_rpow_ge (M : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, M ≤ (n : ℝ) ^ δ :=
  ((tendsto_rpow_atTop hδ).comp
    (tendsto_natCast_atTop_atTop : Tendsto ((↑) : ℕ → ℝ) atTop atTop)).eventually_ge_atTop M

/-- Master asymptotic covering-number and exponential-tail bound shared between Steps 4 and 5
for both the parallel (`d_eff = d`) and interaction (`d_eff = dStar`) neural-network analyses. -/
theorem covering_rpow_bound_le (d_eff L k : ℕ) (hk : 1 ≤ k) (hdk : d_eff ≤ k)
    {c24 c25 c26 c1 c2 c4 tau kappa alpha_X eps M_m : ℝ}
    (hc24 : 0 < c24) (hc25 : 0 < c25) (hc26 : 0 < c26)
    (hc1 : 0 < c1) (hc2 : 0 < c2) (hc4 : 0 < c4)
    (htau : 0 ≤ tau) (hkappa : 0 < kappa) (hα : 1 ≤ alpha_X) (heps : 0 < eps)
    (hdk_eps : (d_eff : ℝ) * (kappa + 1) / (k : ℝ) ≤ eps / 4) :
    let u₀ : ℕ → ℝ := fun n ↦ (n : ℝ) ^ (tau * (d_eff : ℝ) + eps / 2) / (n : ℝ)
    let M_cov : ℕ → ℝ :=
      fun n ↦ (80 * max c24 1 * (n : ℝ)) ^ ((n : ℝ) ^ (tau * (d_eff : ℝ) + 3 * eps / 8))
    ∀ᶠ n : ℕ in atTop,
      0 < u₀ n ∧ 0 ≤ M_cov n ∧ 1 ≤ c4 * Real.log n ∧
      1 ≤ (c2 + 1) * Real.log n ^ 2 * (n : ℝ) ^ tau ∧
      1 ≤ (c1 + 1) * Real.log n ^ 2 ∧
      1 ≤ max 1 ((c1 + 1) * Real.log n ^ 2 * (n : ℝ) ^ kappa) ∧
      (c24 / min (u₀ n / 80) (1 / 2)) ^
        (c25 * alpha_X ^ d_eff *
          ((c2 + 1) * Real.log n ^ 2 * (n : ℝ) ^ tau) ^ d_eff *
          ((c1 + 1) * Real.log n ^ 2) ^ ((L - 1) * d_eff) *
          (max 1 ((c1 + 1) * Real.log n ^ 2 * (n : ℝ) ^ kappa) /
            (c4 * Real.log n * min (u₀ n / 80) (1 / 2))) ^ ((d_eff : ℝ) / k) + c26) ≤
        M_cov n ∧
      (14 * 5136 / (n : ℝ)) * M_cov n * Real.exp (-(n : ℝ) * u₀ n / 5136) ≤ 1 / (n : ℝ) ∧
      (c4 * Real.log n) ^ 2 * (u₀ n + 1 / (n : ℝ)) ≤
        2 * ((n : ℝ) ^ (tau * (d_eff : ℝ) + eps) / (n : ℝ)) ∧
      3 * (c4 * Real.log n + |M_m|) ^ 2 / (n : ℝ) ≤
        (n : ℝ) ^ (tau * (d_eff : ℝ) + eps) / (n : ℝ) ∧
      (c4 * Real.log n) ^ 2 * (1 / (n : ℝ)) ≤
        (n : ℝ) ^ (tau * (d_eff : ℝ) + eps) / (n : ℝ) := by
  intro u₀ M_cov
  have hq0 : 0 ≤ (d_eff : ℝ) / (k : ℝ) := by positivity
  have hq1 : (d_eff : ℝ) / (k : ℝ) ≤ 1 := by
    rw [div_le_one (Nat.cast_pos.mpr hk)]; exact_mod_cast hdk
  let C_1 : ℝ := max 1 (80 * max 1 (c1 + 1))
  let C_E : ℝ := c25 * alpha_X ^ d_eff * (c2 + 1) ^ d_eff * (c1 + 1) ^ ((L - 1) * d_eff) * C_1
  let k_exp : ℕ := 2 * d_eff + 2 * ((L - 1) * d_eff) + 2
  have hC1_ge1 : 1 ≤ C_1 := le_max_left _ _
  have hCE_pos : 0 < C_E := by positivity
  have hlog3 : ∀ᶠ n : ℕ in atTop, max 3 (1 / c4) ≤ Real.log n :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop _
  have hCE_bound : ∀ᶠ n : ℕ in atTop,
      C_E * Real.log n ^ k_exp + c26 ≤ (n : ℝ) ^ (eps / 8) := by
    filter_upwards [eventually_log_pow_mul_le_rpow (2 * C_E) k_exp (show 0 < eps / 8 by positivity),
      eventually_rpow_ge (2 * c26) (show 0 < eps / 8 by positivity)] with n hn1 hn2
    linarith
  have hlog_base : ∀ᶠ n : ℕ in atTop,
      Real.log (80 * max c24 1 * (n : ℝ)) ≤ (n : ℝ) ^ (eps / 16) := by
    have hconst := eventually_rpow_ge (2 * |Real.log (80 * max c24 1)|)
      (show 0 < eps / 16 by positivity)
    have hlog_bd := eventually_log_pow_mul_le_rpow 2 1 (show 0 < eps / 16 by positivity)
    filter_upwards [hconst, hlog_bd, eventually_ge_atTop 2] with n hn_c hn_l hn2
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [Real.log_mul (by positivity) hn_pos.ne']
    simp only [pow_one] at hn_l
    linarith [le_abs_self (Real.log (80 * max c24 1))]
  have h10272 : ∀ᶠ n : ℕ in atTop, (10272 : ℝ) ≤ (n : ℝ) ^ (eps / 16) :=
    eventually_rpow_ge 10272 (show 0 < eps / 16 by positivity)
  have hexp_decay : ∀ᶠ n : ℕ in atTop,
      (n : ℝ) ^ (0 : ℝ) * Real.exp (-(1 / 10272 : ℝ) * (n : ℝ) ^ (eps / 2)) ≤ 1 / (n : ℝ) :=
    eventually_rpow_mul_exp_neg_rpow_le_inv 0 (by positivity) (half_pos heps)
  have h14_n : ∀ᶠ n : ℕ in atTop, (14 * 5136 : ℝ) ≤ (n : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually_ge_atTop _
  have hc4_sq_log : ∀ᶠ n : ℕ in atTop,
      (c4 * Real.log n) ^ 2 ≤ (n : ℝ) ^ (eps / 2) := by
    have h1 := eventually_log_pow_mul_le_rpow (c4 ^ 2) 2 (half_pos heps)
    filter_upwards [h1] with n hn
    rwa [mul_pow]
  have herr_bad : ∀ᶠ n : ℕ in atTop,
      3 * (c4 * Real.log n + |M_m|) ^ 2 ≤ (n : ℝ) ^ (eps / 2) := by
    have h1 := eventually_log_pow_mul_le_rpow (12 * c4 ^ 2) 2 (half_pos heps)
    have h2 := eventually_rpow_ge (12 * |M_m| ^ 2) (half_pos heps)
    filter_upwards [h1, h2] with n ha hb
    have hsq : (c4 * Real.log n + |M_m|) ^ 2 ≤ 2 * c4 ^ 2 * Real.log n ^ 2 + 2 * |M_m| ^ 2 := by
      nlinarith only [sq_nonneg (c4 * Real.log n - |M_m|)]
    linarith only [hsq, ha, hb]
  filter_upwards [hlog3, hCE_bound, hlog_base, h10272, hexp_decay, h14_n, hc4_sq_log, herr_bad,
    eventually_ge_atTop 2] with n hn_log hCE hlb h10272_n hexp_n h14n hc4sq hbad hn2
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn1
  have hlog3_n : 3 ≤ Real.log n := (le_max_left _ _).trans hn_log
  have hlog1_n : 1 ≤ Real.log n := by linarith only [hlog3_n]
  have hc4_log : 1 ≤ c4 * Real.log n :=
    (div_le_iff₀' hc4).mp ((le_max_right _ _).trans hn_log)
  have hntau : 1 ≤ (n : ℝ) ^ tau := Real.one_le_rpow hn_ge1 htau
  have htd_nn : 0 ≤ tau * (d_eff : ℝ) := by positivity
  have hu₀_pos : 0 < u₀ n := by dsimp [u₀]; positivity
  have hMcov_nn : 0 ≤ M_cov n := by dsimp [M_cov]; positivity
  have hAn_ge1 : 1 ≤ (c2 + 1) * Real.log n ^ 2 * (n : ℝ) ^ tau :=
    one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by linarith only [hc2]) (one_le_pow₀ hlog1_n)) hntau
  have hBn_ge1 : 1 ≤ (c1 + 1) * Real.log n ^ 2 :=
    one_le_mul_of_one_le_of_one_le (by linarith only [hc1]) (one_le_pow₀ hlog1_n)
  have hCn_ge1 : 1 ≤ max 1 ((c1 + 1) * Real.log n ^ 2 * (n : ℝ) ^ kappa) := le_max_left _ _
  have hmin_ge : 1 / (80 * (n : ℝ)) ≤ min (u₀ n / 80) (1 / 2) := by
    refine le_min ?_ ?_
    · dsimp [u₀]
      rw [show (n : ℝ) ^ (tau * (d_eff : ℝ) + eps / 2) / (n : ℝ) / 80 =
          (n : ℝ) ^ (tau * (d_eff : ℝ) + eps / 2) / (80 * (n : ℝ)) by ring]
      exact div_le_div_of_nonneg_right
        (Real.one_le_rpow hn_ge1 (by positivity)) (by positivity)
    · exact one_div_le_one_div_of_le zero_lt_two (by linarith only [hn_ge1])
  have hmin_pos : 0 < min (u₀ n / 80) (1 / 2) :=
    lt_of_lt_of_le (by positivity) hmin_ge
  have hbase_le : c24 / min (u₀ n / 80) (1 / 2) ≤ 80 * max c24 1 * (n : ℝ) := by
    calc c24 / min (u₀ n / 80) (1 / 2)
        ≤ max c24 1 / (1 / (80 * (n : ℝ))) :=
          div_le_div₀ (by positivity) (le_max_left _ _) (by positivity) hmin_ge
      _ = 80 * max c24 1 * (n : ℝ) := by rw [one_div, div_inv_eq_mul]; ring
  have h80_ge1 : 1 ≤ 80 * max c24 1 * (n : ℝ) := by
    have hm1 : 1 ≤ max c24 1 := le_max_right _ _
    nlinarith only [hm1, hn_ge1]
  have hCn_ratio :
      max 1 ((c1 + 1) * Real.log n ^ 2 * (n : ℝ) ^ kappa) /
          (c4 * Real.log n * min (u₀ n / 80) (1 / 2)) ≤
        (C_1 * Real.log n ^ 2) * (n : ℝ) ^ (kappa + 1) := by
    have hC1_bound : max 1 ((c1 + 1) * Real.log n ^ 2 * (n : ℝ) ^ kappa) ≤
        max 1 (c1 + 1) * Real.log n ^ 2 * (n : ℝ) ^ kappa := by
      refine max_le ?_ ?_
      · exact one_le_mul_of_one_le_of_one_le
          (one_le_mul_of_one_le_of_one_le (le_max_left _ _) (one_le_pow₀ hlog1_n))
          (Real.one_le_rpow hn_ge1 hkappa.le)
      · exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)) (by positivity)
    have hden_ge : 1 / (80 * (n : ℝ)) ≤ c4 * Real.log n * min (u₀ n / 80) (1 / 2) := by
      calc 1 / (80 * (n : ℝ)) = 1 * (1 / (80 * (n : ℝ))) := (one_mul _).symm
        _ ≤ c4 * Real.log n * min (u₀ n / 80) (1 / 2) :=
            mul_le_mul hc4_log hmin_ge (by positivity) (by positivity)
    calc max 1 ((c1 + 1) * Real.log n ^ 2 * (n : ℝ) ^ kappa) /
            (c4 * Real.log n * min (u₀ n / 80) (1 / 2))
        ≤ (max 1 (c1 + 1) * Real.log n ^ 2 * (n : ℝ) ^ kappa) / (1 / (80 * (n : ℝ))) :=
          div_le_div₀ (by positivity) hC1_bound (by positivity) hden_ge
      _ = (80 * max 1 (c1 + 1) * Real.log n ^ 2) * ((n : ℝ) ^ kappa * (n : ℝ)) := by
          rw [one_div, div_inv_eq_mul]; ring
      _ ≤ (C_1 * Real.log n ^ 2) * (n : ℝ) ^ (kappa + 1) := by
          rw [Real.rpow_add hn_pos, Real.rpow_one]
          refine mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)) (by positivity)
  have hCn_rpow :
      (max 1 ((c1 + 1) * Real.log n ^ 2 * (n : ℝ) ^ kappa) /
          (c4 * Real.log n * min (u₀ n / 80) (1 / 2))) ^ ((d_eff : ℝ) / k) ≤
        (C_1 * Real.log n ^ 2) * (n : ℝ) ^ (eps / 4) := by
    have h1 : (C_1 * Real.log n ^ 2) ^ ((d_eff : ℝ) / k) ≤ C_1 * Real.log n ^ 2 :=
      Real.rpow_le_self_of_one_le (one_le_mul_of_one_le_of_one_le hC1_ge1 (one_le_pow₀ hlog1_n)) hq1
    have h2 : ((n : ℝ) ^ (kappa + 1)) ^ ((d_eff : ℝ) / k) ≤ (n : ℝ) ^ (eps / 4) := by
      rw [← Real.rpow_mul hn_pos.le]
      refine Real.rpow_le_rpow_of_exponent_le hn_ge1 ?_
      calc (kappa + 1) * ((d_eff : ℝ) / (k : ℝ))
          = (d_eff : ℝ) * (kappa + 1) / (k : ℝ) := by ring
        _ ≤ eps / 4 := hdk_eps
    calc (max 1 ((c1 + 1) * Real.log n ^ 2 * (n : ℝ) ^ kappa) /
            (c4 * Real.log n * min (u₀ n / 80) (1 / 2))) ^ ((d_eff : ℝ) / k)
        ≤ ((C_1 * Real.log n ^ 2) * (n : ℝ) ^ (kappa + 1)) ^ ((d_eff : ℝ) / k) :=
          Real.rpow_le_rpow (by positivity) hCn_ratio hq0
      _ = (C_1 * Real.log n ^ 2) ^ ((d_eff : ℝ) / k) *
            ((n : ℝ) ^ (kappa + 1)) ^ ((d_eff : ℝ) / k) :=
          Real.mul_rpow (by positivity) (by positivity)
      _ ≤ (C_1 * Real.log n ^ 2) * (n : ℝ) ^ (eps / 4) :=
          mul_le_mul h1 h2 (by positivity) (by positivity)
  let E_raw : ℝ := c25 * alpha_X ^ d_eff *
    ((c2 + 1) * Real.log n ^ 2 * (n : ℝ) ^ tau) ^ d_eff *
    ((c1 + 1) * Real.log n ^ 2) ^ ((L - 1) * d_eff) *
    (max 1 ((c1 + 1) * Real.log n ^ 2 * (n : ℝ) ^ kappa) /
      (c4 * Real.log n * min (u₀ n / 80) (1 / 2))) ^ ((d_eff : ℝ) / k) + c26
  have hE_raw_nn : 0 ≤ E_raw := by dsimp [E_raw]; positivity
  have hE_le : E_raw ≤ (n : ℝ) ^ (tau * (d_eff : ℝ) + 3 * eps / 8) := by
    have hpow_A : ((c2 + 1) * Real.log n ^ 2 * (n : ℝ) ^ tau) ^ d_eff =
        (c2 + 1) ^ d_eff * Real.log n ^ (2 * d_eff) * (n : ℝ) ^ (tau * (d_eff : ℝ)) := by
      rw [mul_pow, mul_pow, ← pow_mul, ← Real.rpow_natCast ((n : ℝ) ^ tau) d_eff,
        ← Real.rpow_mul hn_pos.le]
    have hpow_B : ((c1 + 1) * Real.log n ^ 2) ^ ((L - 1) * d_eff) =
        (c1 + 1) ^ ((L - 1) * d_eff) * Real.log n ^ (2 * ((L - 1) * d_eff)) := by
      rw [mul_pow, ← pow_mul]
    have hlog_pow : Real.log n ^ (2 * d_eff) * Real.log n ^ (2 * ((L - 1) * d_eff)) *
        Real.log n ^ 2 = Real.log n ^ k_exp := by
      dsimp [k_exp]; rw [← pow_add, ← pow_add]
    have hntd_ge1 : 1 ≤ (n : ℝ) ^ (tau * (d_eff : ℝ) + eps / 4) :=
      Real.one_le_rpow hn_ge1 (by positivity)
    calc E_raw
        ≤ c25 * alpha_X ^ d_eff *
            ((c2 + 1) * Real.log n ^ 2 * (n : ℝ) ^ tau) ^ d_eff *
            ((c1 + 1) * Real.log n ^ 2) ^ ((L - 1) * d_eff) *
            ((C_1 * Real.log n ^ 2) * (n : ℝ) ^ (eps / 4)) + c26 := by dsimp [E_raw]; gcongr
      _ = (C_E * Real.log n ^ k_exp) * (n : ℝ) ^ (tau * (d_eff : ℝ) + eps / 4) + c26 := by
            rw [hpow_A, hpow_B, Real.rpow_add hn_pos]
            dsimp [C_E]
            rw [← hlog_pow]; ring
      _ ≤ (C_E * Real.log n ^ k_exp + c26) * (n : ℝ) ^ (tau * (d_eff : ℝ) + eps / 4) := by
            linarith [le_mul_of_one_le_right hc26.le hntd_ge1]
      _ ≤ (n : ℝ) ^ (eps / 8) * (n : ℝ) ^ (tau * (d_eff : ℝ) + eps / 4) :=
            mul_le_mul_of_nonneg_right hCE (by positivity)
      _ = (n : ℝ) ^ (tau * (d_eff : ℝ) + 3 * eps / 8) := by
            rw [← Real.rpow_add hn_pos]; congr 1; ring
  have hcov_le_M : (c24 / min (u₀ n / 80) (1 / 2)) ^ E_raw ≤ M_cov n :=
    (Real.rpow_le_rpow (by positivity) hbase_le hE_raw_nn).trans
      (Real.rpow_le_rpow_of_exponent_le h80_ge1 hE_le)
  have hMcov_exp :
      (14 * 5136 / (n : ℝ)) * M_cov n * Real.exp (-(n : ℝ) * u₀ n / 5136) ≤ 1 / (n : ℝ) := by
    have hM_eq : M_cov n =
        Real.exp (Real.log (80 * max c24 1 * (n : ℝ)) *
          (n : ℝ) ^ (tau * (d_eff : ℝ) + 3 * eps / 8)) := by
      dsimp [M_cov]
      rw [Real.rpow_def_of_pos (by positivity), mul_comm]
    have hlog_exp_le :
        Real.log (80 * max c24 1 * (n : ℝ)) * (n : ℝ) ^ (tau * (d_eff : ℝ) + 3 * eps / 8) ≤
          (n : ℝ) ^ (tau * (d_eff : ℝ) + eps / 2) / 10272 := by
      calc Real.log (80 * max c24 1 * (n : ℝ)) * (n : ℝ) ^ (tau * (d_eff : ℝ) + 3 * eps / 8)
          ≤ (n : ℝ) ^ (eps / 16) * (n : ℝ) ^ (tau * (d_eff : ℝ) + 3 * eps / 8) :=
            mul_le_mul_of_nonneg_right hlb (by positivity)
        _ = (n : ℝ) ^ (tau * (d_eff : ℝ) + 7 * eps / 16) := by
            rw [← Real.rpow_add hn_pos]; congr 1; ring
        _ = (1 * (n : ℝ) ^ (tau * (d_eff : ℝ) + 7 * eps / 16)) := (one_mul _).symm
        _ ≤ (((n : ℝ) ^ (eps / 16) / 10272) * (n : ℝ) ^ (tau * (d_eff : ℝ) + 7 * eps / 16)) := by
            refine mul_le_mul_of_nonneg_right ((one_le_div (by norm_num)).mpr h10272_n)
              (by positivity)
        _ = (n : ℝ) ^ (tau * (d_eff : ℝ) + eps / 2) / 10272 := by
            rw [div_mul_eq_mul_div, ← Real.rpow_add hn_pos]; congr 2; ring
    have hnu0 : -(n : ℝ) * u₀ n / 5136 = -(n : ℝ) ^ (tau * (d_eff : ℝ) + eps / 2) / 5136 := by
      dsimp [u₀]
      rw [show -(n : ℝ) * ((n : ℝ) ^ (tau * (d_eff : ℝ) + eps / 2) / (n : ℝ)) / 5136 =
          -(n : ℝ) ^ (tau * (d_eff : ℝ) + eps / 2) * ((n : ℝ) / (n : ℝ)) / 5136 by ring,
        div_self hn_pos.ne', mul_one]
    have hexp_prod : M_cov n * Real.exp (-(n : ℝ) * u₀ n / 5136) ≤
        Real.exp (-(1 / 10272 : ℝ) * (n : ℝ) ^ (eps / 2)) := by
      rw [hM_eq, ← Real.exp_add, hnu0]
      refine Real.exp_le_exp.mpr ?_
      have hsub : Real.log (80 * max c24 1 * (n : ℝ)) *
            (n : ℝ) ^ (tau * (d_eff : ℝ) + 3 * eps / 8) +
            -(n : ℝ) ^ (tau * (d_eff : ℝ) + eps / 2) / 5136 ≤
          -(n : ℝ) ^ (tau * (d_eff : ℝ) + eps / 2) / 10272 := by linarith only [hlog_exp_le]
      have htd_rpow : (n : ℝ) ^ (eps / 2) ≤ (n : ℝ) ^ (tau * (d_eff : ℝ) + eps / 2) :=
        Real.rpow_le_rpow_of_exponent_le hn_ge1 (by linarith only [htd_nn])
      linarith only [hsub, htd_rpow]
    have h14_div : 14 * 5136 / (n : ℝ) ≤ 1 := (div_le_one hn_pos).mpr h14n
    have hexp_inv : Real.exp (-(1 / 10272 : ℝ) * (n : ℝ) ^ (eps / 2)) ≤ 1 / (n : ℝ) := by
      simpa using hexp_n
    calc (14 * 5136 / (n : ℝ)) * M_cov n * Real.exp (-(n : ℝ) * u₀ n / 5136)
        = (14 * 5136 / (n : ℝ)) * (M_cov n * Real.exp (-(n : ℝ) * u₀ n / 5136)) := by ring
      _ ≤ 1 * (1 / (n : ℝ)) :=
          mul_le_mul h14_div (hexp_prod.trans hexp_inv) (by positivity) zero_le_one
      _ = 1 / (n : ℝ) := one_mul _
  have hc4_u₀ : (c4 * Real.log n) ^ 2 * (u₀ n + 1 / (n : ℝ)) ≤
      2 * ((n : ℝ) ^ (tau * (d_eff : ℝ) + eps) / (n : ℝ)) := by
    have h1 : (1 : ℝ) ≤ (n : ℝ) ^ (tau * (d_eff : ℝ) + eps / 2) :=
      Real.one_le_rpow hn_ge1 (by positivity)
    have hsum : u₀ n + 1 / (n : ℝ) ≤ 2 * u₀ n := by
      dsimp [u₀]; linarith [div_le_div_of_nonneg_right h1 hn_pos.le]
    calc (c4 * Real.log n) ^ 2 * (u₀ n + 1 / (n : ℝ))
        ≤ (n : ℝ) ^ (eps / 2) * (2 * u₀ n) :=
          mul_le_mul hc4sq hsum (by positivity) (by positivity)
      _ = 2 * (((n : ℝ) ^ (eps / 2) * (n : ℝ) ^ (tau * (d_eff : ℝ) + eps / 2)) / (n : ℝ)) := by
          dsimp [u₀]; ring
      _ = 2 * ((n : ℝ) ^ (tau * (d_eff : ℝ) + eps) / (n : ℝ)) := by
          rw [← Real.rpow_add hn_pos]; congr 3; ring
  have hbad_div : 3 * (c4 * Real.log n + |M_m|) ^ 2 / (n : ℝ) ≤
      (n : ℝ) ^ (tau * (d_eff : ℝ) + eps) / (n : ℝ) := by
    have hrpow : (n : ℝ) ^ (eps / 2) ≤ (n : ℝ) ^ (tau * (d_eff : ℝ) + eps) :=
      Real.rpow_le_rpow_of_exponent_le hn_ge1 (by linarith only [htd_nn, heps])
    exact div_le_div_of_nonneg_right (hbad.trans hrpow) hn_pos.le
  have hc4_div : (c4 * Real.log n) ^ 2 * (1 / (n : ℝ)) ≤
      (n : ℝ) ^ (tau * (d_eff : ℝ) + eps) / (n : ℝ) := by
    have hrpow : (n : ℝ) ^ (eps / 2) ≤ (n : ℝ) ^ (tau * (d_eff : ℝ) + eps) :=
      Real.rpow_le_rpow_of_exponent_le hn_ge1 (by linarith only [htd_nn, heps])
    rw [mul_one_div]
    exact div_le_div_of_nonneg_right (hc4sq.trans hrpow) hn_pos.le
  exact ⟨hu₀_pos, hMcov_nn, hc4_log, hAn_ge1, hBn_ge1, hCn_ge1, hcov_le_M, hMcov_exp,
    hc4_u₀, hbad_div, hc4_div⟩

/-- Extends an asymptotic bound `f n ≤ C' * rhs n` (`∀ᶠ n in atTop`) to all `1 ≤ n` whenever
`f n ≤ bound n` and `b_min ≤ rhs n` hold for `1 ≤ n < N₀` (taking `rhs n ≥ (n : ℝ)⁻¹` or similar
positive lower bound). -/
theorem boost_eventually_to_all_pos {f rhs : ℕ → ℝ} {C' : ℝ} (hC' : 0 < C')
    (hf_ev : ∀ᶠ n : ℕ in atTop, f n ≤ C' * rhs n)
    (hrhs_nn : ∀ n : ℕ, 1 ≤ n → 0 ≤ rhs n)
    (hfin : ∀ N₀ : ℕ, ∃ M : ℝ, 0 ≤ M ∧ ∀ n : ℕ, 1 ≤ n → n < N₀ → f n ≤ M * rhs n) :
    ∃ C > (0 : ℝ), ∀ n : ℕ, 1 ≤ n → f n ≤ C * rhs n := by
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hf_ev
  obtain ⟨M, hM_nn, hM⟩ := hfin N₀
  refine ⟨max C' M, lt_of_lt_of_le hC' (le_max_left _ _), fun n hn ↦ ?_⟩
  rcases lt_or_ge n N₀ with hlt | hge
  · exact (hM n hn hlt).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (hrhs_nn n hn))
  · exact (hN₀ n hge).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (hrhs_nn n hn))

end CoveringRateBounds

end Papers.arxiv_2210_01443

end
