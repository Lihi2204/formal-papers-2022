module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Moumanti Podder, Dhruv Bhasin,
   "Combinatorial games on Galton-Watson trees involving several-generation-jump moves",
   arXiv:2205.02124 (v3), https://arxiv.org/abs/2205.02124, DOI:
   https://doi.org/10.2140/cnt.2024.13.1. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_02124.TreeProbabilities

import TauCeti.Probability.Distributions.Poisson.Basic

/-!
# Expected Duration of $k$-Jump Normal Galton–Watson Games

Formalizes the expected optimal duration $\mathbb{E}[T]$ of $k$-jump normal combinatorial games on
rooted Galton–Watson trees $\mathcal{T}_\mu$ for arbitrary offspring probability measures $\mu$ on
$\mathbb{N}$ satisfying $0 < \mu(\{0\}) < 1$ (without finite offspring-mean assumptions):

1. **Expected normal duration & tail-sum / integrability bridge**: `expectedNormalDuration`,
   `expectedNormalDuration_def`, `expectedNormalDuration_pos`,
   `expectedNormalDuration_eq_tsum_ndIn`, `expectedNormalDuration_eq_ofReal_tsum_ndIn_of_summable`,
   `expectedNormalDuration_lt_top_of_summable`, `ae_normalDuration_ne_top_of_lt_top`,
   `integrable_normalDuration_of_lt_top`, `ae_normalDuration_ne_top_of_summable`,
   `integrable_normalDuration_of_summable`, `integral_normalDuration_eq_tsum_ndIn_of_summable`.
2. **General-$k$ finite-expectation theorem**: `summable_ndIn_of_max_deriv_lt_one`,
   `expectedNormalDuration_lt_top_of_max_deriv_lt_one`,
   `integrable_normalDuration_of_max_deriv_lt_one`.
3. **Explicit $k = 2, 3$ derivative identities & finite-expectation theorems**:
   `deriv_jumpF_two`, `deriv_jumpNormalMap_two`, `deriv_jumpNormalMap_two_lt_sq`,
   `expectedNormalDuration_lt_top_two`, `integrable_normalDuration_two`,
   `deriv_jumpF_three`, `deriv_pgf_jumpNormalComb_three_zero`,
   `deriv_pgf_jumpNormalComb_three_one`, `deriv_jumpNormalMap_three`,
   `deriv_jumpNormalMap_three_lt_sq`, `expectedNormalDuration_lt_top_three`,
   `integrable_normalDuration_three`.
4. **Joint intended-domain non-vacuity witness**: `expectedNormalDuration_nonvacuous_poisson`,
   `expectedNormalDuration_nonvacuous_poisson_two_three`.

## Source correspondence

`Paper_draft_after_RSA_review.tex` (`arXiv:2205.02124v3`):
Theorem `\ref{main:avg_dur}` (L310--312) and `\S 10` (`\label{sec:avg_dur}`, L1136--1182).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2205_02124

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

/-! ### 1. Expected normal duration, tail-sum formula, and integrability bridge -/

section TailSumAndIntegrability

/-- Expected optimal duration $\mathbb{E}[T]$ of the $k$-jump normal game starting from the
root `[]` under `gwTreeMeasure μ`, valued in $\mathbb{R}_{\ge 0}^\infty$. -/
noncomputable def expectedNormalDuration (μ : Measure ℕ) (k : ℕ) : ℝ≥0∞ :=
  ∫⁻ ω, (normalDuration ω k [] : ℝ≥0∞) ∂gwTreeMeasure μ

/-- Definitional unfolding of `expectedNormalDuration`. -/
theorem expectedNormalDuration_def (μ : Measure ℕ) (k : ℕ) :
    expectedNormalDuration μ k = ∫⁻ ω, (normalDuration ω k [] : ℝ≥0∞) ∂gwTreeMeasure μ := rfl

private lemma enat_toENNReal_eq_tsum_ite (d : ℕ∞) :
    (d : ℝ≥0∞) = ∑' n : ℕ, if ((n + 1 : ℕ) : ℕ∞) ≤ d then (1 : ℝ≥0∞) else 0 := by
  cases d with
  | top =>
    simp only [ENat.toENNReal_top, le_top, ↓reduceIte]
    exact (ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero).symm
  | coe m =>
    simp only [ENat.toENNReal_coe, Nat.cast_le]
    rw [tsum_eq_sum (s := Finset.range m) fun n hn ↦ by
      simp only [Finset.mem_range, not_lt] at hn
      exact ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]
    rw [Finset.sum_congr rfl fun n hn ↦ by
      simp only [Finset.mem_range] at hn
      exact ite_eq_left_iff.mpr fun h ↦ absurd (by omega) h]
    simp

private lemma normalDuration_toENNReal_eq_tsum_indicator (k : ℕ) (ω : List ℕ → ℕ) :
    (normalDuration ω k [] : ℝ≥0∞) =
      ∑' n : ℕ, {ω' | [] ∈ normalDrawIn ω' k (n + 1)}.indicator 1 ω := by
  rw [enat_toENNReal_eq_tsum_ite]
  refine tsum_congr fun n ↦ ?_
  by_cases h : [] ∈ normalDrawIn ω k (n + 1)
  · have hle : ((n + 1 : ℕ) : ℕ∞) ≤ normalDuration ω k [] :=
      (le_normalDuration_iff_mem_normalDrawIn ω k (n + 1) []).mpr h
    rw [Set.indicator_of_mem (show ω ∈ {ω' | [] ∈ normalDrawIn ω' k (n + 1)} from h), Pi.one_apply]
    exact ite_eq_left_iff.mpr fun hnot ↦ absurd hle hnot
  · have hnot : ¬ ((n + 1 : ℕ) : ℕ∞) ≤ normalDuration ω k [] := by
      rwa [le_normalDuration_iff_mem_normalDrawIn]
    rw [Set.indicator_of_notMem (show ω ∉ {ω' | [] ∈ normalDrawIn ω' k (n + 1)} from h)]
    exact ite_eq_right_iff.mpr fun hle ↦ absurd hle hnot

private lemma measurable_normalDuration_toENNReal (k : ℕ) :
    Measurable (fun ω : List ℕ → ℕ ↦ (normalDuration ω k [] : ℝ≥0∞)) := by
  simp_rw [normalDuration_toENNReal_eq_tsum_indicator]
  exact Measurable.tsum fun n ↦
    measurable_const.indicator (measurableSet_mem_normalDrawIn k (n + 1) [])

private lemma enat_toNat_cast_eq_toReal (d : ℕ∞) :
    ((d.toNat : ℝ)) = ((d : ℝ≥0∞)).toReal := by
  cases d <;> simp

/-- Tail-sum identity $\mathbb{E}[T] = \sum_{n=0}^\infty \mathbb{P}(\phi \in \ND_k^{(n+1)})
= \sum_{n=0}^\infty \nd_k^{(n+1)}$ for the $k$-jump normal game on a Galton–Watson tree. -/
theorem expectedNormalDuration_eq_tsum_ndIn (μ : Measure ℕ) [IsProbabilityMeasure μ] (k : ℕ) :
    expectedNormalDuration μ k = ∑' n : ℕ, ENNReal.ofReal (ndIn μ k (n + 1)) := by
  rw [expectedNormalDuration_def]
  simp_rw [normalDuration_toENNReal_eq_tsum_indicator]
  rw [lintegral_tsum (f := fun n ω ↦ {ω' | [] ∈ normalDrawIn ω' k (n + 1)}.indicator 1 ω)
    fun n ↦ (measurable_const.indicator (measurableSet_mem_normalDrawIn k (n + 1) [])).aemeasurable]
  refine tsum_congr fun n ↦ ?_
  rw [lintegral_indicator_one (measurableSet_mem_normalDrawIn k (n + 1) []), ndIn_def,
    measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]

/-- For $k \ge 1$ and any offspring probability measure $\mu$ with $\mu(\{0\}) < 1$, the expected
normal duration is strictly positive. -/
theorem expectedNormalDuration_pos (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hμ0_lt : μ.real {0} < 1) {k : ℕ} (hk : 1 ≤ k) :
    0 < expectedNormalDuration μ k := by
  rw [expectedNormalDuration_eq_tsum_ndIn]
  refine lt_of_lt_of_le ?_ (le_tsum (fun n : ℕ ↦ ENNReal.ofReal (ndIn μ k (n + 1))) 0)
  rw [ndIn_one μ hk, ENNReal.ofReal_pos]
  linarith

/-- When $\sum_{n=0}^\infty \nd_k^{(n+1)}$ is summable, `expectedNormalDuration μ k` equals
`ENNReal.ofReal (∑' n : ℕ, ndIn μ k (n + 1))`. -/
theorem expectedNormalDuration_eq_ofReal_tsum_ndIn_of_summable (μ : Measure ℕ)
    [IsProbabilityMeasure μ] {k : ℕ} (hsum : Summable (fun n : ℕ ↦ ndIn μ k (n + 1))) :
    expectedNormalDuration μ k = ENNReal.ofReal (∑' n : ℕ, ndIn μ k (n + 1)) := by
  rw [expectedNormalDuration_eq_tsum_ndIn, ENNReal.ofReal_tsum_of_nonneg
    (fun n ↦ by rw [ndIn_def]; exact measureReal_nonneg) hsum]

/-- When $\sum_{n=0}^\infty \nd_k^{(n+1)}$ is summable, `expectedNormalDuration μ k < ⊤`. -/
theorem expectedNormalDuration_lt_top_of_summable (μ : Measure ℕ) [IsProbabilityMeasure μ]
    {k : ℕ} (hsum : Summable (fun n : ℕ ↦ ndIn μ k (n + 1))) :
    expectedNormalDuration μ k < ⊤ := by
  rw [expectedNormalDuration_eq_ofReal_tsum_ndIn_of_summable μ hsum]
  exact ENNReal.ofReal_lt_top

/-- Finite expected duration implies almost-sure finiteness of `normalDuration ω k []`. -/
theorem ae_normalDuration_ne_top_of_lt_top (μ : Measure ℕ) {k : ℕ}
    (hlt : expectedNormalDuration μ k < ⊤) :
    ∀ᵐ ω ∂gwTreeMeasure μ, normalDuration ω k [] ≠ ⊤ := by
  have hae := ae_lt_top (measurable_normalDuration_toENNReal k) hlt.ne
  filter_upwards [hae] with ω hω
  exact ENat.toENNReal_ne_top.mp hω.ne

/-- Finite expected duration implies integrability of the cast duration
`ω ↦ ((normalDuration ω k []).toNat : ℝ)`. -/
theorem integrable_normalDuration_of_lt_top (μ : Measure ℕ) {k : ℕ}
    (hlt : expectedNormalDuration μ k < ⊤) :
    Integrable (fun ω ↦ ((normalDuration ω k [] : ℕ∞).toNat : ℝ)) (gwTreeMeasure μ) := by
  simp_rw [enat_toNat_cast_eq_toReal]
  exact integrable_toReal_of_lintegral_ne_top
    (measurable_normalDuration_toENNReal k).aemeasurable hlt.ne

/-- Summability of `n ↦ ndIn μ k (n + 1)` implies almost-sure finiteness of
`normalDuration ω k []`. -/
theorem ae_normalDuration_ne_top_of_summable (μ : Measure ℕ) [IsProbabilityMeasure μ] {k : ℕ}
    (hsum : Summable (fun n : ℕ ↦ ndIn μ k (n + 1))) :
    ∀ᵐ ω ∂gwTreeMeasure μ, normalDuration ω k [] ≠ ⊤ :=
  ae_normalDuration_ne_top_of_lt_top μ (expectedNormalDuration_lt_top_of_summable μ hsum)

/-- Summability of `n ↦ ndIn μ k (n + 1)` implies integrability of the cast duration
`ω ↦ ((normalDuration ω k []).toNat : ℝ)`. -/
theorem integrable_normalDuration_of_summable (μ : Measure ℕ) [IsProbabilityMeasure μ] {k : ℕ}
    (hsum : Summable (fun n : ℕ ↦ ndIn μ k (n + 1))) :
    Integrable (fun ω ↦ ((normalDuration ω k [] : ℕ∞).toNat : ℝ)) (gwTreeMeasure μ) :=
  integrable_normalDuration_of_lt_top μ (expectedNormalDuration_lt_top_of_summable μ hsum)

/-- Under summability of `n ↦ ndIn μ k (n + 1)`, the Bochner integral of the cast duration equals
`∑' n : ℕ, ndIn μ k (n + 1)`. -/
theorem integral_normalDuration_eq_tsum_ndIn_of_summable (μ : Measure ℕ)
    [IsProbabilityMeasure μ] {k : ℕ} (hsum : Summable (fun n : ℕ ↦ ndIn μ k (n + 1))) :
    ∫ ω, ((normalDuration ω k [] : ℕ∞).toNat : ℝ) ∂gwTreeMeasure μ =
      ∑' n : ℕ, ndIn μ k (n + 1) := by
  simp_rw [enat_toNat_cast_eq_toReal]
  have hae := ae_lt_top (measurable_normalDuration_toENNReal k)
    (expectedNormalDuration_lt_top_of_summable μ hsum).ne
  rw [integral_toReal (measurable_normalDuration_toENNReal k).aemeasurable hae]
  change (expectedNormalDuration μ k).toReal = _
  rw [expectedNormalDuration_eq_ofReal_tsum_ndIn_of_summable μ hsum,
    ENNReal.toReal_ofReal (tsum_nonneg fun n ↦ by rw [ndIn_def]; exact measureReal_nonneg)]

end TailSumAndIntegrability

/-! ### 2. General-`k` finite expected duration theorem -/

section GeneralK

private lemma summable_of_step_two_geometric {a : ℕ → ℝ} {N : ℕ} {ρ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (ha0 : ∀ n, 0 ≤ a n)
    (hstep : ∀ n ≥ N, a (n + 2) ≤ ρ * a n) : Summable a := by
  have heven : ∀ m : ℕ, a (N + 2 * m) ≤ ρ ^ m * a N := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [show N + 2 * (m + 1) = (N + 2 * m) + 2 by omega, pow_succ', mul_assoc]
      exact (hstep (N + 2 * m) (by omega)).trans (mul_le_mul_of_nonneg_left ih hρ0)
  have hodd : ∀ m : ℕ, a (N + 2 * m + 1) ≤ ρ ^ m * a (N + 1) := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [show N + 2 * (m + 1) + 1 = (N + 2 * m + 1) + 2 by omega, pow_succ', mul_assoc]
      exact (hstep (N + 2 * m + 1) (by omega)).trans (mul_le_mul_of_nonneg_left ih hρ0)
  have hgeom : Summable (fun m : ℕ ↦ ρ ^ m) := summable_geometric_of_lt_one hρ0 hρ1
  have hshift : Summable (fun t : ℕ ↦ a (N + t)) := by
    refine summable_of_sum_range_le (fun t ↦ ha0 (N + t))
      (c := (∑' m : ℕ, ρ ^ m) * (a N + a (N + 1))) fun M ↦ ?_
    have hsplit : ∑ t ∈ Finset.range M, a (N + t) ≤
        ∑ m ∈ Finset.range M, (a (N + 2 * m) + a (N + 2 * m + 1)) := by
      have heq_dbl : ∀ K : ℕ, ∑ t ∈ Finset.range (2 * K), a (N + t) =
          ∑ m ∈ Finset.range K, (a (N + 2 * m) + a (N + 2 * m + 1)) := fun K ↦ by
        induction K with
        | zero => simp
        | succ K ih =>
          rw [show 2 * (K + 1) = 2 * K + 1 + 1 by omega, Finset.sum_range_succ,
            Finset.sum_range_succ, Finset.sum_range_succ, ih, add_assoc]
          ring_nf
      have hle_dbl : ∑ t ∈ Finset.range M, a (N + t) ≤
          ∑ t ∈ Finset.range (2 * M), a (N + t) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) fun _ _ _ ↦ ha0 _
      exact hle_dbl.trans_eq (heq_dbl M)
    have hsum_le : ∑ m ∈ Finset.range M, (a (N + 2 * m) + a (N + 2 * m + 1)) ≤
        ∑ m ∈ Finset.range M, ρ ^ m * (a N + a (N + 1)) := by
      refine Finset.sum_le_sum fun m _ ↦ ?_
      linarith [heven m, hodd m]
    have hgeom_le : ∑ m ∈ Finset.range M, ρ ^ m ≤ ∑' m : ℕ, ρ ^ m :=
      hgeom.sum_le_tsum (Finset.range M) fun _ _ ↦ pow_nonneg hρ0 _
    calc ∑ t ∈ Finset.range M, a (N + t)
        ≤ ∑ m ∈ Finset.range M, ρ ^ m * (a N + a (N + 1)) := hsplit.trans hsum_le
      _ = (∑ m ∈ Finset.range M, ρ ^ m) * (a N + a (N + 1)) := (Finset.sum_mul _ _ _).symm
      _ ≤ (∑' m : ℕ, ρ ^ m) * (a N + a (N + 1)) :=
          mul_le_mul_of_nonneg_right hgeom_le (add_nonneg (ha0 N) (ha0 (N + 1)))
  exact (summable_nat_add_iff N).mp (hshift.congr fun t ↦ by rw [Nat.add_comm])

/-- When $\nl_k = c_k$ and $\max\{H'_k(c_k), |F'_k(c_k)|\} < 1$, the sequence
$n \mapsto \nd_k^{(n+1)}$ is summable. -/
theorem summable_ndIn_of_max_deriv_lt_one (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hμ0 : 0 < μ.real {0}) (hμ0_lt : μ.real {0} < 1) {k : ℕ} (hk : 1 ≤ k)
    (hnl : nl μ k = jumpFixedPt μ k)
    (hmax : max (deriv (jumpNormalMap μ k) (jumpFixedPt μ k))
      |deriv (jumpF μ k) (jumpFixedPt μ k)| < 1) :
    Summable (fun n : ℕ ↦ ndIn μ k (n + 1)) := by
  set c := jumpFixedPt μ k
  have hnd0 : nd μ k = 0 := by
    have hnot : ¬ 0 < nd μ k := by
      rw [nd_pos_iff_nl_lt_jumpFixedPt μ hμ0 hμ0_lt hk, hnl]; exact lt_irrefl c
    exact le_antisymm (not_lt.mp hnot) (by rw [nd_def]; exact measureReal_nonneg)
  have hnw_eq : nw μ k = 1 - c := by linarith [nl_add_nw_add_nd μ k, hnl, hnd0]
  have hndIn_eq : ∀ n : ℕ,
      ndIn μ k (n + 1) = (nw μ k - nwIn μ k (n + 1)) + (nl μ k - nlIn μ k (n + 1)) := fun n ↦ by
    linarith [nlIn_add_nwIn_add_ndIn μ k (n + 1), nl_add_nw_add_nd μ k, hnd0]
  by_cases hex : ∃ N : ℕ, nlIn μ k N = c
  · obtain ⟨N, hN⟩ := hex
    refine summable_of_ne_finset_zero (s := Finset.range N) fun n hn ↦ ?_
    simp only [Finset.mem_range, not_lt] at hn
    have h_eq : ∀ m ≥ N, nlIn μ k m = c := fun m hm ↦
      le_antisymm (nlIn_le_jumpFixedPt μ hμ0 hμ0_lt hk m)
        (hN ▸ nlIn_mono μ k hm)
    rw [hndIn_eq n, hnl, hnw_eq, h_eq (n + 1) (by omega), nwIn_succ μ hk n, h_eq n hn,
      jumpF_jumpFixedPt_eq μ hμ0 hμ0_lt k]
    ring
  · push Not at hex
    have hlt_seq : ∀ n : ℕ, nlIn μ k n < c := fun n ↦
      lt_of_le_of_ne (nlIn_le_jumpFixedPt μ hμ0 hμ0_lt hk n) (hex n)
    have hc_pos : 0 < c := jumpFixedPt_pos μ hμ0 hμ0_lt k
    have hc_lt : c < jumpFixedPt μ (k - 1) :=
      jumpFixedPt_strictAnti μ hμ0 hμ0_lt (by omega : k - 1 < k)
    have hc_Ioc : c ∈ Ioc 0 (jumpFixedPt μ (k - 1)) := ⟨hc_pos, hc_lt.le⟩
    have hdH : DifferentiableAt ℝ (jumpNormalMap μ k) c :=
      ((differentiableOn_jumpNormalMap μ hμ0 hμ0_lt hk) c hc_Ioc).differentiableAt
        (Ioc_mem_nhds hc_pos hc_lt)
    have hdF : DifferentiableAt ℝ (jumpF μ k) c :=
      jumpF_differentiableAt μ hμ0 hμ0_lt k hc_Ioc
    set γ := max (deriv (jumpNormalMap μ k) c) |deriv (jumpF μ k) c|
    have hγ_nn : 0 ≤ γ := (abs_nonneg _).trans (le_max_right _ _)
    set ρ : ℝ := (γ + 1) / 2
    have hρ0 : 0 < ρ := by dsimp [ρ]; linarith
    have hρ1 : ρ < 1 := by dsimp [ρ]; linarith
    have hγ_lt : γ < ρ := by dsimp [ρ]; linarith
    have hdH_lt : deriv (jumpNormalMap μ k) c < ρ := (le_max_left _ _).trans_lt hγ_lt
    have hdF_gt : -ρ < deriv (jumpF μ k) c := by
      have habs : |deriv (jumpF μ k) c| < ρ := (le_max_right _ _).trans_lt hγ_lt
      linarith [(abs_lt.mp habs).1]
    have htend_lt : Tendsto (nlIn μ k) atTop (𝓝[<] c) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (hnl ▸ tendsto_nlIn μ k)
        (Eventually.of_forall hlt_seq)
    have hevH : ∀ᶠ n in atTop, slope (jumpNormalMap μ k) c (nlIn μ k n) < ρ :=
      ((hdH.hasDerivAt.tendsto_slope.mono_left (nhdsLT_le_nhdsNE c)).comp htend_lt).eventually
        (gt_mem_nhds hdH_lt)
    have hevF : ∀ᶠ n in atTop, -ρ < slope (jumpF μ k) c (nlIn μ k n) :=
      ((hdF.hasDerivAt.tendsto_slope.mono_left (nhdsLT_le_nhdsNE c)).comp htend_lt).eventually
        (lt_mem_nhds hdF_gt)
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hevH.and hevF)
    have hstep_l : ∀ n ≥ N, c - nlIn μ k (n + 2) ≤ ρ * (c - nlIn μ k n) := fun n hn ↦ by
      have hslope := (hN n hn).1
      rw [slope_def_field, jumpNormalMap_jumpFixedPt_eq μ hμ0 hμ0_lt hk,
        div_lt_iff_of_neg (sub_neg.mpr (hlt_seq n))] at hslope
      rw [nlIn_add_two μ hk n]
      linarith
    have hstep_w : ∀ n ≥ N, nw μ k - nwIn μ k (n + 1) ≤ ρ * (c - nlIn μ k n) := fun n hn ↦ by
      have hslope := (hN n hn).2
      rw [slope_def_field, jumpF_jumpFixedPt_eq μ hμ0 hμ0_lt k,
        lt_div_iff_of_neg (sub_neg.mpr (hlt_seq n))] at hslope
      rw [hnw_eq, nwIn_succ μ hk n]
      linarith
    have hsum_a : Summable (fun n ↦ c - nlIn μ k n) :=
      summable_of_step_two_geometric hρ0.le hρ1 (fun n ↦ sub_nonneg.mpr (hlt_seq n).le) hstep_l
    have hsum_a1 : Summable (fun n ↦ c - nlIn μ k (n + 1)) :=
      (summable_nat_add_iff 1).mpr hsum_a
    have hsum_w_shift : Summable (fun n ↦ nw μ k - nwIn μ k (N + n + 1)) := by
      refine (((summable_nat_add_iff N).mpr hsum_a |>.mul_left ρ).congr
        fun n ↦ by rw [Nat.add_comm N n]).of_nonneg_of_le
        (fun n ↦ sub_nonneg.mpr (nwIn_le_nw μ k _)) fun n ↦ hstep_w (N + n) (by omega)
    have hsum_w : Summable (fun n ↦ nw μ k - nwIn μ k (n + 1)) := by
      rw [← summable_nat_add_iff N]
      simpa only [show ∀ n : ℕ, n + N + 1 = N + n + 1 from fun n ↦ by omega] using hsum_w_shift
    have hsum_eq : (fun n : ℕ ↦ ndIn μ k (n + 1)) =
        fun n : ℕ ↦ (nw μ k - nwIn μ k (n + 1)) + (c - nlIn μ k (n + 1)) := by
      ext n; rw [hndIn_eq n, hnl]
    rw [hsum_eq]
    exact hsum_w.add hsum_a1

/-- Under $\nl_k = c_k$ and $\max\{H'_k(c_k), |F'_k(c_k)|\} < 1$, the expected duration of the
$k$-jump normal game is finite (`expectedNormalDuration μ k < ⊤`). -/
theorem expectedNormalDuration_lt_top_of_max_deriv_lt_one (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hμ0 : 0 < μ.real {0}) (hμ0_lt : μ.real {0} < 1) {k : ℕ} (hk : 1 ≤ k)
    (hnl : nl μ k = jumpFixedPt μ k)
    (hmax : max (deriv (jumpNormalMap μ k) (jumpFixedPt μ k))
      |deriv (jumpF μ k) (jumpFixedPt μ k)| < 1) :
    expectedNormalDuration μ k < ⊤ :=
  expectedNormalDuration_lt_top_of_summable μ
    (summable_ndIn_of_max_deriv_lt_one μ hμ0 hμ0_lt hk hnl hmax)

/-- Under $\nl_k = c_k$ and $\max\{H'_k(c_k), |F'_k(c_k)|\} < 1$, the cast duration
`ω ↦ ((normalDuration ω k []).toNat : ℝ)` is integrable with respect to `gwTreeMeasure μ`. -/
theorem integrable_normalDuration_of_max_deriv_lt_one (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hμ0 : 0 < μ.real {0}) (hμ0_lt : μ.real {0} < 1) {k : ℕ} (hk : 1 ≤ k)
    (hnl : nl μ k = jumpFixedPt μ k)
    (hmax : max (deriv (jumpNormalMap μ k) (jumpFixedPt μ k))
      |deriv (jumpF μ k) (jumpFixedPt μ k)| < 1) :
    Integrable (fun ω ↦ ((normalDuration ω k [] : ℕ∞).toNat : ℝ)) (gwTreeMeasure μ) :=
  integrable_normalDuration_of_lt_top μ
    (expectedNormalDuration_lt_top_of_max_deriv_lt_one μ hμ0 hμ0_lt hk hnl hmax)

end GeneralK

/-! ### 3. Explicit derivative formulas and finite expected duration for `k = 2, 3` -/

section SharedDerivativeHelpers

private lemma hasDerivAt_pgf_jumpNormalComb (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hμ0 : 0 < μ.real {0}) (hμ0_lt : μ.real {0} < 1) {k j i : ℕ} (hk : 1 ≤ k)
    (hj1 : 1 ≤ j) (hjk : j ≤ k) (hi : i ≤ k - j) {x d : ℝ}
    (hx : x ∈ Ioc 0 (jumpFixedPt μ (k - 1)))
    (hd : HasDerivAt (fun t ↦ jumpNormalComb μ j (jumpFVec μ k j i t)) d x) :
    HasDerivAt (fun t ↦ TauCeti.Probability.pgf id μ (jumpNormalComb μ j (jumpFVec μ k j i t)))
      (deriv (TauCeti.Probability.pgf id μ) (jumpNormalComb μ j (jumpFVec μ k j i x)) * d)
      x := by
  have hm := jumpNormalComb_jumpFVec_mem_Icc μ hμ0 hμ0_lt hk hj1 hjk hi ⟨hx.1.le, hx.2⟩
  have hlt := jumpNormalComb_jumpFVec_lt_one μ hμ0 hμ0_lt hk hj1 hjk hi ⟨hx.1.le, hx.2⟩
  exact (pgf_differentiableAt_of_mem_Ioo μ ⟨by linarith [hm.1], hlt⟩).hasDerivAt.comp x hd

private lemma hasDerivAt_jumpNormalComb_one (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hμ0 : 0 < μ.real {0}) (hμ0_lt : μ.real {0} < 1) {k i : ℕ} (hk : 1 ≤ k) (hi : i ≤ k - 1)
    {x : ℝ} (hx : x ∈ Ioc 0 (jumpFixedPt μ (k - 1))) :
    HasDerivAt (fun t ↦ jumpNormalComb μ 1 (jumpFVec μ k 1 i t))
      (deriv (jumpF μ i) x - deriv (jumpF μ k) x) x := by
  have hfn : (fun t ↦ jumpNormalComb μ 1 (jumpFVec μ k 1 i t)) =
      fun t ↦ jumpF μ i t - jumpF μ k t := by
    ext t; simp [jumpNormalComb_one, jumpFVec_one_apply μ hk]
  rw [hfn]
  exact (jumpF_differentiableAt_of_le μ hμ0 hμ0_lt (by omega) hx).hasDerivAt.sub
    (jumpF_differentiableAt_of_le μ hμ0 hμ0_lt le_rfl hx).hasDerivAt

private lemma hasDerivAt_jumpNormalComb_succ (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hμ0 : 0 < μ.real {0}) (hμ0_lt : μ.real {0} < 1) {k j i : ℕ} (hk : 1 ≤ k)
    (hj1 : 1 ≤ j) (hjk : j < k) (hi : i ≤ k - (j + 1)) {x d₁ d₂ : ℝ}
    (hx : x ∈ Ioc 0 (jumpFixedPt μ (k - 1)))
    (hd₁ : HasDerivAt (fun t ↦ jumpNormalComb μ j (jumpFVec μ k j i t)) d₁ x)
    (hd₂ : HasDerivAt (fun t ↦ jumpNormalComb μ j (jumpFVec μ k j (k - j) t)) d₂ x) :
    HasDerivAt (fun t ↦ jumpNormalComb μ (j + 1) (jumpFVec μ k (j + 1) i t))
      (deriv (TauCeti.Probability.pgf id μ) (jumpNormalComb μ j (jumpFVec μ k j i x)) * d₁ -
        deriv (TauCeti.Probability.pgf id μ)
          (jumpNormalComb μ j (jumpFVec μ k j (k - j) x)) * d₂) x := by
  have hfn : (fun t ↦ jumpNormalComb μ (j + 1) (jumpFVec μ k (j + 1) i t)) =
      fun t ↦ TauCeti.Probability.pgf id μ (jumpNormalComb μ j (jumpFVec μ k j i t)) -
        TauCeti.Probability.pgf id μ (jumpNormalComb μ j (jumpFVec μ k j (k - j) t)) := by
    ext t; exact jumpNormalComb_jumpFVec_succ μ hj1 hjk i t
  rw [hfn]
  exact (hasDerivAt_pgf_jumpNormalComb μ hμ0 hμ0_lt hk hj1 hjk.le (by omega) hx hd₁).sub
    (hasDerivAt_pgf_jumpNormalComb μ hμ0 hμ0_lt hk hj1 hjk.le le_rfl hx hd₂)

private lemma deriv_jumpF_one (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hμ0 : 0 < μ.real {0}) (hμ0_lt : μ.real {0} < 1) {x : ℝ} (hx : x ∈ Ioc 0 1) :
    deriv (jumpF μ 1) x = -deriv (TauCeti.Probability.pgf id μ) (1 - x) := by
  have hx0 : x ∈ Ioc 0 (jumpFixedPt μ 0) := by rwa [jumpFixedPt_zero]
  rw [deriv_jumpF_succ μ hμ0 hμ0_lt 0 hx0, jumpF_zero]
  have hd0 : deriv (jumpF μ 0) x = 0 := by
    change deriv (fun _ : ℝ ↦ (1 : ℝ)) x = 0; simp
  rw [hd0]
  ring

end SharedDerivativeHelpers

section ExplicitTwoAndThree

private lemma jumpFixedPt_two_bounds (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hμ0 : 0 < μ.real {0}) (hμ0_lt : μ.real {0} < 1) :
    0 < jumpFixedPt μ 2 ∧ jumpFixedPt μ 2 < jumpFixedPt μ 1 ∧ jumpFixedPt μ 2 < 1 := by
  have hc₂_pos : 0 < jumpFixedPt μ 2 := jumpFixedPt_pos μ hμ0 hμ0_lt 2
  have hc₂_lt₁ : jumpFixedPt μ 2 < jumpFixedPt μ 1 := jumpFixedPt_lt_pred μ hμ0 hμ0_lt 1
  have hc₂_lt₀ : jumpFixedPt μ 2 < 1 := by
    simpa [jumpFixedPt_zero] using hc₂_lt₁.trans (jumpFixedPt_lt_pred μ hμ0 hμ0_lt 0)
  exact ⟨hc₂_pos, hc₂_lt₁, hc₂_lt₀⟩

private lemma jumpFixedPt_three_bounds (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hμ0 : 0 < μ.real {0}) (hμ0_lt : μ.real {0} < 1) :
    0 < jumpFixedPt μ 3 ∧ jumpFixedPt μ 3 < jumpFixedPt μ 2 ∧
      jumpFixedPt μ 3 < jumpFixedPt μ 1 ∧ jumpFixedPt μ 3 < 1 := by
  have hc₃_pos : 0 < jumpFixedPt μ 3 := jumpFixedPt_pos μ hμ0 hμ0_lt 3
  have hc₃_lt₂ : jumpFixedPt μ 3 < jumpFixedPt μ 2 := jumpFixedPt_lt_pred μ hμ0 hμ0_lt 2
  have hc₃_lt₁ : jumpFixedPt μ 3 < jumpFixedPt μ 1 :=
    hc₃_lt₂.trans (jumpFixedPt_lt_pred μ hμ0 hμ0_lt 1)
  have hc₃_lt₀ : jumpFixedPt μ 3 < 1 := by
    simpa [jumpFixedPt_zero] using hc₃_lt₁.trans (jumpFixedPt_lt_pred μ hμ0 hμ0_lt 0)
  exact ⟨hc₃_pos, hc₃_lt₂, hc₃_lt₁, hc₃_lt₀⟩

/-- Explicit derivative identity $F'_2(c_2) = -a_1 (a_0 + 1)$ where
$a_0 = G'_\mu(1 - c_2)$ and $a_1 = G'_\mu(F_1(c_2) - c_2)$. -/
theorem deriv_jumpF_two (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hμ0 : 0 < μ.real {0}) (hμ0_lt : μ.real {0} < 1) :
    let c₂ := jumpFixedPt μ 2
    let a₀ := deriv (TauCeti.Probability.pgf id μ) (1 - c₂)
    let a₁ := deriv (TauCeti.Probability.pgf id μ) (jumpF μ 1 c₂ - c₂)
    deriv (jumpF μ 2) c₂ = -a₁ * (a₀ + 1) := by
  dsimp only
  obtain ⟨hc₂_pos, hc₂_lt₁, hc₂_lt₀⟩ := jumpFixedPt_two_bounds μ hμ0 hμ0_lt
  rw [show (2 : ℕ) = 1 + 1 from rfl, deriv_jumpF_succ μ hμ0 hμ0_lt 1 ⟨hc₂_pos, hc₂_lt₁.le⟩,
    deriv_jumpF_one μ hμ0 hμ0_lt ⟨hc₂_pos, hc₂_lt₀.le⟩]
  ring

/-- Explicit derivative identity $H'_2(c_2) = a_1^2 (a_0^2 + 2 a_0 - a_1 a_0 - a_1)$ where
$a_0 = G'_\mu(1 - c_2)$ and $a_1 = G'_\mu(F_1(c_2) - c_2)$. -/
theorem deriv_jumpNormalMap_two (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hμ0 : 0 < μ.real {0}) (hμ0_lt : μ.real {0} < 1) :
    let c₂ := jumpFixedPt μ 2
    let a₀ := deriv (TauCeti.Probability.pgf id μ) (1 - c₂)
    let a₁ := deriv (TauCeti.Probability.pgf id μ) (jumpF μ 1 c₂ - c₂)
    deriv (jumpNormalMap μ 2) c₂ = a₁ ^ 2 * (a₀ ^ 2 + 2 * a₀ - a₁ * a₀ - a₁) := by
  dsimp only
  set c₂ := jumpFixedPt μ 2
  set a₀ := deriv (TauCeti.Probability.pgf id μ) (1 - c₂)
  set a₁ := deriv (TauCeti.Probability.pgf id μ) (jumpF μ 1 c₂ - c₂)
  obtain ⟨hc₂_pos, hc₂_lt₁, hc₂_lt₀⟩ := jumpFixedPt_two_bounds μ hμ0 hμ0_lt
  have hc₂_mem : c₂ ∈ Ioc 0 (jumpFixedPt μ (2 - 1)) := ⟨hc₂_pos, hc₂_lt₁.le⟩
  have hd10 := hasDerivAt_jumpNormalComb_one μ hμ0 hμ0_lt (k := 2) (i := 0) (by omega)
    (by omega) hc₂_mem
  have hd11 := hasDerivAt_jumpNormalComb_one μ hμ0 hμ0_lt (k := 2) (i := 1) (by omega)
    le_rfl hc₂_mem
  have hd20 := hasDerivAt_jumpNormalComb_succ μ hμ0 hμ0_lt (k := 2) (j := 1) (i := 0)
    (by omega) le_rfl (by omega) le_rfl hc₂_mem hd10 hd11
  have hdH := hasDerivAt_pgf_jumpNormalComb μ hμ0 hμ0_lt (k := 2) (j := 2) (i := 0)
    (by omega) (by omega) le_rfl le_rfl hc₂_mem hd20
  have hfn : jumpNormalMap μ 2 =
      fun t ↦ TauCeti.Probability.pgf id μ (jumpNormalComb μ 2 (jumpFVec μ 2 2 0 t)) := by
    ext t; exact jumpNormalMap_eq_jumpFVec μ 2 t
  rw [hfn, hdH.deriv]
  have hp10 : jumpNormalComb μ 1 (jumpFVec μ 2 1 0 c₂) = 1 - c₂ := by
    simpa [c₂] using jumpNormalComb_jumpFVec_jumpFixedPt μ hμ0 hμ0_lt (k := 2) (j := 1)
      (by omega) le_rfl (by omega) 0 (by omega)
  have hp11 : jumpNormalComb μ 1 (jumpFVec μ 2 1 1 c₂) = jumpF μ 1 c₂ - c₂ := by
    simpa [c₂] using jumpNormalComb_jumpFVec_jumpFixedPt μ hμ0 hμ0_lt (k := 2) (j := 1)
      (by omega) le_rfl (by omega) 1 le_rfl
  have hp20 : jumpNormalComb μ 2 (jumpFVec μ 2 2 0 c₂) = jumpF μ 1 c₂ - c₂ := by
    simpa [c₂] using jumpNormalComb_jumpFVec_jumpFixedPt μ hμ0 hμ0_lt (k := 2) (j := 2)
      (by omega) (by omega) le_rfl 0 (by omega)
  have hdF0 : deriv (jumpF μ 0) c₂ = 0 := by
    change deriv (fun _ : ℝ ↦ (1 : ℝ)) c₂ = 0; simp
  have hdF1 : deriv (jumpF μ 1) c₂ = -a₀ :=
    deriv_jumpF_one μ hμ0 hμ0_lt ⟨hc₂_pos, hc₂_lt₀.le⟩
  have hdF2 : deriv (jumpF μ 2) c₂ = -a₁ * (a₀ + 1) := deriv_jumpF_two μ hμ0 hμ0_lt
  rw [hp10, hp11, hp20, hdF0, hdF1, hdF2]
  change a₁ * (a₀ * (0 - -a₁ * (a₀ + 1)) - a₁ * (-a₀ - -a₁ * (a₀ + 1))) = _
  ring

/-- Strict inequality $H'_2(c_2) < (F'_2(c_2))^2$ for any offspring law satisfying
$0 < \mu(\{0\}) < 1$. -/
theorem deriv_jumpNormalMap_two_lt_sq (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hμ0 : 0 < μ.real {0}) (hμ0_lt : μ.real {0} < 1) :
    deriv (jumpNormalMap μ 2) (jumpFixedPt μ 2) <
      (deriv (jumpF μ 2) (jumpFixedPt μ 2)) ^ 2 := by
  set c₂ := jumpFixedPt μ 2
  set a₀ := deriv (TauCeti.Probability.pgf id μ) (1 - c₂)
  set a₁ := deriv (TauCeti.Probability.pgf id μ) (jumpF μ 1 c₂ - c₂)
  obtain ⟨hc₂_pos, hc₂_lt₁, hc₂_lt₀⟩ := jumpFixedPt_two_bounds μ hμ0 hμ0_lt
  have ha₀_nn : 0 ≤ a₀ := pgf_deriv_nonneg μ ⟨by linarith, by linarith⟩
  have hf1_sub_pos : 0 < jumpF μ 1 c₂ - c₂ :=
    sub_pos.mpr (jumpF_gt_self_of_lt μ hμ0 hμ0_lt ⟨hc₂_pos.le, hc₂_lt₁⟩)
  have hf1_le : jumpF μ 1 c₂ ≤ 1 := (jumpF_mapsTo_Icc μ hμ0 hμ0_lt 1
    ⟨hc₂_pos.le, by simpa [jumpFixedPt_zero] using hc₂_lt₀.le⟩).2
  have ha₁_pos : 0 < a₁ := pgf_deriv_pos μ hμ0_lt ⟨hf1_sub_pos, by linarith⟩
  rw [deriv_jumpNormalMap_two μ hμ0 hμ0_lt, deriv_jumpF_two μ hμ0 hμ0_lt]
  have hdiff : (-a₁ * (a₀ + 1)) ^ 2 - a₁ ^ 2 * (a₀ ^ 2 + 2 * a₀ - a₁ * a₀ - a₁) =
      a₁ ^ 2 * (1 + a₁ * a₀ + a₁) := by ring
  have hpos : 0 < a₁ ^ 2 * (1 + a₁ * a₀ + a₁) := by positivity
  linarith

/-- For $k = 2$, if $\nl_2 = c_2$ and $|F'_2(c_2)| < 1$, then `expectedNormalDuration μ 2 < ⊤`. -/
theorem expectedNormalDuration_lt_top_two (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hμ0 : 0 < μ.real {0}) (hμ0_lt : μ.real {0} < 1)
    (hnl : nl μ 2 = jumpFixedPt μ 2) (hF : |deriv (jumpF μ 2) (jumpFixedPt μ 2)| < 1) :
    expectedNormalDuration μ 2 < ⊤ := by
  have hsq : (deriv (jumpF μ 2) (jumpFixedPt μ 2)) ^ 2 < 1 := by
    rw [← sq_abs]
    nlinarith [abs_nonneg (deriv (jumpF μ 2) (jumpFixedPt μ 2))]
  have hH : deriv (jumpNormalMap μ 2) (jumpFixedPt μ 2) < 1 :=
    (deriv_jumpNormalMap_two_lt_sq μ hμ0 hμ0_lt).trans hsq
  exact expectedNormalDuration_lt_top_of_max_deriv_lt_one μ hμ0 hμ0_lt (by omega) hnl
    (max_lt_iff.mpr ⟨hH, hF⟩)

/-- For $k = 2$, if $\nl_2 = c_2$ and $|F'_2(c_2)| < 1$, then the cast duration
`ω ↦ ((normalDuration ω 2 []).toNat : ℝ)` is integrable with respect to `gwTreeMeasure μ`. -/
theorem integrable_normalDuration_two (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hμ0 : 0 < μ.real {0}) (hμ0_lt : μ.real {0} < 1)
    (hnl : nl μ 2 = jumpFixedPt μ 2) (hF : |deriv (jumpF μ 2) (jumpFixedPt μ 2)| < 1) :
    Integrable (fun ω ↦ ((normalDuration ω 2 [] : ℕ∞).toNat : ℝ)) (gwTreeMeasure μ) :=
  integrable_normalDuration_of_lt_top μ (expectedNormalDuration_lt_top_two μ hμ0 hμ0_lt hnl hF)

/-- Explicit derivative identity $F'_3(c_3) = -b_2 (b_1 b_0 + b_1 + 1)$ where
$b_0 = G'_\mu(1 - c_3)$, $b_1 = G'_\mu(F_1(c_3) - c_3)$, and $b_2 = G'_\mu(F_2(c_3) - c_3)$. -/
theorem deriv_jumpF_three (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hμ0 : 0 < μ.real {0}) (hμ0_lt : μ.real {0} < 1) :
    let c₃ := jumpFixedPt μ 3
    let b₀ := deriv (TauCeti.Probability.pgf id μ) (1 - c₃)
    let b₁ := deriv (TauCeti.Probability.pgf id μ) (jumpF μ 1 c₃ - c₃)
    let b₂ := deriv (TauCeti.Probability.pgf id μ) (jumpF μ 2 c₃ - c₃)
    deriv (jumpF μ 3) c₃ = -b₂ * (b₁ * b₀ + b₁ + 1) := by
  dsimp only
  obtain ⟨hc₃_pos, hc₃_lt₂, hc₃_lt₁, hc₃_lt₀⟩ := jumpFixedPt_three_bounds μ hμ0 hμ0_lt
  rw [show (3 : ℕ) = 2 + 1 from rfl, deriv_jumpF_succ μ hμ0 hμ0_lt 2 ⟨hc₃_pos, hc₃_lt₂.le⟩,
    deriv_jumpF_succ μ hμ0 hμ0_lt 1 ⟨hc₃_pos, hc₃_lt₁.le⟩,
    deriv_jumpF_one μ hμ0 hμ0_lt ⟨hc₃_pos, hc₃_lt₀.le⟩]
  ring

private lemma hasDerivAt_three_comb_two (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hμ0 : 0 < μ.real {0}) (hμ0_lt : μ.real {0} < 1) :
    let c₃ := jumpFixedPt μ 3
    let b₀ := deriv (TauCeti.Probability.pgf id μ) (1 - c₃)
    let b₁ := deriv (TauCeti.Probability.pgf id μ) (jumpF μ 1 c₃ - c₃)
    let b₂ := deriv (TauCeti.Probability.pgf id μ) (jumpF μ 2 c₃ - c₃)
    HasDerivAt (fun t ↦ jumpNormalComb μ 2 (jumpFVec μ 3 2 0 t))
        (b₂ * (b₁ * b₀ ^ 2 + 2 * b₁ * b₀ + b₀ + b₁ - b₂ * b₁ * b₀ - b₂ * b₁ - b₂)) c₃ ∧
      HasDerivAt (fun t ↦ jumpNormalComb μ 2 (jumpFVec μ 3 2 1 t))
        (-b₁ * b₀ + b₂ * b₁ ^ 2 * b₀ + b₂ * b₁ ^ 2 + 2 * b₂ * b₁ + b₂ * b₁ * b₀ -
          b₂ ^ 2 * b₁ * b₀ - b₂ ^ 2 * b₁ - b₂ ^ 2) c₃ := by
  dsimp only
  set c₃ := jumpFixedPt μ 3
  set b₀ := deriv (TauCeti.Probability.pgf id μ) (1 - c₃)
  set b₁ := deriv (TauCeti.Probability.pgf id μ) (jumpF μ 1 c₃ - c₃)
  set b₂ := deriv (TauCeti.Probability.pgf id μ) (jumpF μ 2 c₃ - c₃)
  obtain ⟨hc₃_pos, hc₃_lt₂, hc₃_lt₁, hc₃_lt₀⟩ := jumpFixedPt_three_bounds μ hμ0 hμ0_lt
  have hc₃_mem : c₃ ∈ Ioc 0 (jumpFixedPt μ (3 - 1)) := ⟨hc₃_pos, hc₃_lt₂.le⟩
  have hd10 := hasDerivAt_jumpNormalComb_one μ hμ0 hμ0_lt (k := 3) (i := 0) (by omega)
    (by omega) hc₃_mem
  have hd11 := hasDerivAt_jumpNormalComb_one μ hμ0 hμ0_lt (k := 3) (i := 1) (by omega)
    (by omega) hc₃_mem
  have hd12 := hasDerivAt_jumpNormalComb_one μ hμ0 hμ0_lt (k := 3) (i := 2) (by omega)
    le_rfl hc₃_mem
  have hd20 := hasDerivAt_jumpNormalComb_succ μ hμ0 hμ0_lt (k := 3) (j := 1) (i := 0)
    (by omega) le_rfl (by omega) (by omega) hc₃_mem hd10 hd12
  have hd21 := hasDerivAt_jumpNormalComb_succ μ hμ0 hμ0_lt (k := 3) (j := 1) (i := 1)
    (by omega) le_rfl (by omega) le_rfl hc₃_mem hd11 hd12
  have hp10 : jumpNormalComb μ 1 (jumpFVec μ 3 1 0 c₃) = 1 - c₃ := by
    simpa [c₃] using jumpNormalComb_jumpFVec_jumpFixedPt μ hμ0 hμ0_lt (k := 3) (j := 1)
      (by omega) le_rfl (by omega) 0 (by omega)
  have hp11 : jumpNormalComb μ 1 (jumpFVec μ 3 1 1 c₃) = jumpF μ 1 c₃ - c₃ := by
    simpa [c₃] using jumpNormalComb_jumpFVec_jumpFixedPt μ hμ0 hμ0_lt (k := 3) (j := 1)
      (by omega) le_rfl (by omega) 1 (by omega)
  have hp12 : jumpNormalComb μ 1 (jumpFVec μ 3 1 2 c₃) = jumpF μ 2 c₃ - c₃ := by
    simpa [c₃] using jumpNormalComb_jumpFVec_jumpFixedPt μ hμ0 hμ0_lt (k := 3) (j := 1)
      (by omega) le_rfl (by omega) 2 le_rfl
  have hdF0 : deriv (jumpF μ 0) c₃ = 0 := by
    change deriv (fun _ : ℝ ↦ (1 : ℝ)) c₃ = 0; simp
  have hdF1 : deriv (jumpF μ 1) c₃ = -b₀ :=
    deriv_jumpF_one μ hμ0 hμ0_lt ⟨hc₃_pos, hc₃_lt₀.le⟩
  have hdF2 : deriv (jumpF μ 2) c₃ = -b₁ * (b₀ + 1) := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, deriv_jumpF_succ μ hμ0 hμ0_lt 1 ⟨hc₃_pos, hc₃_lt₁.le⟩,
      hdF1]; ring
  have hdF3 : deriv (jumpF μ 3) c₃ = -b₂ * (b₁ * b₀ + b₁ + 1) := deriv_jumpF_three μ hμ0 hμ0_lt
  refine ⟨hd20.congr_deriv ?_, hd21.congr_deriv ?_⟩
  · rw [hp10, hp12, hdF0, hdF2, hdF3]
    change b₀ * (0 - -b₂ * (b₁ * b₀ + b₁ + 1)) -
        b₂ * (-b₁ * (b₀ + 1) - -b₂ * (b₁ * b₀ + b₁ + 1)) = _
    ring
  · rw [hp11, hp12, hdF1, hdF2, hdF3]
    change b₁ * (-b₀ - -b₂ * (b₁ * b₀ + b₁ + 1)) -
        b₂ * (-b₁ * (b₀ + 1) - -b₂ * (b₁ * b₀ + b₁ + 1)) = _
    ring

/-- Explicit derivative identity at $c_3$ for $x \mapsto G_\mu(g_2(1, F_2(x), F_3(x)))$. -/
theorem deriv_pgf_jumpNormalComb_three_zero (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hμ0 : 0 < μ.real {0}) (hμ0_lt : μ.real {0} < 1) :
    let c₃ := jumpFixedPt μ 3
    let b₀ := deriv (TauCeti.Probability.pgf id μ) (1 - c₃)
    let b₁ := deriv (TauCeti.Probability.pgf id μ) (jumpF μ 1 c₃ - c₃)
    let b₂ := deriv (TauCeti.Probability.pgf id μ) (jumpF μ 2 c₃ - c₃)
    deriv (fun t ↦ TauCeti.Probability.pgf id μ (jumpNormalComb μ 2 (jumpFVec μ 3 2 0 t))) c₃ =
      b₂ * (b₁ ^ 2 * b₀ ^ 2 + 2 * b₀ * b₁ ^ 2 + b₀ * b₁ + b₁ ^ 2 -
        b₂ * b₁ ^ 2 * b₀ - b₂ * b₁ ^ 2 - b₂ * b₁) := by
  dsimp only
  set c₃ := jumpFixedPt μ 3
  have hc₃_mem : c₃ ∈ Ioc 0 (jumpFixedPt μ (3 - 1)) :=
    ⟨jumpFixedPt_pos μ hμ0 hμ0_lt 3, (jumpFixedPt_lt_pred μ hμ0 hμ0_lt 2).le⟩
  have hd := hasDerivAt_pgf_jumpNormalComb μ hμ0 hμ0_lt (k := 3) (j := 2) (i := 0)
    (by omega) (by omega) (by omega) (by omega) hc₃_mem
    (hasDerivAt_three_comb_two μ hμ0 hμ0_lt).1
  rw [hd.deriv, jumpNormalComb_jumpFVec_jumpFixedPt μ hμ0 hμ0_lt (k := 3) (j := 2)
    (by omega) (by omega) (by omega) 0 (by omega)]
  simp only [Nat.add_zero, show (2 : ℕ) - 1 = 1 from rfl]
  ring

/-- Explicit derivative identity at $c_3$ for $x \mapsto G_\mu(g_2(F_1(x), F_2(x), F_3(x)))$. -/
theorem deriv_pgf_jumpNormalComb_three_one (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hμ0 : 0 < μ.real {0}) (hμ0_lt : μ.real {0} < 1) :
    let c₃ := jumpFixedPt μ 3
    let b₀ := deriv (TauCeti.Probability.pgf id μ) (1 - c₃)
    let b₁ := deriv (TauCeti.Probability.pgf id μ) (jumpF μ 1 c₃ - c₃)
    let b₂ := deriv (TauCeti.Probability.pgf id μ) (jumpF μ 2 c₃ - c₃)
    deriv (fun t ↦ TauCeti.Probability.pgf id μ (jumpNormalComb μ 2 (jumpFVec μ 3 2 1 t))) c₃ =
      b₂ * (-b₁ * b₀ + b₂ * b₁ ^ 2 * b₀ + b₂ * b₁ ^ 2 + 2 * b₂ * b₁ + b₂ * b₁ * b₀ -
        b₂ ^ 2 * b₁ * b₀ - b₂ ^ 2 * b₁ - b₂ ^ 2) := by
  dsimp only
  set c₃ := jumpFixedPt μ 3
  have hc₃_mem : c₃ ∈ Ioc 0 (jumpFixedPt μ (3 - 1)) :=
    ⟨jumpFixedPt_pos μ hμ0 hμ0_lt 3, (jumpFixedPt_lt_pred μ hμ0 hμ0_lt 2).le⟩
  have hd := hasDerivAt_pgf_jumpNormalComb μ hμ0 hμ0_lt (k := 3) (j := 2) (i := 1)
    (by omega) (by omega) (by omega) le_rfl hc₃_mem
    (hasDerivAt_three_comb_two μ hμ0 hμ0_lt).2
  rw [hd.deriv]
  rw [show jumpNormalComb μ 2 (jumpFVec μ 3 2 1 c₃) = jumpF μ 2 c₃ - c₃ from by
    simpa [c₃] using jumpNormalComb_jumpFVec_jumpFixedPt μ hμ0 hμ0_lt (k := 3) (j := 2)
      (by omega) (by omega) (by omega) 1 le_rfl]

/-- Explicit derivative identity for $H'_3(c_3)$ in terms of
$b_0 = G'_\mu(1 - c_3)$, $b_1 = G'_\mu(F_1(c_3) - c_3)$, and $b_2 = G'_\mu(F_2(c_3) - c_3)$. -/
theorem deriv_jumpNormalMap_three (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hμ0 : 0 < μ.real {0}) (hμ0_lt : μ.real {0} < 1) :
    let c₃ := jumpFixedPt μ 3
    let b₀ := deriv (TauCeti.Probability.pgf id μ) (1 - c₃)
    let b₁ := deriv (TauCeti.Probability.pgf id μ) (jumpF μ 1 c₃ - c₃)
    let b₂ := deriv (TauCeti.Probability.pgf id μ) (jumpF μ 2 c₃ - c₃)
    deriv (jumpNormalMap μ 3) c₃ = b₂ ^ 2 * (b₁ ^ 2 * b₀ ^ 2 + 2 * b₀ * b₁ ^ 2 + 2 * b₀ * b₁ +
      b₁ ^ 2 + 2 * b₁ + 1 + (-2 * b₂ * b₁ ^ 2 * b₀ - 2 * b₂ * b₁ ^ 2 - 3 * b₂ * b₁ -
        b₂ * b₁ * b₀ + b₂ ^ 2 * b₁ * b₀ + b₂ ^ 2 * b₁ + b₂ ^ 2 - 2 * b₁ - 1)) := by
  dsimp only
  set c₃ := jumpFixedPt μ 3
  have hc₃_mem : c₃ ∈ Ioc 0 (jumpFixedPt μ (3 - 1)) :=
    ⟨jumpFixedPt_pos μ hμ0 hμ0_lt 3, (jumpFixedPt_lt_pred μ hμ0 hμ0_lt 2).le⟩
  obtain ⟨hd20, hd21⟩ := hasDerivAt_three_comb_two μ hμ0 hμ0_lt
  have hd30 := hasDerivAt_jumpNormalComb_succ μ hμ0 hμ0_lt (k := 3) (j := 2) (i := 0)
    (by omega) (by omega) (by omega) le_rfl hc₃_mem hd20 hd21
  have hdH := hasDerivAt_pgf_jumpNormalComb μ hμ0 hμ0_lt (k := 3) (j := 3) (i := 0)
    (by omega) (by omega) le_rfl le_rfl hc₃_mem hd30
  have hfn : jumpNormalMap μ 3 =
      fun t ↦ TauCeti.Probability.pgf id μ (jumpNormalComb μ 3 (jumpFVec μ 3 3 0 t)) := by
    ext t; exact jumpNormalMap_eq_jumpFVec μ 3 t
  rw [hfn, hdH.deriv, jumpNormalComb_jumpFVec_jumpFixedPt μ hμ0 hμ0_lt (k := 3) (j := 3)
    (by omega) (by omega) le_rfl 0 (by omega),
    jumpNormalComb_jumpFVec_jumpFixedPt μ hμ0 hμ0_lt (k := 3) (j := 2)
    (by omega) (by omega) (by omega) 0 (by omega),
    jumpNormalComb_jumpFVec_jumpFixedPt μ hμ0 hμ0_lt (k := 3) (j := 2)
    (by omega) (by omega) (by omega) 1 le_rfl]
  simp only [Nat.add_zero, show (3 : ℕ) - 1 = 2 from rfl, show (2 : ℕ) - 1 = 1 from rfl]
  ring

/-- Strict inequality $H'_3(c_3) < (F'_3(c_3))^2$ for any offspring law satisfying
$0 < \mu(\{0\}) < 1$. -/
theorem deriv_jumpNormalMap_three_lt_sq (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hμ0 : 0 < μ.real {0}) (hμ0_lt : μ.real {0} < 1) :
    deriv (jumpNormalMap μ 3) (jumpFixedPt μ 3) <
      (deriv (jumpF μ 3) (jumpFixedPt μ 3)) ^ 2 := by
  set c₃ := jumpFixedPt μ 3
  set b₀ := deriv (TauCeti.Probability.pgf id μ) (1 - c₃)
  set b₁ := deriv (TauCeti.Probability.pgf id μ) (jumpF μ 1 c₃ - c₃)
  set b₂ := deriv (TauCeti.Probability.pgf id μ) (jumpF μ 2 c₃ - c₃)
  obtain ⟨hc₃_pos, hc₃_lt₂, hc₃_lt₁, hc₃_lt₀⟩ := jumpFixedPt_three_bounds μ hμ0 hμ0_lt
  have hb₀_nn : 0 ≤ b₀ := pgf_deriv_nonneg μ ⟨by linarith, by linarith⟩
  have hf1_sub : jumpF μ 1 c₃ - c₃ ∈ Ioo 0 1 := by
    have hgt := sub_pos.mpr (jumpF_gt_self_of_lt μ hμ0 hμ0_lt ⟨hc₃_pos.le, hc₃_lt₁⟩)
    have hle := (jumpF_mapsTo_Icc μ hμ0 hμ0_lt 1
      ⟨hc₃_pos.le, by simpa [jumpFixedPt_zero] using hc₃_lt₀.le⟩).2
    exact ⟨hgt, by linarith⟩
  have hf2_sub : jumpF μ 2 c₃ - c₃ ∈ Ioo 0 1 := by
    have hgt := sub_pos.mpr (jumpF_gt_self_of_lt μ hμ0 hμ0_lt ⟨hc₃_pos.le, hc₃_lt₂⟩)
    have hle := (jumpF_mapsTo_Icc μ hμ0 hμ0_lt 2 ⟨hc₃_pos.le, hc₃_lt₁.le⟩).2
    exact ⟨hgt, by linarith⟩
  have hb₁_pos : 0 < b₁ := pgf_deriv_pos μ hμ0_lt hf1_sub
  have hb₂_pos : 0 < b₂ := pgf_deriv_pos μ hμ0_lt hf2_sub
  have hb₂_le_b₁ : b₂ ≤ b₁ := pgf_deriv_monotoneOn μ
    ⟨hf2_sub.1.le, hf2_sub.2⟩ ⟨hf1_sub.1.le, hf1_sub.2⟩
    (sub_le_sub_right (jumpF_succ_le μ hμ0 hμ0_lt 1 ⟨hc₃_pos.le, hc₃_lt₁.le⟩) c₃)
  rw [deriv_jumpNormalMap_three μ hμ0 hμ0_lt, deriv_jumpF_three μ hμ0 hμ0_lt]
  set P := 1 + 2 * b₁ + b₂ * b₁ * b₀ * (b₁ - b₂) + b₂ * b₁ ^ 2 * b₀ + b₂ * b₁ * b₀ +
    b₂ * b₁ * (b₁ - b₂) + b₂ * b₁ ^ 2 + b₂ * (b₁ - b₂) + 2 * b₂ * b₁
  have hP_pos : 0 < P := by
    have h12 : 0 ≤ b₁ - b₂ := sub_nonneg.mpr hb₂_le_b₁
    dsimp [P]; positivity
  have hdiff : (-b₂ * (b₁ * b₀ + b₁ + 1)) ^ 2 - b₂ ^ 2 * (b₁ ^ 2 * b₀ ^ 2 + 2 * b₀ * b₁ ^ 2 +
      2 * b₀ * b₁ + b₁ ^ 2 + 2 * b₁ + 1 + (-2 * b₂ * b₁ ^ 2 * b₀ - 2 * b₂ * b₁ ^ 2 -
      3 * b₂ * b₁ - b₂ * b₁ * b₀ + b₂ ^ 2 * b₁ * b₀ + b₂ ^ 2 * b₁ + b₂ ^ 2 - 2 * b₁ - 1)) =
      b₂ ^ 2 * P := by dsimp [P]; ring
  have hpos : 0 < b₂ ^ 2 * P := mul_pos (sq_pos_of_pos hb₂_pos) hP_pos
  linarith

/-- For $k = 3$, if $\nl_3 = c_3$ and $|F'_3(c_3)| < 1$, then `expectedNormalDuration μ 3 < ⊤`. -/
theorem expectedNormalDuration_lt_top_three (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hμ0 : 0 < μ.real {0}) (hμ0_lt : μ.real {0} < 1)
    (hnl : nl μ 3 = jumpFixedPt μ 3) (hF : |deriv (jumpF μ 3) (jumpFixedPt μ 3)| < 1) :
    expectedNormalDuration μ 3 < ⊤ := by
  have hsq : (deriv (jumpF μ 3) (jumpFixedPt μ 3)) ^ 2 < 1 := by
    rw [← sq_abs]
    nlinarith [abs_nonneg (deriv (jumpF μ 3) (jumpFixedPt μ 3))]
  have hH : deriv (jumpNormalMap μ 3) (jumpFixedPt μ 3) < 1 :=
    (deriv_jumpNormalMap_three_lt_sq μ hμ0 hμ0_lt).trans hsq
  exact expectedNormalDuration_lt_top_of_max_deriv_lt_one μ hμ0 hμ0_lt (by omega) hnl
    (max_lt_iff.mpr ⟨hH, hF⟩)

/-- For $k = 3$, if $\nl_3 = c_3$ and $|F'_3(c_3)| < 1$, then the cast duration
`ω ↦ ((normalDuration ω 3 []).toNat : ℝ)` is integrable with respect to `gwTreeMeasure μ`. -/
theorem integrable_normalDuration_three (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hμ0 : 0 < μ.real {0}) (hμ0_lt : μ.real {0} < 1)
    (hnl : nl μ 3 = jumpFixedPt μ 3) (hF : |deriv (jumpF μ 3) (jumpFixedPt μ 3)| < 1) :
    Integrable (fun ω ↦ ((normalDuration ω 3 [] : ℕ∞).toNat : ℝ)) (gwTreeMeasure μ) :=
  integrable_normalDuration_of_lt_top μ (expectedNormalDuration_lt_top_three μ hμ0 hμ0_lt hnl hF)

end ExplicitTwoAndThree

/-! ### 4. Joint intended-domain non-vacuity witness on `poissonMeasure (1 / 10)` -/

section NonVacuityWitness

private lemma deriv_pgf_poisson_eq (r : ℝ≥0) (y : ℝ) :
    deriv (TauCeti.Probability.pgf id (poissonMeasure r)) y =
      (r : ℝ) * Real.exp ((r : ℝ) * (y - 1)) := by
  have hfn : TauCeti.Probability.pgf id (poissonMeasure r) =
      fun t : ℝ ↦ Real.exp ((r : ℝ) * (t - 1)) :=
    funext fun t ↦ TauCeti.Probability.pgf_poissonMeasure r t
  have hderiv : HasDerivAt (fun t : ℝ ↦ Real.exp ((r : ℝ) * (t - 1)))
      ((r : ℝ) * Real.exp ((r : ℝ) * (y - 1))) y := by
    have hinner : HasDerivAt (fun t : ℝ ↦ (r : ℝ) * (t - 1)) (r : ℝ) y := by
      simpa using ((hasDerivAt_id y).sub_const 1).const_mul (r : ℝ)
    convert hinner.exp using 1
    ring
  rw [hfn, hderiv.deriv]

private lemma abs_deriv_pgf_poisson_le (r : ℝ≥0) {y : ℝ} (hy : y ≤ 1) :
    |deriv (TauCeti.Probability.pgf id (poissonMeasure r)) y| ≤ (r : ℝ) := by
  rw [deriv_pgf_poisson_eq]
  have hnn : 0 ≤ (r : ℝ) * Real.exp ((r : ℝ) * (y - 1)) := by positivity
  rw [abs_of_nonneg hnn]
  have hexp : Real.exp ((r : ℝ) * (y - 1)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos r.coe_nonneg (sub_nonpos.mpr hy))
  exact mul_le_of_le_one_right r.coe_nonneg hexp

private lemma poisson_one_tenth_zero_bounds :
    0 < (poissonMeasure (1 / 10 : ℝ≥0)).real {0} ∧
      (poissonMeasure (1 / 10 : ℝ≥0)).real {0} < 1 := by
  have h0_eq : (poissonMeasure (1 / 10 : ℝ≥0)).real {0} = Real.exp (-(1 / 10 : ℝ)) := by
    rw [TauCeti.Probability.poissonMeasure_real_singleton_zero]; norm_num
  exact ⟨h0_eq ▸ Real.exp_pos _, h0_eq ▸ Real.exp_lt_one_iff.mpr (by norm_num)⟩

private lemma abs_deriv_jumpF_poisson_le (i : ℕ) {x : ℝ}
    (hx : x ∈ Ioc 0 (jumpFixedPt (poissonMeasure (1 / 10 : ℝ≥0)) (i - 1))) :
    |deriv (jumpF (poissonMeasure (1 / 10 : ℝ≥0)) i) x| ≤ 1 / 9 := by
  set μ := poissonMeasure (1 / 10 : ℝ≥0)
  obtain ⟨hμ0, hμ0_lt⟩ := poisson_one_tenth_zero_bounds
  induction i with
  | zero =>
    have hd0 : deriv (jumpF μ 0) x = 0 := by
      change deriv (fun _ : ℝ ↦ (1 : ℝ)) x = 0; simp
    rw [hd0, abs_zero]
    norm_num
  | succ i ih =>
    simp only [Nat.add_sub_cancel] at hx
    have hx_prev : x ∈ Ioc 0 (jumpFixedPt μ (i - 1)) :=
      ⟨hx.1, hx.2.trans (jumpFixedPt_antitone μ hμ0 hμ0_lt (Nat.sub_le i 1))⟩
    have hsub := jumpF_sub_self_mapsTo_Icc μ hμ0 hμ0_lt i ⟨hx.1.le, hx.2⟩
    have hG := abs_deriv_pgf_poisson_le (1 / 10 : ℝ≥0) hsub.2
    have hG_le : |deriv (TauCeti.Probability.pgf id μ) (jumpF μ i x - x)| ≤ 1 / 10 := by
      simpa [μ] using hG
    have hF_le : |deriv (jumpF μ i) x| ≤ 1 / 9 := ih hx_prev
    have hsub_le : |deriv (jumpF μ i) x - 1| ≤ 10 / 9 :=
      (abs_sub _ _).trans (by norm_num; linarith)
    rw [deriv_jumpF_succ μ hμ0 hμ0_lt i hx, abs_mul]
    calc |deriv (TauCeti.Probability.pgf id μ) (jumpF μ i x - x)| * |deriv (jumpF μ i) x - 1|
        ≤ (1 / 10) * (10 / 9) := mul_le_mul hG_le hsub_le (abs_nonneg _) (by norm_num)
      _ = 1 / 9 := by norm_num

private lemma abs_deriv_jumpNormalComb_poisson_le {k j : ℕ} (hk : 1 ≤ k) (hj1 : 1 ≤ j)
    (hjk : j ≤ k) {x : ℝ}
    (hx : x ∈ Ioc 0 (jumpFixedPt (poissonMeasure (1 / 10 : ℝ≥0)) (k - 1))) :
    ∀ i : ℕ, i ≤ k - j →
      |deriv (fun t ↦ jumpNormalComb (poissonMeasure (1 / 10 : ℝ≥0)) j
        (jumpFVec (poissonMeasure (1 / 10 : ℝ≥0)) k j i t)) x| ≤
        (1 / 5 : ℝ) ^ (j - 1) * (2 / 9) := by
  set μ := poissonMeasure (1 / 10 : ℝ≥0)
  obtain ⟨hμ0, hμ0_lt⟩ := poisson_one_tenth_zero_bounds
  induction j, hj1 using Nat.le_induction with
  | base =>
    intro i hi
    have hd := (hasDerivAt_jumpNormalComb_one μ hμ0 hμ0_lt hk hi hx).deriv
    have hx_i : x ∈ Ioc 0 (jumpFixedPt μ (i - 1)) :=
      ⟨hx.1, hx.2.trans (jumpFixedPt_antitone μ hμ0 hμ0_lt (by omega))⟩
    have hdi := abs_deriv_jumpF_poisson_le i hx_i
    have hdk := abs_deriv_jumpF_poisson_le k hx
    rw [hd, Nat.sub_self, pow_zero, one_mul]
    exact (abs_sub _ _).trans (by linarith)
  | succ j hj1 ih =>
    intro i hi
    have hjk_lt : j < k := Nat.lt_of_succ_le hjk
    have hd1 := (differentiableAt_jumpNormalComb_jumpFVec μ hμ0 hμ0_lt hk hj1 hjk_lt.le
      (i := i) (by omega) hx).hasDerivAt
    have hd2 := (differentiableAt_jumpNormalComb_jumpFVec μ hμ0 hμ0_lt hk hj1 hjk_lt.le
      (i := k - j) le_rfl hx).hasDerivAt
    have hd_succ := (hasDerivAt_jumpNormalComb_succ μ hμ0 hμ0_lt hk hj1 hjk_lt hi hx hd1 hd2).deriv
    have hm1 := jumpNormalComb_jumpFVec_mem_Icc μ hμ0 hμ0_lt hk hj1 hjk_lt.le (i := i)
      (by omega) ⟨hx.1.le, hx.2⟩
    have hm2 := jumpNormalComb_jumpFVec_mem_Icc μ hμ0 hμ0_lt hk hj1 hjk_lt.le (i := k - j)
      le_rfl ⟨hx.1.le, hx.2⟩
    have hG1 : |deriv (TauCeti.Probability.pgf id μ)
        (jumpNormalComb μ j (jumpFVec μ k j i x))| ≤ 1 / 10 := by
      simpa [μ] using abs_deriv_pgf_poisson_le (1 / 10 : ℝ≥0) hm1.2
    have hG2 : |deriv (TauCeti.Probability.pgf id μ)
        (jumpNormalComb μ j (jumpFVec μ k j (k - j) x))| ≤ 1 / 10 := by
      simpa [μ] using abs_deriv_pgf_poisson_le (1 / 10 : ℝ≥0) hm2.2
    have ih1 := ih hjk_lt.le i (by omega)
    have ih2 := ih hjk_lt.le (k - j) le_rfl
    have hp1 : |deriv (TauCeti.Probability.pgf id μ)
        (jumpNormalComb μ j (jumpFVec μ k j i x)) *
        deriv (fun t ↦ jumpNormalComb μ j (jumpFVec μ k j i t)) x| ≤
        (1 / 10) * ((1 / 5 : ℝ) ^ (j - 1) * (2 / 9)) := by
      rw [abs_mul]; exact mul_le_mul hG1 ih1 (abs_nonneg _) (by norm_num)
    have hp2 : |deriv (TauCeti.Probability.pgf id μ)
        (jumpNormalComb μ j (jumpFVec μ k j (k - j) x)) *
        deriv (fun t ↦ jumpNormalComb μ j (jumpFVec μ k j (k - j) t)) x| ≤
        (1 / 10) * ((1 / 5 : ℝ) ^ (j - 1) * (2 / 9)) := by
      rw [abs_mul]; exact mul_le_mul hG2 ih2 (abs_nonneg _) (by norm_num)
    rw [hd_succ, show j + 1 - 1 = (j - 1) + 1 by omega, pow_succ']
    calc |deriv (TauCeti.Probability.pgf id μ) (jumpNormalComb μ j (jumpFVec μ k j i x)) *
            deriv (fun t ↦ jumpNormalComb μ j (jumpFVec μ k j i t)) x -
            deriv (TauCeti.Probability.pgf id μ) (jumpNormalComb μ j (jumpFVec μ k j (k - j) x)) *
            deriv (fun t ↦ jumpNormalComb μ j (jumpFVec μ k j (k - j) t)) x|
        ≤ _ + _ := abs_sub _ _
      _ ≤ (1 / 10) * ((1 / 5 : ℝ) ^ (j - 1) * (2 / 9)) +
            (1 / 10) * ((1 / 5 : ℝ) ^ (j - 1) * (2 / 9)) := add_le_add hp1 hp2
      _ = 1 / 5 * (1 / 5 : ℝ) ^ (j - 1) * (2 / 9) := by ring

/-- Joint intended-domain non-vacuity witness on $\mathrm{Poisson}(1 / 10)$: for every $k \ge 1$,
$\mu = \mathrm{Poisson}(1 / 10)$ satisfies $0 < \mu(\{0\}) < 1$, $\nl_k = c_k$, the derivative
bounds $H'_k(c_k) \le 1 / 45$ and $|F'_k(c_k)| \le 1 / 9$, positive and finite expected normal
duration $0 < \mathbb{E}[T] < \infty$, and integrability of the cast duration. -/
theorem expectedNormalDuration_nonvacuous_poisson {k : ℕ} (hk : 1 ≤ k) :
    let μ := poissonMeasure (1 / 10 : ℝ≥0)
    0 < μ.real {0} ∧ μ.real {0} < 1 ∧ nl μ k = jumpFixedPt μ k ∧
      deriv (jumpNormalMap μ k) (jumpFixedPt μ k) ≤ 1 / 45 ∧
      |deriv (jumpF μ k) (jumpFixedPt μ k)| ≤ 1 / 9 ∧
      max (deriv (jumpNormalMap μ k) (jumpFixedPt μ k))
        |deriv (jumpF μ k) (jumpFixedPt μ k)| < 1 ∧
      0 < expectedNormalDuration μ k ∧ expectedNormalDuration μ k < ⊤ ∧
      Integrable (fun ω ↦ ((normalDuration ω k [] : ℕ∞).toNat : ℝ)) (gwTreeMeasure μ) := by
  set μ := poissonMeasure (1 / 10 : ℝ≥0)
  obtain ⟨hμ0, hμ0_lt⟩ := poisson_one_tenth_zero_bounds
  have hfin : HasFiniteOffspringMean μ := hasFiniteOffspringMean_poissonMeasure (1 / 10 : ℝ≥0)
  have hm : offspringMean μ ≤ 1 := by rw [offspringMean_poissonMeasure]; norm_num
  have hnd0 : nd μ k = 0 := @nd_eq_zero_of_offspringMean_le_one μ hfin hμ0 hm k
  have hnl : nl μ k = jumpFixedPt μ k := by
    have hnot : ¬ nl μ k < jumpFixedPt μ k := by
      rw [← nd_pos_iff_nl_lt_jumpFixedPt μ hμ0 hμ0_lt hk, hnd0]; exact lt_irrefl 0
    exact le_antisymm (nl_le_jumpFixedPt μ hμ0 hμ0_lt hk) (not_lt.mp hnot)
  have hc_mem : jumpFixedPt μ k ∈ Ioc 0 (jumpFixedPt μ (k - 1)) :=
    ⟨jumpFixedPt_pos μ hμ0 hμ0_lt k,
      (jumpFixedPt_strictAnti μ hμ0 hμ0_lt (by omega : k - 1 < k)).le⟩
  have hdF : |deriv (jumpF μ k) (jumpFixedPt μ k)| ≤ 1 / 9 :=
    abs_deriv_jumpF_poisson_le k hc_mem
  have hdH : deriv (jumpNormalMap μ k) (jumpFixedPt μ k) ≤ 1 / 45 := by
    have hfn : jumpNormalMap μ k =
        fun t ↦ TauCeti.Probability.pgf id μ (jumpNormalComb μ k (jumpFVec μ k k 0 t)) := by
      ext t; exact jumpNormalMap_eq_jumpFVec μ k t
    have hdc := (differentiableAt_jumpNormalComb_jumpFVec μ hμ0 hμ0_lt hk hk le_rfl
      (Nat.zero_le _) hc_mem).hasDerivAt
    have hdH_eq := (hasDerivAt_pgf_jumpNormalComb μ hμ0 hμ0_lt hk hk le_rfl
      (Nat.zero_le _) hc_mem hdc).deriv
    have hm_c := jumpNormalComb_jumpFVec_mem_Icc μ hμ0 hμ0_lt hk hk le_rfl (Nat.zero_le _)
      ⟨hc_mem.1.le, hc_mem.2⟩
    have hG_le : |deriv (TauCeti.Probability.pgf id μ)
        (jumpNormalComb μ k (jumpFVec μ k k 0 (jumpFixedPt μ k)))| ≤ 1 / 10 := by
      simpa [μ] using abs_deriv_pgf_poisson_le (1 / 10 : ℝ≥0) hm_c.2
    have hcomb_le := abs_deriv_jumpNormalComb_poisson_le hk hk le_rfl hc_mem 0 (Nat.zero_le _)
    have hpow_le : (1 / 5 : ℝ) ^ (k - 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hcomb_le' : |deriv (fun t ↦ jumpNormalComb μ k (jumpFVec μ k k 0 t))
        (jumpFixedPt μ k)| ≤ 2 / 9 :=
      hcomb_le.trans (by nlinarith)
    have hH_abs : |deriv (jumpNormalMap μ k) (jumpFixedPt μ k)| ≤ 1 / 45 := by
      rw [hfn, hdH_eq, abs_mul]
      calc |deriv (TauCeti.Probability.pgf id μ)
              (jumpNormalComb μ k (jumpFVec μ k k 0 (jumpFixedPt μ k)))| *
            |deriv (fun t ↦ jumpNormalComb μ k (jumpFVec μ k k 0 t)) (jumpFixedPt μ k)|
          ≤ (1 / 10) * (2 / 9) := mul_le_mul hG_le hcomb_le' (abs_nonneg _) (by norm_num)
        _ = 1 / 45 := by norm_num
    exact (le_abs_self _).trans hH_abs
  have hmax : max (deriv (jumpNormalMap μ k) (jumpFixedPt μ k))
      |deriv (jumpF μ k) (jumpFixedPt μ k)| < 1 :=
    max_lt_iff.mpr ⟨by linarith, by linarith⟩
  exact ⟨hμ0, hμ0_lt, hnl, hdH, hdF, hmax, expectedNormalDuration_pos μ hμ0_lt hk,
    expectedNormalDuration_lt_top_of_max_deriv_lt_one μ hμ0 hμ0_lt hk hnl hmax,
    integrable_normalDuration_of_max_deriv_lt_one μ hμ0 hμ0_lt hk hnl hmax⟩

/-- Joint intended-domain non-vacuity witness exercising the $k = 2$ and $k = 3$ derivative-only
finite expected duration theorems on $\mathrm{Poisson}(1 / 10)$. -/
theorem expectedNormalDuration_nonvacuous_poisson_two_three :
    let μ := poissonMeasure (1 / 10 : ℝ≥0)
    expectedNormalDuration μ 2 < ⊤ ∧
      Integrable (fun ω ↦ ((normalDuration ω 2 [] : ℕ∞).toNat : ℝ)) (gwTreeMeasure μ) ∧
      expectedNormalDuration μ 3 < ⊤ ∧
      Integrable (fun ω ↦ ((normalDuration ω 3 [] : ℕ∞).toNat : ℝ)) (gwTreeMeasure μ) := by
  have w2 := expectedNormalDuration_nonvacuous_poisson (k := 2) (by omega)
  have w3 := expectedNormalDuration_nonvacuous_poisson (k := 3) (by omega)
  exact ⟨expectedNormalDuration_lt_top_two _ w2.1 w2.2.1 w2.2.2.1 (by linarith [w2.2.2.2.2.1]),
    integrable_normalDuration_two _ w2.1 w2.2.1 w2.2.2.1 (by linarith [w2.2.2.2.2.1]),
    expectedNormalDuration_lt_top_three _ w3.1 w3.2.1 w3.2.2.1 (by linarith [w3.2.2.2.2.1]),
    integrable_normalDuration_three _ w3.1 w3.2.1 w3.2.2.1 (by linarith [w3.2.2.2.2.1])⟩

end NonVacuityWitness

end Papers.arxiv_2205_02124
