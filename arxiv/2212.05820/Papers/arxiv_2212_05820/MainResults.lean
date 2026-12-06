module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomohiro Nishiyama, "Lower Bounds for the
   Total Variation Distance Given Means and Variances of Distributions", arXiv:2212.05820 (v2),
   https://arxiv.org/abs/2212.05820. Original paper copyright (c) 2022 Tomohiro Nishiyama,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (Section 5 of CC BY 4.0, see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2212_05820.DyadicApproximation

/-!
# Main Results: Tight Univariate TV Lower Bound and Attainment (Theorem 1)

This module formalizes Section 3.2 (lines 489–525) and Section 2.2 (lines 95–124) of Tomohiro
Nishiyama, *"Lower Bounds for the Total Variation Distance Given Means and Variances of
Distributions"* (`arXiv:2212.05820v2`):

1. `fourPointEqualMeanSeq` and `fourPointEqualMeanSeq_mem_and_tv`: the explicit 4-point symmetric
   sequence `(P_k, Q_k)` realizing `inf TV(P, Q) = 0` when `m_P = m_Q` (lines 506–524).
2. `theorem_1_a` (`th_1_1`), `theorem_1_b`, `theorem_1_c` (`th_1_3`), and `theorem_1` (`th_1`):
   the tight lower bound `a² / ((σ_P + σ_Q)² + a²)` for `m_P ≠ m_Q` (proved via dyadic grid
   discretization `dyadicGridProbDiscretization_tendsto` and `discretePairSet_probTvDist_ge`),
   explicit 2-point and 3-point attaining distributions, and `inf TV(P, Q) = 0` when `m_P = m_Q`.
-/

public section

noncomputable section

namespace Papers.arxiv_2212_05820

open MeasureTheory Filter Finset Set Real ProbabilityTheory
open scoped BigOperators ENNReal NNReal ProbabilityTheory Topology

/-! ### Explicit 4-Point Sequence for Equal Means (`m_P = m_Q`, Theorem 1(c)) -/

/-- Explicit 4-point symmetric sequence `(P_k, Q_k)` supported on `m ± σ_Q` and
`m ± √((σ_P² - σ_Q²) k + σ_Q²)` for `σ_P > σ_Q ≥ 0` and `k ≥ 2` (lines 507–523 of
`arXiv:2212.05820v2`), satisfying `(P_k, Q_k) ∈ momentPairSet m σ_P m σ_Q` and
`probTvDist P_k Q_k = 1 / k`. -/
@[nolint defsWithUnderscore]
def fourPointEqualMeanSeq (m σP σQ : ℝ) (k : ℕ) : Measure ℝ × Measure ℝ :=
  let r : ℝ := Real.sqrt ((σP ^ 2 - σQ ^ 2) * (k : ℝ) + σQ ^ 2)
  let x : Fin 4 → ℝ := ![m - σQ, m + σQ, m - r, m + r]
  let p : Fin 4 → ℝ := ![1 / 2 - 1 / (2 * (k : ℝ)), 1 / 2 - 1 / (2 * (k : ℝ)),
    1 / (2 * (k : ℝ)), 1 / (2 * (k : ℝ))]
  let q : Fin 4 → ℝ := ![1 / 2, 1 / 2, 0, 0]
  (finiteAtomicMeasure p x, finiteAtomicMeasure q x)

/-- Definitional unfolding of `fourPointEqualMeanSeq`. -/
lemma fourPointEqualMeanSeq_def (m σP σQ : ℝ) (k : ℕ) :
    fourPointEqualMeanSeq m σP σQ k =
      (let r : ℝ := Real.sqrt ((σP ^ 2 - σQ ^ 2) * (k : ℝ) + σQ ^ 2)
       let x : Fin 4 → ℝ := ![m - σQ, m + σQ, m - r, m + r]
       let p : Fin 4 → ℝ := ![1 / 2 - 1 / (2 * (k : ℝ)), 1 / 2 - 1 / (2 * (k : ℝ)),
         1 / (2 * (k : ℝ)), 1 / (2 * (k : ℝ))]
       let q : Fin 4 → ℝ := ![1 / 2, 1 / 2, 0, 0]
       (finiteAtomicMeasure p x, finiteAtomicMeasure q x)) := by
  rfl

/-- For `0 ≤ σQ < σP` and `2 ≤ k`, `fourPointEqualMeanSeq m σP σQ k` belongs to
`momentPairSet m σP m σQ` and has total variation distance `1 / k` (lines 507–523). -/
theorem fourPointEqualMeanSeq_mem_and_tv {m σP σQ : ℝ} (hσQ : 0 ≤ σQ) (hlt : σQ < σP)
    {k : ℕ} (hk : 2 ≤ k) :
    fourPointEqualMeanSeq m σP σQ k ∈ momentPairSet m σP m σQ ∧
      probTvDist (fourPointEqualMeanSeq m σP σQ k).1 (fourPointEqualMeanSeq m σP σQ k).2 =
        1 / (k : ℝ) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hk_ge2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hdiff_pos : 0 < σP ^ 2 - σQ ^ 2 := by nlinarith
  have hrad_pos : 0 < (σP ^ 2 - σQ ^ 2) * (k : ℝ) + σQ ^ 2 := by positivity
  let r : ℝ := Real.sqrt ((σP ^ 2 - σQ ^ 2) * (k : ℝ) + σQ ^ 2)
  have hr_sq : r ^ 2 = (σP ^ 2 - σQ ^ 2) * (k : ℝ) + σQ ^ 2 := Real.sq_sqrt hrad_pos.le
  have hr_gt_σQ : σQ < r := by
    rw [← Real.sqrt_sq hσQ]
    exact Real.sqrt_lt_sqrt (sq_nonneg σQ) (by nlinarith)
  let x : Fin 4 → ℝ := ![m - σQ, m + σQ, m - r, m + r]
  let p : Fin 4 → ℝ := ![1 / 2 - 1 / (2 * (k : ℝ)), 1 / 2 - 1 / (2 * (k : ℝ)),
    1 / (2 * (k : ℝ)), 1 / (2 * (k : ℝ))]
  let q : Fin 4 → ℝ := ![1 / 2, 1 / 2, 0, 0]
  have hp_nn : ∀ i : Fin 4, 0 ≤ p i := fun i ↦ by
    fin_cases i <;> dsimp [p]
    · have : 1 / (2 * (k : ℝ)) ≤ 1 / 2 :=
        div_le_div_of_nonneg_left zero_le_one zero_lt_two (by linarith)
      linarith
    · have : 1 / (2 * (k : ℝ)) ≤ 1 / 2 :=
        div_le_div_of_nonneg_left zero_le_one zero_lt_two (by linarith)
      linarith
    · positivity
    · positivity
  have hp_sum : ∑ i : Fin 4, p i = 1 := by
    simp [Fin.sum_univ_four, p]; ring
  have hq_nn : ∀ i : Fin 4, 0 ≤ q i := fun i ↦ by
    fin_cases i <;> dsimp [q] <;> norm_num
  have hq_sum : ∑ i : Fin 4, q i = 1 := by
    simp [Fin.sum_univ_four, q]; norm_num
  have hP_prob : IsProbabilityMeasure (finiteAtomicMeasure p x) :=
    isProbabilityMeasure_finiteAtomicMeasure x hp_nn hp_sum
  have hQ_prob : IsProbabilityMeasure (finiteAtomicMeasure q x) :=
    isProbabilityMeasure_finiteAtomicMeasure x hq_nn hq_sum
  have hmP : ∫ z, z ∂finiteAtomicMeasure p x = m := by
    rw [integral_finiteAtomicMeasure_real x hp_nn]
    simp [Fin.sum_univ_four, p, x]; ring
  have hmQ : ∫ z, z ∂finiteAtomicMeasure q x = m := by
    rw [integral_finiteAtomicMeasure_real x hq_nn]
    simp [Fin.sum_univ_four, q, x]; ring
  have hx0 : x 0 = m - σQ := rfl
  have hx1 : x 1 = m + σQ := rfl
  have hx2 : x 2 = m - r := rfl
  have hx3 : x 3 = m + r := rfl
  have hp0 : p 0 = 1 / 2 - 1 / (2 * (k : ℝ)) := rfl
  have hp1 : p 1 = 1 / 2 - 1 / (2 * (k : ℝ)) := rfl
  have hp2 : p 2 = 1 / (2 * (k : ℝ)) := rfl
  have hp3 : p 3 = 1 / (2 * (k : ℝ)) := rfl
  have hq0 : q 0 = 1 / 2 := rfl
  have hq1 : q 1 = 1 / 2 := rfl
  have hq2 : q 2 = 0 := rfl
  have hq3 : q 3 = 0 := rfl
  have hvP : Var[id; finiteAtomicMeasure p x] = σP ^ 2 := by
    rw [variance_finiteAtomicMeasure x hp_nn hp_sum, Fin.sum_univ_four, Fin.sum_univ_four,
      hp0, hp1, hp2, hp3, hx0, hx1, hx2, hx3]
    have hm1 : (1 / 2 - 1 / (2 * (k : ℝ))) * (m - σQ) +
        (1 / 2 - 1 / (2 * (k : ℝ))) * (m + σQ) +
        1 / (2 * (k : ℝ)) * (m - r) + 1 / (2 * (k : ℝ)) * (m + r) = m := by ring
    rw [hm1]
    have h1 : (1 / 2 - 1 / (2 * (k : ℝ))) * (m - σQ) ^ 2 +
        (1 / 2 - 1 / (2 * (k : ℝ))) * (m + σQ) ^ 2 +
        1 / (2 * (k : ℝ)) * (m - r) ^ 2 + 1 / (2 * (k : ℝ)) * (m + r) ^ 2 - m ^ 2 =
        (1 - 1 / (k : ℝ)) * σQ ^ 2 + (1 / (k : ℝ)) * r ^ 2 := by ring
    rw [h1, hr_sq]
    field_simp [hk_pos.ne']
    ring
  have hvQ : Var[id; finiteAtomicMeasure q x] = σQ ^ 2 := by
    rw [variance_finiteAtomicMeasure x hq_nn hq_sum, Fin.sum_univ_four, Fin.sum_univ_four,
      hq0, hq1, hq2, hq3, hx0, hx1, hx2, hx3]
    ring
  refine ⟨mem_momentPairSet_iff.mpr
      ⟨hP_prob, hQ_prob, memLp_finiteAtomicMeasure _ x id 2, memLp_finiteAtomicMeasure _ x id 2,
        hmP, hmQ, hσQ.trans hlt.le, hσQ, hvP, hvQ⟩, ?_⟩
  dsimp [fourPointEqualMeanSeq]
  have hle_tv := probTvDist_finiteAtomicMeasure_le x hp_nn hq_nn
  have hsum_abs : 1 / 2 * ∑ i : Fin 4, |p i - q i| = 1 / (k : ℝ) := by
    rw [Fin.sum_univ_four, hp0, hp1, hp2, hp3, hq0, hq1, hq2, hq3]
    have h1 : (1 / 2 - 1 / (2 * (k : ℝ))) - 1 / 2 = -(1 / (2 * (k : ℝ))) := by ring
    have h2 : 1 / (2 * (k : ℝ)) - 0 = 1 / (2 * (k : ℝ)) := sub_zero _
    rw [h1, h2, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 1 / (2 * (k : ℝ)))]
    field_simp [hk_pos.ne']
    ring
  rw [hsum_abs] at hle_tv
  have hge_tv : 1 / (k : ℝ) ≤ probTvDist (finiteAtomicMeasure p x) (finiteAtomicMeasure q x) := by
    let E : Set ℝ := {m - r, m + r}
    have hE_meas : MeasurableSet E := (measurableSet_singleton _).union (measurableSet_singleton _)
    have h0 : m - σQ ∉ E := by
      simp only [E, Set.mem_insert_iff, Set.mem_singleton_iff]
      rintro (h | h) <;> linarith
    have h1 : m + σQ ∉ E := by
      simp only [E, Set.mem_insert_iff, Set.mem_singleton_iff]
      rintro (h | h) <;> linarith
    have h2 : m - r ∈ E := by simp [E]
    have h3 : m + r ∈ E := by simp [E]
    have hPE : (finiteAtomicMeasure p x).real E = 1 / (k : ℝ) := by
      rw [finiteAtomicMeasure_real_apply x hp_nn E, Fin.sum_univ_four,
        hx0, hx1, hx2, hx3, hp0, hp1, hp2, hp3,
        Set.indicator_of_notMem h0, Set.indicator_of_notMem h1,
        Set.indicator_of_mem h2, Set.indicator_of_mem h3]
      field_simp [hk_pos.ne']
      ring
    have hQE : (finiteAtomicMeasure q x).real E = 0 := by
      rw [finiteAtomicMeasure_real_apply x hq_nn E, Fin.sum_univ_four,
        hx0, hx1, hx2, hx3, hq0, hq1, hq2, hq3,
        Set.indicator_of_notMem h0, Set.indicator_of_notMem h1,
        Set.indicator_of_mem h2, Set.indicator_of_mem h3]
      ring
    have hle_iSup : |(finiteAtomicMeasure p x).real E - (finiteAtomicMeasure q x).real E| ≤
        probTvDist (finiteAtomicMeasure p x) (finiteAtomicMeasure q x) :=
      abs_measureReal_sub_le_probTvDist _ _ hE_meas
    have hreal : |(finiteAtomicMeasure p x).real E - (finiteAtomicMeasure q x).real E| =
        1 / (k : ℝ) := by
      rw [hPE, hQE, sub_zero, abs_of_pos (by positivity : (0 : ℝ) < 1 / (k : ℝ))]
    linarith
  exact le_antisymm hle_tv hge_tv

/-! ### Theorem 1 (`th_1`): Tight Univariate Lower Bound and Attainment -/

/-- **Theorem 1(a) (`th_1_1`, lines 99–104 & 489–504 of `arXiv:2212.05820v2`)**:
for any `(P, Q) ∈ momentPairSet mP σP mQ σQ` with `mP ≠ mQ`,
`probTvDist P Q ≥ (mP - mQ)^2 / ((σP + σQ)^2 + (mP - mQ)^2)`, proved via dyadic grid
approximation (`dyadicGridProbDiscretization_tendsto`) and the finite discrete bound
(`discretePairSet_probTvDist_ge`). -/
theorem theorem_1_a {mP σP mQ σQ : ℝ} (hm_ne : mP ≠ mQ) {P Q : Measure ℝ}
    (hmem : (P, Q) ∈ momentPairSet mP σP mQ σQ) :
    (mP - mQ) ^ 2 / ((σP + σQ) ^ 2 + (mP - mQ) ^ 2) ≤ probTvDist P Q := by
  rw [mem_momentPairSet_iff] at hmem
  rcases hmem with ⟨hPp, hQp, hPlp, hQlp, hmP, hmQ, hσP, hσQ, hvP, hvQ⟩
  obtain ⟨hdisc, htv_lim, hmP_lim, hmQ_lim, hσP_lim, hσQ_lim⟩ :=
    dyadicGridProbDiscretization_tendsto hPlp hQlp
  rw [hmP] at hmP_lim
  rw [hmQ] at hmQ_lim
  rw [hvP, Real.sqrt_sq hσP] at hσP_lim
  rw [hvQ, Real.sqrt_sq hσQ] at hσQ_lim
  let δ : ℕ → ℝ := fun M ↦ 1 / (2 : ℝ) ^ (M + 2)
  let approx : ℕ → Measure ℝ × Measure ℝ := fun M ↦ dyadicGridProbDiscretization P Q M (δ M)
  let mPM : ℕ → ℝ := fun M ↦ ∫ x, x ∂(approx M).1
  let mQM : ℕ → ℝ := fun M ↦ ∫ y, y ∂(approx M).2
  let σPM : ℕ → ℝ := fun M ↦ √Var[id; (approx M).1]
  let σQM : ℕ → ℝ := fun M ↦ √Var[id; (approx M).2]
  have hdiff_lim : Tendsto (fun M ↦ mPM M - mQM M) atTop (𝓝 (mP - mQ)) :=
    hmP_lim.sub hmQ_lim
  have hne_ev : ∀ᶠ M in atTop, mPM M ≠ mQM M := by
    have h1 : ∀ᶠ M in atTop, mPM M - mQM M ≠ 0 :=
      (tendsto_nhds.mp hdiff_lim {x | x ≠ 0} isOpen_ne (sub_ne_zero.mpr hm_ne))
    filter_upwards [h1] with M hM
    exact sub_ne_zero.mp hM
  have hbound_ev : ∀ᶠ M in atTop,
      (mPM M - mQM M) ^ 2 / ((σPM M + σQM M) ^ 2 + (mPM M - mQM M) ^ 2) ≤
        probTvDist (approx M).1 (approx M).2 := by
    filter_upwards [Filter.eventually_ge_atTop 1, hne_ev] with M hM1 hneM
    obtain ⟨n, hmem_disc⟩ := hdisc M hM1
    have hP_prob : IsProbabilityMeasure (approx M).1 := by
      rcases mem_discretePairSet_iff.mp hmem_disc with ⟨xs, wp, _, hwp_nn, hwp_sum, _, _, happ1, _⟩
      rw [happ1]; exact isProbabilityMeasure_finiteAtomicMeasure xs hwp_nn hwp_sum
    have hQ_prob : IsProbabilityMeasure (approx M).2 := by
      rcases mem_discretePairSet_iff.mp hmem_disc with ⟨xs, _, wq, _, _, hwq_nn, hwq_sum, _, happ2⟩
      rw [happ2]; exact isProbabilityMeasure_finiteAtomicMeasure xs hwq_nn hwq_sum
    have hP_lp : MemLp id 2 (approx M).1 := by
      rcases mem_discretePairSet_iff.mp hmem_disc with ⟨xs, wp, _, _, _, _, _, happ1, _⟩
      rw [happ1]; exact memLp_finiteAtomicMeasure wp xs id 2
    have hQ_lp : MemLp id 2 (approx M).2 := by
      rcases mem_discretePairSet_iff.mp hmem_disc with ⟨xs, _, wq, _, _, _, _, _, happ2⟩
      rw [happ2]; exact memLp_finiteAtomicMeasure wq xs id 2
    have hmom_M : (approx M) ∈ discretePairSet n ∩
        momentPairSet (mPM M) (σPM M) (mQM M) (σQM M) :=
      ⟨hmem_disc, mem_momentPairSet_iff.mpr ⟨hP_prob, hQ_prob, hP_lp, hQ_lp, rfl, rfl,
        Real.sqrt_nonneg _, Real.sqrt_nonneg _,
        (Real.sq_sqrt (variance_nonneg id (approx M).1)).symm,
        (Real.sq_sqrt (variance_nonneg id (approx M).2)).symm⟩⟩
    exact discretePairSet_probTvDist_ge hneM hmom_M
  have hlhs_lim : Tendsto
      (fun M ↦ (mPM M - mQM M) ^ 2 / ((σPM M + σQM M) ^ 2 + (mPM M - mQM M) ^ 2))
      atTop (𝓝 ((mP - mQ) ^ 2 / ((σP + σQ) ^ 2 + (mP - mQ) ^ 2))) := by
    have hnum : Tendsto (fun M ↦ (mPM M - mQM M) ^ 2) atTop (𝓝 ((mP - mQ) ^ 2)) :=
      hdiff_lim.pow 2
    have hden : Tendsto (fun M ↦ (σPM M + σQM M) ^ 2 + (mPM M - mQM M) ^ 2)
        atTop (𝓝 ((σP + σQ) ^ 2 + (mP - mQ) ^ 2)) :=
      ((hσP_lim.add hσQ_lim).pow 2).add (hdiff_lim.pow 2)
    have hden_ne : (σP + σQ) ^ 2 + (mP - mQ) ^ 2 ≠ 0 := by
      have ha_pos : 0 < (mP - mQ) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hm_ne)
      linarith [sq_nonneg (σP + σQ)]
    exact hnum.div hden hden_ne
  exact le_of_tendsto_of_tendsto hlhs_lim htv_lim hbound_ev

/-- **Theorem 1(b) (lines 106–115 of `arXiv:2212.05820v2`)**:
for `0 ≤ σP`, `0 ≤ σQ`, `mP ≠ mQ`, and `p := (mP - mQ)^2 / ((σP + σQ)^2 + (mP - mQ)^2) ∈ (0, 1]`,
the lower bound in `theorem_1_a` is attained in `momentPairSet mP σP mQ σQ` by:
- `P = (1 - p, p, 0)`, `Q = (1 - p, 0, p)` when `0 < σP` and `0 < σQ`,
- `P = (1 - p, p)`, `Q = (1, 0)` when `0 < σP` and `σQ = 0`,
- `P = (1, 0)`, `Q = (1 - p, p)` otherwise (`σP = 0`). -/
theorem theorem_1_b {mP σP mQ σQ : ℝ} (hσP : 0 ≤ σP) (hσQ : 0 ≤ σQ) (hm_ne : mP ≠ mQ) :
    let p : ℝ := (mP - mQ) ^ 2 / ((σP + σQ) ^ 2 + (mP - mQ) ^ 2)
    (0 < p ∧ p ≤ 1) ∧
    (0 < σP → 0 < σQ → ∃ x : Fin 3 → ℝ, Function.Injective x ∧
      (finiteAtomicMeasure ![1 - p, p, 0] x, finiteAtomicMeasure ![1 - p, 0, p] x) ∈
        momentPairSet mP σP mQ σQ ∧
      probTvDist (finiteAtomicMeasure ![1 - p, p, 0] x)
        (finiteAtomicMeasure ![1 - p, 0, p] x) = p) ∧
    (0 < σP → σQ = 0 → ∃ x : Fin 2 → ℝ, Function.Injective x ∧
      (finiteAtomicMeasure ![1 - p, p] x, finiteAtomicMeasure ![1, 0] x) ∈
        momentPairSet mP σP mQ σQ ∧
      probTvDist (finiteAtomicMeasure ![1 - p, p] x)
        (finiteAtomicMeasure ![1, 0] x) = p) ∧
    (¬ (0 < σP ∧ 0 < σQ) → ¬ (0 < σP ∧ σQ = 0) → ∃ x : Fin 2 → ℝ, Function.Injective x ∧
      (finiteAtomicMeasure ![1, 0] x, finiteAtomicMeasure ![1 - p, p] x) ∈
        momentPairSet mP σP mQ σQ ∧
      probTvDist (finiteAtomicMeasure ![1, 0] x)
        (finiteAtomicMeasure ![1 - p, p] x) = p) := by
  intro p
  have ha_ne : mP - mQ ≠ 0 := sub_ne_zero.mpr hm_ne
  have ha2_pos : 0 < (mP - mQ) ^ 2 := sq_pos_of_ne_zero ha_ne
  have hd_pos : 0 < (σP + σQ) ^ 2 + (mP - mQ) ^ 2 := by positivity
  refine ⟨⟨div_pos ha2_pos hd_pos,
      (div_le_one hd_pos).mpr (by linarith [sq_nonneg (σP + σQ)])⟩,
    fun hσP_pos hσQ_pos ↦ ?_, fun hσP_pos hσQ_z ↦ ?_, fun hnot1 hnot2 ↦ ?_⟩
  · -- Case 1: `0 < σP` and `0 < σQ`
    let a := mP - mQ
    let s := σP + σQ
    have hs_pos : 0 < s := add_pos hσP_pos hσQ_pos
    let x1 := (mP * σQ + mQ * σP) / s
    let x2 := mP + σP * s / a
    let x3 := mQ - σQ * s / a
    let x : Fin 3 → ℝ := ![x1, x2, x3]
    have hx_inj : Function.Injective x := by
      have h12 : x1 ≠ x2 := by
        dsimp [x1, x2]; intro heq
        have h1 : mP * σQ + mQ * σP = (mP + σP * s / a) * s := (div_eq_iff hs_pos.ne').mp heq
        have h2 : (mP * σQ + mQ * σP) * a = (mP * a + σP * s) * s := by
          calc (mP * σQ + mQ * σP) * a = ((mP + σP * s / a) * s) * a := by rw [h1]
            _ = (mP * a + σP * s) * s := by dsimp [a]; field_simp [ha_ne]
        have hid : (mP * a + σP * s) * s - (mP * σQ + mQ * σP) * a =
            σP * (s ^ 2 + a ^ 2) := by dsimp [a, s]; ring
        have : σP * (s ^ 2 + a ^ 2) = 0 := by linarith
        nlinarith [show 0 < s ^ 2 + a ^ 2 by positivity]
      have h13 : x1 ≠ x3 := by
        dsimp [x1, x3]; intro heq
        have h1 : mP * σQ + mQ * σP = (mQ - σQ * s / a) * s := (div_eq_iff hs_pos.ne').mp heq
        have h2 : (mP * σQ + mQ * σP) * a = (mQ * a - σQ * s) * s := by
          calc (mP * σQ + mQ * σP) * a = ((mQ - σQ * s / a) * s) * a := by rw [h1]
            _ = (mQ * a - σQ * s) * s := by dsimp [a]; field_simp [ha_ne]
        have hid : (mP * σQ + mQ * σP) * a - (mQ * a - σQ * s) * s =
            σQ * (s ^ 2 + a ^ 2) := by dsimp [a, s]; ring
        have : σQ * (s ^ 2 + a ^ 2) = 0 := by linarith
        nlinarith [show 0 < s ^ 2 + a ^ 2 by positivity]
      have h23 : x2 ≠ x3 := by
        dsimp [x2, x3]; intro heq
        have h1 : (mP - mQ) * a + s ^ 2 = 0 := by
          have : (mP + σP * s / a - (mQ - σQ * s / a)) * a = 0 := by rw [heq]; ring
          calc (mP - mQ) * a + s ^ 2 = (mP + σP * s / a - (mQ - σQ * s / a)) * a := by
                dsimp [a, s]; field_simp [ha_ne]; ring
            _ = 0 := this
        have : (mP - mQ) * a + s ^ 2 = a ^ 2 + s ^ 2 := by dsimp [a]; ring
        linarith [show 0 < a ^ 2 + s ^ 2 by positivity]
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all [x]
    have hp0 : 0 ≤ p := (div_pos ha2_pos hd_pos).le
    have hp1 : p ≤ 1 := (div_le_one hd_pos).mpr (by linarith [sq_nonneg (σP + σQ)])
    have hwP_nn : ∀ i : Fin 3, 0 ≤ (![1 - p, p, 0] : Fin 3 → ℝ) i := fun i ↦ by
      fin_cases i <;> simp <;> linarith
    have hwQ_nn : ∀ i : Fin 3, 0 ≤ (![1 - p, 0, p] : Fin 3 → ℝ) i := fun i ↦ by
      fin_cases i <;> simp <;> linarith
    have hwP_sum : ∑ i : Fin 3, (![1 - p, p, 0] : Fin 3 → ℝ) i = 1 := by
      simp [Fin.sum_univ_three]
    have hwQ_sum : ∑ i : Fin 3, (![1 - p, 0, p] : Fin 3 → ℝ) i = 1 := by
      simp [Fin.sum_univ_three]
    have hx0 : x 0 = x1 := rfl
    have hx1 : x 1 = x2 := rfl
    have hx2 : x 2 = x3 := rfl
    have hwP0 : (![1 - p, p, 0] : Fin 3 → ℝ) 0 = 1 - p := rfl
    have hwP1 : (![1 - p, p, 0] : Fin 3 → ℝ) 1 = p := rfl
    have hwP2 : (![1 - p, p, 0] : Fin 3 → ℝ) 2 = 0 := rfl
    have hwQ0 : (![1 - p, 0, p] : Fin 3 → ℝ) 0 = 1 - p := rfl
    have hwQ1 : (![1 - p, 0, p] : Fin 3 → ℝ) 1 = 0 := rfl
    have hwQ2 : (![1 - p, 0, p] : Fin 3 → ℝ) 2 = p := rfl
    refine ⟨x, hx_inj, mem_momentPairSet_iff.mpr
        ⟨isProbabilityMeasure_finiteAtomicMeasure x hwP_nn hwP_sum,
          isProbabilityMeasure_finiteAtomicMeasure x hwQ_nn hwQ_sum,
          memLp_finiteAtomicMeasure _ x id 2, memLp_finiteAtomicMeasure _ x id 2,
          ?_, ?_, hσP_pos.le, hσQ_pos.le, ?_, ?_⟩, ?_⟩
    · rw [integral_finiteAtomicMeasure_real x hwP_nn, Fin.sum_univ_three,
        hwP0, hwP1, hwP2, hx0, hx1, hx2]
      dsimp [x1, x2, x3, p, a, s]
      field_simp [hs_pos.ne', ha_ne, hd_pos.ne']
      ring
    · rw [integral_finiteAtomicMeasure_real x hwQ_nn, Fin.sum_univ_three,
        hwQ0, hwQ1, hwQ2, hx0, hx1, hx2]
      dsimp [x1, x2, x3, p, a, s]
      field_simp [hs_pos.ne', ha_ne, hd_pos.ne']
      ring
    · rw [variance_finiteAtomicMeasure x hwP_nn hwP_sum]
      have hm_eq : ∑ i : Fin 3, (![1 - p, p, 0] : Fin 3 → ℝ) i * x i = mP := by
        rw [Fin.sum_univ_three, hwP0, hwP1, hwP2, hx0, hx1, hx2]
        dsimp [x1, x2, x3, p, a, s]
        field_simp [hs_pos.ne', ha_ne, hd_pos.ne']
        ring
      rw [hm_eq, Fin.sum_univ_three, hwP0, hwP1, hwP2, hx0, hx1, hx2]
      dsimp [x1, x2, x3, p, a, s]
      field_simp [hs_pos.ne', ha_ne, hd_pos.ne']
      ring
    · rw [variance_finiteAtomicMeasure x hwQ_nn hwQ_sum]
      have hm_eq : ∑ i : Fin 3, (![1 - p, 0, p] : Fin 3 → ℝ) i * x i = mQ := by
        rw [Fin.sum_univ_three, hwQ0, hwQ1, hwQ2, hx0, hx1, hx2]
        dsimp [x1, x2, x3, p, a, s]
        field_simp [hs_pos.ne', ha_ne, hd_pos.ne']
        ring
      rw [hm_eq, Fin.sum_univ_three, hwQ0, hwQ1, hwQ2, hx0, hx1, hx2]
      dsimp [x1, x2, x3, p, a, s]
      field_simp [hs_pos.ne', ha_ne, hd_pos.ne']
      ring
    · rw [probTvDist_finiteAtomicMeasure_of_injective hx_inj hwP_nn hwQ_nn]
      simp [Fin.sum_univ_three, abs_of_nonneg hp0]
      ring
  · -- Case 2: `0 < σP` and `σQ = 0`
    subst hσQ_z
    let a := mP - mQ
    let x : Fin 2 → ℝ := ![mQ, mP + σP ^ 2 / a]
    have hx_inj : Function.Injective x := by
      have hne : mQ ≠ mP + σP ^ 2 / a := by
        intro heq
        have h1 : (mP - mQ) * a + σP ^ 2 = 0 := by
          calc (mP - mQ) * a + σP ^ 2 = (mP + σP ^ 2 / a - mQ) * a := by
                dsimp [a]; field_simp [ha_ne]; ring
            _ = 0 := by rw [← heq]; ring
        have : (mP - mQ) * a + σP ^ 2 = a ^ 2 + σP ^ 2 := by dsimp [a]; ring
        linarith [show 0 < a ^ 2 + σP ^ 2 by positivity]
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all [x]
    have hp0 : 0 ≤ p := (div_pos ha2_pos hd_pos).le
    have hp1 : p ≤ 1 := (div_le_one hd_pos).mpr (by linarith [sq_nonneg (σP + 0)])
    have hwP_nn : ∀ i : Fin 2, 0 ≤ (![1 - p, p] : Fin 2 → ℝ) i := fun i ↦ by
      fin_cases i <;> simp <;> linarith
    have hwQ_nn : ∀ i : Fin 2, 0 ≤ (![1, 0] : Fin 2 → ℝ) i := fun i ↦ by
      fin_cases i <;> norm_num
    have hwP_sum : ∑ i : Fin 2, (![1 - p, p] : Fin 2 → ℝ) i = 1 := by simp [Fin.sum_univ_two]
    have hwQ_sum : ∑ i : Fin 2, (![1, 0] : Fin 2 → ℝ) i = 1 := by simp [Fin.sum_univ_two]
    refine ⟨x, hx_inj, mem_momentPairSet_iff.mpr
        ⟨isProbabilityMeasure_finiteAtomicMeasure x hwP_nn hwP_sum,
          isProbabilityMeasure_finiteAtomicMeasure x hwQ_nn hwQ_sum,
          memLp_finiteAtomicMeasure _ x id 2, memLp_finiteAtomicMeasure _ x id 2,
          ?_, ?_, hσP_pos.le, le_rfl, ?_, ?_⟩, ?_⟩
    · rw [integral_finiteAtomicMeasure_real x hwP_nn]
      simp only [Fin.sum_univ_two, x, p, a, Matrix.cons_val_zero, Matrix.cons_val_one]
      field_simp [ha_ne, hd_pos.ne']
      ring
    · rw [integral_finiteAtomicMeasure_real x hwQ_nn]
      simp [Fin.sum_univ_two, x]
    · rw [variance_finiteAtomicMeasure x hwP_nn hwP_sum]
      have hm_eq : ∑ i : Fin 2, (![1 - p, p] : Fin 2 → ℝ) i * x i = mP := by
        simp only [Fin.sum_univ_two, x, p, a, Matrix.cons_val_zero, Matrix.cons_val_one]
        field_simp [ha_ne, hd_pos.ne']
        ring
      rw [hm_eq]
      simp only [Fin.sum_univ_two, x, p, a, Matrix.cons_val_zero, Matrix.cons_val_one]
      field_simp [ha_ne, hd_pos.ne']
      ring
    · rw [variance_finiteAtomicMeasure x hwQ_nn hwQ_sum]
      simp [Fin.sum_univ_two, x]
    · rw [probTvDist_finiteAtomicMeasure_of_injective hx_inj hwP_nn hwQ_nn]
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero]
      have h1 : 1 - p - 1 = -p := by ring
      rw [h1, abs_neg, abs_of_nonneg hp0]
      ring
  · -- Case 3: otherwise (`σP = 0`)
    have hσP_z : σP = 0 := by
      rcases eq_or_lt_of_le hσP with h0 | hpos
      · exact h0.symm
      · rcases eq_or_lt_of_le hσQ with hq0 | hqpos
        · exact False.elim (hnot2 ⟨hpos, hq0.symm⟩)
        · exact False.elim (hnot1 ⟨hpos, hqpos⟩)
    subst hσP_z
    let a := mP - mQ
    let x : Fin 2 → ℝ := ![mP, mQ - σQ ^ 2 / a]
    have hx_inj : Function.Injective x := by
      have hne : mP ≠ mQ - σQ ^ 2 / a := by
        intro heq
        have h1 : (mP - mQ) * a + σQ ^ 2 = 0 := by
          calc (mP - mQ) * a + σQ ^ 2 = (mP - (mQ - σQ ^ 2 / a)) * a := by
                dsimp [a]; field_simp [ha_ne]; ring
            _ = 0 := by rw [heq]; ring
        have : (mP - mQ) * a + σQ ^ 2 = a ^ 2 + σQ ^ 2 := by dsimp [a]; ring
        linarith [show 0 < a ^ 2 + σQ ^ 2 by positivity]
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all [x]
    have hp0 : 0 ≤ p := (div_pos ha2_pos hd_pos).le
    have hp1 : p ≤ 1 := (div_le_one hd_pos).mpr (by linarith [sq_nonneg (0 + σQ)])
    have hwP_nn : ∀ i : Fin 2, 0 ≤ (![1, 0] : Fin 2 → ℝ) i := fun i ↦ by
      fin_cases i <;> norm_num
    have hwQ_nn : ∀ i : Fin 2, 0 ≤ (![1 - p, p] : Fin 2 → ℝ) i := fun i ↦ by
      fin_cases i <;> simp <;> linarith
    have hwP_sum : ∑ i : Fin 2, (![1, 0] : Fin 2 → ℝ) i = 1 := by simp [Fin.sum_univ_two]
    have hwQ_sum : ∑ i : Fin 2, (![1 - p, p] : Fin 2 → ℝ) i = 1 := by simp [Fin.sum_univ_two]
    refine ⟨x, hx_inj, mem_momentPairSet_iff.mpr
        ⟨isProbabilityMeasure_finiteAtomicMeasure x hwP_nn hwP_sum,
          isProbabilityMeasure_finiteAtomicMeasure x hwQ_nn hwQ_sum,
          memLp_finiteAtomicMeasure _ x id 2, memLp_finiteAtomicMeasure _ x id 2,
          ?_, ?_, le_rfl, hσQ, ?_, ?_⟩, ?_⟩
    · rw [integral_finiteAtomicMeasure_real x hwP_nn]
      simp [Fin.sum_univ_two, x]
    · rw [integral_finiteAtomicMeasure_real x hwQ_nn]
      simp only [Fin.sum_univ_two, x, p, a, Matrix.cons_val_zero, Matrix.cons_val_one]
      field_simp [ha_ne, hd_pos.ne']
      ring
    · rw [variance_finiteAtomicMeasure x hwP_nn hwP_sum]
      simp [Fin.sum_univ_two, x]
    · rw [variance_finiteAtomicMeasure x hwQ_nn hwQ_sum]
      have hm_eq : ∑ i : Fin 2, (![1 - p, p] : Fin 2 → ℝ) i * x i = mQ := by
        simp only [Fin.sum_univ_two, x, p, a, Matrix.cons_val_zero, Matrix.cons_val_one]
        field_simp [ha_ne, hd_pos.ne']
        ring
      rw [hm_eq]
      simp only [Fin.sum_univ_two, x, p, a, Matrix.cons_val_zero, Matrix.cons_val_one]
      field_simp [ha_ne, hd_pos.ne']
      ring
    · rw [probTvDist_finiteAtomicMeasure_of_injective hx_inj hwP_nn hwQ_nn]
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        zero_sub, abs_neg]
      have h1 : 1 - (1 - p) = p := by ring
      rw [h1, abs_of_nonneg hp0]
      ring

/-- **Theorem 1(c) (`th_1_3`, Eq. (2), lines 117–123 & 506–524 of `arXiv:2212.05820v2`)**:
when `mP = mQ` and `0 ≤ σP`, `0 ≤ σQ`, the infimum of `probTvDist P Q` over
`(P, Q) ∈ momentPairSet mP σP mQ σQ` is `0`. -/
theorem theorem_1_c {mP σP mQ σQ : ℝ} (hσP : 0 ≤ σP) (hσQ : 0 ≤ σQ) (hm_eq : mP = mQ) :
    sInf {t : ℝ | ∃ P Q : Measure ℝ,
      (P, Q) ∈ momentPairSet mP σP mQ σQ ∧ t = probTvDist P Q} = 0 := by
  subst hm_eq
  let S := {t : ℝ | ∃ P Q : Measure ℝ,
    (P, Q) ∈ momentPairSet mP σP mP σQ ∧ t = probTvDist P Q}
  have hS_ne : S.Nonempty := by
    obtain ⟨⟨P, Q⟩, hmem⟩ := nonempty_momentPairSet (mP := mP) (mQ := mP) hσP hσQ
    exact ⟨probTvDist P Q, P, Q, hmem, rfl⟩
  have hS_bdd : BddBelow S :=
    ⟨0, by rintro t ⟨P, Q, _, ht_eq⟩; exact ht_eq ▸ probTvDist_nonneg P Q⟩
  refine le_antisymm ?_ (le_csInf hS_ne fun t ⟨P, Q, _, ht_eq⟩ ↦ ht_eq ▸ probTvDist_nonneg P Q)
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  rw [zero_add]
  rcases lt_trichotomy σP σQ with hlt | heq | hgt
  · obtain ⟨k, hk⟩ := exists_nat_gt (1 / ε)
    let k' := max k 2
    have hk'_pos : (0 : ℝ) < (k' : ℝ) := by
      have : (2 : ℝ) ≤ (k' : ℝ) := by exact_mod_cast le_max_right k 2
      linarith
    obtain ⟨hmem_swap, htv_swap⟩ := fourPointEqualMeanSeq_mem_and_tv (m := mP) hσP hlt
      (le_max_right k 2)
    have hmem : (fourPointEqualMeanSeq mP σQ σP k').swap ∈ momentPairSet mP σP mP σQ :=
      (momentPairSet_swap_iff (mP := mP) (σP := σP) (mQ := mP) (σQ := σQ)).mpr hmem_swap
    have htv : probTvDist (fourPointEqualMeanSeq mP σQ σP k').2
        (fourPointEqualMeanSeq mP σQ σP k').1 = 1 / (k' : ℝ) := by
      rw [probTvDist_comm, htv_swap]
    have hle_ε : 1 / (k' : ℝ) ≤ ε := by
      have hk_le : (k : ℝ) ≤ (k' : ℝ) := by exact_mod_cast le_max_left k 2
      have h1 : 1 / ε < (k' : ℝ) := hk.trans_le hk_le
      exact (div_le_iff₀ hk'_pos).mpr (by
        have := (div_lt_iff₀ hε).mp h1
        linarith)
    exact (csInf_le hS_bdd ⟨_, _, hmem, htv.symm⟩).trans hle_ε
  · subst heq
    obtain ⟨⟨P, _⟩, hmemP⟩ := nonempty_momentPairSet (mP := mP) (mQ := mP) hσP hσP
    rw [mem_momentPairSet_iff] at hmemP
    have hPP : (P, P) ∈ momentPairSet mP σP mP σP :=
      mem_momentPairSet_iff.mpr ⟨hmemP.1, hmemP.1, hmemP.2.2.1, hmemP.2.2.1,
        hmemP.2.2.2.2.1, hmemP.2.2.2.2.1, hσP, hσP,
        hmemP.2.2.2.2.2.2.2.2.1, hmemP.2.2.2.2.2.2.2.2.1⟩
    have h0 : (0 : ℝ) ∈ S := ⟨P, P, hPP, (probTvDist_self P).symm⟩
    exact (csInf_le hS_bdd h0).trans hε.le
  · obtain ⟨k, hk⟩ := exists_nat_gt (1 / ε)
    let k' := max k 2
    have hk'_pos : (0 : ℝ) < (k' : ℝ) := by
      have : (2 : ℝ) ≤ (k' : ℝ) := by exact_mod_cast le_max_right k 2
      linarith
    obtain ⟨hmem, htv⟩ := fourPointEqualMeanSeq_mem_and_tv (m := mP) hσQ hgt (le_max_right k 2)
    have hle_ε : 1 / (k' : ℝ) ≤ ε := by
      have hk_le : (k : ℝ) ≤ (k' : ℝ) := by exact_mod_cast le_max_left k 2
      have h1 : 1 / ε < (k' : ℝ) := hk.trans_le hk_le
      exact (div_le_iff₀ hk'_pos).mpr (by
        have := (div_lt_iff₀ hε).mp h1
        linarith)
    exact (csInf_le hS_bdd ⟨_, _, hmem, htv.symm⟩).trans hle_ε

/-- **Theorem 1 (`th_1`, lines 95–124 of `arXiv:2212.05820v2`)**:
complete univariate lower bound, attainment on 2- or 3-point distributions when `mP ≠ mQ`, and
vanishing infimum when `mP = mQ`. -/
theorem theorem_1 {mP σP mQ σQ : ℝ} (hσP : 0 ≤ σP) (hσQ : 0 ≤ σQ) :
    (mP ≠ mQ →
      (∀ P Q : Measure ℝ, (P, Q) ∈ momentPairSet mP σP mQ σQ →
        (mP - mQ) ^ 2 / ((σP + σQ) ^ 2 + (mP - mQ) ^ 2) ≤ probTvDist P Q) ∧
      (let p := (mP - mQ) ^ 2 / ((σP + σQ) ^ 2 + (mP - mQ) ^ 2)
       (0 < p ∧ p ≤ 1) ∧
       (0 < σP → 0 < σQ → ∃ x : Fin 3 → ℝ, Function.Injective x ∧
         (finiteAtomicMeasure ![1 - p, p, 0] x, finiteAtomicMeasure ![1 - p, 0, p] x) ∈
           momentPairSet mP σP mQ σQ ∧
         probTvDist (finiteAtomicMeasure ![1 - p, p, 0] x)
           (finiteAtomicMeasure ![1 - p, 0, p] x) = p) ∧
       (0 < σP → σQ = 0 → ∃ x : Fin 2 → ℝ, Function.Injective x ∧
         (finiteAtomicMeasure ![1 - p, p] x, finiteAtomicMeasure ![1, 0] x) ∈
           momentPairSet mP σP mQ σQ ∧
         probTvDist (finiteAtomicMeasure ![1 - p, p] x)
           (finiteAtomicMeasure ![1, 0] x) = p) ∧
       (¬ (0 < σP ∧ 0 < σQ) → ¬ (0 < σP ∧ σQ = 0) → ∃ x : Fin 2 → ℝ, Function.Injective x ∧
         (finiteAtomicMeasure ![1, 0] x, finiteAtomicMeasure ![1 - p, p] x) ∈
           momentPairSet mP σP mQ σQ ∧
         probTvDist (finiteAtomicMeasure ![1, 0] x)
           (finiteAtomicMeasure ![1 - p, p] x) = p))) ∧
    (mP = mQ →
      sInf {t : ℝ | ∃ P Q : Measure ℝ,
        (P, Q) ∈ momentPairSet mP σP mQ σQ ∧ t = probTvDist P Q} = 0) :=
  ⟨fun hm_ne ↦ ⟨fun _ _ hmem ↦ theorem_1_a hm_ne hmem, theorem_1_b hσP hσQ hm_ne⟩,
    theorem_1_c hσP hσQ⟩

end Papers.arxiv_2212_05820
