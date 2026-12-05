module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cong Ma, Reese Pathak, Martin J.
   Wainwright, "Optimally tackling covariate shift in RKHS-based nonparametric regression",
   arXiv:2205.02986, https://arxiv.org/abs/2205.02986, DOI: https://doi.org/10.1214/23-aos2268.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_02986.ConstrainedERMKeyFun

/-!
# Sub-Optimality of Constrained Empirical Risk Minimization under Covariate Shift

This module completes the formalization of Section 3.3 and Appendix B of Ma, Pathak, and
Wainwright under standard Lean axioms, building on `ConstrainedERMKeyFun`:

1. **Impossible-set lower bound**:
   `constrained_keyFun_impossible_set_goodEvent` and `constrained_keyFun_impossible_set`,
   established via a direct completing-the-square lower bound on `constrainedReducedObj`.
2. **Measurable constrained-ERM selector**: `exists_measurable_isConstrainedERM`, constructed as
   the pointwise Tikhonov-regularization limit of unique minimizers over the compact unit RKHS
   ball of `MercerSpace (constrainedMercerSystem n)`.
3. **Sub-optimality lower bound**:
   `constrainedERM_witness_lower_bound` on the hard instance `constrainedHardFn` and the headline
   existential theorem `constrainedERM_lower_bound`.
-/

public section

open MeasureTheory ProbabilityTheory ContinuousLinearMap
open scoped BigOperators ENNReal NNReal InnerProductSpace Topology

namespace Papers.arxiv_2205_02986

noncomputable section

/-! ### 1. Impossible-Set Lower Bound -/

private lemma rpow_three_halves_eq {B : ℝ} (hB : 0 ≤ B) :
    B ^ ((3 : ℝ) / 2) = B * Real.sqrt B := by
  rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num]
  rcases hB.eq_or_lt with rfl | hB_pos
  · norm_num
  · rw [Real.rpow_add hB_pos, Real.rpow_one, Real.sqrt_eq_rpow]

private lemma sum_fin_split_zero {n : ℕ} (hn : 1 ≤ n) (g : Fin n → ℝ) :
    (∑ j : Fin n, g j) =
      g ⟨0, hn⟩ + ∑ j ∈ Finset.Ico 1 n, (if h : j < n then g ⟨j, h⟩ else 0) := by
  have heq : (∑ j : Fin n, g j) = ∑ j : Fin n, (if h : j.1 < n then g ⟨j.1, h⟩ else 0) :=
    Finset.sum_congr rfl fun j _ ↦ by simp [j.2]
  rw [heq, Fin.sum_univ_eq_sum_range (fun j ↦ if h : j < n then g ⟨j, h⟩ else 0) n]
  have hsplit : Finset.range n = insert 0 (Finset.Ico 1 n) := by
    ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
  have h0 : (0 : ℕ) < n := hn
  rw [hsplit, Finset.sum_insert (by simp)]; simp [h0]

private lemma constrained_keyFun_impossible_set_det {n : ℕ} {B : ℝ} (hn : 1 ≤ n) (hB : 1 ≤ B)
    (hB_lo : constrainedC1 * (Real.log (n : ℝ)) ^ 2 ≤ B)
    (hB_hi : B ≤ constrainedC2 * (n : ℝ) ^ ((2 : ℝ) / 3))
    {x : Fin n → ℕ → ℝ} {w : Fin n → ℝ}
    (hx_cov : x ∈ constrainedGoodCovEvent B n)
    (hv0 : |constrainedNoiseVec n x w 0| ≤ 10 / Real.sqrt ((n : ℝ) * B))
    (heff : constrainedEffWeightedSum B ((2 : ℝ) * 3000 ^ 2) n x w ≤
      (45 / 8 : ℝ) * (Real.sqrt (B / ((2 : ℝ) * 3000 ^ 2)) / (n : ℝ)))
    {t : ℝ} (ht01 : t ∈ Set.Icc (0 : ℝ) 1)
    (ht_close : (1 - t) ^ 2 ≤ (2 * constrainedC3) * B ^ 3 / (n : ℝ) ^ 2) :
    -(1 / 128 : ℝ) * Real.sqrt B / (n : ℝ) < constrainedKeyFun hn x w t := by
  obtain ⟨_, _, _, _, _, _, hlog_le, hsqrt_Bn⟩ := constrainedERM_param_bounds hB hB_lo hB_hi
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hB_pos : 0 < B := by linarith
  let β_cbrt : ℝ := 1 / 3000
  let β : ℝ := β_cbrt ^ 3
  let α_imp : ℝ := (2 : ℝ) * 3000 ^ 2
  let ξ₀ : ℝ := 3000 ^ 2 / B
  have h2c3 : 2 * constrainedC3 = β ^ 2 / 4 := by
    rw [constrainedC3_def]; dsimp [β, β_cbrt]; norm_num
  have h1_sub_t : 1 - t ≤ β * B ^ ((3 : ℝ) / 2) / (2 * (n : ℝ)) := by
    have hsq_rhs : (2 * constrainedC3) * B ^ 3 / (n : ℝ) ^ 2 =
        (β * B ^ ((3 : ℝ) / 2) / (2 * (n : ℝ))) ^ 2 := by
      rw [h2c3, div_pow, mul_pow, mul_pow, show (B ^ ((3 : ℝ) / 2)) ^ 2 = B ^ 3 by
        rw [← Real.rpow_natCast (B ^ _), ← Real.rpow_mul hB_pos.le]; norm_num]
      ring
    rw [hsq_rhs] at ht_close
    have hlhs_nn : 0 ≤ 1 - t := by linarith [ht01.2]
    have hrhs_nn : 0 ≤ β * B ^ ((3 : ℝ) / 2) / (2 * (n : ℝ)) := by positivity
    nlinarith
  have h1_sub_t2 : 1 - t ^ 2 ≤ β * B ^ ((3 : ℝ) / 2) / (n : ℝ) := by
    have h1t : 1 + t ≤ 2 := by linarith [ht01.2]
    calc 1 - t ^ 2 = (1 - t) * (1 + t) := by ring
      _ ≤ (β * B ^ ((3 : ℝ) / 2) / (2 * (n : ℝ))) * 2 :=
          mul_le_mul h1_sub_t h1t (by linarith [ht01.1]) (by positivity)
      _ = β * B ^ ((3 : ℝ) / 2) / (n : ℝ) := by ring
  have h_lower_all : ∀ θ : Fin n → ℝ,
      (∑ j : Fin n, (θ j) ^ 2 / constrainedEigenval n j.1) ≤ 1 →
      θ ⟨0, hn⟩ = t →
      -(1 / 200 : ℝ) * (Real.sqrt B / (n : ℝ)) ≤ constrainedReducedObj n x w θ := by
    intro θ hfeas ht0
    let H := MercerSpace (constrainedMercerSystem n)
    let hM := mercerRKHS_mercerSpace (constrainedMercerSystem n)
    let f : H := constrainedMkTheta n θ
    let f_star : H := constrainedHardFn hn
    have hf_sub_norm : ‖f - f_star‖ ≤ 2 := by
      have hf1 : ‖f‖ ≤ 1 := by
        have hsq : ‖f‖ ^ 2 ≤ 1 := by rw [norm_sq_constrainedMkTheta]; exact hfeas
        nlinarith [norm_nonneg f]
      exact (norm_sub_le f f_star).trans (by linarith [norm_constrainedHardFn hn])
    have hcov := constrainedGoodCovEvent_le_empirical_sq hB hx_cov hf_sub_norm
    have hcoord0 : mercerCoord hM (f - f_star) 0 = t - 1 := by
      rw [mercerCoord_sub, mercerCoord_constrainedMkTheta,
        mercerCoord_constrainedHardFn, constrainedHardTheta_apply]
      have h0n : 0 < n := hn
      simp [h0n, ht0]
    have hcoord_tail : ∑ j ∈ Finset.Ico 1 n, (mercerCoord hM (f - f_star) j) ^ 2 =
        ∑ j ∈ Finset.Ico 1 n, (if h : j < n then (θ ⟨j, h⟩) ^ 2 else 0) := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj1 : j ≠ 0 := by rw [Finset.mem_Ico] at hj; omega
      have hjn : j < n := (Finset.mem_Ico.mp hj).2
      rw [mercerCoord_sub, mercerCoord_constrainedMkTheta,
        mercerCoord_constrainedHardFn, constrainedHardTheta_apply]
      simp [hj1, hjn]
    have hemp_eq : ∑ i : Fin n, ((f - f_star) (x i)) ^ 2 =
        ∑ i : Fin n, (constrainedMkTheta n θ (x i) - lowerBoundEigenfun 0 (x i)) ^ 2 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← RKHS.eval_apply (x i), map_sub, RKHS.eval_apply, RKHS.eval_apply,
        constrainedHardFn_apply]
    rw [hemp_eq, hcoord0, hcoord_tail] at hcov
    have hlin_split : ∑ j : Fin n, constrainedNoiseVec n x w j.1 *
        (θ j - if j.1 = 0 then 1 else 0) =
        constrainedNoiseVec n x w 0 * (t - 1) + ∑ j ∈ Finset.Ico 1 n,
          (if h : j < n then constrainedNoiseVec n x w j * θ ⟨j, h⟩ else 0) := by
      rw [sum_fin_split_zero hn]
      simp only [↓reduceIte, ht0]
      congr 1; refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj1 : j ≠ 0 := by rw [Finset.mem_Ico] at hj; omega
      have hjn : j < n := (Finset.mem_Ico.mp hj).2
      simp [hjn, hj1]
    have hrem_slack : ∑ j ∈ Finset.Ico 1 n,
        (if h : j < n then (θ ⟨j, h⟩) ^ 2 / constrainedEigenval n j else 0) ≤ 1 - t ^ 2 := by
      rw [sum_fin_split_zero hn] at hfeas
      have h0 : (θ ⟨0, hn⟩) ^ 2 / constrainedEigenval n 0 = t ^ 2 := by
        have h0n : 0 < n := hn
        simp [ht0, constrainedEigenval_apply, h0n]
      linarith only [hfeas, h0]
    have hquad_term (j : ℕ) (hj : j ∈ Finset.Ico 1 n) :
        -(2 * ((constrainedNoiseVec n x w j) ^ 2 / (1 + α_imp / (B * constrainedEigenval n j)))) ≤
          (1 / 2 : ℝ) * (if h : j < n then (θ ⟨j, h⟩) ^ 2 else 0) -
            2 * (if h : j < n then constrainedNoiseVec n x w j * θ ⟨j, h⟩ else 0) +
            ξ₀ * (if h : j < n then (θ ⟨j, h⟩) ^ 2 / constrainedEigenval n j else 0) := by
      have hjn : j < n := (Finset.mem_Ico.mp hj).2
      have hμj : 0 < constrainedEigenval n j := by
        rw [constrainedEigenval_apply, ite_eq_left_iff.mpr fun h ↦ absurd hjn h]; positivity
      simp only [hjn, ↓reduceDIte]
      let A_j : ℝ := (1 / 2 : ℝ) + ξ₀ / constrainedEigenval n j
      have hA_pos : 0 < A_j := by dsimp [A_j, ξ₀]; positivity
      have hsq_comp : 0 ≤ (A_j * θ ⟨j, hjn⟩ - constrainedNoiseVec n x w j) ^ 2 / A_j := by
        positivity
      have hA_eq : (1 / 2 : ℝ) * (θ ⟨j, hjn⟩) ^ 2 +
          ξ₀ * ((θ ⟨j, hjn⟩) ^ 2 / constrainedEigenval n j) = A_j * (θ ⟨j, hjn⟩) ^ 2 := by
        dsimp [A_j]; ring
      have hid1 : A_j * (θ ⟨j, hjn⟩) ^ 2 -
          2 * (constrainedNoiseVec n x w j * θ ⟨j, hjn⟩) +
          (constrainedNoiseVec n x w j) ^ 2 / A_j =
          (A_j * θ ⟨j, hjn⟩ - constrainedNoiseVec n x w j) ^ 2 / A_j := by
        field_simp [hA_pos.ne']; ring
      have hid2 : (constrainedNoiseVec n x w j) ^ 2 / A_j =
          2 * ((constrainedNoiseVec n x w j) ^ 2 /
            (1 + α_imp / (B * constrainedEigenval n j))) := by
        dsimp [A_j, α_imp, ξ₀]; field_simp [hB_pos.ne', hμj.ne']
      linarith only [hsq_comp, hA_eq, hid1, hid2]
    have hrem_lb : -(ξ₀ * (1 - t ^ 2)) - 2 * constrainedEffWeightedSum B α_imp n x w ≤
        (1 / 2 : ℝ) * (∑ j ∈ Finset.Ico 1 n, (if h : j < n then (θ ⟨j, h⟩) ^ 2 else 0)) -
          2 * ∑ j ∈ Finset.Ico 1 n,
            (if h : j < n then constrainedNoiseVec n x w j * θ ⟨j, h⟩ else 0) := by
      have hsum_q := Finset.sum_le_sum hquad_term
      rw [Finset.sum_neg_distrib, ← Finset.mul_sum, ← constrainedEffWeightedSum_def] at hsum_q
      simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum_q
      have hξ_le : ξ₀ * ∑ j ∈ Finset.Ico 1 n,
          (if h : j < n then (θ ⟨j, h⟩) ^ 2 / constrainedEigenval n j else 0) ≤
          ξ₀ * (1 - t ^ 2) :=
        mul_le_mul_of_nonneg_left hrem_slack (by dsimp [ξ₀]; positivity)
      linarith only [hsum_q, hξ_le]
    have hT2_lb : -(20 / (10 : ℝ) ^ 6) * (Real.sqrt B / (n : ℝ)) ≤
        -(2 * (constrainedNoiseVec n x w 0 * (t - 1))) := by
      have h1 : -(2 * |constrainedNoiseVec n x w 0| * (1 - t)) ≤
          -(2 * (constrainedNoiseVec n x w 0 * (t - 1))) := by
        have habs : -constrainedNoiseVec n x w 0 ≤ |constrainedNoiseVec n x w 0| := neg_le_abs _
        nlinarith only [habs, show 0 ≤ 1 - t by linarith only [ht01.2]]
      have heq : 2 * (10 / Real.sqrt ((n : ℝ) * B)) * (β * B ^ ((3 : ℝ) / 2) / (n : ℝ)) =
          20 * β * (Real.sqrt B / (n : ℝ)) * Real.sqrt (B / (n : ℝ)) := by
        rw [rpow_three_halves_eq hB_pos.le, Real.sqrt_mul hn_pos.le B, Real.sqrt_div hB_pos.le]
        field_simp [hn_pos.ne', (Real.sqrt_pos.mpr hB_pos).ne', (Real.sqrt_pos.mpr hn_pos).ne']
        rw [Real.sq_sqrt hB_pos.le]; ring
      have h1_sub_t_full : 1 - t ≤ β * B ^ ((3 : ℝ) / 2) / (n : ℝ) := by
        have hhalf : β * B ^ ((3 : ℝ) / 2) / (2 * (n : ℝ)) =
            (1 / 2 : ℝ) * (β * B ^ ((3 : ℝ) / 2) / (n : ℝ)) := by ring
        have hpos : 0 ≤ β * B ^ ((3 : ℝ) / 2) / (n : ℝ) := by positivity
        linarith only [h1_sub_t, hhalf, hpos]
      have h2 : 2 * |constrainedNoiseVec n x w 0| * (1 - t) ≤
          (20 / (10 : ℝ) ^ 6) * (Real.sqrt B / (n : ℝ)) :=
        calc 2 * |constrainedNoiseVec n x w 0| * (1 - t)
            ≤ 2 * (10 / Real.sqrt ((n : ℝ) * B)) * (β * B ^ ((3 : ℝ) / 2) / (n : ℝ)) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hv0 (by positivity)) h1_sub_t_full
                (by linarith only [ht01.2]) (by positivity)
          _ = 20 * β * (Real.sqrt B / (n : ℝ)) * Real.sqrt (B / (n : ℝ)) := heq
          _ ≤ 20 * β * (Real.sqrt B / (n : ℝ)) * (1 / (10 : ℝ) ^ 6) :=
              mul_le_mul_of_nonneg_left hsqrt_Bn (by positivity)
          _ = (20 * β / (10 : ℝ) ^ 6) * (Real.sqrt B / (n : ℝ)) := by ring
          _ ≤ (20 / (10 : ℝ) ^ 6) * (Real.sqrt B / (n : ℝ)) :=
              mul_le_mul_of_nonneg_right (by dsimp [β, β_cbrt]; norm_num) (by positivity)
      linarith only [h1, h2]
    have h2lam_lb : -(320 / (10 : ℝ) ^ 9) * (Real.sqrt B / (n : ℝ)) ≤
        -(2 * (160 * Real.log (n : ℝ) / (n : ℝ))) := by
      have hle : 2 * (160 * Real.log (n : ℝ) / (n : ℝ)) ≤
          (320 / (10 : ℝ) ^ 9) * (Real.sqrt B / (n : ℝ)) := by
        calc 2 * (160 * Real.log (n : ℝ) / (n : ℝ))
            ≤ 2 * (160 * (Real.sqrt B / (10 : ℝ) ^ 9) / (n : ℝ)) := by gcongr
          _ = (320 / (10 : ℝ) ^ 9) * (Real.sqrt B / (n : ℝ)) := by ring
      linarith only [hle]
    have hξ_lb : -(1 / 3000 : ℝ) * (Real.sqrt B / (n : ℝ)) ≤ -(ξ₀ * (1 - t ^ 2)) := by
      have h1 : ξ₀ * (1 - t ^ 2) ≤ (1 / 3000 : ℝ) * (Real.sqrt B / (n : ℝ)) := by
        calc ξ₀ * (1 - t ^ 2)
            ≤ (3000 ^ 2 / B) * (β * B ^ ((3 : ℝ) / 2) / (n : ℝ)) :=
              mul_le_mul_of_nonneg_left h1_sub_t2 (by dsimp [ξ₀]; positivity)
          _ = (1 / 3000 : ℝ) * (Real.sqrt B / (n : ℝ)) := by
              rw [rpow_three_halves_eq hB_pos.le]; dsimp [β, β_cbrt]
              field_simp [hB_pos.ne', hn_pos.ne']
      linarith only [h1]
    have heff_lb : -(3 / 800 : ℝ) * (Real.sqrt B / (n : ℝ)) ≤
        -(2 * constrainedEffWeightedSum B α_imp n x w) := by
      have hsqrt2 : (1 : ℝ) ≤ Real.sqrt 2 := Real.one_le_sqrt.mpr (by norm_num)
      have hrt : Real.sqrt (B / α_imp) ≤ Real.sqrt B / 3000 := by
        rw [Real.sqrt_div hB_pos.le]
        have hden : 3000 ≤ Real.sqrt α_imp := by
          dsimp [α_imp]
          rw [show (2 : ℝ) * 3000 ^ 2 = 3000 ^ 2 * 2 by ring,
            Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
          linarith only [hsqrt2]
        exact div_le_div_of_nonneg_left (Real.sqrt_nonneg B) (by norm_num) hden
      have h1 : 2 * constrainedEffWeightedSum B α_imp n x w ≤
          (3 / 800 : ℝ) * (Real.sqrt B / (n : ℝ)) := by
        calc 2 * constrainedEffWeightedSum B α_imp n x w
            ≤ 2 * ((45 / 8 : ℝ) * (Real.sqrt (B / α_imp) / (n : ℝ))) := by gcongr
          _ ≤ 2 * ((45 / 8 : ℝ) * ((Real.sqrt B / 3000) / (n : ℝ))) := by gcongr
          _ = (3 / 800 : ℝ) * (Real.sqrt B / (n : ℝ)) := by ring
      linarith only [h1]
    have h0_sq : 0 ≤ (1 / 2 : ℝ) * ((1 / B) * (t - 1) ^ 2) := by positivity
    rw [constrainedReducedObj_apply, hlin_split]
    have hcoeff : -(1 / 200 : ℝ) * (Real.sqrt B / (n : ℝ)) ≤
        -(20 / (10 : ℝ) ^ 6 + 320 / (10 : ℝ) ^ 9 + 1 / 3000 + 3 / 800) *
          (Real.sqrt B / (n : ℝ)) :=
      mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    linarith only [hcov, hrem_lb, hT2_lb, h2lam_lb, hξ_lb, heff_lb, h0_sq, hcoeff]
  have hlt_c : -(1 / 128 : ℝ) * Real.sqrt B / (n : ℝ) <
      -(1 / 200 : ℝ) * (Real.sqrt B / (n : ℝ)) := by
    have hpos : 0 < Real.sqrt B / (n : ℝ) := by positivity
    have heq : -(1 / 128 : ℝ) * Real.sqrt B / (n : ℝ) =
        -(1 / 128 : ℝ) * (Real.sqrt B / (n : ℝ)) := by ring
    linarith only [hpos, heq]
  exact hlt_c.trans_le (le_constrainedKeyFun_of_forall hn x w
    (abs_le.mpr ⟨by linarith only [ht01.1], ht01.2⟩) h_lower_all)

/-- Good-event refinement of `constrained_keyFun_impossible_set` returning a measurable event `E`
of probability at least `3/4`. -/
theorem constrained_keyFun_impossible_set_goodEvent {n : ℕ} (hn : 1 ≤ n) {B : ℝ} (hB : 1 ≤ B)
    (hB_lo : constrainedC1 * (Real.log (n : ℝ)) ^ 2 ≤ B)
    (hB_hi : B ≤ constrainedC2 * (n : ℝ) ^ ((2 : ℝ) / 3)) :
    let μ_sample :=
      sampleMeasure (constrainedSource B) (Kernel.const (ℕ → ℝ) (gaussianReal 0 1)) n
    ∃ E : Set ((Fin n → ℕ → ℝ) × (Fin n → ℝ)),
      MeasurableSet E ∧ (3 / 4 : ℝ) ≤ μ_sample.real E ∧
        ∀ xw ∈ E, ∀ t ∈ Set.Icc (0 : ℝ) 1,
          (1 - t) ^ 2 ≤ (2 * constrainedC3) * B ^ 3 / (n : ℝ) ^ 2 →
            -(1 / 128 : ℝ) * Real.sqrt B / (n : ℝ) < constrainedKeyFun hn xw.1 xw.2 t := by
  intro μ_sample
  obtain ⟨hE_meas, hE_prob⟩ := constrainedERM_three_event_prob hn hB hB_lo hB_hi
    ((2 : ℝ) * 3000 ^ 2) (by norm_num) le_rfl
  refine ⟨_, hE_meas, hE_prob, fun xw hxw t ht01 ht_close ↦ ?_⟩
  exact constrained_keyFun_impossible_set_det hn hB hB_lo hB_hi
    hxw.1 hxw.2.1 hxw.2.2.2 ht01 ht_close

/-- Impossible-set lower bound: with
probability at least `3/4`, `g(t) > -(1/128) √B / n` simultaneously for all `t ∈ [0, 1]` satisfying
`(1 - t)² ≤ 2 c₃ B³ / n²`. -/
theorem constrained_keyFun_impossible_set {n : ℕ} (hn : 1 ≤ n) {B : ℝ} (hB : 1 ≤ B)
    (hB_lo : constrainedC1 * (Real.log (n : ℝ)) ^ 2 ≤ B)
    (hB_hi : B ≤ constrainedC2 * (n : ℝ) ^ ((2 : ℝ) / 3)) :
    let μ_sample :=
      sampleMeasure (constrainedSource B) (Kernel.const (ℕ → ℝ) (gaussianReal 0 1)) n
    (3 / 4 : ℝ) ≤ μ_sample.real {xw : (Fin n → ℕ → ℝ) × (Fin n → ℝ) |
      ∀ t ∈ Set.Icc (0 : ℝ) 1,
        (1 - t) ^ 2 ≤ (2 * constrainedC3) * B ^ 3 / (n : ℝ) ^ 2 →
          -(1 / 128 : ℝ) * Real.sqrt B / (n : ℝ) < constrainedKeyFun hn xw.1 xw.2 t} := by
  intro μ_sample
  have _ : IsProbabilityMeasure (constrainedSource B) := isProbabilityMeasure_constrainedSource hB
  have _ : IsProbabilityMeasure μ_sample := instIsProbabilityMeasureSampleMeasure _ _ _
  obtain ⟨E, _, hE_prob, hE_sub⟩ :=
    constrained_keyFun_impossible_set_goodEvent hn hB hB_lo hB_hi
  exact hE_prob.trans (measureReal_mono hE_sub)

/-! ### 2. Measurable Constrained-ERM Selector -/

private lemma finiteDimensional_mercerSpace_constrained (n : ℕ) :
    Module.Finite ℝ (MercerSpace (constrainedMercerSystem n)) := by
  let L : (Fin n → ℝ) →ₗ[ℝ] MercerSpace (constrainedMercerSystem n) :=
    { toFun := constrainedMkTheta n
      map_add' := fun θ₁ θ₂ ↦ by
        apply RKHS.ext; intro x
        rw [constrainedMkTheta_apply, ← RKHS.eval_apply x, map_add, RKHS.eval_apply,
          RKHS.eval_apply, constrainedMkTheta_apply, constrainedMkTheta_apply,
          ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ by dsimp; ring
      map_smul' := fun c θ ↦ by
        apply RKHS.ext; intro x
        rw [constrainedMkTheta_apply, ← RKHS.eval_apply x, map_smul, RKHS.eval_apply,
          smul_eq_mul, RingHom.id_apply, constrainedMkTheta_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by dsimp; ring }
  exact Module.Finite.of_surjective L fun f ↦
    ⟨fun j ↦ mercerCoord (mercerRKHS_mercerSpace (constrainedMercerSystem n)) f j.1,
      constrainedMkTheta_mercerCoord f⟩

private lemma continuous_mercerCoord_constrained (n j : ℕ) :
    Continuous (fun f : MercerSpace (constrainedMercerSystem n) ↦
      mercerCoord (mercerRKHS_mercerSpace (constrainedMercerSystem n)) f j) := by
  simp_rw [mercerCoord_apply]
  split_ifs
  · exact continuous_const.mul (continuous_const.inner continuous_id)
  · exact continuous_const

private lemma continuous_finset_sum_real {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_eval_constrained (n : ℕ) :
    Continuous (fun p : (ℕ → ℝ) × MercerSpace (constrainedMercerSystem n) ↦ p.2 p.1) := by
  simp_rw [constrained_apply_eq_sum]
  refine continuous_finset_sum_real _ _ fun j _ ↦
    ((continuous_mercerCoord_constrained n j).comp continuous_snd).mul ?_
  simp_rw [lowerBoundEigenfun_apply]
  exact continuous_const.max (continuous_const.min ((continuous_apply j).comp continuous_fst))

private lemma continuous_ermObjective_constrained (n : ℕ) :
    Continuous (fun p : ((Fin n → ℕ → ℝ) × (Fin n → ℝ)) ×
        MercerSpace (constrainedMercerSystem n) ↦
      ermObjective (MercerSpace (constrainedMercerSystem n)) p.1.1 p.1.2 p.2) := by
  simp_rw [ermObjective_apply]
  refine continuous_const.mul (continuous_finset_sum_real Finset.univ _ fun i _ ↦ ?_)
  have hev : Continuous (fun p : ((Fin n → ℕ → ℝ) × (Fin n → ℝ)) ×
      MercerSpace (constrainedMercerSystem n) ↦ p.2 (p.1.1 i)) :=
    (continuous_eval_constrained n).comp
      (f := fun p : ((Fin n → ℕ → ℝ) × (Fin n → ℝ)) ×
        MercerSpace (constrainedMercerSystem n) ↦ (p.1.1 i, p.2))
      (((continuous_apply i).comp (continuous_fst.comp continuous_fst)).prodMk continuous_snd)
  exact (hev.sub ((continuous_apply i).comp (continuous_snd.comp continuous_fst))).pow 2

private lemma ermObjective_midpoint_le {n : ℕ} (x : Fin n → ℕ → ℝ) (y : Fin n → ℝ)
    (g₁ g₂ : MercerSpace (constrainedMercerSystem n)) :
    ermObjective (MercerSpace (constrainedMercerSystem n)) x y ((2⁻¹ : ℝ) • (g₁ + g₂)) ≤
      (2⁻¹ : ℝ) * (ermObjective (MercerSpace (constrainedMercerSystem n)) x y g₁ +
        ermObjective (MercerSpace (constrainedMercerSystem n)) x y g₂) := by
  simp only [ermObjective_apply]
  rw [← mul_add, ← Finset.sum_add_distrib, mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hev : ((2⁻¹ : ℝ) • (g₁ + g₂)) (x i) = (2⁻¹ : ℝ) * (g₁ (x i) + g₂ (x i)) := by
    rw [← RKHS.eval_apply (x i), map_smul, map_add, RKHS.eval_apply, RKHS.eval_apply, smul_eq_mul]
  rw [hev]
  nlinarith [sq_nonneg (g₁ (x i) - g₂ (x i))]

private lemma norm_sq_midpoint_lt {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {g₁ g₂ : E} (hne : g₁ ≠ g₂) :
    ‖(2⁻¹ : ℝ) • (g₁ + g₂)‖ ^ 2 < (2⁻¹ : ℝ) * (‖g₁‖ ^ 2 + ‖g₂‖ ^ 2) := by
  have hpar := parallelogram_law_with_norm ℝ g₁ g₂
  have hpos : 0 < ‖g₁ - g₂‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2⁻¹), mul_pow]
  nlinarith

private lemma tendsto_of_compact_unique_subseq {E : Type*} [PseudoMetricSpace E]
    {K : Set E} (hK : IsCompact K) {u : ℕ → E} {L : E}
    (hu : ∀ m, u m ∈ K)
    (huniq : ∀ (φ : ℕ → ℕ) (g : E), StrictMono φ → g ∈ K →
      Filter.Tendsto (u ∘ φ) Filter.atTop (𝓝 g) → g = L) :
    Filter.Tendsto u Filter.atTop (𝓝 L) := by
  classical
  by_contra hnot
  rw [Metric.tendsto_atTop] at hnot
  push Not at hnot
  obtain ⟨ε, hε, hfreq⟩ := hnot
  let rec_seq : ℕ → ℕ := Nat.rec (Classical.choose (hfreq 0)) fun _ prev ↦
    Classical.choose (hfreq (prev + 1))
  have hmono : StrictMono rec_seq := strictMono_nat_of_lt_succ fun m ↦
    Nat.lt_of_succ_le (Classical.choose_spec (hfreq (rec_seq m + 1))).1
  have hdist : ∀ m, ε ≤ dist (u (rec_seq m)) L := fun m ↦ by
    cases m with
    | zero => exact (Classical.choose_spec (hfreq 0)).2
    | succ m => exact (Classical.choose_spec (hfreq (rec_seq m + 1))).2
  obtain ⟨g, hgK, ψ, hψ_mono, hψ_lim⟩ := hK.tendsto_subseq fun m ↦ hu (rec_seq m)
  have hgL : g = L := huniq (rec_seq ∘ ψ) g (hmono.comp hψ_mono) hgK hψ_lim
  subst hgL
  rw [Metric.tendsto_atTop] at hψ_lim
  obtain ⟨N, hN⟩ := hψ_lim ε hε
  have hlt : dist (u (rec_seq (ψ N))) g < ε := hN N le_rfl
  linarith [hlt, hdist (ψ N)]

/-- Existence of a Borel-measurable constrained ERM selector on
`MercerSpace (constrainedMercerSystem n)` for every sample size `n : ℕ`. -/
theorem exists_measurable_isConstrainedERM (n : ℕ) :
    ∃ f_hat : (Fin n → (ℕ → ℝ)) × (Fin n → ℝ) → MercerSpace (constrainedMercerSystem n),
      Measurable f_hat ∧
        ∀ (x : Fin n → ℕ → ℝ) (y : Fin n → ℝ),
          IsConstrainedERM (MercerSpace (constrainedMercerSystem n)) 1 x y (f_hat (x, y)) := by
  let H := MercerSpace (constrainedMercerSystem n)
  let Ω := (Fin n → ℕ → ℝ) × (Fin n → ℝ)
  have _ : Module.Finite ℝ H := finiteDimensional_mercerSpace_constrained n
  have _ : ProperSpace H := FiniteDimensional.proper ℝ H
  let K : Set H := Metric.closedBall (0 : H) 1
  have hK_iff (g : H) : g ∈ K ↔ ‖g‖ ≤ 1 := by simp [K, Metric.mem_closedBall, dist_zero_right]
  have hK_comp : IsCompact K := isCompact_closedBall (0 : H) 1
  have hK_ne : K.Nonempty := ⟨0, Metric.mem_closedBall_self zero_le_one⟩
  have hK_mid {g₁ g₂ : H} (h₁ : g₁ ∈ K) (h₂ : g₂ ∈ K) : (2⁻¹ : ℝ) • (g₁ + g₂) ∈ K := by
    rw [hK_iff] at h₁ h₂ ⊢
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)]
    linarith [norm_add_le g₁ g₂]
  let J : Ω → H → ℝ := fun ω g ↦ ermObjective H ω.1 ω.2 g
  have hJ_cont : Continuous (fun p : Ω × H ↦ J p.1 p.2) :=
    continuous_ermObjective_constrained n
  let ε : ℕ → ℝ := fun k ↦ ((k + 1 : ℝ))⁻¹
  have hε_pos (k : ℕ) : 0 < ε k := by dsimp [ε]; positivity
  have hε_lim : Filter.Tendsto ε Filter.atTop (𝓝 0) := by
    simpa [ε, one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  let Jk : ℕ → Ω → H → ℝ := fun k ω g ↦ J ω g + ε k * ‖g‖ ^ 2
  have hJk_cont (k : ℕ) : Continuous (fun p : Ω × H ↦ Jk k p.1 p.2) :=
    hJ_cont.add (continuous_const.mul ((continuous_norm.comp continuous_snd).pow 2))
  have hJk_exists (k : ℕ) (ω : Ω) : ∃ g ∈ K, ∀ h ∈ K, Jk k ω g ≤ Jk k ω h := by
    have hcont : Continuous (fun g : H ↦ Jk k ω g) :=
      (hJk_cont k).comp (continuous_const.prodMk continuous_id)
    obtain ⟨g, hgK, hgmin⟩ := hK_comp.exists_isMinOn hK_ne hcont.continuousOn
    exact ⟨g, hgK, fun h hh ↦ hgmin hh⟩
  have hJk_uniq (k : ℕ) (ω : Ω) {g₁ g₂ : H} (h₁ : g₁ ∈ K) (h₂ : g₂ ∈ K)
      (hm₁ : ∀ h ∈ K, Jk k ω g₁ ≤ Jk k ω h) (hm₂ : ∀ h ∈ K, Jk k ω g₂ ≤ Jk k ω h) :
      g₁ = g₂ := by
    by_contra hne
    let m : H := (2⁻¹ : ℝ) • (g₁ + g₂)
    have hmK : m ∈ K := hK_mid h₁ h₂
    have hJmid : J ω m ≤ (2⁻¹ : ℝ) * (J ω g₁ + J ω g₂) := ermObjective_midpoint_le ω.1 ω.2 g₁ g₂
    have hNmid : ‖m‖ ^ 2 < (2⁻¹ : ℝ) * (‖g₁‖ ^ 2 + ‖g₂‖ ^ 2) := norm_sq_midpoint_lt hne
    have hlt : Jk k ω m < (2⁻¹ : ℝ) * (Jk k ω g₁ + Jk k ω g₂) := by
      dsimp [Jk]; nlinarith [hε_pos k]
    linarith [hm₁ m hmK, hm₂ m hmK]
  let fk : ℕ → Ω → H := fun k ω ↦ Classical.choose (hJk_exists k ω)
  have hfk_mem (k : ℕ) (ω : Ω) : fk k ω ∈ K := (Classical.choose_spec (hJk_exists k ω)).1
  have hfk_min (k : ℕ) (ω : Ω) : ∀ h ∈ K, Jk k ω (fk k ω) ≤ Jk k ω h :=
    (Classical.choose_spec (hJk_exists k ω)).2
  have hfk_cont (k : ℕ) : Continuous (fk k) := by
    refine continuous_iff_seqContinuous.mpr fun ω_seq ω₀ hω ↦ ?_
    refine tendsto_of_compact_unique_subseq hK_comp (fun m ↦ hfk_mem k (ω_seq m)) ?_
    intro φ g hφ_mono hgK hg_lim
    refine hJk_uniq k ω₀ hgK (hfk_mem k ω₀) ?_ (hfk_min k ω₀)
    intro h hhK
    have hω_sub : Filter.Tendsto (ω_seq ∘ φ) Filter.atTop (𝓝 ω₀) :=
      hω.comp hφ_mono.tendsto_atTop
    have hlhs : Filter.Tendsto (fun m ↦ Jk k (ω_seq (φ m)) (fk k (ω_seq (φ m))))
        Filter.atTop (𝓝 (Jk k ω₀ g)) :=
      ((hJk_cont k).tendsto (ω₀, g)).comp (hω_sub.prodMk_nhds hg_lim)
    have hrhs : Filter.Tendsto (fun m ↦ Jk k (ω_seq (φ m)) h) Filter.atTop (𝓝 (Jk k ω₀ h)) :=
      ((hJk_cont k).tendsto (ω₀, h)).comp (hω_sub.prodMk_nhds tendsto_const_nhds)
    exact le_of_tendsto_of_tendsto hlhs hrhs (Filter.Eventually.of_forall fun m ↦
      hfk_min k (ω_seq (φ m)) h hhK)
  have hfk_meas (k : ℕ) : Measurable (fk k) := (hfk_cont k).measurable
  have hM_exists (ω : Ω) :
      ∃ g ∈ K, (∀ h ∈ K, J ω g ≤ J ω h) ∧
        ∀ g' ∈ K, (∀ h ∈ K, J ω g' ≤ J ω h) → ‖g‖ ^ 2 ≤ ‖g'‖ ^ 2 := by
    have hJω_cont : Continuous (fun g : H ↦ J ω g) :=
      hJ_cont.comp (continuous_const.prodMk continuous_id)
    obtain ⟨g₀, hg₀K, hg₀min⟩ := hK_comp.exists_isMinOn hK_ne hJω_cont.continuousOn
    let M : Set H := K ∩ {g : H | J ω g ≤ J ω g₀}
    have hM_closed : IsClosed M :=
      hK_comp.isClosed.inter (isClosed_le hJω_cont continuous_const)
    have hM_comp : IsCompact M := hK_comp.of_isClosed_subset hM_closed Set.inter_subset_left
    have hM_ne : M.Nonempty := ⟨g₀, hg₀K, show J ω g₀ ≤ J ω g₀ from le_rfl⟩
    obtain ⟨g, ⟨hgK, hg_le⟩, hg_norm⟩ :=
      hM_comp.exists_isMinOn hM_ne (continuous_norm.pow 2).continuousOn
    refine ⟨g, hgK, fun h hhK ↦ hg_le.trans (hg₀min hhK), fun g' hg'K hg'min ↦ ?_⟩
    exact hg_norm ⟨hg'K, hg'min g₀ hg₀K⟩
  have hM_uniq (ω : Ω) {g₁ g₂ : H} (h₁ : g₁ ∈ K) (h₂ : g₂ ∈ K)
      (hm₁ : ∀ h ∈ K, J ω g₁ ≤ J ω h) (hm₂ : ∀ h ∈ K, J ω g₂ ≤ J ω h)
      (hn₁ : ∀ g' ∈ K, (∀ h ∈ K, J ω g' ≤ J ω h) → ‖g₁‖ ^ 2 ≤ ‖g'‖ ^ 2)
      (hn₂ : ∀ g' ∈ K, (∀ h ∈ K, J ω g' ≤ J ω h) → ‖g₂‖ ^ 2 ≤ ‖g'‖ ^ 2) :
      g₁ = g₂ := by
    by_contra hne
    let m : H := (2⁻¹ : ℝ) • (g₁ + g₂)
    have hmK : m ∈ K := hK_mid h₁ h₂
    have hm_min : ∀ h ∈ K, J ω m ≤ J ω h := fun h hhK ↦
      (ermObjective_midpoint_le ω.1 ω.2 g₁ g₂).trans (by linarith [hm₁ h hhK, hm₂ h hhK])
    have hlt : ‖m‖ ^ 2 < (2⁻¹ : ℝ) * (‖g₁‖ ^ 2 + ‖g₂‖ ^ 2) := norm_sq_midpoint_lt hne
    linarith [hn₁ m hmK hm_min, hn₂ m hmK hm_min]
  let f_hat : Ω → H := fun ω ↦ Classical.choose (hM_exists ω)
  have hf_hat_mem (ω : Ω) : f_hat ω ∈ K := (Classical.choose_spec (hM_exists ω)).1
  have hf_hat_min (ω : Ω) : ∀ h ∈ K, J ω (f_hat ω) ≤ J ω h :=
    (Classical.choose_spec (hM_exists ω)).2.1
  have hf_hat_norm (ω : Ω) :
      ∀ g' ∈ K, (∀ h ∈ K, J ω g' ≤ J ω h) → ‖f_hat ω‖ ^ 2 ≤ ‖g'‖ ^ 2 :=
    (Classical.choose_spec (hM_exists ω)).2.2
  have htend (ω : Ω) : Filter.Tendsto (fun k ↦ fk k ω) Filter.atTop (𝓝 (f_hat ω)) := by
    refine tendsto_of_compact_unique_subseq hK_comp (fun k ↦ hfk_mem k ω) ?_
    intro φ g hφ_mono hgK hg_lim
    have hJω_cont : Continuous (fun h : H ↦ J ω h) :=
      hJ_cont.comp (continuous_const.prodMk continuous_id)
    have hε_sub : Filter.Tendsto (ε ∘ φ) Filter.atTop (𝓝 0) :=
      hε_lim.comp hφ_mono.tendsto_atTop
    have hg_min : ∀ h ∈ K, J ω g ≤ J ω h := fun h hhK ↦ by
      have hlhs : Filter.Tendsto (fun m ↦ J ω (fk (φ m) ω)) Filter.atTop (𝓝 (J ω g)) :=
        (hJω_cont.tendsto g).comp hg_lim
      have hrhs : Filter.Tendsto (fun m ↦ J ω h + ε (φ m) * ‖h‖ ^ 2)
          Filter.atTop (𝓝 (J ω h)) := by
        simpa using tendsto_const_nhds.add (hε_sub.mul_const (‖h‖ ^ 2))
      refine le_of_tendsto_of_tendsto hlhs hrhs (Filter.Eventually.of_forall fun m ↦ ?_)
      have hmin_m := hfk_min (φ m) ω h hhK
      dsimp [Jk] at hmin_m
      have hpen_nn : 0 ≤ ε (φ m) * ‖fk (φ m) ω‖ ^ 2 :=
        mul_nonneg (hε_pos (φ m)).le (sq_nonneg _)
      linarith
    have hg_norm : ∀ g' ∈ K, (∀ h ∈ K, J ω g' ≤ J ω h) → ‖g‖ ^ 2 ≤ ‖g'‖ ^ 2 :=
      fun g' hg'K hg'min ↦ by
        have hlhs : Filter.Tendsto (fun m ↦ ‖fk (φ m) ω‖ ^ 2) Filter.atTop (𝓝 (‖g‖ ^ 2)) :=
          ((continuous_norm.pow 2).tendsto g).comp hg_lim
        refine le_of_tendsto hlhs (Filter.Eventually.of_forall fun m ↦ ?_)
        have hmin_m := hfk_min (φ m) ω g' hg'K
        have hg'_le := hg'min (fk (φ m) ω) (hfk_mem (φ m) ω)
        dsimp [Jk] at hmin_m
        have hmul : ε (φ m) * ‖fk (φ m) ω‖ ^ 2 ≤ ε (φ m) * ‖g'‖ ^ 2 := by linarith
        exact le_of_mul_le_mul_left hmul (hε_pos (φ m))
    exact hM_uniq ω hgK (hf_hat_mem ω) hg_min (hf_hat_min ω) hg_norm (hf_hat_norm ω)
  have hf_hat_meas : Measurable f_hat :=
    measurable_of_tendsto_metrizable hfk_meas (tendsto_pi_nhds.mpr htend)
  refine ⟨f_hat, hf_hat_meas, fun x y ↦ (isConstrainedERM_iff _ _ _ _ _).mpr ?_⟩
  exact ⟨(hK_iff _).mp (hf_hat_mem (x, y)), fun g hg ↦ hf_hat_min (x, y) g ((hK_iff g).mpr hg)⟩

/-! ### 3. Witness and Headline Constrained-ERM Lower Bounds -/

private lemma l2ErrorSq_lowerBoundTarget_constrained_le_four {n : ℕ}
    {f₁ f₂ : MercerSpace (constrainedMercerSystem n)} (h₁ : ‖f₁‖ ≤ 1) (h₂ : ‖f₂‖ ≤ 1) :
    l2ErrorSq lowerBoundTarget f₁ f₂ ≤ 4 := by
  let hM := mercerRKHS_mercerSpace (constrainedMercerSystem n)
  rw [l2ErrorSq_lowerBoundTarget_constrained]
  have hsum_le (f : MercerSpace (constrainedMercerSystem n)) (hf : ‖f‖ ≤ 1) :
      ∑ j ∈ Finset.range n, (mercerCoord hM f j) ^ 2 ≤ 1 := by
    have hsq : ‖f‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg f]
    rw [norm_sq_constrained] at hsq
    refine (Finset.sum_le_sum fun j hj ↦ ?_).trans hsq
    have hjn : j < n := Finset.mem_range.mp hj
    have hμ_pos : 0 < constrainedEigenval n j := by
      rw [constrainedEigenval_apply, ite_eq_left_iff.mpr fun h ↦ absurd hjn h]; positivity
    have hμ_le1 : constrainedEigenval n j ≤ 1 :=
      (constrainedEigenval_le n j).trans
        (div_le_one_of_le₀ (by nlinarith [Nat.cast_nonneg (α := ℝ) j]) (by positivity))
    exact le_div_iff₀ hμ_pos |>.mpr ((mul_le_mul_of_nonneg_left hμ_le1 (sq_nonneg _)).trans_eq
      (mul_one _))
  calc ∑ j ∈ Finset.range n, (mercerCoord hM f₁ j - mercerCoord hM f₂ j) ^ 2
      ≤ ∑ j ∈ Finset.range n, (2 * (mercerCoord hM f₁ j) ^ 2 + 2 * (mercerCoord hM f₂ j) ^ 2) :=
        Finset.sum_le_sum fun j _ ↦ by
          nlinarith [sq_nonneg (mercerCoord hM f₁ j + mercerCoord hM f₂ j)]
    _ = 2 * (∑ j ∈ Finset.range n, (mercerCoord hM f₁ j) ^ 2) +
          2 * (∑ j ∈ Finset.range n, (mercerCoord hM f₂ j) ^ 2) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ 2 * 1 + 2 * 1 := by linarith [hsum_le f₁ h₁, hsum_le f₂ h₂]
    _ = 4 := by norm_num

private lemma measurable_l2ErrorSq_constrained_erm {n : ℕ}
    (f_star : MercerSpace (constrainedMercerSystem n))
    (f_hat : (Fin n → ℕ → ℝ) × (Fin n → ℝ) → MercerSpace (constrainedMercerSystem n))
    (hf_meas : Measurable f_hat) :
    Measurable (fun xw : (Fin n → ℕ → ℝ) × (Fin n → ℝ) ↦
      l2ErrorSq lowerBoundTarget
        (f_hat (xw.1, obsResponse f_star xw.1 xw.2)) f_star) := by
  let hM := mercerRKHS_mercerSpace (constrainedMercerSystem n)
  have hobs : Measurable (fun xw : (Fin n → ℕ → ℝ) × (Fin n → ℝ) ↦
      obsResponse f_star xw.1 xw.2) := by
    refine Measurable.of_eval fun i ↦ ?_
    simp_rw [obsResponse_apply]
    exact ((hM.measurable_apply f_star).comp ((measurable_pi_apply i).comp measurable_fst)).add
      ((measurable_pi_apply i).comp measurable_snd)
  have hcomp : Measurable (fun xw : (Fin n → ℕ → ℝ) × (Fin n → ℝ) ↦
      f_hat (xw.1, obsResponse f_star xw.1 xw.2)) :=
    hf_meas.comp (measurable_fst.prodMk hobs)
  simp_rw [l2ErrorSq_lowerBoundTarget_constrained]
  refine Finset.measurable_sum (Finset.range n) fun j _ ↦ ?_
  exact (((continuous_mercerCoord_constrained n j).measurable.comp hcomp).sub
    measurable_const).pow_const 2

private lemma integrable_l2ErrorSq_constrained_erm {n : ℕ} {B : ℝ} (hB : 1 ≤ B)
    {f_star : MercerSpace (constrainedMercerSystem n)} (hf_star : ‖f_star‖ ≤ 1)
    (f_hat : (Fin n → ℕ → ℝ) × (Fin n → ℝ) → MercerSpace (constrainedMercerSystem n))
    (hf_meas : Measurable f_hat)
    (herm : ∀ x y, IsConstrainedERM (MercerSpace (constrainedMercerSystem n)) 1 x y
      (f_hat (x, y))) :
    Integrable (fun xw : (Fin n → ℕ → ℝ) × (Fin n → ℝ) ↦
        l2ErrorSq lowerBoundTarget
          (f_hat (xw.1, obsResponse f_star xw.1 xw.2)) f_star)
      (sampleMeasure (constrainedSource B) (Kernel.const (ℕ → ℝ) (gaussianReal 0 1)) n) := by
  have _ : IsProbabilityMeasure (constrainedSource B) := isProbabilityMeasure_constrainedSource hB
  have _ : IsProbabilityMeasure
      (sampleMeasure (constrainedSource B) (Kernel.const (ℕ → ℝ) (gaussianReal 0 1)) n) :=
    instIsProbabilityMeasureSampleMeasure _ _ _
  refine Integrable.of_bound
    (measurable_l2ErrorSq_constrained_erm f_star f_hat hf_meas).aestronglyMeasurable
    4 (Filter.Eventually.of_forall fun xw ↦ ?_)
  have hnorm : ‖f_hat (xw.1, obsResponse f_star xw.1 xw.2)‖ ≤ 1 :=
    ((isConstrainedERM_iff _ _ _ _ _).mp (herm _ _)).1
  rw [Real.norm_eq_abs, abs_of_nonneg (l2ErrorSq_nonneg _ _ _)]
  exact l2ErrorSq_lowerBoundTarget_constrained_le_four hnorm hf_star

/-- Witness lower bound for any Borel-measurable constrained ERM estimator on the hard target
`constrainedHardFn hn`: expected target $L^2$ error is at least `constrainedC3 * B^3 / n^2`. -/
theorem constrainedERM_witness_lower_bound {n : ℕ} (hn : 1 ≤ n) {B : ℝ} (hB : 1 ≤ B)
    (hB_lo : constrainedC1 * (Real.log (n : ℝ)) ^ 2 ≤ B)
    (hB_hi : B ≤ constrainedC2 * (n : ℝ) ^ ((2 : ℝ) / 3))
    (f_hat : (Fin n → ℕ → ℝ) × (Fin n → ℝ) → MercerSpace (constrainedMercerSystem n))
    (hf_meas : Measurable f_hat)
    (herm : ∀ x y, IsConstrainedERM (MercerSpace (constrainedMercerSystem n)) 1 x y
      (f_hat (x, y))) :
    constrainedC3 * B ^ 3 / (n : ℝ) ^ 2 ≤
      ∫ xw, l2ErrorSq lowerBoundTarget
          (f_hat (xw.1, obsResponse (constrainedHardFn hn) xw.1 xw.2)) (constrainedHardFn hn)
        ∂(sampleMeasure (constrainedSource B) (Kernel.const (ℕ → ℝ) (gaussianReal 0 1)) n) := by
  let μ_sample :=
    sampleMeasure (constrainedSource B) (Kernel.const (ℕ → ℝ) (gaussianReal 0 1)) n
  let hM := mercerRKHS_mercerSpace (constrainedMercerSystem n)
  have _ : IsProbabilityMeasure (constrainedSource B) := isProbabilityMeasure_constrainedSource hB
  have _ : IsProbabilityMeasure μ_sample := instIsProbabilityMeasureSampleMeasure _ _ _
  obtain ⟨_, _, _, _, _, hB3_n2, _, _⟩ := constrainedERM_param_bounds hB hB_lo hB_hi
  obtain ⟨hω_mem, E_inf, hEinf_meas, hEinf_prob, hEinf_sub⟩ :=
    constrained_keyFun_inf_value_goodEvent hn hB hB_lo hB_hi
  obtain ⟨E_imp, hEimp_meas, hEimp_prob, hEimp_sub⟩ :=
    constrained_keyFun_impossible_set_goodEvent hn hB hB_lo hB_hi
  let E := E_inf ∩ E_imp
  have hE_meas : MeasurableSet E := hEinf_meas.inter hEimp_meas
  have hE_prob : (1 / 2 : ℝ) ≤ μ_sample.real E := by
    have hcompl : μ_sample.real Eᶜ ≤ 1 / 2 := by
      have hsub : Eᶜ = E_infᶜ ∪ E_impᶜ := Set.compl_inter E_inf E_imp
      rw [hsub]
      calc μ_sample.real (E_infᶜ ∪ E_impᶜ)
          ≤ μ_sample.real E_infᶜ + μ_sample.real E_impᶜ := measureReal_union_le _ _
        _ ≤ 1 / 4 + 1 / 4 := by
            linarith [probReal_compl_eq_one_sub (μ := μ_sample) hEinf_meas,
              probReal_compl_eq_one_sub (μ := μ_sample) hEimp_meas]
        _ = 1 / 2 := by norm_num
    linarith [probReal_compl_eq_one_sub (μ := μ_sample) hE_meas]
  let c_lo : ℝ := (2 * constrainedC3) * B ^ 3 / (n : ℝ) ^ 2
  have hc_lo_nn : 0 ≤ c_lo := by
    dsimp [c_lo]; rw [constrainedC3_def]; positivity
  have hpt : ∀ xw ∈ E,
      c_lo ≤ l2ErrorSq lowerBoundTarget
        (f_hat (xw.1, obsResponse (constrainedHardFn hn) xw.1 xw.2)) (constrainedHardFn hn) := by
    intro xw ⟨hinf, himp⟩
    let fh := f_hat (xw.1, obsResponse (constrainedHardFn hn) xw.1 xw.2)
    let θ₁ : ℝ := mercerCoord hM fh 0
    have hparseval : (1 - θ₁) ^ 2 ≤ l2ErrorSq lowerBoundTarget fh (constrainedHardFn hn) := by
      rw [l2ErrorSq_lowerBoundTarget_constrained]
      have h0mem : (0 : ℕ) ∈ Finset.range n := Finset.mem_range.mpr hn
      have hsingle := Finset.single_le_sum (s := Finset.range n)
        (f := fun j ↦ (mercerCoord hM fh j - mercerCoord hM (constrainedHardFn hn) j) ^ 2)
        (fun _ _ ↦ sq_nonneg _) h0mem
      have h0eq : (mercerCoord hM fh 0 - mercerCoord hM (constrainedHardFn hn) 0) ^ 2 =
          (1 - θ₁) ^ 2 := by
        rw [mercerCoord_constrainedHardFn hn, constrainedHardTheta_apply]; simp [θ₁]; ring
      linarith
    refine le_trans ?_ hparseval
    by_cases hneg : θ₁ < 0
    · have h1le : (1 : ℝ) ≤ (1 - θ₁) ^ 2 := by nlinarith
      have hc_le1 : c_lo ≤ 1 := by
        dsimp [c_lo]
        have hc3_le : 2 * constrainedC3 ≤ 1 := by rw [constrainedC3_def]; norm_num
        have hbn_le : B ^ 3 / (n : ℝ) ^ 2 ≤ 1 := hB3_n2.trans (by norm_num)
        rw [mul_div_assoc]
        exact (mul_le_mul hc3_le hbn_le (by positivity) zero_le_one).trans_eq (one_mul 1)
      exact hc_le1.trans h1le
    · push Not at hneg
      obtain ⟨habs, hopt⟩ := constrainedKeyFun_erm_le hn xw.1 xw.2 (herm _ _)
      have hθ1_mem : θ₁ ∈ Set.Icc (0 : ℝ) 1 := ⟨hneg, (abs_le.mp habs).2⟩
      have hkey_le : constrainedKeyFun hn xw.1 xw.2 θ₁ ≤
          -(1 / 128 : ℝ) * Real.sqrt B / (n : ℝ) :=
        (hopt _ ⟨by linarith [hω_mem.1], hω_mem.2⟩).trans (hEinf_sub xw hinf)
      by_contra hlt; push Not at hlt
      exact not_lt_of_ge hkey_le (hEimp_sub xw himp θ₁ hθ1_mem hlt.le)
  have hint := integrable_l2ErrorSq_constrained_erm hB (norm_constrainedHardFn_le hn)
    f_hat hf_meas herm
  calc constrainedC3 * B ^ 3 / (n : ℝ) ^ 2
      = (1 / 2 : ℝ) * c_lo := by dsimp [c_lo]; ring
    _ ≤ μ_sample.real E * c_lo := mul_le_mul_of_nonneg_right hE_prob hc_lo_nn
    _ = ∫ _ in E, c_lo ∂μ_sample := by rw [setIntegral_const, smul_eq_mul]
    _ ≤ ∫ xw in E, l2ErrorSq lowerBoundTarget
          (f_hat (xw.1, obsResponse (constrainedHardFn hn) xw.1 xw.2)) (constrainedHardFn hn)
        ∂μ_sample :=
        setIntegral_mono_on (integrableOn_const (measure_ne_top _ _)) hint.integrableOn hE_meas hpt
    _ ≤ ∫ xw, l2ErrorSq lowerBoundTarget
          (f_hat (xw.1, obsResponse (constrainedHardFn hn) xw.1 xw.2)) (constrainedHardFn hn)
        ∂μ_sample :=
        setIntegral_le_integral hint (Filter.Eventually.of_forall fun _ ↦ l2ErrorSq_nonneg _ _ _)

/-- Sub-optimality of constrained empirical risk minimization under covariate shift: for `R =
1`, `σ = 1`, and any
`B ∈ [c₁ (log n)², c₂ n^(2/3)]`, there exists a `B`-bounded covariate-shift pair `(P, Q)`,
a regular Mercer RKHS with eigenvalues `μ_j ≤ 1 / (j + 1)²`, and a `1`-sub-Gaussian noise kernel
for which a Borel-measurable constrained ERM exists and EVERY Borel-measurable constrained ERM
suffers worst-case risk at least `c₃ B³ / n²`. -/
theorem constrainedERM_lower_bound {n : ℕ} (hn : 1 ≤ n) {B : ℝ} (hB : 1 ≤ B)
    (hB_lo : constrainedC1 * (Real.log (n : ℝ)) ^ 2 ≤ B)
    (hB_hi : B ≤ constrainedC2 * (n : ℝ) ^ ((2 : ℝ) / 3)) :
    ∃ (X : Type) (_ : MeasurableSpace X) (P Q : Measure X)
      (_ : IsProbabilityMeasure P) (_ : IsProbabilityMeasure Q)
      (ρ : X → ℝ) (μ : ℕ → ℝ) (φ : ℕ → X → ℝ)
      (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H)
      (_ : CompleteSpace H) (_ : RKHS ℝ H X ℝ)
      (_ : MeasurableSpace H) (_ : OpensMeasurableSpace H)
      (_ : MercerRKHS H Q μ φ)
      (κ_w : Kernel X ℝ) (_ : IsMarkovKernel κ_w),
      IsBoundedLR P Q ρ B ∧
      RKHS.IsRegularEigenvalues μ 1 ∧
      (∀ j : ℕ, μ j ≤ 1 / ((j + 1 : ℝ) ^ 2)) ∧
      IsSubgaussianNoiseKernel κ_w 1 ∧
      (∃ f_hat : (Fin n → X) × (Fin n → ℝ) → H,
        Measurable f_hat ∧ ∀ x y, IsConstrainedERM H 1 x y (f_hat (x, y))) ∧
      ∀ f_hat : (Fin n → X) × (Fin n → ℝ) → H,
        Measurable f_hat →
        (∀ x y, IsConstrainedERM H 1 x y (f_hat (x, y))) →
        constrainedC3 * B ^ 3 / (n : ℝ) ^ 2 ≤
          ⨆ f_star : {f : H // ‖f‖ ≤ 1},
            ∫ xw, l2ErrorSq Q (f_hat (xw.1, obsResponse f_star.1 xw.1 xw.2)) f_star.1
              ∂(sampleMeasure P κ_w n) := by
  have _ : IsProbabilityMeasure (constrainedSource B) := isProbabilityMeasure_constrainedSource hB
  let κ_w : Kernel (ℕ → ℝ) ℝ := Kernel.const (ℕ → ℝ) (gaussianReal 0 1)
  have hsubg : IsSubgaussianNoiseKernel κ_w 1 :=
    ⟨zero_le_one, fun _ ↦
      ⟨fun t ↦ integrable_exp_mul_gaussianReal t, fun t ↦ by
        rw [Kernel.const_apply, mgf_id_gaussianReal]; simp⟩⟩
  refine ⟨ℕ → ℝ, inferInstance, constrainedSource B, lowerBoundTarget, inferInstance,
    inferInstance, lowerBoundLR B, constrainedEigenval n, lowerBoundEigenfun,
    MercerSpace (constrainedMercerSystem n), inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance,
    mercerRKHS_mercerSpace (constrainedMercerSystem n), κ_w, inferInstance,
    isBoundedLR_constrained hB, isRegularEigenvalues_constrainedEigenval n,
    constrainedEigenval_le n, hsubg, exists_measurable_isConstrainedERM n,
    fun f_hat hf_meas herm ↦ ?_⟩
  let μ_sample := sampleMeasure (constrainedSource B) κ_w n
  have _ : IsProbabilityMeasure μ_sample := instIsProbabilityMeasureSampleMeasure _ _ _
  have hbdd : BddAbove (Set.range fun f_star : {f : MercerSpace (constrainedMercerSystem n) //
      ‖f‖ ≤ 1} ↦ ∫ xw, l2ErrorSq lowerBoundTarget
        (f_hat (xw.1, obsResponse f_star.1 xw.1 xw.2)) f_star.1 ∂μ_sample) := by
    refine ⟨4, ?_⟩
    rintro _ ⟨f_star, rfl⟩
    have hint := integrable_l2ErrorSq_constrained_erm hB f_star.2 f_hat hf_meas herm
    calc ∫ xw, l2ErrorSq lowerBoundTarget
            (f_hat (xw.1, obsResponse f_star.1 xw.1 xw.2)) f_star.1 ∂μ_sample
        ≤ ∫ _ : (Fin n → ℕ → ℝ) × (Fin n → ℝ), (4 : ℝ) ∂μ_sample :=
          integral_mono hint (integrable_const 4) fun xw ↦
            l2ErrorSq_lowerBoundTarget_constrained_le_four
              (((isConstrainedERM_iff _ _ _ _ _).mp (herm _ _)).1) f_star.2
      _ = 4 := by simp [integral_const, probReal_univ]
  let f_star₀ : {f : MercerSpace (constrainedMercerSystem n) // ‖f‖ ≤ 1} :=
    ⟨constrainedHardFn hn, norm_constrainedHardFn_le hn⟩
  exact (constrainedERM_witness_lower_bound hn hB hB_lo hB_hi f_hat hf_meas herm).trans
    (le_ciSup hbdd f_star₀)

end

end Papers.arxiv_2205_02986
