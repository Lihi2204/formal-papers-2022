module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fengnan Gao, Tengyao Wang, "Sparse change
   detection in high-dimensional linear regression", arXiv:2208.06326,
   https://arxiv.org/abs/2208.06326. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_06326.BurnInEntrywiseBounds

import PaperLib.Probability.Independence.BorelCantelli
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Probability.BorelCantelli

/-!
# Single-Changepoint Testing, Projection Estimation, and Localization (Theorem 2, Prop. 3, Thm. 4)

Finite-sample and almost-sure results for single-changepoint testing and projection localization
in Gao and Wang (`arXiv:2208.06326v2`): `thm_test` (`\label{thm:test}`, plus tunable-constant
`thm_test_of_const_ge`), `prop_projAngle` (`\label{Prop:ProjAngle}`, without `k ≤ p / 2`), and
`thm_localisationRate2` (`\label{Thm:LocalisationRate2}`, without `k ≤ p / 2`).

## Main declarations
* `Papers.arxiv_2208_06326.measureReal_singleChangeTestPrime_null_ne_zero_le`,
  `Papers.arxiv_2208_06326.exists_measureReal_singleChangeTestPrime_alt_ne_one_le`,
  `Papers.arxiv_2208_06326.thm_test_of_const_ge`, `Papers.arxiv_2208_06326.thm_test`:
  finite-sample and almost-sure testing consistency (`cpreg.tex:441-449, 961-1016`).
* `Papers.arxiv_2208_06326.exists_measureReal_sinAngle_charcoalProjPrime_gt_le`,
  `Papers.arxiv_2208_06326.prop_projAngle`: `sin ∠` rates (`cpreg.tex:454-460, 1019-1044`).
* `Papers.arxiv_2208_06326.exists_measureReal_charcoalProjPrime_sub_gt_le`,
  `Papers.arxiv_2208_06326.thm_localisationRate2`: localization rates
  (`cpreg.tex:462-468, 1046-1088`).

## Formalization Notes
* Asymptotic theorems repair `min τ (1 - τ) ≥ α` to strict `0 < α < min τ (1 - τ)`
  (`SingleChangepointDet.lean`), and `prop_projAngle`/`thm_localisationRate2` require `θ ≠ 0`.
-/

public section

noncomputable section

namespace Papers.arxiv_2208_06326

open Filter MeasureTheory Metric ProbabilityTheory Real Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal Topology InnerProductSpace BigOperators Matrix

/-! ### 1. Log-Scale, Noise, Support-Restriction, and Borel–Cantelli Helpers -/

private theorem one_lt_two_mul_log {p : ℕ} (hp2 : 2 ≤ p) : (1 : ℝ) < 2 * Real.log (p : ℝ) := by
  have hp_real : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
  have hexp4 : Real.exp 1 < (4 : ℝ) := by linarith [Real.exp_one_lt_d9]
  have hlog4 : (1 : ℝ) < Real.log (2 ^ 2) := by
    simpa [Real.log_exp] using
      Real.log_lt_log (Real.exp_pos 1) (by norm_num [hexp4] : Real.exp 1 < (2 : ℝ) ^ 2)
  rw [Real.log_pow, Nat.cast_ofNat] at hlog4
  exact hlog4.trans_le (mul_le_mul_of_nonneg_left (Real.log_le_log zero_lt_two hp_real) zero_le_two)

private theorem sqrt_log_le_sqrt_two_mul_log {p : ℕ} (hp2 : 2 ≤ p) :
    √(Real.log (p : ℝ)) ≤ √2 * Real.log (p : ℝ) := by
  have hlog2 : (1 : ℝ) ≤ 2 * Real.log (p : ℝ) := (one_lt_two_mul_log hp2).le
  have hlog_nn : 0 ≤ Real.log (p : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ p))
  calc √(Real.log (p : ℝ))
      = √(1 * Real.log (p : ℝ)) := by rw [one_mul]
    _ ≤ √((2 * Real.log (p : ℝ)) * Real.log (p : ℝ)) :=
        Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hlog2 hlog_nn)
    _ = √(2 * (Real.log (p : ℝ)) ^ 2) := by ring_nf
    _ = √2 * Real.log (p : ℝ) := by
        rw [Real.sqrt_mul zero_le_two, Real.sqrt_sq hlog_nn]

private theorem burnInGrid_card_le (n : ℕ) (α : ℝ) : ((burnInGrid n α).card : ℝ) ≤ (n : ℝ) := by
  have hsub : burnInGrid n α ⊆ Finset.Icc 1 (n - 1) := fun t ht ↦
    Finset.mem_Icc.mpr (mem_burnInGrid_iff.mp ht).1
  exact_mod_cast (Finset.card_le_card hsub).trans (by simp)

private theorem restrictVec_add {p : ℕ} (S : Finset (Fin p))
    (u v : EuclideanSpace ℝ (Fin p)) :
    restrictVec S (u + v) = restrictVec S u + restrictVec S v := by
  ext j; by_cases hj : j ∈ S <;> simp [hj]

private theorem restrictVec_smul {p : ℕ} (S : Finset (Fin p)) (c : ℝ)
    (v : EuclideanSpace ℝ (Fin p)) :
    restrictVec S (c • v) = c • restrictVec S v := by
  ext j; by_cases hj : j ∈ S <;> simp [hj]

private theorem norm_restrictVec_le_sqrt_card_mul_linf {p k : ℕ} (S : Finset (Fin p))
    (hSk : S.card ≤ k) (v : EuclideanSpace ℝ (Fin p)) {M : ℝ} (hM : 0 ≤ M)
    (hv : ∀ j : Fin p, |v j| ≤ M) : ‖restrictVec S v‖ ≤ √(k : ℝ) * M := by
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [norm_sq_restrictVec, mul_pow, Real.sq_sqrt (Nat.cast_nonneg k)]
  calc ∑ j ∈ S, (v j) ^ 2
      ≤ ∑ _j ∈ S, M ^ 2 := Finset.sum_le_sum fun j _ ↦ by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hv j) 2
    _ = (S.card : ℝ) * M ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (k : ℝ) * M ^ 2 := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hSk) (sq_nonneg M)

private theorem nullPos_measureReal_eq_zero {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {n p : ℕ} (hpn : p ≤ n) {X : Ω → Matrix (Fin n) (Fin p) ℝ}
    (hX : HasLaw X (stdGaussianMatrix n p) μ) :
    μ.real {ω | ¬ ((X ω)ᵀ * X ω).PosDef} = 0 := by
  have hae := ae_posDef_gram_stdGaussianMatrix hpn hX
  have h0 : μ {ω | ¬ ((X ω)ᵀ * X ω).PosDef} = 0 := by rwa [ae_iff] at hae
  simp [Measure.real, h0]

private theorem p_mul_rpow_neg_step {p : ℕ} (hp : 0 < p) (a b : ℝ) (hab : 1 + a = b) :
    (p : ℝ) * (p : ℝ) ^ a = (p : ℝ) ^ b := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  calc (p : ℝ) * (p : ℝ) ^ a
      = (p : ℝ) ^ (1 : ℝ) * (p : ℝ) ^ a := by rw [Real.rpow_one]
    _ = (p : ℝ) ^ (1 + a) := (Real.rpow_add hp_pos _ _).symm
    _ = (p : ℝ) ^ b := by rw [hab]

private theorem measureReal_burnInGrid_sketchedNoise_linf_ge_le' {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {n p : ℕ} (hp2 : 2 ≤ p) (hpn : p < n) {α : ℝ} (hα0 : 0 < α)
    (hα_half : α < 1 / 2) (hlog : Real.log (p : ℝ) ≤ α * (n : ℝ))
    {X : Ω → Matrix (Fin n) (Fin p) ℝ} {ε : Ω → EuclideanSpace ℝ (Fin n)}
    (hX : HasLaw X (stdGaussianMatrix n p) μ)
    (hε : HasLaw ε (stdGaussian (EuclideanSpace ℝ (Fin n))) μ) (hind : IndepFun X ε μ) :
    μ.real {ω | ∃ t ∈ burnInGrid n α, ∃ j : Fin p,
      (24 / √(α * (1 - α))) * √(Real.log (p : ℝ)) <
        √((n : ℝ) / ((t : ℝ) * ((n : ℝ) - (t : ℝ)))) *
          |((sketchedDesign (canonicalSketch (X ω)) (X ω) t)ᵀ.toEuclideanLin
            ((canonicalSketch (X ω))ᵀ.toEuclideanLin (ε ω))) j|} ≤
      3 * (n : ℝ) * (p : ℝ) ^ (-4 : ℝ) := by
  have h1 := measureReal_burnInGrid_sketchedNoise_linf_ge_le hp2 hpn hα0 hα_half hlog hX hε hind
  calc μ.real _
      ≤ 3 * (n : ℝ) * (p : ℝ) * (p : ℝ) ^ (-5 : ℝ) := h1
    _ = 3 * (n : ℝ) * ((p : ℝ) * (p : ℝ) ^ (-5 : ℝ)) := by ring
    _ = 3 * (n : ℝ) * (p : ℝ) ^ (-4 : ℝ) := by
        rw [p_mul_rpow_neg_step (by omega : 0 < p) (-5) (-4) (by norm_num)]

private theorem primedStat_sub_cusumFactor_eq {n p z t : ℕ} {X : Matrix (Fin n) (Fin p) ℝ}
    (hX : (Xᵀ * X).PosDef) (ht1 : 1 ≤ t) (htn : t ≤ n - 1) (hn : 1 < n)
    (β₁ β₂ : EuclideanSpace ℝ (Fin p)) (ε : EuclideanSpace ℝ (Fin n)) :
    let A := canonicalSketch X
    let W := sketchedDesign A X
    let θ := singleChangeDiff β₁ β₂
    let s := √((n : ℝ) / ((t : ℝ) * ((n : ℝ) - (t : ℝ))))
    primedStat n (W t) (sketchedResponse A (singleRegressionResponse X z β₁ β₂ ε)) t -
      cusumFactor n p z t • θ =
      s • ((((W t)ᵀ * W z) - expectedGramScale n p z t • 1).toEuclideanLin θ) +
      s • ((W t)ᵀ.toEuclideanLin (Aᵀ.toEuclideanLin ε)) := by
  intro A W θ s
  rw [primedStat_singleRegressionResponse_eq hX z β₁ β₂ ε t,
    cusumFactor_eq_expectedGramScale_mul_sqrt ht1 htn hn]
  ext j
  change (s * (((W t)ᵀ * W z) *ᵥ θ.ofLp) j +
      s * ((W t)ᵀ.toEuclideanLin (Aᵀ.toEuclideanLin ε)) j) -
      (expectedGramScale n p z t * s) * θ j =
    s * ((((W t)ᵀ * W z - expectedGramScale n p z t • 1) *ᵥ θ.ofLp) j) +
      s * ((W t)ᵀ.toEuclideanLin (Aᵀ.toEuclideanLin ε)) j
  simp [Matrix.sub_mulVec, Matrix.smul_mulVec]
  ring

private theorem summable_exp_neg_mul {c : ℝ} (hc : 0 < c) :
    Summable (fun p : ℕ ↦ Real.exp (-c * (p : ℝ))) := by
  have hlt1 : Real.exp (-c) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  exact (summable_geometric_of_lt_one (Real.exp_nonneg _) hlt1).congr fun p ↦ by
    rw [← Real.exp_nat_mul]; ring_nf

private theorem summable_nat_rpow_neg {r : ℝ} (hr : 1 < r) :
    Summable (fun p : ℕ ↦ (p : ℝ) ^ (-r)) := by
  refine (Real.summable_nat_rpow_inv.mpr hr).congr fun p ↦ ?_
  by_cases hp : p = 0
  · subst hp; simp [(by linarith : r ≠ 0)]
  · rw [Real.rpow_neg (Nat.cast_nonneg p)]

private theorem ae_eventually_not_of_eventually_tail_bound {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {n : ℕ → ℕ} {η c_exp : ℝ}
    (hη1 : η < 1) (hc_exp : 0 < c_exp)
    (hn_le : ∀ᶠ p in atTop, 2 ≤ p ∧ (n p : ℝ) ≤ (2 / (1 - η)) * (p : ℝ))
    {P : ℕ → Ω → Prop}
    (hP : ∀ᶠ p in atTop, μ.real {ω | P p ω} ≤
      10 * Real.exp (-c_exp * (p : ℝ)) + 40 * (n p : ℝ) * (p : ℝ) ^ (-6 : ℝ) +
        3 * (n p : ℝ) * (p : ℝ) ^ (-4 : ℝ)) :
    ∀ᵐ ω ∂μ, ∀ᶠ p in atTop, ¬ P p ω := by
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hn_le.and hP)
  let Bad : ℕ → Set Ω := fun p ↦ if N₀ ≤ p then {ω | P p ω} else ∅
  have h1 : 0 < 1 - η := by linarith
  have hbound : ∀ p : ℕ, μ.real (Bad p) ≤
      10 * Real.exp (-c_exp * (p : ℝ)) + (80 / (1 - η)) * (p : ℝ) ^ (-5 : ℝ) +
        (6 / (1 - η)) * (p : ℝ) ^ (-3 : ℝ) := fun p ↦ by
    by_cases hp : N₀ ≤ p
    · obtain ⟨⟨hp2, hn_p⟩, htail⟩ := hN₀ p hp
      have h5 := p_mul_rpow_neg_step (by omega : 0 < p) (-6) (-5) (by norm_num)
      have h3 := p_mul_rpow_neg_step (by omega : 0 < p) (-4) (-3) (by norm_num)
      have hg6 : 40 * (n p : ℝ) * (p : ℝ) ^ (-6 : ℝ) ≤ (80 / (1 - η)) * (p : ℝ) ^ (-5 : ℝ) := by
        rw [← h5]
        exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hn_p (by norm_num))
          (Real.rpow_nonneg (Nat.cast_nonneg p) (-6))).trans_eq (by ring)
      have hg4 : 3 * (n p : ℝ) * (p : ℝ) ^ (-4 : ℝ) ≤ (6 / (1 - η)) * (p : ℝ) ^ (-3 : ℝ) := by
        rw [← h3]
        exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hn_p (by norm_num))
          (Real.rpow_nonneg (Nat.cast_nonneg p) (-4))).trans_eq (by ring)
      rw [show Bad p = {ω | P p ω} by simp [Bad, hp]]
      linarith
    · simp only [Bad, hp, ↓reduceIte, measureReal_empty]; positivity
  have hsum : Summable (fun p : ℕ ↦ μ.real (Bad p)) :=
    Summable.of_nonneg_of_le (fun _ ↦ ENNReal.toReal_nonneg) hbound
      ((((summable_exp_neg_mul hc_exp).mul_left 10).add
        ((summable_nat_rpow_neg (by norm_num : (1 : ℝ) < 5)).mul_left (80 / (1 - η)))).add
        ((summable_nat_rpow_neg (by norm_num : (1 : ℝ) < 3)).mul_left (6 / (1 - η))))
  refine (ae_eventually_notMem ((tsum_measure_ne_top_iff_summable_measureReal Bad).mpr hsum)).mono
    fun ω hω ↦ ?_
  filter_upwards [hω, eventually_ge_atTop N₀] with p hp_not hpN
  exact fun hP_p ↦ hp_not (by simpa [Bad, hpN] using hP_p)

private theorem regime_eventually_bounds {n z : ℕ → ℕ} {τ η α : ℝ}
    (hreg : IsSingleChangepointRegime n z τ η) (hα0 : 0 < α) (hα_lt : α < min τ (1 - τ)) :
    let τ₀ := (α + min τ (1 - τ)) / 2
    let η₀ := η / 2
    0 < τ₀ ∧ α < τ₀ ∧ 0 < η₀ ∧ α < 1 / 2 ∧
      ∀ᶠ p in atTop,
        2 ≤ p ∧ p < n p ∧ 0 < z p ∧ z p < n p ∧
        Real.log (p : ℝ) ≤ α * (n p : ℝ) ∧
        8 / (1 - 2 * α) ≤ (n p : ℝ) ∧
        η₀ ≤ ((n p : ℝ) - (p : ℝ)) / (n p : ℝ) ∧
        τ₀ * (n p : ℝ) ≤ (z p : ℝ) ∧ (z p : ℝ) ≤ (1 - τ₀) * (n p : ℝ) ∧
        z p ∈ burnInGrid (n p) α ∧
        (n p : ℝ) ≤ (2 / (1 - η)) * (p : ℝ) := by
  intro τ₀ η₀
  rcases isSingleChangepointRegime_iff.mp hreg with ⟨_, _, hη0, hη1, hreg_ev, hz_lim, hη_lim⟩
  have hmin_le : min τ (1 - τ) ≤ 1 / 2 := by
    rcases le_total τ (1 - τ) with h | h <;>
      linarith [min_le_left τ (1 - τ), min_le_right τ (1 - τ)]
  have hτ₀_lt_min : τ₀ < min τ (1 - τ) := by dsimp [τ₀]; linarith
  have hα_τ₀ : α < τ₀ := by dsimp [τ₀]; linarith
  refine ⟨hα0.trans hα_τ₀, hα_τ₀, by dsimp [η₀]; positivity, hα_lt.trans_le hmin_le, ?_⟩
  have hlog_div : Tendsto (fun p : ℕ ↦ Real.log (p : ℝ) / (p : ℝ)) atTop (𝓝 0) :=
    (((isLittleO_log_rpow_atTop zero_lt_one).tendsto_div_nhds_zero).comp
      tendsto_natCast_atTop_atTop).congr fun p ↦ by simp [Real.rpow_one]
  obtain ⟨N₈, hN₈⟩ := exists_nat_ge (8 / (1 - 2 * α))
  filter_upwards [eventually_ge_atTop (max 2 N₈), hreg_ev, (tendsto_order.mp hlog_div).2 α hα0,
    (tendsto_order.mp hz_lim).1 τ₀ (hτ₀_lt_min.trans_le (min_le_left τ (1 - τ))),
    (tendsto_order.mp hz_lim).2 (1 - τ₀)
      (by linarith [hτ₀_lt_min.trans_le (min_le_right τ (1 - τ))]),
    (tendsto_order.mp hη_lim).1 η₀ (by dsimp [η₀]; linarith),
    (tendsto_order.mp hη_lim).2 ((1 + η) / 2) (by linarith)] with
    p hp hpn hlog hzd1 hzd2 hη_lo hη_hi
  have hp2 : 2 ≤ p := (le_max_left 2 N₈).trans hp
  have hpN : N₈ ≤ p := (le_max_right 2 N₈).trans hp
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hn_pos : (0 : ℝ) < (n p : ℝ) := by exact_mod_cast (by have := hpn.1; omega : 0 < n p)
  have hpn_le : (p : ℝ) ≤ (n p : ℝ) := by exact_mod_cast hpn.1.le
  have hz_lo : τ₀ * (n p : ℝ) ≤ (z p : ℝ) := (le_div_iff₀ hn_pos).mp hzd1.le
  have hz_hi : (z p : ℝ) ≤ (1 - τ₀) * (n p : ℝ) := (div_le_iff₀ hn_pos).mp hzd2.le
  have h1 : (n p : ℝ) - (p : ℝ) ≤ ((1 + η) / 2) * (n p : ℝ) := (div_le_iff₀ hn_pos).mp hη_hi.le
  have hgap : 0 < 1 - η := by linarith
  have hn_le : (n p : ℝ) ≤ (2 / (1 - η)) * (p : ℝ) :=
    (mul_le_mul_of_nonneg_left (by linarith : ((1 - η) / 2) * (n p : ℝ) ≤ (p : ℝ))
      (by positivity)).trans_eq' (by field_simp [hgap.ne'])
  exact ⟨hp2, hpn.1, hpn.2.1, hpn.2.2,
    ((div_lt_iff₀ hp_pos).mp hlog).le.trans (mul_le_mul_of_nonneg_left hpn_le hα0.le),
    hN₈.trans ((by exact_mod_cast hpN : (N₈ : ℝ) ≤ (p : ℝ)).trans hpn_le),
    hη_lo.le, hz_lo, hz_hi,
    mem_burnInGrid_of_strict hpn.2.1 (by have := hpn.2.2; omega)
      ((mul_le_mul_of_nonneg_right hα_τ₀.le hn_pos.le).trans hz_lo)
      (hz_hi.trans (mul_le_mul_of_nonneg_right (by linarith) hn_pos.le)),
    hn_le⟩

/-! ### 2. Finite-Sample and Almost-Sure Testing Consistency -/

/-- **Finite-sample Theorem 2, Part 1 (Null)**: `η₀`-free and `τ₀`-free probability bound for
`singleChangeTestPrime` under `θ = 0` (`cpreg.tex:441-449, 1008`). -/
theorem measureReal_singleChangeTestPrime_null_ne_zero_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {n p : ℕ} {α lam T : ℝ} (hp2 : 2 ≤ p) (hpn : p < n) (hα0 : 0 < α)
    (hα_half : α < 1 / 2) (hlog_an : Real.log (p : ℝ) ≤ α * (n : ℝ)) (hT : 0 < T)
    (hlam : (24 * √2 / √(α * (1 - α))) * Real.log (p : ℝ) ≤ lam) (z : ℕ)
    (β : EuclideanSpace ℝ (Fin p)) {X : Ω → Matrix (Fin n) (Fin p) ℝ}
    {ε : Ω → EuclideanSpace ℝ (Fin n)} (hX : HasLaw X (stdGaussianMatrix n p) μ)
    (hε : HasLaw ε (stdGaussian (EuclideanSpace ℝ (Fin n))) μ) (hind : IndepFun X ε μ) :
    μ.real {ω | singleChangeTestPrime (X ω)
      (singleRegressionResponse (X ω) z β β (ε ω)) α lam T ≠ 0} ≤
      3 * (n : ℝ) * (p : ℝ) ^ (-4 : ℝ) := by
  have : IsProbabilityMeasure μ := hX.isProbabilityMeasure
  let NullPos : Set Ω := {ω | ¬ ((X ω)ᵀ * X ω).PosDef}
  let BadN : Set Ω := {ω | ∃ t ∈ burnInGrid n α, ∃ j : Fin p,
    (24 / √(α * (1 - α))) * √(Real.log (p : ℝ)) <
      √((n : ℝ) / ((t : ℝ) * ((n : ℝ) - (t : ℝ)))) *
        |((sketchedDesign (canonicalSketch (X ω)) (X ω) t)ᵀ.toEuclideanLin
          ((canonicalSketch (X ω))ᵀ.toEuclideanLin (ε ω))) j|}
  have hNull := nullPos_measureReal_eq_zero hpn.le hX
  have hBadN := measureReal_burnInGrid_sketchedNoise_linf_ge_le' hp2 hpn hα0 hα_half hlog_an hX hε
    hind
  have hsub : {ω : Ω | singleChangeTestPrime (X ω)
      (singleRegressionResponse (X ω) z β β (ε ω)) α lam T ≠ 0} ⊆ NullPos ∪ BadN := by
    intro ω hω
    by_cases hpos : ((X ω)ᵀ * X ω).PosDef
    · refine Or.inr ?_
      by_contra hnot
      simp only [BadN, Set.mem_ofPred_eq] at hnot
      push Not at hnot
      have hα_prod_pos : 0 < α * (1 - α) := mul_pos hα0 (by linarith)
      refine hω (singleChangeTestPrime_eq_zero_of_null_bound _ _ hT fun t ht j ↦ ?_)
      rw [primedStat_singleRegressionResponse_eq hpos z β β (ε ω) t,
        show singleChangeDiff β β = 0 by rw [singleChangeDiff_def, sub_self, smul_zero],
        map_zero, smul_zero, zero_add, PiLp.smul_apply, smul_eq_mul, abs_mul,
        abs_of_nonneg (Real.sqrt_nonneg _)]
      exact (hnot t ht j).trans (((mul_le_mul_of_nonneg_left (sqrt_log_le_sqrt_two_mul_log hp2)
        (by positivity)).trans_eq (by ring)).trans hlam)
    · exact Or.inl hpos
  exact (measureReal_mono hsub (measure_ne_top μ _)).trans
    ((measureReal_union_le NullPos BadN).trans (by linarith))

/-- **Finite-sample Theorem 2, Part 2 (Alternative)**: probability bound for
`singleChangeTestPrime` returning `1` when the signal exceeds the threshold (`cpreg.tex:447`). -/
theorem exists_measureReal_singleChangeTestPrime_alt_ne_one_le {τ₀ η₀ : ℝ}
    (hτ₀ : 0 < τ₀) (hη₀ : 0 < η₀) :
    ∃ C_sig > 0, ∃ c_exp > 0,
      ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {n p z k : ℕ} {α lam T : ℝ},
        0 < α → α < 1 / 2 →
        2 ≤ p → p < n →
        Real.log (p : ℝ) ≤ α * (n : ℝ) →
        8 / (1 - 2 * α) ≤ (n : ℝ) →
        η₀ ≤ ((n : ℝ) - (p : ℝ)) / (n : ℝ) →
        τ₀ * (n : ℝ) ≤ (z : ℝ) → (z : ℝ) ≤ (1 - τ₀) * (n : ℝ) →
        (C_sig / √(α * (1 - α))) * √((k : ℝ) * Real.log (p : ℝ)) ≤ η₀ * τ₀ * √(n : ℝ) →
        ∀ {β₁ β₂ : EuclideanSpace ℝ (Fin p)},
          l0Norm (singleChangeDiff β₁ β₂) ≤ k →
          0 ≤ lam →
          T + √(k : ℝ) * lam +
              (24 / √(α * (1 - α))) * √((k : ℝ) * Real.log (p : ℝ)) ≤
            η₀ * τ₀ * √(n : ℝ) * ‖singleChangeDiff β₁ β₂‖ →
          ∀ {X : Ω → Matrix (Fin n) (Fin p) ℝ} {ε : Ω → EuclideanSpace ℝ (Fin n)},
            HasLaw X (stdGaussianMatrix n p) μ →
            HasLaw ε (stdGaussian (EuclideanSpace ℝ (Fin n))) μ →
            IndepFun X ε μ →
            μ.real {ω | singleChangeTestPrime (X ω)
              (singleRegressionResponse (X ω) z β₁ β₂ (ε ω)) α lam T ≠ 1} ≤
              10 * Real.exp (-c_exp * (p : ℝ)) + 40 * (n : ℝ) * (p : ℝ) ^ (-6 : ℝ) +
                3 * (n : ℝ) * (p : ℝ) ^ (-4 : ℝ) := by
  obtain ⟨C_sig, hC_sig, c_exp, hc_exp, hsig⟩ :=
    exists_burnInGrid_signal_coord_l2_bound hτ₀ hη₀
  refine ⟨C_sig, hC_sig, c_exp, hc_exp, ?_⟩
  intro Ω _ μ n p z k α lam T hα0 hα_half hp2 hpn hlog_an hn8 hη hz_lo hz_hi hk_sig
    β₁ β₂ hθk hlam hT_sep X ε hX hε hind
  have : IsProbabilityMeasure μ := hX.isProbabilityMeasure
  let θ := singleChangeDiff β₁ β₂
  let NullPos : Set Ω := {ω | ¬ ((X ω)ᵀ * X ω).PosDef}
  let BadSig : Set Ω := {ω | ∃ t ∈ burnInGrid n α,
    (C_sig / √(α * (1 - α))) * √((k : ℝ) * Real.log (p : ℝ)) * ‖θ‖ <
      ‖√((n : ℝ) / ((t : ℝ) * ((n : ℝ) - (t : ℝ)))) • restrictVec (l0Support θ)
        ((((sketchedDesign (canonicalSketch (X ω)) (X ω) t)ᵀ *
          sketchedDesign (canonicalSketch (X ω)) (X ω) z) -
          expectedGramScale n p z t • 1).toEuclideanLin θ)‖}
  let BadN : Set Ω := {ω | ∃ t ∈ burnInGrid n α, ∃ j : Fin p,
    (24 / √(α * (1 - α))) * √(Real.log (p : ℝ)) <
      √((n : ℝ) / ((t : ℝ) * ((n : ℝ) - (t : ℝ)))) *
        |((sketchedDesign (canonicalSketch (X ω)) (X ω) t)ᵀ.toEuclideanLin
          ((canonicalSketch (X ω))ᵀ.toEuclideanLin (ε ω))) j|}
  have hNull := nullPos_measureReal_eq_zero hpn.le hX
  have hBadSig := hsig hα0 hα_half hp2 hpn hη hz_lo hz_hi hθk hX
  have hBadN := measureReal_burnInGrid_sketchedNoise_linf_ge_le' hp2 hpn hα0 hα_half hlog_an hX hε
    hind
  obtain ⟨t₀, ht₀_mem, ht₀_ge⟩ :=
    exists_mem_burnInGrid_cusumFactor_ge hα0 hα_half hτ₀ hη₀ hη hz_lo hz_hi hn8
  obtain ⟨ht₀1, ht₀n⟩ := (mem_burnInGrid_iff.mp ht₀_mem).1
  have hsub : {ω : Ω | singleChangeTestPrime (X ω)
      (singleRegressionResponse (X ω) z β₁ β₂ (ε ω)) α lam T ≠ 1} ⊆
      NullPos ∪ (BadSig ∪ BadN) := by
    intro ω hω
    by_cases hpos : ((X ω)ᵀ * X ω).PosDef
    · refine Or.inr ?_
      by_contra hnot
      simp only [Set.mem_union, BadSig, BadN, Set.mem_ofPred_eq, not_or] at hnot
      obtain ⟨h1, h2⟩ := hnot
      push Not at h1 h2
      let A := canonicalSketch (X ω); let W := sketchedDesign A (X ω)
      let s := √((n : ℝ) / ((t₀ : ℝ) * ((n : ℝ) - (t₀ : ℝ))))
      let v_gram := (((W t₀)ᵀ * W z) - expectedGramScale n p z t₀ • 1).toEuclideanLin θ
      let v_noise := (W t₀)ᵀ.toEuclideanLin (Aᵀ.toEuclideanLin (ε ω))
      have hgram_le : ‖s • restrictVec (l0Support θ) v_gram‖ ≤ η₀ * τ₀ * √(n : ℝ) * ‖θ‖ :=
        (h1 t₀ ht₀_mem).trans (mul_le_mul_of_nonneg_right hk_sig (norm_nonneg θ))
      have hlog_nn : 0 ≤ Real.log (p : ℝ) :=
        Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ p))
      have hα_prod_pos : 0 < α * (1 - α) := mul_pos hα0 (by linarith)
      have hnoise_le : ‖restrictVec (l0Support θ) (s • v_noise)‖ ≤
          (24 / √(α * (1 - α))) * √((k : ℝ) * Real.log (p : ℝ)) :=
        (norm_restrictVec_le_sqrt_card_mul_linf (l0Support θ) (by simpa [l0Norm_def] using hθk)
          (s • v_noise) (show 0 ≤ (24 / √(α * (1 - α))) * √(Real.log (p : ℝ)) by positivity)
          fun j ↦ by
            rw [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
            exact h2 t₀ ht₀_mem j).trans_eq (by rw [Real.sqrt_mul (Nat.cast_nonneg k)]; ring)
      have hsig_le : ‖restrictVec (l0Support θ) (primedStat n (W t₀) (sketchedResponse A
          (singleRegressionResponse (X ω) z β₁ β₂ (ε ω))) t₀ - cusumFactor n p z t₀ • θ)‖ ≤
          η₀ * τ₀ * √(n : ℝ) * ‖θ‖ + (24 / √(α * (1 - α))) * √((k : ℝ) * Real.log (p : ℝ)) := by
        rw [primedStat_sub_cusumFactor_eq hpos ht₀1 ht₀n (by omega) β₁ β₂ (ε ω),
          restrictVec_add, restrictVec_smul]
        exact (norm_add_le _ _).trans (add_le_add hgram_le hnoise_le)
      have hcusum_mul := mul_le_mul_of_nonneg_right ht₀_ge (norm_nonneg θ)
      exact hω (singleChangeTestPrime_eq_one_of_bounds (X ω)
        (singleRegressionResponse (X ω) z β₁ β₂ (ε ω)) hpn hlam hθk ht₀_mem hsig_le (by linarith))
    · exact Or.inl hpos
  exact (measureReal_mono hsub (measure_ne_top μ _)).trans
    (((measureReal_union_le _ _).trans (add_le_add le_rfl (measureReal_union_le _ _))).trans
      (by linarith))

/-- Tunable-constant form of **Theorem 2 (`\label{thm:test}`, `cpreg.tex:441-449`)**: fixes `C = 1`
and works for every `c ≥ c₀`, allowing downstream multiple-changepoint results (`Cor:Multiple`) to
couple `λ` with localization thresholds. -/
theorem thm_test_of_const_ge {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n z : ℕ → ℕ} {τ η α : ℝ}
    (hreg : IsSingleChangepointRegime n z τ η) (hα0 : 0 < α) (hα_lt : α < min τ (1 - τ)) :
    ∃ c₀ > 0, ∃ C > 0, ∀ c ≥ c₀, ∃ c' > 0,
      ∀ (X : (p : ℕ) → Ω → Matrix (Fin (n p)) (Fin p) ℝ),
        (∀ᶠ p in atTop, IsGaussianDesign (X p) μ) →
      ∀ (ε : (p : ℕ) → Ω → EuclideanSpace ℝ (Fin (n p))),
        (∀ᶠ p in atTop, HasLaw (ε p) (stdGaussian (EuclideanSpace ℝ (Fin (n p)))) μ) →
        (∀ᶠ p in atTop, IndepFun (X p) (ε p) μ) →
      ∀ (k : ℕ → ℕ), (∀ᶠ p in atTop, 1 ≤ k p) →
        Tendsto (fun p : ℕ ↦ (k p : ℝ) * Real.log (p : ℝ) / (n p : ℝ)) atTop (𝓝 0) →
      ∀ (β₁ β₂ : (p : ℕ) → EuclideanSpace ℝ (Fin p)),
        (∀ᶠ p in atTop, l0Norm (singleChangeDiff (β₁ p) (β₂ p)) ≤ k p) →
        let lam : ℕ → ℝ := fun p ↦ c * Real.log (p : ℝ)
        let T : ℕ → ℝ := fun p ↦ C * √(k p : ℝ) * Real.log (p : ℝ)
        ((∀ᶠ p in atTop, singleChangeDiff (β₁ p) (β₂ p) = 0) →
          ∀ᵐ ω ∂μ, ∀ᶠ p in atTop,
            singleChangeTestPrime (X p ω)
              (singleRegressionResponse (X p ω) (z p) (β₁ p) (β₂ p) (ε p ω))
              α (lam p) (T p) = 0) ∧
        ((∀ᶠ p in atTop, c' * √(k p : ℝ) * Real.log (p : ℝ) / √(n p : ℝ) <
            ‖singleChangeDiff (β₁ p) (β₂ p)‖) →
          ∀ᵐ ω ∂μ, ∀ᶠ p in atTop,
            singleChangeTestPrime (X p ω)
              (singleRegressionResponse (X p ω) (z p) (β₁ p) (β₂ p) (ε p ω))
              α (lam p) (T p) = 1) := by
  obtain ⟨hτ₀_pos, _, hη₀_pos, hα_half, hev_reg⟩ := regime_eventually_bounds hreg hα0 hα_lt
  set τ₀ := (α + min τ (1 - τ)) / 2; set η₀ := η / 2
  obtain ⟨C_sig, hC_sig, c_exp, hc_exp, halt⟩ :=
    exists_measureReal_singleChangeTestPrime_alt_ne_one_le hτ₀_pos hη₀_pos
  have hη1 : η < 1 := (isSingleChangepointRegime_iff.mp hreg).2.2.2.1
  have hα_prod_pos : 0 < α * (1 - α) := mul_pos hα0 (by linarith)
  have hev_n_le : ∀ᶠ p in atTop, 2 ≤ p ∧ (n p : ℝ) ≤ (2 / (1 - η)) * (p : ℝ) :=
    hev_reg.mono fun _ hr ↦ ⟨hr.1, hr.2.2.2.2.2.2.2.2.2.2⟩
  let c₀ : ℝ := 24 * √2 / √(α * (1 - α))
  refine ⟨c₀, by positivity, 1, one_pos, fun c hc ↦ ?_⟩
  have hc_pos : 0 < c := lt_of_lt_of_le (by positivity) hc
  let c' : ℝ := (1 + c + c₀) / (η₀ * τ₀)
  refine ⟨c', by positivity, fun X hX ε hε hind k hk1 hk_o β₁ β₂ hθk ↦
    ⟨fun hθ0 ↦ ?_, fun hsig ↦ ?_⟩⟩
  · refine (ae_eventually_not_of_eventually_tail_bound hη1 hc_exp hev_n_le
      (P := fun p ω ↦ singleChangeTestPrime (X p ω) (singleRegressionResponse (X p ω) (z p)
        (β₁ p) (β₂ p) (ε p ω)) α (c * Real.log (p : ℝ)) (1 * √(k p : ℝ) * Real.log (p : ℝ)) ≠ 0)
      (by
        filter_upwards [hev_reg, hk1, hX, hε, hind, hθ0] with
          p ⟨hp2, hpn, _, _, hlog_an, _, _, _, _, _, _⟩ hk hXp hεp hindp h0
        have hβ : β₁ p = β₂ p := sub_eq_zero.mp
          ((smul_eq_zero.mp (by rw [← singleChangeDiff_def]; exact h0)).resolve_left (by norm_num))
        have hlog_pos : 0 < Real.log (p : ℝ) :=
          Real.log_pos (by exact_mod_cast (by omega : 1 < p))
        have hT_pos : 0 < 1 * √(k p : ℝ) * Real.log (p : ℝ) :=
          mul_pos (mul_pos one_pos (Real.sqrt_pos.mpr (by exact_mod_cast hk))) hlog_pos
        have hnull := measureReal_singleChangeTestPrime_null_ne_zero_le hp2 hpn hα0 hα_half
          hlog_an hT_pos (mul_le_mul_of_nonneg_right hc hlog_pos.le) (z p) (β₁ p)
          (isGaussianDesign_iff.mp hXp) hεp hindp
        have hnn : 0 ≤ 10 * Real.exp (-c_exp * (p : ℝ)) + 40 * (n p : ℝ) * (p : ℝ) ^ (-6 : ℝ) :=
          by positivity
        simpa only [hβ] using hnull.trans (le_add_of_nonneg_left hnn))).mono
      fun ω hω ↦ hω.mono fun p hp ↦ not_ne_iff.mp hp
  · let δ : ℝ := (η₀ * τ₀ * √(α * (1 - α)) / C_sig) ^ 2
    refine (ae_eventually_not_of_eventually_tail_bound hη1 hc_exp hev_n_le
      (P := fun p ω ↦ singleChangeTestPrime (X p ω) (singleRegressionResponse (X p ω) (z p)
        (β₁ p) (β₂ p) (ε p ω)) α (c * Real.log (p : ℝ)) (1 * √(k p : ℝ) * Real.log (p : ℝ)) ≠ 1)
      (by
        filter_upwards [hev_reg, (tendsto_order.mp hk_o).2 δ (by positivity), hθk, hsig,
          hX, hε, hind] with
          p ⟨hp2, hpn, _, _, hlog_an, hn8, hη, hz_lo, hz_hi, _, _⟩ hkn htk hsp hXp hεp hindp
        have hn_pos : (0 : ℝ) < (n p : ℝ) := by exact_mod_cast (by omega : 0 < n p)
        have hsq_kn := Real.sqrt_le_sqrt (((div_lt_iff₀ hn_pos).mp hkn).le)
        rw [Real.sqrt_mul (by positivity : 0 ≤ δ), Real.sqrt_sq (by positivity)] at hsq_kn
        have hk_sig : (C_sig / √(α * (1 - α))) * √((k p : ℝ) * Real.log (p : ℝ)) ≤
            η₀ * τ₀ * √(n p : ℝ) :=
          (mul_le_mul_of_nonneg_left hsq_kn (by positivity)).trans_eq (by
            field_simp [hC_sig.ne', (Real.sqrt_pos.mpr hα_prod_pos).ne'])
        have hlog_nn : 0 ≤ Real.log (p : ℝ) :=
          Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ p))
        have h2' : (24 / √(α * (1 - α))) * √((k p : ℝ) * Real.log (p : ℝ)) ≤
            c₀ * √(k p : ℝ) * Real.log (p : ℝ) := by
          rw [Real.sqrt_mul (Nat.cast_nonneg _)]
          exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (sqrt_log_le_sqrt_two_mul_log hp2) (Real.sqrt_nonneg _)) (by positivity)).trans_eq
            (by dsimp [c₀]; ring)
        have hid : (η₀ * τ₀ * √(n p : ℝ)) *
            (c' * √(k p : ℝ) * Real.log (p : ℝ) / √(n p : ℝ)) =
            (1 + c + c₀) * √(k p : ℝ) * Real.log (p : ℝ) := by
          dsimp [c']; field_simp [hη₀_pos.ne', hτ₀_pos.ne', (Real.sqrt_pos.mpr hn_pos).ne']
        exact halt hα0 hα_half hp2 hpn hlog_an hn8 hη hz_lo hz_hi hk_sig htk (by positivity)
          ((by linarith :
            1 * √(k p : ℝ) * Real.log (p : ℝ) + √(k p : ℝ) * (c * Real.log (p : ℝ)) +
              (24 / √(α * (1 - α))) * √((k p : ℝ) * Real.log (p : ℝ)) ≤
            (η₀ * τ₀ * √(n p : ℝ)) * (c' * √(k p : ℝ) * Real.log (p : ℝ) / √(n p : ℝ))).trans
            (mul_le_mul_of_nonneg_left hsp.le (by positivity)))
          (isGaussianDesign_iff.mp hXp) hεp hindp)).mono fun ω hω ↦ hω.mono fun p hp ↦
      not_ne_iff.mp hp

/-- **Theorem 2 (`\label{thm:test}`, `cpreg.tex:441-449`)**: almost-sure testing consistency of
`singleChangeTestPrime` under the repaired strict burn-in condition `0 < α < min τ (1 - τ)`. -/
theorem thm_test {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n z : ℕ → ℕ} {τ η α : ℝ} (hreg : IsSingleChangepointRegime n z τ η)
    (hα0 : 0 < α) (hα_lt : α < min τ (1 - τ)) :
    ∃ c > 0, ∃ C > 0, ∃ c' > 0,
      ∀ (X : (p : ℕ) → Ω → Matrix (Fin (n p)) (Fin p) ℝ),
        (∀ᶠ p in atTop, IsGaussianDesign (X p) μ) →
      ∀ (ε : (p : ℕ) → Ω → EuclideanSpace ℝ (Fin (n p))),
        (∀ᶠ p in atTop, HasLaw (ε p) (stdGaussian (EuclideanSpace ℝ (Fin (n p)))) μ) →
        (∀ᶠ p in atTop, IndepFun (X p) (ε p) μ) →
      ∀ (k : ℕ → ℕ), (∀ᶠ p in atTop, 1 ≤ k p) →
        Tendsto (fun p : ℕ ↦ (k p : ℝ) * Real.log (p : ℝ) / (n p : ℝ)) atTop (𝓝 0) →
      ∀ (β₁ β₂ : (p : ℕ) → EuclideanSpace ℝ (Fin p)),
        (∀ᶠ p in atTop, l0Norm (singleChangeDiff (β₁ p) (β₂ p)) ≤ k p) →
        let lam : ℕ → ℝ := fun p ↦ c * Real.log (p : ℝ)
        let T : ℕ → ℝ := fun p ↦ C * √(k p : ℝ) * Real.log (p : ℝ)
        ((∀ᶠ p in atTop, singleChangeDiff (β₁ p) (β₂ p) = 0) →
          ∀ᵐ ω ∂μ, ∀ᶠ p in atTop,
            singleChangeTestPrime (X p ω)
              (singleRegressionResponse (X p ω) (z p) (β₁ p) (β₂ p) (ε p ω))
              α (lam p) (T p) = 0) ∧
        ((∀ᶠ p in atTop, c' * √(k p : ℝ) * Real.log (p : ℝ) / √(n p : ℝ) <
            ‖singleChangeDiff (β₁ p) (β₂ p)‖) →
          ∀ᵐ ω ∂μ, ∀ᶠ p in atTop,
            singleChangeTestPrime (X p ω)
              (singleRegressionResponse (X p ω) (z p) (β₁ p) (β₂ p) (ε p ω))
              α (lam p) (T p) = 1) := by
  obtain ⟨c₀, hc₀, C, hC, h⟩ := thm_test_of_const_ge (μ := μ) hreg hα0 hα_lt
  obtain ⟨c', hc', h'⟩ := h c₀ le_rfl
  exact ⟨c₀, hc₀, C, hC, c', hc', h'⟩

/-! ### 3. Finite-Sample and Almost-Sure Projection Alignment -/

private theorem measureReal_le_of_entrywise_good {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {n p z : ℕ} {α lam M B : ℝ} {β₁ β₂ : EuclideanSpace ℝ (Fin p)}
    {X : Ω → Matrix (Fin n) (Fin p) ℝ} {ε : Ω → EuclideanSpace ℝ (Fin n)}
    (hX : HasLaw X (stdGaussianMatrix n p) μ) {E : Set Ω} (hM : M ≤ lam)
    (hBad : μ.real {ω | ∃ t ∈ burnInGrid n α, ∃ j : Fin p,
      M < |primedStat n (sketchedDesign (canonicalSketch (X ω)) (X ω) t)
        (sketchedResponse (canonicalSketch (X ω))
          (singleRegressionResponse (X ω) z β₁ β₂ (ε ω))) t j -
        singleChangeDiff β₁ β₂ j * cusumFactor n p z t|} ≤ B)
    (hgood : ∀ ω, (∀ t ∈ burnInGrid n α, ∀ j : Fin p,
      |primedStat n (sketchedDesign (canonicalSketch (X ω)) (X ω) t)
        (sketchedResponse (canonicalSketch (X ω))
          (singleRegressionResponse (X ω) z β₁ β₂ (ε ω))) t j -
        singleChangeDiff β₁ β₂ j * cusumFactor n p z t| ≤ lam) → ω ∉ E) :
    μ.real E ≤ B := by
  have : IsProbabilityMeasure μ := hX.isProbabilityMeasure
  refine (measureReal_mono (fun ω hω ↦ ?_) (measure_ne_top μ _)).trans hBad
  by_contra hnot
  simp only [Set.mem_ofPred_eq] at hnot
  push Not at hnot
  exact hgood ω (fun t ht j ↦ (hnot t ht j).trans hM) hω

/-- **Finite-sample Proposition 3 (`\label{Prop:ProjAngle}`, `cpreg.tex:454-460`)**: Wedin `sin ∠`
tail bound for `charcoalProjPrime`'s leading left singular vector (without `k ≤ p / 2`). -/
theorem exists_measureReal_sinAngle_charcoalProjPrime_gt_le {τ₀ η₀ : ℝ}
    (hτ₀ : 0 < τ₀) (hη₀ : 0 < η₀) :
    ∃ C_ent > 0, ∃ c_exp > 0,
      ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {n p z k : ℕ} {α lam : ℝ},
        0 < α → α < 1 / 2 →
        2 ≤ p → p < n →
        Real.log (p : ℝ) ≤ α * (n : ℝ) →
        8 / (1 - 2 * α) ≤ (n : ℝ) →
        η₀ ≤ ((n : ℝ) - (p : ℝ)) / (n : ℝ) →
        τ₀ * (n : ℝ) ≤ (z : ℝ) → (z : ℝ) ≤ (1 - τ₀) * (n : ℝ) →
        ∀ {β₁ β₂ : EuclideanSpace ℝ (Fin p)},
          singleChangeDiff β₁ β₂ ≠ 0 →
          l0Norm (singleChangeDiff β₁ β₂) ≤ k →
          (C_ent / √(α * (1 - α))) * max 1 ‖singleChangeDiff β₁ β₂‖ * Real.log (p : ℝ) ≤ lam →
          ∀ {X : Ω → Matrix (Fin n) (Fin p) ℝ} {ε : Ω → EuclideanSpace ℝ (Fin n)},
            HasLaw X (stdGaussianMatrix n p) μ →
            HasLaw ε (stdGaussian (EuclideanSpace ℝ (Fin n))) μ →
            IndepFun X ε μ →
            μ.real {ω |
              (4 / (η₀ * τ₀ * √(1 - 2 * α))) *
                (lam * √(k : ℝ) / (√(n : ℝ) * ‖singleChangeDiff β₁ β₂‖)) <
                sinAngle (canonicalLeadingLeftSingularVec (softThresholdMatrix lam
                  (primedMatrix (canonicalSketch (X ω)) (X ω)
                    (singleRegressionResponse (X ω) z β₁ β₂ (ε ω)) α)))
                  (singleChangeDiff β₁ β₂)} ≤
              10 * Real.exp (-c_exp * (p : ℝ)) + 40 * (n : ℝ) * (p : ℝ) ^ (-6 : ℝ) +
                3 * (n : ℝ) * (p : ℝ) ^ (-4 : ℝ) := by
  obtain ⟨C_ent, hC_ent, c_exp, hc_exp, hent⟩ :=
    exists_burnInGrid_entrywise_error_bound hτ₀ hη₀
  refine ⟨C_ent, hC_ent, c_exp, hc_exp, ?_⟩
  intro Ω _ μ n p z k α lam hα0 hα_half hp2 hpn hlog_an hn8 hη hz_lo hz_hi
    β₁ β₂ hθ hθk hlam X ε hX hε hind
  let θ := singleChangeDiff β₁ β₂
  have hgap : 0 < 1 - 2 * α := by linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hθ_pos : 0 < ‖θ‖ := norm_pos_iff.mpr hθ
  let c_gam : ℝ := η₀ * τ₀ * √(1 - 2 * α)
  have hc_gam_pos : 0 < c_gam := by positivity
  have hgam_ge : c_gam * (n : ℝ) ≤ √(∑ t : burnInGrid n α, (cusumFactor n p z t.1) ^ 2) :=
    sqrt_sum_sq_cusumFactor_ge hα0 hα_half hτ₀ hη₀ hη hz_lo hz_hi hn8
  have hsum_pos : 0 < ∑ t : burnInGrid n α, (cusumFactor n p z t.1) ^ 2 := by
    by_contra hle
    have h0 := le_antisymm (not_lt.mp hle) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    rw [h0, Real.sqrt_zero] at hgam_ge; linarith [mul_pos hc_gam_pos hn_pos]
  have hlog_nn : 0 ≤ Real.log (p : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ p))
  have hα_prod_pos : 0 < α * (1 - α) := mul_pos hα0 (by linarith)
  have hlam_nn : 0 ≤ lam := le_trans (by positivity) hlam
  refine measureReal_le_of_entrywise_good hX hlam
    (hent hα0 hα_half hp2 hpn hlog_an hη hz_lo hz_hi β₁ β₂ hX hε hind) fun ω hQ hω ↦ ?_
  have hsin := sinAngle_charcoalProjPrime_le_of_bounds (canonicalSketch (X ω)) (X ω)
    (singleRegressionResponse (X ω) z β₁ β₂ (ε ω)) hθ hθk hsum_pos hQ
  have hsin_le : sinAngle (canonicalLeadingLeftSingularVec (softThresholdMatrix lam
      (primedMatrix (canonicalSketch (X ω)) (X ω)
        (singleRegressionResponse (X ω) z β₁ β₂ (ε ω)) α))) θ ≤
      (4 / c_gam) * (lam * √(k : ℝ) / (√(n : ℝ) * ‖θ‖)) := by
    refine hsin.trans ((div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (burnInGrid_card_le n α)
        (Nat.cast_nonneg k))) (by positivity))
      (by positivity) (mul_le_mul_of_nonneg_left hgam_ge hθ_pos.le)).trans_eq ?_)
    rw [Real.sqrt_mul (Nat.cast_nonneg k), ← mul_assoc]
    field_simp [hc_gam_pos.ne', hθ_pos.ne', (Real.sqrt_pos.mpr hn_pos).ne', hn_pos.ne']
    rw [Real.sq_sqrt hn_pos.le]
  exact absurd hω (not_lt.mpr hsin_le)

/-- **Proposition 3 (`\label{Prop:ProjAngle}`, `cpreg.tex:454-460`)**: almost-sure `sin ∠` rate
for `charcoalProjPrime`'s leading left singular vector (repaired strict `0 < α < min τ (1 - τ)`,
without `k ≤ p / 2`). -/
theorem prop_projAngle {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n z : ℕ → ℕ} {τ η α : ℝ} (hreg : IsSingleChangepointRegime n z τ η)
    (hα0 : 0 < α) (hα_lt : α < min τ (1 - τ)) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ (X : (p : ℕ) → Ω → Matrix (Fin (n p)) (Fin p) ℝ),
        (∀ᶠ p in atTop, IsGaussianDesign (X p) μ) →
      ∀ (ε : (p : ℕ) → Ω → EuclideanSpace ℝ (Fin (n p))),
        (∀ᶠ p in atTop, HasLaw (ε p) (stdGaussian (EuclideanSpace ℝ (Fin (n p)))) μ) →
        (∀ᶠ p in atTop, IndepFun (X p) (ε p) μ) →
      ∀ (k : ℕ → ℕ) (β₁ β₂ : (p : ℕ) → EuclideanSpace ℝ (Fin p)) (lam : ℕ → ℝ),
        (∀ᶠ p in atTop, singleChangeDiff (β₁ p) (β₂ p) ≠ 0) →
        (∀ᶠ p in atTop, l0Norm (singleChangeDiff (β₁ p) (β₂ p)) ≤ k p) →
        (∀ᶠ p in atTop,
          c * max 1 ‖singleChangeDiff (β₁ p) (β₂ p)‖ * Real.log (p : ℝ) < lam p) →
        ∀ᵐ ω ∂μ, ∀ᶠ p in atTop,
          sinAngle (canonicalLeadingLeftSingularVec (softThresholdMatrix (lam p)
            (primedMatrix (canonicalSketch (X p ω)) (X p ω)
              (singleRegressionResponse (X p ω) (z p) (β₁ p) (β₂ p) (ε p ω)) α)))
            (singleChangeDiff (β₁ p) (β₂ p)) ≤
            C * (lam p * √(k p : ℝ) / (√(n p : ℝ) * ‖singleChangeDiff (β₁ p) (β₂ p)‖)) := by
  obtain ⟨hτ₀_pos, _, hη₀_pos, hα_half, hev_reg⟩ := regime_eventually_bounds hreg hα0 hα_lt
  set τ₀ := (α + min τ (1 - τ)) / 2; set η₀ := η / 2
  obtain ⟨C_ent, hC_ent, c_exp, hc_exp, hsin⟩ :=
    exists_measureReal_sinAngle_charcoalProjPrime_gt_le hτ₀_pos hη₀_pos
  have hη1 : η < 1 := (isSingleChangepointRegime_iff.mp hreg).2.2.2.1
  have hgap : 0 < 1 - 2 * α := by linarith
  have hα_prod_pos : 0 < α * (1 - α) := mul_pos hα0 (by linarith)
  let c : ℝ := C_ent / √(α * (1 - α)); let C : ℝ := 4 / (η₀ * τ₀ * √(1 - 2 * α))
  refine ⟨c, C, by positivity, by positivity, fun X hX ε hε hind k β₁ β₂ lam hθ hθk hlam ↦ ?_⟩
  refine (ae_eventually_not_of_eventually_tail_bound hη1 hc_exp
    (hev_reg.mono fun _ hr ↦ ⟨hr.1, hr.2.2.2.2.2.2.2.2.2.2⟩)
    (P := fun p ω ↦ C * (lam p * √(k p : ℝ) /
        (√(n p : ℝ) * ‖singleChangeDiff (β₁ p) (β₂ p)‖)) <
      sinAngle (canonicalLeadingLeftSingularVec (softThresholdMatrix (lam p)
        (primedMatrix (canonicalSketch (X p ω)) (X p ω)
          (singleRegressionResponse (X p ω) (z p) (β₁ p) (β₂ p) (ε p ω)) α)))
        (singleChangeDiff (β₁ p) (β₂ p)))
    (by
      filter_upwards [hev_reg, hθ, hθk, hlam, hX, hε, hind] with
        p ⟨hp2, hpn, _, _, hlog_an, hn8, hη, hz_lo, hz_hi, _, _⟩ hθp hθkp hlamp hXp hεp hindp
      exact hsin hα0 hα_half hp2 hpn hlog_an hn8 hη hz_lo hz_hi hθp hθkp hlamp.le
        (isGaussianDesign_iff.mp hXp) hεp hindp)).mono fun ω hω ↦ hω.mono fun p hp ↦
    not_lt.mp hp

/-! ### 4. Finite-Sample and Almost-Sure Localization Rate -/

/-- **Finite-sample Theorem 4 (`\label{Thm:LocalisationRate2}`, `cpreg.tex:462-468`)**: rate
`λ^2 √k / (√n ‖θ‖_2^2)` for `charcoalProjPrime` without `k ≤ p / 2`. -/
theorem exists_measureReal_charcoalProjPrime_sub_gt_le {τ₀ η₀ : ℝ}
    (hτ₀ : 0 < τ₀) (hη₀ : 0 < η₀) :
    ∃ C_ent > 0, ∃ c_exp > 0,
      ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {n p z k : ℕ} {α lam : ℝ},
        0 < α → α < 1 / 2 → α < τ₀ →
        2 ≤ p → p < n →
        Real.log (p : ℝ) ≤ α * (n : ℝ) →
        8 / (1 - 2 * α) ≤ (n : ℝ) →
        η₀ ≤ ((n : ℝ) - (p : ℝ)) / (n : ℝ) →
        τ₀ * (n : ℝ) ≤ (z : ℝ) → (z : ℝ) ≤ (1 - τ₀) * (n : ℝ) →
        ∀ {β₁ β₂ : EuclideanSpace ℝ (Fin p)},
          singleChangeDiff β₁ β₂ ≠ 0 →
          l0Norm (singleChangeDiff β₁ β₂) ≤ k →
          ‖singleChangeDiff β₁ β₂‖ ≤ lam →
          (C_ent / √(α * (1 - α))) * max 1 ‖singleChangeDiff β₁ β₂‖ * Real.log (p : ℝ) ≤ lam →
          ∀ {X : Ω → Matrix (Fin n) (Fin p) ℝ} {ε : Ω → EuclideanSpace ℝ (Fin n)},
            HasLaw X (stdGaussianMatrix n p) μ →
            HasLaw ε (stdGaussian (EuclideanSpace ℝ (Fin n))) μ →
            IndepFun X ε μ →
            μ.real {ω |
              ((2 + 16 / (η₀ * α * √(1 - 2 * α))) / (η₀ * α)) *
                (lam ^ 2 * √(k : ℝ) / (√(n : ℝ) * ‖singleChangeDiff β₁ β₂‖ ^ 2)) <
                |((charcoalProjPrime (X ω)
                    (singleRegressionResponse (X ω) z β₁ β₂ (ε ω)) lam α).1 : ℝ) -
                    (z : ℝ)| / (n : ℝ)} ≤
              10 * Real.exp (-c_exp * (p : ℝ)) + 40 * (n : ℝ) * (p : ℝ) ^ (-6 : ℝ) +
                3 * (n : ℝ) * (p : ℝ) ^ (-4 : ℝ) := by
  obtain ⟨C_ent, hC_ent, c_exp, hc_exp, hent⟩ :=
    exists_burnInGrid_entrywise_error_bound hτ₀ hη₀
  refine ⟨C_ent, hC_ent, c_exp, hc_exp, ?_⟩
  intro Ω _ μ n p z k α lam hα0 hα_half hα_τ₀ hp2 hpn hlog_an hn8 hη hz_lo hz_hi
    β₁ β₂ hθ hθk hθ_lam hlam X ε hX hε hind
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hhalf_lt_an : (1 / 2 : ℝ) < α * (n : ℝ) :=
    (by linarith [one_lt_two_mul_log hp2] : (1 / 2 : ℝ) < Real.log (p : ℝ)).trans_le hlog_an
  have hhalf_lt_z : (1 / 2 : ℝ) < (z : ℝ) :=
    hhalf_lt_an.trans_le ((mul_le_mul_of_nonneg_right hα_τ₀.le hn_pos.le).trans hz_lo)
  have hz1 : 1 ≤ z := Nat.one_le_iff_ne_zero.mpr fun hz0 ↦ by
    rw [hz0, Nat.cast_zero] at hhalf_lt_z; linarith
  have hzn_lt : z < n :=
    have h1 : (1 / 2 : ℝ) < τ₀ * (n : ℝ) := hhalf_lt_an.trans (mul_lt_mul_of_pos_right hα_τ₀ hn_pos)
    Nat.cast_lt.mp (by linarith : (z : ℝ) < (n : ℝ))
  have hz_grid : z ∈ burnInGrid n α :=
    mem_burnInGrid_of_strict hz1 (by omega)
      ((mul_le_mul_of_nonneg_right hα_τ₀.le hn_pos.le).trans hz_lo)
      (hz_hi.trans (mul_le_mul_of_nonneg_right (by linarith) hn_pos.le))
  exact measureReal_le_of_entrywise_good hX hlam
    (hent hα0 hα_half hp2 hpn hlog_an hη hz_lo hz_hi β₁ β₂ hX hε hind) fun ω hQ hω ↦
    absurd hω (not_lt.mpr (charcoalProjPrime_fst_sub_le_of_bounds (X ω)
      (singleRegressionResponse (X ω) z β₁ β₂ (ε ω)) hα0 hα_half hη₀ hn8 hη hz_grid hθ hθk
      hθ_lam hQ))

/-- **Theorem 4 (`\label{Thm:LocalisationRate2}`, `cpreg.tex:462-468`)**: almost-sure localization
rate for `charcoalProjPrime` under repaired strict `0 < α < min τ (1 - τ)` (without
`k ≤ p / 2`). -/
theorem thm_localisationRate2 {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n z : ℕ → ℕ} {τ η α : ℝ}
    (hreg : IsSingleChangepointRegime n z τ η) (hα0 : 0 < α) (hα_lt : α < min τ (1 - τ)) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ (X : (p : ℕ) → Ω → Matrix (Fin (n p)) (Fin p) ℝ),
        (∀ᶠ p in atTop, IsGaussianDesign (X p) μ) →
      ∀ (ε : (p : ℕ) → Ω → EuclideanSpace ℝ (Fin (n p))),
        (∀ᶠ p in atTop, HasLaw (ε p) (stdGaussian (EuclideanSpace ℝ (Fin (n p)))) μ) →
        (∀ᶠ p in atTop, IndepFun (X p) (ε p) μ) →
      ∀ (k : ℕ → ℕ) (β₁ β₂ : (p : ℕ) → EuclideanSpace ℝ (Fin p)) (lam : ℕ → ℝ),
        (∀ᶠ p in atTop, singleChangeDiff (β₁ p) (β₂ p) ≠ 0) →
        (∀ᶠ p in atTop, ‖singleChangeDiff (β₁ p) (β₂ p)‖ ≤ 1) →
        (∀ᶠ p in atTop, l0Norm (singleChangeDiff (β₁ p) (β₂ p)) ≤ k p) →
        (∀ᶠ p : ℕ in atTop, c * Real.log (p : ℝ) < lam p) →
        ∀ᵐ ω ∂μ, ∀ᶠ p in atTop,
          |((charcoalProjPrime (X p ω)
              (singleRegressionResponse (X p ω) (z p) (β₁ p) (β₂ p) (ε p ω)) (lam p) α).1 : ℝ) -
              (z p : ℝ)| / (n p : ℝ) ≤
            C * ((lam p) ^ 2 * √(k p : ℝ) /
              (√(n p : ℝ) * ‖singleChangeDiff (β₁ p) (β₂ p)‖ ^ 2)) := by
  obtain ⟨hτ₀_pos, hα_τ₀, hη₀_pos, hα_half, hev_reg⟩ :=
    regime_eventually_bounds hreg hα0 hα_lt
  set τ₀ := (α + min τ (1 - τ)) / 2; set η₀ := η / 2
  obtain ⟨C_ent, hC_ent, c_exp, hc_exp, hloc⟩ :=
    exists_measureReal_charcoalProjPrime_sub_gt_le hτ₀_pos hη₀_pos
  have hη1 : η < 1 := (isSingleChangepointRegime_iff.mp hreg).2.2.2.1
  have hgap : 0 < 1 - 2 * α := by linarith
  have hα_prod_pos : 0 < α * (1 - α) := mul_pos hα0 (by linarith)
  let c : ℝ := max 2 (C_ent / √(α * (1 - α)))
  let C : ℝ := (2 + 16 / (η₀ * α * √(1 - 2 * α))) / (η₀ * α)
  refine ⟨c, C, by positivity, by positivity,
    fun X hX ε hε hind k β₁ β₂ lam hθ hθ1 hθk hlam ↦ ?_⟩
  refine (ae_eventually_not_of_eventually_tail_bound hη1 hc_exp
    (hev_reg.mono fun _ hr ↦ ⟨hr.1, hr.2.2.2.2.2.2.2.2.2.2⟩)
    (P := fun p ω ↦ C * ((lam p) ^ 2 * √(k p : ℝ) /
        (√(n p : ℝ) * ‖singleChangeDiff (β₁ p) (β₂ p)‖ ^ 2)) <
      |((charcoalProjPrime (X p ω)
          (singleRegressionResponse (X p ω) (z p) (β₁ p) (β₂ p) (ε p ω)) (lam p) α).1 : ℝ) -
          (z p : ℝ)| / (n p : ℝ))
    (by
      filter_upwards [hev_reg, hθ, hθ1, hθk, hlam, hX, hε, hind] with
        p ⟨hp2, hpn, _, _, hlog_an, hn8, hη, hz_lo, hz_hi, _, _⟩ hθp hθ1p hθkp hlamp hXp hεp hindp
      have hlog_nn : 0 ≤ Real.log (p : ℝ) :=
        Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ p))
      have h1_le_lam : (1 : ℝ) ≤ lam p :=
        (one_lt_two_mul_log hp2).le.trans
          ((mul_le_mul_of_nonneg_right (le_max_left 2 _) hlog_nn).trans hlamp.le)
      have hcent_lam : (C_ent / √(α * (1 - α))) *
          max 1 ‖singleChangeDiff (β₁ p) (β₂ p)‖ * Real.log (p : ℝ) ≤ lam p := by
        rw [max_eq_left hθ1p, mul_one]
        exact (mul_le_mul_of_nonneg_right (le_max_right 2 _) hlog_nn).trans hlamp.le
      exact hloc hα0 hα_half hα_τ₀ hp2 hpn hlog_an hn8 hη hz_lo hz_hi hθp hθkp
        (hθ1p.trans h1_le_lam) hcent_lam (isGaussianDesign_iff.mp hXp) hεp hindp)).mono
    fun ω hω ↦ hω.mono fun p hp ↦ not_lt.mp hp

end Papers.arxiv_2208_06326

end
