module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jixiang Zhang, Yinfei Xu, "On Discrete Age
   of Information of Infinite Size Status Updating System", arXiv:2204.11532 (v1),
   https://arxiv.org/abs/2204.11532. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecificLimits.Normed
public import Papers.arxiv_2204_11532.MarginalDistribution

/-!
# Falling-Factorial Geometric Series and Closed-Form Average AoI

Falling-factorial geometric series identities
$\sum_{n=k}^{\infty} n(n-1)\cdots(n-k+1)(1-\xi)^{n-k} = k! / \xi^{k+1}$ ($k \ge 0$, $0 < \xi < 1$),
shifted geometric tail moments, and the explicit closed-form average AoI
$\overline{\Delta}_{Ber/Geo/1/\infty}$ in both `(p, γ)` and traffic-intensity `(γ, ρ_d)` forms,
together with Bochner expectation theorems on `AoIState` and `ℕ` and the ergodic time-average
convergence theorem connecting sample-path empirical frequencies to `aoiInfMean`.

## Main declarations

- `Papers.arxiv_2204_11532.hasSum_descFactorial_one_sub`,
  `Papers.arxiv_2204_11532.hasSum_descFactorial_sub_one_sub`,
  `Papers.arxiv_2204_11532.hasSum_nat_mul_one_sub_pow`,
  `Papers.arxiv_2204_11532.hasSum_nat_mul_pred_mul_one_sub_pow`,
  `Papers.arxiv_2204_11532.hasSum_one_sub_pow_add`,
  `Papers.arxiv_2204_11532.hasSum_add_mul_one_sub_pow`: falling-factorial and shifted geometric
  series identities.
- `Papers.arxiv_2204_11532.aoiInfMean`, `Papers.arxiv_2204_11532.aoiInfMeanByLoad`,
  `Papers.arxiv_2204_11532.aoiInfMean_eq_aoiInfMeanByLoad`,
  `Papers.arxiv_2204_11532.hasSum_nat_mul_aoiInfMarginal`,
  `Papers.arxiv_2204_11532.tsum_nat_mul_aoiInfMarginal`: closed-form average AoI formulas and
  series expectation derivation.
- `Papers.arxiv_2204_11532.integrable_aoi_aoiInfStationaryMeasure`,
  `Papers.arxiv_2204_11532.integral_aoi_aoiInfStationaryMeasure`,
  `Papers.arxiv_2204_11532.integral_aoi_aoiInfStationaryMeasure_eq_byLoad`,
  `Papers.arxiv_2204_11532.integral_aoiInfMarginalMeasure`,
  `Papers.arxiv_2204_11532.tendsto_timeAvgAoI_aoiInfMean`: Bochner integral expectations and
  ergodic time-average convergence to `aoiInfMean`.

## Source correspondence

References below correspond to `bare_conf.tex` (`arXiv:2204.11532v1`):

- Theorem 2 average AoI (Eqs. (29)–(30), (32)–(34)):
  `Papers.arxiv_2204_11532.aoiInfMean`, `Papers.arxiv_2204_11532.aoiInfMeanByLoad`,
  `Papers.arxiv_2204_11532.aoiInfMean_eq_aoiInfMeanByLoad`,
  `Papers.arxiv_2204_11532.hasSum_nat_mul_aoiInfMarginal`,
  `Papers.arxiv_2204_11532.integral_aoi_aoiInfStationaryMeasure`,
  `Papers.arxiv_2204_11532.integral_aoiInfMarginalMeasure`.
- Falling-factorial series (lines 834–838):
  `Papers.arxiv_2204_11532.hasSum_descFactorial_sub_one_sub`,
  `Papers.arxiv_2204_11532.hasSum_nat_mul_pred_mul_one_sub_pow`.
- Connection to Section II ergodic time average (Eqs. (2)–(4)):
  `Papers.arxiv_2204_11532.tendsto_timeAvgAoI_aoiInfMean`.
-/

@[expose] public section

namespace Papers.arxiv_2204_11532

open Filter Finset MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal Topology unitInterval

section FallingFactorialSeries

/-- Unshifted falling-factorial geometric series: for `0 < ξ < 1` and `k : ℕ`,
`∑' n : ℕ, (n + k).descFactorial k * (1 - ξ) ^ n = k! / ξ ^ (k + 1)`. -/
theorem hasSum_descFactorial_one_sub {ξ : ℝ} (hξ0 : 0 < ξ) (hξ1 : ξ < 1) (k : ℕ) :
    HasSum (fun n : ℕ ↦ ((n + k).descFactorial k : ℝ) * (1 - ξ) ^ n)
      ((k.factorial : ℝ) / ξ ^ (k + 1)) := by
  have hnorm : ‖1 - ξ‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hξ1)]
    linarith
  have hchoose := (hasSum_choose_mul_geometric_of_norm_lt_one k hnorm).mul_left (k.factorial : ℝ)
  have hfn : (fun n : ℕ ↦ (k.factorial : ℝ) * (((n + k).choose k : ℝ) * (1 - ξ) ^ n)) =
      fun n : ℕ ↦ ((n + k).descFactorial k : ℝ) * (1 - ξ) ^ n := by
    ext n
    have hdesc : ((n + k).descFactorial k : ℝ) = (k.factorial : ℝ) * ((n + k).choose k : ℝ) := by
      exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose (n + k) k
    rw [hdesc, mul_assoc]
  have hval : (k.factorial : ℝ) * (1 / (1 - (1 - ξ)) ^ (k + 1)) =
      (k.factorial : ℝ) / ξ ^ (k + 1) := by
    rw [sub_sub_cancel]
    ring
  rwa [hfn, hval] at hchoose

/-- Shifted falling-factorial geometric series: for `0 < ξ < 1` and `k : ℕ`,
`∑_{n=k}^∞ n(n - 1)⋯(n - k + 1)(1 - ξ)^{n - k} = k! / ξ^{k + 1}`. -/
theorem hasSum_descFactorial_sub_one_sub {ξ : ℝ} (hξ0 : 0 < ξ) (hξ1 : ξ < 1) (k : ℕ) :
    HasSum (fun n : ℕ ↦ (n.descFactorial k : ℝ) * (1 - ξ) ^ (n - k))
      ((k.factorial : ℝ) / ξ ^ (k + 1)) := by
  rw [← hasSum_nat_add_iff' k]
  have hzero : (∑ i ∈ Finset.range k, (i.descFactorial k : ℝ) * (1 - ξ) ^ (i - k)) = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by
      rw [Nat.descFactorial_eq_zero_iff_lt.mpr (Finset.mem_range.mp hi), CharP.cast_eq_zero,
        zero_mul]
  rw [hzero, sub_zero]
  simpa [Nat.add_sub_cancel] using hasSum_descFactorial_one_sub hξ0 hξ1 k

/-- First factorial moment geometric series (`k = 1`): for `0 < ξ < 1`,
`∑' n : ℕ, n * (1 - ξ) ^ (n - 1) = 1 / ξ ^ 2`. -/
theorem hasSum_nat_mul_one_sub_pow {ξ : ℝ} (hξ0 : 0 < ξ) (hξ1 : ξ < 1) :
    HasSum (fun n : ℕ ↦ (n : ℝ) * (1 - ξ) ^ (n - 1)) (1 / ξ ^ 2) := by
  have h := hasSum_descFactorial_sub_one_sub hξ0 hξ1 1
  simpa using h

/-- Second factorial moment geometric series (`k = 2`): for `0 < ξ < 1`,
`∑' n : ℕ, n * (n - 1) * (1 - ξ) ^ (n - 1) = 2 * (1 - ξ) / ξ ^ 3`. -/
theorem hasSum_nat_mul_pred_mul_one_sub_pow {ξ : ℝ} (hξ0 : 0 < ξ) (hξ1 : ξ < 1) :
    HasSum (fun n : ℕ ↦ (n : ℝ) * ((n - 1 : ℕ) : ℝ) * (1 - ξ) ^ (n - 1))
      (2 * (1 - ξ) / ξ ^ 3) := by
  have h := (hasSum_descFactorial_sub_one_sub hξ0 hξ1 2).mul_left (1 - ξ)
  have hfn : (fun n : ℕ ↦ (1 - ξ) * ((n.descFactorial 2 : ℝ) * (1 - ξ) ^ (n - 2))) =
      fun n : ℕ ↦ (n : ℝ) * ((n - 1 : ℕ) : ℝ) * (1 - ξ) ^ (n - 1) := by
    ext n
    rcases n with _ | _ | k
    · simp
    · simp [Nat.descFactorial_succ]
    · have hdesc : Nat.descFactorial (k + 2) 2 = (k + 1) * (k + 2) := by
        simp [Nat.descFactorial_succ]
      have hsub1 : (k + 2) - 1 = k + 1 := rfl
      have hsub2 : (k + 2) - 2 = k := rfl
      rw [hdesc, hsub1, hsub2, pow_succ']
      push_cast
      ring
  have hval : (1 - ξ) * (((2 : ℕ).factorial : ℝ) / ξ ^ (2 + 1)) = 2 * (1 - ξ) / ξ ^ 3 := by
    norm_num
    ring
  rwa [hfn, hval] at h

/-- Shifted geometric tail series: for `0 < ξ < 1` and `n : ℕ`,
`∑' k : ℕ, (1 - ξ) ^ (n + k) = (1 - ξ) ^ n / ξ`. -/
theorem hasSum_one_sub_pow_add {ξ : ℝ} (hξ0 : 0 < ξ) (hξ1 : ξ < 1) (n : ℕ) :
    HasSum (fun k : ℕ ↦ (1 - ξ) ^ (n + k)) ((1 - ξ) ^ n / ξ) := by
  have h1ξ0 : 0 ≤ 1 - ξ := sub_nonneg.mpr hξ1.le
  have h1ξ1 : 1 - ξ < 1 := sub_lt_self 1 hξ0
  have hgeom := (hasSum_geometric_of_lt_one h1ξ0 h1ξ1).mul_left ((1 - ξ) ^ n)
  have hfn : (fun k : ℕ ↦ (1 - ξ) ^ n * (1 - ξ) ^ k) = fun k : ℕ ↦ (1 - ξ) ^ (n + k) := by
    ext k
    rw [pow_add]
  have hval : (1 - ξ) ^ n * (1 - (1 - ξ))⁻¹ = (1 - ξ) ^ n / ξ := by
    rw [sub_sub_cancel, div_eq_mul_inv]
  rwa [hfn, hval] at hgeom

/-- Shifted first-moment geometric tail series: for `0 < ξ < 1` and `n : ℕ`,
`∑' k : ℕ, (n + k) * (1 - ξ) ^ (n + k) = (1 - ξ) ^ n * (1 - ξ + n * ξ) / ξ ^ 2`. -/
theorem hasSum_add_mul_one_sub_pow {ξ : ℝ} (hξ0 : 0 < ξ) (hξ1 : ξ < 1) (n : ℕ) :
    HasSum (fun k : ℕ ↦ ((n + k : ℕ) : ℝ) * (1 - ξ) ^ (n + k))
      ((1 - ξ) ^ n * (1 - ξ + (n : ℝ) * ξ) / ξ ^ 2) := by
  have h1 := (hasSum_one_sub_pow_add hξ0 hξ1 n).mul_left (n : ℝ)
  have h2 := (hasSum_nat_mul_one_sub_pow hξ0 hξ1).mul_left ((1 - ξ) ^ (n + 1))
  have htot := h1.add h2
  have hfn : (fun k : ℕ ↦
      (n : ℝ) * (1 - ξ) ^ (n + k) +
        (1 - ξ) ^ (n + 1) * ((k : ℝ) * (1 - ξ) ^ (k - 1))) =
      fun k : ℕ ↦ ((n + k : ℕ) : ℝ) * (1 - ξ) ^ (n + k) := by
    ext k
    rcases k with _ | m
    · simp
    · have hexp1 : (n + 1) + ((m + 1) - 1) = n + (m + 1) := by omega
      have hmul : (1 - ξ) ^ (n + 1) * (((m + 1 : ℕ) : ℝ) * (1 - ξ) ^ ((m + 1) - 1)) =
          ((m + 1 : ℕ) : ℝ) * ((1 - ξ) ^ (n + 1) * (1 - ξ) ^ ((m + 1) - 1)) := by ring
      rw [hmul, ← pow_add, hexp1]
      push_cast
      ring
  have hval : (n : ℝ) * ((1 - ξ) ^ n / ξ) + (1 - ξ) ^ (n + 1) * (1 / ξ ^ 2) =
      (1 - ξ) ^ n * (1 - ξ + (n : ℝ) * ξ) / ξ ^ 2 := by
    rw [pow_succ]
    field_simp [hξ0.ne']
    ring
  rwa [hfn, hval] at htot

end FallingFactorialSeries

section AverageAoI

/-- Closed-form average AoI `overline{Δ}_{Ber/Geo/1/∞}` expressed in `(p, γ)`. -/
noncomputable def aoiInfMean (p γ : ℝ) : ℝ :=
  (1 - p) * (p + γ) / (p * (γ - p)) + p * (1 - γ) * (p - 2 * γ) / (γ ^ 2 * (γ - p)) - 1 / γ

/-- Definitional equation for `aoiInfMean`. -/
lemma aoiInfMean_def (p γ : ℝ) :
    aoiInfMean p γ =
      (1 - p) * (p + γ) / (p * (γ - p)) +
        p * (1 - γ) * (p - 2 * γ) / (γ ^ 2 * (γ - p)) - 1 / γ := rfl

/-- Closed-form average AoI `overline{Δ}_{Ber/Geo/1/∞}` expressed in `(γ, ρ_d)` where
`ρ_d = p / γ` is the discrete traffic intensity. -/
noncomputable def aoiInfMeanByLoad (γ ρ : ℝ) : ℝ :=
  1 / γ * ((1 - γ) + 1 / ρ + ρ ^ 2 * (1 - γ) / (1 - ρ))

/-- Definitional equation for `aoiInfMeanByLoad`. -/
lemma aoiInfMeanByLoad_def (γ ρ : ℝ) :
    aoiInfMeanByLoad γ ρ = 1 / γ * ((1 - γ) + 1 / ρ + ρ ^ 2 * (1 - γ) / (1 - ρ)) := rfl

/-- Equivalence of `(p, γ)` and `(γ, ρ_d)` closed-form expressions for average AoI whenever
`p ≠ 0`, `γ ≠ 0`, and `γ ≠ p`. -/
theorem aoiInfMean_eq_aoiInfMeanByLoad {p γ : ℝ} (hp0 : p ≠ 0) (hq0 : γ ≠ 0) (hgp : γ ≠ p) :
    aoiInfMean p γ = aoiInfMeanByLoad γ (aoiInfTrafficIntensity p γ) := by
  rw [aoiInfMean_def, aoiInfMeanByLoad_def, aoiInfTrafficIntensity_def]
  have hgp' : γ - p ≠ 0 := sub_ne_zero.mpr hgp
  have h1r : 1 - p / γ ≠ 0 := by
    intro h
    rw [sub_eq_zero, eq_div_iff hq0] at h
    exact hgp (by linarith)
  field_simp [hp0, hq0, hgp', h1r]
  ring

/-- Series expectation derivation: for `0 < p < γ < 1`,
`∑' n : ℕ, n * Pr{Δ_{Ber/Geo/1/∞} = n} = aoiInfMean p γ`. -/
theorem hasSum_nat_mul_aoiInfMarginal {p γ : ℝ} (hp0 : 0 < p) (hpg : p < γ) (hq1 : γ < 1) :
    HasSum (fun n : ℕ ↦ (n : ℝ) * aoiInfMarginal p γ n) (aoiInfMean p γ) := by
  have hp1 : p < 1 := by linarith
  have hq0 : 0 < γ := by linarith
  have hgp : γ - p ≠ 0 := (sub_pos.mpr hpg).ne'
  have hr0 : 0 < (γ - p) / (1 - p) := div_pos (sub_pos.mpr hpg) (sub_pos.mpr hp1)
  have hr1 : (γ - p) / (1 - p) < 1 := (div_lt_one (sub_pos.mpr hp1)).mpr (by linarith)
  have hsum1 : HasSum (fun n : ℕ ↦ (n : ℝ) * (1 - p) ^ n) ((1 - p) / p ^ 2) := by
    have h := (hasSum_nat_mul_one_sub_pow hp0 hp1).mul_left (1 - p)
    have hfn : (fun n : ℕ ↦ (1 - p) * ((n : ℝ) * (1 - p) ^ (n - 1))) =
        fun n : ℕ ↦ (n : ℝ) * (1 - p) ^ n := by
      ext n
      rcases n with _ | k
      · simp
      · rw [Nat.add_sub_cancel, pow_succ']
        ring
    rw [hfn] at h
    simpa [div_eq_mul_inv] using h
  have hsum2 : HasSum (fun n : ℕ ↦ (n : ℝ) * (1 - γ) ^ (n - 1)) (1 / γ ^ 2) :=
    hasSum_nat_mul_one_sub_pow hq0 hq1
  have hsum3 : HasSum (fun n : ℕ ↦ (n : ℝ) * ((1 - γ) / (1 - p)) ^ (n - 1))
      ((1 - p) ^ 2 / (γ - p) ^ 2) := by
    have h := hasSum_nat_mul_one_sub_pow hr0 hr1
    have h1r : 1 - (γ - p) / (1 - p) = (1 - γ) / (1 - p) := by
      field_simp [hp1.ne]
      ring
    have hval : 1 / ((γ - p) / (1 - p)) ^ 2 = (1 - p) ^ 2 / (γ - p) ^ 2 := by
      rw [div_pow, one_div_div]
    rwa [h1r, hval] at h
  have hsum4 : HasSum (fun n : ℕ ↦ (n : ℝ) * ((n - 1 : ℕ) : ℝ) * (1 - γ) ^ (n - 1))
      (2 * (1 - γ) / γ ^ 3) :=
    hasSum_nat_mul_pred_mul_one_sub_pow hq0 hq1
  have hs1 := hsum1.mul_left (p * γ / (γ - p))
  have hs2 := hsum2.mul_left (p ^ 2 * (1 - γ) / (γ - p) + γ)
  have hs3 := hsum3.mul_left ((γ - p) / (1 - p))
  have hs4 := hsum4.mul_left (p * γ)
  have htot := ((hs1.sub hs2).add hs3).sub hs4
  have hfn : (fun n : ℕ ↦
      p * γ / (γ - p) * ((n : ℝ) * (1 - p) ^ n) -
        (p ^ 2 * (1 - γ) / (γ - p) + γ) * ((n : ℝ) * (1 - γ) ^ (n - 1)) +
        (γ - p) / (1 - p) * ((n : ℝ) * ((1 - γ) / (1 - p)) ^ (n - 1)) -
        p * γ * ((n : ℝ) * ((n - 1 : ℕ) : ℝ) * (1 - γ) ^ (n - 1))) =
      fun n : ℕ ↦ (n : ℝ) * aoiInfMarginal p γ n := by
    ext n
    rcases eq_or_ne n 0 with rfl | hn0
    · simp
    · rw [aoiInfMarginal_of_one_le p γ (Nat.pos_of_ne_zero hn0)]
      ring
  have hval : p * γ / (γ - p) * ((1 - p) / p ^ 2) -
      (p ^ 2 * (1 - γ) / (γ - p) + γ) * (1 / γ ^ 2) +
      (γ - p) / (1 - p) * ((1 - p) ^ 2 / (γ - p) ^ 2) -
      p * γ * (2 * (1 - γ) / γ ^ 3) = aoiInfMean p γ := by
    rw [aoiInfMean_def]
    field_simp [hp0.ne', hp1.ne, hq0.ne', hgp]
    ring
  rwa [hfn, hval] at htot

/-- Closed-form `tsum` average AoI in `(p, γ)` for `0 < p < γ < 1`. -/
theorem tsum_nat_mul_aoiInfMarginal {p γ : ℝ} (hp0 : 0 < p) (hpg : p < γ) (hq1 : γ < 1) :
    (∑' n : ℕ, (n : ℝ) * aoiInfMarginal p γ n) = aoiInfMean p γ :=
  (hasSum_nat_mul_aoiInfMarginal hp0 hpg hq1).tsum_eq

/-- Closed-form `tsum` average AoI in `(γ, ρ_d)` for `0 < p < γ < 1`. -/
theorem tsum_nat_mul_aoiInfMarginal_eq_byLoad {p γ : ℝ}
    (hp0 : 0 < p) (hpg : p < γ) (hq1 : γ < 1) :
    (∑' n : ℕ, (n : ℝ) * aoiInfMarginal p γ n) =
      aoiInfMeanByLoad γ (aoiInfTrafficIntensity p γ) := by
  rw [tsum_nat_mul_aoiInfMarginal hp0 hpg hq1,
    aoiInfMean_eq_aoiInfMeanByLoad hp0.ne' (by linarith) (by linarith : γ ≠ p)]

/-- Integrability of `x ↦ (x.aoi : ℝ)` under the stationary measure `aoiInfStationaryMeasure`. -/
theorem integrable_aoi_aoiInfStationaryMeasure {p γ : ℝ}
    (hp0 : 0 < p) (hpg : p < γ) (hq1 : γ < 1) :
    Integrable (fun x : AoIState ↦ (x.aoi : ℝ)) (aoiInfStationaryMeasure hp0 hpg hq1) := by
  set μ := aoiInfStationaryMeasure hp0 hpg hq1
  have hmean := hasSum_nat_mul_aoiInfMarginal hp0 hpg hq1
  have hsumm_x : Summable (fun x : AoIState ↦ aoiInfStationary p γ x * (x.aoi : ℝ)) := by
    refine summable_of_sum_le (c := aoiInfMean p γ)
      (fun x ↦ mul_nonneg (aoiInfStationary_nonneg hp0 hpg hq1 x) (Nat.cast_nonneg x.aoi))
      fun s ↦ ?_
    let N : ℕ := s.sup AoIState.aoi + 1
    let S : Finset ((n : ℕ) × Fin n) :=
      (Finset.range N).sigma fun n ↦ (Finset.univ : Finset (Fin n))
    let fS : ((n : ℕ) × Fin n) → AoIState := fun q ↦ ⟨q.1, q.2.1, q.2.2⟩
    have hsub : s ⊆ S.image fS := by
      intro x hx
      refine Finset.mem_image.mpr ⟨⟨x.aoi, ⟨x.serviceAge, x.serviceAge_lt_aoi⟩⟩,
        Finset.mem_sigma.mpr
          ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := AoIState.aoi) hx)),
           Finset.mem_univ _⟩, by cases x; rfl⟩
    have hinj : ∀ a ∈ S, ∀ b ∈ S, fS a = fS b → a = b := by
      rintro ⟨n1, ⟨m1, hm1⟩⟩ _ ⟨n2, ⟨m2, hm2⟩⟩ _ h
      have ha := congrArg AoIState.aoi h
      have hs := congrArg AoIState.serviceAge h
      dsimp only [fS] at ha hs
      subst ha
      congr 1
      ext
      exact hs
    have hle1 : (∑ x ∈ s, aoiInfStationary p γ x * (x.aoi : ℝ)) ≤
        ∑ q ∈ S, aoiInfStationary p γ (fS q) * (q.1 : ℝ) := by
      calc
        (∑ x ∈ s, aoiInfStationary p γ x * (x.aoi : ℝ))
            ≤ ∑ x ∈ S.image fS, aoiInfStationary p γ x * (x.aoi : ℝ) :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub fun x _ _ ↦
                mul_nonneg (aoiInfStationary_nonneg hp0 hpg hq1 x) (Nat.cast_nonneg x.aoi)
        _ = ∑ q ∈ S, aoiInfStationary p γ (fS q) * (q.1 : ℝ) :=
              Finset.sum_image hinj
    have hle2 : (∑ q ∈ S, aoiInfStationary p γ (fS q) * (q.1 : ℝ)) ≤
        ∑ n ∈ Finset.range N, (n : ℝ) * aoiInfMarginal p γ n := by
      dsimp only [S, fS]
      rw [Finset.sum_sigma]
      refine Finset.sum_le_sum fun n _ ↦ ?_
      dsimp only
      rw [← Finset.sum_mul (Finset.univ : Finset (Fin n))
        (fun s : Fin n ↦ aoiInfStationary p γ ⟨n, s.1, s.2⟩) (n : ℝ)]
      rcases eq_or_ne n 0 with rfl | hn0
      · simp
      · rw [sum_fin_aoiInfStationary_eq_aoiInfMarginal hp0.ne' (by linarith) hq1.ne
          (by linarith : γ ≠ p) (Nat.pos_of_ne_zero hn0), mul_comm]
    exact (hle1.trans hle2).trans (sum_le_hasSum (Finset.range N) (fun n _ ↦
      mul_nonneg (Nat.cast_nonneg n) (aoiInfMarginal_nonneg hp0 hpg hq1 n)) hmean)
  have hint_dirac : Integrable (fun x : AoIState ↦ (x.aoi : ℝ))
      (Measure.sum fun x : AoIState ↦ μ {x} • Measure.dirac x) := by
    refine integrable_sum_dirac (fun x ↦ measure_ne_top μ {x}) ?_
    have heq : (fun x : AoIState ↦ (μ {x}).toReal * ‖(x.aoi : ℝ)‖) =
        fun x : AoIState ↦ aoiInfStationary p γ x * (x.aoi : ℝ) := by
      ext x
      rw [← measureReal_def, aoiInfStationaryMeasure_real_singleton,
        Real.norm_of_nonneg (Nat.cast_nonneg x.aoi)]
    rwa [heq]
  rwa [Measure.sum_smul_dirac μ] at hint_dirac

/-- Bochner expectation of AoI under `aoiInfStationaryMeasure`:
`∫ x : AoIState, (x.aoi : ℝ) ∂μ = aoiInfMean p γ`. -/
theorem integral_aoi_aoiInfStationaryMeasure {p γ : ℝ}
    (hp0 : 0 < p) (hpg : p < γ) (hq1 : γ < 1) :
    ∫ x : AoIState, (x.aoi : ℝ) ∂(aoiInfStationaryMeasure hp0 hpg hq1) = aoiInfMean p γ := by
  have hint := integrable_aoi_aoiInfStationaryMeasure hp0 hpg hq1
  rw [← integral_map (measurable_of_countable AoIState.aoi).aemeasurable
    (measurable_of_countable (Nat.cast : ℕ → ℝ)).aestronglyMeasurable,
    map_aoi_aoiInfStationaryMeasure]
  have hint_marg : Integrable (fun n : ℕ ↦ (n : ℝ)) (aoiInfMarginalMeasure hp0 hpg hq1) := by
    rw [← map_aoi_aoiInfStationaryMeasure]
    have hm_cast : AEMeasurable (Nat.cast : ℕ → ℝ)
        ((aoiInfStationaryMeasure hp0 hpg hq1).map AoIState.aoi) :=
      (measurable_of_countable (Nat.cast : ℕ → ℝ)).aemeasurable
    exact (integrable_map_measure hm_cast.aestronglyMeasurable
      (measurable_of_countable AoIState.aoi).aemeasurable).mpr hint
  rw [integral_countable hint_marg]
  have hfn : (fun n : ℕ ↦ (aoiInfMarginalMeasure hp0 hpg hq1).real {n} • (n : ℝ)) =
      fun n : ℕ ↦ (n : ℝ) * aoiInfMarginal p γ n := by
    ext n
    rw [aoiInfMarginalMeasure_real_singleton, smul_eq_mul, mul_comm]
  rw [hfn, tsum_nat_mul_aoiInfMarginal hp0 hpg hq1]

/-- Bochner expectation of AoI expressed in terms of the discrete traffic intensity `ρ_d = p / γ`
for `0 < p < γ < 1`. -/
theorem integral_aoi_aoiInfStationaryMeasure_eq_byLoad {p γ : ℝ}
    (hp0 : 0 < p) (hpg : p < γ) (hq1 : γ < 1) :
    ∫ x : AoIState, (x.aoi : ℝ) ∂(aoiInfStationaryMeasure hp0 hpg hq1) =
      aoiInfMeanByLoad γ (aoiInfTrafficIntensity p γ) := by
  rw [integral_aoi_aoiInfStationaryMeasure hp0 hpg hq1,
    aoiInfMean_eq_aoiInfMeanByLoad hp0.ne' (by linarith) (by linarith : γ ≠ p)]

/-- Bochner expectation of the marginal AoI measure `aoiInfMarginalMeasure` equals
`aoiInfMean p γ`. -/
theorem integral_aoiInfMarginalMeasure {p γ : ℝ} (hp0 : 0 < p) (hpg : p < γ) (hq1 : γ < 1) :
    ∫ n : ℕ, (n : ℝ) ∂(aoiInfMarginalMeasure hp0 hpg hq1) = aoiInfMean p γ := by
  rw [← map_aoi_aoiInfStationaryMeasure hp0 hpg hq1,
    integral_map (measurable_of_countable AoIState.aoi).aemeasurable
      (measurable_of_countable (Nat.cast : ℕ → ℝ)).aestronglyMeasurable]
  exact integral_aoi_aoiInfStationaryMeasure hp0 hpg hq1

/-- Ergodic time-average convergence to `aoiInfMean p γ`: for `0 < p < γ < 1` and any positive
sample-path AoI sequence `a : ℕ → ℕ` whose empirical frequencies `aoiEmpiricalFreq a T i` converge
pointwise to `aoiInfMarginal p γ i` with uniformly vanishing empirical tail, the finite-horizon
time-average AoI converges to `aoiInfMean p γ`. -/
theorem tendsto_timeAvgAoI_aoiInfMean {p γ : ℝ} (hp0 : 0 < p) (hpg : p < γ) (hq1 : γ < 1)
    (a : ℕ → ℕ) (ha : ∀ k, 1 ≤ a k)
    (hfreq : ∀ i : ℕ,
      Tendsto (fun T : ℕ ↦ aoiEmpiricalFreq a T i) atTop (nhds (aoiInfMarginal p γ i)))
    (htail : ∀ ε > 0, ∃ N : ℕ, ∃ T₀ : ℕ, ∀ T ≥ T₀,
      |∑' i : ℕ, if N < i then (i : ℝ) * aoiEmpiricalFreq a T i else 0| < ε) :
    Tendsto (fun T : ℕ ↦ (∑ k ∈ Finset.Icc 1 T, (a k : ℝ)) / T) atTop
      (nhds (aoiInfMean p γ)) := by
  rw [← tsum_nat_mul_aoiInfMarginal hp0 hpg hq1]
  exact tendsto_timeAvgAoI_of_uniform_tail a (aoiInfMarginal p γ) ha
    (hasSum_nat_mul_aoiInfMarginal hp0 hpg hq1).summable hfreq htail

end AverageAoI

end Papers.arxiv_2204_11532
