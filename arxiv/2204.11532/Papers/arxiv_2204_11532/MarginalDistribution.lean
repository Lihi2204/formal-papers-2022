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

public import Papers.arxiv_2204_11532.StationaryDistribution

/-!
# Marginal Stationary Distribution of the $Ber/Geo/1/\infty$ Age Process

Exact marginal stationary distribution $\Pr\{\Delta_{Ber/Geo/1/\infty} = n\}$ ($n \ge 1$) of the
discrete Age of Information obtained by summing the joint stationary probabilities $\pi_{(n,m)}$
over $0 \le m \le n - 1$, strict positivity, unit total mass, canonical `PMF ℕ` and pushforward
`Measure ℕ` realizations, and time-slot stationarity along `aoiInfPathLaw`.

## Main declarations

- `Papers.arxiv_2204_11532.aoiInfTrafficIntensity`,
  `Papers.arxiv_2204_11532.aoiInfMarginal`: discrete traffic intensity $\rho_d = p / \gamma$ and
  closed-form marginal stationary distribution $\Pr\{\Delta_{Ber/Geo/1/\infty} = n\}$.
- `Papers.arxiv_2204_11532.aoiInfMarginal_one_eq_empty_one`,
  `Papers.arxiv_2204_11532.sum_fin_aoiInfStationary_eq_aoiInfMarginal`,
  `Papers.arxiv_2204_11532.aoiInfMarginal_pos`,
  `Papers.arxiv_2204_11532.hasSum_aoiInfMarginal`,
  `Papers.arxiv_2204_11532.tsum_aoiInfMarginal`: boundary consistency at $n = 1$, slice-summation
  derivation, strict positivity, and unit total mass.
- `Papers.arxiv_2204_11532.aoiInfMarginalPMF`,
  `Papers.arxiv_2204_11532.aoiInfMarginalMeasure`,
  `Papers.arxiv_2204_11532.map_aoi_aoiInfStationaryPMF`,
  `Papers.arxiv_2204_11532.map_aoi_aoiInfStationaryMeasure`,
  `Papers.arxiv_2204_11532.map_eval_aoiInfPathLaw_stationary`,
  `Papers.arxiv_2204_11532.map_aoi_eval_aoiInfPathLaw_stationary`: canonical marginal `PMF ℕ` and
  `Measure ℕ`, pushforward identities, and time-slot stationarity along `aoiInfPathLaw`.

## Source correspondence

References below correspond to `bare_conf.tex` (`arXiv:2204.11532v1`):

- Theorem 2 marginal distribution (Eqs. (28), (31)):
  `Papers.arxiv_2204_11532.aoiInfTrafficIntensity`,
  `Papers.arxiv_2204_11532.aoiInfMarginal`,
  `Papers.arxiv_2204_11532.aoiInfMarginal_one_eq_empty_one`,
  `Papers.arxiv_2204_11532.sum_fin_aoiInfStationary_eq_aoiInfMarginal`,
  `Papers.arxiv_2204_11532.map_aoi_aoiInfStationaryPMF`,
  `Papers.arxiv_2204_11532.map_aoi_aoiInfStationaryMeasure`,
  `Papers.arxiv_2204_11532.map_aoi_eval_aoiInfPathLaw_stationary`.
-/

@[expose] public section

namespace Papers.arxiv_2204_11532

open Filter Finset MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal Topology unitInterval

/-- Discrete traffic intensity `ρ_d = p / γ`. -/
noncomputable def aoiInfTrafficIntensity (p γ : ℝ) : ℝ :=
  p / γ

/-- Definitional equation for `aoiInfTrafficIntensity`. -/
lemma aoiInfTrafficIntensity_def (p γ : ℝ) :
    aoiInfTrafficIntensity p γ = p / γ := rfl

/-- Closed-form marginal stationary weight `Pr{Δ_{Ber/Geo/1/∞} = n}` (`0` at `n = 0`). -/
noncomputable def aoiInfMarginal (p γ : ℝ) (n : ℕ) : ℝ :=
  if n = 0 then 0
  else
    p * γ / (γ - p) * (1 - p) ^ n -
      (p ^ 2 * (1 - γ) / (γ - p) + γ) * (1 - γ) ^ (n - 1) +
      (γ - p) / (1 - p) * ((1 - γ) / (1 - p)) ^ (n - 1) -
      p * γ * ((n - 1 : ℕ) : ℝ) * (1 - γ) ^ (n - 1)

/-- Definitional equation for `aoiInfMarginal`. -/
lemma aoiInfMarginal_def (p γ : ℝ) (n : ℕ) :
    aoiInfMarginal p γ n =
      if n = 0 then 0
      else
        p * γ / (γ - p) * (1 - p) ^ n -
          (p ^ 2 * (1 - γ) / (γ - p) + γ) * (1 - γ) ^ (n - 1) +
          (γ - p) / (1 - p) * ((1 - γ) / (1 - p)) ^ (n - 1) -
          p * γ * ((n - 1 : ℕ) : ℝ) * (1 - γ) ^ (n - 1) := rfl

/-- At `n = 0`, `aoiInfMarginal p γ 0 = 0`. -/
@[simp]
lemma aoiInfMarginal_zero (p γ : ℝ) :
    aoiInfMarginal p γ 0 = 0 := by
  simp [aoiInfMarginal_def]

/-- Closed-form evaluation of `aoiInfMarginal p γ n` for `n ≥ 1`. -/
@[simp, grind =]
lemma aoiInfMarginal_of_one_le (p γ : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    aoiInfMarginal p γ n =
      p * γ / (γ - p) * (1 - p) ^ n -
        (p ^ 2 * (1 - γ) / (γ - p) + γ) * (1 - γ) ^ (n - 1) +
        (γ - p) / (1 - p) * ((1 - γ) / (1 - p)) ^ (n - 1) -
        p * γ * ((n - 1 : ℕ) : ℝ) * (1 - γ) ^ (n - 1) := by
  rw [aoiInfMarginal_def]
  simp [show n ≠ 0 by omega]

/-- Consistency check at `n = 1`: `Pr{Δ_{Ber/Geo/1/∞} = 1} = π(1, 0)`. -/
theorem aoiInfMarginal_one_eq_empty_one {p γ : ℝ} (hp1 : p ≠ 1) (hgp : γ ≠ p) :
    aoiInfMarginal p γ 1 = aoiInfStationary p γ ⟨1, 0, by omega⟩ := by
  rw [aoiInfMarginal_of_one_le p γ le_rfl, aoiInfStationary_empty p γ 1 le_rfl]
  simp only [Nat.sub_self, pow_zero, pow_one, CharP.cast_eq_zero, mul_zero, sub_zero, mul_one]
  have h1p : 1 - p ≠ 0 := sub_ne_zero.mpr hp1.symm
  have hgp' : γ - p ≠ 0 := sub_ne_zero.mpr hgp
  field_simp [h1p, hgp']
  ring

private lemma sum_fin_pow_succ (r : ℝ) (hr : r ≠ 1) (N : ℕ) :
    (∑ m : Fin N, r ^ (m.1 + 1)) = (r - r ^ (N + 1)) / (1 - r) := by
  have h1 : (∑ m : Fin N, r ^ (m.1 + 1)) = r * ∑ m ∈ Finset.range N, r ^ m := by
    simp_rw [pow_succ', ← Finset.mul_sum]
    rw [Fin.sum_univ_eq_sum_range]
  have hgeom : (1 - r) * ∑ m ∈ Finset.range N, r ^ m = 1 - r ^ N := mul_neg_geom_sum r N
  have h1r : 1 - r ≠ 0 := sub_ne_zero.mpr hr.symm
  rw [h1, eq_div_iff h1r]
  linear_combination r * hgeom

private lemma sum_fin_busy_aoiInfStationary {p γ : ℝ} (hp0 : p ≠ 0) (hp1 : p ≠ 1) (hq1 : γ ≠ 1)
    (hgp : γ ≠ p) (k : ℕ) :
    (∑ m : Fin (k + 1), aoiInfStationary p γ ⟨k + 2, m.1 + 1, by omega⟩) =
      p ^ 2 * (1 - γ) / (γ - p) * ((1 - p) ^ (k + 1) - (1 - γ) ^ (k + 1)) -
        p * γ * ((k + 1 : ℕ) : ℝ) * (1 - γ) ^ (k + 1) -
        (γ - p) / (1 - p) * ((1 - γ) ^ (k + 1) - ((1 - γ) / (1 - p)) ^ (k + 1)) := by
  have h1p : 1 - p ≠ 0 := sub_ne_zero.mpr hp1.symm
  have hgp' : γ - p ≠ 0 := sub_ne_zero.mpr hgp
  have hterm : ∀ m : Fin (k + 1),
      aoiInfStationary p γ ⟨k + 2, m.1 + 1, by omega⟩ =
        p ^ 2 * (1 - p) ^ (k + 1) * ((1 - γ) / (1 - p)) ^ (m.1 + 1) -
          p * γ * (1 - γ) ^ (k + 1) +
          p * (γ - p) / (1 - p) * (1 - γ) ^ (k + 1) * (1 / (1 - p)) ^ (m.1 + 1) := by
    intro m
    rw [aoiInfStationary_busy_simplified hp1 hq1 (by omega) (by omega)]
    have hexp1 : k + 2 - (m.1 + 1) - 1 = k - m.1 := by omega
    have hexp2 : k + 2 - 1 = k + 1 := by omega
    have hpow_p : (1 - p) ^ (k + 1) = (1 - p) ^ (k - m.1) * (1 - p) ^ (m.1 + 1) := by
      rw [← pow_add, show (k - m.1) + (m.1 + 1) = k + 1 by omega]
    have hpow_m : (1 - p) ^ (m.1 + 1 + 1) = (1 - p) * (1 - p) ^ (m.1 + 1) := by
      rw [pow_succ']
    rw [hexp1, hexp2, div_pow, one_div, inv_pow, hpow_p, hpow_m]
    field_simp [h1p]
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hr1_ne : (1 - γ) / (1 - p) ≠ 1 := by
    intro h
    rw [div_eq_one_iff_eq h1p] at h
    exact hgp (by linarith)
  have hr2_ne : 1 / (1 - p) ≠ 1 := by
    intro h
    rw [div_eq_one_iff_eq h1p] at h
    exact hp0 (by linarith)
  rw [sum_fin_pow_succ _ hr1_ne (k + 1), sum_fin_pow_succ _ hr2_ne (k + 1)]
  have h1_r1 : 1 - (1 - γ) / (1 - p) = (γ - p) / (1 - p) := by
    field_simp [h1p]
    ring
  have h1_r2 : 1 - 1 / (1 - p) = -p / (1 - p) := by
    field_simp [h1p]
    ring
  rw [h1_r1, h1_r2, pow_succ ((1 - γ) / (1 - p)) (k + 1), pow_succ (1 / (1 - p)) (k + 1),
    div_pow, div_pow, one_pow]
  field_simp [hp0, h1p, hgp']
  ring

/-- Slice summation identity: for any `n ≥ 1`, summing `aoiInfStationary p γ` over all service ages
`0 ≤ m < n` yields `aoiInfMarginal p γ n` whenever `p ≠ 0, 1`, `γ ≠ 1`, and `γ ≠ p`. -/
theorem sum_fin_aoiInfStationary_eq_aoiInfMarginal {p γ : ℝ} (hp0 : p ≠ 0) (hp1 : p ≠ 1)
    (hq1 : γ ≠ 1) (hgp : γ ≠ p) {n : ℕ} (hn : 1 ≤ n) :
    (∑ m : Fin n, aoiInfStationary p γ ⟨n, m.1, m.2⟩) = aoiInfMarginal p γ n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rcases eq_or_ne k 0 with rfl | hk0
  · simp only [zero_add]
    rw [Fin.sum_univ_one]
    exact (aoiInfMarginal_one_eq_empty_one hp1 hgp).symm
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.pos_of_ne_zero hk0)
    have hst : j + 1 + 1 = j + 2 := by omega
    rw [hst, Fin.sum_univ_succ]
    simp only [Fin.val_zero, Fin.val_succ]
    rw [aoiInfStationary_empty p γ (j + 2) (by omega),
      sum_fin_busy_aoiInfStationary hp0 hp1 hq1 hgp j,
      aoiInfMarginal_of_one_le p γ (by omega)]
    have hexp : j + 2 - 1 = j + 1 := by omega
    rw [hexp, pow_succ (1 - p) (j + 1), pow_succ (1 - γ) (j + 1)]
    have h1p : 1 - p ≠ 0 := sub_ne_zero.mpr hp1.symm
    have hgp' : γ - p ≠ 0 := sub_ne_zero.mpr hgp
    field_simp [h1p, hgp']
    ring

/-- Strict positivity of `aoiInfMarginal p γ n` for all `n ≥ 1` when `0 < p < γ < 1`. -/
theorem aoiInfMarginal_pos {p γ : ℝ} (hp0 : 0 < p) (hpg : p < γ) (hq1 : γ < 1)
    {n : ℕ} (hn : 1 ≤ n) :
    0 < aoiInfMarginal p γ n := by
  have hp1 : p < 1 := by linarith
  have hgp : γ ≠ p := hpg.ne'
  rw [← sum_fin_aoiInfStationary_eq_aoiInfMarginal hp0.ne' hp1.ne hq1.ne hgp hn]
  have hne : (Finset.univ : Finset (Fin n)).Nonempty :=
    ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  exact Finset.sum_pos (fun m _ ↦ aoiInfStationary_pos hp0 hpg hq1 ⟨n, m.1, m.2⟩) hne

/-- Nonnegativity of `aoiInfMarginal p γ n` for all `n : ℕ` when `0 < p < γ < 1`. -/
theorem aoiInfMarginal_nonneg {p γ : ℝ} (hp0 : 0 < p) (hpg : p < γ) (hq1 : γ < 1)
    (n : ℕ) :
    0 ≤ aoiInfMarginal p γ n := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  · exact (aoiInfMarginal_pos hp0 hpg hq1 (Nat.pos_of_ne_zero hn0)).le

private def aoiFiberEquiv (n : ℕ) : Fin n ≃ { x : AoIState // x.aoi = n } where
  toFun m := ⟨⟨n, m.1, m.2⟩, rfl⟩
  invFun x := ⟨x.1.serviceAge, by have h1 := x.1.serviceAge_lt_aoi; have h2 := x.2; omega⟩
  left_inv m := by ext; rfl
  right_inv x := by
    rcases x with ⟨⟨xa, xm, hxm⟩, rfl⟩
    rfl

/-- Pushforward of `aoiInfStationaryPMF` along `AoIState.aoi` evaluates at `n` to
`ENNReal.ofReal (aoiInfMarginal p γ n)`. -/
theorem map_aoi_aoiInfStationaryPMF_apply {p γ : ℝ}
    (hp0 : 0 < p) (hpg : p < γ) (hq1 : γ < 1) (n : ℕ) :
    ((aoiInfStationaryPMF hp0 hpg hq1).map AoIState.aoi) n =
      ENNReal.ofReal (aoiInfMarginal p γ n) := by
  have hp1 : p < 1 := by linarith
  have hgp : γ ≠ p := hpg.ne'
  rw [PMF.map_apply]
  rcases eq_or_ne n 0 with rfl | hn0
  · simp only [aoiInfMarginal_zero, ENNReal.ofReal_zero]
    rw [tsum_eq_zero_iff]
    intro x
    have hx1 : 1 ≤ x.aoi := x.one_le_aoi
    simp [show 0 ≠ x.aoi by omega]
  · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn0
    have hsupp : Function.support
        (fun x : AoIState ↦ if n = x.aoi then (aoiInfStationaryPMF hp0 hpg hq1) x else 0) ⊆
        Set.range (fun y : { x : AoIState // x.aoi = n } ↦ y.1) := by
      intro x hx
      rw [Function.mem_support, ne_eq, ite_eq_right_iff] at hx
      push Not at hx
      exact ⟨⟨x, hx.1.symm⟩, rfl⟩
    have htsum : (∑' x : AoIState, if n = x.aoi then (aoiInfStationaryPMF hp0 hpg hq1) x else 0) =
        ∑' y : { x : AoIState // x.aoi = n }, (aoiInfStationaryPMF hp0 hpg hq1) y.1 := by
      rw [← Subtype.coe_injective.tsum_eq hsupp]
      refine tsum_congr fun y ↦ ?_
      simp [y.2]
    have hdec : (∑' a : AoIState,
          @ite ℝ≥0∞ (n = a.aoi) (Classical.propDecidable (n = a.aoi))
            ((aoiInfStationaryPMF hp0 hpg hq1) a) 0) =
        ∑' x : AoIState, if n = x.aoi then (aoiInfStationaryPMF hp0 hpg hq1) x else 0 := by
      refine tsum_congr fun x ↦ ?_
      split_ifs <;> rfl
    rw [hdec, htsum, ← (aoiFiberEquiv n).tsum_eq, tsum_fintype]
    have hcongr : (∑ m : Fin n, (aoiInfStationaryPMF hp0 hpg hq1) (aoiFiberEquiv n m).1) =
        ∑ m : Fin n, ENNReal.ofReal (aoiInfStationary p γ ⟨n, m.1, m.2⟩) := by
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [aoiInfStationaryPMF_apply]
      rfl
    rw [hcongr, ← ENNReal.ofReal_sum_of_nonneg (fun m _ ↦ aoiInfStationary_nonneg hp0 hpg hq1 _),
      sum_fin_aoiInfStationary_eq_aoiInfMarginal hp0.ne' hp1.ne hq1.ne hgp hn1]

/-- Total probability mass of `aoiInfMarginal` over `ℕ` equals `1` (`HasSum`). -/
theorem hasSum_aoiInfMarginal {p γ : ℝ} (hp0 : 0 < p) (hpg : p < γ) (hq1 : γ < 1) :
    HasSum (aoiInfMarginal p γ) 1 := by
  have hpmf : (∑' n : ℕ, ENNReal.ofReal (aoiInfMarginal p γ n)) = 1 := by
    have h := PMF.tsum_coe ((aoiInfStationaryPMF hp0 hpg hq1).map AoIState.aoi)
    simpa [map_aoi_aoiInfStationaryPMF_apply hp0 hpg hq1] using h
  have hne_top : (∑' n : ℕ, ENNReal.ofReal (aoiInfMarginal p γ n)) ≠ ⊤ := by
    rw [hpmf]
    exact ENNReal.one_ne_top
  have h := ENNReal.hasSum_toReal (f := fun n : ℕ ↦ ENNReal.ofReal (aoiInfMarginal p γ n)) hne_top
  have hfn : (fun n : ℕ ↦ (ENNReal.ofReal (aoiInfMarginal p γ n)).toReal) = aoiInfMarginal p γ := by
    ext n
    exact ENNReal.toReal_ofReal (aoiInfMarginal_nonneg hp0 hpg hq1 n)
  have htsum : (∑' n : ℕ, aoiInfMarginal p γ n) = 1 := by
    rw [← hfn, ← ENNReal.tsum_toReal_eq (fun _ ↦ ENNReal.ofReal_ne_top), hpmf, ENNReal.toReal_one]
  rwa [hfn, htsum] at h

/-- Total probability mass of `aoiInfMarginal` over `ℕ` equals `1` (`tsum`). -/
theorem tsum_aoiInfMarginal {p γ : ℝ} (hp0 : 0 < p) (hpg : p < γ) (hq1 : γ < 1) :
    (∑' n : ℕ, aoiInfMarginal p γ n) = 1 :=
  (hasSum_aoiInfMarginal hp0 hpg hq1).tsum_eq

/-- Canonical marginal `PMF ℕ` of the stationary Age of Information $\Delta_{Ber/Geo/1/\infty}$. -/
noncomputable def aoiInfMarginalPMF {p γ : ℝ} (hp0 : 0 < p) (hpg : p < γ) (hq1 : γ < 1) :
    PMF ℕ :=
  ⟨fun n ↦ ENNReal.ofReal (aoiInfMarginal p γ n),
    CompleteLattice.summable.hasSum_iff.mpr (by
      rw [← ENNReal.ofReal_tsum_of_nonneg (aoiInfMarginal_nonneg hp0 hpg hq1)
        (hasSum_aoiInfMarginal hp0 hpg hq1).summable,
        tsum_aoiInfMarginal hp0 hpg hq1, ENNReal.ofReal_one])⟩

/-- Underlying function of `aoiInfMarginalPMF`. -/
lemma aoiInfMarginalPMF_def {p γ : ℝ} (hp0 : 0 < p) (hpg : p < γ) (hq1 : γ < 1) :
    (aoiInfMarginalPMF hp0 hpg hq1 : ℕ → ℝ≥0∞) =
      fun n ↦ ENNReal.ofReal (aoiInfMarginal p γ n) := rfl

/-- Pointwise evaluation of `aoiInfMarginalPMF`. -/
@[simp, grind =]
lemma aoiInfMarginalPMF_apply {p γ : ℝ} (hp0 : 0 < p) (hpg : p < γ) (hq1 : γ < 1) (n : ℕ) :
    aoiInfMarginalPMF hp0 hpg hq1 n = ENNReal.ofReal (aoiInfMarginal p γ n) := rfl

/-- Exact `PMF` pushforward identity: `(aoiInfStationaryPMF hp0 hpg hq1).map AoIState.aoi` equals
`aoiInfMarginalPMF hp0 hpg hq1`. -/
@[simp, grind =]
theorem map_aoi_aoiInfStationaryPMF {p γ : ℝ} (hp0 : 0 < p) (hpg : p < γ) (hq1 : γ < 1) :
    (aoiInfStationaryPMF hp0 hpg hq1).map AoIState.aoi = aoiInfMarginalPMF hp0 hpg hq1 := by
  ext n
  exact map_aoi_aoiInfStationaryPMF_apply hp0 hpg hq1 n

/-- Canonical marginal stationary probability `Measure ℕ` of $\Delta_{Ber/Geo/1/\infty}$. -/
noncomputable def aoiInfMarginalMeasure {p γ : ℝ} (hp0 : 0 < p) (hpg : p < γ) (hq1 : γ < 1) :
    Measure ℕ :=
  (aoiInfMarginalPMF hp0 hpg hq1).toMeasure

/-- Definitional equation for `aoiInfMarginalMeasure`. -/
lemma aoiInfMarginalMeasure_def {p γ : ℝ} (hp0 : 0 < p) (hpg : p < γ) (hq1 : γ < 1) :
    aoiInfMarginalMeasure hp0 hpg hq1 = (aoiInfMarginalPMF hp0 hpg hq1).toMeasure := rfl

/-- `aoiInfMarginalMeasure` is a probability measure on `ℕ`. -/
instance instIsProbabilityMeasureAoIInfMarginalMeasure {p γ : ℝ}
    (hp0 : 0 < p) (hpg : p < γ) (hq1 : γ < 1) :
    IsProbabilityMeasure (aoiInfMarginalMeasure hp0 hpg hq1) :=
  inferInstanceAs (IsProbabilityMeasure (PMF.toMeasure _))

/-- Singleton extended-real mass of `aoiInfMarginalMeasure`. -/
@[simp, grind =]
theorem aoiInfMarginalMeasure_apply_singleton {p γ : ℝ}
    (hp0 : 0 < p) (hpg : p < γ) (hq1 : γ < 1) (n : ℕ) :
    aoiInfMarginalMeasure hp0 hpg hq1 {n} = ENNReal.ofReal (aoiInfMarginal p γ n) := by
  rw [aoiInfMarginalMeasure_def, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton n),
    aoiInfMarginalPMF_apply]

/-- Singleton real mass of `aoiInfMarginalMeasure`. -/
@[simp, grind =]
theorem aoiInfMarginalMeasure_real_singleton {p γ : ℝ}
    (hp0 : 0 < p) (hpg : p < γ) (hq1 : γ < 1) (n : ℕ) :
    (aoiInfMarginalMeasure hp0 hpg hq1).real {n} = aoiInfMarginal p γ n := by
  rw [measureReal_def, aoiInfMarginalMeasure_apply_singleton,
    ENNReal.toReal_ofReal (aoiInfMarginal_nonneg hp0 hpg hq1 n)]

/-- Exact measure pushforward identity: `(aoiInfStationaryMeasure hp0 hpg hq1).map AoIState.aoi`
equals `aoiInfMarginalMeasure hp0 hpg hq1`. -/
theorem map_aoi_aoiInfStationaryMeasure {p γ : ℝ} (hp0 : 0 < p) (hpg : p < γ) (hq1 : γ < 1) :
    (aoiInfStationaryMeasure hp0 hpg hq1).map AoIState.aoi =
      aoiInfMarginalMeasure hp0 hpg hq1 := by
  rw [aoiInfStationaryMeasure_def, aoiInfMarginalMeasure_def,
    PMF.toMeasure_map AoIState.aoi (aoiInfStationaryPMF hp0 hpg hq1)
      (measurable_of_countable AoIState.aoi),
    map_aoi_aoiInfStationaryPMF]

/-- Time-slot stationarity of the two-dimensional age process `AoI^(∞)`: started from
`aoiInfStationaryMeasure hp0 hpg hq1`, the time-`k` marginal of `aoiInfPathLaw` equals
`aoiInfStationaryMeasure hp0 hpg hq1` for every `k : ℕ`. -/
theorem map_eval_aoiInfPathLaw_stationary {p γ : unitInterval}
    (hp0 : 0 < (p : ℝ)) (hpg : (p : ℝ) < (γ : ℝ)) (hq1 : (γ : ℝ) < 1) (k : ℕ) :
    (aoiInfPathLaw (aoiInfStationaryMeasure hp0 hpg hq1) p γ).map
        (fun x : ℕ → AoIState ↦ x k) =
      aoiInfStationaryMeasure hp0 hpg hq1 := by
  induction k with
  | zero =>
    rw [aoiInfPathLaw_def, markovChainLaw_map_eval_zero]
  | succ k ih =>
    rw [aoiInfPathLaw_def, markovChainLaw_map_eval_succ, ← aoiInfPathLaw_def, ih]
    exact (invariant_aoiInfKernel hp0 hpg hq1).def

/-- Time-slot stationarity of the scalar AoI coordinate along `aoiInfPathLaw`: started from
`aoiInfStationaryMeasure hp0 hpg hq1`, the time-`k` AoI `(x k).aoi` has distribution
`aoiInfMarginalMeasure hp0 hpg hq1` for every `k : ℕ`. -/
theorem map_aoi_eval_aoiInfPathLaw_stationary {p γ : unitInterval}
    (hp0 : 0 < (p : ℝ)) (hpg : (p : ℝ) < (γ : ℝ)) (hq1 : (γ : ℝ) < 1) (k : ℕ) :
    (aoiInfPathLaw (aoiInfStationaryMeasure hp0 hpg hq1) p γ).map
        (fun x : ℕ → AoIState ↦ (x k).aoi) =
      aoiInfMarginalMeasure hp0 hpg hq1 := by
  have hcomp : (fun x : ℕ → AoIState ↦ (x k).aoi) =
      AoIState.aoi ∘ (fun x : ℕ → AoIState ↦ x k) := rfl
  rw [hcomp, ← Measure.map_map (measurable_of_countable AoIState.aoi) (measurable_pi_apply k),
    map_eval_aoiInfPathLaw_stationary hp0 hpg hq1 k,
    map_aoi_aoiInfStationaryMeasure hp0 hpg hq1]

end Papers.arxiv_2204_11532
