module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Justin Salez, "Universality of cutoff for
   exclusion with reservoirs", arXiv:2201.03463 (v2), https://arxiv.org/abs/2201.03463, DOI:
   https://doi.org/10.1214/22-aop1600. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2201_03463.BoxSpectrum
public import Papers.arxiv_2201_03463.Cutoff

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Mixing Times, Five-Metric Cutoff, and Hypercube Asymptotics on Boxes

Formalizes the mixing-time bounds, five-metric cutoff theorems, and explicit `O(n²)` hypercube and
hybrid-grid asymptotics of Section 1.3 (Corollary 9 `\label{co:ex}`, `lines 362–385`) of Justin
Salez, *Universality of cutoff for exclusion with reservoirs* (`arXiv:2201.03463v2`,
`draft.tex`):

1. **Dimension-uniform two-sided mixing-time bounds and five-metric cutoff (`lines 362–379`)**:
   - `le_exclMixTime_hybridBoxNetwork` and `exclMixTime_hybridBoxNetwork_le`:
     `(log |V| - c d) / (2 λ) ≤ t_mix(ε) ≤ (log |V| + c) / (2 λ)` with `c = boxMixConst ε ρ`
     independent of `d` and side lengths `n_1, ..., n_d` (plus specializations to `openBoxNetwork`
     and `semiOpenBoxNetwork`).
   - `isPerronDelocalized_hybridBoxNetwork` and cutoff in total variation, relative entropy,
     Hilbert norm, separation distance, and supremum norm whenever `log |V_n| / d_n → +∞`, allowing
     both ambient dimension `d_n` and reservoir density `ρ_n` to vary with `n`.
2. **Uniform `O(n²)` mixing-time estimates on hypercubes and hybrid grids (`lines 370–383`)**:
   - `abs_exclMixTime_openBoxNetwork_const_sub_le`:
     `|t_mix(ε) - n² log n / (2 π²)| ≤ openHypercubeConst ε ρ * n²` uniformly for all `d ≥ 1`,
     `n ≥ 1`, plus varying-`(d_n, ρ_n)` sequence bound `eventually_abs_exclMixTime_openHypercube`.
   - `abs_exclMixTime_semiOpenBoxNetwork_const_sub_le`:
     `|t_mix(ε) - 2 n² log n / π²| ≤ semiOpenHypercubeConst ε ρ * n²` uniformly for all `d ≥ 1`,
     `n ≥ 1`, plus varying-`(d_n, ρ_n)` sequence bound
     `eventually_abs_exclMixTime_semiOpenHypercube`.
   - `abs_exclMixTime_threeSideGridNetwork_sub_le`:
     `|t_mix(ε) - 4 n² log n / (5 π²)| ≤ threeSideGridConst ε ρ * n²` on the `n × n` grid with open
     reservoirs on three of its four sides (`lines 380–383`).

## Main declarations

- `boxMixConst`, `le_exclMixTime_hybridBoxNetwork`, `exclMixTime_hybridBoxNetwork_le`,
  `le_exclMixTime_openBoxNetwork`, `exclMixTime_openBoxNetwork_le`,
  `le_exclMixTime_semiOpenBoxNetwork`, `exclMixTime_semiOpenBoxNetwork_le`.
- `tendsto_card_atTop_of_tendsto_log_div_dim`, `isPerronDelocalized_hybridBoxNetwork`,
  `hasContinuousCutoff_exclMaxTvDist_hybridBoxNetwork`,
  `hasUnboundedContinuousCutoff_exclMaxKlDiv_hybridBoxNetwork`,
  `hasUnboundedContinuousCutoff_exclMaxL2Div_hybridBoxNetwork`,
  `hasContinuousCutoff_exclMaxSepDist_hybridBoxNetwork`,
  `hasUnboundedContinuousCutoff_exclMaxLinfDiv_hybridBoxNetwork`.
- `openHypercubeConst`, `abs_exclMixTime_openBoxNetwork_const_sub_le`,
  `eventually_abs_exclMixTime_openHypercube`, `semiOpenHypercubeConst`,
  `abs_exclMixTime_semiOpenBoxNetwork_const_sub_le`,
  `eventually_abs_exclMixTime_semiOpenHypercube`, `threeSideGridNetwork`, `threeSideGridConst`,
  `abs_exclMixTime_threeSideGridNetwork_sub_le`.

## Source correspondence

- `draft.tex` (`arXiv:2201.03463v2`):
  - Section 1.3 (`lines 362–379`, Corollary 9 `\label{co:ex}`):
    `le_exclMixTime_hybridBoxNetwork`, `exclMixTime_hybridBoxNetwork_le`,
    `hasContinuousCutoff_exclMaxTvDist_hybridBoxNetwork`,
    `hasUnboundedContinuousCutoff_exclMaxKlDiv_hybridBoxNetwork`,
    `hasUnboundedContinuousCutoff_exclMaxL2Div_hybridBoxNetwork`,
    `hasContinuousCutoff_exclMaxSepDist_hybridBoxNetwork`,
    `hasUnboundedContinuousCutoff_exclMaxLinfDiv_hybridBoxNetwork`,
    `abs_exclMixTime_openBoxNetwork_const_sub_le`,
    `abs_exclMixTime_semiOpenBoxNetwork_const_sub_le`.
  - Section 1.3 (`lines 380–383`, hybrid `n × n` grid with 3 open boundary sides):
    `threeSideGridNetwork`, `abs_exclMixTime_threeSideGridNetwork_sub_le`.
-/

public section

namespace Papers.arxiv_2201_03463

noncomputable section

open scoped BigOperators Matrix NNReal ENNReal Topology
open Filter Finset ProbabilityTheory

/-! ### 1. Dimension-uniform mixing-time bounds and five-metric cutoff (`\label{co:ex}`) -/

section BoxCutoff

/-- Dimension-independent constant `c(ε, ρ) = max (exclUpperConst ε ρ) (log(π² / (1 - ε)))` for the
two-sided mixing-time inequality on boxes (`Corollary 9, line 364`). -/
def boxMixConst (ε ρ : ℝ) : ℝ :=
  max (exclUpperConst ε ρ) (Real.log (Real.pi ^ 2 / (1 - ε)))

/-- Definitional expansion of `boxMixConst`. -/
theorem boxMixConst_def (ε ρ : ℝ) :
    boxMixConst ε ρ = max (exclUpperConst ε ρ) (Real.log (Real.pi ^ 2 / (1 - ε))) := by rfl

/-- Nonnegativity `0 ≤ boxMixConst ε ρ`. -/
theorem boxMixConst_nonneg (ε ρ : ℝ) : 0 ≤ boxMixConst ε ρ :=
  (exclUpperConst_nonneg ε ρ).trans (le_max_left _ _)

/-- Monotonicity of `boxMixConst ε ρ` under a uniform lower bound `δ ≤ rhoStar ρ`. -/
theorem boxMixConst_le_of_le_rhoStar {ε ρ δ : ℝ} (hε0 : 0 < ε) (hδ : 0 < δ)
    (hrs : δ ≤ rhoStar ρ) :
    boxMixConst ε ρ ≤
      max (max 0 (-Real.log (δ * Real.log (1 + ε ^ 2))))
        (Real.log (Real.pi ^ 2 / (1 - ε))) := by
  rw [boxMixConst_def, exclUpperConst_def]
  have hlog1_pos : 0 < Real.log (1 + ε ^ 2) := Real.log_pos (by linarith [sq_pos_of_pos hε0])
  exact max_le_max
    (max_le_max le_rfl (neg_le_neg (Real.log_le_log (by positivity)
      (mul_le_mul_of_nonneg_right hrs hlog1_pos.le))))
    le_rfl

/-- **Lower mixing-time bound on `hybridBoxNetwork` (Corollary 9, `line 364`)**:
`(log |V| - boxMixConst ε ρ * d) / (2 λ) ≤ t_mix(ε)` for `0 < d`, `∀ k, 0 < dims k`, `0 ≤ ρ ≤ 1`,
and `0 < ε < 1`. -/
theorem le_exclMixTime_hybridBoxNetwork {d : ℕ} (hd : 0 < d) (openAxis : Fin d → Bool)
    {dims : Fin d → ℕ} (hdims : ∀ k, 0 < dims k) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    (Real.log (Fintype.card (∀ k : Fin d, Fin (dims k)) : ℝ) - boxMixConst ε ρ * (d : ℝ)) /
        (2 * (hybridBoxNetwork openAxis dims).spectralParam) ≤
      exclMixTime (hybridBoxNetwork openAxis dims) ρ ε := by
  have hconn := isConnected_hybridBoxNetwork openAxis hdims
  have hbdy := hasNonemptyBoundary_hybridBoxNetwork hd openAxis hdims
  have hlam : 0 < (hybridBoxNetwork openAxis dims).spectralParam :=
    (hybridBoxNetwork openAxis dims).spectralParam_pos hconn hbdy
  have hcard_pos : (0 : ℝ) < (Fintype.card (∀ k : Fin d, Fin (dims k)) : ℝ) := by
    have : Nonempty (∀ k : Fin d, Fin (dims k)) := hconn.nonempty
    exact Nat.cast_pos.mpr Fintype.card_pos
  have hbal := four_div_pi_sq_pow_mul_card_le_sq openAxis hdims
  have hlog_bal : Real.log ((4 / Real.pi ^ 2) ^ d *
        (Fintype.card (∀ k : Fin d, Fin (dims k)) : ℝ)) ≤
      Real.log (((hybridBoxNetwork openAxis dims).perronVec ⬝ᵥ
        (1 : (∀ k : Fin d, Fin (dims k)) → ℝ)) ^ 2) :=
    Real.log_le_log (by positivity) hbal
  have h4pi_pos : 0 < 4 / Real.pi ^ 2 := by positivity
  rw [Real.log_mul (pow_pos h4pi_pos d).ne' hcard_pos.ne', Real.log_pow,
    show 4 / Real.pi ^ 2 = (Real.pi ^ 2 / 4)⁻¹ by field_simp, Real.log_inv] at hlog_bal
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have h1e_pos : 0 < 1 - ε := sub_pos.mpr hε1
  have hlog4_pos : 0 < Real.log (4 / (1 - ε)) :=
    Real.log_pos (by rw [lt_div_iff₀ h1e_pos]; linarith)
  have hlog4_le : Real.log (4 / (1 - ε)) ≤ (d : ℝ) * Real.log (4 / (1 - ε)) := by
    nlinarith
  have hcomb : Real.log (Real.pi ^ 2 / 4) + Real.log (4 / (1 - ε)) =
      Real.log (Real.pi ^ 2 / (1 - ε)) := by
    rw [← Real.log_mul (by positivity) (by positivity)]
    congr 1; field_simp
  have hconst_le : Real.log (Real.pi ^ 2 / (1 - ε)) ≤ boxMixConst ε ρ :=
    le_max_right _ _
  have hnum : Real.log (Fintype.card (∀ k : Fin d, Fin (dims k)) : ℝ) -
        boxMixConst ε ρ * (d : ℝ) ≤
      Real.log (((hybridBoxNetwork openAxis dims).perronVec ⬝ᵥ
        (1 : (∀ k : Fin d, Fin (dims k)) → ℝ)) ^ 2) - Real.log (4 / (1 - ε)) := by
    have hd_nn : (0 : ℝ) ≤ (d : ℝ) := by positivity
    have hmul_c : (Real.log (Real.pi ^ 2 / 4) + Real.log (4 / (1 - ε))) * (d : ℝ) ≤
        boxMixConst ε ρ * (d : ℝ) := by
      rw [hcomb]; exact mul_le_mul_of_nonneg_right hconst_le hd_nn
    linarith
  exact (div_le_div_of_nonneg_right hnum (by positivity)).trans
    (le_exclMixTime hconn hbdy hρ0 hρ1 hε0 hε1)

/-- **Upper mixing-time bound on `hybridBoxNetwork` (Corollary 9, `line 364`)**:
`t_mix(ε) ≤ (log |V| + boxMixConst ε ρ) / (2 λ)` for `0 < d`, `∀ k, 0 < dims k`, `0 < ρ < 1`, and
`0 < ε`. -/
theorem exclMixTime_hybridBoxNetwork_le {d : ℕ} (hd : 0 < d) (openAxis : Fin d → Bool)
    {dims : Fin d → ℕ} (hdims : ∀ k, 0 < dims k) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    {ε : ℝ} (hε0 : 0 < ε) :
    exclMixTime (hybridBoxNetwork openAxis dims) ρ ε ≤
      (Real.log (Fintype.card (∀ k : Fin d, Fin (dims k)) : ℝ) + boxMixConst ε ρ) /
        (2 * (hybridBoxNetwork openAxis dims).spectralParam) := by
  have hconn := isConnected_hybridBoxNetwork openAxis hdims
  have hbdy := hasNonemptyBoundary_hybridBoxNetwork hd openAxis hdims
  have hlam : 0 < (hybridBoxNetwork openAxis dims).spectralParam :=
    (hybridBoxNetwork openAxis dims).spectralParam_pos hconn hbdy
  exact (exclMixTime_le hconn hbdy hρ0 hρ1 hε0).trans
    (div_le_div_of_nonneg_right (add_le_add_right (le_max_left _ _) _) (by positivity))

/-- Lower mixing-time bound on `openBoxNetwork` (`Corollary 9, line 364`). -/
theorem le_exclMixTime_openBoxNetwork {d : ℕ} (hd : 0 < d) {dims : Fin d → ℕ}
    (hdims : ∀ k, 0 < dims k) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    (Real.log (Fintype.card (∀ k : Fin d, Fin (dims k)) : ℝ) - boxMixConst ε ρ * (d : ℝ)) /
        (2 * (openBoxNetwork dims).spectralParam) ≤
      exclMixTime (openBoxNetwork dims) ρ ε := by
  rw [openBoxNetwork_eq_hybridBoxNetwork]
  exact le_exclMixTime_hybridBoxNetwork hd (fun _ ↦ true) hdims hρ0 hρ1 hε0 hε1

/-- Upper mixing-time bound on `openBoxNetwork` (`Corollary 9, line 364`). -/
theorem exclMixTime_openBoxNetwork_le {d : ℕ} (hd : 0 < d) {dims : Fin d → ℕ}
    (hdims : ∀ k, 0 < dims k) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) {ε : ℝ} (hε0 : 0 < ε) :
    exclMixTime (openBoxNetwork dims) ρ ε ≤
      (Real.log (Fintype.card (∀ k : Fin d, Fin (dims k)) : ℝ) + boxMixConst ε ρ) /
        (2 * (openBoxNetwork dims).spectralParam) := by
  rw [openBoxNetwork_eq_hybridBoxNetwork]
  exact exclMixTime_hybridBoxNetwork_le hd (fun _ ↦ true) hdims hρ0 hρ1 hε0

/-- Lower mixing-time bound on `semiOpenBoxNetwork` (`Corollary 9, line 364`). -/
theorem le_exclMixTime_semiOpenBoxNetwork {d : ℕ} (hd : 0 < d) {dims : Fin d → ℕ}
    (hdims : ∀ k, 0 < dims k) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    (Real.log (Fintype.card (∀ k : Fin d, Fin (dims k)) : ℝ) - boxMixConst ε ρ * (d : ℝ)) /
        (2 * (semiOpenBoxNetwork dims).spectralParam) ≤
      exclMixTime (semiOpenBoxNetwork dims) ρ ε := by
  rw [semiOpenBoxNetwork_eq_hybridBoxNetwork]
  exact le_exclMixTime_hybridBoxNetwork hd (fun _ ↦ false) hdims hρ0 hρ1 hε0 hε1

/-- Upper mixing-time bound on `semiOpenBoxNetwork` (`Corollary 9, line 364`). -/
theorem exclMixTime_semiOpenBoxNetwork_le {d : ℕ} (hd : 0 < d) {dims : Fin d → ℕ}
    (hdims : ∀ k, 0 < dims k) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) {ε : ℝ} (hε0 : 0 < ε) :
    exclMixTime (semiOpenBoxNetwork dims) ρ ε ≤
      (Real.log (Fintype.card (∀ k : Fin d, Fin (dims k)) : ℝ) + boxMixConst ε ρ) /
        (2 * (semiOpenBoxNetwork dims).spectralParam) := by
  rw [semiOpenBoxNetwork_eq_hybridBoxNetwork]
  exact exclMixTime_hybridBoxNetwork_le hd (fun _ ↦ false) hdims hρ0 hρ1 hε0

/-- Diverging average logarithmic side length `log |V_n| / d_n → +∞` with `0 < d_n` forces
`|V_n| → ∞`. -/
theorem tendsto_card_atTop_of_tendsto_log_div_dim {d : ℕ → ℕ} {dims : ∀ n, Fin (d n) → ℕ}
    (hd : ∀ᶠ n in atTop, 0 < d n) (hdims : ∀ᶠ n in atTop, ∀ k, 0 < dims n k)
    (hlog : Tendsto
      (fun n ↦ Real.log (Fintype.card (∀ k : Fin (d n), Fin (dims n k)) : ℝ) / (d n : ℝ))
      atTop atTop) :
    Tendsto (fun n ↦ Fintype.card (∀ k : Fin (d n), Fin (dims n k))) atTop atTop := by
  have hlog_card : Tendsto
      (fun n ↦ Real.log (Fintype.card (∀ k : Fin (d n), Fin (dims n k)) : ℝ)) atTop atTop := by
    refine Filter.tendsto_atTop_mono' atTop ?_ hlog
    filter_upwards [hd, hlog.eventually (eventually_ge_atTop (0 : ℝ))] with n hdn hpos
    have hd1 : (1 : ℝ) ≤ (d n : ℝ) := by exact_mod_cast hdn
    have hd_pos : (0 : ℝ) < (d n : ℝ) := by positivity
    have hmul := mul_le_mul_of_nonneg_left hd1 hpos
    rwa [mul_one, div_mul_cancel₀ _ hd_pos.ne'] at hmul
  have hreal : Tendsto
      (fun n ↦ (Fintype.card (∀ k : Fin (d n), Fin (dims n k)) : ℝ)) atTop atTop := by
    refine (Real.tendsto_exp_atTop.comp hlog_card).congr' ?_
    filter_upwards [hdims] with n hdn
    have : Nonempty (∀ k : Fin (d n), Fin (dims n k)) := ⟨fun k ↦ ⟨0, hdn k⟩⟩
    exact Real.exp_log (Nat.cast_pos.mpr Fintype.card_pos)
  exact tendsto_natCast_atTop_iff.mp hreal

/-- **Perron delocalization of box sequences with diverging average logarithmic side length**
(`log |V_n| / d_n → +∞`, Corollary 9 `line 368`). -/
theorem isPerronDelocalized_hybridBoxNetwork {d : ℕ → ℕ} (openAxis : ∀ n, Fin (d n) → Bool)
    {dims : ∀ n, Fin (d n) → ℕ} (hd : ∀ᶠ n in atTop, 0 < d n)
    (hdims : ∀ᶠ n in atTop, ∀ k, 0 < dims n k)
    (hlog : Tendsto
      (fun n ↦ Real.log (Fintype.card (∀ k : Fin (d n), Fin (dims n k)) : ℝ) / (d n : ℝ))
      atTop atTop) :
    IsPerronDelocalized (fun n ↦ hybridBoxNetwork (openAxis n) (dims n)) := by
  set C : ℝ := Real.log (Real.pi ^ 2 / 4)
  rw [isPerronDelocalized_iff]
  have hu0 : Tendsto (fun n ↦ C /
      (Real.log (Fintype.card (∀ k : Fin (d n), Fin (dims n k)) : ℝ) / (d n : ℝ)))
      atTop (𝓝 0) := by
    have hmul := (tendsto_const_nhds (x := C)).mul hlog.inv_tendsto_atTop
    rw [mul_zero] at hmul
    exact hmul.congr fun _ ↦ (div_eq_mul_inv _ _).symm
  refine ⟨_, hu0, ?_⟩
  have hcard := tendsto_card_atTop_of_tendsto_log_div_dim hd hdims hlog
  filter_upwards [hd, hdims, hcard.eventually (eventually_ge_atTop 2)] with n hdn hdimn hc2
  set N : ℝ := (Fintype.card (∀ k : Fin (d n), Fin (dims n k)) : ℝ)
  have hN_ge2 : 2 ≤ N := Nat.ofNat_le_cast.mpr hc2
  have hN_pos : 0 < N := by linarith
  have hlogN_pos : 0 < Real.log N := Real.log_pos (by linarith)
  have hd_pos : (0 : ℝ) < (d n : ℝ) := by exact_mod_cast hdn
  have h4pi_pos : 0 < 4 / Real.pi ^ 2 := by positivity
  have hrpow : N ^ (1 - C / (Real.log N / (d n : ℝ))) = (4 / Real.pi ^ 2) ^ d n * N := by
    rw [Real.rpow_def_of_pos hN_pos]
    have hexp_arg : Real.log N * (1 - C / (Real.log N / (d n : ℝ))) =
        (d n : ℝ) * (-C) + Real.log N := by
      field_simp [hlogN_pos.ne', hd_pos.ne']; ring
    have hnegC : -C = Real.log (4 / Real.pi ^ 2) := by
      dsimp only [C]
      rw [← Real.log_inv, show (Real.pi ^ 2 / 4)⁻¹ = 4 / Real.pi ^ 2 by field_simp]
    rw [hexp_arg, Real.exp_add, Real.exp_log hN_pos, hnegC, mul_comm (d n : ℝ),
      ← Real.rpow_def_of_pos h4pi_pos, Real.rpow_natCast]
  exact hrpow.le.trans (four_div_pi_sq_pow_mul_card_le_sq (openAxis n) hdimn)

private lemma hybridBoxSeq_data {d : ℕ → ℕ} (openAxis : ∀ n, Fin (d n) → Bool)
    {dims : ∀ n, Fin (d n) → ℕ} (hd : ∀ᶠ n in atTop, 0 < d n)
    (hdims : ∀ᶠ n in atTop, ∀ k, 0 < dims n k)
    (hlog : Tendsto
      (fun n ↦ Real.log (Fintype.card (∀ k : Fin (d n), Fin (dims n k)) : ℝ) / (d n : ℝ))
      atTop atTop) :
    (∀ᶠ n in atTop, (hybridBoxNetwork (openAxis n) (dims n)).IsConnected) ∧
      (∀ᶠ n in atTop, (hybridBoxNetwork (openAxis n) (dims n)).HasNonemptyBoundary) ∧
      Tendsto (fun n ↦ Fintype.card (∀ k : Fin (d n), Fin (dims n k))) atTop atTop ∧
      IsPerronDelocalized (fun n ↦ hybridBoxNetwork (openAxis n) (dims n)) :=
  ⟨hdims.mono fun n hn ↦ isConnected_hybridBoxNetwork (openAxis n) hn,
    (hd.and hdims).mono fun n ⟨hdn, hn⟩ ↦
      hasNonemptyBoundary_hybridBoxNetwork hdn (openAxis n) hn,
    tendsto_card_atTop_of_tendsto_log_div_dim hd hdims hlog,
    isPerronDelocalized_hybridBoxNetwork openAxis hd hdims hlog⟩

/-- **Total-variation cutoff on boxes (`Corollary 9, lines 367–369, 378`)** for varying dimension
`d_n` and varying density `ρ_n` bounded away from `0` and `1` when `log |V_n| / d_n → +∞`. -/
theorem hasContinuousCutoff_exclMaxTvDist_hybridBoxNetwork {d : ℕ → ℕ}
    (openAxis : ∀ n, Fin (d n) → Bool) {dims : ∀ n, Fin (d n) → ℕ}
    (hd : ∀ᶠ n in atTop, 0 < d n) (hdims : ∀ᶠ n in atTop, ∀ k, 0 < dims n k)
    (hlog : Tendsto
      (fun n ↦ Real.log (Fintype.card (∀ k : Fin (d n), Fin (dims n k)) : ℝ) / (d n : ℝ))
      atTop atTop)
    {ρ : ℕ → ℝ} (hρ : ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop, δ ≤ ρ n ∧ ρ n ≤ 1 - δ) :
    HasContinuousCutoff (fun n ↦ exclMaxTvDist (hybridBoxNetwork (openAxis n) (dims n)) (ρ n))
      (fun n ↦ Real.log (Fintype.card (∀ k : Fin (d n), Fin (dims n k)) : ℝ) /
        (2 * (hybridBoxNetwork (openAxis n) (dims n)).spectralParam)) :=
  let ⟨hc, hb, hcard, hdel⟩ := hybridBoxSeq_data openAxis hd hdims hlog
  hasContinuousCutoff_exclMaxTvDist_of_isPerronDelocalized _ hc hb hcard hdel hρ

/-- **Relative-entropy (`d_KL`) cutoff on boxes (`Corollary 9, line 379`)** at scale
`log |V_n| / (2 λ_n)` when `log |V_n| / d_n → +∞`. -/
theorem hasUnboundedContinuousCutoff_exclMaxKlDiv_hybridBoxNetwork {d : ℕ → ℕ}
    (openAxis : ∀ n, Fin (d n) → Bool) {dims : ∀ n, Fin (d n) → ℕ}
    (hd : ∀ᶠ n in atTop, 0 < d n) (hdims : ∀ᶠ n in atTop, ∀ k, 0 < dims n k)
    (hlog : Tendsto
      (fun n ↦ Real.log (Fintype.card (∀ k : Fin (d n), Fin (dims n k)) : ℝ) / (d n : ℝ))
      atTop atTop)
    {ρ : ℕ → ℝ} (hρ : ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop, δ ≤ ρ n ∧ ρ n ≤ 1 - δ) :
    HasUnboundedContinuousCutoff
      (fun n ↦ exclMaxKlDiv (hybridBoxNetwork (openAxis n) (dims n)) (ρ n))
      (fun n ↦ Real.log (Fintype.card (∀ k : Fin (d n), Fin (dims n k)) : ℝ) /
        (2 * (hybridBoxNetwork (openAxis n) (dims n)).spectralParam)) :=
  let ⟨hc, hb, hcard, hdel⟩ := hybridBoxSeq_data openAxis hd hdims hlog
  hasUnboundedContinuousCutoff_exclMaxKlDiv_of_isPerronDelocalized _ hc hb hcard hdel hρ

/-- **Hilbert-norm (`L^2(π)`) cutoff on boxes (`Corollary 9, line 379`)** at scale
`log |V_n| / (2 λ_n)` when `log |V_n| / d_n → +∞`. -/
theorem hasUnboundedContinuousCutoff_exclMaxL2Div_hybridBoxNetwork {d : ℕ → ℕ}
    (openAxis : ∀ n, Fin (d n) → Bool) {dims : ∀ n, Fin (d n) → ℕ}
    (hd : ∀ᶠ n in atTop, 0 < d n) (hdims : ∀ᶠ n in atTop, ∀ k, 0 < dims n k)
    (hlog : Tendsto
      (fun n ↦ Real.log (Fintype.card (∀ k : Fin (d n), Fin (dims n k)) : ℝ) / (d n : ℝ))
      atTop atTop)
    {ρ : ℕ → ℝ} (hρ : ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop, δ ≤ ρ n ∧ ρ n ≤ 1 - δ) :
    HasUnboundedContinuousCutoff
      (fun n ↦ exclMaxL2Div (hybridBoxNetwork (openAxis n) (dims n)) (ρ n))
      (fun n ↦ Real.log (Fintype.card (∀ k : Fin (d n), Fin (dims n k)) : ℝ) /
        (2 * (hybridBoxNetwork (openAxis n) (dims n)).spectralParam)) :=
  let ⟨hc, hb, hcard, hdel⟩ := hybridBoxSeq_data openAxis hd hdims hlog
  hasUnboundedContinuousCutoff_exclMaxL2Div_of_isPerronDelocalized _ hc hb hcard hdel hρ

/-- **Separation-distance cutoff on boxes (`Corollary 9, line 379`)** at twice the TV scale
`log |V_n| / λ_n` when `log |V_n| / d_n → +∞`. -/
theorem hasContinuousCutoff_exclMaxSepDist_hybridBoxNetwork {d : ℕ → ℕ}
    (openAxis : ∀ n, Fin (d n) → Bool) {dims : ∀ n, Fin (d n) → ℕ}
    (hd : ∀ᶠ n in atTop, 0 < d n) (hdims : ∀ᶠ n in atTop, ∀ k, 0 < dims n k)
    (hlog : Tendsto
      (fun n ↦ Real.log (Fintype.card (∀ k : Fin (d n), Fin (dims n k)) : ℝ) / (d n : ℝ))
      atTop atTop)
    {ρ : ℕ → ℝ} (hρ : ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop, δ ≤ ρ n ∧ ρ n ≤ 1 - δ) :
    HasContinuousCutoff
      (fun n ↦ exclMaxSepDist (hybridBoxNetwork (openAxis n) (dims n)) (ρ n))
      (fun n ↦ Real.log (Fintype.card (∀ k : Fin (d n), Fin (dims n k)) : ℝ) /
        (hybridBoxNetwork (openAxis n) (dims n)).spectralParam) :=
  let ⟨hc, hb, hcard, hdel⟩ := hybridBoxSeq_data openAxis hd hdims hlog
  hasContinuousCutoff_exclMaxSepDist_of_isPerronDelocalized _ hc hb hcard hdel hρ

/-- **Supremum-norm (`L^\infty`) cutoff on boxes (`Corollary 9, line 379`)** at twice the TV scale
`log |V_n| / λ_n` when `log |V_n| / d_n → +∞`. -/
theorem hasUnboundedContinuousCutoff_exclMaxLinfDiv_hybridBoxNetwork {d : ℕ → ℕ}
    (openAxis : ∀ n, Fin (d n) → Bool) {dims : ∀ n, Fin (d n) → ℕ}
    (hd : ∀ᶠ n in atTop, 0 < d n) (hdims : ∀ᶠ n in atTop, ∀ k, 0 < dims n k)
    (hlog : Tendsto
      (fun n ↦ Real.log (Fintype.card (∀ k : Fin (d n), Fin (dims n k)) : ℝ) / (d n : ℝ))
      atTop atTop)
    {ρ : ℕ → ℝ} (hρ : ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop, δ ≤ ρ n ∧ ρ n ≤ 1 - δ) :
    HasUnboundedContinuousCutoff
      (fun n ↦ exclMaxLinfDiv (hybridBoxNetwork (openAxis n) (dims n)) (ρ n))
      (fun n ↦ Real.log (Fintype.card (∀ k : Fin (d n), Fin (dims n k)) : ℝ) /
        (hybridBoxNetwork (openAxis n) (dims n)).spectralParam) :=
  let ⟨hc, hb, hcard, hdel⟩ := hybridBoxSeq_data openAxis hd hdims hlog
  hasUnboundedContinuousCutoff_exclMaxLinfDiv_of_isPerronDelocalized _ hc hb hcard hdel hρ

end BoxCutoff

/-! ### 2. Uniform `O(n²)` mixing-time estimates on hypercubes and hybrid grids (`lines 370–383`) -/

section HypercubeAsymptotics

private lemma four_div_sq_le_two_mul_one_sub_cos {M : ℝ} (hM : 2 ≤ M) :
    4 / M ^ 2 ≤ 2 * (1 - Real.cos (Real.pi / M)) := by
  have hM_pos : 0 < M := by linarith
  have habs : |Real.pi / M| ≤ Real.pi := by
    rw [abs_of_pos (div_pos Real.pi_pos hM_pos)]
    exact div_le_self Real.pi_pos.le (by linarith)
  have hcos := Real.cos_le_one_sub_mul_cos_sq habs
  have hsimp : 2 / Real.pi ^ 2 * (Real.pi / M) ^ 2 = 2 / M ^ 2 := by
    have := Real.pi_ne_zero; have := hM_pos.ne'; field_simp
  have htwo : 2 * (2 / M ^ 2) = 4 / M ^ 2 := by ring
  rw [hsimp] at hcos
  linarith

private lemma two_mul_one_sub_cos_le_pi_sq_div_sq {M : ℝ} :
    2 * (1 - Real.cos (Real.pi / M)) ≤ Real.pi ^ 2 / M ^ 2 := by
  have hcos := Real.one_sub_sq_div_two_le_cos (x := Real.pi / M)
  rw [div_pow] at hcos
  linarith

private lemma pi_sq_div_sq_sub_le_two_mul_one_sub_cos {M : ℝ} (hM : 2 ≤ M) :
    Real.pi ^ 2 / M ^ 2 - Real.pi ^ 4 / (12 * M ^ 4) ≤ 2 * (1 - Real.cos (Real.pi / M)) := by
  set φ : ℝ := Real.pi / (2 * M)
  have hM_pos : 0 < M := by linarith
  have hφ_pos : 0 < φ := by dsimp [φ]; positivity
  have hφ_le : φ ≤ Real.pi := by
    dsimp [φ]
    exact div_le_self Real.pi_pos.le (by linarith)
  have hsin_nn : 0 ≤ Real.sin φ := Real.sin_nonneg_of_nonneg_of_le_pi hφ_pos.le hφ_le
  have hlo : φ - φ ^ 3 / 6 ≤ Real.sin φ := (Real.sin_gt_sub_cube hφ_pos).le
  have hhi : Real.sin φ ≤ φ := Real.sin_le hφ_pos.le
  have hident : 2 * (1 - Real.cos (Real.pi / M)) = 4 * Real.sin φ ^ 2 := by
    have htwo : 2 * φ = Real.pi / M := by dsimp [φ]; have := hM_pos.ne'; field_simp
    have hsq := Real.sin_sq_eq_half_sub φ
    rw [htwo] at hsq
    linarith
  have hsq_diff : φ ^ 2 - Real.sin φ ^ 2 ≤ (φ ^ 3 / 6) * (2 * φ) :=
    calc φ ^ 2 - Real.sin φ ^ 2
        = (φ - Real.sin φ) * (φ + Real.sin φ) := by ring
      _ ≤ (φ ^ 3 / 6) * (2 * φ) :=
          mul_le_mul (by linarith) (by linarith) (by linarith) (by positivity)
  have h1 : 4 * φ ^ 2 = Real.pi ^ 2 / M ^ 2 := by
    dsimp [φ]; have := hM_pos.ne'; field_simp; ring
  have h2 : 4 * ((φ ^ 3 / 6) * (2 * φ)) = Real.pi ^ 4 / (12 * M ^ 4) := by
    dsimp [φ]; have := hM_pos.ne'; field_simp; ring
  linarith

private lemma inv_two_mul_one_sub_cos_bounds {M : ℝ} (hM : 2 ≤ M) :
    M ^ 2 / Real.pi ^ 2 ≤ (2 * (1 - Real.cos (Real.pi / M)))⁻¹ ∧
      (2 * (1 - Real.cos (Real.pi / M)))⁻¹ ≤ M ^ 2 / Real.pi ^ 2 + Real.pi ^ 2 / 48 := by
  set μ : ℝ := 2 * (1 - Real.cos (Real.pi / M))
  have hM_pos : 0 < M := by linarith
  have h4 := four_div_sq_le_two_mul_one_sub_cos hM
  have hμ_pos : 0 < μ := lt_of_lt_of_le (by positivity) h4
  have hpi2_pos : 0 < Real.pi ^ 2 := sq_pos_of_pos Real.pi_pos
  have hlo : M ^ 2 / Real.pi ^ 2 ≤ μ⁻¹ := by
    rw [le_inv_comm₀ (div_pos (sq_pos_of_pos hM_pos) hpi2_pos) hμ_pos, inv_div]
    exact two_mul_one_sub_cos_le_pi_sq_div_sq
  refine ⟨hlo, ?_⟩
  have hgap : Real.pi ^ 2 / M ^ 2 - μ ≤ Real.pi ^ 4 / (12 * M ^ 4) := by
    linarith [pi_sq_div_sq_sub_le_two_mul_one_sub_cos hM]
  have hinv_le : μ⁻¹ ≤ M ^ 2 / 4 := by
    rw [inv_le_comm₀ hμ_pos (by positivity), inv_div]
    exact h4
  have hrewrite : μ⁻¹ - M ^ 2 / Real.pi ^ 2 =
      (Real.pi ^ 2 / M ^ 2 - μ) * (μ⁻¹ * (M ^ 2 / Real.pi ^ 2)) := by
    have := hμ_pos.ne'; have := Real.pi_ne_zero; have := hM_pos.ne'; field_simp
  have hdiff : μ⁻¹ - M ^ 2 / Real.pi ^ 2 ≤ Real.pi ^ 2 / 48 := by
    rw [hrewrite]
    calc (Real.pi ^ 2 / M ^ 2 - μ) * (μ⁻¹ * (M ^ 2 / Real.pi ^ 2))
        ≤ (Real.pi ^ 4 / (12 * M ^ 4)) * ((M ^ 2 / 4) * (M ^ 2 / Real.pi ^ 2)) :=
          mul_le_mul hgap (mul_le_mul_of_nonneg_right hinv_le (by positivity))
            (by positivity) (by positivity)
      _ = Real.pi ^ 2 / 48 := by
          have := Real.pi_ne_zero; have := hM_pos.ne'; field_simp; ring
  linarith

private lemma log_nat_le_self {n : ℕ} (hn : 0 < n) : Real.log (n : ℝ) ≤ (n : ℝ) := by
  have hpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  linarith [Real.log_le_sub_one_of_pos hpos]

/-- Explicit dimension-independent `O(n²)` constant for open hypercubes `[n]^d`
(`Corollary 9, line 372`). -/
def openHypercubeConst (ε ρ : ℝ) : ℝ :=
  (3 / (2 * Real.pi ^ 2) + Real.pi ^ 2 / 96) +
    boxMixConst ε ρ * (2 / Real.pi ^ 2 + Real.pi ^ 2 / 96)

/-- Definitional expansion of `openHypercubeConst`. -/
theorem openHypercubeConst_def (ε ρ : ℝ) :
    openHypercubeConst ε ρ =
      (3 / (2 * Real.pi ^ 2) + Real.pi ^ 2 / 96) +
        boxMixConst ε ρ * (2 / Real.pi ^ 2 + Real.pi ^ 2 / 96) := by rfl

/-- Nonnegativity `0 ≤ openHypercubeConst ε ρ`. -/
theorem openHypercubeConst_nonneg (ε ρ : ℝ) : 0 ≤ openHypercubeConst ε ρ := by
  rw [openHypercubeConst_def]
  exact add_nonneg (by positivity) (mul_nonneg (boxMixConst_nonneg ε ρ) (by positivity))

/-- **Uniform non-asymptotic `O(n²)` mixing-time estimate on open hypercubes `[n]^d`
(Corollary 9, `line 372`)**: valid simultaneously for all ambient dimensions `d ≥ 1` and side
lengths `n ≥ 1`, with constant `openHypercubeConst ε ρ` independent of `d` and `n`. -/
theorem abs_exclMixTime_openBoxNetwork_const_sub_le {d n : ℕ} (hd : 0 < d) (hn : 0 < n)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    |exclMixTime (openBoxNetwork (fun _ : Fin d ↦ n)) ρ ε -
        (n : ℝ) ^ 2 * Real.log (n : ℝ) / (2 * Real.pi ^ 2)| ≤
      openHypercubeConst ε ρ * (n : ℝ) ^ 2 := by
  have hdims : ∀ _ : Fin d, 0 < n := fun _ ↦ hn
  have hlo := le_exclMixTime_openBoxNetwork hd hdims hρ0.le hρ1.le hε0 hε1
  have hhi := exclMixTime_openBoxNetwork_le hd hdims hρ0 hρ1 hε0
  set nr : ℝ := (n : ℝ)
  have hnr1 : 1 ≤ nr := Nat.one_le_cast.mpr hn
  have hdr1 : 1 ≤ (d : ℝ) := Nat.one_le_cast.mpr hd
  have hdr_pos : (0 : ℝ) < (d : ℝ) := by positivity
  set μ : ℝ := 2 * (1 - Real.cos (Real.pi / (nr + 1)))
  have hlam : (openBoxNetwork (fun _ : Fin d ↦ n)).spectralParam = (d : ℝ) * μ := by
    rw [spectralParam_openBoxNetwork hdims, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    dsimp [μ, nr]; ring
  have hcard : (Fintype.card (∀ _ : Fin d, Fin n) : ℝ) = nr ^ d := by
    rw [Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    simp [nr]
  have hlogV : Real.log (Fintype.card (∀ _ : Fin d, Fin n) : ℝ) = (d : ℝ) * Real.log nr := by
    rw [hcard, Real.log_pow]
  obtain ⟨hinv_lo, hinv_hi⟩ := inv_two_mul_one_sub_cos_bounds (M := nr + 1) (by linarith)
  have hμ_pos : 0 < μ :=
    lt_of_lt_of_le (by positivity) (four_div_sq_le_two_mul_one_sub_cos (M := nr + 1) (by linarith))
  have hlead_eq : Real.log (Fintype.card (∀ _ : Fin d, Fin n) : ℝ) /
      (2 * (openBoxNetwork (fun _ : Fin d ↦ n)).spectralParam) =
      (Real.log nr / 2) * μ⁻¹ := by
    rw [hlogV, hlam]; field_simp [hdr_pos.ne', hμ_pos.ne']
  have hlog_nn : 0 ≤ Real.log nr := Real.log_nonneg hnr1
  have hlog_le : Real.log nr ≤ nr := log_nat_le_self hn
  have hn_le_μ : nr ^ 2 / Real.pi ^ 2 ≤ μ⁻¹ := by
    have h1 : nr ^ 2 / Real.pi ^ 2 ≤ (nr + 1) ^ 2 / Real.pi ^ 2 :=
      div_le_div_of_nonneg_right (by nlinarith) (sq_nonneg _)
    exact h1.trans hinv_lo
  have hlead_lo : nr ^ 2 * Real.log nr / (2 * Real.pi ^ 2) ≤ (Real.log nr / 2) * μ⁻¹ := by
    calc nr ^ 2 * Real.log nr / (2 * Real.pi ^ 2)
        = (Real.log nr / 2) * (nr ^ 2 / Real.pi ^ 2) := by ring
      _ ≤ (Real.log nr / 2) * μ⁻¹ := mul_le_mul_of_nonneg_left hn_le_μ (by positivity)
  have hlead_hi : (Real.log nr / 2) * μ⁻¹ - nr ^ 2 * Real.log nr / (2 * Real.pi ^ 2) ≤
      (3 / (2 * Real.pi ^ 2) + Real.pi ^ 2 / 96) * nr ^ 2 := by
    have hdiff : μ⁻¹ - nr ^ 2 / Real.pi ^ 2 ≤ (3 / Real.pi ^ 2 + Real.pi ^ 2 / 48) * nr := by
      have h1 : (nr + 1) ^ 2 / Real.pi ^ 2 + Real.pi ^ 2 / 48 - nr ^ 2 / Real.pi ^ 2 =
          (2 * nr + 1) / Real.pi ^ 2 + Real.pi ^ 2 / 48 := by ring
      have h2 : (2 * nr + 1) / Real.pi ^ 2 ≤ (3 * nr) / Real.pi ^ 2 :=
        div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)
      have h3 : (3 * nr) / Real.pi ^ 2 + Real.pi ^ 2 / 48 ≤
          (3 / Real.pi ^ 2 + Real.pi ^ 2 / 48) * nr := by
        rw [add_mul, div_mul_eq_mul_div]
        have : Real.pi ^ 2 / 48 ≤ (Real.pi ^ 2 / 48) * nr :=
          le_mul_of_one_le_right (by positivity) hnr1
        linarith
      linarith
    calc (Real.log nr / 2) * μ⁻¹ - nr ^ 2 * Real.log nr / (2 * Real.pi ^ 2)
        = (Real.log nr / 2) * (μ⁻¹ - nr ^ 2 / Real.pi ^ 2) := by ring
      _ ≤ (nr / 2) * ((3 / Real.pi ^ 2 + Real.pi ^ 2 / 48) * nr) :=
          mul_le_mul (by linarith) hdiff (sub_nonneg.mpr hn_le_μ) (by positivity)
      _ = (3 / (2 * Real.pi ^ 2) + Real.pi ^ 2 / 96) * nr ^ 2 := by ring
  have herr_lo : (boxMixConst ε ρ * (d : ℝ)) /
      (2 * (openBoxNetwork (fun _ : Fin d ↦ n)).spectralParam) ≤
      boxMixConst ε ρ * (2 / Real.pi ^ 2 + Real.pi ^ 2 / 96) * nr ^ 2 := by
    rw [hlam, show (boxMixConst ε ρ * (d : ℝ)) / (2 * ((d : ℝ) * μ)) =
        (boxMixConst ε ρ / 2) * μ⁻¹ by field_simp [hdr_pos.ne', hμ_pos.ne']]
    have hinv_n2 : μ⁻¹ ≤ (4 / Real.pi ^ 2 + Real.pi ^ 2 / 48) * nr ^ 2 := by
      have h1 : (nr + 1) ^ 2 / Real.pi ^ 2 ≤ (4 * nr ^ 2) / Real.pi ^ 2 :=
        div_le_div_of_nonneg_right (by nlinarith) (sq_nonneg _)
      have h2 : (4 * nr ^ 2) / Real.pi ^ 2 + Real.pi ^ 2 / 48 ≤
          (4 / Real.pi ^ 2 + Real.pi ^ 2 / 48) * nr ^ 2 := by
        rw [add_mul, div_mul_eq_mul_div]
        have : Real.pi ^ 2 / 48 ≤ (Real.pi ^ 2 / 48) * nr ^ 2 :=
          le_mul_of_one_le_right (by positivity) (by nlinarith)
        linarith
      linarith
    calc (boxMixConst ε ρ / 2) * μ⁻¹
        ≤ (boxMixConst ε ρ / 2) * ((4 / Real.pi ^ 2 + Real.pi ^ 2 / 48) * nr ^ 2) :=
          mul_le_mul_of_nonneg_left hinv_n2 (div_nonneg (boxMixConst_nonneg ε ρ) zero_le_two)
      _ = boxMixConst ε ρ * (2 / Real.pi ^ 2 + Real.pi ^ 2 / 96) * nr ^ 2 := by ring
  have herr_hi : boxMixConst ε ρ /
      (2 * (openBoxNetwork (fun _ : Fin d ↦ n)).spectralParam) ≤
      (boxMixConst ε ρ * (d : ℝ)) /
        (2 * (openBoxNetwork (fun _ : Fin d ↦ n)).spectralParam) := by
    rw [hlam]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    exact le_mul_of_one_le_right (boxMixConst_nonneg ε ρ) hdr1
  rw [sub_div] at hlo
  rw [add_div] at hhi
  rw [hlead_eq] at hlo hhi
  rw [openHypercubeConst_def, abs_le]
  exact ⟨by linarith, by linarith⟩

/-- **Sequence-level `O(n²)` mixing-time asymptotic on open hypercubes `[n]^{d_n}`** with varying
dimension `d_n ≥ 1` and varying density `ρ_n` bounded away from `0` and `1` (`lines 372, 378`). -/
theorem eventually_abs_exclMixTime_openHypercube {d : ℕ → ℕ} (hd : ∀ᶠ n in atTop, 0 < d n)
    {ρ : ℕ → ℝ} (hρ : ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop, δ ≤ ρ n ∧ ρ n ≤ 1 - δ)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop,
      |exclMixTime (openBoxNetwork (fun _ : Fin (d n) ↦ n)) (ρ n) ε -
          (n : ℝ) ^ 2 * Real.log (n : ℝ) / (2 * Real.pi ^ 2)| ≤ C * (n : ℝ) ^ 2 := by
  obtain ⟨δ, hδ_pos, hδ⟩ := hρ
  set cMax := max (max 0 (-Real.log (δ * Real.log (1 + ε ^ 2))))
    (Real.log (Real.pi ^ 2 / (1 - ε)))
  have hcMax_nn : 0 ≤ cMax := (le_max_left 0 _).trans (le_max_left _ _)
  refine ⟨(3 / (2 * Real.pi ^ 2) + Real.pi ^ 2 / 96) +
    cMax * (2 / Real.pi ^ 2 + Real.pi ^ 2 / 96), by positivity, ?_⟩
  filter_upwards [hd, hδ, eventually_gt_atTop 0] with n hdn ⟨hlo, hhi⟩ hn
  have hρ0 : 0 < ρ n := hδ_pos.trans_le hlo
  have hρ1 : ρ n < 1 := by linarith
  have hrs : δ ≤ rhoStar (ρ n) := le_min hlo (by linarith)
  refine (abs_exclMixTime_openBoxNetwork_const_sub_le hdn hn hρ0 hρ1 hε0 hε1).trans ?_
  rw [openHypercubeConst_def]
  refine mul_le_mul_of_nonneg_right (add_le_add_right ?_ _) (sq_nonneg _)
  exact mul_le_mul_of_nonneg_right (boxMixConst_le_of_le_rhoStar hε0 hδ_pos hrs) (by positivity)

/-- Explicit dimension-independent `O(n²)` constant for semi-open hypercubes `[n]^d`
(`Corollary 9, line 376`). -/
def semiOpenHypercubeConst (ε ρ : ℝ) : ℝ :=
  (5 / (2 * Real.pi ^ 2) + Real.pi ^ 2 / 96) +
    boxMixConst ε ρ * (9 / (2 * Real.pi ^ 2) + Real.pi ^ 2 / 96)

/-- Definitional expansion of `semiOpenHypercubeConst`. -/
theorem semiOpenHypercubeConst_def (ε ρ : ℝ) :
    semiOpenHypercubeConst ε ρ =
      (5 / (2 * Real.pi ^ 2) + Real.pi ^ 2 / 96) +
        boxMixConst ε ρ * (9 / (2 * Real.pi ^ 2) + Real.pi ^ 2 / 96) := by rfl

/-- Nonnegativity `0 ≤ semiOpenHypercubeConst ε ρ`. -/
theorem semiOpenHypercubeConst_nonneg (ε ρ : ℝ) : 0 ≤ semiOpenHypercubeConst ε ρ := by
  rw [semiOpenHypercubeConst_def]
  exact add_nonneg (by positivity) (mul_nonneg (boxMixConst_nonneg ε ρ) (by positivity))

/-- **Uniform non-asymptotic `O(n²)` mixing-time estimate on semi-open hypercubes `[n]^d`
(Corollary 9, `line 376`)**: valid simultaneously for all ambient dimensions `d ≥ 1` and side
lengths `n ≥ 1`, with constant `semiOpenHypercubeConst ε ρ` independent of `d` and `n`. -/
theorem abs_exclMixTime_semiOpenBoxNetwork_const_sub_le {d n : ℕ} (hd : 0 < d) (hn : 0 < n)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    |exclMixTime (semiOpenBoxNetwork (fun _ : Fin d ↦ n)) ρ ε -
        2 * (n : ℝ) ^ 2 * Real.log (n : ℝ) / Real.pi ^ 2| ≤
      semiOpenHypercubeConst ε ρ * (n : ℝ) ^ 2 := by
  have hdims : ∀ _ : Fin d, 0 < n := fun _ ↦ hn
  have hlo := le_exclMixTime_semiOpenBoxNetwork hd hdims hρ0.le hρ1.le hε0 hε1
  have hhi := exclMixTime_semiOpenBoxNetwork_le hd hdims hρ0 hρ1 hε0
  set nr : ℝ := (n : ℝ)
  have hnr1 : 1 ≤ nr := Nat.one_le_cast.mpr hn
  have hdr1 : 1 ≤ (d : ℝ) := Nat.one_le_cast.mpr hd
  have hdr_pos : (0 : ℝ) < (d : ℝ) := by positivity
  set μ : ℝ := 2 * (1 - Real.cos (Real.pi / (2 * nr + 1)))
  have hlam : (semiOpenBoxNetwork (fun _ : Fin d ↦ n)).spectralParam = (d : ℝ) * μ := by
    rw [spectralParam_semiOpenBoxNetwork hdims, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    dsimp [μ, nr]; ring
  have hcard : (Fintype.card (∀ _ : Fin d, Fin n) : ℝ) = nr ^ d := by
    rw [Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    simp [nr]
  have hlogV : Real.log (Fintype.card (∀ _ : Fin d, Fin n) : ℝ) = (d : ℝ) * Real.log nr := by
    rw [hcard, Real.log_pow]
  obtain ⟨hinv_lo, hinv_hi⟩ := inv_two_mul_one_sub_cos_bounds (M := 2 * nr + 1) (by linarith)
  have hμ_pos : 0 < μ :=
    lt_of_lt_of_le (by positivity)
      (four_div_sq_le_two_mul_one_sub_cos (M := 2 * nr + 1) (by linarith))
  have hlead_eq : Real.log (Fintype.card (∀ _ : Fin d, Fin n) : ℝ) /
      (2 * (semiOpenBoxNetwork (fun _ : Fin d ↦ n)).spectralParam) =
      (Real.log nr / 2) * μ⁻¹ := by
    rw [hlogV, hlam]; field_simp [hdr_pos.ne', hμ_pos.ne']
  have hlog_nn : 0 ≤ Real.log nr := Real.log_nonneg hnr1
  have hlog_le : Real.log nr ≤ nr := log_nat_le_self hn
  have h4n_le : 4 * nr ^ 2 / Real.pi ^ 2 ≤ μ⁻¹ := by
    have h1 : 4 * nr ^ 2 / Real.pi ^ 2 ≤ (2 * nr + 1) ^ 2 / Real.pi ^ 2 :=
      div_le_div_of_nonneg_right (by nlinarith) (sq_nonneg _)
    exact h1.trans hinv_lo
  have hlead_lo : 2 * nr ^ 2 * Real.log nr / Real.pi ^ 2 ≤ (Real.log nr / 2) * μ⁻¹ := by
    calc 2 * nr ^ 2 * Real.log nr / Real.pi ^ 2
        = (Real.log nr / 2) * (4 * nr ^ 2 / Real.pi ^ 2) := by ring
      _ ≤ (Real.log nr / 2) * μ⁻¹ := mul_le_mul_of_nonneg_left h4n_le (by positivity)
  have hlead_hi : (Real.log nr / 2) * μ⁻¹ - 2 * nr ^ 2 * Real.log nr / Real.pi ^ 2 ≤
      (5 / (2 * Real.pi ^ 2) + Real.pi ^ 2 / 96) * nr ^ 2 := by
    have hdiff : μ⁻¹ - 4 * nr ^ 2 / Real.pi ^ 2 ≤ (5 / Real.pi ^ 2 + Real.pi ^ 2 / 48) * nr := by
      have h1 : (2 * nr + 1) ^ 2 / Real.pi ^ 2 + Real.pi ^ 2 / 48 - 4 * nr ^ 2 / Real.pi ^ 2 =
          (4 * nr + 1) / Real.pi ^ 2 + Real.pi ^ 2 / 48 := by ring
      have h2 : (4 * nr + 1) / Real.pi ^ 2 ≤ (5 * nr) / Real.pi ^ 2 :=
        div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)
      have h3 : (5 * nr) / Real.pi ^ 2 + Real.pi ^ 2 / 48 ≤
          (5 / Real.pi ^ 2 + Real.pi ^ 2 / 48) * nr := by
        rw [add_mul, div_mul_eq_mul_div]
        have : Real.pi ^ 2 / 48 ≤ (Real.pi ^ 2 / 48) * nr :=
          le_mul_of_one_le_right (by positivity) hnr1
        linarith
      linarith
    calc (Real.log nr / 2) * μ⁻¹ - 2 * nr ^ 2 * Real.log nr / Real.pi ^ 2
        = (Real.log nr / 2) * (μ⁻¹ - 4 * nr ^ 2 / Real.pi ^ 2) := by ring
      _ ≤ (nr / 2) * ((5 / Real.pi ^ 2 + Real.pi ^ 2 / 48) * nr) :=
          mul_le_mul (by linarith) hdiff (sub_nonneg.mpr h4n_le) (by positivity)
      _ = (5 / (2 * Real.pi ^ 2) + Real.pi ^ 2 / 96) * nr ^ 2 := by ring
  have herr_lo : (boxMixConst ε ρ * (d : ℝ)) /
      (2 * (semiOpenBoxNetwork (fun _ : Fin d ↦ n)).spectralParam) ≤
      boxMixConst ε ρ * (9 / (2 * Real.pi ^ 2) + Real.pi ^ 2 / 96) * nr ^ 2 := by
    rw [hlam, show (boxMixConst ε ρ * (d : ℝ)) / (2 * ((d : ℝ) * μ)) =
        (boxMixConst ε ρ / 2) * μ⁻¹ by field_simp [hdr_pos.ne', hμ_pos.ne']]
    have hinv_n2 : μ⁻¹ ≤ (9 / Real.pi ^ 2 + Real.pi ^ 2 / 48) * nr ^ 2 := by
      have h1 : (2 * nr + 1) ^ 2 / Real.pi ^ 2 ≤ (9 * nr ^ 2) / Real.pi ^ 2 :=
        div_le_div_of_nonneg_right (by nlinarith) (sq_nonneg _)
      have h2 : (9 * nr ^ 2) / Real.pi ^ 2 + Real.pi ^ 2 / 48 ≤
          (9 / Real.pi ^ 2 + Real.pi ^ 2 / 48) * nr ^ 2 := by
        rw [add_mul, div_mul_eq_mul_div]
        have : Real.pi ^ 2 / 48 ≤ (Real.pi ^ 2 / 48) * nr ^ 2 :=
          le_mul_of_one_le_right (by positivity) (by nlinarith)
        linarith
      linarith
    calc (boxMixConst ε ρ / 2) * μ⁻¹
        ≤ (boxMixConst ε ρ / 2) * ((9 / Real.pi ^ 2 + Real.pi ^ 2 / 48) * nr ^ 2) :=
          mul_le_mul_of_nonneg_left hinv_n2 (div_nonneg (boxMixConst_nonneg ε ρ) zero_le_two)
      _ = boxMixConst ε ρ * (9 / (2 * Real.pi ^ 2) + Real.pi ^ 2 / 96) * nr ^ 2 := by ring
  have herr_hi : boxMixConst ε ρ /
      (2 * (semiOpenBoxNetwork (fun _ : Fin d ↦ n)).spectralParam) ≤
      (boxMixConst ε ρ * (d : ℝ)) /
        (2 * (semiOpenBoxNetwork (fun _ : Fin d ↦ n)).spectralParam) := by
    rw [hlam]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    exact le_mul_of_one_le_right (boxMixConst_nonneg ε ρ) hdr1
  rw [sub_div] at hlo
  rw [add_div] at hhi
  rw [hlead_eq] at hlo hhi
  rw [semiOpenHypercubeConst_def, abs_le]
  exact ⟨by linarith, by linarith⟩

/-- **Sequence-level `O(n²)` mixing-time asymptotic on semi-open hypercubes `[n]^{d_n}`** with
varying dimension `d_n ≥ 1` and varying density `ρ_n` bounded away from `0` and `1`
(`lines 376, 378`). -/
theorem eventually_abs_exclMixTime_semiOpenHypercube {d : ℕ → ℕ} (hd : ∀ᶠ n in atTop, 0 < d n)
    {ρ : ℕ → ℝ} (hρ : ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop, δ ≤ ρ n ∧ ρ n ≤ 1 - δ)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop,
      |exclMixTime (semiOpenBoxNetwork (fun _ : Fin (d n) ↦ n)) (ρ n) ε -
          2 * (n : ℝ) ^ 2 * Real.log (n : ℝ) / Real.pi ^ 2| ≤ C * (n : ℝ) ^ 2 := by
  obtain ⟨δ, hδ_pos, hδ⟩ := hρ
  set cMax := max (max 0 (-Real.log (δ * Real.log (1 + ε ^ 2))))
    (Real.log (Real.pi ^ 2 / (1 - ε)))
  have hcMax_nn : 0 ≤ cMax := (le_max_left 0 _).trans (le_max_left _ _)
  refine ⟨(5 / (2 * Real.pi ^ 2) + Real.pi ^ 2 / 96) +
    cMax * (9 / (2 * Real.pi ^ 2) + Real.pi ^ 2 / 96), by positivity, ?_⟩
  filter_upwards [hd, hδ, eventually_gt_atTop 0] with n hdn ⟨hlo, hhi⟩ hn
  have hρ0 : 0 < ρ n := hδ_pos.trans_le hlo
  have hρ1 : ρ n < 1 := by linarith
  have hrs : δ ≤ rhoStar (ρ n) := le_min hlo (by linarith)
  refine (abs_exclMixTime_semiOpenBoxNetwork_const_sub_le hdn hn hρ0 hρ1 hε0 hε1).trans ?_
  rw [semiOpenHypercubeConst_def]
  refine mul_le_mul_of_nonneg_right (add_le_add_right ?_ _) (sq_nonneg _)
  exact mul_le_mul_of_nonneg_right (boxMixConst_le_of_le_rhoStar hε0 hδ_pos hrs) (by positivity)

/-- Two-dimensional `n × n` hybrid grid with open boundaries on three of its four sides (`open` in
the first axis, `semi-open` in the second axis; `Section 1.3, lines 380–383`). -/
def threeSideGridNetwork (n : ℕ) : ReservoirNetwork (Fin 2 → Fin n) :=
  hybridBoxNetwork ![true, false] (fun _ ↦ n)

/-- Definitional expansion of `threeSideGridNetwork`. -/
theorem threeSideGridNetwork_def (n : ℕ) :
    threeSideGridNetwork n = hybridBoxNetwork ![true, false] (fun _ ↦ n) := by rfl

/-- Explicit `O(n²)` constant for `threeSideGridNetwork n` (`Section 1.3, line 382`). -/
def threeSideGridConst (ε ρ : ℝ) : ℝ :=
  (17 / 5 + 2 * Real.pi ^ 2 / 15) + boxMixConst ε ρ

/-- Definitional expansion of `threeSideGridConst`. -/
theorem threeSideGridConst_def (ε ρ : ℝ) :
    threeSideGridConst ε ρ = (17 / 5 + 2 * Real.pi ^ 2 / 15) + boxMixConst ε ρ := by rfl

/-- Nonnegativity `0 ≤ threeSideGridConst ε ρ`. -/
theorem threeSideGridConst_nonneg (ε ρ : ℝ) : 0 ≤ threeSideGridConst ε ρ := by
  rw [threeSideGridConst_def]
  exact add_nonneg (by positivity) (boxMixConst_nonneg ε ρ)

/-- **Non-asymptotic `O(n²)` mixing-time estimate on the 3-boundary-side `n × n` hybrid grid
(`Section 1.3, line 382`)**:
`|t_mix(ε) - 4 n² log n / (5 π²)| ≤ threeSideGridConst ε ρ * n²` for all `n ≥ 1`. -/
theorem abs_exclMixTime_threeSideGridNetwork_sub_le {n : ℕ} (hn : 0 < n)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    |exclMixTime (threeSideGridNetwork n) ρ ε -
        4 * (n : ℝ) ^ 2 * Real.log (n : ℝ) / (5 * Real.pi ^ 2)| ≤
      threeSideGridConst ε ρ * (n : ℝ) ^ 2 := by
  have hdims : ∀ _ : Fin 2, 0 < n := fun _ ↦ hn
  have hlo := le_exclMixTime_hybridBoxNetwork (by decide : 0 < 2) ![true, false] hdims
    hρ0.le hρ1.le hε0 hε1
  have hhi := exclMixTime_hybridBoxNetwork_le (by decide : 0 < 2) ![true, false] hdims hρ0 hρ1 hε0
  rw [← threeSideGridNetwork_def] at hlo hhi
  set nr : ℝ := (n : ℝ)
  have hnr1 : 1 ≤ nr := Nat.one_le_cast.mpr hn
  have hnr_pos : 0 < nr := by positivity
  set μ₁ : ℝ := 2 * (1 - Real.cos (Real.pi / (nr + 1)))
  set μ₂ : ℝ := 2 * (1 - Real.cos (Real.pi / (2 * nr + 1)))
  have hlam : (threeSideGridNetwork n).spectralParam = μ₁ + μ₂ := by
    rw [threeSideGridNetwork_def, spectralParam_hybridBoxNetwork _ hdims, Fin.sum_univ_two]
    simp [μ₁, μ₂, nr]
  have hcard : (Fintype.card (Fin 2 → Fin n) : ℝ) = nr ^ 2 := by
    rw [Fintype.card_pi, Fin.prod_univ_two, Fintype.card_fin]
    simp [nr, sq]
  have hlogV : Real.log (Fintype.card (Fin 2 → Fin n) : ℝ) = 2 * Real.log nr := by
    rw [hcard, Real.log_pow]; norm_num
  have hμ₁_lo : 1 / nr ^ 2 ≤ μ₁ := by
    have h1 : 1 / nr ^ 2 ≤ 4 / (nr + 1) ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
    exact h1.trans (four_div_sq_le_two_mul_one_sub_cos (M := nr + 1) (by linarith))
  have hμ₂_nn : 0 ≤ μ₂ :=
    le_trans (by positivity) (four_div_sq_le_two_mul_one_sub_cos (M := 2 * nr + 1) (by linarith))
  have hlam_lo : 1 / nr ^ 2 ≤ μ₁ + μ₂ := by linarith
  have hlam_pos : 0 < μ₁ + μ₂ := lt_of_lt_of_le (by positivity) hlam_lo
  have hμ₁_hi : μ₁ ≤ Real.pi ^ 2 / nr ^ 2 := by
    refine (two_mul_one_sub_cos_le_pi_sq_div_sq (M := nr + 1)).trans ?_
    exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by nlinarith)
  have hμ₂_hi : μ₂ ≤ Real.pi ^ 2 / (4 * nr ^ 2) := by
    refine (two_mul_one_sub_cos_le_pi_sq_div_sq (M := 2 * nr + 1)).trans ?_
    exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by nlinarith)
  have hlam_hi : μ₁ + μ₂ ≤ 5 * Real.pi ^ 2 / (4 * nr ^ 2) :=
    calc μ₁ + μ₂
        ≤ Real.pi ^ 2 / nr ^ 2 + Real.pi ^ 2 / (4 * nr ^ 2) := add_le_add hμ₁_hi hμ₂_hi
      _ = 5 * Real.pi ^ 2 / (4 * nr ^ 2) := by ring
  have hinv_lo : 4 * nr ^ 2 / (5 * Real.pi ^ 2) ≤ (μ₁ + μ₂)⁻¹ := by
    rw [le_inv_comm₀ (by positivity) hlam_pos]
    exact hlam_hi.trans_eq (by have := Real.pi_ne_zero; have := hnr_pos.ne'; field_simp)
  have hgap₁ : Real.pi ^ 2 / nr ^ 2 - μ₁ ≤
      (3 * Real.pi ^ 2 + Real.pi ^ 4 / 12) / nr ^ 3 := by
    have hcub := pi_sq_div_sq_sub_le_two_mul_one_sub_cos (M := nr + 1) (by linarith)
    have hrat₁ : Real.pi ^ 2 / nr ^ 2 - Real.pi ^ 2 / (nr + 1) ^ 2 ≤
        3 * Real.pi ^ 2 / nr ^ 3 := by
      have hsub : 1 / nr ^ 2 - 1 / (nr + 1) ^ 2 ≤ 3 / nr ^ 3 := by
        rw [div_sub_div _ _ (by positivity) (by positivity),
          div_le_div_iff₀ (by positivity) (by positivity)]
        exact sub_nonneg.mp
          ((by positivity : 0 ≤ nr ^ 4 + 5 * nr ^ 3 + 3 * nr ^ 2).trans_eq (by ring))
      calc Real.pi ^ 2 / nr ^ 2 - Real.pi ^ 2 / (nr + 1) ^ 2
          = Real.pi ^ 2 * (1 / nr ^ 2 - 1 / (nr + 1) ^ 2) := by ring
        _ ≤ Real.pi ^ 2 * (3 / nr ^ 3) := mul_le_mul_of_nonneg_left hsub (sq_nonneg Real.pi)
        _ = 3 * Real.pi ^ 2 / nr ^ 3 := by ring
    have hrat₂ : Real.pi ^ 4 / (12 * (nr + 1) ^ 4) ≤ (Real.pi ^ 4 / 12) / nr ^ 3 := by
      rw [div_mul_eq_div_div]
      refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
      exact sub_nonneg.mp
        ((by positivity : 0 ≤ nr ^ 4 + 3 * nr ^ 3 + 6 * nr ^ 2 + 4 * nr + 1).trans_eq (by ring))
    rw [add_div]; linarith
  have hgap₂ : Real.pi ^ 2 / (4 * nr ^ 2) - μ₂ ≤
      (5 * Real.pi ^ 2 / 4 + Real.pi ^ 4 / 12) / nr ^ 3 := by
    have hcub := pi_sq_div_sq_sub_le_two_mul_one_sub_cos (M := 2 * nr + 1) (by linarith)
    have hrat₁ : Real.pi ^ 2 / (4 * nr ^ 2) - Real.pi ^ 2 / (2 * nr + 1) ^ 2 ≤
        (5 * Real.pi ^ 2 / 4) / nr ^ 3 := by
      have hsub : 1 / (4 * nr ^ 2) - 1 / (2 * nr + 1) ^ 2 ≤ 5 / (4 * nr ^ 3) := by
        rw [div_sub_div _ _ (by positivity) (by positivity),
          div_le_div_iff₀ (by positivity) (by positivity)]
        exact sub_nonneg.mp
          ((by positivity : 0 ≤ 64 * nr ^ 4 + 76 * nr ^ 3 + 20 * nr ^ 2).trans_eq (by ring))
      calc Real.pi ^ 2 / (4 * nr ^ 2) - Real.pi ^ 2 / (2 * nr + 1) ^ 2
          = Real.pi ^ 2 * (1 / (4 * nr ^ 2) - 1 / (2 * nr + 1) ^ 2) := by ring
        _ ≤ Real.pi ^ 2 * (5 / (4 * nr ^ 3)) :=
            mul_le_mul_of_nonneg_left hsub (sq_nonneg Real.pi)
        _ = (5 * Real.pi ^ 2 / 4) / nr ^ 3 := by ring
    have hrat₂ : Real.pi ^ 4 / (12 * (2 * nr + 1) ^ 4) ≤ (Real.pi ^ 4 / 12) / nr ^ 3 := by
      rw [div_mul_eq_div_div]
      refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
      exact sub_nonneg.mp
        ((by positivity : 0 ≤ 16 * nr ^ 4 + 31 * nr ^ 3 + 24 * nr ^ 2 + 8 * nr + 1).trans_eq
          (by ring))
    rw [add_div]; linarith
  have hinv_diff : (μ₁ + μ₂)⁻¹ - 4 * nr ^ 2 / (5 * Real.pi ^ 2) ≤
      (17 / 5 + 2 * Real.pi ^ 2 / 15) * nr := by
    have hsum_gap : 5 * Real.pi ^ 2 / (4 * nr ^ 2) - (μ₁ + μ₂) ≤
        (17 * Real.pi ^ 2 / 4 + Real.pi ^ 4 / 6) / nr ^ 3 := by
      have hsplit : 5 * Real.pi ^ 2 / (4 * nr ^ 2) - (μ₁ + μ₂) =
          (Real.pi ^ 2 / nr ^ 2 - μ₁) + (Real.pi ^ 2 / (4 * nr ^ 2) - μ₂) := by ring
      have hrhs : (3 * Real.pi ^ 2 + Real.pi ^ 4 / 12) / nr ^ 3 +
          (5 * Real.pi ^ 2 / 4 + Real.pi ^ 4 / 12) / nr ^ 3 =
          (17 * Real.pi ^ 2 / 4 + Real.pi ^ 4 / 6) / nr ^ 3 := by ring
      linarith
    have hrewrite : (μ₁ + μ₂)⁻¹ - 4 * nr ^ 2 / (5 * Real.pi ^ 2) =
        (5 * Real.pi ^ 2 / (4 * nr ^ 2) - (μ₁ + μ₂)) *
          ((μ₁ + μ₂)⁻¹ * (4 * nr ^ 2 / (5 * Real.pi ^ 2))) := by
      have := hlam_pos.ne'; have := Real.pi_ne_zero; have := hnr_pos.ne'; field_simp
    have hinv_le : (μ₁ + μ₂)⁻¹ ≤ nr ^ 2 := by
      rw [inv_le_comm₀ hlam_pos (by positivity)]
      simpa using hlam_lo
    rw [hrewrite]
    calc (5 * Real.pi ^ 2 / (4 * nr ^ 2) - (μ₁ + μ₂)) *
            ((μ₁ + μ₂)⁻¹ * (4 * nr ^ 2 / (5 * Real.pi ^ 2)))
        ≤ ((17 * Real.pi ^ 2 / 4 + Real.pi ^ 4 / 6) / nr ^ 3) *
            (nr ^ 2 * (4 * nr ^ 2 / (5 * Real.pi ^ 2))) :=
          mul_le_mul hsum_gap
            (mul_le_mul_of_nonneg_right hinv_le (by positivity))
            (by positivity) (by positivity)
      _ = (17 / 5 + 2 * Real.pi ^ 2 / 15) * nr := by
          have := Real.pi_ne_zero; have := hnr_pos.ne'; field_simp; ring
  have hlead_eq : Real.log (Fintype.card (Fin 2 → Fin n) : ℝ) /
      (2 * (threeSideGridNetwork n).spectralParam) = Real.log nr * (μ₁ + μ₂)⁻¹ := by
    rw [hlogV, hlam]; field_simp [hlam_pos.ne']
  have hlog_nn : 0 ≤ Real.log nr := Real.log_nonneg hnr1
  have hlog_le : Real.log nr ≤ nr := log_nat_le_self hn
  have hlead_lo : 4 * nr ^ 2 * Real.log nr / (5 * Real.pi ^ 2) ≤ Real.log nr * (μ₁ + μ₂)⁻¹ := by
    calc 4 * nr ^ 2 * Real.log nr / (5 * Real.pi ^ 2)
        = Real.log nr * (4 * nr ^ 2 / (5 * Real.pi ^ 2)) := by ring
      _ ≤ Real.log nr * (μ₁ + μ₂)⁻¹ := mul_le_mul_of_nonneg_left hinv_lo hlog_nn
  have hlead_hi : Real.log nr * (μ₁ + μ₂)⁻¹ - 4 * nr ^ 2 * Real.log nr / (5 * Real.pi ^ 2) ≤
      (17 / 5 + 2 * Real.pi ^ 2 / 15) * nr ^ 2 := by
    calc Real.log nr * (μ₁ + μ₂)⁻¹ - 4 * nr ^ 2 * Real.log nr / (5 * Real.pi ^ 2)
        = Real.log nr * ((μ₁ + μ₂)⁻¹ - 4 * nr ^ 2 / (5 * Real.pi ^ 2)) := by ring
      _ ≤ nr * ((17 / 5 + 2 * Real.pi ^ 2 / 15) * nr) :=
          mul_le_mul hlog_le hinv_diff (sub_nonneg.mpr hinv_lo) (by positivity)
      _ = (17 / 5 + 2 * Real.pi ^ 2 / 15) * nr ^ 2 := by ring
  have herr_lo : (boxMixConst ε ρ * (2 : ℝ)) / (2 * (threeSideGridNetwork n).spectralParam) ≤
      boxMixConst ε ρ * nr ^ 2 := by
    rw [hlam, show (boxMixConst ε ρ * (2 : ℝ)) / (2 * (μ₁ + μ₂)) =
        boxMixConst ε ρ * (μ₁ + μ₂)⁻¹ by field_simp [hlam_pos.ne']]
    have hinv_le : (μ₁ + μ₂)⁻¹ ≤ nr ^ 2 := by
      rw [inv_le_comm₀ hlam_pos (by positivity)]; simpa using hlam_lo
    exact mul_le_mul_of_nonneg_left hinv_le (boxMixConst_nonneg ε ρ)
  have herr_hi : boxMixConst ε ρ / (2 * (threeSideGridNetwork n).spectralParam) ≤
      (boxMixConst ε ρ * (2 : ℝ)) / (2 * (threeSideGridNetwork n).spectralParam) := by
    rw [hlam]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    linarith [boxMixConst_nonneg ε ρ]
  rw [sub_div] at hlo
  rw [add_div] at hhi
  rw [hlead_eq] at hlo hhi
  norm_num at hlo
  rw [threeSideGridConst_def, abs_le]
  exact ⟨by linarith, by linarith⟩

end HypercubeAsymptotics

end

end Papers.arxiv_2201_03463
