module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kusuma Priya P., Pavan Reddy M., Abhinav
   Kumar, "Spectral and Energy Efficient User Pairing for RIS-assisted Uplink NOMA Systems with
   Imperfect Phase Compensation", arXiv:2201.02129 (v1), https://arxiv.org/abs/2201.02129.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fin.Tuple.Sort
public import Papers.arxiv_2201_02129.EEPA
public import Papers.arxiv_2201_02129.Errata
public import Papers.arxiv_2201_02129.MPA
public import Papers.arxiv_2201_02129.SystemModel

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Adaptive User Pairing Algorithm (Algorithm 1) and QoS Guarantees

Formalization of Algorithm 1 and Figure 2 of
`arXiv:2201.02129v1`:

1. Sorting `G` users in descending order of effective CSI (`sortUsersByCSI γ := Tuple.sortDesc γ`)
   with `antitone_comp_sortUsersByCSI` and `strictAnti_comp_sortUsersByCSI`.
2. Pairwise multiple-access mode (`PairingMode`: `.noma α₁ α₂` vs `.oma` fallback) and per-pair
   rate evaluators (`pairStrongRate`, `pairWeakRate`, `pairSumRate`).
3. MPA and EEPA pair decision rules (`pairDecisionMPA`, `pairDecisionEEPA`, `pairDecisionEEPAExact`)
   and full `G`-user adaptive user pairing (`aupUserMode`, `aupUserRate`, `aupTotalSumRate`),
   handling both even and odd user counts `G` (keeping the middle user `k = G / 2` in OMA when
   `G` is odd).
4. Individual OMA rate dominance (`aupUserRate_ge_rateOMA_mpa`, `aupUserRate_ge_rateOMA_eepa`,
   `aupUserRate_ge_rateOMA_eepaExact`), total sum-rate dominance (`aupTotalSumRate_ge_oma_mpa`,
   `aupTotalSumRate_ge_oma_eepa`), and per-pair NOMA optimality (`aup_pair_optimal_mpa`,
   `aup_pair_optimal_eepa`).

## Main declarations

* `PairingMode`, `pairStrongRate`, `pairWeakRate`, `pairSumRate`: multiple-access mode and rates.
* `pairDecisionMPA`, `pairDecisionEEPA`, `pairDecisionEEPAExact`: per-pair scheduling decisions.
* `sortUsersByCSI`, `antitone_comp_sortUsersByCSI`, `strictAnti_comp_sortUsersByCSI`: descending
  CSI user ordering.
* `aupUserMode`, `aupUserRate`, `aupTotalSumRate`: full `G`-user adaptive user pairing schedule.
* `aupUserRate_ge_rateOMA_mpa`, `aupUserRate_ge_rateOMA_eepa`, `aupTotalSumRate_ge_oma_mpa`,
  `aupTotalSumRate_ge_oma_eepa`, `aup_pair_optimal_mpa`, `aup_pair_optimal_eepa`: QoS, sum-rate,
  and per-pair optimality guarantees.

## Source correspondence

* `main.tex`:
  - Algorithm 1: `sortUsersByCSI`, `pairDecisionMPA`, `pairDecisionEEPA`,
    `pairDecisionEEPAExact`, `aupUserMode`, `aupUserRate`, `aupTotalSumRate`.
  - Section 3.1.2 & Section 3.2.1 QoS guarantees: `aupUserRate_ge_rateOMA_mpa`,
    `aupUserRate_ge_rateOMA_eepa`, `aupTotalSumRate_ge_oma_mpa`, `aupTotalSumRate_ge_oma_eepa`,
    `aup_pair_optimal_mpa`, `aup_pair_optimal_eepa`.
-/

public section

noncomputable section

open Finset Real Set

namespace Papers.arxiv_2201_02129

/-! ### 1. Multiple-Access Mode and Pair Evaluators -/

/-- Multiple-access scheduling mode for a candidate user pair: either power-domain NOMA with
power allocation factors `(α₁, α₂)` or OMA fallback. -/
inductive PairingMode : Type
  | noma (α₁ α₂ : ℝ)
  | oma

/-- Predicate testing whether a `PairingMode` schedules NOMA. -/
def PairingMode.isNOMA : PairingMode → Bool
  | .noma _ _ => true
  | .oma => false

/-- Predicate testing whether a `PairingMode` falls back to OMA. -/
def PairingMode.isOMA : PairingMode → Bool
  | .noma _ _ => false
  | .oma => true

@[simp]
theorem PairingMode.isNOMA_noma (α₁ α₂ : ℝ) : (PairingMode.noma α₁ α₂).isNOMA = true := by rfl

@[simp]
theorem PairingMode.isNOMA_oma : PairingMode.oma.isNOMA = false := by rfl

@[simp]
theorem PairingMode.isOMA_noma (α₁ α₂ : ℝ) : (PairingMode.noma α₁ α₂).isOMA = false := by rfl

@[simp]
theorem PairingMode.isOMA_oma : PairingMode.oma.isOMA = true := by rfl

/-- Strong-user achievable rate under a `PairingMode` for pair CSIs `(γ₁, γ₂)` and phase error
`δ`. -/
def pairStrongRate (γ₁ γ₂ δ : ℝ) : PairingMode → ℝ
  | .noma α₁ α₂ => rateNOMA1 γ₁ γ₂ δ α₁ α₂
  | .oma => rateOMA γ₁ δ

/-- Weak-user achievable rate under a `PairingMode` for weak-user CSI `γ₂` and phase error `δ`. -/
def pairWeakRate (γ₂ δ : ℝ) : PairingMode → ℝ
  | .noma _ α₂ => rateNOMA2 γ₂ δ α₂
  | .oma => rateOMA γ₂ δ

/-- Pair sum rate under a `PairingMode`. -/
def pairSumRate (γ₁ γ₂ δ : ℝ) (m : PairingMode) : ℝ :=
  pairStrongRate γ₁ γ₂ δ m + pairWeakRate γ₂ δ m

@[simp]
theorem pairStrongRate_noma (γ₁ γ₂ δ α₁ α₂ : ℝ) :
    pairStrongRate γ₁ γ₂ δ (.noma α₁ α₂) = rateNOMA1 γ₁ γ₂ δ α₁ α₂ := by rfl

@[simp]
theorem pairStrongRate_oma (γ₁ γ₂ δ : ℝ) :
    pairStrongRate γ₁ γ₂ δ .oma = rateOMA γ₁ δ := by rfl

@[simp]
theorem pairWeakRate_noma (γ₂ δ α₁ α₂ : ℝ) :
    pairWeakRate γ₂ δ (.noma α₁ α₂) = rateNOMA2 γ₂ δ α₂ := by rfl

@[simp]
theorem pairWeakRate_oma (γ₂ δ : ℝ) :
    pairWeakRate γ₂ δ .oma = rateOMA γ₂ δ := by rfl

/-- Definitional equality for `pairSumRate`. -/
theorem pairSumRate_def (γ₁ γ₂ δ : ℝ) (m : PairingMode) :
    pairSumRate γ₁ γ₂ δ m = pairStrongRate γ₁ γ₂ δ m + pairWeakRate γ₂ δ m := by rfl

/-! ### 2. Per-Pair MPA and EEPA Scheduling Decisions (Algorithm 1) -/

/-- MPA pair scheduling decision (, lines 5–10): if `δ ≤ δ_ub^MPA`, pair in NOMA
with `(alpha1MPA, alpha2MPA)`; otherwise fall back to OMA. -/
def pairDecisionMPA (γ₁ γ₂ δ : ℝ) : PairingMode :=
  let r₁Bar := rateOMA γ₁ δ
  let r₂Bar := rateOMA γ₂ δ
  if δ ≤ mpaDeltaUB γ₁ r₁Bar r₂Bar then
    .noma alpha1MPA (alpha2MPA γ₁ γ₂ δ r₁Bar)
  else
    .oma

/-- Definitional equality for `pairDecisionMPA`. -/
theorem pairDecisionMPA_def (γ₁ γ₂ δ : ℝ) :
    pairDecisionMPA γ₁ γ₂ δ =
      if δ ≤ mpaDeltaUB γ₁ (rateOMA γ₁ δ) (rateOMA γ₂ δ) then
        .noma alpha1MPA (alpha2MPA γ₁ γ₂ δ (rateOMA γ₁ δ))
      else
        .oma := by rfl

/-- EEPA pair scheduling decision (, lines 11–16): when the threshold
`eepaThreshold1RHS` is well-defined (`0 < eepaThreshold1RHS`) and `δ ≤ δ_ub^EEPA`, pair in NOMA
with `(alpha1EEPA, alpha2EEPA)`; otherwise fall back to OMA. -/
def pairDecisionEEPA (γ₁ γ₂ δ : ℝ) : PairingMode :=
  let r₁Bar := rateOMA γ₁ δ
  let r₂Bar := rateOMA γ₂ δ
  if 0 < eepaThreshold1RHS γ₁ γ₂ r₁Bar ∧ δ ≤ eepaDeltaUB γ₁ γ₂ r₁Bar r₂Bar then
    .noma (alpha1EEPA γ₁ γ₂ δ r₁Bar r₂Bar) (alpha2EEPA γ₁ γ₂ δ r₁Bar r₂Bar)
  else
    .oma

/-- Definitional equality for `pairDecisionEEPA`. -/
theorem pairDecisionEEPA_def (γ₁ γ₂ δ : ℝ) :
    pairDecisionEEPA γ₁ γ₂ δ =
      let r₁Bar := rateOMA γ₁ δ
      let r₂Bar := rateOMA γ₂ δ
      if 0 < eepaThreshold1RHS γ₁ γ₂ r₁Bar ∧ δ ≤ eepaDeltaUB γ₁ γ₂ r₁Bar r₂Bar then
        .noma (alpha1EEPA γ₁ γ₂ δ r₁Bar r₂Bar) (alpha2EEPA γ₁ γ₂ δ r₁Bar r₂Bar)
      else
        .oma := by rfl

/-- Exact feasibility-based EEPA pair scheduling decision using the sharp nonemptiness criterion
`α₂^lb ≤ min{α₂^ub, 1}` (`isFeasiblePowerAlloc_nonempty_iff`): pairs in NOMA with
`(alpha1EEPA, alpha2EEPA)` whenever a feasible power allocation exists, and falls back to OMA
otherwise. -/
def pairDecisionEEPAExact (γ₁ γ₂ δ : ℝ) : PairingMode :=
  let r₁Bar := rateOMA γ₁ δ
  let r₂Bar := rateOMA γ₂ δ
  if alpha2LB γ₂ δ r₂Bar ≤ min (alpha2UB γ₁ γ₂ δ r₁Bar) 1 then
    .noma (alpha1EEPA γ₁ γ₂ δ r₁Bar r₂Bar) (alpha2EEPA γ₁ γ₂ δ r₁Bar r₂Bar)
  else
    .oma

/-- Definitional equality for `pairDecisionEEPAExact`. -/
theorem pairDecisionEEPAExact_def (γ₁ γ₂ δ : ℝ) :
    pairDecisionEEPAExact γ₁ γ₂ δ =
      let r₁Bar := rateOMA γ₁ δ
      let r₂Bar := rateOMA γ₂ δ
      if alpha2LB γ₂ δ r₂Bar ≤ min (alpha2UB γ₁ γ₂ δ r₁Bar) 1 then
        .noma (alpha1EEPA γ₁ γ₂ δ r₁Bar r₂Bar) (alpha2EEPA γ₁ γ₂ δ r₁Bar r₂Bar)
      else
        .oma := by rfl

/-- Under `0 < γ₂ < γ₁`, `δ ∈ [0, π]`, and `0 < sinc(δ)^2`, `pairDecisionMPA` guarantees at least
each user's individual OMA rate. -/
theorem pairDecisionMPA_rates_ge_oma {γ₁ γ₂ δ : ℝ} (hγ₂ : 0 < γ₂) (hγ : γ₂ < γ₁)
    (hδ : δ ∈ Set.Icc 0 π) (hs : 0 < Real.sinc δ ^ 2) :
    rateOMA γ₁ δ ≤ pairStrongRate γ₁ γ₂ δ (pairDecisionMPA γ₁ γ₂ δ) ∧
      rateOMA γ₂ δ ≤ pairWeakRate γ₂ δ (pairDecisionMPA γ₁ γ₂ δ) := by
  rw [pairDecisionMPA_def]
  split_ifs with hpair
  · have hopt := lemma1_mpa_optimal_oma hγ₂ hγ hδ hs hpair
    exact ⟨hopt.2.1, hopt.2.2.1⟩
  · exact ⟨le_rfl, le_rfl⟩

private lemma exists_sinc_sq_eq_of_mem_Icc' {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    ∃ x ∈ Set.Icc (0 : ℝ) π, Real.sinc x ^ 2 = y := by
  have hcont : ContinuousOn (fun x : ℝ ↦ Real.sinc x ^ 2) (Set.Icc 0 π) :=
    (Real.continuous_sinc.pow 2).continuousOn
  have hy : y ∈ Set.Icc ((fun x : ℝ ↦ Real.sinc x ^ 2) π) ((fun x : ℝ ↦ Real.sinc x ^ 2) 0) := by
    simpa [Real.sinc_pi, Real.sinc_zero] using And.intro hy0 hy1
  exact intermediate_value_Icc' pi_pos.le hcont hy

private lemma eepa_threshold_implies_bounds {γ₁ γ₂ δ : ℝ} (hγ₂ : 0 < γ₂) (hγ : γ₂ < γ₁)
    (hδ : δ ∈ Set.Icc 0 π) (hs : 0 < Real.sinc δ ^ 2)
    (h10 : 0 < eepaThreshold1RHS γ₁ γ₂ (rateOMA γ₁ δ))
    (hle : δ ≤ eepaDeltaUB γ₁ γ₂ (rateOMA γ₁ δ) (rateOMA γ₂ δ)) :
    alpha2LB γ₂ δ (rateOMA γ₂ δ) ≤ alpha2UB γ₁ γ₂ δ (rateOMA γ₁ δ) ∧
      alpha2LB γ₂ δ (rateOMA γ₂ δ) ≤ 1 := by
  have hγ₁ : 0 < γ₁ := hγ₂.trans hγ
  have hr₁ : 0 < rateOMA γ₁ δ := rateOMA_pos hγ₁ hs
  have hr₂ : 0 < rateOMA γ₂ δ := rateOMA_pos hγ₂ hs
  have hpow₁ : 0 < (2 : ℝ) ^ rateOMA γ₁ δ - 1 := sub_pos.mpr (one_lt_rpow one_lt_two hr₁)
  have hpow₂ : 0 < (2 : ℝ) ^ rateOMA γ₂ δ - 1 := sub_pos.mpr (one_lt_rpow one_lt_two hr₂)
  have hden_pos : 0 < γ₁ / ((2 : ℝ) ^ rateOMA γ₁ δ - 1) - γ₂ := by
    rw [eepaThreshold1RHS_def, one_div_pos] at h10
    exact h10
  have hkap : mpaKappa γ₁ γ₂ (rateOMA γ₁ δ) < 1 := by
    rw [mpaKappa_def, div_lt_one hγ₁]
    have hlt : γ₂ < γ₁ / ((2 : ℝ) ^ rateOMA γ₁ δ - 1) := sub_pos.mp hden_pos
    have hmul := (lt_div_iff₀ hpow₁).mp hlt
    linarith
  have hs_le1 : Real.sinc δ ^ 2 ≤ 1 := by
    have habs := Real.abs_sinc_le_one δ
    nlinarith [abs_nonneg (Real.sinc δ), sq_abs (Real.sinc δ)]
  have hlb_one : alpha2LB γ₂ δ (rateOMA γ₂ δ) ≤ 1 :=
    (alpha2LB_lt_one_of_rateOMA hγ₂ hs).le
  have h20 : 0 < eepaThreshold2RHS γ₂ (rateOMA γ₂ δ) := by
    rw [eepaThreshold2RHS_def]
    positivity
  have h21 : eepaThreshold2RHS γ₂ (rateOMA γ₂ δ) ≤ 1 :=
    ((alpha2LB_le_one_iff hγ₂ hs).mp hlb_one).trans hs_le1
  rcases le_or_gt (eepaThreshold1RHS γ₁ γ₂ (rateOMA γ₁ δ)) 1 with h11 | h11
  · have hfeas11 := isFeasiblePowerAlloc_one_one_of_le_eepaDeltaUB
      hγ₁ hγ₂ hs hr₁ hr₂.le hδ hkap h10 h11 h20 h21 hle
    rcases (isFeasiblePowerAlloc_iff_bounds hγ₁ hγ₂ hs hr₁ hr₂.le).mp hfeas11 with
      ⟨_, _, hlb, hlin⟩
    have hsub : 1 * mpaKappa γ₁ γ₂ (rateOMA γ₁ δ) + mpaEta γ₁ δ (rateOMA γ₁ δ) ≤ 1 := hlin
    have hub : 1 ≤ alpha2UB γ₁ γ₂ δ (rateOMA γ₁ δ) := by
      rw [alpha2UB_eq_one_sub_eta_div_kappa hγ₁.ne' hγ₂.ne' hs.ne' hpow₁.ne',
        le_div_iff₀ (by rw [mpaKappa_def]; positivity)]
      linarith
    exact ⟨hlb.trans hub, hlb_one⟩
  · have hge := eepaDeltaUB1_mem_Icc γ₁ γ₂ (rateOMA γ₁ δ)
    have hsq1 : Real.sinc (eepaDeltaUB1 γ₁ γ₂ (rateOMA γ₁ δ)) ^ 2 = 1 :=
      sinc_sq_eepaDeltaUB1_eq_one_of_one_le h11.le
    rw [eepaDeltaUB_def] at hle
    have hδ_le1 : δ ≤ eepaDeltaUB1 γ₁ γ₂ (rateOMA γ₁ δ) :=
      hle.trans (min_le_left _ _)
    have hs_δ : 0 ≤ Real.sinc δ :=
      Real.sinc_nonneg_of_abs_le_pi (abs_le.mpr ⟨by linarith [hδ.1, pi_pos], hδ.2⟩)
    have hs_u : 0 ≤ Real.sinc (eepaDeltaUB1 γ₁ γ₂ (rateOMA γ₁ δ)) :=
      Real.sinc_nonneg_of_abs_le_pi (abs_le.mpr ⟨by linarith [hge.1, pi_pos], hge.2⟩)
    have hanti := Real.strictAntiOn_sinc_Icc.antitoneOn hδ hge hδ_le1
    have hsq_ge : 1 ≤ Real.sinc δ ^ 2 := by
      have h1_le : 1 ≤ Real.sinc δ := by
        have : 1 ≤ Real.sinc (eepaDeltaUB1 γ₁ γ₂ (rateOMA γ₁ δ)) ^ 2 := hsq1.ge
        nlinarith
      nlinarith
    have hsq_eq : Real.sinc δ ^ 2 = 1 := le_antisymm hs_le1 hsq_ge
    have hthr_lt : mpaThresholdRHS γ₁ (rateOMA γ₁ δ) (rateOMA γ₂ δ) < Real.sinc δ ^ 2 := by
      rw [hsq_eq]
      exact mpaThresholdRHS_lt_one_of_rateOMA hγ₂ hγ hs
    exact ⟨(alpha2LB_le_alpha2UB_iff hγ₁ hγ₂ hs hr₁).mpr hthr_lt.le, hlb_one⟩

/-- Under `0 < γ₂ < γ₁`, `δ ∈ [0, π]`, and `0 < sinc(δ)^2`, `pairDecisionEEPA` guarantees at
least each user's individual OMA rate. -/
theorem pairDecisionEEPA_rates_ge_oma {γ₁ γ₂ δ : ℝ} (hγ₂ : 0 < γ₂) (hγ : γ₂ < γ₁)
    (hδ : δ ∈ Set.Icc 0 π) (hs : 0 < Real.sinc δ ^ 2) :
    rateOMA γ₁ δ ≤ pairStrongRate γ₁ γ₂ δ (pairDecisionEEPA γ₁ γ₂ δ) ∧
      rateOMA γ₂ δ ≤ pairWeakRate γ₂ δ (pairDecisionEEPA γ₁ γ₂ δ) := by
  rw [pairDecisionEEPA_def]
  dsimp only
  split_ifs with hcond
  · have hγ₁ : 0 < γ₁ := hγ₂.trans hγ
    have hr₁ : 0 < rateOMA γ₁ δ := rateOMA_pos hγ₁ hs
    have hr₂ : 0 ≤ rateOMA γ₂ δ := (rateOMA_pos hγ₂ hs).le
    have hb := eepa_threshold_implies_bounds hγ₂ hγ hδ hs hcond.1 hcond.2
    have hfeas := isFeasiblePowerAlloc_eepa hγ₁ hγ₂ hγ.ne' hs hr₁ hr₂ hb.1 hb.2
    rcases (isFeasiblePowerAlloc_iff _ _ _ _ _ _ _).mp hfeas with ⟨_, _, _, _, hR₁, hR₂⟩
    exact ⟨hR₁, hR₂⟩
  · exact ⟨le_rfl, le_rfl⟩

/-- Under `0 < γ₂ < γ₁` and `0 < sinc(δ)^2`, `pairDecisionEEPAExact` guarantees at least each
user's individual OMA rate. -/
theorem pairDecisionEEPAExact_rates_ge_oma {γ₁ γ₂ δ : ℝ} (hγ₂ : 0 < γ₂) (hγ : γ₂ < γ₁)
    (hs : 0 < Real.sinc δ ^ 2) :
    rateOMA γ₁ δ ≤ pairStrongRate γ₁ γ₂ δ (pairDecisionEEPAExact γ₁ γ₂ δ) ∧
      rateOMA γ₂ δ ≤ pairWeakRate γ₂ δ (pairDecisionEEPAExact γ₁ γ₂ δ) := by
  rw [pairDecisionEEPAExact_def]
  dsimp only
  split_ifs with hmin
  · have hγ₁ : 0 < γ₁ := hγ₂.trans hγ
    have hr₁ : 0 < rateOMA γ₁ δ := rateOMA_pos hγ₁ hs
    have hr₂ : 0 ≤ rateOMA γ₂ δ := (rateOMA_pos hγ₂ hs).le
    have hfeas := isFeasiblePowerAlloc_eepa hγ₁ hγ₂ hγ.ne' hs hr₁ hr₂
      (hmin.trans (min_le_left _ _)) (hmin.trans (min_le_right _ _))
    rcases (isFeasiblePowerAlloc_iff _ _ _ _ _ _ _).mp hfeas with ⟨_, _, _, _, hR₁, hR₂⟩
    exact ⟨hR₁, hR₂⟩
  · exact ⟨le_rfl, le_rfl⟩

/-! ### 3. Descending CSI Ordering and Full `G`-User Adaptive User Pairing -/

/-- Permutation sorting `G` users in descending order of effective CSI (,
line 1). -/
def sortUsersByCSI {G : ℕ} (γ : Fin G → ℝ) : Equiv.Perm (Fin G) :=
  Tuple.sortDesc γ

/-- Definitional equality for `sortUsersByCSI`. -/
theorem sortUsersByCSI_def {G : ℕ} (γ : Fin G → ℝ) :
    sortUsersByCSI γ = Tuple.sortDesc γ := by rfl

/-- The sorted user CSIs `γ ∘ sortUsersByCSI γ` are antitone (non-increasing). -/
theorem antitone_comp_sortUsersByCSI {G : ℕ} (γ : Fin G → ℝ) :
    Antitone (γ ∘ sortUsersByCSI γ) :=
  Tuple.antitone_sortDesc γ

/-- When user CSIs are pairwise distinct (`Function.Injective γ`), the sorted user CSIs
`γ ∘ sortUsersByCSI γ` are strictly decreasing. -/
theorem strictAnti_comp_sortUsersByCSI {G : ℕ} {γ : Fin G → ℝ} (hinj : Function.Injective γ) :
    StrictAnti (γ ∘ sortUsersByCSI γ) :=
  (antitone_comp_sortUsersByCSI γ).strictAnti_of_injective
    (hinj.comp (sortUsersByCSI γ).injective)

/-- Per-user scheduling mode produced by Algorithm 1 for sorted user index
`k : Fin G`:
- Strong users (`k.val < G / 2`) are paired with weak users `G - 1 - k.val` using `decidePair`;
- Weak users (`G - 1 - k.val < G / 2`) are paired with strong users `G - 1 - k.val`;
- When `G` is odd, the unmatched median user (`k.val = G / 2`) is scheduled in `.oma`. -/
def aupUserMode {G : ℕ} (γ : Fin G → ℝ) (δ : ℝ)
    (decidePair : ℝ → ℝ → ℝ → PairingMode) (k : Fin G) : PairingMode :=
  let γs := γ ∘ sortUsersByCSI γ
  if h₁ : k.val < G / 2 then
    decidePair (γs k) (γs ⟨G - 1 - k.val, by omega⟩) δ
  else if h₂ : G - 1 - k.val < G / 2 then
    decidePair (γs ⟨G - 1 - k.val, by omega⟩) (γs k) δ
  else
    .oma

/-- Per-user achievable data rate produced by Algorithm 1 at sorted user
position `k : Fin G`. -/
def aupUserRate {G : ℕ} (γ : Fin G → ℝ) (δ : ℝ)
    (decidePair : ℝ → ℝ → ℝ → PairingMode) (k : Fin G) : ℝ :=
  let γs := γ ∘ sortUsersByCSI γ
  if h₁ : k.val < G / 2 then
    pairStrongRate (γs k) (γs ⟨G - 1 - k.val, by omega⟩) δ
      (decidePair (γs k) (γs ⟨G - 1 - k.val, by omega⟩) δ)
  else if h₂ : G - 1 - k.val < G / 2 then
    pairWeakRate (γs k) δ
      (decidePair (γs ⟨G - 1 - k.val, by omega⟩) (γs k) δ)
  else
    rateOMA (γs k) δ

/-- Total achievable sum rate across all `G` users under Algorithm 1. -/
def aupTotalSumRate {G : ℕ} (γ : Fin G → ℝ) (δ : ℝ)
    (decidePair : ℝ → ℝ → ℝ → PairingMode) : ℝ :=
  ∑ k : Fin G, aupUserRate γ δ decidePair k

private lemma aupUserRate_ge_rateOMA_of_pair_ge {G : ℕ} {γ : Fin G → ℝ} {δ : ℝ}
    (hγ_pos : ∀ i, 0 < γ i) (hinj : Function.Injective γ)
    {decidePair : ℝ → ℝ → ℝ → PairingMode}
    (hpair : ∀ γ₁ γ₂ : ℝ, 0 < γ₂ → γ₂ < γ₁ →
      rateOMA γ₁ δ ≤ pairStrongRate γ₁ γ₂ δ (decidePair γ₁ γ₂ δ) ∧
      rateOMA γ₂ δ ≤ pairWeakRate γ₂ δ (decidePair γ₁ γ₂ δ))
    (k : Fin G) :
    rateOMA ((γ ∘ sortUsersByCSI γ) k) δ ≤ aupUserRate γ δ decidePair k := by
  have hanti := strictAnti_comp_sortUsersByCSI hinj
  dsimp only [aupUserRate]
  split_ifs with h₁ h₂
  · let partner : Fin G := ⟨G - 1 - k.val, by omega⟩
    have hlt : k < partner := by
      change k.val < G - 1 - k.val
      omega
    exact (hpair _ _ (hγ_pos _) (hanti hlt)).1
  · let partner : Fin G := ⟨G - 1 - k.val, by omega⟩
    have hlt : partner < k := by
      change G - 1 - k.val < k.val
      omega
    exact (hpair _ _ (hγ_pos _) (hanti hlt)).2
  · exact le_rfl

/-- **Algorithm 1 Individual QoS Guarantee (MPA)**: for `G` users with distinct positive CSIs,
every user achieves at least its individual OMA rate under MPA adaptive user pairing. -/
theorem aupUserRate_ge_rateOMA_mpa {G : ℕ} {γ : Fin G → ℝ} {δ : ℝ}
    (hγ_pos : ∀ i, 0 < γ i) (hinj : Function.Injective γ)
    (hδ : δ ∈ Set.Icc 0 π) (hs : 0 < Real.sinc δ ^ 2) (k : Fin G) :
    rateOMA ((γ ∘ sortUsersByCSI γ) k) δ ≤ aupUserRate γ δ pairDecisionMPA k :=
  aupUserRate_ge_rateOMA_of_pair_ge hγ_pos hinj
    (fun _ _ hγ₂ hγ ↦ pairDecisionMPA_rates_ge_oma hγ₂ hγ hδ hs) k

/-- **Algorithm 1 Individual QoS Guarantee (EEPA)**: for `G` users with distinct positive CSIs,
every user achieves at least its individual OMA rate under EEPA adaptive user pairing. -/
theorem aupUserRate_ge_rateOMA_eepa {G : ℕ} {γ : Fin G → ℝ} {δ : ℝ}
    (hγ_pos : ∀ i, 0 < γ i) (hinj : Function.Injective γ)
    (hδ : δ ∈ Set.Icc 0 π) (hs : 0 < Real.sinc δ ^ 2) (k : Fin G) :
    rateOMA ((γ ∘ sortUsersByCSI γ) k) δ ≤ aupUserRate γ δ pairDecisionEEPA k :=
  aupUserRate_ge_rateOMA_of_pair_ge hγ_pos hinj
    (fun _ _ hγ₂ hγ ↦ pairDecisionEEPA_rates_ge_oma hγ₂ hγ hδ hs) k

/-- **Algorithm 1 Individual QoS Guarantee (Exact-feasibility EEPA)**: for `G` users with distinct
positive CSIs, every user achieves at least its individual OMA rate under exact-feasibility EEPA
adaptive user pairing. -/
theorem aupUserRate_ge_rateOMA_eepaExact {G : ℕ} {γ : Fin G → ℝ} {δ : ℝ}
    (hγ_pos : ∀ i, 0 < γ i) (hinj : Function.Injective γ)
    (hs : 0 < Real.sinc δ ^ 2) (k : Fin G) :
    rateOMA ((γ ∘ sortUsersByCSI γ) k) δ ≤ aupUserRate γ δ pairDecisionEEPAExact k :=
  aupUserRate_ge_rateOMA_of_pair_ge hγ_pos hinj
    (fun _ _ hγ₂ hγ ↦ pairDecisionEEPAExact_rates_ge_oma hγ₂ hγ hs) k

/-- **Algorithm 1 Total Sum-Rate Guarantee (MPA)**: total achievable rate across all `G` users is
at least the total OMA rate `∑ k, rateOMA (γ k) δ`. -/
theorem aupTotalSumRate_ge_oma_mpa {G : ℕ} {γ : Fin G → ℝ} {δ : ℝ}
    (hγ_pos : ∀ i, 0 < γ i) (hinj : Function.Injective γ)
    (hδ : δ ∈ Set.Icc 0 π) (hs : 0 < Real.sinc δ ^ 2) :
    ∑ k : Fin G, rateOMA (γ k) δ ≤ aupTotalSumRate γ δ pairDecisionMPA := by
  have hperm : ∑ k : Fin G, rateOMA ((γ ∘ sortUsersByCSI γ) k) δ =
      ∑ k : Fin G, rateOMA (γ k) δ :=
    Equiv.sum_comp (sortUsersByCSI γ) (fun i ↦ rateOMA (γ i) δ)
  rw [← hperm, aupTotalSumRate]
  exact Finset.sum_le_sum fun k _ ↦ aupUserRate_ge_rateOMA_mpa hγ_pos hinj hδ hs k

/-- **Algorithm 1 Total Sum-Rate Guarantee (EEPA)**: total achievable rate across all `G` users is
at least the total OMA rate `∑ k, rateOMA (γ k) δ`. -/
theorem aupTotalSumRate_ge_oma_eepa {G : ℕ} {γ : Fin G → ℝ} {δ : ℝ}
    (hγ_pos : ∀ i, 0 < γ i) (hinj : Function.Injective γ)
    (hδ : δ ∈ Set.Icc 0 π) (hs : 0 < Real.sinc δ ^ 2) :
    ∑ k : Fin G, rateOMA (γ k) δ ≤ aupTotalSumRate γ δ pairDecisionEEPA := by
  have hperm : ∑ k : Fin G, rateOMA ((γ ∘ sortUsersByCSI γ) k) δ =
      ∑ k : Fin G, rateOMA (γ k) δ :=
    Equiv.sum_comp (sortUsersByCSI γ) (fun i ↦ rateOMA (γ i) δ)
  rw [← hperm, aupTotalSumRate]
  exact Finset.sum_le_sum fun k _ ↦ aupUserRate_ge_rateOMA_eepa hγ_pos hinj hδ hs k

/-! ### 4. Per-Pair NOMA Optimality in Algorithm 1 -/

/-- Whenever Algorithm 1 with MPA schedules pair `(j, G - 1 - j)` (`j < G / 2`) in NOMA, the
assigned power allocation `(α₁, α₂)` uniquely maximizes `asrNOMA` over all feasible power
allocations achieving at least the pair's OMA rates. -/
theorem aup_pair_optimal_mpa {G : ℕ} {γ : Fin G → ℝ} {δ : ℝ}
    (hγ_pos : ∀ i, 0 < γ i) (hinj : Function.Injective γ)
    (hδ : δ ∈ Set.Icc 0 π) (hs : 0 < Real.sinc δ ^ 2)
    (j : Fin G) (hj : j.val < G / 2) {α₁ α₂ : ℝ}
    (hmode : aupUserMode γ δ pairDecisionMPA j = .noma α₁ α₂) :
    let γs := γ ∘ sortUsersByCSI γ
    let γ₁ := γs j
    let γ₂ := γs ⟨G - 1 - j.val, by omega⟩
    let r₁Bar := rateOMA γ₁ δ
    let r₂Bar := rateOMA γ₂ δ
    IsFeasiblePowerAlloc γ₁ γ₂ δ r₁Bar r₂Bar α₁ α₂ ∧
      ∀ β₁ β₂ : ℝ, IsFeasiblePowerAlloc γ₁ γ₂ δ r₁Bar r₂Bar β₁ β₂ →
        asrNOMA γ₁ γ₂ δ β₁ β₂ ≤ asrNOMA γ₁ γ₂ δ α₁ α₂ ∧
          ((β₁, β₂) ≠ (α₁, α₂) → asrNOMA γ₁ γ₂ δ β₁ β₂ < asrNOMA γ₁ γ₂ δ α₁ α₂) := by
  intro γs γ₁ γ₂ r₁Bar r₂Bar
  have hanti := strictAnti_comp_sortUsersByCSI hinj
  have hlt : j < ⟨G - 1 - j.val, by omega⟩ := by
    change j.val < G - 1 - j.val
    omega
  have hγ : γ₂ < γ₁ := hanti hlt
  have hγ₂ : 0 < γ₂ := hγ_pos _
  simp only [aupUserMode, hj, ↓reduceDIte, pairDecisionMPA_def] at hmode
  split_ifs at hmode with hpair
  cases hmode
  have hopt := lemma1_mpa_optimal_oma hγ₂ hγ hδ hs hpair
  exact ⟨hopt.1, hopt.2.2.2⟩

/-- Whenever Algorithm 1 with EEPA schedules pair `(j, G - 1 - j)` (`j < G / 2`) in NOMA, the
assigned power allocation `(α₁, α₂)` uniquely maximizes `eeNOMA` over all feasible power
allocations achieving at least the pair's OMA rates. -/
theorem aup_pair_optimal_eepa {G : ℕ} {γ : Fin G → ℝ} {δ : ℝ}
    (hγ_pos : ∀ i, 0 < γ i) (hinj : Function.Injective γ)
    (hδ : δ ∈ Set.Icc 0 π) (hs : 0 < Real.sinc δ ^ 2)
    (j : Fin G) (hj : j.val < G / 2) {α₁ α₂ : ℝ}
    (hmode : aupUserMode γ δ pairDecisionEEPA j = .noma α₁ α₂) :
    let γs := γ ∘ sortUsersByCSI γ
    let γ₁ := γs j
    let γ₂ := γs ⟨G - 1 - j.val, by omega⟩
    let r₁Bar := rateOMA γ₁ δ
    let r₂Bar := rateOMA γ₂ δ
    IsFeasiblePowerAlloc γ₁ γ₂ δ r₁Bar r₂Bar α₁ α₂ ∧
      ∀ β₁ β₂ : ℝ, IsFeasiblePowerAlloc γ₁ γ₂ δ r₁Bar r₂Bar β₁ β₂ →
        eeNOMA γ₁ γ₂ δ β₁ β₂ ≤ eeNOMA γ₁ γ₂ δ α₁ α₂ ∧
          ((β₁, β₂) ≠ (α₁, α₂) → eeNOMA γ₁ γ₂ δ β₁ β₂ < eeNOMA γ₁ γ₂ δ α₁ α₂) := by
  intro γs γ₁ γ₂ r₁Bar r₂Bar
  have hanti := strictAnti_comp_sortUsersByCSI hinj
  have hlt : j < ⟨G - 1 - j.val, by omega⟩ := by
    change j.val < G - 1 - j.val
    omega
  have hγ : γ₂ < γ₁ := hanti hlt
  have hγ₂ : 0 < γ₂ := hγ_pos _
  have hγ₁ : 0 < γ₁ := hγ₂.trans hγ
  have hr₁ : 0 < r₁Bar := rateOMA_pos hγ₁ hs
  have hr₂ : 0 ≤ r₂Bar := (rateOMA_pos hγ₂ hs).le
  simp only [aupUserMode, hj, ↓reduceDIte, pairDecisionEEPA_def] at hmode
  split_ifs at hmode with hcond
  cases hmode
  have hb := eepa_threshold_implies_bounds hγ₂ hγ hδ hs hcond.1 hcond.2
  have hmax := isMaxOn_eeNOMA_eepa hγ₁ hγ₂ hγ.ne' hs hr₁ hr₂ hb.1 hb.2
  refine ⟨isFeasiblePowerAlloc_eepa hγ₁ hγ₂ hγ.ne' hs hr₁ hr₂ hb.1 hb.2, fun β₁ β₂ hf ↦ ?_⟩
  have hf_mem : (β₁, β₂) ∈ feasibleSet γ₁ γ₂ δ r₁Bar r₂Bar :=
    (mem_feasibleSet γ₁ γ₂ δ r₁Bar r₂Bar (β₁, β₂)).mpr hf
  refine ⟨hmax hf_mem, fun hne ↦ ?_⟩
  exact eepa_strict_unique hγ₁ hγ₂ hγ.ne' hs hr₁ hr₂ hb.1 hb.2 hf hne

end Papers.arxiv_2201_02129

end
