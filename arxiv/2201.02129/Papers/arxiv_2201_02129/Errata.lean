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

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Mathlib.Data.Set.Basic
public import Papers.arxiv_2201_02129.MPA
public import Papers.arxiv_2201_02129.SystemModel

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Counterexamples and Sharp Feasibility/Pairing Bounds

Formalization of genuine-carrier counterexamples and sharp bounds for three mathematical
points in `arXiv:2201.02129v1` under the standing assumptions `0 < γ₂ < γ₁`, `δ ∈ [0, π)`,
and `R̄ᵢ = Rᵢ^OMA`, proved under standard Lean axioms:

1. **EEPA User-Pairing Criterion (Section III-B.1, Eqs. (39)–(40))**:
   Setting `α₂ = 1` in the strong-user rate constraint leads to the threshold
   `sinc(δ_{UB₁})^2 = 1 / (γ₁ / (2^{R̄₁} - 1) - γ₂)` and the claim that users are paired in
   NOMA if and only if `δ ≤ min{δ_{UB₁}, δ_{UB₂}}`. At `γ₁ = 10`, `γ₂ = 5`, `δ = 0`, and
   `R̄ᵢ = Rᵢ^OMA`, the denominator `γ₁ / (2^{R̄₁} - 1) - γ₂ = √11 - 4 < 0`, so `δ_{UB₁}` does
   not exist in `ℝ`, yet the feasible power allocation set is nonempty
   (`erratum_eepa_criterion_counterexample`). The exact nonemptiness criterion is
   `α₂^lb ≤ min{α₂^ub, 1}` (`isFeasiblePowerAlloc_nonempty_iff`).
2. **Lemma 1 KKT Uncapped Conclusion (Section III-A, Proof of Lemma 1)**:
   The KKT case summary writes `(α₁, α₂) = (1, α₂^ub)` without repeating the `min{α₂^ub, 1}` cap
   of Eq. (24). At `γ₁ = 10`, `γ₂ = 1`, `δ = 0`, and `R̄ᵢ = Rᵢ^OMA`, we have
   `1 < α₂^ub` so `(1, α₂^ub)` violates `α₂ ≤ 1`, whereas `(alpha1MPA, alpha2MPA) = (1, 1)` is
   feasible and uniquely optimal (`erratum_lemma1_uncapped_counterexample`).
3. **Algorithm 1 Odd-`G` Loop Guard (Algorithm 1)**:
   In 1-based user indexing `i ∈ [1, G]`, the loop condition `i < G / 2 + 1` (with real division)
   admits `i = (G + 1) / 2` when `G` is odd (e.g., `G = 3`, `i = 2`), pairing user `2` with
   `G - i + 1 = 2` (`erratum_alg1_odd_users_self_pair`). The exact distinct-user bounds are
   `(i : ℝ) < ((G : ℝ) + 1) / 2` in 1-based indexing and `j < G / 2` in 0-based indexing
   (`alg1_distinct_pairing_bounds`).

## Main declarations

* `erratum_eepa_criterion_counterexample`: counterexample to the EEPA `δ_{UB₁}` pairing criterion.
* `isFeasiblePowerAlloc_nonempty_iff`: sharp necessary and sufficient condition for nonempty
  feasible power allocations.
* `erratum_lemma1_uncapped_counterexample`: counterexample showing `(1, α₂^ub)` can exceed `1`
  while `(1, min{α₂^ub, 1}) = (1, 1)` is feasible and uniquely optimal.
* `erratum_alg1_odd_users_self_pair`, `alg1_distinct_pairing_bounds`: odd-`G` self-pairing
  counterexample and exact distinct-user pairing bounds for Algorithm 1.

## Source correspondence

* `main.tex`:
  - Section III-B.1 (Eqs. (39)–(40)):
    `erratum_eepa_criterion_counterexample`, `isFeasiblePowerAlloc_nonempty_iff`.
  - Section III-A (Eq. (24), Proof of Lemma 1):
    `erratum_lemma1_uncapped_counterexample`.
  - Algorithm 1: `erratum_alg1_odd_users_self_pair`,
    `alg1_distinct_pairing_bounds`.
-/

public section

noncomputable section

open Real Set

namespace Papers.arxiv_2201_02129

private lemma two_rpow_rateOMA_zero {γ : ℝ} (hγ : 0 ≤ γ) :
    (2 : ℝ) ^ rateOMA γ 0 = Real.sqrt (1 + γ) := by
  have hpos : 0 < 1 + γ := by positivity
  rw [rateOMA_def, sinrOMA_def, Real.sinc_zero, one_pow, mul_one, mul_comm (1 / 2 : ℝ),
    Real.rpow_mul two_pos.le, Real.rpow_logb two_pos one_lt_two.ne' hpos, ← Real.sqrt_eq_rpow]

/-! ### 1. EEPA User-Pairing Criterion Counterexample and Sharp Repair -/

/-- Counterexample to the EEPA user-pairing criterion in Section III-B.1 (Eqs. (39)–(40)):
for `γ₁ = 10`, `γ₂ = 5`, `δ = 0`, and OMA rate targets `R̄ᵢ = Rᵢ^OMA`,
the denominator `γ₁ / (2^{R̄₁} - 1) - γ₂` is strictly negative (`√11 - 4 < 0`), so no real
`δ_{UB₁}` satisfies `sinc(δ_{UB₁})^2 = 1 / (γ₁ / (2^{R̄₁} - 1) - γ₂)`, even though the feasible
power allocation set is nonempty and witnessed by `(alpha1MPA, alpha2MPA γ₁ γ₂ 0 R̄₁)`. -/
theorem erratum_eepa_criterion_counterexample :
    let γ₁ : ℝ := 10
    let γ₂ : ℝ := 5
    let δ : ℝ := 0
    let r₁Bar : ℝ := rateOMA γ₁ δ
    let r₂Bar : ℝ := rateOMA γ₂ δ
    0 < γ₂ ∧ γ₂ < γ₁ ∧ δ ∈ Set.Icc 0 π ∧
      γ₁ / ((2 : ℝ) ^ r₁Bar - 1) - γ₂ < 0 ∧
      (∀ x : ℝ, Real.sinc x ^ 2 ≠ 1 / (γ₁ / ((2 : ℝ) ^ r₁Bar - 1) - γ₂)) ∧
      IsFeasiblePowerAlloc γ₁ γ₂ δ r₁Bar r₂Bar alpha1MPA (alpha2MPA γ₁ γ₂ δ r₁Bar) ∧
      {p : ℝ × ℝ | IsFeasiblePowerAlloc γ₁ γ₂ δ r₁Bar r₂Bar p.1 p.2}.Nonempty := by
  intro γ₁ γ₂ δ r₁Bar r₂Bar
  have hγ₂ : 0 < γ₂ := by norm_num [γ₂]
  have hγ : γ₂ < γ₁ := by norm_num [γ₁, γ₂]
  have hγ₁ : 0 < γ₁ := hγ₂.trans hγ
  have hδ : δ ∈ Set.Icc 0 π := ⟨by norm_num [δ], pi_pos.le⟩
  have hs : 0 < Real.sinc δ ^ 2 := by simp [δ]
  have hpow₁ : (2 : ℝ) ^ r₁Bar = Real.sqrt 11 := by
    dsimp only [r₁Bar, δ]
    rw [two_rpow_rateOMA_zero hγ₁.le]
    norm_num [γ₁]
  have hsq11 : Real.sqrt 11 * Real.sqrt 11 = 11 := Real.mul_self_sqrt (by norm_num)
  have hsqrt11_gt : 1 < Real.sqrt 11 := by
    rw [Real.lt_sqrt zero_le_one]
    norm_num
  have hsqrt11_lt : Real.sqrt 11 < 4 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hden_neg : γ₁ / ((2 : ℝ) ^ r₁Bar - 1) - γ₂ < 0 := by
    rw [hpow₁]
    have hsub_pos : 0 < Real.sqrt 11 - 1 := sub_pos.mpr hsqrt11_gt
    have hdiv : (10 : ℝ) / (Real.sqrt 11 - 1) = Real.sqrt 11 + 1 := by
      rw [div_eq_iff hsub_pos.ne']
      nlinarith
    dsimp only [γ₁, γ₂]
    linarith
  have hno_root : ∀ x : ℝ, Real.sinc x ^ 2 ≠ 1 / (γ₁ / ((2 : ℝ) ^ r₁Bar - 1) - γ₂) := by
    intro x hx
    have hnonneg : 0 ≤ Real.sinc x ^ 2 := sq_nonneg _
    have hneg : 1 / (γ₁ / ((2 : ℝ) ^ r₁Bar - 1) - γ₂) < 0 := one_div_neg.mpr hden_neg
    linarith
  have hthr_pos : 0 < mpaThresholdRHS γ₁ r₁Bar r₂Bar :=
    mpaThresholdRHS_pos_of_rateOMA hγ₁ hs
  have hthr_lt : mpaThresholdRHS γ₁ r₁Bar r₂Bar < 1 :=
    mpaThresholdRHS_lt_one_of_rateOMA hγ₂ hγ hs
  have hpair : δ ≤ mpaDeltaUB γ₁ r₁Bar r₂Bar :=
    (delta_le_mpaDeltaUB_iff hδ hthr_pos hthr_lt.le).mpr (by simpa [δ] using hthr_lt.le)
  have hfeas := (lemma1_mpa_optimal_oma hγ₂ hγ hδ hs hpair).1
  exact ⟨hγ₂, hγ, hδ, hden_neg, hno_root, hfeas, ⟨(alpha1MPA, alpha2MPA γ₁ γ₂ δ r₁Bar), hfeas⟩⟩

/-- Sharp necessary and sufficient condition for nonemptiness of the feasible uplink NOMA power
allocation set under positive CSI and target rates (`0 < γ₁`, `0 < γ₂`, `0 < sinc(δ)^2`,
`0 < r₁Bar`, `0 ≤ r₂Bar`): a feasible pair `(α₁, α₂)` exists if and only if
`α₂^lb ≤ min{α₂^ub, 1}`. -/
theorem isFeasiblePowerAlloc_nonempty_iff {γ₁ γ₂ δ r₁Bar r₂Bar : ℝ} (hγ₁ : 0 < γ₁)
    (hγ₂ : 0 < γ₂) (hs : 0 < Real.sinc δ ^ 2) (hr₁ : 0 < r₁Bar) (hr₂ : 0 ≤ r₂Bar) :
    {p : ℝ × ℝ | IsFeasiblePowerAlloc γ₁ γ₂ δ r₁Bar r₂Bar p.1 p.2}.Nonempty ↔
      alpha2LB γ₂ δ r₂Bar ≤ min (alpha2UB γ₁ γ₂ δ r₁Bar) 1 := by
  constructor
  · rintro ⟨⟨α₁, α₂⟩, hp⟩
    rcases (isFeasiblePowerAlloc_iff_bounds hγ₁ hγ₂ hs hr₁ hr₂).mp hp with
      ⟨hα₁_le, hα₂_le, hlb, hlin⟩
    have hpow₁ : 0 < (2 : ℝ) ^ r₁Bar - 1 := sub_pos.mpr (one_lt_rpow one_lt_two hr₁)
    have hkap_pos : 0 < mpaKappa γ₁ γ₂ r₁Bar := by
      rw [mpaKappa_def]
      positivity
    have hsub : α₂ * mpaKappa γ₁ γ₂ r₁Bar + mpaEta γ₁ δ r₁Bar ≤ 1 := hlin.trans hα₁_le
    have hub : α₂ ≤ alpha2UB γ₁ γ₂ δ r₁Bar := by
      rw [alpha2UB_eq_one_sub_eta_div_kappa hγ₁.ne' hγ₂.ne' hs.ne' hpow₁.ne',
        le_div_iff₀ hkap_pos]
      linarith
    exact le_min (hlb.trans hub) (hlb.trans hα₂_le)
  · intro hmin
    have hlb_ub : alpha2LB γ₂ δ r₂Bar ≤ alpha2UB γ₁ γ₂ δ r₁Bar := hmin.trans (min_le_left _ _)
    have hlb_one : alpha2LB γ₂ δ r₂Bar ≤ 1 := hmin.trans (min_le_right _ _)
    exact ⟨(alpha1MPA, alpha2MPA γ₁ γ₂ δ r₁Bar),
      isFeasiblePowerAlloc_mpa hγ₁ hγ₂ hs hr₁ hr₂ hlb_ub hlb_one⟩

/-! ### 2. Lemma 1 KKT Uncapped Conclusion Counterexample -/

/-- Counterexample to the uncapped KKT conclusion `(α₁, α₂) = (1, α₂^ub)` in the proof of Lemma 1
(Section III-A): for `γ₁ = 10`, `γ₂ = 1`, `δ = 0`, and `R̄ᵢ = Rᵢ^OMA`, we have
`1 < α₂^ub`, so `(1, α₂^ub)` violates `α₂ ≤ 1`, whereas the capped allocation
`(alpha1MPA, alpha2MPA γ₁ γ₂ 0 R̄₁) = (1, 1)` of Eqs. (23)–(24) is
feasible and uniquely maximizes `asrNOMA`. -/
theorem erratum_lemma1_uncapped_counterexample :
    let γ₁ : ℝ := 10
    let γ₂ : ℝ := 1
    let δ : ℝ := 0
    let r₁Bar : ℝ := rateOMA γ₁ δ
    let r₂Bar : ℝ := rateOMA γ₂ δ
    0 < γ₂ ∧ γ₂ < γ₁ ∧ δ ∈ Set.Icc 0 π ∧
      1 < alpha2UB γ₁ γ₂ δ r₁Bar ∧
      ¬ IsFeasiblePowerAlloc γ₁ γ₂ δ r₁Bar r₂Bar 1 (alpha2UB γ₁ γ₂ δ r₁Bar) ∧
      (alpha1MPA, alpha2MPA γ₁ γ₂ δ r₁Bar) = (1, 1) ∧
      IsFeasiblePowerAlloc γ₁ γ₂ δ r₁Bar r₂Bar alpha1MPA (alpha2MPA γ₁ γ₂ δ r₁Bar) ∧
      ∀ α₁ α₂ : ℝ, IsFeasiblePowerAlloc γ₁ γ₂ δ r₁Bar r₂Bar α₁ α₂ →
        asrNOMA γ₁ γ₂ δ α₁ α₂ ≤ asrNOMA γ₁ γ₂ δ alpha1MPA (alpha2MPA γ₁ γ₂ δ r₁Bar) ∧
          ((α₁, α₂) ≠ (alpha1MPA, alpha2MPA γ₁ γ₂ δ r₁Bar) →
            asrNOMA γ₁ γ₂ δ α₁ α₂ < asrNOMA γ₁ γ₂ δ alpha1MPA (alpha2MPA γ₁ γ₂ δ r₁Bar)) := by
  intro γ₁ γ₂ δ r₁Bar r₂Bar
  have hγ₂ : 0 < γ₂ := by norm_num [γ₂]
  have hγ : γ₂ < γ₁ := by norm_num [γ₁, γ₂]
  have hγ₁ : 0 < γ₁ := hγ₂.trans hγ
  have hδ : δ ∈ Set.Icc 0 π := ⟨by norm_num [δ], pi_pos.le⟩
  have hs : 0 < Real.sinc δ ^ 2 := by simp [δ]
  have hpow₁ : (2 : ℝ) ^ r₁Bar = Real.sqrt 11 := by
    dsimp only [r₁Bar, δ]
    rw [two_rpow_rateOMA_zero hγ₁.le]
    norm_num [γ₁]
  have hsqrt11_gt : 1 < Real.sqrt 11 := by
    rw [Real.lt_sqrt zero_le_one]
    norm_num
  have hsqrt11_lt : Real.sqrt 11 < 6 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hub_gt : 1 < alpha2UB γ₁ γ₂ δ r₁Bar := by
    rw [alpha2UB_def, hpow₁]
    have hsub_pos : 0 < Real.sqrt 11 - 1 := sub_pos.mpr hsqrt11_gt
    dsimp only [γ₁, γ₂, δ]
    rw [Real.sinc_zero, one_pow, one_mul, mul_one, one_mul, one_lt_div hsub_pos]
    linarith
  have hnot_feas : ¬ IsFeasiblePowerAlloc γ₁ γ₂ δ r₁Bar r₂Bar 1 (alpha2UB γ₁ γ₂ δ r₁Bar) := by
    rw [isFeasiblePowerAlloc_iff]
    rintro ⟨_, _, _, hle, _, _⟩
    linarith
  have hmpa_eq : (alpha1MPA, alpha2MPA γ₁ γ₂ δ r₁Bar) = (1, 1) := by
    rw [alpha1MPA_def, alpha2MPA_def, min_eq_right hub_gt.le]
  have hthr_pos : 0 < mpaThresholdRHS γ₁ r₁Bar r₂Bar :=
    mpaThresholdRHS_pos_of_rateOMA hγ₁ hs
  have hthr_lt : mpaThresholdRHS γ₁ r₁Bar r₂Bar < 1 :=
    mpaThresholdRHS_lt_one_of_rateOMA hγ₂ hγ hs
  have hpair : δ ≤ mpaDeltaUB γ₁ r₁Bar r₂Bar :=
    (delta_le_mpaDeltaUB_iff hδ hthr_pos hthr_lt.le).mpr (by simpa [δ] using hthr_lt.le)
  have hopt := lemma1_mpa_optimal_oma hγ₂ hγ hδ hs hpair
  exact ⟨hγ₂, hγ, hδ, hub_gt, hnot_feas, hmpa_eq, hopt.1, hopt.2.2.2⟩

/-! ### 3. Algorithm 1 Odd-`G` Loop Guard Counterexample and Sharp Repair -/

/-- Counterexample to the 1-based loop guard `i < G / 2 + 1` in Algorithm 1
when the user count `G` is odd: for `G = 3` and `i = 2`, the guard `(i : ℝ) < (G : ℝ) / 2 + 1`
holds and pairs user `2` with `G - i + 1 = 2` (self-pairing), whereas 0-based indexing `j < G / 2`
pairs strictly distinct users `j < G - 1 - j`. -/
theorem erratum_alg1_odd_users_self_pair :
    let G : ℕ := 3
    let i : ℕ := 2
    1 ≤ i ∧ i ≤ G ∧
      (i : ℝ) < (G : ℝ) / 2 + 1 ∧
      G - i + 1 = i ∧
      ∀ j : ℕ, j < G / 2 → j < G - 1 - j := by
  intro G i
  refine ⟨by omega, by omega, ?_, by omega, fun j hj ↦ by omega⟩
  dsimp only [G, i]
  norm_num

/-- Sharp distinct-user loop bounds for Algorithm 1:
in 1-based indexing `1 ≤ i ≤ G`, user `i` and user `G - i + 1` are distinct (`i < G - i + 1`)
if and only if `(i : ℝ) < ((G : ℝ) + 1) / 2`; in 0-based indexing `j < G`, user `j` and user
`G - 1 - j` are distinct (`j < G - 1 - j`) if and only if `j < G / 2`. -/
theorem alg1_distinct_pairing_bounds {G : ℕ} :
    (∀ i : ℕ, 1 ≤ i → i ≤ G → (i < G - i + 1 ↔ (i : ℝ) < ((G : ℝ) + 1) / 2)) ∧
      (∀ j : ℕ, j < G → (j < G - 1 - j ↔ j < G / 2)) := by
  refine ⟨fun i hi1 hiG ↦ ?_, fun j hj ↦ by omega⟩
  have hnat : i < G - i + 1 ↔ 2 * i < G + 1 := by omega
  rw [hnat]
  have hcast : 2 * i < G + 1 ↔ ((2 * i : ℕ) : ℝ) < ((G + 1 : ℕ) : ℝ) := Nat.cast_lt.symm
  rw [hcast]
  push_cast
  constructor <;> intro h <;> linarith

end Papers.arxiv_2201_02129

end
