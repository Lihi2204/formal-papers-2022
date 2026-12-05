module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saad Kriouile, Mohamad Assaad, "Minimizing
   the Age of Incorrect Information for Unknown Markovian Source", arXiv:2210.09681 (v1),
   https://arxiv.org/abs/2210.09681. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_09681.ConcentrationBounds
public import Papers.arxiv_2210_09681.DiscountedMDP
public import Papers.arxiv_2210_09681.ThresholdOptimality

/-!
# Critical Transition Parameter and Optimal Threshold Map Regularity

Formalizes the `N ≥ 3` monotone regime, the critical parameter `r_l`, the optimal threshold map
`r ↦ optThreshFin N r ρ lam`, Erratum 4 analytic counterexamples (unboundedness near `0` and
non-Lipschitz jump discontinuity at tie points), and repaired compact boundedness / local
constancy / tie-point co-optimal confinement for Kriouile and Assaad, *"Minimizing the Age of
Incorrect Information for Unknown Markovian Source"* (`arXiv:2210.09681v1`).

## Main declarations

- **`N ≥ 3` monotone regime & critical parameter `r_l`**:
  `r_le_half_of_three_le`, `r_lt_one_of_three_le`, `abs_p_sub_r_le_one_sub_r_of_three_le`,
  `inv_sub_one_lt_succ_div`, `lambdaLimit_strictAntiOn`, `tendsto_lambdaLimit_zero_right`,
  `rLimit`, `rLimit_pos`, `rLimit_lt_succ_div`, `lambdaLimit_rLimit`,
  `lt_rLimit_iff_lt_lambdaLimit`, `rLimit_le_iff_lambdaLimit_le`, `rLimit_lt_iff_lambdaLimit_lt`.
- **Optimal threshold map, Erratum 4 counterexamples, and repaired regularity**:
  `optThreshFin`, `optThresh`, `optThreshFin_spec`, `optimalAvgCost`,
  `lambdaThreshCase1_zero_eq`, `continuousOn_lambdaThreshCase1`,
  `tendsto_lambdaThreshCase1_zero_right`, `unbounded_optThreshFin_near_zero`,
  `erratum4_optThreshFin_not_lipschitz`, `exists_optThreshFin_le_on_Icc`,
  `exists_ball_optThreshFin_eq`, `exists_ball_optThreshFin_mem_pair`.

## Formalization Notes

- **Erratum 4 (analytic part)**: For any `a > 0`, `r ↦ optThreshFin N r ρ lam` is unbounded near
  `r = 0` (`unbounded_optThreshFin_near_zero`), and at intersection tie points
  `lam = lambdaThreshCase1 N (1 - (N - 1) r^*) r^* ρ n₀` it has a jump discontinuity from the
  left (`erratum4_optThreshFin_not_lipschitz` at `N = 5, r^* = 1 / 10, ρ = 1 / 2, lam = 16 / 33`),
  refuting boundedness on `[0, a]` and global Lipschitzness. Restricting post-exploration
  estimates to a compact subinterval `[r_min, r_max] ⊂ (0, r_l)` via a symmetric `3 √(log T / m)`
  guard restores boundedness (`exists_optThreshFin_le_on_Icc`), local constancy away from ties
  (`exists_ball_optThreshFin_eq`), and `{n₀, n₀ + 1}` co-optimal confinement at tie points
  (`exists_ball_optThreshFin_mem_pair`).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Topology
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2210_09681

/-! ### Section 1: `N ≥ 3` Monotone Regime and Critical Transition Parameter `r_l` -/

section CriticalParameter

/-- For `3 ≤ N` and `p, r ≥ 0` with `p + (N - 1) r = 1`, we have `r ≤ 1 / 2`. -/
theorem r_le_half_of_three_le {N : ℕ} (hN : 3 ≤ N) {p r : ℝ} (hp : 0 ≤ p) (hr : 0 ≤ r)
    (hpr : p + (N - 1 : ℝ) * r = 1) : r ≤ 1 / 2 := by
  have hN3 : (3 : ℝ) ≤ N := Nat.ofNat_le_cast.mpr hN; nlinarith

/-- For `3 ≤ N` and `p, r ≥ 0` with `p + (N - 1) r = 1`, we have `r < 1`. -/
theorem r_lt_one_of_three_le {N : ℕ} (hN : 3 ≤ N) {p r : ℝ} (hp : 0 ≤ p) (hr : 0 ≤ r)
    (hpr : p + (N - 1 : ℝ) * r = 1) : r < 1 :=
  (r_le_half_of_three_le hN hp hr hpr).trans_lt (by norm_num)

/-- When `3 ≤ N`, every symmetric `N`-state Markovian source automatically lies in the monotone
MAoII regime `|p - r| ≤ 1 - r`. -/
theorem abs_p_sub_r_le_one_sub_r_of_three_le {N : ℕ} (hN : 3 ≤ N) {p r : ℝ} (hp : 0 ≤ p)
    (hr : 0 ≤ r) (hpr : p + (N - 1 : ℝ) * r = 1) : |p - r| ≤ 1 - r := by
  have hr2 := r_le_half_of_three_le hN hp hr hpr
  have hN3 : (3 : ℝ) ≤ N := Nat.ofNat_le_cast.mpr hN
  have hp1 : p ≤ 1 := by nlinarith
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- For `2 ≤ N`, the upper bound `1 / (N - 1)` lies strictly below `(N + 1) / N`. -/
theorem inv_sub_one_lt_succ_div {N : ℕ} (hN : 2 ≤ N) :
    1 / (N - 1 : ℝ) < (N + 1 : ℝ) / (N : ℝ) := by
  have hN2 : (2 : ℝ) ≤ N := Nat.ofNat_le_cast.mpr hN
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]; nlinarith

/-- For `2 ≤ N` and `0 < ρ`, `r ↦ lambdaLimit N r ρ` is strictly decreasing on
`Set.Ioc 0 ((N + 1) / N)`. -/
theorem lambdaLimit_strictAntiOn {N : ℕ} (hN : 2 ≤ N) {ρ : ℝ} (hρ : 0 < ρ) :
    StrictAntiOn (fun r ↦ lambdaLimit N r ρ) (Set.Ioc 0 ((N + 1 : ℝ) / (N : ℝ))) := by
  rintro r₁ ⟨hr₁0, _⟩ r₂ ⟨hr₂0, hr₂_ub⟩ hlt
  have hN2 : (2 : ℝ) ≤ N := Nat.ofNat_le_cast.mpr hN
  have hN0 : (0 : ℝ) < N := by linarith
  have hNr₂ : (N : ℝ) * r₂ ≤ (N : ℝ) + 1 := by linarith [(le_div_iff₀ hN0).mp hr₂_ub]
  have hNr₁ : (0 : ℝ) < (N : ℝ) + 1 - (N : ℝ) * r₁ := by nlinarith
  change lambdaLimit N r₂ ρ < lambdaLimit N r₁ ρ
  rw [← sub_pos, lambdaLimit_def, lambdaLimit_def]
  have hsub : (N - 1 : ℝ) * ((N : ℝ) + 1 - (N : ℝ) * r₁) * ρ / ((N : ℝ) ^ 2 * r₁ ^ 2) -
      (N - 1 : ℝ) * ((N : ℝ) + 1 - (N : ℝ) * r₂) * ρ / ((N : ℝ) ^ 2 * r₂ ^ 2) =
      (N - 1 : ℝ) * ρ * (r₂ - r₁) * (((N : ℝ) + 1) * r₁ + r₂ * ((N : ℝ) + 1 - (N : ℝ) * r₁)) /
      ((N : ℝ) ^ 2 * r₁ ^ 2 * r₂ ^ 2) := by
    field_simp [hN0.ne', hr₁0.ne', hr₂0.ne']; ring
  rw [hsub]
  have hnum1 : 0 < (N - 1 : ℝ) * ρ * (r₂ - r₁) :=
    mul_pos (mul_pos (by linarith) hρ) (sub_pos.mpr hlt)
  have hnum2 : 0 < ((N : ℝ) + 1) * r₁ + r₂ * ((N : ℝ) + 1 - (N : ℝ) * r₁) :=
    add_pos (mul_pos (by linarith) hr₁0) (mul_pos hr₂0 hNr₁)
  exact div_pos (mul_pos hnum1 hnum2) (by positivity)

/-- As `r → 0⁺`, `lambdaLimit N r ρ` diverges to `+∞`. -/
theorem tendsto_lambdaLimit_zero_right {N : ℕ} (hN : 2 ≤ N) {ρ : ℝ} (hρ : 0 < ρ) :
    Tendsto (fun r ↦ lambdaLimit N r ρ) (𝓝[>] 0) atTop := by
  have hN2 : (2 : ℝ) ≤ N := Nat.ofNat_le_cast.mpr hN
  have hN0 : (0 : ℝ) < N := by linarith
  let c : ℝ := (N - 1 : ℝ) * ρ / (N : ℝ)
  have hinv : Tendsto (fun x : ℝ ↦ x⁻¹) (𝓝[>] 0) atTop := tendsto_inv_nhdsGT_zero
  have hbound : Tendsto (fun r : ℝ ↦ ((N - 1 : ℝ) * ρ / (N : ℝ)) * (r⁻¹ * r⁻¹)) (𝓝[>] 0) atTop :=
    (hinv.atTop_mul_atTop₀ hinv).const_mul_atTop (div_pos (mul_pos (by linarith) hρ) hN0)
  refine tendsto_atTop_mono' _ ?_ hbound
  filter_upwards [Ioo_mem_nhdsGT (div_pos zero_lt_one hN0)] with r ⟨hr0, hr_lt⟩
  have hNr : (N : ℝ) * r < 1 := by linarith [(lt_div_iff₀ hN0).mp hr_lt]
  have h1 : (N : ℝ) ≤ (N : ℝ) + 1 - (N : ℝ) * r := by linarith
  have hN1 : (0 : ℝ) ≤ (N : ℝ) - 1 := by linarith
  rw [lambdaLimit_def]
  calc ((N - 1 : ℝ) * ρ / (N : ℝ)) * (r⁻¹ * r⁻¹)
      = (N - 1 : ℝ) * (N : ℝ) * ρ / ((N : ℝ) ^ 2 * r ^ 2) := by
          field_simp [hN0.ne', hr0.ne']
    _ ≤ (N - 1 : ℝ) * ((N : ℝ) + 1 - (N : ℝ) * r) * ρ / ((N : ℝ) ^ 2 * r ^ 2) := by gcongr

/-- Critical parameter `r_l` solving `lambdaLimit N r_l ρ = lam` on `(0, (N + 1) / N)`. -/
def rLimit (N : ℕ) (ρ lam : ℝ) : ℝ :=
  (-(N - 1 : ℝ) * ρ +
    Real.sqrt ((N - 1 : ℝ) ^ 2 * ρ ^ 2 + 4 * lam * (N - 1 : ℝ) * (N + 1 : ℝ) * ρ)) /
    (2 * lam * (N : ℝ))

theorem rLimit_def (N : ℕ) (ρ lam : ℝ) :
    rLimit N ρ lam = (-(N - 1 : ℝ) * ρ +
      Real.sqrt ((N - 1 : ℝ) ^ 2 * ρ ^ 2 + 4 * lam * (N - 1 : ℝ) * (N + 1 : ℝ) * ρ)) /
      (2 * lam * (N : ℝ)) := by rfl

private lemma rLimit_quad_eq {N : ℕ} (hN : 2 ≤ N) {ρ lam : ℝ} (hρ : 0 < ρ) (hlam : 0 < lam) :
    lam * ((N : ℝ) * rLimit N ρ lam) ^ 2 + (N - 1 : ℝ) * ρ * ((N : ℝ) * rLimit N ρ lam) =
      (N - 1 : ℝ) * (N + 1 : ℝ) * ρ := by
  have hN2 : (2 : ℝ) ≤ N := Nat.ofNat_le_cast.mpr hN
  have hN0 : (0 : ℝ) < N := by linarith
  let Δ := (N - 1 : ℝ) ^ 2 * ρ ^ 2 + 4 * lam * (N - 1 : ℝ) * (N + 1 : ℝ) * ρ
  have hΔ : 0 ≤ Δ := add_nonneg (by positivity)
    (mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (by linarith)) (by linarith)) hρ.le)
  have hNr : (N : ℝ) * rLimit N ρ lam = (-(N - 1 : ℝ) * ρ + Real.sqrt Δ) / (2 * lam) := by
    rw [rLimit_def]; dsimp only [Δ]; field_simp [hN0.ne', hlam.ne']
  rw [hNr]; have hsq : Real.sqrt Δ ^ 2 = Δ := Real.sq_sqrt hΔ
  field_simp [hlam.ne']; dsimp only [Δ] at hsq; nlinarith [hsq]

/-- Strict positivity of `rLimit N ρ lam` for `2 ≤ N`, `0 < ρ`, and `0 < lam`. -/
theorem rLimit_pos {N : ℕ} (hN : 2 ≤ N) {ρ lam : ℝ} (hρ : 0 < ρ) (hlam : 0 < lam) :
    0 < rLimit N ρ lam := by
  have hN2 : (2 : ℝ) ≤ N := Nat.ofNat_le_cast.mpr hN
  have hN1 : 0 < (N - 1 : ℝ) * ρ := mul_pos (by linarith) hρ
  have hlt : ((N - 1 : ℝ) * ρ) ^ 2 <
      (N - 1 : ℝ) ^ 2 * ρ ^ 2 + 4 * lam * (N - 1 : ℝ) * (N + 1 : ℝ) * ρ := by
    have : 0 < 4 * lam * (N - 1 : ℝ) * (N + 1 : ℝ) * ρ :=
      mul_pos (mul_pos (mul_pos (by positivity) (by linarith)) (by linarith)) hρ
    linarith
  have hsqrt := (Real.lt_sqrt hN1.le).mpr hlt
  rw [rLimit_def]; exact div_pos (by linarith) (mul_pos (by positivity) (by linarith))

/-- Upper bound `rLimit N ρ lam < (N + 1) / N` for `2 ≤ N`, `0 < ρ`, and `0 < lam`. -/
theorem rLimit_lt_succ_div {N : ℕ} (hN : 2 ≤ N) {ρ lam : ℝ} (hρ : 0 < ρ) (hlam : 0 < lam) :
    rLimit N ρ lam < (N + 1 : ℝ) / (N : ℝ) := by
  have hN2 : (2 : ℝ) ≤ N := Nat.ofNat_le_cast.mpr hN
  have hN0 : (0 : ℝ) < N := by linarith
  have hpos : 0 < (N : ℝ) * rLimit N ρ lam := mul_pos hN0 (rLimit_pos hN hρ hlam)
  have hsq_pos : 0 < lam * ((N : ℝ) * rLimit N ρ lam) ^ 2 := by positivity
  have hquad := rLimit_quad_eq hN hρ hlam
  have hN1ρ : 0 < (N - 1 : ℝ) * ρ := mul_pos (by linarith) hρ
  have hNr_lt : (N : ℝ) * rLimit N ρ lam < (N + 1 : ℝ) :=
    lt_of_mul_lt_mul_left (by linarith : (N - 1 : ℝ) * ρ * ((N : ℝ) * rLimit N ρ lam) <
      (N - 1 : ℝ) * ρ * (N + 1 : ℝ)) hN1ρ.le
  rwa [lt_div_iff₀ hN0, mul_comm]

/-- Exact inversion identity `lambdaLimit N (rLimit N ρ lam) ρ = lam`. -/
theorem lambdaLimit_rLimit {N : ℕ} (hN : 2 ≤ N) {ρ lam : ℝ} (hρ : 0 < ρ) (hlam : 0 < lam) :
    lambdaLimit N (rLimit N ρ lam) ρ = lam := by
  have hN2 : (2 : ℝ) ≤ N := Nat.ofNat_le_cast.mpr hN
  have hN0 : (0 : ℝ) < N := by linarith
  have hr : 0 < rLimit N ρ lam := rLimit_pos hN hρ hlam
  rw [lambdaLimit_def, div_eq_iff (by positivity)]
  nlinarith [rLimit_quad_eq hN hρ hlam]

/-- Equivalence `r < rLimit N ρ lam ↔ lam < lambdaLimit N r ρ` for `0 < r`. -/
theorem lt_rLimit_iff_lt_lambdaLimit {N : ℕ} (hN : 2 ≤ N) {ρ lam r : ℝ} (hρ : 0 < ρ)
    (hlam : 0 < lam) (hr : 0 < r) : r < rLimit N ρ lam ↔ lam < lambdaLimit N r ρ := by
  have hrl_pos := rLimit_pos hN hρ hlam; have hrl_ub := rLimit_lt_succ_div hN hρ hlam
  rcases le_or_gt r ((N + 1 : ℝ) / (N : ℝ)) with hr_le | hr_gt
  · nth_rw 2 [← lambdaLimit_rLimit hN hρ hlam]
    exact ((lambdaLimit_strictAntiOn hN hρ).lt_iff_gt ⟨hrl_pos, hrl_ub.le⟩ ⟨hr, hr_le⟩).symm
  · have hN2 : (2 : ℝ) ≤ N := Nat.ofNat_le_cast.mpr hN
    have hN0 : (0 : ℝ) < N := by linarith
    have hNr : (N + 1 : ℝ) < (N : ℝ) * r := by linarith [(div_lt_iff₀ hN0).mp hr_gt]
    have hneg : lambdaLimit N r ρ < 0 := by
      rw [lambdaLimit_def]
      exact div_neg_of_neg_of_pos
        (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by linarith) (by linarith)) hρ)
        (by positivity)
    exact iff_of_false (not_lt.mpr (hrl_ub.trans hr_gt).le) (not_lt.mpr (hneg.trans hlam).le)

/-- Equivalence `rLimit N ρ lam ≤ r ↔ lambdaLimit N r ρ ≤ lam` for `0 < r`. -/
theorem rLimit_le_iff_lambdaLimit_le {N : ℕ} (hN : 2 ≤ N) {ρ lam r : ℝ} (hρ : 0 < ρ)
    (hlam : 0 < lam) (hr : 0 < r) : rLimit N ρ lam ≤ r ↔ lambdaLimit N r ρ ≤ lam := by
  rw [← not_lt, lt_rLimit_iff_lt_lambdaLimit hN hρ hlam hr, not_lt]

/-- Equivalence `rLimit N ρ lam < r ↔ lambdaLimit N r ρ < lam` for `0 < r`. -/
theorem rLimit_lt_iff_lambdaLimit_lt {N : ℕ} (hN : 2 ≤ N) {ρ lam r : ℝ} (hρ : 0 < ρ)
    (hlam : 0 < lam) (hr : 0 < r) : rLimit N ρ lam < r ↔ lambdaLimit N r ρ < lam := by
  have hrl_pos := rLimit_pos hN hρ hlam; have hrl_ub := rLimit_lt_succ_div hN hρ hlam
  rcases le_or_gt r ((N + 1 : ℝ) / (N : ℝ)) with hr_le | hr_gt
  · nth_rw 2 [← lambdaLimit_rLimit hN hρ hlam]
    exact ((lambdaLimit_strictAntiOn hN hρ).lt_iff_gt ⟨hr, hr_le⟩ ⟨hrl_pos, hrl_ub.le⟩).symm
  · have hN2 : (2 : ℝ) ≤ N := Nat.ofNat_le_cast.mpr hN
    have hN0 : (0 : ℝ) < N := by linarith
    have hNr : (N + 1 : ℝ) < (N : ℝ) * r := by linarith [(div_lt_iff₀ hN0).mp hr_gt]
    have hneg : lambdaLimit N r ρ < 0 := by
      rw [lambdaLimit_def]
      exact div_neg_of_neg_of_pos
        (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by linarith) (by linarith)) hρ)
        (by positivity)
    exact iff_of_true (hrl_ub.trans hr_gt) (hneg.trans hlam)

end CriticalParameter

/-! ### Section 2: Optimal Threshold Map, Regularity, and Erratum 4 Counterexamples -/

section OptimalThresholdMap

/-- Finite optimal threshold index `n(r) ∈ ℕ` when `lam` lies in the range of
`lambdaThreshCase1 N (1 - (N - 1) r) r ρ` (defaulting to `0` outside that regime). -/
def optThreshFin (N : ℕ) (r ρ lam : ℝ) : ℕ := by
  classical
  exact if h : ∃ n : ℕ, lam ≤ lambdaThreshCase1 N (1 - (N - 1 : ℝ) * r) r ρ n
    then Nat.find h else 0

theorem optThreshFin_def (N : ℕ) (r ρ lam : ℝ) :
    optThreshFin N r ρ lam =
      @dite _ (∃ n : ℕ, lam ≤ lambdaThreshCase1 N (1 - (N - 1 : ℝ) * r) r ρ n)
        (Classical.propDecidable _)
        (fun h ↦ @Nat.find _ (fun _ ↦ Classical.propDecidable _) h) (fun _ ↦ 0) := by
  classical
  rw [optThreshFin]

/-- Extended optimal threshold `n(r) ∈ WithTop ℕ`, equal to `optThreshFin N r ρ lam` on
`0 < r < rLimit N ρ lam` and `⊤` otherwise. -/
def optThresh (N : ℕ) (r ρ lam : ℝ) : WithTop ℕ :=
  if 0 < r ∧ r < rLimit N ρ lam then (optThreshFin N r ρ lam : WithTop ℕ) else ⊤

theorem optThresh_def (N : ℕ) (r ρ lam : ℝ) :
    optThresh N r ρ lam =
      if 0 < r ∧ r < rLimit N ρ lam then (optThreshFin N r ρ lam : WithTop ℕ) else ⊤ := by rfl

@[simp] theorem optThresh_of_lt {N : ℕ} {r ρ lam : ℝ} (hr : 0 < r) (hrl : r < rLimit N ρ lam) :
    optThresh N r ρ lam = (optThreshFin N r ρ lam : WithTop ℕ) := by
  rw [optThresh_def]; exact ite_eq_left_iff.mpr fun h ↦ (h ⟨hr, hrl⟩).elim

@[simp] theorem optThresh_of_le {N : ℕ} {r ρ lam : ℝ} (hrl : rLimit N ρ lam ≤ r) :
    optThresh N r ρ lam = ⊤ := by
  rw [optThresh_def]; exact ite_eq_right_iff.mpr fun ⟨_, hlt⟩ ↦ (not_lt_of_ge hrl hlt).elim

private lemma one_sub_mul_nonneg {N : ℕ} (hN : 2 ≤ N) {r : ℝ} (hr_ub : r ≤ 1 / (N - 1 : ℝ)) :
    0 ≤ 1 - (N - 1 : ℝ) * r := by
  have hN2 : (2 : ℝ) ≤ N := Nat.ofNat_le_cast.mpr hN
  linarith [(le_div_iff₀ (by linarith : (0 : ℝ) < (N : ℝ) - 1)).mp hr_ub]

private lemma lambdaThreshCase1_strictMono_r {N : ℕ} (hN : 3 ≤ N) {r ρ : ℝ} (hr : 0 < r)
    (hr_ub : r ≤ 1 / (N - 1 : ℝ)) (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1) :
    StrictMono (lambdaThreshCase1 N (1 - (N - 1 : ℝ) * r) r ρ) := by
  have hN2 : 2 ≤ N := by omega
  have hp := one_sub_mul_nonneg hN2 hr_ub
  have hpr : (1 - (N - 1 : ℝ) * r) + (N - 1 : ℝ) * r = 1 := sub_add_cancel _ _
  exact lambdaThreshCase1_strictMono N hN2 hp hr (r_lt_one_of_three_le hN hp hr.le hpr) hpr
    (abs_p_sub_r_le_one_sub_r_of_three_le hN hp hr.le hpr) hρ₀ hρ₁

private lemma exists_le_lambdaThreshCase1 {N : ℕ} (hN : 3 ≤ N) {r ρ lam : ℝ} (hr : 0 < r)
    (hr_ub : r ≤ 1 / (N - 1 : ℝ)) (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1) (hlam : 0 < lam)
    (hrl : r < rLimit N ρ lam) :
    ∃ n : ℕ, lam ≤ lambdaThreshCase1 N (1 - (N - 1 : ℝ) * r) r ρ n := by
  have hN2 : 2 ≤ N := by omega
  have hp := one_sub_mul_nonneg hN2 hr_ub
  have hpr : (1 - (N - 1 : ℝ) * r) + (N - 1 : ℝ) * r = 1 := sub_add_cancel _ _
  have hlt := (lt_rLimit_iff_lt_lambdaLimit hN2 hρ₀ hlam hr).mp hrl
  obtain ⟨n, hn⟩ := ((tendsto_lambdaThreshCase1 N hN2 hp hr
    (r_lt_one_of_three_le hN hp hr.le hpr) hpr hρ₀ hρ₁.le).eventually (lt_mem_nhds hlt)).exists
  exact ⟨n, hn.le⟩

private lemma optThreshFin_le_of_le {N : ℕ} {r ρ lam : ℝ}
    (hex : ∃ n : ℕ, lam ≤ lambdaThreshCase1 N (1 - (N - 1 : ℝ) * r) r ρ n)
    {k : ℕ} (hk : lam ≤ lambdaThreshCase1 N (1 - (N - 1 : ℝ) * r) r ρ k) :
    optThreshFin N r ρ lam ≤ k := by
  classical
  rw [optThreshFin]; split_ifs; exact Nat.find_min' hex hk

private lemma le_lambdaThreshCase1_optThreshFin {N : ℕ} {r ρ lam : ℝ}
    (hex : ∃ n : ℕ, lam ≤ lambdaThreshCase1 N (1 - (N - 1 : ℝ) * r) r ρ n) :
    lam ≤ lambdaThreshCase1 N (1 - (N - 1 : ℝ) * r) r ρ (optThreshFin N r ρ lam) := by
  classical
  rw [optThreshFin]; split_ifs; exact Nat.find_spec hex

/-- Characterization and steady-state cost optimality of `optThreshFin N r ρ lam` for `3 ≤ N`
and `0 < r < rLimit N ρ lam` with `r ≤ 1 / (N - 1)`. -/
theorem optThreshFin_spec {N : ℕ} (hN : 3 ≤ N) {r ρ lam : ℝ} (hr : 0 < r)
    (hr_ub : r ≤ 1 / (N - 1 : ℝ)) (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1) (hlam : 0 < lam)
    (hrl : r < rLimit N ρ lam) :
    (optThreshFin N r ρ lam = 0 ↔
      lam ≤ lambdaThreshCase1 N (1 - (N - 1 : ℝ) * r) r ρ 0) ∧
    (∀ m : ℕ, optThreshFin N r ρ lam = m + 1 ↔
      lambdaThreshCase1 N (1 - (N - 1 : ℝ) * r) r ρ m < lam ∧
        lam ≤ lambdaThreshCase1 N (1 - (N - 1 : ℝ) * r) r ρ (m + 1)) ∧
    (∀ k : ℕ,
      avgMaoiiCase1 N (1 - (N - 1 : ℝ) * r) r ρ (optThreshFin N r ρ lam) +
          lam * avgActiveCase1 ρ (optThreshFin N r ρ lam) ≤
        avgMaoiiCase1 N (1 - (N - 1 : ℝ) * r) r ρ k + lam * avgActiveCase1 ρ k) := by
  classical
  have hN2 : 2 ≤ N := by omega
  set p := 1 - (N - 1 : ℝ) * r
  have hp := one_sub_mul_nonneg hN2 hr_ub
  have hpr : p + (N - 1 : ℝ) * r = 1 := sub_add_cancel _ _
  have hr1 := r_lt_one_of_three_le hN hp hr.le hpr
  have habs := abs_p_sub_r_le_one_sub_r_of_three_le hN hp hr.le hpr
  have hmono := lambdaThreshCase1_strictMono_r hN hr hr_ub hρ₀ hρ₁
  have hex := exists_le_lambdaThreshCase1 hN hr hr_ub hρ₀ hρ₁ hlam hrl
  have hfind : optThreshFin N r ρ lam = Nat.find hex := by rw [optThreshFin]; split_ifs; rfl
  have h0 : optThreshFin N r ρ lam = 0 ↔ lam ≤ lambdaThreshCase1 N p r ρ 0 := by
    rw [hfind, Nat.find_eq_zero]
  have hsucc : ∀ m : ℕ, optThreshFin N r ρ lam = m + 1 ↔
      lambdaThreshCase1 N p r ρ m < lam ∧ lam ≤ lambdaThreshCase1 N p r ρ (m + 1) := fun m ↦ by
    rw [hfind, Nat.find_eq_iff]
    exact ⟨fun ⟨hle, hmin⟩ ↦ ⟨lt_of_not_ge (hmin m (Nat.lt_succ_self m)), hle⟩,
      fun ⟨hlt, hle⟩ ↦ ⟨hle, fun j hj ↦ not_le_of_gt ((hmono.monotone (by omega)).trans_lt hlt)⟩⟩
  refine ⟨h0, hsucc, fun k ↦ ?_⟩
  rw [avgActiveCase1_eq hρ₀ hρ₁.le, avgActiveCase1_eq hρ₀ hρ₁.le, mul_one_div, mul_one_div]
  rcases Nat.eq_zero_or_pos (optThreshFin N r ρ lam) with hz | hpos
  · rw [hz]; simpa only [Nat.cast_zero] using
      optimal_threshold_case1_zero N hN2 hp hr hr1 hpr habs hρ₀ hρ₁ (h0.mp hz) k
  · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
    obtain ⟨hm1, hm2⟩ := (hsucc m).mp hm; rw [hm]
    exact optimal_threshold_case1_succ N hN2 hp hr hr1 hpr habs hρ₀ hρ₁ m hm1 hm2 k

/-- Optimal benchmark average cost `C^*` as a function of `(N, r, ρ, lam)` (Section 4, Eq. 26). -/
def optimalAvgCost (N : ℕ) (r ρ lam : ℝ) : ℝ :=
  if r < rLimit N ρ lam then
    avgMaoiiCase1 N (1 - (N - 1 : ℝ) * r) r ρ (optThreshFin N r ρ lam) +
      lam * avgActiveCase1 ρ (optThreshFin N r ρ lam)
  else (N - 1 : ℝ) / ((N : ℝ) * r)

theorem optimalAvgCost_def (N : ℕ) (r ρ lam : ℝ) :
    optimalAvgCost N r ρ lam =
      if r < rLimit N ρ lam then
        avgMaoiiCase1 N (1 - (N - 1 : ℝ) * r) r ρ (optThreshFin N r ρ lam) +
          lam * avgActiveCase1 ρ (optThreshFin N r ρ lam)
      else (N - 1 : ℝ) / ((N : ℝ) * r) := by rfl

/-- Exact singularity-free closed form of `lambdaThreshCase1 N p r ρ 0`. -/
theorem lambdaThreshCase1_zero_eq (N : ℕ) (hN : 2 ≤ N) {p r ρ : ℝ} (hp : 0 ≤ p) (hr : 0 < r)
    (hr1 : r < 1) (hpr : p + (N - 1 : ℝ) * r = 1) (hρ₀ : 0 < ρ) (hρ₁ : ρ ≤ 1) :
    lambdaThreshCase1 N p r ρ 0 =
      ρ * (N - 1 : ℝ) * r / ((1 - (1 - ρ) * (1 - r)) * (1 - (1 - ρ) * (1 - (N : ℝ) * r))) := by
  have hN2 : (2 : ℝ) ≤ N := Nat.ofNat_le_cast.mpr hN
  have hN0 : (0 : ℝ) < N := by linarith
  have hNr_ne : (N : ℝ) * r ≠ 0 := by positivity
  obtain ⟨hd1, hd2⟩ := case1_den_ne N hN hp hr hr1 hpr hρ₀ hρ₁
  rw [lambdaThreshCase1_closed N hN hp hr hr1 hpr hρ₀ hρ₁ 0, lambdaLimit_def]
  set d1 := 1 - (1 - ρ) * (1 - (N : ℝ) * r); set d2 := 1 - (1 - ρ) * (1 - r)
  simp only [Nat.cast_zero, zero_mul, zero_add]
  field_simp [hN0.ne', hr.ne', hNr_ne, hd1, hd2]; dsimp only [d1, d2]; ring

private def lambdaThreshSmooth (N : ℕ) (r ρ : ℝ) (n : ℕ) : ℝ :=
  ρ * (N - 1 : ℝ) * r / ((1 - (1 - ρ) * (1 - r)) * (1 - (1 - ρ) * (1 - (N : ℝ) * r))) +
    ∑ k ∈ Finset.range n, ρ * (((k + 1 : ℕ) : ℝ) * ρ + 1) *
      ((1 - r) ^ (k + 2) / (1 - (1 - ρ) * (1 - r)) -
        (1 - (N : ℝ) * r) ^ (k + 2) / (1 - (1 - ρ) * (1 - (N : ℝ) * r)))

private lemma lambdaThreshCase1_eq_smooth (N : ℕ) (hN : 2 ≤ N) {r ρ : ℝ}
    (hr : 0 < r) (hr1 : r < 1) (hr_ub : r ≤ 1 / (N - 1 : ℝ)) (hρ₀ : 0 < ρ) (hρ₁ : ρ ≤ 1)
    (n : ℕ) :
    lambdaThreshCase1 N (1 - (N - 1 : ℝ) * r) r ρ n = lambdaThreshSmooth N r ρ n := by
  have hp := one_sub_mul_nonneg hN hr_ub
  have hpr : (1 - (N - 1 : ℝ) * r) + (N - 1 : ℝ) * r = 1 := sub_add_cancel _ _
  induction n with
  | zero =>
    simpa [lambdaThreshSmooth] using lambdaThreshCase1_zero_eq N hN hp hr hr1 hpr hρ₀ hρ₁
  | succ n ih =>
    have hsub := lambdaThreshCase1_succ_sub N hN hp hr hr1 hpr hρ₀ hρ₁ n
    rw [show (1 - (N - 1 : ℝ) * r) - r = 1 - (N : ℝ) * r by ring] at hsub
    rw [lambdaThreshSmooth, Finset.sum_range_succ, ← add_assoc, ← lambdaThreshSmooth, ← ih]
    linarith

private lemma continuousOn_lambdaThreshSmooth (N : ℕ) {ρ : ℝ} (hρ₀ : 0 < ρ) (hρ₁ : ρ ≤ 1)
    (n : ℕ) : ContinuousOn (fun r ↦ lambdaThreshSmooth N r ρ n) (Set.Ici 0) := by
  have hd1 : ∀ r ∈ Set.Ici (0 : ℝ), 1 - (1 - ρ) * (1 - r) ≠ 0 := fun r (hr : 0 ≤ r) ↦ by
    have := mul_nonneg (sub_nonneg.mpr hρ₁) hr; linarith
  have hd2 : ∀ r ∈ Set.Ici (0 : ℝ), 1 - (1 - ρ) * (1 - (N : ℝ) * r) ≠ 0 :=
    fun r (hr : 0 ≤ r) ↦ by
      have := mul_nonneg (sub_nonneg.mpr hρ₁) (mul_nonneg (Nat.cast_nonneg N) hr); linarith
  have hc1 : ContinuousOn (fun r : ℝ ↦ 1 - (1 - ρ) * (1 - r)) (Set.Ici 0) := by fun_prop
  have hc2 : ContinuousOn (fun r : ℝ ↦ 1 - (1 - ρ) * (1 - (N : ℝ) * r)) (Set.Ici 0) := by
    fun_prop
  induction n with
  | zero =>
    simp only [lambdaThreshSmooth, Finset.range_zero, Finset.sum_empty, add_zero]
    exact ContinuousOn.div (by fun_prop) (hc1.mul hc2) fun r hr ↦ mul_ne_zero (hd1 r hr) (hd2 r hr)
  | succ n ih =>
    rw [show (fun r ↦ lambdaThreshSmooth N r ρ (n + 1)) = fun r ↦
        lambdaThreshSmooth N r ρ n + ρ * (((n + 1 : ℕ) : ℝ) * ρ + 1) *
          ((1 - r) ^ (n + 2) / (1 - (1 - ρ) * (1 - r)) -
            (1 - (N : ℝ) * r) ^ (n + 2) / (1 - (1 - ρ) * (1 - (N : ℝ) * r))) from
      funext fun r ↦ by simp [lambdaThreshSmooth, Finset.sum_range_succ, add_assoc]]
    exact ih.add (continuousOn_const.mul ((ContinuousOn.div (by fun_prop) hc1 hd1).sub
      (ContinuousOn.div (by fun_prop) hc2 hd2)))

/-- Continuity of `r ↦ lambdaThreshCase1 N (1 - (N - 1) r) r ρ n` on `Set.Ioc 0 (1 / (N - 1))`
for `3 ≤ N` and `0 < ρ ≤ 1`. -/
theorem continuousOn_lambdaThreshCase1 {N : ℕ} (hN : 3 ≤ N) {ρ : ℝ} (hρ₀ : 0 < ρ)
    (hρ₁ : ρ ≤ 1) (n : ℕ) :
    ContinuousOn (fun r ↦ lambdaThreshCase1 N (1 - (N - 1 : ℝ) * r) r ρ n)
      (Set.Ioc 0 (1 / (N - 1 : ℝ))) := by
  refine ((continuousOn_lambdaThreshSmooth N hρ₀ hρ₁ n).mono
    (fun (x : ℝ) (hx : x ∈ Set.Ioc 0 (1 / (N - 1 : ℝ))) ↦ hx.1.le)).congr
    fun r ⟨hr0, hr_ub⟩ ↦ ?_
  have hN3 : (3 : ℝ) ≤ N := Nat.ofNat_le_cast.mpr hN
  have hhalf : 1 / (N - 1 : ℝ) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  exact lambdaThreshCase1_eq_smooth N (by omega) hr0
    (hr_ub.trans_lt (hhalf.trans_lt (by norm_num))) hr_ub hρ₀ hρ₁ n

/-- Right-hand limit `lim_{r → 0⁺} lambdaThreshCase1 N (1 - (N - 1) r) r ρ n = 0`. -/
theorem tendsto_lambdaThreshCase1_zero_right {N : ℕ} (hN : 2 ≤ N) {ρ : ℝ} (hρ₀ : 0 < ρ)
    (hρ₁ : ρ ≤ 1) (n : ℕ) :
    Tendsto (fun r ↦ lambdaThreshCase1 N (1 - (N - 1 : ℝ) * r) r ρ n) (𝓝[>] 0) (𝓝 0) := by
  have hN2 : (2 : ℝ) ≤ N := Nat.ofNat_le_cast.mpr hN
  have hcont := (continuousOn_lambdaThreshSmooth N hρ₀ hρ₁ n) 0 (le_rfl : (0 : ℝ) ∈ Set.Ici 0)
  rw [ContinuousWithinAt, show lambdaThreshSmooth N 0 ρ n = 0 by simp [lambdaThreshSmooth]]
    at hcont
  refine (hcont.mono_left (nhdsWithin_mono 0 (Set.Ioi_subset_Ici_self))).congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (div_pos zero_lt_one (by linarith : (0 : ℝ) < N - 1))]
    with r ⟨hr0, hr_lt⟩
  exact (lambdaThreshCase1_eq_smooth N hN hr0
    (hr_lt.trans_le (div_le_one_of_le₀ (by linarith) (by linarith))) hr_lt.le hρ₀ hρ₁ n).symm

/-- **Erratum 4 counterexample (unboundedness near `0`)**: For any `3 ≤ N`, `0 < ρ < 1`,
`0 < lam`, and `0 < a`, the optimal threshold `optThreshFin N r ρ lam` is unbounded on
`(0, min a (rLimit N ρ lam)]`. -/
theorem unbounded_optThreshFin_near_zero {N : ℕ} (hN : 3 ≤ N) {ρ lam a : ℝ}
    (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1) (hlam : 0 < lam) (ha : 0 < a) (M : ℕ) :
    ∃ r : ℝ, 0 < r ∧ r ≤ a ∧ r ≤ 1 / (N - 1 : ℝ) ∧ r < rLimit N ρ lam ∧
      M < optThreshFin N r ρ lam := by
  have hN2 : 2 ≤ N := by omega
  have hN3 : (3 : ℝ) ≤ N := Nat.ofNat_le_cast.mpr hN
  have hev := (tendsto_lambdaThreshCase1_zero_right hN2 hρ₀ hρ₁.le M).eventually
    (gt_mem_nhds hlam)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨δ, hδ, hball⟩ := hev
  let b := min (min a (1 / (N - 1 : ℝ))) (min (rLimit N ρ lam) δ)
  have hb_pos : 0 < b := lt_min (lt_min ha (div_pos zero_lt_one (by linarith)))
    (lt_min (rLimit_pos hN2 hρ₀ hlam) hδ)
  have hr_pos : 0 < b / 2 := half_pos hb_pos
  have hr_a : b / 2 ≤ a :=
    (half_lt_self hb_pos).le.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hr_ub : b / 2 ≤ 1 / (N - 1 : ℝ) :=
    (half_lt_self hb_pos).le.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hrl_lt : b / 2 < rLimit N ρ lam :=
    (half_lt_self hb_pos).trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hr_δ : b / 2 < δ :=
    (half_lt_self hb_pos).trans_le ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨b / 2, hr_pos, hr_a, hr_ub, hrl_lt, ?_⟩
  have hlt_M : lambdaThreshCase1 N (1 - (N - 1 : ℝ) * (b / 2)) (b / 2) ρ M < lam :=
    hball (by rwa [Real.dist_eq, sub_zero, abs_of_pos hr_pos]) hr_pos
  have hmono := lambdaThreshCase1_strictMono_r hN hr_pos hr_ub hρ₀ hρ₁
  have hspec := le_lambdaThreshCase1_optThreshFin
    (exists_le_lambdaThreshCase1 hN hr_pos hr_ub hρ₀ hρ₁ hlam hrl_lt)
  by_contra hle; push Not at hle
  exact not_lt_of_ge hspec ((hmono.monotone hle).trans_lt hlt_M)

/-- **Erratum 4 counterexample (non-Lipschitzness at tie points)**: At `N = 5`, `r^* = 1 / 10`,
`ρ = 1 / 2`, and `lam = lambdaThreshCase1 5 (3 / 5) (1 / 10) (1 / 2) 0 = 16 / 33`, we have
`optThreshFin 5 (1 / 10) (1 / 2) lam = 0`, whereas every left neighborhood `(1 / 10 - b, 1 / 10)`
contains valid parameters `r` with `optThreshFin 5 r (1 / 2) lam ≥ 1`. -/
theorem erratum4_optThreshFin_not_lipschitz :
    let lam := lambdaThreshCase1 5 (3 / 5) (1 / 10) (1 / 2) 0
    lam = 16 / 33 ∧ 0 < lam ∧ (1 / 10 : ℝ) < rLimit 5 (1 / 2) lam ∧
    optThreshFin 5 (1 / 10) (1 / 2) lam = 0 ∧
    ∀ b > 0, ∃ r : ℝ, 0 < r ∧ r < min (rLimit 5 (1 / 2) lam) (1 / 4) ∧ |r - 1 / 10| < b ∧
      |(optThreshFin 5 r (1 / 2) lam : ℝ) - (optThreshFin 5 (1 / 10) (1 / 2) lam : ℝ)| ≥ 1 := by
  intro lam
  have hlam_val : lam = 16 / 33 := by
    dsimp [lam]; rw [lambdaThreshCase1_zero_eq 5 (by omega) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)]; norm_num
  have hlam_pos : 0 < lam := by rw [hlam_val]; norm_num
  have hrl : (1 / 10 : ℝ) < rLimit 5 (1 / 2) lam := by
    rw [lt_rLimit_iff_lt_lambdaLimit (by omega) (by norm_num) hlam_pos (by norm_num),
      lambdaLimit_def, hlam_val]; norm_num
  have hopt_star : optThreshFin 5 (1 / 10) (1 / 2) lam = 0 :=
    ((optThreshFin_spec (N := 5) (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hlam_pos hrl).1).mpr (by rw [show (1 : ℝ) - ((5 : ℕ) - 1 : ℝ) * (1 / 10) = 3 / 5 by norm_num])
  refine ⟨hlam_val, hlam_pos, hrl, hopt_star, fun b hb ↦ ?_⟩
  let δ := min (b / 2) (1 / 20); have hδ_pos : 0 < δ := lt_min (half_pos hb) (by norm_num)
  have hδ_le : δ ≤ 1 / 20 := min_le_right _ _
  let r := (1 / 10 : ℝ) - δ
  have hr_pos : 0 < r := by dsimp [r]; linarith
  have hr_lt_tenth : r < 1 / 10 := by dsimp [r]; linarith
  have hr_ub : r ≤ 1 / (5 - 1 : ℝ) := by norm_num; linarith
  have hr_rl : r < rLimit 5 (1 / 2) lam := hr_lt_tenth.trans hrl
  have hlt0 : lambdaThreshCase1 5 (1 - (5 - 1 : ℝ) * r) r (1 / 2) 0 < lam := by
    rw [lambdaThreshCase1_zero_eq 5 (by omega) (by norm_num; linarith) hr_pos (by linarith)
      (by push_cast; ring) (by norm_num) (by norm_num), hlam_val]; push_cast
    rw [div_lt_div_iff₀ (mul_pos (by linarith) (by linarith)) (by norm_num)]; nlinarith
  have hne0 : optThreshFin 5 r (1 / 2) lam ≠ 0 := fun h0 ↦ not_lt_of_ge
    (((optThreshFin_spec (N := 5) (by omega) hr_pos hr_ub (by norm_num)
      (by norm_num) hlam_pos hr_rl).1).mp h0) hlt0
  refine ⟨r, hr_pos, lt_min hr_rl (by linarith), ?_, ?_⟩
  · rw [show r - 1 / 10 = -δ by dsimp [r]; ring, abs_neg, abs_of_pos hδ_pos]
    exact (min_le_left _ _).trans_lt (half_lt_self hb)
  · rw [hopt_star, Nat.cast_zero, sub_zero, abs_of_nonneg (Nat.cast_nonneg _)]
    exact Nat.one_le_cast.mpr (Nat.one_le_iff_ne_zero.mpr hne0)

/-- **Repaired compactness bound**: On any compact subinterval `[r_min, r_max] ⊂ (0, r_l)` with
`r_max ≤ 1 / (N - 1)`, `optThreshFin N r ρ lam` is uniformly bounded above by a finite `m : ℕ`. -/
theorem exists_optThreshFin_le_on_Icc {N : ℕ} (hN : 3 ≤ N) {ρ lam r_min r_max : ℝ}
    (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1) (hlam : 0 < lam)
    (hr_min : 0 < r_min) (hr_rl : r_max < rLimit N ρ lam)
    (hr_ub : r_max ≤ 1 / (N - 1 : ℝ)) :
    ∃ m : ℕ, ∀ r ∈ Set.Icc r_min r_max, optThreshFin N r ρ lam ≤ m := by
  let K := Set.Icc r_min r_max
  have hK_sub : K ⊆ Set.Ioc 0 (1 / (N - 1 : ℝ)) := fun _ ⟨h1, h2⟩ ↦
    ⟨hr_min.trans_le h1, h2.trans hr_ub⟩
  have hopen : ∀ r ∈ K, ∃ k : ℕ, ∃ V : Set ℝ, IsOpen V ∧ r ∈ V ∧
      ∀ r' ∈ K ∩ V, lam < lambdaThreshCase1 N (1 - (N - 1 : ℝ) * r') r' ρ k := by
    intro r hrK
    have hr_pos := hr_min.trans_le hrK.1; have hr_le := hrK.2.trans hr_ub
    have hN2 : 2 ≤ N := by omega
    have hp := one_sub_mul_nonneg hN2 hr_le
    have hpr : (1 - (N - 1 : ℝ) * r) + (N - 1 : ℝ) * r = 1 := sub_add_cancel _ _
    have hlt_lim := (lt_rLimit_iff_lt_lambdaLimit hN2 hρ₀ hlam hr_pos).mp (hrK.2.trans_lt hr_rl)
    obtain ⟨k, hk⟩ := ((tendsto_lambdaThreshCase1 N hN2 hp hr_pos
      (r_lt_one_of_three_le hN hp hr_pos.le hpr) hpr hρ₀ hρ₁.le).eventually
      (lt_mem_nhds hlt_lim)).exists
    have hev := (((continuousOn_lambdaThreshCase1 hN hρ₀ hρ₁.le k).mono hK_sub) r hrK).eventually
      (lt_mem_nhds hk)
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
    obtain ⟨δ, hδ, hball⟩ := hev
    exact ⟨k, Metric.ball r δ, Metric.isOpen_ball, Metric.mem_ball_self hδ,
      fun r' ⟨hK', hB⟩ ↦ hball hB hK'⟩
  choose k_of V_of hVo hr_mem hV_lt using hopen
  obtain ⟨s, hs⟩ := isCompact_Icc.elim_finite_subcover (fun x : K ↦ V_of x.1 x.2)
    (fun x ↦ hVo x.1 x.2) fun r hrK ↦ Set.mem_iUnion.mpr ⟨⟨r, hrK⟩, hr_mem r hrK⟩
  let g : K → ℕ := fun x ↦ k_of x.1 x.2
  refine ⟨s.sup g, fun r hrK ↦ ?_⟩
  obtain ⟨x, hx, hrU⟩ := Set.mem_iUnion₂.mp (hs hrK)
  have hr_pos := hr_min.trans_le hrK.1; have hr_le := hrK.2.trans hr_ub
  have hmono := lambdaThreshCase1_strictMono_r hN hr_pos hr_le hρ₀ hρ₁
  exact optThreshFin_le_of_le
    (exists_le_lambdaThreshCase1 hN hr_pos hr_le hρ₀ hρ₁ hlam (hrK.2.trans_lt hr_rl))
    ((hV_lt x.1 x.2 r ⟨hrK, hrU⟩).le.trans (hmono.monotone (Finset.le_sup (f := g) hx)))

private lemma exists_ball_iOc_of_lt {N : ℕ} (hN : 3 ≤ N) {ρ rStar y : ℝ} (hρ₀ : 0 < ρ)
    (hρ₁ : ρ ≤ 1) (hr : 0 < rStar) (hr_ub : rStar ≤ 1 / (N - 1 : ℝ)) (n : ℕ)
    (hlt : y < lambdaThreshCase1 N (1 - (N - 1 : ℝ) * rStar) rStar ρ n) :
    ∃ b > 0, ∀ r : ℝ, 0 < r → r ≤ 1 / (N - 1 : ℝ) → |r - rStar| < b →
      y < lambdaThreshCase1 N (1 - (N - 1 : ℝ) * r) r ρ n := by
  have hev := ((continuousOn_lambdaThreshCase1 hN hρ₀ hρ₁ n) rStar ⟨hr, hr_ub⟩).eventually
    (lt_mem_nhds hlt)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨b, hb, hball⟩ := hev
  exact ⟨b, hb, fun r h1 h2 h3 ↦ hball (by rwa [Real.dist_eq]) ⟨h1, h2⟩⟩

private lemma exists_ball_iOc_of_gt {N : ℕ} (hN : 3 ≤ N) {ρ rStar y : ℝ} (hρ₀ : 0 < ρ)
    (hρ₁ : ρ ≤ 1) (hr : 0 < rStar) (hr_ub : rStar ≤ 1 / (N - 1 : ℝ)) (n : ℕ)
    (hgt : lambdaThreshCase1 N (1 - (N - 1 : ℝ) * rStar) rStar ρ n < y) :
    ∃ b > 0, ∀ r : ℝ, 0 < r → r ≤ 1 / (N - 1 : ℝ) → |r - rStar| < b →
      lambdaThreshCase1 N (1 - (N - 1 : ℝ) * r) r ρ n < y := by
  have hev := ((continuousOn_lambdaThreshCase1 hN hρ₀ hρ₁ n) rStar ⟨hr, hr_ub⟩).eventually
    (gt_mem_nhds hgt)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨b, hb, hball⟩ := hev
  exact ⟨b, hb, fun r h1 h2 h3 ↦ hball (by rwa [Real.dist_eq]) ⟨h1, h2⟩⟩

/-- **Non-tie local constancy**: If `lam` avoids all intersection thresholds at `rStar < r_l`,
then `optThreshFin N r ρ lam = optThreshFin N rStar ρ lam` on a neighborhood of `rStar`. -/
theorem exists_ball_optThreshFin_eq {N : ℕ} (hN : 3 ≤ N) {ρ lam rStar : ℝ}
    (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1) (hlam : 0 < lam)
    (hr : 0 < rStar) (hr_ub : rStar ≤ 1 / (N - 1 : ℝ)) (hrl : rStar < rLimit N ρ lam)
    (hnotie : ∀ n : ℕ, lam ≠ lambdaThreshCase1 N (1 - (N - 1 : ℝ) * rStar) rStar ρ n) :
    ∃ b > 0, ∀ r : ℝ, 0 < r → r ≤ 1 / (N - 1 : ℝ) → |r - rStar| < b →
      optThreshFin N r ρ lam = optThreshFin N rStar ρ lam := by
  have hspec := optThreshFin_spec hN hr hr_ub hρ₀ hρ₁ hlam hrl
  let b₀ := (rLimit N ρ lam - rStar) / 2; have hb₀ : 0 < b₀ := half_pos (sub_pos.mpr hrl)
  rcases Nat.eq_zero_or_pos (optThreshFin N rStar ρ lam) with h0 | hpos
  · obtain ⟨b₁, hb₁, hb1⟩ := exists_ball_iOc_of_lt hN hρ₀ hρ₁.le hr hr_ub 0
      (lt_of_le_of_ne (hspec.1.mp h0) (hnotie 0))
    refine ⟨min b₀ b₁, lt_min hb₀ hb₁, fun r hr0 hrub hdist ↦ ?_⟩
    have hr_rl : r < rLimit N ρ lam := by
      have : r - rStar < b₀ := (le_abs_self _).trans_lt (hdist.trans_le (min_le_left _ _))
      dsimp [b₀] at this; linarith
    rw [h0]
    exact ((optThreshFin_spec hN hr0 hrub hρ₀ hρ₁ hlam hr_rl).1).mpr
      (hb1 r hr0 hrub (hdist.trans_le (min_le_right _ _))).le
  · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
    obtain ⟨hm_lt, hm_le⟩ := (hspec.2.1 m).mp hm
    obtain ⟨b₁, hb₁, hb1⟩ := exists_ball_iOc_of_gt hN hρ₀ hρ₁.le hr hr_ub m hm_lt
    obtain ⟨b₂, hb₂, hb2⟩ := exists_ball_iOc_of_lt hN hρ₀ hρ₁.le hr hr_ub (m + 1)
      (lt_of_le_of_ne hm_le (hnotie (m + 1)))
    refine ⟨min b₀ (min b₁ b₂), lt_min hb₀ (lt_min hb₁ hb₂), fun r hr0 hrub hdist ↦ ?_⟩
    have hr_rl : r < rLimit N ρ lam := by
      have : r - rStar < b₀ := (le_abs_self _).trans_lt (hdist.trans_le (min_le_left _ _))
      dsimp [b₀] at this; linarith
    rw [hm]
    exact ((optThreshFin_spec hN hr0 hrub hρ₀ hρ₁ hlam hr_rl).2.1 m).mpr
      ⟨hb1 r hr0 hrub (hdist.trans_le ((min_le_right _ _).trans (min_le_left _ _))),
       (hb2 r hr0 hrub (hdist.trans_le ((min_le_right _ _).trans (min_le_right _ _)))).le⟩

/-- **Tie-point confinement & co-optimality**: At a tie point
`lam = lambdaThreshCase1 N (1 - (N - 1) rStar) rStar ρ n₀`, thresholds `n₀` and `n₀ + 1` both
achieve `optimalAvgCost N rStar ρ lam`, `optThreshFin N rStar ρ lam = n₀`, and
`optThreshFin N r ρ lam ∈ {n₀, n₀ + 1}` for all valid `r` sufficiently close to `rStar`. -/
theorem exists_ball_optThreshFin_mem_pair {N : ℕ} (hN : 3 ≤ N) {ρ lam rStar : ℝ}
    (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1) (hlam : 0 < lam)
    (hr : 0 < rStar) (hr_ub : rStar ≤ 1 / (N - 1 : ℝ)) (hrl : rStar < rLimit N ρ lam)
    {n₀ : ℕ} (htie : lam = lambdaThreshCase1 N (1 - (N - 1 : ℝ) * rStar) rStar ρ n₀) :
    optThreshFin N rStar ρ lam = n₀ ∧
    avgMaoiiCase1 N (1 - (N - 1 : ℝ) * rStar) rStar ρ n₀ + lam * avgActiveCase1 ρ n₀ =
      optimalAvgCost N rStar ρ lam ∧
    avgMaoiiCase1 N (1 - (N - 1 : ℝ) * rStar) rStar ρ (n₀ + 1) +
        lam * avgActiveCase1 ρ (n₀ + 1) = optimalAvgCost N rStar ρ lam ∧
    ∃ b > 0, ∀ r : ℝ, 0 < r → r ≤ 1 / (N - 1 : ℝ) → |r - rStar| < b →
      optThreshFin N r ρ lam = n₀ ∨ optThreshFin N r ρ lam = n₀ + 1 := by
  set p := 1 - (N - 1 : ℝ) * rStar
  have hmono := lambdaThreshCase1_strictMono_r hN hr hr_ub hρ₀ hρ₁
  have hspec := optThreshFin_spec hN hr hr_ub hρ₀ hρ₁ hlam hrl
  have hopt_n₀ : optThreshFin N rStar ρ lam = n₀ := by
    cases n₀ with
    | zero => exact hspec.1.mpr htie.le
    | succ m => exact (hspec.2.1 m).mpr ⟨htie ▸ hmono (Nat.lt_succ_self m), htie.le⟩
  have hc0 : avgMaoiiCase1 N p rStar ρ n₀ + lam * avgActiveCase1 ρ n₀ =
      optimalAvgCost N rStar ρ lam := by
    rw [optimalAvgCost_def, ite_eq_left_iff.mpr fun h ↦ (h hrl).elim, hopt_n₀]
  have hc1 : avgMaoiiCase1 N p rStar ρ (n₀ + 1) + lam * avgActiveCase1 ρ (n₀ + 1) =
      avgMaoiiCase1 N p rStar ρ n₀ + lam * avgActiveCase1 ρ n₀ := by
    rw [avgActiveCase1_eq hρ₀ hρ₁.le, avgActiveCase1_eq hρ₀ hρ₁.le, htie]
    have hd0 : (n₀ : ℝ) * ρ + 1 ≠ 0 := by positivity
    have hd1 : (((n₀ + 1 : ℕ) : ℝ) * ρ + 1) ≠ 0 := by positivity
    have hdiff : 1 / ((n₀ : ℝ) * ρ + 1) - 1 / (((n₀ + 1 : ℕ) : ℝ) * ρ + 1) ≠ 0 := by
      rw [show 1 / ((n₀ : ℝ) * ρ + 1) - 1 / (((n₀ + 1 : ℕ) : ℝ) * ρ + 1) =
          ρ / (((n₀ : ℝ) * ρ + 1) * (((n₀ + 1 : ℕ) : ℝ) * ρ + 1)) by
        push_cast; field_simp [hd0, hd1]; ring]
      exact div_ne_zero hρ₀.ne' (mul_ne_zero hd0 hd1)
    have hsub : lambdaThreshCase1 N p rStar ρ n₀ *
        (1 / ((n₀ : ℝ) * ρ + 1) - 1 / (((n₀ + 1 : ℕ) : ℝ) * ρ + 1)) =
        avgMaoiiCase1 N p rStar ρ (n₀ + 1) - avgMaoiiCase1 N p rStar ρ n₀ := by
      rw [lambdaThreshCase1_def, div_mul_cancel₀ _ hdiff]
    linarith [hsub]
  let b₀ := (rLimit N ρ lam - rStar) / 2; have hb₀ : 0 < b₀ := half_pos (sub_pos.mpr hrl)
  obtain ⟨b₁, hb₁, hb1⟩ := exists_ball_iOc_of_lt hN hρ₀ hρ₁.le hr hr_ub (n₀ + 1)
    (htie ▸ hmono (Nat.lt_succ_self n₀))
  refine ⟨hopt_n₀, hc0, hc1.trans hc0, ?_⟩
  cases n₀ with
  | zero =>
    refine ⟨min b₀ b₁, lt_min hb₀ hb₁, fun r hr0 hrub hdist ↦ ?_⟩
    have hr_rl : r < rLimit N ρ lam := by
      have : r - rStar < b₀ := (le_abs_self _).trans_lt (hdist.trans_le (min_le_left _ _))
      dsimp [b₀] at this; linarith
    have hle1 := optThreshFin_le_of_le (exists_le_lambdaThreshCase1 hN hr0 hrub hρ₀ hρ₁ hlam hr_rl)
      (hb1 r hr0 hrub (hdist.trans_le (min_le_right _ _))).le
    omega
  | succ m =>
    obtain ⟨b₂, hb₂, hb2⟩ := exists_ball_iOc_of_gt hN hρ₀ hρ₁.le hr hr_ub m
      (htie ▸ hmono (Nat.lt_succ_self m))
    refine ⟨min b₀ (min b₁ b₂), lt_min hb₀ (lt_min hb₁ hb₂), fun r hr0 hrub hdist ↦ ?_⟩
    have hr_rl : r < rLimit N ρ lam := by
      have : r - rStar < b₀ := (le_abs_self _).trans_lt (hdist.trans_le (min_le_left _ _))
      dsimp [b₀] at this; linarith
    have hex := exists_le_lambdaThreshCase1 hN hr0 hrub hρ₀ hρ₁ hlam hr_rl
    have hle_ub := optThreshFin_le_of_le hex
      (hb1 r hr0 hrub (hdist.trans_le ((min_le_right _ _).trans (min_le_left _ _)))).le
    have hgt_r := hb2 r hr0 hrub (hdist.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
    have hge_lb : m + 1 ≤ optThreshFin N r ρ lam := by
      by_contra hlt_lb; push Not at hlt_lb
      exact not_lt_of_ge (le_lambdaThreshCase1_optThreshFin hex)
        (((lambdaThreshCase1_strictMono_r hN hr0 hrub hρ₀ hρ₁).monotone
          (Nat.lt_succ_iff.mp hlt_lb)).trans_lt hgt_r)
    omega

end OptimalThresholdMap

end Papers.arxiv_2210_09681

end
