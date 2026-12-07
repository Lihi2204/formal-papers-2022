module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ziqi Zhou, Onur Günlü, Rafael G. L.
   D'Oliveira, Muriel Médard, Parastoo Sadeghi, Rafael F. Schaefer, "Rainbow Differential
   Privacy", arXiv:2202.03974 (v2), https://arxiv.org/abs/2202.03974. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_03974.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Closed-Form Three-Color Line Formulas, Thresholds, and DP Constraints

This module defines the thresholds and piecewise closed-form output probabilities from Section 4 of
*Rainbow Differential Privacy* (`arXiv:2202.03974v2`) and verifies nonnegativity, unit-sum
partitioning, monotonicity, and all eight pure $\varepsilon$-DP adjacency constraints.

## Main declarations

- `Papers.arxiv_2202_03974.boundaryDist3`, `Papers.arxiv_2202_03974.thresholdT`,
  `Papers.arxiv_2202_03974.tauB`, `Papers.arxiv_2202_03974.tauR`: boundary distribution on
  `Color3`, threshold $\overline{T} = (e^\varepsilon + 1)^{-1}$, and regime thresholds $\tau_B$,
  $\tau_R$.
- `Papers.arxiv_2202_03974.bStar`, `Papers.arxiv_2202_03974.rMid`,
  `Papers.arxiv_2202_03974.rStar`, `Papers.arxiv_2202_03974.gStar`: closed-form optimal
  probabilities on the $(n, \mathrm{rainbowBRG})$-line.
- `Papers.arxiv_2202_03974.tauR_le_tauB`, `Papers.arxiv_2202_03974.succ_le_tauB_iff`,
  `Papers.arxiv_2202_03974.succ_le_tauR_iff`: threshold characterizations.
- `Papers.arxiv_2202_03974.bStar_sum_add_rStar_add_gStar`,
  `Papers.arxiv_2202_03974.bStar_nonneg`, `Papers.arxiv_2202_03974.rStar_nonneg`,
  `Papers.arxiv_2202_03974.gStar_nonneg`, `Papers.arxiv_2202_03974.bStar_dp`,
  `Papers.arxiv_2202_03974.rStar_dp`, `Papers.arxiv_2202_03974.gStar_dp`,
  `Papers.arxiv_2202_03974.exp_mul_rStar_sub_pred`,
  `Papers.arxiv_2202_03974.twoColor_tauR_eq_zero`, `Papers.arxiv_2202_03974.twoColor_rMid_eq`,
  `Papers.arxiv_2202_03974.twoColor_gStar_eq_zero`,
  `Papers.arxiv_2202_03974.twoColor_bStar_add_rStar`,
  `Papers.arxiv_2202_03974.twoColor_rStar_of_tauB_lt`: simplex, DP, and $G_0 = 0$ identities.

## Source correspondence

From `ISIT2022Paper_v9_forArxivAdapted.tex` (`arXiv:2202.03974v2`),
Section 4 (`Optimal Line Graphs for 3-Colored Rainbows`):

- Eqs. , , : `tauB`, `tauR`,
  `thresholdT`, `tauR_le_tauB`, `succ_le_tauB_iff`, `succ_le_tauR_iff`.
- Eqs. –: `bStar_nonneg`,
  `rStar_nonneg`, `gStar_nonneg`, `bStar_sum_add_rStar_add_gStar`, `bStar_dp`, `rStar_dp`,
  `gStar_dp`.
- Eq. : `rMid`.
- Unlabelled Corollary (2-color recovery): `twoColor_tauR_eq_zero`, `twoColor_rMid_eq`,
  `twoColor_gStar_eq_zero`, `twoColor_bStar_add_rStar`, `twoColor_rStar_of_tauB_lt`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2202_03974

open InformationTheory ProbabilityTheory

section BoundaryAndThresholds

/-- Canonical boundary distribution on `Color3` assigning `(B₀, R₀, G₀)` to
`(.blue, .red, .green)`. -/
def boundaryDist3 (B₀ R₀ G₀ : ℝ) : Color3 → ℝ
  | .blue => B₀
  | .red => R₀
  | .green => G₀

@[simp]
lemma boundaryDist3_blue (B₀ R₀ G₀ : ℝ) : boundaryDist3 B₀ R₀ G₀ .blue = B₀ := by rfl

@[simp]
lemma boundaryDist3_red (B₀ R₀ G₀ : ℝ) : boundaryDist3 B₀ R₀ G₀ .red = R₀ := by rfl

@[simp]
lemma boundaryDist3_green (B₀ R₀ G₀ : ℝ) : boundaryDist3 B₀ R₀ G₀ .green = G₀ := by rfl

/-- Sum of a real-valued function over `Color3`. -/
lemma sum_color3 (f : Color3 → ℝ) : ∑ c : Color3, f c = f .blue + f .red + f .green := by
  have huniv : (Finset.univ : Finset Color3) = {.blue, .red, .green} := rfl
  rw [huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton, add_assoc]

/-- Characterization of when `boundaryDist3 B₀ R₀ G₀` is a probability distribution on `Color3`. -/
lemma isProbDist_boundaryDist3_iff (B₀ R₀ G₀ : ℝ) :
    IsProbDist (boundaryDist3 B₀ R₀ G₀) ↔ 0 ≤ B₀ ∧ 0 ≤ R₀ ∧ 0 ≤ G₀ ∧ B₀ + R₀ + G₀ = 1 := by
  rw [isProbDist_iff, sum_color3]
  simp only [boundaryDist3_blue, boundaryDist3_red, boundaryDist3_green]
  constructor
  · rintro ⟨hnn, hsum⟩
    exact ⟨hnn .blue, hnn .red, hnn .green, hsum⟩
  · rintro ⟨hB, hR, hG, hsum⟩
    refine ⟨fun c ↦ ?_, hsum⟩
    cases c <;> assumption

/-- Threshold probability $\overline{T} = (e^\varepsilon + 1)^{-1}$. -/
noncomputable def thresholdT (ε : ℝ) : ℝ := (Real.exp ε + 1)⁻¹

lemma thresholdT_def (ε : ℝ) : thresholdT ε = (Real.exp ε + 1)⁻¹ := by rfl

/-- Positivity of `thresholdT ε`. -/
lemma thresholdT_pos (ε : ℝ) : 0 < thresholdT ε := by
  rw [thresholdT_def]
  positivity

/-- Index threshold $\tau_B$ for the first-preference color `blue`. -/
noncomputable def tauB (ε B₀ : ℝ) : ℕ :=
  Int.toNat ⌊max (-Real.log (B₀ * (Real.exp ε + 1)) / ε + 1) 0⌋

lemma tauB_def (ε B₀ : ℝ) :
    tauB ε B₀ = Int.toNat ⌊max (-Real.log (B₀ * (Real.exp ε + 1)) / ε + 1) 0⌋ := by rfl

/-- Index threshold $\tau_R$ for the second-preference color `red`. -/
noncomputable def tauR (ε B₀ R₀ : ℝ) : ℕ :=
  Int.toNat ⌊max (-Real.log ((B₀ + R₀) * (Real.exp ε + 1)) / ε + 1) 0⌋

lemma tauR_def (ε B₀ R₀ : ℝ) :
    tauR ε B₀ R₀ = Int.toNat ⌊max (-Real.log ((B₀ + R₀) * (Real.exp ε + 1)) / ε + 1) 0⌋ := by
  rfl

private lemma mul_le_one_of_le_thresholdT {ε x : ℝ} (h : x ≤ thresholdT ε) :
    (Real.exp ε + 1) * x ≤ 1 := by
  rw [thresholdT_def, ← one_div, le_div_iff₀ (by positivity)] at h
  linarith

private lemma one_lt_mul_of_thresholdT_lt {ε x : ℝ} (h : thresholdT ε < x) :
    1 < (Real.exp ε + 1) * x := by
  rw [thresholdT_def, ← one_div, div_lt_iff₀ (by positivity)] at h
  linarith

private lemma succ_le_tau_aux_iff {ε x : ℝ} (hε : 0 < ε) (hx : 0 < x) (i : ℕ) :
    i + 1 ≤ Int.toNat ⌊max (-Real.log (x * (Real.exp ε + 1)) / ε + 1) 0⌋ ↔
      Real.exp ((i : ℝ) * ε) * x ≤ thresholdT ε := by
  set r : ℝ := -Real.log (x * (Real.exp ε + 1)) / ε + 1
  have hfl : 0 ≤ ⌊max r 0⌋ := Int.floor_nonneg.mpr (le_max_right r 0)
  have hcast : ((Int.toNat ⌊max r 0⌋ : ℕ) : ℤ) = ⌊max r 0⌋ := Int.toNat_of_nonneg hfl
  have h1 : i + 1 ≤ Int.toNat ⌊max r 0⌋ ↔ ((i + 1 : ℕ) : ℝ) ≤ max r 0 := by
    rw [← Int.ofNat_le, hcast, Int.le_floor]
    exact Iff.rfl
  have hpos : (0 : ℝ) < ((i + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos i)
  have h2 : ((i + 1 : ℕ) : ℝ) ≤ max r 0 ↔ ((i + 1 : ℕ) : ℝ) ≤ r := by
    rw [le_max_iff]
    exact ⟨fun h ↦ h.resolve_right (not_le_of_gt hpos), Or.inl⟩
  have h3 : ((i + 1 : ℕ) : ℝ) ≤ r ↔ (i : ℝ) * ε ≤ -Real.log (x * (Real.exp ε + 1)) := by
    simp only [r, Nat.cast_add, Nat.cast_one, add_le_add_iff_right, le_div_iff₀ hε]
  have h4 : (i : ℝ) * ε ≤ -Real.log (x * (Real.exp ε + 1)) ↔
      x * (Real.exp ε + 1) ≤ Real.exp (-((i : ℝ) * ε)) := by
    rw [le_neg, Real.log_le_iff_le_exp (by positivity)]
  have h5 : x * (Real.exp ε + 1) ≤ Real.exp (-((i : ℝ) * ε)) ↔
      Real.exp ((i : ℝ) * ε) * x ≤ thresholdT ε := by
    rw [thresholdT_def, ← one_div, le_div_iff₀ (by positivity), Real.exp_neg]
    have hexp : 0 < Real.exp ((i : ℝ) * ε) := Real.exp_pos _
    constructor
    · intro h
      have hm := mul_le_mul_of_nonneg_left h hexp.le
      rw [mul_inv_cancel₀ hexp.ne'] at hm
      linarith
    · intro h
      have hm := mul_le_mul_of_nonneg_left h (inv_pos.mpr hexp).le
      rw [← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hexp.ne', one_mul] at hm
      linarith
  exact h1.trans (h2.trans (h3.trans (h4.trans h5)))

/-- Threshold characterization for $\tau_B$: $i + 1 \le \tau_B \iff e^{i\varepsilon} B_0 \le
\overline{T}$. -/
lemma succ_le_tauB_iff {ε B₀ : ℝ} (hε : 0 < ε) (hB : 0 < B₀) (i : ℕ) :
    i + 1 ≤ tauB ε B₀ ↔ Real.exp ((i : ℝ) * ε) * B₀ ≤ thresholdT ε :=
  succ_le_tau_aux_iff hε hB i

/-- Threshold characterization for $\tau_R$: $i + 1 \le \tau_R \iff e^{i\varepsilon} (B_0 + R_0)
\le \overline{T}$. -/
lemma succ_le_tauR_iff {ε B₀ R₀ : ℝ} (hε : 0 < ε) (hB : 0 < B₀) (hR : 0 ≤ R₀) (i : ℕ) :
    i + 1 ≤ tauR ε B₀ R₀ ↔ Real.exp ((i : ℝ) * ε) * (B₀ + R₀) ≤ thresholdT ε :=
  succ_le_tau_aux_iff hε (by linarith) i

/-- Ordering of index thresholds: $\tau_R \le \tau_B$ when $R_0 \ge 0$. -/
lemma tauR_le_tauB {ε B₀ R₀ : ℝ} (hε : 0 < ε) (hB : 0 < B₀) (hR : 0 ≤ R₀) :
    tauR ε B₀ R₀ ≤ tauB ε B₀ := by
  by_cases h0 : tauR ε B₀ R₀ = 0
  · simp [h0]
  · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero h0
    have hleR : k + 1 ≤ tauR ε B₀ R₀ := by omega
    rw [succ_le_tauR_iff hε hB hR] at hleR
    have hleB : Real.exp ((k : ℝ) * ε) * B₀ ≤ thresholdT ε :=
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hR) (Real.exp_pos _).le).trans hleR
    have hk1 : k + 1 ≤ tauB ε B₀ := (succ_le_tauB_iff hε hB k).mpr hleB
    omega

end BoundaryAndThresholds

section ClosedFormDefs

/-- Optimal probability $B^*_i$ of outputting `blue` at distance $i$ from the boundary. -/
noncomputable def bStar (ε B₀ : ℝ) (i : ℕ) : ℝ :=
  if i ≤ tauB ε B₀ then Real.exp ((i : ℝ) * ε) * B₀
  else 1 - Real.exp (-((i : ℝ) - tauB ε B₀) * ε) +
    Real.exp (-((i : ℝ) - 2 * tauB ε B₀) * ε) * B₀

lemma bStar_of_le {ε B₀ : ℝ} {i : ℕ} (hi : i ≤ tauB ε B₀) :
    bStar ε B₀ i = Real.exp ((i : ℝ) * ε) * B₀ := by simp [bStar, hi]

lemma bStar_of_gt {ε B₀ : ℝ} {i : ℕ} (hi : tauB ε B₀ < i) :
    bStar ε B₀ i = 1 - Real.exp (-((i : ℝ) - tauB ε B₀) * ε) +
      Real.exp (-((i : ℝ) - 2 * tauB ε B₀) * ε) * B₀ := by
  simp [bStar, not_le_of_gt hi]

@[simp]
lemma bStar_zero (ε B₀ : ℝ) : bStar ε B₀ 0 = B₀ := by
  rw [bStar_of_le (Nat.zero_le _)]
  simp

/-- Intermediate-regime expression $R_{\mathrm{Mid}}(i)$ for `red` when $\tau_R < i \le \tau_B$. -/
noncomputable def rMid (ε B₀ R₀ : ℝ) (i : ℕ) : ℝ :=
  1 - Real.exp (-((i : ℝ) - tauR ε B₀ R₀) * ε) - Real.exp ((i : ℝ) * ε) * B₀ +
    Real.exp (-((i : ℝ) - 2 * tauR ε B₀ R₀) * ε) * (B₀ + R₀)

lemma rMid_def (ε B₀ R₀ : ℝ) (i : ℕ) :
    rMid ε B₀ R₀ i = 1 - Real.exp (-((i : ℝ) - tauR ε B₀ R₀) * ε) - Real.exp ((i : ℝ) * ε) * B₀ +
      Real.exp (-((i : ℝ) - 2 * tauR ε B₀ R₀) * ε) * (B₀ + R₀) := by rfl

/-- Optimal probability $R^*_i$ of outputting `red` at distance $i$ from the boundary. -/
noncomputable def rStar (ε B₀ R₀ : ℝ) (i : ℕ) : ℝ :=
  if i ≤ tauR ε B₀ R₀ then Real.exp ((i : ℝ) * ε) * R₀
  else if i ≤ tauB ε B₀ then rMid ε B₀ R₀ i
  else Real.exp (-((i : ℝ) - tauB ε B₀) * ε) * rMid ε B₀ R₀ (tauB ε B₀)

lemma rStar_of_le_tauR {ε B₀ R₀ : ℝ} {i : ℕ} (hi : i ≤ tauR ε B₀ R₀) :
    rStar ε B₀ R₀ i = Real.exp ((i : ℝ) * ε) * R₀ := by simp [rStar, hi]

lemma rStar_of_tauR_lt_le_tauB {ε B₀ R₀ : ℝ} {i : ℕ} (hR : tauR ε B₀ R₀ < i)
    (hB : i ≤ tauB ε B₀) :
    rStar ε B₀ R₀ i = rMid ε B₀ R₀ i := by
  simp [rStar, not_le_of_gt hR, hB]

lemma rStar_of_tauB_lt {ε B₀ R₀ : ℝ} {i : ℕ} (hR : tauR ε B₀ R₀ < i) (hB : tauB ε B₀ < i) :
    rStar ε B₀ R₀ i = Real.exp (-((i : ℝ) - tauB ε B₀) * ε) * rMid ε B₀ R₀ (tauB ε B₀) := by
  simp [rStar, not_le_of_gt hR, not_le_of_gt hB]

@[simp]
lemma rStar_zero (ε B₀ R₀ : ℝ) : rStar ε B₀ R₀ 0 = R₀ := by
  rw [rStar_of_le_tauR (Nat.zero_le _)]
  simp

/-- Optimal probability $G^*_i$ of outputting `green` at distance $i$ from the boundary. -/
noncomputable def gStar (ε B₀ R₀ : ℝ) (i : ℕ) : ℝ :=
  if i ≤ tauR ε B₀ R₀ then 1 - Real.exp ((i : ℝ) * ε) * (B₀ + R₀)
  else Real.exp (-((i : ℝ) - tauR ε B₀ R₀) * ε) *
    (1 - Real.exp ((tauR ε B₀ R₀ : ℝ) * ε) * (B₀ + R₀))

lemma gStar_of_le {ε B₀ R₀ : ℝ} {i : ℕ} (hi : i ≤ tauR ε B₀ R₀) :
    gStar ε B₀ R₀ i = 1 - Real.exp ((i : ℝ) * ε) * (B₀ + R₀) := by simp [gStar, hi]

lemma gStar_of_gt {ε B₀ R₀ : ℝ} {i : ℕ} (hi : tauR ε B₀ R₀ < i) :
    gStar ε B₀ R₀ i = Real.exp (-((i : ℝ) - tauR ε B₀ R₀) * ε) *
      (1 - Real.exp ((tauR ε B₀ R₀ : ℝ) * ε) * (B₀ + R₀)) := by
  simp [gStar, not_le_of_gt hi]

@[simp]
lemma gStar_zero (ε B₀ R₀ : ℝ) : gStar ε B₀ R₀ 0 = 1 - (B₀ + R₀) := by
  rw [gStar_of_le (Nat.zero_le _)]
  simp

end ClosedFormDefs

section AlgebraicAndDPLemmas

private lemma threshold_gap_identity (ε x : ℝ) :
    (1 - Real.exp (-ε) * (1 - x)) - Real.exp ε * x =
      (1 - Real.exp (-ε)) * (1 - (Real.exp ε + 1) * x) := by
  rw [Real.exp_neg]
  have hexp : Real.exp ε ≠ 0 := Real.exp_ne_zero ε
  field_simp
  ring

private lemma green_exp_identity (ε x : ℝ) :
    Real.exp ε * (1 - Real.exp ε * x) - (1 - x) =
      (Real.exp ε - 1) * (1 - (Real.exp ε + 1) * x) := by
  ring

private lemma exp_succ_mul (i : ℕ) (ε : ℝ) :
    Real.exp (((i + 1 : ℕ) : ℝ) * ε) = Real.exp ε * Real.exp ((i : ℝ) * ε) := by
  rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, Real.exp_add, mul_comm]

private lemma rMid_tauR (ε B₀ R₀ : ℝ) :
    rMid ε B₀ R₀ (tauR ε B₀ R₀) = Real.exp ((tauR ε B₀ R₀ : ℝ) * ε) * R₀ := by
  rw [rMid_def]
  have h1 : -(((tauR ε B₀ R₀ : ℕ) : ℝ) - tauR ε B₀ R₀) * ε = 0 := by ring
  have h2 : -(((tauR ε B₀ R₀ : ℕ) : ℝ) - 2 * tauR ε B₀ R₀) * ε = (tauR ε B₀ R₀ : ℝ) * ε := by
    ring
  rw [h1, h2, Real.exp_zero]
  ring

private lemma rStar_eq_rMid_of_le {ε B₀ R₀ : ℝ} {i : ℕ}
    (hR : tauR ε B₀ R₀ ≤ i) (hB : i ≤ tauB ε B₀) :
    rStar ε B₀ R₀ i = rMid ε B₀ R₀ i := by
  rcases eq_or_lt_of_le hR with rfl | hlt
  · rw [rStar_of_le_tauR le_rfl, rMid_tauR]
  · exact rStar_of_tauR_lt_le_tauB hlt hB

/-- Step recurrence for `bStar` when $i + 1 \le \tau_B$: $B^*_{i+1} = e^\varepsilon B^*_i$. -/
lemma bStar_succ_of_le {ε B₀ : ℝ} {i : ℕ} (hi : i + 1 ≤ tauB ε B₀) :
    bStar ε B₀ (i + 1) = Real.exp ε * bStar ε B₀ i := by
  rw [bStar_of_le hi, bStar_of_le (Nat.le_of_succ_le hi), exp_succ_mul]
  ring

/-- Step recurrence for `bStar` when $\tau_B \le i$: $B^*_{i+1} = 1 - e^{-\varepsilon}(1 -
B^*_i)$. -/
lemma bStar_succ_of_ge {ε B₀ : ℝ} {i : ℕ} (hi : tauB ε B₀ ≤ i) :
    bStar ε B₀ (i + 1) = 1 - Real.exp (-ε) * (1 - bStar ε B₀ i) := by
  rw [bStar_of_gt (Nat.lt_succ_of_le hi)]
  rcases eq_or_lt_of_le hi with rfl | hlt
  · rw [bStar_of_le le_rfl, Nat.cast_succ]
    have h1 : -(((tauB ε B₀ : ℝ) + 1) - tauB ε B₀) * ε = -ε := by ring
    have h2 : -(((tauB ε B₀ : ℝ) + 1) - 2 * tauB ε B₀) * ε = -ε + (tauB ε B₀ : ℝ) * ε := by
      ring
    rw [h1, h2, Real.exp_add]
    ring
  · rw [bStar_of_gt hlt, Nat.cast_succ]
    have h1 : -(((i : ℝ) + 1) - tauB ε B₀) * ε = -ε + -((i : ℝ) - tauB ε B₀) * ε := by ring
    have h2 : -(((i : ℝ) + 1) - 2 * tauB ε B₀) * ε = -ε + -((i : ℝ) - 2 * tauB ε B₀) * ε := by
      ring
    rw [h1, h2, Real.exp_add, Real.exp_add]
    ring

private lemma gStar_succ_of_ge {ε B₀ R₀ : ℝ} {i : ℕ} (hi : tauR ε B₀ R₀ ≤ i) :
    gStar ε B₀ R₀ (i + 1) = Real.exp (-ε) * gStar ε B₀ R₀ i := by
  rw [gStar_of_gt (Nat.lt_succ_of_le hi)]
  rcases eq_or_lt_of_le hi with rfl | hlt
  · rw [gStar_of_le le_rfl, Nat.cast_succ]
    have h1 : -(((tauR ε B₀ R₀ : ℝ) + 1) - tauR ε B₀ R₀) * ε = -ε := by ring
    rw [h1]
  · rw [gStar_of_gt hlt, Nat.cast_succ]
    have h1 : -(((i : ℝ) + 1) - tauR ε B₀ R₀) * ε = -ε + -((i : ℝ) - tauR ε B₀ R₀) * ε := by
      ring
    rw [h1, Real.exp_add, mul_assoc]

private lemma rMid_succ (ε B₀ R₀ : ℝ) (i : ℕ) :
    rMid ε B₀ R₀ (i + 1) = 1 - Real.exp (((i + 1 : ℕ) : ℝ) * ε) * B₀ -
      Real.exp (-ε) * (1 - Real.exp ((i : ℝ) * ε) * B₀ - rMid ε B₀ R₀ i) := by
  rw [rMid_def, rMid_def, Nat.cast_add, Nat.cast_one]
  have h1 : -(((i : ℝ) + 1) - tauR ε B₀ R₀) * ε = -ε + -((i : ℝ) - tauR ε B₀ R₀) * ε := by ring
  have h2 : -(((i : ℝ) + 1) - 2 * tauR ε B₀ R₀) * ε =
      -ε + -((i : ℝ) - 2 * tauR ε B₀ R₀) * ε := by ring
  rw [h1, h2, Real.exp_add, Real.exp_add]
  ring

private lemma rStar_succ_of_tauR_le_le_tauB {ε B₀ R₀ : ℝ} {i : ℕ}
    (hR : tauR ε B₀ R₀ ≤ i) (hB : i + 1 ≤ tauB ε B₀) :
    rStar ε B₀ R₀ (i + 1) = 1 - Real.exp ε * bStar ε B₀ i -
      Real.exp (-ε) * (1 - bStar ε B₀ i - rStar ε B₀ R₀ i) := by
  have hiB : i ≤ tauB ε B₀ := Nat.le_of_succ_le hB
  rw [rStar_of_tauR_lt_le_tauB (Nat.lt_succ_of_le hR) hB, rMid_succ, bStar_of_le hiB,
    rStar_eq_rMid_of_le hR hiB, exp_succ_mul]
  ring

/-- Step recurrence for `rStar` when $\tau_B \le i$: $R^*_{i+1} = e^{-\varepsilon} R^*_i$. -/
lemma rStar_succ_of_tauB_le {ε B₀ R₀ : ℝ} {i : ℕ}
    (hRB : tauR ε B₀ R₀ ≤ tauB ε B₀) (hi : tauB ε B₀ ≤ i) :
    rStar ε B₀ R₀ (i + 1) = Real.exp (-ε) * rStar ε B₀ R₀ i := by
  rw [rStar_of_tauB_lt (lt_of_le_of_lt hRB (Nat.lt_succ_of_le hi)) (Nat.lt_succ_of_le hi)]
  rcases eq_or_lt_of_le hi with rfl | hlt
  · rw [rStar_eq_rMid_of_le hRB le_rfl, Nat.cast_succ]
    have h1 : -(((tauB ε B₀ : ℝ) + 1) - tauB ε B₀) * ε = -ε := by ring
    rw [h1]
  · rw [rStar_of_tauB_lt (lt_of_le_of_lt hRB hlt) hlt, Nat.cast_succ]
    have h1 : -(((i : ℝ) + 1) - tauB ε B₀) * ε = -ε + -((i : ℝ) - tauB ε B₀) * ε := by ring
    rw [h1, Real.exp_add, mul_assoc]

/-- Partition of unity: `bStar + rStar + gStar = 1` at every index $i$. -/
lemma bStar_sum_add_rStar_add_gStar {ε B₀ R₀ : ℝ} (hε : 0 < ε) (hB : 0 < B₀) (hR : 0 ≤ R₀)
    (i : ℕ) :
    bStar ε B₀ i + rStar ε B₀ R₀ i + gStar ε B₀ R₀ i = 1 := by
  have hRB := tauR_le_tauB hε hB hR
  induction i with
  | zero => simp
  | succ i ih =>
    by_cases h1 : i + 1 ≤ tauR ε B₀ R₀
    · rw [bStar_of_le (h1.trans hRB), rStar_of_le_tauR h1, gStar_of_le h1]
      ring
    · have hiR : tauR ε B₀ R₀ ≤ i := by omega
      rw [gStar_succ_of_ge hiR]
      by_cases h2 : i + 1 ≤ tauB ε B₀
      · rw [bStar_succ_of_le h2, rStar_succ_of_tauR_le_le_tauB hiR h2]
        have hg : gStar ε B₀ R₀ i = 1 - bStar ε B₀ i - rStar ε B₀ R₀ i := by linarith
        rw [hg]
        ring
      · have hiB : tauB ε B₀ ≤ i := by omega
        rw [bStar_succ_of_ge hiB, rStar_succ_of_tauB_le hRB hiB]
        have hcomb : 1 - Real.exp (-ε) * (1 - bStar ε B₀ i) + Real.exp (-ε) * rStar ε B₀ R₀ i +
            Real.exp (-ε) * gStar ε B₀ R₀ i =
            1 - Real.exp (-ε) * (1 - (bStar ε B₀ i + rStar ε B₀ R₀ i + gStar ε B₀ R₀ i)) := by
          ring
        rw [hcomb, ih]
        ring

private lemma thresholdT_lt_bStar_of_le {ε B₀ : ℝ} (hε : 0 < ε) (hB : 0 < B₀) {i : ℕ}
    (hi : tauB ε B₀ ≤ i) :
    thresholdT ε < bStar ε B₀ i := by
  induction i with
  | zero =>
    have hnot : ¬ (0 + 1 ≤ tauB ε B₀) := by omega
    rw [succ_le_tauB_iff hε hB 0, not_le] at hnot
    simpa using hnot
  | succ i ih =>
    rcases eq_or_lt_of_le hi with hEq | hlt
    · have hnot : ¬ ((i + 1) + 1 ≤ tauB ε B₀) := by omega
      rw [succ_le_tauB_iff hε hB (i + 1), not_le] at hnot
      rw [bStar_of_le (le_of_eq hEq.symm)]
      exact hnot
    · have hi' : tauB ε B₀ ≤ i := Nat.lt_succ_iff.mp hlt
      have hT : thresholdT ε < bStar ε B₀ i := ih hi'
      rw [bStar_succ_of_ge hi']
      have hexp : 0 < Real.exp (-ε) := Real.exp_pos (-ε)
      have h1 : 1 - Real.exp (-ε) * (1 - thresholdT ε) < 1 - Real.exp (-ε) * (1 - bStar ε B₀ i) :=
        by nlinarith
      have h2 : (1 - Real.exp (-ε) * (1 - thresholdT ε)) - Real.exp ε * thresholdT ε = 0 := by
        rw [threshold_gap_identity, thresholdT_def, mul_inv_cancel₀ (by positivity)]
        ring
      have h3 : thresholdT ε < Real.exp ε * thresholdT ε :=
        lt_mul_of_one_lt_left (thresholdT_pos ε) (Real.one_lt_exp_iff.mpr hε)
      linarith

/-- Min-recurrence for `bStar`: $B^*_{i+1} = \min(e^\varepsilon B^*_i, 1 - e^{-\varepsilon}
(1 - B^*_i))$. -/
lemma bStar_succ_eq_min {ε B₀ : ℝ} (hε : 0 < ε) (hB : 0 < B₀) (i : ℕ) :
    bStar ε B₀ (i + 1) =
      min (Real.exp ε * bStar ε B₀ i) (1 - Real.exp (-ε) * (1 - bStar ε B₀ i)) := by
  by_cases hi : i + 1 ≤ tauB ε B₀
  · rw [bStar_succ_of_le hi, min_eq_left]
    have hT : bStar ε B₀ i ≤ thresholdT ε := by
      rw [bStar_of_le (Nat.le_of_succ_le hi)]
      exact (succ_le_tauB_iff hε hB i).mp hi
    have hmul := mul_le_one_of_le_thresholdT hT
    have hexp : 0 ≤ 1 - Real.exp (-ε) := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))
    have hgap := threshold_gap_identity ε (bStar ε B₀ i)
    nlinarith
  · have hi' : tauB ε B₀ ≤ i := by omega
    rw [bStar_succ_of_ge hi', min_eq_right]
    have hmul := one_lt_mul_of_thresholdT_lt (thresholdT_lt_bStar_of_le hε hB hi')
    have hexp : 0 < 1 - Real.exp (-ε) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
    have hgap := threshold_gap_identity ε (bStar ε B₀ i)
    nlinarith

/-- Positivity of `bStar`. -/
lemma bStar_pos {ε B₀ : ℝ} (hε : 0 < ε) (hB : 0 < B₀) (i : ℕ) : 0 < bStar ε B₀ i := by
  induction i with
  | zero => simpa using hB
  | succ i ih =>
    rw [bStar_succ_eq_min hε hB i]
    refine lt_min (mul_pos (Real.exp_pos ε) ih) ?_
    have hexp : Real.exp (-ε) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    nlinarith [Real.exp_pos (-ε)]

/-- Nonnegativity of `bStar`. -/
lemma bStar_nonneg {ε B₀ : ℝ} (hε : 0 < ε) (hB : 0 < B₀) (i : ℕ) : 0 ≤ bStar ε B₀ i :=
  (bStar_pos hε hB i).le

/-- Unit upper bound `bStar ε B₀ i ≤ 1`. -/
lemma bStar_le_one {ε B₀ : ℝ} (hε : 0 < ε) (hB : 0 < B₀) (hB1 : B₀ ≤ 1) (i : ℕ) :
    bStar ε B₀ i ≤ 1 := by
  induction i with
  | zero => simpa using hB1
  | succ i ih =>
    rw [bStar_succ_eq_min hε hB i]
    refine min_le_of_right_le ?_
    nlinarith [Real.exp_pos (-ε)]

/-- Monotonicity of `bStar` along adjacent indices. -/
lemma bStar_le_succ {ε B₀ : ℝ} (hε : 0 < ε) (hB : 0 < B₀) (hB1 : B₀ ≤ 1) (i : ℕ) :
    bStar ε B₀ i ≤ bStar ε B₀ (i + 1) := by
  rw [bStar_succ_eq_min hε hB i]
  refine le_min (le_mul_of_one_le_left (bStar_nonneg hε hB i) (Real.one_le_exp hε.le)) ?_
  have h1 := bStar_le_one hε hB hB1 i
  have hexp : Real.exp (-ε) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  nlinarith

/-- Adjacent $\varepsilon$-DP inequalities for `bStar` (Eqs. (2) and (6)). -/
lemma bStar_dp {ε B₀ : ℝ} (hε : 0 < ε) (hB : 0 < B₀) (hB1 : B₀ ≤ 1) (i : ℕ) :
    bStar ε B₀ i ≤ Real.exp ε * bStar ε B₀ (i + 1) ∧
      bStar ε B₀ (i + 1) ≤ Real.exp ε * bStar ε B₀ i := by
  refine ⟨(bStar_le_succ hε hB hB1 i).trans
    (le_mul_of_one_le_left (bStar_nonneg hε hB (i + 1)) (Real.one_le_exp hε.le)), ?_⟩
  rw [bStar_succ_eq_min hε hB i]
  exact min_le_left _ _

private lemma one_sub_exp_mul_nonneg_of_le_tauR {ε B₀ R₀ : ℝ} (hε : 0 < ε) (hB : 0 < B₀)
    (hR : 0 ≤ R₀) (hBR : B₀ + R₀ ≤ 1) {k : ℕ} (hk : k ≤ tauR ε B₀ R₀) :
    0 ≤ 1 - Real.exp ((k : ℝ) * ε) * (B₀ + R₀) := by
  cases k with
  | zero =>
    simp only [Nat.cast_zero, zero_mul, Real.exp_zero, one_mul]
    linarith
  | succ m =>
    have hm := (succ_le_tauR_iff hε hB hR m).mp hk
    rw [thresholdT_def] at hm
    rw [exp_succ_mul]
    have h2 : Real.exp ε * (Real.exp ((m : ℝ) * ε) * (B₀ + R₀)) ≤
        Real.exp ε * (Real.exp ε + 1)⁻¹ :=
      mul_le_mul_of_nonneg_left hm (Real.exp_pos ε).le
    have h3 : Real.exp ε * (Real.exp ε + 1)⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one (by positivity)]
      linarith
    nlinarith

/-- Nonnegativity of `gStar`. -/
lemma gStar_nonneg {ε B₀ R₀ : ℝ} (hε : 0 < ε) (hB : 0 < B₀) (hR : 0 ≤ R₀) (hBR : B₀ + R₀ ≤ 1)
    (i : ℕ) :
    0 ≤ gStar ε B₀ R₀ i := by
  by_cases hi : i ≤ tauR ε B₀ R₀
  · rw [gStar_of_le hi]
    exact one_sub_exp_mul_nonneg_of_le_tauR hε hB hR hBR hi
  · rw [gStar_of_gt (by omega)]
    exact mul_nonneg (Real.exp_pos _).le (one_sub_exp_mul_nonneg_of_le_tauR hε hB hR hBR le_rfl)

/-- Adjacent $\varepsilon$-DP inequalities for `gStar` (Eqs. (4) and (8)). -/
lemma gStar_dp {ε B₀ R₀ : ℝ} (hε : 0 < ε) (hB : 0 < B₀) (hR : 0 ≤ R₀) (hBR : B₀ + R₀ ≤ 1)
    (i : ℕ) :
    gStar ε B₀ R₀ i ≤ Real.exp ε * gStar ε B₀ R₀ (i + 1) ∧
      gStar ε B₀ R₀ (i + 1) ≤ Real.exp ε * gStar ε B₀ R₀ i := by
  by_cases hi : i + 1 ≤ tauR ε B₀ R₀
  · have hi0 : i ≤ tauR ε B₀ R₀ := Nat.le_of_succ_le hi
    have hmul := mul_le_one_of_le_thresholdT ((succ_le_tauR_iff hε hB hR i).mp hi)
    refine ⟨?_, ?_⟩
    · rw [gStar_of_le hi, gStar_of_le hi0, exp_succ_mul]
      have hid := green_exp_identity ε (Real.exp ((i : ℝ) * ε) * (B₀ + R₀))
      have hpos : 0 ≤ Real.exp ε - 1 := sub_nonneg.mpr (Real.one_le_exp hε.le)
      nlinarith
    · have hle : gStar ε B₀ R₀ (i + 1) ≤ gStar ε B₀ R₀ i := by
        rw [gStar_of_le hi, gStar_of_le hi0, exp_succ_mul]
        have h1 : Real.exp ((i : ℝ) * ε) ≤ Real.exp ε * Real.exp ((i : ℝ) * ε) :=
          le_mul_of_one_le_left (Real.exp_pos _).le (Real.one_le_exp hε.le)
        nlinarith [show 0 ≤ B₀ + R₀ by linarith]
      exact hle.trans (le_mul_of_one_le_left (gStar_nonneg hε hB hR hBR i) (Real.one_le_exp hε.le))
  · have hi0 : tauR ε B₀ R₀ ≤ i := by omega
    rw [gStar_succ_of_ge hi0]
    refine ⟨?_, mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith))
      (gStar_nonneg hε hB hR hBR i)⟩
    rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]

private lemma thresholdT_lt_bStar_add_rStar {ε B₀ R₀ : ℝ} (hε : 0 < ε) (hB : 0 < B₀)
    (hR : 0 ≤ R₀) (hBR : B₀ + R₀ ≤ 1) {i : ℕ} (hi : tauR ε B₀ R₀ ≤ i) :
    thresholdT ε < bStar ε B₀ i + rStar ε B₀ R₀ i := by
  have hind : ∀ j, tauR ε B₀ R₀ ≤ j → thresholdT ε < 1 - gStar ε B₀ R₀ j := by
    intro j hj
    induction j with
    | zero =>
      have hnot : ¬ (0 + 1 ≤ tauR ε B₀ R₀) := by omega
      rw [succ_le_tauR_iff hε hB hR 0, not_le] at hnot
      simpa using hnot
    | succ k ih =>
      rcases eq_or_lt_of_le hj with hEq | hlt
      · have hnot : ¬ ((k + 1) + 1 ≤ tauR ε B₀ R₀) := by omega
        rw [succ_le_tauR_iff hε hB hR (k + 1), not_le] at hnot
        rw [gStar_of_le (le_of_eq hEq.symm)]
        linarith
      · have hk : tauR ε B₀ R₀ ≤ k := Nat.lt_succ_iff.mp hlt
        have hT := ih hk
        rw [gStar_succ_of_ge hk]
        have hmul : Real.exp (-ε) * gStar ε B₀ R₀ k ≤ gStar ε B₀ R₀ k :=
          mul_le_of_le_one_left (gStar_nonneg hε hB hR hBR k)
            (Real.exp_le_one_iff.mpr (by linarith))
        linarith
  linarith [hind i hi, bStar_sum_add_rStar_add_gStar hε hB hR i]

/-- Key algebraic identity for `rStar` in the intermediate regime $\tau_R < i \le \tau_B$:
$e^\varepsilon R^*_i - R^*_{i-1} = (e^\varepsilon - 1)(1 - (e^\varepsilon + 1) B^*_{i-1}) \ge 0$. -/
lemma exp_mul_rStar_sub_pred {ε B₀ R₀ : ℝ} (hε : 0 < ε) (hB : 0 < B₀) {i : ℕ}
    (hRlt : tauR ε B₀ R₀ < i) (hBle : i ≤ tauB ε B₀) :
    Real.exp ε * rStar ε B₀ R₀ i - rStar ε B₀ R₀ (i - 1) =
        (Real.exp ε - 1) * (1 - (Real.exp ε + 1) * bStar ε B₀ (i - 1)) ∧
      0 ≤ Real.exp ε * rStar ε B₀ R₀ i - rStar ε B₀ R₀ (i - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_zero_of_lt hRlt)
  simp only [Nat.succ_sub_one]
  have hkR : tauR ε B₀ R₀ ≤ k := Nat.lt_succ_iff.mp hRlt
  have heq :
      Real.exp ε * rStar ε B₀ R₀ (k + 1) - rStar ε B₀ R₀ k =
        (Real.exp ε - 1) * (1 - (Real.exp ε + 1) * bStar ε B₀ k) := by
    rw [rStar_succ_of_tauR_le_le_tauB hkR hBle, Real.exp_neg]
    have hexp : Real.exp ε ≠ 0 := Real.exp_ne_zero ε
    field_simp
    ring
  refine ⟨heq, ?_⟩
  rw [heq]
  have hT := (succ_le_tauB_iff hε hB k).mp hBle
  rw [← bStar_of_le (Nat.le_of_succ_le hBle)] at hT
  exact mul_nonneg (sub_nonneg.mpr (Real.one_le_exp hε.le))
    (sub_nonneg.mpr (mul_le_one_of_le_thresholdT hT))

/-- Nonnegativity of `rStar`. -/
lemma rStar_nonneg {ε B₀ R₀ : ℝ} (hε : 0 < ε) (hB : 0 < B₀) (hR : 0 ≤ R₀) (i : ℕ) :
    0 ≤ rStar ε B₀ R₀ i := by
  have hRB := tauR_le_tauB hε hB hR
  have hmid : ∀ k, k ≤ tauB ε B₀ → 0 ≤ rStar ε B₀ R₀ k := by
    intro k hkB
    induction k with
    | zero => simpa using hR
    | succ k ih =>
      by_cases hkR : k + 1 ≤ tauR ε B₀ R₀
      · rw [rStar_of_le_tauR hkR]
        positivity
      · have hpos := (exp_mul_rStar_sub_pred (R₀ := R₀) hε hB (by omega) hkB).2
        have ihk := ih (Nat.le_of_succ_le hkB)
        simp only [Nat.succ_sub_one] at hpos
        have hexp : 0 < Real.exp ε := Real.exp_pos ε
        nlinarith
  by_cases hi : i ≤ tauB ε B₀
  · exact hmid i hi
  · have htau : 0 ≤ rStar ε B₀ R₀ (tauB ε B₀) := hmid (tauB ε B₀) le_rfl
    rw [rStar_of_tauB_lt (lt_of_le_of_lt hRB (by omega)) (by omega),
      ← rStar_eq_rMid_of_le hRB le_rfl]
    positivity

/-- Adjacent $\varepsilon$-DP inequalities for `rStar` (Eqs. (3) and (7)). -/
lemma rStar_dp {ε B₀ R₀ : ℝ} (hε : 0 < ε) (hB : 0 < B₀) (hR : 0 ≤ R₀) (hBR : B₀ + R₀ ≤ 1)
    (i : ℕ) :
    rStar ε B₀ R₀ i ≤ Real.exp ε * rStar ε B₀ R₀ (i + 1) ∧
      rStar ε B₀ R₀ (i + 1) ≤ Real.exp ε * rStar ε B₀ R₀ i := by
  have hRB := tauR_le_tauB hε hB hR
  by_cases h1 : i + 1 ≤ tauR ε B₀ R₀
  · rw [rStar_of_le_tauR h1, rStar_of_le_tauR (Nat.le_of_succ_le h1), exp_succ_mul]
    have hmul : Real.exp ε * Real.exp ((i : ℝ) * ε) * R₀ =
        Real.exp ε * (Real.exp ((i : ℝ) * ε) * R₀) := by ring
    rw [hmul]
    refine ⟨?_, le_rfl⟩
    have hnn : 0 ≤ Real.exp ((i : ℝ) * ε) * R₀ :=
      mul_nonneg (Real.exp_pos ((i : ℝ) * ε)).le hR
    have h1e := Real.one_le_exp hε.le
    have hs1 : Real.exp ((i : ℝ) * ε) * R₀ ≤ Real.exp ε * (Real.exp ((i : ℝ) * ε) * R₀) :=
      le_mul_of_one_le_left hnn h1e
    exact hs1.trans (le_mul_of_one_le_left (mul_nonneg (Real.exp_pos ε).le hnn) h1e)
  · have hiR : tauR ε B₀ R₀ ≤ i := by omega
    by_cases h2 : i + 1 ≤ tauB ε B₀
    · refine ⟨?_, ?_⟩
      · have hpos := (exp_mul_rStar_sub_pred (R₀ := R₀) hε hB (Nat.lt_succ_of_le hiR) h2).2
        simp only [Nat.succ_sub_one] at hpos
        linarith
      · rw [rStar_succ_of_tauR_le_le_tauB hiR h2]
        have hmul := one_lt_mul_of_thresholdT_lt (thresholdT_lt_bStar_add_rStar hε hB hR hBR hiR)
        have hpos : 0 < 1 - Real.exp (-ε) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
        have hgap := threshold_gap_identity ε (bStar ε B₀ i + rStar ε B₀ R₀ i)
        have hdiff : Real.exp ε * rStar ε B₀ R₀ i -
            (1 - Real.exp ε * bStar ε B₀ i -
              Real.exp (-ε) * (1 - bStar ε B₀ i - rStar ε B₀ R₀ i)) =
            -((1 - Real.exp (-ε) * (1 - (bStar ε B₀ i + rStar ε B₀ R₀ i))) -
              Real.exp ε * (bStar ε B₀ i + rStar ε B₀ R₀ i)) := by ring
        nlinarith
    · rw [rStar_succ_of_tauB_le hRB (by omega)]
      refine ⟨?_, mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith))
        (rStar_nonneg hε hB hR i)⟩
      rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]

/-- Min-recurrence for `rStar` when $i + 1 \le \tau_B$. -/
lemma rStar_succ_eq_min {ε B₀ R₀ : ℝ} (hε : 0 < ε) (hB : 0 < B₀) (hR : 0 ≤ R₀)
    (hBR : B₀ + R₀ ≤ 1) {i : ℕ} (hi : i + 1 ≤ tauB ε B₀) :
    rStar ε B₀ R₀ (i + 1) =
      min (Real.exp ε * rStar ε B₀ R₀ i)
        (1 - Real.exp ε * bStar ε B₀ i -
          Real.exp (-ε) * (1 - bStar ε B₀ i - rStar ε B₀ R₀ i)) := by
  have hRB := tauR_le_tauB hε hB hR
  by_cases hiR : i + 1 ≤ tauR ε B₀ R₀
  · have hT := (succ_le_tauR_iff hε hB hR i).mp hiR
    have hsum : bStar ε B₀ i + rStar ε B₀ R₀ i = Real.exp ((i : ℝ) * ε) * (B₀ + R₀) := by
      rw [bStar_of_le ((Nat.le_of_succ_le hiR).trans hRB), rStar_of_le_tauR (Nat.le_of_succ_le hiR)]
      ring
    rw [← hsum] at hT
    have hmul := mul_le_one_of_le_thresholdT hT
    have hexp : 0 ≤ 1 - Real.exp (-ε) := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))
    have hgap := threshold_gap_identity ε (bStar ε B₀ i + rStar ε B₀ R₀ i)
    have hle : Real.exp ε * rStar ε B₀ R₀ i ≤
        1 - Real.exp ε * bStar ε B₀ i -
          Real.exp (-ε) * (1 - bStar ε B₀ i - rStar ε B₀ R₀ i) := by nlinarith
    rw [min_eq_left hle, rStar_of_le_tauR hiR, rStar_of_le_tauR (Nat.le_of_succ_le hiR),
      exp_succ_mul]
    ring
  · have hiR' : tauR ε B₀ R₀ ≤ i := by omega
    rw [rStar_succ_of_tauR_le_le_tauB hiR' hi, min_eq_right]
    have hmul := one_lt_mul_of_thresholdT_lt (thresholdT_lt_bStar_add_rStar hε hB hR hBR hiR')
    have hexp : 0 < 1 - Real.exp (-ε) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
    have hgap := threshold_gap_identity ε (bStar ε B₀ i + rStar ε B₀ R₀ i)
    nlinarith

end AlgebraicAndDPLemmas

section TwoColorRecovery

/-- Corollary 2 (2-color recovery): when $B_0 + R_0 = 1$ ($G_0 = 0$) and $\varepsilon > 0$,
$\tau_R = 0$. -/
theorem twoColor_tauR_eq_zero {ε B₀ R₀ : ℝ} (hε : 0 < ε) (hsum : B₀ + R₀ = 1) :
    tauR ε B₀ R₀ = 0 := by
  rw [tauR_def, hsum, one_mul]
  have hlog : ε < Real.log (Real.exp ε + 1) := calc
    ε = Real.log (Real.exp ε) := (Real.log_exp ε).symm
    _ < Real.log (Real.exp ε + 1) := Real.log_lt_log (Real.exp_pos ε) (lt_add_one _)
  have hdiv : 1 < Real.log (Real.exp ε + 1) / ε := (one_lt_div hε).mpr hlog
  have hneg : -Real.log (Real.exp ε + 1) / ε + 1 < 0 := by rw [neg_div]; linarith
  rw [max_eq_right hneg.le]
  simp

/-- Corollary 2 (2-color recovery): when $B_0 + R_0 = 1$, $R_{\mathrm{Mid}}(i) = 1 -
e^{i\varepsilon} B_0$. -/
theorem twoColor_rMid_eq {ε B₀ R₀ : ℝ} (hε : 0 < ε) (hsum : B₀ + R₀ = 1) (i : ℕ) :
    rMid ε B₀ R₀ i = 1 - Real.exp ((i : ℝ) * ε) * B₀ := by
  rw [rMid_def, twoColor_tauR_eq_zero hε hsum, hsum]
  simp
  ring

/-- Corollary 2 (2-color recovery): when $B_0 + R_0 = 1$, $G^*_i = 0$ for all $i$. -/
theorem twoColor_gStar_eq_zero {ε B₀ R₀ : ℝ} (hε : 0 < ε) (hsum : B₀ + R₀ = 1) (i : ℕ) :
    gStar ε B₀ R₀ i = 0 := by
  have hτ := twoColor_tauR_eq_zero hε hsum
  cases i with
  | zero => simp [hsum]
  | succ k => rw [gStar_of_gt (by omega), hτ, hsum]; simp

/-- Corollary 2 (2-color recovery): when $B_0 + R_0 = 1$, $B^*_i + R^*_i = 1$ for all $i$. -/
theorem twoColor_bStar_add_rStar {ε B₀ R₀ : ℝ} (hε : 0 < ε) (hB : 0 < B₀) (hR : 0 ≤ R₀)
    (hsum : B₀ + R₀ = 1) (i : ℕ) :
    bStar ε B₀ i + rStar ε B₀ R₀ i = 1 := by
  linarith [bStar_sum_add_rStar_add_gStar hε hB hR i, twoColor_gStar_eq_zero hε hsum i]

/-- Corollary 2 (2-color recovery): when $B_0 + R_0 = 1$ and $i > \tau_B$,
$R^*_i = e^{-(i - \tau_B)\varepsilon} (1 - e^{\tau_B \varepsilon} B_0)$. -/
theorem twoColor_rStar_of_tauB_lt {ε B₀ R₀ : ℝ} (hε : 0 < ε) (hsum : B₀ + R₀ = 1) {i : ℕ}
    (hi : tauB ε B₀ < i) :
    rStar ε B₀ R₀ i = Real.exp (-((i : ℝ) - tauB ε B₀) * ε) *
      (1 - Real.exp ((tauB ε B₀ : ℝ) * ε) * B₀) := by
  have hτ := twoColor_tauR_eq_zero hε hsum
  rw [rStar_of_tauB_lt (by omega) hi, twoColor_rMid_eq hε hsum]

end TwoColorRecovery

end Papers.arxiv_2202_03974

