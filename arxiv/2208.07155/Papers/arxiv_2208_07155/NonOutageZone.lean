module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hongwu Liu, Kyeong Jin Kim, Theodoros A.
   Tsiftsis, Bruno Clerckx, Kyung Sup Kwak, and H. Vincent Poor, "Cognitive Radio-Inspired
   Rate-Splitting Multiple Access for Semi-Grant-Free Transmissions", arXiv:2208.07155 (v1),
   https://arxiv.org/abs/2208.07155. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_07155.ProtocolOptimality

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# CR-RSMA-SGF Non-Outage Zone, Triangle ABC Extension, and Rate Feasibility (`arXiv:2208.07155v1`)

This module formalizes the geometric capacity-region analysis of Section III of Hongwu Liu, Kyeong
Jin Kim, Theodoros A. Tsiftsis, Bruno Clerckx, Kyung Sup Kwak, and H. Vincent Poor, *"Cognitive
Radio-Inspired Rate-Splitting Multiple Access for Semi-Grant-Free Transmissions"*
(`arXiv:2208.07155v1`).

## Main declarations
* `cornerA`, `cornerB`, `cornerC` — vertices of the two-user uplink MAC rate region.
* `nonOutageZone`, `outageZone`, `nonOutageZoneNOMA`, `nonOutageZoneRSMA`, `triangleABCExtension` —
  non-outage and outage zones and the curvilinear Triangle `ABC` extension unlocked by Case II.
* `nonOutageZoneNOMA_subset_RSMA`, `nonOutageZoneRSMA_sdiff_NOMA_eq_triangleABC`,
  `triangleABCExtension_nonempty` — strict inclusion `Ō_{NOMA} ⊂ Ō_{RSMA}` and exact
  identification of the Triangle `ABC` extension.
* `caseII_outage_interval_nonempty` — unrestricted target-rate feasibility across both
  `ε_0 ε_s < 1` and `ε_0 ε_s ≥ 1`.
* `benchmark_rate_region_witnesses` — concrete numerical dB witnesses matching the paper's rate
  region diagrams.

## Source correspondence
* `SGF_NOMA_RS_v4.2_-_Arxiv.tex` §III (`eq:non_outage_zone`, Remark 4, and Fig. 1–2 geometry).
-/

public section

noncomputable section

open Real

namespace Papers.arxiv_2208_07155

section NonOutageZone

/-- Vertex `A` of the two-user MAC rate region (achieved by CR-NOMA-SGF with `x_0 → x_K` and by
CR-RSMA-SGF in Case I):
`(log_2(1 + P_0 |h_0|^2 / (P_s |h_K|^2 + 1)), log_2(1 + P_s |h_K|^2))`. -/
def cornerA (P₀ P_s g₀ g_K : ℝ) : ℝ × ℝ :=
  (Real.logb 2 (1 + (P₀ * g₀) / (P_s * g_K + 1)), Real.logb 2 (1 + P_s * g_K))

/-- Vertex `B` of the two-user MAC rate region (achieved by CR-NOMA-SGF with `x_K → x_0` and by
CR-RSMA-SGF in Case III):
`(log_2(1 + P_0 |h_0|^2), log_2(1 + P_s |h_K|^2 / (P_0 |h_0|^2 + 1)))`. -/
def cornerB (P₀ P_s g₀ g_K : ℝ) : ℝ × ℝ :=
  (Real.logb 2 (1 + P₀ * g₀), Real.logb 2 (1 + (P_s * g_K) / (P₀ * g₀ + 1)))

theorem cornerA_def (P₀ P_s g₀ g_K : ℝ) :
    cornerA P₀ P_s g₀ g_K =
      (Real.logb 2 (1 + (P₀ * g₀) / (P_s * g_K + 1)), Real.logb 2 (1 + P_s * g_K)) := (rfl)

theorem cornerB_def (P₀ P_s g₀ g_K : ℝ) :
    cornerB P₀ P_s g₀ g_K =
      (Real.logb 2 (1 + P₀ * g₀), Real.logb 2 (1 + (P_s * g_K) / (P₀ * g₀ + 1))) := (rfl)

/-- Vertex `C` (intersection of the two NOMA rate rectangles):
`(log_2(1 + P_0 |h_0|^2 / (P_s |h_K|^2 + 1)), log_2(1 + P_s |h_K|^2 / (P_0 |h_0|^2 + 1)))`. -/
def cornerC (P₀ P_s g₀ g_K : ℝ) : ℝ × ℝ :=
  ((cornerA P₀ P_s g₀ g_K).1, (cornerB P₀ P_s g₀ g_K).2)

theorem cornerC_def (P₀ P_s g₀ g_K : ℝ) :
    cornerC P₀ P_s g₀ g_K =
      (Real.logb 2 (1 + (P₀ * g₀) / (P_s * g_K + 1)),
        Real.logb 2 (1 + (P_s * g_K) / (P₀ * g₀ + 1))) := (rfl)

/-- Non-outage zone `\bar{O}` for target rate pairs `(\hat R_0, \hat R_s)` when achievable rates
are `(R_0, R_K)`. -/
def nonOutageZone (R₀ R_K : ℝ) : Set (ℝ × ℝ) :=
  {p | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 ≤ R₀ ∧ p.2 ≤ R_K}

/-- Outage zone `O` where both users fail to meet their target rates (`\hat R_0 > R_0` and
`\hat R_s > R_K`). -/
def outageZone (R₀ R_K : ℝ) : Set (ℝ × ℝ) :=
  {p | p.1 > R₀ ∧ p.2 > R_K}

/-- Non-outage rate-pair region achieved by CR-NOMA-SGF (union of the two NOMA SIC decoding
orders `x_0 → x_K` and `x_K → x_0`). -/
def nonOutageZoneNOMA (P₀ P_s g₀ g_K : ℝ) : Set (ℝ × ℝ) :=
  nonOutageZone (cornerA P₀ P_s g₀ g_K).1 (cornerA P₀ P_s g₀ g_K).2 ∪
    nonOutageZone (cornerB P₀ P_s g₀ g_K).1 (cornerB P₀ P_s g₀ g_K).2

/-- Non-outage rate-pair region achieved by CR-RSMA-SGF across Cases I, II, and III:
for any `0 ≤ \hat R_0 ≤ (cornerB).1`, `\hat R_s` is achievable up to `rateCaseI` when
`P_s g_K ≤ τ̂(\hat R_0)` and up to `rateCaseII(\hat R_0)` when `0 < τ̂(\hat R_0) < P_s g_K`
(with boundary `(cornerB).1` corresponding to `τ̂ = 0` and `rateCaseIII`). -/
def nonOutageZoneRSMA (P₀ P_s g₀ g_K : ℝ) : Set (ℝ × ℝ) :=
  {p | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 ≤ (cornerB P₀ P_s g₀ g_K).1 ∧
    if p.1 ≤ (cornerA P₀ P_s g₀ g_K).1 then
      p.2 ≤ (cornerA P₀ P_s g₀ g_K).2
    else
      p.2 ≤ rateCaseII P₀ P_s g₀ g_K p.1}

/-- Curvilinear Triangle `ABC` extension (`\bar{O}_{RSMA} \setminus \bar{O}_{NOMA}`): the
additional non-outage rate pairs unlocked by CR-RSMA-SGF in Case II. -/
def triangleABCExtension (P₀ P_s g₀ g_K : ℝ) : Set (ℝ × ℝ) :=
  {p | (cornerA P₀ P_s g₀ g_K).1 < p.1 ∧ p.1 < (cornerB P₀ P_s g₀ g_K).1 ∧
    (cornerB P₀ P_s g₀ g_K).2 < p.2 ∧ p.2 ≤ rateCaseII P₀ P_s g₀ g_K p.1}

private lemma logb2_le_logb2' {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    Real.logb 2 x ≤ Real.logb 2 y :=
  (Real.logb_le_logb (b := 2) (by norm_num) hx (hx.trans_le hxy)).mpr hxy

private lemma logb2_lt_iff' {x R : ℝ} (hx : 0 < x) :
    Real.logb 2 x < R ↔ x < (2 : ℝ) ^ R :=
  Real.logb_lt_iff_lt_rpow (b := 2) (x := x) (y := R) (by norm_num) hx

private lemma lt_logb2_iff' {R x : ℝ} (hx : 0 < x) :
    R < Real.logb 2 x ↔ (2 : ℝ) ^ R < x :=
  Real.lt_logb_iff_rpow_lt (b := 2) (x := R) (y := x) (by norm_num) hx

private lemma cornerA1_le_cornerB1 {P₀ P_s g₀ g_K : ℝ} (hP₀ : 0 ≤ P₀) (hPs : 0 ≤ P_s)
    (hg₀ : 0 ≤ g₀) (hgK : 0 ≤ g_K) :
    (cornerA P₀ P_s g₀ g_K).1 ≤ (cornerB P₀ P_s g₀ g_K).1 := by
  simp only [cornerA_def, cornerB_def]
  have h1 : 0 < 1 + (P₀ * g₀) / (P_s * g_K + 1) := by positivity
  refine logb2_le_logb2' h1 ?_
  have hd : 1 ≤ P_s * g_K + 1 := by
    have : 0 ≤ P_s * g_K := by positivity
    linarith
  have hdiv : (P₀ * g₀) / (P_s * g_K + 1) ≤ P₀ * g₀ :=
    div_le_self (by positivity) hd
  linarith

private lemma cornerB2_le_cornerA2 {P₀ P_s g₀ g_K : ℝ} (hP₀ : 0 ≤ P₀) (hPs : 0 ≤ P_s)
    (hg₀ : 0 ≤ g₀) (hgK : 0 ≤ g_K) :
    (cornerB P₀ P_s g₀ g_K).2 ≤ (cornerA P₀ P_s g₀ g_K).2 := by
  simp only [cornerA_def, cornerB_def]
  have h1 : 0 < 1 + (P_s * g_K) / (P₀ * g₀ + 1) := by positivity
  refine logb2_le_logb2' h1 ?_
  have hd : 1 ≤ P₀ * g₀ + 1 := by
    have : 0 ≤ P₀ * g₀ := by positivity
    linarith
  have hdiv : (P_s * g_K) / (P₀ * g₀ + 1) ≤ P_s * g_K :=
    div_le_self (by positivity) hd
  linarith

private lemma tauHat_bounds_on_open_interval {P₀ P_s g₀ g_K R : ℝ} (hP₀ : 0 < P₀)
    (hPs : 0 < P_s) (hg₀ : 0 < g₀) (hgK : 0 < g_K)
    (hA : (cornerA P₀ P_s g₀ g_K).1 < R) (hB : R < (cornerB P₀ P_s g₀ g_K).1) :
    0 < tauHat P₀ g₀ R ∧ tauHat P₀ g₀ R < P_s * g_K := by
  simp only [cornerA_def, cornerB_def] at hA hB
  have hR_pos : 0 < R := by
    have hA_nonneg : 0 ≤ Real.logb 2 (1 + (P₀ * g₀) / (P_s * g_K + 1)) := by
      refine Real.logb_nonneg (by norm_num) ?_
      have : 0 ≤ (P₀ * g₀) / (P_s * g_K + 1) := by positivity
      linarith
    exact lt_of_le_of_lt hA_nonneg hA
  have heps : 0 < epsilon₀ R := epsilon₀_pos hR_pos
  have h2R_lt : (2 : ℝ) ^ R < 1 + P₀ * g₀ := by
    have harg : 0 < 1 + P₀ * g₀ := by positivity
    exact (lt_logb2_iff' harg).mp hB
  have h2R_gt : 1 + (P₀ * g₀) / (P_s * g_K + 1) < (2 : ℝ) ^ R := by
    have harg : 0 < 1 + (P₀ * g₀) / (P_s * g_K + 1) := by positivity
    exact (logb2_lt_iff' harg).mp hA
  rw [tauHat_def]
  constructor
  · rw [sub_pos, lt_div_iff₀ heps, epsilon₀_def]
    linarith
  · rw [sub_lt_iff_lt_add, div_lt_iff₀ heps, epsilon₀_def]
    have hd : 0 < P_s * g_K + 1 := by positivity
    have hmul : P₀ * g₀ < ((2 : ℝ) ^ R - 1) * (P_s * g_K + 1) := by
      rw [← div_lt_iff₀ hd]
      linarith
    linarith

private lemma rateCaseIII_le_rateCaseII_of_bounds {P₀ P_s g₀ g_K R : ℝ} (hP₀ : 0 < P₀)
    (hPs : 0 < P_s) (hg₀ : 0 < g₀) (hgK : 0 < g_K)
    (hA : (cornerA P₀ P_s g₀ g_K).1 < R) (hB : R < (cornerB P₀ P_s g₀ g_K).1) :
    (cornerB P₀ P_s g₀ g_K).2 < rateCaseII P₀ P_s g₀ g_K R := by
  obtain ⟨htau, hgt⟩ := tauHat_bounds_on_open_interval hP₀ hPs hg₀ hgK hA hB
  rw [cornerB_def, ← rateCaseIII_def]
  exact rateCaseIII_lt_rateCaseII hP₀ hg₀ htau hgt

private lemma tauHat_at_cornerB1 {P₀ P_s g₀ g_K : ℝ} (hP₀ : 0 < P₀) (hg₀ : 0 < g₀) :
    tauHat P₀ g₀ (cornerB P₀ P_s g₀ g_K).1 = 0 := by
  simp only [cornerB_def, tauHat_def, epsilon₀_def]
  have harg : 0 < 1 + P₀ * g₀ := by positivity
  rw [Real.rpow_logb (by norm_num) (by norm_num) harg]
  have hP₀g₀ : P₀ * g₀ ≠ 0 := (mul_pos hP₀ hg₀).ne'
  field_simp [hP₀g₀]
  ring

private lemma rateCaseII_at_cornerB1 {P₀ P_s g₀ g_K : ℝ} (hP₀ : 0 < P₀) (hg₀ : 0 < g₀) :
    rateCaseII P₀ P_s g₀ g_K (cornerB P₀ P_s g₀ g_K).1 =
      (cornerB P₀ P_s g₀ g_K).2 := by
  have hτ0 : tauHat P₀ g₀ (cornerB P₀ P_s g₀ g_K).1 = 0 := tauHat_at_cornerB1 hP₀ hg₀
  rw [rateCaseII_def, rateCaseII1_def, rateCaseII2_def, hτ0, cornerB_def]
  simp

/-- The non-outage zone achieved by CR-NOMA-SGF is contained in the non-outage zone achieved by
CR-RSMA-SGF (`\bar{O}_{NOMA} ⊆ \bar{O}_{RSMA}`). -/
theorem nonOutageZoneNOMA_subset_RSMA {P₀ P_s g₀ g_K : ℝ} (hP₀ : 0 < P₀) (hPs : 0 < P_s)
    (hg₀ : 0 < g₀) (hgK : 0 < g_K) :
    nonOutageZoneNOMA P₀ P_s g₀ g_K ⊆ nonOutageZoneRSMA P₀ P_s g₀ g_K := by
  intro ⟨r₀, rs⟩ hp
  have hAB1 := cornerA1_le_cornerB1 hP₀.le hPs.le hg₀.le hgK.le
  have hBA2 := cornerB2_le_cornerA2 hP₀.le hPs.le hg₀.le hgK.le
  rcases hp with ⟨hr0, hrs, hrA1, hrA2⟩ | ⟨hr0, hrs, hrB1, hrB2⟩
  · refine ⟨hr0, hrs, hrA1.trans hAB1, ?_⟩
    simp only [hrA1, ↓reduceIte]
    exact hrA2
  · refine ⟨hr0, hrs, hrB1, ?_⟩
    split_ifs with hrA1
    · exact hrB2.trans hBA2
    · push Not at hrA1
      rcases eq_or_lt_of_le hrB1 with rfl | hrB1_lt
      · rw [rateCaseII_at_cornerB1 hP₀ hg₀]
        exact hrB2
      · exact hrB2.trans (rateCaseIII_le_rateCaseII_of_bounds hP₀ hPs hg₀ hgK hrA1 hrB1_lt).le

/-- The set-theoretic difference between the CR-RSMA-SGF non-outage zone and the CR-NOMA-SGF
non-outage zone is identically the Triangle `ABC` extension region `triangleABCExtension`. -/
theorem nonOutageZoneRSMA_sdiff_NOMA_eq_triangleABC {P₀ P_s g₀ g_K : ℝ} (hP₀ : 0 < P₀)
    (hPs : 0 < P_s) (hg₀ : 0 < g₀) (hgK : 0 < g_K) :
    nonOutageZoneRSMA P₀ P_s g₀ g_K \ nonOutageZoneNOMA P₀ P_s g₀ g_K =
      triangleABCExtension P₀ P_s g₀ g_K := by
  ext ⟨r₀, rs⟩
  simp only [Set.mem_sdiff, nonOutageZoneRSMA, nonOutageZoneNOMA, Set.mem_union,
    nonOutageZone, triangleABCExtension, Set.mem_ofPred_eq, not_or, not_and, not_le]
  constructor
  · rintro ⟨⟨hr0, hrs, hrB1, hif⟩, hnotA, hnotB⟩
    have hrA1 : (cornerA P₀ P_s g₀ g_K).1 < r₀ := by
      by_contra! hle
      simp only [hle, ↓reduceIte] at hif
      exact hif.not_gt (hnotA hr0 hrs hle)
    simp only [not_le.mpr hrA1, ↓reduceIte] at hif
    have hrB2 : (cornerB P₀ P_s g₀ g_K).2 < rs := hnotB hr0 hrs hrB1
    have hrB1_lt : r₀ < (cornerB P₀ P_s g₀ g_K).1 := by
      rcases eq_or_lt_of_le hrB1 with rfl | hlt
      · rw [rateCaseII_at_cornerB1 hP₀ hg₀] at hif
        linarith
      · exact hlt
    exact ⟨hrA1, hrB1_lt, hrB2, hif⟩
  · rintro ⟨hrA1, hrB1_lt, hrB2, hle⟩
    have hA0 : 0 ≤ (cornerA P₀ P_s g₀ g_K).1 := by
      rw [cornerA_def]
      refine Real.logb_nonneg (by norm_num) ?_
      have : 0 ≤ (P₀ * g₀) / (P_s * g_K + 1) := by positivity
      linarith
    have hB0 : 0 ≤ (cornerB P₀ P_s g₀ g_K).2 := by
      rw [cornerB_def]
      refine Real.logb_nonneg (by norm_num) ?_
      have : 0 ≤ (P_s * g_K) / (P₀ * g₀ + 1) := by positivity
      linarith
    refine ⟨⟨hA0.trans hrA1.le, hB0.trans hrB2.le, hrB1_lt.le, ?_⟩, ?_, ?_⟩
    · simp only [not_le.mpr hrA1, ↓reduceIte]
      exact hle
    · intro _ _ hleA
      exact absurd (hrA1.trans_le hleA) (lt_irrefl _)
    · intro _ _ _
      exact hrB2

/-- Nonemptiness of the Triangle `ABC` extension: whenever `P_0 |h_0|^2 > 0` and
`P_s |h_K|^2 > 0`, `triangleABCExtension` contains achievable target rate pairs strictly outside the
CR-NOMA-SGF non-outage zone. -/
theorem triangleABCExtension_nonempty {P₀ P_s g₀ g_K : ℝ} (hP₀ : 0 < P₀) (hPs : 0 < P_s)
    (hg₀ : 0 < g₀) (hgK : 0 < g_K) :
    (triangleABCExtension P₀ P_s g₀ g_K).Nonempty := by
  have hAB1 : (cornerA P₀ P_s g₀ g_K).1 < (cornerB P₀ P_s g₀ g_K).1 := by
    simp only [cornerA_def, cornerB_def]
    have h1 : 0 < 1 + (P₀ * g₀) / (P_s * g_K + 1) := by positivity
    refine (Real.logb_lt_logb_iff (by norm_num) h1 (by positivity)).mpr ?_
    have hd : 1 < P_s * g_K + 1 := by
      have : 0 < P_s * g_K := mul_pos hPs hgK
      linarith
    have hdiv : (P₀ * g₀) / (P_s * g_K + 1) < P₀ * g₀ :=
      div_lt_self (mul_pos hP₀ hg₀) hd
    linarith
  let r₀ := ((cornerA P₀ P_s g₀ g_K).1 + (cornerB P₀ P_s g₀ g_K).1) / 2
  have hrA1 : (cornerA P₀ P_s g₀ g_K).1 < r₀ := by
    change (cornerA P₀ P_s g₀ g_K).1 <
      ((cornerA P₀ P_s g₀ g_K).1 + (cornerB P₀ P_s g₀ g_K).1) / 2
    linarith
  have hrB1 : r₀ < (cornerB P₀ P_s g₀ g_K).1 := by
    change ((cornerA P₀ P_s g₀ g_K).1 + (cornerB P₀ P_s g₀ g_K).1) / 2 <
      (cornerB P₀ P_s g₀ g_K).1
    linarith
  have htop := rateCaseIII_le_rateCaseII_of_bounds hP₀ hPs hg₀ hgK hrA1 hrB1
  exact ⟨(r₀, rateCaseII P₀ P_s g₀ g_K r₀), hrA1, hrB1, htop, le_rfl⟩

/-- Unrestricted Case II target-rate feasibility: for all target SNR thresholds `ε_0 > 0` and
`ε_s > 0` (covering both `ε_0 ε_s < 1` and `ε_0 ε_s ≥ 1`), the Case II outage interval
`(η_0, η_0 (1 + ε_s))` is nonempty and the upper channel-gain bound strictly exceeds the lower
channel-gain bound throughout `(η_0, η_0 (1 + ε_s))`. -/
theorem caseII_outage_interval_nonempty {P₀ P_s R_hat_0 R_hat_s x : ℝ} (hP₀ : 0 < P₀)
    (hPs : 0 < P_s) (hR₀ : 0 < R_hat_0) (hRs : 0 < R_hat_s) :
    let ε₀ := epsilon₀ R_hat_0
    let ε_s := epsilonS R_hat_s
    let η₀ := ε₀ / P₀
    η₀ < η₀ * (1 + ε_s) ∧
      (x < η₀ * (1 + ε_s) ↔
        (P₀ * ε₀⁻¹ * x - 1) / P_s < ((1 + ε_s) * (1 + ε₀) - (1 + P₀ * x)) / P_s) := by
  dsimp only
  have heps₀ : 0 < epsilon₀ R_hat_0 := epsilon₀_pos hR₀
  have hepss : 0 < epsilonS R_hat_s := epsilonS_pos hRs
  have heta₀ : 0 < epsilon₀ R_hat_0 / P₀ := div_pos heps₀ hP₀
  constructor
  · exact lt_mul_of_one_lt_right heta₀ (by linarith)
  · rw [div_lt_div_iff_of_pos_right hPs]
    have hP₀ne := hP₀.ne'
    have heps₀ne := heps₀.ne'
    have hdiff : ((1 + epsilonS R_hat_s) * (1 + epsilon₀ R_hat_0) - (1 + P₀ * x)) -
        (P₀ * (epsilon₀ R_hat_0)⁻¹ * x - 1) =
        P₀ * (1 + epsilon₀ R_hat_0) * ((epsilon₀ R_hat_0 / P₀) * (1 + epsilonS R_hat_s) - x) /
          epsilon₀ R_hat_0 := by
      field_simp [hP₀ne, heps₀ne]
      ring
    constructor <;> intro hx
    · have hpos : 0 < P₀ * (1 + epsilon₀ R_hat_0) *
          ((epsilon₀ R_hat_0 / P₀) * (1 + epsilonS R_hat_s) - x) / epsilon₀ R_hat_0 := by
        have : 0 < (epsilon₀ R_hat_0 / P₀) * (1 + epsilonS R_hat_s) - x := sub_pos.mpr hx
        positivity
      linarith
    · have hpos : 0 < P₀ * (1 + epsilon₀ R_hat_0) *
          ((epsilon₀ R_hat_0 / P₀) * (1 + epsilonS R_hat_s) - x) / epsilon₀ R_hat_0 := by
        linarith
      have hfac : 0 < P₀ * (1 + epsilon₀ R_hat_0) := by positivity
      by_contra! hle
      have hnonpos : P₀ * (1 + epsilon₀ R_hat_0) *
          ((epsilon₀ R_hat_0 / P₀) * (1 + epsilonS R_hat_s) - x) / epsilon₀ R_hat_0 ≤ 0 := by
        have : (epsilon₀ R_hat_0 / P₀) * (1 + epsilonS R_hat_s) - x ≤ 0 := sub_nonpos.mpr hle
        exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hfac.le this)
          heps₀.le
      linarith

/-- Concrete numerical dB witnesses verifying non-vacuity of the Triangle `ABC` extension and
unrestricted `ε_0 ε_s ≥ 1` Case II feasibility at `(8 dB, 15 dB)` and `(5 dB, 4 dB)`. -/
theorem benchmark_rate_region_witnesses :
    (triangleABCExtension (10 ^ ((8 : ℝ) / 10)) (10 ^ ((15 : ℝ) / 10)) 1 1).Nonempty ∧
    (epsilon₀ (2 : ℝ) * epsilonS (2 : ℝ) ≥ 1 ∧
      (triangleABCExtension (10 ^ ((5 : ℝ) / 10)) (10 ^ ((4 : ℝ) / 10)) 1 1).Nonempty) := by
  have h1 : (triangleABCExtension (10 ^ ((8 : ℝ) / 10)) (10 ^ ((15 : ℝ) / 10)) 1 1).Nonempty :=
    triangleABCExtension_nonempty (by positivity) (by positivity) zero_lt_one zero_lt_one
  have h2 : (triangleABCExtension (10 ^ ((5 : ℝ) / 10)) (10 ^ ((4 : ℝ) / 10)) 1 1).Nonempty :=
    triangleABCExtension_nonempty (by positivity) (by positivity) zero_lt_one zero_lt_one
  have heps : epsilon₀ (2 : ℝ) * epsilonS (2 : ℝ) ≥ 1 := by
    norm_num [epsilon₀_def, epsilonS_def]
  exact ⟨h1, heps, h2⟩

end NonOutageZone

end Papers.arxiv_2208_07155
