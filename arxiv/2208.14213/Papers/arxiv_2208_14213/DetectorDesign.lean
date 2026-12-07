module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seyed Mohammad Azimi-Abarghouyi, Harpreet
   S. Dhillon, Leandros Tassiulas, "Fundamentals of Clustered Molecular Nanonetworks",
   arXiv:2208.14213 (v2), https://arxiv.org/abs/2208.14213. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2208_14213.SystemModel

import Mathlib.Data.Nat.Factorial.BigOperators

/-!
# Fusion Center Approximate ML Detector and Decision Thresholds

This module formalizes the fusion center (FC) approximate maximum likelihood (ML) decision rule,
multi-threshold detector, threshold monotonicity, and conditional error-event characterization of
Azimi-Abarghouyi, Dhillon, and Tassiulas (`arXiv:2208.14213v2`, Sections IV–V):

- **Approximate Poisson likelihood and log-likelihood crossing (, Eq. (13))**:
  `approxPoissonLikelihood α y` defines the Poisson point probability `e^{-α} α^y / y!`, linked
  directly to the canonical Poisson reception distribution via
  `approxPoissonLikelihood_eq_receivedMoleculeLaw`. For consecutive rates `0 < α₁ < α₂`,
  `approxPoissonLikelihood_le_iff` characterizes likelihood dominance via the ceiling threshold
  `approxMlThreshold α₁ α₂ = ⌈(α₂ - α₁) / ln(α₂ / α₁)⌉`.
- **Multi-threshold detector (, Eqs. (17)–(18))**:
  `detectorThresholds` defines the `M - 1` optimal thresholds, proved monotone in
  `detectorThresholds_mono` via `lt_div_log_lt`. `thresholdDetectorIndex` and `thresholdDetector`
  implement the multi-threshold decision rule, proved globally optimal in
  `approxMlDetector_optimality` and `approxMlDetector_argmax`, and characterized explicitly by its
  three piecewise branches in `thresholdDetector_lt_first`, `thresholdDetector_Ico`,
  `thresholdDetector_ge_last`, and `thresholdDetector_eq_piecewise`.
- **Conditional Poisson error-event probabilities (, ,
  Eqs. (19)–(20))**:
  `receivedMoleculeLaw_errorEvent_prob_lt`, `receivedMoleculeLaw_errorEvent_prob_not_lt`,
  `receivedMoleculeLaw_errorEvent_prob`, and `receivedMoleculeLaw_detectorErrorProb_eq` express the
  exact error probability of the multi-threshold detector under any Poisson reception rate `r ≥ 0`.

## Main declarations

- `Papers.arxiv_2208_14213.approxPoissonLikelihood`: approximate Poisson likelihood
  `e^{-α} α^y / y!`.
- `Papers.arxiv_2208_14213.approxPoissonLikelihood_eq_receivedMoleculeLaw`: equivalence with
  `(receivedMoleculeLaw (Real.toNNReal α)).real {y}` for `0 ≤ α`.
- `Papers.arxiv_2208_14213.approxMlThreshold`: pairwise Poisson decision threshold
  `⌈(α₂ - α₁) / ln(α₂ / α₁)⌉`.
- `Papers.arxiv_2208_14213.detectorThresholds`,
  `Papers.arxiv_2208_14213.detectorThresholds_mono`: threshold vector for an `M`-ary
  constellation and proof of monotonicity.
- `Papers.arxiv_2208_14213.thresholdDetectorIndex`,
  `Papers.arxiv_2208_14213.thresholdDetector`: multi-threshold index selector and constellation
  level detector.
- `Papers.arxiv_2208_14213.thresholdDetector_eq_piecewise`: explicit three-branch piecewise
  characterization of `thresholdDetector`.
- `Papers.arxiv_2208_14213.approxMlDetector_optimality`,
  `Papers.arxiv_2208_14213.approxMlDetector_argmax`: global optimality over all constellation
  symbols for both `approxPoissonLikelihood` and `receivedMoleculeLaw`.
- `Papers.arxiv_2208_14213.receivedMoleculeLaw_errorEvent_prob`,
  `Papers.arxiv_2208_14213.receivedMoleculeLaw_detectorErrorProb_eq`: conditional Poisson error
  probability of the multi-threshold detector.

## Source correspondence

- `Bio_Nano_SG_Revised.tex` (`arXiv:2208.14213v2`, Sections IV–V):
  - Section IV, Eq. (13): `approxPoissonLikelihood`,
    `approxPoissonLikelihood_eq_receivedMoleculeLaw`, `approxMlDetector_optimality`,
    `approxMlDetector_argmax`.
  - Section IV, Eq. (17): `thresholdDetectorIndex`, `thresholdDetector`,
    `thresholdDetector_lt_first`, `thresholdDetector_Ico`, `thresholdDetector_ge_last`,
    `thresholdDetector_eq_piecewise`.
  - Section IV, Eq. (18): `approxMlThreshold`, `lt_div_log_lt`,
    `approxMlThreshold_mono`, `approxPoissonLikelihood_le_iff`, `detectorThresholds`,
    `detectorThresholds_mono`.
  - Section V, Eqs. (19)–(20):
    `receivedMoleculeLaw_errorEvent_prob_lt`, `receivedMoleculeLaw_errorEvent_prob_not_lt`,
    `receivedMoleculeLaw_errorEvent_prob`, `receivedMoleculeLaw_detectorErrorProb_eq`.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2208_14213

open MeasureTheory Real Set

/-! ### 1. Approximate Poisson likelihood and pairwise thresholds -/

/-- Approximate Poisson likelihood `e^{-α} α^y / y!` evaluated at mean molecule rate `α` and
received count `y : ℕ`. -/
def approxPoissonLikelihood (α : ℝ) (y : ℕ) : ℝ :=
  Real.exp (-α) * α ^ y / (y.factorial : ℝ)

/-- Unfolding lemma for `approxPoissonLikelihood`. -/
theorem approxPoissonLikelihood_def (α : ℝ) (y : ℕ) :
    approxPoissonLikelihood α y = Real.exp (-α) * α ^ y / (y.factorial : ℝ) := by
  rfl

/-- Strict positivity of `approxPoissonLikelihood α y` when `0 < α`. -/
theorem approxPoissonLikelihood_pos {α : ℝ} (hα : 0 < α) (y : ℕ) :
    0 < approxPoissonLikelihood α y := by
  rw [approxPoissonLikelihood_def]
  positivity

/-- For `0 ≤ α` and `y : ℕ`, `approxPoissonLikelihood α y` coincides with the singleton mass
`(receivedMoleculeLaw (Real.toNNReal α)).real {y}` of the Poisson reception law. -/
theorem approxPoissonLikelihood_eq_receivedMoleculeLaw {α : ℝ} (hα : 0 ≤ α) (y : ℕ) :
    approxPoissonLikelihood α y = (receivedMoleculeLaw (Real.toNNReal α)).real {y} := by
  rw [approxPoissonLikelihood_def, receivedMoleculeLaw_real_singleton, Real.coe_toNNReal α hα]

/-- Decision threshold `⌈(α₂ - α₁) / ln(α₂ / α₁)⌉` separating two adjacent Poisson rates
`0 < α₁ < α₂`. -/
def approxMlThreshold (α₁ α₂ : ℝ) : ℕ :=
  Nat.ceil ((α₂ - α₁) / Real.log (α₂ / α₁))

/-- Unfolding lemma for `approxMlThreshold`. -/
theorem approxMlThreshold_def (α₁ α₂ : ℝ) :
    approxMlThreshold α₁ α₂ = Nat.ceil ((α₂ - α₁) / Real.log (α₂ / α₁)) := by
  rfl

/-- For `0 < α₁ < α₂`, the threshold ratio `(α₂ - α₁) / ln(α₂ / α₁)` lies strictly between
`α₁` and `α₂`. -/
theorem lt_div_log_lt {α₁ α₂ : ℝ} (hα₁ : 0 < α₁) (hlt : α₁ < α₂) :
    α₁ < (α₂ - α₁) / Real.log (α₂ / α₁) ∧ (α₂ - α₁) / Real.log (α₂ / α₁) < α₂ := by
  have hα₂ : 0 < α₂ := hα₁.trans hlt
  have hratio_gt : 1 < α₂ / α₁ := (one_lt_div hα₁).2 hlt
  have hlog_pos : 0 < Real.log (α₂ / α₁) := Real.log_pos hratio_gt
  constructor
  · rw [lt_div_iff₀ hlog_pos]
    have hlog_lt : Real.log (α₂ / α₁) < α₂ / α₁ - 1 :=
      Real.log_lt_sub_one_of_pos (by positivity) hratio_gt.ne'
    have hmul : α₁ * Real.log (α₂ / α₁) < α₁ * (α₂ / α₁ - 1) :=
      mul_lt_mul_of_pos_left hlog_lt hα₁
    have hsimp : α₁ * (α₂ / α₁ - 1) = α₂ - α₁ := by
      field_simp [hα₁.ne']
    linarith
  · rw [div_lt_iff₀ hlog_pos]
    have hinv_pos : 0 < α₁ / α₂ := by positivity
    have hinv_ne : α₁ / α₂ ≠ 1 := ne_of_lt ((div_lt_one hα₂).2 hlt)
    have hlog_inv : Real.log (α₁ / α₂) < α₁ / α₂ - 1 :=
      Real.log_lt_sub_one_of_pos hinv_pos hinv_ne
    have hneg_log : Real.log (α₁ / α₂) = -Real.log (α₂ / α₁) := by
      rw [← Real.log_inv, inv_div]
    have hmul : α₂ * (1 - α₁ / α₂) < α₂ * Real.log (α₂ / α₁) := by
      nlinarith
    have hsimp : α₂ * (1 - α₁ / α₂) = α₂ - α₁ := by
      field_simp [hα₂.ne']
    linarith

/-- Monotonicity of `approxMlThreshold` across consecutive ordered rates `0 < α₁ < α₂ < α₃`. -/
theorem approxMlThreshold_mono {α₁ α₂ α₃ : ℝ} (hα₁ : 0 < α₁) (h12 : α₁ < α₂) (h23 : α₂ < α₃) :
    approxMlThreshold α₁ α₂ ≤ approxMlThreshold α₂ α₃ := by
  rw [approxMlThreshold_def, approxMlThreshold_def]
  exact Nat.ceil_mono
    ((lt_div_log_lt hα₁ h12).2.le.trans (lt_div_log_lt (hα₁.trans h12) h23).1.le)

/-- Log-likelihood threshold crossing equivalence: for `0 < α₁ < α₂` and `y : ℕ`,
`approxPoissonLikelihood α₁ y ≤ approxPoissonLikelihood α₂ y` holds iff
`approxMlThreshold α₁ α₂ ≤ y`. -/
theorem approxPoissonLikelihood_le_iff {α₁ α₂ : ℝ} (hα₁ : 0 < α₁) (hlt : α₁ < α₂) (y : ℕ) :
    approxPoissonLikelihood α₁ y ≤ approxPoissonLikelihood α₂ y ↔
      approxMlThreshold α₁ α₂ ≤ y := by
  have hα₂ : 0 < α₂ := hα₁.trans hlt
  have hlog_pos : 0 < Real.log (α₂ / α₁) := Real.log_pos ((one_lt_div hα₁).2 hlt)
  have hfact_pos : (0 : ℝ) < (y.factorial : ℝ) := by positivity
  rw [approxPoissonLikelihood_def, approxPoissonLikelihood_def, approxMlThreshold_def,
    div_le_div_iff_of_pos_right hfact_pos,
    ← Real.log_le_log_iff (by positivity) (by positivity),
    Real.log_mul (Real.exp_ne_zero _) (pow_ne_zero _ hα₁.ne'),
    Real.log_mul (Real.exp_ne_zero _) (pow_ne_zero _ hα₂.ne'),
    Real.log_exp, Real.log_exp, Real.log_pow, Real.log_pow,
    Nat.ceil_le, div_le_iff₀ hlog_pos, Real.log_div hα₂.ne' hα₁.ne']
  constructor <;> intro h <;> nlinarith

/-! ### 2. Multi-threshold detector, piecewise form, and global optimality -/

/-- Vector of decision thresholds for an `M`-ary constellation `const`, channel gain `pLL`,
expected interference `E_I`, and background noise mean `lam0 * T`. -/
def detectorThresholds {M : ℕ} (const : ModulationConstellation M)
    (pLL E_I lam0 T : ℝ) (j : Fin (M - 1)) : ℕ :=
  let α₁ := pLL * const.levels ⟨j.1, by omega⟩ + E_I + lam0 * T
  let α₂ := pLL * const.levels ⟨j.1 + 1, by omega⟩ + E_I + lam0 * T
  approxMlThreshold α₁ α₂

/-- Unfolding lemma for `detectorThresholds`. -/
theorem detectorThresholds_def {M : ℕ} (const : ModulationConstellation M)
    (pLL E_I lam0 T : ℝ) (j : Fin (M - 1)) :
    detectorThresholds const pLL E_I lam0 T j =
      approxMlThreshold
        (pLL * const.levels ⟨j.1, by omega⟩ + E_I + lam0 * T)
        (pLL * const.levels ⟨j.1 + 1, by omega⟩ + E_I + lam0 * T) := by
  rfl

/-- Monotonicity of the `M - 1` decision thresholds `th_0 ≤ th_1 ≤ ... ≤ th_{M - 2}` whenever
`0 < pLL` and `0 < E_I + lam0 * T`. -/
theorem detectorThresholds_mono {M : ℕ} (const : ModulationConstellation M)
    {pLL E_I lam0 T : ℝ} (hpLL : 0 < pLL) (hbg : 0 < E_I + lam0 * T) :
    Monotone (detectorThresholds const pLL E_I lam0 T) := by
  intro i j hij
  suffices hstep : ∀ k : ℕ, (hk : k + 1 < M - 1) →
      detectorThresholds const pLL E_I lam0 T ⟨k, by omega⟩ ≤
        detectorThresholds const pLL E_I lam0 T ⟨k + 1, hk⟩ by
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hij
    have hj_lt : j.1 < M - 1 := j.2
    have hwalk : ∀ m (hm : m ≤ d),
        detectorThresholds const pLL E_I lam0 T i ≤
          detectorThresholds const pLL E_I lam0 T ⟨i.1 + m, by omega⟩ := by
      intro m
      induction m with
      | zero => intro _; simp
      | succ m ih =>
        intro hm
        have hm' : i.1 + m + 1 < M - 1 := by omega
        exact (ih (by omega)).trans (hstep (i.1 + m) hm')
    have hfin := hwalk d le_rfl
    have hidx : (⟨i.1 + d, by omega⟩ : Fin (M - 1)) = j := Fin.ext hd.symm
    rwa [hidx] at hfin
  intro k hk
  simp only [detectorThresholds_def]
  have h01 : const.levels ⟨k, by omega⟩ < const.levels ⟨k + 1, by omega⟩ :=
    const.strictMono (by simp)
  have h12 : const.levels ⟨k + 1, by omega⟩ < const.levels ⟨k + 1 + 1, by omega⟩ :=
    const.strictMono (by simp)
  have hnonneg0 : 0 ≤ const.levels ⟨k, by omega⟩ := const.nonneg _
  have hα₀ : 0 < pLL * const.levels ⟨k, by omega⟩ + E_I + lam0 * T := by
    have : 0 ≤ pLL * const.levels ⟨k, by omega⟩ := mul_nonneg hpLL.le hnonneg0
    linarith
  have hα₀₁ : pLL * const.levels ⟨k, by omega⟩ + E_I + lam0 * T <
      pLL * const.levels ⟨k + 1, by omega⟩ + E_I + lam0 * T := by nlinarith
  have hα₁₂ : pLL * const.levels ⟨k + 1, by omega⟩ + E_I + lam0 * T <
      pLL * const.levels ⟨k + 1 + 1, by omega⟩ + E_I + lam0 * T := by nlinarith
  exact approxMlThreshold_mono hα₀ hα₀₁ hα₁₂

/-- Multi-threshold symbol index selector `j ∈ Fin M` counting how many thresholds `th k ≤ y`
are exceeded by the received molecule count `y : ℕ`. -/
def thresholdDetectorIndex {M : ℕ} (hM : 2 ≤ M) (th : Fin (M - 1) → ℕ) (y : ℕ) : Fin M :=
  ⟨(Finset.univ.filter fun k : Fin (M - 1) ↦ th k ≤ y).card, by
    have hle : (Finset.univ.filter fun k : Fin (M - 1) ↦ th k ≤ y).card ≤
        (Finset.univ : Finset (Fin (M - 1))).card := Finset.card_filter_le _ _
    simp only [Finset.card_univ, Fintype.card_fin] at hle
    omega⟩

/-- Multi-threshold fusion center detector outputting `const.levels j` on the region
`th_{j - 1} ≤ y < th_j` (with lower bound `0` and upper bound `∞`). -/
def thresholdDetector {M : ℕ} (const : ModulationConstellation M)
    (th : Fin (M - 1) → ℕ) (y : ℕ) : ℝ :=
  const.levels (thresholdDetectorIndex const.two_le th y)

/-- Unfolding lemma for `thresholdDetector`. -/
theorem thresholdDetector_def {M : ℕ} (const : ModulationConstellation M)
    (th : Fin (M - 1) → ℕ) (y : ℕ) :
    thresholdDetector const th y = const.levels (thresholdDetectorIndex const.two_le th y) := by
  rfl

/-- Explicit region characterization of `thresholdDetectorIndex` for monotone thresholds `th`:
`thresholdDetectorIndex hM th y = j` iff `(∀ k, k.1 < j.1 → th k ≤ y)` and
`(∀ k, j.1 ≤ k.1 → y < th k)`. -/
theorem thresholdDetectorIndex_eq_iff {M : ℕ} (hM : 2 ≤ M) {th : Fin (M - 1) → ℕ}
    (hth : Monotone th) (y : ℕ) (j : Fin M) :
    thresholdDetectorIndex hM th y = j ↔
      (∀ k : Fin (M - 1), k.1 < j.1 → th k ≤ y) ∧
        (∀ k : Fin (M - 1), j.1 ≤ k.1 → y < th k) := by
  let S := Finset.univ.filter fun k : Fin (M - 1) ↦ th k ≤ y
  let I := Finset.univ.filter fun k : Fin (M - 1) ↦ k.1 < j.1
  have hI_card : I.card = j.1 := by
    have hmap : I = (Finset.range j.1).attach.image
        fun x ↦ (⟨x.1, by have := Finset.mem_range.1 x.2; omega⟩ : Fin (M - 1)) := by
      ext k
      simp only [I, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Finset.mem_attach, Finset.mem_range, Subtype.exists, Fin.ext_iff]
      exact ⟨fun hk ↦ ⟨k.1, hk, rfl⟩, fun ⟨m, hm, hmk⟩ ↦ hmk ▸ hm⟩
    rw [hmap, Finset.card_image_of_injective _ (fun a b h ↦ Subtype.ext (Fin.mk.inj h)),
      Finset.card_attach, Finset.card_range]
  constructor
  · intro heq
    have hcard : S.card = j.1 := congrArg Fin.val heq
    have hSI : S = I := by
      by_cases hsub : S ⊆ I
      · exact Finset.eq_of_subset_of_card_le hsub (by omega)
      · obtain ⟨k₀, hk₀S, hk₀I⟩ := Finset.not_subset.1 hsub
        have hth_k₀ : th k₀ ≤ y := (Finset.mem_filter.1 hk₀S).2
        have hk₀_not_I : k₀ ∉ I := hk₀I
        simp only [I, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hk₀I
        have hI_sub_S : I ⊆ S := by
          intro m hm
          have hm_lt : m.1 < j.1 := (Finset.mem_filter.1 hm).2
          have hm_le : m ≤ k₀ := Fin.mk_le_mk.2 (hm_lt.le.trans hk₀I)
          exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (hth hm_le).trans hth_k₀⟩
        have h1 : I.card < S.card := Finset.card_lt_card ⟨hI_sub_S, fun h ↦ hk₀_not_I (h hk₀S)⟩
        omega
    refine ⟨fun k hk ↦ ?_, fun k hk ↦ ?_⟩
    · have hkI : k ∈ I := Finset.mem_filter.2 ⟨Finset.mem_univ _, hk⟩
      rw [← hSI] at hkI
      exact (Finset.mem_filter.1 hkI).2
    · by_contra hle
      push Not at hle
      have hkS : k ∈ S := Finset.mem_filter.2 ⟨Finset.mem_univ _, hle⟩
      rw [hSI] at hkS
      have := (Finset.mem_filter.1 hkS).2
      omega
  · rintro ⟨hlo, hhi⟩
    have hSI : S = I := by
      ext k
      simp only [S, I, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun hth_k ↦ by_contra fun hge ↦ not_lt_of_ge hth_k (hhi k (Nat.not_lt.1 hge)),
        fun hk_lt ↦ hlo k hk_lt⟩
    ext
    change S.card = j.1
    rw [hSI, hI_card]

private lemma thresholdDetectorIndex_eq_zero_iff {M : ℕ} (hM : 2 ≤ M)
    {th : Fin (M - 1) → ℕ} (hth : Monotone th) (y : ℕ) :
    thresholdDetectorIndex hM th y = ⟨0, by omega⟩ ↔ y < th ⟨0, by omega⟩ := by
  rw [thresholdDetectorIndex_eq_iff hM hth y ⟨0, by omega⟩]
  constructor
  · rintro ⟨_, hhi⟩
    exact hhi ⟨0, by omega⟩ le_rfl
  · intro hy
    refine ⟨fun k hk ↦ ?_, fun k _ ↦ ?_⟩
    · exfalso; exact Nat.not_lt_zero _ hk
    · exact hy.trans_le (hth (Fin.mk_le_mk.2 (Nat.zero_le k.1)))

private lemma thresholdDetectorIndex_eq_Ico_iff {M : ℕ} (hM : 2 ≤ M)
    {th : Fin (M - 1) → ℕ} (hth : Monotone th) (y : ℕ) {j : Fin M}
    (hj0 : 0 < j.1) (hj1 : j.1 + 1 < M) :
    thresholdDetectorIndex hM th y = j ↔
      th ⟨j.1 - 1, by omega⟩ ≤ y ∧ y < th ⟨j.1, by omega⟩ := by
  rw [thresholdDetectorIndex_eq_iff hM hth y j]
  constructor
  · rintro ⟨hlo, hhi⟩
    exact ⟨hlo ⟨j.1 - 1, by omega⟩ (by simp [hj0]), hhi ⟨j.1, by omega⟩ le_rfl⟩
  · rintro ⟨hlo, hhi⟩
    refine ⟨fun k hk ↦ ?_, fun k hk ↦ ?_⟩
    · exact (hth (Fin.mk_le_mk.2 (by omega : k.1 ≤ j.1 - 1))).trans hlo
    · exact hhi.trans_le (hth (Fin.mk_le_mk.2 hk))

private lemma thresholdDetectorIndex_eq_last_iff {M : ℕ} (hM : 2 ≤ M)
    {th : Fin (M - 1) → ℕ} (hth : Monotone th) (y : ℕ) :
    thresholdDetectorIndex hM th y = ⟨M - 1, by omega⟩ ↔ th ⟨M - 2, by omega⟩ ≤ y := by
  rw [thresholdDetectorIndex_eq_iff hM hth y ⟨M - 1, by omega⟩]
  constructor
  · rintro ⟨hlo, _⟩
    exact hlo ⟨M - 2, by omega⟩ (by simp; omega)
  · intro hy
    refine ⟨fun k _ ↦ ?_, fun k hk ↦ ?_⟩
    · have hk_le : k.1 ≤ M - 2 := by have := k.2; omega
      exact (hth (Fin.mk_le_mk.2 hk_le)).trans hy
    · exfalso; have := k.2; simp only at hk; omega

/-- Lowest piecewise branch of `thresholdDetector`: when `th` is monotone and `y < th 0`, the
detector outputs the lowest constellation level `const.levels 0`. -/
theorem thresholdDetector_lt_first {M : ℕ} (const : ModulationConstellation M)
    {th : Fin (M - 1) → ℕ} (hth : Monotone th) {y : ℕ}
    (hy : y < th ⟨0, by have := const.two_le; omega⟩) :
    thresholdDetector const th y = const.levels ⟨0, by have := const.two_le; omega⟩ := by
  rw [thresholdDetector_def,
    (thresholdDetectorIndex_eq_zero_iff const.two_le hth y).2 hy]

/-- Interior piecewise branch of `thresholdDetector`: when `th` is monotone, `0 < j.1`,
`j.1 + 1 < M`, and `th (j - 1) ≤ y < th j`, the detector outputs `const.levels j`. -/
theorem thresholdDetector_Ico {M : ℕ} (const : ModulationConstellation M)
    {th : Fin (M - 1) → ℕ} (hth : Monotone th) {j : Fin M}
    (hj0 : 0 < j.1) (hj1 : j.1 + 1 < M) {y : ℕ}
    (hlo : th ⟨j.1 - 1, by omega⟩ ≤ y) (hhi : y < th ⟨j.1, by omega⟩) :
    thresholdDetector const th y = const.levels j := by
  rw [thresholdDetector_def,
    (thresholdDetectorIndex_eq_Ico_iff const.two_le hth y hj0 hj1).2 ⟨hlo, hhi⟩]

/-- Highest piecewise branch of `thresholdDetector`: when `th` is monotone and `th (M - 2) ≤ y`,
the detector outputs the highest constellation level `const.levels (M - 1)`. -/
theorem thresholdDetector_ge_last {M : ℕ} (const : ModulationConstellation M)
    {th : Fin (M - 1) → ℕ} (hth : Monotone th) {y : ℕ}
    (hy : th ⟨M - 2, by have := const.two_le; omega⟩ ≤ y) :
    thresholdDetector const th y = const.levels ⟨M - 1, by have := const.two_le; omega⟩ := by
  rw [thresholdDetector_def,
    (thresholdDetectorIndex_eq_last_iff const.two_le hth y).2 hy]

/-- Explicit three-branch piecewise characterization of `thresholdDetector` for any monotone
threshold vector `th`. -/
theorem thresholdDetector_eq_piecewise {M : ℕ} (const : ModulationConstellation M)
    {th : Fin (M - 1) → ℕ} (hth : Monotone th) (y : ℕ) :
    (y < th ⟨0, by have := const.two_le; omega⟩ →
      thresholdDetector const th y = const.levels ⟨0, by have := const.two_le; omega⟩) ∧
    (∀ (j : Fin M), 0 < j.1 → (hj1 : j.1 + 1 < M) →
      th ⟨j.1 - 1, by omega⟩ ≤ y → y < th ⟨j.1, by omega⟩ →
      thresholdDetector const th y = const.levels j) ∧
    (th ⟨M - 2, by have := const.two_le; omega⟩ ≤ y →
      thresholdDetector const th y = const.levels ⟨M - 1, by have := const.two_le; omega⟩) :=
  ⟨fun hy ↦ thresholdDetector_lt_first const hth hy,
   fun _ hj0 hj1 hlo hhi ↦ thresholdDetector_Ico const hth hj0 hj1 hlo hhi,
   fun hy ↦ thresholdDetector_ge_last const hth hy⟩

/-- `thresholdDetector` agrees with `const.levels j` iff `thresholdDetectorIndex` selects `j`. -/
@[simp]
theorem thresholdDetector_eq_iff {M : ℕ} (const : ModulationConstellation M)
    (th : Fin (M - 1) → ℕ) (y : ℕ) (j : Fin M) :
    thresholdDetector const th y = const.levels j ↔
      thresholdDetectorIndex const.two_le th y = j := by
  rw [thresholdDetector_def]
  exact const.strictMono.injective.eq_iff

/-- `thresholdDetector` differs from `const.levels j` iff `thresholdDetectorIndex` differs from
`j`. -/
theorem thresholdDetector_ne_iff {M : ℕ} (const : ModulationConstellation M)
    (th : Fin (M - 1) → ℕ) (y : ℕ) (j : Fin M) :
    thresholdDetector const th y ≠ const.levels j ↔
      thresholdDetectorIndex const.two_le th y ≠ j :=
  not_congr (thresholdDetector_eq_iff const th y j)

/-- Global optimality of the approximate ML threshold detector: for every received molecule count
`y : ℕ`, `thresholdDetectorIndex` maximizes `approxPoissonLikelihood` across all `j : Fin M`. -/
theorem approxMlDetector_optimality {M : ℕ} (const : ModulationConstellation M)
    {pLL E_I lam0 T : ℝ} (hpLL : 0 < pLL) (hbg : 0 < E_I + lam0 * T) (y : ℕ) (j : Fin M) :
    approxPoissonLikelihood (pLL * const.levels j + E_I + lam0 * T) y ≤
      approxPoissonLikelihood
        (pLL * const.levels
          (thresholdDetectorIndex const.two_le (detectorThresholds const pLL E_I lam0 T) y) +
          E_I + lam0 * T) y := by
  set th := detectorThresholds const pLL E_I lam0 T
  set jStar := thresholdDetectorIndex const.two_le th y
  have hj_lt : j.1 < M := j.2
  have hjStar_lt : jStar.1 < M := jStar.2
  have hth_mono : Monotone th := detectorThresholds_mono const hpLL hbg
  have hchar := (thresholdDetectorIndex_eq_iff const.two_le hth_mono y jStar).1 rfl
  have hstep_up : ∀ k : ℕ, (hk : k + 1 < M) → k < jStar.1 →
      approxPoissonLikelihood (pLL * const.levels ⟨k, by omega⟩ + E_I + lam0 * T) y ≤
        approxPoissonLikelihood (pLL * const.levels ⟨k + 1, hk⟩ + E_I + lam0 * T) y := by
    intro k hk hk_lt
    have hα₁ : 0 < pLL * const.levels ⟨k, by omega⟩ + E_I + lam0 * T := by
      have : 0 ≤ pLL * const.levels ⟨k, by omega⟩ := mul_nonneg hpLL.le (const.nonneg _)
      linarith
    have hα₁₂ : pLL * const.levels ⟨k, by omega⟩ + E_I + lam0 * T <
        pLL * const.levels ⟨k + 1, hk⟩ + E_I + lam0 * T := by
      have hlv : const.levels ⟨k, by omega⟩ < const.levels ⟨k + 1, hk⟩ :=
        const.strictMono (by simp)
      nlinarith
    exact (approxPoissonLikelihood_le_iff hα₁ hα₁₂ y).2 (hchar.1 ⟨k, by omega⟩ hk_lt)
  have hstep_down : ∀ k : ℕ, (hk : k + 1 < M) → jStar.1 ≤ k →
      approxPoissonLikelihood (pLL * const.levels ⟨k + 1, hk⟩ + E_I + lam0 * T) y ≤
        approxPoissonLikelihood (pLL * const.levels ⟨k, by omega⟩ + E_I + lam0 * T) y := by
    intro k hk hk_ge
    have hα₁ : 0 < pLL * const.levels ⟨k, by omega⟩ + E_I + lam0 * T := by
      have : 0 ≤ pLL * const.levels ⟨k, by omega⟩ := mul_nonneg hpLL.le (const.nonneg _)
      linarith
    have hα₁₂ : pLL * const.levels ⟨k, by omega⟩ + E_I + lam0 * T <
        pLL * const.levels ⟨k + 1, hk⟩ + E_I + lam0 * T := by
      have hlv : const.levels ⟨k, by omega⟩ < const.levels ⟨k + 1, hk⟩ :=
        const.strictMono (by simp)
      nlinarith
    have hnot : ¬ th ⟨k, by omega⟩ ≤ y := not_le_of_gt (hchar.2 ⟨k, by omega⟩ hk_ge)
    by_contra hgt
    push Not at hgt
    exact hnot ((approxPoissonLikelihood_le_iff hα₁ hα₁₂ y).1 hgt.le)
  rcases lt_trichotomy j.1 jStar.1 with hlt | heq | hgt
  · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hlt.le
    have hwalk : ∀ m (hm : m ≤ d),
        approxPoissonLikelihood (pLL * const.levels j + E_I + lam0 * T) y ≤
          approxPoissonLikelihood
            (pLL * const.levels ⟨j.1 + m, by omega⟩ + E_I + lam0 * T) y := by
      intro m
      induction m with
      | zero => intro _; simp
      | succ m ih =>
        intro hm
        have hm' : j.1 + m + 1 < M := by omega
        exact (ih (by omega)).trans (hstep_up (j.1 + m) hm' (by omega))
    have hfinal := hwalk d le_rfl
    have hidx : (⟨j.1 + d, by omega⟩ : Fin M) = jStar := Fin.ext hd.symm
    rwa [hidx] at hfinal
  · have hidx : j = jStar := Fin.ext heq
    rw [hidx]
  · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hgt.le
    have hwalk : ∀ m (hm : m ≤ d),
        approxPoissonLikelihood
            (pLL * const.levels ⟨jStar.1 + m, by omega⟩ + E_I + lam0 * T) y ≤
          approxPoissonLikelihood (pLL * const.levels jStar + E_I + lam0 * T) y := by
      intro m
      induction m with
      | zero => intro _; simp
      | succ m ih =>
        intro hm
        have hm' : jStar.1 + m + 1 < M := by omega
        exact (hstep_down (jStar.1 + m) hm' (by omega)).trans (ih (by omega))
    have hfinal := hwalk d le_rfl
    have hidx : (⟨jStar.1 + d, by omega⟩ : Fin M) = j := Fin.ext hd.symm
    rwa [hidx] at hfinal

/-- Global optimality of the approximate ML threshold detector expressed directly in terms of the
canonical Poisson reception law `receivedMoleculeLaw`. -/
theorem approxMlDetector_argmax {M : ℕ} (const : ModulationConstellation M)
    {pLL E_I lam0 T : ℝ} (hpLL : 0 < pLL) (hbg : 0 < E_I + lam0 * T) (y : ℕ) (j : Fin M) :
    (receivedMoleculeLaw (Real.toNNReal (pLL * const.levels j + E_I + lam0 * T))).real {y} ≤
      (receivedMoleculeLaw (Real.toNNReal
        (pLL * const.levels
          (thresholdDetectorIndex const.two_le (detectorThresholds const pLL E_I lam0 T) y) +
          E_I + lam0 * T))).real {y} := by
  have hj_nonneg : 0 ≤ pLL * const.levels j + E_I + lam0 * T := by
    have : 0 ≤ pLL * const.levels j := mul_nonneg hpLL.le (const.nonneg j)
    linarith
  have hstar_nonneg :
      0 ≤ pLL * const.levels
        (thresholdDetectorIndex const.two_le (detectorThresholds const pLL E_I lam0 T) y) +
        E_I + lam0 * T := by
    have : 0 ≤ pLL * const.levels
        (thresholdDetectorIndex const.two_le (detectorThresholds const pLL E_I lam0 T) y) :=
      mul_nonneg hpLL.le (const.nonneg _)
    linarith
  rw [← approxPoissonLikelihood_eq_receivedMoleculeLaw hj_nonneg y,
    ← approxPoissonLikelihood_eq_receivedMoleculeLaw hstar_nonneg y]
  exact approxMlDetector_optimality const hpLL hbg y j

/-! ### 3. Conditional Poisson error-event probabilities of the threshold detector -/

private lemma errorEvent_eq_compl_Ico {M : ℕ} (hM : 2 ≤ M) {th : Fin (M - 1) → ℕ}
    (hth : Monotone th) {j : Fin M} (hj : j.1 + 1 < M) :
    {y : ℕ | thresholdDetectorIndex hM th y ≠ j} =
      (Finset.Ico
        (if h0 : 0 < j.1 then th ⟨j.1 - 1, by omega⟩ else 0)
        (th ⟨j.1, by omega⟩) : Set ℕ)ᶜ := by
  ext y
  simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Finset.mem_coe, Finset.mem_Ico, ne_eq]
  rw [not_iff_not]
  split_ifs with h0
  · exact thresholdDetectorIndex_eq_Ico_iff hM hth y h0 hj
  · have hj0 : j.1 = 0 := Nat.eq_zero_of_not_pos h0
    have hj_eq : j = ⟨0, by omega⟩ := Fin.ext hj0
    have h0_iff : thresholdDetectorIndex hM th y = j ↔ y < th ⟨0, by omega⟩ := by
      rw [hj_eq]
      exact thresholdDetectorIndex_eq_zero_iff hM hth y
    have hth_eq : th ⟨j.1, by omega⟩ = th ⟨0, by omega⟩ := by
      congr 1; exact Fin.ext hj0
    rw [h0_iff, hth_eq]
    exact ⟨fun hy ↦ ⟨Nat.zero_le y, hy⟩, fun hy ↦ hy.2⟩

private lemma errorEvent_eq_range {M : ℕ} (hM : 2 ≤ M) {th : Fin (M - 1) → ℕ}
    (hth : Monotone th) {j : Fin M} (hj : ¬ j.1 + 1 < M) :
    {y : ℕ | thresholdDetectorIndex hM th y ≠ j} =
      (Finset.range (if h0 : 0 < j.1 then
        th ⟨j.1 - 1, Nat.lt_of_lt_of_le (Nat.sub_lt h0 Nat.one_pos) (Nat.le_sub_one_of_lt j.2)⟩
        else 0) : Set ℕ) := by
  have hj_last : j.1 = M - 1 := by have := j.2; omega
  have h0 : 0 < j.1 := by omega
  have hj_eq : j = ⟨M - 1, by omega⟩ := Fin.ext hj_last
  rw [dite_eq_left h0]
  ext y
  simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_range]
  have hEq : thresholdDetectorIndex hM th y = j ↔
      thresholdDetectorIndex hM th y = ⟨M - 1, by omega⟩ := by
    simp [hj_eq]
  have hth_eq : th ⟨j.1 - 1, by omega⟩ = th ⟨M - 2, by omega⟩ := by
    congr 1; ext; simp only; omega
  rw [ne_eq, hEq, thresholdDetectorIndex_eq_last_iff hM hth y, not_le, hth_eq]

/-- Conditional Poisson error-event probability of the multi-threshold detector for any non-maximal
symbol `j` (`j.1 + 1 < M`) and any Poisson rate `0 ≤ r`. -/
theorem receivedMoleculeLaw_errorEvent_prob_lt {M : ℕ} (const : ModulationConstellation M)
    {th : Fin (M - 1) → ℕ} (hth : Monotone th) {r : ℝ} (hr : 0 ≤ r)
    {j : Fin M} (hj : j.1 + 1 < M) :
    (receivedMoleculeLaw (Real.toNNReal r)).real
        {y : ℕ | thresholdDetectorIndex const.two_le th y ≠ j} =
      1 - ∑ k ∈ Finset.Ico
          (if h0 : 0 < j.1 then th ⟨j.1 - 1, by have := const.two_le; omega⟩ else 0)
          (th ⟨j.1, by omega⟩),
        Real.exp (-r) * r ^ k / (k.factorial : ℝ) := by
  rw [errorEvent_eq_compl_Ico const.two_le hth hj,
    MeasureTheory.measureReal_compl (Finset.measurableSet _),
    MeasureTheory.probReal_univ, ← MeasureTheory.sum_measureReal_singleton]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [receivedMoleculeLaw_real_singleton, Real.coe_toNNReal r hr]

/-- Conditional Poisson error-event probability of the multi-threshold detector for the maximal
symbol (`¬ j.1 + 1 < M`, i.e., `j.1 = M - 1`) and any Poisson rate `0 ≤ r`. -/
theorem receivedMoleculeLaw_errorEvent_prob_not_lt {M : ℕ} (const : ModulationConstellation M)
    {th : Fin (M - 1) → ℕ} (hth : Monotone th) {r : ℝ} (hr : 0 ≤ r)
    {j : Fin M} (hj : ¬ j.1 + 1 < M) :
    (receivedMoleculeLaw (Real.toNNReal r)).real
        {y : ℕ | thresholdDetectorIndex const.two_le th y ≠ j} =
      ∑ k ∈ Finset.range
          (if h0 : 0 < j.1 then th ⟨j.1 - 1, by have := const.two_le; omega⟩ else 0),
        Real.exp (-r) * r ^ k / (k.factorial : ℝ) := by
  rw [errorEvent_eq_range const.two_le hth hj, ← MeasureTheory.sum_measureReal_singleton]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [receivedMoleculeLaw_real_singleton, Real.coe_toNNReal r hr]

/-- Conditional Poisson error-event probability of the multi-threshold detector specialized to the
highest symbol index `⟨M - 1, ...⟩` under any Poisson rate `0 ≤ r`. -/
theorem receivedMoleculeLaw_errorEvent_prob_last {M : ℕ} (const : ModulationConstellation M)
    {th : Fin (M - 1) → ℕ} (hth : Monotone th) {r : ℝ} (hr : 0 ≤ r) :
    (receivedMoleculeLaw (Real.toNNReal r)).real
        {y : ℕ | thresholdDetectorIndex const.two_le th y ≠
          ⟨M - 1, by have := const.two_le; omega⟩} =
      ∑ k ∈ Finset.range (th ⟨M - 2, by have := const.two_le; omega⟩),
        Real.exp (-r) * r ^ k / (k.factorial : ℝ) := by
  have hnot : ¬ (⟨M - 1, by have := const.two_le; omega⟩ : Fin M).1 + 1 < M := by
    simp only; omega
  rw [receivedMoleculeLaw_errorEvent_prob_not_lt const hth hr hnot]
  split_ifs with h0
  · have hidx : (⟨(⟨M - 1, by have := const.two_le; omega⟩ : Fin M).1 - 1,
        by have := const.two_le; simp only; omega⟩ : Fin (M - 1)) =
        ⟨M - 2, by have := const.two_le; omega⟩ := by
      ext; simp only; omega
    rw [hidx]
  · exfalso; have := const.two_le; simp only at h0; omega

/-- Unified conditional Poisson error-event probability of `thresholdDetectorIndex` for any symbol
`j : Fin M`, monotone thresholds `th`, and Poisson reception rate `0 ≤ r`. -/
theorem receivedMoleculeLaw_errorEvent_prob {M : ℕ} (const : ModulationConstellation M)
    {th : Fin (M - 1) → ℕ} (hth : Monotone th) {r : ℝ} (hr : 0 ≤ r) (j : Fin M) :
    (receivedMoleculeLaw (Real.toNNReal r)).real
        {y : ℕ | thresholdDetectorIndex const.two_le th y ≠ j} =
      let lo := if h0 : 0 < j.1 then th ⟨j.1 - 1, by have := const.two_le; omega⟩ else 0
      if hj : j.1 + 1 < M then
        1 - ∑ k ∈ Finset.Ico lo (th ⟨j.1, by omega⟩),
          Real.exp (-r) * r ^ k / (k.factorial : ℝ)
      else
        ∑ k ∈ Finset.range lo, Real.exp (-r) * r ^ k / (k.factorial : ℝ) := by
  dsimp only
  by_cases hj : j.1 + 1 < M
  · rw [dite_eq_left hj]
    exact receivedMoleculeLaw_errorEvent_prob_lt const hth hr hj
  · rw [dite_eq_right hj]
    exact receivedMoleculeLaw_errorEvent_prob_not_lt const hth hr hj

/-- Unified conditional Poisson error probability of `thresholdDetector` itself
(`thresholdDetector const th y ≠ const.levels j`) for any symbol `j : Fin M`, monotone thresholds
`th`, and Poisson reception rate `0 ≤ r`. -/
theorem receivedMoleculeLaw_detectorErrorProb_eq {M : ℕ} (const : ModulationConstellation M)
    {th : Fin (M - 1) → ℕ} (hth : Monotone th) {r : ℝ} (hr : 0 ≤ r) (j : Fin M) :
    (receivedMoleculeLaw (Real.toNNReal r)).real
        {y : ℕ | thresholdDetector const th y ≠ const.levels j} =
      let lo := if h0 : 0 < j.1 then th ⟨j.1 - 1, by have := const.two_le; omega⟩ else 0
      if hj : j.1 + 1 < M then
        1 - ∑ k ∈ Finset.Ico lo (th ⟨j.1, by omega⟩),
          Real.exp (-r) * r ^ k / (k.factorial : ℝ)
      else
        ∑ k ∈ Finset.range lo, Real.exp (-r) * r ^ k / (k.factorial : ℝ) := by
  have hset : {y : ℕ | thresholdDetector const th y ≠ const.levels j} =
      {y : ℕ | thresholdDetectorIndex const.two_le th y ≠ j} := by
    ext y
    exact thresholdDetector_ne_iff const th y j
  rw [hset]
  exact receivedMoleculeLaw_errorEvent_prob const hth hr j

end Papers.arxiv_2208_14213
