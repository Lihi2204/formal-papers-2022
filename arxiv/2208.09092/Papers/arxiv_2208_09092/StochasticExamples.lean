module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Elena Braverman and Alexandra Rodkina, "On Target-Oriented Control of Hénon and Lozi maps",
arXiv:2208.09092 (v1), https://arxiv.org/abs/2208.09092 (DOI: 10.1080/10236198.2022.2088286).
Original paper copyright (c) 2022 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2208_09092.MatrixNorms
public import Papers.arxiv_2208_09092.Stochastic

/-!
# Stochastic Hénon and Lozi Stabilization Examples

Formalization of Sections 3.2.1 and 3.2.2 of Elena Braverman and Alexandra Rodkina,
*On Target-Oriented Control of Hénon and Lozi maps*
(`GDEA-2021-0365-R2-final_formatted_corrected_for_arxiv.tex`,
`arXiv:2208.09092v1`), including exact log-expectation formulas for Rademacher and uniform
`[-1, 1]` noises, end-to-end applications of `stochastic_vmtoc_local_stability` on the Hénon
and Lozi maps, and discrepancy counterexamples and repairs for Sections 3.2.1–3.2.2.

## Main declarations

All declarations below live in `namespace Papers.arxiv_2208_09092`:
* `integral_log_sub_mul_rademacher`, `integral_log_sub_mul_rademacher_lt_zero_iff`,
  `integral_log_sub_mul_rademacher_pos_iff`, `integral_log_sub_mul_clampedNoise_rademacher`,
  `integral_log_sub_mul_clampedNoise_rademacher_lt_zero_iff`,
  `integral_log_sub_mul_clampedNoise_rademacher_pos_iff` — 1-variable symmetric Rademacher
  log-expectation formulas and sign criteria.
* `integral_comp_two_clampedNoise_rademacher`, `integral_log_sub_two_clampedNoise_rademacher`,
  `integral_log_sub_two_clampedNoise_rademacher_lt_zero_iff`,
  `integral_log_sub_two_clampedNoise_rademacher_pos_iff` — 2-variable independent symmetric
  Rademacher expectation and log-expectation criteria.
* `integral_log_sub_mul_uniform`, `integral_log_sub_mul_clampedNoise_uniform` — 1-variable uniform
  `[-1, 1]` log-expectation formulas.
* `stochControl_linfty_max_eq` — general `ℓ_∞` row-domination criterion.
* `henon_stoch_linfty_rademacher_stability`, `henon_stoch_l1_rademacher_stability`,
  `henon_stoch_l1_uniform_stability`, `henon_two_oneHalf_stoch_l1_rademacher_stability`,
  `henon_two_oneHalf_det_eigenvalue_threshold` — stochastic Hénon stabilization results and
  deterministic eigenvalue comparison.
* `lozi_stoch_linfty_domination`, `lozi_stoch_linfty_paper_params_counterexample`,
  `lozi_stoch_linfty_repaired_stability`, `lozi_stoch_l1_paper_params_counterexample`,
  `lozi_stoch_l1_repaired_stability`, `lozi_stoch_l1_two_noise_paper_params_counterexample`,
  `lozi_stoch_l1_two_noise_repaired_stability` — Lozi stabilization results, parameter discrepancy
  counterexamples, and repairs.

## Source correspondence

* Section 3.2.1 (, lines 904–1113): Item 1 &
  (`stochControl_linfty_max_eq`, `henon_stoch_linfty_rademacher_stability`), Item 2
  (`henon_stoch_l1_rademacher_stability`), Item 3 (`henon_stoch_l1_uniform_stability`), and
  Item 4 (`henon_two_oneHalf_stoch_l1_rademacher_stability`,
  `henon_two_oneHalf_det_eigenvalue_threshold`).
* Section 3.2.2 (, lines 1119–1290): Item 1 &
  (`lozi_stoch_linfty_domination`, `lozi_stoch_linfty_paper_params_counterexample`,
  `lozi_stoch_linfty_repaired_stability`), Item 2 (`lozi_stoch_l1_paper_params_counterexample`,
  `lozi_stoch_l1_repaired_stability`), and Item 3
  (`lozi_stoch_l1_two_noise_paper_params_counterexample`,
  `lozi_stoch_l1_two_noise_repaired_stability`).

## Formalization Notes

* Section 3.2.1, Item 4 (line 1112): for `a = 2, b = 0.5, α₂ = 0.8`, the deterministic
  Schur–Cohn threshold is `1 - 1 / (2 a x* + 0.1) ≈ 0.595515` rather than `0.5801`.
* Section 3.2.2, Item 1 (line 1135): `α₁ = 0.414, ℓ₁ = 0.17` gives `E[ln ν] > 0` (`0.17` omits
  the square root of `0.169785`), repaired at `ℓ₁ = 0.413`.
* Section 3.2.2, Item 2 (line 1211): `(0.3, 0.8, 0.2039)` and `(0.27, 0.9, 0.2332)` lie below
  the exact thresholds `≈ 0.204041` and `≈ 0.233326` and give `E[ln ν] > 0`, repaired at
  `0.205` and `0.234`.
* Section 3.2.2, Item 3 (line 1220): `ℓ₂ = 0.55` (written `ℓ₁ = 0.55`) violates `ℓ₂ < 0.1`,
  yields `d₂ = 1.45 > 1` with probability `1/2`, gives positive true log-expectation, and no
  `ℓ₂ ∈ [0, 0.1)` yields `E[ln ν] < 0` when `ℓ₁ = 0.2`, repaired at `(0.233, 0.09)`.
-/

@[expose] public section

namespace Papers.arxiv_2208_09092

open Filter MeasureTheory ProbabilityTheory
open scoped Matrix Topology

noncomputable section

/-! ### 1. Exact Log-Expectation Formulas -/

section LogExpectationFormulas

/-- Exact 1-variable symmetric Rademacher log-expectation: for `|B| < A`,
`∫ z, Real.log (A - B * z) ∂rademacherMeasure = (1 / 2) * Real.log (A ^ 2 - B ^ 2)`. -/
theorem integral_log_sub_mul_rademacher {A B : ℝ} (hB : |B| < A) :
    ∫ z, Real.log (A - B * z) ∂TauCeti.Probability.rademacherMeasure =
      (1 / 2 : ℝ) * Real.log (A ^ 2 - B ^ 2) := by
  have hB' := abs_lt.mp hB
  rw [TauCeti.Probability.integral_rademacherMeasure, smul_eq_mul, smul_eq_mul, ← mul_add]
  have h1 : A - B * (-1) = A + B := by ring
  have h2 : A - B * 1 = A - B := by ring
  rw [h1, h2, ← Real.log_mul (by linarith) (by linarith)]
  congr 2
  ring

/-- Sign criterion (`< 0`) for the 1-variable symmetric Rademacher log-expectation. -/
theorem integral_log_sub_mul_rademacher_lt_zero_iff {A B : ℝ} (hB : |B| < A) :
    ∫ z, Real.log (A - B * z) ∂TauCeti.Probability.rademacherMeasure < 0 ↔
      A ^ 2 - B ^ 2 < 1 := by
  have hpos : 0 < A ^ 2 - B ^ 2 := by nlinarith [abs_lt.mp hB]
  rw [integral_log_sub_mul_rademacher hB, ← Real.log_neg_iff hpos]
  constructor <;> intro h <;> linarith

/-- Positivity criterion (`> 0`) for the 1-variable symmetric Rademacher log-expectation. -/
theorem integral_log_sub_mul_rademacher_pos_iff {A B : ℝ} (hB : |B| < A) :
    0 < ∫ z, Real.log (A - B * z) ∂TauCeti.Probability.rademacherMeasure ↔
      1 < A ^ 2 - B ^ 2 := by
  have hpos : 0 < A ^ 2 - B ^ 2 := by nlinarith [abs_lt.mp hB]
  rw [integral_log_sub_mul_rademacher hB, ← Real.log_pos_iff hpos.le]
  constructor <;> intro h <;> linarith

/-- Lift of the 1-variable symmetric Rademacher log-expectation to `rademacherNoiseSpace m`. -/
theorem integral_log_sub_mul_clampedNoise_rademacher {m : ℕ} (i : Fin m) (n : ℕ) {A B : ℝ}
    (hB : |B| < A) :
    ∫ ω, Real.log (A - B * clampedNoise i n ω) ∂(rademacherNoiseSpace m) =
      (1 / 2 : ℝ) * Real.log (A ^ 2 - B ^ 2) := by
  have hm : AEStronglyMeasurable (fun z : ℝ ↦ Real.log (A - B * z))
      TauCeti.Probability.rademacherMeasure :=
    (Real.measurable_log.comp (by fun_prop)).aestronglyMeasurable
  change ∫ ω, ((fun z : ℝ ↦ Real.log (A - B * z)) ∘ clampedNoise i n) ω
    ∂(rademacherNoiseSpace m) = _
  rw [(hasLaw_clampedNoise_rademacher m i n).integral_comp hm,
    integral_log_sub_mul_rademacher hB]

/-- Sign criterion (`< 0`) for the 1-variable clamped Rademacher log-expectation. -/
theorem integral_log_sub_mul_clampedNoise_rademacher_lt_zero_iff {m : ℕ} (i : Fin m) (n : ℕ)
    {A B : ℝ} (hB : |B| < A) :
    ∫ ω, Real.log (A - B * clampedNoise i n ω) ∂(rademacherNoiseSpace m) < 0 ↔
      A ^ 2 - B ^ 2 < 1 := by
  have hpos : 0 < A ^ 2 - B ^ 2 := by nlinarith [abs_lt.mp hB]
  rw [integral_log_sub_mul_clampedNoise_rademacher i n hB, ← Real.log_neg_iff hpos]
  constructor <;> intro h <;> linarith

/-- Positivity criterion (`> 0`) for the 1-variable clamped Rademacher log-expectation. -/
theorem integral_log_sub_mul_clampedNoise_rademacher_pos_iff {m : ℕ} (i : Fin m) (n : ℕ)
    {A B : ℝ} (hB : |B| < A) :
    0 < ∫ ω, Real.log (A - B * clampedNoise i n ω) ∂(rademacherNoiseSpace m) ↔
      1 < A ^ 2 - B ^ 2 := by
  have hpos : 0 < A ^ 2 - B ^ 2 := by nlinarith [abs_lt.mp hB]
  rw [integral_log_sub_mul_clampedNoise_rademacher i n hB, ← Real.log_pos_iff hpos.le]
  constructor <;> intro h <;> linarith

/-- General 2-variable expectation formula for a measurable function bounded on `[-1, 1] × [-1, 1]`
evaluated on two distinct clamped coordinates under `rademacherNoiseSpace m`. -/
theorem integral_comp_two_clampedNoise_rademacher {m : ℕ} {i₁ i₂ : Fin m} {n₁ n₂ : ℕ}
    (hne : (i₁, n₁) ≠ (i₂, n₂)) {g : ℝ → ℝ → ℝ} (hg_meas : Measurable (Function.uncurry g))
    (hbdd : ∃ C, ∀ x ∈ Set.Icc (-1 : ℝ) 1, ∀ y ∈ Set.Icc (-1 : ℝ) 1, |g x y| ≤ C) :
    ∫ ω, g (clampedNoise i₁ n₁ ω) (clampedNoise i₂ n₂ ω) ∂(rademacherNoiseSpace m) =
      (1 / 4 : ℝ) * (g (-1) (-1) + g (-1) 1 + g 1 (-1) + g 1 1) := by
  have hind : ProbabilityTheory.IndepFun (clampedNoise i₁ n₁) (clampedNoise i₂ n₂)
      (rademacherNoiseSpace m) :=
    (iIndepFun_clampedNoise_rademacher m).indepFun hne
  have hlaw : ProbabilityTheory.HasLaw
      (fun ω ↦ (clampedNoise i₁ n₁ ω, clampedNoise i₂ n₂ ω))
      (TauCeti.Probability.rademacherMeasure.prod TauCeti.Probability.rademacherMeasure)
      (rademacherNoiseSpace m) :=
    hind.hasLaw_prod (hasLaw_clampedNoise_rademacher m i₁ n₁)
      (hasLaw_clampedNoise_rademacher m i₂ n₂)
  change ∫ ω, (Function.uncurry g ∘ (fun ω ↦ (clampedNoise i₁ n₁ ω, clampedNoise i₂ n₂ ω))) ω
    ∂(rademacherNoiseSpace m) = _
  rw [hlaw.integral_comp hg_meas.aestronglyMeasurable]
  obtain ⟨C, hC⟩ := hbdd
  have hfst : ∀ᵐ p : ℝ × ℝ
      ∂(TauCeti.Probability.rademacherMeasure.prod TauCeti.Probability.rademacherMeasure),
      |p.1| ≤ 1 :=
    MeasureTheory.measurePreserving_fst.quasiMeasurePreserving.ae ae_abs_le_one_rademacherMeasure
  have hsnd : ∀ᵐ p : ℝ × ℝ
      ∂(TauCeti.Probability.rademacherMeasure.prod TauCeti.Probability.rademacherMeasure),
      |p.2| ≤ 1 :=
    MeasureTheory.measurePreserving_snd.quasiMeasurePreserving.ae ae_abs_le_one_rademacherMeasure
  have hint : Integrable (Function.uncurry g)
      (TauCeti.Probability.rademacherMeasure.prod TauCeti.Probability.rademacherMeasure) := by
    refine Integrable.of_bound hg_meas.aestronglyMeasurable C ?_
    filter_upwards [hfst, hsnd] with p hp1 hp2
    rw [Real.norm_eq_abs]
    exact hC p.1 (abs_le.mp hp1) p.2 (abs_le.mp hp2)
  rw [MeasureTheory.integral_prod (Function.uncurry g) hint]
  simp only [Function.uncurry_apply_pair, TauCeti.Probability.integral_rademacherMeasure,
    smul_eq_mul]
  ring

/-- Exact 2-variable independent symmetric Rademacher log-expectation on `rademacherNoiseSpace m`:
for `|B₁| + |B₂| < A` and `(i₁, n₁) ≠ (i₂, n₂)`, the log-expectation equals
`(1 / 4) * (Real.log (A^2 - (B₁ + B₂)^2) + Real.log (A^2 - (B₁ - B₂)^2))`. -/
theorem integral_log_sub_two_clampedNoise_rademacher {m : ℕ} {i₁ i₂ : Fin m} {n₁ n₂ : ℕ}
    (hne : (i₁, n₁) ≠ (i₂, n₂)) {A B₁ B₂ : ℝ} (hB : |B₁| + |B₂| < A) :
    ∫ ω, Real.log (A - B₁ * clampedNoise i₁ n₁ ω - B₂ * clampedNoise i₂ n₂ ω)
        ∂(rademacherNoiseSpace m) =
      (1 / 4 : ℝ) * (Real.log (A ^ 2 - (B₁ + B₂) ^ 2) + Real.log (A ^ 2 - (B₁ - B₂) ^ 2)) := by
  let g : ℝ → ℝ → ℝ := fun x y ↦ Real.log (A - B₁ * x - B₂ * y)
  have hg_meas : Measurable (Function.uncurry g) := by
    dsimp [g, Function.uncurry]
    exact Real.measurable_log.comp (by fun_prop)
  have hlo_pos : 0 < A - |B₁| - |B₂| := by linarith
  have hbdd : ∃ C, ∀ x ∈ Set.Icc (-1 : ℝ) 1, ∀ y ∈ Set.Icc (-1 : ℝ) 1, |g x y| ≤ C := by
    let a : ℝ := |Real.log (A - |B₁| - |B₂|)|
    let b : ℝ := |Real.log (A + |B₁| + |B₂|)|
    refine ⟨max a b, fun x hx y hy ↦ ?_⟩
    have hx_bd := abs_le.mp ((abs_mul B₁ x).symm ▸ mul_le_of_le_one_right (abs_nonneg B₁)
      (abs_le.mpr hx))
    have hy_bd := abs_le.mp ((abs_mul B₂ y).symm ▸ mul_le_of_le_one_right (abs_nonneg B₂)
      (abs_le.mpr hy))
    have hlo : A - |B₁| - |B₂| ≤ A - B₁ * x - B₂ * y := by linarith
    have hhi : A - B₁ * x - B₂ * y ≤ A + |B₁| + |B₂| := by linarith
    have hlog_lo := Real.log_le_log hlo_pos hlo
    have hlog_hi := Real.log_le_log (lt_of_lt_of_le hlo_pos hlo) hhi
    have hneg_a : -max a b ≤ Real.log (A - |B₁| - |B₂|) := by
      linarith [neg_abs_le (Real.log (A - |B₁| - |B₂|)), le_max_left a b]
    have hpos_b : Real.log (A + |B₁| + |B₂|) ≤ max a b := by
      linarith [le_abs_self (Real.log (A + |B₁| + |B₂|)), le_max_right a b]
    exact abs_le.mpr ⟨hneg_a.trans hlog_lo, hlog_hi.trans hpos_b⟩
  have heq := integral_comp_two_clampedNoise_rademacher hne hg_meas hbdd
  have hsum_bd : |B₁ + B₂| < A := (abs_add_le B₁ B₂).trans_lt hB
  have hsub_bd : |B₁ - B₂| < A := (abs_sub_le B₁ 0 B₂).trans_lt (by simpa using hB)
  have hp1 : 0 < A + (B₁ + B₂) := by linarith [(abs_lt.mp hsum_bd).1]
  have hp2 : 0 < A + (B₁ - B₂) := by linarith [(abs_lt.mp hsub_bd).1]
  have hp3 : 0 < A - (B₁ - B₂) := by linarith [(abs_lt.mp hsub_bd).2]
  have hp4 : 0 < A - (B₁ + B₂) := by linarith [(abs_lt.mp hsum_bd).2]
  have hg11 : g (-1) (-1) = Real.log (A + (B₁ + B₂)) := by dsimp [g]; ring_nf
  have hg12 : g (-1) 1 = Real.log (A + (B₁ - B₂)) := by dsimp [g]; ring_nf
  have hg21 : g 1 (-1) = Real.log (A - (B₁ - B₂)) := by dsimp [g]; ring_nf
  have hg22 : g 1 1 = Real.log (A - (B₁ + B₂)) := by dsimp [g]; ring_nf
  rw [heq, hg11, hg12, hg21, hg22]
  have hl1 : Real.log (A + (B₁ + B₂)) + Real.log (A - (B₁ + B₂)) =
      Real.log (A ^ 2 - (B₁ + B₂) ^ 2) := by
    rw [← Real.log_mul hp1.ne' hp4.ne']; congr 1; ring
  have hl2 : Real.log (A + (B₁ - B₂)) + Real.log (A - (B₁ - B₂)) =
      Real.log (A ^ 2 - (B₁ - B₂) ^ 2) := by
    rw [← Real.log_mul hp2.ne' hp3.ne']; congr 1; ring
  linarith [hl1, hl2]

/-- Sign criterion (`< 0`) for the 2-variable independent symmetric Rademacher log-expectation. -/
theorem integral_log_sub_two_clampedNoise_rademacher_lt_zero_iff
    {m : ℕ} {i₁ i₂ : Fin m} {n₁ n₂ : ℕ} (hne : (i₁, n₁) ≠ (i₂, n₂))
    {A B₁ B₂ : ℝ} (hB : |B₁| + |B₂| < A) :
    ∫ ω, Real.log (A - B₁ * clampedNoise i₁ n₁ ω - B₂ * clampedNoise i₂ n₂ ω)
        ∂(rademacherNoiseSpace m) < 0 ↔
      (A ^ 2 - (B₁ + B₂) ^ 2) * (A ^ 2 - (B₁ - B₂) ^ 2) < 1 := by
  have h1 : 0 < A ^ 2 - (B₁ + B₂) ^ 2 := by nlinarith [abs_lt.mp ((abs_add_le B₁ B₂).trans_lt hB)]
  have h2 : 0 < A ^ 2 - (B₁ - B₂) ^ 2 := by
    nlinarith [abs_lt.mp ((abs_sub_le B₁ 0 B₂).trans_lt (by simpa using hB))]
  rw [integral_log_sub_two_clampedNoise_rademacher hne hB, ← Real.log_mul h1.ne' h2.ne',
    ← Real.log_neg_iff (mul_pos h1 h2)]
  constructor <;> intro h <;> linarith

/-- Positivity criterion (`> 0`) for the 2-variable independent symmetric Rademacher
log-expectation. -/
theorem integral_log_sub_two_clampedNoise_rademacher_pos_iff
    {m : ℕ} {i₁ i₂ : Fin m} {n₁ n₂ : ℕ} (hne : (i₁, n₁) ≠ (i₂, n₂))
    {A B₁ B₂ : ℝ} (hB : |B₁| + |B₂| < A) :
    0 < ∫ ω, Real.log (A - B₁ * clampedNoise i₁ n₁ ω - B₂ * clampedNoise i₂ n₂ ω)
        ∂(rademacherNoiseSpace m) ↔
      1 < (A ^ 2 - (B₁ + B₂) ^ 2) * (A ^ 2 - (B₁ - B₂) ^ 2) := by
  have h1 : 0 < A ^ 2 - (B₁ + B₂) ^ 2 := by nlinarith [abs_lt.mp ((abs_add_le B₁ B₂).trans_lt hB)]
  have h2 : 0 < A ^ 2 - (B₁ - B₂) ^ 2 := by
    nlinarith [abs_lt.mp ((abs_sub_le B₁ 0 B₂).trans_lt (by simpa using hB))]
  rw [integral_log_sub_two_clampedNoise_rademacher hne hB, ← Real.log_mul h1.ne' h2.ne',
    ← Real.log_pos_iff (mul_pos h1 h2).le]
  constructor <;> intro h <;> linarith

/-- Exact 1-variable uniform `[-1, 1]` log-expectation: for `0 < B` and `B < A`,
`∫ z, Real.log (A - B * z) ∂(uniformMeasure (-1) 1)` equals
`((A + B) * Real.log (A + B) - (A - B) * Real.log (A - B)) / (2 * B) - 1`. -/
theorem integral_log_sub_mul_uniform {A B : ℝ} (hB : 0 < B) (hBA : B < A) :
    ∫ z, Real.log (A - B * z) ∂(TauCeti.Probability.uniformMeasure (-1) 1) =
      ((A + B) * Real.log (A + B) - (A - B) * Real.log (A - B)) / (2 * B) - 1 := by
  rw [TauCeti.Probability.integral_uniformMeasure (by norm_num : (-1 : ℝ) ≤ 1)]
  have hfn : (fun z : ℝ ↦ Real.log (A - B * z)) = fun z ↦ Real.log (A + (-B) * z) := by
    ext z; ring_nf
  rw [hfn, intervalIntegral.integral_comp_add_mul Real.log (neg_ne_zero.mpr hB.ne') A,
    show A + (-B) * (-1) = A + B by ring, show A + (-B) * 1 = A - B by ring,
    intervalIntegral.integral_symm]
  have hderiv : ∀ s ∈ Set.uIcc (A - B) (A + B),
      HasDerivAt (fun x : ℝ ↦ x * Real.log x - x) (Real.log s) s := by
    intro s hs
    rw [Set.uIcc_of_le (by linarith)] at hs
    have hs_pos : 0 < s := lt_of_lt_of_le (sub_pos.mpr hBA) hs.1
    convert ((hasDerivAt_id s).mul (Real.hasDerivAt_log hs_pos.ne')).sub (hasDerivAt_id s)
      using 1
    · ext x; simp
    · simp [mul_inv_cancel₀ hs_pos.ne']
  have hint : IntervalIntegrable Real.log volume (A - B) (A + B) := by
    refine ContinuousOn.intervalIntegrable ?_
    refine Real.continuousOn_log.mono fun s hs ↦ ?_
    rw [Set.uIcc_of_le (by linarith)] at hs
    exact ne_of_gt (lt_of_lt_of_le (sub_pos.mpr hBA) hs.1)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [smul_eq_mul, inv_neg]
  field_simp [hB.ne']
  ring

/-- Lift of the 1-variable uniform `[-1, 1]` log-expectation to `uniformNoiseSpace m`. -/
theorem integral_log_sub_mul_clampedNoise_uniform {m : ℕ} (i : Fin m) (n : ℕ) {A B : ℝ}
    (hB : 0 < B) (hBA : B < A) :
    ∫ ω, Real.log (A - B * clampedNoise i n ω) ∂(uniformNoiseSpace m) =
      ((A + B) * Real.log (A + B) - (A - B) * Real.log (A - B)) / (2 * B) - 1 := by
  have hm : AEStronglyMeasurable (fun z : ℝ ↦ Real.log (A - B * z))
      (TauCeti.Probability.uniformMeasure (-1) 1) :=
    (Real.measurable_log.comp (by fun_prop)).aestronglyMeasurable
  change ∫ ω, ((fun z : ℝ ↦ Real.log (A - B * z)) ∘ clampedNoise i n) ω
    ∂(uniformNoiseSpace m) = _
  rw [(hasLaw_clampedNoise_uniform m i n).integral_comp hm,
    integral_log_sub_mul_uniform hB hBA]

end LogExpectationFormulas

/-! ### 2. Private Contraction & Rational Bound Helpers -/

section Helpers

private noncomputable def henonFn (a b : ℝ) (x : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![x 1 + 1 - a * (x 0) ^ 2, b * x 0]

private noncomputable def henonPosX (a b : ℝ) : ℝ :=
  (b - 1 + Real.sqrt (4 * a + (b - 1) ^ 2)) / (2 * a)

private lemma henonPosX_pos {a : ℝ} (ha : 0 < a) (b : ℝ) : 0 < henonPosX a b := by
  have hlt : |b - 1| < Real.sqrt (4 * a + (b - 1) ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)
  have hnum : 0 < b - 1 + Real.sqrt (4 * a + (b - 1) ^ 2) := by
    linarith [neg_abs_le (b - 1)]
  exact div_pos hnum (by positivity)

private lemma henonFn_fixed {a : ℝ} (ha : 0 < a) (b : ℝ) :
    henonFn a b ![henonPosX a b, b * henonPosX a b] = ![henonPosX a b, b * henonPosX a b] := by
  let x₀ : ℝ := henonPosX a b
  have hlin : 2 * a * x₀ - (b - 1) = Real.sqrt (4 * a + (b - 1) ^ 2) := by
    dsimp [x₀, henonPosX]; field_simp [ha.ne']; ring
  have hsq : (2 * a * x₀ - (b - 1)) ^ 2 = 4 * a + (b - 1) ^ 2 := by
    rw [hlin, Real.sq_sqrt (by positivity)]
  have heq : b * x₀ + 1 - a * x₀ ^ 2 = x₀ := by
    have h4 : 4 * a * (b * x₀ + 1 - a * x₀ ^ 2 - x₀) =
        (4 * a + (b - 1) ^ 2) - (2 * a * x₀ - (b - 1)) ^ 2 := by ring
    rw [hsq, sub_self] at h4
    rcases mul_eq_zero.mp h4 with h0 | h0 <;> linarith
  ext i
  fin_cases i
  · simpa [henonFn, x₀] using heq
  · simp [henonFn]

private lemma toLin_pi_basisFun_apply (M : Matrix (Fin 2) (Fin 2) ℝ) (v : Fin 2 → ℝ) :
    Matrix.toLin (Pi.basisFun ℝ (Fin 2)) (Pi.basisFun ℝ (Fin 2)) M v = M *ᵥ v := by
  rw [Matrix.toLin_eq_toLin', Matrix.toLin'_apply]

private lemma toLin_piLp_basisFun_apply (M : Matrix (Fin 2) (Fin 2) ℝ)
    (v : PiLp 1 (fun _ : Fin 2 ↦ ℝ)) :
    Matrix.toLin (PiLp.basisFun 1 ℝ (Fin 2)) (PiLp.basisFun 1 ℝ (Fin 2)) M v =
      WithLp.toLp 1 (M *ᵥ v.ofLp) := by
  ext i
  fin_cases i <;> simp [Matrix.toLin_apply] <;> rfl

private lemma henonFn_sub_eq_ctrlMatrix {a b : ℝ} (ha : 0 < a) (d x : Fin 2 → ℝ) :
    let xStar : Fin 2 → ℝ := ![henonPosX a b, b * henonPosX a b]
    (1 - Matrix.diagonal d) *ᵥ (henonFn a b x - xStar) =
      ctrlMatrix (-(1 - d 0) * a * (x 0 + xStar 0)) (1 - d 0) ((1 - d 1) * b) *ᵥ (x - xStar) := by
  intro xStar
  have h0 : b * henonPosX a b + 1 - a * (henonPosX a b) ^ 2 = henonPosX a b := by
    have := congrFun (henonFn_fixed ha b) 0
    simpa [henonFn] using this
  ext i
  fin_cases i
  · simp only [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mulVec_diagonal, Pi.sub_apply,
      henonFn, xStar, ctrlMatrix_mulVec, Fin.zero_eta, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    linear_combination (1 - d 0) * h0
  · simp only [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mulVec_diagonal, Pi.sub_apply,
      henonFn, xStar, ctrlMatrix_mulVec, Fin.mk_one, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    ring

private lemma henon_linfty_contr {a b R : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    (d : Fin 2 → ℝ) :
    let xStar : Fin 2 → ℝ := ![henonPosX a b, b * henonPosX a b]
    ∀ x ∈ Metric.ball xStar R,
      ‖Matrix.toLin (Pi.basisFun ℝ (Fin 2)) (Pi.basisFun ℝ (Fin 2))
          (1 - Matrix.diagonal d) (henonFn a b x - xStar)‖ ≤
        max ((a * (2 * xStar 0 + R) + 1) * |1 - d 0|) (b * |1 - d 1|) * ‖x - xStar‖ := by
  intro xStar x hx
  have hx0_pos : 0 < xStar 0 := henonPosX_pos ha b
  have hx_lt : ‖x - xStar‖ < R := by simpa [Metric.mem_ball, dist_eq_norm] using hx
  have h0 : |x 0 - xStar 0| ≤ ‖x - xStar‖ := by
    simpa [Real.norm_eq_abs] using norm_le_pi_norm (x - xStar) 0
  have hx0_diff : |x 0 - xStar 0| < R := h0.trans_lt hx_lt
  have hx0_sum : |x 0 + xStar 0| ≤ 2 * xStar 0 + R := by
    rw [show x 0 + xStar 0 = (x 0 - xStar 0) + 2 * xStar 0 by ring]
    calc |(x 0 - xStar 0) + 2 * xStar 0|
        ≤ |x 0 - xStar 0| + |2 * xStar 0| := abs_add_le _ _
      _ ≤ R + 2 * xStar 0 := add_le_add hx0_diff.le (le_of_eq (abs_of_pos (by linarith)))
      _ = 2 * xStar 0 + R := by ring
  rw [toLin_pi_basisFun_apply, henonFn_sub_eq_ctrlMatrix ha]
  refine (linfty_mulVec_ctrlMatrix_le _ _ _ (x - xStar)).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  have hc1 : |-(1 - d 0) * a * (x 0 + xStar 0)| + |1 - d 0| ≤
      (a * (2 * xStar 0 + R) + 1) * |1 - d 0| := by
    rw [abs_mul, abs_mul, abs_neg, abs_of_pos ha]
    have hmul := mul_le_mul_of_nonneg_left hx0_sum (mul_nonneg (abs_nonneg (1 - d 0)) ha.le)
    linarith
  have hd1 : |(1 - d 1) * b| = b * |1 - d 1| := by rw [abs_mul, abs_of_nonneg hb, mul_comm]
  exact max_le (hc1.trans (le_max_left _ _)) (hd1 ▸ le_max_right _ _)

private lemma henon_l1_contr {a b R : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    (hC : 1 ≤ a * (2 * henonPosX a b + R)) (d : Fin 2 → ℝ) :
    let xStar : PiLp 1 (fun _ : Fin 2 ↦ ℝ) := WithLp.toLp 1 ![henonPosX a b, b * henonPosX a b]
    ∀ x ∈ Metric.ball xStar R,
      ‖Matrix.toLin (PiLp.basisFun 1 ℝ (Fin 2)) (PiLp.basisFun 1 ℝ (Fin 2))
          (1 - Matrix.diagonal d) (WithLp.toLp 1 (henonFn a b x.ofLp) - xStar)‖ ≤
        (a * (2 * henonPosX a b + R) * |1 - d 0| + b * |1 - d 1|) * ‖x - xStar‖ := by
  intro xStar x hx
  have hx0_pos : 0 < henonPosX a b := henonPosX_pos ha b
  have hx_lt : ‖x - xStar‖ < R := by simpa [Metric.mem_ball, dist_eq_norm] using hx
  have hx0_diff : |x.ofLp 0 - henonPosX a b| < R := by
    have h0 : |x.ofLp 0 - xStar.ofLp 0| ≤ ‖x - xStar‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - xStar) 0
    simpa [xStar] using h0.trans_lt hx_lt
  have hx0_sum : |x.ofLp 0 + henonPosX a b| ≤ 2 * henonPosX a b + R := by
    rw [show x.ofLp 0 + henonPosX a b = (x.ofLp 0 - henonPosX a b) + 2 * henonPosX a b by ring]
    calc |(x.ofLp 0 - henonPosX a b) + 2 * henonPosX a b|
        ≤ |x.ofLp 0 - henonPosX a b| + |2 * henonPosX a b| := abs_add_le _ _
      _ ≤ R + 2 * henonPosX a b := add_le_add hx0_diff.le (le_of_eq (abs_of_pos (by linarith)))
      _ = 2 * henonPosX a b + R := by ring
  rw [toLin_piLp_basisFun_apply]
  have hsub : (WithLp.toLp 1 (henonFn a b x.ofLp) - xStar).ofLp =
      henonFn a b x.ofLp - ![henonPosX a b, b * henonPosX a b] := rfl
  rw [hsub, henonFn_sub_eq_ctrlMatrix ha]
  have hdiff_eq : x.ofLp - ![henonPosX a b, b * henonPosX a b] = (x - xStar).ofLp := rfl
  rw [hdiff_eq]
  refine (l1_mulVec_ctrlMatrix_le _ _ _ (x - xStar)).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  have hc1 : |-(1 - d 0) * a * (x.ofLp 0 + ![henonPosX a b, b * henonPosX a b] 0)| +
      |(1 - d 1) * b| ≤ a * (2 * henonPosX a b + R) * |1 - d 0| + b * |1 - d 1| := by
    rw [abs_mul, abs_mul, abs_mul, abs_neg, abs_of_pos ha, abs_of_nonneg hb]
    simp only [Matrix.cons_val_zero]
    have hmul := mul_le_mul_of_nonneg_left hx0_sum (mul_nonneg (abs_nonneg (1 - d 0)) ha.le)
    linarith
  have hc2 : |1 - d 0| ≤ a * (2 * henonPosX a b + R) * |1 - d 0| + b * |1 - d 1| := by
    nlinarith [abs_nonneg (1 - d 0), abs_nonneg (1 - d 1)]
  exact max_le hc1 hc2

private def loziFn (x : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![x 1 + 1 - (7 / 5 : ℝ) * |x 0|, (3 / 10 : ℝ) * x 0]

private lemma loziFn_sub_eq (x : Fin 2 → ℝ) :
    let xStar : Fin 2 → ℝ := ![(10 / 21 : ℝ), 1 / 7]
    loziFn x - xStar =
      ![-(7 / 5 : ℝ) * (|x 0| - |xStar 0|) + (x 1 - xStar 1), (3 / 10 : ℝ) * (x 0 - xStar 0)] := by
  intro xStar
  ext i
  fin_cases i
  · simp only [loziFn, xStar, Pi.sub_apply, Fin.zero_eta,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 10 / 21)]
    ring
  · simp only [loziFn, xStar, Pi.sub_apply, Fin.mk_one,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    ring

private lemma lozi_linfty_contr (d x : Fin 2 → ℝ) :
    let xStar : Fin 2 → ℝ := ![(10 / 21 : ℝ), 1 / 7]
    ‖Matrix.toLin (Pi.basisFun ℝ (Fin 2)) (Pi.basisFun ℝ (Fin 2))
        (1 - Matrix.diagonal d) (loziFn x - xStar)‖ ≤
      max ((12 / 5 : ℝ) * |1 - d 0|) ((3 / 10 : ℝ) * |1 - d 1|) * ‖x - xStar‖ := by
  intro xStar
  rw [toLin_pi_basisFun_apply]
  have hmax_nn : 0 ≤ max ((12 / 5 : ℝ) * |1 - d 0|) ((3 / 10 : ℝ) * |1 - d 1|) :=
    le_max_of_le_left (by positivity)
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg hmax_nn (norm_nonneg _))]
  have h0_bd : |x 0 - xStar 0| ≤ ‖x - xStar‖ := by
    simpa [Real.norm_eq_abs] using norm_le_pi_norm (x - xStar) 0
  have h1_bd : |x 1 - xStar 1| ≤ ‖x - xStar‖ := by
    simpa [Real.norm_eq_abs] using norm_le_pi_norm (x - xStar) 1
  intro i
  fin_cases i
  · simp only [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mulVec_diagonal, Pi.sub_apply,
      Fin.zero_eta, Real.norm_eq_abs]
    rw [show loziFn x 0 - xStar 0 - d 0 * (loziFn x 0 - xStar 0) =
        (1 - d 0) * (loziFn x - xStar) 0 by simp only [Pi.sub_apply]; ring,
      loziFn_sub_eq, Matrix.cons_val_zero, abs_mul]
    have htri : |-(7 / 5 : ℝ) * (|x 0| - |xStar 0|) + (x 1 - xStar 1)| ≤
        (12 / 5 : ℝ) * ‖x - xStar‖ := by
      calc |-(7 / 5 : ℝ) * (|x 0| - |xStar 0|) + (x 1 - xStar 1)|
          ≤ |-(7 / 5 : ℝ) * (|x 0| - |xStar 0|)| + |x 1 - xStar 1| := abs_add_le _ _
        _ = (7 / 5 : ℝ) * abs (|x 0| - |xStar 0|) + |x 1 - xStar 1| := by
            rw [abs_mul, abs_neg, abs_of_pos (by norm_num)]
        _ ≤ (7 / 5 : ℝ) * |x 0 - xStar 0| + |x 1 - xStar 1| :=
            add_le_add (mul_le_mul_of_nonneg_left (abs_abs_sub_abs_le_abs_sub _ _) (by norm_num))
              le_rfl
        _ ≤ (12 / 5 : ℝ) * ‖x - xStar‖ := by linarith
    calc |1 - d 0| * |-(7 / 5 : ℝ) * (|x 0| - |xStar 0|) + (x 1 - xStar 1)|
        ≤ |1 - d 0| * ((12 / 5 : ℝ) * ‖x - xStar‖) :=
          mul_le_mul_of_nonneg_left htri (abs_nonneg _)
      _ = (12 / 5 : ℝ) * |1 - d 0| * ‖x - xStar‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
  · simp only [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mulVec_diagonal, Pi.sub_apply,
      Fin.mk_one, Real.norm_eq_abs]
    rw [show loziFn x 1 - xStar 1 - d 1 * (loziFn x 1 - xStar 1) =
        (1 - d 1) * (loziFn x - xStar) 1 by simp only [Pi.sub_apply]; ring,
      loziFn_sub_eq, Matrix.cons_val_one, Matrix.cons_val_zero, abs_mul, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 3 / 10)]
    calc |1 - d 1| * ((3 / 10 : ℝ) * |x 0 - xStar 0|)
        ≤ |1 - d 1| * ((3 / 10 : ℝ) * ‖x - xStar‖) := by gcongr
      _ = (3 / 10 : ℝ) * |1 - d 1| * ‖x - xStar‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)

private lemma lozi_l1_contr (d : Fin 2 → ℝ) (x : PiLp 1 (fun _ : Fin 2 ↦ ℝ)) :
    let xStar : PiLp 1 (fun _ : Fin 2 ↦ ℝ) := WithLp.toLp 1 ![(10 / 21 : ℝ), 1 / 7]
    ‖Matrix.toLin (PiLp.basisFun 1 ℝ (Fin 2)) (PiLp.basisFun 1 ℝ (Fin 2))
        (1 - Matrix.diagonal d) (WithLp.toLp 1 (loziFn x.ofLp) - xStar)‖ ≤
      ((7 / 5 : ℝ) * |1 - d 0| + (3 / 10 : ℝ) * |1 - d 1|) * ‖x - xStar‖ := by
  intro xStar
  rw [toLin_piLp_basisFun_apply]
  have hsub : (WithLp.toLp 1 (loziFn x.ofLp) - xStar).ofLp =
      loziFn x.ofLp - ![(10 / 21 : ℝ), 1 / 7] := rfl
  rw [hsub, loziFn_sub_eq, PiLp.norm_eq_of_L1, PiLp.norm_eq_of_L1, Fin.sum_univ_two,
    Fin.sum_univ_two]
  simp only [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mulVec_diagonal, Pi.sub_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs]
  have hrw (u v : ℝ) : u - v * u = (1 - v) * u := by ring
  rw [hrw, hrw, abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 10)]
  have htri : |-(7 / 5 : ℝ) * (|x.ofLp 0| - |10 / 21|) + (x.ofLp 1 - 1 / 7)| ≤
      (7 / 5 : ℝ) * |x.ofLp 0 - 10 / 21| + |x.ofLp 1 - 1 / 7| := by
    calc |-(7 / 5 : ℝ) * (|x.ofLp 0| - |10 / 21|) + (x.ofLp 1 - 1 / 7)|
        ≤ |-(7 / 5 : ℝ) * (|x.ofLp 0| - |10 / 21|)| + |x.ofLp 1 - 1 / 7| := abs_add_le _ _
      _ = (7 / 5 : ℝ) * abs (|x.ofLp 0| - |10 / 21|) + |x.ofLp 1 - 1 / 7| := by
          rw [abs_mul, abs_neg, abs_of_pos (by norm_num)]
      _ ≤ (7 / 5 : ℝ) * |x.ofLp 0 - 10 / 21| + |x.ofLp 1 - 1 / 7| :=
          add_le_add (mul_le_mul_of_nonneg_left (abs_abs_sub_abs_le_abs_sub _ _) (by norm_num))
            le_rfl
  have h01 := mul_le_mul_of_nonneg_left htri (abs_nonneg (1 - d 0))
  have hcmp : |1 - d 0| ≤ (7 / 5 : ℝ) * |1 - d 0| + (3 / 10 : ℝ) * |1 - d 1| := by
    linarith [abs_nonneg (1 - d 0), abs_nonneg (1 - d 1)]
  have h1c := mul_le_mul_of_nonneg_right hcmp (abs_nonneg (x.ofLp 1 - 1 / 7))
  have hs0 : |(x - xStar).ofLp 0| = |x.ofLp 0 - 10 / 21| := rfl
  have hs1 : |(x - xStar).ofLp 1| = |x.ofLp 1 - 1 / 7| := rfl
  rw [hs0, hs1]
  linarith

private lemma log_lt_of_lt_sum_exp {y c : ℝ} {n : ℕ} (hy : 0 < y) (hc : 0 ≤ c)
    (h : y < ∑ i ∈ Finset.range n, c ^ i / (i.factorial : ℝ)) : Real.log y < c :=
  (Real.log_lt_iff_lt_exp hy).mpr (h.trans_le (Real.sum_le_exp_of_nonneg hc n))

private lemma neg_lt_log_of_inv_lt_sum_exp {y c : ℝ} {n : ℕ} (hy : 0 < y) (hc : 0 ≤ c)
    (h : 1 < y * ∑ i ∈ Finset.range n, c ^ i / (i.factorial : ℝ)) : -c < Real.log y := by
  have h1 : Real.log y⁻¹ < c :=
    log_lt_of_lt_sum_exp (inv_pos.mpr hy) hc ((inv_lt_iff_one_lt_mul₀ hy).mpr (by rwa [mul_comm]))
  rw [Real.log_inv] at h1
  linarith

private lemma sqrt_609_bounds :
    (24677 / 1000 : ℝ) < Real.sqrt 609 ∧ Real.sqrt 609 < (2467793 / 100000 : ℝ) :=
  ⟨(Real.lt_sqrt (by norm_num)).mpr (by norm_num),
    (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)⟩

private lemma sqrt_33_bounds :
    (57445 / 10000 : ℝ) < Real.sqrt 33 ∧ Real.sqrt 33 < (57446 / 10000 : ℝ) :=
  ⟨(Real.lt_sqrt (by norm_num)).mpr (by norm_num),
    (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)⟩

private lemma henon_pos_xStar_eq_609 :
    henonPosX (7 / 5) (3 / 10) = (Real.sqrt 609 - 7) / 28 := by
  have h4a : (4 : ℝ) * (7 / 5) + (3 / 10 - 1) ^ 2 = 609 / 100 := by norm_num
  have hs : Real.sqrt (609 / 100) = Real.sqrt 609 / 10 := by
    rw [Real.sqrt_div (by norm_num),
      show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  dsimp [henonPosX]; rw [h4a, hs]; ring

private lemma henon_pos_xStar_eq_33 :
    henonPosX 2 (1 / 2) = (Real.sqrt 33 - 1) / 8 := by
  have h4a : (4 : ℝ) * 2 + (1 / 2 - 1 : ℝ) ^ 2 = 33 / 4 := by norm_num
  have hs : Real.sqrt (33 / 4) = Real.sqrt 33 / 2 := by
    rw [Real.sqrt_div (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  dsimp [henonPosX]; rw [h4a, hs]; ring

private lemma henon_l1_rademacher_stab_aux {a b R α₁ α₂ ℓ₁ : ℝ}
    (ha : 0 < a) (hb : 0 ≤ b) (hR : 0 < R)
    (hα₁ : α₁ ∈ Set.Ioo (0 : ℝ) 1) (hα₂ : α₂ ∈ Set.Ioo (0 : ℝ) 1)
    (hℓ₁ : ℓ₁ ∈ Set.Ico (0 : ℝ) (min α₁ (1 - α₁)))
    (hC_ge : 1 ≤ a * (2 * henonPosX a b + R))
    (hdet : (a * (2 * henonPosX a b + R) * (1 - α₁) + b * (1 - α₂)) ^ 2 -
      (a * (2 * henonPosX a b + R) * ℓ₁) ^ 2 < 1) :
    (let b₀ := PiLp.basisFun 1 ℝ (Fin 2)
     let F : PiLp 1 (fun _ : Fin 2 ↦ ℝ) → PiLp 1 (fun _ : Fin 2 ↦ ℝ) := fun x ↦
       WithLp.toLp 1 ![x.ofLp 1 + 1 - a * (x.ofLp 0) ^ 2, b * x.ofLp 0]
     let x₀ : ℝ := henonPosX a b
     let xStar : PiLp 1 (fun _ : Fin 2 ↦ ℝ) := WithLp.toLp 1 ![x₀, b * x₀]
     let α : Fin 2 → ℝ := ![α₁, α₂]
     let ℓ : Fin 2 → ℝ := ![ℓ₁, 0]
     let C₂ : ℝ := a * (2 * x₀ + R)
     (∫ ω, Real.log (C₂ * |1 - stochControl α ℓ clampedNoise 1 ω 0| +
         b * |1 - stochControl α ℓ clampedNoise 1 ω 1|)
       ∂(rademacherNoiseSpace 2) < 0) ∧
     ∀ γ ∈ Set.Ioo (0 : ℝ) 1, ∃ (Ωγ : Set (Fin 2 × ℕ → ℝ)) (δ : ℝ),
       MeasurableSet Ωγ ∧ 1 - γ < (rademacherNoiseSpace 2).real Ωγ ∧ 0 < δ ∧ δ < R ∧
       ∀ (X₀ : PiLp 1 (fun _ : Fin 2 ↦ ℝ)), ‖X₀ - xStar‖ ≤ δ →
         ∀ (X : ℕ → (Fin 2 × ℕ → ℝ) → PiLp 1 (fun _ : Fin 2 ↦ ℝ)), (∀ ω, X 0 ω = X₀) →
         (∀ n ω, X (n + 1) ω =
           Matrix.toLin b₀ b₀ (Matrix.diagonal (stochControl α ℓ clampedNoise (n + 1) ω)) xStar +
           Matrix.toLin b₀ b₀ (1 - Matrix.diagonal (stochControl α ℓ clampedNoise (n + 1) ω))
             (F (X n ω))) →
         ∀ ω ∈ Ωγ, Filter.Tendsto (fun n ↦ X n ω) Filter.atTop (nhds xStar)) := by
  intro b₀ F x₀ xStar α ℓ C₂
  have hα : ∀ i : Fin 2, α i ∈ Set.Ioo (0 : ℝ) 1 := fun i ↦ by
    fin_cases i; exacts [hα₁, hα₂]
  have hℓ : ∀ i : Fin 2, ℓ i ∈ Set.Ico (0 : ℝ) (min (α i) (1 - α i)) := fun i ↦ by
    fin_cases i
    · exact hℓ₁
    · exact ⟨le_rfl, lt_min hα₂.1 (sub_pos.mpr hα₂.2)⟩
  let φ : (Fin 2 → ℝ) → ℝ := fun d ↦ C₂ * |1 - d 0| + b * |1 - d 1|
  let A : ℝ := C₂ * (1 - α₁) + b * (1 - α₂)
  let B : ℝ := C₂ * ℓ₁
  have hφ_eq (ω : Fin 2 × ℕ → ℝ) :
      φ (stochControl α ℓ clampedNoise 1 ω) = A - B * clampedNoise 0 1 ω := by
    have h0 := stochControl_mem_Ioo (hα 0) (hℓ 0) (abs_clampedNoise_le_one 0 1 ω)
    have h1 := stochControl_mem_Ioo (hα 1) (hℓ 1) (abs_clampedNoise_le_one 1 1 ω)
    change C₂ * |1 - stochControl α ℓ clampedNoise 1 ω 0| +
        b * |1 - stochControl α ℓ clampedNoise 1 ω 1| = _
    rw [abs_of_pos (sub_pos.mpr h0.2), abs_of_pos (sub_pos.mpr h1.2)]
    simp only [stochControl_apply, α, ℓ, Matrix.cons_val_zero, Matrix.cons_val_one, A, B]
    ring
  have hB : |B| < A := by
    have hmin := lt_min_iff.mp hℓ₁.2
    rw [abs_of_nonneg (mul_nonneg (by linarith) hℓ₁.1)]
    dsimp [A, B, C₂]
    nlinarith [hα₂.2]
  have hmean : ∫ ω, Real.log (φ (stochControl α ℓ clampedNoise 1 ω))
      ∂(rademacherNoiseSpace 2) < 0 := by
    have hfn : (fun ω ↦ Real.log (φ (stochControl α ℓ clampedNoise 1 ω))) =
        fun ω ↦ Real.log (A - B * clampedNoise 0 1 ω) := by ext ω; rw [hφ_eq ω]
    rw [hfn, integral_log_sub_mul_clampedNoise_rademacher_lt_zero_iff 0 1 hB]
    exact hdet
  have hφ_cont : Continuous φ := by fun_prop
  have hφ_nonneg : ∀ y, 0 ≤ φ y := fun y ↦ add_nonneg (mul_nonneg (by linarith) (abs_nonneg _))
    (mul_nonneg hb (abs_nonneg _))
  have hcontr : ∀ n ≥ 1, ∀ ω, ∀ x ∈ Metric.ball xStar R,
      ‖Matrix.toLin b₀ b₀ (1 - Matrix.diagonal (stochControl α ℓ clampedNoise n ω))
          (F x - xStar)‖ ≤ φ (stochControl α ℓ clampedNoise n ω) * ‖x - xStar‖ := by
    intro n _ ω x hx
    exact henon_l1_contr ha hb hC_ge (stochControl α ℓ clampedNoise n ω) x hx
  refine ⟨hmean, ?_⟩
  exact stochastic_vmtoc_local_stability b₀ F xStar hR α ℓ hα hℓ clampedNoise
    measurable_clampedNoise (iIndepFun_clampedNoise_rademacher 2)
    (identDistrib_clampedNoise_rademacher 2) abs_clampedNoise_le_one φ hφ_cont hφ_nonneg
    hcontr hmean

private lemma lozi_l1_rademacher_log_eq (α₁ α₂ ℓ₁ ℓ₂ : ℝ)
    (hα₁ : α₁ ∈ Set.Ioo (0 : ℝ) 1) (hα₂ : α₂ ∈ Set.Ioo (0 : ℝ) 1)
    (hℓ₁ : ℓ₁ ∈ Set.Ico (0 : ℝ) (min α₁ (1 - α₁)))
    (hℓ₂ : ℓ₂ ∈ Set.Ico (0 : ℝ) (min α₂ (1 - α₂))) :
    let α : Fin 2 → ℝ := ![α₁, α₂]
    let ℓ : Fin 2 → ℝ := ![ℓ₁, ℓ₂]
    let A : ℝ := (7 / 5 : ℝ) * (1 - α₁) + (3 / 10 : ℝ) * (1 - α₂)
    let B₁ : ℝ := (7 / 5 : ℝ) * ℓ₁
    let B₂ : ℝ := (3 / 10 : ℝ) * ℓ₂
    |B₁| + |B₂| < A ∧
      ∫ ω, Real.log ((7 / 5 : ℝ) * |1 - stochControl α ℓ clampedNoise 1 ω 0| +
          (3 / 10 : ℝ) * |1 - stochControl α ℓ clampedNoise 1 ω 1|)
        ∂(rademacherNoiseSpace 2) =
        (1 / 4 : ℝ) * (Real.log (A ^ 2 - (B₁ + B₂) ^ 2) + Real.log (A ^ 2 - (B₁ - B₂) ^ 2)) := by
  intro α ℓ A B₁ B₂
  have hmin₁ := lt_min_iff.mp hℓ₁.2
  have hmin₂ := lt_min_iff.mp hℓ₂.2
  have hB : |B₁| + |B₂| < A := by
    rw [abs_of_nonneg (mul_nonneg (by norm_num) hℓ₁.1),
      abs_of_nonneg (mul_nonneg (by norm_num) hℓ₂.1)]
    dsimp [A, B₁, B₂]
    nlinarith [hmin₁.2, hmin₂.2]
  have hfn :
      (fun ω ↦ Real.log ((7 / 5 : ℝ) * |1 - stochControl α ℓ clampedNoise 1 ω 0| +
          (3 / 10 : ℝ) * |1 - stochControl α ℓ clampedNoise 1 ω 1|)) =
      fun ω ↦ Real.log (A - B₁ * clampedNoise 0 1 ω - B₂ * clampedNoise 1 1 ω) := by
    ext ω
    have h0 := stochControl_mem_Ioo (α := α) (ℓ := ℓ) (χ := clampedNoise) (n := 1) (ω := ω)
      (i := 0) hα₁ hℓ₁ (abs_clampedNoise_le_one 0 1 ω)
    have h1 := stochControl_mem_Ioo (α := α) (ℓ := ℓ) (χ := clampedNoise) (n := 1) (ω := ω)
      (i := 1) hα₂ hℓ₂ (abs_clampedNoise_le_one 1 1 ω)
    rw [abs_of_pos (sub_pos.mpr h0.2), abs_of_pos (sub_pos.mpr h1.2)]
    simp only [stochControl_apply, α, ℓ, Matrix.cons_val_zero, Matrix.cons_val_one, A, B₁, B₂]
    ring_nf
  rw [hfn]
  exact ⟨hB, integral_log_sub_two_clampedNoise_rademacher (by decide) hB⟩

private lemma lozi_l1_rademacher_stab_aux (α₁ α₂ ℓ₁ ℓ₂ : ℝ) {R : ℝ} (hR : 0 < R)
    (hα₁ : α₁ ∈ Set.Ioo (0 : ℝ) 1) (hα₂ : α₂ ∈ Set.Ioo (0 : ℝ) 1)
    (hℓ₁ : ℓ₁ ∈ Set.Ico (0 : ℝ) (min α₁ (1 - α₁)))
    (hℓ₂ : ℓ₂ ∈ Set.Ico (0 : ℝ) (min α₂ (1 - α₂)))
    (hprod : (((7 / 5 : ℝ) * (1 - α₁) + (3 / 10 : ℝ) * (1 - α₂)) ^ 2 -
        ((7 / 5 : ℝ) * ℓ₁ + (3 / 10 : ℝ) * ℓ₂) ^ 2) *
      (((7 / 5 : ℝ) * (1 - α₁) + (3 / 10 : ℝ) * (1 - α₂)) ^ 2 -
        ((7 / 5 : ℝ) * ℓ₁ - (3 / 10 : ℝ) * ℓ₂) ^ 2) < 1) :
    (let b := PiLp.basisFun 1 ℝ (Fin 2)
     let F : PiLp 1 (fun _ : Fin 2 ↦ ℝ) → PiLp 1 (fun _ : Fin 2 ↦ ℝ) := fun x ↦
       WithLp.toLp 1 ![x.ofLp 1 + 1 - (7 / 5 : ℝ) * |x.ofLp 0|, (3 / 10 : ℝ) * x.ofLp 0]
     let xStar : PiLp 1 (fun _ : Fin 2 ↦ ℝ) := WithLp.toLp 1 ![(10 / 21 : ℝ), 1 / 7]
     let α : Fin 2 → ℝ := ![α₁, α₂]
     let ℓ : Fin 2 → ℝ := ![ℓ₁, ℓ₂]
     (∫ ω, Real.log ((7 / 5 : ℝ) * |1 - stochControl α ℓ clampedNoise 1 ω 0| +
         (3 / 10 : ℝ) * |1 - stochControl α ℓ clampedNoise 1 ω 1|)
       ∂(rademacherNoiseSpace 2) < 0) ∧
     ∀ γ ∈ Set.Ioo (0 : ℝ) 1, ∃ (Ωγ : Set (Fin 2 × ℕ → ℝ)) (δ : ℝ),
       MeasurableSet Ωγ ∧ 1 - γ < (rademacherNoiseSpace 2).real Ωγ ∧ 0 < δ ∧ δ < R ∧
       ∀ (X₀ : PiLp 1 (fun _ : Fin 2 ↦ ℝ)), ‖X₀ - xStar‖ ≤ δ →
         ∀ (X : ℕ → (Fin 2 × ℕ → ℝ) → PiLp 1 (fun _ : Fin 2 ↦ ℝ)), (∀ ω, X 0 ω = X₀) →
         (∀ n ω, X (n + 1) ω =
           Matrix.toLin b b (Matrix.diagonal (stochControl α ℓ clampedNoise (n + 1) ω)) xStar +
           Matrix.toLin b b (1 - Matrix.diagonal (stochControl α ℓ clampedNoise (n + 1) ω))
             (F (X n ω))) →
         ∀ ω ∈ Ωγ, Filter.Tendsto (fun n ↦ X n ω) Filter.atTop (nhds xStar)) := by
  intro b F xStar α ℓ
  have hα : ∀ i : Fin 2, α i ∈ Set.Ioo (0 : ℝ) 1 := fun i ↦ by fin_cases i; exacts [hα₁, hα₂]
  have hℓ : ∀ i : Fin 2, ℓ i ∈ Set.Ico (0 : ℝ) (min (α i) (1 - α i)) := fun i ↦ by
    fin_cases i; exacts [hℓ₁, hℓ₂]
  obtain ⟨hB, heq⟩ := lozi_l1_rademacher_log_eq α₁ α₂ ℓ₁ ℓ₂ hα₁ hα₂ hℓ₁ hℓ₂
  have hmean : ∫ ω, Real.log ((7 / 5 : ℝ) * |1 - stochControl α ℓ clampedNoise 1 ω 0| +
      (3 / 10 : ℝ) * |1 - stochControl α ℓ clampedNoise 1 ω 1|)
      ∂(rademacherNoiseSpace 2) < 0 := by
    rw [heq]
    have h1 : 0 < ((7 / 5 : ℝ) * (1 - α₁) + (3 / 10 : ℝ) * (1 - α₂)) ^ 2 -
        ((7 / 5 : ℝ) * ℓ₁ + (3 / 10 : ℝ) * ℓ₂) ^ 2 := by
      nlinarith [abs_lt.mp ((abs_add_le ((7 / 5 : ℝ) * ℓ₁) ((3 / 10 : ℝ) * ℓ₂)).trans_lt hB)]
    have h2 : 0 < ((7 / 5 : ℝ) * (1 - α₁) + (3 / 10 : ℝ) * (1 - α₂)) ^ 2 -
        ((7 / 5 : ℝ) * ℓ₁ - (3 / 10 : ℝ) * ℓ₂) ^ 2 := by
      nlinarith [abs_lt.mp
        ((abs_sub_le ((7 / 5 : ℝ) * ℓ₁) 0 ((3 / 10 : ℝ) * ℓ₂)).trans_lt (by simpa using hB))]
    rw [← Real.log_mul h1.ne' h2.ne']
    have hlog_neg : Real.log ((((7 / 5 : ℝ) * (1 - α₁) + (3 / 10 : ℝ) * (1 - α₂)) ^ 2 -
        ((7 / 5 : ℝ) * ℓ₁ + (3 / 10 : ℝ) * ℓ₂) ^ 2) *
        (((7 / 5 : ℝ) * (1 - α₁) + (3 / 10 : ℝ) * (1 - α₂)) ^ 2 -
          ((7 / 5 : ℝ) * ℓ₁ - (3 / 10 : ℝ) * ℓ₂) ^ 2)) < 0 :=
      (Real.log_neg_iff (mul_pos h1 h2)).mpr hprod
    linarith
  let φ : (Fin 2 → ℝ) → ℝ := fun d ↦ (7 / 5 : ℝ) * |1 - d 0| + (3 / 10 : ℝ) * |1 - d 1|
  refine ⟨hmean, stochastic_vmtoc_local_stability b F xStar hR α ℓ hα hℓ clampedNoise
    measurable_clampedNoise (iIndepFun_clampedNoise_rademacher 2)
    (identDistrib_clampedNoise_rademacher 2) abs_clampedNoise_le_one φ (by fun_prop)
    (fun y ↦ by positivity) (fun n _ ω x _ ↦ lozi_l1_contr _ x) hmean⟩

end Helpers

/-! ### 3. Stochastic Hénon Examples -/

section StochasticHenon

/-- General `ℓ_∞` row-domination criterion: when `αᵢ ∈ (0, 1)`, `ℓᵢ ∈ [0, min αᵢ (1 - αᵢ))`,
`|χ₀|, |χ₁| ≤ 1`, and `b * (1 - α₂ + ℓ₂) ≤ C₁ * (1 - α₁ - ℓ₁)` with `0 ≤ C₁, b`, we have
`1 - α₂ + ℓ₂ < 1` and `max (C₁ * |1 - d₀|) (b * |1 - d₁|) = C₁ * |1 - d₀|` for
`dᵢ = αᵢ + ℓᵢ χᵢ`. -/
theorem stochControl_linfty_max_eq {C₁ b α₁ α₂ ℓ₁ ℓ₂ χ₀ χ₁ : ℝ}
    (hC₁ : 0 ≤ C₁) (hb : 0 ≤ b)
    (hα₁ : α₁ ∈ Set.Ioo (0 : ℝ) 1) (hℓ₁ : ℓ₁ ∈ Set.Ico (0 : ℝ) (min α₁ (1 - α₁)))
    (hα₂ : α₂ ∈ Set.Ioo (0 : ℝ) 1) (hℓ₂ : ℓ₂ ∈ Set.Ico (0 : ℝ) (min α₂ (1 - α₂)))
    (hχ₀ : |χ₀| ≤ 1) (hχ₁ : |χ₁| ≤ 1)
    (hdom : b * (1 - α₂ + ℓ₂) ≤ C₁ * (1 - α₁ - ℓ₁)) :
    1 - α₂ + ℓ₂ < 1 ∧
      max (C₁ * |1 - (α₁ + ℓ₁ * χ₀)|) (b * |1 - (α₂ + ℓ₂ * χ₁)|) =
        C₁ * |1 - (α₁ + ℓ₁ * χ₀)| := by
  have hd₀ := stochControl_mem_Ioo (α := ![α₁, α₂]) (ℓ := ![ℓ₁, ℓ₂])
    (χ := fun i (_ : ℕ) (_ : Unit) ↦ ![χ₀, χ₁] i) (n := 0) (ω := ()) (i := 0) hα₁ hℓ₁ hχ₀
  have hd₁ := stochControl_mem_Ioo (α := ![α₁, α₂]) (ℓ := ![ℓ₁, ℓ₂])
    (χ := fun i (_ : ℕ) (_ : Unit) ↦ ![χ₀, χ₁] i) (n := 0) (ω := ()) (i := 1) hα₂ hℓ₂ hχ₁
  simp only [stochControl_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at hd₀ hd₁
  have hmin₂ := lt_min_iff.mp hℓ₂.2
  have hbd₀ := abs_le.mp hχ₀
  have hbd₁ := abs_le.mp hχ₁
  have h1d₀ : 1 - α₁ - ℓ₁ ≤ 1 - (α₁ + ℓ₁ * χ₀) := by nlinarith [hℓ₁.1]
  have h1d₁ : 1 - (α₂ + ℓ₂ * χ₁) ≤ 1 - α₂ + ℓ₂ := by nlinarith [hℓ₂.1]
  refine ⟨by linarith [hmin₂.1], max_eq_left ?_⟩
  rw [abs_of_pos (sub_pos.mpr hd₀.2), abs_of_pos (sub_pos.mpr hd₁.2)]
  calc b * (1 - (α₂ + ℓ₂ * χ₁))
      ≤ b * (1 - α₂ + ℓ₂) := mul_le_mul_of_nonneg_left h1d₁ hb
    _ ≤ C₁ * (1 - α₁ - ℓ₁) := hdom
    _ ≤ C₁ * (1 - (α₁ + ℓ₁ * χ₀)) := mul_le_mul_of_nonneg_left h1d₀ hC₁

/-- Stochastic `ℓ_∞` stabilization for the Hénon map under Rademacher noise: for `a = 7/5`,
`b = 3/10`, `α₁ = 44/100`, `ℓ₁ = 4279/10000`, `R = 71/1000000`, and any admissible `(α₂, ℓ₂)`,
row domination holds, `E[ln φ] < 0`, and `stochastic_vmtoc_local_stability` gives local
stabilization in probability. -/
theorem henon_stoch_linfty_rademacher_stability {α₂ ℓ₂ : ℝ}
    (hα₂ : α₂ ∈ Set.Ioo (0 : ℝ) 1) (hℓ₂ : ℓ₂ ∈ Set.Ico (0 : ℝ) (min α₂ (1 - α₂))) :
    (let b := Pi.basisFun ℝ (Fin 2)
     let F : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun x ↦ ![x 1 + 1 - (7 / 5 : ℝ) * (x 0) ^ 2,
       (3 / 10 : ℝ) * x 0]
     let x₀ : ℝ := (3 / 10 - 1 + Real.sqrt (4 * (7 / 5) + (3 / 10 - 1) ^ 2)) / (2 * (7 / 5))
     let xStar : Fin 2 → ℝ := ![x₀, (3 / 10 : ℝ) * x₀]
     let α : Fin 2 → ℝ := ![44 / 100, α₂]
     let ℓ : Fin 2 → ℝ := ![4279 / 10000, ℓ₂]
     let R : ℝ := 71 / 1000000
     let C₁ : ℝ := (7 / 5 : ℝ) * (2 * x₀ + R) + 1
     ((3 / 10 : ℝ) * (1 - α₂ + ℓ₂) ≤ C₁ * (1 - 44 / 100 - 4279 / 10000)) ∧
       (∫ ω, Real.log (max (C₁ * |1 - stochControl α ℓ clampedNoise 1 ω 0|)
           ((3 / 10 : ℝ) * |1 - stochControl α ℓ clampedNoise 1 ω 1|))
         ∂(rademacherNoiseSpace 2) < 0) ∧
       ∀ γ ∈ Set.Ioo (0 : ℝ) 1, ∃ (Ωγ : Set (Fin 2 × ℕ → ℝ)) (δ : ℝ),
         MeasurableSet Ωγ ∧ 1 - γ < (rademacherNoiseSpace 2).real Ωγ ∧ 0 < δ ∧ δ < R ∧
         ∀ (X₀ : Fin 2 → ℝ), ‖X₀ - xStar‖ ≤ δ →
           ∀ (X : ℕ → (Fin 2 × ℕ → ℝ) → (Fin 2 → ℝ)), (∀ ω, X 0 ω = X₀) →
           (∀ n ω, X (n + 1) ω =
             Matrix.toLin b b (Matrix.diagonal (stochControl α ℓ clampedNoise (n + 1) ω)) xStar +
             Matrix.toLin b b (1 - Matrix.diagonal (stochControl α ℓ clampedNoise (n + 1) ω))
               (F (X n ω))) →
           ∀ ω ∈ Ωγ, Filter.Tendsto (fun n ↦ X n ω) Filter.atTop (nhds xStar)) := by
  intro b F x₀ xStar α ℓ R C₁
  have hx₀_609 : x₀ = (Real.sqrt 609 - 7) / 28 := henon_pos_xStar_eq_609
  have hs := sqrt_609_bounds
  have hC₁_lo : (27 / 10 : ℝ) < C₁ := by dsimp [C₁]; rw [hx₀_609]; linarith [hs.1]
  have hC₁_hi : C₁ < (2768 / 1000 : ℝ) := by dsimp [C₁]; rw [hx₀_609]; linarith [hs.2]
  have hα : ∀ i : Fin 2, α i ∈ Set.Ioo (0 : ℝ) 1 := fun i ↦ by
    fin_cases i
    · simp only [α]; constructor <;> norm_num
    · exact hα₂
  have hℓ : ∀ i : Fin 2, ℓ i ∈ Set.Ico (0 : ℝ) (min (α i) (1 - α i)) := fun i ↦ by
    fin_cases i
    · simp only [α, ℓ]; constructor <;> norm_num
    · exact hℓ₂
  have hmin₂ := lt_min_iff.mp hℓ₂.2
  have hdom : (3 / 10 : ℝ) * (1 - α₂ + ℓ₂) ≤ C₁ * (1 - 44 / 100 - 4279 / 10000) := by
    have h1 : (3 / 10 : ℝ) * (1 - α₂ + ℓ₂) < 3 / 10 := by nlinarith [hmin₂.1]
    nlinarith
  let φ : (Fin 2 → ℝ) → ℝ := fun d ↦ max (C₁ * |1 - d 0|) ((3 / 10 : ℝ) * |1 - d 1|)
  have hφ_eq (ω : Fin 2 × ℕ → ℝ) :
      φ (stochControl α ℓ clampedNoise 1 ω) =
        C₁ * (1 - 44 / 100) - C₁ * (4279 / 10000) * clampedNoise 0 1 ω := by
    have hmax := stochControl_linfty_max_eq (by linarith : 0 ≤ C₁) (by norm_num)
      (hα 0) (hℓ 0) hα₂ hℓ₂ (abs_clampedNoise_le_one 0 1 ω)
      (abs_clampedNoise_le_one 1 1 ω) hdom
    have hlt : (44 / 100 : ℝ) + (4279 / 10000) * clampedNoise 0 1 ω < 1 := by
      have h1 := (abs_le.mp (abs_clampedNoise_le_one 0 1 ω)).2
      nlinarith
    change max (C₁ * |1 - stochControl α ℓ clampedNoise 1 ω 0|)
        ((3 / 10 : ℝ) * |1 - stochControl α ℓ clampedNoise 1 ω 1|) = _
    simp only [stochControl_apply, α, ℓ, Matrix.cons_val_zero, Matrix.cons_val_one] at hmax ⊢
    rw [hmax.2, abs_of_pos (sub_pos.mpr hlt)]
    ring
  have hmean : ∫ ω, Real.log (φ (stochControl α ℓ clampedNoise 1 ω))
      ∂(rademacherNoiseSpace 2) < 0 := by
    have hfn : (fun ω ↦ Real.log (φ (stochControl α ℓ clampedNoise 1 ω))) =
        fun ω ↦ Real.log (C₁ * (1 - 44 / 100) - C₁ * (4279 / 10000) * clampedNoise 0 1 ω) := by
      ext ω; rw [hφ_eq ω]
    have hB : |C₁ * (4279 / 10000)| < C₁ * (1 - 44 / 100) := by
      rw [abs_of_pos (by linarith)]; nlinarith
    rw [hfn, integral_log_sub_mul_clampedNoise_rademacher_lt_zero_iff 0 1 hB]
    have hsq_pos : (1 - 44 / 100 : ℝ) ^ 2 - (4279 / 10000) ^ 2 > 0 := by norm_num
    nlinarith
  refine ⟨hdom, hmean, stochastic_vmtoc_local_stability b F xStar (by norm_num) α ℓ hα hℓ
    clampedNoise measurable_clampedNoise (iIndepFun_clampedNoise_rademacher 2)
    (identDistrib_clampedNoise_rademacher 2) abs_clampedNoise_le_one φ (by fun_prop)
    (fun y ↦ le_max_of_le_right (by positivity))
    (fun n _ ω x hx ↦ henon_linfty_contr (by norm_num) (by norm_num) _ x hx)
    hmean⟩

/-- Stochastic `ℓ_1` stabilization for the Hénon map under single-coordinate Rademacher noise:
for `a = 7/5`, `b = 3/10`, `α = (4/10, 8/10)`, `ℓ = (2862/10000, 0)`, and `R = 1/100000` on
`PiLp 1 (fun _ : Fin 2 ↦ ℝ)`, `E[ln φ] < 0` and `stochastic_vmtoc_local_stability` holds. -/
theorem henon_stoch_l1_rademacher_stability :
    (let b := PiLp.basisFun 1 ℝ (Fin 2)
     let F : PiLp 1 (fun _ : Fin 2 ↦ ℝ) → PiLp 1 (fun _ : Fin 2 ↦ ℝ) := fun x ↦
       WithLp.toLp 1 ![x.ofLp 1 + 1 - (7 / 5 : ℝ) * (x.ofLp 0) ^ 2, (3 / 10 : ℝ) * x.ofLp 0]
     let x₀ : ℝ := (3 / 10 - 1 + Real.sqrt (4 * (7 / 5) + (3 / 10 - 1) ^ 2)) / (2 * (7 / 5))
     let xStar : PiLp 1 (fun _ : Fin 2 ↦ ℝ) := WithLp.toLp 1 ![x₀, (3 / 10 : ℝ) * x₀]
     let α : Fin 2 → ℝ := ![4 / 10, 8 / 10]
     let ℓ : Fin 2 → ℝ := ![2862 / 10000, 0]
     let R : ℝ := 1 / 100000
     let C₂ : ℝ := (7 / 5 : ℝ) * (2 * x₀ + R)
     (∫ ω, Real.log (C₂ * |1 - stochControl α ℓ clampedNoise 1 ω 0| +
         (3 / 10 : ℝ) * |1 - stochControl α ℓ clampedNoise 1 ω 1|)
       ∂(rademacherNoiseSpace 2) < 0) ∧
     ∀ γ ∈ Set.Ioo (0 : ℝ) 1, ∃ (Ωγ : Set (Fin 2 × ℕ → ℝ)) (δ : ℝ),
       MeasurableSet Ωγ ∧ 1 - γ < (rademacherNoiseSpace 2).real Ωγ ∧ 0 < δ ∧ δ < R ∧
       ∀ (X₀ : PiLp 1 (fun _ : Fin 2 ↦ ℝ)), ‖X₀ - xStar‖ ≤ δ →
         ∀ (X : ℕ → (Fin 2 × ℕ → ℝ) → PiLp 1 (fun _ : Fin 2 ↦ ℝ)), (∀ ω, X 0 ω = X₀) →
         (∀ n ω, X (n + 1) ω =
           Matrix.toLin b b (Matrix.diagonal (stochControl α ℓ clampedNoise (n + 1) ω)) xStar +
           Matrix.toLin b b (1 - Matrix.diagonal (stochControl α ℓ clampedNoise (n + 1) ω))
             (F (X n ω))) →
         ∀ ω ∈ Ωγ, Filter.Tendsto (fun n ↦ X n ω) Filter.atTop (nhds xStar)) := by
  have hs := sqrt_609_bounds
  have hx₀ : henonPosX (7 / 5) (3 / 10) = (Real.sqrt 609 - 7) / 28 := henon_pos_xStar_eq_609
  have hC₂_lo : (176 / 100 : ℝ) < (7 / 5 : ℝ) * (2 * henonPosX (7 / 5) (3 / 10) + 1 / 100000) := by
    rw [hx₀]; linarith [hs.1]
  have hC₂_hi : (7 / 5 : ℝ) * (2 * henonPosX (7 / 5) (3 / 10) + 1 / 100000) <
      (1767807 / 1000000 : ℝ) := by
    rw [hx₀]; linarith [hs.2]
  have hdet : ((7 / 5 : ℝ) * (2 * henonPosX (7 / 5) (3 / 10) + 1 / 100000) * (1 - 4 / 10) +
        (3 / 10) * (1 - 8 / 10)) ^ 2 -
      ((7 / 5 : ℝ) * (2 * henonPosX (7 / 5) (3 / 10) + 1 / 100000) * (2862 / 10000)) ^ 2 < 1 := by
    set C₂ := (7 / 5 : ℝ) * (2 * henonPosX (7 / 5) (3 / 10) + 1 / 100000)
    rw [show (C₂ * (1 - 4 / 10) + 3 / 10 * (1 - 8 / 10)) ^ 2 - (C₂ * (2862 / 10000)) ^ 2 =
        ((6 / 10 : ℝ) ^ 2 - (2862 / 10000) ^ 2) * C₂ ^ 2 + (72 / 1000 : ℝ) * C₂ +
          (36 / 10000 : ℝ) by ring]
    have hsq_pos : (6 / 10 : ℝ) ^ 2 - (2862 / 10000) ^ 2 > 0 := by norm_num
    nlinarith
  exact henon_l1_rademacher_stab_aux (by norm_num) (by norm_num) (by norm_num)
    (by constructor <;> norm_num) (by constructor <;> norm_num)
    (by constructor <;> norm_num) (by linarith) hdet

/-- Stochastic `ℓ_1` stabilization for the Hénon map under uniform `[-1, 1]` noise: for `a = 7/5`,
`b = 3/10`, `α = (44/100, 9/10)`, `ℓ = (2862/10000, 0)`, and `R = 1/10000` under
`uniformNoiseSpace 2` on `PiLp 1 (fun _ : Fin 2 ↦ ℝ)`, `E[ln φ] < 0` and
`stochastic_vmtoc_local_stability` holds. -/
theorem henon_stoch_l1_uniform_stability :
    (let b := PiLp.basisFun 1 ℝ (Fin 2)
     let F : PiLp 1 (fun _ : Fin 2 ↦ ℝ) → PiLp 1 (fun _ : Fin 2 ↦ ℝ) := fun x ↦
       WithLp.toLp 1 ![x.ofLp 1 + 1 - (7 / 5 : ℝ) * (x.ofLp 0) ^ 2, (3 / 10 : ℝ) * x.ofLp 0]
     let x₀ : ℝ := (3 / 10 - 1 + Real.sqrt (4 * (7 / 5) + (3 / 10 - 1) ^ 2)) / (2 * (7 / 5))
     let xStar : PiLp 1 (fun _ : Fin 2 ↦ ℝ) := WithLp.toLp 1 ![x₀, (3 / 10 : ℝ) * x₀]
     let α : Fin 2 → ℝ := ![44 / 100, 9 / 10]
     let ℓ : Fin 2 → ℝ := ![2862 / 10000, 0]
     let R : ℝ := 1 / 10000
     let C₂ : ℝ := (7 / 5 : ℝ) * (2 * x₀ + R)
     (∫ ω, Real.log (C₂ * |1 - stochControl α ℓ clampedNoise 1 ω 0| +
         (3 / 10 : ℝ) * |1 - stochControl α ℓ clampedNoise 1 ω 1|)
       ∂(uniformNoiseSpace 2) < 0) ∧
     ∀ γ ∈ Set.Ioo (0 : ℝ) 1, ∃ (Ωγ : Set (Fin 2 × ℕ → ℝ)) (δ : ℝ),
       MeasurableSet Ωγ ∧ 1 - γ < (uniformNoiseSpace 2).real Ωγ ∧ 0 < δ ∧ δ < R ∧
       ∀ (X₀ : PiLp 1 (fun _ : Fin 2 ↦ ℝ)), ‖X₀ - xStar‖ ≤ δ →
         ∀ (X : ℕ → (Fin 2 × ℕ → ℝ) → PiLp 1 (fun _ : Fin 2 ↦ ℝ)), (∀ ω, X 0 ω = X₀) →
         (∀ n ω, X (n + 1) ω =
           Matrix.toLin b b (Matrix.diagonal (stochControl α ℓ clampedNoise (n + 1) ω)) xStar +
           Matrix.toLin b b (1 - Matrix.diagonal (stochControl α ℓ clampedNoise (n + 1) ω))
             (F (X n ω))) →
         ∀ ω ∈ Ωγ, Filter.Tendsto (fun n ↦ X n ω) Filter.atTop (nhds xStar)) := by
  intro b F x₀ xStar α ℓ R C₂
  have hx₀_609 : x₀ = (Real.sqrt 609 - 7) / 28 := henon_pos_xStar_eq_609
  have hs := sqrt_609_bounds
  have hC₂_lo : (17678 / 10000 : ℝ) < C₂ := by dsimp [C₂]; rw [hx₀_609]; linarith [hs.1]
  have hC₂_hi : C₂ < (176794 / 100000 : ℝ) := by dsimp [C₂]; rw [hx₀_609]; linarith [hs.2]
  have hα : ∀ i : Fin 2, α i ∈ Set.Ioo (0 : ℝ) 1 := fun i ↦ by
    fin_cases i <;> constructor <;> norm_num [α]
  have hℓ : ∀ i : Fin 2, ℓ i ∈ Set.Ico (0 : ℝ) (min (α i) (1 - α i)) := fun i ↦ by
    fin_cases i <;> constructor <;> norm_num [α, ℓ]
  let φ : (Fin 2 → ℝ) → ℝ := fun d ↦ C₂ * |1 - d 0| + (3 / 10 : ℝ) * |1 - d 1|
  let A : ℝ := C₂ * (1 - 44 / 100) + (3 / 10 : ℝ) * (1 - 9 / 10)
  let B : ℝ := C₂ * (2862 / 10000)
  have hφ_eq (ω : Fin 2 × ℕ → ℝ) :
      φ (stochControl α ℓ clampedNoise 1 ω) = A - B * clampedNoise 0 1 ω := by
    have h0 := stochControl_mem_Ioo (hα 0) (hℓ 0) (abs_clampedNoise_le_one 0 1 ω)
    have h1 := stochControl_mem_Ioo (hα 1) (hℓ 1) (abs_clampedNoise_le_one 1 1 ω)
    change C₂ * |1 - stochControl α ℓ clampedNoise 1 ω 0| +
        (3 / 10 : ℝ) * |1 - stochControl α ℓ clampedNoise 1 ω 1| = _
    rw [abs_of_pos (sub_pos.mpr h0.2), abs_of_pos (sub_pos.mpr h1.2)]
    simp only [stochControl_apply, α, ℓ, Matrix.cons_val_zero, Matrix.cons_val_one, A, B]
    ring
  have hB_pos : 0 < B := by dsimp [B]; positivity
  have hBA : B < A := by dsimp [A, B]; nlinarith
  have hmean : ∫ ω, Real.log (φ (stochControl α ℓ clampedNoise 1 ω))
      ∂(uniformNoiseSpace 2) < 0 := by
    have hfn : (fun ω ↦ Real.log (φ (stochControl α ℓ clampedNoise 1 ω))) =
        fun ω ↦ Real.log (A - B * clampedNoise 0 1 ω) := by ext ω; rw [hφ_eq ω]
    rw [hfn, integral_log_sub_mul_clampedNoise_uniform 0 1 hB_pos hBA]
    have hA_lo : (1019968 / 1000000 : ℝ) < A := by dsimp [A]; linarith
    have hA_hi : A < (1020047 / 1000000 : ℝ) := by dsimp [A]; linarith
    have hB_lo : (505944 / 1000000 : ℝ) < B := by dsimp [B]; linarith
    have hB_hi : B < (505985 / 1000000 : ℝ) := by dsimp [B]; linarith
    have hApB_hi : A + B < 1526032 / 1000000 := by linarith
    have hAmB_hi : A - B < 514103 / 1000000 := by linarith
    have hlog_hi : Real.log (A + B) < 43 / 100 := by
      apply log_lt_of_lt_sum_exp (by linarith) (by norm_num) (n := 5)
      calc A + B < 1526032 / 1000000 := hApB_hi
        _ < ∑ i ∈ Finset.range 5, (43 / 100 : ℝ) ^ i / (i.factorial : ℝ) := by
          norm_num [Finset.sum_range_succ, Nat.factorial]
    have hlog_lo : -(67 / 100 : ℝ) < Real.log (A - B) := by
      apply neg_lt_log_of_inv_lt_sum_exp (by linarith) (by norm_num) (n := 6)
      have hsum_val : (195409 / 100000 : ℝ) <
          ∑ i ∈ Finset.range 6, (67 / 100 : ℝ) ^ i / (i.factorial : ℝ) := by
        norm_num [Finset.sum_range_succ, Nat.factorial]
      nlinarith
    have hlog_ApB_pos : 0 < Real.log (A + B) := Real.log_pos (by linarith)
    have hlog_AmB_neg : Real.log (A - B) < 0 := Real.log_neg (by linarith) (by linarith)
    have ht1 : (A + B) * Real.log (A + B) ≤ (1526032 / 1000000 : ℝ) * (43 / 100) :=
      mul_le_mul hApB_hi.le hlog_hi.le hlog_ApB_pos.le (by norm_num)
    have ht2 : -(A - B) * Real.log (A - B) ≤ (514103 / 1000000 : ℝ) * (67 / 100) := by
      have := mul_le_mul hAmB_hi.le (by linarith : -Real.log (A - B) ≤ 67 / 100)
        (by linarith) (by norm_num)
      linarith
    rw [sub_lt_zero, div_lt_one (by positivity)]
    linarith
  have hC₂_ge : 1 ≤ (7 / 5 : ℝ) * (2 * henonPosX (7 / 5) (3 / 10) + R) := by
    change 1 ≤ C₂; linarith
  refine ⟨hmean, stochastic_vmtoc_local_stability b F xStar (by norm_num) α ℓ hα hℓ clampedNoise
    measurable_clampedNoise (iIndepFun_clampedNoise_uniform 2)
    (identDistrib_clampedNoise_uniform 2) abs_clampedNoise_le_one φ (by fun_prop)
    (fun y ↦ add_nonneg (mul_nonneg (by linarith) (abs_nonneg _)) (by positivity))
    (fun n _ ω x hx ↦ henon_l1_contr (by norm_num) (by norm_num) hC₂_ge _ x hx)
    hmean⟩

/-- Stochastic `ℓ_1` stabilization for the Hénon map at `a = 2, b = 1/2` under Rademacher noise:
for `α = (45/100, 8/10)`, `ℓ = (416/1000, 0)`, and `R = 1/10000` on `PiLp 1 (fun _ : Fin 2 ↦ ℝ)`,
`E[ln φ] < 0` and `stochastic_vmtoc_local_stability` holds. -/
theorem henon_two_oneHalf_stoch_l1_rademacher_stability :
    (let b := PiLp.basisFun 1 ℝ (Fin 2)
     let F : PiLp 1 (fun _ : Fin 2 ↦ ℝ) → PiLp 1 (fun _ : Fin 2 ↦ ℝ) := fun x ↦
       WithLp.toLp 1 ![x.ofLp 1 + 1 - (2 : ℝ) * (x.ofLp 0) ^ 2, (1 / 2 : ℝ) * x.ofLp 0]
     let x₀ : ℝ := (1 / 2 - 1 + Real.sqrt (4 * 2 + (1 / 2 - 1) ^ 2)) / (2 * 2)
     let xStar : PiLp 1 (fun _ : Fin 2 ↦ ℝ) := WithLp.toLp 1 ![x₀, (1 / 2 : ℝ) * x₀]
     let α : Fin 2 → ℝ := ![45 / 100, 8 / 10]
     let ℓ : Fin 2 → ℝ := ![416 / 1000, 0]
     let R : ℝ := 1 / 10000
     let C₂ : ℝ := (2 : ℝ) * (2 * x₀ + R)
     (∫ ω, Real.log (C₂ * |1 - stochControl α ℓ clampedNoise 1 ω 0| +
         (1 / 2 : ℝ) * |1 - stochControl α ℓ clampedNoise 1 ω 1|)
       ∂(rademacherNoiseSpace 2) < 0) ∧
     ∀ γ ∈ Set.Ioo (0 : ℝ) 1, ∃ (Ωγ : Set (Fin 2 × ℕ → ℝ)) (δ : ℝ),
       MeasurableSet Ωγ ∧ 1 - γ < (rademacherNoiseSpace 2).real Ωγ ∧ 0 < δ ∧ δ < R ∧
       ∀ (X₀ : PiLp 1 (fun _ : Fin 2 ↦ ℝ)), ‖X₀ - xStar‖ ≤ δ →
         ∀ (X : ℕ → (Fin 2 × ℕ → ℝ) → PiLp 1 (fun _ : Fin 2 ↦ ℝ)), (∀ ω, X 0 ω = X₀) →
         (∀ n ω, X (n + 1) ω =
           Matrix.toLin b b (Matrix.diagonal (stochControl α ℓ clampedNoise (n + 1) ω)) xStar +
           Matrix.toLin b b (1 - Matrix.diagonal (stochControl α ℓ clampedNoise (n + 1) ω))
             (F (X n ω))) →
         ∀ ω ∈ Ωγ, Filter.Tendsto (fun n ↦ X n ω) Filter.atTop (nhds xStar)) := by
  have hs := sqrt_33_bounds
  have hx₀ : henonPosX 2 (1 / 2) = (Real.sqrt 33 - 1) / 8 := henon_pos_xStar_eq_33
  have hC₂_lo : (237 / 100 : ℝ) < (2 : ℝ) * (2 * henonPosX 2 (1 / 2) + 1 / 10000) := by
    rw [hx₀]; linarith [hs.1]
  have hC₂_hi : (2 : ℝ) * (2 * henonPosX 2 (1 / 2) + 1 / 10000) < (23725 / 10000 : ℝ) := by
    rw [hx₀]; linarith [hs.2]
  have hdet : ((2 : ℝ) * (2 * henonPosX 2 (1 / 2) + 1 / 10000) * (1 - 45 / 100) +
        (1 / 2) * (1 - 8 / 10)) ^ 2 -
      ((2 : ℝ) * (2 * henonPosX 2 (1 / 2) + 1 / 10000) * (416 / 1000)) ^ 2 < 1 := by
    set C₂ := (2 : ℝ) * (2 * henonPosX 2 (1 / 2) + 1 / 10000)
    rw [show (C₂ * (1 - 45 / 100) + 1 / 2 * (1 - 8 / 10)) ^ 2 - (C₂ * (416 / 1000)) ^ 2 =
        ((55 / 100 : ℝ) ^ 2 - (416 / 1000) ^ 2) * C₂ ^ 2 + (11 / 100 : ℝ) * C₂ +
          (1 / 100 : ℝ) by ring]
    have hsq_pos : (55 / 100 : ℝ) ^ 2 - (416 / 1000) ^ 2 > 0 := by norm_num
    nlinarith
  exact henon_l1_rademacher_stab_aux (by norm_num) (by norm_num) (by norm_num)
    (by constructor <;> norm_num) (by constructor <;> norm_num)
    (by constructor <;> norm_num) (by linarith) hdet

/-- Deterministic Schur–Cohn eigenvalue threshold for the Hénon map at `a = 2, b = 1/2`: all
eigenvalues of `ctrlMatrix (-4 x₀ (1 - α₁)) (1 - α₁) ((1 - α₂) / 2)` lie in the open unit disk
iff `1 - 1 / (4 x₀ + (1 - α₂) / 2) < α₁`. At `α₂ = 0` this threshold lies in
`(6518/10000, 6519/10000)`, while at `α₂ = 4/5` it lies in `(5955/10000, 5956/10000)`. -/
theorem henon_two_oneHalf_det_eigenvalue_threshold :
    (let x₀ : ℝ := (1 / 2 - 1 + Real.sqrt (4 * 2 + (1 / 2 - 1) ^ 2)) / (2 * 2)
     (∀ α₁ ∈ Set.Ioo (0 : ℝ) 1, ∀ α₂ ∈ Set.Icc (0 : ℝ) 1,
       let M := ctrlMatrix (-4 * x₀ * (1 - α₁)) (1 - α₁) ((1 - α₂) * (1 / 2))
       (∀ μ : ℂ, Polynomial.aeval μ (M.map (algebraMap ℝ ℂ)).charpoly = 0 → ‖μ‖ < 1) ↔
         1 - 1 / (4 * x₀ + (1 - α₂) * (1 / 2)) < α₁) ∧
     (6518 / 10000 < 1 - 1 / (4 * x₀ + (1 - 0) * (1 / 2)) ∧
       1 - 1 / (4 * x₀ + (1 - 0) * (1 / 2)) < 6519 / 10000) ∧
     (5955 / 10000 < 1 - 1 / (4 * x₀ + (1 - 4 / 5) * (1 / 2)) ∧
       1 - 1 / (4 * x₀ + (1 - 4 / 5) * (1 / 2)) < 5956 / 10000)) := by
  intro x₀
  have hx₀_33 : x₀ = (Real.sqrt 33 - 1) / 8 := henon_pos_xStar_eq_33
  have hs := sqrt_33_bounds
  have hx₀_lo : (593 / 1000 : ℝ) < x₀ := by rw [hx₀_33]; linarith [hs.1]
  refine ⟨fun α₁ hα₁ α₂ hα₂ ↦ ?_, ?_, ?_⟩
  · dsimp only
    rw [abs_eigenvalue_lt_one_iff_trace_det]
    simp only [ctrlMatrix_trace, ctrlMatrix_det]
    have htr_neg : -4 * x₀ * (1 - α₁) ≤ 0 := by nlinarith [hα₁.2]
    have hdet_nonpos : -(1 - α₁) * ((1 - α₂) * (1 / 2)) ≤ 0 := by nlinarith [hα₁.2, hα₂.2]
    have hdenom_pos : 0 < 4 * x₀ + (1 - α₂) * (1 / 2) := by linarith [hα₂.2]
    rw [abs_of_nonpos htr_neg]
    constructor
    · rintro ⟨htr, _⟩
      have hdiv : 1 - α₁ < 1 / (4 * x₀ + (1 - α₂) * (1 / 2)) :=
        (lt_div_iff₀ hdenom_pos).mpr (by linarith)
      linarith
    · intro hlt
      have hmul : (1 - α₁) * (4 * x₀ + (1 - α₂) * (1 / 2)) < 1 :=
        (lt_div_iff₀ hdenom_pos).mp (by linarith)
      exact ⟨by linarith, by linarith⟩
  · have h4x : 4 * x₀ + (1 - (0 : ℝ)) * (1 / 2) = Real.sqrt 33 / 2 := by rw [hx₀_33]; ring
    rw [h4x]
    constructor
    · have hinv : 1 / (Real.sqrt 33 / 2) < 1 - 6518 / 10000 := by
        rw [div_lt_iff₀ (by linarith [hs.1])]; nlinarith [hs.1]
      linarith
    · have hinv : 1 - 6519 / 10000 < 1 / (Real.sqrt 33 / 2) := by
        rw [lt_div_iff₀ (by linarith [hs.1])]; nlinarith [hs.2]
      linarith
  · have h4x : 4 * x₀ + (1 - (4 / 5 : ℝ)) * (1 / 2) = (5 * Real.sqrt 33 - 4) / 10 := by
      rw [hx₀_33]; ring
    rw [h4x]
    constructor
    · have hinv : 1 / ((5 * Real.sqrt 33 - 4) / 10) < 1 - 5955 / 10000 := by
        rw [div_lt_iff₀ (by linarith [hs.1])]; nlinarith [hs.1]
      linarith
    · have hinv : 1 - 5956 / 10000 < 1 / ((5 * Real.sqrt 33 - 4) / 10) := by
        rw [lt_div_iff₀ (by linarith [hs.1])]; nlinarith [hs.2]
      linarith

end StochasticHenon

/-! ### 4. Stochastic Lozi Examples, Counterexamples, and Repairs -/

section StochasticLozi

/-- Row domination for the Lozi map at `a = 7/5, b = 3/10` in the `ℓ_∞` norm: under
`αᵢ ∈ (0, 1)`, `ℓᵢ ∈ [0, min αᵢ (1 - αᵢ))`, `|χ₀|, |χ₁| ≤ 1`, and
`1 - α₂ + ℓ₂ ≤ 8 * (1 - α₁ - ℓ₁)`, the `ℓ_∞` contraction bound simplifies everywhere to
`(12 / 5) * (1 - (α₁ + ℓ₁ * χ₀))`. -/
theorem lozi_stoch_linfty_domination {α₁ α₂ ℓ₁ ℓ₂ χ₀ χ₁ : ℝ}
    (hα₁ : α₁ ∈ Set.Ioo (0 : ℝ) 1) (hℓ₁ : ℓ₁ ∈ Set.Ico (0 : ℝ) (min α₁ (1 - α₁)))
    (hα₂ : α₂ ∈ Set.Ioo (0 : ℝ) 1) (hℓ₂ : ℓ₂ ∈ Set.Ico (0 : ℝ) (min α₂ (1 - α₂)))
    (hχ₀ : |χ₀| ≤ 1) (hχ₁ : |χ₁| ≤ 1)
    (hdom : 1 - α₂ + ℓ₂ ≤ 8 * (1 - α₁ - ℓ₁)) :
    max ((12 / 5 : ℝ) * |1 - (α₁ + ℓ₁ * χ₀)|) ((3 / 10 : ℝ) * |1 - (α₂ + ℓ₂ * χ₁)|) =
      (12 / 5 : ℝ) * (1 - (α₁ + ℓ₁ * χ₀)) := by
  have hmax := stochControl_linfty_max_eq (C₁ := 12 / 5) (b := 3 / 10) (by norm_num) (by norm_num)
    hα₁ hℓ₁ hα₂ hℓ₂ hχ₀ hχ₁ (by linarith)
  have hlt : α₁ + ℓ₁ * χ₀ < 1 := by
    have hmin := lt_min_iff.mp hℓ₁.2
    nlinarith [hℓ₁.1, (abs_le.mp hχ₀).2]
  rw [hmax.2, abs_of_pos (sub_pos.mpr hlt)]

/-- Positive log-expectation for Lozi `ℓ_∞` Rademacher control at `α₁ = 414/1000` and
`ℓ₁ = 17/100`: `(12/5)^2 * ((586/1000)^2 - (17/100)^2) > 1`, so
`E[ln ((12/5) * (1 - d₀))] > 0`. -/
theorem lozi_stoch_linfty_paper_params_counterexample (α₂ ℓ₂ : ℝ) :
    (let α : Fin 2 → ℝ := ![414 / 1000, α₂]
     let ℓ : Fin 2 → ℝ := ![17 / 100, ℓ₂]
     (1 : ℝ) < (12 / 5 : ℝ) ^ 2 * ((586 / 1000 : ℝ) ^ 2 - (17 / 100 : ℝ) ^ 2) ∧
       0 < ∫ ω, Real.log ((12 / 5 : ℝ) * (1 - stochControl α ℓ clampedNoise 1 ω 0))
         ∂(rademacherNoiseSpace 2)) := by
  intro α ℓ
  refine ⟨by norm_num, ?_⟩
  let A : ℝ := (12 / 5 : ℝ) * (1 - 414 / 1000)
  let B : ℝ := (12 / 5 : ℝ) * (17 / 100)
  have hfn : (fun ω ↦ Real.log ((12 / 5 : ℝ) * (1 - stochControl α ℓ clampedNoise 1 ω 0))) =
      fun ω ↦ Real.log (A - B * clampedNoise 0 1 ω) := by
    ext ω; simp only [stochControl_apply, α, ℓ, Matrix.cons_val_zero, A, B]; ring_nf
  have hB : |B| < A := by rw [abs_of_pos (by dsimp [B]; norm_num)]; dsimp [A, B]; norm_num
  rw [hfn, integral_log_sub_mul_clampedNoise_rademacher_pos_iff 0 1 hB]
  dsimp [A, B]; norm_num

/-- Repaired stochastic `ℓ_∞` stabilization for the Lozi map: `α₁ = 414/1000` and `ℓ₁ = 413/1000`
satisfy amplitude admissibility, row domination, and `E[ln ν] < 0` for every admissible `(α₂, ℓ₂)`
and every radius `R > 0`, yielding local stochastic stabilization in probability. -/
theorem lozi_stoch_linfty_repaired_stability {R α₂ ℓ₂ : ℝ} (hR : 0 < R)
    (hα₂ : α₂ ∈ Set.Ioo (0 : ℝ) 1) (hℓ₂ : ℓ₂ ∈ Set.Ico (0 : ℝ) (min α₂ (1 - α₂))) :
    (let b := Pi.basisFun ℝ (Fin 2)
     let F : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun x ↦ ![x 1 + 1 - (7 / 5 : ℝ) * |x 0|,
       (3 / 10 : ℝ) * x 0]
     let xStar : Fin 2 → ℝ := ![(10 / 21 : ℝ), 1 / 7]
     let α : Fin 2 → ℝ := ![414 / 1000, α₂]
     let ℓ : Fin 2 → ℝ := ![413 / 1000, ℓ₂]
     (∀ i, α i ∈ Set.Ioo (0 : ℝ) 1) ∧
       (∀ i, ℓ i ∈ Set.Ico (0 : ℝ) (min (α i) (1 - α i))) ∧
       (1 - α₂ + ℓ₂ ≤ 8 * (1 - 414 / 1000 - 413 / 1000)) ∧
       (∫ ω, Real.log ((12 / 5 : ℝ) * (1 - stochControl α ℓ clampedNoise 1 ω 0))
         ∂(rademacherNoiseSpace 2) < 0) ∧
       ∀ γ ∈ Set.Ioo (0 : ℝ) 1, ∃ (Ωγ : Set (Fin 2 × ℕ → ℝ)) (δ : ℝ),
         MeasurableSet Ωγ ∧ 1 - γ < (rademacherNoiseSpace 2).real Ωγ ∧ 0 < δ ∧ δ < R ∧
         ∀ (X₀ : Fin 2 → ℝ), ‖X₀ - xStar‖ ≤ δ →
           ∀ (X : ℕ → (Fin 2 × ℕ → ℝ) → (Fin 2 → ℝ)), (∀ ω, X 0 ω = X₀) →
           (∀ n ω, X (n + 1) ω =
             Matrix.toLin b b (Matrix.diagonal (stochControl α ℓ clampedNoise (n + 1) ω)) xStar +
             Matrix.toLin b b (1 - Matrix.diagonal (stochControl α ℓ clampedNoise (n + 1) ω))
               (F (X n ω))) →
           ∀ ω ∈ Ωγ, Filter.Tendsto (fun n ↦ X n ω) Filter.atTop (nhds xStar)) := by
  intro b F xStar α ℓ
  have hα : ∀ i : Fin 2, α i ∈ Set.Ioo (0 : ℝ) 1 := fun i ↦ by
    fin_cases i
    · simp only [α]; constructor <;> norm_num
    · exact hα₂
  have hℓ : ∀ i : Fin 2, ℓ i ∈ Set.Ico (0 : ℝ) (min (α i) (1 - α i)) := fun i ↦ by
    fin_cases i
    · simp only [α, ℓ]; constructor <;> norm_num
    · exact hℓ₂
  have hdom : 1 - α₂ + ℓ₂ ≤ 8 * (1 - 414 / 1000 - 413 / 1000) := by
    linarith [(lt_min_iff.mp hℓ₂.2).1]
  let φ : (Fin 2 → ℝ) → ℝ := fun d ↦
    max ((12 / 5 : ℝ) * |1 - d 0|) ((3 / 10 : ℝ) * |1 - d 1|)
  have hφ_eq (ω : Fin 2 × ℕ → ℝ) :
      φ (stochControl α ℓ clampedNoise 1 ω) =
        (12 / 5 : ℝ) * (1 - stochControl α ℓ clampedNoise 1 ω 0) := by
    change max ((12 / 5 : ℝ) * |1 - stochControl α ℓ clampedNoise 1 ω 0|)
        ((3 / 10 : ℝ) * |1 - stochControl α ℓ clampedNoise 1 ω 1|) = _
    simp only [stochControl_apply, α, ℓ, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact lozi_stoch_linfty_domination (hα 0) (hℓ 0) hα₂ hℓ₂
      (abs_clampedNoise_le_one 0 1 ω) (abs_clampedNoise_le_one 1 1 ω) hdom
  let A : ℝ := (12 / 5 : ℝ) * (1 - 414 / 1000)
  let B : ℝ := (12 / 5 : ℝ) * (413 / 1000)
  have hB : |B| < A := by rw [abs_of_pos (by dsimp [B]; norm_num)]; dsimp [A, B]; norm_num
  have hmean_lin : ∫ ω, Real.log ((12 / 5 : ℝ) * (1 - stochControl α ℓ clampedNoise 1 ω 0))
      ∂(rademacherNoiseSpace 2) < 0 := by
    have hfn : (fun ω ↦ Real.log ((12 / 5 : ℝ) * (1 - stochControl α ℓ clampedNoise 1 ω 0))) =
        fun ω ↦ Real.log (A - B * clampedNoise 0 1 ω) := by
      ext ω; simp only [stochControl_apply, α, ℓ, Matrix.cons_val_zero, A, B]; ring_nf
    rw [hfn, integral_log_sub_mul_clampedNoise_rademacher_lt_zero_iff 0 1 hB]
    dsimp [A, B]; norm_num
  have hmean_φ : ∫ ω, Real.log (φ (stochControl α ℓ clampedNoise 1 ω))
      ∂(rademacherNoiseSpace 2) < 0 := by
    simpa only [hφ_eq] using hmean_lin
  refine ⟨hα, hℓ, hdom, hmean_lin, stochastic_vmtoc_local_stability b F xStar hR α ℓ hα hℓ
    clampedNoise measurable_clampedNoise (iIndepFun_clampedNoise_rademacher 2)
    (identDistrib_clampedNoise_rademacher 2) abs_clampedNoise_le_one φ (by fun_prop)
    (fun y ↦ le_max_of_le_left (by positivity)) (fun n _ ω x _ ↦ lozi_linfty_contr _ x)
    hmean_φ⟩

/-- Positive log-expectation for single-noise Lozi `ℓ_1` Rademacher control at
`(α₁, α₂, ℓ₁) = (3/10, 8/10, 2039/10000)` and `(27/100, 9/10, 2332/10000)` with `ℓ₂ = 0`: both
triples satisfy `((7/5)*(1-α₁) + (3/10)*(1-α₂))^2 - ((7/5)*ℓ₁)^2 > 1` and yield strictly positive
expected logarithm. -/
theorem lozi_stoch_l1_paper_params_counterexample :
    (let α : Fin 2 → ℝ := ![3 / 10, 8 / 10]
     let ℓ : Fin 2 → ℝ := ![2039 / 10000, 0]
     (1 : ℝ) < ((7 / 5 : ℝ) * (1 - 3 / 10) + (3 / 10 : ℝ) * (1 - 8 / 10)) ^ 2 -
         ((7 / 5 : ℝ) * (2039 / 10000)) ^ 2 ∧
       0 < ∫ ω, Real.log ((7 / 5 : ℝ) * |1 - stochControl α ℓ clampedNoise 1 ω 0| +
           (3 / 10 : ℝ) * |1 - stochControl α ℓ clampedNoise 1 ω 1|)
         ∂(rademacherNoiseSpace 2)) ∧
    (let α : Fin 2 → ℝ := ![27 / 100, 9 / 10]
     let ℓ : Fin 2 → ℝ := ![2332 / 10000, 0]
     (1 : ℝ) < ((7 / 5 : ℝ) * (1 - 27 / 100) + (3 / 10 : ℝ) * (1 - 9 / 10)) ^ 2 -
         ((7 / 5 : ℝ) * (2332 / 10000)) ^ 2 ∧
       0 < ∫ ω, Real.log ((7 / 5 : ℝ) * |1 - stochControl α ℓ clampedNoise 1 ω 0| +
           (3 / 10 : ℝ) * |1 - stochControl α ℓ clampedNoise 1 ω 1|)
         ∂(rademacherNoiseSpace 2)) := by
  constructor
  · obtain ⟨_, heq⟩ := lozi_l1_rademacher_log_eq (3 / 10) (8 / 10) (2039 / 10000) 0
      (by constructor <;> norm_num) (by constructor <;> norm_num)
      (by constructor <;> norm_num) (by constructor <;> norm_num)
    refine ⟨by norm_num, ?_⟩
    rw [heq]
    have hlog := Real.log_pos (by norm_num : (1 : ℝ) < ((7 / 5 : ℝ) * (1 - 3 / 10) +
      (3 / 10 : ℝ) * (1 - 8 / 10)) ^ 2 - ((7 / 5 : ℝ) * (2039 / 10000)) ^ 2)
    norm_num at hlog ⊢; linarith
  · obtain ⟨_, heq⟩ := lozi_l1_rademacher_log_eq (27 / 100) (9 / 10) (2332 / 10000) 0
      (by constructor <;> norm_num) (by constructor <;> norm_num)
      (by constructor <;> norm_num) (by constructor <;> norm_num)
    refine ⟨by norm_num, ?_⟩
    rw [heq]
    have hlog := Real.log_pos (by norm_num : (1 : ℝ) < ((7 / 5 : ℝ) * (1 - 27 / 100) +
      (3 / 10 : ℝ) * (1 - 9 / 10)) ^ 2 - ((7 / 5 : ℝ) * (2332 / 10000)) ^ 2)
    norm_num at hlog ⊢; linarith

/-- Repaired single-noise `ℓ_1` stabilization for the Lozi map: `(3/10, 8/10, 205/1000)` and
`(27/100, 9/10, 234/1000)` with `ℓ₂ = 0` satisfy `E[ln ν] < 0` and yield local stochastic
stabilization in probability on `PiLp 1 (fun _ : Fin 2 ↦ ℝ)` for every `R > 0`. -/
theorem lozi_stoch_l1_repaired_stability {R : ℝ} (hR : 0 < R) :
    (let b := PiLp.basisFun 1 ℝ (Fin 2)
     let F : PiLp 1 (fun _ : Fin 2 ↦ ℝ) → PiLp 1 (fun _ : Fin 2 ↦ ℝ) := fun x ↦
       WithLp.toLp 1 ![x.ofLp 1 + 1 - (7 / 5 : ℝ) * |x.ofLp 0|, (3 / 10 : ℝ) * x.ofLp 0]
     let xStar : PiLp 1 (fun _ : Fin 2 ↦ ℝ) := WithLp.toLp 1 ![(10 / 21 : ℝ), 1 / 7]
     (let α : Fin 2 → ℝ := ![3 / 10, 8 / 10]
      let ℓ : Fin 2 → ℝ := ![205 / 1000, 0]
      (∫ ω, Real.log ((7 / 5 : ℝ) * |1 - stochControl α ℓ clampedNoise 1 ω 0| +
          (3 / 10 : ℝ) * |1 - stochControl α ℓ clampedNoise 1 ω 1|)
        ∂(rademacherNoiseSpace 2) < 0) ∧
      ∀ γ ∈ Set.Ioo (0 : ℝ) 1, ∃ (Ωγ : Set (Fin 2 × ℕ → ℝ)) (δ : ℝ),
        MeasurableSet Ωγ ∧ 1 - γ < (rademacherNoiseSpace 2).real Ωγ ∧ 0 < δ ∧ δ < R ∧
        ∀ (X₀ : PiLp 1 (fun _ : Fin 2 ↦ ℝ)), ‖X₀ - xStar‖ ≤ δ →
          ∀ (X : ℕ → (Fin 2 × ℕ → ℝ) → PiLp 1 (fun _ : Fin 2 ↦ ℝ)), (∀ ω, X 0 ω = X₀) →
          (∀ n ω, X (n + 1) ω =
            Matrix.toLin b b (Matrix.diagonal (stochControl α ℓ clampedNoise (n + 1) ω)) xStar +
            Matrix.toLin b b (1 - Matrix.diagonal (stochControl α ℓ clampedNoise (n + 1) ω))
              (F (X n ω))) →
          ∀ ω ∈ Ωγ, Filter.Tendsto (fun n ↦ X n ω) Filter.atTop (nhds xStar)) ∧
     (let α : Fin 2 → ℝ := ![27 / 100, 9 / 10]
      let ℓ : Fin 2 → ℝ := ![234 / 1000, 0]
      (∫ ω, Real.log ((7 / 5 : ℝ) * |1 - stochControl α ℓ clampedNoise 1 ω 0| +
          (3 / 10 : ℝ) * |1 - stochControl α ℓ clampedNoise 1 ω 1|)
        ∂(rademacherNoiseSpace 2) < 0) ∧
      ∀ γ ∈ Set.Ioo (0 : ℝ) 1, ∃ (Ωγ : Set (Fin 2 × ℕ → ℝ)) (δ : ℝ),
        MeasurableSet Ωγ ∧ 1 - γ < (rademacherNoiseSpace 2).real Ωγ ∧ 0 < δ ∧ δ < R ∧
        ∀ (X₀ : PiLp 1 (fun _ : Fin 2 ↦ ℝ)), ‖X₀ - xStar‖ ≤ δ →
          ∀ (X : ℕ → (Fin 2 × ℕ → ℝ) → PiLp 1 (fun _ : Fin 2 ↦ ℝ)), (∀ ω, X 0 ω = X₀) →
          (∀ n ω, X (n + 1) ω =
            Matrix.toLin b b (Matrix.diagonal (stochControl α ℓ clampedNoise (n + 1) ω)) xStar +
            Matrix.toLin b b (1 - Matrix.diagonal (stochControl α ℓ clampedNoise (n + 1) ω))
              (F (X n ω))) →
          ∀ ω ∈ Ωγ, Filter.Tendsto (fun n ↦ X n ω) Filter.atTop (nhds xStar))) :=
  ⟨lozi_l1_rademacher_stab_aux (3 / 10) (8 / 10) (205 / 1000) 0 hR
    (by constructor <;> norm_num) (by constructor <;> norm_num)
    (by constructor <;> norm_num) (by constructor <;> norm_num) (by norm_num),
   lozi_l1_rademacher_stab_aux (27 / 100) (9 / 10) (234 / 1000) 0 hR
    (by constructor <;> norm_num) (by constructor <;> norm_num)
    (by constructor <;> norm_num) (by constructor <;> norm_num) (by norm_num)⟩

/-- Two-noise Lozi `ℓ_1` Rademacher parameter non-admissibility and positive log-expectation for
`α = ![27/100, 9/10]` and `ℓ = ![2/10, 55/100]`: (a) `ℓ 1 ∉ [0, min (α 1) (1 - α 1))` and
`d₁ = 29/20 > 1` with probability `1/2`; (b) the `ℓ_1` contraction norm has outcome product
`1767737409561 / 1000000000000 > 1` and strictly positive expected logarithm; (c) no
`ℓ₂ ∈ [0, 1/10)` yields `E[ln ν] < 0` when `ℓ₁ = 2/10`. -/
theorem lozi_stoch_l1_two_noise_paper_params_counterexample :
    (let α : Fin 2 → ℝ := ![27 / 100, 9 / 10]
     let ℓ : Fin 2 → ℝ := ![2 / 10, 55 / 100]
     (ℓ 1 ∉ Set.Ico (0 : ℝ) (min (α 1) (1 - α 1)) ∧
       (rademacherNoiseSpace 2).real {ω | stochControl α ℓ clampedNoise 1 ω 1 = 29 / 20} =
         1 / 2 ∧ (1 : ℝ) < 29 / 20) ∧
     ((1 : ℝ) < 1767737409561 / 1000000000000 ∧
       0 < ∫ ω, Real.log (max ((7 / 5 : ℝ) * |1 - stochControl α ℓ clampedNoise 1 ω 0| +
           (3 / 10 : ℝ) * |1 - stochControl α ℓ clampedNoise 1 ω 1|)
           |1 - stochControl α ℓ clampedNoise 1 ω 0|) ∂(rademacherNoiseSpace 2)) ∧
     ∀ ℓ₂ ∈ Set.Ico (0 : ℝ) (1 / 10),
       0 < ∫ ω, Real.log (max ((7 / 5 : ℝ) * |1 - stochControl α ![2 / 10, ℓ₂] clampedNoise 1 ω 0| +
           (3 / 10 : ℝ) * |1 - stochControl α ![2 / 10, ℓ₂] clampedNoise 1 ω 1|)
           |1 - stochControl α ![2 / 10, ℓ₂] clampedNoise 1 ω 0|) ∂(rademacherNoiseSpace 2)) := by
  intro α ℓ
  refine ⟨⟨?_, ?_, by norm_num⟩, ⟨by norm_num, ?_⟩, fun ℓ₂ hℓ₂ ↦ ?_⟩
  · simp only [α, ℓ, Matrix.cons_val_one, Set.mem_Ico, not_and, not_lt]
    intro _; norm_num
  · have hset : {ω : Fin 2 × ℕ → ℝ | stochControl α ℓ clampedNoise 1 ω 1 = 29 / 20} =
        {ω | clampedNoise 1 1 ω = 1} := by
      ext ω
      simp only [Set.mem_ofPred_eq, stochControl_apply, α, ℓ, Fin.isValue, Matrix.cons_val_one,
        Matrix.cons_val_zero]
      constructor <;> intro h <;> linarith
    rw [hset, (hasLaw_clampedNoise_rademacher 2 1 1).measureReal_eq (measurableSet_singleton 1)]
    simp [Measure.real, TauCeti.Probability.rademacherMeasure_singleton]
  · let g : ℝ → ℝ → ℝ := fun z₁ z₂ ↦
      Real.log (max ((7 / 5 : ℝ) * |1 - (27 / 100 + (2 / 10) * z₁)| +
          (3 / 10 : ℝ) * |1 - (9 / 10 + (55 / 100) * z₂)|)
        |1 - (27 / 100 + (2 / 10) * z₁)|)
    have hfn :
        (fun ω ↦ Real.log (max ((7 / 5 : ℝ) * |1 - stochControl α ℓ clampedNoise 1 ω 0| +
            (3 / 10 : ℝ) * |1 - stochControl α ℓ clampedNoise 1 ω 1|)
            |1 - stochControl α ℓ clampedNoise 1 ω 0|)) =
        fun ω ↦ g (clampedNoise 0 1 ω) (clampedNoise 1 1 ω) := by ext ω; simp [g, α, ℓ]
    have hg_meas : Measurable (Function.uncurry g) := by
      dsimp [g, Function.uncurry]; exact Real.measurable_log.comp (by fun_prop)
    have hbdd : ∃ C, ∀ x ∈ Set.Icc (-1 : ℝ) 1, ∀ y ∈ Set.Icc (-1 : ℝ) 1, |g x y| ≤ C := by
      let a : ℝ := |Real.log (1 / 2 : ℝ)|
      let b : ℝ := |Real.log (4 : ℝ)|
      refine ⟨max a b, fun x hx y hy ↦ ?_⟩
      have harg_lo : (1 / 2 : ℝ) ≤ max ((7 / 5 : ℝ) * |1 - (27 / 100 + (2 / 10) * x)| +
          (3 / 10 : ℝ) * |1 - (9 / 10 + (55 / 100) * y)|) |1 - (27 / 100 + (2 / 10) * x)| := by
        have hpos : (1 / 2 : ℝ) ≤ 1 - (27 / 100 + (2 / 10) * x) := by linarith [hx.1, hx.2]
        exact hpos.trans (le_trans (le_abs_self _) (le_max_right _ _))
      have harg_hi : max ((7 / 5 : ℝ) * |1 - (27 / 100 + (2 / 10) * x)| +
          (3 / 10 : ℝ) * |1 - (9 / 10 + (55 / 100) * y)|) |1 - (27 / 100 + (2 / 10) * x)| ≤ 4 := by
        have hx_abs : |1 - (27 / 100 + (2 / 10) * x)| ≤ 1 :=
          abs_le.mpr ⟨by linarith [hx.1, hx.2], by linarith [hx.1, hx.2]⟩
        have hy_abs : |1 - (9 / 10 + (55 / 100) * y)| ≤ 1 :=
          abs_le.mpr ⟨by linarith [hy.1, hy.2], by linarith [hy.1, hy.2]⟩
        exact max_le (by linarith) (by linarith)
      have hl := Real.log_le_log (by norm_num) harg_lo
      have hu := Real.log_le_log (lt_of_lt_of_le (by norm_num) harg_lo) harg_hi
      have hneg_a : -max a b ≤ Real.log (1 / 2 : ℝ) := by
        linarith [neg_abs_le (Real.log (1 / 2 : ℝ)), le_max_left a b]
      have hpos_b : Real.log (4 : ℝ) ≤ max a b := by
        linarith [le_abs_self (Real.log (4 : ℝ)), le_max_right a b]
      exact abs_le.mpr ⟨hneg_a.trans hl, hu.trans hpos_b⟩
    rw [hfn, integral_comp_two_clampedNoise_rademacher (by decide) hg_meas hbdd]
    have hmm : g (-1) (-1) = Real.log (1497 / 1000 : ℝ) := by dsimp [g]; norm_num
    have hmp : g (-1) 1 = Real.log (1437 / 1000 : ℝ) := by dsimp [g]; norm_num
    have hpm : g 1 (-1) = Real.log (937 / 1000 : ℝ) := by dsimp [g]; norm_num
    have hpp : g 1 1 = Real.log (877 / 1000 : ℝ) := by dsimp [g]; norm_num
    rw [hmm, hmp, hpm, hpp, ← Real.log_mul (by norm_num) (by norm_num),
      ← Real.log_mul (by norm_num) (by norm_num), ← Real.log_mul (by norm_num) (by norm_num),
      show (1497 / 1000 : ℝ) * (1437 / 1000) * (937 / 1000) * (877 / 1000) =
        1767737409561 / 1000000000000 by norm_num]
    exact mul_pos (by norm_num) (Real.log_pos (by norm_num))
  · have hmax_eq (ω : Fin 2 × ℕ → ℝ) :
        max ((7 / 5 : ℝ) * |1 - stochControl α ![2 / 10, ℓ₂] clampedNoise 1 ω 0| +
            (3 / 10 : ℝ) * |1 - stochControl α ![2 / 10, ℓ₂] clampedNoise 1 ω 1|)
            |1 - stochControl α ![2 / 10, ℓ₂] clampedNoise 1 ω 0| =
          (7 / 5 : ℝ) * |1 - stochControl α ![2 / 10, ℓ₂] clampedNoise 1 ω 0| +
            (3 / 10 : ℝ) * |1 - stochControl α ![2 / 10, ℓ₂] clampedNoise 1 ω 1| := by
      have ha := abs_nonneg (1 - stochControl α ![2 / 10, ℓ₂] clampedNoise 1 ω 0)
      have hb := abs_nonneg (1 - stochControl α ![2 / 10, ℓ₂] clampedNoise 1 ω 1)
      exact max_eq_left (by linarith)
    simp_rw [hmax_eq]
    have hℓ₂' : ℓ₂ ∈ Set.Ico (0 : ℝ) (min (9 / 10 : ℝ) (1 - 9 / 10)) := by
      simpa only [show min (9 / 10 : ℝ) (1 - 9 / 10) = 1 / 10 by norm_num] using hℓ₂
    obtain ⟨hB, heq⟩ := lozi_l1_rademacher_log_eq (27 / 100) (9 / 10) (2 / 10) ℓ₂
      (by constructor <;> norm_num) (by constructor <;> norm_num)
      (by constructor <;> norm_num) hℓ₂'
    rw [heq]
    have h1 : 0 < ((7 / 5 : ℝ) * (1 - 27 / 100) + (3 / 10 : ℝ) * (1 - 9 / 10)) ^ 2 -
        ((7 / 5 : ℝ) * (2 / 10) + (3 / 10 : ℝ) * ℓ₂) ^ 2 := by
      nlinarith [abs_lt.mp ((abs_add_le ((7 / 5 : ℝ) * (2 / 10)) ((3 / 10 : ℝ) * ℓ₂)).trans_lt hB)]
    have h2 : 0 < ((7 / 5 : ℝ) * (1 - 27 / 100) + (3 / 10 : ℝ) * (1 - 9 / 10)) ^ 2 -
        ((7 / 5 : ℝ) * (2 / 10) - (3 / 10 : ℝ) * ℓ₂) ^ 2 := by
      nlinarith [abs_lt.mp ((abs_sub_le ((7 / 5 : ℝ) * (2 / 10)) 0 ((3 / 10 : ℝ) * ℓ₂)).trans_lt
        (by simpa using hB))]
    rw [← Real.log_mul h1.ne' h2.ne']
    have hB₂_sq : ((3 / 10 : ℝ) * ℓ₂) ^ 2 ≤ (3 / 100 : ℝ) ^ 2 := by nlinarith [hℓ₂.1, hℓ₂.2]
    have hprod_gt : 1 < (((7 / 5 : ℝ) * (1 - 27 / 100) + (3 / 10 : ℝ) * (1 - 9 / 10)) ^ 2 -
          ((7 / 5 : ℝ) * (2 / 10) + (3 / 10 : ℝ) * ℓ₂) ^ 2) *
        (((7 / 5 : ℝ) * (1 - 27 / 100) + (3 / 10 : ℝ) * (1 - 9 / 10)) ^ 2 -
          ((7 / 5 : ℝ) * (2 / 10) - (3 / 10 : ℝ) * ℓ₂) ^ 2) := by
      rw [show (((7 / 5 : ℝ) * (1 - 27 / 100) + (3 / 10 : ℝ) * (1 - 9 / 10)) ^ 2 -
            ((7 / 5 : ℝ) * (2 / 10) + (3 / 10 : ℝ) * ℓ₂) ^ 2) *
          (((7 / 5 : ℝ) * (1 - 27 / 100) + (3 / 10 : ℝ) * (1 - 9 / 10)) ^ 2 -
            ((7 / 5 : ℝ) * (2 / 10) - (3 / 10 : ℝ) * ℓ₂) ^ 2) =
          ((1052 / 1000 : ℝ) ^ 2 - (28 / 100 : ℝ) ^ 2) ^ 2 -
            2 * ((1052 / 1000 : ℝ) ^ 2 + (28 / 100 : ℝ) ^ 2) * ((3 / 10 : ℝ) * ℓ₂) ^ 2 +
            ((3 / 10 : ℝ) * ℓ₂) ^ 4 by ring]
      nlinarith [sq_nonneg ((3 / 10 : ℝ) * ℓ₂)]
    exact mul_pos (by norm_num) (Real.log_pos hprod_gt)

/-- Repaired two-noise `ℓ_1` stabilization for the Lozi map: for `α = ![27/100, 9/10]` and
`ℓ₁ = 233/1000`, single-noise (`ℓ₂ = 0`) gives `E[ln ν] > 0`, whereas admissible second-coordinate
noise `ℓ₂ = 9/100 ∈ [0, min (α 1) (1 - α 1))` achieves `E[ln ν] < 0` and yields local stochastic
stabilization in probability on `PiLp 1 (fun _ : Fin 2 ↦ ℝ)` for every `R > 0`. -/
theorem lozi_stoch_l1_two_noise_repaired_stability {R : ℝ} (hR : 0 < R) :
    (let b := PiLp.basisFun 1 ℝ (Fin 2)
     let F : PiLp 1 (fun _ : Fin 2 ↦ ℝ) → PiLp 1 (fun _ : Fin 2 ↦ ℝ) := fun x ↦
       WithLp.toLp 1 ![x.ofLp 1 + 1 - (7 / 5 : ℝ) * |x.ofLp 0|, (3 / 10 : ℝ) * x.ofLp 0]
     let xStar : PiLp 1 (fun _ : Fin 2 ↦ ℝ) := WithLp.toLp 1 ![(10 / 21 : ℝ), 1 / 7]
     let α : Fin 2 → ℝ := ![27 / 100, 9 / 10]
     let ℓ0 : Fin 2 → ℝ := ![233 / 1000, 0]
     let ℓ : Fin 2 → ℝ := ![233 / 1000, 9 / 100]
     (0 < ∫ ω, Real.log ((7 / 5 : ℝ) * |1 - stochControl α ℓ0 clampedNoise 1 ω 0| +
         (3 / 10 : ℝ) * |1 - stochControl α ℓ0 clampedNoise 1 ω 1|)
       ∂(rademacherNoiseSpace 2)) ∧
     (∀ i, ℓ i ∈ Set.Ico (0 : ℝ) (min (α i) (1 - α i))) ∧
     (∫ ω, Real.log ((7 / 5 : ℝ) * |1 - stochControl α ℓ clampedNoise 1 ω 0| +
         (3 / 10 : ℝ) * |1 - stochControl α ℓ clampedNoise 1 ω 1|)
       ∂(rademacherNoiseSpace 2) < 0) ∧
     ∀ γ ∈ Set.Ioo (0 : ℝ) 1, ∃ (Ωγ : Set (Fin 2 × ℕ → ℝ)) (δ : ℝ),
       MeasurableSet Ωγ ∧ 1 - γ < (rademacherNoiseSpace 2).real Ωγ ∧ 0 < δ ∧ δ < R ∧
       ∀ (X₀ : PiLp 1 (fun _ : Fin 2 ↦ ℝ)), ‖X₀ - xStar‖ ≤ δ →
         ∀ (X : ℕ → (Fin 2 × ℕ → ℝ) → PiLp 1 (fun _ : Fin 2 ↦ ℝ)), (∀ ω, X 0 ω = X₀) →
         (∀ n ω, X (n + 1) ω =
           Matrix.toLin b b (Matrix.diagonal (stochControl α ℓ clampedNoise (n + 1) ω)) xStar +
           Matrix.toLin b b (1 - Matrix.diagonal (stochControl α ℓ clampedNoise (n + 1) ω))
             (F (X n ω))) →
         ∀ ω ∈ Ωγ, Filter.Tendsto (fun n ↦ X n ω) Filter.atTop (nhds xStar)) := by
  intro b F xStar α ℓ0 ℓ
  have hsingle : 0 < ∫ ω, Real.log ((7 / 5 : ℝ) * |1 - stochControl α ℓ0 clampedNoise 1 ω 0| +
      (3 / 10 : ℝ) * |1 - stochControl α ℓ0 clampedNoise 1 ω 1|)
      ∂(rademacherNoiseSpace 2) := by
    obtain ⟨_, heq⟩ := lozi_l1_rademacher_log_eq (27 / 100) (9 / 10) (233 / 1000) 0
      (by constructor <;> norm_num) (by constructor <;> norm_num)
      (by constructor <;> norm_num) (by constructor <;> norm_num)
    rw [heq]
    have hlog := Real.log_pos (by norm_num : (1 : ℝ) < ((7 / 5 : ℝ) * (1 - 27 / 100) +
      (3 / 10 : ℝ) * (1 - 9 / 10)) ^ 2 - ((7 / 5 : ℝ) * (233 / 1000)) ^ 2)
    norm_num at hlog ⊢; linarith
  have hℓ : ∀ i : Fin 2, ℓ i ∈ Set.Ico (0 : ℝ) (min (α i) (1 - α i)) := fun i ↦ by
    fin_cases i <;> constructor <;> norm_num [α, ℓ]
  have hrep := lozi_l1_rademacher_stab_aux (27 / 100) (9 / 10) (233 / 1000) (9 / 100) hR
    (by constructor <;> norm_num) (by constructor <;> norm_num)
    (by constructor <;> norm_num) (by constructor <;> norm_num) (by norm_num)
  exact ⟨hsingle, hℓ, hrep.1, hrep.2⟩

end StochasticLozi

end

end Papers.arxiv_2208_09092
