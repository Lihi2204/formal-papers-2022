module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shaswat Mohanty, Christopher B. Cooper, Hui
   Wang, Mengning Liang, Wei Cai, "Computational Approaches to Model X-ray Photon Correlation
   Spectroscopy from Molecular Dynamics", arXiv:2204.13241v2,
   https://arxiv.org/abs/2204.13241, DOI: https://doi.org/10.1088/1361-651X/ac860c. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_13241.BartlettXSVS
public import Papers.arxiv_2204_13241.Diffraction

/-!
# Speckle Intensity Autocorrelation and Optical Contrast

Formalization (under standard Lean axioms) of time-averaged X-ray speckle intensity
autocorrelations, finite-pulse and general pulse-shape exposure integration, and discrete detector
wavevector-shell ($\bm{q}$-ring) versus temporal optical contrast in
`namespace Papers.arxiv_2204_13241` from Mohanty, Cooper, Wang, Liang, and Cai, *Computational
Approaches to Model X-ray Photon Correlation Spectroscopy from Molecular Dynamics*,
`arXiv:2204.13241v2` (`XPCS_paper.tex`). (Bartlett XSVS exposure
contrast and intermediate scattering functions are split into `BartlettXSVS` and
`IntermediateScattering`.)

## Main declarations

- **Time-averaged $g_2$ & finite/weighted pulse integration**: `speckleG2_eq_structureFactor_corr`,
  `speckleG2_eq_pureStructureFactor_corr`, `average_finset_dirac`, `speckleG2_finset_dirac`,
  `weightedPulseIntensity`, `weightedPulseSpeckleG2`, `weightedPulseSpeckleG2_const_one`,
  `pulseSpeckleG2_eq_structureFactor_corr`.
- **Wavevector-shell vs temporal optical contrast**: `wavevectorShell`, `shellOpticalContrast`,
  `shellOpticalContrast_finset_dirac`, `restrict_wavevectorShell_finset_dirac`,
  `shellOpticalContrast_restrict_wavevectorShell`, `temporalOpticalContrast`,
  `pulseTemporalOpticalContrast`, `weightedPulseTemporalOpticalContrast`,
  `shellOpticalContrast_eq_pulseTemporalOpticalContrast`,
  `shellOpticalContrast_eq_temporalOpticalContrast`,
  `exists_shellOpticalContrast_eq_temporalOpticalContrast_witness`.
-/

public section

namespace Papers.arxiv_2204_13241

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal RealInnerProductSpace Topology

/-! ### 1. Time-Averaged Intensity Autocorrelation and Finite-Pulse Integration -/

section SpeckleG2Explicit
variable {N : ℕ} (μ_t : Measure ℝ) (f : Fin N → EuclideanSpace ℝ (Fin 3) → ℝ)
  (r : ℝ → Fin N → EuclideanSpace ℝ (Fin 3)) (q : EuclideanSpace ℝ (Fin 3)) (τ : ℝ)

@[simp] theorem speckleG2_zero_measure : speckleG2 0 f r q τ = 0 := by simp [speckleG2_def]

/-- Evaluation of `speckleG2` at zero lag `τ = 0` as mean squared over squared mean intensity. -/
theorem speckleG2_zero_lag :
    speckleG2 μ_t f r q 0 =
      (⨍ t, (scatteringIntensity f (r t) q) ^ 2 ∂μ_t) /
        (⨍ t, scatteringIntensity f (r t) q ∂μ_t) ^ 2 := by simp [speckleG2_def, sq]

/-- The time-averaged intensity autocorrelation `speckleG2` is everywhere nonnegative. -/
theorem speckleG2_nonneg : 0 ≤ speckleG2 μ_t f r q τ := by
  rw [speckleG2_def]
  exact div_nonneg (average_nonneg fun t ↦ mul_nonneg (scatteringIntensity_nonneg f (r t) q)
    (scatteringIntensity_nonneg f (r (t + τ)) q)) (sq_nonneg _)
end SpeckleG2Explicit

/-- **Structure-Factor Autocorrelation Identity** whenever `∃ j, f j q ≠ 0`. -/
theorem speckleG2_eq_structureFactor_corr {N : ℕ} (μ_t : Measure ℝ)
    {f : Fin N → EuclideanSpace ℝ (Fin 3) → ℝ} (r : ℝ → Fin N → EuclideanSpace ℝ (Fin 3))
    {q : EuclideanSpace ℝ (Fin 3)} (hf : ∃ j : Fin N, f j q ≠ 0) (τ : ℝ) :
    speckleG2 μ_t f r q τ =
      (⨍ t, structureFactor f (r t) q * structureFactor f (r (t + τ)) q ∂μ_t) /
        (⨍ t, structureFactor f (r t) q ∂μ_t) ^ 2 := by
  have hC2 : (formFactorSqSum f q) ^ 2 ≠ 0 := pow_ne_zero 2 (formFactorSqSum_ne_zero_iff.mpr hf)
  have hnum : (fun t : ℝ ↦ scatteringIntensity f (r t) q * scatteringIntensity f (r (t + τ)) q) =
      fun t ↦ (structureFactor f (r t) q * structureFactor f (r (t + τ)) q) *
        (formFactorSqSum f q) ^ 2 := funext fun t ↦ by
    rw [scatteringIntensity_eq_structureFactor_mul (r t) hf,
      scatteringIntensity_eq_structureFactor_mul (r (t + τ)) hf]; ring
  have hden : (fun t : ℝ ↦ scatteringIntensity f (r t) q) =
      fun t ↦ structureFactor f (r t) q * formFactorSqSum f q :=
    funext fun t ↦ scatteringIntensity_eq_structureFactor_mul (r t) hf
  rw [speckleG2_def, hnum, hden, average_mul_const, average_mul_const, mul_pow,
    mul_div_mul_right _ _ hC2]

/-- Single-species reduction of `speckleG2` when `0 < N` and `∀ j, f j q = f₀ ≠ 0`. -/
theorem speckleG2_eq_pureStructureFactor_corr {N : ℕ} (μ_t : Measure ℝ)
    {f : Fin N → EuclideanSpace ℝ (Fin 3) → ℝ} (r : ℝ → Fin N → EuclideanSpace ℝ (Fin 3))
    {q : EuclideanSpace ℝ (Fin 3)} {f₀ : ℝ} (hN : 0 < N) (hf₀ : f₀ ≠ 0)
    (hf : ∀ j : Fin N, f j q = f₀) (τ : ℝ) :
    speckleG2 μ_t f r q τ =
      (⨍ t, pureStructureFactor (r t) q * pureStructureFactor (r (t + τ)) q ∂μ_t) /
        (⨍ t, pureStructureFactor (r t) q ∂μ_t) ^ 2 := by
  rw [speckleG2_eq_structureFactor_corr μ_t r ⟨⟨0, hN⟩, by rw [hf]; exact hf₀⟩ τ]
  simp_rw [structureFactor_eq_pureStructureFactor hN hf₀ _ hf]

private lemma average_finset_dirac_sum {α ι : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] (s : Finset ι) (hs : s.Nonempty) (x : ι → α) (g : α → ℝ) :
    (⨍ a, g a ∂(∑ k ∈ s, Measure.dirac (x k))) = (s.card : ℝ)⁻¹ * ∑ k ∈ s, g (x k) := by
  let μ : Measure α := ∑ k ∈ s, Measure.dirac (x k)
  have _ : IsFiniteMeasure μ := ⟨by simp [μ]⟩
  have hreal : μ.real Set.univ = (s.card : ℝ) := by simp [measureReal_def, μ]
  have hint : (∫ a, g a ∂μ) = ∑ k ∈ s, g (x k) := by
    rw [integral_finsetSum_measure]
    · exact Finset.sum_congr rfl fun k _ ↦ integral_dirac g (x k)
    · exact fun k _ ↦ integrable_dirac (by simp)
  refine (eq_inv_mul_iff_mul_eq₀ (Nat.cast_ne_zero.mpr hs.card_pos.ne')).mpr ?_
  have hsmul := measure_smul_average μ g; rwa [hreal, hint, smul_eq_mul] at hsmul

/-- **Discrete MD Snapshot Average Formula** for `0 < M_snap` snapshot times `t_snap`. -/
theorem average_finset_dirac {M_snap : ℕ} (hM : 0 < M_snap)
    (t_snap : Fin M_snap → ℝ) (g : ℝ → ℝ) :
    (⨍ t, g t ∂(∑ k : Fin M_snap, Measure.dirac (t_snap k))) =
      (M_snap : ℝ)⁻¹ * ∑ k : Fin M_snap, g (t_snap k) := by
  simpa using average_finset_dirac_sum (Finset.univ : Finset (Fin M_snap))
    ⟨⟨0, hM⟩, Finset.mem_univ _⟩ t_snap g

/-- Evaluation of `speckleG2` over `M_snap > 0` discrete MD trajectory snapshots `t_snap`. -/
theorem speckleG2_finset_dirac {N M_snap : ℕ} (hM : 0 < M_snap) (t_snap : Fin M_snap → ℝ)
    (f : Fin N → EuclideanSpace ℝ (Fin 3) → ℝ) (r : ℝ → Fin N → EuclideanSpace ℝ (Fin 3))
    (q : EuclideanSpace ℝ (Fin 3)) (τ : ℝ) :
    speckleG2 (∑ k : Fin M_snap, Measure.dirac (t_snap k)) f r q τ =
      ((M_snap : ℝ)⁻¹ * ∑ k : Fin M_snap,
          scatteringIntensity f (r (t_snap k)) q * scatteringIntensity f (r (t_snap k + τ)) q) /
        ((M_snap : ℝ)⁻¹ * ∑ k : Fin M_snap, scatteringIntensity f (r (t_snap k)) q) ^ 2 := by
  rw [speckleG2_def, average_finset_dirac hM, average_finset_dirac hM]

section PulseIntegration
variable {N : ℕ} (w : ℝ → ℝ) (μ_t : Measure ℝ) (f : Fin N → EuclideanSpace ℝ (Fin 3) → ℝ)
  (r : ℝ → Fin N → EuclideanSpace ℝ (Fin 3)) (Δt : ℝ) (q : EuclideanSpace ℝ (Fin 3)) (t τ : ℝ)

@[simp] theorem pulseIntegratedIntensity_zero_duration :
    pulseIntegratedIntensity f r 0 q t = 0 := by simp [pulseIntegratedIntensity_def]

/-- Translation of `pulseIntegratedIntensity` to an exposure integral over `[0, Δt]`. -/
theorem pulseIntegratedIntensity_eq_shift :
    pulseIntegratedIntensity f r Δt q t =
      ∫ u in (0 : ℝ)..Δt, scatteringIntensity f (r (t + u)) q := by
  simpa only [pulseIntegratedIntensity_def, add_zero] using
    (intervalIntegral.integral_comp_add_left (fun s ↦ scatteringIntensity f (r s) q) t
      (a := 0) (b := Δt)).symm

/-- General pulse-envelope integrated X-ray scattering intensity $I_{w,\Delta}(\bm{q}, t)$. -/
noncomputable def weightedPulseIntensity : ℝ :=
  ∫ s in t..(t + Δt), w (s - t) * scatteringIntensity f (r s) q

theorem weightedPulseIntensity_def :
    weightedPulseIntensity w f r Δt q t =
      ∫ s in t..(t + Δt), w (s - t) * scatteringIntensity f (r s) q := by
  unfold weightedPulseIntensity; rfl

@[simp] theorem weightedPulseIntensity_zero_duration :
    weightedPulseIntensity w f r 0 q t = 0 := by simp [weightedPulseIntensity_def]

@[simp] theorem weightedPulseIntensity_zero_weight :
    weightedPulseIntensity (fun _ ↦ 0) f r Δt q t = 0 := by simp [weightedPulseIntensity_def]

/-- A unit rectangular pulse profile `w ≡ 1` recovers `pulseIntegratedIntensity`. -/
@[simp] theorem weightedPulseIntensity_const_one :
    weightedPulseIntensity (fun _ ↦ 1) f r Δt q t = pulseIntegratedIntensity f r Δt q t := by
  simp [weightedPulseIntensity_def, pulseIntegratedIntensity_def]

/-- Translation of `weightedPulseIntensity` to an exposure integral over `[0, Δt]`. -/
theorem weightedPulseIntensity_eq_shift :
    weightedPulseIntensity w f r Δt q t =
      ∫ u in (0 : ℝ)..Δt, w u * scatteringIntensity f (r (t + u)) q := by
  simpa only [weightedPulseIntensity_def, add_zero, add_sub_cancel_left] using
    (intervalIntegral.integral_comp_add_left
      (fun s ↦ w (s - t) * scatteringIntensity f (r s) q) t (a := 0) (b := Δt)).symm

/-- General pulse-envelope time-averaged intensity autocorrelation
$g_{2,w,\Delta}(\bm{q}, \tau)$. -/
noncomputable def weightedPulseSpeckleG2 : ℝ :=
  (⨍ t, weightedPulseIntensity w f r Δt q t *
      weightedPulseIntensity w f r Δt q (t + τ) ∂μ_t) /
    (⨍ t, weightedPulseIntensity w f r Δt q t ∂μ_t) ^ 2

theorem weightedPulseSpeckleG2_def :
    weightedPulseSpeckleG2 w μ_t f r Δt q τ =
      (⨍ t, weightedPulseIntensity w f r Δt q t *
          weightedPulseIntensity w f r Δt q (t + τ) ∂μ_t) /
        (⨍ t, weightedPulseIntensity w f r Δt q t ∂μ_t) ^ 2 := by
  unfold weightedPulseSpeckleG2; rfl

@[simp] theorem weightedPulseSpeckleG2_zero_duration :
    weightedPulseSpeckleG2 w μ_t f r 0 q τ = 0 := by simp [weightedPulseSpeckleG2_def]

@[simp] theorem weightedPulseSpeckleG2_zero_weight :
    weightedPulseSpeckleG2 (fun _ ↦ 0) μ_t f r Δt q τ = 0 := by simp [weightedPulseSpeckleG2_def]

/-- A unit rectangular pulse profile `w ≡ 1` reduces `weightedPulseSpeckleG2` to
`pulseSpeckleG2`. -/
@[simp] theorem weightedPulseSpeckleG2_const_one :
    weightedPulseSpeckleG2 (fun _ ↦ 1) μ_t f r Δt q τ = pulseSpeckleG2 μ_t f r Δt q τ := by
  simp [weightedPulseSpeckleG2_def, pulseSpeckleG2_def]

/-- Zero-lag evaluation of `weightedPulseSpeckleG2`. -/
theorem weightedPulseSpeckleG2_zero_lag :
    weightedPulseSpeckleG2 w μ_t f r Δt q 0 =
      (⨍ t, (weightedPulseIntensity w f r Δt q t) ^ 2 ∂μ_t) /
        (⨍ t, weightedPulseIntensity w f r Δt q t ∂μ_t) ^ 2 := by
  simp [weightedPulseSpeckleG2_def, sq]

@[simp] theorem pulseSpeckleG2_zero_duration : pulseSpeckleG2 μ_t f r 0 q τ = 0 := by
  simp [pulseSpeckleG2_def]

/-- Zero-lag evaluation of `pulseSpeckleG2`. -/
theorem pulseSpeckleG2_zero_lag :
    pulseSpeckleG2 μ_t f r Δt q 0 =
      (⨍ t, (pulseIntegratedIntensity f r Δt q t) ^ 2 ∂μ_t) /
        (⨍ t, pulseIntegratedIntensity f r Δt q t ∂μ_t) ^ 2 := by simp [pulseSpeckleG2_def, sq]
end PulseIntegration

/-- For nonnegative exposure duration `0 ≤ Δt`, `pulseIntegratedIntensity` is nonnegative. -/
theorem pulseIntegratedIntensity_nonneg {N : ℕ} (f : Fin N → EuclideanSpace ℝ (Fin 3) → ℝ)
    (r : ℝ → Fin N → EuclideanSpace ℝ (Fin 3)) {Δt : ℝ} (hΔt : 0 ≤ Δt)
    (q : EuclideanSpace ℝ (Fin 3)) (t : ℝ) : 0 ≤ pulseIntegratedIntensity f r Δt q t := by
  rw [pulseIntegratedIntensity_def]
  exact intervalIntegral.integral_nonneg (by linarith) fun s _ ↦
    scatteringIntensity_nonneg f (r s) q

/-- Factorization of `pulseIntegratedIntensity` through `structureFactor` when `∃ j, f j q ≠ 0`. -/
theorem pulseIntegratedIntensity_eq_structureFactor_mul {N : ℕ}
    {f : Fin N → EuclideanSpace ℝ (Fin 3) → ℝ} (r : ℝ → Fin N → EuclideanSpace ℝ (Fin 3))
    (Δt : ℝ) {q : EuclideanSpace ℝ (Fin 3)} (hf : ∃ j : Fin N, f j q ≠ 0) (t : ℝ) :
    pulseIntegratedIntensity f r Δt q t =
      (∫ s in t..(t + Δt), structureFactor f (r s) q) * formFactorSqSum f q := by
  rw [pulseIntegratedIntensity_def, ← intervalIntegral.integral_mul_const]
  exact intervalIntegral.integral_congr fun s _ ↦
    scatteringIntensity_eq_structureFactor_mul (r s) hf

/-- Nonnegativity of `weightedPulseIntensity` for `0 ≤ Δt` and `w ≥ 0` on `[0, Δt]`. -/
theorem weightedPulseIntensity_nonneg {N : ℕ} {w : ℝ → ℝ}
    (f : Fin N → EuclideanSpace ℝ (Fin 3) → ℝ) (r : ℝ → Fin N → EuclideanSpace ℝ (Fin 3))
    {Δt : ℝ} (hΔt : 0 ≤ Δt) (hw : ∀ u ∈ Icc 0 Δt, 0 ≤ w u)
    (q : EuclideanSpace ℝ (Fin 3)) (t : ℝ) : 0 ≤ weightedPulseIntensity w f r Δt q t := by
  rw [weightedPulseIntensity_def]
  exact intervalIntegral.integral_nonneg (by linarith) fun s hs ↦
    mul_nonneg (hw (s - t) ⟨by linarith [hs.1], by linarith [hs.2]⟩)
      (scatteringIntensity_nonneg f (r s) q)

/-- For `0 ≤ Δt`, `pulseSpeckleG2` is everywhere nonnegative. -/
theorem pulseSpeckleG2_nonneg {N : ℕ} (μ_t : Measure ℝ)
    (f : Fin N → EuclideanSpace ℝ (Fin 3) → ℝ) (r : ℝ → Fin N → EuclideanSpace ℝ (Fin 3))
    {Δt : ℝ} (hΔt : 0 ≤ Δt) (q : EuclideanSpace ℝ (Fin 3)) (τ : ℝ) :
    0 ≤ pulseSpeckleG2 μ_t f r Δt q τ := by
  rw [pulseSpeckleG2_def]
  exact div_nonneg (average_nonneg fun t ↦ mul_nonneg
    (pulseIntegratedIntensity_nonneg f r hΔt q t)
    (pulseIntegratedIntensity_nonneg f r hΔt q (t + τ))) (sq_nonneg _)

/-- Form-factor cancellation in `pulseSpeckleG2`. -/
theorem pulseSpeckleG2_eq_structureFactor_corr {N : ℕ} (μ_t : Measure ℝ)
    {f : Fin N → EuclideanSpace ℝ (Fin 3) → ℝ} (r : ℝ → Fin N → EuclideanSpace ℝ (Fin 3))
    (Δt : ℝ) {q : EuclideanSpace ℝ (Fin 3)} (hf : ∃ j : Fin N, f j q ≠ 0) (τ : ℝ) :
    pulseSpeckleG2 μ_t f r Δt q τ =
      (⨍ t, (∫ s in t..(t + Δt), structureFactor f (r s) q) *
          (∫ s in (t + τ)..(t + τ + Δt), structureFactor f (r s) q) ∂μ_t) /
        (⨍ t, (∫ s in t..(t + Δt), structureFactor f (r s) q) ∂μ_t) ^ 2 := by
  have hC2 : (formFactorSqSum f q) ^ 2 ≠ 0 := pow_ne_zero 2 (formFactorSqSum_ne_zero_iff.mpr hf)
  have hnum : (fun t : ℝ ↦ pulseIntegratedIntensity f r Δt q t *
        pulseIntegratedIntensity f r Δt q (t + τ)) =
      fun t ↦ ((∫ s in t..(t + Δt), structureFactor f (r s) q) *
        (∫ s in (t + τ)..(t + τ + Δt), structureFactor f (r s) q)) *
        (formFactorSqSum f q) ^ 2 := funext fun t ↦ by
    rw [pulseIntegratedIntensity_eq_structureFactor_mul r Δt hf t,
      pulseIntegratedIntensity_eq_structureFactor_mul r Δt hf (t + τ)]; ring
  have hden : (fun t : ℝ ↦ pulseIntegratedIntensity f r Δt q t) =
      fun t ↦ (∫ s in t..(t + Δt), structureFactor f (r s) q) * formFactorSqSum f q :=
    funext fun t ↦ pulseIntegratedIntensity_eq_structureFactor_mul r Δt hf t
  rw [pulseSpeckleG2_def, hnum, hden, average_mul_const, average_mul_const, mul_pow,
    mul_div_mul_right _ _ hC2]

/-! ### 2. Wavevector-Shell ($\bm{q}$-Ring) Optical Contrast vs Temporal Optical Contrast -/

/-- Spherical wavevector shell $\{\bm{q} \in \mathbb{R}^3 \mid q_0 - \mathrm{d}q / 2 \le
\lvert\bm{q}\rvert < q_0 + \mathrm{d}q / 2\}$. -/
def wavevectorShell (q₀ dq : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {q | q₀ - dq / 2 ≤ ‖q‖ ∧ ‖q‖ < q₀ + dq / 2}

theorem wavevectorShell_def (q₀ dq : ℝ) :
    wavevectorShell q₀ dq = {q | q₀ - dq / 2 ≤ ‖q‖ ∧ ‖q‖ < q₀ + dq / 2} := by
  unfold wavevectorShell; rfl

@[simp, grind =] theorem mem_wavevectorShell_iff {q₀ dq : ℝ} {q : EuclideanSpace ℝ (Fin 3)} :
    q ∈ wavevectorShell q₀ dq ↔ q₀ - dq / 2 ≤ ‖q‖ ∧ ‖q‖ < q₀ + dq / 2 := by
  unfold wavevectorShell; exact Iff.rfl

@[simp] theorem wavevectorShell_zero_width (q₀ : ℝ) : wavevectorShell q₀ 0 = ∅ := by
  ext q; simp only [mem_wavevectorShell_iff, zero_div, sub_zero, add_zero, mem_empty_iff_false,
    iff_false, not_and]; exact fun hle hlt ↦ (lt_of_le_of_lt hle hlt).false

/-- When the radial shell width satisfies `dq ≤ 0`, `wavevectorShell q₀ dq` is empty. -/
theorem wavevectorShell_eq_empty_of_nonpos (q₀ : ℝ) {dq : ℝ} (hdq : dq ≤ 0) :
    wavevectorShell q₀ dq = ∅ := by
  ext q; simp only [mem_wavevectorShell_iff, mem_empty_iff_false, iff_false, not_and]
  intro hle hlt; linarith

/-- Every `wavevectorShell q₀ dq` is a Borel measurable subset of `EuclideanSpace ℝ (Fin 3)`. -/
theorem measurableSet_wavevectorShell (q₀ dq : ℝ) : MeasurableSet (wavevectorShell q₀ dq) := by
  rw [show wavevectorShell q₀ dq = norm ⁻¹' Ico (q₀ - dq / 2) (q₀ + dq / 2) from
    Set.ext fun q ↦ by simp [wavevectorShell_def]]
  exact measurable_norm measurableSet_Ico

theorem neg_mem_wavevectorShell_iff {q₀ dq : ℝ} {q : EuclideanSpace ℝ (Fin 3)} :
    -q ∈ wavevectorShell q₀ dq ↔ q ∈ wavevectorShell q₀ dq := by simp [mem_wavevectorShell_iff]

/-- Orthogonal invariance of `wavevectorShell` under linear isometric equivalences. -/
theorem mem_wavevectorShell_linearIsometryEquiv {q₀ dq : ℝ}
    (U : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)) (q : EuclideanSpace ℝ (Fin 3)) :
    U q ∈ wavevectorShell q₀ dq ↔ q ∈ wavevectorShell q₀ dq := by
  simp [mem_wavevectorShell_iff, U.norm_map]

/-- Wavevector-space optical contrast $\beta_q$. -/
noncomputable def shellOpticalContrast
    (μ_q : Measure (EuclideanSpace ℝ (Fin 3))) (I_field : EuclideanSpace ℝ (Fin 3) → ℝ) : ℝ :=
  (⨍ q, (I_field q) ^ 2 ∂μ_q - (⨍ q, I_field q ∂μ_q) ^ 2) / (⨍ q, I_field q ∂μ_q) ^ 2

theorem shellOpticalContrast_def
    (μ_q : Measure (EuclideanSpace ℝ (Fin 3))) (I_field : EuclideanSpace ℝ (Fin 3) → ℝ) :
    shellOpticalContrast μ_q I_field =
      (⨍ q, (I_field q) ^ 2 ∂μ_q - (⨍ q, I_field q ∂μ_q) ^ 2) /
        (⨍ q, I_field q ∂μ_q) ^ 2 := by
  unfold shellOpticalContrast; rfl

@[simp] theorem shellOpticalContrast_zero_measure (I_field : EuclideanSpace ℝ (Fin 3) → ℝ) :
    shellOpticalContrast 0 I_field = 0 := by simp [shellOpticalContrast_def]

/-- When the shell-averaged intensity is nonzero, `shellOpticalContrast = ⟨I²⟩_q / ⟨I⟩_q² - 1`. -/
theorem shellOpticalContrast_eq_div_sub_one
    {μ_q : Measure (EuclideanSpace ℝ (Fin 3))} {I_field : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hmean : (⨍ q, I_field q ∂μ_q) ≠ 0) :
    shellOpticalContrast μ_q I_field =
      (⨍ q, (I_field q) ^ 2 ∂μ_q) / (⨍ q, I_field q ∂μ_q) ^ 2 - 1 := by
  rw [shellOpticalContrast_def, sub_div, div_self (pow_ne_zero 2 hmean)]

/-- Scale invariance of `shellOpticalContrast` under nonzero rescaling of `I_field`. -/
theorem shellOpticalContrast_const_mul
    (μ_q : Measure (EuclideanSpace ℝ (Fin 3))) (I_field : EuclideanSpace ℝ (Fin 3) → ℝ)
    {c : ℝ} (hc : c ≠ 0) :
    shellOpticalContrast μ_q (fun q ↦ c * I_field q) = shellOpticalContrast μ_q I_field := by
  have hsq : (fun q ↦ (c * I_field q) ^ 2) = fun q ↦ c ^ 2 * (I_field q) ^ 2 :=
    funext fun _ ↦ by ring
  rw [shellOpticalContrast_def, shellOpticalContrast_def, hsq, average_const_mul,
    average_const_mul, mul_pow, ← mul_sub, mul_div_mul_left _ _ (pow_ne_zero 2 hc)]

/-- Evaluation of `shellOpticalContrast` over `M_pix > 0` discrete detector pixels `q_pix`. -/
theorem shellOpticalContrast_finset_dirac {M_pix : ℕ} (hM : 0 < M_pix)
    (q_pix : Fin M_pix → EuclideanSpace ℝ (Fin 3)) (I_field : EuclideanSpace ℝ (Fin 3) → ℝ) :
    shellOpticalContrast (∑ k : Fin M_pix, Measure.dirac (q_pix k)) I_field =
      ((M_pix : ℝ)⁻¹ * ∑ k : Fin M_pix, (I_field (q_pix k)) ^ 2 -
          ((M_pix : ℝ)⁻¹ * ∑ k : Fin M_pix, I_field (q_pix k)) ^ 2) /
        ((M_pix : ℝ)⁻¹ * ∑ k : Fin M_pix, I_field (q_pix k)) ^ 2 := by
  have hne : (Finset.univ : Finset (Fin M_pix)).Nonempty := ⟨⟨0, hM⟩, Finset.mem_univ _⟩
  rw [shellOpticalContrast_def,
    average_finset_dirac_sum Finset.univ hne q_pix (fun q ↦ (I_field q) ^ 2),
    average_finset_dirac_sum Finset.univ hne q_pix I_field]
  simp

private lemma restrict_finset_sum {α ι : Type*} [MeasurableSpace α]
    (T : Finset ι) (μ : ι → Measure α) (s : Set α) :
    (∑ k ∈ T, μ k).restrict s = ∑ k ∈ T, (μ k).restrict s := by
  classical
  induction T using Finset.induction with
  | empty => simp
  | @insert a T ha ih => rw [Finset.sum_insert ha, Measure.restrict_add, ih, Finset.sum_insert ha]

/-- Restricting a discrete pixel measure $\sum_k \delta_{\bm{q}_k}$ to `wavevectorShell q₀ dq`
retains precisely the Dirac masses of pixels inside the shell. -/
theorem restrict_wavevectorShell_finset_dirac {M_pix : ℕ}
    (q_pix : Fin M_pix → EuclideanSpace ℝ (Fin 3)) (q₀ dq : ℝ)
    {S : Finset (Fin M_pix)} (hS : ∀ k : Fin M_pix, k ∈ S ↔ q_pix k ∈ wavevectorShell q₀ dq) :
    (∑ k : Fin M_pix, Measure.dirac (q_pix k)).restrict (wavevectorShell q₀ dq) =
      ∑ k ∈ S, Measure.dirac (q_pix k) := by
  classical
  have hs : MeasurableSet (wavevectorShell q₀ dq) := measurableSet_wavevectorShell q₀ dq
  have hterm : ∀ k : Fin M_pix,
      (Measure.dirac (q_pix k)).restrict (wavevectorShell q₀ dq) =
        if q_pix k ∈ wavevectorShell q₀ dq then Measure.dirac (q_pix k) else 0 := by
    intro k; refine Measure.ext fun t ht ↦ ?_
    rw [Measure.restrict_apply ht, Measure.dirac_apply' _ (ht.inter hs)]
    split_ifs with hk
    · rw [Measure.dirac_apply' _ ht]; by_cases hmem : q_pix k ∈ t <;> simp [hk, hmem]
    · by_cases hmem : q_pix k ∈ t <;> simp [hk, hmem]
  have hS_eq : S = Finset.univ.filter (fun k : Fin M_pix ↦ q_pix k ∈ wavevectorShell q₀ dq) :=
    Finset.ext fun k ↦ by simp [hS k]
  rw [restrict_finset_sum]; simp_rw [hterm]; rw [hS_eq, Finset.sum_filter]

/-- Evaluation of `shellOpticalContrast` on a discrete detector pixel measure restricted to a
nonempty wavevector shell `S`. -/
theorem shellOpticalContrast_restrict_wavevectorShell {M_pix : ℕ}
    (q_pix : Fin M_pix → EuclideanSpace ℝ (Fin 3)) (q₀ dq : ℝ)
    {S : Finset (Fin M_pix)} (hS_ne : S.Nonempty)
    (hS : ∀ k : Fin M_pix, k ∈ S ↔ q_pix k ∈ wavevectorShell q₀ dq)
    (I_field : EuclideanSpace ℝ (Fin 3) → ℝ) :
    shellOpticalContrast
        ((∑ k : Fin M_pix, Measure.dirac (q_pix k)).restrict (wavevectorShell q₀ dq)) I_field =
      ((S.card : ℝ)⁻¹ * ∑ k ∈ S, (I_field (q_pix k)) ^ 2 -
          ((S.card : ℝ)⁻¹ * ∑ k ∈ S, I_field (q_pix k)) ^ 2) /
        ((S.card : ℝ)⁻¹ * ∑ k ∈ S, I_field (q_pix k)) ^ 2 := by
  rw [restrict_wavevectorShell_finset_dirac q_pix q₀ dq hS, shellOpticalContrast_def,
    average_finset_dirac_sum S hS_ne q_pix (fun q ↦ (I_field q) ^ 2),
    average_finset_dirac_sum S hS_ne q_pix I_field]

section TemporalContrastDefs
variable {N : ℕ} (w : ℝ → ℝ) (μ_t : Measure ℝ) (f : Fin N → EuclideanSpace ℝ (Fin 3) → ℝ)
  (r : ℝ → Fin N → EuclideanSpace ℝ (Fin 3)) (Δt : ℝ) (q : EuclideanSpace ℝ (Fin 3))

/-- Temporal optical contrast $\beta_0(\bm{q}) = g_2(\bm{q}, \tau = 0) - 1$. -/
noncomputable def temporalOpticalContrast : ℝ := speckleG2 μ_t f r q 0 - 1
theorem temporalOpticalContrast_def :
    temporalOpticalContrast μ_t f r q = speckleG2 μ_t f r q 0 - 1 := by
  unfold temporalOpticalContrast; rfl

/-- Finite-pulse temporal optical contrast $\beta_{0,\Delta}(\bm{q}) = g_{2,\Delta}(\bm{q}, 0) - 1$.
-/
noncomputable def pulseTemporalOpticalContrast : ℝ := pulseSpeckleG2 μ_t f r Δt q 0 - 1
theorem pulseTemporalOpticalContrast_def :
    pulseTemporalOpticalContrast μ_t f r Δt q = pulseSpeckleG2 μ_t f r Δt q 0 - 1 := by
  unfold pulseTemporalOpticalContrast; rfl

/-- General pulse-envelope temporal optical contrast
$\beta_{0,w,\Delta}(\bm{q}) = g_{2,w,\Delta}(\bm{q}, 0) - 1$. -/
noncomputable def weightedPulseTemporalOpticalContrast : ℝ :=
  weightedPulseSpeckleG2 w μ_t f r Δt q 0 - 1
theorem weightedPulseTemporalOpticalContrast_def :
    weightedPulseTemporalOpticalContrast w μ_t f r Δt q =
      weightedPulseSpeckleG2 w μ_t f r Δt q 0 - 1 := by
  unfold weightedPulseTemporalOpticalContrast; rfl

@[simp] theorem weightedPulseTemporalOpticalContrast_const_one :
    weightedPulseTemporalOpticalContrast (fun _ ↦ 1) μ_t f r Δt q =
      pulseTemporalOpticalContrast μ_t f r Δt q := by
  simp [weightedPulseTemporalOpticalContrast_def, pulseTemporalOpticalContrast_def]
end TemporalContrastDefs

/-- Variance-over-squared-mean representation of `temporalOpticalContrast`. -/
theorem temporalOpticalContrast_eq_var_div_sq {N : ℕ} {μ_t : Measure ℝ}
    {f : Fin N → EuclideanSpace ℝ (Fin 3) → ℝ} {r : ℝ → Fin N → EuclideanSpace ℝ (Fin 3)}
    {q : EuclideanSpace ℝ (Fin 3)} (hmean : (⨍ t, scatteringIntensity f (r t) q ∂μ_t) ≠ 0) :
    temporalOpticalContrast μ_t f r q =
      (⨍ t, (scatteringIntensity f (r t) q) ^ 2 ∂μ_t -
          (⨍ t, scatteringIntensity f (r t) q ∂μ_t) ^ 2) /
        (⨍ t, scatteringIntensity f (r t) q ∂μ_t) ^ 2 := by
  rw [temporalOpticalContrast_def, speckleG2_zero_lag, sub_div, div_self (pow_ne_zero 2 hmean)]

/-- Variance-over-squared-mean representation of `pulseTemporalOpticalContrast`. -/
theorem pulseTemporalOpticalContrast_eq_var_div_sq {N : ℕ} {μ_t : Measure ℝ}
    {f : Fin N → EuclideanSpace ℝ (Fin 3) → ℝ} {r : ℝ → Fin N → EuclideanSpace ℝ (Fin 3)}
    {Δt : ℝ} {q : EuclideanSpace ℝ (Fin 3)}
    (hmean : (⨍ t, pulseIntegratedIntensity f r Δt q t ∂μ_t) ≠ 0) :
    pulseTemporalOpticalContrast μ_t f r Δt q =
      (⨍ t, (pulseIntegratedIntensity f r Δt q t) ^ 2 ∂μ_t -
          (⨍ t, pulseIntegratedIntensity f r Δt q t ∂μ_t) ^ 2) /
        (⨍ t, pulseIntegratedIntensity f r Δt q t ∂μ_t) ^ 2 := by
  rw [pulseTemporalOpticalContrast_def, pulseSpeckleG2_zero_lag, sub_div,
    div_self (pow_ne_zero 2 hmean)]

/-- Variance-over-squared-mean representation of `weightedPulseTemporalOpticalContrast`. -/
theorem weightedPulseTemporalOpticalContrast_eq_var_div_sq {N : ℕ} {w : ℝ → ℝ}
    {μ_t : Measure ℝ} {f : Fin N → EuclideanSpace ℝ (Fin 3) → ℝ}
    {r : ℝ → Fin N → EuclideanSpace ℝ (Fin 3)} {Δt : ℝ} {q : EuclideanSpace ℝ (Fin 3)}
    (hmean : (⨍ t, weightedPulseIntensity w f r Δt q t ∂μ_t) ≠ 0) :
    weightedPulseTemporalOpticalContrast w μ_t f r Δt q =
      (⨍ t, (weightedPulseIntensity w f r Δt q t) ^ 2 ∂μ_t -
          (⨍ t, weightedPulseIntensity w f r Δt q t ∂μ_t) ^ 2) /
        (⨍ t, weightedPulseIntensity w f r Δt q t ∂μ_t) ^ 2 := by
  rw [weightedPulseTemporalOpticalContrast_def, weightedPulseSpeckleG2_zero_lag, sub_div,
    div_self (pow_ne_zero 2 hmean)]

private lemma sq_average_le_average_sq {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ] [NeZero μ] {g : α → ℝ} (hg : MemLp g 2 μ) :
    (⨍ x, g x ∂μ) ^ 2 ≤ ⨍ x, (g x) ^ 2 ∂μ := by
  let ν : Measure α := (μ Set.univ)⁻¹ • μ
  have hμ_zero : μ Set.univ ≠ 0 := Measure.measure_univ_ne_zero.mpr (NeZero.ne μ)
  have _ : IsProbabilityMeasure ν :=
    ⟨by simp [ν, ENNReal.inv_mul_cancel hμ_zero (measure_ne_top μ Set.univ)]⟩
  have hg_ν : MemLp g 2 ν := hg.smul_measure (ENNReal.inv_ne_top.mpr hμ_zero)
  have hint1 : Integrable g ν := hg_ν.integrable one_le_two
  have hint2 : Integrable (fun x ↦ (g x) ^ 2) ν := hg_ν.integrable_sq
  let m : ℝ := ∫ x, g x ∂ν
  have hnonneg : 0 ≤ ∫ x, (g x - m) ^ 2 ∂ν := integral_nonneg fun x ↦ sq_nonneg (g x - m)
  have hexp : (fun x ↦ (g x - m) ^ 2) = fun x ↦ ((g x) ^ 2 - 2 * m * g x) + m ^ 2 :=
    funext fun x ↦ by ring
  have hcalc : ∫ x, (g x - m) ^ 2 ∂ν = (∫ x, (g x) ^ 2 ∂ν) - m ^ 2 := by
    rw [hexp, integral_add (f := fun x ↦ (g x) ^ 2 - 2 * m * g x) (g := fun _ ↦ m ^ 2)
        (hint2.sub (hint1.const_mul (2 * m))) (integrable_const (m ^ 2)),
      integral_sub (f := fun x ↦ (g x) ^ 2) (g := fun x ↦ 2 * m * g x)
        hint2 (hint1.const_mul (2 * m)),
      integral_const_mul, integral_const]
    simp only [measureReal_def, measure_univ, ENNReal.toReal_one, one_smul]
    change (∫ x, (g x) ^ 2 ∂ν) - 2 * m * m + m ^ 2 = (∫ x, (g x) ^ 2 ∂ν) - m ^ 2; ring
  change m ^ 2 ≤ ∫ x, (g x) ^ 2 ∂ν; linarith

/-- Nonnegativity of `shellOpticalContrast` for any nonzero finite measure `μ_q` and $L^2(\mu_q)$
intensity field `I_field`. -/
theorem shellOpticalContrast_nonneg
    {μ_q : Measure (EuclideanSpace ℝ (Fin 3))} [IsFiniteMeasure μ_q] [NeZero μ_q]
    {I_field : EuclideanSpace ℝ (Fin 3) → ℝ} (hL2 : MemLp I_field 2 μ_q) :
    0 ≤ shellOpticalContrast μ_q I_field := by
  rw [shellOpticalContrast_def]
  exact div_nonneg (sub_nonneg.mpr (sq_average_le_average_sq hL2)) (sq_nonneg _)

/-- Nonnegativity of `temporalOpticalContrast` for any nonzero finite measure `μ_t`. -/
theorem temporalOpticalContrast_nonneg {N : ℕ} {μ_t : Measure ℝ} [IsFiniteMeasure μ_t] [NeZero μ_t]
    {f : Fin N → EuclideanSpace ℝ (Fin 3) → ℝ} {r : ℝ → Fin N → EuclideanSpace ℝ (Fin 3)}
    {q : EuclideanSpace ℝ (Fin 3)} (hL2 : MemLp (fun t ↦ scatteringIntensity f (r t) q) 2 μ_t)
    (hmean : (⨍ t, scatteringIntensity f (r t) q ∂μ_t) ≠ 0) :
    0 ≤ temporalOpticalContrast μ_t f r q := by
  rw [temporalOpticalContrast_eq_var_div_sq hmean]
  exact div_nonneg (sub_nonneg.mpr (sq_average_le_average_sq hL2)) (sq_nonneg _)

/-- Nonnegativity of `pulseTemporalOpticalContrast` for any nonzero finite measure `μ_t`. -/
theorem pulseTemporalOpticalContrast_nonneg {N : ℕ} {μ_t : Measure ℝ}
    [IsFiniteMeasure μ_t] [NeZero μ_t] {f : Fin N → EuclideanSpace ℝ (Fin 3) → ℝ}
    {r : ℝ → Fin N → EuclideanSpace ℝ (Fin 3)} {Δt : ℝ} {q : EuclideanSpace ℝ (Fin 3)}
    (hL2 : MemLp (fun t ↦ pulseIntegratedIntensity f r Δt q t) 2 μ_t)
    (hmean : (⨍ t, pulseIntegratedIntensity f r Δt q t ∂μ_t) ≠ 0) :
    0 ≤ pulseTemporalOpticalContrast μ_t f r Δt q := by
  rw [pulseTemporalOpticalContrast_eq_var_div_sq hmean]
  exact div_nonneg (sub_nonneg.mpr (sq_average_le_average_sq hL2)) (sq_nonneg _)

/-- **Ergodic--Isotropic Finite-Pulse Contrast Equivalence** ($\beta_\Delta(q) = \beta_0(\bm{q})$).
-/
theorem shellOpticalContrast_eq_pulseTemporalOpticalContrast {N : ℕ}
    {μ_q : Measure (EuclideanSpace ℝ (Fin 3))} {μ_t : Measure ℝ}
    {f : Fin N → EuclideanSpace ℝ (Fin 3) → ℝ} {r : ℝ → Fin N → EuclideanSpace ℝ (Fin 3)}
    {Δt t₀ : ℝ} {q : EuclideanSpace ℝ (Fin 3)}
    (h₁ : (⨍ q', pulseIntegratedIntensity f r Δt q' t₀ ∂μ_q) =
      ⨍ t, pulseIntegratedIntensity f r Δt q t ∂μ_t)
    (h₂ : (⨍ q', (pulseIntegratedIntensity f r Δt q' t₀) ^ 2 ∂μ_q) =
      ⨍ t, (pulseIntegratedIntensity f r Δt q t) ^ 2 ∂μ_t)
    (hmean : (⨍ t, pulseIntegratedIntensity f r Δt q t ∂μ_t) ≠ 0) :
    shellOpticalContrast μ_q (fun q' ↦ pulseIntegratedIntensity f r Δt q' t₀) =
      pulseTemporalOpticalContrast μ_t f r Δt q := by
  rw [shellOpticalContrast_def, pulseTemporalOpticalContrast_eq_var_div_sq hmean, h₁, h₂]

/-- **Ergodic--Isotropic Instantaneous Contrast Equivalence**. -/
theorem shellOpticalContrast_eq_temporalOpticalContrast {N : ℕ}
    {μ_q : Measure (EuclideanSpace ℝ (Fin 3))} {μ_t : Measure ℝ}
    {f : Fin N → EuclideanSpace ℝ (Fin 3) → ℝ} {r : ℝ → Fin N → EuclideanSpace ℝ (Fin 3)}
    {t₀ : ℝ} {q : EuclideanSpace ℝ (Fin 3)}
    (h₁ : (⨍ q', scatteringIntensity f (r t₀) q' ∂μ_q) =
      ⨍ t, scatteringIntensity f (r t) q ∂μ_t)
    (h₂ : (⨍ q', (scatteringIntensity f (r t₀) q') ^ 2 ∂μ_q) =
      ⨍ t, (scatteringIntensity f (r t) q) ^ 2 ∂μ_t)
    (hmean : (⨍ t, scatteringIntensity f (r t) q ∂μ_t) ≠ 0) :
    shellOpticalContrast μ_q (scatteringIntensity f (r t₀)) =
      temporalOpticalContrast μ_t f r q := by
  rw [shellOpticalContrast_def, temporalOpticalContrast_eq_var_div_sq hmean, h₁, h₂]

private lemma average_moments_eq_of_map_eq {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {X : α → ℝ} {Y : β → ℝ} (hX : AEMeasurable X μ) (hY : AEMeasurable Y ν)
    (hlaw : μ.map X = ν.map Y) :
    ((⨍ x, X x ∂μ) = ⨍ y, Y y ∂ν) ∧ ((⨍ x, (X x) ^ 2 ∂μ) = ⨍ y, (Y y) ^ 2 ∂ν) := by
  rw [average_eq_integral, average_eq_integral, average_eq_integral, average_eq_integral]
  exact ⟨(integral_map hX (f := fun x : ℝ ↦ x) measurable_id.aestronglyMeasurable).symm.trans
      (by rw [hlaw]; exact integral_map hY measurable_id.aestronglyMeasurable),
    (integral_map hX (f := fun x : ℝ ↦ x ^ 2) (by fun_prop)).symm.trans
      (by rw [hlaw]; exact integral_map hY (f := fun x : ℝ ↦ x ^ 2) (by fun_prop))⟩

section DistributionalContrast
variable {N : ℕ} {μ_q : Measure (EuclideanSpace ℝ (Fin 3))} [IsProbabilityMeasure μ_q]
  {μ_t : Measure ℝ} [IsProbabilityMeasure μ_t]
  {f : Fin N → EuclideanSpace ℝ (Fin 3) → ℝ} {r : ℝ → Fin N → EuclideanSpace ℝ (Fin 3)}
  {Δt t₀ : ℝ} {q : EuclideanSpace ℝ (Fin 3)}

/-- **Distributional Moment Equality** for `pulseIntegratedIntensity`. -/
theorem pulseIntegratedIntensity_moments_eq_of_map_eq
    (hm_q : AEMeasurable (fun q' ↦ pulseIntegratedIntensity f r Δt q' t₀) μ_q)
    (hm_t : AEMeasurable (fun t ↦ pulseIntegratedIntensity f r Δt q t) μ_t)
    (hlaw : μ_q.map (fun q' ↦ pulseIntegratedIntensity f r Δt q' t₀) =
      μ_t.map (fun t ↦ pulseIntegratedIntensity f r Δt q t)) :
    ((⨍ q', pulseIntegratedIntensity f r Δt q' t₀ ∂μ_q) =
        ⨍ t, pulseIntegratedIntensity f r Δt q t ∂μ_t) ∧
      ((⨍ q', (pulseIntegratedIntensity f r Δt q' t₀) ^ 2 ∂μ_q) =
        ⨍ t, (pulseIntegratedIntensity f r Δt q t) ^ 2 ∂μ_t) :=
  average_moments_eq_of_map_eq hm_q hm_t hlaw

/-- **Distributional Ergodic--Isotropic Contrast Theorem** for `pulseIntegratedIntensity`. -/
theorem shellOpticalContrast_eq_pulseTemporalOpticalContrast_of_map_eq
    (hm_q : AEMeasurable (fun q' ↦ pulseIntegratedIntensity f r Δt q' t₀) μ_q)
    (hm_t : AEMeasurable (fun t ↦ pulseIntegratedIntensity f r Δt q t) μ_t)
    (hlaw : μ_q.map (fun q' ↦ pulseIntegratedIntensity f r Δt q' t₀) =
      μ_t.map (fun t ↦ pulseIntegratedIntensity f r Δt q t))
    (hmean : (⨍ t, pulseIntegratedIntensity f r Δt q t ∂μ_t) ≠ 0) :
    shellOpticalContrast μ_q (fun q' ↦ pulseIntegratedIntensity f r Δt q' t₀) =
      pulseTemporalOpticalContrast μ_t f r Δt q := by
  obtain ⟨h₁, h₂⟩ := pulseIntegratedIntensity_moments_eq_of_map_eq hm_q hm_t hlaw
  exact shellOpticalContrast_eq_pulseTemporalOpticalContrast h₁ h₂ hmean

/-- Distributional ergodic--isotropic contrast theorem for instantaneous `scatteringIntensity`. -/
theorem shellOpticalContrast_eq_temporalOpticalContrast_of_map_eq
    (hm_q : AEMeasurable (scatteringIntensity f (r t₀)) μ_q)
    (hm_t : AEMeasurable (fun t ↦ scatteringIntensity f (r t) q) μ_t)
    (hlaw : μ_q.map (scatteringIntensity f (r t₀)) =
      μ_t.map (fun t ↦ scatteringIntensity f (r t) q))
    (hmean : (⨍ t, scatteringIntensity f (r t) q ∂μ_t) ≠ 0) :
    shellOpticalContrast μ_q (scatteringIntensity f (r t₀)) =
      temporalOpticalContrast μ_t f r q := by
  obtain ⟨h₁, h₂⟩ := average_moments_eq_of_map_eq hm_q hm_t hlaw
  exact shellOpticalContrast_eq_temporalOpticalContrast h₁ h₂ hmean
end DistributionalContrast

/-- **Non-Vacuity Witness for Discrete Detector Pixel-Shell vs Temporal Contrast**: there exist
finite discrete detector pixel and MD snapshot measures such that every pixel lies in
`wavevectorShell q₀ dq` and `shellOpticalContrast = temporalOpticalContrast > 0`. -/
theorem exists_shellOpticalContrast_eq_temporalOpticalContrast_witness :
    ∃ (N M_pix M_snap : ℕ) (μ_q : Measure (EuclideanSpace ℝ (Fin 3))) (μ_t : Measure ℝ)
      (f : Fin N → EuclideanSpace ℝ (Fin 3) → ℝ) (r : ℝ → Fin N → EuclideanSpace ℝ (Fin 3))
      (q_pix : Fin M_pix → EuclideanSpace ℝ (Fin 3)) (t_snap : Fin M_snap → ℝ)
      (q₀ dq t₀ : ℝ) (q : EuclideanSpace ℝ (Fin 3)),
      0 < N ∧ 0 < M_pix ∧ 0 < M_snap ∧ 0 < dq ∧
      (∀ k : Fin M_pix, q_pix k ∈ wavevectorShell q₀ dq) ∧
      μ_q = (∑ k : Fin M_pix, Measure.dirac (q_pix k)).restrict (wavevectorShell q₀ dq) ∧
      μ_t = ∑ k : Fin M_snap, Measure.dirac (t_snap k) ∧
      shellOpticalContrast μ_q (scatteringIntensity f (r t₀)) =
        temporalOpticalContrast μ_t f r q ∧
      0 < shellOpticalContrast μ_q (scatteringIntensity f (r t₀)) := by
  let e₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
  let q_pix : Fin 2 → EuclideanSpace ℝ (Fin 3) := ![0, Real.pi • e₀]
  let t_snap : Fin 2 → ℝ := ![0, 1]
  let f : Fin 2 → EuclideanSpace ℝ (Fin 3) → ℝ := fun _ _ ↦ 1
  let r : ℝ → Fin 2 → EuclideanSpace ℝ (Fin 3) := fun t i ↦ if i = 0 then 0 else (1 - t) • e₀
  let q₀ : ℝ := Real.pi / 2
  let dq : ℝ := 2 * Real.pi
  let q : EuclideanSpace ℝ (Fin 3) := Real.pi • e₀
  let μ_q : Measure (EuclideanSpace ℝ (Fin 3)) :=
    (∑ k : Fin 2, Measure.dirac (q_pix k)).restrict (wavevectorShell q₀ dq)
  let μ_t : Measure ℝ := ∑ k : Fin 2, Measure.dirac (t_snap k)
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have he₀_inner : inner ℝ e₀ e₀ = 1 := by rw [EuclideanSpace.inner_single_left]; simp [e₀]
  have hshell : ∀ k : Fin 2, q_pix k ∈ wavevectorShell q₀ dq := fun k ↦ by
    fin_cases k
    · simp only [q_pix, Fin.zero_eta, Matrix.cons_val_zero, mem_wavevectorShell_iff, norm_zero]
      dsimp only [q₀, dq]; constructor <;> linarith [Real.pi_pos]
    · simp only [q_pix, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        mem_wavevectorShell_iff, norm_smul, Real.norm_of_nonneg Real.pi_pos.le, he₀_norm, mul_one]
      dsimp only [q₀, dq]; constructor <;> linarith [Real.pi_pos]
  have hI00 : scatteringIntensity f (r 0) (q_pix 0) = 4 := by
    rw [scatteringIntensity_eq_sum_cos]; simp [f, q_pix]; norm_num
  have hI01 : scatteringIntensity f (r 0) (q_pix 1) = 0 := by
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    rw [scatteringIntensity_eq_sum_cos]
    simp only [f, q_pix, Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.sum_univ_two,
      Fin.isValue, one_mul, r, ↓reduceIte, h10, sub_zero, one_smul, sub_self,
      inner_zero_right, zero_sub, inner_smul_left, inner_neg_right]
    rw [he₀_inner]
    simp only [conj_trivial, mul_zero, Real.cos_zero, mul_neg, mul_one, Real.cos_neg, Real.cos_pi]
    norm_num
  have hI1q : scatteringIntensity f (r 1) q = 4 := by
    rw [scatteringIntensity_eq_sum_cos]; simp [f, r]; norm_num
  have hshell_val : shellOpticalContrast μ_q (scatteringIntensity f (r 0)) = 1 := by
    dsimp only [μ_q]
    rw [restrict_wavevectorShell_finset_dirac q_pix q₀ dq (S := Finset.univ)
        (fun k ↦ by simp [hshell k]),
      shellOpticalContrast_finset_dirac (by decide : 0 < 2), Fin.sum_univ_two, Fin.sum_univ_two,
      hI00, hI01]; norm_num
  have htemp_val : temporalOpticalContrast μ_t f r q = 1 := by
    have hmean_ne : (⨍ t, scatteringIntensity f (r t) q ∂μ_t) ≠ 0 := by
      rw [average_finset_dirac (by decide : 0 < 2), Fin.sum_univ_two]
      simp only [t_snap, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Fin.isValue]
      rw [show scatteringIntensity f (r 0) q = 0 from hI01, hI1q]; norm_num
    rw [temporalOpticalContrast_eq_var_div_sq hmean_ne,
      average_finset_dirac (by decide : 0 < 2) t_snap (fun t ↦ (scatteringIntensity f (r t) q) ^ 2),
      average_finset_dirac (by decide : 0 < 2) t_snap (fun t ↦ scatteringIntensity f (r t) q),
      Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [t_snap, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Fin.isValue]
    rw [show scatteringIntensity f (r 0) q = 0 from hI01, hI1q]; norm_num
  refine ⟨2, 2, 2, μ_q, μ_t, f, r, q_pix, t_snap, q₀, dq, 0, q,
    by decide, by decide, by decide, mul_pos two_pos Real.pi_pos, hshell, rfl, rfl,
    hshell_val.trans htemp_val.symm, by rw [hshell_val]; exact one_pos⟩

end Papers.arxiv_2204_13241

