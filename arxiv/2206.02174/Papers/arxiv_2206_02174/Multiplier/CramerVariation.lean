module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Shanfa Lai, Guolin Qin, and Weicheng Zhan, "Existence and Stability of the Lamb Dipoles for the
Quasi-Geostrophic Shallow-Water Equations", arXiv:2206.02174 (v1),
https://arxiv.org/abs/2206.02174. Original paper copyright (c) 2022 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2206_02174.Multiplier.TestBasis

import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Section 4: Constrained and Unconstrained Euler–Lagrange Multiplier Variations

Applies the Cramer dual basis and first-variation inequality from `Multiplier.TestBasis` to prove
the existence and uniqueness of real Euler–Lagrange multipliers `(W, γ)` for every maximizer
`ω ∈ maximizerSet μ ν lam`, as well as the unconstrained-mass reduction `γ = 0` when
`(∫_Π ω) < ν`, for Section 4 (`\label{sect3}`) of Shanfa Lai, Guolin Qin, and Weicheng Zhan,
*Existence and Stability of the Lamb Dipoles for the Quasi-Geostrophic Shallow-Water Equations*
(`main.tex`, `arXiv:2206.02174v1`), proved under standard Lean
axioms.

## Main declarations

* `Papers.«arxiv-2206.02174».exists_euler_lagrange_raw_and_unique`: existence and uniqueness of
  real multipliers `(W, γ)` such that `ω =ᵐ lam * max (𝒢ω - W x₂ - γ) 0` on `Π`.
* `Papers.«arxiv-2206.02174».exists_euler_lagrange_gamma_zero_of_mass_lt`: unconstrained-mass
  variational reduction yielding `ω =ᵐ lam * max (𝒢ω - W x₂) 0` whenever `(∫_Π ω) < ν`.

## Source correspondence

* `main.tex` (`arXiv:2206.02174v1`, Section 4 / `\label{sect3}`):
  - Proof of Lemma `4.1` (`\label{lm3.1}`, lines 772–814, 826–835):
    `exists_euler_lagrange_raw_and_unique`.
  - Proof of Lemma `4.2` (`\label{lm3.2}`, lines 866–874):
    `exists_euler_lagrange_gamma_zero_of_mass_lt`.

## Formalization notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Metric PDE Set
open scoped ENNReal Real Topology

namespace Papers.arxiv_2206_02174

local notation "E2" => EuclideanSpace ℝ (Fin 2)

/-! ### 1. Pointwise positive-part identification from sign-constrained test inequalities -/

private lemma aeeq_lam_max_of_test_ineq {lam : ℝ} (hlam : 1 < lam)
    {ω : E2 → ℝ} (hω_meas : Measurable ω) (hω_nn : ∀ x, 0 ≤ ω x)
    (hω1 : MemLp ω 1 (volume.restrict PDE.upperHalfPlane))
    (hω2 : MemLp ω 2 (volume.restrict PDE.upperHalfPlane))
    {W γ δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (htest : ∀ (R δ : ℝ) (h : E2 → ℝ), 0 < R → δ ∈ Ioo 0 δ₀ → Measurable h →
      (∃ M ≥ 0, ∀ x ∈ PDE.upperHalfPlane, |h x| ≤ M) →
      (∀ x ∈ PDE.upperHalfPlane, R ≤ ‖x‖ → h x = 0) →
      (∀ x ∈ PDE.upperHalfPlane, ω x < δ → 0 ≤ h x) →
      ∫ x in PDE.upperHalfPlane,
        (PDE.besselPotentialHalfPlane ω x - W * x 1 - γ - (1 / lam) * ω x) * h x ≤ 0) :
    ω =ᵐ[volume.restrict PDE.upperHalfPlane]
      fun x ↦ lam * max (PDE.besselPotentialHalfPlane ω x - W * x 1 - γ) 0 := by
  let μU : Measure E2 := volume.restrict PDE.upperHalfPlane
  let Ψ : E2 → ℝ := fun x ↦ PDE.besselPotentialHalfPlane ω x - W * x 1 - γ
  let D : E2 → ℝ := fun x ↦ Ψ x - (1 / lam) * ω x
  have hD_asm : AEStronglyMeasurable D μU :=
    (((PDE.aestronglyMeasurable_besselPotentialHalfPlane hω1.aestronglyMeasurable μU).sub
      ((continuous_const.mul
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous).aestronglyMeasurable)).sub
      aestronglyMeasurable_const).sub
      (aestronglyMeasurable_const.mul hω_meas.aestronglyMeasurable)
  let D₀ : E2 → ℝ := hD_asm.mk D
  have hD₀_m : Measurable D₀ := hD_asm.stronglyMeasurable_mk.measurable
  have hD_ae : D =ᵐ[μU] D₀ := hD_asm.ae_eq_mk
  have hint_D₀ : ∀ {E : Set E2} {R : ℝ}, MeasurableSet E → E ⊆ PDE.upperHalfPlane →
      E ⊆ Metric.ball 0 R → IntegrableOn D₀ E volume := by
    intro E R hEm hEU hEB
    obtain ⟨h1E, _, himpE⟩ := memLp_and_impulse_of_bdd_ball (η := E.indicator (fun _ ↦ 1))
      (M := 1) (R := R) (measurable_const.indicator hEm)
      (fun x _ ↦ by by_cases hx : x ∈ E <;> simp [hx])
      (fun x _ hRx ↦ indicator_of_notMem (fun hx ↦ (mem_ball_zero_iff.mp (hEB hx)).not_ge hRx) _)
    have hpot_int := PDE.integrableOn_mul_besselPotentialHalfPlane h1E hω1 hω2
    have hω_int : IntegrableOn ω PDE.upperHalfPlane volume := memLp_one_iff_integrable.mp hω1
    have h1_int : IntegrableOn (E.indicator fun _ ↦ (1 : ℝ)) PDE.upperHalfPlane volume :=
      memLp_one_iff_integrable.mp h1E
    have hD_ind : IntegrableOn (fun x : E2 ↦ D x * E.indicator (fun _ ↦ 1) x)
        PDE.upperHalfPlane volume := by
      have h2 : IntegrableOn (fun x : E2 ↦ W * (x 1 * E.indicator (fun _ ↦ 1) x))
          PDE.upperHalfPlane volume := himpE.const_mul W
      have h3 : IntegrableOn (fun x : E2 ↦ γ * E.indicator (fun _ ↦ 1) x)
          PDE.upperHalfPlane volume := h1_int.const_mul γ
      have h4 : IntegrableOn (fun x : E2 ↦ (1 / lam) * E.indicator ω x)
          PDE.upperHalfPlane volume := (hω_int.indicator hEm).const_mul (1 / lam)
      refine (((hpot_int.sub h2).sub h3).sub h4).congr_fun (fun x _ ↦ ?_)
        PDE.measurableSet_upperHalfPlane
      by_cases hx : x ∈ E <;> simp [D, Ψ, hx]
    have hD₀_ind : IntegrableOn (E.indicator D₀) PDE.upperHalfPlane volume := by
      refine hD_ind.congr_fun_ae ?_
      filter_upwards [hD_ae] with x hx
      by_cases hxE : x ∈ E <;> simp [hxE, hx]
    rw [IntegrableOn, integrable_indicator_iff hEm, IntegrableOn,
      Measure.restrict_restrict hEm, inter_eq_left.mpr hEU] at hD₀_ind
    exact hD₀_ind
  have hnull_pos : ∀ (P : E2 → Prop) (δ : ℝ), MeasurableSet {x | P x} → δ ∈ Ioo 0 δ₀ →
      volume ((PDE.upperHalfPlane ∩ {x | P x}) ∩ {x | 0 < D₀ x}) = 0 := by
    intro P δ hPm hδ
    let En : ℕ → Set E2 := fun n ↦
      ((PDE.upperHalfPlane ∩ Metric.ball 0 ((n : ℝ) + 1)) ∩ {x | P x}) ∩
        {x | 1 / ((n : ℝ) + 1) ≤ D₀ x}
    have hEn_0 : ∀ n, volume (En n) = 0 := fun n ↦ by
      have hEm : MeasurableSet (En n) :=
        ((PDE.measurableSet_upperHalfPlane.inter measurableSet_ball).inter hPm).inter
          (measurableSet_le measurable_const hD₀_m)
      have hEU : En n ⊆ PDE.upperHalfPlane := fun _ hx ↦ hx.1.1.1
      have hEB : En n ⊆ Metric.ball 0 ((n : ℝ) + 1) := fun _ hx ↦ hx.1.1.2
      let h : E2 → ℝ := (En n).indicator (fun _ ↦ 1)
      have hineq := htest ((n : ℝ) + 1) δ h (by positivity) hδ (measurable_const.indicator hEm)
        ⟨1, zero_le_one, fun x _ ↦ by by_cases hx : x ∈ En n <;> simp [h, hx]⟩
        (fun x _ hRx ↦ indicator_of_notMem (fun hx ↦ (mem_ball_zero_iff.mp (hEB hx)).not_ge hRx) _)
        (fun x _ _ ↦ indicator_nonneg (fun _ _ ↦ zero_le_one) x)
      have hcongr : (∫ x in PDE.upperHalfPlane, D x * h x) = ∫ x in En n, D₀ x := by
        have hae : (fun x ↦ D x * h x) =ᵐ[μU] (En n).indicator D₀ := by
          filter_upwards [hD_ae] with x hx
          by_cases hxE : x ∈ En n <;> simp [h, hxE, hx]
        rw [integral_congr_ae hae, integral_indicator hEm, Measure.restrict_restrict hEm,
          inter_eq_left.mpr hEU]
      rw [hcongr] at hineq
      have hEn_lt : volume (En n) < ∞ := (measure_mono hEB).trans_lt measure_ball_lt_top
      have hlb : (1 / ((n : ℝ) + 1)) * (volume (En n)).toReal ≤ ∫ x in En n, D₀ x := by
        have hc_int : IntegrableOn (fun _ : E2 ↦ 1 / ((n : ℝ) + 1)) (En n) volume :=
          integrableOn_const (hs := hEn_lt.ne)
        have hc := setIntegral_mono_on hc_int (hint_D₀ hEm hEU hEB) hEm fun x hx ↦ hx.2
        rwa [setIntegral_const, measureReal_def, smul_eq_mul, mul_comm] at hc
      have hc_pos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      have htr0 : (volume (En n)).toReal = 0 :=
        le_antisymm (nonpos_of_mul_nonpos_right (hlb.trans hineq) hc_pos) ENNReal.toReal_nonneg
      exact (ENNReal.toReal_eq_zero_iff _).mp htr0 |>.resolve_right hEn_lt.ne
    have hsub : (PDE.upperHalfPlane ∩ {x | P x}) ∩ {x | 0 < D₀ x} ⊆ ⋃ n, En n := by
      rintro x ⟨⟨hxU, hxP⟩, hxD : 0 < D₀ x⟩
      obtain ⟨n₁, hn₁⟩ := exists_nat_gt ‖x‖
      obtain ⟨n₂, hn₂⟩ := exists_nat_one_div_lt hxD
      refine mem_iUnion.mpr ⟨max n₁ n₂, ⟨⟨hxU, ?_⟩, hxP⟩, ?_⟩
      · rw [mem_ball_zero_iff]
        have hle : (n₁ : ℝ) ≤ (max n₁ n₂ : ℕ) := Nat.cast_le.mpr (le_max_left n₁ n₂)
        linarith
      · change 1 / (((max n₁ n₂ : ℕ) : ℝ) + 1) ≤ D₀ x
        have hle : (n₂ : ℝ) + 1 ≤ (max n₁ n₂ : ℕ) + 1 := by
          exact_mod_cast Nat.add_le_add_right (le_max_right n₁ n₂) 1
        exact (one_div_le_one_div_of_le (by positivity) hle).trans hn₂.le
    exact measure_mono_null hsub (measure_iUnion_null hEn_0)
  have hnull_neg : ∀ k : ℕ,
      volume ((PDE.upperHalfPlane ∩ {x | δ₀ / ((k : ℝ) + 2) ≤ ω x}) ∩ {x | D₀ x < 0}) = 0 := by
    intro k
    set δk : ℝ := δ₀ / ((k : ℝ) + 2)
    have hδk : δk ∈ Ioo 0 δ₀ := ⟨by dsimp [δk]; positivity,
      div_lt_self hδ₀ (by linarith : (1 : ℝ) < (k : ℝ) + 2)⟩
    let Fn : ℕ → Set E2 := fun n ↦
      ((PDE.upperHalfPlane ∩ Metric.ball 0 ((n : ℝ) + 1)) ∩ {x | δk ≤ ω x}) ∩
        {x | D₀ x ≤ -(1 / ((n : ℝ) + 1))}
    have hFn_0 : ∀ n, volume (Fn n) = 0 := fun n ↦ by
      have hFm : MeasurableSet (Fn n) :=
        ((PDE.measurableSet_upperHalfPlane.inter measurableSet_ball).inter
          (measurableSet_le measurable_const hω_meas)).inter
          (measurableSet_le hD₀_m measurable_const)
      have hFU : Fn n ⊆ PDE.upperHalfPlane := fun _ hx ↦ hx.1.1.1
      have hFB : Fn n ⊆ Metric.ball 0 ((n : ℝ) + 1) := fun _ hx ↦ hx.1.1.2
      let h : E2 → ℝ := (Fn n).indicator (fun _ ↦ -1)
      have hineq := htest ((n : ℝ) + 1) δk h (by positivity) hδk (measurable_const.indicator hFm)
        ⟨1, zero_le_one, fun x _ ↦ by by_cases hx : x ∈ Fn n <;> simp [h, hx]⟩
        (fun x _ hRx ↦ indicator_of_notMem (fun hx ↦ (mem_ball_zero_iff.mp (hFB hx)).not_ge hRx) _)
        (fun x _ hxlt ↦ by
          have hxnot : x ∉ Fn n := fun hx ↦ hxlt.not_ge hx.1.2
          simp [h, hxnot])
      have hcongr : (∫ x in PDE.upperHalfPlane, D x * h x) = ∫ x in Fn n, (-D₀ x) := by
        have hae : (fun x ↦ D x * h x) =ᵐ[μU] (Fn n).indicator (fun x ↦ -D₀ x) := by
          filter_upwards [hD_ae] with x hx
          by_cases hxF : x ∈ Fn n <;> simp [h, hxF, hx]
        rw [integral_congr_ae hae, integral_indicator hFm, Measure.restrict_restrict hFm,
          inter_eq_left.mpr hFU]
      rw [hcongr] at hineq
      have hFn_lt : volume (Fn n) < ∞ := (measure_mono hFB).trans_lt measure_ball_lt_top
      have hlb : (1 / ((n : ℝ) + 1)) * (volume (Fn n)).toReal ≤ ∫ x in Fn n, (-D₀ x) := by
        have hc_int : IntegrableOn (fun _ : E2 ↦ 1 / ((n : ℝ) + 1)) (Fn n) volume :=
          integrableOn_const (hs := hFn_lt.ne)
        have hneg_int : IntegrableOn (fun x ↦ -D₀ x) (Fn n) volume :=
          (hint_D₀ hFm hFU hFB).neg
        have hc := setIntegral_mono_on hc_int hneg_int hFm fun x hx ↦ by
          have hle : D₀ x ≤ -(1 / ((n : ℝ) + 1)) := hx.2
          linarith
        rwa [setIntegral_const, measureReal_def, smul_eq_mul, mul_comm] at hc
      have hc_pos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      have htr0 : (volume (Fn n)).toReal = 0 :=
        le_antisymm (nonpos_of_mul_nonpos_right (hlb.trans hineq) hc_pos) ENNReal.toReal_nonneg
      exact (ENNReal.toReal_eq_zero_iff _).mp htr0 |>.resolve_right hFn_lt.ne
    have hsub : (PDE.upperHalfPlane ∩ {x | δk ≤ ω x}) ∩ {x | D₀ x < 0} ⊆ ⋃ n, Fn n := by
      rintro x ⟨⟨hxU, hxω⟩, hxD : D₀ x < 0⟩
      obtain ⟨n₁, hn₁⟩ := exists_nat_gt ‖x‖
      obtain ⟨n₂, hn₂⟩ := exists_nat_one_div_lt (neg_pos.mpr hxD)
      refine mem_iUnion.mpr ⟨max n₁ n₂, ⟨⟨hxU, ?_⟩, hxω⟩, ?_⟩
      · rw [mem_ball_zero_iff]
        have hle : (n₁ : ℝ) ≤ (max n₁ n₂ : ℕ) := Nat.cast_le.mpr (le_max_left n₁ n₂)
        linarith
      · change D₀ x ≤ -(1 / (((max n₁ n₂ : ℕ) : ℝ) + 1))
        have hle : (n₂ : ℝ) + 1 ≤ (max n₁ n₂ : ℕ) + 1 := by
          exact_mod_cast Nat.add_le_add_right (le_max_right n₁ n₂) 1
        have h1 := (one_div_le_one_div_of_le (by positivity) hle).trans hn₂.le
        linarith
    exact measure_mono_null hsub (measure_iUnion_null hFn_0)
  have h1_null := hnull_pos (fun _ ↦ True) (δ₀ / 2) MeasurableSet.univ
    ⟨half_pos hδ₀, half_lt_self hδ₀⟩
  have h2_null : volume ((PDE.upperHalfPlane ∩ {x | 0 < ω x}) ∩ {x | D₀ x < 0}) = 0 := by
    have hsub : (PDE.upperHalfPlane ∩ {x | 0 < ω x}) ∩ {x | D₀ x < 0} ⊆
        ⋃ k : ℕ, (PDE.upperHalfPlane ∩ {x | δ₀ / ((k : ℝ) + 2) ≤ ω x}) ∩ {x | D₀ x < 0} := by
      rintro x ⟨⟨hxU, hxω : 0 < ω x⟩, hxD⟩
      obtain ⟨k, hk⟩ := exists_nat_gt (δ₀ / ω x)
      refine mem_iUnion.mpr ⟨k, ⟨hxU, ?_⟩, hxD⟩
      change δ₀ / ((k : ℝ) + 2) ≤ ω x
      rw [div_le_iff₀ (by positivity)]
      have hk' : δ₀ < (k : ℝ) * ω x := (div_lt_iff₀ hxω).mp hk
      nlinarith
    exact measure_mono_null hsub (measure_iUnion_null hnull_neg)
  have hae_pos : ∀ᵐ x ∂μU, D₀ x ≤ 0 := by
    rw [ae_restrict_iff' PDE.measurableSet_upperHalfPlane]
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp h1_null] with x hx hxU
    exact not_lt.mp fun hgt ↦ hx ⟨⟨hxU, trivial⟩, hgt⟩
  have hae_neg : ∀ᵐ x ∂μU, 0 < ω x → 0 ≤ D₀ x := by
    rw [ae_restrict_iff' PDE.measurableSet_upperHalfPlane]
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp h2_null] with x hx hxU hxω
    exact not_lt.mp fun hlt ↦ hx ⟨⟨hxU, hxω⟩, hlt⟩
  have hlam_pos : 0 < lam := zero_lt_one.trans hlam
  filter_upwards [hD_ae, hae_pos, hae_neg] with x hxD hle hge
  rw [← hxD] at hle hge
  dsimp only [D, Ψ] at hle hge ⊢
  rcases (hω_nn x).eq_or_lt with h0 | hpos
  · rw [← h0, mul_zero, sub_zero] at hle
    rw [← h0, max_eq_right hle, mul_zero]
  · have heq : PDE.besselPotentialHalfPlane ω x - W * x 1 - γ = (1 / lam) * ω x := by
      linarith [hge hpos]
    have hpos_rhs : 0 ≤ (1 / lam) * ω x := by positivity
    rw [heq, max_eq_left hpos_rhs]
    field_simp [hlam_pos.ne']

/-! ### 2. Constrained and unconstrained-mass multiplier existence and uniqueness -/

/-- For any maximizer `ω ∈ maximizerSet μ ν lam` (`1 < lam`, `0 < μ`, `0 < ν`), there exists a
unique pair `(W, γ) : ℝ × ℝ` satisfying the semilinear Euler–Lagrange relation
`ω =ᵐ lam * max (𝒢ω - W x₂ - γ) 0` on `PDE.upperHalfPlane`. -/
theorem exists_euler_lagrange_raw_and_unique {lam μ ν : ℝ} (hlam : 1 < lam) (hμ : 0 < μ)
    (hν : 0 < ν) {ω : E2 → ℝ} (hω : ω ∈ maximizerSet μ ν lam) :
    ∃! p : ℝ × ℝ,
      ω =ᵐ[volume.restrict PDE.upperHalfPlane]
        fun x ↦ lam * max (PDE.besselPotentialHalfPlane ω x - p.1 * x 1 - p.2) 0 := by
  let μU : Measure E2 := volume.restrict PDE.upperHalfPlane
  have hω_adm := (mem_maximizerSet_iff.mp hω).1
  rw [mem_admissibleSet_iff] at hω_adm
  obtain ⟨hω2, hω1, himp_int, hω_nn, himp_eq, hmass_le⟩ := hω_adm
  let ω₀ : E2 → ℝ := fun x ↦ max (hω1.aestronglyMeasurable.mk ω x) 0
  have hω₀_m : Measurable ω₀ :=
    hω1.aestronglyMeasurable.stronglyMeasurable_mk.measurable.max measurable_const
  have hω₀_nn : ∀ x, 0 ≤ ω₀ x := fun _ ↦ le_max_right _ _
  have hω_ae : ω =ᵐ[μU] ω₀ := by
    filter_upwards [hω1.aestronglyMeasurable.ae_eq_mk, hω_nn] with x hmk hnn
    dsimp only [ω₀]; rw [← hmk, max_eq_left hnn]
  have hω₀_max : ω₀ ∈ maximizerSet μ ν lam := (maximizerSet_congr_ae hω_ae).mp hω
  have hω₀1 : MemLp ω₀ 1 μU := hω1.ae_eq hω_ae
  have hω₀2 : MemLp ω₀ 2 μU := hω2.ae_eq hω_ae
  have himp₀_int : IntegrableOn (fun x ↦ x 1 * ω₀ x) PDE.upperHalfPlane volume :=
    himp_int.congr_fun_ae (hω_ae.mono fun x hx ↦ by dsimp only; rw [hx])
  have himp₀_eq : impulseHalfPlane ω₀ = μ := by
    rw [impulseHalfPlane_def, ← himp_eq, impulseHalfPlane_def]
    exact integral_congr_ae (hω_ae.symm.mono fun x hx ↦ by dsimp only; rw [hx])
  have hmass₀_le : (∫ x in PDE.upperHalfPlane, ω₀ x) ≤ ν :=
    (integral_congr_ae hω_ae.symm).trans_le hmass_le
  obtain ⟨δ₀, R₀, S, hδ₀, hR₀, hSm, hS_sub, hS_ball, hS_pos, hS_lt, hS_ω₀⟩ :=
    exists_level_set_pos_measure hμ hω₀_m hω₀_nn himp₀_eq
  obtain ⟨h₁, h₂, M_c, hMc_pos, hh₁_m, hh₂_m, hh₁_supp, hh₂_supp, hh₁_bdd, hh₂_bdd,
    ih₁_0, ih₁_1, ih₂_0, ih₂_1⟩ := exists_cramer_basis hSm hS_sub hS_ball hR₀ hS_pos hS_lt
  obtain ⟨hh₁_lp1, hh₁_lp2, hh₁_imp⟩ := memLp_and_impulse_of_bdd_ball hh₁_m
    (fun x _ ↦ hh₁_bdd x) fun x _ hRx ↦ Function.notMem_support.mp fun hs ↦
      (mem_ball_zero_iff.mp (hS_ball (hh₁_supp hs))).not_ge hRx
  obtain ⟨hh₂_lp1, hh₂_lp2, hh₂_imp⟩ := memLp_and_impulse_of_bdd_ball hh₂_m
    (fun x _ ↦ hh₂_bdd x) fun x _ hRx ↦ Function.notMem_support.mp fun hs ↦
      (mem_ball_zero_iff.mp (hS_ball (hh₂_supp hs))).not_ge hRx
  let G₀ : E2 → ℝ := fun x ↦ PDE.besselPotentialHalfPlane ω₀ x - (1 / lam) * ω₀ x
  have hG₀_mul_int : ∀ {g : E2 → ℝ}, MemLp g 1 μU → MemLp g 2 μU →
      IntegrableOn (fun x ↦ G₀ x * g x) PDE.upperHalfPlane volume := by
    intro g hg1 hg2
    have h1 : IntegrableOn (fun x ↦ PDE.besselPotentialHalfPlane ω₀ x * g x)
        PDE.upperHalfPlane volume :=
      (PDE.integrableOn_mul_besselPotentialHalfPlane hg1 hω₀1 hω₀2).congr_fun
        (fun _ _ ↦ mul_comm _ _) PDE.measurableSet_upperHalfPlane
    have h2 : IntegrableOn (fun x ↦ (1 / lam) * (ω₀ x * g x)) PDE.upperHalfPlane volume :=
      Integrable.const_mul (hω₀2.integrable_mul hg2) (1 / lam)
    exact (h1.sub h2).congr_fun (fun x _ ↦ by simp only [Pi.sub_apply, G₀]; ring)
      PDE.measurableSet_upperHalfPlane
  set γ : ℝ := ∫ x in PDE.upperHalfPlane, G₀ x * h₁ x
  set W : ℝ := ∫ x in PDE.upperHalfPlane, G₀ x * h₂ x
  have haeeq₀ : ω₀ =ᵐ[μU]
      fun x ↦ lam * max (PDE.besselPotentialHalfPlane ω₀ x - W * x 1 - γ) 0 := by
    refine aeeq_lam_max_of_test_ineq hlam hω₀_m hω₀_nn hω₀1 hω₀2 hδ₀ ?_
    intro R δ h _ hδ hh_m ⟨M_h, hMh_nn, hh_bdd⟩ hh_supp hh_sign
    have hδ_pos : 0 < δ := hδ.1
    obtain ⟨hh_lp1, hh_lp2, hh_imp⟩ := memLp_and_impulse_of_bdd_ball hh_m hh_bdd hh_supp
    set c₁ : ℝ := ∫ x in PDE.upperHalfPlane, h x
    set c₂ : ℝ := ∫ x in PDE.upperHalfPlane, x 1 * h x
    let η : E2 → ℝ := fun x ↦ h x - c₁ * h₁ x - c₂ * h₂ x
    have hη_eq : η = h - c₁ • h₁ - c₂ • h₂ := by ext x; simp [η]
    have hη_lp1 : MemLp η 1 μU := by
      rw [hη_eq]; exact (hh_lp1.sub (hh₁_lp1.const_smul c₁)).sub (hh₂_lp1.const_smul c₂)
    have hη_lp2 : MemLp η 2 μU := by
      rw [hη_eq]; exact (hh_lp2.sub (hh₁_lp2.const_smul c₁)).sub (hh₂_lp2.const_smul c₂)
    have hη_imp : IntegrableOn (fun x ↦ x 1 * η x) PDE.upperHalfPlane volume :=
      ((hh_imp.sub (hh₁_imp.const_mul c₁)).sub (hh₂_imp.const_mul c₂)).congr_fun
        (fun x _ ↦ by dsimp only [η, Pi.sub_apply]; ring) PDE.measurableSet_upperHalfPlane
    have hη_int0 : ∫ x in PDE.upperHalfPlane, η x = 0 := by
      have hi_h : IntegrableOn h PDE.upperHalfPlane volume := memLp_one_iff_integrable.mp hh_lp1
      have hi_1 : IntegrableOn h₁ PDE.upperHalfPlane volume := memLp_one_iff_integrable.mp hh₁_lp1
      have hi_2 : IntegrableOn h₂ PDE.upperHalfPlane volume := memLp_one_iff_integrable.mp hh₂_lp1
      have hc : (∫ x in PDE.upperHalfPlane, η x) =
          (∫ x in PDE.upperHalfPlane, h x) - c₁ * (∫ x in PDE.upperHalfPlane, h₁ x) -
            c₂ * (∫ x in PDE.upperHalfPlane, h₂ x) := by
        rw [← integral_const_mul, ← integral_const_mul,
          ← integral_sub (f := h) (g := fun x ↦ c₁ * h₁ x) hi_h (hi_1.const_mul c₁),
          ← integral_sub (f := fun x ↦ h x - c₁ * h₁ x) (g := fun x ↦ c₂ * h₂ x)
            (hi_h.sub (hi_1.const_mul c₁)) (hi_2.const_mul c₂)]
      rw [hc, ih₁_0, ih₂_0]; dsimp only [c₁]; ring
    have hη_imp0 : impulseHalfPlane η = 0 := by
      rw [impulseHalfPlane_def]
      have hc : (∫ x in PDE.upperHalfPlane, x 1 * η x) =
          (∫ x in PDE.upperHalfPlane, x 1 * h x) -
            c₁ * (∫ x in PDE.upperHalfPlane, x 1 * h₁ x) -
            c₂ * (∫ x in PDE.upperHalfPlane, x 1 * h₂ x) := by
        rw [← integral_const_mul, ← integral_const_mul,
          ← integral_sub (f := fun x ↦ x 1 * h x) (g := fun x ↦ c₁ * (x 1 * h₁ x))
            hh_imp (hh₁_imp.const_mul c₁),
          ← integral_sub
            (f := fun x ↦ x 1 * h x - c₁ * (x 1 * h₁ x))
            (g := fun x ↦ c₂ * (x 1 * h₂ x))
            (hh_imp.sub (hh₁_imp.const_mul c₁)) (hh₂_imp.const_mul c₂)]
        exact setIntegral_congr_fun PDE.measurableSet_upperHalfPlane fun x _ ↦ by
          dsimp only [η]; ring
      rw [hc, ih₁_1, ih₂_1]; dsimp only [c₂]; ring
    set M_η : ℝ := M_h + (|c₁| + |c₂|) * M_c + 1
    have hMη_pos : 0 < M_η :=
      add_pos_of_nonneg_of_pos
        (add_nonneg hMh_nn (mul_nonneg (add_nonneg (abs_nonneg c₁) (abs_nonneg c₂)) hMc_pos.le))
        zero_lt_one
    have hη_bdd : ∀ x ∈ PDE.upperHalfPlane, |η x| ≤ M_η := fun x hxU ↦ by
      dsimp only [η]
      have h1 : |h x - c₁ * h₁ x - c₂ * h₂ x| ≤ |h x| + |c₁ * h₁ x| + |c₂ * h₂ x| := by
        calc |h x - c₁ * h₁ x - c₂ * h₂ x|
            ≤ |h x - c₁ * h₁ x| + |c₂ * h₂ x| := abs_sub _ _
          _ ≤ |h x| + |c₁ * h₁ x| + |c₂ * h₂ x| := add_le_add (abs_sub _ _) le_rfl
      have h2 : |c₁ * h₁ x| ≤ |c₁| * M_c := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hh₁_bdd x) (abs_nonneg _)
      have h3 : |c₂ * h₂ x| ≤ |c₂| * M_c := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hh₂_bdd x) (abs_nonneg _)
      have hb := hh_bdd x hxU
      dsimp only [M_η]; linarith
    have hadm : ∀ ε ∈ Ioo (0 : ℝ) (δ / M_η), ω₀ + ε • η ∈ admissibleSet μ ν := by
      intro ε hε
      rw [mem_admissibleSet_iff]
      refine ⟨hω₀2.add (hη_lp2.const_smul ε), hω₀1.add (hη_lp1.const_smul ε), ?_, ?_, ?_, ?_⟩
      · refine (himp₀_int.add (hη_imp.const_mul ε)).congr_fun
          (fun x _ ↦ by simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring)
          PDE.measurableSet_upperHalfPlane
      · filter_upwards [ae_restrict_mem PDE.measurableSet_upperHalfPlane] with x hxU
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        rcases le_or_gt δ (ω₀ x) with hge | hlt
        · have hb : |ε * η x| ≤ δ := by
            rw [abs_mul, abs_of_pos hε.1]
            calc ε * |η x| ≤ (δ / M_η) * M_η :=
                  mul_le_mul hε.2.le (hη_bdd x hxU) (abs_nonneg _) (div_pos hδ_pos hMη_pos).le
              _ = δ := div_mul_cancel₀ δ hMη_pos.ne'
          linarith [neg_abs_le (ε * η x)]
        · have hxnotS : x ∉ S := fun hxS ↦ (hlt.trans hδ.2).not_ge (hS_ω₀ x hxS)
          have hh1_0 : h₁ x = 0 := Function.notMem_support.mp fun hs ↦ hxnotS (hh₁_supp hs)
          have hh2_0 : h₂ x = 0 := Function.notMem_support.mp fun hs ↦ hxnotS (hh₂_supp hs)
          have hηx : η x = h x := by simp [η, hh1_0, hh2_0]
          rw [hηx]
          exact add_nonneg (hω₀_nn x) (mul_nonneg hε.1.le (hh_sign x hxU hlt))
      · rw [impulseHalfPlane_def]
        have hc : (∫ x in PDE.upperHalfPlane, x 1 * (ω₀ + ε • η) x) =
            impulseHalfPlane ω₀ + ε * impulseHalfPlane η := by
          rw [impulseHalfPlane_def, impulseHalfPlane_def, ← integral_const_mul,
            ← integral_add (f := fun x ↦ x 1 * ω₀ x) (g := fun x ↦ ε * (x 1 * η x))
              himp₀_int (hη_imp.const_mul ε)]
          exact setIntegral_congr_fun PDE.measurableSet_upperHalfPlane fun x _ ↦ by
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
        rw [hc, himp₀_eq, hη_imp0, mul_zero, add_zero]
      · have hi_ω₀ : IntegrableOn ω₀ PDE.upperHalfPlane volume := memLp_one_iff_integrable.mp hω₀1
        have hi_η : IntegrableOn η PDE.upperHalfPlane volume := memLp_one_iff_integrable.mp hη_lp1
        have hc : (∫ x in PDE.upperHalfPlane, (ω₀ + ε • η) x) =
            (∫ x in PDE.upperHalfPlane, ω₀ x) + ε * (∫ x in PDE.upperHalfPlane, η x) := by
          rw [← integral_const_mul,
            ← integral_add (f := ω₀) (g := fun x ↦ ε * η x) hi_ω₀ (hi_η.const_mul ε)]
          rfl
        rw [hc, hη_int0, mul_zero, add_zero]; exact hmass₀_le
    have hfvar := first_variation_le_zero hlam hμ hν hω₀_max hη_lp1 hη_lp2
      (div_pos hδ_pos hMη_pos) hadm
    have hi_Gh := hG₀_mul_int hh_lp1 hh_lp2
    have hi_G1 := hG₀_mul_int hh₁_lp1 hh₁_lp2
    have hi_G2 := hG₀_mul_int hh₂_lp1 hh₂_lp2
    have hi_h : IntegrableOn h PDE.upperHalfPlane volume := memLp_one_iff_integrable.mp hh_lp1
    have hsplit_var : (∫ x in PDE.upperHalfPlane, G₀ x * η x) =
        ∫ x in PDE.upperHalfPlane,
          (PDE.besselPotentialHalfPlane ω₀ x - W * x 1 - γ - (1 / lam) * ω₀ x) * h x := by
      have lhs_eq : (∫ x in PDE.upperHalfPlane, G₀ x * η x) =
          (∫ x in PDE.upperHalfPlane, G₀ x * h x) - c₁ * γ - c₂ * W := by
        dsimp only [γ, W]
        rw [← integral_const_mul, ← integral_const_mul,
          ← integral_sub (f := fun x ↦ G₀ x * h x) (g := fun x ↦ c₁ * (G₀ x * h₁ x))
            hi_Gh (hi_G1.const_mul c₁),
          ← integral_sub
            (f := fun x ↦ G₀ x * h x - c₁ * (G₀ x * h₁ x))
            (g := fun x ↦ c₂ * (G₀ x * h₂ x))
            (hi_Gh.sub (hi_G1.const_mul c₁)) (hi_G2.const_mul c₂)]
        exact setIntegral_congr_fun PDE.measurableSet_upperHalfPlane fun x _ ↦ by
          dsimp only [η]; ring
      have rhs_eq : (∫ x in PDE.upperHalfPlane,
            (PDE.besselPotentialHalfPlane ω₀ x - W * x 1 - γ - (1 / lam) * ω₀ x) * h x) =
          (∫ x in PDE.upperHalfPlane, G₀ x * h x) -
            W * (∫ x in PDE.upperHalfPlane, x 1 * h x) -
            γ * (∫ x in PDE.upperHalfPlane, h x) := by
        rw [← integral_const_mul, ← integral_const_mul,
          ← integral_sub (f := fun x ↦ G₀ x * h x) (g := fun x ↦ W * (x 1 * h x))
            hi_Gh (hh_imp.const_mul W),
          ← integral_sub
            (f := fun x ↦ G₀ x * h x - W * (x 1 * h x))
            (g := fun x ↦ γ * h x)
            (hi_Gh.sub (hh_imp.const_mul W)) (hi_h.const_mul γ)]
        exact setIntegral_congr_fun PDE.measurableSet_upperHalfPlane fun x _ ↦ by
          dsimp only [G₀]; ring
      rw [lhs_eq, rhs_eq]; dsimp only [c₁, c₂]; ring
    rwa [← hsplit_var]
  have haeeq : ω =ᵐ[μU]
      fun x ↦ lam * max (PDE.besselPotentialHalfPlane ω x - W * x 1 - γ) 0 := by
    filter_upwards [hω_ae, haeeq₀] with x hx1 hx2
    rw [hx1, hx2, besselPotentialHalfPlane_congr_ae hω_ae x]
  refine ⟨(W, γ), haeeq, ?_⟩
  rintro ⟨W₁, γ₁⟩ haeeq₁
  have hlam_pos : 0 < lam := zero_lt_one.trans hlam
  have hae_lin : ∀ᵐ x ∂μU, x ∈ S → (W₁ - W) * x 1 + (γ₁ - γ) = 0 := by
    filter_upwards [hω_ae, haeeq, haeeq₁] with x hx0 hx hx₁ hxS
    have hpos : 0 < ω x := (hδ₀.trans_le (hS_ω₀ x hxS)).trans_eq hx0.symm
    have hm1 : 0 < max (PDE.besselPotentialHalfPlane ω x - W * x 1 - γ) 0 :=
      pos_of_mul_pos_right (hx ▸ hpos) hlam_pos.le
    have hm2 : 0 < max (PDE.besselPotentialHalfPlane ω x - W₁ * x 1 - γ₁) 0 :=
      pos_of_mul_pos_right (hx₁ ▸ hpos) hlam_pos.le
    have hp1 : 0 ≤ PDE.besselPotentialHalfPlane ω x - W * x 1 - γ := by
      by_contra! h; rw [max_eq_right h.le] at hm1; exact lt_irrefl 0 hm1
    have hp2 : 0 ≤ PDE.besselPotentialHalfPlane ω x - W₁ * x 1 - γ₁ := by
      by_contra! h; rw [max_eq_right h.le] at hm2; exact lt_irrefl 0 hm2
    rw [max_eq_left hp1] at hx
    rw [max_eq_left hp2] at hx₁
    have heq := mul_left_cancel₀ hlam_pos.ne' (hx.symm.trans hx₁)
    linarith
  have hint_test : ∀ {g : E2 → ℝ}, Function.support g ⊆ S →
      MemLp g 1 μU → IntegrableOn (fun x ↦ x 1 * g x) PDE.upperHalfPlane volume →
      (W₁ - W) * (∫ x in PDE.upperHalfPlane, x 1 * g x) +
        (γ₁ - γ) * (∫ x in PDE.upperHalfPlane, g x) = 0 := by
    intro g hg_supp hg1 hg_imp
    have hg_int : IntegrableOn g PDE.upperHalfPlane volume := memLp_one_iff_integrable.mp hg1
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add (f := fun x ↦ (W₁ - W) * (x 1 * g x)) (g := fun x ↦ (γ₁ - γ) * g x)
        (hg_imp.const_mul (W₁ - W)) (hg_int.const_mul (γ₁ - γ))]
    have hae0 : (fun x : E2 ↦ (W₁ - W) * (x 1 * g x) + (γ₁ - γ) * g x) =ᵐ[μU] 0 := by
      filter_upwards [hae_lin] with x hlin
      by_cases hxS : x ∈ S
      · calc (W₁ - W) * (x 1 * g x) + (γ₁ - γ) * g x
            = ((W₁ - W) * x 1 + (γ₁ - γ)) * g x := by ring
          _ = 0 := by rw [hlin hxS, zero_mul]
      · have hg0 : g x = 0 := Function.notMem_support.mp fun hs ↦ hxS (hg_supp hs)
        simp [hg0]
    simpa using integral_congr_ae hae0
  have hW_eq := hint_test hh₂_supp hh₂_lp1 hh₂_imp
  rw [ih₂_1, ih₂_0, mul_one, mul_zero, add_zero] at hW_eq
  have hγ_eq := hint_test hh₁_supp hh₁_lp1 hh₁_imp
  rw [ih₁_1, ih₁_0, mul_zero, mul_one, zero_add] at hγ_eq
  exact Prod.ext (sub_eq_zero.mp hW_eq) (sub_eq_zero.mp hγ_eq)

/-- When a maximizer `ω ∈ maximizerSet μ ν lam` (`1 < lam`, `0 < μ`, `0 < ν`) satisfies the strict
mass inequality `(∫_Π ω) < ν`, unconstrained-mass variations produce a multiplier `W : ℝ` such
that `ω =ᵐ lam * max (𝒢ω - W x₂) 0` on `PDE.upperHalfPlane`. -/
theorem exists_euler_lagrange_gamma_zero_of_mass_lt {lam μ ν : ℝ} (hlam : 1 < lam) (hμ : 0 < μ)
    (hν : 0 < ν) {ω : E2 → ℝ} (hω : ω ∈ maximizerSet μ ν lam)
    (hmass_lt : (∫ x in PDE.upperHalfPlane, ω x) < ν) :
    ∃ W : ℝ, ω =ᵐ[volume.restrict PDE.upperHalfPlane]
      fun x ↦ lam * max (PDE.besselPotentialHalfPlane ω x - W * x 1) 0 := by
  let μU : Measure E2 := volume.restrict PDE.upperHalfPlane
  have hω_adm := (mem_maximizerSet_iff.mp hω).1
  rw [mem_admissibleSet_iff] at hω_adm
  obtain ⟨hω2, hω1, himp_int, hω_nn, himp_eq, _⟩ := hω_adm
  let ω₀ : E2 → ℝ := fun x ↦ max (hω1.aestronglyMeasurable.mk ω x) 0
  have hω₀_m : Measurable ω₀ :=
    hω1.aestronglyMeasurable.stronglyMeasurable_mk.measurable.max measurable_const
  have hω₀_nn : ∀ x, 0 ≤ ω₀ x := fun _ ↦ le_max_right _ _
  have hω_ae : ω =ᵐ[μU] ω₀ := by
    filter_upwards [hω1.aestronglyMeasurable.ae_eq_mk, hω_nn] with x hmk hnn
    dsimp only [ω₀]; rw [← hmk, max_eq_left hnn]
  have hω₀_max : ω₀ ∈ maximizerSet μ ν lam := (maximizerSet_congr_ae hω_ae).mp hω
  have hω₀1 : MemLp ω₀ 1 μU := hω1.ae_eq hω_ae
  have hω₀2 : MemLp ω₀ 2 μU := hω2.ae_eq hω_ae
  have himp₀_int : IntegrableOn (fun x ↦ x 1 * ω₀ x) PDE.upperHalfPlane volume :=
    himp_int.congr_fun_ae (hω_ae.mono fun x hx ↦ by dsimp only; rw [hx])
  have himp₀_eq : impulseHalfPlane ω₀ = μ := by
    rw [impulseHalfPlane_def, ← himp_eq, impulseHalfPlane_def]
    exact integral_congr_ae (hω_ae.symm.mono fun x hx ↦ by dsimp only; rw [hx])
  have hmass₀_lt : (∫ x in PDE.upperHalfPlane, ω₀ x) < ν :=
    (integral_congr_ae hω_ae.symm).trans_lt hmass_lt
  obtain ⟨δ₀, R₀, S, hδ₀, hR₀, hSm, hS_sub, hS_ball, hS_pos, hS_lt, hS_ω₀⟩ :=
    exists_level_set_pos_measure hμ hω₀_m hω₀_nn himp₀_eq
  obtain ⟨_, h₂, M_c, hMc_pos, _, hh₂_m, _, hh₂_supp, _, hh₂_bdd, _, _, _, ih₂_1⟩ :=
    exists_cramer_basis hSm hS_sub hS_ball hR₀ hS_pos hS_lt
  obtain ⟨hh₂_lp1, hh₂_lp2, hh₂_imp⟩ := memLp_and_impulse_of_bdd_ball hh₂_m
    (fun x _ ↦ hh₂_bdd x) fun x _ hRx ↦ Function.notMem_support.mp fun hs ↦
      (mem_ball_zero_iff.mp (hS_ball (hh₂_supp hs))).not_ge hRx
  let G₀ : E2 → ℝ := fun x ↦ PDE.besselPotentialHalfPlane ω₀ x - (1 / lam) * ω₀ x
  have hG₀_mul_int : ∀ {g : E2 → ℝ}, MemLp g 1 μU → MemLp g 2 μU →
      IntegrableOn (fun x ↦ G₀ x * g x) PDE.upperHalfPlane volume := by
    intro g hg1 hg2
    have h1 : IntegrableOn (fun x ↦ PDE.besselPotentialHalfPlane ω₀ x * g x)
        PDE.upperHalfPlane volume :=
      (PDE.integrableOn_mul_besselPotentialHalfPlane hg1 hω₀1 hω₀2).congr_fun
        (fun _ _ ↦ mul_comm _ _) PDE.measurableSet_upperHalfPlane
    have h2 : IntegrableOn (fun x ↦ (1 / lam) * (ω₀ x * g x)) PDE.upperHalfPlane volume :=
      Integrable.const_mul (hω₀2.integrable_mul hg2) (1 / lam)
    exact (h1.sub h2).congr_fun (fun x _ ↦ by simp only [Pi.sub_apply, G₀]; ring)
      PDE.measurableSet_upperHalfPlane
  set W : ℝ := ∫ x in PDE.upperHalfPlane, G₀ x * h₂ x
  have haeeq₀ : ω₀ =ᵐ[μU]
      fun x ↦ lam * max (PDE.besselPotentialHalfPlane ω₀ x - W * x 1 - 0) 0 := by
    refine aeeq_lam_max_of_test_ineq hlam hω₀_m hω₀_nn hω₀1 hω₀2 hδ₀ ?_
    intro R δ h _ hδ hh_m ⟨M_h, hMh_nn, hh_bdd⟩ hh_supp hh_sign
    have hδ_pos : 0 < δ := hδ.1
    obtain ⟨hh_lp1, hh_lp2, hh_imp⟩ := memLp_and_impulse_of_bdd_ball hh_m hh_bdd hh_supp
    set c₂ : ℝ := ∫ x in PDE.upperHalfPlane, x 1 * h x
    let η : E2 → ℝ := fun x ↦ h x - c₂ * h₂ x
    have hη_eq : η = h - c₂ • h₂ := by ext x; simp [η]
    have hη_lp1 : MemLp η 1 μU := by rw [hη_eq]; exact hh_lp1.sub (hh₂_lp1.const_smul c₂)
    have hη_lp2 : MemLp η 2 μU := by rw [hη_eq]; exact hh_lp2.sub (hh₂_lp2.const_smul c₂)
    have hη_imp : IntegrableOn (fun x ↦ x 1 * η x) PDE.upperHalfPlane volume :=
      (hh_imp.sub (hh₂_imp.const_mul c₂)).congr_fun
        (fun x _ ↦ by dsimp only [η, Pi.sub_apply]; ring) PDE.measurableSet_upperHalfPlane
    have hη_imp0 : impulseHalfPlane η = 0 := by
      rw [impulseHalfPlane_def]
      have hc : (∫ x in PDE.upperHalfPlane, x 1 * η x) =
          (∫ x in PDE.upperHalfPlane, x 1 * h x) -
            c₂ * (∫ x in PDE.upperHalfPlane, x 1 * h₂ x) := by
        rw [← integral_const_mul,
          ← integral_sub (f := fun x ↦ x 1 * h x) (g := fun x ↦ c₂ * (x 1 * h₂ x))
            hh_imp (hh₂_imp.const_mul c₂)]
        exact setIntegral_congr_fun PDE.measurableSet_upperHalfPlane fun x _ ↦ by
          dsimp only [η]; ring
      rw [hc, ih₂_1]; dsimp only [c₂]; ring
    set M_η : ℝ := M_h + |c₂| * M_c + 1
    have hMη_pos : 0 < M_η :=
      add_pos_of_nonneg_of_pos
        (add_nonneg hMh_nn (mul_nonneg (abs_nonneg c₂) hMc_pos.le))
        zero_lt_one
    have hη_bdd : ∀ x ∈ PDE.upperHalfPlane, |η x| ≤ M_η := fun x hxU ↦ by
      dsimp only [η]
      have h1 : |h x - c₂ * h₂ x| ≤ |h x| + |c₂| * M_c := by
        refine (abs_sub _ _).trans (add_le_add le_rfl ?_)
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hh₂_bdd x) (abs_nonneg _)
      have hb := hh_bdd x hxU
      dsimp only [M_η]; linarith
    set I_η : ℝ := |∫ x in PDE.upperHalfPlane, η x| + 1
    have hIη_pos : 0 < I_η := by dsimp only [I_η]; positivity
    set ε₀ : ℝ := min (δ / M_η) ((ν - ∫ x in PDE.upperHalfPlane, ω₀ x) / I_η)
    have hε₀_pos : 0 < ε₀ :=
      lt_min (div_pos hδ_pos hMη_pos) (div_pos (sub_pos.mpr hmass₀_lt) hIη_pos)
    have hadm : ∀ ε ∈ Ioo 0 ε₀, ω₀ + ε • η ∈ admissibleSet μ ν := by
      intro ε hε
      rw [mem_admissibleSet_iff]
      refine ⟨hω₀2.add (hη_lp2.const_smul ε), hω₀1.add (hη_lp1.const_smul ε), ?_, ?_, ?_, ?_⟩
      · refine (himp₀_int.add (hη_imp.const_mul ε)).congr_fun
          (fun x _ ↦ by simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring)
          PDE.measurableSet_upperHalfPlane
      · filter_upwards [ae_restrict_mem PDE.measurableSet_upperHalfPlane] with x hxU
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        rcases le_or_gt δ (ω₀ x) with hge | hlt
        · have hb : |ε * η x| ≤ δ := by
            rw [abs_mul, abs_of_pos hε.1]
            have hε1 : ε ≤ δ / M_η := hε.2.le.trans (min_le_left _ _)
            calc ε * |η x| ≤ (δ / M_η) * M_η :=
                  mul_le_mul hε1 (hη_bdd x hxU) (abs_nonneg _) (div_pos hδ_pos hMη_pos).le
              _ = δ := div_mul_cancel₀ δ hMη_pos.ne'
          linarith [neg_abs_le (ε * η x)]
        · have hxnotS : x ∉ S := fun hxS ↦ (hlt.trans hδ.2).not_ge (hS_ω₀ x hxS)
          have hh2_0 : h₂ x = 0 := Function.notMem_support.mp fun hs ↦ hxnotS (hh₂_supp hs)
          have hηx : η x = h x := by simp [η, hh2_0]
          rw [hηx]
          exact add_nonneg (hω₀_nn x) (mul_nonneg hε.1.le (hh_sign x hxU hlt))
      · rw [impulseHalfPlane_def]
        have hc : (∫ x in PDE.upperHalfPlane, x 1 * (ω₀ + ε • η) x) =
            impulseHalfPlane ω₀ + ε * impulseHalfPlane η := by
          rw [impulseHalfPlane_def, impulseHalfPlane_def, ← integral_const_mul,
            ← integral_add (f := fun x ↦ x 1 * ω₀ x) (g := fun x ↦ ε * (x 1 * η x))
              himp₀_int (hη_imp.const_mul ε)]
          exact setIntegral_congr_fun PDE.measurableSet_upperHalfPlane fun x _ ↦ by
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
        rw [hc, himp₀_eq, hη_imp0, mul_zero, add_zero]
      · have hi_ω₀ : IntegrableOn ω₀ PDE.upperHalfPlane volume := memLp_one_iff_integrable.mp hω₀1
        have hi_η : IntegrableOn η PDE.upperHalfPlane volume := memLp_one_iff_integrable.mp hη_lp1
        have hc : (∫ x in PDE.upperHalfPlane, (ω₀ + ε • η) x) =
            (∫ x in PDE.upperHalfPlane, ω₀ x) + ε * (∫ x in PDE.upperHalfPlane, η x) := by
          rw [← integral_const_mul,
            ← integral_add (f := ω₀) (g := fun x ↦ ε * η x) hi_ω₀ (hi_η.const_mul ε)]
          rfl
        rw [hc]
        have hε2 : ε * I_η ≤ ν - ∫ x in PDE.upperHalfPlane, ω₀ x :=
          (le_div_iff₀ hIη_pos).mp (hε.2.le.trans (min_le_right _ _))
        have habs : ε * (∫ x in PDE.upperHalfPlane, η x) ≤ ε * I_η := by
          refine mul_le_mul_of_nonneg_left ?_ hε.1.le
          dsimp only [I_η]; linarith [le_abs_self (∫ x in PDE.upperHalfPlane, η x)]
        linarith
    have hfvar := first_variation_le_zero hlam hμ hν hω₀_max hη_lp1 hη_lp2 hε₀_pos hadm
    have hi_Gh := hG₀_mul_int hh_lp1 hh_lp2
    have hi_G2 := hG₀_mul_int hh₂_lp1 hh₂_lp2
    have hsplit_var : (∫ x in PDE.upperHalfPlane, G₀ x * η x) =
        ∫ x in PDE.upperHalfPlane,
          (PDE.besselPotentialHalfPlane ω₀ x - W * x 1 - 0 - (1 / lam) * ω₀ x) * h x := by
      have lhs_eq : (∫ x in PDE.upperHalfPlane, G₀ x * η x) =
          (∫ x in PDE.upperHalfPlane, G₀ x * h x) - c₂ * W := by
        dsimp only [W]
        rw [← integral_const_mul,
          ← integral_sub (f := fun x ↦ G₀ x * h x) (g := fun x ↦ c₂ * (G₀ x * h₂ x))
            hi_Gh (hi_G2.const_mul c₂)]
        exact setIntegral_congr_fun PDE.measurableSet_upperHalfPlane fun x _ ↦ by
          dsimp only [η]; ring
      have rhs_eq : (∫ x in PDE.upperHalfPlane,
            (PDE.besselPotentialHalfPlane ω₀ x - W * x 1 - 0 - (1 / lam) * ω₀ x) * h x) =
          (∫ x in PDE.upperHalfPlane, G₀ x * h x) -
            W * (∫ x in PDE.upperHalfPlane, x 1 * h x) := by
        rw [← integral_const_mul,
          ← integral_sub (f := fun x ↦ G₀ x * h x) (g := fun x ↦ W * (x 1 * h x))
            hi_Gh (hh_imp.const_mul W)]
        exact setIntegral_congr_fun PDE.measurableSet_upperHalfPlane fun x _ ↦ by
          dsimp only [G₀]; ring
      rw [lhs_eq, rhs_eq]; dsimp only [c₂]; ring
    rwa [← hsplit_var]
  refine ⟨W, ?_⟩
  filter_upwards [hω_ae, haeeq₀] with x hx1 hx2
  rw [hx1, hx2, sub_zero, besselPotentialHalfPlane_congr_ae hω_ae x]

end Papers.arxiv_2206_02174

end
