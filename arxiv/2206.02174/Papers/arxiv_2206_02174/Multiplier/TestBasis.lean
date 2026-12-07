module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Shanfa Lai, Guolin Qin, and Weicheng Zhan, "Existence and Stability of the Lamb Dipoles for the
Quasi-Geostrophic Shallow-Water Equations", arXiv:2206.02174 (v2),
https://arxiv.org/abs/2206.02174. Original paper copyright (c) 2022 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2206_02174.Existence

import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Section 4: Almost-Everywhere Congruence, Cramer Dual Basis, and First Variation

Develops the almost-everywhere congruence invariance of the variational problem, the explicit
compactly-supported Cramer dual basis for mass and vertical-impulse moments, and the first-order
energy variation inequality used in Section 4 (`\label{sect3}`) of Shanfa Lai, Guolin Qin, and
Weicheng Zhan, *Existence and Stability of the Lamb Dipoles for the Quasi-Geostrophic Shallow-Water
Equations* (`main.tex`, `arXiv:2206.02174v2`), proved under standard
Lean axioms.

## Main declarations

* `Papers.«arxiv-2206.02174».besselPotentialHalfPlane_congr_ae`,
  `Papers.«arxiv-2206.02174».qgswEnergy_congr_ae`,
  `Papers.«arxiv-2206.02174».admissibleSet_congr_ae`,
  `Papers.«arxiv-2206.02174».maximizerSet_congr_ae`: invariance of potential, energy,
  admissibility, and maximality under almost-everywhere equality on `PDE.upperHalfPlane`.
* `Papers.«arxiv-2206.02174».exists_level_set_pos_measure`,
  `Papers.«arxiv-2206.02174».exists_cramer_basis`: bounded positive-measure superlevel set of a
  positive-impulse vorticity and dual basis `(h₁, h₂)` supported in that set.
* `Papers.«arxiv-2206.02174».first_variation_le_zero`: nonpositivity of the first variation of
  `qgswEnergy` along admissible perturbation rays `ω + ε • η`.

## Source correspondence

* `main.tex` (`arXiv:2206.02174v2`, Section 4 / `\label{sect3}`):
  - Proof of Lemma `4.1` (`\label{lm3.1}`, lines 772–800): `exists_cramer_basis`,
    `first_variation_le_zero`.

## Formalization notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Metric PDE Set
open scoped ENNReal Real Topology

namespace Papers.arxiv_2206_02174

local notation "E2" => EuclideanSpace ℝ (Fin 2)

/-! ### 1. Almost-everywhere congruence of admissible vorticities and energy -/

/-- Almost-everywhere equality on `PDE.upperHalfPlane` preserves `PDE.besselPotentialHalfPlane`
everywhere on `ℝ²`. -/
theorem besselPotentialHalfPlane_congr_ae {ω₁ ω₂ : E2 → ℝ}
    (h : ω₁ =ᵐ[volume.restrict PDE.upperHalfPlane] ω₂) (x : E2) :
    PDE.besselPotentialHalfPlane ω₁ x = PDE.besselPotentialHalfPlane ω₂ x := by
  rw [PDE.besselPotentialHalfPlane_def, PDE.besselPotentialHalfPlane_def]
  exact integral_congr_ae (h.mono fun y hy ↦ by dsimp only; rw [hy])

/-- Almost-everywhere equality on `PDE.upperHalfPlane` preserves `qgswEnergy`. -/
theorem qgswEnergy_congr_ae (lam : ℝ) {ω₁ ω₂ : E2 → ℝ}
    (h : ω₁ =ᵐ[volume.restrict PDE.upperHalfPlane] ω₂) :
    qgswEnergy lam ω₁ = qgswEnergy lam ω₂ := by
  rw [qgswEnergy_apply, qgswEnergy_apply, PDE.besselKineticEnergy_def,
    PDE.besselKineticEnergy_def]
  have hkin : (∫ x in PDE.upperHalfPlane, ω₁ x * PDE.besselPotentialHalfPlane ω₁ x) =
      ∫ x in PDE.upperHalfPlane, ω₂ x * PDE.besselPotentialHalfPlane ω₂ x :=
    integral_congr_ae (h.mono fun x hx ↦ by
      dsimp only
      rw [hx, besselPotentialHalfPlane_congr_ae h x])
  have hsq : (∫ x in PDE.upperHalfPlane, (ω₁ x) ^ 2) =
      ∫ x in PDE.upperHalfPlane, (ω₂ x) ^ 2 :=
    integral_congr_ae (h.mono fun x hx ↦ by dsimp only; rw [hx])
  rw [hkin, hsq]

/-- Almost-everywhere equality on `PDE.upperHalfPlane` preserves membership in
`admissibleSet μ ν`. -/
theorem admissibleSet_congr_ae {μ ν : ℝ} {ω₁ ω₂ : E2 → ℝ}
    (h : ω₁ =ᵐ[volume.restrict PDE.upperHalfPlane] ω₂) :
    ω₁ ∈ admissibleSet μ ν ↔ ω₂ ∈ admissibleSet μ ν := by
  have hint_eq : (∫ x in PDE.upperHalfPlane, ω₁ x) = ∫ x in PDE.upperHalfPlane, ω₂ x :=
    integral_congr_ae h
  have himp_ae : (fun x : E2 ↦ x 1 * ω₁ x) =ᵐ[volume.restrict PDE.upperHalfPlane]
      fun x : E2 ↦ x 1 * ω₂ x :=
    h.mono fun x hx ↦ by dsimp only; rw [hx]
  have himp_eq : impulseHalfPlane ω₁ = impulseHalfPlane ω₂ := by
    rw [impulseHalfPlane_def, impulseHalfPlane_def]
    exact integral_congr_ae himp_ae
  rw [mem_admissibleSet_iff, mem_admissibleSet_iff, hint_eq, himp_eq]
  exact ⟨fun ⟨h2, h1, hi, hnn, hm, hn⟩ ↦
      ⟨h2.ae_eq h, h1.ae_eq h, hi.congr_fun_ae himp_ae,
        (h.and hnn).mono fun _ ⟨hx1, hx2⟩ ↦ hx1 ▸ hx2, hm, hn⟩,
    fun ⟨h2, h1, hi, hnn, hm, hn⟩ ↦
      ⟨h2.ae_eq h.symm, h1.ae_eq h.symm, hi.congr_fun_ae himp_ae.symm,
        (h.and hnn).mono fun _ ⟨hx1, hx2⟩ ↦ hx1.symm ▸ hx2, hm, hn⟩⟩

/-- Almost-everywhere equality on `PDE.upperHalfPlane` preserves membership in
`maximizerSet μ ν lam`. -/
theorem maximizerSet_congr_ae {μ ν lam : ℝ} {ω₁ ω₂ : E2 → ℝ}
    (h : ω₁ =ᵐ[volume.restrict PDE.upperHalfPlane] ω₂) :
    ω₁ ∈ maximizerSet μ ν lam ↔ ω₂ ∈ maximizerSet μ ν lam := by
  rw [mem_maximizerSet_iff, mem_maximizerSet_iff, admissibleSet_congr_ae h,
    qgswEnergy_congr_ae lam h]

/-! ### 2. Cramer test basis and first-order energy variation -/

private lemma volume_second_eq_const_zero (c : ℝ) : volume {x : E2 | x 1 = c} = 0 := by
  let e : ℝ × ℝ ≃ᵐ E2 :=
    (MeasurableEquiv.finTwoArrow).symm.trans (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))
  have hmp : MeasurePreserving e (volume.prod volume) volume := by
    have h2 : MeasurePreserving (@MeasurableEquiv.finTwoArrow ℝ _).symm
        (volume.prod volume) volume := by
      rw [← Measure.volume_eq_prod]; exact (volume_preserving_finTwoArrow ℝ).symm
    exact (PiLp.volume_preserving_toLp (Fin 2)).comp h2
  have hpre : e ⁻¹' {x : E2 | x 1 = c} = univ ×ˢ ({c} : Set ℝ) := by
    ext ⟨a, b⟩; simp [e]
  have hm : MeasurableSet {x : E2 | x 1 = c} :=
    measurableSet_eq_fun (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.measurable
      measurable_const
  rw [← hmp.map_eq, Measure.map_apply e.measurable hm, hpre, Measure.prod_prod,
    measure_singleton, mul_zero]

/-- Any measurable function on `PDE.upperHalfPlane` that is uniformly bounded and vanishes outside
a ball belongs to `L¹(Π) ∩ L²(Π)` with integrable vertical-impulse density `x₂ η(x)`. -/
theorem memLp_and_impulse_of_bdd_ball {η : E2 → ℝ} {M R : ℝ}
    (hη_meas : Measurable η)
    (hη_bdd : ∀ x ∈ PDE.upperHalfPlane, |η x| ≤ M)
    (hη_supp : ∀ x ∈ PDE.upperHalfPlane, R ≤ ‖x‖ → η x = 0) :
    MemLp η 1 (volume.restrict PDE.upperHalfPlane) ∧
    MemLp η 2 (volume.restrict PDE.upperHalfPlane) ∧
    IntegrableOn (fun x ↦ x 1 * η x) PDE.upperHalfPlane volume := by
  let μU : Measure E2 := volume.restrict PDE.upperHalfPlane
  let B : Set E2 := Metric.ball 0 R
  have hB_fin : μU B ≠ (∞ : ℝ≥0∞) :=
    ((Measure.restrict_apply_le _ B).trans_lt measure_ball_lt_top).ne
  have hae_ind : B.indicator η =ᵐ[μU] η := by
    filter_upwards [ae_restrict_mem PDE.measurableSet_upperHalfPlane] with x hx
    by_cases hxB : x ∈ B
    · exact indicator_of_mem hxB η
    · rw [indicator_of_notMem hxB]
      have hge : R ≤ ‖x‖ := by simpa [B, mem_ball_zero_iff] using hxB
      exact (hη_supp x hx hge).symm
  have hlp : ∀ p : ℝ≥0∞, MemLp η p μU := fun p ↦ by
    refine ( ?_ : MemLp (B.indicator η) p μU).ae_eq hae_ind
    rw [memLp_indicator_iff_restrict measurableSet_ball.nullMeasurableSet]
    have : Fact (μU B < ∞) := ⟨lt_top_iff_ne_top.mpr hB_fin⟩
    refine MemLp.of_bound hη_meas.aestronglyMeasurable M ?_
    filter_upwards [ae_restrict_mem measurableSet_ball,
      ae_mono Measure.restrict_le_self (ae_restrict_mem PDE.measurableSet_upperHalfPlane)]
      with x _ hxU
    rw [Real.norm_eq_abs]
    exact hη_bdd x hxU
  refine ⟨hlp 1, hlp 2, ?_⟩
  rw [IntegrableOn, ← memLp_one_iff_integrable]
  have hae_imp : B.indicator (fun x : E2 ↦ x 1 * η x) =ᵐ[μU] fun x : E2 ↦ x 1 * η x := by
    filter_upwards [hae_ind] with x hx
    by_cases hxB : x ∈ B <;> simp [B, hxB] at hx ⊢; simp [hx]
  refine ( ?_ : MemLp (B.indicator fun x : E2 ↦ x 1 * η x) 1 μU).ae_eq hae_imp
  rw [memLp_indicator_iff_restrict measurableSet_ball.nullMeasurableSet]
  have : Fact (μU B < ∞) := ⟨lt_top_iff_ne_top.mpr hB_fin⟩
  refine MemLp.of_bound
    (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.measurable.mul
      hη_meas).aestronglyMeasurable)
    (max R 0 * M) ?_
  filter_upwards [ae_restrict_mem measurableSet_ball,
    ae_mono Measure.restrict_le_self (ae_restrict_mem PDE.measurableSet_upperHalfPlane)]
    with x hxB hxU
  have hx1 : |x 1| ≤ max R 0 := by
    have h1 : |x 1| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x 1
    have h2 : ‖x‖ < R := by simpa [B, mem_ball_zero_iff] using hxB
    exact (h1.trans h2.le).trans (le_max_left R 0)
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul hx1 (hη_bdd x hxU) (abs_nonneg _) (le_max_right R 0)

/-- Any nonnegative measurable function `ω` on `PDE.upperHalfPlane` with strictly positive vertical
impulse `impulseHalfPlane ω = μ > 0` admits a bounded measurable superlevel set `S ⊆ Π` of
positive finite Lebesgue measure on which `ω ≥ δ₀ > 0`. -/
theorem exists_level_set_pos_measure {μ : ℝ} (hμ : 0 < μ) {ω : E2 → ℝ}
    (hω_meas : Measurable ω) (hω_nn : ∀ x, 0 ≤ ω x)
    (himp : impulseHalfPlane ω = μ) :
    ∃ (δ₀ R₀ : ℝ) (S : Set E2),
      0 < δ₀ ∧ 0 < R₀ ∧ MeasurableSet S ∧ S ⊆ PDE.upperHalfPlane ∧
      S ⊆ Metric.ball 0 R₀ ∧ 0 < volume S ∧ volume S < (∞ : ℝ≥0∞) ∧
      ∀ x ∈ S, δ₀ ≤ ω x := by
  let A : ℕ → Set E2 := fun n ↦
    (PDE.upperHalfPlane ∩ Metric.ball 0 ((n : ℝ) + 1)) ∩ {x | 1 / ((n : ℝ) + 1) ≤ ω x}
  have hAm : ∀ n, MeasurableSet (A n) := fun n ↦
    (PDE.measurableSet_upperHalfPlane.inter measurableSet_ball).inter
      (measurableSet_le measurable_const hω_meas)
  have hex : ∃ n, 0 < volume (A n) := by
    by_contra! hall
    have h0 : ∀ n, volume (A n) = 0 := fun n ↦ le_antisymm (hall n) bot_le
    have hunion : PDE.upperHalfPlane ∩ {x : E2 | 0 < ω x} ⊆ ⋃ n, A n := by
      rintro x ⟨hxU, hxpos : 0 < ω x⟩
      obtain ⟨n₁, hn₁⟩ := exists_nat_gt ‖x‖
      obtain ⟨n₂, hn₂⟩ := exists_nat_one_div_lt hxpos
      refine mem_iUnion.mpr ⟨max n₁ n₂, ⟨hxU, ?_⟩, ?_⟩
      · rw [mem_ball_zero_iff]
        have hle : (n₁ : ℝ) ≤ (max n₁ n₂ : ℕ) := Nat.cast_le.mpr (le_max_left n₁ n₂)
        linarith
      · change 1 / (((max n₁ n₂ : ℕ) : ℝ) + 1) ≤ ω x
        have hle : (n₂ : ℝ) + 1 ≤ (max n₁ n₂ : ℕ) + 1 := by
          exact_mod_cast Nat.add_le_add_right (le_max_right n₁ n₂) 1
        exact (one_div_le_one_div_of_le (by positivity) hle).trans hn₂.le
    have hnull : volume (PDE.upperHalfPlane ∩ {x : E2 | 0 < ω x}) = 0 :=
      measure_mono_null hunion (measure_iUnion_null h0)
    have hae0 : (fun x : E2 ↦ x 1 * ω x) =ᵐ[volume.restrict PDE.upperHalfPlane] 0 := by
      rw [EventuallyEq, ae_restrict_iff' PDE.measurableSet_upperHalfPlane]
      filter_upwards [measure_eq_zero_iff_ae_notMem.mp hnull] with x hxnot hxU
      have hle0 : ω x ≤ 0 := not_lt.mp fun hpos ↦ hxnot ⟨hxU, hpos⟩
      rw [Pi.zero_apply, le_antisymm hle0 (hω_nn x), mul_zero]
    have hzero_int : ∫ x in PDE.upperHalfPlane, x 1 * ω x = 0 := by
      simpa using integral_congr_ae hae0
    rw [impulseHalfPlane_def, hzero_int] at himp
    linarith
  obtain ⟨n, hn⟩ := hex
  have hA_U : A n ⊆ PDE.upperHalfPlane := fun _ hx ↦ hx.1.1
  have hA_B : A n ⊆ Metric.ball 0 ((n : ℝ) + 1) := fun _ hx ↦ hx.1.2
  have hA_ω : ∀ x ∈ A n, 1 / ((n : ℝ) + 1) ≤ ω x := fun _ hx ↦ hx.2
  exact ⟨1 / ((n : ℝ) + 1), (n : ℝ) + 1, A n, by positivity, by positivity, hAm n,
    hA_U, hA_B, hn, (measure_mono hA_B).trans_lt measure_ball_lt_top, hA_ω⟩

/-- On any bounded measurable set `S ⊆ PDE.upperHalfPlane` of positive finite Lebesgue measure,
there exist bounded measurable functions `h₁, h₂` supported in `S` forming a dual basis to the
mass functional `∫_Π h` and the vertical-impulse functional `∫_Π x₂ h`. -/
theorem exists_cramer_basis {S : Set E2} {R₀ : ℝ}
    (hSm : MeasurableSet S) (hS_sub : S ⊆ PDE.upperHalfPlane)
    (hS_ball : S ⊆ Metric.ball 0 R₀) (hR₀ : 0 < R₀)
    (hS_pos : 0 < volume S) (hS_lt : volume S < (∞ : ℝ≥0∞)) :
    ∃ (h₁ h₂ : E2 → ℝ) (M_c : ℝ),
      0 < M_c ∧ Measurable h₁ ∧ Measurable h₂ ∧
      Function.support h₁ ⊆ S ∧ Function.support h₂ ⊆ S ∧
      (∀ x, |h₁ x| ≤ M_c) ∧ (∀ x, |h₂ x| ≤ M_c) ∧
      (∫ x in PDE.upperHalfPlane, h₁ x) = 1 ∧
      (∫ x in PDE.upperHalfPlane, x 1 * h₁ x) = 0 ∧
      (∫ x in PDE.upperHalfPlane, h₂ x) = 0 ∧
      (∫ x in PDE.upperHalfPlane, x 1 * h₂ x) = 1 := by
  set volS : ℝ := (volume S).toReal
  have hvolS_pos : 0 < volS := ENNReal.toReal_pos hS_pos.ne' hS_lt.ne
  have hrestr : (volume.restrict PDE.upperHalfPlane).restrict S = volume.restrict S := by
    rw [Measure.restrict_restrict hSm, inter_eq_left.mpr hS_sub]
  have hx1_le : ∀ x ∈ S, |x 1| ≤ R₀ := fun x hx ↦ by
    have h1 : |x 1| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x 1
    exact h1.trans (mem_ball_zero_iff.mp (hS_ball hx)).le
  have hint_const : ∀ c : ℝ, IntegrableOn (fun _ : E2 ↦ c) S volume := fun _ ↦
    integrableOn_const (hs := hS_lt.ne)
  have hint_x1 : IntegrableOn (fun x : E2 ↦ x 1) S volume := by
    refine (hint_const R₀).mono'
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem hSm] with x hx
    rw [Real.norm_eq_abs]; exact hx1_le x hx
  set m : ℝ := (∫ x in S, x 1) / volS
  have hint_sub : IntegrableOn (fun x : E2 ↦ x 1 - m) S volume := hint_x1.sub (hint_const m)
  have hint_sq : IntegrableOn (fun x : E2 ↦ (x 1 - m) ^ 2) S volume := by
    refine (hint_const ((R₀ + |m|) ^ 2)).mono'
      (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.sub
        continuous_const).pow 2).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem hSm] with x hx
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hb : |x 1 - m| ≤ R₀ + |m| := (abs_sub _ _).trans (add_le_add (hx1_le x hx) le_rfl)
    exact sq_le_sq.mpr (hb.trans_eq (abs_of_pos (by positivity)).symm)
  set V : ℝ := ∫ x in S, (x 1 - m) ^ 2
  have hV_pos : 0 < V := by
    dsimp only [V]
    rw [setIntegral_pos_iff_support_of_nonneg_ae (Eventually.of_forall fun _ ↦ sq_nonneg _)
      hint_sq]
    have hsub : S \ {x : E2 | x 1 = m} ⊆
        (Function.support fun x : E2 ↦ (x 1 - m) ^ 2) ∩ S := by
      intro x ⟨hxS, hne⟩
      exact ⟨pow_ne_zero 2 (sub_ne_zero.mpr hne), hxS⟩
    have hmeas_eq : volume (S \ {x : E2 | x 1 = m}) = volume S :=
      measure_sdiff_null (volume_second_eq_const_zero m)
    exact (hmeas_eq ▸ hS_pos).trans_le (measure_mono hsub)
  let h₂ : E2 → ℝ := S.indicator (fun x ↦ (x 1 - m) / V)
  let h₁ : E2 → ℝ := S.indicator (fun x ↦ 1 / volS - m * ((x 1 - m) / V))
  have hm_sub : ∫ x in S, (x 1 - m) = 0 := by
    rw [integral_sub hint_x1 (hint_const m), setIntegral_const, measureReal_def, smul_eq_mul]
    change (∫ x in S, x 1) - volS * ((∫ x in S, x 1) / volS) = 0
    rw [mul_div_cancel₀ _ hvolS_pos.ne', sub_self]
  have ih₂_0 : ∫ x in PDE.upperHalfPlane, h₂ x = 0 := by
    dsimp only [h₂]
    rw [integral_indicator hSm, hrestr, show (fun x : E2 ↦ (x 1 - m) / V) =
      fun x ↦ V⁻¹ * (x 1 - m) from funext fun _ ↦ div_eq_inv_mul _ _,
      integral_const_mul, hm_sub, mul_zero]
  have ih₂_1 : ∫ x in PDE.upperHalfPlane, x 1 * h₂ x = 1 := by
    have heq : (fun x : E2 ↦ x 1 * h₂ x) =
        S.indicator (fun x ↦ V⁻¹ * ((x 1 - m) ^ 2 + m * (x 1 - m))) := by
      ext x
      by_cases hx : x ∈ S
      · simp only [h₂, indicator_of_mem hx]; field_simp [hV_pos.ne']; ring
      · simp [h₂, hx]
    rw [heq, integral_indicator hSm, hrestr, integral_const_mul,
      integral_add hint_sq (hint_sub.const_mul m), integral_const_mul, hm_sub, mul_zero, add_zero]
    exact inv_mul_cancel₀ hV_pos.ne'
  have ih₁_0 : ∫ x in PDE.upperHalfPlane, h₁ x = 1 := by
    have heq : h₁ = fun x ↦ S.indicator (fun _ ↦ 1 / volS) x - m * h₂ x := by
      ext x; by_cases hx : x ∈ S <;> simp [h₁, h₂, hx]
    have hint1 : IntegrableOn (S.indicator fun _ : E2 ↦ 1 / volS) PDE.upperHalfPlane volume := by
      rw [IntegrableOn, integrable_indicator_iff hSm, IntegrableOn, hrestr]; exact hint_const _
    have hint2 : IntegrableOn h₂ PDE.upperHalfPlane volume := by
      dsimp only [h₂]
      rw [IntegrableOn, integrable_indicator_iff hSm, IntegrableOn, hrestr]
      exact hint_sub.div_const V
    rw [heq, integral_sub hint1 (hint2.const_mul m), integral_indicator hSm, hrestr,
      setIntegral_const, measureReal_def, smul_eq_mul, integral_const_mul, ih₂_0, mul_zero,
      sub_zero]
    change volS * (1 / volS) = 1
    exact mul_one_div_cancel hvolS_pos.ne'
  have ih₁_1 : ∫ x in PDE.upperHalfPlane, x 1 * h₁ x = 0 := by
    have heq : (fun x : E2 ↦ x 1 * h₁ x) =
        fun x ↦ S.indicator (fun x ↦ (1 / volS) * x 1) x - m * (x 1 * h₂ x) := by
      ext x; by_cases hx : x ∈ S <;> simp [h₁, h₂, hx]; ring
    have hint1 : IntegrableOn (S.indicator fun x : E2 ↦ (1 / volS) * x 1)
        PDE.upperHalfPlane volume := by
      rw [IntegrableOn, integrable_indicator_iff hSm, IntegrableOn, hrestr]
      exact hint_x1.const_mul _
    have hint2 : IntegrableOn (fun x : E2 ↦ x 1 * h₂ x) PDE.upperHalfPlane volume := by
      have h2eq : (fun x : E2 ↦ x 1 * h₂ x) =
          S.indicator (fun x ↦ V⁻¹ * ((x 1 - m) ^ 2 + m * (x 1 - m))) := by
        ext x; by_cases hx : x ∈ S
        · simp only [h₂, indicator_of_mem hx]; field_simp [hV_pos.ne']; ring
        · simp [h₂, hx]
      rw [h2eq, IntegrableOn, integrable_indicator_iff hSm, IntegrableOn, hrestr]
      exact (hint_sq.add (hint_sub.const_mul m)).const_mul V⁻¹
    rw [heq, integral_sub hint1 (hint2.const_mul m), integral_indicator hSm, hrestr,
      integral_const_mul, integral_const_mul, ih₂_1, mul_one]
    dsimp only [m]
    ring
  set B₂ : ℝ := (R₀ + |m|) / V
  set M_c : ℝ := 1 / volS + (1 + |m|) * B₂ + 1
  have hB₂_nn : 0 ≤ B₂ := div_nonneg (add_nonneg hR₀.le (abs_nonneg m)) hV_pos.le
  have hMc_pos : 0 < M_c := by
    dsimp only [M_c]
    have h1 : 0 ≤ 1 / volS := (one_div_pos.mpr hvolS_pos).le
    have h2 : 0 ≤ (1 + |m|) * B₂ := mul_nonneg (by positivity) hB₂_nn
    linarith
  have hh₂_bdd : ∀ x, |h₂ x| ≤ B₂ := fun x ↦ by
    by_cases hx : x ∈ S
    · simp only [h₂, indicator_of_mem hx, abs_div, abs_of_pos hV_pos]
      refine div_le_div_of_nonneg_right ?_ hV_pos.le
      exact (abs_sub _ _).trans (add_le_add (hx1_le x hx) le_rfl)
    · simp only [h₂, indicator_of_notMem hx, abs_zero]; exact hB₂_nn
  have hh₁_bdd : ∀ x, |h₁ x| ≤ M_c := fun x ↦ by
    have heq : h₁ x = S.indicator (fun _ ↦ 1 / volS) x - m * h₂ x := by
      by_cases hx : x ∈ S <;> simp [h₁, h₂, hx]
    rw [heq]
    have h1 : |S.indicator (fun _ : E2 ↦ 1 / volS) x| ≤ 1 / volS := by
      by_cases hx : x ∈ S
      · rw [indicator_of_mem hx, abs_of_pos (one_div_pos.mpr hvolS_pos)]
      · rw [indicator_of_notMem hx, abs_zero]
        exact (one_div_pos.mpr hvolS_pos).le
    have h2 : |m * h₂ x| ≤ |m| * B₂ := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hh₂_bdd x) (abs_nonneg m)
    calc |S.indicator (fun _ : E2 ↦ 1 / volS) x - m * h₂ x|
        ≤ |S.indicator (fun _ : E2 ↦ 1 / volS) x| + |m * h₂ x| := abs_sub _ _
      _ ≤ 1 / volS + |m| * B₂ := add_le_add h1 h2
      _ ≤ M_c := by dsimp only [M_c]; linarith
  have hx1_m : Measurable (fun x : E2 ↦ x 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.measurable
  refine ⟨h₁, h₂, M_c, hMc_pos,
    (measurable_const.sub (measurable_const.mul ((hx1_m.sub measurable_const).div_const
      V))).indicator hSm,
    ((hx1_m.sub measurable_const).div_const V).indicator hSm,
    Set.support_indicator_subset, Set.support_indicator_subset,
    hh₁_bdd, fun x ↦ (hh₂_bdd x).trans (by
      have hvol_nn : 0 ≤ 1 / volS := (one_div_pos.mpr hvolS_pos).le
      have hmB_nn : 0 ≤ |m| * B₂ := mul_nonneg (abs_nonneg m) hB₂_nn
      dsimp only [M_c]; linarith),
    ih₁_0, ih₁_1, ih₂_0, ih₂_1⟩

private lemma qgswEnergy_add_smul_eq {lam : ℝ} (hlam : 0 < lam) {ω η : E2 → ℝ}
    (hω1 : MemLp ω 1 (volume.restrict PDE.upperHalfPlane))
    (hω2 : MemLp ω 2 (volume.restrict PDE.upperHalfPlane))
    (hη1 : MemLp η 1 (volume.restrict PDE.upperHalfPlane))
    (hη2 : MemLp η 2 (volume.restrict PDE.upperHalfPlane)) (ε : ℝ) :
    qgswEnergy lam (ω + ε • η) - qgswEnergy lam ω =
      ε * (∫ x in PDE.upperHalfPlane,
        (PDE.besselPotentialHalfPlane ω x - (1 / lam) * ω x) * η x) +
      ε ^ 2 * qgswEnergy lam η := by
  have hkin := PDE.besselKineticEnergy_add hω1 hω2 (hη1.const_smul ε) (hη2.const_smul ε)
  have hkin_smul : PDE.besselKineticEnergy (ε • η) = ε ^ 2 * PDE.besselKineticEnergy η := by
    rw [PDE.besselKineticEnergy_def, PDE.besselKineticEnergy_def]
    have hc : (∫ x in PDE.upperHalfPlane, (ε • η) x * PDE.besselPotentialHalfPlane (ε • η) x) =
        ε ^ 2 * ∫ x in PDE.upperHalfPlane, η x * PDE.besselPotentialHalfPlane η x := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun PDE.measurableSet_upperHalfPlane fun x _ ↦ ?_
      simp only [Pi.smul_apply, smul_eq_mul, PDE.besselPotentialHalfPlane_smul]
      ring
    rw [hc]; ring
  have hcross : (∫ x in PDE.upperHalfPlane, ω x * PDE.besselPotentialHalfPlane (ε • η) x) =
      ε * ∫ x in PDE.upperHalfPlane, η x * PDE.besselPotentialHalfPlane ω x := by
    have hc : (∫ x in PDE.upperHalfPlane, ω x * PDE.besselPotentialHalfPlane (ε • η) x) =
        ε * ∫ x in PDE.upperHalfPlane, ω x * PDE.besselPotentialHalfPlane η x := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun PDE.measurableSet_upperHalfPlane fun x _ ↦ ?_
      rw [PDE.besselPotentialHalfPlane_smul]; ring
    rw [hc, PDE.integral_mul_besselPotentialHalfPlane_symm hω1 hη1 hη2]
  have hi_ω2 : IntegrableOn (fun x ↦ (ω x) ^ 2) PDE.upperHalfPlane volume := hω2.integrable_sq
  have hi_ωη : IntegrableOn (fun x ↦ ω x * η x) PDE.upperHalfPlane volume :=
    hω2.integrable_mul hη2
  have hi_η2 : IntegrableOn (fun x ↦ (η x) ^ 2) PDE.upperHalfPlane volume := hη2.integrable_sq
  have hsq : (∫ x in PDE.upperHalfPlane, ((ω + ε • η) x) ^ 2) =
      (∫ x in PDE.upperHalfPlane, (ω x) ^ 2) +
        2 * ε * (∫ x in PDE.upperHalfPlane, ω x * η x) +
        ε ^ 2 * (∫ x in PDE.upperHalfPlane, (η x) ^ 2) := by
    have hcongr : (∫ x in PDE.upperHalfPlane, ((ω + ε • η) x) ^ 2) =
        ∫ x in PDE.upperHalfPlane,
          (((ω x) ^ 2 + (2 * ε) * (ω x * η x)) + ε ^ 2 * (η x) ^ 2) :=
      setIntegral_congr_fun PDE.measurableSet_upperHalfPlane fun x _ ↦ by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [hcongr,
      integral_add (f := fun x ↦ (ω x) ^ 2 + (2 * ε) * (ω x * η x))
        (g := fun x ↦ ε ^ 2 * (η x) ^ 2)
        (Integrable.add hi_ω2 (hi_ωη.const_mul (2 * ε))) (hi_η2.const_mul (ε ^ 2)),
      integral_add (f := fun x ↦ (ω x) ^ 2) (g := fun x ↦ (2 * ε) * (ω x * η x))
        hi_ω2 (hi_ωη.const_mul (2 * ε)),
      integral_const_mul, integral_const_mul]
  have hi_pot : IntegrableOn (fun x : E2 ↦ PDE.besselPotentialHalfPlane ω x * η x)
      PDE.upperHalfPlane volume :=
    (PDE.integrableOn_mul_besselPotentialHalfPlane hη1 hω1 hω2).congr_fun
      (fun _ _ ↦ mul_comm _ _) PDE.measurableSet_upperHalfPlane
  have hi_pen : IntegrableOn (fun x : E2 ↦ (1 / lam) * ω x * η x) PDE.upperHalfPlane volume :=
    IntegrableOn.congr_fun (hi_ωη.const_mul (1 / lam))
      (fun _ _ ↦ by ring) PDE.measurableSet_upperHalfPlane
  have hlin : (∫ x in PDE.upperHalfPlane,
        (PDE.besselPotentialHalfPlane ω x - (1 / lam) * ω x) * η x) =
      (∫ x in PDE.upperHalfPlane, η x * PDE.besselPotentialHalfPlane ω x) -
        (1 / lam) * (∫ x in PDE.upperHalfPlane, ω x * η x) := by
    have hc : (∫ x in PDE.upperHalfPlane,
          (PDE.besselPotentialHalfPlane ω x - (1 / lam) * ω x) * η x) =
        ∫ x in PDE.upperHalfPlane,
          (PDE.besselPotentialHalfPlane ω x * η x - ((1 / lam) * ω x * η x)) :=
      setIntegral_congr_fun PDE.measurableSet_upperHalfPlane fun x _ ↦ sub_mul _ _ _
    rw [hc, integral_sub hi_pot hi_pen]
    congr 1
    · exact setIntegral_congr_fun PDE.measurableSet_upperHalfPlane fun x _ ↦ mul_comm _ _
    · rw [← integral_const_mul]
      exact setIntegral_congr_fun PDE.measurableSet_upperHalfPlane fun x _ ↦ by ring
  rw [qgswEnergy_apply, qgswEnergy_apply, qgswEnergy_apply, hkin, hkin_smul, hcross, hsq, hlin]
  field_simp [hlam.ne']
  ring

/-- Along any perturbation `η ∈ L¹(Π) ∩ L²(Π)` around a maximizer `ω ∈ maximizerSet μ ν lam`
such that `ω + ε • η ∈ admissibleSet μ ν` for all `ε ∈ (0, ε₀)`, the first-order energy
variation is nonpositive. -/
theorem first_variation_le_zero {lam μ ν : ℝ} (hlam : 1 < lam) (hμ : 0 < μ) (hν : 0 < ν)
    {ω η : E2 → ℝ} (hω : ω ∈ maximizerSet μ ν lam)
    (hη1 : MemLp η 1 (volume.restrict PDE.upperHalfPlane))
    (hη2 : MemLp η 2 (volume.restrict PDE.upperHalfPlane))
    {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    (hadm : ∀ ε ∈ Ioo 0 ε₀, ω + ε • η ∈ admissibleSet μ ν) :
    ∫ x in PDE.upperHalfPlane,
      (PDE.besselPotentialHalfPlane ω x - (1 / lam) * ω x) * η x ≤ 0 := by
  obtain ⟨-, hbdd, -, -⟩ := supEnergy_pos_and_le hlam hμ hν
  rw [mem_maximizerSet_iff] at hω
  obtain ⟨hω_adm, hω_sup⟩ := hω
  rw [mem_admissibleSet_iff] at hω_adm
  obtain ⟨hω2, hω1, -, -, -, -⟩ := hω_adm
  set I : ℝ := ∫ x in PDE.upperHalfPlane,
    (PDE.besselPotentialHalfPlane ω x - (1 / lam) * ω x) * η x
  by_contra! hI_pos
  set Q : ℝ := |qgswEnergy lam η| + 1
  have hQ_pos : 0 < Q := by dsimp only [Q]; positivity
  set ε : ℝ := min (ε₀ / 2) (I / (2 * Q))
  have hε_pos : 0 < ε := lt_min (half_pos hε₀) (by positivity)
  have hε_lt : ε < ε₀ := (min_le_left _ _).trans_lt (half_lt_self hε₀)
  have hub : qgswEnergy lam (ω + ε • η) ≤ qgswEnergy lam ω := by
    rw [hω_sup, supEnergy_def]
    exact le_csSup hbdd ⟨ω + ε • η, hadm ε ⟨hε_pos, hε_lt⟩, rfl⟩
  have hquad := qgswEnergy_add_smul_eq (zero_lt_one.trans hlam) hω1 hω2 hη1 hη2 ε
  have hεQ : ε * |qgswEnergy lam η| ≤ I / 2 := by
    calc ε * |qgswEnergy lam η|
        ≤ (I / (2 * Q)) * Q :=
          mul_le_mul (min_le_right _ _) (by dsimp only [Q]; linarith) (abs_nonneg _)
            (div_nonneg hI_pos.le (by positivity))
      _ = I / 2 := by field_simp [hQ_pos.ne']
  have hrem : -(ε * (I / 2)) ≤ ε ^ 2 * qgswEnergy lam η := by
    have h1 : -(ε * |qgswEnergy lam η|) ≤ ε * qgswEnergy lam η := by
      nlinarith [neg_abs_le (qgswEnergy lam η), hε_pos]
    nlinarith [hε_pos]
  nlinarith [hε_pos, hI_pos]

end Papers.arxiv_2206_02174

end
