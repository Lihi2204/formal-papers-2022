/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Title: Singularly Perturbed Averaging with Application to Bio-Inspired 3D Source Seeking
   Creators: Mahmoud Abdelgalil, Asmaa Eldesoukey, Haithem Taha
   Source: arXiv:2203.16808 (v1, 2022-03-31), https://arxiv.org/abs/2203.16808
   Copyright: Copyright (c) 2022 Mahmoud Abdelgalil, Asmaa Eldesoukey, Haithem Taha
   License: Creative Commons Attribution 4.0 International (CC BY 4.0),
            https://creativecommons.org/licenses/by/4.0/
            (https://creativecommons.org/licenses/by/4.0/legalcode)
   Warranty disclaimer: Adapted and provided without warranties (CC BY 4.0 Section 5).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint.
   Non-endorsement: The original authors do not endorse this adapted work.
-/

public import Papers.arxiv_2203_16808.BoundaryLayerLemma

/-!
# Singularly Perturbed Trajectory Approximation (Proposition B.1) and Theorem II.1
(`arXiv:2203.16808v1`)

Main singular perturbation results for Abdelgalil, Eldesoukey, and Taha, *Singularly Perturbed
Averaging with Application to Bio-Inspired 3D Source Seeking* (`arXiv:2203.16808v1`,
`3d_source_seeking.tex`):

1. **Proposition B.1 (`\thlabel{prop:A}`, `singPert_trajectory_approx_on`,
   `singPert_trajectory_approx`)**: combining the fast-time boundary-layer approximation
   (`Papers.arxiv_2203_16808.shifted_trajectory_approx_on`), the inverse near-identity
   coordinate transformation (`Papers.arxiv_2203_16808.nearIdY`), and second-order periodic
   averaging (`Papers.arxiv_2203_16808.secondOrderAvg_trajectory_approx_on`), for sufficiently
   large `ω`, unique trajectories `(x, y)` of the singularly perturbed system exist on
   `[t₀, t₀ + t_f]` and satisfy
   `‖x(t) - \bar{x}(t)‖ < D` and `‖y(t) - φ₀(x(t))‖ < γ ‖y₀ - φ₀(x₀)‖ exp(-ω(t - t₀)λ) + D`
   against the reduced-order averaged trajectory `\bar{x}`.
2. **Theorem II.1 (`\thlabel{thm:A}`, `isSingularlySPUASOn_of_reducedAvgField`,
   `isSingularlySPUAS_of_reducedAvgField`)**: if `S ⊆ X` is compact and globally uniformly
   asymptotically stable on `X` for the second-order reduced averaged system
   `\dot{\bar{x}} = \bar{f}(\bar{x})`, then `S` is singularly semi-global practically uniformly
   asymptotically stable on `X` (`Papers.arxiv_2203_16808.IsSingularlySPUASOn`) for the full
   singularly perturbed system.

## Main declarations

* `Papers.arxiv_2203_16808.singPert_trajectory_approx_on`,
  `Papers.arxiv_2203_16808.singPert_trajectory_approx`.
* `Papers.arxiv_2203_16808.isSingularlySPUASOn_of_reducedAvgField`,
  `Papers.arxiv_2203_16808.isSingularlySPUAS_of_reducedAvgField`.

## Source correspondence

- `3d_source_seeking.tex` (`arXiv:2203.16808v1`):
  - Appendix B, Proposition B.1 (`\thlabel{prop:A}`, lines 351–357 and 618):
    `Papers.arxiv_2203_16808.singPert_trajectory_approx_on`,
    `Papers.arxiv_2203_16808.singPert_trajectory_approx`.
  - Section II, Theorem II.1 (`\thlabel{thm:A}`, lines 139–144):
    `Papers.arxiv_2203_16808.isSingularlySPUASOn_of_reducedAvgField`,
    `Papers.arxiv_2203_16808.isSingularlySPUAS_of_reducedAvgField`.

## Formalization Notes

None on the statements proved here (`Proposition B.1` and `Theorem II.1` hold as stated; see
`README.md#formalization-notes` for the phase-offset `ω t₀` and `h_2` evaluation-point errata in
the intermediate near-identity equations –).
-/

@[expose] public section

open Filter Function Metric Set Topology

namespace Papers.arxiv_2203_16808

open ODE

universe u

/-! ### 1. Trajectory Approximation for the Original Singularly Perturbed System (Prop. B.1) -/

section PropositionB1

private lemma image_affine_Icc_of_pos {t₀ ε t_f : ℝ} (hε : 0 < ε) (_htf : 0 ≤ t_f) :
    (fun t ↦ (ε ^ 2)⁻¹ * (t - t₀)) '' Icc t₀ (t₀ + t_f) = Icc 0 (t_f / ε ^ 2) := by
  have hε2 : ε ^ 2 ≠ 0 := pow_ne_zero 2 hε.ne'
  ext τ; simp only [mem_image, mem_Icc]
  constructor
  · rintro ⟨t, ⟨ht1, ht2⟩, rfl⟩
    refine ⟨mul_nonneg (inv_nonneg.mpr (sq_nonneg ε)) (sub_nonneg.mpr ht1), ?_⟩
    rw [div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr (sq_nonneg ε))
  · rintro ⟨h1, h2⟩
    refine ⟨t₀ + (ε ^ 2) * τ,
      ⟨le_add_of_nonneg_right (mul_nonneg (sq_nonneg ε) h1), ?_⟩, ?_⟩
    · have h3 : (ε ^ 2) * τ ≤ t_f := by
        calc (ε ^ 2) * τ ≤ (ε ^ 2) * (t_f / ε ^ 2) := mul_le_mul_of_nonneg_left h2 (sq_nonneg ε)
          _ = t_f := mul_div_cancel₀ _ hε2
      linarith
    · rw [add_sub_cancel_left, ← mul_assoc, inv_mul_cancel₀ hε2, one_mul]

private lemma isSingPertSolIn_Icc_glue {E F : Type u}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {X : Set E} {f₁ f₂ : E → F → ℝ → E} {f₃ : E → F → ℝ → ℝ → E}
    {g₁ g₂ : E → F → ℝ → F} {g₃ : E → F → ℝ → ℝ → F}
    {φ₀ : E → F} {A : F →L[ℝ] F} {ω a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    {x₀ : E} {y₀ : F} {x₁ x₂ : ℝ → E} {y₁ y₂ : ℝ → F}
    (hx2b : x₂ b = x₁ b) (hy2b : y₂ b = y₁ b)
    (h1 : IsSingPertSolIn X f₁ f₂ f₃ g₁ g₂ g₃ φ₀ A ω (Icc a b) a x₀ y₀ x₁ y₁)
    (h2 : IsSingPertSolIn X f₁ f₂ f₃ g₁ g₂ g₃ φ₀ A ω (Icc b c) b (x₂ b) (y₂ b) x₂ y₂) :
    IsSingPertSolIn X f₁ f₂ f₃ g₁ g₂ g₃ φ₀ A ω (Icc a c) a x₀ y₀
      (fun t ↦ if t ≤ b then x₁ t else x₂ t)
      (fun t ↦ if t ≤ b then y₁ t else y₂ t) := by
  let x : ℝ → E := fun t ↦ if t ≤ b then x₁ t else x₂ t
  let y : ℝ → F := fun t ↦ if t ≤ b then y₁ t else y₂ t
  change IsSingPertSolIn X f₁ f₂ f₃ g₁ g₂ g₃ φ₀ A ω (Icc a c) a x₀ y₀ x y
  have hx_eq1 : EqOn x x₁ (Icc a b) := fun _ ht ↦ ite_eq_left ht.2
  have hy_eq1 : EqOn y y₁ (Icc a b) := fun _ ht ↦ ite_eq_left ht.2
  have hx_eq2 : EqOn x x₂ (Icc b c) := fun t ht ↦
    ht.1.eq_or_lt.elim (fun h ↦ by simp [x, ← h, hx2b]) (fun h ↦ ite_eq_right (not_le.mpr h))
  have hy_eq2 : EqOn y y₂ (Icc b c) := fun t ht ↦
    ht.1.eq_or_lt.elim (fun h ↦ by simp [y, ← h, hy2b]) (fun h ↦ ite_eq_right (not_le.mpr h))
  have hdx1 : ∀ t ∈ Icc a b,
      HasDerivWithinAt x (singPertTotalX f₁ f₂ f₃ ω t (x t) (y t)) (Icc a b) t :=
    fun t ht ↦ by
      rw [hx_eq1 ht, hy_eq1 ht]; exact (h1.2.2 t ht).2.1.congr hx_eq1 (hx_eq1 ht)
  have hdx2 : ∀ t ∈ Icc b c,
      HasDerivWithinAt x (singPertTotalX f₁ f₂ f₃ ω t (x t) (y t)) (Icc b c) t :=
    fun t ht ↦ by
      rw [hx_eq2 ht, hy_eq2 ht]; exact (h2.2.2 t ht).2.1.congr hx_eq2 (hx_eq2 ht)
  have hdy1 : ∀ t ∈ Icc a b,
      HasDerivWithinAt y (singPertTotalY φ₀ A g₁ g₂ g₃ ω t (x t) (y t)) (Icc a b) t :=
    fun t ht ↦ by
      rw [hx_eq1 ht, hy_eq1 ht]; exact (h1.2.2 t ht).2.2.congr hy_eq1 (hy_eq1 ht)
  have hdy2 : ∀ t ∈ Icc b c,
      HasDerivWithinAt y (singPertTotalY φ₀ A g₁ g₂ g₃ ω t (x t) (y t)) (Icc b c) t :=
    fun t ht ↦ by
      rw [hx_eq2 ht, hy_eq2 ht]; exact (h2.2.2 t ht).2.2.congr hy_eq2 (hy_eq2 ht)
  refine ⟨by simp [x, hab, h1.1], by simp [y, hab, h1.2.1], fun t ht ↦ ⟨?_, ?_, ?_⟩⟩
  · by_cases hle : t ≤ b
    · simp only [x, ite_eq_left hle]; exact (h1.2.2 t ⟨ht.1, hle⟩).1
    · simp only [x, ite_eq_right hle]; exact (h2.2.2 t ⟨(not_le.mp hle).le, ht.2⟩).1
  · rcases lt_trichotomy t b with hlt | rfl | hgt
    · exact (hdx1 t ⟨ht.1, hlt.le⟩).mono_of_mem_nhdsWithin (Filter.mem_of_superset
        (inter_mem_nhdsWithin (Icc a c) (Iio_mem_nhds hlt)) fun s hs ↦ ⟨hs.1.1, hs.2.le⟩)
    · rw [← Icc_union_Icc_eq_Icc hab hbc]
      exact (hdx1 t ⟨hab, le_rfl⟩).union (hdx2 t ⟨le_rfl, hbc⟩)
    · exact (hdx2 t ⟨hgt.le, ht.2⟩).mono_of_mem_nhdsWithin (Filter.mem_of_superset
        (inter_mem_nhdsWithin (Icc a c) (Ioi_mem_nhds hgt)) fun s hs ↦ ⟨hs.2.le, hs.1.2⟩)
  · rcases lt_trichotomy t b with hlt | rfl | hgt
    · exact (hdy1 t ⟨ht.1, hlt.le⟩).mono_of_mem_nhdsWithin (Filter.mem_of_superset
        (inter_mem_nhdsWithin (Icc a c) (Iio_mem_nhds hlt)) fun s hs ↦ ⟨hs.1.1, hs.2.le⟩)
    · rw [← Icc_union_Icc_eq_Icc hab hbc]
      exact (hdy1 t ⟨hab, le_rfl⟩).union (hdy2 t ⟨le_rfl, hbc⟩)
    · exact (hdy2 t ⟨hgt.le, ht.2⟩).mono_of_mem_nhdsWithin (Filter.mem_of_superset
        (inter_mem_nhdsWithin (Icc a c) (Ioi_mem_nhds hgt)) fun s hs ↦ ⟨hs.2.le, hs.1.2⟩)

private lemma isSingPertSolIn_Ici_eqOn {E F : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ProperSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {f₁ f₂ : E → F → ℝ → E} {f₃ : E → F → ℝ → ℝ → E}
    {g₁ g₂ : E → F → ℝ → F} {g₃ : E → F → ℝ → ℝ → F}
    {φ₀ : E → F} {A : F →L[ℝ] F} {T : ℝ}
    (hreg : IsRegularSingPert f₁ f₂ f₃ g₁ g₂ g₃ φ₀ A T)
    {ω₀ : ℝ} (hω₀ : 0 < ω₀)
    (h3_lip : ∀ ω ≥ ω₀, ∀ K : Set (E × F), IsCompact K → ∀ a b : ℝ, ∃ L,
      ∀ t ∈ Icc a b, ∀ p₁ ∈ K, ∀ p₂ ∈ K,
        ‖f₃ p₁.1 p₁.2 t ω - f₃ p₂.1 p₂.2 t ω‖ ≤ L * ‖p₁ - p₂‖ ∧
        ‖g₃ p₁.1 p₁.2 t ω - g₃ p₂.1 p₂.2 t ω‖ ≤ L * ‖p₁ - p₂‖)
    (h3_bdd : ∀ K : Set (E × F), IsCompact K → ∃ B,
      ∀ ω ≥ ω₀, ∀ t : ℝ, ∀ p ∈ K, ‖f₃ p.1 p.2 t ω‖ ≤ B ∧ ‖g₃ p.1 p.2 t ω‖ ≤ B)
    {X : Set E} {ω t₀ : ℝ} (hω_ge : ω₀ ≤ ω) {x₀ : E} {y₀ : F}
    {x₁ x₂ : ℝ → E} {y₁ y₂ : ℝ → F}
    (h1 : IsSingPertSolIn X f₁ f₂ f₃ g₁ g₂ g₃ φ₀ A ω (Ici t₀) t₀ x₀ y₀ x₁ y₁)
    (h2 : IsSingPertSolIn X f₁ f₂ f₃ g₁ g₂ g₃ φ₀ A ω (Ici t₀) t₀ x₀ y₀ x₂ y₂) :
    EqOn x₁ x₂ (Ici t₀) ∧ EqOn y₁ y₂ (Ici t₀) := by
  refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · have h1' : IsSingPertSolIn X f₁ f₂ f₃ g₁ g₂ g₃ φ₀ A ω (Icc t₀ t) t₀ x₀ y₀ x₁ y₁ :=
      ⟨h1.1, h1.2.1, fun s hs ↦ ⟨(h1.2.2 s hs.1).1,
        (h1.2.2 s hs.1).2.1.mono Icc_subset_Ici_self, (h1.2.2 s hs.1).2.2.mono Icc_subset_Ici_self⟩⟩
    have h2' : IsSingPertSolIn X f₁ f₂ f₃ g₁ g₂ g₃ φ₀ A ω (Icc t₀ t) t₀ x₀ y₀ x₂ y₂ :=
      ⟨h2.1, h2.2.1, fun s hs ↦ ⟨(h2.2.2 s hs.1).1,
        (h2.2.2 s hs.1).2.1.mono Icc_subset_Ici_self, (h2.2.2 s hs.1).2.2.mono Icc_subset_Ici_self⟩⟩
    exact (isSingPertSolIn_Icc_eqOn hreg hω₀ h3_lip h3_bdd hω_ge ht h1' h2').1 ⟨ht, le_rfl⟩
  · have h1' : IsSingPertSolIn X f₁ f₂ f₃ g₁ g₂ g₃ φ₀ A ω (Icc t₀ t) t₀ x₀ y₀ x₁ y₁ :=
      ⟨h1.1, h1.2.1, fun s hs ↦ ⟨(h1.2.2 s hs.1).1,
        (h1.2.2 s hs.1).2.1.mono Icc_subset_Ici_self, (h1.2.2 s hs.1).2.2.mono Icc_subset_Ici_self⟩⟩
    have h2' : IsSingPertSolIn X f₁ f₂ f₃ g₁ g₂ g₃ φ₀ A ω (Icc t₀ t) t₀ x₀ y₀ x₂ y₂ :=
      ⟨h2.1, h2.2.1, fun s hs ↦ ⟨(h2.2.2 s hs.1).1,
        (h2.2.2 s hs.1).2.1.mono Icc_subset_Ici_self, (h2.2.2 s hs.1).2.2.mono Icc_subset_Ici_self⟩⟩
    exact (isSingPertSolIn_Icc_eqOn hreg hω₀ h3_lip h3_bdd hω_ge ht h1' h2').2 ⟨ht, le_rfl⟩

private lemma singPert_trajectory_approx_pointwise {E F : Type u}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {X : Set E} {f₁ f₂ : E → F → ℝ → E} {f₃ : E → F → ℝ → ℝ → E}
    {g₁ g₂ : E → F → ℝ → F} {g₃ : E → F → ℝ → ℝ → F}
    {φ₀ : E → F} {A : F →L[ℝ] F} {T : ℝ}
    (hreg : IsRegularSingPert f₁ f₂ f₃ g₁ g₂ g₃ φ₀ A T) (hT : 0 < T)
    {N_x : Set E} {Bφ₁ Bφ₂ : ℝ} (hBφ₁0 : 0 ≤ Bφ₁) (hBφ₂0 : 0 ≤ Bφ₂)
    (hBφ₁ : ∀ x ∈ cthickening 1 N_x, ∀ τ : ℝ, ‖reducedPhi1 φ₀ A T f₁ g₁ x τ‖ ≤ Bφ₁)
    (hBφ₂ : ∀ x ∈ cthickening 1 N_x, ∀ τ : ℝ, ‖reducedPhi2 φ₀ A T f₁ f₂ g₁ g₂ x τ‖ ≤ Bφ₂)
    {lam gam t_f D ω ε t₀ : ℝ} (hlam : 0 < lam) (hgam : 0 < gam)
    (htf : 0 < t_f) (hD : 0 < D) (hω_pos : 0 < ω)
    (hε_pos : 0 < ε) (hε2_inv : (ε ^ 2)⁻¹ = ω) (hε_lt_1 : ε < 1)
    (hCε_lt_D2 : ((gam + 1) * (Bφ₁ + Bφ₂) + 1) * ε < D / 2)
    {x₀ : E} {y₀ : F} {x_osc : ℝ → E}
    (hx_osc : IsSecondOrderOscSolIn X (reducedTildeF1 φ₀ f₁)
      (reducedTildeF2 φ₀ A T f₁ f₂ g₁) ω (Ici t₀) t₀ x₀ x_osc)
    (hx_osc_Nx : ∀ x_tilde : ℝ → E,
      IsSecondOrderOscSolIn X (reducedTildeF1 φ₀ f₁)
        (reducedTildeF2 φ₀ A T f₁ f₂ g₁) ω (Ici t₀) t₀ x₀ x_tilde →
      ∀ t ∈ Ici t₀, x_tilde t ∈ N_x)
    (hz₀_diff : ‖nearIdZ φ₀ A T f₁ f₂ g₁ g₂ ε x₀ y₀ (ω * t₀) - (y₀ - φ₀ x₀)‖ ≤
      (Bφ₁ + Bφ₂) * ε)
    (hS_err : ∀ (x : ℝ → E) (z : ℝ → F) (x_tilde : ℝ → E),
      IsShiftedSingPertSolIn X φ₀ A T f₁ f₂ f₃ g₁ g₂ g₃ t₀ ε (Icc 0 (t_f / ε ^ 2)) x₀
        (nearIdZ φ₀ A T f₁ f₂ g₁ g₂ ε x₀ y₀ (ω * t₀)) x z →
      IsReducedSolIn X φ₀ A T f₁ f₂ g₁ (ε ^ 2)⁻¹ (Icc t₀ (t₀ + t_f)) t₀ x₀ x_tilde →
      ∀ τ ∈ Icc 0 (t_f / ε ^ 2),
        ‖x τ - x_tilde (t₀ + (ε ^ 2) * τ)‖ < min (D / 2) 1 ∧
        ‖z τ‖ < gam * ‖nearIdZ φ₀ A T f₁ f₂ g₁ g₂ ε x₀ y₀ (ω * t₀)‖ *
          Real.exp (-lam * τ) + min (D / 2) 1)
    {x : ℝ → E} {y : ℝ → F} {x_tilde : ℝ → E}
    (hsol : IsSingPertSolIn X f₁ f₂ f₃ g₁ g₂ g₃ φ₀ A ω (Icc t₀ (t₀ + t_f)) t₀ x₀ y₀ x y)
    (hred : IsReducedSolIn X φ₀ A T f₁ f₂ g₁ ω (Icc t₀ (t₀ + t_f)) t₀ x₀ x_tilde)
    {t : ℝ} (ht : t ∈ Icc t₀ (t₀ + t_f)) :
    ‖x t - x_tilde t‖ < D ∧
    ‖y t - φ₀ (x t)‖ <
      gam * ‖y₀ - φ₀ x₀‖ * Real.exp (-ω * (t - t₀) * lam) + D := by
  let z₀ : F := nearIdZ φ₀ A T f₁ f₂ g₁ g₂ ε x₀ y₀ (ω * t₀)
  let C_shift : ℝ := (gam + 1) * (Bφ₁ + Bφ₂) + 1
  have himg := image_affine_Icc_of_pos (t₀ := t₀) hε_pos htf.le
  have hsol_eps : IsSingPertSolIn X f₁ f₂ f₃ g₁ g₂ g₃ φ₀ A (ε ^ 2)⁻¹
      (Icc t₀ (t₀ + t_f)) t₀ x₀ y₀ x y := by rwa [hε2_inv]
  have hred_eps : IsReducedSolIn X φ₀ A T f₁ f₂ g₁ (ε ^ 2)⁻¹
      (Icc t₀ (t₀ + t_f)) t₀ x₀ x_tilde := by rwa [hε2_inv]
  have hsh_sol : IsShiftedSingPertSolIn X φ₀ A T f₁ f₂ f₃ g₁ g₂ g₃ t₀ ε
      (Icc 0 (t_f / ε ^ 2)) x₀ z₀
      (fun τ ↦ x (t₀ + (ε ^ 2) * τ))
      (fun τ ↦ nearIdZ φ₀ A T f₁ f₂ g₁ g₂ ε (x (t₀ + (ε ^ 2) * τ))
        (y (t₀ + (ε ^ 2) * τ)) (τ + (ε ^ 2)⁻¹ * t₀)) := by
    have h1 := (hreg.isSingPertSolIn_iff_isShiftedSingPertSolIn hε_pos).mp hsol_eps
    dsimp [z₀]
    rw [himg] at h1
    simpa only [hε2_inv] using h1
  let τ : ℝ := ω * (t - t₀)
  have hτ_mem : τ ∈ Icc (0 : ℝ) (t_f / ε ^ 2) := by
    refine ⟨mul_nonneg hω_pos.le (sub_nonneg.mpr ht.1), ?_⟩
    rw [div_eq_inv_mul, hε2_inv]
    exact mul_le_mul_of_nonneg_left (by linarith [ht.2]) hω_pos.le
  have ht_affine : t₀ + (ε ^ 2) * τ = t := by
    dsimp [τ]; rw [← hε2_inv, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 hε_pos.ne'),
      one_mul, add_sub_cancel]
  obtain ⟨hx_close, hz_close⟩ := hS_err _ _ x_tilde hsh_sol hred_eps τ hτ_mem
  rw [ht_affine] at hx_close hz_close
  have hx_lt_D : ‖x t - x_tilde t‖ < D :=
    hx_close.trans_le ((min_le_left _ _).trans (half_le_self hD.le))
  have hx_lt_1 : ‖x t - x_tilde t‖ < 1 := hx_close.trans_le (min_le_right _ _)
  have hred_osc : IsSecondOrderOscSolIn X (reducedTildeF1 φ₀ f₁)
      (reducedTildeF2 φ₀ A T f₁ f₂ g₁) ω (Icc t₀ (t₀ + t_f)) t₀ x₀ x_tilde :=
    isReducedSolIn_iff_isSecondOrderOscSolIn.mp hred
  have hosc_icc : IsSecondOrderOscSolIn X (reducedTildeF1 φ₀ f₁)
      (reducedTildeF2 φ₀ A T f₁ f₂ g₁) ω (Icc t₀ (t₀ + t_f)) t₀ x₀ x_osc :=
    ⟨hx_osc.1, fun s hs ↦ ⟨(hx_osc.2 s hs.1).1, (hx_osc.2 s hs.1).2.mono Icc_subset_Ici_self⟩⟩
  have hred_eq : x_tilde t = x_osc t :=
    IsSecondOrderOscSolIn.eqOn_Icc hT (hreg.contDiffParam_reducedTildeF1.of_le (by decide))
      hreg.contDiffParam_reducedTildeF2 hreg.reducedTildeF1_periodic hreg.reducedTildeF2_periodic
      hred_osc hosc_icc ht
  have hx_Mx : x t ∈ cthickening 1 N_x := by
    refine Metric.mem_cthickening_iff.mpr ?_
    calc Metric.infEDist (x t) N_x ≤ edist (x t) (x_tilde t) :=
          Metric.infEDist_le_edist_of_mem (by rw [hred_eq]; exact hx_osc_Nx x_osc hx_osc t ht.1)
      _ ≤ ENNReal.ofReal 1 := by
          rw [edist_dist, dist_eq_norm]
          exact ENNReal.ofReal_le_ofReal hx_lt_1.le
  have hθ_eq : τ + (ε ^ 2)⁻¹ * t₀ = ω * t := by
    dsimp [τ]; rw [hε2_inv]; ring
  let zτ : F := nearIdZ φ₀ A T f₁ f₂ g₁ g₂ ε (x t) (y t) (ω * t)
  let p₁ : F := ε • reducedPhi1 φ₀ A T f₁ g₁ (x t) (ω * t)
  let p₂ : F := (ε ^ 2) • reducedPhi2 φ₀ A T f₁ f₂ g₁ g₂ (x t) (ω * t)
  have hy_decomp : y t - φ₀ (x t) = zτ + p₁ + p₂ := by
    have hinv := nearIdY_nearIdZ φ₀ A T f₁ f₂ g₁ g₂ ε (x t) (y t) (ω * t)
    dsimp [zτ, p₁, p₂]; nth_rw 1 [← hinv]; rw [nearIdY_def]; abel
  have hy_shift_norm : ‖y t - φ₀ (x t)‖ ≤ ‖zτ‖ + (Bφ₁ + Bφ₂) * ε := by
    rw [hy_decomp]
    have h1 : ‖p₁‖ ≤ Bφ₁ * ε := by
      dsimp [p₁]
      rw [norm_smul, Real.norm_of_nonneg hε_pos.le, mul_comm]
      exact mul_le_mul_of_nonneg_right (hBφ₁ (x t) hx_Mx (ω * t)) hε_pos.le
    have h2 : ‖p₂‖ ≤ Bφ₂ * ε := by
      dsimp [p₂]
      rw [norm_smul, Real.norm_of_nonneg (sq_nonneg ε), mul_comm Bφ₂]
      have hεsq : ε ^ 2 ≤ ε := by nlinarith
      have hφ2 := hBφ₂ (x t) hx_Mx (ω * t)
      gcongr
    calc ‖zτ + p₁ + p₂‖ ≤ ‖zτ + p₁‖ + ‖p₂‖ := norm_add_le _ _
      _ ≤ (‖zτ‖ + ‖p₁‖) + ‖p₂‖ := by gcongr; exact norm_add_le _ _
      _ ≤ (‖zτ‖ + Bφ₁ * ε) + Bφ₂ * ε := by gcongr
      _ = ‖zτ‖ + (Bφ₁ + Bφ₂) * ε := by ring
  have hzτ_lt : ‖zτ‖ < gam * ‖z₀‖ * Real.exp (-lam * τ) + D / 2 := by
    have h1 : ‖zτ‖ < gam * ‖z₀‖ * Real.exp (-lam * τ) + min (D / 2) 1 := by
      simpa only [zτ, z₀, hθ_eq] using hz_close
    linarith [min_le_left (D / 2) 1]
  have hz₀_norm : ‖z₀‖ ≤ ‖y₀ - φ₀ x₀‖ + (Bφ₁ + Bφ₂) * ε := by
    calc ‖z₀‖ = ‖(y₀ - φ₀ x₀) + (z₀ - (y₀ - φ₀ x₀))‖ := by rw [add_sub_cancel]
      _ ≤ ‖y₀ - φ₀ x₀‖ + ‖z₀ - (y₀ - φ₀ x₀)‖ := norm_add_le _ _
      _ ≤ ‖y₀ - φ₀ x₀‖ + (Bφ₁ + Bφ₂) * ε := by gcongr
  have hexp_le1 : Real.exp (-lam * τ) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [hτ_mem.1])
  have hlamτ : -lam * τ = -ω * (t - t₀) * lam := by dsimp [τ]; ring
  refine ⟨hx_lt_D, ?_⟩
  calc ‖y t - φ₀ (x t)‖ ≤ ‖zτ‖ + (Bφ₁ + Bφ₂) * ε := hy_shift_norm
    _ < (gam * ‖z₀‖ * Real.exp (-lam * τ) + D / 2) + (Bφ₁ + Bφ₂) * ε := by linarith
    _ ≤ gam * (‖y₀ - φ₀ x₀‖ + (Bφ₁ + Bφ₂) * ε) * Real.exp (-lam * τ) +
          D / 2 + (Bφ₁ + Bφ₂) * ε := by
        gcongr
    _ = gam * ‖y₀ - φ₀ x₀‖ * Real.exp (-lam * τ) +
          gam * ((Bφ₁ + Bφ₂) * ε) * Real.exp (-lam * τ) + D / 2 + (Bφ₁ + Bφ₂) * ε := by ring
    _ ≤ gam * ‖y₀ - φ₀ x₀‖ * Real.exp (-lam * τ) +
          gam * ((Bφ₁ + Bφ₂) * ε) * 1 + D / 2 + (Bφ₁ + Bφ₂) * ε := by
        gcongr
    _ ≤ gam * ‖y₀ - φ₀ x₀‖ * Real.exp (-lam * τ) + D / 2 + C_shift * ε := by
        dsimp [C_shift]; nlinarith [hε_pos]
    _ < gam * ‖y₀ - φ₀ x₀‖ * Real.exp (-ω * (t - t₀) * lam) + D := by
        rw [hlamτ]; linarith

private lemma singPert_osc_trajectory_approx_on {E F : Type u}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {X S : Set E} (hX : IsClosed X) (hS_comp : IsCompact S)
    {f₁ f₂ : E → F → ℝ → E} {f₃ : E → F → ℝ → ℝ → E}
    {g₁ g₂ : E → F → ℝ → F} {g₃ : E → F → ℝ → ℝ → F}
    {φ₀ : E → F} {A : F →L[ℝ] F} {T : ℝ}
    (hreg : IsRegularSingPert f₁ f₂ f₃ g₁ g₂ g₃ φ₀ A T)
    (hX_inv : ∀ ω > (0 : ℝ), ∀ a b : ℝ, a < b → ∀ x : ℝ → E, ∀ y : ℝ → F, x a ∈ X →
      (∀ t ∈ Icc a b,
        HasDerivWithinAt x (singPertTotalX f₁ f₂ f₃ ω t (x t) (y t)) (Icc a b) t ∧
        HasDerivWithinAt y (singPertTotalY φ₀ A g₁ g₂ g₃ ω t (x t) (y t)) (Icc a b) t) →
      ∀ t ∈ Icc a b, x t ∈ X)
    (hX_inv_red : ∀ ω > (0 : ℝ), ∀ a b : ℝ, a < b → ∀ x : ℝ → E, x a ∈ X →
      (∀ t ∈ Icc a b, HasDerivWithinAt x
        (Real.sqrt ω • reducedTildeF1 φ₀ f₁ (x t) (ω * t) +
          reducedTildeF2 φ₀ A T f₁ f₂ g₁ (x t) (ω * t)) (Icc a b) t) →
      ∀ t ∈ Icc a b, x t ∈ X)
    (hguas : IsAutGUASOn (reducedAvgField φ₀ A T f₁ f₂ g₁) X S) :
    ∃ lam > (0 : ℝ), ∃ gam > (0 : ℝ),
      ∀ {B_x : Set E}, Bornology.IsBounded B_x →
      ∀ {B_z : Set F}, Bornology.IsBounded B_z →
      ∀ {t_f D : ℝ}, 0 < t_f → 0 < D →
        ∃ ω_star > (0 : ℝ),
          ∀ ω > ω_star, ∀ t₀ : ℝ, ∀ x₀ ∈ X ∩ B_x, ∀ y₀ : F,
            y₀ - φ₀ x₀ ∈ B_z →
              (∃ x y, IsSingPertSolIn X f₁ f₂ f₃ g₁ g₂ g₃ φ₀ A ω
                (Icc t₀ (t₀ + t_f)) t₀ x₀ y₀ x y) ∧
              (∀ x₁ x₂ y₁ y₂,
                IsSingPertSolIn X f₁ f₂ f₃ g₁ g₂ g₃ φ₀ A ω
                  (Icc t₀ (t₀ + t_f)) t₀ x₀ y₀ x₁ y₁ →
                IsSingPertSolIn X f₁ f₂ f₃ g₁ g₂ g₃ φ₀ A ω
                  (Icc t₀ (t₀ + t_f)) t₀ x₀ y₀ x₂ y₂ →
                EqOn x₁ x₂ (Icc t₀ (t₀ + t_f)) ∧ EqOn y₁ y₂ (Icc t₀ (t₀ + t_f))) ∧
              (∀ x y x_tilde,
                IsSingPertSolIn X f₁ f₂ f₃ g₁ g₂ g₃ φ₀ A ω
                  (Icc t₀ (t₀ + t_f)) t₀ x₀ y₀ x y →
                IsReducedSolIn X φ₀ A T f₁ f₂ g₁ ω (Icc t₀ (t₀ + t_f)) t₀ x₀ x_tilde →
                ∀ t ∈ Icc t₀ (t₀ + t_f),
                  ‖x t - x_tilde t‖ < D ∧
                  ‖y t - φ₀ (x t)‖ <
                    gam * ‖y₀ - φ₀ x₀‖ * Real.exp (-ω * (t - t₀) * lam) + D) := by
  obtain ⟨_, _, _, _, hT, _, ⟨ω₀, hω₀, _, h3_lip, h3_bdd⟩, _, _, _⟩ :=
    isRegularSingPert_iff.mp hreg
  obtain ⟨lam, hlam, gam, hgam, hshift_approx⟩ :=
    shifted_trajectory_approx_on hX hS_comp hreg hX_inv hX_inv_red hguas
  refine ⟨lam, hlam, gam, hgam, fun {B_x} hBx {B_z} hBz {t_f D} htf hD ↦ ?_⟩
  have hguas' : IsAutGUASOn
      (secondOrderAvgField T (reducedTildeF1 φ₀ f₁) (reducedTildeF2 φ₀ A T f₁ f₂ g₁)) X S := by
    rw [← reducedAvgField_eq_secondOrderAvgField]; exact hguas
  obtain ⟨ω₁, hω₁, N_x, hNx_comp, _, hosc_glob⟩ := secondOrderAvg_global_bounded_on hX hS_comp hT
    (hreg.contDiffParam_reducedTildeF1.of_le (by decide)) hreg.contDiffParam_reducedTildeF2
    hreg.reducedTildeF1_periodic hreg.reducedTildeF2_periodic hreg.reducedTildeF1_integral_zero
    hX_inv_red hguas' hBx
  let M_x : Set E := cthickening 1 N_x
  have hMx : IsCompact M_x := hNx_comp.cthickening
  obtain ⟨Bφ₁, hBφ₁0, hBφ₁⟩ := (hreg.contDiffParam_reducedPhi1.of_le
    (le_refl 2)).periodic_exists_norm_le hT hreg.reducedPhi1_periodic hMx
  obtain ⟨Bφ₂, hBφ₂0, hBφ₂⟩ := hreg.contDiffParam_reducedPhi2.periodic_exists_norm_le
    hT hreg.reducedPhi2_periodic hMx
  let B_z' : Set F := {z : F | ∃ w ∈ B_z, ‖z - w‖ ≤ Bφ₁ + Bφ₂}
  have hBz' : Bornology.IsBounded B_z' := by
    obtain ⟨Rz, hRz⟩ := hBz.subset_closedBall (0 : F)
    refine (Metric.isBounded_closedBall (x := (0 : F))
      (r := max Rz 0 + Bφ₁ + Bφ₂)).subset fun z ⟨w, hw, hzw⟩ ↦ ?_
    have hw_norm : ‖w‖ ≤ Rz := by
      have := hRz hw; rwa [mem_closedBall, dist_zero_right] at this
    rw [mem_closedBall, dist_zero_right]
    calc ‖z‖ = ‖w + (z - w)‖ := by rw [add_sub_cancel]
      _ ≤ ‖w‖ + ‖z - w‖ := norm_add_le _ _
      _ ≤ max Rz 0 + Bφ₁ + Bφ₂ := by linarith [hw_norm.trans (le_max_left Rz 0)]
  obtain ⟨eps_star, heps_star, hshift⟩ :=
    hshift_approx hBx hBz' htf (lt_min (half_pos hD) zero_lt_one)
  let C_shift : ℝ := (gam + 1) * (Bφ₁ + Bφ₂) + 1
  have hC_shift : 0 < C_shift := by dsimp [C_shift]; positivity
  let ω_star : ℝ :=
    max ω₀ (max ω₁ (max 1 (max (eps_star ^ 2)⁻¹ ((2 * C_shift / D) ^ 2))))
  have hω_star : 0 < ω_star := by dsimp [ω_star]; positivity
  refine ⟨ω_star, hω_star, fun ω hω t₀ x₀ hx₀ y₀ hy₀ ↦ ?_⟩
  have hω_pos : 0 < ω := hω_star.trans hω
  dsimp [ω_star] at hω
  have hω_gt_ω0 : ω₀ < ω := (le_max_left _ _).trans_lt hω
  have hω_gt_ω1 : ω₁ < ω := (le_max_of_le_right (le_max_left _ _)).trans_lt hω
  have hω_gt_1 : 1 < ω := (le_max_of_le_right (le_max_of_le_right (le_max_left _ _))).trans_lt hω
  have hω_gt_eps : (eps_star ^ 2)⁻¹ < ω :=
    (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_left _ _)))).trans_lt hω
  have hω_gt_C : (2 * C_shift / D) ^ 2 < ω :=
    (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_right _ _)))).trans_lt hω
  let ε : ℝ := (Real.sqrt ω)⁻¹
  have hε_pos : 0 < ε := inv_pos.mpr (Real.sqrt_pos.mpr hω_pos)
  have hε2_inv : (ε ^ 2)⁻¹ = ω := by
    dsimp [ε]; rw [inv_pow, inv_inv, Real.sq_sqrt hω_pos.le]
  have hε_lt_1 : ε < 1 := by
    rw [show ε = (Real.sqrt ω)⁻¹ from rfl, inv_lt_one_iff₀]
    exact Or.inr (by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one hω_gt_1)
  have hε_lt_eps_star : ε < eps_star := by
    have hsq : eps_star⁻¹ < Real.sqrt ω := by
      have ha : 0 ≤ eps_star⁻¹ := inv_nonneg.mpr heps_star.le
      have hb : 0 ≤ Real.sqrt ω := Real.sqrt_nonneg ω
      have hsq2 : (eps_star⁻¹) ^ 2 < (Real.sqrt ω) ^ 2 := by
        rw [Real.sq_sqrt hω_pos.le, inv_pow]; exact hω_gt_eps
      nlinarith
    dsimp [ε]
    exact (inv_lt_comm₀ (Real.sqrt_pos.mpr hω_pos) heps_star).mpr hsq
  have hCε_lt_D2 : C_shift * ε < D / 2 := by
    have hsq : 2 * C_shift / D < Real.sqrt ω := by
      have ha : 0 ≤ 2 * C_shift / D := by positivity
      have hb : 0 ≤ Real.sqrt ω := Real.sqrt_nonneg ω
      have hsq2 : (2 * C_shift / D) ^ 2 < (Real.sqrt ω) ^ 2 := by
        rw [Real.sq_sqrt hω_pos.le]; exact hω_gt_C
      nlinarith
    dsimp [ε]
    rw [mul_inv_lt_iff₀ (Real.sqrt_pos.mpr hω_pos)]
    have h1 := (div_lt_iff₀ hD).mp hsq
    linarith
  obtain ⟨⟨x_osc, hx_osc⟩, _, hx_osc_Nx⟩ := hosc_glob ω hω_gt_ω1 t₀ x₀ hx₀
  have hx0_Nx : x₀ ∈ N_x := by
    have h := hx_osc_Nx x_osc hx_osc t₀ le_rfl; rwa [hx_osc.1] at h
  have hx0_Mx : x₀ ∈ M_x :=
    Metric.mem_cthickening_iff.mpr (by simp [Metric.infEDist_zero_of_mem hx0_Nx])
  let z₀ : F := nearIdZ φ₀ A T f₁ f₂ g₁ g₂ ε x₀ y₀ (ω * t₀)
  have hz₀_diff : ‖z₀ - (y₀ - φ₀ x₀)‖ ≤ (Bφ₁ + Bφ₂) * ε := by
    have heq : z₀ - (y₀ - φ₀ x₀) =
        -(ε • reducedPhi1 φ₀ A T f₁ g₁ x₀ (ω * t₀) +
          (ε ^ 2) • reducedPhi2 φ₀ A T f₁ f₂ g₁ g₂ x₀ (ω * t₀)) := by
      dsimp [z₀]; rw [nearIdZ_def]; abel
    rw [heq, norm_neg]
    have h1 : ‖ε • reducedPhi1 φ₀ A T f₁ g₁ x₀ (ω * t₀)‖ ≤ Bφ₁ * ε := by
      rw [norm_smul, Real.norm_of_nonneg hε_pos.le, mul_comm]
      exact mul_le_mul_of_nonneg_right (hBφ₁ x₀ hx0_Mx (ω * t₀)) hε_pos.le
    have h2 : ‖(ε ^ 2) • reducedPhi2 φ₀ A T f₁ f₂ g₁ g₂ x₀ (ω * t₀)‖ ≤ Bφ₂ * ε := by
      rw [norm_smul, Real.norm_of_nonneg (sq_nonneg ε), mul_comm Bφ₂]
      have hεsq : ε ^ 2 ≤ ε := by nlinarith
      have hφ2 := hBφ₂ x₀ hx0_Mx (ω * t₀)
      gcongr
    exact ((norm_add_le _ _).trans (add_le_add h1 h2)).trans_eq (by ring)
  have hz₀_mem : z₀ ∈ B_z' :=
    ⟨y₀ - φ₀ x₀, hy₀, hz₀_diff.trans (mul_le_of_le_one_right (by positivity) hε_lt_1.le)⟩
  obtain ⟨⟨xS, zS, hS_sol⟩, _, hS_err⟩ :=
    hshift ε ⟨hε_pos, hε_lt_eps_star.le⟩ t₀ x₀ hx₀ z₀ hz₀_mem
  have himg := image_affine_Icc_of_pos (t₀ := t₀) hε_pos htf.le
  have hS_sol' : IsShiftedSingPertSolIn X φ₀ A T f₁ f₂ f₃ g₁ g₂ g₃ t₀ ε
      ((fun t ↦ (ε ^ 2)⁻¹ * (t - t₀)) '' Icc t₀ (t₀ + t_f)) x₀
      (nearIdZ φ₀ A T f₁ f₂ g₁ g₂ ε x₀ y₀ ((ε ^ 2)⁻¹ * t₀)) xS zS := by
    rw [himg, hε2_inv]; exact hS_sol
  have horig_ex := hreg.isSingPertSolIn_of_isShiftedSingPertSolIn hε_pos hS_sol'
  rw [hε2_inv] at horig_ex
  have huniq : ∀ x₁ x₂ y₁ y₂,
      IsSingPertSolIn X f₁ f₂ f₃ g₁ g₂ g₃ φ₀ A ω (Icc t₀ (t₀ + t_f)) t₀ x₀ y₀ x₁ y₁ →
      IsSingPertSolIn X f₁ f₂ f₃ g₁ g₂ g₃ φ₀ A ω (Icc t₀ (t₀ + t_f)) t₀ x₀ y₀ x₂ y₂ →
      EqOn x₁ x₂ (Icc t₀ (t₀ + t_f)) ∧ EqOn y₁ y₂ (Icc t₀ (t₀ + t_f)) := fun _ _ _ _ h1 h2 ↦
    isSingPertSolIn_Icc_eqOn hreg hω₀ h3_lip h3_bdd hω_gt_ω0.le (by linarith) h1 h2
  refine ⟨⟨_, _, horig_ex⟩, huniq, fun x y x_tilde hsol hred t ht ↦
    singPert_trajectory_approx_pointwise hreg hT hBφ₁0 hBφ₂0 hBφ₁ hBφ₂ hlam hgam htf hD
      hω_pos hε_pos hε2_inv hε_lt_1 hCε_lt_D2 hx_osc hx_osc_Nx hz₀_diff hS_err hsol hred ht⟩

/-- **Trajectory Approximation for the Original Singularly Perturbed System on `X`
(`arXiv:2203.16808v1`, Proposition B.1, `\thlabel{prop:A}`)**: under standing regularity
(`Papers.arxiv_2203_16808.IsRegularSingPert`), forward invariance of closed `X ⊆ E`, and global
uniform asymptotic stability of compact `S ⊆ X` for the second-order reduced averaged system,
there exist `λ > 0` and `γ > 0` (depending only on `A`) such that on every bounded initial set
`B_x × B_z`, time horizon `t_f > 0`, and tolerance `D > 0`, for all sufficiently large `ω > 0`,
unique trajectories `(x, y)` exist on `[t₀, t₀ + t_f]` and satisfy
`‖x(t) - x̄(t)‖ < D` and `‖y(t) - φ₀(x(t))‖ < γ ‖y₀ - φ₀(x₀)‖ exp(-ω(t - t₀)λ) + D` against the
reduced-order averaged trajectory `x̄`. -/
theorem singPert_trajectory_approx_on {E F : Type u}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {X S : Set E} (hX : IsClosed X) (hS_comp : IsCompact S)
    {f₁ f₂ : E → F → ℝ → E} {f₃ : E → F → ℝ → ℝ → E}
    {g₁ g₂ : E → F → ℝ → F} {g₃ : E → F → ℝ → ℝ → F}
    {φ₀ : E → F} {A : F →L[ℝ] F} {T : ℝ}
    (hreg : IsRegularSingPert f₁ f₂ f₃ g₁ g₂ g₃ φ₀ A T)
    (hX_inv : ∀ ω > (0 : ℝ), ∀ a b : ℝ, a < b → ∀ x : ℝ → E, ∀ y : ℝ → F, x a ∈ X →
      (∀ t ∈ Icc a b,
        HasDerivWithinAt x (singPertTotalX f₁ f₂ f₃ ω t (x t) (y t)) (Icc a b) t ∧
        HasDerivWithinAt y (singPertTotalY φ₀ A g₁ g₂ g₃ ω t (x t) (y t)) (Icc a b) t) →
      ∀ t ∈ Icc a b, x t ∈ X)
    (hX_inv_red : ∀ ω > (0 : ℝ), ∀ a b : ℝ, a < b → ∀ x : ℝ → E, x a ∈ X →
      (∀ t ∈ Icc a b, HasDerivWithinAt x
        (Real.sqrt ω • reducedTildeF1 φ₀ f₁ (x t) (ω * t) +
          reducedTildeF2 φ₀ A T f₁ f₂ g₁ (x t) (ω * t)) (Icc a b) t) →
      ∀ t ∈ Icc a b, x t ∈ X)
    (hguas : IsAutGUASOn (reducedAvgField φ₀ A T f₁ f₂ g₁) X S) :
    ∃ lam > (0 : ℝ), ∃ gam > (0 : ℝ),
      ∀ {B_x : Set E}, Bornology.IsBounded B_x →
      ∀ {B_z : Set F}, Bornology.IsBounded B_z →
      ∀ {t_f D : ℝ}, 0 < t_f → 0 < D →
        ∃ ω_star > (0 : ℝ),
          ∀ ω > ω_star, ∀ t₀ : ℝ, ∀ x₀ ∈ X ∩ B_x, ∀ y₀ : F,
            y₀ - φ₀ x₀ ∈ B_z →
              (∃ x y, IsSingPertSolIn X f₁ f₂ f₃ g₁ g₂ g₃ φ₀ A ω
                (Icc t₀ (t₀ + t_f)) t₀ x₀ y₀ x y) ∧
              (∀ x₁ x₂ y₁ y₂,
                IsSingPertSolIn X f₁ f₂ f₃ g₁ g₂ g₃ φ₀ A ω
                  (Icc t₀ (t₀ + t_f)) t₀ x₀ y₀ x₁ y₁ →
                IsSingPertSolIn X f₁ f₂ f₃ g₁ g₂ g₃ φ₀ A ω
                  (Icc t₀ (t₀ + t_f)) t₀ x₀ y₀ x₂ y₂ →
                EqOn x₁ x₂ (Icc t₀ (t₀ + t_f)) ∧ EqOn y₁ y₂ (Icc t₀ (t₀ + t_f))) ∧
              (∀ x y x_bar,
                IsSingPertSolIn X f₁ f₂ f₃ g₁ g₂ g₃ φ₀ A ω
                  (Icc t₀ (t₀ + t_f)) t₀ x₀ y₀ x y →
                IsAutForwardSolOn (reducedAvgField φ₀ A T f₁ f₂ g₁) X t₀ x₀ x_bar →
                ∀ t ∈ Icc t₀ (t₀ + t_f),
                  ‖x t - x_bar t‖ < D ∧
                  ‖y t - φ₀ (x t)‖ <
                    gam * ‖y₀ - φ₀ x₀‖ * Real.exp (-ω * (t - t₀) * lam) + D) := by
  obtain ⟨_, _, _, _, hT, _, _, _, _, _⟩ := isRegularSingPert_iff.mp hreg
  obtain ⟨lam, hlam, gam, hgam, hosc_sp⟩ :=
    singPert_osc_trajectory_approx_on hX hS_comp hreg hX_inv hX_inv_red hguas
  have hguas' : IsAutGUASOn
      (secondOrderAvgField T (reducedTildeF1 φ₀ f₁) (reducedTildeF2 φ₀ A T f₁ f₂ g₁)) X S := by
    rw [← reducedAvgField_eq_secondOrderAvgField]; exact hguas
  refine ⟨lam, hlam, gam, hgam, fun {B_x} hBx {B_z} hBz {t_f D} htf hD ↦ ?_⟩
  obtain ⟨ω_sp, hω_sp, hsp⟩ := hosc_sp hBx hBz htf (half_pos hD)
  obtain ⟨ω_avg, hω_avg, havg⟩ := secondOrderAvg_trajectory_approx_on hX hS_comp hT
    (hreg.contDiffParam_reducedTildeF1.of_le (le_refl 2)) hreg.contDiffParam_reducedTildeF2
    hreg.reducedTildeF1_periodic hreg.reducedTildeF2_periodic hreg.reducedTildeF1_integral_zero
    hX_inv_red hguas' hBx htf (half_pos hD)
  refine ⟨max ω_sp ω_avg, lt_of_lt_of_le hω_sp (le_max_left _ _),
    fun ω hω t₀ x₀ hx₀ y₀ hy₀ ↦ ?_⟩
  obtain ⟨hex, huniq, herr⟩ := hsp ω ((le_max_left _ _).trans_lt hω) t₀ x₀ hx₀ y₀ hy₀
  obtain ⟨⟨x_tilde, hx_tilde⟩, _, havg_err⟩ := havg ω ((le_max_right _ _).trans_lt hω) t₀ x₀ hx₀
  have hred : IsReducedSolIn X φ₀ A T f₁ f₂ g₁ ω (Icc t₀ (t₀ + t_f)) t₀ x₀ x_tilde :=
    isReducedSolIn_iff_isSecondOrderOscSolIn.mpr hx_tilde
  refine ⟨hex, huniq, fun x y x_bar hsol hbar t ht ↦ ?_⟩
  have hbar' : IsAutForwardSolOn (secondOrderAvgField T (reducedTildeF1 φ₀ f₁)
      (reducedTildeF2 φ₀ A T f₁ f₂ g₁)) X t₀ x₀ x_bar := by
    rwa [← reducedAvgField_eq_secondOrderAvgField]
  obtain ⟨hx_sp, hy_sp⟩ := herr x y x_tilde hsol hred t ht
  have hx_avg := havg_err x_tilde x_bar hx_tilde hbar' t ht
  refine ⟨?_, by linarith⟩
  calc ‖x t - x_bar t‖ = ‖(x t - x_tilde t) + (x_tilde t - x_bar t)‖ := by rw [sub_add_sub_cancel]
    _ ≤ ‖x t - x_tilde t‖ + ‖x_tilde t - x_bar t‖ := norm_add_le _ _
    _ < D / 2 + D / 2 := add_lt_add hx_sp hx_avg
    _ = D := add_halves D

/-- **Trajectory Approximation for the Original Singularly Perturbed System on `E`
(`arXiv:2203.16808v1`, Proposition B.1)** (`X = Set.univ` specialization of
`Papers.arxiv_2203_16808.singPert_trajectory_approx_on`). -/
theorem singPert_trajectory_approx {E F : Type u}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {S : Set E} (hS_comp : IsCompact S)
    {f₁ f₂ : E → F → ℝ → E} {f₃ : E → F → ℝ → ℝ → E}
    {g₁ g₂ : E → F → ℝ → F} {g₃ : E → F → ℝ → ℝ → F}
    {φ₀ : E → F} {A : F →L[ℝ] F} {T : ℝ}
    (hreg : IsRegularSingPert f₁ f₂ f₃ g₁ g₂ g₃ φ₀ A T)
    (hguas : IsAutGUASOn (reducedAvgField φ₀ A T f₁ f₂ g₁) univ S) :
    ∃ lam > (0 : ℝ), ∃ gam > (0 : ℝ),
      ∀ {B_x : Set E}, Bornology.IsBounded B_x →
      ∀ {B_z : Set F}, Bornology.IsBounded B_z →
      ∀ {t_f D : ℝ}, 0 < t_f → 0 < D →
        ∃ ω_star > (0 : ℝ),
          ∀ ω > ω_star, ∀ t₀ : ℝ, ∀ x₀ ∈ B_x, ∀ y₀ : F,
            y₀ - φ₀ x₀ ∈ B_z →
              (∃ x y, IsSingPertSolOn f₁ f₂ f₃ g₁ g₂ g₃ φ₀ A ω
                (Icc t₀ (t₀ + t_f)) t₀ x₀ y₀ x y) ∧
              (∀ x₁ x₂ y₁ y₂,
                IsSingPertSolOn f₁ f₂ f₃ g₁ g₂ g₃ φ₀ A ω
                  (Icc t₀ (t₀ + t_f)) t₀ x₀ y₀ x₁ y₁ →
                IsSingPertSolOn f₁ f₂ f₃ g₁ g₂ g₃ φ₀ A ω
                  (Icc t₀ (t₀ + t_f)) t₀ x₀ y₀ x₂ y₂ →
                EqOn x₁ x₂ (Icc t₀ (t₀ + t_f)) ∧ EqOn y₁ y₂ (Icc t₀ (t₀ + t_f))) ∧
              (∀ x y x_bar,
                IsSingPertSolOn f₁ f₂ f₃ g₁ g₂ g₃ φ₀ A ω
                  (Icc t₀ (t₀ + t_f)) t₀ x₀ y₀ x y →
                IsAutForwardSolOn (reducedAvgField φ₀ A T f₁ f₂ g₁) univ t₀ x₀ x_bar →
                ∀ t ∈ Icc t₀ (t₀ + t_f),
                  ‖x t - x_bar t‖ < D ∧
                  ‖y t - φ₀ (x t)‖ <
                    gam * ‖y₀ - φ₀ x₀‖ * Real.exp (-ω * (t - t₀) * lam) + D) := by
  obtain ⟨lam, hlam, gam, hgam, hprop⟩ := singPert_trajectory_approx_on isClosed_univ hS_comp hreg
    (fun _ _ _ _ _ _ _ _ _ _ _ ↦ mem_univ _) (fun _ _ _ _ _ _ _ _ _ _ ↦ mem_univ _) hguas
  exact ⟨lam, hlam, gam, hgam, fun {B_x} hBx {B_z} hBz {t_f D} htf hD ↦
    let ⟨ω_star, hω, h⟩ := hprop hBx hBz htf hD
    ⟨ω_star, hω, fun ω hω' t₀ x₀ hx₀ y₀ hy₀ ↦ h ω hω' t₀ x₀ ⟨mem_univ x₀, hx₀⟩ y₀ hy₀⟩⟩

end PropositionB1

/-! ### 2. Main Singularly Perturbed Averaging Stability Theorem (Theorem II.1) -/

section TheoremII1

private lemma isBounded_thickening_of_isCompact {E : Type*} [PseudoMetricSpace E]
    {S : Set E} (hS : IsCompact S) (hS_ne : S.Nonempty) {δ : ℝ} :
    Bornology.IsBounded (Metric.thickening δ S) := by
  obtain ⟨s₀, hs₀⟩ := hS_ne
  obtain ⟨rS, hrS⟩ := hS.isBounded.subset_closedBall s₀
  refine (Metric.isBounded_iff_subset_closedBall s₀).mpr ⟨max rS 0 + max δ 0, fun y hy ↦ ?_⟩
  obtain ⟨s, hsS, hys⟩ := Metric.mem_thickening_iff.mp hy
  exact mem_closedBall.mpr ((dist_triangle y s s₀).trans
    ((add_le_add (hys.le.trans (le_max_left δ 0))
      ((mem_closedBall.mp (hrS hsS)).trans (le_max_left rS 0))).trans_eq (add_comm _ _)))

/-- **Singularly Perturbed Averaging Stability Theorem on `X` (`arXiv:2203.16808v1`, Theorem II.1,
`\thlabel{thm:A}`)**: if `S ⊆ X` is compact and globally uniformly asymptotically stable on the
closed forward-invariant subset `X ⊆ E` for the second-order reduced averaged system
`\dot{\bar{x}} = \bar{f}(\bar{x})`, then `S` is singularly semi-globally practically uniformly
asymptotically stable on `X` (`Papers.arxiv_2203_16808.IsSingularlySPUASOn`) for the full
singularly perturbed system. -/
theorem isSingularlySPUASOn_of_reducedAvgField {E F : Type u}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {X S : Set E} (hX : IsClosed X) (hS_comp : IsCompact S)
    {f₁ f₂ : E → F → ℝ → E} {f₃ : E → F → ℝ → ℝ → E}
    {g₁ g₂ : E → F → ℝ → F} {g₃ : E → F → ℝ → ℝ → F}
    {φ₀ : E → F} {A : F →L[ℝ] F} {T : ℝ}
    (hreg : IsRegularSingPert f₁ f₂ f₃ g₁ g₂ g₃ φ₀ A T)
    (hX_inv : ∀ ω > (0 : ℝ), ∀ a b : ℝ, a < b → ∀ x : ℝ → E, ∀ y : ℝ → F, x a ∈ X →
      (∀ t ∈ Icc a b,
        HasDerivWithinAt x (singPertTotalX f₁ f₂ f₃ ω t (x t) (y t)) (Icc a b) t ∧
        HasDerivWithinAt y (singPertTotalY φ₀ A g₁ g₂ g₃ ω t (x t) (y t)) (Icc a b) t) →
      ∀ t ∈ Icc a b, x t ∈ X)
    (hX_inv_red : ∀ ω > (0 : ℝ), ∀ a b : ℝ, a < b → ∀ x : ℝ → E, x a ∈ X →
      (∀ t ∈ Icc a b, HasDerivWithinAt x
        (Real.sqrt ω • reducedTildeF1 φ₀ f₁ (x t) (ω * t) +
          reducedTildeF2 φ₀ A T f₁ f₂ g₁ (x t) (ω * t)) (Icc a b) t) →
      ∀ t ∈ Icc a b, x t ∈ X)
    (hguas : IsAutGUASOn (reducedAvgField φ₀ A T f₁ f₂ g₁) X S) :
    IsSingularlySPUASOn f₁ f₂ f₃ g₁ g₂ g₃ φ₀ A X S := by
  obtain ⟨_, _, _, _, _, _, ⟨ω₀, hω₀, _, h3_lip, h3_bdd⟩, _, _, _⟩ :=
    isRegularSingPert_iff.mp hreg
  obtain ⟨hS_ne, hSX, hwell, hstab, hbdd, hattr⟩ := isAutGUASOn_iff.mp hguas
  obtain ⟨lam, hlam, gam, hgam, hpropB1⟩ :=
    singPert_trajectory_approx_on hX hS_comp hreg hX_inv hX_inv_red hguas
  -- Part 1: Uniform practical stability
  have hpart1 : ∀ ε_x > (0 : ℝ), ∀ ε_z > (0 : ℝ),
      ∃ δ_x > (0 : ℝ), ∃ δ_z > (0 : ℝ), ∃ ω_star > (0 : ℝ),
      ∀ ω > ω_star, ∀ t₀ : ℝ, ∀ x₀ ∈ X ∩ thickening δ_x S, ∀ y₀ : F,
        ‖y₀ - φ₀ x₀‖ < δ_z →
          (∃ x y, IsSingPertSolIn X f₁ f₂ f₃ g₁ g₂ g₃ φ₀ A ω (Ici t₀) t₀ x₀ y₀ x y) ∧
          (∀ x y, IsSingPertSolIn X f₁ f₂ f₃ g₁ g₂ g₃ φ₀ A ω (Ici t₀) t₀ x₀ y₀ x y →
            ∀ t ≥ t₀, x t ∈ thickening ε_x S ∧ ‖y t - φ₀ (x t)‖ < ε_z) := by
    intro ε_x hεx ε_z hεz
    obtain ⟨δ_x, hδx, hδx_prop⟩ := hstab (ε_x / 2) (half_pos hεx)
    let δ_z : ℝ := ε_z / (2 * gam)
    have hδz : 0 < δ_z := by dsimp [δ_z]; positivity
    let D : ℝ := min (ε_x / 4) (min (δ_x / 4) (min (ε_z / 2) (δ_z / 2)))
    have hD : 0 < D := by dsimp [D]; positivity
    obtain ⟨t_f, htf, htf_attr⟩ := hattr (δ_x / 2) (half_pos hδx) δ_x hδx
    have hBx : Bornology.IsBounded (thickening δ_x S) :=
      isBounded_thickening_of_isCompact hS_comp hS_ne
    have hBz : Bornology.IsBounded (ball (0 : F) δ_z) := Metric.isBounded_ball
    obtain ⟨ω_sp, hω_sp, hsp⟩ := hpropB1 hBx hBz htf hD
    let ω_exp : ℝ := (Real.log (2 * gam) + 1) / (t_f * lam)
    let ω_star : ℝ := max ω₀ (max ω_sp ω_exp)
    have hω_star : 0 < ω_star := by dsimp [ω_star]; positivity
    refine ⟨δ_x, hδx, δ_z, hδz, ω_star, hω_star, fun ω hω t₀ x₀ hx₀ y₀ hy₀ ↦ ?_⟩
    dsimp [ω_star] at hω
    have hω_gt_ω0 : ω₀ < ω := (le_max_left _ _).trans_lt hω
    have hω_gt_sp : ω_sp < ω := (le_max_of_le_right (le_max_left _ _)).trans_lt hω
    have hω_gt_exp : ω_exp < ω := (le_max_of_le_right (le_max_right _ _)).trans_lt hω
    have hexp_decay : gam * δ_z * Real.exp (-ω * t_f * lam) < δ_z / 2 := by
      have h1 : Real.log (2 * gam) < ω * t_f * lam := by
        have h2 := (div_lt_iff₀ (mul_pos htf hlam)).mp hω_gt_exp
        linarith
      have h2 : 2 * gam < Real.exp (ω * t_f * lam) :=
        (Real.log_lt_iff_lt_exp (by positivity)).mp h1
      have h3 : Real.exp (-ω * t_f * lam) < (2 * gam)⁻¹ := by
        rw [show -ω * t_f * lam = -(ω * t_f * lam) by ring, Real.exp_neg]
        exact inv_strictAnti₀ (by positivity) h2
      calc gam * δ_z * Real.exp (-ω * t_f * lam) < gam * δ_z * (2 * gam)⁻¹ :=
            mul_lt_mul_of_pos_left h3 (mul_pos hgam hδz)
        _ = δ_z / 2 := by field_simp [hgam.ne']
    have hone_step : ∀ (t_s : ℝ) {x_s : E} {y_s : F},
        x_s ∈ X ∩ thickening δ_x S → ‖y_s - φ₀ x_s‖ < δ_z →
        ∃ x_seg : ℝ → E, ∃ y_seg : ℝ → F,
          IsSingPertSolIn X f₁ f₂ f₃ g₁ g₂ g₃ φ₀ A ω (Icc t_s (t_s + t_f)) t_s x_s y_s x_seg y_seg ∧
          (∀ t ∈ Icc t_s (t_s + t_f),
            x_seg t ∈ thickening ε_x S ∧ ‖y_seg t - φ₀ (x_seg t)‖ < ε_z) ∧
          x_seg (t_s + t_f) ∈ X ∩ thickening δ_x S ∧
          ‖y_seg (t_s + t_f) - φ₀ (x_seg (t_s + t_f))‖ < δ_z := by
      intro t_s x_s y_s hxs hys
      have hys_mem : y_s - φ₀ x_s ∈ ball (0 : F) δ_z := by simpa [dist_zero_right] using hys
      obtain ⟨⟨x_seg, y_seg, hseg⟩, _, herr⟩ := hsp ω hω_gt_sp t_s x_s hxs y_s hys_mem
      obtain ⟨⟨x_bar, hx_bar⟩, _⟩ := hwell t_s x_s hxs.1
      refine ⟨x_seg, y_seg, hseg, fun t ht ↦ ?_,
        ⟨(hseg.2.2 _ ⟨le_add_of_nonneg_right htf.le, le_rfl⟩).1, ?_⟩, ?_⟩
      · obtain ⟨hx_c, hy_c⟩ := herr x_seg y_seg x_bar hseg hx_bar t ht
        obtain ⟨s, hsS, hds⟩ := Metric.mem_thickening_iff.mp
          (hδx_prop t_s x_s hxs x_bar hx_bar t ht.1)
        refine ⟨Metric.mem_thickening_iff.mpr ⟨s, hsS, ?_⟩, ?_⟩
        · have hD1 : D ≤ ε_x / 4 := min_le_left _ _
          calc dist (x_seg t) s ≤ dist (x_seg t) (x_bar t) + dist (x_bar t) s :=
                dist_triangle _ _ _
            _ = ‖x_seg t - x_bar t‖ + dist (x_bar t) s := by rw [dist_eq_norm]
            _ < D + ε_x / 2 := add_lt_add hx_c hds
            _ ≤ ε_x := by linarith
        · have hexp1 : Real.exp (-ω * (t - t_s) * lam) ≤ 1 := by
            have hωt : 0 ≤ ω * (t - t_s) :=
              mul_nonneg (hω_sp.trans hω_gt_sp).le (sub_nonneg.mpr ht.1)
            exact Real.exp_le_one_iff.mpr (by nlinarith [hωt, hlam])
          have hD2 : D ≤ ε_z / 2 :=
            (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
          calc ‖y_seg t - φ₀ (x_seg t)‖ <
                gam * ‖y_s - φ₀ x_s‖ * Real.exp (-ω * (t - t_s) * lam) + D := hy_c
            _ ≤ gam * δ_z * 1 + ε_z / 2 := by gcongr
            _ = ε_z := by dsimp [δ_z]; field_simp [hgam.ne']; ring
      · have ht_end : t_s + t_f ∈ Icc t_s (t_s + t_f) :=
          ⟨le_add_of_nonneg_right htf.le, le_rfl⟩
        obtain ⟨hx_c, _⟩ := herr x_seg y_seg x_bar hseg hx_bar (t_s + t_f) ht_end
        obtain ⟨s, hsS, hds⟩ := Metric.mem_thickening_iff.mp
          (htf_attr t_s x_s hxs x_bar hx_bar (t_s + t_f) le_rfl)
        have hD1 : D ≤ δ_x / 4 := (min_le_right _ _).trans (min_le_left _ _)
        refine Metric.mem_thickening_iff.mpr ⟨s, hsS, ?_⟩
        calc dist (x_seg (t_s + t_f)) s ≤
              dist (x_seg (t_s + t_f)) (x_bar (t_s + t_f)) +
              dist (x_bar (t_s + t_f)) s := dist_triangle _ _ _
          _ = ‖x_seg (t_s + t_f) - x_bar (t_s + t_f)‖ +
              dist (x_bar (t_s + t_f)) s := by rw [dist_eq_norm]
          _ < D + δ_x / 2 := add_lt_add hx_c hds
          _ ≤ δ_x := by linarith
      · have ht_end : t_s + t_f ∈ Icc t_s (t_s + t_f) :=
          ⟨le_add_of_nonneg_right htf.le, le_rfl⟩
        obtain ⟨_, hy_c⟩ := herr x_seg y_seg x_bar hseg hx_bar (t_s + t_f) ht_end
        rw [add_sub_cancel_left] at hy_c
        have hD2 : D ≤ δ_z / 2 :=
          (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
        have hexp_pos : 0 < Real.exp (-ω * t_f * lam) := Real.exp_pos _
        calc ‖y_seg (t_s + t_f) - φ₀ (x_seg (t_s + t_f))‖ <
              gam * ‖y_s - φ₀ x_s‖ * Real.exp (-ω * t_f * lam) + D := hy_c
          _ ≤ gam * δ_z * Real.exp (-ω * t_f * lam) + δ_z / 2 := by gcongr
          _ < δ_z / 2 + δ_z / 2 := by gcongr
          _ = δ_z := add_halves δ_z
    let bN : ℕ → ℝ := fun n ↦ t₀ + ((n + 1 : ℕ) : ℝ) * t_f
    have hex_N : ∀ n : ℕ, ∃ x_n : ℝ → E, ∃ y_n : ℝ → F,
        IsSingPertSolIn X f₁ f₂ f₃ g₁ g₂ g₃ φ₀ A ω (Icc t₀ (bN n)) t₀ x₀ y₀ x_n y_n ∧
        (∀ t ∈ Icc t₀ (bN n), x_n t ∈ thickening ε_x S ∧ ‖y_n t - φ₀ (x_n t)‖ < ε_z) ∧
        x_n (bN n) ∈ X ∩ thickening δ_x S ∧
        ‖y_n (bN n) - φ₀ (x_n (bN n))‖ < δ_z := by
      intro n; induction n with
      | zero =>
        simpa only [show bN 0 = t₀ + t_f by simp [bN]] using hone_step t₀ hx₀ hy₀
      | succ n ih =>
        obtain ⟨x_n, y_n, hsol_n, hstay_n, hx_end, hy_end⟩ := ih
        obtain ⟨x_seg, y_seg, hseg, hstay_seg, hx_end2, hy_end2⟩ := hone_step (bN n) hx_end hy_end
        have hb_succ : bN (n + 1) = bN n + t_f := by dsimp [bN]; push_cast; ring
        rw [← hb_succ] at hseg hstay_seg hx_end2 hy_end2
        have hb0 : t₀ ≤ bN n := le_add_of_nonneg_right (by positivity)
        have hbc : bN n ≤ bN (n + 1) := by rw [hb_succ]; linarith
        have hseg' : IsSingPertSolIn X f₁ f₂ f₃ g₁ g₂ g₃ φ₀ A ω
            (Icc (bN n) (bN (n + 1))) (bN n) (x_seg (bN n)) (y_seg (bN n)) x_seg y_seg := by
          rwa [hseg.1, hseg.2.1]
        refine ⟨fun t ↦ if t ≤ bN n then x_n t else x_seg t,
          fun t ↦ if t ≤ bN n then y_n t else y_seg t,
          isSingPertSolIn_Icc_glue hb0 hbc hseg.1 hseg.2.1 hsol_n hseg',
          fun t ht ↦ ?_, ?_, ?_⟩
        · by_cases hle : t ≤ bN n
          · simpa only [ite_eq_left hle] using hstay_n t ⟨ht.1, hle⟩
          · simpa only [ite_eq_right hle] using hstay_seg t ⟨(not_le.mp hle).le, ht.2⟩
        · have hnot : ¬ bN (n + 1) ≤ bN n := not_le.mpr (by rw [hb_succ]; linarith)
          simpa only [ite_eq_right hnot] using hx_end2
        · have hnot : ¬ bN (n + 1) ≤ bN n := not_le.mpr (by rw [hb_succ]; linarith)
          simpa only [ite_eq_right hnot] using hy_end2
    choose xN yN hxN_sol hxN_stay _ _ using hex_N
    have hagree : ∀ {m n : ℕ}, m ≤ n →
        EqOn (xN m) (xN n) (Icc t₀ (bN m)) ∧ EqOn (yN m) (yN n) (Icc t₀ (bN m)) :=
      fun {m n} hmn ↦ by
      have hmn1 : ((m + 1 : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by
        exact_mod_cast Nat.add_le_add_right hmn 1
      have hle : bN m ≤ bN n :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_right hmn1 htf.le)
      have hn_res : IsSingPertSolIn X f₁ f₂ f₃ g₁ g₂ g₃ φ₀ A ω
          (Icc t₀ (bN m)) t₀ x₀ y₀ (xN n) (yN n) :=
        ⟨(hxN_sol n).1, (hxN_sol n).2.1, fun t ht ↦ ⟨((hxN_sol n).2.2 t ⟨ht.1, ht.2.trans hle⟩).1,
          ((hxN_sol n).2.2 t ⟨ht.1, ht.2.trans hle⟩).2.1.mono (Icc_subset_Icc_right hle),
          ((hxN_sol n).2.2 t ⟨ht.1, ht.2.trans hle⟩).2.2.mono (Icc_subset_Icc_right hle)⟩⟩
      exact isSingPertSolIn_Icc_eqOn hreg hω₀ h3_lip h3_bdd hω_gt_ω0.le
        (le_add_of_nonneg_right (by positivity)) (hxN_sol m) hn_res
    let idx : ℝ → ℕ := fun t ↦ ⌊max (t - t₀) 0 / t_f⌋₊
    let x_glob : ℝ → E := fun t ↦ xN (idx t) t
    let y_glob : ℝ → F := fun t ↦ yN (idx t) t
    have hlt_bidx (t : ℝ) : t < bN (idx t) := by
      have h1 := mul_lt_mul_of_pos_right (Nat.lt_floor_add_one (max (t - t₀) 0 / t_f)) htf
      rw [div_mul_cancel₀ _ htf.ne'] at h1
      dsimp [bN, idx]; push_cast; linarith [le_max_left (t - t₀) 0]
    have hxy_eq : ∀ (n : ℕ) {t : ℝ}, t ∈ Icc t₀ (bN n) →
        x_glob t = xN n t ∧ y_glob t = yN n t := fun n t ht ↦
      (le_total (idx t) n).elim
        (fun h ↦ ⟨(hagree h).1 ⟨ht.1, (hlt_bidx t).le⟩, (hagree h).2 ⟨ht.1, (hlt_bidx t).le⟩⟩)
        (fun h ↦ ⟨((hagree h).1 ht).symm, ((hagree h).2 ht).symm⟩)
    have hglob_sol :
        IsSingPertSolIn X f₁ f₂ f₃ g₁ g₂ g₃ φ₀ A ω (Ici t₀) t₀ x₀ y₀ x_glob y_glob := by
      refine ⟨by rw [(hxy_eq (idx t₀) ⟨le_rfl, (hlt_bidx t₀).le⟩).1, (hxN_sol (idx t₀)).1],
        by rw [(hxy_eq (idx t₀) ⟨le_rfl, (hlt_bidx t₀).le⟩).2, (hxN_sol (idx t₀)).2.1],
        fun t ht ↦ ?_⟩
      have hmem : t ∈ Icc t₀ (bN (idx t)) := ⟨ht, (hlt_bidx t).le⟩
      have hxt : x_glob t = xN (idx t) t := (hxy_eq (idx t) hmem).1
      have hyt : y_glob t = yN (idx t) t := (hxy_eq (idx t) hmem).2
      refine ⟨by rw [hxt]; exact ((hxN_sol (idx t)).2.2 t hmem).1, ?_, ?_⟩
      · have hd := ((hxN_sol (idx t)).2.2 t hmem).2.1.congr
          (fun _ hs ↦ (hxy_eq (idx t) hs).1) hxt
        rw [hxt, hyt]
        exact hd.mono_of_mem_nhdsWithin (Filter.mem_of_superset
          (inter_mem_nhdsWithin (Ici t₀) (Iio_mem_nhds (hlt_bidx t))) fun s hs ↦ ⟨hs.1, hs.2.le⟩)
      · have hd := ((hxN_sol (idx t)).2.2 t hmem).2.2.congr
          (fun _ hs ↦ (hxy_eq (idx t) hs).2) hyt
        rw [hxt, hyt]
        exact hd.mono_of_mem_nhdsWithin (Filter.mem_of_superset
          (inter_mem_nhdsWithin (Ici t₀) (Iio_mem_nhds (hlt_bidx t))) fun s hs ↦ ⟨hs.1, hs.2.le⟩)
    refine ⟨⟨x_glob, y_glob, hglob_sol⟩, fun x y hsol t ht ↦ ?_⟩
    obtain ⟨hx_u, hy_u⟩ :=
      isSingPertSolIn_Ici_eqOn hreg hω₀ h3_lip h3_bdd hω_gt_ω0.le hsol hglob_sol
    have hmem : t ∈ Icc t₀ (bN (idx t)) := ⟨ht, (hlt_bidx t).le⟩
    rw [hx_u ht, hy_u ht, (hxy_eq (idx t) hmem).1, (hxy_eq (idx t) hmem).2]
    exact hxN_stay (idx t) t hmem
  -- Part 3: Uniform global boundedness (proved before Part 2 so Part 2 can also use stability)
  have hpart3 : ∀ δ_x > (0 : ℝ), ∀ δ_z > (0 : ℝ),
      ∃ ε_x > (0 : ℝ), ∃ ε_z > (0 : ℝ), ∃ ω_star > (0 : ℝ),
      ∀ ω > ω_star, ∀ t₀ : ℝ, ∀ x₀ ∈ X ∩ thickening δ_x S, ∀ y₀ : F,
        ‖y₀ - φ₀ x₀‖ < δ_z →
          (∃ x y, IsSingPertSolIn X f₁ f₂ f₃ g₁ g₂ g₃ φ₀ A ω (Ici t₀) t₀ x₀ y₀ x y) ∧
          (∀ x y, IsSingPertSolIn X f₁ f₂ f₃ g₁ g₂ g₃ φ₀ A ω (Ici t₀) t₀ x₀ y₀ x y →
            ∀ t ≥ t₀, x t ∈ thickening ε_x S ∧ ‖y t - φ₀ (x t)‖ < ε_z) := by
    intro δ_x hδx δ_z hδz
    obtain ⟨ε_bdd, _, hε_bdd⟩ := hbdd δ_x hδx
    let ε_x : ℝ := max (ε_bdd + 1) (δ_x + 1)
    let ε_z : ℝ := gam * δ_z + 1
    obtain ⟨δ_x', hδx', δ_z', hδz', ω_stab, hω_stab, hstab1⟩ :=
      hpart1 ε_x (by dsimp [ε_x]; positivity) ε_z (by dsimp [ε_z]; positivity)
    let η_x : ℝ := min (δ_x' / 2) (δ_x / 2)
    have hηx : 0 < η_x := by dsimp [η_x]; positivity
    obtain ⟨t_f, htf, htf_attr⟩ := hattr η_x hηx δ_x hδx
    let D : ℝ := min (1 / 4) (min (δ_x' / 4) (min (δ_z' / 2) (1 / 2)))
    have hD : 0 < D := by dsimp [D]; positivity
    have hBx : Bornology.IsBounded (thickening δ_x S) :=
      isBounded_thickening_of_isCompact hS_comp hS_ne
    have hBz : Bornology.IsBounded (ball (0 : F) δ_z) := Metric.isBounded_ball
    obtain ⟨ω_sp, hω_sp, hsp⟩ := hpropB1 hBx hBz htf hD
    let ω_exp : ℝ := (Real.log (2 * (gam * δ_z + 1) / δ_z') + 1) / (t_f * lam)
    let ω_star : ℝ := max ω₀ (max ω_stab (max ω_sp ω_exp))
    have hω_star : 0 < ω_star := by dsimp [ω_star]; positivity
    refine ⟨ε_x, by dsimp [ε_x]; positivity, ε_z, by dsimp [ε_z]; positivity,
      ω_star, hω_star, fun ω hω t₀ x₀ hx₀ y₀ hy₀ ↦ ?_⟩
    dsimp [ω_star] at hω
    have hω_gt_ω0 : ω₀ < ω := (le_max_left _ _).trans_lt hω
    have hω_gt_stab : ω_stab < ω := (le_max_of_le_right (le_max_left _ _)).trans_lt hω
    have hω_gt_sp : ω_sp < ω :=
      (le_max_of_le_right (le_max_of_le_right (le_max_left _ _))).trans_lt hω
    have hω_gt_exp : ω_exp < ω :=
      (le_max_of_le_right (le_max_of_le_right (le_max_right _ _))).trans_lt hω
    have hys_mem : y₀ - φ₀ x₀ ∈ ball (0 : F) δ_z := by simpa [dist_zero_right] using hy₀
    obtain ⟨⟨x_seg, y_seg, hseg⟩, _, herr⟩ := hsp ω hω_gt_sp t₀ x₀ hx₀ y₀ hys_mem
    obtain ⟨⟨x_bar, hx_bar⟩, _⟩ := hwell t₀ x₀ hx₀.1
    have ht_end : t₀ + t_f ∈ Icc t₀ (t₀ + t_f) := ⟨le_add_of_nonneg_right htf.le, le_rfl⟩
    have hx_end_mem : x_seg (t₀ + t_f) ∈ X ∩ thickening δ_x' S := by
      refine ⟨(hseg.2.2 _ ht_end).1, ?_⟩
      obtain ⟨hx_c, _⟩ := herr x_seg y_seg x_bar hseg hx_bar (t₀ + t_f) ht_end
      obtain ⟨s, hsS, hds⟩ := Metric.mem_thickening_iff.mp
        (htf_attr t₀ x₀ hx₀ x_bar hx_bar (t₀ + t_f) le_rfl)
      have hD1 : D ≤ δ_x' / 4 := (min_le_right _ _).trans (min_le_left _ _)
      refine Metric.mem_thickening_iff.mpr ⟨s, hsS, ?_⟩
      calc dist (x_seg (t₀ + t_f)) s ≤
            dist (x_seg (t₀ + t_f)) (x_bar (t₀ + t_f)) +
            dist (x_bar (t₀ + t_f)) s := dist_triangle _ _ _
        _ = ‖x_seg (t₀ + t_f) - x_bar (t₀ + t_f)‖ +
            dist (x_bar (t₀ + t_f)) s := by rw [dist_eq_norm]
        _ < D + η_x := add_lt_add hx_c hds
        _ ≤ δ_x' := by linarith [min_le_left (δ_x' / 2) (δ_x / 2)]
    have hy_end_lt : ‖y_seg (t₀ + t_f) - φ₀ (x_seg (t₀ + t_f))‖ < δ_z' := by
      obtain ⟨_, hy_c⟩ := herr x_seg y_seg x_bar hseg hx_bar (t₀ + t_f) ht_end
      rw [add_sub_cancel_left] at hy_c
      have h1 : Real.log (2 * (gam * δ_z + 1) / δ_z') < ω * t_f * lam := by
        have h2 := (div_lt_iff₀ (mul_pos htf hlam)).mp hω_gt_exp
        linarith
      have h2 : 2 * (gam * δ_z + 1) / δ_z' < Real.exp (ω * t_f * lam) :=
        (Real.log_lt_iff_lt_exp (by positivity)).mp h1
      have h3 : Real.exp (-ω * t_f * lam) < δ_z' / (2 * (gam * δ_z + 1)) := by
        rw [show -ω * t_f * lam = -(ω * t_f * lam) by ring, Real.exp_neg]
        have h4 := inv_strictAnti₀ (by positivity) h2
        rwa [inv_div] at h4
      have hD2 : D ≤ δ_z' / 2 :=
        (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
      have hexp_pos : 0 < Real.exp (-ω * t_f * lam) := Real.exp_pos _
      calc ‖y_seg (t₀ + t_f) - φ₀ (x_seg (t₀ + t_f))‖ <
            gam * ‖y₀ - φ₀ x₀‖ * Real.exp (-ω * t_f * lam) + D := hy_c
        _ ≤ (gam * δ_z + 1) * Real.exp (-ω * t_f * lam) + δ_z' / 2 := by
            have : gam * ‖y₀ - φ₀ x₀‖ ≤ gam * δ_z + 1 := by nlinarith
            gcongr
        _ < (gam * δ_z + 1) * (δ_z' / (2 * (gam * δ_z + 1))) + δ_z' / 2 := by gcongr
        _ = δ_z' := by field_simp [show gam * δ_z + 1 ≠ 0 by positivity]; ring
    obtain ⟨⟨x_tail, y_tail, htail_sol⟩, htail_stay⟩ :=
      hstab1 ω hω_gt_stab (t₀ + t_f) (x_seg (t₀ + t_f)) hx_end_mem (y_seg (t₀ + t_f)) hy_end_lt
    let x_tot : ℝ → E := fun t ↦ if t ≤ t₀ + t_f then x_seg t else x_tail t
    let y_tot : ℝ → F := fun t ↦ if t ≤ t₀ + t_f then y_seg t else y_tail t
    have htot_sol : IsSingPertSolIn X f₁ f₂ f₃ g₁ g₂ g₃ φ₀ A ω (Ici t₀) t₀ x₀ y₀ x_tot y_tot := by
      have htf0 : t₀ ≤ t₀ + t_f := le_add_of_nonneg_right htf.le
      have hx_eq1 : EqOn x_tot x_seg (Icc t₀ (t₀ + t_f)) := fun _ ht ↦ ite_eq_left ht.2
      have hy_eq1 : EqOn y_tot y_seg (Icc t₀ (t₀ + t_f)) := fun _ ht ↦ ite_eq_left ht.2
      have hx_eq2 : EqOn x_tot x_tail (Ici (t₀ + t_f)) := fun s hs ↦
        hs.eq_or_lt.elim (fun h ↦ by simp [x_tot, ← h, htail_sol.1])
          (fun h ↦ ite_eq_right (not_le.mpr h))
      have hy_eq2 : EqOn y_tot y_tail (Ici (t₀ + t_f)) := fun s hs ↦
        hs.eq_or_lt.elim (fun h ↦ by simp [y_tot, ← h, htail_sol.2.1])
          (fun h ↦ ite_eq_right (not_le.mpr h))
      have hdx1 : ∀ s ∈ Icc t₀ (t₀ + t_f),
          HasDerivWithinAt x_tot (singPertTotalX f₁ f₂ f₃ ω s (x_tot s) (y_tot s))
            (Icc t₀ (t₀ + t_f)) s :=
        fun s hs ↦ by
          rw [hx_eq1 hs, hy_eq1 hs]; exact (hseg.2.2 s hs).2.1.congr hx_eq1 (hx_eq1 hs)
      have hdx2 : ∀ s ∈ Ici (t₀ + t_f),
          HasDerivWithinAt x_tot (singPertTotalX f₁ f₂ f₃ ω s (x_tot s) (y_tot s))
            (Ici (t₀ + t_f)) s :=
        fun s hs ↦ by
          rw [hx_eq2 hs, hy_eq2 hs]; exact (htail_sol.2.2 s hs).2.1.congr hx_eq2 (hx_eq2 hs)
      have hdy1 : ∀ s ∈ Icc t₀ (t₀ + t_f),
          HasDerivWithinAt y_tot (singPertTotalY φ₀ A g₁ g₂ g₃ ω s (x_tot s) (y_tot s))
            (Icc t₀ (t₀ + t_f)) s :=
        fun s hs ↦ by
          rw [hx_eq1 hs, hy_eq1 hs]; exact (hseg.2.2 s hs).2.2.congr hy_eq1 (hy_eq1 hs)
      have hdy2 : ∀ s ∈ Ici (t₀ + t_f),
          HasDerivWithinAt y_tot (singPertTotalY φ₀ A g₁ g₂ g₃ ω s (x_tot s) (y_tot s))
            (Ici (t₀ + t_f)) s :=
        fun s hs ↦ by
          rw [hx_eq2 hs, hy_eq2 hs]; exact (htail_sol.2.2 s hs).2.2.congr hy_eq2 (hy_eq2 hs)
      refine ⟨by simp [x_tot, htf0, hseg.1], by simp [y_tot, htf0, hseg.2.1],
        fun t ht ↦ ⟨?_, ?_, ?_⟩⟩
      · by_cases hle : t ≤ t₀ + t_f
        · simp only [x_tot, ite_eq_left hle]; exact (hseg.2.2 t ⟨ht, hle⟩).1
        · simp only [x_tot, ite_eq_right hle]; exact (htail_sol.2.2 t (not_le.mp hle).le).1
      · rcases lt_trichotomy t (t₀ + t_f) with hlt | rfl | hgt
        · exact (hdx1 t ⟨ht, hlt.le⟩).mono_of_mem_nhdsWithin (Filter.mem_of_superset
            (inter_mem_nhdsWithin (Ici t₀) (Iio_mem_nhds hlt)) fun s hs ↦ ⟨hs.1, hs.2.le⟩)
        · rw [← Icc_union_Ici_eq_Ici htf0]
          exact (hdx1 (t₀ + t_f) ⟨htf0, le_rfl⟩).union (hdx2 (t₀ + t_f) le_rfl)
        · exact (hdx2 t hgt.le).mono_of_mem_nhdsWithin (Filter.mem_of_superset
            (inter_mem_nhdsWithin (Ici t₀) (Ioi_mem_nhds hgt)) fun s hs ↦ hs.2.le)
      · rcases lt_trichotomy t (t₀ + t_f) with hlt | rfl | hgt
        · exact (hdy1 t ⟨ht, hlt.le⟩).mono_of_mem_nhdsWithin (Filter.mem_of_superset
            (inter_mem_nhdsWithin (Ici t₀) (Iio_mem_nhds hlt)) fun s hs ↦ ⟨hs.1, hs.2.le⟩)
        · rw [← Icc_union_Ici_eq_Ici htf0]
          exact (hdy1 (t₀ + t_f) ⟨htf0, le_rfl⟩).union (hdy2 (t₀ + t_f) le_rfl)
        · exact (hdy2 t hgt.le).mono_of_mem_nhdsWithin (Filter.mem_of_superset
            (inter_mem_nhdsWithin (Ici t₀) (Ioi_mem_nhds hgt)) fun s hs ↦ hs.2.le)
    refine ⟨⟨x_tot, y_tot, htot_sol⟩, fun x y hsol t ht ↦ ?_⟩
    obtain ⟨hx_u, hy_u⟩ := isSingPertSolIn_Ici_eqOn hreg hω₀ h3_lip h3_bdd hω_gt_ω0.le hsol htot_sol
    rw [hx_u ht, hy_u ht]
    by_cases hle : t ≤ t₀ + t_f
    · have ht1 : t ∈ Icc t₀ (t₀ + t_f) := ⟨ht, hle⟩
      have hxe : x_tot t = x_seg t := ite_eq_left hle
      have hye : y_tot t = y_seg t := ite_eq_left hle
      rw [hxe, hye]
      obtain ⟨hx_c, hy_c⟩ := herr x_seg y_seg x_bar hseg hx_bar t ht1
      obtain ⟨s, hsS, hds⟩ := Metric.mem_thickening_iff.mp
        (hε_bdd t₀ x₀ hx₀ x_bar hx_bar t ht)
      have hD1 : D ≤ 1 / 4 := min_le_left _ _
      have hD2 : D ≤ 1 / 2 :=
        (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
      have hexp1 : Real.exp (-ω * (t - t₀) * lam) ≤ 1 := Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
          (neg_nonpos.mpr (hω₀.trans hω_gt_ω0).le) (sub_nonneg.mpr ht)) hlam.le)
      refine ⟨Metric.mem_thickening_iff.mpr ⟨s, hsS, ?_⟩, ?_⟩
      · calc dist (x_seg t) s ≤ dist (x_seg t) (x_bar t) + dist (x_bar t) s :=
              dist_triangle _ _ _
          _ = ‖x_seg t - x_bar t‖ + dist (x_bar t) s := by rw [dist_eq_norm]
          _ < D + ε_bdd := add_lt_add hx_c hds
          _ ≤ ε_bdd + 1 := by linarith
          _ ≤ ε_x := le_max_left _ _
      · calc ‖y_seg t - φ₀ (x_seg t)‖ <
              gam * ‖y₀ - φ₀ x₀‖ * Real.exp (-ω * (t - t₀) * lam) + D := hy_c
          _ ≤ gam * δ_z * 1 + 1 / 2 := by gcongr
          _ < ε_z := by dsimp [ε_z]; linarith
    · have ht2 : t ≥ t₀ + t_f := (not_le.mp hle).le
      have hxe : x_tot t = x_tail t := ite_eq_right hle
      have hye : y_tot t = y_tail t := ite_eq_right hle
      rw [hxe, hye]
      exact htail_stay x_tail y_tail htail_sol t ht2
  -- Part 2: Uniform practical attractivity
  have hpart2 : ∀ ε_x > (0 : ℝ), ∀ ε_z > (0 : ℝ), ∀ δ_x > (0 : ℝ), ∀ δ_z > (0 : ℝ),
      ∃ T_f > (0 : ℝ), ∃ ω_star > (0 : ℝ),
      ∀ ω > ω_star, ∀ t₀ : ℝ, ∀ x₀ ∈ X ∩ thickening δ_x S, ∀ y₀ : F,
        ‖y₀ - φ₀ x₀‖ < δ_z →
          (∃ x y, IsSingPertSolIn X f₁ f₂ f₃ g₁ g₂ g₃ φ₀ A ω (Ici t₀) t₀ x₀ y₀ x y) ∧
          (∀ x y, IsSingPertSolIn X f₁ f₂ f₃ g₁ g₂ g₃ φ₀ A ω (Ici t₀) t₀ x₀ y₀ x y →
            (∀ t₁ ≥ t₀ + T_f, x t₁ ∈ thickening ε_x S) ∧
            (∀ t₂ ≥ t₀ + T_f / ω, ‖y t₂ - φ₀ (x t₂)‖ < ε_z)) := by
    intro ε_x hεx ε_z hεz δ_x hδx δ_z hδz
    obtain ⟨δ_x', hδx', δ_z', hδz', ω_stab, hω_stab, hstab1⟩ := hpart1 ε_x hεx ε_z hεz
    obtain ⟨_, _, _, _, ω_glob, hω_glob, hglob_ex⟩ := hpart3 δ_x hδx δ_z hδz
    let η_x : ℝ := min (δ_x' / 2) (δ_x / 2)
    have hηx : 0 < η_x := by dsimp [η_x]; positivity
    obtain ⟨T_attr, hT_attr, hattr_x⟩ := hattr η_x hηx δ_x hδx
    let η_z : ℝ := min (δ_z' / 2) (ε_z / 2)
    have hηz : 0 < η_z := by dsimp [η_z]; positivity
    let T_fast : ℝ := (Real.log ((gam * δ_z + 1) / η_z) + 1) / lam
    let T_f : ℝ := max T_attr (max T_fast 1)
    have hTf : 0 < T_f := by dsimp [T_f]; positivity
    let D : ℝ := min (δ_x' / 4) η_z
    have hD : 0 < D := by dsimp [D]; positivity
    have hBx : Bornology.IsBounded (thickening δ_x S) :=
      isBounded_thickening_of_isCompact hS_comp hS_ne
    have hBz : Bornology.IsBounded (ball (0 : F) δ_z) := Metric.isBounded_ball
    obtain ⟨ω_sp, hω_sp, hsp⟩ := hpropB1 hBx hBz hTf hD
    let ω_star : ℝ := max ω₀ (max ω_stab (max ω_glob (max ω_sp 1)))
    have hω_star : 0 < ω_star := by dsimp [ω_star]; positivity
    refine ⟨T_f, hTf, ω_star, hω_star, fun ω hω t₀ x₀ hx₀ y₀ hy₀ ↦ ?_⟩
    dsimp [ω_star] at hω
    have hω_gt_ω0 : ω₀ < ω := (le_max_left _ _).trans_lt hω
    have hω_gt_stab : ω_stab < ω := (le_max_of_le_right (le_max_left _ _)).trans_lt hω
    have hω_gt_glob : ω_glob < ω :=
      (le_max_of_le_right (le_max_of_le_right (le_max_left _ _))).trans_lt hω
    have hω_gt_sp : ω_sp < ω := (le_max_of_le_right (le_max_of_le_right
      (le_max_of_le_right (le_max_left _ _)))).trans_lt hω
    have hω_gt_1 : 1 < ω := (le_max_of_le_right (le_max_of_le_right
      (le_max_of_le_right (le_max_right _ _)))).trans_lt hω
    obtain ⟨hex_glob, _⟩ := hglob_ex ω hω_gt_glob t₀ x₀ hx₀ y₀ hy₀
    refine ⟨hex_glob, fun x y hsol ↦ ?_⟩
    have hys_mem : y₀ - φ₀ x₀ ∈ ball (0 : F) δ_z := by simpa [dist_zero_right] using hy₀
    obtain ⟨_, _, herr⟩ := hsp ω hω_gt_sp t₀ x₀ hx₀ y₀ hys_mem
    obtain ⟨⟨x_bar, hx_bar⟩, _⟩ := hwell t₀ x₀ hx₀.1
    have hsol_icc : IsSingPertSolIn X f₁ f₂ f₃ g₁ g₂ g₃ φ₀ A ω (Icc t₀ (t₀ + T_f)) t₀ x₀ y₀ x y :=
      ⟨hsol.1, hsol.2.1, fun t ht ↦ ⟨(hsol.2.2 t ht.1).1,
        (hsol.2.2 t ht.1).2.1.mono Icc_subset_Ici_self,
        (hsol.2.2 t ht.1).2.2.mono Icc_subset_Ici_self⟩⟩
    have hfast_seg : ∀ t ∈ Icc (t₀ + T_f / ω) (t₀ + T_f), ‖y t - φ₀ (x t)‖ < 2 * η_z := by
      intro t ht
      have ht_icc : t ∈ Icc t₀ (t₀ + T_f) :=
        ⟨le_trans (le_add_of_nonneg_right
          (div_nonneg hTf.le (zero_lt_one.trans hω_gt_1).le)) ht.1, ht.2⟩
      obtain ⟨_, hy_c⟩ := herr x y x_bar hsol_icc hx_bar t ht_icc
      have h1 : Real.log ((gam * δ_z + 1) / η_z) < ω * (t - t₀) * lam := by
        have h2 : T_fast * lam ≤ ω * (t - t₀) * lam := by
          have h3 : T_fast ≤ ω * (t - t₀) := by
            have h4 : T_f ≤ ω * (t - t₀) := by
              have h5 := (div_le_iff₀' (zero_lt_one.trans hω_gt_1)).mp
                (sub_nonneg.mpr ht.1 |> fun _ ↦ show T_f / ω ≤ t - t₀ by linarith [ht.1])
              exact h5
            exact ((le_max_left _ _).trans (le_max_right _ _)).trans h4
          exact mul_le_mul_of_nonneg_right h3 hlam.le
        have h3 : Real.log ((gam * δ_z + 1) / η_z) < T_fast * lam := by
          dsimp [T_fast]; rw [div_mul_cancel₀ _ hlam.ne']; linarith
        exact h3.trans_le h2
      have h2 : (gam * δ_z + 1) / η_z < Real.exp (ω * (t - t₀) * lam) :=
        (Real.log_lt_iff_lt_exp (by positivity)).mp h1
      have h3 : Real.exp (-ω * (t - t₀) * lam) < η_z / (gam * δ_z + 1) := by
        rw [show -ω * (t - t₀) * lam = -(ω * (t - t₀) * lam) by ring, Real.exp_neg]
        have h4 := inv_strictAnti₀ (by positivity) h2
        rwa [inv_div] at h4
      have hD2 : D ≤ η_z := min_le_right _ _
      have hexp_pos : 0 < Real.exp (-ω * (t - t₀) * lam) := Real.exp_pos _
      calc ‖y t - φ₀ (x t)‖ <
            gam * ‖y₀ - φ₀ x₀‖ * Real.exp (-ω * (t - t₀) * lam) + D := hy_c
        _ ≤ (gam * δ_z + 1) * Real.exp (-ω * (t - t₀) * lam) + η_z := by
            have : gam * ‖y₀ - φ₀ x₀‖ ≤ gam * δ_z + 1 := by nlinarith
            gcongr
        _ < (gam * δ_z + 1) * (η_z / (gam * δ_z + 1)) + η_z := by gcongr
        _ = 2 * η_z := by field_simp [show gam * δ_z + 1 ≠ 0 by positivity]; ring
    have ht_end : t₀ + T_f ∈ Icc (t₀ + T_f / ω) (t₀ + T_f) := by
      refine ⟨add_le_add le_rfl ?_, le_rfl⟩
      exact div_le_self hTf.le hω_gt_1.le
    have hy_end_lt : ‖y (t₀ + T_f) - φ₀ (x (t₀ + T_f))‖ < δ_z' := by
      have hη1 : η_z ≤ δ_z' / 2 := min_le_left _ _
      exact (hfast_seg (t₀ + T_f) ht_end).trans_le (by linarith)
    have hx_end_mem : x (t₀ + T_f) ∈ X ∩ thickening δ_x' S := by
      have ht_icc : t₀ + T_f ∈ Icc t₀ (t₀ + T_f) := ⟨le_add_of_nonneg_right hTf.le, le_rfl⟩
      refine ⟨(hsol.2.2 _ ht_icc.1).1, ?_⟩
      obtain ⟨hx_c, _⟩ := herr x y x_bar hsol_icc hx_bar (t₀ + T_f) ht_icc
      obtain ⟨s, hsS, hds⟩ := Metric.mem_thickening_iff.mp
        (hattr_x t₀ x₀ hx₀ x_bar hx_bar (t₀ + T_f)
          (by linarith [le_max_left T_attr (max T_fast 1)]))
      have hD1 : D ≤ δ_x' / 4 := min_le_left _ _
      refine Metric.mem_thickening_iff.mpr ⟨s, hsS, ?_⟩
      calc dist (x (t₀ + T_f)) s ≤
            dist (x (t₀ + T_f)) (x_bar (t₀ + T_f)) +
            dist (x_bar (t₀ + T_f)) s := dist_triangle _ _ _
        _ = ‖x (t₀ + T_f) - x_bar (t₀ + T_f)‖ +
            dist (x_bar (t₀ + T_f)) s := by rw [dist_eq_norm]
        _ < D + η_x := add_lt_add hx_c hds
        _ ≤ δ_x' := by linarith [min_le_left (δ_x' / 2) (δ_x / 2)]
    have hsol_tail : IsSingPertSolIn X f₁ f₂ f₃ g₁ g₂ g₃ φ₀ A ω
        (Ici (t₀ + T_f)) (t₀ + T_f) (x (t₀ + T_f)) (y (t₀ + T_f)) x y :=
      ⟨rfl, rfl, fun t ht ↦ ⟨(hsol.2.2 t (le_trans (le_add_of_nonneg_right hTf.le) ht)).1,
        (hsol.2.2 t (le_trans (le_add_of_nonneg_right hTf.le) ht)).2.1.mono
          (Ici_subset_Ici.mpr (le_add_of_nonneg_right hTf.le)),
        (hsol.2.2 t (le_trans (le_add_of_nonneg_right hTf.le) ht)).2.2.mono
          (Ici_subset_Ici.mpr (le_add_of_nonneg_right hTf.le))⟩⟩
    obtain ⟨_, htail_stay⟩ :=
      hstab1 ω hω_gt_stab (t₀ + T_f) (x (t₀ + T_f)) hx_end_mem (y (t₀ + T_f)) hy_end_lt
    refine ⟨fun t₁ ht₁ ↦ (htail_stay x y hsol_tail t₁ ht₁).1, fun t₂ ht₂ ↦ ?_⟩
    by_cases hle : t₂ ≤ t₀ + T_f
    · have hη2 : η_z ≤ ε_z / 2 := min_le_right _ _
      exact (hfast_seg t₂ ⟨ht₂, hle⟩).trans_le (by linarith)
    · exact (htail_stay x y hsol_tail t₂ (not_le.mp hle).le).2
  exact ⟨hS_ne, hSX, hpart1, hpart2, hpart3⟩

/-- **Singularly Perturbed Averaging Stability Theorem on `E` (`arXiv:2203.16808v1`, Theorem II.1)**
(`X = Set.univ` specialization of
`Papers.arxiv_2203_16808.isSingularlySPUASOn_of_reducedAvgField`). -/
theorem isSingularlySPUAS_of_reducedAvgField {E F : Type u}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {S : Set E} (hS_comp : IsCompact S)
    {f₁ f₂ : E → F → ℝ → E} {f₃ : E → F → ℝ → ℝ → E}
    {g₁ g₂ : E → F → ℝ → F} {g₃ : E → F → ℝ → ℝ → F}
    {φ₀ : E → F} {A : F →L[ℝ] F} {T : ℝ}
    (hreg : IsRegularSingPert f₁ f₂ f₃ g₁ g₂ g₃ φ₀ A T)
    (hguas : IsAutGUASOn (reducedAvgField φ₀ A T f₁ f₂ g₁) univ S) :
    IsSingularlySPUAS f₁ f₂ f₃ g₁ g₂ g₃ φ₀ A S :=
  isSingularlySPUASOn_of_reducedAvgField isClosed_univ hS_comp hreg
    (fun _ _ _ _ _ _ _ _ _ _ _ ↦ mem_univ _)
    (fun _ _ _ _ _ _ _ _ _ _ ↦ mem_univ _) hguas

end TheoremII1

end Papers.arxiv_2203_16808
