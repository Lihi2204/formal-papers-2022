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

public import Papers.arxiv_2203_16808.Defs
public import Papers.arxiv_2203_16808.PeriodicBVP
public import Papers.arxiv_2203_16808.NearIdentityShift

import PaperLib.Analysis.ODE.NonautonomousFlow
import TauCeti.Analysis.ODE.Gronwall.TwoSided

/-!
# Compact-Tube Well-Posedness for Singularly Perturbed Systems (`arXiv:2203.16808v1`)

Local and segment-glued existence and uniqueness of trajectories on compact sets for the
singularly perturbed system (`IsSingPertSolIn`) and the near-identity shifted fast-time system
(`IsShiftedSingPertSolIn`), supporting Lemma B.2 (`\thlabel{lem:A}`) and Theorem II.1
(`\thlabel{thm:A}`) in Abdelgalil, Eldesoukey, and Taha, *Singularly Perturbed Averaging with
Application to Bio-Inspired 3D Source Seeking* (`arXiv:2203.16808v1`,
`3d_source_seeking.tex`).

## Main declarations

* `Papers.arxiv_2203_16808.isSingPertSolIn_Icc_eqOn`: Grönwall uniqueness of solutions to the
  original singularly perturbed system on `[a, b]`.
* `Papers.arxiv_2203_16808.isShiftedSingPertSolIn_Icc_eqOn`: Grönwall uniqueness of solutions to
  the shifted fast-time system on `[0, τ₁]`.
* `Papers.arxiv_2203_16808.isShiftedSingPertSolIn_Icc_glue`: concatenation of shifted fast-time
  solutions across `[a, b]` and `[b, c]`.
* `Papers.arxiv_2203_16808.exists_isShiftedSingPertSolIn_Icc_of_stepInvariant`: existence of a
  shifted fast-time solution on `[0, τ_max]` via radial retraction, `ODE.nonautFlow`, and an
  a priori step invariant.

## Source correspondence

- `3d_source_seeking.tex` (`arXiv:2203.16808v1`, Appendix B,
  lines 452–468): well-posedness and continuation of trajectories of (\ref{eq:orig_sys}) and
  (\ref{eq:shifted_orig_sys}) on compact tubes.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Function intervalIntegral MeasureTheory Metric Set Topology
open scoped Pointwise

namespace Papers.arxiv_2203_16808

open ODE

universe u

section CompactTubeWellPosedness

private noncomputable def radialRetract {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (R : ℝ) (v : V) : V :=
  if ‖v‖ ≤ R then v else (R / ‖v‖) • v

private lemma norm_radialRetract_le {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {R : ℝ} (hR : 0 < R) (v : V) : ‖radialRetract R v‖ ≤ R := by
  dsimp only [radialRetract]
  split_ifs with h
  · exact h
  · have hv : 0 < ‖v‖ := hR.trans (not_le.mp h)
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg hR.le hv.le), div_mul_cancel₀ _ hv.ne']

private lemma radialRetract_eq_self {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {R : ℝ} {v : V} (hv : ‖v‖ ≤ R) : radialRetract R v = v := by
  simp [radialRetract, hv]

private lemma lipschitzWith_radialRetract {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {R : ℝ} (hR : 0 < R) : LipschitzWith 2 (radialRetract R : V → V) := by
  rw [lipschitzWith_iff_norm_sub_le]
  intro u v
  simp only [NNReal.coe_ofNat]
  dsimp only [radialRetract]
  split_ifs with hu hv hv
  · linarith [norm_nonneg (u - v)]
  · have hv_pos : 0 < ‖v‖ := hR.trans (not_le.mp hv)
    have h1 : u - (R / ‖v‖) • v = (u - v) + (1 - R / ‖v‖) • v := by
      rw [sub_smul, one_smul]; abel
    have h2 : ‖(1 - R / ‖v‖) • v‖ = ‖v‖ - R := by
      have hpos : 0 ≤ 1 - R / ‖v‖ := sub_nonneg.mpr ((div_le_one hv_pos).mpr (not_le.mp hv).le)
      rw [norm_smul, Real.norm_of_nonneg hpos, sub_mul, one_mul, div_mul_cancel₀ _ hv_pos.ne']
    have h3 : ‖v‖ - R ≤ ‖u - v‖ := by
      have := norm_sub_norm_le v u; rw [norm_sub_rev] at this; linarith
    rw [h1]; exact (norm_add_le _ _).trans (by linarith)
  · have hu_pos : 0 < ‖u‖ := hR.trans (not_le.mp hu)
    have h1 : (R / ‖u‖) • u - v = (u - v) - (1 - R / ‖u‖) • u := by
      rw [sub_smul, one_smul]; abel
    have h2 : ‖(1 - R / ‖u‖) • u‖ = ‖u‖ - R := by
      have hpos : 0 ≤ 1 - R / ‖u‖ := sub_nonneg.mpr ((div_le_one hu_pos).mpr (not_le.mp hu).le)
      rw [norm_smul, Real.norm_of_nonneg hpos, sub_mul, one_mul, div_mul_cancel₀ _ hu_pos.ne']
    have h3 : ‖u‖ - R ≤ ‖u - v‖ := by linarith [norm_sub_norm_le u v]
    rw [h1]; exact (norm_sub_le _ _).trans (by linarith)
  · have hu_pos : 0 < ‖u‖ := hR.trans (not_le.mp hu)
    have hv_pos : 0 < ‖v‖ := hR.trans (not_le.mp hv)
    have h1 : (R / ‖u‖) • u - (R / ‖v‖) • v =
        (R / ‖u‖) • (u - v) + (R / ‖u‖ - R / ‖v‖) • v := by
      rw [smul_sub, sub_smul]; abel
    have ha : ‖(R / ‖u‖) • (u - v)‖ ≤ ‖u - v‖ := by
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg hR.le hu_pos.le)]
      exact mul_le_of_le_one_left (norm_nonneg _) ((div_le_one hu_pos).mpr (not_le.mp hu).le)
    have hb : ‖(R / ‖u‖ - R / ‖v‖) • v‖ ≤ ‖u - v‖ := by
      rw [norm_smul, Real.norm_eq_abs,
        show R / ‖u‖ - R / ‖v‖ = R * (‖v‖ - ‖u‖) / (‖u‖ * ‖v‖) by
          field_simp [hu_pos.ne', hv_pos.ne'],
        abs_div, abs_mul, abs_of_pos hR, abs_of_pos (mul_pos hu_pos hv_pos),
        div_mul_eq_mul_div, mul_div_mul_right _ _ hv_pos.ne', mul_div_right_comm]
      exact (mul_le_of_le_one_left (abs_nonneg _) ((div_le_one hu_pos).mpr (not_le.mp hu).le)).trans
        (by rw [abs_sub_comm]; exact abs_norm_sub_norm_le u v)
    rw [h1]; exact (norm_add_le _ _).trans (by linarith)

private lemma norm_add3_le {G : Type*} [NormedAddCommGroup G] (a b c : G) :
    ‖a + b + c‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ :=
  (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)

private lemma norm_add4_le {G : Type*} [NormedAddCommGroup G] (a b c d : G) :
    ‖a + b + c + d‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ :=
  (norm_add_le _ _).trans (add_le_add_left (norm_add3_le _ _ _) _)

private lemma hasDerivWithinAt_Icc_self {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (f : ℝ → G) (v : G) (a : ℝ) : HasDerivWithinAt f v (Icc a a) a := by
  rw [Icc_self, hasDerivWithinAt_iff_tendsto, nhdsWithin_singleton]
  simpa using tendsto_pure_nhds (fun x' ↦ ‖x' - a‖⁻¹ * ‖f x' - f a - (x' - a) • v‖) a

private lemma singPert_compact_bound_and_lip {E F : Type u}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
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
    {ω : ℝ} (hω_ge : ω₀ ≤ ω) {K : Set (E × F)} (hK : IsCompact K) (a b : ℝ) :
    ∃ B L : ℝ, 0 < B ∧ 0 < L ∧
      (∀ t : ℝ, ∀ p ∈ K,
        ‖(singPertTotalX f₁ f₂ f₃ ω t p.1 p.2,
          singPertTotalY φ₀ A g₁ g₂ g₃ ω t p.1 p.2)‖ ≤ B) ∧
      (∀ t ∈ Icc a b, ∀ p₁ ∈ K, ∀ p₂ ∈ K,
        ‖(singPertTotalX f₁ f₂ f₃ ω t p₁.1 p₁.2,
            singPertTotalY φ₀ A g₁ g₂ g₃ ω t p₁.1 p₁.2) -
          (singPertTotalX f₁ f₂ f₃ ω t p₂.1 p₂.2,
            singPertTotalY φ₀ A g₁ g₂ g₃ ω t p₂.1 p₂.2)‖ ≤ L * ‖p₁ - p₂‖) := by
  obtain ⟨hf₁, hf₂, hg₁, hg₂, hT, hper, _, _, hφ₀, _⟩ := isRegularSingPert_iff.mp hreg
  have hω_pos : 0 < ω := hω₀.trans_le hω_ge
  obtain ⟨Bf1, _, hBf1⟩ := (hf₁.of_le (Nat.zero_le 2)).periodic_exists_norm_le
    hT (fun q τ ↦ (hper q.1 q.2 τ).1) hK
  obtain ⟨Bf2, _, hBf2⟩ := hf₂.periodic_exists_norm_le
    hT (fun q τ ↦ (hper q.1 q.2 τ).2.1) hK
  obtain ⟨Bg1, _, hBg1⟩ := (hg₁.of_le (Nat.zero_le 2)).periodic_exists_norm_le
    hT (fun q τ ↦ (hper q.1 q.2 τ).2.2.1) hK
  obtain ⟨Bg2, _, hBg2⟩ := hg₂.periodic_exists_norm_le
    hT (fun q τ ↦ (hper q.1 q.2 τ).2.2.2) hK
  obtain ⟨By, _, hBy⟩ := (contDiffParam_const_time (k := 0) (E := E × F)
    (contDiff_snd (𝕜 := ℝ) (E := E) (F := F))).periodic_exists_norm_le one_pos (fun _ _ ↦ rfl) hK
  obtain ⟨Bφ₀, _, hBφ₀⟩ := (contDiffParam_const_time
    (hφ₀.of_le (by norm_num : (0 : WithTop ℕ∞) ≤ 3))).periodic_exists_norm_le
    one_pos (fun _ _ ↦ rfl) (hK.image continuous_fst)
  obtain ⟨Lf1, _, hLf1⟩ := (hf₁.of_le (by norm_num : (1 : ℕ) ≤ 2)).periodic_exists_lipschitzOn
    le_rfl hT (fun q τ ↦ (hper q.1 q.2 τ).1) hK
  obtain ⟨Lf2, _, hLf2⟩ := hf₂.periodic_exists_lipschitzOn
    le_rfl hT (fun q τ ↦ (hper q.1 q.2 τ).2.1) hK
  obtain ⟨Lg1, _, hLg1⟩ := (hg₁.of_le (by norm_num : (1 : ℕ) ≤ 2)).periodic_exists_lipschitzOn
    le_rfl hT (fun q τ ↦ (hper q.1 q.2 τ).2.2.1) hK
  obtain ⟨Lg2, _, hLg2⟩ := hg₂.periodic_exists_lipschitzOn
    le_rfl hT (fun q τ ↦ (hper q.1 q.2 τ).2.2.2) hK
  obtain ⟨Lφ₀, hLφ₀0, hLφ₀⟩ := (contDiffParam_const_time
    (hφ₀.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 3))).periodic_exists_lipschitzOn
    le_rfl one_pos (fun _ _ ↦ rfl) (hK.image continuous_fst)
  obtain ⟨B3, h3_b⟩ := h3_bdd K hK
  obtain ⟨L3, h3_l⟩ := h3_lip ω hω_ge K hK a b
  let B3' := max B3 0; have hB3'0 : 0 ≤ B3' := le_max_right B3 0
  let L3' := max L3 0; have hL3'0 : 0 ≤ L3' := le_max_right L3 0
  let Bx : ℝ := Real.sqrt ω * Bf1 + Bf2 + (Real.sqrt ω)⁻¹ * B3'
  let By_tot : ℝ := ω * (‖A‖ * (By + Bφ₀)) + Real.sqrt ω * Bg1 + Bg2 + (Real.sqrt ω)⁻¹ * B3'
  let Lx : ℝ := Real.sqrt ω * Lf1 + Lf2 + (Real.sqrt ω)⁻¹ * L3'
  let Ly : ℝ := ω * (‖A‖ * (1 + Lφ₀)) + Real.sqrt ω * Lg1 + Lg2 + (Real.sqrt ω)⁻¹ * L3'
  let B : ℝ := max Bx By_tot + 1
  let L : ℝ := max Lx Ly + 1
  refine ⟨B, L, by dsimp [B, Bx, By_tot]; positivity, by dsimp [L, Lx, Ly]; positivity,
    fun t p hp ↦ ?_, fun t ht p₁ hp₁ p₂ hp₂ ↦ ?_⟩
  · rw [Prod.norm_def]; refine max_le ?_ ?_
    · simp only [singPertTotalX_apply]
      have ha : ‖Real.sqrt ω • f₁ p.1 p.2 (ω * t)‖ ≤ Real.sqrt ω * Bf1 := by
        rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg ω)]
        exact mul_le_mul_of_nonneg_left (hBf1 p hp (ω * t)) (Real.sqrt_nonneg ω)
      have hb := hBf2 p hp (ω * t)
      have hc : ‖(Real.sqrt ω)⁻¹ • f₃ p.1 p.2 t ω‖ ≤ (Real.sqrt ω)⁻¹ * B3' := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg ω))]
        exact mul_le_mul_of_nonneg_left
          ((h3_b ω hω_ge t p hp).1.trans (le_max_left B3 0)) (inv_nonneg.mpr (Real.sqrt_nonneg ω))
      exact ((norm_add3_le _ _ _).trans (add_le_add (add_le_add ha hb) hc)).trans
        ((le_max_left Bx By_tot).trans (le_add_of_nonneg_right zero_le_one))
    · simp only [singPertTotalY_apply]
      have ha' : ‖A (p.2 - φ₀ p.1)‖ ≤ ‖A‖ * (By + Bφ₀) :=
        (A.le_opNorm _).trans (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans
          (add_le_add (hBy p hp 0) (hBφ₀ p.1 ⟨p, hp, rfl⟩ 0))) (norm_nonneg A))
      have ha : ‖ω • A (p.2 - φ₀ p.1)‖ ≤ ω * (‖A‖ * (By + Bφ₀)) := by
        rw [norm_smul, Real.norm_of_nonneg hω_pos.le]
        exact mul_le_mul_of_nonneg_left ha' hω_pos.le
      have hb : ‖Real.sqrt ω • g₁ p.1 p.2 (ω * t)‖ ≤ Real.sqrt ω * Bg1 := by
        rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg ω)]
        exact mul_le_mul_of_nonneg_left (hBg1 p hp (ω * t)) (Real.sqrt_nonneg ω)
      have hc := hBg2 p hp (ω * t)
      have hd : ‖(Real.sqrt ω)⁻¹ • g₃ p.1 p.2 t ω‖ ≤ (Real.sqrt ω)⁻¹ * B3' := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg ω))]
        exact mul_le_mul_of_nonneg_left
          ((h3_b ω hω_ge t p hp).2.trans (le_max_left B3 0)) (inv_nonneg.mpr (Real.sqrt_nonneg ω))
      exact ((norm_add4_le _ _ _ _).trans (add_le_add (add_le_add (add_le_add ha hb) hc) hd)).trans
        ((le_max_right Bx By_tot).trans (le_add_of_nonneg_right zero_le_one))
  · rw [Prod.norm_def]; refine max_le ?_ ?_
    · simp only [singPertTotalX_apply, Prod.fst_sub]
      rw [show ∀ u₁ u₂ u₃ w₁ w₂ w₃ : E, (u₁ + u₂ + u₃) - (w₁ + w₂ + w₃) =
        (u₁ - w₁) + (u₂ - w₂) + (u₃ - w₃) from fun _ _ _ _ _ _ ↦ by abel]
      have ha : ‖Real.sqrt ω • f₁ p₁.1 p₁.2 (ω * t) - Real.sqrt ω • f₁ p₂.1 p₂.2 (ω * t)‖ ≤
          Real.sqrt ω * (Lf1 * ‖p₁ - p₂‖) := by
        rw [← smul_sub, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg ω)]
        exact mul_le_mul_of_nonneg_left (hLf1 (ω * t) p₁ hp₁ p₂ hp₂) (Real.sqrt_nonneg ω)
      have hb := hLf2 (ω * t) p₁ hp₁ p₂ hp₂
      have hc : ‖(Real.sqrt ω)⁻¹ • f₃ p₁.1 p₁.2 t ω - (Real.sqrt ω)⁻¹ • f₃ p₂.1 p₂.2 t ω‖ ≤
          (Real.sqrt ω)⁻¹ * (L3' * ‖p₁ - p₂‖) := by
        rw [← smul_sub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg ω))]
        exact mul_le_mul_of_nonneg_left ((h3_l t ht p₁ hp₁ p₂ hp₂).1.trans
          (mul_le_mul_of_nonneg_right (le_max_left L3 0) (norm_nonneg _)))
          (inv_nonneg.mpr (Real.sqrt_nonneg ω))
      have hsum := (norm_add3_le _ _ _).trans (add_le_add (add_le_add ha hb) hc)
      rw [show Real.sqrt ω * (Lf1 * ‖p₁ - p₂‖) + Lf2 * ‖p₁ - p₂‖ +
        (Real.sqrt ω)⁻¹ * (L3' * ‖p₁ - p₂‖) = Lx * ‖p₁ - p₂‖ by dsimp [Lx]; ring] at hsum
      exact hsum.trans (mul_le_mul_of_nonneg_right
        ((le_max_left Lx Ly).trans (le_add_of_nonneg_right zero_le_one)) (norm_nonneg _))
    · simp only [singPertTotalY_apply, Prod.snd_sub]
      rw [show ∀ u₁ u₂ u₃ u₄ w₁ w₂ w₃ w₄ : F, (u₁ + u₂ + u₃ + u₄) - (w₁ + w₂ + w₃ + w₄) =
        (u₁ - w₁) + (u₂ - w₂) + (u₃ - w₃) + (u₄ - w₄) from fun _ _ _ _ _ _ _ _ ↦ by abel]
      have ha' : ‖A (p₁.2 - φ₀ p₁.1) - A (p₂.2 - φ₀ p₂.1)‖ ≤
          (‖A‖ * (1 + Lφ₀)) * ‖p₁ - p₂‖ := by
        rw [← map_sub, show (p₁.2 - φ₀ p₁.1) - (p₂.2 - φ₀ p₂.1) =
          (p₁.2 - p₂.2) - (φ₀ p₁.1 - φ₀ p₂.1) by abel]
        have hd1 : ‖p₁.2 - p₂.2‖ ≤ ‖p₁ - p₂‖ := norm_snd_le (p₁ - p₂)
        have hd2 := (hLφ₀ 0 p₁.1 ⟨p₁, hp₁, rfl⟩ p₂.1 ⟨p₂, hp₂, rfl⟩).trans
          (mul_le_mul_of_nonneg_left (norm_fst_le (p₁ - p₂)) hLφ₀0)
        exact (A.le_opNorm _).trans ((mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans
          (add_le_add hd1 hd2)) (norm_nonneg A)).trans_eq (by ring))
      have ha : ‖ω • A (p₁.2 - φ₀ p₁.1) - ω • A (p₂.2 - φ₀ p₂.1)‖ ≤
          ω * ((‖A‖ * (1 + Lφ₀)) * ‖p₁ - p₂‖) := by
        rw [← smul_sub, norm_smul, Real.norm_of_nonneg hω_pos.le]
        exact mul_le_mul_of_nonneg_left ha' hω_pos.le
      have hb : ‖Real.sqrt ω • g₁ p₁.1 p₁.2 (ω * t) - Real.sqrt ω • g₁ p₂.1 p₂.2 (ω * t)‖ ≤
          Real.sqrt ω * (Lg1 * ‖p₁ - p₂‖) := by
        rw [← smul_sub, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg ω)]
        exact mul_le_mul_of_nonneg_left (hLg1 (ω * t) p₁ hp₁ p₂ hp₂) (Real.sqrt_nonneg ω)
      have hc := hLg2 (ω * t) p₁ hp₁ p₂ hp₂
      have hd : ‖(Real.sqrt ω)⁻¹ • g₃ p₁.1 p₁.2 t ω - (Real.sqrt ω)⁻¹ • g₃ p₂.1 p₂.2 t ω‖ ≤
          (Real.sqrt ω)⁻¹ * (L3' * ‖p₁ - p₂‖) := by
        rw [← smul_sub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg ω))]
        exact mul_le_mul_of_nonneg_left ((h3_l t ht p₁ hp₁ p₂ hp₂).2.trans
          (mul_le_mul_of_nonneg_right (le_max_left L3 0) (norm_nonneg _)))
          (inv_nonneg.mpr (Real.sqrt_nonneg ω))
      have hsum := (norm_add4_le _ _ _ _).trans (add_le_add (add_le_add (add_le_add ha hb) hc) hd)
      rw [show ω * ((‖A‖ * (1 + Lφ₀)) * ‖p₁ - p₂‖) + Real.sqrt ω * (Lg1 * ‖p₁ - p₂‖) +
        Lg2 * ‖p₁ - p₂‖ + (Real.sqrt ω)⁻¹ * (L3' * ‖p₁ - p₂‖) = Ly * ‖p₁ - p₂‖ by dsimp [Ly]; ring]
        at hsum
      exact hsum.trans (mul_le_mul_of_nonneg_right
        ((le_max_right Lx Ly).trans (le_add_of_nonneg_right zero_le_one)) (norm_nonneg _))

/-- Grönwall uniqueness of solutions to the singularly perturbed system on `[a, b]` for
`ω ≥ ω₀`. -/
theorem isSingPertSolIn_Icc_eqOn {E F : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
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
    {X : Set E} {ω a b : ℝ} (hω_ge : ω₀ ≤ ω) (hab : a ≤ b) {x₀ : E} {y₀ : F}
    {x₁ x₂ : ℝ → E} {y₁ y₂ : ℝ → F}
    (h1 : IsSingPertSolIn X f₁ f₂ f₃ g₁ g₂ g₃ φ₀ A ω (Icc a b) a x₀ y₀ x₁ y₁)
    (h2 : IsSingPertSolIn X f₁ f₂ f₃ g₁ g₂ g₃ φ₀ A ω (Icc a b) a x₀ y₀ x₂ y₂) :
    EqOn x₁ x₂ (Icc a b) ∧ EqOn y₁ y₂ (Icc a b) := by
  let p₁ : ℝ → E × F := fun t ↦ (x₁ t, y₁ t)
  let p₂ : ℝ → E × F := fun t ↦ (x₂ t, y₂ t)
  have hp1_cont : ContinuousOn p₁ (Icc a b) :=
    ContinuousOn.prodMk (fun t ht ↦ (h1.2.2 t ht).2.1.continuousWithinAt)
      (fun t ht ↦ (h1.2.2 t ht).2.2.continuousWithinAt)
  have hp2_cont : ContinuousOn p₂ (Icc a b) :=
    ContinuousOn.prodMk (fun t ht ↦ (h2.2.2 t ht).2.1.continuousWithinAt)
      (fun t ht ↦ (h2.2.2 t ht).2.2.continuousWithinAt)
  let K : Set (E × F) := p₁ '' Icc a b ∪ p₂ '' Icc a b
  have hK : IsCompact K := (isCompact_Icc.image_of_continuousOn hp1_cont).union
    (isCompact_Icc.image_of_continuousOn hp2_cont)
  obtain ⟨_, L, _, hL0, _, hlip⟩ :=
    singPert_compact_bound_and_lip hreg hω₀ h3_lip h3_bdd hω_ge hK a b
  have hgron := TauCeti.norm_le_gronwallBound_of_norm_derivWithin_le
    (f := fun t ↦ p₁ t - p₂ t) (t₀ := a) (δ := 0) (K := L) (ε := 0) ⟨le_rfl, hab⟩
    (fun t ht ↦ by
      have had1 : HasDerivWithinAt (fun r ↦ x₁ r - x₂ r)
          (singPertTotalX f₁ f₂ f₃ ω t (x₁ t) (y₁ t) - singPertTotalX f₁ f₂ f₃ ω t (x₂ t) (y₂ t))
          (Icc a b) t := (h1.2.2 t ht).2.1.sub (h2.2.2 t ht).2.1
      have had2 : HasDerivWithinAt (fun r ↦ y₁ r - y₂ r)
          (singPertTotalY φ₀ A g₁ g₂ g₃ ω t (x₁ t) (y₁ t) -
            singPertTotalY φ₀ A g₁ g₂ g₃ ω t (x₂ t) (y₂ t))
          (Icc a b) t := (h1.2.2 t ht).2.2.sub (h2.2.2 t ht).2.2
      have hprod : HasDerivWithinAt (fun r ↦ (x₁ r - x₂ r, y₁ r - y₂ r))
          ((singPertTotalX f₁ f₂ f₃ ω t (x₁ t) (y₁ t) -
              singPertTotalX f₁ f₂ f₃ ω t (x₂ t) (y₂ t),
            singPertTotalY φ₀ A g₁ g₂ g₃ ω t (x₁ t) (y₁ t) -
              singPertTotalY φ₀ A g₁ g₂ g₃ ω t (x₂ t) (y₂ t)))
          (Icc a b) t := HasFDerivAtFilter.prodMk had1 had2
      simpa only [p₁, p₂, Prod.mk_sub_mk] using hprod)
    (by dsimp [p₁, p₂]; simp [h1.1, h1.2.1, h2.1, h2.2.1])
    (fun t ht ↦ by
      rw [add_zero]
      exact hlip t ht (p₁ t) (Or.inl ⟨t, ht, rfl⟩) (p₂ t) (Or.inr ⟨t, ht, rfl⟩))
  refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · have h0 := hgron t ht; rw [gronwallBound_ε0, zero_mul] at h0
    exact sub_eq_zero.mp (norm_le_zero_iff.mp ((norm_fst_le (p₁ t - p₂ t)).trans h0))
  · have h0 := hgron t ht; rw [gronwallBound_ε0, zero_mul] at h0
    exact sub_eq_zero.mp (norm_le_zero_iff.mp ((norm_snd_le (p₁ t - p₂ t)).trans h0))

private lemma image_affine_Icc {t₀ ε τ₁ : ℝ} (hε : 0 < ε) :
    (fun t ↦ (ε ^ 2)⁻¹ * (t - t₀)) '' Icc t₀ (t₀ + (ε ^ 2) * τ₁) = Icc 0 τ₁ := by
  have hε2 : ε ^ 2 ≠ 0 := pow_ne_zero 2 hε.ne'
  ext τ; simp only [mem_image, mem_Icc]
  constructor
  · rintro ⟨t, ⟨ht1, ht2⟩, rfl⟩
    refine ⟨mul_nonneg (inv_nonneg.mpr (sq_nonneg ε)) (sub_nonneg.mpr ht1), ?_⟩
    calc (ε ^ 2)⁻¹ * (t - t₀) ≤ (ε ^ 2)⁻¹ * ((ε ^ 2) * τ₁) :=
          mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr (sq_nonneg ε))
      _ = τ₁ := by rw [← mul_assoc, inv_mul_cancel₀ hε2, one_mul]
  · rintro ⟨h1, h2⟩
    refine ⟨t₀ + (ε ^ 2) * τ,
      ⟨le_add_of_nonneg_right (mul_nonneg (sq_nonneg ε) h1),
       add_le_add_right (mul_le_mul_of_nonneg_left h2 (sq_nonneg ε)) t₀⟩, ?_⟩
    rw [add_sub_cancel_left, ← mul_assoc, inv_mul_cancel₀ hε2, one_mul]

/-- Grönwall uniqueness of solutions to the shifted fast-time system on `[0, τ₁]` for
`ω₀ ≤ (ε ^ 2)⁻¹`. -/
theorem isShiftedSingPertSolIn_Icc_eqOn {E F : Type u}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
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
    {X : Set E} {t₀ ε τ₁ : ℝ} (hε : 0 < ε) (hω_ge : ω₀ ≤ (ε ^ 2)⁻¹) (hτ₁ : 0 ≤ τ₁)
    {x₀ : E} {z₀ : F} {xS₁ xS₂ : ℝ → E} {zS₁ zS₂ : ℝ → F}
    (h1 : IsShiftedSingPertSolIn X φ₀ A T f₁ f₂ f₃ g₁ g₂ g₃ t₀ ε (Icc 0 τ₁) x₀ z₀ xS₁ zS₁)
    (h2 : IsShiftedSingPertSolIn X φ₀ A T f₁ f₂ f₃ g₁ g₂ g₃ t₀ ε (Icc 0 τ₁) x₀ z₀ xS₂ zS₂) :
    EqOn xS₁ xS₂ (Icc 0 τ₁) ∧ EqOn zS₁ zS₂ (Icc 0 τ₁) := by
  have hε2 : ε ^ 2 ≠ 0 := pow_ne_zero 2 hε.ne'
  have himg := image_affine_Icc (t₀ := t₀) (τ₁ := τ₁) hε
  let y₀ := nearIdY φ₀ A T f₁ f₂ g₁ g₂ ε x₀ z₀ ((ε ^ 2)⁻¹ * t₀)
  have hz₀ : z₀ = nearIdZ φ₀ A T f₁ f₂ g₁ g₂ ε x₀ y₀ ((ε ^ 2)⁻¹ * t₀) :=
    (nearIdZ_nearIdY _ _ _ _ _ _ _ _ _ _ _).symm
  have h1' : IsShiftedSingPertSolIn X φ₀ A T f₁ f₂ f₃ g₁ g₂ g₃ t₀ ε
      ((fun t ↦ (ε ^ 2)⁻¹ * (t - t₀)) '' Icc t₀ (t₀ + (ε ^ 2) * τ₁)) x₀
      (nearIdZ φ₀ A T f₁ f₂ g₁ g₂ ε x₀ y₀ ((ε ^ 2)⁻¹ * t₀)) xS₁ zS₁ := by
    rw [himg, ← hz₀]; exact h1
  have h2' : IsShiftedSingPertSolIn X φ₀ A T f₁ f₂ f₃ g₁ g₂ g₃ t₀ ε
      ((fun t ↦ (ε ^ 2)⁻¹ * (t - t₀)) '' Icc t₀ (t₀ + (ε ^ 2) * τ₁)) x₀
      (nearIdZ φ₀ A T f₁ f₂ g₁ g₂ ε x₀ y₀ ((ε ^ 2)⁻¹ * t₀)) xS₂ zS₂ := by
    rw [himg, ← hz₀]; exact h2
  have ho1 := hreg.isSingPertSolIn_of_isShiftedSingPertSolIn hε h1'
  have ho2 := hreg.isSingPertSolIn_of_isShiftedSingPertSolIn hε h2'
  have hab : t₀ ≤ t₀ + (ε ^ 2) * τ₁ := le_add_of_nonneg_right (mul_nonneg (sq_nonneg ε) hτ₁)
  obtain ⟨hx_eq, hy_eq⟩ := isSingPertSolIn_Icc_eqOn hreg hω₀ h3_lip h3_bdd hω_ge hab ho1 ho2
  refine ⟨fun τ hτ ↦ ?_, fun τ hτ ↦ ?_⟩
  · have ht : t₀ + (ε ^ 2) * τ ∈ Icc t₀ (t₀ + (ε ^ 2) * τ₁) :=
      ⟨le_add_of_nonneg_right (mul_nonneg (sq_nonneg ε) hτ.1),
       add_le_add_right (mul_le_mul_of_nonneg_left hτ.2 (sq_nonneg ε)) t₀⟩
    have hpt := hx_eq ht; dsimp only at hpt
    rwa [add_sub_cancel_left, ← mul_assoc, inv_mul_cancel₀ hε2, one_mul] at hpt
  · have ht : t₀ + (ε ^ 2) * τ ∈ Icc t₀ (t₀ + (ε ^ 2) * τ₁) :=
      ⟨le_add_of_nonneg_right (mul_nonneg (sq_nonneg ε) hτ.1),
       add_le_add_right (mul_le_mul_of_nonneg_left hτ.2 (sq_nonneg ε)) t₀⟩
    have hptx := hx_eq ht; have hpty := hy_eq ht; dsimp only at hptx hpty
    rw [add_sub_cancel_left, ← mul_assoc, inv_mul_cancel₀ hε2, one_mul] at hptx hpty
    have hinv := congrArg (fun w ↦
      nearIdZ φ₀ A T f₁ f₂ g₁ g₂ ε (xS₁ τ) w ((ε ^ 2)⁻¹ * (t₀ + (ε ^ 2) * τ))) hpty
    rw [hptx] at hinv
    simpa only [nearIdZ_nearIdY] using hinv

private lemma derivWithin_Icc_glue_left {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : ℝ → G} {v : G} {b c τ : ℝ} (hb : 0 ≤ b) (hbc : b ≤ c) (hτ : τ ∈ Icc 0 b)
    (h1 : HasDerivWithinAt f v (Icc 0 b) τ)
    (h2 : τ = b → HasDerivWithinAt f v (Icc b c) τ) :
    HasDerivWithinAt f v (Icc 0 c) τ := by
  by_cases htb : τ = b
  · rw [← Icc_union_Icc_eq_Icc hb hbc]
    exact h1.union (h2 htb)
  · have hlt : τ < b := lt_of_le_of_ne hτ.2 htb
    exact h1.mono_of_mem_nhdsWithin (Filter.mem_of_superset
      (inter_mem_nhdsWithin (Icc 0 c) (Iio_mem_nhds hlt)) fun s hs ↦ ⟨hs.1.1, hs.2.le⟩)

private lemma derivWithin_Icc_glue_right {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : ℝ → G} {v : G} {b c τ : ℝ} (hb : 0 ≤ b) (hbc : b ≤ c) (hτ : τ ∈ Icc b c)
    (h1 : τ = b → HasDerivWithinAt f v (Icc 0 b) τ)
    (h2 : HasDerivWithinAt f v (Icc b c) τ) :
    HasDerivWithinAt f v (Icc 0 c) τ := by
  by_cases htb : τ = b
  · rw [← Icc_union_Icc_eq_Icc hb hbc]
    exact (h1 htb).union h2
  · have hgt : b < τ := lt_of_le_of_ne hτ.1 (Ne.symm htb)
    exact h2.mono_of_mem_nhdsWithin (Filter.mem_of_superset
      (inter_mem_nhdsWithin (Icc 0 c) (Ioi_mem_nhds hgt)) fun s hs ↦ ⟨hs.2.le, hs.1.2⟩)

/-- Concatenation of two shifted fast-time solutions on `[0, b]` and `[b, c]` (`0 ≤ b ≤ c`). -/
theorem isShiftedSingPertSolIn_Icc_glue {E F : Type u}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {X : Set E} {φ₀ : E → F} {A : F →L[ℝ] F} {T : ℝ}
    {f₁ f₂ : E → F → ℝ → E} {f₃ : E → F → ℝ → ℝ → E}
    {g₁ g₂ : E → F → ℝ → F} {g₃ : E → F → ℝ → ℝ → F}
    {t₀ ε b c : ℝ} (hb : 0 ≤ b) (hbc : b ≤ c)
    {x₀ : E} {z₀ : F} {x₁ x₂ : ℝ → E} {z₁ z₂ : ℝ → F}
    (hx2b : x₂ b = x₁ b) (hz2b : z₂ b = z₁ b)
    (h1 : IsShiftedSingPertSolIn X φ₀ A T f₁ f₂ f₃ g₁ g₂ g₃ t₀ ε (Icc 0 b) x₀ z₀ x₁ z₁)
    (h2 : IsShiftedSingPertSolIn X φ₀ A T f₁ f₂ f₃ g₁ g₂ g₃ t₀ ε (Icc b c) (x₂ 0) (z₂ 0) x₂ z₂) :
    IsShiftedSingPertSolIn X φ₀ A T f₁ f₂ f₃ g₁ g₂ g₃ t₀ ε (Icc 0 c) x₀ z₀
      (fun τ ↦ if τ ≤ b then x₁ τ else x₂ τ)
      (fun τ ↦ if τ ≤ b then z₁ τ else z₂ τ) := by
  let x := fun τ ↦ if τ ≤ b then x₁ τ else x₂ τ
  let z := fun τ ↦ if τ ≤ b then z₁ τ else z₂ τ
  have hxb : x b = x₁ b := by simp [x]
  have hzb : z b = z₁ b := by simp [z]
  have hx_eq1 : EqOn x x₁ (Icc 0 b) := fun _ hτ ↦ by simp [x, hτ.2]
  have hz_eq1 : EqOn z z₁ (Icc 0 b) := fun _ hτ ↦ by simp [z, hτ.2]
  have hx_eq2 : EqOn x x₂ (Icc b c) := fun τ hτ ↦ by
    by_cases hle : τ ≤ b
    · rw [le_antisymm hle hτ.1, hxb, hx2b]
    · simp [x, hle]
  have hz_eq2 : EqOn z z₂ (Icc b c) := fun τ hτ ↦ by
    by_cases hle : τ ≤ b
    · rw [le_antisymm hle hτ.1, hzb, hz2b]
    · simp [z, hle]
  change x 0 = x₀ ∧ z 0 = z₀ ∧ _
  refine ⟨by rw [hx_eq1 ⟨le_rfl, hb⟩, h1.1], by rw [hz_eq1 ⟨le_rfl, hb⟩, h1.2.1], fun τ hτ ↦ ?_⟩
  by_cases hle : τ ≤ b
  · have hτ1 : τ ∈ Icc 0 b := ⟨hτ.1, hle⟩
    obtain ⟨hxX, hxd, hzd⟩ := h1.2.2 τ hτ1
    have hxt : x τ = x₁ τ := hx_eq1 hτ1; have hzt : z τ = z₁ τ := hz_eq1 hτ1
    dsimp only [x, z] at hxt hzt ⊢
    rw [hxt, hzt]
    refine ⟨hxX, ?_, ?_⟩
    · refine derivWithin_Icc_glue_left hb hbc hτ1
        (hxd.congr hx_eq1 (hx_eq1 hτ1)) fun htb ↦ ?_
      have h2b := (h2.2.2 b ⟨le_rfl, hbc⟩).2.1.congr hx_eq2 (hx_eq2 ⟨le_rfl, hbc⟩)
      dsimp only [x, z] at h2b
      subst htb; rw [hx2b, hz2b] at h2b; exact h2b
    · refine derivWithin_Icc_glue_left hb hbc hτ1
        (hzd.congr hz_eq1 (hz_eq1 hτ1)) fun htb ↦ ?_
      have h2b := (h2.2.2 b ⟨le_rfl, hbc⟩).2.2.congr hz_eq2 (hz_eq2 ⟨le_rfl, hbc⟩)
      dsimp only [x, z] at h2b
      subst htb; rw [hx2b, hz2b] at h2b; exact h2b
  · have hgt : b < τ := not_le.mp hle
    have hτ2 : τ ∈ Icc b c := ⟨hgt.le, hτ.2⟩
    obtain ⟨hxX, hxd2, hzd2⟩ := h2.2.2 τ hτ2
    have hxt : x τ = x₂ τ := hx_eq2 hτ2; have hzt : z τ = z₂ τ := hz_eq2 hτ2
    dsimp only [x, z] at hxt hzt ⊢
    rw [hxt, hzt]
    refine ⟨hxX, ?_, ?_⟩
    · exact derivWithin_Icc_glue_right hb hbc hτ2
        (fun htb ↦ (htb ▸ hgt).false.elim) (hxd2.congr hx_eq2 (hx_eq2 hτ2))
    · exact derivWithin_Icc_glue_right hb hbc hτ2
        (fun htb ↦ (htb ▸ hgt).false.elim) (hzd2.congr hz_eq2 (hz_eq2 hτ2))

private lemma exists_isShiftedSingPertSolIn_short_step {E F : Type u}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {f₁ f₂ : E → F → ℝ → E} {f₃ : E → F → ℝ → ℝ → E}
    {g₁ g₂ : E → F → ℝ → F} {g₃ : E → F → ℝ → ℝ → F}
    {φ₀ : E → F} {A : F →L[ℝ] F} {T : ℝ}
    (hreg : IsRegularSingPert f₁ f₂ f₃ g₁ g₂ g₃ φ₀ A T)
    {ω₀ : ℝ} (hω₀ : 0 < ω₀)
    (h3_cont : ContinuousOn
      (fun q : ((E × F) × ℝ) × ℝ ↦ (f₃ q.1.1.1 q.1.1.2 q.1.2 q.2, g₃ q.1.1.1 q.1.1.2 q.1.2 q.2))
      (univ ×ˢ Ici ω₀))
    (h3_lip : ∀ ω ≥ ω₀, ∀ K : Set (E × F), IsCompact K → ∀ a b : ℝ, ∃ L,
      ∀ t ∈ Icc a b, ∀ p₁ ∈ K, ∀ p₂ ∈ K,
        ‖f₃ p₁.1 p₁.2 t ω - f₃ p₂.1 p₂.2 t ω‖ ≤ L * ‖p₁ - p₂‖ ∧
        ‖g₃ p₁.1 p₁.2 t ω - g₃ p₂.1 p₂.2 t ω‖ ≤ L * ‖p₁ - p₂‖)
    (h3_bdd : ∀ K : Set (E × F), IsCompact K → ∃ B,
      ∀ ω ≥ ω₀, ∀ t : ℝ, ∀ p ∈ K, ‖f₃ p.1 p.2 t ω‖ ≤ B ∧ ‖g₃ p.1 p.2 t ω‖ ≤ B)
    {X : Set E}
    (hX_inv : ∀ ω > (0 : ℝ), ∀ a b : ℝ, a < b → ∀ x : ℝ → E, ∀ y : ℝ → F, x a ∈ X →
      (∀ t ∈ Icc a b,
        HasDerivWithinAt x (singPertTotalX f₁ f₂ f₃ ω t (x t) (y t)) (Icc a b) t ∧
        HasDerivWithinAt y (singPertTotalY φ₀ A g₁ g₂ g₃ ω t (x t) (y t)) (Icc a b) t) →
      ∀ t ∈ Icc a b, x t ∈ X)
    {M_x : Set E} (hMx : IsCompact M_x) {M_z : Set F} (hMz : IsCompact M_z)
    {r_x r_z : ℝ} (hrx : 0 < r_x) (hrz : 0 < r_z)
    {ε t₀ τ_max : ℝ} (hε : ε ∈ Ioc (0 : ℝ) (min 1 (Real.sqrt ω₀)⁻¹)) (hτ_max : 0 ≤ τ_max) :
    ∃ δ_τ > (0 : ℝ), ∀ τ_s ∈ Icc (0 : ℝ) τ_max, ∀ x_s ∈ X ∩ M_x, ∀ z_s ∈ M_z,
      let τ_e := min (τ_s + δ_τ) τ_max
      ∃ x_seg z_seg,
        IsShiftedSingPertSolIn X φ₀ A T f₁ f₂ f₃ g₁ g₂ g₃ t₀ ε (Icc τ_s τ_e)
          (x_seg 0) (z_seg 0) x_seg z_seg ∧
        x_seg τ_s = x_s ∧ z_seg τ_s = z_s ∧
        ∀ τ ∈ Icc τ_s τ_e, ‖x_seg τ - x_s‖ ≤ r_x ∧ ‖z_seg τ - z_s‖ ≤ r_z := by
  obtain ⟨hf₁, hf₂, hg₁, hg₂, hT, hper, _, _, hφ₀, _⟩ := isRegularSingPert_iff.mp hreg
  have := hτ_max
  have hε_pos : 0 < ε := hε.1
  have hε_le1 : ε ≤ 1 := hε.2.trans (min_le_left _ _)
  have hε2 : ε ^ 2 ≠ 0 := pow_ne_zero 2 hε_pos.ne'
  have hω_ge : ω₀ ≤ (ε ^ 2)⁻¹ := by
    have h1 : ε ≤ (Real.sqrt ω₀)⁻¹ := hε.2.trans (min_le_right _ _)
    have h2 : Real.sqrt ω₀ ≤ ε⁻¹ := (le_inv_comm₀ hε_pos (Real.sqrt_pos.mpr hω₀)).mp h1
    have h3 : ω₀ ≤ (ε⁻¹) ^ 2 := by
      calc ω₀ = (Real.sqrt ω₀) ^ 2 := (Real.sq_sqrt hω₀.le).symm
        _ ≤ (ε⁻¹) ^ 2 := sq_le_sq.mpr (by rwa [abs_of_pos (Real.sqrt_pos.mpr hω₀),
            abs_of_pos (inv_pos.mpr hε_pos)])
    rwa [inv_pow] at h3
  let ω : ℝ := (ε ^ 2)⁻¹
  have hω_pos : 0 < ω := hω₀.trans_le hω_ge
  let K_xz : Set (E × F) := M_x ×ˢ M_z
  have hK_xz : IsCompact K_xz := hMx.prod hMz
  obtain ⟨BMx, _, hBMx⟩ := (contDiffParam_const_time (k := 0) (E := E × F)
    (contDiff_fst (𝕜 := ℝ) (E := E) (F := F))).periodic_exists_norm_le one_pos
    (fun _ _ ↦ rfl) hK_xz
  obtain ⟨BMz, _, hBMz⟩ := (contDiffParam_const_time (k := 0) (E := E × F)
    (contDiff_snd (𝕜 := ℝ) (E := E) (F := F))).periodic_exists_norm_le one_pos
    (fun _ _ ↦ rfl) hK_xz
  obtain ⟨Bφ₀, _, hBφ₀⟩ := (contDiffParam_const_time
    (hφ₀.of_le (by norm_num : (0 : WithTop ℕ∞) ≤ 3))).periodic_exists_norm_le
    one_pos (fun _ _ ↦ rfl) hMx
  obtain ⟨Bφ₁, _, hBφ₁⟩ :=
    (hreg.contDiffParam_reducedPhi1.of_le (Nat.zero_le 2)).periodic_exists_norm_le
    hT hreg.reducedPhi1_periodic hMx
  obtain ⟨Bφ₂, _, hBφ₂⟩ := hreg.contDiffParam_reducedPhi2.periodic_exists_norm_le
    hT hreg.reducedPhi2_periodic hMx
  let R_orig : ℝ := max BMx (BMz + Bφ₀ + Bφ₁ + Bφ₂) + 1
  have hR_orig_pos : 0 < R_orig := by
    have := hBMx; have := hBMz; have := hBφ₀; have := hBφ₁; have := hBφ₂
    dsimp [R_orig]; positivity
  let K_big : Set (E × F) := closedBall (0 : E × F) (R_orig + 1)
  have hK_big : IsCompact K_big := isCompact_closedBall _ _
  let t_min : ℝ := t₀
  let t_max : ℝ := t₀ + (ε ^ 2) * τ_max
  obtain ⟨B_big, L_big, hB_big, hL_big, hB_tot, hL_tot⟩ :=
    singPert_compact_bound_and_lip hreg hω₀ h3_lip h3_bdd hω_ge hK_big t_min t_max
  obtain ⟨Lφ₀, hLφ₀0, hLφ₀⟩ := (contDiffParam_const_time
    (hφ₀.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 3))).periodic_exists_lipschitzOn
    le_rfl one_pos (fun _ _ ↦ rfl) (hK_big.image continuous_fst)
  obtain ⟨Lφ₁, hLφ₁0, hLφ₁⟩ := (hreg.contDiffParam_reducedPhi1.of_le
    (by norm_num : (1 : ℕ) ≤ 2)).periodic_exists_lipschitzOn le_rfl hT hreg.reducedPhi1_periodic
    (hK_big.image continuous_fst)
  obtain ⟨Lφ₂, hLφ₂0, hLφ₂⟩ := hreg.contDiffParam_reducedPhi2.periodic_exists_lipschitzOn
    le_rfl hT hreg.reducedPhi2_periodic (hK_big.image continuous_fst)
  obtain ⟨Bb₁, hBb₁0, hBb₁⟩ := (hreg.contDiffParam_reducedB1.of_le
    (Nat.zero_le 2)).periodic_exists_norm_le hT hreg.reducedB1_periodic
    (hK_big.image continuous_fst)
  obtain ⟨Bb₂, hBb₂0, hBb₂⟩ := hreg.contDiffParam_reducedB2.periodic_exists_norm_le
    hT hreg.reducedB2_periodic (hK_big.image continuous_fst)
  obtain ⟨Bφ₁', hBφ₁'0, hBφ₁'⟩ := (hreg.contDiffParam_reducedPhi1.of_le
    (Nat.zero_le 2)).periodic_exists_norm_le hT hreg.reducedPhi1_periodic
    (hK_big.image continuous_fst)
  obtain ⟨Bφ₂', hBφ₂'0, hBφ₂'⟩ := hreg.contDiffParam_reducedPhi2.periodic_exists_norm_le
    hT hreg.reducedPhi2_periodic (hK_big.image continuous_fst)
  let B_dφ₁ : ℝ := ‖A‖ * Bφ₁' + Bb₁
  let B_dφ₂ : ℝ := ‖A‖ * Bφ₂' + Bb₂
  let C_z_step : ℝ :=
    (1 + Lφ₀ + ε * Lφ₁ + (ε ^ 2) * Lφ₂) * B_big + (ε * B_dφ₁ + (ε ^ 2) * B_dφ₂) * ω + 1
  have hCz_pos : 0 < C_z_step := by
    have := hLφ₀0; have := hLφ₁0; have := hLφ₂0; have := hBb₁0; have := hBb₂0
    have := hBφ₁'0; have := hBφ₂'0
    dsimp [C_z_step, B_dφ₁, B_dφ₂]; positivity
  let δ_t : ℝ := min (1 / (B_big + 1)) (min (r_x / (B_big + 1)) (r_z / C_z_step))
  have hδt_pos : 0 < δ_t := by dsimp [δ_t]; positivity
  let δ_τ : ℝ := ω * δ_t
  refine ⟨δ_τ, mul_pos hω_pos hδt_pos, fun τ_s hτ_s x_s hx_s z_s hz_s ↦ ?_⟩
  let τ_e : ℝ := min (τ_s + δ_τ) τ_max
  have hτ_se : τ_s ≤ τ_e := le_min (le_add_of_nonneg_right (mul_pos hω_pos hδt_pos).le) hτ_s.2
  have hτ_e_max : τ_e ≤ τ_max := min_le_right _ _
  let t_s : ℝ := t₀ + (ε ^ 2) * τ_s
  let t_e : ℝ := t₀ + (ε ^ 2) * τ_e
  have ht_se : t_s ≤ t_e := add_le_add_right (mul_le_mul_of_nonneg_left hτ_se (sq_nonneg ε)) t₀
  have ht_s_mem : t_s ∈ Icc t_min t_max :=
    ⟨le_add_of_nonneg_right (mul_nonneg (sq_nonneg ε) hτ_s.1),
     add_le_add_right (mul_le_mul_of_nonneg_left hτ_s.2 (sq_nonneg ε)) t₀⟩
  have ht_e_mem : t_e ∈ Icc t_min t_max :=
    ⟨le_add_of_nonneg_right (mul_nonneg (sq_nonneg ε) (hτ_s.1.trans hτ_se)),
     add_le_add_right (mul_le_mul_of_nonneg_left hτ_e_max (sq_nonneg ε)) t₀⟩
  have hte_sub_ts : t_e - t_s ≤ δ_t := by
    have h1 : τ_e - τ_s ≤ δ_τ := by linarith [min_le_left (τ_s + δ_τ) τ_max]
    calc t_e - t_s = (ε ^ 2) * (τ_e - τ_s) := by dsimp [t_e, t_s]; ring
      _ ≤ (ε ^ 2) * δ_τ := mul_le_mul_of_nonneg_left h1 (sq_nonneg ε)
      _ = δ_t := by dsimp [δ_τ, ω]; rw [← mul_assoc, mul_inv_cancel₀ hε2, one_mul]
  let θ_s : ℝ := τ_s + ω * t₀
  let y_s : F := nearIdY φ₀ A T f₁ f₂ g₁ g₂ ε x_s z_s θ_s
  have hps_norm : ‖(x_s, y_s)‖ ≤ R_orig := by
    rw [Prod.norm_def]; refine max_le ?_ ?_
    · exact (hBMx (x_s, z_s) ⟨hx_s.2, hz_s⟩ 0).trans
        ((le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one))
    · have hy_bound : ‖y_s‖ ≤ BMz + Bφ₀ + Bφ₁ + Bφ₂ := by
        dsimp only [y_s]; rw [nearIdY_def]
        have h4 := norm_add4_le z_s (φ₀ x_s) (ε • reducedPhi1 φ₀ A T f₁ g₁ x_s θ_s)
          ((ε ^ 2) • reducedPhi2 φ₀ A T f₁ f₂ g₁ g₂ x_s θ_s)
        have h1 := hBMz (x_s, z_s) ⟨hx_s.2, hz_s⟩ 0
        have h2 := hBφ₀ x_s hx_s.2 0
        have h3 : ‖ε • reducedPhi1 φ₀ A T f₁ g₁ x_s θ_s‖ ≤ Bφ₁ := by
          rw [norm_smul, Real.norm_of_nonneg hε_pos.le]
          exact (mul_le_mul_of_nonneg_left (hBφ₁ x_s hx_s.2 θ_s) hε_pos.le).trans
            (mul_le_of_le_one_left ((norm_nonneg _).trans (hBφ₁ x_s hx_s.2 θ_s)) hε_le1)
        have h4' : ‖(ε ^ 2) • reducedPhi2 φ₀ A T f₁ f₂ g₁ g₂ x_s θ_s‖ ≤ Bφ₂ := by
          rw [norm_smul, Real.norm_of_nonneg (sq_nonneg ε)]
          have hεsq1 : ε ^ 2 ≤ 1 := by nlinarith
          exact (mul_le_mul_of_nonneg_left (hBφ₂ x_s hx_s.2 θ_s) (sq_nonneg ε)).trans
            (mul_le_of_le_one_left ((norm_nonneg _).trans (hBφ₂ x_s hx_s.2 θ_s)) hεsq1)
        linarith
      exact hy_bound.trans ((le_max_right _ _).trans (le_add_of_nonneg_right zero_le_one))
  let ret := radialRetract (R_orig + 1) (V := E × F)
  let Φ : ℝ → (E × F) → (E × F) := fun t p ↦
    (singPertTotalX f₁ f₂ f₃ ω t (ret p).1 (ret p).2,
     singPertTotalY φ₀ A g₁ g₂ g₃ ω t (ret p).1 (ret p).2)
  have hret_mem : ∀ p : E × F, ret p ∈ K_big := fun p ↦ by
    rw [mem_closedBall, dist_zero_right]; exact norm_radialRetract_le (by positivity) p
  have hΦ_cont : ContinuousOn (uncurry Φ) (Icc t_min t_max ×ˢ univ) := by
    have hret_c : Continuous ret := (lipschitzWith_radialRetract (by positivity)).continuous
    have hmap1 : Continuous (fun q : ℝ × (E × F) ↦ (ret q.2).1) :=
      continuous_fst.comp (hret_c.comp continuous_snd)
    have hmap2 : Continuous (fun q : ℝ × (E × F) ↦ (ret q.2).2) :=
      continuous_snd.comp (hret_c.comp continuous_snd)
    have ht_c : Continuous (fun q : ℝ × (E × F) ↦ ω * q.1) := continuous_const.mul continuous_fst
    have hf1_c : Continuous (fun q : ℝ × (E × F) ↦ f₁ (ret q.2).1 (ret q.2).2 (ω * q.1)) :=
      (hf₁.of_le (Nat.zero_le 2)).continuous.comp ((hmap1.prodMk hmap2).prodMk ht_c)
    have hf2_c : Continuous (fun q : ℝ × (E × F) ↦ f₂ (ret q.2).1 (ret q.2).2 (ω * q.1)) :=
      hf₂.continuous.comp ((hmap1.prodMk hmap2).prodMk ht_c)
    have hg1_c : Continuous (fun q : ℝ × (E × F) ↦ g₁ (ret q.2).1 (ret q.2).2 (ω * q.1)) :=
      (hg₁.of_le (Nat.zero_le 2)).continuous.comp ((hmap1.prodMk hmap2).prodMk ht_c)
    have hg2_c : Continuous (fun q : ℝ × (E × F) ↦ g₂ (ret q.2).1 (ret q.2).2 (ω * q.1)) :=
      hg₂.continuous.comp ((hmap1.prodMk hmap2).prodMk ht_c)
    have h3_c : ContinuousOn (fun q : ℝ × (E × F) ↦
        (f₃ (ret q.2).1 (ret q.2).2 q.1 ω, g₃ (ret q.2).1 (ret q.2).2 q.1 ω))
        (Icc t_min t_max ×ˢ univ) := by
      let g3_map : ℝ × (E × F) → ((E × F) × ℝ) × ℝ :=
        fun q ↦ ((ret q.2, q.1), ω)
      have hg3_map : Continuous g3_map :=
        ((hmap1.prodMk hmap2).prodMk continuous_fst).prodMk continuous_const
      exact ContinuousOn.comp h3_cont hg3_map.continuousOn
        (fun _ _ ↦ ⟨mem_univ _, mem_Ici.mpr hω_ge⟩)
    have hx_c : ContinuousOn (fun q : ℝ × (E × F) ↦ (uncurry Φ q).1)
        (Icc t_min t_max ×ˢ univ) := by
      simp only [uncurry, Φ, singPertTotalX_apply]
      exact ((continuous_const.smul hf1_c).add hf2_c).continuousOn.add
        (continuousOn_const.smul (continuous_fst.comp_continuousOn h3_c))
    have hy_c : ContinuousOn (fun q : ℝ × (E × F) ↦ (uncurry Φ q).2)
        (Icc t_min t_max ×ˢ univ) := by
      simp only [uncurry, Φ, singPertTotalY_apply]
      have hφ0_c : Continuous (fun q : ℝ × (E × F) ↦ A ((ret q.2).2 - φ₀ (ret q.2).1)) :=
        A.continuous.comp (hmap2.sub ((hφ₀.continuous).comp hmap1))
      exact (((continuous_const.smul hφ0_c).add
        (continuous_const.smul hg1_c)).add hg2_c).continuousOn.add
        (continuousOn_const.smul (continuous_snd.comp_continuousOn h3_c))
    exact hx_c.prodMk hy_c
  have hΦ_lip : ∀ t ∈ Icc t_min t_max, ∀ p₁ p₂ : E × F,
      ‖Φ t p₁ - Φ t p₂‖ ≤ (2 * L_big) * ‖p₁ - p₂‖ :=
    fun t ht p₁ p₂ ↦ (hL_tot t ht (ret p₁) (hret_mem p₁) (ret p₂) (hret_mem p₂)).trans
      ((mul_le_mul_of_nonneg_left ((lipschitzWith_radialRetract (by positivity)).norm_sub_le p₁ p₂)
        hL_big.le).trans_eq (by push_cast; ring))
  let γ : ℝ → E × F := ODE.nonautFlow Φ t_min t_max t_s (x_s, y_s)
  have hγ_stay : ∀ t ∈ Icc t_s t_e,
      ‖γ t - (x_s, y_s)‖ ≤ B_big * (t - t_s) ∧ ‖γ t‖ ≤ R_orig + 1 := by
    intro t ht
    have h1 : ‖γ t - (x_s, y_s)‖ ≤ B_big * (t - t_s) := by
      dsimp only [γ]
      rw [nonautFlow_eq_integral ht_s_mem hΦ_cont hΦ_lip (x_s, y_s)
        ⟨ht_s_mem.1.trans ht.1, ht.2.trans ht_e_mem.2⟩, add_sub_cancel_left]
      have hle := intervalIntegral.norm_integral_le_of_norm_le ht.1
        (Eventually.of_forall fun r _ ↦ hB_tot r (ret (γ r)) (hret_mem (γ r)))
        (intervalIntegrable_const (μ := MeasureTheory.volume))
      rwa [intervalIntegral.integral_const, smul_eq_mul, mul_comm] at hle
    have h2 : ‖γ t‖ ≤ R_orig + 1 := by
      have hbt : B_big * (t - t_s) ≤ 1 := by
        calc B_big * (t - t_s) ≤ B_big * δ_t :=
              mul_le_mul_of_nonneg_left (by linarith [ht.2]) hB_big.le
          _ ≤ B_big * (1 / (B_big + 1)) := mul_le_mul_of_nonneg_left (min_le_left _ _) hB_big.le
          _ ≤ 1 := by rw [mul_one_div, div_le_one (by linarith)]; linarith
      calc ‖γ t‖ = ‖(x_s, y_s) + (γ t - (x_s, y_s))‖ := by rw [add_sub_cancel]
        _ ≤ ‖(x_s, y_s)‖ + ‖γ t - (x_s, y_s)‖ := norm_add_le _ _
        _ ≤ R_orig + 1 := add_le_add hps_norm (h1.trans hbt)
    exact ⟨h1, h2⟩
  have hsol_orig : IsSingPertSolIn X f₁ f₂ f₃ g₁ g₂ g₃ φ₀ A ω (Icc t_s t_e) t_s x_s y_s
      (fun t ↦ (γ t).1) (fun t ↦ (γ t).2) := by
    have hinit : γ t_s = (x_s, y_s) := nonautFlow_init Φ ht_s_mem (x_s, y_s)
    have hderiv : ∀ t ∈ Icc t_s t_e,
        HasDerivWithinAt (fun r ↦ (γ r).1) (singPertTotalX f₁ f₂ f₃ ω t (γ t).1 (γ t).2)
          (Icc t_s t_e) t ∧
        HasDerivWithinAt (fun r ↦ (γ r).2) (singPertTotalY φ₀ A g₁ g₂ g₃ ω t (γ t).1 (γ t).2)
          (Icc t_s t_e) t := by
      intro t ht
      have hd := (hasDerivWithinAt_nonautFlow ht_s_mem hΦ_cont hΦ_lip (x_s, y_s)
        ⟨ht_s_mem.1.trans ht.1, ht.2.trans ht_e_mem.2⟩).mono
        (Icc_subset_Icc ht_s_mem.1 ht_e_mem.2)
      rw [show Φ t (γ t) = (singPertTotalX f₁ f₂ f₃ ω t (γ t).1 (γ t).2,
        singPertTotalY φ₀ A g₁ g₂ g₃ ω t (γ t).1 (γ t).2) by
        dsimp only [Φ, ret]; rw [radialRetract_eq_self (hγ_stay t ht).2]] at hd
      exact ⟨(ContinuousLinearMap.fst ℝ E F).hasFDerivAt.comp_hasDerivWithinAt t hd,
        (ContinuousLinearMap.snd ℝ E F).hasFDerivAt.comp_hasDerivWithinAt t hd⟩
    refine ⟨congrArg Prod.fst hinit, congrArg Prod.snd hinit, fun t ht ↦ ⟨?_, hderiv t ht⟩⟩
    by_cases hlt : t_s < t_e
    · exact hX_inv ω hω_pos t_s t_e hlt (fun r ↦ (γ r).1) (fun r ↦ (γ r).2)
        (by rw [congrArg Prod.fst hinit]; exact hx_s.1) hderiv t ht
    · have hteq : t_s = t_e := le_antisymm ht_se (not_lt.mp hlt)
      have htt : t = t_s := le_antisymm (hteq ▸ ht.2) ht.1
      change (γ t).1 ∈ X; rw [htt, congrArg Prod.fst hinit]; exact hx_s.1
  have himg_se : (fun t ↦ ω * (t - t_s)) '' Icc t_s t_e = Icc 0 (τ_e - τ_s) := by
    have heq : t_e = t_s + (ε ^ 2) * (τ_e - τ_s) := by dsimp [t_e, t_s]; ring
    rw [heq]; exact image_affine_Icc hε_pos
  have hθ_rel : ω * t_s = θ_s := by
    dsimp [θ_s, t_s, ω]; rw [mul_add, ← mul_assoc, inv_mul_cancel₀ hε2, one_mul, add_comm]
  have hy_s_eq : nearIdZ φ₀ A T f₁ f₂ g₁ g₂ ε x_s y_s (ω * t_s) = z_s := by
    rw [hθ_rel]; dsimp [y_s]; exact nearIdZ_nearIdY _ _ _ _ _ _ _ _ _ _ _
  have hshift0 := (hreg.isSingPertSolIn_iff_isShiftedSingPertSolIn hε_pos).mp hsol_orig
  rw [himg_se, hy_s_eq] at hshift0
  let x_seg : ℝ → E := fun τ ↦ (γ (t₀ + (ε ^ 2) * τ)).1
  let z_seg : ℝ → F := fun τ ↦ nearIdZ φ₀ A T f₁ f₂ g₁ g₂ ε (x_seg τ)
    (γ (t₀ + (ε ^ 2) * τ)).2 (τ + ω * t₀)
  refine ⟨x_seg, z_seg, ⟨rfl, rfl, ?_⟩, ?_, ?_, fun τ hτ ↦ ?_⟩
  · intro τ hτ
    have hτ0 : τ - τ_s ∈ Icc (0 : ℝ) (τ_e - τ_s) := ⟨sub_nonneg.mpr hτ.1, sub_le_sub_right hτ.2 τ_s⟩
    have ht_eq_r : ∀ r : ℝ, t_s + (ε ^ 2) * (r - τ_s) = t₀ + (ε ^ 2) * r := fun r ↦ by
      dsimp [t_s]; ring
    have hθ_eq_r : ∀ r : ℝ, (r - τ_s) + ω * t_s = r + ω * t₀ := fun r ↦ by
      dsimp [t_s, ω]; rw [mul_add, ← mul_assoc, inv_mul_cancel₀ hε2, one_mul]; ring
    obtain ⟨hxX, hxd, hzd⟩ := hshift0.2.2 (τ - τ_s) hτ0
    have hsub_map : MapsTo (fun r : ℝ ↦ r - τ_s) (Icc τ_s τ_e) (Icc 0 (τ_e - τ_s)) :=
      fun r hr ↦ ⟨sub_nonneg.mpr hr.1, sub_le_sub_right hr.2 τ_s⟩
    have hsub_d : HasDerivWithinAt (fun r : ℝ ↦ r - τ_s) 1 (Icc τ_s τ_e) τ := by
      simpa using ((hasDerivAt_id' τ).sub_const τ_s).hasDerivWithinAt
    have hv3_eq : shiftedV3 φ₀ A T f₁ f₂ f₃ g₁ g₂ t_s ε (x_seg τ) (z_seg τ) (τ - τ_s) =
        shiftedV3 φ₀ A T f₁ f₂ f₃ g₁ g₂ t₀ ε (x_seg τ) (z_seg τ) τ := by
      simp only [shiftedV3_def, exactTauRHSX_def, ht_eq_r τ]
      have hθ' : τ - τ_s + (ε ^ 2)⁻¹ * t_s = τ + (ε ^ 2)⁻¹ * t₀ := hθ_eq_r τ
      rw [hθ']
    have hh3_eq : shiftedH3 φ₀ A T f₁ f₂ f₃ g₁ g₂ g₃ t_s ε (x_seg τ) (z_seg τ) (τ - τ_s) =
        shiftedH3 φ₀ A T f₁ f₂ f₃ g₁ g₂ g₃ t₀ ε (x_seg τ) (z_seg τ) τ := by
      simp only [shiftedH3_def, exactTauRHSZ_def, exactTauRHSX_def, ht_eq_r τ]
      have hθ' : τ - τ_s + (ε ^ 2)⁻¹ * t_s = τ + (ε ^ 2)⁻¹ * t₀ := hθ_eq_r τ
      rw [hθ']
    have hxd1 := (hxd.scomp τ hsub_d hsub_map).congr
      (fun r _ ↦ (by dsimp [x_seg]; rw [ht_eq_r r] : x_seg r = (γ (t_s + ε ^ 2 * (r - τ_s))).1))
      (by dsimp [x_seg]; rw [ht_eq_r τ])
    have hzd1 := (hzd.scomp τ hsub_d hsub_map).congr
      (fun r _ ↦ (by dsimp [z_seg, x_seg]; rw [ht_eq_r r, hθ_eq_r r] :
        z_seg r = nearIdZ φ₀ A T f₁ f₂ g₁ g₂ ε (γ (t_s + ε ^ 2 * (r - τ_s))).1
          (γ (t_s + ε ^ 2 * (r - τ_s))).2 (r - τ_s + (ε ^ 2)⁻¹ * t_s)))
      (by dsimp [z_seg, x_seg]; rw [ht_eq_r τ, hθ_eq_r τ])
    dsimp only at hxd1 hzd1
    rw [one_smul, hθ_eq_r τ, ht_eq_r τ, hv3_eq] at hxd1
    rw [one_smul, hθ_eq_r τ, ht_eq_r τ, hh3_eq] at hzd1
    exact ⟨by simpa only [x_seg, ht_eq_r τ] using hxX,
      by simpa only [ω, τ_e] using hxd1, by simpa only [ω, τ_e] using hzd1⟩
  · dsimp [x_seg]; change (γ t_s).1 = x_s; exact congrArg Prod.fst (nonautFlow_init Φ ht_s_mem _)
  · dsimp [z_seg, x_seg]
    have hγ0 : γ t_s = (x_s, y_s) := nonautFlow_init Φ ht_s_mem (x_s, y_s)
    change nearIdZ φ₀ A T f₁ f₂ g₁ g₂ ε (γ t_s).1 (γ t_s).2 θ_s = z_s
    rw [hγ0]; dsimp [y_s]; exact nearIdZ_nearIdY _ _ _ _ _ _ _ _ _ _ _
  · have ht_mem : t₀ + (ε ^ 2) * τ ∈ Icc t_s t_e :=
      ⟨add_le_add_right (mul_le_mul_of_nonneg_left hτ.1 (sq_nonneg ε)) t₀,
       add_le_add_right (mul_le_mul_of_nonneg_left hτ.2 (sq_nonneg ε)) t₀⟩
    have hdiff_p := (hγ_stay (t₀ + (ε ^ 2) * τ) ht_mem).1
    have hdiff_t : t₀ + (ε ^ 2) * τ - t_s ≤ δ_t :=
      (sub_le_sub_right ht_mem.2 t_s).trans hte_sub_ts
    have hx_diff : ‖x_seg τ - x_s‖ ≤ B_big * δ_t :=
      (norm_fst_le (γ (t₀ + (ε ^ 2) * τ) - (x_s, y_s))).trans
        (hdiff_p.trans (mul_le_mul_of_nonneg_left hdiff_t hB_big.le))
    have hy_diff : ‖(γ (t₀ + (ε ^ 2) * τ)).2 - y_s‖ ≤ B_big * δ_t :=
      (norm_snd_le (γ (t₀ + (ε ^ 2) * τ) - (x_s, y_s))).trans
        (hdiff_p.trans (mul_le_mul_of_nonneg_left hdiff_t hB_big.le))
    refine ⟨hx_diff.trans ?_, ?_⟩
    · calc B_big * δ_t ≤ B_big * (r_x / (B_big + 1)) :=
            mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_left _ _)) hB_big.le
        _ ≤ r_x := by rw [mul_div_assoc', div_le_iff₀ (by linarith)]; nlinarith
    · have hp1_big : (γ (t₀ + (ε ^ 2) * τ)).1 ∈ Prod.fst '' K_big :=
        ⟨γ (t₀ + (ε ^ 2) * τ), mem_closedBall.mpr (by rw [dist_zero_right]; exact
          (hγ_stay _ ht_mem).2), rfl⟩
      have hp2_big : x_s ∈ Prod.fst '' K_big :=
        ⟨(x_s, y_s), mem_closedBall.mpr (by rw [dist_zero_right]; linarith), rfl⟩
      have hz_eq_sub : z_seg τ - z_s = ((γ (t₀ + (ε ^ 2) * τ)).2 - y_s) -
          (φ₀ (x_seg τ) - φ₀ x_s) -
          ε • (reducedPhi1 φ₀ A T f₁ g₁ (x_seg τ) (τ + ω * t₀) -
            reducedPhi1 φ₀ A T f₁ g₁ x_s θ_s) -
          (ε ^ 2) • (reducedPhi2 φ₀ A T f₁ f₂ g₁ g₂ (x_seg τ) (τ + ω * t₀) -
            reducedPhi2 φ₀ A T f₁ f₂ g₁ g₂ x_s θ_s) := by
        dsimp [z_seg]; rw [← hy_s_eq, hθ_rel]
        simp only [nearIdZ_def, smul_sub]; abel
      have htri : ∀ a b c : F, ‖a - c‖ ≤ ‖a - b‖ + ‖b - c‖ := fun a b c ↦ by
        simpa using norm_add_le (a - b) (b - c)
      have hφ0_d : ‖φ₀ (x_seg τ) - φ₀ x_s‖ ≤ Lφ₀ * (B_big * δ_t) :=
        (hLφ₀ 0 (x_seg τ) hp1_big x_s hp2_big).trans
          (mul_le_mul_of_nonneg_left hx_diff hLφ₀0)
      have hφ1_d : ‖reducedPhi1 φ₀ A T f₁ g₁ (x_seg τ) (τ + ω * t₀) -
          reducedPhi1 φ₀ A T f₁ g₁ x_s θ_s‖ ≤ Lφ₁ * (B_big * δ_t) + B_dφ₁ * (ω * δ_t) := by
        have h1 := (hLφ₁ (τ + ω * t₀) (x_seg τ) hp1_big x_s hp2_big).trans
          (mul_le_mul_of_nonneg_left hx_diff hLφ₁0)
        have h2 : ‖reducedPhi1 φ₀ A T f₁ g₁ x_s (τ + ω * t₀) -
            reducedPhi1 φ₀ A T f₁ g₁ x_s θ_s‖ ≤ B_dφ₁ * (ω * δ_t) := by
          have hd := (convex_Icc θ_s (τ + ω * t₀)).norm_image_sub_le_of_norm_hasDerivWithin_le
            (fun r _ ↦ (hreg.hasDerivAt_reducedPhi1 x_s r).hasDerivWithinAt)
            (fun r _ ↦ by
              calc ‖A (reducedPhi1 φ₀ A T f₁ g₁ x_s r) + reducedB1 φ₀ f₁ g₁ x_s r‖
                  ≤ ‖A (reducedPhi1 φ₀ A T f₁ g₁ x_s r)‖ + ‖reducedB1 φ₀ f₁ g₁ x_s r‖ :=
                    norm_add_le _ _
                _ ≤ ‖A‖ * Bφ₁' + Bb₁ := add_le_add ((A.le_opNorm _).trans
                    (mul_le_mul_of_nonneg_left (hBφ₁' x_s hp2_big r) (norm_nonneg A)))
                    (hBb₁ x_s hp2_big r))
            ⟨le_rfl, by dsimp [θ_s]; linarith [hτ.1]⟩
            ⟨by dsimp [θ_s]; linarith [hτ.1], le_rfl⟩
          have hsub_θ : ‖τ + ω * t₀ - θ_s‖ ≤ ω * δ_t := by
            have h1' : τ - τ_s ≤ δ_τ := by linarith [hτ.2, min_le_left (τ_s + δ_τ) τ_max]
            rw [Real.norm_of_nonneg (by dsimp [θ_s]; linarith [hτ.1])]
            linarith
          exact hd.trans (mul_le_mul_of_nonneg_left hsub_θ (by positivity))
        exact (htri _ _ _).trans (add_le_add h1 h2)
      have hφ2_d : ‖reducedPhi2 φ₀ A T f₁ f₂ g₁ g₂ (x_seg τ) (τ + ω * t₀) -
          reducedPhi2 φ₀ A T f₁ f₂ g₁ g₂ x_s θ_s‖ ≤ Lφ₂ * (B_big * δ_t) + B_dφ₂ * (ω * δ_t) := by
        have h1 := (hLφ₂ (τ + ω * t₀) (x_seg τ) hp1_big x_s hp2_big).trans
          (mul_le_mul_of_nonneg_left hx_diff hLφ₂0)
        have h2 : ‖reducedPhi2 φ₀ A T f₁ f₂ g₁ g₂ x_s (τ + ω * t₀) -
            reducedPhi2 φ₀ A T f₁ f₂ g₁ g₂ x_s θ_s‖ ≤ B_dφ₂ * (ω * δ_t) := by
          have hd := (convex_Icc θ_s (τ + ω * t₀)).norm_image_sub_le_of_norm_hasDerivWithin_le
            (fun r _ ↦ (hreg.hasDerivAt_reducedPhi2 x_s r).hasDerivWithinAt)
            (fun r _ ↦ by
              calc ‖A (reducedPhi2 φ₀ A T f₁ f₂ g₁ g₂ x_s r) +
                    reducedB2 φ₀ A T f₁ f₂ g₁ g₂ x_s r‖
                  ≤ ‖A (reducedPhi2 φ₀ A T f₁ f₂ g₁ g₂ x_s r)‖ +
                    ‖reducedB2 φ₀ A T f₁ f₂ g₁ g₂ x_s r‖ := norm_add_le _ _
                _ ≤ ‖A‖ * Bφ₂' + Bb₂ := add_le_add ((A.le_opNorm _).trans
                    (mul_le_mul_of_nonneg_left (hBφ₂' x_s hp2_big r) (norm_nonneg A)))
                    (hBb₂ x_s hp2_big r))
            ⟨le_rfl, by dsimp [θ_s]; linarith [hτ.1]⟩
            ⟨by dsimp [θ_s]; linarith [hτ.1], le_rfl⟩
          have hsub_θ : ‖τ + ω * t₀ - θ_s‖ ≤ ω * δ_t := by
            have h1' : τ - τ_s ≤ δ_τ := by linarith [hτ.2, min_le_left (τ_s + δ_τ) τ_max]
            rw [Real.norm_of_nonneg (by dsimp [θ_s]; linarith [hτ.1])]
            linarith
          exact hd.trans (mul_le_mul_of_nonneg_left hsub_θ (by positivity))
        exact (htri _ _ _).trans (add_le_add h1 h2)
      rw [hz_eq_sub, show ((γ (t₀ + (ε ^ 2) * τ)).2 - y_s) - (φ₀ (x_seg τ) - φ₀ x_s) -
        ε • (reducedPhi1 φ₀ A T f₁ g₁ (x_seg τ) (τ + ω * t₀) -
          reducedPhi1 φ₀ A T f₁ g₁ x_s θ_s) -
        (ε ^ 2) • (reducedPhi2 φ₀ A T f₁ f₂ g₁ g₂ (x_seg τ) (τ + ω * t₀) -
          reducedPhi2 φ₀ A T f₁ f₂ g₁ g₂ x_s θ_s) =
        ((γ (t₀ + (ε ^ 2) * τ)).2 - y_s) + -(φ₀ (x_seg τ) - φ₀ x_s) +
        -(ε • (reducedPhi1 φ₀ A T f₁ g₁ (x_seg τ) (τ + ω * t₀) -
          reducedPhi1 φ₀ A T f₁ g₁ x_s θ_s)) +
        -((ε ^ 2) • (reducedPhi2 φ₀ A T f₁ f₂ g₁ g₂ (x_seg τ) (τ + ω * t₀) -
          reducedPhi2 φ₀ A T f₁ f₂ g₁ g₂ x_s θ_s)) by abel]
      have h4 := norm_add4_le ((γ (t₀ + (ε ^ 2) * τ)).2 - y_s) (-(φ₀ (x_seg τ) - φ₀ x_s))
        (-(ε • (reducedPhi1 φ₀ A T f₁ g₁ (x_seg τ) (τ + ω * t₀) -
          reducedPhi1 φ₀ A T f₁ g₁ x_s θ_s)))
        (-((ε ^ 2) • (reducedPhi2 φ₀ A T f₁ f₂ g₁ g₂ (x_seg τ) (τ + ω * t₀) -
          reducedPhi2 φ₀ A T f₁ f₂ g₁ g₂ x_s θ_s)))
      simp only [norm_neg, norm_smul, Real.norm_of_nonneg hε_pos.le,
        Real.norm_of_nonneg (sq_nonneg ε)] at h4
      have htot : ‖((γ (t₀ + (ε ^ 2) * τ)).2 - y_s) + -(φ₀ (x_seg τ) - φ₀ x_s) +
          -(ε • (reducedPhi1 φ₀ A T f₁ g₁ (x_seg τ) (τ + ω * t₀) -
            reducedPhi1 φ₀ A T f₁ g₁ x_s θ_s)) +
          -((ε ^ 2) • (reducedPhi2 φ₀ A T f₁ f₂ g₁ g₂ (x_seg τ) (τ + ω * t₀) -
            reducedPhi2 φ₀ A T f₁ f₂ g₁ g₂ x_s θ_s))‖ ≤ C_z_step * δ_t := by
        refine h4.trans ?_
        have ha : ε * ‖reducedPhi1 φ₀ A T f₁ g₁ (x_seg τ) (τ + ω * t₀) -
            reducedPhi1 φ₀ A T f₁ g₁ x_s θ_s‖ ≤ ε * (Lφ₁ * (B_big * δ_t) + B_dφ₁ * (ω * δ_t)) :=
          mul_le_mul_of_nonneg_left hφ1_d hε_pos.le
        have hb : (ε ^ 2) * ‖reducedPhi2 φ₀ A T f₁ f₂ g₁ g₂ (x_seg τ) (τ + ω * t₀) -
            reducedPhi2 φ₀ A T f₁ f₂ g₁ g₂ x_s θ_s‖ ≤
            (ε ^ 2) * (Lφ₂ * (B_big * δ_t) + B_dφ₂ * (ω * δ_t)) :=
          mul_le_mul_of_nonneg_left hφ2_d (sq_nonneg ε)
        calc _ ≤ B_big * δ_t + Lφ₀ * (B_big * δ_t) +
              ε * (Lφ₁ * (B_big * δ_t) + B_dφ₁ * (ω * δ_t)) +
              (ε ^ 2) * (Lφ₂ * (B_big * δ_t) + B_dφ₂ * (ω * δ_t)) := by linarith
          _ ≤ C_z_step * δ_t := by
              rw [show C_z_step * δ_t = B_big * δ_t + Lφ₀ * (B_big * δ_t) +
                ε * (Lφ₁ * (B_big * δ_t) + B_dφ₁ * (ω * δ_t)) +
                (ε ^ 2) * (Lφ₂ * (B_big * δ_t) + B_dφ₂ * (ω * δ_t)) + δ_t by
                dsimp [C_z_step]; ring]
              linarith [hδt_pos]
      exact htot.trans ((mul_le_mul_of_nonneg_left
        ((min_le_right _ _).trans (min_le_right _ _)) hCz_pos.le).trans_eq
        (mul_div_cancel₀ _ hCz_pos.ne'))

/-- Existence of a shifted fast-time trajectory on `[0, τ_max]` inside `X ∩ M_x × M_z` from an
a priori step invariant `P`. -/
theorem exists_isShiftedSingPertSolIn_Icc_of_stepInvariant {E F : Type u}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {f₁ f₂ : E → F → ℝ → E} {f₃ : E → F → ℝ → ℝ → E}
    {g₁ g₂ : E → F → ℝ → F} {g₃ : E → F → ℝ → ℝ → F}
    {φ₀ : E → F} {A : F →L[ℝ] F} {T : ℝ}
    (hreg : IsRegularSingPert f₁ f₂ f₃ g₁ g₂ g₃ φ₀ A T)
    {ω₀ : ℝ} (hω₀ : 0 < ω₀)
    (h3_cont : ContinuousOn
      (fun q : ((E × F) × ℝ) × ℝ ↦ (f₃ q.1.1.1 q.1.1.2 q.1.2 q.2, g₃ q.1.1.1 q.1.1.2 q.1.2 q.2))
      (univ ×ˢ Ici ω₀))
    (h3_lip : ∀ ω ≥ ω₀, ∀ K : Set (E × F), IsCompact K → ∀ a b : ℝ, ∃ L,
      ∀ t ∈ Icc a b, ∀ p₁ ∈ K, ∀ p₂ ∈ K,
        ‖f₃ p₁.1 p₁.2 t ω - f₃ p₂.1 p₂.2 t ω‖ ≤ L * ‖p₁ - p₂‖ ∧
        ‖g₃ p₁.1 p₁.2 t ω - g₃ p₂.1 p₂.2 t ω‖ ≤ L * ‖p₁ - p₂‖)
    (h3_bdd : ∀ K : Set (E × F), IsCompact K → ∃ B,
      ∀ ω ≥ ω₀, ∀ t : ℝ, ∀ p ∈ K, ‖f₃ p.1 p.2 t ω‖ ≤ B ∧ ‖g₃ p.1 p.2 t ω‖ ≤ B)
    {X : Set E}
    (hX_inv : ∀ ω > (0 : ℝ), ∀ a b : ℝ, a < b → ∀ x : ℝ → E, ∀ y : ℝ → F, x a ∈ X →
      (∀ t ∈ Icc a b,
        HasDerivWithinAt x (singPertTotalX f₁ f₂ f₃ ω t (x t) (y t)) (Icc a b) t ∧
        HasDerivWithinAt y (singPertTotalY φ₀ A g₁ g₂ g₃ ω t (x t) (y t)) (Icc a b) t) →
      ∀ t ∈ Icc a b, x t ∈ X)
    {M_x : Set E} (hMx : IsCompact M_x) {M_z : Set F} (hMz : IsCompact M_z)
    {r_x r_z : ℝ} (hrx : 0 < r_x) (hrz : 0 < r_z)
    {ε t₀ τ_max : ℝ} (hε : ε ∈ Ioc (0 : ℝ) (min 1 (Real.sqrt ω₀)⁻¹)) (hτ_max : 0 ≤ τ_max)
    {x₀ : E} {z₀ : F} (hx₀X : x₀ ∈ X)
    (P : ℝ → E → F → Prop) (hP0 : P 0 x₀ z₀)
    (hP_mem : ∀ τ x z, P τ x z →
      (∀ u : E, ‖u - x‖ ≤ r_x → u ∈ M_x) ∧ (∀ v : F, ‖v - z‖ ≤ r_z → v ∈ M_z))
    (hP_step : ∀ τ₁ ∈ Icc (0 : ℝ) τ_max, ∀ x z,
      IsShiftedSingPertSolIn X φ₀ A T f₁ f₂ f₃ g₁ g₂ g₃ t₀ ε (Icc 0 τ₁) x₀ z₀ x z →
      (∀ τ ∈ Icc (0 : ℝ) τ₁, x τ ∈ M_x ∧ z τ ∈ M_z) →
      ∀ τ ∈ Icc (0 : ℝ) τ₁, P τ (x τ) (z τ)) :
    ∃ x z, IsShiftedSingPertSolIn X φ₀ A T f₁ f₂ f₃ g₁ g₂ g₃ t₀ ε (Icc 0 τ_max) x₀ z₀ x z ∧
      ∀ τ ∈ Icc (0 : ℝ) τ_max, P τ (x τ) (z τ) := by
  obtain ⟨δ_τ, hδ_pos, hstep⟩ := exists_isShiftedSingPertSolIn_short_step hreg hω₀ h3_cont
    h3_lip h3_bdd hX_inv hMx hMz hrx hrz hε hτ_max
  let b : ℕ → ℝ := fun n ↦ min ((n : ℝ) * δ_τ) τ_max
  have hb_mem : ∀ n : ℕ, b n ∈ Icc (0 : ℝ) τ_max := fun n ↦
    ⟨le_min (mul_nonneg (Nat.cast_nonneg n) hδ_pos.le) hτ_max, min_le_right _ _⟩
  have hb_mono : ∀ n : ℕ, b n ≤ b (n + 1) := fun n ↦
    min_le_min_right τ_max (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ n) hδ_pos.le)
  have hex_n : ∀ n : ℕ, ∃ x z,
      IsShiftedSingPertSolIn X φ₀ A T f₁ f₂ f₃ g₁ g₂ g₃ t₀ ε (Icc 0 (b n)) x₀ z₀ x z ∧
      ∀ τ ∈ Icc (0 : ℝ) (b n), P τ (x τ) (z τ) := by
    intro n; induction n with
    | zero =>
      have hb0 : b 0 = 0 := by simp [b, hτ_max]
      rw [hb0]
      refine ⟨fun _ ↦ x₀, fun _ ↦ z₀, ⟨rfl, rfl, fun τ hτ ↦ ?_⟩, fun τ hτ ↦ ?_⟩
      · have hτ0 : τ = 0 := le_antisymm hτ.2 hτ.1
        subst hτ0
        exact ⟨hx₀X, hasDerivWithinAt_Icc_self _ _ 0, hasDerivWithinAt_Icc_self _ _ 0⟩
      · have hτ0 : τ = 0 := le_antisymm hτ.2 hτ.1
        rwa [hτ0]
    | succ n ih =>
      obtain ⟨x_n, z_n, hsol_n, hP_n⟩ := ih
      have hbn := hb_mem n
      have hbn_self : b n ∈ Icc (0 : ℝ) (b n) := ⟨hbn.1, le_rfl⟩
      have hx_bn_X : x_n (b n) ∈ X := (hsol_n.2.2 (b n) hbn_self).1
      obtain ⟨hMx_bn, hMz_bn⟩ := hP_mem (b n) (x_n (b n)) (z_n (b n)) (hP_n (b n) hbn_self)
      have hx_bn_Mx : x_n (b n) ∈ M_x := hMx_bn (x_n (b n)) (by simpa using hrx.le)
      have hz_bn_Mz : z_n (b n) ∈ M_z := hMz_bn (z_n (b n)) (by simpa using hrz.le)
      obtain ⟨x_seg, z_seg, hsol_seg, hx_seg_b, hz_seg_b, hdiff_seg⟩ :=
        hstep (b n) hbn (x_n (b n)) ⟨hx_bn_X, hx_bn_Mx⟩ (z_n (b n)) hz_bn_Mz
      have hbn1_eq : min (b n + δ_τ) τ_max = b (n + 1) := by
        dsimp [b]; push_cast
        have hle1 : min (min ((n : ℝ) * δ_τ) τ_max + δ_τ) τ_max ≤
            min (((n : ℝ) + 1) * δ_τ) τ_max := by
          refine le_min ?_ (min_le_right _ _)
          linarith [min_le_left ((n : ℝ) * δ_τ) τ_max,
            min_le_left (min ((n : ℝ) * δ_τ) τ_max + δ_τ) τ_max]
        have hle2 : min (((n : ℝ) + 1) * δ_τ) τ_max ≤
            min (min ((n : ℝ) * δ_τ) τ_max + δ_τ) τ_max := by
          refine le_min ?_ (min_le_right _ _)
          rcases le_total ((n : ℝ) * δ_τ) τ_max with h | h
          · rw [min_eq_left h]; linarith [min_le_left (((n : ℝ) + 1) * δ_τ) τ_max]
          · rw [min_eq_right h]; linarith [min_le_right (((n : ℝ) + 1) * δ_τ) τ_max, hδ_pos]
        exact le_antisymm hle1 hle2
      rw [hbn1_eq] at hsol_seg hdiff_seg
      let x_next := fun τ ↦ if τ ≤ b n then x_n τ else x_seg τ
      let z_next := fun τ ↦ if τ ≤ b n then z_n τ else z_seg τ
      have hsol_next := isShiftedSingPertSolIn_Icc_glue hbn.1 (hb_mono n)
        hx_seg_b hz_seg_b hsol_n hsol_seg
      have hmem_next : ∀ τ ∈ Icc (0 : ℝ) (b (n + 1)), x_next τ ∈ M_x ∧ z_next τ ∈ M_z := by
        intro τ hτ
        by_cases hle : τ ≤ b n
        · obtain ⟨h1, h2⟩ := hP_mem τ (x_n τ) (z_n τ) (hP_n τ ⟨hτ.1, hle⟩)
          refine ⟨?_, ?_⟩
          · dsimp [x_next]; simp only [hle, ↓reduceIte]
            exact h1 (x_n τ) (by simpa using hrx.le)
          · dsimp [z_next]; simp only [hle, ↓reduceIte]
            exact h2 (z_n τ) (by simpa using hrz.le)
        · have hgt : b n < τ := not_le.mp hle
          obtain ⟨hd1, hd2⟩ := hdiff_seg τ ⟨hgt.le, hτ.2⟩
          refine ⟨?_, ?_⟩
          · dsimp [x_next]; simp only [hle, ↓reduceIte]; exact hMx_bn (x_seg τ) hd1
          · dsimp [z_next]; simp only [hle, ↓reduceIte]; exact hMz_bn (z_seg τ) hd2
      exact ⟨x_next, z_next, hsol_next, hP_step (b (n + 1)) (hb_mem (n + 1)) x_next z_next
        hsol_next hmem_next⟩
  let N : ℕ := ⌊τ_max / δ_τ⌋₊ + 1
  have hbN : b N = τ_max := by
    refine min_eq_right ?_
    have hlt := Nat.lt_floor_add_one (τ_max / δ_τ)
    have hmul := mul_lt_mul_of_pos_right hlt hδ_pos
    rw [div_mul_cancel₀ _ hδ_pos.ne'] at hmul
    dsimp [N]; push_cast; linarith
  obtain ⟨x, z, hsol, hP⟩ := hex_n N
  rw [hbN] at hsol hP
  exact ⟨x, z, hsol, hP⟩

end CompactTubeWellPosedness

end Papers.arxiv_2203_16808
