module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tere M-Seara, Mercè Ollé, Óscar Rodríguez,
   Jaume Soler, "Generalised analytical results on $n$-ejection-collision orbits in the RTBP.
   Analysis of bifurcations", arXiv:2203.02950, https://arxiv.org/abs/2203.02950, DOI:
   https://doi.org/10.1007/s00332-022-09873-y. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_02950.SynodicOrbits

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import TauCeti.Analysis.Calculus.ContDiff.ClosedInterval

/-!
# Periodic Continuation, Gluing, and Levi-Civita Symmetry Transport

Provides the interval-gluing, global periodic continuation, Hill ODE shift-invariance,
Levi-Civita time-reversal lift transport, and ejection-direction extraction engines needed for
the Section 8 periodic Hill ejection-collision theorems (`main.tex:1844–1850`).

## Main declarations

- `continuous_periodic_of_Icc`, `periodic_shift_add`, `periodic_eval_shift_int`,
  `continuousOn_glue_two`: global periodic extension and two-piece continuous gluing.
- `hillLeviCivita_smul_sign`, `hillLeviCivita_glue_two`, `hillLeviCivita_periodic_of_sign_match`:
  $C^1$ gluing and periodic extension of regularized Hill Levi-Civita solutions across collisions.
- `isHillSolutionOn_shift_Ioo`, `isHill_nEC_Orbit_congr_eqOn`: synodic shift and `EqOn` transport.
- `tendsto_ejection_dir_angle`, `axis_angles_of_horizontal`, `axis_angles_of_vertical`,
  `hillLeviCivita_push_eq_sq`, `hillLeviCivita_time_rev_reflX_deriv`,
  `hillLeviCivita_time_rev_swap_deriv`: ejection-angle identification and Levi-Civita time-reversal
  derivative transport across $x$- and $y$-axis reflections.

## Source correspondence

From `main.tex` (`arXiv:2203.02950v1`):
- Levi-Civita symmetries `\eqref{simetria}`, `\eqref{eq:simetriesHill}` (`main.tex:200–204,
  331–337`) and periodic EC continuation discussion (`main.tex:1844–1850`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2203_02950

open Filter Set Topology
open scoped InnerProductSpace

noncomputable section

/-! ### 1. Periodic extension and two-piece gluing on closed intervals -/

private lemma hasDerivAt_periodic_of_Icc {P : ℝ} (hP : 0 < P)
    {f g : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hd : ∀ s ∈ Icc 0 P, HasDerivWithinAt f (g s) (Icc 0 P) s)
    (hfP : f P = f 0) (hgP : g P = g 0) (s : ℝ) :
    HasDerivAt (fun u ↦ f (u - (⌊u / P⌋ : ℝ) * P)) (g (s - (⌊s / P⌋ : ℝ) * P)) s := by
  let f_per : ℝ → EuclideanSpace ℝ (Fin 2) := fun u ↦ f (u - (⌊u / P⌋ : ℝ) * P)
  set k := ⌊s / P⌋
  have hdiv_ge : (k : ℝ) ≤ s / P := Int.floor_le (s / P)
  have hdiv_lt : s / P < (k : ℝ) + 1 := Int.lt_floor_add_one (s / P)
  have hge : 0 ≤ s - (k : ℝ) * P := by linarith [(le_div_iff₀ hP).mp hdiv_ge]
  have hlt : s - (k : ℝ) * P < P := by linarith [(div_lt_iff₀ hP).mp hdiv_lt]
  rcases eq_or_lt_of_le hge with h0 | hpos
  · have hs_eq : s = (k : ℝ) * P := by linarith
    have hd_right : HasDerivWithinAt f_per (g 0) (Ici s) s := by
      have h0_shift : HasDerivWithinAt (fun u ↦ f (u - s)) (g 0) (Ico s (s + P)) s := by
        have hsub : HasDerivWithinAt (fun u : ℝ ↦ u - s) 1 (Ico s (s + P)) s :=
          ((hasDerivAt_id s).sub_const s).hasDerivWithinAt
        have hd0 : HasDerivWithinAt f (g 0) (Icc 0 P) ((fun u : ℝ ↦ u - s) s) := by
          dsimp only; rw [sub_self]; exact hd 0 (left_mem_Icc.mpr hP.le)
        have hcomp := HasDerivWithinAt.scomp (h := fun u : ℝ ↦ u - s) s hd0 hsub
          (fun u (hu : u ∈ Ico s (s + P)) ↦ ⟨by linarith [hu.1], by linarith [hu.2]⟩)
        simpa [Function.comp_def, one_smul] using hcomp
      have hev : f_per =ᶠ[𝓝[Ico s (s + P)] s] (fun u ↦ f (u - s)) := by
        filter_upwards [self_mem_nhdsWithin] with u hu
        have hfloor : ⌊u / P⌋ = k := Int.floor_eq_iff.mpr ⟨(le_div_iff₀ hP).mpr
          (by linarith [hu.1, hs_eq]), (div_lt_iff₀ hP).mpr (by linarith [hu.2, hs_eq])⟩
        dsimp only [f_per]
        rw [hfloor, hs_eq]
      have hsub_eq := h0_shift.congr_of_eventuallyEq hev (by
        have hfl : ⌊s / P⌋ = k := rfl
        dsimp only [f_per]; rw [hfl, hs_eq, sub_self])
      have hnhds : 𝓝[Ico s (s + P)] s = 𝓝[Ici s] s :=
        nhdsWithin_Ico_eq_nhdsGE (lt_add_of_pos_right s hP)
      rwa [hasDerivWithinAt_iff_tendsto, hnhds, ← hasDerivWithinAt_iff_tendsto] at hsub_eq
    have hd_left : HasDerivWithinAt f_per (g 0) (Iic s) s := by
      have hP_shift : HasDerivWithinAt (fun u ↦ f (u - (s - P))) (g P) (Icc (s - P) s) s := by
        have hsub : HasDerivWithinAt (fun u : ℝ ↦ u - (s - P)) 1 (Icc (s - P) s) s :=
          ((hasDerivAt_id s).sub_const (s - P)).hasDerivWithinAt
        have hdP : HasDerivWithinAt f (g P) (Icc 0 P) ((fun u : ℝ ↦ u - (s - P)) s) := by
          dsimp only; rw [sub_sub_cancel]; exact hd P (right_mem_Icc.mpr hP.le)
        have hcomp := HasDerivWithinAt.scomp s hdP hsub
          (fun u (hu : u ∈ Icc (s - P) s) ↦ ⟨by linarith [hu.1], by linarith [hu.2]⟩)
        simpa [Function.comp_def, one_smul] using hcomp
      have hev : f_per =ᶠ[𝓝[Icc (s - P) s] s] (fun u ↦ f (u - (s - P))) := by
        filter_upwards [self_mem_nhdsWithin] with u hu
        rcases eq_or_lt_of_le hu.2 with rfl | hlt_u
        · have hfl : ⌊u / P⌋ = k := rfl
          dsimp only [f_per]; rw [hfl, hs_eq, sub_self, sub_sub_cancel, hfP]
        · have hfloor : ⌊u / P⌋ = k - 1 := Int.floor_eq_iff.mpr ⟨(le_div_iff₀ hP).mpr
            (by push_cast; linarith [hu.1, hs_eq]),
            (div_lt_iff₀ hP).mpr (by push_cast; linarith [hlt_u, hs_eq])⟩
          dsimp only [f_per]; rw [hfloor]; congr 1; push_cast; linarith [hs_eq]
      have hsub_eq := hP_shift.congr_of_eventuallyEq hev (by
        have hfl : ⌊s / P⌋ = k := rfl
        dsimp only [f_per]; rw [hfl, hs_eq, sub_self, sub_sub_cancel, hfP])
      have hsub_eq' : HasDerivWithinAt f_per (g 0) (Icc (s - P) s) s := hgP ▸ hsub_eq
      exact hsub_eq'.mono_of_mem_nhdsWithin (Icc_mem_nhdsLE (sub_lt_self s hP))
    have hunion := hd_left.union hd_right
    rw [Iic_union_Ici, hasDerivWithinAt_univ] at hunion
    simpa [← h0] using hunion
  · have hopen : HasDerivAt f (g (s - (k : ℝ) * P)) ((fun u : ℝ ↦ u - (k : ℝ) * P) s) :=
      (hd (s - (k : ℝ) * P) ⟨hge, hlt.le⟩).hasDerivAt (Icc_mem_nhds hpos hlt)
    have hsub : HasDerivAt (fun u : ℝ ↦ u - (k : ℝ) * P) 1 s := by
      simpa using (hasDerivAt_id s).sub_const ((k : ℝ) * P)
    have hcomp : HasDerivAt (fun u ↦ f (u - (k : ℝ) * P)) (g (s - (k : ℝ) * P)) s := by
      simpa [Function.comp_def, one_smul] using HasDerivAt.scomp s hopen hsub
    refine hcomp.congr_of_eventuallyEq ?_
    have hmem : Ioo ((k : ℝ) * P) (((k : ℝ) + 1) * P) ∈ 𝓝 s :=
      Ioo_mem_nhds (by linarith [hpos]) (by linarith [hlt])
    filter_upwards [hmem] with u hu
    have hfloor : ⌊u / P⌋ = k := Int.floor_eq_iff.mpr
      ⟨(le_div_iff₀ hP).mpr hu.1.le, (div_lt_iff₀ hP).mpr hu.2⟩
    rw [hfloor]

/-- A function continuous on `[0, P]` (`0 < P`) satisfying `f P = f 0` extends continuously and
`P`-periodically to `ℝ` via `t ↦ f (t - ⌊t / P⌋ * P)`. -/
theorem continuous_periodic_of_Icc {P : ℝ} (hP : 0 < P)
    {f : ℝ → EuclideanSpace ℝ (Fin 2)} (hf : ContinuousOn f (Icc 0 P)) (hfP : f P = f 0) :
    Continuous (fun t ↦ f (t - (⌊t / P⌋ : ℝ) * P)) := by
  rw [continuous_iff_continuousAt]
  intro t
  let f_per : ℝ → EuclideanSpace ℝ (Fin 2) := fun u ↦ f (u - (⌊u / P⌋ : ℝ) * P)
  set k := ⌊t / P⌋
  have hdiv_ge : (k : ℝ) ≤ t / P := Int.floor_le (t / P)
  have hdiv_lt : t / P < (k : ℝ) + 1 := Int.lt_floor_add_one (t / P)
  have hge : 0 ≤ t - (k : ℝ) * P := by linarith [(le_div_iff₀ hP).mp hdiv_ge]
  have hlt : t - (k : ℝ) * P < P := by linarith [(div_lt_iff₀ hP).mp hdiv_lt]
  rcases eq_or_lt_of_le hge with h0 | hpos
  · have ht_eq : t = (k : ℝ) * P := by linarith
    have hc_right : ContinuousWithinAt f_per (Ici t) t := by
      have hf0 : ContinuousWithinAt f (Icc 0 P) ((fun u : ℝ ↦ u - t) t) := by
        dsimp only; rw [sub_self]; exact hf.continuousWithinAt (left_mem_Icc.mpr hP.le)
      have hsub_c : ContinuousWithinAt (fun u : ℝ ↦ u - t) (Ico t (t + P)) t :=
        (continuous_id.sub continuous_const).continuousWithinAt
      have h0_shift : ContinuousWithinAt (fun u ↦ f (u - t)) (Ico t (t + P)) t :=
        ContinuousWithinAt.comp hf0 hsub_c
          (fun u (hu : u ∈ Ico t (t + P)) ↦ ⟨by linarith [hu.1], by linarith [hu.2]⟩)
      have hev : f_per =ᶠ[𝓝[Ico t (t + P)] t] (fun u ↦ f (u - t)) := by
        filter_upwards [self_mem_nhdsWithin] with u hu
        have hfloor : ⌊u / P⌋ = k := Int.floor_eq_iff.mpr ⟨(le_div_iff₀ hP).mpr
          (by linarith [hu.1, ht_eq]), (div_lt_iff₀ hP).mpr (by linarith [hu.2, ht_eq])⟩
        dsimp only [f_per]; rw [hfloor, ht_eq]
      have hsub_eq := h0_shift.congr_of_eventuallyEq hev (by
        have hfl : ⌊t / P⌋ = k := rfl
        dsimp only [f_per]; rw [hfl, ht_eq, sub_self])
      have hnhds : 𝓝[Ico t (t + P)] t = 𝓝[Ici t] t :=
        nhdsWithin_Ico_eq_nhdsGE (lt_add_of_pos_right t hP)
      rwa [ContinuousWithinAt, hnhds] at hsub_eq
    have hc_left : ContinuousWithinAt f_per (Iic t) t := by
      have hfP_at : ContinuousWithinAt f (Icc 0 P) ((fun u : ℝ ↦ u - (t - P)) t) := by
        dsimp only; rw [sub_sub_cancel]; exact hf.continuousWithinAt (right_mem_Icc.mpr hP.le)
      have hsub_c : ContinuousWithinAt (fun u : ℝ ↦ u - (t - P)) (Icc (t - P) t) t :=
        (continuous_id.sub continuous_const).continuousWithinAt
      have hP_shift : ContinuousWithinAt (fun u ↦ f (u - (t - P))) (Icc (t - P) t) t :=
        ContinuousWithinAt.comp hfP_at hsub_c
          (fun u (hu : u ∈ Icc (t - P) t) ↦ ⟨by linarith [hu.1], by linarith [hu.2]⟩)
      have hev : f_per =ᶠ[𝓝[Icc (t - P) t] t] (fun u ↦ f (u - (t - P))) := by
        filter_upwards [self_mem_nhdsWithin] with u hu
        rcases eq_or_lt_of_le hu.2 with rfl | hlt_u
        · have hfl : ⌊u / P⌋ = k := rfl
          dsimp only [f_per]; rw [hfl, ht_eq, sub_self, sub_sub_cancel, hfP]
        · have hfloor : ⌊u / P⌋ = k - 1 := Int.floor_eq_iff.mpr ⟨(le_div_iff₀ hP).mpr
            (by push_cast; linarith [hu.1, ht_eq]),
            (div_lt_iff₀ hP).mpr (by push_cast; linarith [hlt_u, ht_eq])⟩
          dsimp only [f_per]; rw [hfloor]; congr 1; push_cast; linarith [ht_eq]
      have hsub_eq := hP_shift.congr_of_eventuallyEq hev (by
        have hfl : ⌊t / P⌋ = k := rfl
        dsimp only [f_per]; rw [hfl, ht_eq, sub_self, sub_sub_cancel, hfP])
      exact hsub_eq.mono_of_mem_nhdsWithin (Icc_mem_nhdsLE (sub_lt_self t hP))
    have hc_univ := hc_left.union hc_right
    rwa [Iic_union_Ici, continuousWithinAt_univ] at hc_univ
  · have hopen : ContinuousAt f ((fun u : ℝ ↦ u - (k : ℝ) * P) t) :=
      hf.continuousAt (Icc_mem_nhds hpos hlt)
    have hsub_c : ContinuousAt (fun u : ℝ ↦ u - (k : ℝ) * P) t :=
      (continuous_id.sub continuous_const).continuousAt
    have hcomp : ContinuousAt (fun u ↦ f (u - (k : ℝ) * P)) t := ContinuousAt.comp hopen hsub_c
    refine hcomp.congr_of_eventuallyEq ?_
    have hmem : Ioo ((k : ℝ) * P) (((k : ℝ) + 1) * P) ∈ 𝓝 t :=
      Ioo_mem_nhds (by linarith [hpos]) (by linarith [hlt])
    filter_upwards [hmem] with u hu
    have hfloor : ⌊u / P⌋ = k := Int.floor_eq_iff.mpr
      ⟨(le_div_iff₀ hP).mpr hu.1.le, (div_lt_iff₀ hP).mpr hu.2⟩
    rw [hfloor]

/-- Shift periodicity identity for `t ↦ f (t - ⌊t / P⌋ * P)`. -/
theorem periodic_shift_add {P : ℝ} (hP : 0 < P) (f : ℝ → EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    f ((t + P) - (⌊(t + P) / P⌋ : ℝ) * P) = f (t - (⌊t / P⌋ : ℝ) * P) := by
  have hdiv : (t + P) / P = t / P + 1 := by rw [add_div, div_self hP.ne']
  rw [hdiv, Int.floor_add_one]
  congr 1; push_cast; ring

private lemma periodic_eval_of_Ico {P : ℝ} (hP : 0 < P) (f : ℝ → EuclideanSpace ℝ (Fin 2))
    {t : ℝ} (ht : t ∈ Ico 0 P) : f (t - (⌊t / P⌋ : ℝ) * P) = f t := by
  have hfl : ⌊t / P⌋ = 0 := Int.floor_eq_iff.mpr
    ⟨by push_cast; exact div_nonneg ht.1 hP.le,
     by push_cast; exact (div_lt_iff₀ hP).mpr (by linarith [ht.2])⟩
  rw [hfl]; simp

/-- Evaluation of the `P`-periodic extension on integer shifts of `[0, P)`. -/
theorem periodic_eval_shift_int {P : ℝ} (hP : 0 < P) (f : ℝ → EuclideanSpace ℝ (Fin 2))
    (k : ℤ) {t : ℝ} (ht : t ∈ Ico 0 P) :
    f ((t + (k : ℝ) * P) - (⌊(t + (k : ℝ) * P) / P⌋ : ℝ) * P) = f t := by
  have hdiv : (t + (k : ℝ) * P) / P = t / P + k := by
    rw [add_div, mul_div_cancel_right₀ _ hP.ne']
  have hfl : ⌊t / P⌋ = 0 := Int.floor_eq_iff.mpr
    ⟨by push_cast; exact div_nonneg ht.1 hP.le,
     by push_cast; exact (div_lt_iff₀ hP).mpr (by linarith [ht.2])⟩
  rw [hdiv, Int.floor_add_intCast, hfl, zero_add]
  congr 1; ring

/-- Concatenation of two continuous trajectories on `[0, T₁]` and `[0, T₂]` with `f₁ T₁ = f₂ 0` is
continuous on `[0, T₁ + T₂]`. -/
theorem continuousOn_glue_two {T₁ T₂ : ℝ} (hT₁ : 0 < T₁) (hT₂ : 0 < T₂)
    {f₁ f₂ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hc₁ : ContinuousOn f₁ (Icc 0 T₁)) (hc₂ : ContinuousOn f₂ (Icc 0 T₂))
    (hmatch : f₁ T₁ = f₂ 0) :
    ContinuousOn (fun t ↦ if t ≤ T₁ then f₁ t else f₂ (t - T₁)) (Icc 0 (T₁ + T₂)) := by
  let F : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ if t ≤ T₁ then f₁ t else f₂ (t - T₁)
  have hF₁ : ContinuousOn F (Icc 0 T₁) :=
    hc₁.congr fun t ht ↦ by dsimp only [F]; rw [ite_eq_left ht.2]
  have hF₂ : ContinuousOn F (Icc T₁ (T₁ + T₂)) := by
    have hc₂s : ContinuousOn (fun t ↦ f₂ (t - T₁)) (Icc T₁ (T₁ + T₂)) :=
      hc₂.comp (continuous_id.sub continuous_const).continuousOn
        (fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩)
    refine hc₂s.congr fun t ht ↦ ?_
    dsimp only [F]
    rcases eq_or_lt_of_le ht.1 with rfl | hgt
    · rw [ite_eq_left le_rfl, sub_self, hmatch]
    · rw [ite_eq_right (not_le.mpr hgt)]
  rw [← Icc_union_Icc_eq_Icc hT₁.le (by linarith [hT₂])]
  exact hF₁.union_of_isClosed hF₂ isClosed_Icc isClosed_Icc

private lemma glue_two_Icc_hasDerivWithinAt {S₁ S₂ : ℝ} (hS₁ : 0 < S₁) (hS₂ : 0 < S₂)
    {f₁ f₂ g₁ g₂ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hd₁ : ∀ s ∈ Icc 0 S₁, HasDerivWithinAt f₁ (g₁ s) (Icc 0 S₁) s)
    (hd₂ : ∀ s ∈ Icc 0 S₂, HasDerivWithinAt f₂ (g₂ s) (Icc 0 S₂) s)
    (hf_match : f₁ S₁ = f₂ 0) (hg_match : g₁ S₁ = g₂ 0) (s : ℝ) (hs : s ∈ Icc 0 (S₁ + S₂)) :
    HasDerivWithinAt (fun u ↦ if u ≤ S₁ then f₁ u else f₂ (u - S₁))
      (if s ≤ S₁ then g₁ s else g₂ (s - S₁)) (Icc 0 (S₁ + S₂)) s := by
  let f : ℝ → EuclideanSpace ℝ (Fin 2) := fun u ↦ if u ≤ S₁ then f₁ u else f₂ (u - S₁)
  rcases lt_trichotomy s S₁ with hlt | rfl | hgt
  · have hleft : HasDerivWithinAt f₁ (g₁ s) (Ico 0 S₁) s :=
      (hd₁ s ⟨hs.1, hlt.le⟩).mono Ico_subset_Icc_self
    have hev : f =ᶠ[𝓝[Ico 0 S₁] s] f₁ := by
      filter_upwards [self_mem_nhdsWithin] with u hu
      dsimp only [f]; rw [ite_eq_left hu.2.le]
    have hd_sub := hleft.congr_of_eventuallyEq hev (by dsimp only [f]; rw [ite_eq_left hlt.le])
    have hmem : Ico 0 S₁ ∈ 𝓝[Icc 0 (S₁ + S₂)] s := by
      have heq : Ico 0 S₁ = Icc 0 (S₁ + S₂) ∩ Iio S₁ := by
        ext u; exact ⟨fun hu ↦ ⟨⟨hu.1, hu.2.le.trans (by linarith)⟩, hu.2⟩,
          fun hu ↦ ⟨hu.1.1, hu.2⟩⟩
      rw [heq]; exact inter_mem_nhdsWithin _ (Iio_mem_nhds hlt)
    simpa [ite_eq_left hlt.le] using hd_sub.mono_of_mem_nhdsWithin hmem
  · have hleft : HasDerivWithinAt f (g₁ s) (Icc 0 s) s := by
      have hev : f =ᶠ[𝓝[Icc 0 s] s] f₁ := by
        filter_upwards [self_mem_nhdsWithin] with u hu
        dsimp only [f]; rw [ite_eq_left hu.2]
      exact (hd₁ s (right_mem_Icc.mpr hS₁.le)).congr_of_eventuallyEq hev
        (by dsimp only [f]; rw [ite_eq_left le_rfl])
    have hright : HasDerivWithinAt f (g₁ s) (Icc s (s + S₂)) s := by
      have hsub : HasDerivWithinAt (fun u : ℝ ↦ u - s) 1 (Icc s (s + S₂)) s :=
        ((hasDerivAt_id s).sub_const s).hasDerivWithinAt
      have hd0 : HasDerivWithinAt f₂ (g₂ 0) (Icc 0 S₂) ((fun u : ℝ ↦ u - s) s) := by
        dsimp only; rw [sub_self]; exact hd₂ 0 (left_mem_Icc.mpr hS₂.le)
      have hcomp := HasDerivWithinAt.scomp (h := fun u : ℝ ↦ u - s) s hd0 hsub
        (fun u (hu : u ∈ Icc s (s + S₂)) ↦ ⟨by linarith [hu.1], by linarith [hu.2]⟩)
      simp only [Function.comp_def, one_smul] at hcomp
      have hev : f =ᶠ[𝓝[Icc s (s + S₂)] s] (fun u ↦ f₂ (u - s)) := by
        filter_upwards [self_mem_nhdsWithin] with u hu
        dsimp only [f]
        rcases eq_or_lt_of_le hu.1 with rfl | hgt_u
        · rw [ite_eq_left le_rfl, sub_self, hf_match]
        · rw [ite_eq_right (not_le.mpr hgt_u)]
      have hc := hcomp.congr_of_eventuallyEq hev
        (by dsimp only [f]; rw [ite_eq_left le_rfl, sub_self, hf_match])
      exact hg_match ▸ hc
    have hunion := hleft.union hright
    have heq_set : Icc 0 s ∪ Icc s (s + S₂) = Icc 0 (s + S₂) :=
      Icc_union_Icc_eq_Icc hs.1 (by linarith)
    rw [heq_set] at hunion
    simpa [ite_eq_left le_rfl] using hunion
  · have hsub : HasDerivWithinAt (fun u : ℝ ↦ u - S₁) 1 (Ioc S₁ (S₁ + S₂)) s :=
      ((hasDerivAt_id s).sub_const S₁).hasDerivWithinAt
    have hd_val : HasDerivWithinAt f₂ (g₂ (s - S₁)) (Icc 0 S₂) ((fun u : ℝ ↦ u - S₁) s) :=
      hd₂ (s - S₁) ⟨by linarith, by linarith [hs.2]⟩
    have hcomp := HasDerivWithinAt.scomp s hd_val hsub
      (fun u (hu : u ∈ Ioc S₁ (S₁ + S₂)) ↦ ⟨by linarith [hu.1], by linarith [hu.2]⟩)
    simp only [Function.comp_def, one_smul] at hcomp
    have hev : f =ᶠ[𝓝[Ioc S₁ (S₁ + S₂)] s] (fun u ↦ f₂ (u - S₁)) := by
      filter_upwards [self_mem_nhdsWithin] with u hu
      dsimp only [f]; rw [ite_eq_right (not_le.mpr hu.1)]
    have hc := hcomp.congr_of_eventuallyEq hev
      (by dsimp only [f]; rw [ite_eq_right (not_le.mpr hgt)])
    have hmem : Ioc S₁ (S₁ + S₂) ∈ 𝓝[Icc 0 (S₁ + S₂)] s := by
      have heq : Ioc S₁ (S₁ + S₂) = Icc 0 (S₁ + S₂) ∩ Ioi S₁ := by
        ext u; exact ⟨fun hu ↦ ⟨⟨hS₁.le.trans hu.1.le, hu.2⟩, hu.1⟩,
          fun hu ↦ ⟨hu.2, hu.1.2⟩⟩
      rw [heq]; exact inter_mem_nhdsWithin _ (Ioi_mem_nhds hgt)
    simpa [ite_eq_right (not_le.mpr hgt)] using hc.mono_of_mem_nhdsWithin hmem

/-- Sign deck symmetry `w ↦ τ • w` (`τ = ±1`) preserves the regularized Hill Levi-Civita ODE and
energy relation on `[0, S]`. -/
theorem hillLeviCivita_smul_sign {K S τ : ℝ} (hτ : τ = 1 ∨ τ = -1)
    {w w' : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hd : ∀ s ∈ Icc 0 S, HasDerivWithinAt w (w' s) (Icc 0 S) s)
    (hd' : ∀ s ∈ Icc 0 S, HasDerivWithinAt w'
      (Dynamics.hillLeviCivitaForce K (w s) - (8 * ‖w s‖ ^ 2) • Dynamics.planarJ (w' s))
      (Icc 0 S) s)
    (hen : ∀ s ∈ Icc 0 S, ‖w' s‖ ^ 2 = 8 * Dynamics.hillLeviCivitaEnergy K (w s)) :
    (∀ s ∈ Icc 0 S, HasDerivWithinAt (fun u ↦ τ • w u) (τ • w' s) (Icc 0 S) s) ∧
      (∀ s ∈ Icc 0 S, HasDerivWithinAt (fun u ↦ τ • w' u)
        (Dynamics.hillLeviCivitaForce K (τ • w s) -
          (8 * ‖τ • w s‖ ^ 2) • Dynamics.planarJ (τ • w' s)) (Icc 0 S) s) ∧
      (∀ s ∈ Icc 0 S, ‖τ • w' s‖ ^ 2 = 8 * Dynamics.hillLeviCivitaEnergy K (τ • w s)) := by
  rcases hτ with rfl | rfl
  · refine ⟨fun s hs ↦ by simpa [one_smul] using hd s hs,
      fun s hs ↦ by simpa [one_smul] using hd' s hs,
      fun s hs ↦ by simpa [one_smul] using hen s hs⟩
  · refine ⟨fun s hs ↦ (hd s hs).const_smul (-1 : ℝ), fun s hs ↦ ?_,
      fun s hs ↦ by simpa [neg_one_smul, Dynamics.hillLeviCivitaEnergy_neg] using hen s hs⟩
    refine ((hd' s hs).const_smul (-1 : ℝ)).congr_deriv ?_
    simp only [neg_one_smul, Dynamics.hillLeviCivitaForce_neg, norm_neg,
      Dynamics.planarJ_neg, smul_neg, sub_eq_neg_add]
    abel

/-- Two $C^1$ Hill Levi-Civita solutions on `[0, S₁]` and `[0, S₂]` with matching endpoint state
`(w₁ S₁, w₁' S₁) = (w₂ 0, w₂' 0)` concatenate into a $C^1$ Hill Levi-Civita solution on
`[0, S₁ + S₂]`. -/
theorem hillLeviCivita_glue_two {K S₁ S₂ : ℝ} (hS₁ : 0 < S₁) (hS₂ : 0 < S₂)
    {w₁ w₁' w₂ w₂' : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hd₁ : ∀ s ∈ Icc 0 S₁, HasDerivWithinAt w₁ (w₁' s) (Icc 0 S₁) s)
    (hd₁' : ∀ s ∈ Icc 0 S₁, HasDerivWithinAt w₁'
      (Dynamics.hillLeviCivitaForce K (w₁ s) - (8 * ‖w₁ s‖ ^ 2) • Dynamics.planarJ (w₁' s))
      (Icc 0 S₁) s)
    (hen₁ : ∀ s ∈ Icc 0 S₁, ‖w₁' s‖ ^ 2 = 8 * Dynamics.hillLeviCivitaEnergy K (w₁ s))
    (hd₂ : ∀ s ∈ Icc 0 S₂, HasDerivWithinAt w₂ (w₂' s) (Icc 0 S₂) s)
    (hd₂' : ∀ s ∈ Icc 0 S₂, HasDerivWithinAt w₂'
      (Dynamics.hillLeviCivitaForce K (w₂ s) - (8 * ‖w₂ s‖ ^ 2) • Dynamics.planarJ (w₂' s))
      (Icc 0 S₂) s)
    (hen₂ : ∀ s ∈ Icc 0 S₂, ‖w₂' s‖ ^ 2 = 8 * Dynamics.hillLeviCivitaEnergy K (w₂ s))
    (hw_m : w₁ S₁ = w₂ 0) (hw'_m : w₁' S₁ = w₂' 0) :
    let W := fun s ↦ if s ≤ S₁ then w₁ s else w₂ (s - S₁)
    let W' := fun s ↦ if s ≤ S₁ then w₁' s else w₂' (s - S₁)
    (∀ s ∈ Icc 0 (S₁ + S₂), HasDerivWithinAt W (W' s) (Icc 0 (S₁ + S₂)) s) ∧
      (∀ s ∈ Icc 0 (S₁ + S₂), HasDerivWithinAt W'
        (Dynamics.hillLeviCivitaForce K (W s) - (8 * ‖W s‖ ^ 2) • Dynamics.planarJ (W' s))
        (Icc 0 (S₁ + S₂)) s) ∧
      (∀ s ∈ Icc 0 (S₁ + S₂), ‖W' s‖ ^ 2 = 8 * Dynamics.hillLeviCivitaEnergy K (W s)) := by
  refine ⟨fun s hs ↦ glue_two_Icc_hasDerivWithinAt hS₁ hS₂ hd₁ hd₂ hw_m hw'_m s hs,
    fun s hs ↦ ?_, fun s hs ↦ ?_⟩
  · have hg_m : Dynamics.hillLeviCivitaForce K (w₁ S₁) -
        (8 * ‖w₁ S₁‖ ^ 2) • Dynamics.planarJ (w₁' S₁) =
        Dynamics.hillLeviCivitaForce K (w₂ 0) - (8 * ‖w₂ 0‖ ^ 2) • Dynamics.planarJ (w₂' 0) := by
      rw [hw_m, hw'_m]
    have hres := glue_two_Icc_hasDerivWithinAt hS₁ hS₂ hd₁' hd₂' hw'_m hg_m s hs
    by_cases hle : s ≤ S₁
    · simpa [ite_eq_left hle] using hres
    · simpa [ite_eq_right hle] using hres
  · by_cases hle : s ≤ S₁
    · simpa [ite_eq_left hle] using hen₁ s ⟨hs.1, hle⟩
    · have hgt := not_le.mp hle
      simpa [ite_eq_right hle] using hen₂ (s - S₁) ⟨by linarith, by linarith [hs.2]⟩

private lemma hillLeviCivita_periodic_of_endpoints {K P : ℝ} (hP : 0 < P)
    {W W' : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hd : ∀ s ∈ Icc 0 P, HasDerivWithinAt W (W' s) (Icc 0 P) s)
    (hd' : ∀ s ∈ Icc 0 P, HasDerivWithinAt W'
      (Dynamics.hillLeviCivitaForce K (W s) - (8 * ‖W s‖ ^ 2) • Dynamics.planarJ (W' s))
      (Icc 0 P) s)
    (hen : ∀ s ∈ Icc 0 P, ‖W' s‖ ^ 2 = 8 * Dynamics.hillLeviCivitaEnergy K (W s))
    (hWP : W P = W 0) (hW'P : W' P = W' 0) :
    let W_per := fun s ↦ W (s - (⌊s / P⌋ : ℝ) * P)
    Dynamics.IsHillLeviCivitaSolutionOn K univ W_per ∧
      (∀ s : ℝ, W_per (s + P) = W_per s) ∧
      EqOn W_per W (Icc 0 P) := by
  let W_per : ℝ → EuclideanSpace ℝ (Fin 2) := fun s ↦ W (s - (⌊s / P⌋ : ℝ) * P)
  let W'_per : ℝ → EuclideanSpace ℝ (Fin 2) := fun s ↦ W' (s - (⌊s / P⌋ : ℝ) * P)
  have hgP : Dynamics.hillLeviCivitaForce K (W P) -
        (8 * ‖W P‖ ^ 2) • Dynamics.planarJ (W' P) =
      Dynamics.hillLeviCivitaForce K (W 0) - (8 * ‖W 0‖ ^ 2) • Dynamics.planarJ (W' 0) := by
    rw [hWP, hW'P]
  refine ⟨?_, fun s ↦ periodic_shift_add hP W s, fun s hs ↦ ?_⟩
  · rw [Dynamics.isHillLeviCivitaSolutionOn_def]
    refine ⟨W'_per, fun s _ ↦ (hasDerivAt_periodic_of_Icc hP hd hWP hW'P s).hasDerivWithinAt,
      fun s _ ↦ (hasDerivAt_periodic_of_Icc hP hd' hW'P hgP s).hasDerivWithinAt, fun s _ ↦ ?_⟩
    have hr : s - (⌊s / P⌋ : ℝ) * P ∈ Icc 0 P := by
      have h1 : (⌊s / P⌋ : ℝ) ≤ s / P := Int.floor_le (s / P)
      have h2 : s / P < (⌊s / P⌋ : ℝ) + 1 := Int.lt_floor_add_one (s / P)
      exact ⟨by linarith [(le_div_iff₀ hP).mp h1], by linarith [(div_lt_iff₀ hP).mp h2]⟩
    exact hen _ hr
  · rcases eq_or_lt_of_le hs.2 with hs_eq | hlt
    · rw [hs_eq]
      have h1 := periodic_eval_shift_int hP W 1 ⟨le_rfl, hP⟩
      simpa [W_per, one_mul, zero_add, hWP] using h1
    · exact periodic_eval_of_Ico hP W ⟨hs.1, hlt⟩

/-- A $C^1$ Hill Levi-Civita collision-to-collision arc on `[0, P]` whose terminal velocity matches
`σ • W' 0` (`σ = ±1`) extends to a global $C^1$ Hill Levi-Civita solution `W_per` on `ℝ` equal to
`±W (· - k * P)` on every block `[k * P, (k + 1) * P]`. -/
theorem hillLeviCivita_periodic_of_sign_match {K P : ℝ} (hP : 0 < P)
    {W W' : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hd : ∀ s ∈ Icc 0 P, HasDerivWithinAt W (W' s) (Icc 0 P) s)
    (hd' : ∀ s ∈ Icc 0 P, HasDerivWithinAt W'
      (Dynamics.hillLeviCivitaForce K (W s) - (8 * ‖W s‖ ^ 2) • Dynamics.planarJ (W' s))
      (Icc 0 P) s)
    (hen : ∀ s ∈ Icc 0 P, ‖W' s‖ ^ 2 = 8 * Dynamics.hillLeviCivitaEnergy K (W s))
    (hW0 : W 0 = 0) (hWP : W P = 0)
    {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (hW'P : W' P = σ • W' 0) :
    ∃ W_per : ℝ → EuclideanSpace ℝ (Fin 2),
      Dynamics.IsHillLeviCivitaSolutionOn K univ W_per ∧
      (∀ k : ℤ, ∃ τ : ℝ, (τ = 1 ∨ τ = -1) ∧
        ∀ s ∈ Icc 0 P, W_per (s + (k : ℝ) * P) = τ • W s) := by
  rcases hσ with rfl | rfl
  · rw [one_smul] at hW'P
    obtain ⟨hsol, _, _⟩ := hillLeviCivita_periodic_of_endpoints hP hd hd' hen (hWP.trans hW0.symm)
      hW'P
    refine ⟨_, hsol, fun k ↦ ⟨1, Or.inl rfl, fun s hs ↦ ?_⟩⟩
    rw [one_smul]
    rcases eq_or_lt_of_le hs.2 with hs_eq | hlt
    · rw [hs_eq]
      have h1 := periodic_eval_shift_int hP W (k + 1) ⟨le_rfl, hP⟩
      have harg : (0 + ((k + 1 : ℤ) : ℝ) * P) = P + (k : ℝ) * P := by push_cast; ring
      rw [harg] at h1
      exact h1.trans (hW0.trans hWP.symm)
    · exact periodic_eval_shift_int hP W k ⟨hs.1, hlt⟩
  · rw [neg_one_smul] at hW'P
    obtain ⟨hd_neg, hd'_neg, hen_neg⟩ :=
      hillLeviCivita_smul_sign (τ := -1) (Or.inr rfl) hd hd' hen
    obtain ⟨hd2, hd2', hen2⟩ := hillLeviCivita_glue_two hP hP hd hd' hen
      (fun s hs ↦ by simpa [neg_one_smul] using hd_neg s hs)
      (fun s hs ↦ by simpa [neg_one_smul] using hd'_neg s hs)
      (fun s hs ↦ by simpa [neg_one_smul] using hen_neg s hs)
      (by simp [hWP, hW0]) hW'P
    let W2 : ℝ → EuclideanSpace ℝ (Fin 2) := fun s ↦ if s ≤ P then W s else -W (s - P)
    let W2' : ℝ → EuclideanSpace ℝ (Fin 2) := fun s ↦ if s ≤ P then W' s else -W' (s - P)
    have hW2_end : W2 (P + P) = W2 0 := by
      dsimp only [W2]
      rw [ite_eq_right (not_le.mpr (by linarith)), ite_eq_left hP.le]; simp [hWP, hW0]
    have hW2'_end : W2' (P + P) = W2' 0 := by
      dsimp only [W2']
      rw [ite_eq_right (not_le.mpr (by linarith)), ite_eq_left hP.le]; simp [hW'P]
    obtain ⟨hsol, _, _⟩ := hillLeviCivita_periodic_of_endpoints (add_pos hP hP) hd2 hd2' hen2
      hW2_end hW2'_end
    refine ⟨_, hsol, fun k ↦ ?_⟩
    rcases Int.even_or_odd k with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · refine ⟨1, Or.inl rfl, fun s hs ↦ ?_⟩
      rw [one_smul]
      rcases eq_or_lt_of_le hs.2 with hs_eq | hlt
      · rw [hs_eq]
        have hev := periodic_eval_shift_int (add_pos hP hP) W2 j (t := P)
          ⟨hP.le, by linarith⟩
        have harg : (P + (j : ℝ) * (P + P)) = P + ((j + j : ℤ) : ℝ) * P := by
          push_cast; ring
        have hw2P : W2 P = W P := by dsimp only [W2]; rw [ite_eq_left le_rfl]
        change W2 (P + ((j + j : ℤ) : ℝ) * P -
          (⌊(P + ((j + j : ℤ) : ℝ) * P) / (P + P)⌋ : ℝ) * (P + P)) = W P
        rw [← harg, hev, hw2P]
      · have hev := periodic_eval_shift_int (add_pos hP hP) W2 j (t := s)
          ⟨hs.1, hlt.trans (by linarith)⟩
        have harg : (s + (j : ℝ) * (P + P)) = s + ((j + j : ℤ) : ℝ) * P := by
          push_cast; ring
        have hw2s : W2 s = W s := by dsimp only [W2]; rw [ite_eq_left hlt.le]
        change W2 (s + ((j + j : ℤ) : ℝ) * P -
          (⌊(s + ((j + j : ℤ) : ℝ) * P) / (P + P)⌋ : ℝ) * (P + P)) = W s
        rw [← harg, hev, hw2s]
    · refine ⟨-1, Or.inr rfl, fun s hs ↦ ?_⟩
      rw [neg_one_smul]
      rcases eq_or_lt_of_le hs.2 with hs_eq | hlt
      · rw [hs_eq]
        have hev := periodic_eval_shift_int (add_pos hP hP) W2 (j + 1) (t := 0)
          ⟨le_rfl, add_pos hP hP⟩
        have harg : (0 + ((j + 1 : ℤ) : ℝ) * (P + P)) = P + ((2 * j + 1 : ℤ) : ℝ) * P := by
          push_cast; ring
        have hw20 : W2 0 = -W P := by
          dsimp only [W2]; rw [ite_eq_left hP.le, hW0, hWP, neg_zero]
        change W2 (P + ((2 * j + 1 : ℤ) : ℝ) * P -
          (⌊(P + ((2 * j + 1 : ℤ) : ℝ) * P) / (P + P)⌋ : ℝ) * (P + P)) = -W P
        rw [← harg, hev, hw20]
      · have hev := periodic_eval_shift_int (add_pos hP hP) W2 j (t := s + P)
          ⟨by linarith [hs.1], by linarith⟩
        have harg : ((s + P) + (j : ℝ) * (P + P)) = s + ((2 * j + 1 : ℤ) : ℝ) * P := by
          push_cast; ring
        have hw2s : W2 (s + P) = -W s := by
          by_cases h0 : s = 0
          · subst h0; dsimp only [W2]
            rw [ite_eq_left (add_le_of_nonpos_left le_rfl), zero_add, hWP, hW0, neg_zero]
          · have hs_pos : 0 < s := lt_of_le_of_ne hs.1 (Ne.symm h0)
            dsimp only [W2]
            rw [ite_eq_right (not_le.mpr (by linarith)), add_sub_cancel_right]
        change W2 (s + ((2 * j + 1 : ℤ) : ℝ) * P -
          (⌊(s + ((2 * j + 1 : ℤ) : ℝ) * P) / (P + P)⌋ : ℝ) * (P + P)) = -W s
        rw [← harg, hev, hw2s]

/-- Autonomous time-shift invariance of `Dynamics.IsHillSolutionOn` on open intervals. -/
theorem isHillSolutionOn_shift_Ioo {a b c : ℝ} {q : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hsol : Dynamics.IsHillSolutionOn (Ioo a b) q) :
    Dynamics.IsHillSolutionOn (Ioo (a + c) (b + c)) (fun t ↦ q (t - c)) := by
  rw [Dynamics.isHillSolutionOn_def] at hsol ⊢
  rcases hsol with ⟨hq_ne, q', hdq, hdv⟩
  refine ⟨fun t ht ↦ hq_ne (t - c) ⟨by linarith [ht.1], by linarith [ht.2]⟩,
    fun t ↦ q' (t - c), fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · have hsub : HasDerivWithinAt (fun u : ℝ ↦ u - c) 1 (Ioo (a + c) (b + c)) t :=
      ((hasDerivAt_id t).sub_const c).hasDerivWithinAt
    simpa [Function.comp_def, one_smul] using
      HasDerivWithinAt.scomp t (hdq (t - c) ⟨by linarith [ht.1], by linarith [ht.2]⟩) hsub
        (fun u (hu : u ∈ Ioo (a + c) (b + c)) ↦ ⟨by linarith [hu.1], by linarith [hu.2]⟩)
  · have hsub : HasDerivWithinAt (fun u : ℝ ↦ u - c) 1 (Ioo (a + c) (b + c)) t :=
      ((hasDerivAt_id t).sub_const c).hasDerivWithinAt
    simpa [Function.comp_def, one_smul] using
      HasDerivWithinAt.scomp t (hdv (t - c) ⟨by linarith [ht.1], by linarith [ht.2]⟩) hsub
        (fun u (hu : u ∈ Ioo (a + c) (b + c)) ↦ ⟨by linarith [hu.1], by linarith [hu.2]⟩)

/-- Congruence of `IsHill_nEC_Orbit` under `EqOn q₂ q₁ (Icc 0 T)`. -/
theorem isHill_nEC_Orbit_congr_eqOn {n : ℕ} {K T : ℝ}
    {q₁ q₂ : ℝ → EuclideanSpace ℝ (Fin 2)} (horb : IsHill_nEC_Orbit n K T q₁)
    (heq : EqOn q₂ q₁ (Icc 0 T)) : IsHill_nEC_Orbit n K T q₂ := by
  rw [isHill_nEC_Orbit_def] at horb ⊢
  rcases horb with ⟨hT, hqc, hq0, hqT, hq_ne, hsolq, hjac, hcard⟩
  have hsol_eq := hsolq
  rw [Dynamics.isHillSolutionOn_def] at hsol_eq
  rcases hsol_eq with ⟨_, q₁', hdq₁, hdv₁⟩
  have hev : ∀ t ∈ Ioo 0 T, q₂ =ᶠ[𝓝 t] q₁ := fun t ht ↦
    eventuallyEq_iff_exists_mem.mpr ⟨Ioo 0 T, Ioo_mem_nhds ht.1 ht.2,
      fun u hu ↦ heq (Ioo_subset_Icc_self hu)⟩
  refine ⟨hT, hqc.congr heq, (heq (left_mem_Icc.mpr hT.le)).trans hq0,
    (heq (right_mem_Icc.mpr hT.le)).trans hqT,
    fun t ht ↦ by rw [heq (Ioo_subset_Icc_self ht)]; exact hq_ne t ht, ?_, fun t ht ↦ ?_, ?_⟩
  · rw [Dynamics.isHillSolutionOn_def]
    refine ⟨fun t ht ↦ by rw [heq (Ioo_subset_Icc_self ht)]; exact hq_ne t ht,
      q₁', fun t ht ↦ (hdq₁ t ht).congr_of_eventuallyEq
        ((hev t ht).filter_mono nhdsWithin_le_nhds) (heq (Ioo_subset_Icc_self ht)),
      fun t ht ↦ by rw [heq (Ioo_subset_Icc_self ht)]; exact hdv₁ t ht⟩
  · rw [heq (Ioo_subset_Icc_self ht), (hev t ht).deriv_eq]; exact hjac t ht
  · have hset : {t : ℝ | t ∈ Ioo 0 T ∧ IsLocalMax (fun τ ↦ ‖q₂ τ‖) t} =
        {t : ℝ | t ∈ Ioo 0 T ∧ IsLocalMax (fun τ ↦ ‖q₁ τ‖) t} := by
      ext t
      simp only [Set.mem_ofPred_eq, and_congr_right_iff]
      intro ht
      exact ((hev t ht).fun_comp norm).isLocalMax_iff
    rwa [hset]

/-! ### 2. Levi-Civita symmetry transport and ejection-direction extraction -/

private lemma hillLeviCivitaPushOrbit_inj_up_to_sign {S₁ S₂ : ℝ} (hS₁ : 0 < S₁) (hS₂ : 0 < S₂)
    {w₁ w₂ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hw₁ : ContinuousOn w₁ (Icc 0 S₁)) (hw₂ : ContinuousOn w₂ (Icc 0 S₂))
    (hne₁ : ∀ s ∈ Ioo 0 S₁, w₁ s ≠ 0) (hne₂ : ∀ s ∈ Ioo 0 S₂, w₂ s ≠ 0)
    (hT : Dynamics.leviCivitaPushTime w₂ S₂ = Dynamics.leviCivitaPushTime w₁ S₁)
    (hq : EqOn (Dynamics.hillLeviCivitaPushOrbit S₂ w₂)
      (Dynamics.hillLeviCivitaPushOrbit S₁ w₁) (Icc 0 (Dynamics.leviCivitaPushTime w₁ S₁))) :
    S₂ = S₁ ∧ ((∀ s ∈ Icc 0 S₁, w₂ s = w₁ s) ∨ (∀ s ∈ Icc 0 S₁, w₂ s = -w₁ s)) := by
  let g₁ : ℝ → ℝ := fun u ↦ 4 * ‖w₁ u‖ ^ 2
  let g₂ : ℝ → ℝ := fun u ↦ 4 * ‖w₂ u‖ ^ 2
  have hg₁_cont : ContinuousOn g₁ (Icc 0 S₁) := continuousOn_const.mul (hw₁.norm.pow 2)
  have hg₂_cont : ContinuousOn g₂ (Icc 0 S₂) := continuousOn_const.mul (hw₂.norm.pow 2)
  have hg₁_pos : ∀ s ∈ Ioo 0 S₁, 0 < g₁ s :=
    fun s hs ↦ by dsimp [g₁]; positivity [norm_pos_iff.mpr (hne₁ s hs)]
  have hg₂_pos : ∀ s ∈ Ioo 0 S₂, 0 < g₂ s :=
    fun s hs ↦ by dsimp [g₂]; positivity [norm_pos_iff.mpr (hne₂ s hs)]
  let T := Dynamics.leviCivitaPushTime w₁ S₁
  have hT_eq₁ : T = Dynamics.sundmanTime g₁ S₁ := Dynamics.leviCivitaPushTime_def w₁ S₁
  have hT_eq₂ : T = Dynamics.sundmanTime g₂ S₂ :=
    hT.symm.trans (Dynamics.leviCivitaPushTime_def w₂ S₂)
  have hT_pos : 0 < T := Dynamics.leviCivitaPushTime_pos hS₁ hw₁ hne₁
  let σ₁ : ℝ → ℝ := Dynamics.sundmanInv g₁ S₁
  let σ₂ : ℝ → ℝ := Dynamics.sundmanInv g₂ S₂
  have hσ₁_cont : ContinuousOn σ₁ (Icc 0 T) := by
    rw [hT_eq₁]; exact Dynamics.continuousOn_sundmanInv hS₁ hg₁_cont hg₁_pos
  have hσ₂_cont : ContinuousOn σ₂ (Icc 0 T) := by
    rw [hT_eq₂]; exact Dynamics.continuousOn_sundmanInv hS₂ hg₂_cont hg₂_pos
  have hσ₁_mono := Dynamics.strictMonoOn_sundmanInv hS₁ hg₁_cont hg₁_pos
  have hσ₂_mono := Dynamics.strictMonoOn_sundmanInv hS₂ hg₂_cont hg₂_pos
  have hσ₁_0 : σ₁ 0 = 0 := Dynamics.sundmanInv_zero hS₁ hg₁_cont hg₁_pos
  have hσ₂_0 : σ₂ 0 = 0 := Dynamics.sundmanInv_zero hS₂ hg₂_cont hg₂_pos
  have hσ₁_T : σ₁ T = S₁ := by
    rw [hT_eq₁]
    exact Dynamics.sundmanInv_sundmanTime hS₁ hg₁_cont hg₁_pos (right_mem_Icc.mpr hS₁.le)
  have hσ₂_T : σ₂ T = S₂ := by
    rw [hT_eq₂]
    exact Dynamics.sundmanInv_sundmanTime hS₂ hg₂_cont hg₂_pos (right_mem_Icc.mpr hS₂.le)
  have hσ₁_oo : ∀ t ∈ Ioo 0 T, σ₁ t ∈ Ioo 0 S₁ := fun t ht ↦ by
    have h0 : σ₁ 0 < σ₁ t := hσ₁_mono (by rw [← hT_eq₁]; exact left_mem_Icc.mpr hT_pos.le)
      (by rw [← hT_eq₁]; exact Ioo_subset_Icc_self ht) ht.1
    have h1 : σ₁ t < σ₁ T := hσ₁_mono (by rw [← hT_eq₁]; exact Ioo_subset_Icc_self ht)
      (by rw [← hT_eq₁]; exact right_mem_Icc.mpr hT_pos.le) ht.2
    rw [hσ₁_0] at h0; rw [hσ₁_T] at h1; exact ⟨h0, h1⟩
  have hσ₂_oo : ∀ t ∈ Ioo 0 T, σ₂ t ∈ Ioo 0 S₂ := fun t ht ↦ by
    have h0 : σ₂ 0 < σ₂ t := hσ₂_mono (by rw [← hT_eq₂]; exact left_mem_Icc.mpr hT_pos.le)
      (by rw [← hT_eq₂]; exact Ioo_subset_Icc_self ht) ht.1
    have h1 : σ₂ t < σ₂ T := hσ₂_mono (by rw [← hT_eq₂]; exact Ioo_subset_Icc_self ht)
      (by rw [← hT_eq₂]; exact right_mem_Icc.mpr hT_pos.le) ht.2
    rw [hσ₂_0] at h0; rw [hσ₂_T] at h1; exact ⟨h0, h1⟩
  have hcomp₁ : ContinuousOn (fun t ↦ w₁ (σ₁ t)) (Ioo 0 T) :=
    hw₁.comp (hσ₁_cont.mono Ioo_subset_Icc_self) fun t ht ↦ Ioo_subset_Icc_self (hσ₁_oo t ht)
  have hcomp₂ : ContinuousOn (fun t ↦ w₂ (σ₂ t)) (Ioo 0 T) :=
    hw₂.comp (hσ₂_cont.mono Ioo_subset_Icc_self) fun t ht ↦ Ioo_subset_Icc_self (hσ₂_oo t ht)
  have hsq_eq : ∀ t ∈ Ioo 0 T, Dynamics.leviCivitaSq (w₂ (σ₂ t)) =
      Dynamics.leviCivitaSq (w₁ (σ₁ t)) := fun t ht ↦ by
    have h := hq (Ioo_subset_Icc_self ht)
    rwa [Dynamics.hillLeviCivitaPushOrbit_def, Dynamics.hillLeviCivitaPushOrbit_def] at h
  have hsign := Dynamics.eq_or_eq_neg_of_leviCivitaSq_eq isPreconnected_Ioo hcomp₂ hcomp₁
    (fun t ht ↦ hne₂ _ (hσ₂_oo t ht)) hsq_eq
  have hg_eq : ∀ t ∈ Ioo 0 T, g₂ (σ₂ t) = g₁ (σ₁ t) := fun t ht ↦ by
    dsimp [g₁, g₂]
    rcases hsign with h | h
    · rw [h t ht]
    · rw [h t ht, norm_neg]
  have hd_diff : ∀ t ∈ Ioo 0 T, HasDerivAt (fun τ ↦ σ₂ τ - σ₁ τ) 0 t := fun t ht ↦ by
    have hd1 := Dynamics.hasDerivAt_sundmanInv hS₁ hg₁_cont hg₁_pos (by rwa [← hT_eq₁])
    have hd2 := Dynamics.hasDerivAt_sundmanInv hS₂ hg₂_cont hg₂_pos (by rwa [← hT_eq₂])
    have heq_d : (g₂ (σ₂ t))⁻¹ = (g₁ (σ₁ t))⁻¹ := by rw [hg_eq t ht]
    exact (hd2.sub hd1).congr_deriv (by rw [heq_d, sub_self])
  have hdw_diff : ∀ t ∈ Icc 0 T, HasDerivWithinAt (fun τ ↦ σ₂ τ - σ₁ τ) 0 (Icc 0 T) t :=
    fun t ht ↦ TauCeti.hasDerivWithinAt_Icc_of_continuousOn (hσ₂_cont.sub hσ₁_cont)
      continuousOn_const hd_diff ht
  have hσ_eq : ∀ t ∈ Icc 0 T, σ₂ t = σ₁ t := fun t ht ↦ by
    have hc := (convex_Icc 0 T).norm_image_sub_le_of_norm_hasDerivWithin_le hdw_diff (C := 0)
      (fun _ _ ↦ by simp) (left_mem_Icc.mpr hT_pos.le) ht
    rw [zero_mul, hσ₂_0, hσ₁_0, sub_self, sub_zero, norm_le_zero_iff] at hc
    exact sub_eq_zero.mp hc
  have hS_eq : S₂ = S₁ := by rw [← hσ₂_T, ← hσ₁_T, hσ_eq T (right_mem_Icc.mpr hT_pos.le)]
  refine ⟨hS_eq, ?_⟩
  have hw₂' : ContinuousOn w₂ (Icc 0 S₁) := hS_eq ▸ hw₂
  have hcl_Icc : ∀ {f : ℝ → EuclideanSpace ℝ (Fin 2)},
      ContinuousOn f (Icc 0 S₁) → (∀ s ∈ Ioo 0 S₁, f s = 0) →
      ∀ s ∈ Icc 0 S₁, f s = 0 := fun {f} hf_cont hf0 s hs ↦ by
    have hcl := hf_cont.preimage_isClosed_of_isClosed isClosed_Icc
      (isClosed_singleton (x := (0 : EuclideanSpace ℝ (Fin 2))))
    have hsub : Ioo 0 S₁ ⊆ Icc 0 S₁ ∩ f ⁻¹' {0} := fun u hu ↦ ⟨Ioo_subset_Icc_self hu, hf0 u hu⟩
    have hmem : s ∈ closure (Ioo 0 S₁) := by rw [closure_Ioo hS₁.ne]; exact hs
    exact (hcl.closure_subset_iff.mpr hsub hmem).2
  have h_oo_to_eq : ∀ {s : ℝ}, s ∈ Ioo 0 S₁ →
      Dynamics.sundmanTime g₁ s ∈ Ioo 0 T ∧
      σ₁ (Dynamics.sundmanTime g₁ s) = s ∧ σ₂ (Dynamics.sundmanTime g₁ s) = s := fun {s} hs ↦ by
    have hmono := Dynamics.strictMonoOn_sundmanTime hS₁ hg₁_cont hg₁_pos
    have ht0 : 0 < Dynamics.sundmanTime g₁ s := by
      rw [← Dynamics.sundmanTime_zero g₁]
      exact hmono (left_mem_Icc.mpr hS₁.le) (Ioo_subset_Icc_self hs) hs.1
    have htT : Dynamics.sundmanTime g₁ s < T := by
      rw [hT_eq₁]; exact hmono (Ioo_subset_Icc_self hs) (right_mem_Icc.mpr hS₁.le) hs.2
    have hs1 : σ₁ (Dynamics.sundmanTime g₁ s) = s :=
      Dynamics.sundmanInv_sundmanTime hS₁ hg₁_cont hg₁_pos (Ioo_subset_Icc_self hs)
    exact ⟨⟨ht0, htT⟩, hs1, (hσ_eq _ ⟨ht0.le, htT.le⟩).trans hs1⟩
  rcases hsign with h | h
  · left
    refine fun s hs ↦ sub_eq_zero.mp (hcl_Icc (hw₂'.sub hw₁) (fun u hu ↦ ?_) s hs)
    obtain ⟨ht_oo, h1, h2⟩ := h_oo_to_eq hu
    have heq := h _ ht_oo
    rw [h1, h2] at heq; exact sub_eq_zero.mpr heq
  · right
    refine fun s hs ↦ eq_neg_of_add_eq_zero_left (hcl_Icc (hw₂'.add hw₁) (fun u hu ↦ ?_) s hs)
    obtain ⟨ht_oo, h1, h2⟩ := h_oo_to_eq hu
    have heq := h _ ht_oo
    rw [h1, h2] at heq; simp [heq]

private def planarReflXCLM : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (innerSL ℝ (Dynamics.planarVec 1 0)).smulRight (Dynamics.planarVec 1 0) +
    (innerSL ℝ (Dynamics.planarVec 0 (-1))).smulRight (Dynamics.planarVec 0 1)

private lemma planarReflXCLM_apply (v : EuclideanSpace ℝ (Fin 2)) :
    planarReflXCLM v = Dynamics.planarReflX v := by
  have h10 : ⟪Dynamics.planarVec 1 0, v⟫_ℝ = v 0 := by
    nth_rw 1 [← Dynamics.planarVec_eta v]
    rw [Dynamics.inner_planarVec]; ring
  have h01 : ⟪Dynamics.planarVec 0 (-1), v⟫_ℝ = -v 1 := by
    nth_rw 1 [← Dynamics.planarVec_eta v]
    rw [Dynamics.inner_planarVec]; ring
  refine Dynamics.planarVec_ext ?_ ?_ <;>
    simp [planarReflXCLM, h10, h01, Dynamics.planarVec_zero_apply,
      Dynamics.planarVec_one_apply, Dynamics.planarReflX_zero_apply,
      Dynamics.planarReflX_one_apply]

private def planarSwapCLM : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (innerSL ℝ (Dynamics.planarVec 0 1)).smulRight (Dynamics.planarVec 1 0) +
    (innerSL ℝ (Dynamics.planarVec 1 0)).smulRight (Dynamics.planarVec 0 1)

private lemma planarSwapCLM_apply (v : EuclideanSpace ℝ (Fin 2)) :
    planarSwapCLM v = Dynamics.planarSwap v := by
  have h01 : ⟪Dynamics.planarVec 0 1, v⟫_ℝ = v 1 := by
    nth_rw 1 [← Dynamics.planarVec_eta v]
    rw [Dynamics.inner_planarVec]; ring
  have h10 : ⟪Dynamics.planarVec 1 0, v⟫_ℝ = v 0 := by
    nth_rw 1 [← Dynamics.planarVec_eta v]
    rw [Dynamics.inner_planarVec]; ring
  refine Dynamics.planarVec_ext ?_ ?_ <;>
    simp [planarSwapCLM, h01, h10, Dynamics.planarVec_zero_apply,
      Dynamics.planarVec_one_apply, Dynamics.planarSwap_zero_apply,
      Dynamics.planarSwap_one_apply]

private lemma derivWithin_time_rev_clm_eq {S : ℝ} (hS : 0 < S)
    {w₁ w₁' w₂ w₂' : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hd₁ : ∀ s ∈ Icc 0 S, HasDerivWithinAt w₁ (w₁' s) (Icc 0 S) s)
    (hd₂ : ∀ s ∈ Icc 0 S, HasDerivWithinAt w₂ (w₂' s) (Icc 0 S) s)
    {σ : ℝ} (L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
    (hrev : ∀ s ∈ Icc 0 S, w₂ (S - s) = σ • L (w₁ s)) :
    w₂' S = (-σ) • L (w₁' 0) ∧ w₂' 0 = (-σ) • L (w₁' S) := by
  have hud : UniqueDiffWithinAt ℝ (Icc 0 S) 0 := uniqueDiffOn_Icc hS 0 (left_mem_Icc.mpr hS.le)
  have hsub : HasDerivWithinAt (fun s : ℝ ↦ S - s) (-1) (Icc 0 S) 0 :=
    (((hasDerivAt_const 0 S).sub (hasDerivAt_id 0)).congr_deriv (by ring)).hasDerivWithinAt
  have hd_lhs : HasDerivWithinAt (fun s ↦ w₂ (S - s)) (-w₂' S) (Icc 0 S) 0 := by
    have hdS : HasDerivWithinAt w₂ (w₂' S) (Icc 0 S) ((fun s : ℝ ↦ S - s) 0) := by
      dsimp only; rw [sub_zero]; exact hd₂ S (right_mem_Icc.mpr hS.le)
    have hcomp := HasDerivWithinAt.scomp 0 hdS hsub
      (fun u (hu : u ∈ Icc 0 S) ↦ ⟨by linarith [hu.2], by linarith [hu.1]⟩)
    simpa [Function.comp_def, neg_one_smul] using hcomp
  have hd_rhs : HasDerivWithinAt (fun s ↦ σ • L (w₁ s)) (σ • L (w₁' 0)) (Icc 0 S) 0 :=
    (L.hasFDerivAt.comp_hasDerivWithinAt 0 (hd₁ 0 (left_mem_Icc.mpr hS.le))).const_smul σ
  have hev : (fun s ↦ w₂ (S - s)) =ᶠ[𝓝[Icc 0 S] 0] (fun s ↦ σ • L (w₁ s)) :=
    eventually_nhdsWithin_of_forall fun s hs ↦ hrev s hs
  have hEq1 : -w₂' S = σ • L (w₁' 0) :=
    hud.eq_deriv _
      (hd_lhs.congr_of_eventuallyEq hev.symm (hrev 0 (left_mem_Icc.mpr hS.le)).symm)
      hd_rhs
  have hudS : UniqueDiffWithinAt ℝ (Icc 0 S) S := uniqueDiffOn_Icc hS S (right_mem_Icc.mpr hS.le)
  have hsubS : HasDerivWithinAt (fun s : ℝ ↦ S - s) (-1) (Icc 0 S) S :=
    (((hasDerivAt_const S S).sub (hasDerivAt_id S)).congr_deriv (by ring)).hasDerivWithinAt
  have hd_lhsS : HasDerivWithinAt (fun s ↦ w₂ (S - s)) (-w₂' 0) (Icc 0 S) S := by
    have hd0 : HasDerivWithinAt w₂ (w₂' 0) (Icc 0 S) ((fun s : ℝ ↦ S - s) S) := by
      dsimp only; rw [sub_self]; exact hd₂ 0 (left_mem_Icc.mpr hS.le)
    have hcomp := HasDerivWithinAt.scomp S hd0 hsubS
      (fun u (hu : u ∈ Icc 0 S) ↦ ⟨by linarith [hu.2], by linarith [hu.1]⟩)
    simpa [Function.comp_def, neg_one_smul] using hcomp
  have hd_rhsS : HasDerivWithinAt (fun s ↦ σ • L (w₁ s)) (σ • L (w₁' S)) (Icc 0 S) S :=
    (L.hasFDerivAt.comp_hasDerivWithinAt S (hd₁ S (right_mem_Icc.mpr hS.le))).const_smul σ
  have hevS : (fun s ↦ w₂ (S - s)) =ᶠ[𝓝[Icc 0 S] S] (fun s ↦ σ • L (w₁ s)) :=
    eventually_nhdsWithin_of_forall fun s hs ↦ hrev s hs
  have hEq2 : -w₂' 0 = σ • L (w₁' S) :=
    hudS.eq_deriv _
      (hd_lhsS.congr_of_eventuallyEq hevS.symm (hrev S (right_mem_Icc.mpr hS.le)).symm)
      hd_rhsS
  refine ⟨?_, ?_⟩
  · calc w₂' S = -(-w₂' S) := (neg_neg _).symm
      _ = -(σ • L (w₁' 0)) := congrArg Neg.neg hEq1
      _ = (-σ) • L (w₁' 0) := (neg_smul σ _).symm
  · calc w₂' 0 = -(-w₂' 0) := (neg_neg _).symm
      _ = -(σ • L (w₁' S)) := congrArg Neg.neg hEq2
      _ = (-σ) • L (w₁' S) := (neg_smul σ _).symm

/-- Ejection unit-tangent limit `‖q t‖⁻¹ • q t → v` as `t → 0⁺` forces `v = (cos (2θ₀), sin (2θ₀))`
where `θ₀` is the initial Levi-Civita ejection velocity angle. -/
theorem tendsto_ejection_dir_angle {S θ₀ : ℝ} {w w' q : ℝ → EuclideanSpace ℝ (Fin 2)}
    {v : EuclideanSpace ℝ (Fin 2)} (hS : 0 < S)
    (hw_cont : ContinuousOn w (Icc 0 S)) (hne : ∀ s ∈ Ioo 0 S, w s ≠ 0)
    (hw0 : w 0 = 0) (hdw : HasDerivWithinAt w (w' 0) (Icc 0 S) 0)
    (hw'0 : w' 0 = Dynamics.planarVec (2 * √2 * Real.cos θ₀) (2 * √2 * Real.sin θ₀))
    (hq_eq : ∀ s ∈ Icc 0 S, q (Dynamics.leviCivitaPushTime w s) = Dynamics.leviCivitaSq (w s))
    (hdir : Tendsto (fun t ↦ ‖q t‖⁻¹ • q t) (𝓝[>] 0) (𝓝 v)) :
    v = Dynamics.planarVec (Real.cos (2 * θ₀)) (Real.sin (2 * θ₀)) := by
  let g : ℝ → ℝ := fun u ↦ 4 * ‖w u‖ ^ 2
  have hg_cont : ContinuousOn g (Icc 0 S) := continuousOn_const.mul (hw_cont.norm.pow 2)
  have hg_pos : ∀ s ∈ Ioo 0 S, 0 < g s := fun s hs ↦ by
    have hnpos : 0 < ‖w s‖ := norm_pos_iff.mpr (hne s hs)
    dsimp [g]; positivity
  have hmono := Dynamics.strictMonoOn_sundmanTime hS hg_cont hg_pos
  have hpush_pos : ∀ s ∈ Ioo 0 S, 0 < Dynamics.leviCivitaPushTime w s := fun s hs ↦ by
    rw [Dynamics.leviCivitaPushTime_def, ← Dynamics.sundmanTime_zero g]
    exact hmono (left_mem_Icc.mpr hS.le) (Ioo_subset_Icc_self hs) hs.1
  have hpush_tend : Tendsto (Dynamics.leviCivitaPushTime w) (𝓝[>] 0) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hint : IntervalIntegrable g MeasureTheory.volume 0 S :=
        (hg_cont.mono (by rw [uIcc_of_le hS.le])).intervalIntegrable
      have hc := intervalIntegral.continuousOn_primitive_interval' hint
        (by rw [uIcc_of_le hS.le]; exact left_mem_Icc.mpr hS.le)
      rw [uIcc_of_le hS.le] at hc
      have hc0 := hc.continuousWithinAt (left_mem_Icc.mpr hS.le)
      rw [ContinuousWithinAt, intervalIntegral.integral_same] at hc0
      have h1 : 𝓝[>] (0 : ℝ) = 𝓝[Ioo 0 S] 0 := by
        rw [show Ioo 0 S = Ioi 0 ∩ Iio S by ext; simp,
          nhdsWithin_inter_of_mem' (nhdsWithin_le_nhds (Iio_mem_nhds hS))]
      have hc_eq : (fun s ↦ Dynamics.leviCivitaPushTime w s) =
          (fun s ↦ ∫ u in (0 : ℝ)..s, g u) := funext fun s ↦ by
        rw [Dynamics.leviCivitaPushTime_def, Dynamics.sundmanTime_def]
      change Tendsto (fun s ↦ Dynamics.leviCivitaPushTime w s) (𝓝[>] 0) (𝓝 0)
      rw [hc_eq, h1]
      exact hc0.mono_left (nhdsWithin_mono _ Ioo_subset_Icc_self)
    · filter_upwards [Ioo_mem_nhdsGT hS] with s hs
      exact hpush_pos s hs
  have hlim1 : Tendsto (fun s ↦ ‖q (Dynamics.leviCivitaPushTime w s)‖⁻¹ •
      q (Dynamics.leviCivitaPushTime w s)) (𝓝[>] 0) (𝓝 v) :=
    hdir.comp hpush_tend
  have hslope : Tendsto (fun s : ℝ ↦ s⁻¹ • w s) (𝓝[>] 0) (𝓝 (w' 0)) := by
    have ht := hasDerivWithinAt_iff_tendsto_slope.mp hdw
    have hsub : 𝓝[Ioo 0 S] (0 : ℝ) ≤ 𝓝[Icc 0 S \ {0}] (0 : ℝ) :=
      nhdsWithin_mono _ fun x hx ↦ ⟨Ioo_subset_Icc_self hx, hx.1.ne'⟩
    have hle : 𝓝[>] (0 : ℝ) = 𝓝[Ioo 0 S] (0 : ℝ) := by
      rw [show Ioo 0 S = Ioi 0 ∩ Iio S by ext; simp,
        nhdsWithin_inter_of_mem' (nhdsWithin_le_nhds (Iio_mem_nhds hS))]
    exact (ht.mono_left (hle.le.trans hsub)).congr' <| by
      filter_upwards [Ioo_mem_nhdsGT hS] with x _
      simp [slope, hw0, sub_zero, vsub_eq_sub]
  have hcont_sq : Continuous Dynamics.leviCivitaSq := by
    have h0 : Continuous (fun u : EuclideanSpace ℝ (Fin 2) ↦ Dynamics.leviCivitaSq u 0) := by
      simp only [Dynamics.leviCivitaSq_zero_apply]; fun_prop
    have h1 : Continuous (fun u : EuclideanSpace ℝ (Fin 2) ↦ Dynamics.leviCivitaSq u 1) := by
      simp only [Dynamics.leviCivitaSq_one_apply]; fun_prop
    refine ((h0.smul (continuous_const (y := Dynamics.planarVec 1 0))).add
      (h1.smul (continuous_const (y := Dynamics.planarVec 0 1)))).congr fun u ↦ ?_
    exact Dynamics.planarVec_ext (by simp) (by simp)
  have hnorm_w'0 : ‖w' 0‖ ^ 2 = 8 := by
    rw [hw'0, Dynamics.norm_planarVec_sq]
    have hsq : √2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
    linear_combination 4 * (Real.cos θ₀ ^ 2 + Real.sin θ₀ ^ 2) * hsq +
      8 * Real.cos_sq_add_sin_sq θ₀
  have hlim2 : Tendsto (fun s ↦ ‖q (Dynamics.leviCivitaPushTime w s)‖⁻¹ •
      q (Dynamics.leviCivitaPushTime w s)) (𝓝[>] 0)
      (𝓝 ((8 : ℝ)⁻¹ • Dynamics.leviCivitaSq (w' 0))) := by
    have hden : Tendsto (fun s : ℝ ↦ ‖s⁻¹ • w s‖ ^ 2) (𝓝[>] 0) (𝓝 8) := by
      simpa [hnorm_w'0] using (continuous_norm.continuousAt.tendsto.comp hslope).pow 2
    have hnum : Tendsto (fun s : ℝ ↦ Dynamics.leviCivitaSq (s⁻¹ • w s)) (𝓝[>] 0)
        (𝓝 (Dynamics.leviCivitaSq (w' 0))) :=
      (hcont_sq.continuousAt.tendsto).comp hslope
    have hq_lim : Tendsto (fun s : ℝ ↦ (‖s⁻¹ • w s‖ ^ 2)⁻¹ • Dynamics.leviCivitaSq (s⁻¹ • w s))
        (𝓝[>] 0) (𝓝 ((8 : ℝ)⁻¹ • Dynamics.leviCivitaSq (w' 0))) :=
      (hden.inv₀ (by norm_num)).smul hnum
    refine hq_lim.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hS] with s hs
    have hs_pos : 0 < s := hs.1
    rw [hq_eq s (Ioo_subset_Icc_self hs), Dynamics.norm_leviCivitaSq]
    rw [Dynamics.leviCivitaSq_smul, norm_smul, Real.norm_of_nonneg (inv_pos.mpr hs_pos).le,
      mul_pow, mul_inv, smul_smul,
      mul_right_comm ((s⁻¹ ^ 2)⁻¹) ((‖w s‖ ^ 2)⁻¹) (s⁻¹ ^ 2),
      inv_mul_cancel₀ (pow_pos (inv_pos.mpr hs_pos) 2).ne', one_mul]
  have heq := tendsto_nhds_unique hlim1 hlim2
  rw [heq, hw'0]
  refine Dynamics.planarVec_ext ?_ ?_ <;>
    simp only [PiLp.smul_apply, smul_eq_mul, Dynamics.leviCivitaSq_zero_apply,
      Dynamics.leviCivitaSq_one_apply, Dynamics.planarVec_zero_apply,
      Dynamics.planarVec_one_apply, Real.cos_two_mul', Real.sin_two_mul]
  · linear_combination (Real.cos θ₀ ^ 2 - Real.sin θ₀ ^ 2) / 2 * Real.sq_sqrt zero_le_two
  · linear_combination (Real.cos θ₀ * Real.sin θ₀) * Real.sq_sqrt zero_le_two

/-- Horizontal synodic ejection direction `(±1, 0)` forces `θ₀ ∈ {0, π / 2}` in `[0, π)`. -/
theorem axis_angles_of_horizontal {θ₀ : ℝ} (hθ₀ : θ₀ ∈ Ico 0 Real.pi)
    (h : Dynamics.planarVec (Real.cos (2 * θ₀)) (Real.sin (2 * θ₀)) = Dynamics.planarVec 1 0 ∨
      Dynamics.planarVec (Real.cos (2 * θ₀)) (Real.sin (2 * θ₀)) = Dynamics.planarVec (-1) 0) :
    θ₀ = 0 ∨ θ₀ = Real.pi / 2 := by
  have hsin : Real.sin (2 * θ₀) = 0 := by
    rcases h with h1 | h1 <;> simpa using congr_arg (· 1) h1
  obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hsin
  have hk_ge : 0 ≤ k := by
    by_contra! hlt
    have hk_le : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
    linarith [hθ₀.1, Real.pi_pos, mul_le_mul_of_nonneg_right hk_le Real.pi_pos.le]
  have hk_lt : k < 2 := by
    by_contra! hge
    have hk_ge2 : (2 : ℝ) ≤ k := by exact_mod_cast hge
    linarith [hθ₀.2, Real.pi_pos, mul_le_mul_of_nonneg_right hk_ge2 Real.pi_pos.le]
  have hk01 : k = 0 ∨ k = 1 := by omega
  rcases hk01 with rfl | rfl
  · left; norm_num at hk; linarith
  · right; norm_num at hk; linarith

/-- Vertical synodic ejection direction `(0, ±1)` forces `θ₀ ∈ {π / 4, 3π / 4}` in `[0, π)`. -/
theorem axis_angles_of_vertical {θ₀ : ℝ} (hθ₀ : θ₀ ∈ Ico 0 Real.pi)
    (h : Dynamics.planarVec (Real.cos (2 * θ₀)) (Real.sin (2 * θ₀)) = Dynamics.planarVec 0 1 ∨
      Dynamics.planarVec (Real.cos (2 * θ₀)) (Real.sin (2 * θ₀)) = Dynamics.planarVec 0 (-1)) :
    θ₀ = Real.pi / 4 ∨ θ₀ = 3 * Real.pi / 4 := by
  have hcos : Real.cos (2 * θ₀) = 0 := by
    rcases h with h1 | h1 <;> simpa using congr_arg (· 0) h1
  obtain ⟨k, hk⟩ := Real.cos_eq_zero_iff.mp hcos
  have hk_ge : 0 ≤ k := by
    by_contra! hlt
    have hk_le : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
    have hmul : (2 * (k : ℝ) + 1) * Real.pi ≤ -Real.pi := by nlinarith [Real.pi_pos]
    linarith [hθ₀.1, Real.pi_pos]
  have hk_lt : k < 2 := by
    by_contra! hge
    have hk_ge2 : (2 : ℝ) ≤ k := by exact_mod_cast hge
    have hmul : 5 * Real.pi ≤ (2 * (k : ℝ) + 1) * Real.pi := by nlinarith [Real.pi_pos]
    linarith [hθ₀.2, Real.pi_pos]
  have hk01 : k = 0 ∨ k = 1 := by omega
  rcases hk01 with rfl | rfl
  · left; norm_num at hk; linarith
  · right; norm_num at hk; linarith

/-- Monotone inclusion of `Dynamics.leviCivitaPushTime w s` in `[0, T]` for `s ∈ [0, S]`. -/
theorem leviCivitaPushTime_mem_Icc {S T : ℝ} (hS : 0 < S)
    {w : ℝ → EuclideanSpace ℝ (Fin 2)} (hw : ContinuousOn w (Icc 0 S))
    (hne : ∀ s ∈ Ioo 0 S, w s ≠ 0) (hT : Dynamics.leviCivitaPushTime w S = T)
    {s : ℝ} (hs : s ∈ Icc 0 S) : Dynamics.leviCivitaPushTime w s ∈ Icc 0 T := by
  let g : ℝ → ℝ := fun u ↦ 4 * ‖w u‖ ^ 2
  have hg_cont : ContinuousOn g (Icc 0 S) := continuousOn_const.mul (hw.norm.pow 2)
  have hg_pos : ∀ u ∈ Ioo 0 S, 0 < g u := fun u hu ↦
    mul_pos (by norm_num) (pow_pos (norm_pos_iff.mpr (hne u hu)) 2)
  have hmono := Dynamics.strictMonoOn_sundmanTime hS hg_cont hg_pos
  rw [← hT, Dynamics.leviCivitaPushTime_def, Dynamics.leviCivitaPushTime_def]
  exact ⟨Dynamics.sundmanTime_zero g ▸ hmono.monotoneOn (left_mem_Icc.mpr hS.le) hs hs.1,
    hmono.monotoneOn hs (right_mem_Icc.mpr hS.le) hs.2⟩

/-- Pointwise Levi-Civita squaring identity `q (leviCivitaPushTime w s) = leviCivitaSq (w s)`
along a collision lift. -/
theorem hillLeviCivita_push_eq_sq {S T : ℝ} (hS : 0 < S)
    {w : ℝ → EuclideanSpace ℝ (Fin 2)} {q : ℝ → EuclideanSpace ℝ (Fin 2)} {K : ℝ}
    (hsol : Dynamics.IsHillLeviCivitaSolutionOn K (Icc 0 S) w)
    (hw0 : w 0 = 0) (hwS : w S = 0) (hne : ∀ s ∈ Ioo 0 S, w s ≠ 0)
    (hT : Dynamics.leviCivitaPushTime w S = T)
    (hq_push : EqOn q (Dynamics.hillLeviCivitaPushOrbit S w) (Icc 0 T)) :
    ∀ s ∈ Icc 0 S, q (Dynamics.leviCivitaPushTime w s) = Dynamics.leviCivitaSq (w s) := by
  intro s hs
  rw [hq_push (leviCivitaPushTime_mem_Icc hS hsol.continuousOn hne hT hs)]
  exact (hsol.pushOrbit_collision hS hw0 hwS hne).2.2.2.2.2.2.2.1 s hs |>.1

/-- Transport of synodic time-reversed $x$-reflection symmetry `q₂ (T - t) = planarReflX (q₁ t)`
to the regularized Levi-Civita lifts `w₁, w₂` and their endpoint derivatives. -/
theorem hillLeviCivita_time_rev_reflX_deriv {S₁ S₂ T : ℝ} (hS₁ : 0 < S₁) (hS₂ : 0 < S₂)
    {w₁ w₁' w₂ w₂' : ℝ → EuclideanSpace ℝ (Fin 2)} {q₁ q₂ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hw₁ : ContinuousOn w₁ (Icc 0 S₁)) (hw₂ : ContinuousOn w₂ (Icc 0 S₂))
    (hd₁ : ∀ s ∈ Icc 0 S₁, HasDerivWithinAt w₁ (w₁' s) (Icc 0 S₁) s)
    (hd₂ : ∀ s ∈ Icc 0 S₂, HasDerivWithinAt w₂ (w₂' s) (Icc 0 S₂) s)
    (hne₁ : ∀ s ∈ Ioo 0 S₁, w₁ s ≠ 0) (hne₂ : ∀ s ∈ Ioo 0 S₂, w₂ s ≠ 0)
    (hT₁ : Dynamics.leviCivitaPushTime w₁ S₁ = T)
    (hT₂ : Dynamics.leviCivitaPushTime w₂ S₂ = T)
    (hq₁ : EqOn q₁ (Dynamics.hillLeviCivitaPushOrbit S₁ w₁) (Icc 0 T))
    (hq₂ : EqOn q₂ (Dynamics.hillLeviCivitaPushOrbit S₂ w₂) (Icc 0 T))
    (hsym : ∀ t ∈ Icc 0 T, q₂ (T - t) = Dynamics.planarReflX (q₁ t)) :
    S₂ = S₁ ∧ ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
      (∀ s ∈ Icc 0 S₁, w₂ (S₁ - s) = σ • Dynamics.planarReflX (w₁ s)) ∧
      w₂' S₁ = (-σ) • Dynamics.planarReflX (w₁' 0) ∧
      w₂' 0 = (-σ) • Dynamics.planarReflX (w₁' S₁) := by
  let w_rev : ℝ → EuclideanSpace ℝ (Fin 2) := fun s ↦ Dynamics.planarReflX (w₁ (S₁ - s))
  have hpush_rev := Dynamics.hillLeviCivitaPushOrbit_refl_time_rev hS₁ hw₁ hne₁ (w₂ := w_rev)
    (Or.inl fun s _ ↦ by dsimp only [w_rev]; rw [sub_sub_cancel])
  have hsub_cont : ContinuousOn (fun u : ℝ ↦ S₁ - u) (Icc 0 S₁) :=
    (continuous_const.sub continuous_id).continuousOn
  have hw_rev_cont : ContinuousOn w_rev (Icc 0 S₁) :=
    (planarReflXCLM.continuous.comp_continuousOn (hw₁.comp hsub_cont
      (fun u hu ↦ ⟨by linarith [hu.2], by linarith [hu.1]⟩))).congr
      fun u _ ↦ (planarReflXCLM_apply (w₁ (S₁ - u))).symm
  have hw_rev_ne : ∀ s ∈ Ioo 0 S₁, w_rev s ≠ 0 := fun s hs ↦ by
    dsimp only [w_rev]
    exact Dynamics.planarReflX_eq_zero_iff.not.mpr
      (hne₁ (S₁ - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩)
  have hT_rev : Dynamics.leviCivitaPushTime w₂ S₂ = Dynamics.leviCivitaPushTime w_rev S₁ :=
    hT₂.trans (hT₁.symm.trans hpush_rev.1.symm)
  have hq_rev : EqOn (Dynamics.hillLeviCivitaPushOrbit S₂ w₂)
      (Dynamics.hillLeviCivitaPushOrbit S₁ w_rev)
      (Icc 0 (Dynamics.leviCivitaPushTime w_rev S₁)) := by
    intro t ht
    have htT : t ∈ Icc 0 T := by rwa [← hT₁, ← hpush_rev.1]
    have ht' : T - t ∈ Icc 0 T := ⟨by linarith [htT.2], by linarith [htT.1]⟩
    have h1 := hpush_rev.2 (T - t) (hT₁.symm ▸ ht')
    rw [hT₁, sub_sub_cancel] at h1
    rw [← hq₂ htT, h1, ← hq₁ ht', ← hsym (T - t) ht', sub_sub_cancel]
  obtain ⟨hS_eq, hsign⟩ := hillLeviCivitaPushOrbit_inj_up_to_sign hS₁ hS₂ hw_rev_cont hw₂
    hw_rev_ne hne₂ hT_rev hq_rev
  have hrev_pair : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
      ∀ s ∈ Icc 0 S₁, w₂ (S₁ - s) = σ • planarReflXCLM (w₁ s) := by
    rcases hsign with h | h
    · refine ⟨1, Or.inl rfl, fun s hs ↦ ?_⟩
      have h1 := h (S₁ - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩
      dsimp only [w_rev] at h1
      rw [sub_sub_cancel] at h1; rw [one_smul, planarReflXCLM_apply]; exact h1
    · refine ⟨-1, Or.inr rfl, fun s hs ↦ ?_⟩
      have h1 := h (S₁ - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩
      dsimp only [w_rev] at h1
      rw [sub_sub_cancel] at h1; rw [neg_one_smul, planarReflXCLM_apply]; exact h1
  obtain ⟨σ, hσ, hrev⟩ := hrev_pair
  have hd₂' : ∀ s ∈ Icc 0 S₁, HasDerivWithinAt w₂ (w₂' s) (Icc 0 S₁) s := hS_eq ▸ hd₂
  obtain ⟨hderS, hder0⟩ := derivWithin_time_rev_clm_eq hS₁ hd₁ hd₂' planarReflXCLM hrev
  simp only [planarReflXCLM_apply] at hrev hderS hder0
  exact ⟨hS_eq, σ, hσ, hrev, hderS, hder0⟩

/-- Transport of synodic time-reversed $y$-reflection symmetry `q₂ (T - t) = planarReflY (q₁ t)`
to the regularized Levi-Civita lifts `w₁, w₂` (via coordinate swap) and their endpoint
derivatives. -/
theorem hillLeviCivita_time_rev_swap_deriv {S₁ S₂ T : ℝ} (hS₁ : 0 < S₁) (hS₂ : 0 < S₂)
    {w₁ w₁' w₂ w₂' : ℝ → EuclideanSpace ℝ (Fin 2)} {q₁ q₂ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hw₁ : ContinuousOn w₁ (Icc 0 S₁)) (hw₂ : ContinuousOn w₂ (Icc 0 S₂))
    (hd₁ : ∀ s ∈ Icc 0 S₁, HasDerivWithinAt w₁ (w₁' s) (Icc 0 S₁) s)
    (hd₂ : ∀ s ∈ Icc 0 S₂, HasDerivWithinAt w₂ (w₂' s) (Icc 0 S₂) s)
    (hne₁ : ∀ s ∈ Ioo 0 S₁, w₁ s ≠ 0) (hne₂ : ∀ s ∈ Ioo 0 S₂, w₂ s ≠ 0)
    (hT₁ : Dynamics.leviCivitaPushTime w₁ S₁ = T)
    (hT₂ : Dynamics.leviCivitaPushTime w₂ S₂ = T)
    (hq₁ : EqOn q₁ (Dynamics.hillLeviCivitaPushOrbit S₁ w₁) (Icc 0 T))
    (hq₂ : EqOn q₂ (Dynamics.hillLeviCivitaPushOrbit S₂ w₂) (Icc 0 T))
    (hsym : ∀ t ∈ Icc 0 T, q₂ (T - t) = Dynamics.planarReflY (q₁ t)) :
    S₂ = S₁ ∧ ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
      (∀ s ∈ Icc 0 S₁, w₂ (S₁ - s) = σ • Dynamics.planarSwap (w₁ s)) ∧
      w₂' S₁ = (-σ) • Dynamics.planarSwap (w₁' 0) ∧
      w₂' 0 = (-σ) • Dynamics.planarSwap (w₁' S₁) := by
  let w_rev : ℝ → EuclideanSpace ℝ (Fin 2) := fun s ↦ Dynamics.planarSwap (w₁ (S₁ - s))
  have hpush_rev := Dynamics.hillLeviCivitaPushOrbit_swap_time_rev hS₁ hw₁ hne₁ (w₂ := w_rev)
    (Or.inl fun s _ ↦ by dsimp only [w_rev]; rw [sub_sub_cancel])
  have hsub_cont : ContinuousOn (fun u : ℝ ↦ S₁ - u) (Icc 0 S₁) :=
    (continuous_const.sub continuous_id).continuousOn
  have hw_rev_cont : ContinuousOn w_rev (Icc 0 S₁) :=
    (planarSwapCLM.continuous.comp_continuousOn (hw₁.comp hsub_cont
      (fun u hu ↦ ⟨by linarith [hu.2], by linarith [hu.1]⟩))).congr
      fun u _ ↦ (planarSwapCLM_apply (w₁ (S₁ - u))).symm
  have hw_rev_ne : ∀ s ∈ Ioo 0 S₁, w_rev s ≠ 0 := fun s hs ↦ by
    dsimp only [w_rev]
    intro h0
    rw [Dynamics.planarSwap_def, Dynamics.planarVec_eq_zero_iff] at h0
    exact hne₁ (S₁ - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩ (Dynamics.planarVec_ext h0.2 h0.1)
  have hT_rev : Dynamics.leviCivitaPushTime w₂ S₂ = Dynamics.leviCivitaPushTime w_rev S₁ :=
    hT₂.trans (hT₁.symm.trans hpush_rev.1.symm)
  have hq_rev : EqOn (Dynamics.hillLeviCivitaPushOrbit S₂ w₂)
      (Dynamics.hillLeviCivitaPushOrbit S₁ w_rev)
      (Icc 0 (Dynamics.leviCivitaPushTime w_rev S₁)) := by
    intro t ht
    have htT : t ∈ Icc 0 T := by rwa [← hT₁, ← hpush_rev.1]
    have ht' : T - t ∈ Icc 0 T := ⟨by linarith [htT.2], by linarith [htT.1]⟩
    have h1 := hpush_rev.2 (T - t) (hT₁.symm ▸ ht')
    rw [hT₁, sub_sub_cancel] at h1
    rw [← hq₂ htT, h1, ← hq₁ ht', ← hsym (T - t) ht', sub_sub_cancel]
  obtain ⟨hS_eq, hsign⟩ := hillLeviCivitaPushOrbit_inj_up_to_sign hS₁ hS₂ hw_rev_cont hw₂
    hw_rev_ne hne₂ hT_rev hq_rev
  have hrev_pair : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
      ∀ s ∈ Icc 0 S₁, w₂ (S₁ - s) = σ • planarSwapCLM (w₁ s) := by
    rcases hsign with h | h
    · refine ⟨1, Or.inl rfl, fun s hs ↦ ?_⟩
      have h1 := h (S₁ - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩
      dsimp only [w_rev] at h1
      rw [sub_sub_cancel] at h1; rw [one_smul, planarSwapCLM_apply]; exact h1
    · refine ⟨-1, Or.inr rfl, fun s hs ↦ ?_⟩
      have h1 := h (S₁ - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩
      dsimp only [w_rev] at h1
      rw [sub_sub_cancel] at h1; rw [neg_one_smul, planarSwapCLM_apply]; exact h1
  obtain ⟨σ, hσ, hrev⟩ := hrev_pair
  have hd₂' : ∀ s ∈ Icc 0 S₁, HasDerivWithinAt w₂ (w₂' s) (Icc 0 S₁) s := hS_eq ▸ hd₂
  obtain ⟨hderS, hder0⟩ := derivWithin_time_rev_clm_eq hS₁ hd₁ hd₂' planarSwapCLM hrev
  simp only [planarSwapCLM_apply] at hrev hderS hder0
  exact ⟨hS_eq, σ, hσ, hrev, hderS, hder0⟩

end

end Papers.arxiv_2203_02950
