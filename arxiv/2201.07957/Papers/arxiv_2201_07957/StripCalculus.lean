module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ying Sui, Weiqiang Wang, Huimin Yu, "Vacuum
   and singularity formation for compressible Euler equations with time-dependent damping",
   arXiv:2201.07957 (v1), https://arxiv.org/abs/2201.07957, DOI:
   https://doi.org/10.3934/dcds.2022184. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2201_07957.Defs

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# `C¹` Strip Calculus and Characteristic Transport Identities

Provides partial-derivative and chain-rule bridges for `ContDiffOn ℝ 1` functions on `strip T`,
and derives the Riemann-invariant transport equations (1.5) and characteristic derivative
identities (4.8-1) for classical `C¹` Euler solutions.

## Main declarations
- `Papers.arxiv_2201_07957.contDiffOn_strip_hasDerivAt_px`,
  `contDiffOn_strip_hasDerivWithinAt_pt`: Partial differentiability on `strip T`.
- `Papers.arxiv_2201_07957.continuousOn_px_strip`, `continuousOn_pt_strip`: Continuity of
  partial derivatives on `strip T`.
- `Papers.arxiv_2201_07957.hasDerivWithinAt_comp_curve_strip`: Chain rule along differentiable
  space-time curves `t ↦ (γ(t), t)`.
- `Papers.arxiv_2201_07957.IsEulerSolution.riemannW_transport`, `riemannZ_transport`:
  Riemann-invariant transport system (1.5).
- `Papers.arxiv_2201_07957.IsEulerSolution.phi_fwd_eq`, `phi_bwd_eq`, `tau_fwd_eq`,
  `tau_bwd_eq`: Characteristic derivative identities (4.8-1).

## Source correspondence
- `main.tex` (`arXiv:2201.07957v1`): Section 2 eq. `\eqref{1.5}`;
  Section 3.1 eq. `\eqref{4.8-1}`.

## Formalization Notes
- None.
-/

public section

namespace Papers.arxiv_2201_07957

open Set

/-! ### `C¹` strip calculus bridge -/

/-- Spatial slice differentiability for a `C¹` function on `strip T`. -/
theorem contDiffOn_strip_hasDerivAt_x {T : ℝ} {f : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f (strip T)) {x t : ℝ} (ht : t ∈ Ico 0 T) :
    HasDerivAt (fun ξ ↦ f (ξ, t)) (fderivWithin ℝ f (strip T) (x, t) (1, 0)) x := by
  have hmem : (x, t) ∈ strip T := mem_strip_iff.mpr ht
  have hfd : HasFDerivWithinAt f (fderivWithin ℝ f (strip T) (x, t)) (strip T) (x, t) :=
    (hf.differentiableOn one_ne_zero (x, t) hmem).hasFDerivWithinAt
  have hcur : HasDerivWithinAt (fun ξ : ℝ ↦ (ξ, t)) (1, 0) univ x :=
    (hasDerivWithinAt_id x univ).prodMk (hasDerivWithinAt_const x univ t)
  have hmaps : MapsTo (fun ξ : ℝ ↦ (ξ, t)) univ (strip T) :=
    fun ξ _ ↦ mem_strip_iff.mpr ht
  have hcomp := hfd.comp_hasDerivWithinAt x hcur hmaps
  exact hasDerivWithinAt_univ.mp hcomp

/-- Spatial partial derivative equals the `(1, 0)` directional Fréchet derivative on `strip T`. -/
theorem px_eq_fderivWithin {T : ℝ} {f : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f (strip T)) {x t : ℝ} (ht : t ∈ Ico 0 T) :
    px f x t = fderivWithin ℝ f (strip T) (x, t) (1, 0) := by
  rw [px_def]
  exact (contDiffOn_strip_hasDerivAt_x hf ht).deriv

/-- Spatial differentiability with derivative `px f x t`. -/
theorem contDiffOn_strip_hasDerivAt_px {T : ℝ} {f : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f (strip T)) {x t : ℝ} (ht : t ∈ Ico 0 T) :
    HasDerivAt (fun ξ ↦ f (ξ, t)) (px f x t) x := by
  rw [px_eq_fderivWithin hf ht]
  exact contDiffOn_strip_hasDerivAt_x hf ht

/-- Temporal slice differentiability for a `C¹` function on `strip T`. -/
theorem contDiffOn_strip_hasDerivWithinAt_t {T : ℝ} {f : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f (strip T)) {x t : ℝ} (ht : t ∈ Ico 0 T) :
    HasDerivWithinAt (fun s ↦ f (x, s)) (fderivWithin ℝ f (strip T) (x, t) (0, 1))
      (Ico 0 T) t := by
  have hmem : (x, t) ∈ strip T := mem_strip_iff.mpr ht
  have hfd : HasFDerivWithinAt f (fderivWithin ℝ f (strip T) (x, t)) (strip T) (x, t) :=
    (hf.differentiableOn one_ne_zero (x, t) hmem).hasFDerivWithinAt
  have hcur : HasDerivWithinAt (fun s : ℝ ↦ (x, s)) (0, 1) (Ico 0 T) t :=
    (hasDerivWithinAt_const t (Ico 0 T) x).prodMk (hasDerivWithinAt_id t (Ico 0 T))
  have hmaps : MapsTo (fun s : ℝ ↦ (x, s)) (Ico 0 T) (strip T) :=
    fun s hs ↦ mem_strip_iff.mpr hs
  exact hfd.comp_hasDerivWithinAt t hcur hmaps

/-- Temporal partial derivative equals the `(0, 1)` directional Fréchet derivative on `strip T`. -/
theorem pt_eq_fderivWithin {T : ℝ} {f : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f (strip T)) {x t : ℝ} (ht : t ∈ Ico 0 T) :
    pt f x t = fderivWithin ℝ f (strip T) (x, t) (0, 1) := by
  rw [pt_def]
  have h1 := contDiffOn_strip_hasDerivWithinAt_t hf (x := x) ht
  have h2 : HasDerivWithinAt (fun s ↦ f (x, s)) (fderivWithin ℝ f (strip T) (x, t) (0, 1))
      (Ici 0) t := by
    have hnhds : Iio T ∈ nhds t := Iio_mem_nhds ht.2
    have h3 : HasDerivWithinAt (fun s ↦ f (x, s)) (fderivWithin ℝ f (strip T) (x, t) (0, 1))
        (Ici 0 ∩ Iio T) t := by simpa [Ici_inter_Iio] using h1
    exact (hasDerivWithinAt_inter hnhds).mp h3
  exact h2.derivWithin (uniqueDiffOn_Ici 0 t ht.1)

/-- Temporal differentiability on `Ico 0 T` with derivative `pt f x t`. -/
theorem contDiffOn_strip_hasDerivWithinAt_pt {T : ℝ} {f : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f (strip T)) {x t : ℝ} (ht : t ∈ Ico 0 T) :
    HasDerivWithinAt (fun s ↦ f (x, s)) (pt f x t) (Ico 0 T) t := by
  rw [pt_eq_fderivWithin hf ht]
  exact contDiffOn_strip_hasDerivWithinAt_t hf ht

/-- Continuity of `px f` on `strip T` for `f ∈ C¹(strip T)`. -/
theorem continuousOn_px_strip {T : ℝ} {f : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f (strip T)) :
    ContinuousOn (fun p : ℝ × ℝ ↦ px f p.1 p.2) (strip T) := by
  have hcont : ContinuousOn (fun p : ℝ × ℝ ↦ fderivWithin ℝ f (strip T) p (1, 0)) (strip T) :=
    (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).continuous.comp_continuousOn
      (hf.continuousOn_fderivWithin (uniqueDiffOn_strip T) le_rfl)
  refine hcont.congr fun p hp ↦ ?_
  exact px_eq_fderivWithin hf (mem_strip_iff.mp hp)

/-- Continuity of `pt f` on `strip T` for `f ∈ C¹(strip T)`. -/
theorem continuousOn_pt_strip {T : ℝ} {f : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f (strip T)) :
    ContinuousOn (fun p : ℝ × ℝ ↦ pt f p.1 p.2) (strip T) := by
  have hcont : ContinuousOn (fun p : ℝ × ℝ ↦ fderivWithin ℝ f (strip T) p (0, 1)) (strip T) :=
    (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).continuous.comp_continuousOn
      (hf.continuousOn_fderivWithin (uniqueDiffOn_strip T) le_rfl)
  refine hcont.congr fun p hp ↦ ?_
  exact pt_eq_fderivWithin hf (mem_strip_iff.mp hp)

/-- Chain rule along a differentiable curve `t ↦ (γ(t), t)` inside `strip T`. -/
theorem hasDerivWithinAt_comp_curve_strip {T : ℝ} {f : ℝ × ℝ → ℝ} {γ : ℝ → ℝ} {I : Set ℝ}
    {v t : ℝ} (hf : ContDiffOn ℝ 1 f (strip T))
    (hI : I ⊆ Ico 0 T) (ht : t ∈ I) (hγ : HasDerivWithinAt γ v I t) :
    HasDerivWithinAt (fun s ↦ f (γ s, s)) (pt f (γ t) t + v * px f (γ t) t) I t := by
  have ht' : t ∈ Ico 0 T := hI ht
  have hmem : (γ t, t) ∈ strip T := mem_strip_iff.mpr ht'
  have hfd : HasFDerivWithinAt f (fderivWithin ℝ f (strip T) (γ t, t)) (strip T) (γ t, t) :=
    (hf.differentiableOn one_ne_zero (γ t, t) hmem).hasFDerivWithinAt
  have hcur : HasDerivWithinAt (fun s ↦ (γ s, s)) (v, 1) I t :=
    hγ.prodMk (hasDerivWithinAt_id t I)
  have hmaps : MapsTo (fun s ↦ (γ s, s)) I (strip T) := fun s hs ↦ mem_strip_iff.mpr (hI hs)
  have hcomp : HasDerivWithinAt (f ∘ fun s ↦ (γ s, s))
      (fderivWithin ℝ f (strip T) (γ t, t) (v, 1)) I t :=
    HasFDerivWithinAt.comp_hasDerivWithinAt (l := f) (f := fun s ↦ (γ s, s)) t hfd hcur hmaps
  have hdecomp : (v, (1 : ℝ)) = v • ((1 : ℝ), (0 : ℝ)) + ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  have heq : fderivWithin ℝ f (strip T) (γ t, t) (v, 1) =
      pt f (γ t) t + v * px f (γ t) t := by
    rw [hdecomp, map_add, map_smul, smul_eq_mul,
      ← px_eq_fderivWithin hf ht', ← pt_eq_fderivWithin hf ht', add_comm]
  simpa [Function.comp_def, heq] using hcomp

/-! ### Regularity and transport identities for `IsEulerSolution` -/

theorem IsEulerSolution.contDiffOn_phi {K γ α lam T : ℝ} {τ₀ u₀ : ℝ → ℝ} {τ u : ℝ × ℝ → ℝ}
    (h : IsEulerSolution K γ α lam T τ₀ u₀ τ u) :
    ContDiffOn ℝ 1 (fun p ↦ phiFun K γ (τ p)) (strip T) := by
  have hrpow : ContDiffOn ℝ 1 (fun p ↦ (τ p) ^ (-(γ - 1) / 2)) (strip T) :=
    h.contDiff_τ.rpow_const_of_ne fun p hp ↦ (h.pos_τ p.1 p.2 (mem_strip_iff.mp hp)).ne'
  simpa only [phiFun_apply] using
    (contDiffOn_const (c := 2 * Real.sqrt (K * γ) / (γ - 1))).mul hrpow

theorem IsEulerSolution.contDiffOn_soundSpeed {K γ α lam T : ℝ} {τ₀ u₀ : ℝ → ℝ}
    {τ u : ℝ × ℝ → ℝ} (h : IsEulerSolution K γ α lam T τ₀ u₀ τ u) :
    ContDiffOn ℝ 1 (fun p ↦ soundSpeed K γ (τ p)) (strip T) := by
  have hrpow : ContDiffOn ℝ 1 (fun p ↦ (τ p) ^ (-(γ + 1) / 2)) (strip T) :=
    h.contDiff_τ.rpow_const_of_ne fun p hp ↦ (h.pos_τ p.1 p.2 (mem_strip_iff.mp hp)).ne'
  simpa only [soundSpeed_apply] using
    (contDiffOn_const (c := Real.sqrt (K * γ))).mul hrpow

theorem IsEulerSolution.contDiffOn_riemannW {K γ α lam T : ℝ} {τ₀ u₀ : ℝ → ℝ}
    {τ u : ℝ × ℝ → ℝ} (h : IsEulerSolution K γ α lam T τ₀ u₀ τ u) :
    ContDiffOn ℝ 1 (riemannW K γ τ u) (strip T) := by
  rw [riemannW_def]
  exact h.contDiff_u.add h.contDiffOn_phi

theorem IsEulerSolution.contDiffOn_riemannZ {K γ α lam T : ℝ} {τ₀ u₀ : ℝ → ℝ}
    {τ u : ℝ × ℝ → ℝ} (h : IsEulerSolution K γ α lam T τ₀ u₀ τ u) :
    ContDiffOn ℝ 1 (riemannZ K γ τ u) (strip T) := by
  rw [riemannZ_def]
  exact h.contDiff_u.sub h.contDiffOn_phi

theorem IsEulerSolution.px_phi {K γ α lam T : ℝ} {τ₀ u₀ : ℝ → ℝ} {τ u : ℝ × ℝ → ℝ}
    (hγ : 1 < γ) (h : IsEulerSolution K γ α lam T τ₀ u₀ τ u) {x t : ℝ} (ht : t ∈ Ico 0 T) :
    px (fun q ↦ phiFun K γ (τ q)) x t = -soundSpeed K γ (τ (x, t)) * px τ x t := by
  rw [px_def]
  have hd : HasDerivAt (fun ξ ↦ phiFun K γ (τ (ξ, t)))
      (-soundSpeed K γ (τ (x, t)) * px τ x t) x :=
    (hasDerivAt_phiFun (K := K) hγ (h.pos_τ x t ht)).comp x
      (contDiffOn_strip_hasDerivAt_px h.contDiff_τ ht)
  exact hd.deriv

theorem IsEulerSolution.pt_phi {K γ α lam T : ℝ} {τ₀ u₀ : ℝ → ℝ} {τ u : ℝ × ℝ → ℝ}
    (hγ : 1 < γ) (h : IsEulerSolution K γ α lam T τ₀ u₀ τ u) {x t : ℝ} (ht : t ∈ Ico 0 T) :
    pt (fun q ↦ phiFun K γ (τ q)) x t = -soundSpeed K γ (τ (x, t)) * pt τ x t := by
  rw [pt_def]
  have hd : HasDerivWithinAt (fun s ↦ phiFun K γ (τ (x, s)))
      (-soundSpeed K γ (τ (x, t)) * pt τ x t) (Ico 0 T) t :=
    (hasDerivAt_phiFun (K := K) hγ (h.pos_τ x t ht)).comp_hasDerivWithinAt t
      (contDiffOn_strip_hasDerivWithinAt_pt h.contDiff_τ ht)
  have h1 : HasDerivWithinAt (fun s ↦ phiFun K γ (τ (x, s)))
      (-soundSpeed K γ (τ (x, t)) * pt τ x t) (Ici 0) t :=
    (hasDerivWithinAt_inter (Iio_mem_nhds ht.2)).mp (by simpa [Ici_inter_Iio] using hd)
  exact h1.derivWithin (uniqueDiffOn_Ici 0 t ht.1)

theorem IsEulerSolution.px_pressure {K γ α lam T : ℝ} {τ₀ u₀ : ℝ → ℝ} {τ u : ℝ × ℝ → ℝ}
    (hK : 0 < K) (hγ : 1 < γ) (h : IsEulerSolution K γ α lam T τ₀ u₀ τ u) {x t : ℝ}
    (ht : t ∈ Ico 0 T) :
    px (fun q ↦ pressure K γ (τ q)) x t =
      -(soundSpeed K γ (τ (x, t))) ^ 2 * px τ x t := by
  rw [px_def]
  have hd : HasDerivAt (fun ξ ↦ pressure K γ (τ (ξ, t)))
      (-(soundSpeed K γ (τ (x, t))) ^ 2 * px τ x t) x :=
    (hasDerivAt_pressure hK hγ (h.pos_τ x t ht)).comp x
      (contDiffOn_strip_hasDerivAt_px h.contDiff_τ ht)
  exact hd.deriv

theorem IsEulerSolution.px_riemannW {K γ α lam T : ℝ} {τ₀ u₀ : ℝ → ℝ} {τ u : ℝ × ℝ → ℝ}
    (h : IsEulerSolution K γ α lam T τ₀ u₀ τ u) {x t : ℝ} (ht : t ∈ Ico 0 T) :
    px (riemannW K γ τ u) x t = px u x t + px (fun q ↦ phiFun K γ (τ q)) x t := by
  rw [px_def]
  have hd : HasDerivAt (fun ξ ↦ riemannW K γ τ u (ξ, t))
      (px u x t + px (fun q ↦ phiFun K γ (τ q)) x t) x := by
    simpa only [riemannW_apply] using
      (contDiffOn_strip_hasDerivAt_px h.contDiff_u (x := x) ht).fun_add
        (contDiffOn_strip_hasDerivAt_px h.contDiffOn_phi (x := x) ht)
  exact hd.deriv

theorem IsEulerSolution.px_riemannZ {K γ α lam T : ℝ} {τ₀ u₀ : ℝ → ℝ} {τ u : ℝ × ℝ → ℝ}
    (h : IsEulerSolution K γ α lam T τ₀ u₀ τ u) {x t : ℝ} (ht : t ∈ Ico 0 T) :
    px (riemannZ K γ τ u) x t = px u x t - px (fun q ↦ phiFun K γ (τ q)) x t := by
  rw [px_def]
  have hd : HasDerivAt (fun ξ ↦ riemannZ K γ τ u (ξ, t))
      (px u x t - px (fun q ↦ phiFun K γ (τ q)) x t) x := by
    simpa only [riemannZ_apply] using
      (contDiffOn_strip_hasDerivAt_px h.contDiff_u (x := x) ht).fun_sub
        (contDiffOn_strip_hasDerivAt_px h.contDiffOn_phi (x := x) ht)
  exact hd.deriv

theorem IsEulerSolution.pt_riemannW {K γ α lam T : ℝ} {τ₀ u₀ : ℝ → ℝ} {τ u : ℝ × ℝ → ℝ}
    (h : IsEulerSolution K γ α lam T τ₀ u₀ τ u) {x t : ℝ} (ht : t ∈ Ico 0 T) :
    pt (riemannW K γ τ u) x t = pt u x t + pt (fun q ↦ phiFun K γ (τ q)) x t := by
  rw [pt_def]
  have hd : HasDerivWithinAt (fun s ↦ riemannW K γ τ u (x, s))
      (pt u x t + pt (fun q ↦ phiFun K γ (τ q)) x t) (Ico 0 T) t := by
    simpa only [riemannW_apply] using
      (contDiffOn_strip_hasDerivWithinAt_pt h.contDiff_u (x := x) ht).fun_add
        (contDiffOn_strip_hasDerivWithinAt_pt h.contDiffOn_phi (x := x) ht)
  have h1 : HasDerivWithinAt (fun s ↦ riemannW K γ τ u (x, s))
      (pt u x t + pt (fun q ↦ phiFun K γ (τ q)) x t) (Ici 0) t :=
    (hasDerivWithinAt_inter (Iio_mem_nhds ht.2)).mp (by simpa [Ici_inter_Iio] using hd)
  exact h1.derivWithin (uniqueDiffOn_Ici 0 t ht.1)

theorem IsEulerSolution.pt_riemannZ {K γ α lam T : ℝ} {τ₀ u₀ : ℝ → ℝ} {τ u : ℝ × ℝ → ℝ}
    (h : IsEulerSolution K γ α lam T τ₀ u₀ τ u) {x t : ℝ} (ht : t ∈ Ico 0 T) :
    pt (riemannZ K γ τ u) x t = pt u x t - pt (fun q ↦ phiFun K γ (τ q)) x t := by
  rw [pt_def]
  have hd : HasDerivWithinAt (fun s ↦ riemannZ K γ τ u (x, s))
      (pt u x t - pt (fun q ↦ phiFun K γ (τ q)) x t) (Ico 0 T) t := by
    simpa only [riemannZ_apply] using
      (contDiffOn_strip_hasDerivWithinAt_pt h.contDiff_u (x := x) ht).fun_sub
        (contDiffOn_strip_hasDerivWithinAt_pt h.contDiffOn_phi (x := x) ht)
  have h1 : HasDerivWithinAt (fun s ↦ riemannZ K γ τ u (x, s))
      (pt u x t - pt (fun q ↦ phiFun K γ (τ q)) x t) (Ici 0) t :=
    (hasDerivWithinAt_inter (Iio_mem_nhds ht.2)).mp (by simpa [Ici_inter_Iio] using hd)
  exact h1.derivWithin (uniqueDiffOn_Ici 0 t ht.1)

theorem IsEulerSolution.px_soundSpeed {K γ α lam T : ℝ} {τ₀ u₀ : ℝ → ℝ} {τ u : ℝ × ℝ → ℝ}
    (hK : 0 < K) (hγ : 1 < γ) (h : IsEulerSolution K γ α lam T τ₀ u₀ τ u) {x t : ℝ}
    (ht : t ∈ Ico 0 T) :
    px (fun q ↦ soundSpeed K γ (τ q)) x t =
      kD K γ (phiFun K γ (τ (x, t))) *
        (px (riemannW K γ τ u) x t - px (riemannZ K γ τ u) x t) := by
  have hd : HasDerivAt (fun ξ ↦ soundSpeed K γ (τ (ξ, t)))
      (-2 * soundSpeed K γ (τ (x, t)) * kD K γ (phiFun K γ (τ (x, t))) * px τ x t) x :=
    (hasDerivAt_soundSpeed hK hγ (h.pos_τ x t ht)).comp x
      (contDiffOn_strip_hasDerivAt_px h.contDiff_τ ht)
  rw [px_def, hd.deriv, h.px_riemannW ht, h.px_riemannZ ht, h.px_phi hγ ht]
  ring

/-- Transport equation for the forward Riemann invariant `w' = -(α/(2(1+t)^λ))(z + w)` (eq. 1.5). -/
theorem IsEulerSolution.riemannW_transport {K γ α lam T : ℝ} {τ₀ u₀ : ℝ → ℝ} {τ u : ℝ × ℝ → ℝ}
    (hK : 0 < K) (hγ : 1 < γ) (h : IsEulerSolution K γ α lam T τ₀ u₀ τ u) {x t : ℝ}
    (ht : t ∈ Ico 0 T) :
    pt (riemannW K γ τ u) x t + soundSpeed K γ (τ (x, t)) * px (riemannW K γ τ u) x t =
      -(damping α lam t / 2) * (riemannZ K γ τ u (x, t) + riemannW K γ τ u (x, t)) := by
  have hm := h.eq_mass x t ht
  have hmom := h.eq_mom x t ht
  rw [h.px_pressure hK hγ ht] at hmom
  rw [h.pt_riemannW ht, h.px_riemannW ht, h.pt_phi hγ ht, h.px_phi hγ ht,
    riemannZ_apply, riemannW_apply]
  linear_combination hmom - soundSpeed K γ (τ (x, t)) * hm

/-- Transport equation for the backward Riemann invariant `z` (eq. 1.5). -/
theorem IsEulerSolution.riemannZ_transport {K γ α lam T : ℝ} {τ₀ u₀ : ℝ → ℝ} {τ u : ℝ × ℝ → ℝ}
    (hK : 0 < K) (hγ : 1 < γ) (h : IsEulerSolution K γ α lam T τ₀ u₀ τ u) {x t : ℝ}
    (ht : t ∈ Ico 0 T) :
    pt (riemannZ K γ τ u) x t - soundSpeed K γ (τ (x, t)) * px (riemannZ K γ τ u) x t =
      -(damping α lam t / 2) * (riemannZ K γ τ u (x, t) + riemannW K γ τ u (x, t)) := by
  have hm := h.eq_mass x t ht
  have hmom := h.eq_mom x t ht
  rw [h.px_pressure hK hγ ht] at hmom
  rw [h.pt_riemannZ ht, h.px_riemannZ ht, h.pt_phi hγ ht, h.px_phi hγ ht,
    riemannZ_apply, riemannW_apply]
  linear_combination hmom + soundSpeed K γ (τ (x, t)) * hm

/-- Forward characteristic derivative of `φ`: `φ' = -c z_x` (eq. 4.8-1). -/
theorem IsEulerSolution.phi_fwd_eq {K γ α lam T : ℝ} {τ₀ u₀ : ℝ → ℝ} {τ u : ℝ × ℝ → ℝ}
    (hγ : 1 < γ) (h : IsEulerSolution K γ α lam T τ₀ u₀ τ u) {x t : ℝ} (ht : t ∈ Ico 0 T) :
    pt (fun q ↦ phiFun K γ (τ q)) x t +
      soundSpeed K γ (τ (x, t)) * px (fun q ↦ phiFun K γ (τ q)) x t =
      -soundSpeed K γ (τ (x, t)) * px (riemannZ K γ τ u) x t := by
  have hm := h.eq_mass x t ht
  rw [h.pt_phi hγ ht, h.px_riemannZ ht]
  linear_combination -soundSpeed K γ (τ (x, t)) * hm

/-- Backward characteristic derivative of `φ`: `φ^` = `-c w_x` (eq. 4.8-1). -/
theorem IsEulerSolution.phi_bwd_eq {K γ α lam T : ℝ} {τ₀ u₀ : ℝ → ℝ} {τ u : ℝ × ℝ → ℝ}
    (hγ : 1 < γ) (h : IsEulerSolution K γ α lam T τ₀ u₀ τ u) {x t : ℝ} (ht : t ∈ Ico 0 T) :
    pt (fun q ↦ phiFun K γ (τ q)) x t -
      soundSpeed K γ (τ (x, t)) * px (fun q ↦ phiFun K γ (τ q)) x t =
      -soundSpeed K γ (τ (x, t)) * px (riemannW K γ τ u) x t := by
  have hm := h.eq_mass x t ht
  rw [h.pt_phi hγ ht, h.px_riemannW ht]
  linear_combination -soundSpeed K γ (τ (x, t)) * hm

/-- Forward characteristic derivative of `τ`: `τ' = z_x` (eq. 4.8-1). -/
theorem IsEulerSolution.tau_fwd_eq {K γ α lam T : ℝ} {τ₀ u₀ : ℝ → ℝ} {τ u : ℝ × ℝ → ℝ}
    (hγ : 1 < γ) (h : IsEulerSolution K γ α lam T τ₀ u₀ τ u) {x t : ℝ} (ht : t ∈ Ico 0 T) :
    pt τ x t + soundSpeed K γ (τ (x, t)) * px τ x t = px (riemannZ K γ τ u) x t := by
  have hm := h.eq_mass x t ht
  rw [h.px_riemannZ ht, h.px_phi hγ ht]
  linear_combination hm

/-- Backward characteristic derivative of `τ`: `τ^` = `w_x` (eq. 4.8-1). -/
theorem IsEulerSolution.tau_bwd_eq {K γ α lam T : ℝ} {τ₀ u₀ : ℝ → ℝ} {τ u : ℝ × ℝ → ℝ}
    (hγ : 1 < γ) (h : IsEulerSolution K γ α lam T τ₀ u₀ τ u) {x t : ℝ} (ht : t ∈ Ico 0 T) :
    pt τ x t - soundSpeed K γ (τ (x, t)) * px τ x t = px (riemannW K γ τ u) x t := by
  have hm := h.eq_mass x t ht
  rw [h.px_riemannW ht, h.px_phi hγ ht]
  linear_combination hm

end Papers.arxiv_2201_07957

end
