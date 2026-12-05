module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Etera R. Livine, "Quantum Uncertainty as an
   Intrinsic Clock", arXiv:2212.09442 (v1), https://arxiv.org/abs/2212.09442, DOI:
   https://doi.org/10.1088/1751-8121/ad06fc. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2212_09442.Defs
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Time Reparametrizations, Schwarzian Action Invariance, and Synchronizing Clocks

Formalization of Sections 1 and 2 of Etera R. Livine's *"Quantum Uncertainty as an Intrinsic
Clock"* (`arXiv:2212.09442v1`), with the Section 2 Jacobian Schwarzian sign correction.

## Main declarations

* Reparametrization calculus: `schwarzian_eq_log_deriv`, `deriv_reparamPos`,
  `deriv_deriv_reparamPos`, `harmonicAction_reparamPos`.
* EOM equivalence & symmetries: `isHillLinearSolOn_reparamPos_iff`,
  `schwarzian_eq_zero_iff_moebius`, `sl2Moebius`, `sl2Moebius_def`, `sl2Moebius_apply`,
  `sl2Moebius_one`, `sl2Moebius_mul`, `sl2_conjugation_invariance`, `sl2_conjugation_mul`.
* Erratum 1 & synchronizing clocks: `erratum_synchro_counterexample`,
  `half_schwarzian_eq_jac_deriv`, `synchro_schwarzian_eq`, `isErmakovSolOn_inv_sqrt_iff`,
  `isErmakovSolOn_inv_sqrt_deriv_iff`, `hasDerivAt_synchroClock`, `deriv_synchroClock`,
  `synchroClock_autonomisation`, `synchroClock_sqrt_one_add_sq_witness`.

## Source correspondence & errata

* Section 1 (`QuantumUncertainty-reboot.tex:239-335`) & Section 2 (`340-396`).
* Erratum 1 (`eqn:synchro`, `QuantumUncertainty-reboot.tex:350`): the source writes `+` instead of
  `-` on `3 * h'^2 / (4 * h^2)` in `(1 / 2) * Schw[f]`; `erratum_synchro_counterexample` refutes
  the `+` sign under standard Lean axioms and `half_schwarzian_eq_jac_deriv` /
  `synchro_schwarzian_eq` / `isErmakovSolOn_inv_sqrt_iff` prove the sharp `-` form.
-/

public section

namespace Papers.arxiv_2212_09442

open Filter Topology Set MeasureTheory intervalIntegral PaperLib

/-! ### 1. Schwarzian Logarithmic-Derivative Identity and Reparametrization Calculus -/

private lemma contDiffAt_deriv_two {f : ℝ → ℝ} {t : ℝ} (hf : ContDiffAt ℝ 3 f t) :
    ContDiffAt ℝ 2 (deriv f) t := hf.derivWithin (by norm_num)

private lemma hasDerivAt_log_deriv_nhds {f : ℝ → ℝ} {t : ℝ}
    (hf : ContDiffAt ℝ 3 f t) (hpos : 0 < deriv f t) :
    ∀ᶠ y in 𝓝 t, HasDerivAt (Real.log ∘ deriv f) (deriv (deriv f) y / deriv f y) y := by
  have hdf := contDiffAt_deriv_two hf
  filter_upwards [hdf.eventually (by norm_num), hdf.continuousAt.eventually_ne hpos.ne'] with
    y hdy hy_ne
  exact (hdy.differentiableAt (by norm_num)).hasDerivAt.log hy_ne

private lemma deriv_log_deriv_apply {f : ℝ → ℝ} {t : ℝ}
    (hf : ContDiffAt ℝ 3 f t) (hpos : 0 < deriv f t) :
    deriv (Real.log ∘ deriv f) t = deriv (deriv f) t / deriv f t :=
  (hasDerivAt_log_deriv_nhds hf hpos).self_of_nhds.deriv

private lemma hasDerivAt_deriv_log_deriv {f : ℝ → ℝ} {t : ℝ}
    (hf : ContDiffAt ℝ 3 f t) (hpos : 0 < deriv f t) :
    HasDerivAt (deriv (Real.log ∘ deriv f))
      ((deriv (deriv (deriv f)) t * deriv f t - deriv (deriv f) t ^ 2) / (deriv f t) ^ 2) t := by
  have hdf := contDiffAt_deriv_two hf
  have hddf := hdf.derivWithin (m := 1) (by norm_num)
  have hev : deriv (Real.log ∘ deriv f) =ᶠ[𝓝 t] fun y ↦ deriv (deriv f) y / deriv f y :=
    (hasDerivAt_log_deriv_nhds hf hpos).mono fun _ hy ↦ hy.deriv
  exact (((hddf.differentiableAt (by norm_num)).hasDerivAt.fun_div
    (hdf.differentiableAt (by norm_num)).hasDerivAt hpos.ne').congr_of_eventuallyEq
    hev).congr_deriv (by ring)

/-- The Schwarzian derivative expressed in terms of the logarithmic derivative `Real.log ∘ deriv f`
whenever `f` is `C^3` at `t` with `0 < deriv f t`. -/
theorem schwarzian_eq_log_deriv {f : ℝ → ℝ} {t : ℝ}
    (hf : ContDiffAt ℝ 3 f t) (hpos : 0 < deriv f t) :
    Dynamics.schwarzian f t =
      iteratedDeriv 2 (Real.log ∘ deriv f) t -
        (1 / 2 : ℝ) * (deriv (Real.log ∘ deriv f) t) ^ 2 := by
  simp only [Dynamics.schwarzian_def, iteratedDeriv_succ, iteratedDeriv_zero,
    (hasDerivAt_deriv_log_deriv hf hpos).deriv, deriv_log_deriv_apply hf hpos]
  field_simp [hpos.ne']; ring

private lemma rightInvOn_of_bijOn_leftInvOn {f f_inv : ℝ → ℝ} {I J : Set ℝ}
    (hbij : Set.BijOn f I J) (hleft : Set.LeftInvOn f_inv f I) :
    Set.RightInvOn f_inv f J := fun _ hs ↦ by
  obtain ⟨t, ht, rfl⟩ := hbij.surjOn hs; rw [hleft ht]

private lemma mapsTo_of_bijOn_leftInvOn {f f_inv : ℝ → ℝ} {I J : Set ℝ}
    (hbij : Set.BijOn f I J) (hleft : Set.LeftInvOn f_inv f I) :
    Set.MapsTo f_inv J I := fun _ hs ↦ by
  obtain ⟨t, ht, rfl⟩ := hbij.surjOn hs; rwa [hleft ht]

private lemma local_inv_facts {I : Set ℝ} {f f_inv : ℝ → ℝ} {t : ℝ}
    (hI : IsOpen I) (hf : ContDiffOn ℝ 3 f I) (hderiv : ∀ x ∈ I, deriv f x ≠ 0)
    (hleft : Set.LeftInvOn f_inv f I) (ht : t ∈ I) :
    ContDiffAt ℝ 3 f_inv (f t) ∧ (∀ᶠ y in 𝓝 (f t), f (f_inv y) = y) ∧
      (∀ᶠ y in 𝓝 (f t), f_inv y ∈ I) ∧ HasDerivAt f_inv (deriv f t)⁻¹ (f t) := by
  have hft := hf.contDiffAt (hI.mem_nhds ht)
  have hs := hft.hasStrictDerivAt_deriv (by norm_num)
  have hev_left : ∀ᶠ x in 𝓝 t, f_inv (f x) = x :=
    Filter.eventually_of_mem (hI.mem_nhds ht) fun _ hx ↦ hleft hx
  have hev_loc : ∀ᶠ y in 𝓝 (f t), f_inv y = hs.localInverse f (deriv f t) t (hderiv t ht) y :=
    (hs.hasStrictFDerivAt_equiv (hderiv t ht)).localInverse_unique hev_left
  let φ := (hs.hasStrictFDerivAt_equiv (hderiv t ht)).toOpenPartialHomeomorph f
  have hcd_symm : ContDiffAt ℝ 3 φ.symm (f t) := by
    have hsymm_eq : φ.symm (f t) = t :=
      (hs.hasStrictFDerivAt_equiv (hderiv t ht)).localInverse_apply_image
    refine φ.contDiffAt_symm_deriv (hderiv t ht)
      (hs.hasStrictFDerivAt_equiv (hderiv t ht)).image_mem_toOpenPartialHomeomorph_target ?_ ?_
    · rw [hsymm_eq]; convert hs.hasDerivAt; rfl
    · rw [hsymm_eq]; convert hft; rfl
  have hcd_inv := hcd_symm.congr_of_eventuallyEq hev_loc
  exact ⟨hcd_inv, (hev_loc.and (hs.eventually_right_inverse (hderiv t ht))).mono
      fun _ ⟨h1, h2⟩ ↦ h1.symm ▸ h2,
    hcd_inv.continuousAt.preimage_mem_nhds (by rw [hleft ht]; exact hI.mem_nhds ht),
    (hs.to_local_left_inverse (hderiv t ht) hev_left).hasDerivAt⟩

private lemma isOpen_image_of_contDiffOn {I J : Set ℝ} {f : ℝ → ℝ}
    (hI : IsOpen I) (hf : ContDiffOn ℝ 3 f I) (hderiv : ∀ x ∈ I, deriv f x ≠ 0)
    (hbij : Set.BijOn f I J) : IsOpen J := by
  rw [isOpen_iff_mem_nhds]; intro s hs
  obtain ⟨t, ht, rfl⟩ := hbij.surjOn hs
  have hmem : f '' I ∈ Filter.map f (𝓝 t) := Filter.image_mem_map (hI.mem_nhds ht)
  rw [((hf.contDiffAt (hI.mem_nhds ht)).hasStrictDerivAt_deriv (by norm_num)).map_nhds_eq
    (hderiv t ht)] at hmem
  exact Filter.mem_of_superset hmem (hbij.image_eq ▸ Subset.rfl)

private lemma hasDerivAt_inv_sqrt_at {h : ℝ → ℝ} {t : ℝ}
    (hh : DifferentiableAt ℝ h t) (hpos : 0 < h t) :
    HasDerivAt (fun x ↦ (Real.sqrt (h x))⁻¹) (-(deriv h t) / (2 * h t * Real.sqrt (h t))) t := by
  have hsq : HasDerivAt (fun x ↦ Real.sqrt (h x)) (deriv h t / (2 * Real.sqrt (h t))) t := by
    simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hh.hasDerivAt.sqrt hpos.ne'
  refine (hsq.inv (Real.sqrt_pos.mpr hpos).ne').congr_deriv ?_
  field_simp [(Real.sqrt_pos.mpr hpos).ne', hpos.ne']; rw [Real.sq_sqrt hpos.le]

private lemma deriv_deriv_inv_sqrt_at {I : Set ℝ} {h : ℝ → ℝ} {t : ℝ}
    (hI : IsOpen I) (hh : ContDiffOn ℝ 2 h I) (hpos : ∀ x ∈ I, 0 < h x) (ht : t ∈ I) :
    DifferentiableAt ℝ (fun x ↦ (Real.sqrt (h x))⁻¹) t ∧
      DifferentiableAt ℝ (deriv (fun x ↦ (Real.sqrt (h x))⁻¹)) t ∧
      deriv (deriv (fun x ↦ (Real.sqrt (h x))⁻¹)) t =
        (Real.sqrt (h t))⁻¹ *
          (3 * (deriv h t) ^ 2 / (4 * (h t) ^ 2) - deriv (deriv h) t / (2 * h t)) := by
  have hht := hh.contDiffAt (hI.mem_nhds ht)
  have hd1 := hasDerivAt_inv_sqrt_at (hht.differentiableAt (by norm_num)) (hpos t ht)
  have hev : deriv (fun x ↦ (Real.sqrt (h x))⁻¹) =ᶠ[𝓝 t]
      fun x ↦ -(deriv h x) / (2 * h x * Real.sqrt (h x)) := by
    filter_upwards [Filter.eventually_of_mem (hI.mem_nhds ht) fun _ hx ↦ hx] with x hx
    exact (hasDerivAt_inv_sqrt_at ((hh.contDiffAt (hI.mem_nhds hx)).differentiableAt
      (by norm_num)) (hpos x hx)).deriv
  have hsq : HasDerivAt (fun x ↦ Real.sqrt (h x)) (deriv h t / (2 * Real.sqrt (h t))) t := by
    simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using
      ((hht.differentiableAt (by norm_num)).hasDerivAt).sqrt (hpos t ht).ne'
  have hden_ne : 2 * h t * Real.sqrt (h t) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (hpos t ht).ne') (Real.sqrt_pos.mpr (hpos t ht)).ne'
  have hden := ((hht.differentiableAt (by norm_num)).hasDerivAt.const_mul 2).fun_mul hsq
  have hd2 := (((hht.derivWithin (m := 1) (by norm_num)).differentiableAt
    (by norm_num)).hasDerivAt.neg.fun_div hden hden_ne).congr_of_eventuallyEq hev
  refine ⟨hd1.differentiableAt, hd2.differentiableAt, ?_⟩
  rw [hd2.deriv]
  field_simp [(Real.sqrt_pos.mpr (hpos t ht)).ne', (hpos t ht).ne', hden_ne]
  simp only [Pi.neg_apply, Real.sq_sqrt (hpos t ht).le]; ring

private lemma hasDerivAt_reparamPos_at {I : Set ℝ} {f f_inv q : ℝ → ℝ} {x : ℝ}
    (hI : IsOpen I) (hf : ContDiffOn ℝ 3 f I) (hpos : ∀ z ∈ I, 0 < deriv f z)
    (hleft : Set.LeftInvOn f_inv f I) (hx : x ∈ I) (hq : DifferentiableAt ℝ q x) :
    HasDerivAt (reparamPos f f_inv q)
      ((Real.sqrt (deriv f x))⁻¹ *
        (deriv q x + (1 / 2 : ℝ) * deriv (Real.log ∘ deriv f) x * q x)) (f x) := by
  obtain ⟨_, _, _, hd_inv⟩ := local_inv_facts hI hf (fun z hz ↦ (hpos z hz).ne') hleft hx
  have hfx := hf.contDiffAt (hI.mem_nhds hx)
  have hsqrt_df : HasDerivAt (fun z ↦ Real.sqrt (deriv f z))
      (deriv (deriv f) x / (2 * Real.sqrt (deriv f x))) x := by
    simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using
      (((contDiffAt_deriv_two hfx).differentiableAt (by norm_num)).hasDerivAt).sqrt
        (hpos x hx).ne'
  have h1 := HasDerivAt.comp (f x) (by simpa only [hleft hx] using hsqrt_df) hd_inv
  have h2 := HasDerivAt.comp (f x) (by simpa only [hleft hx] using hq.hasDerivAt) hd_inv
  refine ((h1.fun_mul h2).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ by
    simp only [Function.comp_apply, reparamPos_apply])).congr_deriv ?_
  simp only [Function.comp_apply, hleft hx, deriv_log_deriv_apply hfx (hpos x hx)]
  field_simp [(Real.sqrt_pos.mpr (hpos x hx)).ne', (hpos x hx).ne']
  rw [Real.sq_sqrt (hpos x hx).le]; ring

/-- First derivative of a conformally reparametrized trajectory `reparamPos f f_inv q` at `f t`.
-/
theorem deriv_reparamPos {I : Set ℝ} {f f_inv q : ℝ → ℝ} {t : ℝ}
    (hI : IsOpen I) (hf : ContDiffOn ℝ 3 f I) (hpos : ∀ x ∈ I, 0 < deriv f x)
    (hleft : Set.LeftInvOn f_inv f I) (ht : t ∈ I) (hq : DifferentiableAt ℝ q t) :
    DifferentiableAt ℝ (reparamPos f f_inv q) (f t) ∧
      deriv (reparamPos f f_inv q) (f t) =
        (Real.sqrt (deriv f t))⁻¹ *
          (deriv q t + (1 / 2 : ℝ) * deriv (Real.log ∘ deriv f) t * q t) :=
  let hd := hasDerivAt_reparamPos_at hI hf hpos hleft ht hq
  ⟨hd.differentiableAt, hd.deriv⟩

private lemma rpow_neg_three_halves_eq {x : ℝ} (hx : 0 < x) :
    x ^ (-3 / 2 : ℝ) = (x * Real.sqrt x)⁻¹ := by
  rw [show (-3 / 2 : ℝ) = -((1 : ℝ) + 1 / 2) by norm_num, Real.rpow_neg hx.le,
    Real.rpow_add hx, Real.rpow_one, ← Real.sqrt_eq_rpow]

/-- Second derivative transformation law for `reparamPos f f_inv q` at `f t` along a `C^3`
reparametrization `f` with `0 < deriv f` on open `I`. -/
theorem deriv_deriv_reparamPos {I : Set ℝ} {f f_inv q : ℝ → ℝ} {t : ℝ}
    (hI : IsOpen I) (hf : ContDiffOn ℝ 3 f I) (hpos : ∀ x ∈ I, 0 < deriv f x)
    (hleft : Set.LeftInvOn f_inv f I) (ht : t ∈ I)
    (hq : ∀ x ∈ I, DifferentiableAt ℝ q x) (hq' : DifferentiableAt ℝ (deriv q) t) :
    DifferentiableAt ℝ (reparamPos f f_inv q) (f t) ∧
      DifferentiableAt ℝ (deriv (reparamPos f f_inv q)) (f t) ∧
      deriv (deriv (reparamPos f f_inv q)) (f t) =
        (deriv f t) ^ (-3 / 2 : ℝ) *
          (deriv (deriv q) t + (1 / 2 : ℝ) * Dynamics.schwarzian f t * q t) := by
  obtain ⟨_, hev_right, hev_mem, hd_inv⟩ :=
    local_inv_facts hI hf (fun x hx ↦ (hpos x hx).ne') hleft ht
  let Φ : ℝ → ℝ := fun x ↦
    (Real.sqrt (deriv f x))⁻¹ * (deriv q x + (1 / 2 : ℝ) * deriv (Real.log ∘ deriv f) x * q x)
  have hev_deriv : deriv (reparamPos f f_inv q) =ᶠ[𝓝 (f t)] (Φ ∘ f_inv) := by
    filter_upwards [hev_right, hev_mem] with s hfs hs
    simpa only [Φ, Function.comp_apply, hfs] using
      (hasDerivAt_reparamPos_at hI hf hpos hleft hs (hq (f_inv s) hs)).deriv
  have hft := hf.contDiffAt (hI.mem_nhds ht)
  have hΦ : HasDerivAt Φ _ t :=
    (hasDerivAt_inv_sqrt_at ((contDiffAt_deriv_two hft).differentiableAt (by norm_num))
      (hpos t ht)).fun_mul (hq'.hasDerivAt.fun_add
        (((hasDerivAt_deriv_log_deriv hft (hpos t ht)).const_mul (1 / 2 : ℝ)).fun_mul
          (hq t ht).hasDerivAt))
  have hcomp := (HasDerivAt.comp (f t) (by simpa only [hleft ht] using hΦ)
    hd_inv).congr_of_eventuallyEq hev_deriv
  refine ⟨(hasDerivAt_reparamPos_at hI hf hpos hleft ht (hq t ht)).differentiableAt,
    hcomp.differentiableAt, ?_⟩
  rw [hcomp.deriv, deriv_log_deriv_apply hft (hpos t ht),
    rpow_neg_three_halves_eq (hpos t ht), Dynamics.schwarzian_def]
  simp only [iteratedDeriv_succ, iteratedDeriv_zero]
  field_simp [(Real.sqrt_pos.mpr (hpos t ht)).ne', (hpos t ht).ne']; ring

/-- Action transformation law under conformal time reparametrization `reparamPos`:
the reparametrized harmonic action equals the original harmonic action plus the boundary term
`(m / 4) * (q(t₁)² (ln f')'(t₁) - q(t₀)² (ln f')'(t₀))`. -/
theorem harmonicAction_reparamPos {I J : Set ℝ} {f f_inv q ω ω_tilde : ℝ → ℝ} {m t₀ t₁ : ℝ}
    (hI : IsOpen I) (hf : ContDiffOn ℝ 3 f I) (hpos : ∀ t ∈ I, 0 < deriv f t)
    (hbij : Set.BijOn f I J) (hleft : Set.LeftInvOn f_inv f I)
    (hq : ContDiffOn ℝ 1 q I) (hω_tilde : ContinuousOn ω_tilde J)
    (hω : ∀ t ∈ I,
      ω t ^ 2 = deriv f t ^ 2 * ω_tilde (f t) ^ 2 + (1 / 2 : ℝ) * Dynamics.schwarzian f t)
    (ht₀₁ : t₀ ≤ t₁) (htI : Set.Icc t₀ t₁ ⊆ I) :
    harmonicAction m ω_tilde (reparamPos f f_inv q) (f t₀) (f t₁) =
      harmonicAction m ω q t₀ t₁ +
        (m / 4) * (q t₁ ^ 2 * deriv (Real.log ∘ deriv f) t₁ -
          q t₀ ^ 2 * deriv (Real.log ∘ deriv f) t₀) := by
  have huIcc : Set.uIcc t₀ t₁ ⊆ I := by simpa [Set.uIcc_of_le ht₀₁] using htI
  have hmaps_inv := mapsTo_of_bijOn_leftInvOn hbij hleft
  have hright := rightInvOn_of_bijOn_leftInvOn hbij hleft
  have hf1 := hf.deriv_of_isOpen hI (m := 2) (by norm_num)
  have hf2 := hf1.deriv_of_isOpen hI (m := 1) (by norm_num)
  have hdf_cont := hf1.continuousOn
  have hddf_cont := hf2.continuousOn
  have hdddf_cont := hf2.continuousOn_deriv_of_isOpen hI (by norm_num)
  have hq_cont := hq.continuousOn
  have hdq_cont := hq.continuousOn_deriv_of_isOpen hI (by norm_num)
  have hinv_cont : ContinuousOn f_inv J := fun s hs ↦ by
    obtain ⟨hcd_inv, _⟩ := local_inv_facts hI hf (fun x hx ↦ (hpos x hx).ne') hleft (hmaps_inv hs)
    exact (hright hs ▸ hcd_inv).continuousAt.continuousWithinAt
  have hq_tilde_cont : ContinuousOn (reparamPos f f_inv q) J :=
    (((hdf_cont.comp hinv_cont hmaps_inv).sqrt).mul (hq_cont.comp hinv_cont hmaps_inv)).congr
      fun _ _ ↦ by simp [reparamPos_apply]
  have hdq_tilde_cont : ContinuousOn (deriv (reparamPos f f_inv q)) J := by
    refine ContinuousOn.congr (f := fun s ↦ (Real.sqrt (deriv f (f_inv s)))⁻¹ *
        (deriv q (f_inv s) + (1 / 2 : ℝ) * (deriv (deriv f) (f_inv s) / deriv f (f_inv s)) *
          q (f_inv s))) ?_ fun s hs ↦ ?_
    · exact ((hdf_cont.comp hinv_cont hmaps_inv).sqrt.inv₀ fun s hs ↦
          (Real.sqrt_pos.mpr (hpos _ (hmaps_inv hs))).ne').mul
        ((hdq_cont.comp hinv_cont hmaps_inv).add
          ((continuousOn_const.mul ((hddf_cont.comp hinv_cont hmaps_inv).div
            (hdf_cont.comp hinv_cont hmaps_inv)
            fun s hs ↦ (hpos _ (hmaps_inv hs)).ne')).mul (hq_cont.comp hinv_cont hmaps_inv)))
    · have hts := hmaps_inv hs
      have hder := hasDerivAt_reparamPos_at hI hf hpos hleft hts
        ((hq.differentiableOn (by norm_num) _ hts).differentiableAt (hI.mem_nhds hts))
      rw [hright hs] at hder
      rw [hder.deriv, deriv_log_deriv_apply (hf.contDiffAt (hI.mem_nhds hts)) (hpos _ hts)]
  have hg_cont : ContinuousOn (fun s ↦ harmonicLagrangian m ω_tilde s
      (reparamPos f f_inv q s) (deriv (reparamPos f f_inv q) s)) (f '' Set.uIcc t₀ t₁) :=
    ((((continuousOn_const (c := (1 / 2 : ℝ) * m)).mul (hdq_tilde_cont.pow 2)).sub
      (((continuousOn_const (c := (1 / 2 : ℝ) * m)).mul (hω_tilde.pow 2)).mul
        (hq_tilde_cont.pow 2))).congr fun _ _ ↦ by simp [harmonicLagrangian_apply]).mono
      (hbij.mapsTo.mono huIcc Subset.rfl |>.image_subset)
  have hcov : harmonicAction m ω_tilde (reparamPos f f_inv q) (f t₀) (f t₁) =
      ∫ t in t₀..t₁, harmonicLagrangian m ω_tilde (f t) (reparamPos f f_inv q (f t))
        (deriv (reparamPos f f_inv q) (f t)) * deriv f t := by
    rw [harmonicAction_apply]
    exact (intervalIntegral.integral_comp_mul_deriv' (fun t ht ↦ ((hf.contDiffAt
      (hI.mem_nhds (huIcc ht))).differentiableAt (by norm_num)).hasDerivAt)
      (hdf_cont.mono huIcc) hg_cont).symm
  let B : ℝ → ℝ := fun t ↦ (m / 4) * (q t ^ 2 * deriv (Real.log ∘ deriv f) t)
  let B' : ℝ → ℝ := fun t ↦ (m / 4) *
    (2 * q t * deriv q t * deriv (Real.log ∘ deriv f) t + q t ^ 2 *
      ((deriv (deriv (deriv f)) t * deriv f t - deriv (deriv f) t ^ 2) / deriv f t ^ 2))
  have hB_deriv : ∀ t ∈ Set.uIcc t₀ t₁, HasDerivAt B (B' t) t := fun t ht ↦ by
    have hq_at := ((hq.differentiableOn (by norm_num) _ (huIcc ht)).differentiableAt
      (hI.mem_nhds (huIcc ht))).hasDerivAt
    have hq2 : HasDerivAt (fun x ↦ q x ^ 2) (2 * q t * deriv q t) t := by
      simpa [mul_comm, mul_left_comm, mul_assoc] using hq_at.fun_pow 2
    exact ((hq2.fun_mul (hasDerivAt_deriv_log_deriv (hf.contDiffAt (hI.mem_nhds (huIcc ht)))
      (hpos t (huIcc ht)))).const_mul (m / 4)).congr_deriv (by simp only [B'])
  have hintegrand : ∀ t ∈ Set.uIcc t₀ t₁,
      harmonicLagrangian m ω_tilde (f t) (reparamPos f f_inv q (f t))
        (deriv (reparamPos f f_inv q) (f t)) * deriv f t =
        harmonicLagrangian m ω t (q t) (deriv q t) + B' t := fun t ht ↦ by
    have htI_t := huIcc ht; have hft := hf.contDiffAt (hI.mem_nhds htI_t)
    have hder := hasDerivAt_reparamPos_at hI hf hpos hleft htI_t
      ((hq.differentiableOn (by norm_num) _ htI_t).differentiableAt (hI.mem_nhds htI_t))
    simp only [harmonicLagrangian_apply, reparamPos_apply, hleft htI_t, hder.deriv, B']
    have hsq_sq : Real.sqrt (deriv f t) ^ 2 = deriv f t := Real.sq_sqrt (hpos t htI_t).le
    have hsq_pow4 : Real.sqrt (deriv f t) ^ 4 = deriv f t ^ 2 := by
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hsq_sq]
    have hd2 : iteratedDeriv 2 (Real.log ∘ deriv f) t =
        (deriv (deriv (deriv f)) t * deriv f t - deriv (deriv f) t ^ 2) / deriv f t ^ 2 := by
      simpa only [iteratedDeriv_succ, iteratedDeriv_zero] using
        (hasDerivAt_deriv_log_deriv hft (hpos t htI_t)).deriv
    rw [hω t htI_t, schwarzian_eq_log_deriv hft (hpos t htI_t), hd2,
      deriv_log_deriv_apply hft (hpos t htI_t)]
    field_simp [(Real.sqrt_pos.mpr (hpos t htI_t)).ne', (hpos t htI_t).ne']
    rw [hsq_sq, hsq_pow4]; ring
  let df_u := hdf_cont.mono huIcc; let ddf_u := hddf_cont.mono huIcc
  let dddf_u := hdddf_cont.mono huIcc; let q_u := hq_cont.mono huIcc
  let dq_u := hdq_cont.mono huIcc
  have hne_u : ∀ t ∈ Set.uIcc t₀ t₁, deriv f t ≠ 0 := fun t ht ↦ (hpos t (huIcc ht)).ne'
  have hℓ_cont : ContinuousOn (deriv (Real.log ∘ deriv f)) (Set.uIcc t₀ t₁) :=
    (ddf_u.div₀ df_u hne_u).congr fun t ht ↦
      deriv_log_deriv_apply (hf.contDiffAt (hI.mem_nhds (huIcc ht))) (hpos t (huIcc ht))
  have hB'_cont : ContinuousOn B' (Set.uIcc t₀ t₁) := by
    dsimp only [B']; fun_prop (disch := exact fun t ht ↦ pow_ne_zero 2 (hne_u t ht))
  have hL_cont : ContinuousOn (fun t ↦ harmonicLagrangian m ω t (q t) (deriv q t))
      (Set.uIcc t₀ t₁) := by
    have hsch_cont : ContinuousOn (Dynamics.schwarzian f) (Set.uIcc t₀ t₁) :=
      (ContinuousOn.congr (f := fun t ↦ deriv (deriv (deriv f)) t / deriv f t -
        (3 / 2 : ℝ) * (deriv (deriv f) t / deriv f t) ^ 2)
        (by fun_prop (disch := exact hne_u)) fun _ _ ↦ by
          simp only [Dynamics.schwarzian_def, iteratedDeriv_succ, iteratedDeriv_zero])
    have hω_tilde_u : ContinuousOn (fun t ↦ ω_tilde (f t)) (Set.uIcc t₀ t₁) :=
      hω_tilde.comp (hf.continuousOn.mono huIcc) (hbij.mapsTo.mono huIcc Subset.rfl)
    have hω2_cont : ContinuousOn (fun t ↦ ω t ^ 2) (Set.uIcc t₀ t₁) :=
      (((df_u.fun_pow 2).fun_mul (hω_tilde_u.fun_pow 2)).fun_add
        (hsch_cont.const_mul (1 / 2 : ℝ))).congr fun t ht ↦ hω t (huIcc ht)
    exact (ContinuousOn.congr (f := fun t ↦ (1 / 2 : ℝ) * m * deriv q t ^ 2 -
      (1 / 2 : ℝ) * m * ω t ^ 2 * q t ^ 2) (by fun_prop)
      fun _ _ ↦ by simp [harmonicLagrangian_apply])
  rw [hcov, intervalIntegral.integral_congr hintegrand,
    intervalIntegral.integral_add hL_cont.intervalIntegrable hB'_cont.intervalIntegrable,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hB_deriv hB'_cont.intervalIntegrable,
    harmonicAction_apply]
  simp only [B]; ring

/-! ### 2. Equation of Motion Equivalence and Möbius / `SL(2, ℝ)` Symmetries -/

private lemma isHillLinearSolOn_congr {I : Set ℝ} (hI : IsOpen I) {P q₁ q₂ : ℝ → ℝ}
    (h : ∀ t ∈ I, q₁ t = q₂ t) :
    ODE.IsHillLinearSolOn P q₁ I ↔ ODE.IsHillLinearSolOn P q₂ I := by
  rw [ODE.isHillLinearSolOn_iff, ODE.isHillLinearSolOn_iff]
  refine forall₂_congr fun t ht ↦ ?_
  have hev : q₁ =ᶠ[𝓝 t] q₂ := Filter.eventually_of_mem (hI.mem_nhds ht) h
  have hev' : deriv q₁ =ᶠ[𝓝 t] deriv q₂ := hev.deriv
  exact ⟨fun ⟨hd1, hd2, hode⟩ ↦ ⟨hd1.congr_of_eventuallyEq hev.symm,
      hd2.congr_of_eventuallyEq hev'.symm, by rwa [← hev'.deriv_eq, ← hev.eq_of_nhds]⟩,
    fun ⟨hd1, hd2, hode⟩ ↦ ⟨hd1.congr_of_eventuallyEq hev, hd2.congr_of_eventuallyEq hev',
      by rwa [hev'.deriv_eq, hev.eq_of_nhds]⟩⟩

private lemma isHillLinearSolOn_reparamPos_of {I J : Set ℝ} {f f_inv q ω ω_tilde : ℝ → ℝ}
    (hI : IsOpen I) (hf : ContDiffOn ℝ 3 f I) (hpos : ∀ t ∈ I, 0 < deriv f t)
    (hbij : Set.BijOn f I J) (hleft : Set.LeftInvOn f_inv f I)
    (hω : ∀ t ∈ I,
      ω t ^ 2 = deriv f t ^ 2 * ω_tilde (f t) ^ 2 + (1 / 2 : ℝ) * Dynamics.schwarzian f t)
    (hq : ODE.IsHillLinearSolOn (fun t ↦ ω t ^ 2) q I) :
    ODE.IsHillLinearSolOn (fun s ↦ ω_tilde s ^ 2) (reparamPos f f_inv q) J := by
  rw [ODE.isHillLinearSolOn_iff] at hq ⊢; intro s hs
  have ht := mapsTo_of_bijOn_leftInvOn hbij hleft hs
  have hft := rightInvOn_of_bijOn_leftInvOn hbij hleft hs
  obtain ⟨hd1, hd2, hdd⟩ :=
    deriv_deriv_reparamPos hI hf hpos hleft ht (fun x hx ↦ (hq x hx).1) (hq _ ht).2.1
  rw [hft] at hd1 hd2 hdd
  refine ⟨hd1, hd2, ?_⟩
  rw [hdd, reparamPos_apply, show deriv (deriv q) (f_inv s) = -(ω (f_inv s) ^ 2 * q (f_inv s))
    from by linarith [(hq _ ht).2.2], hω _ ht, hft, rpow_neg_three_halves_eq (hpos _ ht)]
  field_simp [(Real.sqrt_pos.mpr (hpos _ ht)).ne', (hpos _ ht).ne']
  rw [Real.sq_sqrt (hpos _ ht).le]; ring

private lemma schwarzian_inv_eq {I : Set ℝ} {f f_inv : ℝ → ℝ} {t : ℝ}
    (hI : IsOpen I) (hf : ContDiffOn ℝ 3 f I) (hderiv : ∀ x ∈ I, deriv f x ≠ 0)
    (hleft : Set.LeftInvOn f_inv f I) (ht : t ∈ I) :
    Dynamics.schwarzian f_inv (f t) = -(Dynamics.schwarzian f t * (deriv f_inv (f t)) ^ 2) := by
  obtain ⟨hcd_inv, hev_right, _, _⟩ := local_inv_facts hI hf hderiv hleft ht
  have hid : (f ∘ f_inv) =ᶠ[𝓝 (f t)] id := hev_right
  have hcomp_id : Dynamics.schwarzian (f ∘ f_inv) (f t) = 0 := by
    rw [Dynamics.schwarzian_congr_nhds hid, Dynamics.schwarzian_id]
  have hcomp := Dynamics.schwarzian_comp hcd_inv
    (by simpa only [hleft ht] using hf.contDiffAt (hI.mem_nhds ht))
    (by simpa only [hleft ht] using hderiv t ht)
  rw [hleft ht] at hcomp; linarith [hcomp, hcomp_id]

/-- Equivalence of the linear Hill equations of motion under conformal time reparametrization
`reparamPos` whenever `ω² = (deriv f)² (ω_tilde ∘ f)² + (1 / 2) Schw[f]`. -/
theorem isHillLinearSolOn_reparamPos_iff {I J : Set ℝ} {f f_inv q ω ω_tilde : ℝ → ℝ}
    (hI : IsOpen I) (hf : ContDiffOn ℝ 3 f I) (hpos : ∀ t ∈ I, 0 < deriv f t)
    (hbij : Set.BijOn f I J) (hleft : Set.LeftInvOn f_inv f I)
    (hω : ∀ t ∈ I,
      ω t ^ 2 = deriv f t ^ 2 * ω_tilde (f t) ^ 2 + (1 / 2 : ℝ) * Dynamics.schwarzian f t) :
    ODE.IsHillLinearSolOn (fun s ↦ ω_tilde s ^ 2) (reparamPos f f_inv q) J ↔
      ODE.IsHillLinearSolOn (fun t ↦ ω t ^ 2) q I := by
  constructor
  · intro hq_tilde
    have hJ := isOpen_image_of_contDiffOn hI hf (fun x hx ↦ (hpos x hx).ne') hbij
    have hmaps_inv := mapsTo_of_bijOn_leftInvOn hbij hleft
    have hright := rightInvOn_of_bijOn_leftInvOn hbij hleft
    have hbij_inv : Set.BijOn f_inv J I :=
      ⟨hmaps_inv, fun s₁ hs₁ s₂ hs₂ h ↦ by rw [← hright hs₁, ← hright hs₂, h],
        fun t ht ↦ ⟨f t, hbij.mapsTo ht, hleft ht⟩⟩
    have hloc (s : ℝ) (hs : s ∈ J) :=
      local_inv_facts hI hf (fun x hx ↦ (hpos x hx).ne') hleft (hmaps_inv hs)
    have hpos_inv : ∀ s ∈ J, 0 < deriv f_inv s := fun s hs ↦ by
      have hd_inv := (hloc s hs).2.2.2; rw [hright hs] at hd_inv
      rw [hd_inv.deriv]; exact inv_pos.mpr (hpos _ (hmaps_inv hs))
    have hω_inv : ∀ s ∈ J, ω_tilde s ^ 2 =
        deriv f_inv s ^ 2 * ω (f_inv s) ^ 2 + (1 / 2 : ℝ) * Dynamics.schwarzian f_inv s := by
      intro s hs; have hts := hmaps_inv hs
      have hsch := schwarzian_inv_eq hI hf (fun x hx ↦ (hpos x hx).ne') hleft hts
      have hd_inv := (hloc s hs).2.2.2; rw [hright hs] at hd_inv hsch
      rw [hsch, hd_inv.deriv, hω _ hts, hright hs]; field_simp [(hpos _ hts).ne']; ring
    have hback := isHillLinearSolOn_reparamPos_of hJ (fun s hs ↦
      (hright hs ▸ (hloc s hs).1).contDiffWithinAt) hpos_inv hbij_inv hright hω_inv hq_tilde
    refine (isHillLinearSolOn_congr hI fun t ht ↦ ?_).mp hback
    obtain ⟨_, _, _, hd_inv⟩ := local_inv_facts hI hf (fun z hz ↦ (hpos z hz).ne') hleft ht
    simp only [reparamPos_apply, hleft ht, hd_inv.deriv]
    rw [Real.sqrt_inv, inv_mul_cancel_left₀ (Real.sqrt_pos.mpr (hpos t ht)).ne']
  · exact isHillLinearSolOn_reparamPos_of hI hf hpos hbij hleft hω

private lemma schwarzian_neg {f : ℝ → ℝ} (x : ℝ) :
    Dynamics.schwarzian (-f) x = Dynamics.schwarzian f x := by
  have h1 : deriv (-f) = fun y ↦ -deriv f y := funext fun _ ↦ deriv.neg
  have h2 : deriv (fun y ↦ -deriv f y) = fun y ↦ -deriv (deriv f) y := funext fun _ ↦ deriv.neg
  have h3 : deriv (fun y ↦ -deriv (deriv f) y) = fun y ↦ -deriv (deriv (deriv f)) y :=
    funext fun _ ↦ deriv.neg
  simp only [Dynamics.schwarzian_def, iteratedDeriv_succ, iteratedDeriv_zero, h1, h2, h3]
  by_cases hd : deriv f x = 0 <;> [simp [hd]; field_simp [hd]]

private lemma moebius_of_schwarzian_eq_zero_pos {I : Set ℝ} {f : ℝ → ℝ}
    (hI_open : IsOpen I) (hI_conv : Convex ℝ I) (hI_ne : I.Nonempty)
    (hf : ContDiffOn ℝ 3 f I) (hpos : ∀ t ∈ I, 0 < deriv f t)
    (hSchw : ∀ t ∈ I, Dynamics.schwarzian f t = 0) :
    ∃ a b c d : ℝ, a * d - b * c ≠ 0 ∧
      ∀ t ∈ I, c * t + d ≠ 0 ∧ f t = (a * t + b) / (c * t + d) := by
  let u : ℝ → ℝ := fun t ↦ (Real.sqrt (deriv f t))⁻¹
  have hu_cd := hf.deriv_of_isOpen hI_open (m := 2) (by norm_num)
  have hu_diff : DifferentiableOn ℝ u I := fun t ht ↦
    (hasDerivAt_inv_sqrt_at ((hu_cd.contDiffAt (hI_open.mem_nhds ht)).differentiableAt
      (by norm_num)) (hpos t ht)).differentiableAt.differentiableWithinAt
  have hdu_zero : ∀ t ∈ I, DifferentiableAt ℝ (deriv u) t ∧ deriv (deriv u) t = 0 := by
    intro t ht; obtain ⟨_, hd2, hdd⟩ := deriv_deriv_inv_sqrt_at hI_open hu_cd hpos ht
    refine ⟨hd2, ?_⟩
    have hS := hSchw t ht
    simp only [Dynamics.schwarzian_def, iteratedDeriv_succ, iteratedDeriv_zero] at hS
    rw [hdd]; field_simp [(Real.sqrt_pos.mpr (hpos t ht)).ne', (hpos t ht).ne'] at hS ⊢; linarith
  obtain ⟨c, hc⟩ := hI_open.exists_is_const_of_deriv_eq_zero hI_conv.isPreconnected
    (fun t ht ↦ (hdu_zero t ht).1.differentiableWithinAt) fun t ht ↦ (hdu_zero t ht).2
  obtain ⟨d, hd⟩ := hI_open.exists_eq_add_of_deriv_eq hI_conv.isPreconnected hu_diff
    (differentiableOn_id.const_mul c) fun t ht ↦ by
      rw [hc t ht]; exact (by simpa using (hasDerivAt_id t).const_mul c :
        HasDerivAt (fun x : ℝ ↦ c * x) c t).deriv.symm
  have hden_pos : ∀ t ∈ I, 0 < c * t + d := fun t ht ↦ by
    rw [← show u t = c * t + d from hd ht]; exact inv_pos.mpr (Real.sqrt_pos.mpr (hpos t ht))
  have hdf_eq : ∀ t ∈ I, deriv f t = (c * t + d) ^ (-2 : ℤ) := fun t ht ↦ by
    have hu_sq : u t ^ 2 = (deriv f t)⁻¹ := by simp only [u, inv_pow, Real.sq_sqrt (hpos t ht).le]
    rw [show u t = c * t + d from hd ht] at hu_sq
    rw [← (congrArg Inv.inv hu_sq).trans (inv_inv _), zpow_neg, zpow_ofNat]
  have hf_diff : DifferentiableOn ℝ f I := fun t ht ↦
    ((hf.contDiffAt (hI_open.mem_nhds ht)).differentiableAt (by norm_num)).differentiableWithinAt
  by_cases hc0 : c = 0
  · obtain ⟨t₀, ht₀⟩ := hI_ne
    have hd_pos : 0 < d := by simpa [hc0] using hden_pos t₀ ht₀
    let a : ℝ := d ^ (-2 : ℤ)
    obtain ⟨b, hb⟩ := hI_open.exists_eq_add_of_deriv_eq hI_conv.isPreconnected hf_diff
      (differentiableOn_id.const_mul a) fun t ht ↦ by
        rw [hdf_eq t ht, hc0, zero_mul, zero_add]
        exact (by simpa using (hasDerivAt_id t).const_mul a :
          HasDerivAt (fun x : ℝ ↦ a * x) a t).deriv.symm
    exact ⟨a, b, 0, 1, by simp [a, hd_pos.ne'], fun t ht ↦
      ⟨by norm_num, by simpa [id_eq] using hb ht⟩⟩
  · let g : ℝ → ℝ := fun t ↦ -(1 / (c * (c * t + d)))
    have hg_deriv : ∀ t ∈ I, HasDerivAt g ((c * t + d) ^ (-2 : ℤ)) t := fun t ht ↦ by
      have hlin : HasDerivAt (fun x : ℝ ↦ c * x + d) c t := by
        simpa using ((hasDerivAt_id t).const_mul c).add_const d
      refine (((hasDerivAt_const t (1 : ℝ)).fun_div (hlin.const_mul c)
        (mul_ne_zero hc0 (hden_pos t ht).ne')).neg).congr_deriv ?_
      rw [zpow_neg, zpow_two]; field_simp [hc0, (hden_pos t ht).ne']; ring
    obtain ⟨K, hK⟩ := hI_open.exists_eq_add_of_deriv_eq hI_conv.isPreconnected hf_diff
      (fun t ht ↦ (hg_deriv t ht).differentiableAt.differentiableWithinAt)
      fun t ht ↦ by rw [hdf_eq t ht, (hg_deriv t ht).deriv]
    refine ⟨K * c, K * d - c⁻¹, c, d, ?_, fun t ht ↦ ⟨(hden_pos t ht).ne', ?_⟩⟩
    · have h1 : K * c * d - (K * d - c⁻¹) * c = 1 := by field_simp [hc0]; ring
      rw [h1]; exact one_ne_zero
    · rw [hK ht]; simp only [g]; field_simp [hc0, (hden_pos t ht).ne']; ring

/-- Bidirectional Möbius characterization of vanishing Schwarzian derivative on an open convex
interval `I`: `Dynamics.schwarzian f = 0` on `I` if and only if `f` agrees on `I` with a
nondegenerate real Möbius transformation `(a * t + b) / (c * t + d)`. -/
theorem schwarzian_eq_zero_iff_moebius {I : Set ℝ} {f : ℝ → ℝ}
    (hI_open : IsOpen I) (hI_conv : Convex ℝ I)
    (hf : ContDiffOn ℝ 3 f I) (hderiv : ∀ t ∈ I, deriv f t ≠ 0) :
    (∀ t ∈ I, Dynamics.schwarzian f t = 0) ↔
      ∃ a b c d : ℝ, a * d - b * c ≠ 0 ∧
        ∀ t ∈ I, c * t + d ≠ 0 ∧ f t = (a * t + b) / (c * t + d) := by
  constructor
  · intro hSchw
    rcases I.eq_empty_or_nonempty with rfl | ⟨t₀, ht₀⟩
    · exact ⟨1, 0, 0, 1, by norm_num, fun _ h ↦ False.elim h⟩
    have hdf_cont := hf.continuousOn_deriv_of_isOpen hI_open (by norm_num)
    have hsign : (∀ t ∈ I, 0 < deriv f t) ∨ (∀ t ∈ I, deriv f t < 0) := by
      rcases lt_or_gt_of_ne (hderiv t₀ ht₀) with hneg₀ | hpos₀
      · refine Or.inr fun t ht ↦ (lt_or_gt_of_ne (hderiv t ht)).resolve_right fun hgt ↦ ?_
        obtain ⟨z, hz, hzd⟩ := hI_conv.isPreconnected.intermediate_value₂ ht₀ ht
          hdf_cont continuousOn_const hneg₀.le hgt.le
        exact hderiv z hz hzd
      · refine Or.inl fun t ht ↦ (lt_or_gt_of_ne (hderiv t ht)).resolve_left fun hlt ↦ ?_
        obtain ⟨z, hz, hzd⟩ := hI_conv.isPreconnected.intermediate_value₂ ht ht₀
          hdf_cont continuousOn_const hlt.le hpos₀.le
        exact hderiv z hz hzd
    rcases hsign with hpos | hneg
    · exact moebius_of_schwarzian_eq_zero_pos hI_open hI_conv ⟨t₀, ht₀⟩ hf hpos hSchw
    · obtain ⟨a, b, c, d, hdet, hmoeb⟩ := moebius_of_schwarzian_eq_zero_pos hI_open hI_conv
        ⟨t₀, ht₀⟩ hf.neg
        (fun t ht ↦ by change 0 < deriv (-f) t; rw [deriv.neg]; linarith [hneg t ht])
        (fun t ht ↦ by change Dynamics.schwarzian (-f) t = 0; rw [schwarzian_neg]; exact hSchw t ht)
      refine ⟨-a, -b, c, d, fun h ↦ hdet (by linarith), fun t ht ↦ ⟨(hmoeb t ht).1, ?_⟩⟩
      have hneg_ft : -f t = (a * t + b) / (c * t + d) := (hmoeb t ht).2
      rw [show (-a * t + -b) / (c * t + d) = -((a * t + b) / (c * t + d)) by ring, ← hneg_ft,
        neg_neg]
  · rintro ⟨a, b, c, d, _, hmoeb⟩ t ht
    have hev : f =ᶠ[𝓝 t] fun y ↦ (a * y + b) / (c * y + d) :=
      Filter.eventually_of_mem (hI_open.mem_nhds ht) fun y hy ↦ (hmoeb y hy).2
    rw [Dynamics.schwarzian_congr_nhds hev]; exact Dynamics.schwarzian_moebius (hmoeb t ht).1

/-- Fractional linear (Möbius) action of `g ∈ SL(2, ℝ)` on `ℝ`:
`s ↦ (g 0 0 * s + g 0 1) / (g 1 0 * s + g 1 1)`. -/
noncomputable def sl2Moebius (g : Matrix.SpecialLinearGroup (Fin 2) ℝ) (s : ℝ) : ℝ :=
  (g 0 0 * s + g 0 1) / (g 1 0 * s + g 1 1)

/-- Definitional unfolding of `sl2Moebius`. -/
theorem sl2Moebius_def (g : Matrix.SpecialLinearGroup (Fin 2) ℝ) :
    sl2Moebius g = fun s ↦ (g 0 0 * s + g 0 1) / (g 1 0 * s + g 1 1) := by
  rfl

/-- Pointwise evaluation of `sl2Moebius`. -/
@[simp]
theorem sl2Moebius_apply (g : Matrix.SpecialLinearGroup (Fin 2) ℝ) (s : ℝ) :
    sl2Moebius g s = (g 0 0 * s + g 0 1) / (g 1 0 * s + g 1 1) := by
  rfl

/-- Identity element `1 ∈ SL(2, ℝ)` acts as the identity map under `sl2Moebius`. -/
theorem sl2Moebius_one (s : ℝ) :
    sl2Moebius (1 : Matrix.SpecialLinearGroup (Fin 2) ℝ) s = s := by
  simp [sl2Moebius_apply]

/-- Group action compatibility `sl2Moebius (g₁ * g₂) s = sl2Moebius g₁ (sl2Moebius g₂ s)`
away from the denominator poles. -/
theorem sl2Moebius_mul (g₁ g₂ : Matrix.SpecialLinearGroup (Fin 2) ℝ) {s : ℝ}
    (h₂ : g₂ 1 0 * s + g₂ 1 1 ≠ 0)
    (h₁₂ : (g₁ * g₂) 1 0 * s + (g₁ * g₂) 1 1 ≠ 0) :
    sl2Moebius (g₁ * g₂) s = sl2Moebius g₁ (sl2Moebius g₂ s) := by
  have h₁₂' : (g₁ 1 0 * g₂ 0 0 + g₁ 1 1 * g₂ 1 0) * s +
      (g₁ 1 0 * g₂ 0 1 + g₁ 1 1 * g₂ 1 1) ≠ 0 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using h₁₂
  simp [sl2Moebius_apply, Matrix.mul_apply, Fin.sum_univ_two]
  field_simp [h₂, h₁₂']
  ring

/-- `SL(2, ℝ)` conjugation invariance of the harmonic potential: if `F` trivializes `ω` via
`ω² = (1 / 2) Schw[F]` on open `I` and `sl2Moebius g` maps `J = F '' I` into `J` without poles,
then `F_inv ∘ sl2Moebius g ∘ F` preserves `ω`. -/
theorem sl2_conjugation_invariance {I J : Set ℝ} {F F_inv ω : ℝ → ℝ}
    (g : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (hI : IsOpen I) (hF : ContDiffOn ℝ 3 F I) (hF_deriv : ∀ t ∈ I, deriv F t ≠ 0)
    (hbij : Set.BijOn F I J) (hleft : Set.LeftInvOn F_inv F I)
    (hM_den : ∀ s ∈ J, g 1 0 * s + g 1 1 ≠ 0)
    (hM_maps : Set.MapsTo (sl2Moebius g) J J) :
    (∀ t ∈ I, ω t ^ 2 = (1 / 2 : ℝ) * Dynamics.schwarzian F t) →
    ∀ t ∈ I,
      ω t ^ 2 =
        (deriv (F_inv ∘ sl2Moebius g ∘ F) t) ^ 2 *
          ω ((F_inv ∘ sl2Moebius g ∘ F) t) ^ 2 +
          (1 / 2 : ℝ) * Dynamics.schwarzian (F_inv ∘ sl2Moebius g ∘ F) t := by
  intro hω t ht
  have hMFt_J := hM_maps (hbij.mapsTo ht)
  set t' : ℝ := F_inv (sl2Moebius g (F t))
  have ht' : t' ∈ I := mapsTo_of_bijOn_leftInvOn hbij hleft hMFt_J
  have hFt' : F t' = sl2Moebius g (F t) := rightInvOn_of_bijOn_leftInvOn hbij hleft hMFt_J
  have hdet : g 0 0 * g 1 1 - g 0 1 * g 1 0 ≠ 0 := by
    have h := g.det_coe; rw [Matrix.det_fin_two] at h; rw [h]; exact one_ne_zero
  have hcd_F := hF.contDiffAt (hI.mem_nhds ht)
  have hden_Ft := hM_den (F t) (hbij.mapsTo ht)
  have hcd_M : ContDiffAt ℝ 3 (sl2Moebius g) (F t) := by
    simpa only [sl2Moebius_def] using Dynamics.contDiffAt_three_moebius hden_Ft
  have hcd_MF := hcd_M.comp t hcd_F
  obtain ⟨hcd_inv, _, _, hd_inv⟩ := local_inv_facts hI hF hF_deriv hleft ht'
  rw [hFt'] at hcd_inv hd_inv
  have hsch_MF : Dynamics.schwarzian (sl2Moebius g ∘ F) t = Dynamics.schwarzian F t := by
    simpa only [Function.comp_def, sl2Moebius_apply] using
      Dynamics.schwarzian_moebius_comp hdet hcd_F hden_Ft
  have hsch_comp := Dynamics.schwarzian_comp hcd_MF hcd_inv
    (by rw [Function.comp_apply, hd_inv.deriv]; exact inv_ne_zero (hF_deriv t' ht'))
  dsimp only [Function.comp_apply] at hsch_comp; rw [hsch_MF] at hsch_comp
  have hsch_inv : Dynamics.schwarzian F_inv (sl2Moebius g (F t)) =
      -(Dynamics.schwarzian F t' * (deriv F_inv (sl2Moebius g (F t))) ^ 2) := by
    simpa only [hFt'] using schwarzian_inv_eq hI hF hF_deriv hleft ht'
  have hchain : deriv (F_inv ∘ sl2Moebius g ∘ F) t =
      deriv F_inv (sl2Moebius g (F t)) * deriv (sl2Moebius g ∘ F) t :=
    deriv_comp t (hcd_inv.differentiableAt (by norm_num)) (hcd_MF.differentiableAt (by norm_num))
  rw [hω t ht, show (F_inv ∘ sl2Moebius g ∘ F) t = t' from rfl, hω t' ht', hsch_comp, hsch_inv,
    hchain]; ring

/-- Group composition compatibility `(F⁻¹ ∘ f_{g₁} ∘ F) ∘ (F⁻¹ ∘ f_{g₂} ∘ F) = F⁻¹ ∘ f_{g₁ g₂} ∘ F`
on `I` for the `SL(2, ℝ)` conjugation symmetry (`QuantumUncertainty-reboot.tex:332`). -/
theorem sl2_conjugation_mul {I J : Set ℝ} {F F_inv : ℝ → ℝ}
    (g₁ g₂ : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (hbij : Set.BijOn F I J) (hleft : Set.LeftInvOn F_inv F I)
    (hM₂_den : ∀ s ∈ J, g₂ 1 0 * s + g₂ 1 1 ≠ 0)
    (hM₁₂_den : ∀ s ∈ J, (g₁ * g₂) 1 0 * s + (g₁ * g₂) 1 1 ≠ 0)
    (hM₂_maps : Set.MapsTo (sl2Moebius g₂) J J) :
    ∀ t ∈ I,
      (F_inv ∘ sl2Moebius g₁ ∘ F) ((F_inv ∘ sl2Moebius g₂ ∘ F) t) =
        (F_inv ∘ sl2Moebius (g₁ * g₂) ∘ F) t := by
  intro t ht
  have hFt : F t ∈ J := hbij.mapsTo ht
  have hF_inv : F (F_inv (sl2Moebius g₂ (F t))) = sl2Moebius g₂ (F t) :=
    rightInvOn_of_bijOn_leftInvOn hbij hleft (hM₂_maps hFt)
  dsimp only [Function.comp_apply]
  rw [hF_inv, ← sl2Moebius_mul g₁ g₂ (hM₂_den (F t) hFt) (hM₁₂_den (F t) hFt)]

/-! ### 3. Erratum 1 and Ermakov–Pinney Synchronizing Clocks -/

/-- Counterexample refuting the `+ 3 * (deriv (deriv f) t) ^ 2 / (4 * (deriv f t) ^ 2)` sign in
equation `eqn:synchro` (`QuantumUncertainty-reboot.tex:350`) under standard Lean axioms. -/
theorem erratum_synchro_counterexample :
    ∃ (f : ℝ → ℝ) (Ω t : ℝ),
      ContDiffAt ℝ 3 f t ∧ 0 < deriv f t ∧
        (deriv f t) ^ 2 * Ω ^ 2 + (1 / 2 : ℝ) * Dynamics.schwarzian f t ≠
          (deriv f t) ^ 2 * Ω ^ 2 +
            iteratedDeriv 2 (deriv f) t / (2 * deriv f t) +
            3 * (deriv (deriv f) t) ^ 2 / (4 * (deriv f t) ^ 2) := by
  refine ⟨Real.exp, 0, 0, Real.contDiff_exp.contDiffAt, by simp, ?_⟩
  simp only [Dynamics.schwarzian_def, iteratedDeriv_succ, iteratedDeriv_zero, Real.deriv_exp,
    Real.exp_zero]; norm_num

/-- Sharp Jacobian formula for `(1 / 2) * Dynamics.schwarzian f t` with the minus sign
`- 3 * (deriv (deriv f) t) ^ 2 / (4 * (deriv f t) ^ 2)`. -/
theorem half_schwarzian_eq_jac_deriv {f : ℝ → ℝ} {t : ℝ} (hpos : 0 < deriv f t) :
    (1 / 2 : ℝ) * Dynamics.schwarzian f t =
      iteratedDeriv 2 (deriv f) t / (2 * deriv f t) -
        3 * (deriv (deriv f) t) ^ 2 / (4 * (deriv f t) ^ 2) := by
  rw [Dynamics.schwarzian_def]; simp only [iteratedDeriv_succ, iteratedDeriv_zero]
  field_simp [hpos.ne']; ring

/-- Sharp synchronization Schwarzian identity for `(deriv f t) ^ 2 * Ω ^ 2 + (1 / 2) * Schw[f]`.
-/
theorem synchro_schwarzian_eq {f : ℝ → ℝ} {t : ℝ} (Ω : ℝ) (hpos : 0 < deriv f t) :
    (deriv f t) ^ 2 * Ω ^ 2 + (1 / 2 : ℝ) * Dynamics.schwarzian f t =
      (deriv f t) ^ 2 * Ω ^ 2 +
        iteratedDeriv 2 (deriv f) t / (2 * deriv f t) -
        3 * (deriv (deriv f) t) ^ 2 / (4 * (deriv f t) ^ 2) := by
  rw [half_schwarzian_eq_jac_deriv hpos]; ring

/-- Equivalence between the Ermakov–Pinney equation for `η = h ^ (-1 / 2)` and the Jacobian
Schwarzian equation for positive `C^2` functions `h` on an open set `I`. -/
theorem isErmakovSolOn_inv_sqrt_iff {I : Set ℝ} {h ω : ℝ → ℝ} {Ω : ℝ}
    (hI : IsOpen I) (hh : ContDiffOn ℝ 2 h I) (hpos : ∀ t ∈ I, 0 < h t) :
    ODE.IsErmakovSolOn (fun t ↦ ω t ^ 2) (Ω ^ 2) (fun t ↦ (Real.sqrt (h t))⁻¹) I ↔
      ∀ t ∈ I, ω t ^ 2 = (h t) ^ 2 * Ω ^ 2 +
        deriv (deriv h) t / (2 * h t) - 3 * (deriv h t) ^ 2 / (4 * (h t) ^ 2) := by
  rw [ODE.isErmakovSolOn_iff]; refine forall₂_congr fun t ht ↦ ?_
  obtain ⟨hd1, hd2, hdd⟩ := deriv_deriv_inv_sqrt_at hI hh hpos ht
  have hsqrt_pos := Real.sqrt_pos.mpr (hpos t ht)
  have hη_ne : (Real.sqrt (h t))⁻¹ ≠ 0 := inv_ne_zero hsqrt_pos.ne'
  have hpow3 : ((Real.sqrt (h t))⁻¹) ^ (-3 : ℤ) = (h t) ^ 2 * (Real.sqrt (h t))⁻¹ := by
    rw [inv_zpow, ← zpow_neg, neg_neg, show (3 : ℤ) = (3 : ℕ) by rfl, zpow_natCast, pow_three]
    field_simp [hsqrt_pos.ne']
    rw [show Real.sqrt (h t) ^ 4 = (Real.sqrt (h t) ^ 2) ^ 2 by ring, Real.sq_sqrt (hpos t ht).le]
  constructor
  · rintro ⟨_, _, _, hode⟩; rw [hdd, hpow3] at hode
    have hmul : (Real.sqrt (h t))⁻¹ * (ω t ^ 2 - ((h t) ^ 2 * Ω ^ 2 +
        deriv (deriv h) t / (2 * h t) - 3 * (deriv h t) ^ 2 / (4 * (h t) ^ 2))) = 0 := by linarith
    linarith [(mul_eq_zero.mp hmul).resolve_left hη_ne]
  · intro hωt; refine ⟨hη_ne, hd1, hd2, ?_⟩; rw [hdd, hpow3, hωt]; ring

/-- Equivalence between the Ermakov–Pinney equation for `η = (deriv f) ^ (-1 / 2)` and the
Schwarzian synchronization equation `ω² = (deriv f)² Ω² + (1 / 2) Schw[f]` on open `I`. -/
theorem isErmakovSolOn_inv_sqrt_deriv_iff {I : Set ℝ} {f ω : ℝ → ℝ} {Ω : ℝ}
    (hI : IsOpen I) (hf : ContDiffOn ℝ 3 f I) (hpos : ∀ t ∈ I, 0 < deriv f t) :
    ODE.IsErmakovSolOn (fun t ↦ ω t ^ 2) (Ω ^ 2) (fun t ↦ (Real.sqrt (deriv f t))⁻¹) I ↔
      ∀ t ∈ I, ω t ^ 2 = (deriv f t) ^ 2 * Ω ^ 2 + (1 / 2 : ℝ) * Dynamics.schwarzian f t := by
  rw [isErmakovSolOn_inv_sqrt_iff hI (hf.deriv_of_isOpen hI (m := 2) (by norm_num)) hpos]
  refine forall₂_congr fun t ht ↦ ?_
  rw [synchro_schwarzian_eq Ω (hpos t ht)]
  simp only [iteratedDeriv_succ, iteratedDeriv_zero]

/-- Pointwise derivative of `synchroClock η t₀` for positive continuous `η` on a convex open
interval `I` with `t₀ ∈ I`. -/
theorem hasDerivAt_synchroClock {I : Set ℝ} {η : ℝ → ℝ} {t₀ t : ℝ}
    (hI : IsOpen I) (hI_conv : Convex ℝ I) (ht₀ : t₀ ∈ I)
    (hη_cont : ContinuousOn η I) (hη_pos : ∀ x ∈ I, 0 < η x) (ht : t ∈ I) :
    HasDerivAt (synchroClock η t₀) ((η t) ^ (-2 : ℤ)) t := by
  have hg_cont : ContinuousOn (fun s ↦ (η s) ^ (-2 : ℤ)) I :=
    ((hη_cont.pow 2).inv₀ fun x hx ↦ pow_ne_zero 2 (hη_pos x hx).ne').congr
      fun s _ ↦ by simp [zpow_neg, zpow_ofNat]
  have hint : IntervalIntegrable (fun s ↦ (η s) ^ (-2 : ℤ)) volume t₀ t :=
    (hg_cont.mono (hI_conv.ordConnected.uIcc_subset ht₀ ht)).intervalIntegrable
  simpa only [synchroClock_def] using intervalIntegral.integral_hasDerivAt_right hint
    (hg_cont.stronglyMeasurableAtFilter hI (μ := volume) t ht)
    (hg_cont.continuousAt (hI.mem_nhds ht))

/-- Derivative formula `deriv (synchroClock η t₀) t = (η t) ^ (-2 : ℤ)` on open convex `I`. -/
theorem deriv_synchroClock {I : Set ℝ} {η : ℝ → ℝ} {t₀ t : ℝ}
    (hI : IsOpen I) (hI_conv : Convex ℝ I) (ht₀ : t₀ ∈ I)
    (hη_cont : ContinuousOn η I) (hη_pos : ∀ x ∈ I, 0 < η x) (ht : t ∈ I) :
    deriv (synchroClock η t₀) t = (η t) ^ (-2 : ℤ) :=
  (hasDerivAt_synchroClock hI hI_conv ht₀ hη_cont hη_pos ht).deriv

/-- **Synchronizing clock theorem**: if `η > 0` is `C^2` and solves the Ermakov–Pinney equation
`η'' + ω² η = Ω² η⁻³` on an open interval `I` containing `t₀`, then `τ = synchroClock η t₀`
maps `I` onto an open interval `J = τ '' I` as a strictly monotone `C^3` diffeomorphism solving
`ω² = (τ')² Ω² + (1 / 2) Schw[τ]` and mapping `IsHillLinearSolOn (fun t ↦ ω t ^ 2) q I`
equivalently to the constant-frequency oscillator `IsHillLinearSolOn (fun _ ↦ Ω ^ 2)` on `J` via
`ODE.ermakovGaugeScale η q ∘ τ_inv`. -/
theorem synchroClock_autonomisation {I : Set ℝ} {η ω : ℝ → ℝ} {t₀ Ω : ℝ}
    (hI_open : IsOpen I) (hI_conv : Convex ℝ I) (ht₀ : t₀ ∈ I)
    (hη_cont : ContDiffOn ℝ 2 η I) (hη_pos : ∀ t ∈ I, 0 < η t)
    (hη_erm : ODE.IsErmakovSolOn (fun t ↦ ω t ^ 2) (Ω ^ 2) η I) :
    let τ : ℝ → ℝ := synchroClock η t₀
    let J : Set ℝ := τ '' I
    IsOpen J ∧ Convex ℝ J ∧ StrictMonoOn τ I ∧ ContDiffOn ℝ 3 τ I ∧
      (∀ t ∈ I, deriv τ t = (η t) ^ (-2 : ℤ)) ∧
      (∀ t ∈ I, ω t ^ 2 = (deriv τ t) ^ 2 * Ω ^ 2 + (1 / 2 : ℝ) * Dynamics.schwarzian τ t) ∧
      ∃ τ_inv : ℝ → ℝ,
        Set.BijOn τ I J ∧ Set.LeftInvOn τ_inv τ I ∧ Set.RightInvOn τ_inv τ J ∧
          ∀ q : ℝ → ℝ,
            ODE.IsHillLinearSolOn (fun _ ↦ Ω ^ 2) (ODE.ermakovGaugeScale η q ∘ τ_inv) J ↔
              ODE.IsHillLinearSolOn (fun t ↦ ω t ^ 2) q I := by
  intro τ J
  have hdτ_has : ∀ t ∈ I, HasDerivAt τ ((η t) ^ (-2 : ℤ)) t := fun t ht ↦
    hasDerivAt_synchroClock hI_open hI_conv ht₀ hη_cont.continuousOn hη_pos ht
  have hdτ : ∀ t ∈ I, deriv τ t = (η t) ^ (-2 : ℤ) := fun t ht ↦ (hdτ_has t ht).deriv
  have hdτ_pos : ∀ t ∈ I, 0 < deriv τ t := fun t ht ↦ by
    rw [hdτ t ht, zpow_neg, zpow_ofNat]; exact inv_pos.mpr (sq_pos_of_pos (hη_pos t ht))
  have hτ_diff : DifferentiableOn ℝ τ I := fun t ht ↦
    (hdτ_has t ht).differentiableAt.differentiableWithinAt
  have hτ_cd : ContDiffOn ℝ 3 τ I := by
    rw [show (3 : WithTop ℕ∞) = 2 + 1 by rfl, contDiffOn_succ_iff_deriv_of_isOpen hI_open]
    exact ⟨hτ_diff, by simp, ((hη_cont.pow 2).inv fun t ht ↦
      pow_ne_zero 2 (hη_pos t ht).ne').congr fun t ht ↦ by
        simp only [Pi.inv_apply, hdτ t ht, zpow_neg, zpow_ofNat]⟩
  have hτ_mono := strictMonoOn_of_deriv_pos hI_conv hτ_diff.continuousOn fun t ht ↦
    hdτ_pos t (interior_subset ht)
  have hbij : Set.BijOn τ I J := hτ_mono.injOn.bijOn_image
  have hJ_open := isOpen_image_of_contDiffOn hI_open hτ_cd (fun t ht ↦ (hdτ_pos t ht).ne') hbij
  have hJ_conv := (hI_conv.isPreconnected.image τ hτ_diff.continuousOn).convex
  have hω_eq : ∀ t ∈ I,
      ω t ^ 2 = (deriv τ t) ^ 2 * Ω ^ 2 + (1 / 2 : ℝ) * Dynamics.schwarzian τ t := by
    have hη_eq : ∀ t ∈ I, η t = (Real.sqrt (deriv τ t))⁻¹ := fun t ht ↦ by
      rw [hdτ t ht, zpow_neg, zpow_ofNat, Real.sqrt_inv, Real.sqrt_sq (hη_pos t ht).le, inv_inv]
    have hη_erm' : ODE.IsErmakovSolOn (fun t ↦ ω t ^ 2) (Ω ^ 2)
        (fun t ↦ (Real.sqrt (deriv τ t))⁻¹) I := by
      rw [ODE.isErmakovSolOn_iff] at hη_erm ⊢; intro t ht
      have hev : η =ᶠ[𝓝 t] fun x ↦ (Real.sqrt (deriv τ x))⁻¹ :=
        Filter.eventually_of_mem (hI_open.mem_nhds ht) hη_eq
      obtain ⟨hne, hd, hd', hode⟩ := hη_erm t ht
      refine ⟨hη_eq t ht ▸ hne, hd.congr_of_eventuallyEq hev.symm,
        hd'.congr_of_eventuallyEq hev.deriv.symm, ?_⟩
      rwa [← hev.deriv.deriv_eq, ← hη_eq t ht]
    have hjac := (isErmakovSolOn_inv_sqrt_iff hI_open
      (hτ_cd.deriv_of_isOpen hI_open (m := 2) (by norm_num)) hdτ_pos).mp hη_erm'
    intro t ht; rw [hjac t ht, synchro_schwarzian_eq Ω (hdτ_pos t ht)]
    simp only [iteratedDeriv_succ, iteratedDeriv_zero]
  let τ_inv := Function.invFunOn τ I
  have hleft : Set.LeftInvOn τ_inv τ I := hbij.injOn.leftInvOn_invFunOn
  have hright := rightInvOn_of_bijOn_leftInvOn hbij hleft
  refine ⟨hJ_open, hJ_conv, hτ_mono, hτ_cd, hdτ, hω_eq, τ_inv, hbij, hleft, hright, fun q ↦ ?_⟩
  refine (isHillLinearSolOn_congr hJ_open fun s hs ↦ ?_).trans
    (isHillLinearSolOn_reparamPos_iff (ω_tilde := fun _ ↦ Ω)
      hI_open hτ_cd hdτ_pos hbij hleft hω_eq)
  have hts := mapsTo_of_bijOn_leftInvOn hbij hleft hs
  simp only [Function.comp_apply, ODE.ermakovGaugeScale_apply, reparamPos_apply, hdτ _ hts,
    zpow_neg, zpow_ofNat, Real.sqrt_inv, Real.sqrt_sq (hη_pos _ hts).le]

/-- Non-vacuous witness of `synchroClock_autonomisation` on `ℝ`: the free-particle Pinney
profile `η(t) = √(1 + t ^ 2)` (`ω = 0`, `Ω = 1`) produces the bounded synchronizing clock
`synchroClock η 0 = Real.arctan` mapping `ℝ` onto `(-π / 2, π / 2)` with explicit inverse
`Real.tan`. -/
theorem synchroClock_sqrt_one_add_sq_witness :
    let η : ℝ → ℝ := fun t ↦ Real.sqrt (1 + t ^ 2)
    ODE.IsErmakovSolOn (fun _ ↦ (0 : ℝ) ^ 2) ((1 : ℝ) ^ 2) η Set.univ ∧
      (∀ t : ℝ, synchroClock η 0 t = Real.arctan t) ∧
      synchroClock η 0 '' Set.univ = Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) ∧
      ∀ q : ℝ → ℝ,
        ODE.IsHillLinearSolOn (fun _ ↦ (1 : ℝ) ^ 2)
            (ODE.ermakovGaugeScale η q ∘ Real.tan) (Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) ↔
          ODE.IsHillLinearSol (fun _ ↦ (0 : ℝ)) q := by
  intro η
  have herm : ODE.IsErmakovSolOn (fun _ ↦ (0 : ℝ) ^ 2) ((1 : ℝ) ^ 2) η Set.univ := by
    simpa only [zero_pow two_ne_zero, one_pow] using
      ODE.isErmakovSol_sqrt_one_add_sq.isErmakovSolOn Set.univ
  have harctan : ∀ t : ℝ, synchroClock η 0 t = Real.arctan t := fun t ↦ by
    have heq : (fun s : ℝ ↦ (η s) ^ (-2 : ℤ)) = fun s ↦ ((1 : ℝ) + s ^ 2)⁻¹ := by
      ext s; rw [zpow_neg, zpow_ofNat, Real.sq_sqrt (by positivity)]
    simp only [synchroClock_apply, heq]; simp [Real.arctan_zero]
  have himg : synchroClock η 0 '' Set.univ = Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
    rw [show synchroClock η 0 = Real.arctan from funext harctan, Set.image_univ,
      Real.range_arctan]
  refine ⟨herm, harctan, himg, fun q ↦ ?_⟩
  have hη_cd : ContDiffOn ℝ 2 η Set.univ :=
    ((contDiff_const.add (contDiff_id.pow 2)).sqrt fun _ ↦ by positivity).contDiffOn
  obtain ⟨hJ_open, _, _, _, _, _, τ_inv, _, hleft, _, hequiv⟩ := synchroClock_autonomisation
    isOpen_univ convex_univ (Set.mem_univ 0) hη_cd
    (fun _ _ ↦ Real.sqrt_pos.mpr (by positivity)) herm
  have hcong := isHillLinearSolOn_congr (himg ▸ hJ_open) (P := fun _ ↦ (1 : ℝ) ^ 2)
    (q₁ := ODE.ermakovGaugeScale η q ∘ Real.tan) (q₂ := ODE.ermakovGaugeScale η q ∘ τ_inv)
    fun s hs ↦ by
      simp only [Function.comp_apply]
      rw [← hleft (Set.mem_univ (Real.tan s)), harctan, Real.arctan_tan hs.1 hs.2]
  rw [hcong, ← himg, hequiv q, ODE.isHillLinearSolOn_univ]; simp [zero_pow two_ne_zero]

end Papers.arxiv_2212_09442
