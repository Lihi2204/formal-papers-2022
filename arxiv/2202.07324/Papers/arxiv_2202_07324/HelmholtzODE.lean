module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Richard V Craster, Bryn Davies, "Asymptotic
   characterisation of localised defect modes: Su-Schrieffer-Heeger and related models",
   arXiv:2202.07324v2, https://arxiv.org/abs/2202.07324. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

import PaperLib.Analysis.ODE.Caratheodory
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Carathéodory Helmholtz ODE Well-Posedness

Admissible locally `L¹` inverse-square wave speeds `c : ℝ → ℝ` and Carathéodory integral
solution theory for the one-dimensional Helmholtz equation `u'' + (ω^2 / c(x)^2) u = 0`.

## Main declarations

* `Papers.arxiv_2202_07324.IsInvSqLocIntegrable`: local `L¹` admissibility of `(c x)⁻¹ ^ 2`.
* `Papers.arxiv_2202_07324.IsHelmholtzSolOn`, `Papers.arxiv_2202_07324.IsRealHelmholtzSolOn`,
  `Papers.arxiv_2202_07324.IsHelmholtzSol`, `Papers.arxiv_2202_07324.IsRealHelmholtzSol`.
* `Papers.arxiv_2202_07324.eqOn_of_isHelmholtzSolOn_eq_at`,
  `Papers.arxiv_2202_07324.eqOn_of_isRealHelmholtzSolOn_eq_at`,
  `Papers.arxiv_2202_07324.eq_of_isHelmholtzSol_eq_at`,
  `Papers.arxiv_2202_07324.eq_of_isRealHelmholtzSol_eq_at`.
* `Papers.arxiv_2202_07324.exists_isRealHelmholtzSol_ivp`,
  `Papers.arxiv_2202_07324.exists_isHelmholtzSol_ivp`.

## Source correspondence

Formalization of the first-order Carathéodory formulation of `\eqref{eq:helmholtz}` in
`SSH_HFH-arXiv.tex` (`arXiv:2202.07324v2`), Section 2.1
(lines 127–131).

## Formalization notes

None.
-/

public section

open Filter Function MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2202_07324

/-! ### 1. Wave-Speed Admissibility and Carathéodory Helmholtz Solutions -/

section WaveSpeed

/-- Local `L¹` inverse-square admissibility of a real wave speed `c : ℝ → ℝ`. -/
@[expose] def IsInvSqLocIntegrable (c : ℝ → ℝ) : Prop := ∀ a b : ℝ, a ≤ b →
  AEStronglyMeasurable (fun x ↦ (c x)⁻¹ ^ 2) (volume.restrict (Icc a b)) ∧
    IntegrableOn (fun x ↦ (c x)⁻¹ ^ 2) (Icc a b) volume

@[simp, grind =] theorem isInvSqLocIntegrable_iff (c : ℝ → ℝ) : IsInvSqLocIntegrable c ↔
    ∀ a b : ℝ, a ≤ b → AEStronglyMeasurable (fun x ↦ (c x)⁻¹ ^ 2) (volume.restrict (Icc a b)) ∧
      IntegrableOn (fun x ↦ (c x)⁻¹ ^ 2) (Icc a b) volume := Iff.rfl

/-- Local integrability of `(c x)⁻¹ ^ 2` on `[a, b]` from `IsInvSqLocIntegrable c`. -/
theorem IsInvSqLocIntegrable.integrableOn {c : ℝ → ℝ} (hc : IsInvSqLocIntegrable c) (a b : ℝ) :
    IntegrableOn (fun x ↦ (c x)⁻¹ ^ 2) (Icc a b) volume :=
  if hab : a ≤ b then (hc a b hab).2 else by simp [Icc_eq_empty hab]

/-- A.e. strong measurability of `(c x)⁻¹ ^ 2` on `[a, b]` from `IsInvSqLocIntegrable c`. -/
theorem IsInvSqLocIntegrable.aestronglyMeasurable {c : ℝ → ℝ} (hc : IsInvSqLocIntegrable c)
    (a b : ℝ) : AEStronglyMeasurable (fun x ↦ (c x)⁻¹ ^ 2) (volume.restrict (Icc a b)) :=
  (hc.integrableOn a b).aestronglyMeasurable

/-- Closure of `IsInvSqLocIntegrable` under a.e. equality of `(c x)⁻¹ ^ 2`. -/
theorem IsInvSqLocIntegrable.congr_ae {c c' : ℝ → ℝ} (hc : IsInvSqLocIntegrable c)
    (h : ∀ᵐ x, (c x)⁻¹ ^ 2 = (c' x)⁻¹ ^ 2) : IsInvSqLocIntegrable c' := fun a b hab ↦
  let h1 := (hc a b hab).2.congr_fun_ae (ae_restrict_of_ae h); ⟨h1.aestronglyMeasurable, h1⟩

/-- Closure of `IsInvSqLocIntegrable` under a.e. equality of wave speeds. -/
theorem IsInvSqLocIntegrable.congr_ae_fun {c c' : ℝ → ℝ} (hc : IsInvSqLocIntegrable c)
    (h : c =ᵐ[volume] c') : IsInvSqLocIntegrable c' := hc.congr_ae (h.mono fun _ hx ↦ by rw [hx])

/-- Any constant real wave speed is admissible under `IsInvSqLocIntegrable`. -/
theorem isInvSqLocIntegrable_const (c₀ : ℝ) : IsInvSqLocIntegrable (fun _ ↦ c₀) := fun _ _ _ ↦
  let h : IntegrableOn (fun _ : ℝ ↦ c₀⁻¹ ^ 2) _ volume := continuousOn_const.integrableOn_Icc
  ⟨h.aestronglyMeasurable, h⟩

/-- Translation invariance of `IsInvSqLocIntegrable`. -/
theorem IsInvSqLocIntegrable.shift {c : ℝ → ℝ} (hc : IsInvSqLocIntegrable c) (δ : ℝ) :
    IsInvSqLocIntegrable (fun x ↦ c (x + δ)) := fun a b _ ↦ by
  have hm := (measurePreserving_add_right (volume : Measure ℝ) δ).restrict_preimage
    (s := Icc (a + δ) (b + δ)) measurableSet_Icc
  rw [show (fun x ↦ x + δ) ⁻¹' Icc (a + δ) (b + δ) = Icc a b by ext x; simp [mem_Icc]] at hm
  let h1 := hm.integrable_comp_of_integrable (hc.integrableOn (a + δ) (b + δ))
  exact ⟨h1.aestronglyMeasurable, h1⟩

end WaveSpeed

section SolDefs

/-- Carathéodory integral solution `(u, v)` on `[a, b]` of `u' = v`, `v' = -(ω² / c²) u`. -/
@[expose] def IsHelmholtzSolOn (c : ℝ → ℝ) (ω : ℂ) (a b : ℝ) (u v : ℝ → ℂ) : Prop :=
  ContinuousOn u (Icc a b) ∧ ContinuousOn v (Icc a b) ∧ ∀ t ∈ Icc a b,
    u t = u a + ∫ s in a..t, v s ∧ v t = v a - ω ^ 2 * ∫ s in a..t, ((c s : ℂ)⁻¹ ^ 2) * u s

@[simp, grind =] theorem isHelmholtzSolOn_iff (c : ℝ → ℝ) (ω : ℂ) (a b : ℝ) (u v : ℝ → ℂ) :
    IsHelmholtzSolOn c ω a b u v ↔ ContinuousOn u (Icc a b) ∧ ContinuousOn v (Icc a b) ∧
      ∀ t ∈ Icc a b, u t = u a + ∫ s in a..t, v s ∧
        v t = v a - ω ^ 2 * ∫ s in a..t, ((c s : ℂ)⁻¹ ^ 2) * u s := Iff.rfl

/-- Real Carathéodory integral solution `(u, v)` on `[a, b]` of `u' = v`, `v' = -(ω² / c²) u`. -/
@[expose] def IsRealHelmholtzSolOn (c : ℝ → ℝ) (ω a b : ℝ) (u v : ℝ → ℝ) : Prop :=
  ContinuousOn u (Icc a b) ∧ ContinuousOn v (Icc a b) ∧ ∀ t ∈ Icc a b,
    u t = u a + ∫ s in a..t, v s ∧ v t = v a - ω ^ 2 * ∫ s in a..t, ((c s)⁻¹ ^ 2) * u s

@[simp, grind =] theorem isRealHelmholtzSolOn_iff (c : ℝ → ℝ) (ω a b : ℝ) (u v : ℝ → ℝ) :
    IsRealHelmholtzSolOn c ω a b u v ↔ ContinuousOn u (Icc a b) ∧ ContinuousOn v (Icc a b) ∧
      ∀ t ∈ Icc a b, u t = u a + ∫ s in a..t, v s ∧
        v t = v a - ω ^ 2 * ∫ s in a..t, ((c s)⁻¹ ^ 2) * u s := Iff.rfl

/-- Global complex Carathéodory Helmholtz solution on `ℝ`. -/
@[expose] def IsHelmholtzSol (c : ℝ → ℝ) (ω : ℂ) (u v : ℝ → ℂ) : Prop :=
  ∀ a b : ℝ, a ≤ b → IsHelmholtzSolOn c ω a b u v

@[grind =] theorem isHelmholtzSol_iff (c : ℝ → ℝ) (ω : ℂ) (u v : ℝ → ℂ) :
    IsHelmholtzSol c ω u v ↔ ∀ a b : ℝ, a ≤ b → IsHelmholtzSolOn c ω a b u v := Iff.rfl

/-- Global real Carathéodory Helmholtz solution on `ℝ`. -/
@[expose] def IsRealHelmholtzSol (c : ℝ → ℝ) (ω : ℝ) (u v : ℝ → ℝ) : Prop :=
  ∀ a b : ℝ, a ≤ b → IsRealHelmholtzSolOn c ω a b u v

@[grind =] theorem isRealHelmholtzSol_iff (c : ℝ → ℝ) (ω : ℝ) (u v : ℝ → ℝ) :
    IsRealHelmholtzSol c ω u v ↔ ∀ a b : ℝ, a ≤ b → IsRealHelmholtzSolOn c ω a b u v := Iff.rfl

end SolDefs

section SolUnified

private def IsHelmholtzSolOnK {𝕜 : Type*} [RCLike 𝕜] (c : ℝ → ℝ) (ω : 𝕜) (a b : ℝ)
    (u v : ℝ → 𝕜) : Prop := ContinuousOn u (Icc a b) ∧ ContinuousOn v (Icc a b) ∧
  ∀ t ∈ Icc a b, u t = u a + ∫ s in a..t, v s ∧
    v t = v a - ω ^ 2 * ∫ s in a..t, (algebraMap ℝ 𝕜 ((c s)⁻¹ ^ 2)) * u s

private lemma isHelmholtzSolOn_iff_K {c : ℝ → ℝ} {ω : ℂ} {a b : ℝ} {u v : ℝ → ℂ} :
    IsHelmholtzSolOn c ω a b u v ↔ IsHelmholtzSolOnK c ω a b u v := by
  simp only [IsHelmholtzSolOn, IsHelmholtzSolOnK, Complex.coe_algebraMap,
    Complex.ofReal_pow, Complex.ofReal_inv]

private lemma integrableOn_invSq_mul_of_continuousOn {𝕜 : Type*} [RCLike 𝕜] {c : ℝ → ℝ}
    {u : ℝ → 𝕜} {a b : ℝ} (hc : IntegrableOn (fun x ↦ (c x)⁻¹ ^ 2) (Icc a b) volume)
    (hu : ContinuousOn u (Icc a b)) :
    IntegrableOn (fun s ↦ (algebraMap ℝ 𝕜 ((c s)⁻¹ ^ 2)) * u s) (Icc a b) volume := by
  by_cases hab : a ≤ b
  · obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hu
    refine (hc.norm.mul_const (max M 0)).mono' ((RCLike.continuous_ofReal.comp_aestronglyMeasurable
      hc.aestronglyMeasurable).mul (hu.aestronglyMeasurable measurableSet_Icc)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs; rw [norm_mul, norm_algebraMap']
    exact mul_le_mul_of_nonneg_left ((hM s hs).trans (le_max_left M 0)) (norm_nonneg _)
  · simp [Icc_eq_empty hab]

private lemma intervalIntegrable_invSq_mul {𝕜 : Type*} [RCLike 𝕜] {c : ℝ → ℝ} {u : ℝ → 𝕜}
    {a b x y : ℝ} (hc : IntegrableOn (fun s ↦ (c s)⁻¹ ^ 2) (Icc a b) volume)
    (hu : ContinuousOn u (Icc a b)) (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    IntervalIntegrable (fun s ↦ (algebraMap ℝ 𝕜 ((c s)⁻¹ ^ 2)) * u s) volume x y :=
  let hg := integrableOn_invSq_mul_of_continuousOn hc hu
  if hxy : x ≤ y then (intervalIntegrable_iff_integrableOn_Icc_of_le hxy).mpr
    (hg.mono_set (Icc_subset_Icc hx.1 hy.2))
  else ((intervalIntegrable_iff_integrableOn_Icc_of_le (le_of_not_ge hxy)).mpr
    (hg.mono_set (Icc_subset_Icc hy.1 hx.2))).symm

private lemma intervalIntegrable_of_continuousOn {E : Type*} [NormedAddCommGroup E]
    {v : ℝ → E} {a b x y : ℝ} (hv : ContinuousOn v (Icc a b)) (hx : x ∈ Icc a b)
    (hy : y ∈ Icc a b) : IntervalIntegrable v volume x y :=
  if hxy : x ≤ y then (hv.mono (Icc_subset_Icc hx.1 hy.2)).intervalIntegrable_of_Icc hxy
  else ((hv.mono (Icc_subset_Icc hy.1 hx.2)).intervalIntegrable_of_Icc (le_of_not_ge hxy)).symm

private lemma IsHelmholtzSolOnK.add {𝕜 : Type*} [RCLike 𝕜] {c : ℝ → ℝ} {ω : 𝕜} {a b : ℝ}
    {u₁ v₁ u₂ v₂ : ℝ → 𝕜} (hc : IntegrableOn (fun x ↦ (c x)⁻¹ ^ 2) (Icc a b) volume)
    (h₁ : IsHelmholtzSolOnK c ω a b u₁ v₁) (h₂ : IsHelmholtzSolOnK c ω a b u₂ v₂) :
    IsHelmholtzSolOnK c ω a b (u₁ + u₂) (v₁ + v₂) :=
  ⟨h₁.1.add h₂.1, h₁.2.1.add h₂.2.1, fun t ht ↦
    let ha : a ∈ Icc a b := left_mem_Icc.mpr (ht.1.trans ht.2)
    ⟨by simp only [Pi.add_apply, intervalIntegral.integral_add
        (intervalIntegrable_of_continuousOn h₁.2.1 ha ht)
        (intervalIntegrable_of_continuousOn h₂.2.1 ha ht), (h₁.2.2 t ht).1, (h₂.2.2 t ht).1]; ring,
      by simp only [Pi.add_apply, mul_add]
         rw [intervalIntegral.integral_add (intervalIntegrable_invSq_mul hc h₁.1 ha ht)
           (intervalIntegrable_invSq_mul hc h₂.1 ha ht), (h₁.2.2 t ht).2, (h₂.2.2 t ht).2]; ring⟩⟩

private lemma IsHelmholtzSolOnK.smul {𝕜 : Type*} [RCLike 𝕜] {c : ℝ → ℝ} {ω : 𝕜} {a b : ℝ}
    {u v : ℝ → 𝕜} (α : 𝕜) (h : IsHelmholtzSolOnK c ω a b u v) :
    IsHelmholtzSolOnK c ω a b (fun t ↦ α * u t) (fun t ↦ α * v t) :=
  ⟨continuousOn_const.mul h.1, continuousOn_const.mul h.2.1, fun t ht ↦
    ⟨by dsimp only; rw [intervalIntegral.integral_const_mul, (h.2.2 t ht).1]; ring,
      by dsimp only; simp_rw [show ∀ s, (algebraMap ℝ 𝕜 ((c s)⁻¹ ^ 2)) * (α * u s) =
          α * ((algebraMap ℝ 𝕜 ((c s)⁻¹ ^ 2)) * u s) by intro s; ring,
          intervalIntegral.integral_const_mul, (h.2.2 t ht).2]; ring⟩⟩

private lemma IsHelmholtzSolOnK.mono {𝕜 : Type*} [RCLike 𝕜] {c : ℝ → ℝ} {ω : 𝕜} {a b a' b' : ℝ}
    {u v : ℝ → 𝕜} (hc : IntegrableOn (fun x ↦ (c x)⁻¹ ^ 2) (Icc a b) volume)
    (hsub : Icc a' b' ⊆ Icc a b) (h : IsHelmholtzSolOnK c ω a b u v) :
    IsHelmholtzSolOnK c ω a' b' u v :=
  ⟨h.1.mono hsub, h.2.1.mono hsub, fun t ht ↦
    let ha' := hsub (left_mem_Icc.mpr (ht.1.trans ht.2)); let htb := hsub ht
    let ha : a ∈ Icc a b := left_mem_Icc.mpr (ha'.1.trans ha'.2)
    ⟨by rw [(h.2.2 t htb).1, (h.2.2 a' ha').1, ← intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_of_continuousOn h.2.1 ha ha')
        (intervalIntegrable_of_continuousOn h.2.1 ha' htb)]; ring,
      by rw [(h.2.2 t htb).2, (h.2.2 a' ha').2, ← intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_invSq_mul hc h.1 ha ha')
        (intervalIntegrable_invSq_mul hc h.1 ha' htb)]; ring⟩⟩

private lemma IsHelmholtzSolOnK.trans {𝕜 : Type*} [RCLike 𝕜] {c : ℝ → ℝ} {ω : 𝕜} {a b d : ℝ}
    {u v : ℝ → 𝕜} (hc : IntegrableOn (fun x ↦ (c x)⁻¹ ^ 2) (Icc a d) volume) (hab : a ≤ b)
    (hbd : b ≤ d) (h₁ : IsHelmholtzSolOnK c ω a b u v) (h₂ : IsHelmholtzSolOnK c ω b d u v) :
    IsHelmholtzSolOnK c ω a d u v :=
  have hu_c : ContinuousOn u (Icc a d) := by
    simpa only [Icc_union_Icc_eq_Icc hab hbd] using
      h₁.1.union_of_isClosed h₂.1 isClosed_Icc isClosed_Icc
  have hv_c : ContinuousOn v (Icc a d) := by
    simpa only [Icc_union_Icc_eq_Icc hab hbd] using
      h₁.2.1.union_of_isClosed h₂.2.1 isClosed_Icc isClosed_Icc
  ⟨hu_c, hv_c, fun t ht ↦ by
    rcases le_or_gt t b with htb | hbt
    · exact h₁.2.2 t ⟨ht.1, htb⟩
    · have ha : a ∈ Icc a d := left_mem_Icc.mpr (hab.trans hbd); have hb : b ∈ Icc a d := ⟨hab, hbd⟩
      exact ⟨by rw [(h₂.2.2 t ⟨hbt.le, ht.2⟩).1, (h₁.2.2 b (right_mem_Icc.mpr hab)).1,
          ← intervalIntegral.integral_add_adjacent_intervals
            (intervalIntegrable_of_continuousOn hv_c ha hb)
            (intervalIntegrable_of_continuousOn hv_c hb ht)]; ring,
        by rw [(h₂.2.2 t ⟨hbt.le, ht.2⟩).2, (h₁.2.2 b (right_mem_Icc.mpr hab)).2,
            ← intervalIntegral.integral_add_adjacent_intervals
              (intervalIntegrable_invSq_mul hc hu_c ha hb)
              (intervalIntegrable_invSq_mul hc hu_c hb ht)]; ring⟩⟩

private lemma isHelmholtzSolOnK_of_hasDerivAt {𝕜 : Type*} [RCLike 𝕜] {c : ℝ → ℝ} {ω : 𝕜}
    {u v : ℝ → 𝕜} (hc : IsInvSqLocIntegrable c) (hu : ∀ t, HasDerivAt u (v t) t)
    (hv : ∀ t, HasDerivAt v (-(ω ^ 2 / (c t : 𝕜) ^ 2) * u t) t) {a b : ℝ} (hab : a ≤ b) :
    IsHelmholtzSolOnK c ω a b u v :=
  have hu_c := continuous_iff_continuousAt.mpr fun t ↦ (hu t).continuousAt
  have hv_c := continuous_iff_continuousAt.mpr fun t ↦ (hv t).continuousAt
  ⟨hu_c.continuousOn, hv_c.continuousOn, fun t ht ↦ by
    have heq : (fun s ↦ -(ω ^ 2 / (c s : 𝕜) ^ 2) * u s) =
        fun s ↦ -(ω ^ 2) * (algebraMap ℝ 𝕜 ((c s)⁻¹ ^ 2) * u s) := funext fun s ↦ by
      simp only [RCLike.algebraMap_eq_ofReal, div_eq_mul_inv, inv_pow, map_pow, map_inv₀]; ring
    have hu_int : IntervalIntegrable (fun s ↦ -(ω ^ 2 / (c s : 𝕜) ^ 2) * u s) volume a t := by
      rw [heq]; exact (intervalIntegrable_invSq_mul (hc.integrableOn a b) hu_c.continuousOn
        (left_mem_Icc.mpr hab) ht).const_mul (-(ω ^ 2))
    have hftc_u := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hu s)
      (hv_c.intervalIntegrable a t)
    have hftc_v := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hv s) hu_int
    rw [heq, intervalIntegral.integral_const_mul] at hftc_v
    exact ⟨by linear_combination -hftc_u, by linear_combination -hftc_v⟩⟩

private lemma ac_and_derivs_of_isHelmholtzSolOnK {𝕜 : Type*} [RCLike 𝕜] {c : ℝ → ℝ} {ω : 𝕜}
    {a b : ℝ} {u v : ℝ → 𝕜} (hc : IntegrableOn (fun x ↦ (c x)⁻¹ ^ 2) (Icc a b) volume)
    (hab : a ≤ b) (h : IsHelmholtzSolOnK c ω a b u v) :
    AbsolutelyContinuousOnInterval u a b ∧ AbsolutelyContinuousOnInterval v a b ∧
    ∀ᵐ s ∂volume.restrict (Icc a b),
      HasDerivAt u (v s) s ∧ HasDerivAt v (-(ω ^ 2) * algebraMap ℝ 𝕜 ((c s)⁻¹ ^ 2) * u s) s :=
  let hu_ac := (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
    hab h.2.1.integrableOn_Icc).mpr fun r hr ↦ (h.2.2 r hr).1
  let hv_ac := (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
    hab (show IntegrableOn (fun s ↦ -(ω ^ 2) * algebraMap ℝ 𝕜 ((c s)⁻¹ ^ 2) * u s) (Icc a b) volume
      by simpa only [IntegrableOn, smul_eq_mul, mul_assoc] using
        Integrable.const_mul (integrableOn_invSq_mul_of_continuousOn hc h.1) (-(ω ^ 2)))).mpr
    fun r hr ↦ by
      rw [show (∫ s in a..r, -(ω ^ 2) * algebraMap ℝ 𝕜 ((c s)⁻¹ ^ 2) * u s) =
        -(ω ^ 2 * ∫ s in a..r, algebraMap ℝ 𝕜 ((c s)⁻¹ ^ 2) * u s) by
          simp_rw [mul_assoc, intervalIntegral.integral_const_mul, neg_mul], ← sub_eq_add_neg]
      exact (h.2.2 r hr).2
  ⟨hu_ac.1, hv_ac.1, hu_ac.2.mp (hv_ac.2.mono fun _ hdv hdu ↦ ⟨hdu, hdv⟩)⟩

/-- Absolute continuity and a.e. differentiability of real Carathéodory Helmholtz solutions on
`[a, b]`. -/
theorem IsRealHelmholtzSolOn.absolutelyContinuous_and_ae_hasDerivAt {c : ℝ → ℝ} {ω a b : ℝ}
    {u v : ℝ → ℝ} (hc : IsInvSqLocIntegrable c) (hab : a ≤ b)
    (h : IsRealHelmholtzSolOn c ω a b u v) :
    AbsolutelyContinuousOnInterval u a b ∧ AbsolutelyContinuousOnInterval v a b ∧
    ∀ᵐ s ∂volume.restrict (Icc a b),
      HasDerivAt u (v s) s ∧ HasDerivAt v (-(ω ^ 2) * ((c s)⁻¹ ^ 2) * u s) s :=
  ac_and_derivs_of_isHelmholtzSolOnK (hc.integrableOn a b) hab h

/-- Absolute continuity and a.e. differentiability of complex Carathéodory Helmholtz solutions on
`[a, b]`. -/
theorem IsHelmholtzSolOn.absolutelyContinuous_and_ae_hasDerivAt {c : ℝ → ℝ} {ω : ℂ} {a b : ℝ}
    {u v : ℝ → ℂ} (hc : IsInvSqLocIntegrable c) (hab : a ≤ b)
    (h : IsHelmholtzSolOn c ω a b u v) :
    AbsolutelyContinuousOnInterval u a b ∧ AbsolutelyContinuousOnInterval v a b ∧
    ∀ᵐ s ∂volume.restrict (Icc a b),
      HasDerivAt u (v s) s ∧ HasDerivAt v (-(ω ^ 2) * ((c s : ℂ)⁻¹ ^ 2) * u s) s := by
  simpa only [Complex.coe_algebraMap, Complex.ofReal_pow, Complex.ofReal_inv] using
    ac_and_derivs_of_isHelmholtzSolOnK (hc.integrableOn a b) hab (isHelmholtzSolOn_iff_K.mp h)

end SolUnified

section LinearClosureAndSplitting

/-- The zero pair `(0, 0)` is a Carathéodory Helmholtz solution on any `[a, b]`. -/
theorem isHelmholtzSolOn_zero (c : ℝ → ℝ) (ω : ℂ) (a b : ℝ) : IsHelmholtzSolOn c ω a b 0 0 :=
  ⟨continuousOn_const, continuousOn_const, fun _ _ ↦ by simp⟩

/-- The zero pair `(0, 0)` is a real Carathéodory Helmholtz solution on any `[a, b]`. -/
theorem isRealHelmholtzSolOn_zero (c : ℝ → ℝ) (ω a b : ℝ) : IsRealHelmholtzSolOn c ω a b 0 0 :=
  ⟨continuousOn_const, continuousOn_const, fun _ _ ↦ by simp⟩

/-- Sum of two complex Carathéodory Helmholtz solutions on `[a, b]`. -/
theorem IsHelmholtzSolOn.add {c : ℝ → ℝ} {ω : ℂ} {a b : ℝ} {u₁ v₁ u₂ v₂ : ℝ → ℂ}
    (hc : IsInvSqLocIntegrable c) (h₁ : IsHelmholtzSolOn c ω a b u₁ v₁)
    (h₂ : IsHelmholtzSolOn c ω a b u₂ v₂) : IsHelmholtzSolOn c ω a b (u₁ + u₂) (v₁ + v₂) :=
  isHelmholtzSolOn_iff_K.mpr
    ((isHelmholtzSolOn_iff_K.mp h₁).add (hc.integrableOn a b) (isHelmholtzSolOn_iff_K.mp h₂))

/-- Sum of two real Carathéodory Helmholtz solutions on `[a, b]`. -/
theorem IsRealHelmholtzSolOn.add {c : ℝ → ℝ} {ω a b : ℝ} {u₁ v₁ u₂ v₂ : ℝ → ℝ}
    (hc : IsInvSqLocIntegrable c) (h₁ : IsRealHelmholtzSolOn c ω a b u₁ v₁)
    (h₂ : IsRealHelmholtzSolOn c ω a b u₂ v₂) : IsRealHelmholtzSolOn c ω a b (u₁ + u₂) (v₁ + v₂) :=
  IsHelmholtzSolOnK.add (hc.integrableOn a b) h₁ h₂

/-- Scalar multiple of a complex Carathéodory Helmholtz solution on `[a, b]`. -/
theorem IsHelmholtzSolOn.smul {c : ℝ → ℝ} {ω : ℂ} {a b : ℝ} {u v : ℝ → ℂ} (α : ℂ)
    (h : IsHelmholtzSolOn c ω a b u v) :
    IsHelmholtzSolOn c ω a b (fun t ↦ α * u t) (fun t ↦ α * v t) :=
  isHelmholtzSolOn_iff_K.mpr ((isHelmholtzSolOn_iff_K.mp h).smul α)

/-- Scalar multiple of a real Carathéodory Helmholtz solution on `[a, b]`. -/
theorem IsRealHelmholtzSolOn.smul {c : ℝ → ℝ} {ω a b : ℝ} {u v : ℝ → ℝ} (α : ℝ)
    (h : IsRealHelmholtzSolOn c ω a b u v) :
    IsRealHelmholtzSolOn c ω a b (fun t ↦ α * u t) (fun t ↦ α * v t) := IsHelmholtzSolOnK.smul α h

/-- Negation of a complex Carathéodory Helmholtz solution on `[a, b]`. -/
theorem IsHelmholtzSolOn.neg {c : ℝ → ℝ} {ω : ℂ} {a b : ℝ} {u v : ℝ → ℂ}
    (h : IsHelmholtzSolOn c ω a b u v) : IsHelmholtzSolOn c ω a b (-u) (-v) := by
  convert h.smul (-1) using 1 <;> ext t <;> simp

/-- Negation of a real Carathéodory Helmholtz solution on `[a, b]`. -/
theorem IsRealHelmholtzSolOn.neg {c : ℝ → ℝ} {ω a b : ℝ} {u v : ℝ → ℝ}
    (h : IsRealHelmholtzSolOn c ω a b u v) : IsRealHelmholtzSolOn c ω a b (-u) (-v) := by
  convert h.smul (-1) using 1 <;> ext t <;> simp

/-- Lifting a real Carathéodory Helmholtz solution on `[a, b]` to `ℂ`. -/
theorem IsRealHelmholtzSolOn.toComplex {c : ℝ → ℝ} {ω a b : ℝ} {u v : ℝ → ℝ}
    (h : IsRealHelmholtzSolOn c ω a b u v) :
    IsHelmholtzSolOn c (ω : ℂ) a b (fun t ↦ (u t : ℂ)) (fun t ↦ (v t : ℂ)) :=
  ⟨Complex.continuous_ofReal.comp_continuousOn h.1,
    Complex.continuous_ofReal.comp_continuousOn h.2.1, fun t ht ↦ by
    have h1 := h.2.2 t ht; have h2 := congrArg Complex.ofReal h1.2; push_cast at h2
    refine ⟨by dsimp; rw [intervalIntegral.integral_ofReal, h1.1, Complex.ofReal_add], ?_⟩
    dsimp; simp_rw [show ∀ s, ((c s : ℂ)⁻¹ ^ 2) * (u s : ℂ) = (((c s)⁻¹ ^ 2 * u s : ℝ) : ℂ) by
      intro s; push_cast; ring]; rwa [intervalIntegral.integral_ofReal]⟩

/-- Lifting a global real Carathéodory Helmholtz solution to `ℂ`. -/
theorem IsRealHelmholtzSol.toComplex {c : ℝ → ℝ} {ω : ℝ} {u v : ℝ → ℝ}
    (h : IsRealHelmholtzSol c ω u v) :
    IsHelmholtzSol c (ω : ℂ) (fun t ↦ (u t : ℂ)) (fun t ↦ (v t : ℂ)) :=
  fun a b hab ↦ (h a b hab).toComplex

private lemma IsHelmholtzSolOn.proj {c : ℝ → ℝ} {ω : ℂ} {a b : ℝ} {u v : ℝ → ℂ}
    (hc : IsInvSqLocIntegrable c) (hω : ω.im = 0) (L : ℂ →L[ℝ] ℝ)
    (hL : ∀ r : ℝ, ∀ z : ℂ, L ((r : ℂ) * z) = r * L z) (h : IsHelmholtzSolOn c ω a b u v) :
    IsRealHelmholtzSolOn c ω.re a b (fun t ↦ L (u t)) (fun t ↦ L (v t)) := by
  refine ⟨L.continuous.comp_continuousOn h.1, L.continuous.comp_continuousOn h.2.1, fun t ht ↦ ?_⟩
  have ha : a ∈ Icc a b := left_mem_Icc.mpr (ht.1.trans ht.2)
  have hu : IntervalIntegrable (fun s ↦ ((c s : ℂ)⁻¹ ^ 2) * u s) volume a t := by
    simpa only [Complex.coe_algebraMap, Complex.ofReal_pow, Complex.ofReal_inv] using
      intervalIntegrable_invSq_mul (hc.integrableOn a b) h.1 ha ht
  refine ⟨by have := congrArg L (h.2.2 t ht).1; rwa [map_add, ← L.intervalIntegral_comp_comm
      (intervalIntegrable_of_continuousOn h.2.1 ha ht)] at this, ?_⟩
  have h2 := congrArg L (h.2.2 t ht).2; have hωeq : ω = (ω.re : ℂ) := Complex.ext rfl hω
  rw [map_sub, hωeq, ← Complex.ofReal_pow, hL (ω.re ^ 2), ← L.intervalIntegral_comp_comm hu] at h2
  refine h2.trans ?_; congr 2; exact intervalIntegral.integral_congr fun s _ ↦ by
    rw [← Complex.ofReal_inv, ← Complex.ofReal_pow, hL]

/-- Real part of a complex Carathéodory Helmholtz solution for real frequency (`ω.im = 0`). -/
theorem IsHelmholtzSolOn.re {c : ℝ → ℝ} {ω : ℂ} {a b : ℝ} {u v : ℝ → ℂ}
    (hc : IsInvSqLocIntegrable c) (hω : ω.im = 0) (h : IsHelmholtzSolOn c ω a b u v) :
    IsRealHelmholtzSolOn c ω.re a b (fun t ↦ (u t).re) (fun t ↦ (v t).re) :=
  h.proj hc hω Complex.reCLM Complex.re_ofReal_mul

/-- Imaginary part of a complex Carathéodory Helmholtz solution for real frequency (`ω.im = 0`). -/
theorem IsHelmholtzSolOn.im {c : ℝ → ℝ} {ω : ℂ} {a b : ℝ} {u v : ℝ → ℂ}
    (hc : IsInvSqLocIntegrable c) (hω : ω.im = 0) (h : IsHelmholtzSolOn c ω a b u v) :
    IsRealHelmholtzSolOn c ω.re a b (fun t ↦ (u t).im) (fun t ↦ (v t).im) :=
  h.proj hc hω Complex.imCLM Complex.im_ofReal_mul

/-- Real part of a global complex Carathéodory Helmholtz solution for `ω.im = 0`. -/
theorem IsHelmholtzSol.re {c : ℝ → ℝ} {ω : ℂ} {u v : ℝ → ℂ} (hc : IsInvSqLocIntegrable c)
    (hω : ω.im = 0) (h : IsHelmholtzSol c ω u v) :
    IsRealHelmholtzSol c ω.re (fun t ↦ (u t).re) (fun t ↦ (v t).re) :=
  fun a b hab ↦ (h a b hab).re hc hω

/-- Imaginary part of a global complex Carathéodory Helmholtz solution for `ω.im = 0`. -/
theorem IsHelmholtzSol.im {c : ℝ → ℝ} {ω : ℂ} {u v : ℝ → ℂ} (hc : IsInvSqLocIntegrable c)
    (hω : ω.im = 0) (h : IsHelmholtzSol c ω u v) :
    IsRealHelmholtzSol c ω.re (fun t ↦ (u t).im) (fun t ↦ (v t).im) :=
  fun a b hab ↦ (h a b hab).im hc hω

/-- Subinterval restriction for complex Carathéodory Helmholtz solutions. -/
theorem IsHelmholtzSolOn.mono {c : ℝ → ℝ} {ω : ℂ} {a b a' b' : ℝ} {u v : ℝ → ℂ}
    (hc : IsInvSqLocIntegrable c) (hsub : Icc a' b' ⊆ Icc a b)
    (h : IsHelmholtzSolOn c ω a b u v) : IsHelmholtzSolOn c ω a' b' u v :=
  isHelmholtzSolOn_iff_K.mpr ((isHelmholtzSolOn_iff_K.mp h).mono (hc.integrableOn a b) hsub)

/-- Subinterval restriction for real Carathéodory Helmholtz solutions. -/
theorem IsRealHelmholtzSolOn.mono {c : ℝ → ℝ} {ω a b a' b' : ℝ} {u v : ℝ → ℝ}
    (hc : IsInvSqLocIntegrable c) (hsub : Icc a' b' ⊆ Icc a b)
    (h : IsRealHelmholtzSolOn c ω a b u v) : IsRealHelmholtzSolOn c ω a' b' u v :=
  IsHelmholtzSolOnK.mono (hc.integrableOn a b) hsub h

/-- Concatenation of adjacent complex Carathéodory Helmholtz solutions. -/
theorem IsHelmholtzSolOn.trans {c : ℝ → ℝ} {ω : ℂ} {a b d : ℝ} {u v : ℝ → ℂ}
    (hc : IsInvSqLocIntegrable c) (hab : a ≤ b) (hbd : b ≤ d) (h₁ : IsHelmholtzSolOn c ω a b u v)
    (h₂ : IsHelmholtzSolOn c ω b d u v) : IsHelmholtzSolOn c ω a d u v :=
  isHelmholtzSolOn_iff_K.mpr ((isHelmholtzSolOn_iff_K.mp h₁).trans
    (hc.integrableOn a d) hab hbd (isHelmholtzSolOn_iff_K.mp h₂))

/-- Concatenation of adjacent real Carathéodory Helmholtz solutions. -/
theorem IsRealHelmholtzSolOn.trans {c : ℝ → ℝ} {ω a b d : ℝ} {u v : ℝ → ℝ}
    (hc : IsInvSqLocIntegrable c) (hab : a ≤ b) (hbd : b ≤ d)
    (h₁ : IsRealHelmholtzSolOn c ω a b u v) (h₂ : IsRealHelmholtzSolOn c ω b d u v) :
    IsRealHelmholtzSolOn c ω a d u v := IsHelmholtzSolOnK.trans (hc.integrableOn a d) hab hbd h₁ h₂

/-- Global complex Carathéodory Helmholtz solution from adjacent half-lines `(-∞, x₀]` and
`[x₀, +∞)`. -/
theorem isHelmholtzSol_of_split {c : ℝ → ℝ} {ω : ℂ} (hc : IsInvSqLocIntegrable c) (x₀ : ℝ)
    {u v : ℝ → ℂ} (hL : ∀ a : ℝ, a ≤ x₀ → IsHelmholtzSolOn c ω a x₀ u v)
    (hR : ∀ b : ℝ, x₀ ≤ b → IsHelmholtzSolOn c ω x₀ b u v) :
    IsHelmholtzSol c ω u v := fun a b hab ↦ by
  rcases le_total b x₀ with hbx | hxb
  · exact (hL a (hab.trans hbx)).mono hc (Icc_subset_Icc_right hbx)
  · rcases le_total x₀ a with hxa | hax
    · exact (hR b (hxa.trans hab)).mono hc (Icc_subset_Icc_left hxa)
    · exact (hL a hax).trans hc hax hxb (hR b hxb)

/-- **Classical-to-Carathéodory bridge (complex).** -/
theorem isHelmholtzSol_of_hasDerivAt {c : ℝ → ℝ} {ω : ℂ} {u v : ℝ → ℂ}
    (hc : IsInvSqLocIntegrable c) (hu : ∀ t, HasDerivAt u (v t) t)
    (hv : ∀ t, HasDerivAt v (-(ω ^ 2 / (c t : ℂ) ^ 2) * u t) t) : IsHelmholtzSol c ω u v :=
  fun _ _ hab ↦ isHelmholtzSolOn_iff_K.mpr (isHelmholtzSolOnK_of_hasDerivAt hc hu hv hab)

/-- **Classical-to-Carathéodory bridge (real).** -/
theorem isRealHelmholtzSol_of_hasDerivAt {c : ℝ → ℝ} {ω : ℝ} {u v : ℝ → ℝ}
    (hc : IsInvSqLocIntegrable c) (hu : ∀ t, HasDerivAt u (v t) t)
    (hv : ∀ t, HasDerivAt v (-(ω ^ 2 / (c t) ^ 2) * u t) t) : IsRealHelmholtzSol c ω u v :=
  fun _ _ hab ↦ isHelmholtzSolOnK_of_hasDerivAt hc hu hv hab

end LinearClosureAndSplitting

section CaratheodoryWellPosedness

private noncomputable def helmholtzLin {𝕜 : Type*} [RCLike 𝕜] (q : 𝕜) : (𝕜 × 𝕜) →L[ℝ] (𝕜 × 𝕜) where
  toFun p := (p.2, q * p.1); map_add' _ _ := by simp [mul_add]
  map_smul' _ _ := by ext <;> simp [Algebra.smul_def, mul_left_comm]
  cont := continuous_snd.prodMk (continuous_const.mul continuous_fst)

private lemma isCaratheodoryLipschitzOn_helmholtz {𝕜 : Type*} [RCLike 𝕜] (c : ℝ → ℝ) (ω : 𝕜)
    {a b : ℝ} (hab : a ≤ b) (hc : IntegrableOn (fun x ↦ (c x)⁻¹ ^ 2) (Icc a b) volume) :
    ODE.IsCaratheodoryLipschitzOn
      (fun x (p : 𝕜 × 𝕜) ↦ helmholtzLin (-(ω ^ 2) * algebraMap ℝ 𝕜 ((c x)⁻¹ ^ 2)) p + 0)
      a b (fun x ↦ ‖helmholtzLin (-(ω ^ 2) * algebraMap ℝ 𝕜 ((c x)⁻¹ ^ 2))‖) := by
  have hA : AEStronglyMeasurable (fun x ↦ helmholtzLin (-(ω ^ 2) * algebraMap ℝ 𝕜 ((c x)⁻¹ ^ 2)))
      (volume.restrict (Icc a b)) :=
    (LipschitzWith.of_dist_le_mul (K := 1) fun q₁ q₂ ↦ by
      rw [dist_eq_norm, NNReal.coe_one, one_mul, dist_eq_norm]
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun p ↦ ?_
      change ‖(p.2 - p.2, q₁ * p.1 - q₂ * p.1)‖ ≤ ‖q₁ - q₂‖ * ‖p‖
      rw [sub_self, ← sub_mul, Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _), norm_mul]
      exact mul_le_mul_of_nonneg_left (le_max_left _ _)
        (norm_nonneg _)).continuous.comp_aestronglyMeasurable
      ((continuous_const.mul RCLike.continuous_ofReal).comp_aestronglyMeasurable
        hc.aestronglyMeasurable)
  refine ODE.isCaratheodoryLipschitzOn_linear hab hA (((continuousOn_const
    (c := (1 : ℝ))).integrableOn_Icc.add (hc.norm.const_mul ‖ω ^ 2‖)).mono' hA.norm
    (Eventually.of_forall fun x ↦ by
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      refine (ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun p ↦ max_le
        ((le_max_right _ _).trans (le_mul_of_one_le_left (le_max_of_le_left (norm_nonneg _))
          (by linarith [norm_nonneg (-(ω ^ 2) * algebraMap ℝ 𝕜 ((c x)⁻¹ ^ 2))])))
        (calc ‖-(ω ^ 2) * algebraMap ℝ 𝕜 ((c x)⁻¹ ^ 2) * p.1‖
            = ‖-(ω ^ 2) * algebraMap ℝ 𝕜 ((c x)⁻¹ ^ 2)‖ * ‖p.1‖ := norm_mul _ _
          _ ≤ (1 + ‖-(ω ^ 2) * algebraMap ℝ 𝕜 ((c x)⁻¹ ^ 2)‖) * max ‖p.1‖ ‖p.2‖ :=
            mul_le_mul (by linarith) (le_max_left _ _) (norm_nonneg _) (by positivity))).trans ?_
      simp only [Pi.add_apply, norm_mul, norm_neg, norm_algebraMap', le_rfl])) integrableOn_zero

private lemma pair_integral_eq_iff_sol {𝕜 : Type*} [RCLike 𝕜] {c : ℝ → ℝ} (ω : 𝕜) {a b : ℝ}
    {u v : ℝ → 𝕜} (hc : IntegrableOn (fun x ↦ (c x)⁻¹ ^ 2) (Icc a b) volume)
    (hu : ContinuousOn u (Icc a b)) (hv : ContinuousOn v (Icc a b)) :
    (∀ t ∈ Icc a b, (u t, v t) = (u a, v a) + ∫ s in a..t,
      (helmholtzLin (-(ω ^ 2) * algebraMap ℝ 𝕜 ((c s)⁻¹ ^ 2)) (u s, v s) + 0)) ↔
    ∀ t ∈ Icc a b, u t = u a + ∫ s in a..t, v s ∧
      v t = v a - ω ^ 2 * ∫ s in a..t, (algebraMap ℝ 𝕜 ((c s)⁻¹ ^ 2)) * u s := by
  have hcomp : ∀ t ∈ Icc a b, (∫ s in a..t,
      (helmholtzLin (-(ω ^ 2) * algebraMap ℝ 𝕜 ((c s)⁻¹ ^ 2)) (u s, v s) + 0)) =
      (∫ s in a..t, v s, -(ω ^ 2 * ∫ s in a..t, (algebraMap ℝ 𝕜 ((c s)⁻¹ ^ 2)) * u s)) := by
    intro t ht; have ha : a ∈ Icc a b := left_mem_Icc.mpr (ht.1.trans ht.2)
    have h1 := intervalIntegrable_of_continuousOn hv ha ht
    have h2 : IntervalIntegrable (fun s ↦ -(ω ^ 2) * algebraMap ℝ 𝕜 ((c s)⁻¹ ^ 2) * u s)
        volume a t := by simpa only [mul_assoc] using
      (intervalIntegrable_invSq_mul hc hu ha ht).const_mul (-(ω ^ 2))
    have hint : IntervalIntegrable (fun s ↦ (v s, -(ω ^ 2) * algebraMap ℝ 𝕜 ((c s)⁻¹ ^ 2) * u s))
        volume a t := ⟨h1.1.prodMk h2.1, h1.2.prodMk h2.2⟩
    have hf := (ContinuousLinearMap.fst ℝ 𝕜 𝕜).intervalIntegral_comp_comm hint
    have hs := (ContinuousLinearMap.snd ℝ 𝕜 𝕜).intervalIntegral_comp_comm hint
    simp only [ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd'] at hf hs
    rw [show (fun s ↦ helmholtzLin (-(ω ^ 2) * algebraMap ℝ 𝕜 ((c s)⁻¹ ^ 2)) (u s, v s) + 0) =
        fun s ↦ (v s, -(ω ^ 2) * algebraMap ℝ 𝕜 ((c s)⁻¹ ^ 2) * u s) from funext fun s ↦ by
      simp only [add_zero, helmholtzLin, ContinuousLinearMap.coe_mk', LinearMap.coe_mk,
        AddHom.coe_mk, mul_assoc]]
    exact Prod.ext hf.symm (by
      rw [← hs]; simp_rw [mul_assoc, intervalIntegral.integral_const_mul, neg_mul])
  exact ⟨fun h t ht ↦ by
      have h0 := h t ht; rw [hcomp t ht, Prod.mk_add_mk, Prod.mk.injEq] at h0
      exact ⟨h0.1, by rw [h0.2, sub_eq_add_neg]⟩,
    fun h t ht ↦ by
      rw [hcomp t ht]; exact Prod.ext (h t ht).1 (by simp [(h t ht).2, sub_eq_add_neg])⟩

private lemma eqOn_helmholtz_of_eq_at {𝕜 : Type*} [RCLike 𝕜] {c : ℝ → ℝ} {ω : 𝕜} {a b t₀ : ℝ}
    {u₁ v₁ u₂ v₂ : ℝ → 𝕜} (hc : IntegrableOn (fun x ↦ (c x)⁻¹ ^ 2) (Icc a b) volume)
    (h₁ : IsHelmholtzSolOnK c ω a b u₁ v₁) (h₂ : IsHelmholtzSolOnK c ω a b u₂ v₂)
    (ht₀ : t₀ ∈ Icc a b) (hu₀ : u₁ t₀ = u₂ t₀) (hv₀ : v₁ t₀ = v₂ t₀) :
    EqOn u₁ u₂ (Icc a b) ∧ EqOn v₁ v₂ (Icc a b) :=
  let hR : Icc t₀ b ⊆ Icc a b := Icc_subset_Icc_left ht₀.1
  let hL : Icc a t₀ ⊆ Icc a b := Icc_subset_Icc_right ht₀.2
  let hfR := isCaratheodoryLipschitzOn_helmholtz c ω ht₀.2 (hc.mono_set hR)
  let hfL := isCaratheodoryLipschitzOn_helmholtz c ω ht₀.1 (hc.mono_set hL)
  have hEqR : ∀ {u v}, IsHelmholtzSolOnK c ω a b u v →
      EqOn (fun t ↦ (u t, v t)) (hfR.forwardSol (u t₀, v t₀)) (Icc t₀ b) := fun hs ↦
    hfR.eqOn_forwardSol_of_eq_add_intervalIntegral ((hs.1.mono hR).prodMk (hs.2.1.mono hR))
      ((pair_integral_eq_iff_sol ω (hc.mono_set hR) (hs.1.mono hR) (hs.2.1.mono hR)).mpr
        fun t ht ↦ let ha : a ∈ Icc a b := left_mem_Icc.mpr (ht₀.1.trans ht₀.2)
          ⟨by rw [(hs.2.2 t (hR ht)).1, (hs.2.2 t₀ ht₀).1,
              ← intervalIntegral.integral_add_adjacent_intervals
                (intervalIntegrable_of_continuousOn hs.2.1 ha ht₀)
                (intervalIntegrable_of_continuousOn hs.2.1 ht₀ (hR ht))]; ring,
            by rw [(hs.2.2 t (hR ht)).2, (hs.2.2 t₀ ht₀).2,
              ← intervalIntegral.integral_add_adjacent_intervals
                (intervalIntegrable_invSq_mul hc hs.1 ha ht₀)
                (intervalIntegrable_invSq_mul hc hs.1 ht₀ (hR ht))]; ring⟩)
  have hEqL : ∀ {u v}, IsHelmholtzSolOnK c ω a b u v →
      EqOn (fun t ↦ (u t, v t)) (hfL.backwardSol (u t₀, v t₀)) (Icc a t₀) := fun hs ↦
    let hcL := hfL.integrableOn_comp ((hs.1.mono hL).prodMk (hs.2.1.mono hL))
    hfL.eqOn_backwardSol_of_eq_sub_intervalIntegral ((hs.1.mono hL).prodMk (hs.2.1.mono hL))
      ((ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_sub_intervalIntegral_right
        ht₀.1 hcL).mp
        ((ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral ht₀.1
          hcL).mpr ((pair_integral_eq_iff_sol ω (hc.mono_set hL) (hs.1.mono hL)
            (hs.2.1.mono hL)).mpr fun r hr ↦ hs.2.2 r (hL hr))))
  have hp : ∀ t ∈ Icc a b, (u₁ t, v₁ t) = (u₂ t, v₂ t) := fun t ht ↦ by
    have h0 : (u₁ t₀, v₁ t₀) = (u₂ t₀, v₂ t₀) := Prod.ext hu₀ hv₀
    rcases le_total t t₀ with hle | hge
    · have e1 := hEqL h₁ ⟨ht.1, hle⟩; have e2 := hEqL h₂ ⟨ht.1, hle⟩
      dsimp at e1 e2; rw [e1, e2, h0]
    · have e1 := hEqR h₁ ⟨hge, ht.2⟩; have e2 := hEqR h₂ ⟨hge, ht.2⟩
      dsimp at e1 e2; rw [e1, e2, h0]
  ⟨fun t ht ↦ congrArg Prod.fst (hp t ht), fun t ht ↦ congrArg Prod.snd (hp t ht)⟩

/-- **Cauchy uniqueness on `[a, b]` (complex).** -/
theorem eqOn_of_isHelmholtzSolOn_eq_at {c : ℝ → ℝ} {ω : ℂ} {a b t₀ : ℝ}
    {u₁ v₁ u₂ v₂ : ℝ → ℂ} (hc : IsInvSqLocIntegrable c)
    (h₁ : IsHelmholtzSolOn c ω a b u₁ v₁) (h₂ : IsHelmholtzSolOn c ω a b u₂ v₂)
    (ht₀ : t₀ ∈ Icc a b) (hu₀ : u₁ t₀ = u₂ t₀) (hv₀ : v₁ t₀ = v₂ t₀) :
    EqOn u₁ u₂ (Icc a b) ∧ EqOn v₁ v₂ (Icc a b) :=
  eqOn_helmholtz_of_eq_at (hc.integrableOn a b)
    (isHelmholtzSolOn_iff_K.mp h₁) (isHelmholtzSolOn_iff_K.mp h₂) ht₀ hu₀ hv₀

/-- **Cauchy uniqueness on `[a, b]` (real).** -/
theorem eqOn_of_isRealHelmholtzSolOn_eq_at {c : ℝ → ℝ} {ω a b t₀ : ℝ}
    {u₁ v₁ u₂ v₂ : ℝ → ℝ} (hc : IsInvSqLocIntegrable c)
    (h₁ : IsRealHelmholtzSolOn c ω a b u₁ v₁) (h₂ : IsRealHelmholtzSolOn c ω a b u₂ v₂)
    (ht₀ : t₀ ∈ Icc a b) (hu₀ : u₁ t₀ = u₂ t₀) (hv₀ : v₁ t₀ = v₂ t₀) :
    EqOn u₁ u₂ (Icc a b) ∧ EqOn v₁ v₂ (Icc a b) :=
  eqOn_helmholtz_of_eq_at (hc.integrableOn a b) h₁ h₂ ht₀ hu₀ hv₀

private lemma eq_of_isHelmholtzSolK_eq_at {𝕜 : Type*} [RCLike 𝕜] {c : ℝ → ℝ} {ω : 𝕜}
    {t₀ : ℝ} {u₁ v₁ u₂ v₂ : ℝ → 𝕜} (hc : IsInvSqLocIntegrable c)
    (h₁ : ∀ a b, a ≤ b → IsHelmholtzSolOnK c ω a b u₁ v₁)
    (h₂ : ∀ a b, a ≤ b → IsHelmholtzSolOnK c ω a b u₂ v₂) (hu₀ : u₁ t₀ = u₂ t₀)
    (hv₀ : v₁ t₀ = v₂ t₀) : u₁ = u₂ ∧ v₁ = v₂ :=
  let hmem : ∀ r : ℝ, r ∈ Icc (min r t₀) (max r t₀) := fun _ ↦ ⟨min_le_left _ _, le_max_left _ _⟩
  ⟨funext fun t ↦ (eqOn_helmholtz_of_eq_at (hc.integrableOn _ _)
      (h₁ (min t t₀) (max t t₀) min_le_max) (h₂ (min t t₀) (max t t₀) min_le_max)
      ⟨min_le_right _ _, le_max_right _ _⟩ hu₀ hv₀).1 (hmem t),
    funext fun t ↦ (eqOn_helmholtz_of_eq_at (hc.integrableOn _ _)
      (h₁ (min t t₀) (max t t₀) min_le_max) (h₂ (min t t₀) (max t t₀) min_le_max)
      ⟨min_le_right _ _, le_max_right _ _⟩ hu₀ hv₀).2 (hmem t)⟩

/-- Global Cauchy uniqueness on `ℝ` for complex Carathéodory Helmholtz solutions. -/
theorem eq_of_isHelmholtzSol_eq_at {c : ℝ → ℝ} {ω : ℂ} {t₀ : ℝ} {u₁ v₁ u₂ v₂ : ℝ → ℂ}
    (hc : IsInvSqLocIntegrable c) (h₁ : IsHelmholtzSol c ω u₁ v₁)
    (h₂ : IsHelmholtzSol c ω u₂ v₂) (hu₀ : u₁ t₀ = u₂ t₀) (hv₀ : v₁ t₀ = v₂ t₀) :
    u₁ = u₂ ∧ v₁ = v₂ :=
  eq_of_isHelmholtzSolK_eq_at hc (fun a b h ↦ isHelmholtzSolOn_iff_K.mp (h₁ a b h))
    (fun a b h ↦ isHelmholtzSolOn_iff_K.mp (h₂ a b h)) hu₀ hv₀

/-- Global Cauchy uniqueness on `ℝ` for real Carathéodory Helmholtz solutions. -/
theorem eq_of_isRealHelmholtzSol_eq_at {c : ℝ → ℝ} {ω t₀ : ℝ} {u₁ v₁ u₂ v₂ : ℝ → ℝ}
    (hc : IsInvSqLocIntegrable c) (h₁ : IsRealHelmholtzSol c ω u₁ v₁)
    (h₂ : IsRealHelmholtzSol c ω u₂ v₂) (hu₀ : u₁ t₀ = u₂ t₀) (hv₀ : v₁ t₀ = v₂ t₀) :
    u₁ = u₂ ∧ v₁ = v₂ := eq_of_isHelmholtzSolK_eq_at hc h₁ h₂ hu₀ hv₀

private lemma forwardSol_isHelmholtzSolOnK {𝕜 : Type*} [RCLike 𝕜] {c : ℝ → ℝ} (ω : 𝕜) {a b : ℝ}
    (hab : a ≤ b) (hc : IntegrableOn (fun x ↦ (c x)⁻¹ ^ 2) (Icc a b) volume) (p₀ : 𝕜 × 𝕜) :
    let hf := isCaratheodoryLipschitzOn_helmholtz c ω hab hc
    IsHelmholtzSolOnK c ω a b (fun t ↦ (hf.forwardSol p₀ t).1) (fun t ↦ (hf.forwardSol p₀ t).2) :=
  let hf := isCaratheodoryLipschitzOn_helmholtz c ω hab hc
  have hc0 := hf.continuousOn_forwardSol p₀
  ⟨continuous_fst.comp_continuousOn hc0, continuous_snd.comp_continuousOn hc0,
    (pair_integral_eq_iff_sol ω hc (continuous_fst.comp_continuousOn hc0)
      (continuous_snd.comp_continuousOn hc0)).mp fun t ht ↦ by
        change hf.forwardSol p₀ t = hf.forwardSol p₀ a + _; rw [hf.forwardSol_initial]
        exact hf.forwardSol_eq_add_intervalIntegral p₀ t ht⟩

private lemma backwardSol_isHelmholtzSolOnK {𝕜 : Type*} [RCLike 𝕜] {c : ℝ → ℝ} (ω : 𝕜) {a b : ℝ}
    (hab : a ≤ b) (hc : IntegrableOn (fun x ↦ (c x)⁻¹ ^ 2) (Icc a b) volume) (pb : 𝕜 × 𝕜) :
    let hf := isCaratheodoryLipschitzOn_helmholtz c ω hab hc
    IsHelmholtzSolOnK c ω a b (fun t ↦ (hf.backwardSol pb t).1) (fun t ↦ (hf.backwardSol pb t).2) :=
  let hf := isCaratheodoryLipschitzOn_helmholtz c ω hab hc
  have hcb := hf.continuousOn_backwardSol pb
  ⟨continuous_fst.comp_continuousOn hcb, continuous_snd.comp_continuousOn hcb,
    (pair_integral_eq_iff_sol ω hc (continuous_fst.comp_continuousOn hcb)
      (continuous_snd.comp_continuousOn hcb)).mp
      ((ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral hab
        (hf.integrableOn_comp hcb)).mp
        ((ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_sub_intervalIntegral_right
          (x := hf.backwardSol pb) hab (hf.integrableOn_comp hcb)).mpr fun t ht ↦ by
            rw [hf.backwardSol_terminal pb]; exact hf.backwardSol_eq_sub_intervalIntegral pb t ht))⟩

private noncomputable def helmholtzGlobalSolPair {𝕜 : Type*} [RCLike 𝕜]
    {c : ℝ → ℝ} (hc : IsInvSqLocIntegrable c) (ω : 𝕜) (x₀ : ℝ) (u₀ v₀ : 𝕜) (t : ℝ) : 𝕜 × 𝕜 :=
  if ht : x₀ ≤ t then
    (isCaratheodoryLipschitzOn_helmholtz c ω ht (hc.integrableOn x₀ t)).forwardSol (u₀, v₀) t
  else (isCaratheodoryLipschitzOn_helmholtz c ω (le_of_not_ge ht)
    (hc.integrableOn t x₀)).backwardSol (u₀, v₀) t

private lemma helmholtzGlobalSolPair_sol_on {𝕜 : Type*} [RCLike 𝕜]
    {c : ℝ → ℝ} (hc : IsInvSqLocIntegrable c) (ω : 𝕜) (x₀ : ℝ) (u₀ v₀ : 𝕜) (a b : ℝ) :
    IsHelmholtzSolOnK c ω a b (fun t ↦ (helmholtzGlobalSolPair hc ω x₀ u₀ v₀ t).1)
      (fun t ↦ (helmholtzGlobalSolPair hc ω x₀ u₀ v₀ t).2) := by
  let y := helmholtzGlobalSolPair hc ω x₀ u₀ v₀; by_cases hab : a ≤ b
  · let L := min a x₀; let R := max b x₀
    have hLx : L ≤ x₀ := min_le_right a x₀; have hxR : x₀ ≤ R := le_max_right b x₀
    have hfL := isCaratheodoryLipschitzOn_helmholtz c ω hLx (hc.integrableOn L x₀)
    have hfR := isCaratheodoryLipschitzOn_helmholtz c ω hxR (hc.integrableOn x₀ R)
    have hEqR : EqOn y (hfR.forwardSol (u₀, v₀)) (Icc x₀ R) := fun t ht ↦ by
      have hEq := (isCaratheodoryLipschitzOn_helmholtz c ω ht.1
          (hc.integrableOn x₀ t)).eqOn_forwardSol_of_eq_add_intervalIntegral
        ((hfR.continuousOn_forwardSol (u₀, v₀)).mono (Icc_subset_Icc_right ht.2))
        (fun r hr ↦ hfR.forwardSol_eq_add_intervalIntegral (u₀, v₀) r ⟨hr.1, hr.2.trans ht.2⟩)
      change (if ht' : x₀ ≤ t then _ else _) = _; rw [dite_eq_left_of_eq_true (eq_true ht.1)]
      exact (hEq (right_mem_Icc.mpr ht.1)).symm
    have hEqL : EqOn y (hfL.backwardSol (u₀, v₀)) (Icc L x₀) := fun t ht ↦ by
      rcases eq_or_lt_of_le ht.2 with rfl | htx
      · simp [y, helmholtzGlobalSolPair, ODE.IsCaratheodoryLipschitzOn.forwardSol_initial,
          ODE.IsCaratheodoryLipschitzOn.backwardSol_terminal]
      · have hEq := (isCaratheodoryLipschitzOn_helmholtz c ω htx.le
            (hc.integrableOn t x₀)).eqOn_backwardSol_of_eq_sub_intervalIntegral
          ((hfL.continuousOn_backwardSol (u₀, v₀)).mono (Icc_subset_Icc_left ht.1))
          (fun r hr ↦ hfL.backwardSol_eq_sub_intervalIntegral (u₀, v₀) r ⟨ht.1.trans hr.1, hr.2⟩)
        change (if ht' : x₀ ≤ t then _ else _) = _
        rw [dite_eq_right_of_eq_false (eq_false (not_le.mpr htx))]
        exact (hEq (left_mem_Icc.mpr htx.le)).symm
    have hcongrK : ∀ {x₁ x₂ : ℝ} {z : ℝ → 𝕜 × 𝕜}, EqOn y z (Icc x₁ x₂) →
        IsHelmholtzSolOnK c ω x₁ x₂ (fun t ↦ (z t).1) (fun t ↦ (z t).2) →
        IsHelmholtzSolOnK c ω x₁ x₂ (fun t ↦ (y t).1) (fun t ↦ (y t).2) := fun {x₁ x₂ z} hq hz ↦
      ⟨hz.1.congr fun t ht ↦ congrArg Prod.fst (hq ht),
        hz.2.1.congr fun t ht ↦ congrArg Prod.snd (hq ht), fun t ht ↦ by
        have hzt := hz.2.2 t ht; dsimp only at hzt ⊢; refine ⟨?_, ?_⟩
        · rw [congrArg Prod.fst (hq ht), congrArg Prod.fst (hq (left_mem_Icc.mpr
            (ht.1.trans ht.2))), hzt.1]; congr 1; exact intervalIntegral.integral_congr fun s hs ↦
              by rw [uIcc_of_le ht.1] at hs
                 exact (congrArg Prod.snd (hq ⟨hs.1, hs.2.trans ht.2⟩)).symm
        · rw [congrArg Prod.snd (hq ht), congrArg Prod.snd (hq (left_mem_Icc.mpr
            (ht.1.trans ht.2))), hzt.2]; congr 2; exact intervalIntegral.integral_congr fun s hs ↦
              by rw [uIcc_of_le ht.1] at hs; rw [congrArg Prod.fst (hq ⟨hs.1, hs.2.trans ht.2⟩)]⟩
    exact ((hcongrK hEqL (backwardSol_isHelmholtzSolOnK ω hLx (hc.integrableOn L x₀)
        (u₀, v₀))).trans (hc.integrableOn L R) hLx hxR
      (hcongrK hEqR (forwardSol_isHelmholtzSolOnK ω hxR (hc.integrableOn x₀ R) (u₀, v₀)))).mono
      (hc.integrableOn L R) (Icc_subset_Icc (min_le_left _ _) (le_max_left _ _))
  · simp [IsHelmholtzSolOnK, Icc_eq_empty hab]

/-- **Global IVP existence (real).** -/
theorem exists_isRealHelmholtzSol_ivp {c : ℝ → ℝ} (hc : IsInvSqLocIntegrable c)
    (ω x₀ u₀ v₀ : ℝ) : ∃ u v : ℝ → ℝ, IsRealHelmholtzSol c ω u v ∧ u x₀ = u₀ ∧ v x₀ = v₀ :=
  let y := helmholtzGlobalSolPair hc ω x₀ u₀ v₀
  ⟨fun t ↦ (y t).1, fun t ↦ (y t).2, fun a b _ ↦ helmholtzGlobalSolPair_sol_on hc ω x₀ u₀ v₀ a b,
    by simp [y, helmholtzGlobalSolPair, ODE.IsCaratheodoryLipschitzOn.forwardSol_initial],
    by simp [y, helmholtzGlobalSolPair, ODE.IsCaratheodoryLipschitzOn.forwardSol_initial]⟩

/-- **Global IVP existence (complex).** -/
theorem exists_isHelmholtzSol_ivp {c : ℝ → ℝ} (hc : IsInvSqLocIntegrable c) (ω : ℂ) (x₀ : ℝ)
    (u₀ v₀ : ℂ) : ∃ u v : ℝ → ℂ, IsHelmholtzSol c ω u v ∧ u x₀ = u₀ ∧ v x₀ = v₀ :=
  let y := helmholtzGlobalSolPair hc ω x₀ u₀ v₀
  ⟨fun t ↦ (y t).1, fun t ↦ (y t).2,
    fun a b _ ↦ isHelmholtzSolOn_iff_K.mpr (helmholtzGlobalSolPair_sol_on hc ω x₀ u₀ v₀ a b),
    by simp [y, helmholtzGlobalSolPair, ODE.IsCaratheodoryLipschitzOn.forwardSol_initial],
    by simp [y, helmholtzGlobalSolPair, ODE.IsCaratheodoryLipschitzOn.forwardSol_initial]⟩

end CaratheodoryWellPosedness

end Papers.arxiv_2202_07324
