module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Koondanibha Mitra, Jack M. Hughes, Stefanie
   Sonner, Hermann J. Eberl, Jack D. Dockery, "Travelling waves in a PDE-ODE coupled system with
   nonlinear diffusion", arXiv:2202.07748, https://arxiv.org/abs/2202.07748. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Function
public import Papers.arxiv_2202_07748.Defs

import PaperLib.Analysis.PlanarHamiltonian.Quadrature
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Auxiliary Calculus Properties and Travelling-Wave Reduction

Analytic properties of `(P1)`--`(P2)`, auxiliary phase-plane functions, smooth extensions
`dExt`/`fExt`/`ellExt`/`geField`, the Monod regime criterion `(2.14)`, and the Section 2.1
travelling-wave ansatz equivalence `(1.1)` $\leftrightarrow$ `(2.11)`--`(2.12)` for
Mitra--Hughes--Sonner--Eberl--Dockery (`arXiv:2202.07748`).

## Source correspondence

- `ms.tex`:
  - Section 2: standing hypothesis properties.
  - Section 2.1 (--): Rankine--Hugoniot `(2.5)`,
    `IsPDETravellingWave.pde_of_ne_zero`, the equivalence
    `isReducedTW_of_isPDETravellingWave` / `isPDETravellingWave_of_isReducedTW`, and the
    flux-boundary conditions.
  - Section 2.2:
    `parameterRegime_monod` and `gIntegral` identities.
  - Section 3.1--3.2: `ell`, `sLowerStar`, `sUpperStar`,
    `phiFunc`, `phiInv`, `kirchhoff`, and regularity of `geField`.
-/

public section

open Filter MeasureTheory Set
open scoped NNReal Topology

namespace Papers.arxiv_2202_07748

private lemma hasDerivWithinAt_integral_left_Ioc {φ : ℝ → ℝ} {s : ℝ}
    (hs : s ∈ Ioc (0 : ℝ) 1) (hcont : ContinuousOn φ (Ioc 0 1)) :
    HasDerivWithinAt (fun u ↦ ∫ ρ in u..1, φ ρ) (-φ s) (Ioc 0 1) s := by
  have hInt : IntervalIntegrable φ volume s 1 := (hcont.mono (uIcc_of_le hs.2 ▸
    fun _ (hρ : _ ∈ Icc s 1) ↦ ⟨hs.1.trans_le hρ.1, hρ.2⟩)).intervalIntegrable
  rcases eq_or_lt_of_le hs.2 with rfl | hs_lt
  · let hle : 𝓝[≤] (1 : ℝ) ≤ 𝓝[Ioc 0 1] 1 := nhdsWithin_le_iff.mpr (Ioc_mem_nhdsLE zero_lt_one)
    exact (intervalIntegral.integral_hasDerivWithinAt_left hInt
      ((hcont.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Ioc 1).filter_mono hle)
      ((hcont 1 hs).mono_left hle)).mono Ioc_subset_Iic_self
  · exact (intervalIntegral.integral_hasDerivAt_left hInt
      ((hcont.mono Ioo_subset_Ioc_self).stronglyMeasurableAtFilter isOpen_Ioo s ⟨hs.1, hs_lt⟩)
      (hcont.continuousAt (mem_of_superset (Ioo_mem_nhds hs.1 hs_lt)
        Ioo_subset_Ioc_self))).hasDerivWithinAt

private lemma hasDerivWithinAt_integral_right_Ico {φ : ℝ → ℝ} {m : ℝ}
    (hm : m ∈ Ico (0 : ℝ) 1) (hcont : ContinuousOn φ (Ico 0 1)) :
    HasDerivWithinAt (fun u ↦ ∫ ρ in (0 : ℝ)..u, φ ρ) (φ m) (Ico 0 1) m := by
  have hInt : IntervalIntegrable φ volume 0 m := (hcont.mono (uIcc_of_le hm.1 ▸
    fun _ (hρ : _ ∈ Icc 0 m) ↦ ⟨hρ.1, hρ.2.trans_lt hm.2⟩)).intervalIntegrable
  rcases eq_or_lt_of_le hm.1 with rfl | hm_pos
  · have hle : 𝓝[>] (0 : ℝ) ≤ 𝓝[Ico 0 1] 0 := nhdsWithin_le_iff.mpr (Filter.mem_of_superset
      (inter_mem_nhdsWithin (Ioi 0) (Iio_mem_nhds zero_lt_one)) fun _ hx ↦ ⟨hx.1.le, hx.2⟩)
    exact (intervalIntegral.integral_hasDerivWithinAt_right hInt
      ((hcont.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Ico 0).filter_mono hle)
      ((hcont 0 hm).mono_left hle)).mono Ico_subset_Ici_self
  · exact (intervalIntegral.integral_hasDerivAt_right hInt
      ((hcont.mono Ioo_subset_Ico_self).stronglyMeasurableAtFilter isOpen_Ioo m ⟨hm_pos, hm.2⟩)
      (hcont.continuousAt (mem_of_superset (Ioo_mem_nhds hm_pos hm.2)
        Ioo_subset_Ico_self))).hasDerivWithinAt

private lemma contDiffOn_glue_Iic_Ici {U : Set ℝ} (hU : IsOpen U) {c : ℝ}
    {g g₁ g₂ g₁' g₂' : ℝ → ℝ}
    (hleft : ∀ x ∈ U ∩ Iio c, g =ᶠ[𝓝 x] g₁) (hright : ∀ x ∈ U ∩ Ioi c, g =ᶠ[𝓝 x] g₂)
    (h₁ : ∀ x ∈ U ∩ Iio c, HasDerivAt g₁ (g₁' x) x)
    (h₂ : ∀ x ∈ U ∩ Ioi c, HasDerivAt g₂ (g₂' x) x)
    (hc_l : HasDerivWithinAt g (g₁' c) (Iic c) c) (hc_r : HasDerivWithinAt g (g₁' c) (Ici c) c)
    (hcont₁ : ContinuousOn g₁' (U ∩ Iio c)) (hcont₂ : ContinuousOn g₂' (U ∩ Ioi c))
    (htend₁ : Tendsto g₁' (𝓝[<] c) (𝓝 (g₁' c)))
    (htend₂ : Tendsto g₂' (𝓝[>] c) (𝓝 (g₁' c))) : ContDiffOn ℝ 1 g U := by
  let g' : ℝ → ℝ := fun x ↦ if x ≤ c then g₁' x else g₂' x
  have hle {x} (h : x ≤ c) : g' x = g₁' x := ite_eq_left_iff.mpr fun hn ↦ absurd h hn
  have hgt {x} (h : c < x) : g' x = g₂' x := ite_eq_right_iff.mpr fun hn ↦ absurd h hn.not_gt
  have hd_eq : ∀ x ∈ U, HasDerivAt g (g' x) x := fun x hx ↦ by
    rcases lt_trichotomy x c with h | rfl | h
    · exact ((h₁ x ⟨hx, h⟩).congr_of_eventuallyEq (hleft x ⟨hx, h⟩)).congr_deriv (hle h.le).symm
    · exact (hasDerivWithinAt_univ.mp (Iic_union_Ici (a := x) ▸ hc_l.union hc_r)).congr_deriv
        (hle le_rfl).symm
    · exact ((h₂ x ⟨hx, h⟩).congr_of_eventuallyEq (hright x ⟨hx, h⟩)).congr_deriv (hgt h).symm
  have hg'_cont : ContinuousOn g' U := fun x hx ↦ by
    rcases lt_trichotomy x c with h | rfl | h
    · exact ((hcont₁.continuousAt ((hU.inter isOpen_Iio).mem_nhds ⟨hx, h⟩)).congr
        (eventually_of_mem (Iio_mem_nhds h) fun _ hy ↦ (hle hy.le).symm)).continuousWithinAt
    · exact ((continuousWithinAt_univ g' x).mp (Iic_union_Ici (a := x) ▸
        (by rw [← insert_Iio, continuousWithinAt_insert_self, ContinuousWithinAt, hle le_rfl]
            exact htend₁.congr' (eventually_nhdsWithin_of_forall fun _ hy ↦ (hle hy.le).symm) :
          ContinuousWithinAt g' (Iic x) x).union
        (by rw [← insert_Ioi, continuousWithinAt_insert_self, ContinuousWithinAt, hle le_rfl]
            exact htend₂.congr' (eventually_nhdsWithin_of_forall fun _ hy ↦ (hgt hy).symm) :
          ContinuousWithinAt g' (Ici x) x))).continuousWithinAt
    · exact ((hcont₂.continuousAt ((hU.inter isOpen_Ioi).mem_nhds ⟨hx, h⟩)).congr
        (eventually_of_mem (Ioi_mem_nhds h) fun _ hy ↦ (hgt hy).symm)).continuousWithinAt
  exact (contDiffOn_one_iff_derivWithin hU.uniqueDiffOn).mpr
    ⟨fun x hx ↦ (hd_eq x hx).differentiableAt.differentiableWithinAt,
     hg'_cont.congr fun x hx ↦ by rw [derivWithin_of_isOpen hU hx, (hd_eq x hx).deriv]⟩

private lemma sSup_sub_le_eq {h : ℝ → ℝ} {S : Set ℝ} {x₀ y a : ℝ}
    (hmono : StrictMonoOn h S) (hx₀ : x₀ ∈ S) (hval : h x₀ = y)
    (hIcc : Icc a x₀ ⊆ S) (hge : ∀ x ∈ S, a ≤ x) (ha : a ≤ x₀) :
    sSup {x ∈ S | h x ≤ y} = x₀ := by
  rw [show {x ∈ S | h x ≤ y} = Icc a x₀ from Set.ext fun x ↦
    ⟨fun ⟨hx, hle⟩ ↦ ⟨hge x hx, (hmono.le_iff_le hx hx₀).mp (hval.symm ▸ hle)⟩,
      fun hx ↦ ⟨hIcc hx, hval ▸ hmono.monotoneOn (hIcc hx) hx₀ hx.2⟩⟩, csSup_Icc ha]

private lemma sInf_sub_le_eq {h : ℝ → ℝ} {S : Set ℝ} {x₀ y b : ℝ}
    (hanti : StrictAntiOn h S) (hx₀ : x₀ ∈ S) (hval : h x₀ = y)
    (hIcc : Icc x₀ b ⊆ S) (hle : ∀ x ∈ S, x ≤ b) (hb : x₀ ≤ b) :
    sInf {x ∈ S | h x ≤ y} = x₀ := by
  rw [show {x ∈ S | h x ≤ y} = Icc x₀ b from Set.ext fun x ↦
    ⟨fun ⟨hx, hle'⟩ ↦ ⟨(hanti.le_iff_ge hx hx₀).mp (hval.symm ▸ hle'), hle x hx⟩,
      fun hx ↦ ⟨hIcc hx, hval ▸ hanti.antitoneOn hx₀ (hIcc hx) hx.1⟩⟩, csInf_Icc hb]

private lemma tendsto_rpow_nhdsGT {α : ℝ} (hα : 0 < α) :
    Tendsto (fun m : ℝ ↦ m ^ α) (𝓝[>] 0) (𝓝 0) :=
  (Real.zero_rpow hα.ne' ▸ (Real.continuousAt_rpow_const 0 α
    (Or.inr hα.le)).tendsto).mono_left nhdsWithin_le_nhds

private lemma tendsto_one_sub_rpow_nhdsLT {α : ℝ} (hα : 0 < α) :
    Tendsto (fun m : ℝ ↦ (1 - m) ^ α) (𝓝[<] 1) (𝓝[>] 0) :=
  tendsto_nhdsWithin_iff.mpr ⟨(Real.zero_rpow hα.ne' ▸ (Real.continuousAt_rpow_const 0 α
    (Or.inr hα.le)).tendsto).comp (sub_self (1 : ℝ) ▸
      ((continuousAt_const.sub continuousAt_id).tendsto.mono_left nhdsWithin_le_nhds)),
    eventually_nhdsWithin_of_forall fun _ hm ↦ Real.rpow_pos_of_pos (sub_pos.mpr hm) α⟩

/-! ## 1. Properties of `(P1)`, `(P2)`, and Smooth Extensions -/

section Assumptions

lemma DiffusionAssump.one_lt_a {D : ℝ → ℝ} {a b : ℝ} (hD : DiffusionAssump D a b) : 1 < a :=
  (diffusionAssump_iff.mp hD).1
lemma DiffusionAssump.one_lt_b {D : ℝ → ℝ} {a b : ℝ} (hD : DiffusionAssump D a b) : 1 < b :=
  (diffusionAssump_iff.mp hD).2.1
lemma DiffusionAssump.nonneg {D : ℝ → ℝ} {a b : ℝ} (hD : DiffusionAssump D a b) :
    ∀ m ∈ Ico (0 : ℝ) 1, 0 ≤ D m := (diffusionAssump_iff.mp hD).2.2.1
lemma DiffusionAssump.monotoneOn {D : ℝ → ℝ} {a b : ℝ} (hD : DiffusionAssump D a b) :
    MonotoneOn D (Ico 0 1) := (diffusionAssump_iff.mp hD).2.2.2.1
lemma DiffusionAssump.contDiffOn {D : ℝ → ℝ} {a b : ℝ} (hD : DiffusionAssump D a b) :
    ContDiffOn ℝ 1 D (Ico 0 1) := (diffusionAssump_iff.mp hD).2.2.2.2.1
lemma DiffusionAssump.continuousOn {D : ℝ → ℝ} {a b : ℝ} (hD : DiffusionAssump D a b) :
    ContinuousOn D (Ico 0 1) := hD.contDiffOn.continuousOn
lemma DiffusionAssump.tendsto_zero_ratio {D : ℝ → ℝ} {a b : ℝ} (hD : DiffusionAssump D a b) :
    ∃ L₀ : ℝ, 0 < L₀ ∧ Tendsto (fun m ↦ D m / m ^ a) (𝓝[>] 0) (𝓝 L₀) :=
  (diffusionAssump_iff.mp hD).2.2.2.2.2.1
lemma DiffusionAssump.tendsto_one_mul {D : ℝ → ℝ} {a b : ℝ} (hD : DiffusionAssump D a b) :
    ∃ L₁ : ℝ, 0 < L₁ ∧ Tendsto (fun m ↦ (1 - m) ^ b * D m) (𝓝[<] 1) (𝓝 L₁) :=
  (diffusionAssump_iff.mp hD).2.2.2.2.2.2

/-- Degeneracy $D(0) = 0$ from continuity on $[0, 1)$ and $D(m)/m^a \to L_0$. -/
theorem DiffusionAssump.map_zero {D : ℝ → ℝ} {a b : ℝ} (hD : DiffusionAssump D a b) :
    D 0 = 0 := by
  obtain ⟨L₀, _, hL₀⟩ := hD.tendsto_zero_ratio
  exact tendsto_nhds_unique ((hD.continuousOn 0 ⟨le_rfl, zero_lt_one⟩).tendsto.mono_left
    (nhdsWithin_le_iff.mpr <| Filter.mem_of_superset
      (inter_mem_nhdsWithin (Ioi 0) (Iio_mem_nhds zero_lt_one)) fun _ hx ↦ ⟨hx.1.le, hx.2⟩))
    ((mul_zero L₀ ▸ hL₀.mul (tendsto_rpow_nhdsGT (zero_lt_one.trans hD.one_lt_a))).congr'
      (eventually_nhdsWithin_of_forall fun _ hm ↦
        div_mul_cancel₀ _ (Real.rpow_pos_of_pos hm a).ne'))

/-- Right derivative $D'(0) = 0$ on $[0, 1)$ because $a > 1$. -/
theorem DiffusionAssump.hasDerivWithinAt_zero {D : ℝ → ℝ} {a b : ℝ}
    (hD : DiffusionAssump D a b) : HasDerivWithinAt D 0 (Ico 0 1) 0 := by
  rw [hasDerivWithinAt_iff_tendsto_slope]; obtain ⟨L₀, _, hL₀⟩ := hD.tendsto_zero_ratio
  refine ((mul_zero L₀ ▸ hL₀.mul (tendsto_rpow_nhdsGT (sub_pos.mpr hD.one_lt_a))).congr'
    (eventually_nhdsWithin_of_forall fun m hm ↦ ?_)).mono_left
      (nhdsWithin_mono 0 fun _ hx ↦ lt_of_le_of_ne hx.1.1 (Ne.symm hx.2))
  rw [slope_def_field, hD.map_zero, sub_zero, sub_zero, Real.rpow_sub_one hm.ne' a]
  field_simp [hm.ne', (Real.rpow_pos_of_pos hm a).ne']

/-- Strict positivity $D(m) > 0$ for all $m \in (0, 1)$. -/
theorem DiffusionAssump.pos {D : ℝ → ℝ} {a b : ℝ} (hD : DiffusionAssump D a b) :
    ∀ m ∈ Ioo (0 : ℝ) 1, 0 < D m := fun m hm ↦ by
  obtain ⟨L₀, hL₀_pos, hL₀⟩ := hD.tendsto_zero_ratio
  obtain ⟨r, ⟨hr_pos, hr_lt⟩, hr_div⟩ := ((hL₀.eventually (Ioi_mem_nhds hL₀_pos)).and
    (nhdsWithin_le_nhds (Iio_mem_nhds hm.1)) |>.and self_mem_nhdsWithin).exists
  exact ((div_mul_cancel₀ (D r) (Real.rpow_pos_of_pos hr_div a).ne') ▸ mul_pos hr_pos
    (Real.rpow_pos_of_pos hr_div a)).trans_le (hD.monotoneOn
      ⟨hr_div.le, hr_lt.trans hm.2⟩ ⟨hm.1.le, hm.2⟩ hr_lt.le)

/-- Singularity $D(m) \to \infty$ as $m \nearrow 1$ because $b > 1$. -/
theorem DiffusionAssump.tendsto_atTop_nhds_one {D : ℝ → ℝ} {a b : ℝ}
    (hD : DiffusionAssump D a b) : Tendsto D (𝓝[<] 1) atTop := by
  obtain ⟨L₁, hL₁_pos, hL₁⟩ := hD.tendsto_one_mul
  refine (hL₁.pos_mul_atTop hL₁_pos (tendsto_one_sub_rpow_nhdsLT
    (zero_lt_one.trans hD.one_lt_b)).inv_tendsto_nhdsGT_zero).congr'
    (eventually_nhdsWithin_of_forall fun m hm ↦ by
      rw [Pi.inv_apply]; field_simp [(Real.rpow_pos_of_pos (sub_pos.mpr hm) b).ne'])

lemma DiffusionAssump.dExt_nonneg {D : ℝ → ℝ} {a b : ℝ} (hD : DiffusionAssump D a b)
    {m : ℝ} (hm : m < 1) : 0 ≤ dExt D m := (le_or_gt m 0).elim
  (fun h ↦ by rw [dExt_of_le_zero D h]) fun h ↦ dExt_of_pos D h ▸ hD.nonneg m ⟨h.le, hm⟩

/-- Positivity of `dExt D` on $(0, 1)$. -/
theorem DiffusionAssump.dExt_pos_of_pos {D : ℝ → ℝ} {a b : ℝ} (hD : DiffusionAssump D a b)
    {m : ℝ} (hm₀ : 0 < m) (hm₁ : m < 1) : 0 < dExt D m := dExt_of_pos D hm₀ ▸ hD.pos m ⟨hm₀, hm₁⟩

/-- Monotonicity of `dExt D` on $(-\infty, 1)$. -/
theorem DiffusionAssump.dExt_monotoneOn_Iio {D : ℝ → ℝ} {a b : ℝ}
    (hD : DiffusionAssump D a b) : MonotoneOn (dExt D) (Iio 1) := fun x _ y hy hxy ↦
  (le_or_gt y 0).elim (fun hy0 ↦ by rw [dExt_of_le_zero D (hxy.trans hy0), dExt_of_le_zero D hy0])
    fun hy0 ↦ (le_or_gt x 0).elim (fun hx0 ↦ dExt_of_le_zero D hx0 ▸ hD.dExt_nonneg hy)
      fun hx0 ↦ dExt_of_pos D hx0 ▸ dExt_of_pos D hy0 ▸
        hD.monotoneOn ⟨hx0.le, hxy.trans_lt hy⟩ ⟨hy0.le, hy⟩ hxy

/-- Smooth $C^1$ regularity of `dExt D` on $(-\infty, 1)$. -/
theorem DiffusionAssump.dExt_contDiffOn {D : ℝ → ℝ} {a b : ℝ}
    (hD : DiffusionAssump D a b) : ContDiffOn ℝ 1 (dExt D) (Iio 1) := by
  have hContD' := hD.contDiffOn.continuousOn_derivWithin (uniqueDiffOn_Ico 0 1) le_rfl
  have hD0 : dExt D 0 = D 0 := (dExt_of_le_zero D le_rfl).trans hD.map_zero.symm
  refine contDiffOn_glue_Iic_Ici isOpen_Iio (c := 0) (g₁ := fun _ ↦ 0) (g₂ := D)
    (g₁' := fun _ ↦ 0) (g₂' := derivWithin D (Ico 0 1))
    (fun _ hm ↦ eventually_of_mem (Iio_mem_nhds hm.2) fun _ hx ↦ dExt_of_le_zero D hx.le)
    (fun _ hm ↦ eventually_of_mem (Ioo_mem_nhds hm.2 hm.1) fun _ hx ↦ dExt_of_pos D hx.1)
    (fun m _ ↦ hasDerivAt_const m 0) (fun m hm ↦ (hD.contDiffOn.differentiableOn one_ne_zero m
      ⟨hm.2.le, hm.1⟩).hasDerivWithinAt.hasDerivAt
      (mem_of_superset (Ioo_mem_nhds hm.2 hm.1) Ioo_subset_Ico_self))
    ((hasDerivWithinAt_const 0 (Iic 0) 0).congr (fun _ hx ↦ dExt_of_le_zero D hx)
      (dExt_of_le_zero D le_rfl))
    ((hD.hasDerivWithinAt_zero.mono_of_mem_nhdsWithin (inter_mem_nhdsWithin (Ici 0)
      (Iio_mem_nhds zero_lt_one))).congr
      (fun _ hx ↦ (eq_or_lt_of_le hx).elim (fun h ↦ h ▸ hD0) (dExt_of_pos D)) hD0)
    continuousOn_const (hContD'.mono fun _ hx ↦ ⟨hx.2.le, hx.1⟩) tendsto_const_nhds
    ((hD.hasDerivWithinAt_zero.derivWithin (uniqueDiffOn_Ico 0 1 0 ⟨le_rfl, zero_lt_one⟩) ▸
      (hContD' 0 ⟨le_rfl, zero_lt_one⟩).tendsto).mono_left (nhdsWithin_le_iff.mpr
      (Filter.mem_of_superset (inter_mem_nhdsWithin (Ioi 0) (Iio_mem_nhds zero_lt_one))
        fun _ hx ↦ ⟨hx.1.le, hx.2⟩)))

lemma SourceBaseAssump.kappa_pos {f : ℝ → ℝ} {κ : ℝ} (hf : SourceBaseAssump f κ) : 0 < κ :=
  (sourceBaseAssump_iff.mp hf).1
lemma SourceBaseAssump.kappa_le_one {f : ℝ → ℝ} {κ : ℝ} (hf : SourceBaseAssump f κ) : κ ≤ 1 :=
  (sourceBaseAssump_iff.mp hf).2.1
lemma SourceBaseAssump.mem_Icc {f : ℝ → ℝ} {κ : ℝ} (hf : SourceBaseAssump f κ) :
    ∀ s ∈ Icc (0 : ℝ) 1, 0 ≤ f s ∧ f s ≤ 1 := (sourceBaseAssump_iff.mp hf).2.2.1
lemma SourceBaseAssump.strictMonoOn {f : ℝ → ℝ} {κ : ℝ} (hf : SourceBaseAssump f κ) :
    StrictMonoOn f (Icc 0 1) := (sourceBaseAssump_iff.mp hf).2.2.2.1
lemma SourceBaseAssump.monotoneOn {f : ℝ → ℝ} {κ : ℝ} (hf : SourceBaseAssump f κ) :
    MonotoneOn f (Icc 0 1) := hf.strictMonoOn.monotoneOn
lemma SourceBaseAssump.contDiffOn {f : ℝ → ℝ} {κ : ℝ} (hf : SourceBaseAssump f κ) :
    ContDiffOn ℝ 1 f (Icc 0 1) := (sourceBaseAssump_iff.mp hf).2.2.2.2.1
lemma SourceBaseAssump.continuousOn {f : ℝ → ℝ} {κ : ℝ} (hf : SourceBaseAssump f κ) :
    ContinuousOn f (Icc 0 1) := hf.contDiffOn.continuousOn
lemma SourceBaseAssump.map_zero {f : ℝ → ℝ} {κ : ℝ} (hf : SourceBaseAssump f κ) : f 0 = 0 :=
  (sourceBaseAssump_iff.mp hf).2.2.2.2.2.1
lemma SourceBaseAssump.hasDerivWithinAt_zero {f : ℝ → ℝ} {κ : ℝ}
    (hf : SourceBaseAssump f κ) : HasDerivWithinAt f (1 / κ) (Ici 0) 0 :=
  (sourceBaseAssump_iff.mp hf).2.2.2.2.2.2

/-- Positivity $f(s) > 0$ on $(0, 1]$. -/
theorem SourceBaseAssump.pos {f : ℝ → ℝ} {κ : ℝ} (hf : SourceBaseAssump f κ) :
    ∀ s ∈ Ioc (0 : ℝ) 1, 0 < f s := fun _ hs ↦
  hf.map_zero ▸ hf.strictMonoOn ⟨le_rfl, zero_le_one⟩ ⟨hs.1.le, hs.2⟩ hs.1

/-- Nonnegativity of $f'(1)$ within $[0, 1]$. -/
theorem SourceBaseAssump.deriv_one_nonneg {f : ℝ → ℝ} {κ : ℝ}
    (hf : SourceBaseAssump f κ) : 0 ≤ derivWithin f (Icc 0 1) 1 := by
  refine ge_of_tendsto ((hasDerivWithinAt_iff_tendsto_slope.mp (hf.contDiffOn.differentiableOn
    one_ne_zero 1 ⟨zero_le_one, le_rfl⟩).hasDerivWithinAt).mono_left (nhdsWithin_le_iff.mpr
    (Filter.mem_of_superset (Ioo_mem_nhdsLT zero_lt_one)
      fun _ hx ↦ ⟨⟨hx.1.le, hx.2.le⟩, hx.2.ne⟩))) ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with s hs
  rw [slope_def_field]; exact div_nonneg_of_nonpos (sub_nonpos.mpr
    (hf.monotoneOn ⟨hs.1.le, hs.2.le⟩ ⟨zero_le_one, le_rfl⟩ hs.2.le)) (sub_nonpos.mpr hs.2.le)

/-- Strict positivity of `fExt f` on $(0, \infty)$. -/
theorem SourceBaseAssump.fExt_pos {f : ℝ → ℝ} {κ : ℝ} (hf : SourceBaseAssump f κ) :
    ∀ s ∈ Ioi (0 : ℝ), 0 < fExt f s := fun s hs ↦ (le_or_gt s 1).elim
  (fun h ↦ (fExt_of_le_one f h).symm ▸ hf.pos s ⟨hs, h⟩) fun h ↦ by
    rw [fExt_of_one_lt f h]; linarith [hf.pos 1 ⟨zero_lt_one, le_rfl⟩,
      mul_nonneg hf.deriv_one_nonneg (Real.arctan_nonneg.mpr (sub_pos.mpr h).le)]

/-- Monotonicity of `fExt f` on $[0, \infty)$. -/
theorem SourceBaseAssump.fExt_monotoneOn {f : ℝ → ℝ} {κ : ℝ} (hf : SourceBaseAssump f κ) :
    MonotoneOn (fExt f) (Ici 0) := fun x hx y _ hxy ↦
  (le_or_gt y 1).elim (fun hy1 ↦ fExt_of_le_one f (hxy.trans hy1) ▸ fExt_of_le_one f hy1 ▸
    hf.monotoneOn ⟨hx, hxy.trans hy1⟩ ⟨hx.trans hxy, hy1⟩ hxy) fun hy_gt ↦
  (le_or_gt x 1).elim (fun hx1 ↦ by
    rw [fExt_of_le_one f hx1, fExt_of_one_lt f hy_gt]
    linarith [hf.monotoneOn ⟨hx, hx1⟩ ⟨zero_le_one, le_rfl⟩ hx1,
      mul_nonneg hf.deriv_one_nonneg (Real.arctan_nonneg.mpr (sub_pos.mpr hy_gt).le)])
  fun hx_gt ↦ by
    rw [fExt_of_one_lt f hx_gt, fExt_of_one_lt f hy_gt]; gcongr; exact hf.deriv_one_nonneg

/-- Smooth $C^1$ regularity of `fExt f` on $(0, \infty)$. -/
theorem SourceBaseAssump.fExt_contDiffOn {f : ℝ → ℝ} {κ : ℝ} (hf : SourceBaseAssump f κ) :
    ContDiffOn ℝ 1 (fExt f) (Ioi 0) := by
  have hCont' := hf.contDiffOn.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl
  let d₁ : ℝ := derivWithin f (Icc 0 1) 1
  have hd_arc (s : ℝ) : HasDerivAt (fun x : ℝ ↦ f 1 + d₁ * Real.arctan (x - 1))
      (d₁ * (1 + (s - 1) ^ 2)⁻¹) s :=
    ((((hasDerivAt_id s).sub_const 1).arctan.const_mul d₁).const_add (f 1)).congr_deriv (by simp)
  have hc_arc : Continuous (fun x : ℝ ↦ d₁ * (1 + (x - 1) ^ 2)⁻¹) := continuous_const.mul
    ((continuous_const.add ((continuous_id.sub continuous_const).pow 2)).inv₀
      fun _ ↦ by dsimp; positivity)
  refine contDiffOn_glue_Iic_Ici isOpen_Ioi (c := 1) (g₁ := f)
    (g₂ := fun x ↦ f 1 + d₁ * Real.arctan (x - 1)) (g₁' := derivWithin f (Icc 0 1))
    (g₂' := fun s ↦ d₁ * (1 + (s - 1) ^ 2)⁻¹)
    (fun _ hs ↦ eventually_of_mem (Ioo_mem_nhds hs.1 hs.2) fun _ hx ↦ fExt_of_le_one f hx.2.le)
    (fun _ hs ↦ eventually_of_mem (Ioi_mem_nhds hs.2) fun _ hx ↦ fExt_of_one_lt f hx)
    (fun s hs ↦ (hf.contDiffOn.differentiableOn one_ne_zero s ⟨hs.1.le, hs.2.le⟩).hasDerivWithinAt
      |>.hasDerivAt (mem_of_superset (Ioo_mem_nhds hs.1 hs.2) Ioo_subset_Icc_self))
    (fun s _ ↦ hd_arc s) (((hf.contDiffOn.differentiableOn one_ne_zero 1
      ⟨zero_le_one, le_rfl⟩).hasDerivWithinAt.mono_of_mem_nhdsWithin (mem_of_superset
        (Ioc_mem_nhdsLE zero_lt_one) Ioc_subset_Icc_self)).congr
      (fun _ hx ↦ fExt_of_le_one f hx) (fExt_of_le_one f le_rfl))
    (((hd_arc 1).hasDerivWithinAt.congr_deriv (by simp [d₁])).congr
      (fun x hx ↦ (eq_or_lt_of_le hx).elim (fun h ↦ h ▸ by simp) (fExt_of_one_lt f)) (by simp))
    (hCont'.mono fun _ hx ↦ ⟨hx.1.le, hx.2.le⟩) (fun _ _ ↦ hc_arc.continuousAt.continuousWithinAt)
    ((hCont' 1 ⟨zero_le_one, le_rfl⟩).tendsto.mono_left (nhdsWithin_le_iff.mpr
      (mem_of_superset (Ioo_mem_nhdsLT zero_lt_one) Ioo_subset_Icc_self)))
    (by simpa using (hc_arc.continuousAt (x := 1)).tendsto.mono_left nhdsWithin_le_nhds)

private lemma SourceBaseAssump.tendsto_slope_zero {f : ℝ → ℝ} {κ : ℝ}
    (hf : SourceBaseAssump f κ) : Tendsto (slope f 0) (𝓝[>] 0) (𝓝 (1 / κ)) := by
  have hd := hasDerivWithinAt_iff_tendsto_slope.mp hf.hasDerivWithinAt_zero
  rwa [show Ici (0 : ℝ) \ {0} = Ioi 0 by ext x; simp [lt_iff_le_and_ne, eq_comm]] at hd

/-- Linear upper bound $f(s) \le C s$ near $s = 0$ from $f(0) = 0$ and $f'(0) = 1/\kappa$. -/
theorem SourceBaseAssump.upper_linear_near_zero {f : ℝ → ℝ} {κ : ℝ}
    (hf : SourceBaseAssump f κ) : ∃ C > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ s ∈ Ioc 0 δ, f s ≤ C * s := by
  obtain ⟨δ₀, hδ₀, hball⟩ := Metric.mem_nhdsWithin_iff.mp
    (hf.tendsto_slope_zero.eventually (Iio_mem_nhds (lt_add_one (1 / κ))))
  refine ⟨1 / κ + 1, by positivity [hf.kappa_pos], δ₀ / 2, half_pos hδ₀, fun s hs ↦ ?_⟩
  have hlt : slope f 0 s < 1 / κ + 1 := hball ⟨by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hs.1]; linarith [hs.2, hδ₀], hs.1⟩
  rw [slope_def_field, hf.map_zero, sub_zero, sub_zero, div_lt_iff₀ hs.1] at hlt; exact hlt.le

/-- Global linear lower bound $c s \le f(s)$ on $[0, 1]$ from $f'(0) = 1/\kappa > 0$ and
monotonicity. -/
theorem SourceBaseAssump.lower_linear {f : ℝ → ℝ} {κ : ℝ} (hf : SourceBaseAssump f κ) :
    ∃ c > (0 : ℝ), ∀ s ∈ Icc (0 : ℝ) 1, c * s ≤ f s := by
  let c₀ : ℝ := 1 / (2 * κ)
  obtain ⟨δ₀, hδ₀, hball⟩ := Metric.mem_nhdsWithin_iff.mp (hf.tendsto_slope_zero.eventually
    (Ioi_mem_nhds (one_div_lt_one_div_of_lt hf.kappa_pos (lt_two_mul_self hf.kappa_pos))))
  let δ := min (δ₀ / 2) 1
  have hδ : δ ∈ Ioc (0 : ℝ) 1 := ⟨lt_min (half_pos hδ₀) zero_lt_one, min_le_right _ _⟩
  refine ⟨min c₀ (f δ), lt_min (by positivity [hf.kappa_pos]) (hf.pos δ hδ), fun s hs ↦ ?_⟩
  rcases eq_or_lt_of_le hs.1 with rfl | hpos; · simp [hf.map_zero]
  refine (le_or_gt s δ).elim (fun hsδ ↦ ?_) fun hδs ↦ (mul_le_mul_of_nonneg_right
    (min_le_right _ _) hs.1).trans ((mul_le_of_le_one_right (hf.pos δ hδ).le hs.2).trans
      (hf.monotoneOn ⟨hδ.1.le, hδ.2⟩ hs hδs.le))
  have hgt : c₀ < slope f 0 s := hball ⟨Metric.mem_ball.mpr (by
    rw [Real.dist_eq, sub_zero, abs_of_pos hpos]
    exact hsδ.trans_lt ((min_le_left _ _).trans_lt (half_lt_self hδ₀))), hpos⟩
  rw [slope_def_field, hf.map_zero, sub_zero, sub_zero, lt_div_iff₀ hpos] at hgt
  exact (mul_le_mul_of_nonneg_right (min_le_left _ _) hs.1).trans hgt.le

lemma SourceAssump.base {f : ℝ → ℝ} {κ lam : ℝ} (hf : SourceAssump f κ lam) :
    SourceBaseAssump f κ := (sourceAssump_iff.mp hf).1
lemma SourceAssump.lam_pos {f : ℝ → ℝ} {κ lam : ℝ} (hf : SourceAssump f κ lam) : 0 < lam :=
  (sourceAssump_iff.mp hf).2.1
lemma SourceAssump.lam_lt_f_one {f : ℝ → ℝ} {κ lam : ℝ} (hf : SourceAssump f κ lam) :
    lam < f 1 := (sourceAssump_iff.mp hf).2.2
lemma SourceAssump.lam_lt_one {f : ℝ → ℝ} {κ lam : ℝ} (hf : SourceAssump f κ lam) : lam < 1 :=
  hf.lam_lt_f_one.trans_le (hf.base.mem_Icc 1 ⟨zero_le_one, le_rfl⟩).2

end Assumptions

/-! ## 2. Properties of `cumulRecip`, `sM`, `gFunc`, and `sMinusInf` -/

section AuxFunctions

/-- Boundary value $F(1) = 0$. -/
theorem cumulRecip_one (f : ℝ → ℝ) : cumulRecip f 1 = 0 := by
  rw [cumulRecip_apply, intervalIntegral.integral_same]

lemma SourceBaseAssump.intervalIntegrable_inv {f : ℝ → ℝ} {κ : ℝ}
    (hf : SourceBaseAssump f κ) {s t : ℝ} (hs : s ∈ Ioc 0 1) (ht : t ∈ Ioc 0 1) :
    IntervalIntegrable (fun ρ ↦ (f ρ)⁻¹) volume s t :=
  have hsub : uIcc s t ⊆ Ioc 0 1 := fun _ hρ ↦
    ⟨(lt_min hs.1 ht.1).trans_le hρ.1, hρ.2.trans (max_le hs.2 ht.2)⟩
  ((hf.continuousOn.mono (hsub.trans Ioc_subset_Icc_self)).inv₀ fun ρ hρ ↦
    (hf.pos ρ (hsub hρ)).ne').intervalIntegrable

/-- Derivative $F'(s) = -1/f(s)$ on $(0, 1]$. -/
theorem SourceBaseAssump.hasDerivWithinAt_cumulRecip {f : ℝ → ℝ} {κ : ℝ}
    (hf : SourceBaseAssump f κ) {s : ℝ} (hs : s ∈ Ioc 0 1) :
    HasDerivWithinAt (cumulRecip f) (-(f s)⁻¹) (Ioc 0 1) s :=
  cumulRecip_def f ▸ hasDerivWithinAt_integral_left_Ioc hs
    ((hf.continuousOn.mono Ioc_subset_Icc_self).inv₀ fun ρ hρ ↦ (hf.pos ρ hρ).ne')

lemma SourceBaseAssump.hasDerivAt_cumulRecip {f : ℝ → ℝ} {κ : ℝ}
    (hf : SourceBaseAssump f κ) {s : ℝ} (hs : s ∈ Ioo 0 1) :
    HasDerivAt (cumulRecip f) (-(f s)⁻¹) s :=
  (hf.hasDerivWithinAt_cumulRecip (Ioo_subset_Ioc_self hs)).hasDerivAt
    (mem_of_superset (Ioo_mem_nhds hs.1 hs.2) Ioo_subset_Ioc_self)

lemma SourceBaseAssump.continuousOn_cumulRecip {f : ℝ → ℝ} {κ : ℝ}
    (hf : SourceBaseAssump f κ) : ContinuousOn (cumulRecip f) (Ioc 0 1) := fun _ hs ↦
  (hf.hasDerivWithinAt_cumulRecip hs).continuousWithinAt

/-- Regularity $F \in C^1((0, 1])$. -/
theorem SourceBaseAssump.contDiffOn_cumulRecip {f : ℝ → ℝ} {κ : ℝ}
    (hf : SourceBaseAssump f κ) : ContDiffOn ℝ 1 (cumulRecip f) (Ioc 0 1) :=
  (contDiffOn_one_iff_derivWithin (uniqueDiffOn_Ioc 0 1)).mpr
    ⟨fun _ hs ↦ (hf.hasDerivWithinAt_cumulRecip hs).differentiableWithinAt,
     ((hf.continuousOn.mono Ioc_subset_Icc_self).inv₀ fun s hs ↦ (hf.pos s hs).ne').neg.congr
       fun s hs ↦ (hf.hasDerivWithinAt_cumulRecip hs).derivWithin (uniqueDiffOn_Ioc 0 1 s hs)⟩

/-- Strict monotonicity $F$ strictly decreasing on $(0, 1]$. -/
theorem SourceBaseAssump.strictAntiOn_cumulRecip {f : ℝ → ℝ} {κ : ℝ}
    (hf : SourceBaseAssump f κ) : StrictAntiOn (cumulRecip f) (Ioc 0 1) :=
  strictAntiOn_of_deriv_neg (convex_Ioc 0 1) hf.continuousOn_cumulRecip fun s hs ↦ by
    rw [interior_Ioc] at hs; rw [(hf.hasDerivAt_cumulRecip hs).deriv]
    exact neg_neg_of_pos (inv_pos.mpr (hf.pos s (Ioo_subset_Ioc_self hs)))

/-- Positivity $F(s) > 0$ on $(0, 1)$. -/
theorem SourceBaseAssump.cumulRecip_pos {f : ℝ → ℝ} {κ : ℝ}
    (hf : SourceBaseAssump f κ) {s : ℝ} (hs : s ∈ Ioo 0 1) : 0 < cumulRecip f s :=
  cumulRecip_one f ▸
    hf.strictAntiOn_cumulRecip (Ioo_subset_Ioc_self hs) ⟨zero_lt_one, le_rfl⟩ hs.2

lemma SourceBaseAssump.cumulRecip_nonneg {f : ℝ → ℝ} {κ : ℝ}
    (hf : SourceBaseAssump f κ) {s : ℝ} (hs : s ∈ Ioc 0 1) : 0 ≤ cumulRecip f s :=
  (eq_or_lt_of_le hs.2).elim (fun h ↦ h ▸ cumulRecip_one f ▸ le_rfl)
    fun h ↦ (hf.cumulRecip_pos ⟨hs.1, h⟩).le

/-- Asymptotic blow-up $\lim_{s \searrow 0} F(s) = +\infty$. -/
theorem SourceBaseAssump.tendsto_cumulRecip_zero {f : ℝ → ℝ} {κ : ℝ}
    (hf : SourceBaseAssump f κ) : Tendsto (cumulRecip f) (𝓝[>] 0) atTop := by
  obtain ⟨C, hC, δ₀, hδ₀, hle⟩ := hf.upper_linear_near_zero
  let δ := min δ₀ 1; have hδ_pos : 0 < δ := lt_min hδ₀ zero_lt_one
  have hδ_mem : δ ∈ Ioc (0 : ℝ) 1 := ⟨hδ_pos, min_le_right _ _⟩
  refine tendsto_atTop_mono' _ ?_ (((Real.tendsto_log_atTop.comp
    (tendsto_inv_nhdsGT_zero.const_mul_atTop hδ_pos)).const_mul_atTop
      (inv_pos.mpr hC)).atTop_add (tendsto_const_nhds (x := cumulRecip f δ)))
  filter_upwards [inter_mem_nhdsWithin (Ioi 0) (Iio_mem_nhds hδ_pos)] with s hs
  have hs_mem : s ∈ Ioc (0 : ℝ) 1 := ⟨hs.1, hs.2.le.trans hδ_mem.2⟩
  have hmono : (∫ ρ in s..δ, (C * ρ)⁻¹) ≤ ∫ ρ in s..δ, (f ρ)⁻¹ :=
    intervalIntegral.integral_mono_on hs.2.le ((uIcc_of_le hs.2.le).symm ▸
      ((continuousOn_const.mul continuousOn_id : ContinuousOn (fun ρ : ℝ ↦ C * ρ) _).inv₀
        fun ρ (hρ : ρ ∈ Icc s δ) ↦ (mul_pos hC (hs.1.trans_le hρ.1)).ne')).intervalIntegrable
      (hf.intervalIntegrable_inv hs_mem hδ_mem) fun ρ hρ ↦ inv_anti₀
        (hf.pos ρ ⟨hs.1.trans_le hρ.1, hρ.2.trans hδ_mem.2⟩)
        (hle ρ ⟨hs.1.trans_le hρ.1, hρ.2.trans (min_le_left _ _)⟩)
  rw [intervalIntegral.integral_congr (g := fun ρ ↦ C⁻¹ * ρ⁻¹) fun ρ _ ↦ mul_inv C ρ,
    intervalIntegral.integral_const_mul, integral_inv_of_pos hs.1 hδ_pos, div_eq_mul_inv] at hmono
  rw [cumulRecip_apply f s, ← intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable_inv hs_mem hδ_mem) (hf.intervalIntegrable_inv hδ_mem
      ⟨zero_lt_one, le_rfl⟩), ← cumulRecip_apply]; dsimp only [Function.comp_apply]; linarith

private lemma sM_spec {f : ℝ → ℝ} {κ lam : ℝ} (hf : SourceAssump f κ lam) :
    sM f lam ∈ Ioo 0 1 ∧ f (sM f lam) = lam := by
  obtain ⟨s₀, hs₀, hfs₀⟩ := intermediate_value_Icc zero_le_one hf.base.continuousOn
    (by rw [hf.base.map_zero]; exact ⟨hf.lam_pos.le, hf.lam_lt_f_one.le⟩)
  have hs₀_oo : s₀ ∈ Ioo (0 : ℝ) 1 :=
    ⟨lt_of_le_of_ne hs₀.1 (by rintro rfl; linarith [hf.base.map_zero, hf.lam_pos]),
     lt_of_le_of_ne hs₀.2 (by rintro rfl; linarith [hf.lam_lt_f_one])⟩
  rw [sM_def, sSup_sub_le_eq hf.base.strictMonoOn hs₀ hfs₀
    (fun _ hx ↦ ⟨hx.1, hx.2.trans hs₀_oo.2.le⟩) (fun _ hx ↦ hx.1) hs₀_oo.1.le]
  exact ⟨hs₀_oo, hfs₀⟩

/-- Interior location $s_{\mathrm{M}} = f^{-1}(\lambda) \in (0, 1)$. -/
theorem SourceAssump.sM_mem_Ioo {f : ℝ → ℝ} {κ lam : ℝ} (hf : SourceAssump f κ lam) :
    sM f lam ∈ Ioo 0 1 := (sM_spec hf).1

/-- Defining equation $f(s_{\mathrm{M}}) = \lambda$. -/
theorem SourceAssump.f_sM {f : ℝ → ℝ} {κ lam : ℝ} (hf : SourceAssump f κ lam) :
    f (sM f lam) = lam := (sM_spec hf).2

/-- Characterization $s < s_{\mathrm{M}} \iff f(s) < \lambda$ on $[0, 1]$. -/
theorem SourceAssump.lt_sM_iff {f : ℝ → ℝ} {κ lam : ℝ} (hf : SourceAssump f κ lam)
    {s : ℝ} (hs : s ∈ Icc 0 1) : s < sM f lam ↔ f s < lam :=
  (hf.f_sM ▸ hf.base.strictMonoOn.lt_iff_lt hs (Ioo_subset_Icc_self hf.sM_mem_Ioo)).symm

/-- Characterization $s_{\mathrm{M}} < s \iff \lambda < f(s)$ on $[0, 1]$. -/
theorem SourceAssump.sM_lt_iff {f : ℝ → ℝ} {κ lam : ℝ} (hf : SourceAssump f κ lam)
    {s : ℝ} (hs : s ∈ Icc 0 1) : sM f lam < s ↔ lam < f s :=
  (hf.f_sM ▸ hf.base.strictMonoOn.lt_iff_lt (Ioo_subset_Icc_self hf.sM_mem_Ioo) hs).symm

/-- Characterization $s \le s_{\mathrm{M}} \iff f(s) \le \lambda$ on $[0, 1]$. -/
theorem SourceAssump.le_sM_iff {f : ℝ → ℝ} {κ lam : ℝ} (hf : SourceAssump f κ lam)
    {s : ℝ} (hs : s ∈ Icc 0 1) : s ≤ sM f lam ↔ f s ≤ lam :=
  (hf.f_sM ▸ hf.base.strictMonoOn.le_iff_le hs (Ioo_subset_Icc_self hf.sM_mem_Ioo)).symm

/-- Uniqueness of $s_{\mathrm{M}} = f^{-1}(\lambda)$ on $[0, 1]$. -/
theorem SourceAssump.sM_unique {f : ℝ → ℝ} {κ lam : ℝ} (hf : SourceAssump f κ lam)
    {s : ℝ} (hs : s ∈ Icc 0 1) (hfs : f s = lam) : s = sM f lam :=
  hf.base.strictMonoOn.injOn hs (Ioo_subset_Icc_self hf.sM_mem_Ioo) (hfs.trans hf.f_sM.symm)

/-- Endpoint value $g(1) = 1$. -/
theorem gFunc_one (f : ℝ → ℝ) (lam : ℝ) : gFunc f lam 1 = 1 := by
  rw [gFunc_apply, cumulRecip_one, mul_zero, add_zero]

/-- Derivative $g'(s) = 1 - \lambda / f(s)$ on $(0, 1]$. -/
theorem SourceBaseAssump.hasDerivWithinAt_gFunc {f : ℝ → ℝ} {κ : ℝ}
    (hf : SourceBaseAssump f κ) (lam : ℝ) {s : ℝ} (hs : s ∈ Ioc 0 1) :
    HasDerivWithinAt (gFunc f lam) (1 - lam / f s) (Ioc 0 1) s :=
  (((hasDerivWithinAt_id s (Ioc 0 1)).add ((hf.hasDerivWithinAt_cumulRecip hs).const_mul
    lam)).congr (fun _ _ ↦ by simp [gFunc_apply]) (by simp [gFunc_apply])).congr_deriv (by ring)

lemma SourceBaseAssump.hasDerivAt_gFunc {f : ℝ → ℝ} {κ : ℝ}
    (hf : SourceBaseAssump f κ) (lam : ℝ) {s : ℝ} (hs : s ∈ Ioo 0 1) :
    HasDerivAt (gFunc f lam) (1 - lam / f s) s :=
  (hf.hasDerivWithinAt_gFunc lam (Ioo_subset_Ioc_self hs)).hasDerivAt
    (mem_of_superset (Ioo_mem_nhds hs.1 hs.2) Ioo_subset_Ioc_self)

lemma SourceBaseAssump.continuousOn_gFunc {f : ℝ → ℝ} {κ : ℝ}
    (hf : SourceBaseAssump f κ) (lam : ℝ) : ContinuousOn (gFunc f lam) (Ioc 0 1) := fun _ hs ↦
  (hf.hasDerivWithinAt_gFunc lam hs).continuousWithinAt

/-- Strict anti-monotonicity of $g$ on $(0, s_{\mathrm{M}}]$. -/
theorem SourceAssump.strictAntiOn_gFunc_left {f : ℝ → ℝ} {κ lam : ℝ}
    (hf : SourceAssump f κ lam) : StrictAntiOn (gFunc f lam) (Ioc 0 (sM f lam)) :=
  strictAntiOn_of_deriv_neg (convex_Ioc 0 (sM f lam)) ((hf.base.continuousOn_gFunc lam).mono
    (Ioc_subset_Ioc_right hf.sM_mem_Ioo.2.le)) fun s hs ↦ by
      rw [interior_Ioc] at hs; have hs_oo : s ∈ Ioo 0 1 := ⟨hs.1, hs.2.trans hf.sM_mem_Ioo.2⟩
      rw [(hf.base.hasDerivAt_gFunc lam hs_oo).deriv]
      linarith [(one_lt_div (hf.base.pos s (Ioo_subset_Ioc_self hs_oo))).mpr
        ((hf.lt_sM_iff (Ioo_subset_Icc_self hs_oo)).mp hs.2)]

/-- Strict monotonicity of $g$ on $[s_{\mathrm{M}}, 1]$. -/
theorem SourceAssump.strictMonoOn_gFunc_right {f : ℝ → ℝ} {κ lam : ℝ}
    (hf : SourceAssump f κ lam) : StrictMonoOn (gFunc f lam) (Icc (sM f lam) 1) :=
  strictMonoOn_of_deriv_pos (convex_Icc (sM f lam) 1) ((hf.base.continuousOn_gFunc lam).mono
    fun s hs ↦ ⟨hf.sM_mem_Ioo.1.trans_le hs.1, hs.2⟩) fun s hs ↦ by
      rw [interior_Icc] at hs; have hs_oo : s ∈ Ioo 0 1 := ⟨hf.sM_mem_Ioo.1.trans hs.1, hs.2⟩
      rw [(hf.base.hasDerivAt_gFunc lam hs_oo).deriv]
      linarith [(div_lt_one (hf.base.pos s (Ioo_subset_Ioc_self hs_oo))).mpr
        ((hf.sM_lt_iff (Ioo_subset_Icc_self hs_oo)).mp hs.1)]

/-- Strict minimum bound $g(s_{\mathrm{M}}) < 1$. -/
theorem SourceAssump.gFunc_sM_lt_one {f : ℝ → ℝ} {κ lam : ℝ}
    (hf : SourceAssump f κ lam) : gFunc f lam (sM f lam) < 1 :=
  gFunc_one f lam ▸ hf.strictMonoOn_gFunc_right ⟨le_rfl, hf.sM_mem_Ioo.2.le⟩
    ⟨hf.sM_mem_Ioo.2.le, le_rfl⟩ hf.sM_mem_Ioo.2

/-- Asymptotic blow-up $\lim_{s \searrow 0} g(s) = +\infty$. -/
theorem SourceAssump.tendsto_gFunc_zero {f : ℝ → ℝ} {κ lam : ℝ}
    (hf : SourceAssump f κ lam) : Tendsto (gFunc f lam) (𝓝[>] 0) atTop := by
  simpa only [← gFunc_apply] using tendsto_atTop_add_left_of_le' (𝓝[>] (0 : ℝ)) 0
    (eventually_nhdsWithin_of_forall fun _ hx ↦ hx.le)
    (hf.base.tendsto_cumulRecip_zero.const_mul_atTop hf.lam_pos)

private lemma sMinusInf_spec {f : ℝ → ℝ} {κ lam : ℝ} (hf : SourceAssump f κ lam) :
    sMinusInf f lam ∈ Ioo 0 (sM f lam) ∧ gFunc f lam (sMinusInf f lam) = 1 := by
  have hm := hf.sM_mem_Ioo
  obtain ⟨δ, ⟨hδ_gt, hδ_lt⟩, hδ_pos⟩ := ((hf.tendsto_gFunc_zero.eventually (Ioi_mem_atTop 1)).and
    (nhdsWithin_le_nhds (Iio_mem_nhds hm.1)) |>.and self_mem_nhdsWithin).exists
  obtain ⟨s₀, hs₀, hgs₀⟩ := intermediate_value_Icc' hδ_lt.le
    ((hf.base.continuousOn_gFunc lam).mono fun _ hs ↦ ⟨hδ_pos.trans_le hs.1, hs.2.trans hm.2.le⟩)
    ⟨hf.gFunc_sM_lt_one.le, hδ_gt.le⟩
  have hs₀_oo : s₀ ∈ Ioo 0 (sM f lam) := ⟨hδ_pos.trans_le hs₀.1,
    lt_of_le_of_ne hs₀.2 fun heq ↦ hf.gFunc_sM_lt_one.ne (heq ▸ hgs₀)⟩
  rw [sMinusInf_def, sInf_sub_le_eq hf.strictAntiOn_gFunc_left (Ioo_subset_Ioc_self hs₀_oo) hgs₀
    (fun _ hx ↦ ⟨hs₀_oo.1.trans_le hx.1, hx.2⟩) (fun _ hx ↦ hx.2) hs₀_oo.2.le]
  exact ⟨hs₀_oo, hgs₀⟩

/-- Interior location $s_{-\infty} \in (0, s_{\mathrm{M}})$. -/
theorem SourceAssump.sMinusInf_mem_Ioo {f : ℝ → ℝ} {κ lam : ℝ} (hf : SourceAssump f κ lam) :
    sMinusInf f lam ∈ Ioo 0 (sM f lam) := (sMinusInf_spec hf).1

lemma SourceAssump.sMinusInf_mem_Ioo_one {f : ℝ → ℝ} {κ lam : ℝ}
    (hf : SourceAssump f κ lam) : sMinusInf f lam ∈ Ioo 0 1 :=
  ⟨hf.sMinusInf_mem_Ioo.1, hf.sMinusInf_mem_Ioo.2.trans hf.sM_mem_Ioo.2⟩

/-- Defining equation $g(s_{-\infty}) = 1$. -/
theorem SourceAssump.gFunc_sMinusInf {f : ℝ → ℝ} {κ lam : ℝ} (hf : SourceAssump f κ lam) :
    gFunc f lam (sMinusInf f lam) = 1 := (sMinusInf_spec hf).2

/-- Positivity $g(s) > 1$ on $(0, s_{-\infty})$. -/
theorem SourceAssump.one_lt_gFunc_of_mem_Ioo {f : ℝ → ℝ} {κ lam : ℝ}
    (hf : SourceAssump f κ lam) {s : ℝ} (hs : s ∈ Ioo 0 (sMinusInf f lam)) : 1 < gFunc f lam s :=
  hf.gFunc_sMinusInf ▸ hf.strictAntiOn_gFunc_left ⟨hs.1, hs.2.le.trans hf.sMinusInf_mem_Ioo.2.le⟩
    (Ioo_subset_Ioc_self hf.sMinusInf_mem_Ioo) hs.2

/-- Strict bound $g(s) < 1$ on $(s_{-\infty}, 1)$. -/
theorem SourceAssump.gFunc_lt_one_of_mem_Ioo {f : ℝ → ℝ} {κ lam : ℝ}
    (hf : SourceAssump f κ lam) {s : ℝ} (hs : s ∈ Ioo (sMinusInf f lam) 1) : gFunc f lam s < 1 :=
  (le_or_gt s (sM f lam)).elim
    (fun hle ↦ hf.gFunc_sMinusInf ▸ hf.strictAntiOn_gFunc_left
      (Ioo_subset_Ioc_self hf.sMinusInf_mem_Ioo) ⟨hf.sMinusInf_mem_Ioo.1.trans hs.1, hle⟩ hs.1)
    fun hgt ↦ gFunc_one f lam ▸ hf.strictMonoOn_gFunc_right ⟨hgt.le, hs.2.le⟩
      ⟨hf.sM_mem_Ioo.2.le, le_rfl⟩ hs.2

/-- Uniqueness of $s_{-\infty} \in (0, 1)$ solving $g(s) = 1$. -/
theorem SourceAssump.sMinusInf_unique {f : ℝ → ℝ} {κ lam : ℝ} (hf : SourceAssump f κ lam)
    {s : ℝ} (hs : s ∈ Ioo 0 1) (hg : gFunc f lam s = 1) : s = sMinusInf f lam :=
  (lt_trichotomy s (sMinusInf f lam)).elim (fun h ↦ absurd hg (hf.one_lt_gFunc_of_mem_Ioo
    ⟨hs.1, h⟩).ne') fun h ↦ h.elim id fun h ↦ absurd hg (hf.gFunc_lt_one_of_mem_Ioo ⟨h, hs.2⟩).ne

end AuxFunctions

/-! ## 3. Nullcline `ell`, `gIntegral`, Monod Regime, `phiFunc`, `phiInv`, `geField` -/

section NullclineAndPotentials

/-- Algebraic identity $\ell(s) = \gamma^{-1}(1 - g(s))$. -/
theorem ell_eq_one_sub_gFunc (f : ℝ → ℝ) (lam γ s : ℝ) :
    ell f lam γ s = γ⁻¹ * (1 - gFunc f lam s) := by rw [ell_apply, gFunc_apply]; ring

/-- Boundary value $\ell(1) = 0$. -/
theorem ell_one (f : ℝ → ℝ) (lam γ : ℝ) : ell f lam γ 1 = 0 := by
  rw [ell_eq_one_sub_gFunc, gFunc_one, sub_self, mul_zero]

/-- Equilibrium value $\ell(s_{-\infty}) = 0$. -/
theorem SourceAssump.ell_sMinusInf {f : ℝ → ℝ} {κ lam : ℝ}
    (hf : SourceAssump f κ lam) (γ : ℝ) : ell f lam γ (sMinusInf f lam) = 0 := by
  rw [ell_eq_one_sub_gFunc, hf.gFunc_sMinusInf, sub_self, mul_zero]

/-- Derivative $\ell'(s) = \gamma^{-1}(\lambda/f(s) - 1)$ on $(0, 1]$. -/
theorem SourceBaseAssump.hasDerivWithinAt_ell {f : ℝ → ℝ} {κ : ℝ}
    (hf : SourceBaseAssump f κ) (lam γ : ℝ) {s : ℝ} (hs : s ∈ Ioc 0 1) :
    HasDerivWithinAt (ell f lam γ) (γ⁻¹ * (lam / f s - 1)) (Ioc 0 1) s :=
  ((((hasDerivWithinAt_const s (Ioc 0 1) (1 : ℝ)).sub (hasDerivWithinAt_id s (Ioc 0 1))).sub
    ((hf.hasDerivWithinAt_cumulRecip hs).const_mul lam)).const_mul γ⁻¹ |>.congr
    (fun _ _ ↦ by simp [ell_apply]) (by simp [ell_apply])).congr_deriv (by ring)

lemma SourceBaseAssump.continuousOn_ell {f : ℝ → ℝ} {κ : ℝ}
    (hf : SourceBaseAssump f κ) (lam γ : ℝ) : ContinuousOn (ell f lam γ) (Ioc 0 1) :=
  fun _ hs ↦ (hf.hasDerivWithinAt_ell lam γ hs).continuousWithinAt

/-- Strict monotonicity of $\ell$ on $(0, s_{\mathrm{M}}]$. -/
theorem SourceAssump.strictMonoOn_ell_left {f : ℝ → ℝ} {κ lam : ℝ}
    (hf : SourceAssump f κ lam) {γ : ℝ} (hγ : 0 < γ) :
    StrictMonoOn (ell f lam γ) (Ioc 0 (sM f lam)) := fun _ hx _ hy hxy ↦ by
  simp only [ell_eq_one_sub_gFunc]; gcongr; exact hf.strictAntiOn_gFunc_left hx hy hxy

/-- Strict anti-monotonicity of $\ell$ on $[s_{\mathrm{M}}, 1]$. -/
theorem SourceAssump.strictAntiOn_ell_right {f : ℝ → ℝ} {κ lam : ℝ}
    (hf : SourceAssump f κ lam) {γ : ℝ} (hγ : 0 < γ) :
    StrictAntiOn (ell f lam γ) (Icc (sM f lam) 1) := fun _ hx _ hy hxy ↦ by
  simp only [ell_eq_one_sub_gFunc]; gcongr; exact hf.strictMonoOn_gFunc_right hx hy hxy

/-- Positivity $\ell(s) > 0$ on $(s_{-\infty}, 1)$. -/
theorem SourceAssump.ell_pos_on_Ioo {f : ℝ → ℝ} {κ lam : ℝ} (hf : SourceAssump f κ lam)
    {γ : ℝ} (hγ : 0 < γ) : ∀ s ∈ Ioo (sMinusInf f lam) 1, 0 < ell f lam γ s := fun s hs ↦
  ell_eq_one_sub_gFunc f lam γ s ▸
    mul_pos (inv_pos.mpr hγ) (sub_pos.mpr (hf.gFunc_lt_one_of_mem_Ioo hs))

/-- Negativity $\ell(s) < 0$ on $(0, s_{-\infty})$. -/
theorem SourceAssump.ell_neg_on_Ioo {f : ℝ → ℝ} {κ lam : ℝ} (hf : SourceAssump f κ lam)
    {γ : ℝ} (hγ : 0 < γ) : ∀ s ∈ Ioo 0 (sMinusInf f lam), ell f lam γ s < 0 := fun s hs ↦
  ell_eq_one_sub_gFunc f lam γ s ▸
    mul_neg_of_pos_of_neg (inv_pos.mpr hγ) (sub_neg.mpr (hf.one_lt_gFunc_of_mem_Ioo hs))

/-- Asymptotic limit $\lim_{s \searrow 0} \ell(s) = -\infty$. -/
theorem SourceAssump.tendsto_ell_zero {f : ℝ → ℝ} {κ lam : ℝ} (hf : SourceAssump f κ lam)
    {γ : ℝ} (hγ : 0 < γ) : Tendsto (ell f lam γ) (𝓝[>] 0) atBot := by
  simpa only [← sub_eq_add_neg, ← ell_eq_one_sub_gFunc] using (tendsto_atBot_add_const_left
    (𝓝[>] (0 : ℝ)) 1 (tendsto_neg_atBot_iff.mpr hf.tendsto_gFunc_zero)).const_mul_atBot
    (inv_pos.mpr hγ)

/-- Negative slope $\ell'(1) < 0$ at $s = 1$. -/
theorem SourceAssump.ell_deriv_one_neg {f : ℝ → ℝ} {κ lam : ℝ}
    (hf : SourceAssump f κ lam) {γ : ℝ} (hγ : 0 < γ) :
    derivWithin (ell f lam γ) (Ioc 0 1) 1 < 0 := by
  rw [(hf.base.hasDerivWithinAt_ell lam γ ⟨zero_lt_one, le_rfl⟩).derivWithin
    (uniqueDiffOn_Ioc 0 1 1 ⟨zero_lt_one, le_rfl⟩)]
  exact mul_neg_of_pos_of_neg (inv_pos.mpr hγ)
    (sub_neg.mpr ((div_lt_one (hf.base.pos 1 ⟨zero_lt_one, le_rfl⟩)).mpr hf.lam_lt_f_one))

/-- Peak bound $\ell(s_{\mathrm{M}}) > 1$ in the parameter regime `(2.13)`. -/
theorem ParameterRegime.one_lt_ell_sM {f : ℝ → ℝ} {lam γ : ℝ}
    (hreg : ParameterRegime f lam γ) : 1 < ell f lam γ (sM f lam) := by
  obtain ⟨_, _, hγ₀, _, hg⟩ := parameterRegime_iff.mp hreg
  rw [ell_eq_one_sub_gFunc, ← div_eq_inv_mul, lt_div_iff₀ hγ₀]; linarith

private lemma sLowerStar_spec {f : ℝ → ℝ} {κ lam γ : ℝ}
    (hf : SourceAssump f κ lam) (hreg : ParameterRegime f lam γ) :
    sLowerStar f lam γ ∈ Ioo (sMinusInf f lam) (sM f lam) ∧
      ell f lam γ (sLowerStar f lam γ) = 1 := by
  have hγ₀ := (parameterRegime_iff.mp hreg).2.2.1; have hsi := hf.sMinusInf_mem_Ioo
  obtain ⟨s₀, hs₀, hs₀_eq⟩ := intermediate_value_Icc hsi.2.le
    ((hf.base.continuousOn_ell lam γ).mono fun _ hs ↦
      ⟨hsi.1.trans_le hs.1, hs.2.trans hf.sM_mem_Ioo.2.le⟩)
    (by rw [hf.ell_sMinusInf]; exact ⟨zero_le_one, hreg.one_lt_ell_sM.le⟩)
  have hs₀_oo : s₀ ∈ Ioo (sMinusInf f lam) (sM f lam) :=
    ⟨lt_of_le_of_ne hs₀.1 (fun h ↦ by rw [← h, hf.ell_sMinusInf] at hs₀_eq; norm_num at hs₀_eq),
     lt_of_le_of_ne hs₀.2 (fun h ↦ by rw [h] at hs₀_eq; linarith [hreg.one_lt_ell_sM])⟩
  rw [sLowerStar_def, show {s ∈ Ioc (0 : ℝ) (sM f lam) | 1 ≤ ell f lam γ s} =
      {s ∈ Ioc (0 : ℝ) (sM f lam) | -ell f lam γ s ≤ -1} by ext; simp [neg_le_neg_iff],
    sInf_sub_le_eq (fun _ hx _ hy hxy ↦ neg_lt_neg (hf.strictMonoOn_ell_left hγ₀ hx hy hxy))
      ⟨hsi.1.trans hs₀_oo.1, hs₀_oo.2.le⟩ (congrArg Neg.neg hs₀_eq)
      (fun _ hx ↦ ⟨(hsi.1.trans hs₀_oo.1).trans_le hx.1, hx.2⟩) (fun _ hx ↦ hx.2) hs₀_oo.2.le]
  exact ⟨hs₀_oo, hs₀_eq⟩

/-- Interior location $s_* \in (s_{-\infty}, s_{\mathrm{M}})$. -/
theorem sLowerStar_mem_Ioo {f : ℝ → ℝ} {κ lam γ : ℝ} (hf : SourceAssump f κ lam)
    (hreg : ParameterRegime f lam γ) : sLowerStar f lam γ ∈ Ioo (sMinusInf f lam) (sM f lam) :=
  (sLowerStar_spec hf hreg).1

/-- Nullcline intersection $\ell(s_*) = 1$. -/
theorem ell_sLowerStar {f : ℝ → ℝ} {κ lam γ : ℝ} (hf : SourceAssump f κ lam)
    (hreg : ParameterRegime f lam γ) : ell f lam γ (sLowerStar f lam γ) = 1 :=
  (sLowerStar_spec hf hreg).2

private lemma sUpperStar_spec {f : ℝ → ℝ} {κ lam γ : ℝ}
    (hf : SourceAssump f κ lam) (hreg : ParameterRegime f lam γ) :
    sUpperStar f lam γ ∈ Ioo (sM f lam) 1 ∧ ell f lam γ (sUpperStar f lam γ) = 1 := by
  have hγ₀ := (parameterRegime_iff.mp hreg).2.2.1
  obtain ⟨s₀, hs₀, hs₀_eq⟩ := intermediate_value_Icc' hf.sM_mem_Ioo.2.le
    ((hf.base.continuousOn_ell lam γ).mono fun _ hs ↦ ⟨hf.sM_mem_Ioo.1.trans_le hs.1, hs.2⟩)
    (by rw [ell_one]; exact ⟨zero_le_one, hreg.one_lt_ell_sM.le⟩)
  have hs₀_oo : s₀ ∈ Ioo (sM f lam) 1 :=
    ⟨lt_of_le_of_ne hs₀.1 (fun h ↦ by rw [← h] at hs₀_eq; linarith [hreg.one_lt_ell_sM]),
     lt_of_le_of_ne hs₀.2 (fun h ↦ by rw [h, ell_one] at hs₀_eq; norm_num at hs₀_eq)⟩
  rw [sUpperStar_def, show {s ∈ Ico (sM f lam) 1 | 1 ≤ ell f lam γ s} =
      {s ∈ Ico (sM f lam) 1 | -ell f lam γ s ≤ -1} by ext; simp [neg_le_neg_iff],
    sSup_sub_le_eq (fun _ hx _ hy hxy ↦ neg_lt_neg (hf.strictAntiOn_ell_right hγ₀
      (Ico_subset_Icc_self hx) (Ico_subset_Icc_self hy) hxy)) (Ioo_subset_Ico_self hs₀_oo)
      (congrArg Neg.neg hs₀_eq) (fun _ hx ↦ ⟨hx.1, hx.2.trans_lt hs₀_oo.2⟩)
      (fun _ hx ↦ hx.1) hs₀_oo.1.le]
  exact ⟨hs₀_oo, hs₀_eq⟩

/-- Interior location $s^* \in (s_{\mathrm{M}}, 1)$. -/
theorem sUpperStar_mem_Ioo {f : ℝ → ℝ} {κ lam γ : ℝ} (hf : SourceAssump f κ lam)
    (hreg : ParameterRegime f lam γ) : sUpperStar f lam γ ∈ Ioo (sM f lam) 1 :=
  (sUpperStar_spec hf hreg).1

/-- Nullcline intersection $\ell(s^*) = 1$. -/
theorem ell_sUpperStar {f : ℝ → ℝ} {κ lam γ : ℝ} (hf : SourceAssump f κ lam)
    (hreg : ParameterRegime f lam γ) : ell f lam γ (sUpperStar f lam γ) = 1 :=
  (sUpperStar_spec hf hreg).2

/-- Strictly above $1$: $\ell(s) > 1$ on $(s_*, s^*)$. -/
theorem one_lt_ell_on_Ioo {f : ℝ → ℝ} {κ lam γ : ℝ}
    (hf : SourceAssump f κ lam) (hreg : ParameterRegime f lam γ) :
    ∀ s ∈ Ioo (sLowerStar f lam γ) (sUpperStar f lam γ), 1 < ell f lam γ s := fun _ hs ↦ by
  have hγ₀ := (parameterRegime_iff.mp hreg).2.2.1
  have hlo := sLowerStar_mem_Ioo hf hreg; have hhi := sUpperStar_mem_Ioo hf hreg
  exact (le_or_gt _ (sM f lam)).elim
    (fun hsm ↦ ell_sLowerStar hf hreg ▸ hf.strictMonoOn_ell_left hγ₀ ⟨hf.sMinusInf_mem_Ioo.1.trans
      hlo.1, hlo.2.le⟩ ⟨(hf.sMinusInf_mem_Ioo.1.trans hlo.1).trans hs.1, hsm⟩ hs.1)
    fun hsm ↦ ell_sUpperStar hf hreg ▸ hf.strictAntiOn_ell_right hγ₀
      ⟨hsm.le, hs.2.le.trans hhi.2.le⟩ (Ioo_subset_Icc_self hhi) hs.2

/-- Strictly below $1$: $\ell(s) < 1$ on $(0, s_*)$. -/
theorem ell_lt_one_left {f : ℝ → ℝ} {κ lam : ℝ} {γ : ℝ} (hf : SourceAssump f κ lam)
    (hreg : ParameterRegime f lam γ) : ∀ s ∈ Ioo 0 (sLowerStar f lam γ), ell f lam γ s < 1 :=
  fun _ hs ↦ let hlo := sLowerStar_mem_Ioo hf hreg
  ell_sLowerStar hf hreg ▸ hf.strictMonoOn_ell_left (parameterRegime_iff.mp hreg).2.2.1
    ⟨hs.1, hs.2.le.trans hlo.2.le⟩ ⟨hf.sMinusInf_mem_Ioo.1.trans hlo.1, hlo.2.le⟩ hs.2

/-- Strictly below $1$: $\ell(s) < 1$ on $(s^*, 1)$. -/
theorem ell_lt_one_right {f : ℝ → ℝ} {κ lam γ : ℝ} (hf : SourceAssump f κ lam)
    (hreg : ParameterRegime f lam γ) : ∀ s ∈ Ioo (sUpperStar f lam γ) 1, ell f lam γ s < 1 :=
  fun _ hs ↦ let hhi := sUpperStar_mem_Ioo hf hreg
  ell_sUpperStar hf hreg ▸ hf.strictAntiOn_ell_right (parameterRegime_iff.mp hreg).2.2.1
    (Ioo_subset_Icc_self hhi) ⟨hhi.1.le.trans hs.1.le, hs.2.le⟩ hs.1

/-- Strictly below $1$: $\ell(s) < 1$ on $(0, s_*) \cup (s^*, 1)$. -/
theorem ell_lt_one_on_union {f : ℝ → ℝ} {κ lam γ : ℝ}
    (hf : SourceAssump f κ lam) (hreg : ParameterRegime f lam γ) :
    ∀ s ∈ Ioo 0 (sLowerStar f lam γ) ∪ Ioo (sUpperStar f lam γ) 1, ell f lam γ s < 1 :=
  fun _ h ↦ h.elim (ell_lt_one_left hf hreg _) (ell_lt_one_right hf hreg _)

/-- Endpoint value $\mathcal{G}(1) = 0$. -/
theorem gIntegral_one (f : ℝ → ℝ) (lam γ : ℝ) : gIntegral f lam γ 1 = 0 := by
  rw [gIntegral_apply, intervalIntegral.integral_same]

/-- Integral representation
$\mathcal{G}(s) = \gamma \int_s^1 (1 - \ell(\varrho)) / f(\varrho)\, d\varrho$. -/
theorem gIntegral_eq_gamma_integral_ell (f : ℝ → ℝ) (lam : ℝ) {γ : ℝ} (hγ : γ ≠ 0) (s : ℝ) :
    gIntegral f lam γ s = γ * ∫ ρ in s..1, (1 - ell f lam γ ρ) / f ρ := by
  rw [gIntegral_apply, ← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_congr fun ρ _ ↦ by rw [ell_apply]; field_simp [hγ]; ring

/-- Alternate expansion
$\mathcal{G}(s) = \int_s^1 \frac{\varrho}{f(\varrho)}\, d\varrho +
\frac{\lambda}{2} F(s)^2 - (1 - \gamma) F(s)$. -/
theorem SourceBaseAssump.gIntegral_eq_alt {f : ℝ → ℝ} {κ : ℝ}
    (hf : SourceBaseAssump f κ) (lam γ : ℝ) {s : ℝ} (hs : s ∈ Ioc 0 1) :
    gIntegral f lam γ s = (∫ ρ in s..1, ρ / f ρ) + (lam / 2) * (cumulRecip f s) ^ 2 -
      (1 - γ) * cumulRecip f s := by
  have hsub : uIcc s 1 ⊆ Ioc 0 1 := uIcc_of_le hs.2 ▸ fun _ hρ ↦ ⟨hs.1.trans_le hρ.1, hρ.2⟩
  have hf_cont := hf.continuousOn.mono (hsub.trans Ioc_subset_Icc_self)
  have hf_ne : ∀ ρ ∈ uIcc s 1, f ρ ≠ 0 := fun ρ hρ ↦ (hf.pos ρ (hsub hρ)).ne'
  have hi1 : IntervalIntegrable (fun ρ ↦ ρ / f ρ) volume s 1 :=
    (continuousOn_id.div hf_cont hf_ne).intervalIntegrable
  have hi2 : IntervalIntegrable (fun ρ ↦ cumulRecip f ρ * (f ρ)⁻¹) volume s 1 :=
    ((hf.continuousOn_cumulRecip.mono hsub).mul (hf_cont.inv₀ hf_ne)).intervalIntegrable
  have hH := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    (f := fun ρ ↦ -(1 / 2 : ℝ) * (cumulRecip f ρ) ^ 2) hs.2 (continuousOn_const.mul
      ((hf.continuousOn_cumulRecip.mono fun _ hρ ↦ hsub (Icc_subset_uIcc hρ)).pow 2))
    (fun ρ hρ ↦ (((hf.hasDerivAt_cumulRecip ⟨hs.1.trans hρ.1, hρ.2⟩).pow 2).const_mul
      (-(1 / 2 : ℝ))).congr_deriv (by ring)) hi2
  rw [gIntegral_apply, intervalIntegral.integral_congr (g := fun ρ ↦ ρ / f ρ + lam *
      (cumulRecip f ρ * (f ρ)⁻¹) - (1 - γ) * (f ρ)⁻¹) fun _ _ ↦ by ring,
    intervalIntegral.integral_sub (hi1.add (hi2.const_mul lam)) ((hf.intervalIntegrable_inv hs
      ⟨zero_lt_one, le_rfl⟩).const_mul (1 - γ)), intervalIntegral.integral_add hi1
      (hi2.const_mul lam)]
  simp only [intervalIntegral.integral_const_mul, hH, cumulRecip_one, ← cumulRecip_apply]; ring

private lemma SourceBaseAssump.continuousOn_gIntegrand {f : ℝ → ℝ} {κ : ℝ}
    (hf : SourceBaseAssump f κ) (lam γ : ℝ) :
    ContinuousOn (fun ρ ↦ (ρ + lam * cumulRecip f ρ - (1 - γ)) / f ρ) (Ioc 0 1) :=
  ((continuousOn_id.add (continuousOn_const.mul hf.continuousOn_cumulRecip)).sub
    continuousOn_const).div (hf.continuousOn.mono Ioc_subset_Icc_self) fun ρ hρ ↦
      (hf.pos ρ hρ).ne'

/-- Derivative $\mathcal{G}'(s) = -\gamma (1 - \ell(s)) / f(s)$ on $(0, 1]$. -/
theorem SourceBaseAssump.hasDerivWithinAt_gIntegral {f : ℝ → ℝ} {κ : ℝ}
    (hf : SourceBaseAssump f κ) (lam : ℝ) {γ : ℝ} (hγ : γ ≠ 0) {s : ℝ} (hs : s ∈ Ioc 0 1) :
    HasDerivWithinAt (gIntegral f lam γ) (-γ * (1 - ell f lam γ s) / f s) (Ioc 0 1) s :=
  (gIntegral_def f lam γ ▸ hasDerivWithinAt_integral_left_Ioc hs
    (hf.continuousOn_gIntegrand lam γ)).congr_deriv (by rw [ell_apply]; field_simp [hγ]; ring)

lemma SourceBaseAssump.continuousOn_gIntegral {f : ℝ → ℝ} {κ : ℝ}
    (hf : SourceBaseAssump f κ) (lam γ : ℝ) : ContinuousOn (gIntegral f lam γ) (Ioc 0 1) :=
  fun _ hs ↦ gIntegral_def f lam γ ▸
    (hasDerivWithinAt_integral_left_Ioc hs (hf.continuousOn_gIntegrand lam γ)).continuousWithinAt

/-- Positivity $\mathcal{G}(s) > 0$ on $[s^*, 1)$. -/
theorem gIntegral_pos_on_Ico_sUpperStar {f : ℝ → ℝ} {κ lam γ : ℝ}
    (hf : SourceAssump f κ lam) (hreg : ParameterRegime f lam γ) :
    ∀ s ∈ Ico (sUpperStar f lam γ) 1, 0 < gIntegral f lam γ s := fun s hs ↦ by
  have hγ₀ := (parameterRegime_iff.mp hreg).2.2.1
  have hsub : Icc s 1 ⊆ Ioc 0 1 := fun _ hρ ↦
    ⟨(hf.sM_mem_Ioo.1.trans (sUpperStar_mem_Ioo hf hreg).1).trans_le (hs.1.trans hρ.1), hρ.2⟩
  rw [gIntegral_eq_gamma_integral_ell f lam hγ₀.ne' s]
  refine mul_pos hγ₀ (intervalIntegral.intervalIntegral_pos_of_pos_on
    (((uIcc_of_le hs.2.le).symm ▸ (continuousOn_const.sub ((hf.base.continuousOn_ell lam γ).mono
      hsub)).div (hf.base.continuousOn.mono (hsub.trans Ioc_subset_Icc_self))
      fun ρ hρ ↦ (hf.base.pos ρ (hsub hρ)).ne').intervalIntegrable)
    (fun ρ hρ ↦ div_pos (sub_pos.mpr (ell_lt_one_right hf hreg ρ ⟨hs.1.trans_lt hρ.1, hρ.2⟩))
      (hf.base.pos ρ (hsub ⟨hρ.1.le, hρ.2.le⟩))) hs.2)

/-- Strict anti-monotonicity of $\mathcal{G}$ on $[s_{-\infty}, s_*]$. -/
theorem gIntegral_strictAnti_left {f : ℝ → ℝ} {κ lam γ : ℝ}
    (hf : SourceAssump f κ lam) (hreg : ParameterRegime f lam γ) :
    StrictAntiOn (gIntegral f lam γ) (Icc (sMinusInf f lam) (sLowerStar f lam γ)) := by
  have hγ₀ := (parameterRegime_iff.mp hreg).2.2.1
  have hsi := hf.sMinusInf_mem_Ioo; have hlo := sLowerStar_mem_Ioo hf hreg
  refine strictAntiOn_of_deriv_neg (convex_Icc _ _) ((hf.base.continuousOn_gIntegral lam γ).mono
    fun _ hs ↦ ⟨hsi.1.trans_le hs.1, hs.2.trans (hlo.2.le.trans hf.sM_mem_Ioo.2.le)⟩)
    fun s hs ↦ by
      rw [interior_Icc] at hs
      have hs_oo : s ∈ Ioo 0 1 := ⟨hsi.1.trans hs.1, hs.2.trans (hlo.2.trans hf.sM_mem_Ioo.2)⟩
      rw [((hf.base.hasDerivWithinAt_gIntegral lam hγ₀.ne' (Ioo_subset_Ioc_self hs_oo)).hasDerivAt
        (mem_of_superset (Ioo_mem_nhds hs_oo.1 hs_oo.2) Ioo_subset_Ioc_self)).deriv]
      exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_lt_zero.mpr hγ₀) (sub_pos.mpr
        (ell_lt_one_left hf hreg s ⟨hs_oo.1, hs.2⟩))) (hf.base.pos s (Ioo_subset_Ioc_self hs_oo))

/-- Boundary positivity $\mathcal{G}(s_{-\infty}) > 0$ when $\mathcal{G} > 0$ on
$(s_{-\infty}, 1)$. -/
theorem gIntegral_sMinusInf_pos_of_Ioo {f : ℝ → ℝ} {κ lam γ : ℝ}
    (hf : SourceAssump f κ lam) (hreg : ParameterRegime f lam γ)
    (hpos : ∀ s ∈ Ioo (sMinusInf f lam) 1, 0 < gIntegral f lam γ s) :
    0 < gIntegral f lam γ (sMinusInf f lam) :=
  have hlo := sLowerStar_mem_Ioo hf hreg
  (hpos _ ⟨hlo.1, hlo.2.trans hf.sM_mem_Ioo.2⟩).trans
    ((gIntegral_strictAnti_left hf hreg) ⟨le_rfl, hlo.1.le⟩ ⟨hlo.1.le, le_rfl⟩ hlo.1)

/-- Monod source function $s \mapsto s / (\kappa + s)$ satisfies `(P2)` base assumptions. -/
theorem monod_sourceBaseAssump {κ : ℝ} (hκ₀ : 0 < κ) (hκ₁ : κ ≤ 1) :
    SourceBaseAssump (fun s ↦ s / (κ + s)) κ := by
  refine sourceBaseAssump_iff.mpr ⟨hκ₀, hκ₁, fun s hs ↦ ⟨div_nonneg hs.1 (by linarith [hs.1]),
    (div_le_one (by linarith [hs.1])).mpr (by linarith [hs.1])⟩, fun s₁ hs₁ s₂ hs₂ _ ↦ ?_,
    contDiffOn_id.div (contDiffOn_const.add contDiffOn_id) fun s hs ↦ by linarith [hs.1],
    by simp, (((hasDerivAt_id (0 : ℝ)).div ((hasDerivAt_id (0 : ℝ)).const_add κ)
      (by simpa using hκ₀.ne')).hasDerivWithinAt (s := Ici 0)).congr_deriv
      (by simp; field_simp [hκ₀.ne'])⟩
  rw [div_lt_div_iff₀ (by linarith [hs₁.1]) (by linarith [hs₂.1])]; nlinarith

/-- Monod source function $s \mapsto s / (\kappa + s)$ satisfies `(P2)` when
$0 < \lambda < f(1)$. -/
theorem monod_sourceAssump {κ lam : ℝ} (hκ₀ : 0 < κ) (hκ₁ : κ ≤ 1)
    (hlam₀ : 0 < lam) (hlam₁ : lam < (fun s ↦ s / (κ + s)) 1) :
    SourceAssump (fun s ↦ s / (κ + s)) κ lam :=
  sourceAssump_iff.mpr ⟨monod_sourceBaseAssump hκ₀ hκ₁, hlam₀, hlam₁⟩

/-- Closed form $F(s) = 1 - s - \kappa \log s$ for the Monod source function. -/
theorem cumulRecip_monod {κ s : ℝ} (hs : 0 < s) :
    cumulRecip (fun ρ ↦ ρ / (κ + ρ)) s = 1 - s - κ * Real.log s := by
  have hi2 : IntervalIntegrable (fun ρ : ℝ ↦ κ * ρ⁻¹) volume s 1 := (continuousOn_const.mul
    (continuousOn_id.inv₀ fun ρ (hρ : ρ ∈ uIcc s 1) ↦
      ((lt_min hs zero_lt_one).trans_le hρ.1).ne')).intervalIntegrable
  rw [cumulRecip_apply, intervalIntegral.integral_congr (g := fun ρ ↦ 1 + κ * ρ⁻¹) fun ρ hρ ↦ by
      dsimp only; rw [inv_div, add_div, div_self ((lt_min hs zero_lt_one).trans_le hρ.1).ne']
      ring, intervalIntegral.integral_add continuousOn_const.intervalIntegrable hi2,
    intervalIntegral.integral_const, smul_eq_mul, mul_one, intervalIntegral.integral_const_mul,
    integral_inv_of_pos hs zero_lt_one, Real.log_div one_ne_zero hs.ne', Real.log_one]; ring

/-- Monod parameter regime `(2.14)` implies `ParameterRegime`. -/
theorem parameterRegime_monod {κ lam γ : ℝ} (hκ₀ : 0 < κ) (hκ₁ : κ ≤ 1)
    (hlam₀ : 0 < lam) (hlam₁ : lam < (fun s ↦ s / (κ + s)) 1) (hγ₀ : 0 < γ) (hγ₁ : γ < 1)
    (hcond : γ + lam + κ * lam * (1 - Real.log (κ * lam)) ≤ 1) :
    ParameterRegime (fun s ↦ s / (κ + s)) lam γ := by
  have hf := monod_sourceAssump hκ₀ hκ₁ hlam₀ hlam₁
  have h1ml : 0 < 1 - lam := sub_pos.mpr hf.lam_lt_one
  let s₀ := κ * lam / (1 - lam); have hs₀_pos : 0 < s₀ := div_pos (mul_pos hκ₀ hlam₀) h1ml
  have hs₀_lt : s₀ < 1 :=
    (div_lt_one h1ml).mpr (by linarith [(lt_div_iff₀ (by linarith : 0 < κ + 1)).mp hlam₁])
  have hfs₀ : s₀ / (κ + s₀) = lam := by
    dsimp [s₀]; field_simp [h1ml.ne', (by positivity : κ + κ * lam / (1 - lam) ≠ 0)]; ring
  refine parameterRegime_iff.mpr ⟨hlam₀, hf.lam_lt_one, hγ₀, hγ₁, ?_⟩
  rw [(hf.sM_unique ⟨hs₀_pos.le, hs₀_lt.le⟩ hfs₀).symm, gFunc_apply, cumulRecip_monod hs₀_pos,
    Real.log_div (mul_pos hκ₀ hlam₀).ne' h1ml.ne']
  nlinarith [div_mul_cancel₀ (κ * lam) h1ml.ne',
    mul_neg_of_pos_of_neg (mul_pos hκ₀ hlam₀) (Real.log_neg h1ml (by linarith)), hcond]

/-- Base value $\Phi(0) = 0$. -/
theorem phiFunc_zero (D : ℝ → ℝ) : phiFunc D 0 = 0 := by
  rw [phiFunc_apply, intervalIntegral.integral_same]

/-- Derivative $\Phi'(m) = m D(m)$ within $[0, 1)$. -/
theorem DiffusionAssump.hasDerivWithinAt_phiFunc {D : ℝ → ℝ} {a b : ℝ}
    (hD : DiffusionAssump D a b) {m : ℝ} (hm : m ∈ Ico 0 1) :
    HasDerivWithinAt (phiFunc D) (m * D m) (Ico 0 1) m :=
  phiFunc_def D ▸ hasDerivWithinAt_integral_right_Ico hm (continuousOn_id.mul hD.continuousOn)

lemma DiffusionAssump.hasDerivAt_phiFunc {D : ℝ → ℝ} {a b : ℝ}
    (hD : DiffusionAssump D a b) {m : ℝ} (hm : m ∈ Ioo 0 1) :
    HasDerivAt (phiFunc D) (m * D m) m :=
  (hD.hasDerivWithinAt_phiFunc (Ioo_subset_Ico_self hm)).hasDerivAt
    (mem_of_superset (Ioo_mem_nhds hm.1 hm.2) Ioo_subset_Ico_self)

lemma DiffusionAssump.continuousOn_phiFunc {D : ℝ → ℝ} {a b : ℝ}
    (hD : DiffusionAssump D a b) : ContinuousOn (phiFunc D) (Ico 0 1) := fun _ hm ↦
  (hD.hasDerivWithinAt_phiFunc hm).continuousWithinAt

/-- Strict monotonicity of $\Phi$ on $[0, 1)$. -/
theorem DiffusionAssump.strictMonoOn_phiFunc {D : ℝ → ℝ} {a b : ℝ}
    (hD : DiffusionAssump D a b) : StrictMonoOn (phiFunc D) (Ico 0 1) :=
  strictMonoOn_of_deriv_pos (convex_Ico 0 1) hD.continuousOn_phiFunc fun m hm ↦ by
    rw [interior_Ico] at hm; rw [(hD.hasDerivAt_phiFunc hm).deriv]
    exact mul_pos hm.1 (hD.pos m hm)

/-- Strict convexity of $\Phi$ on $[0, 1)$. -/
theorem DiffusionAssump.strictConvexOn_phiFunc {D : ℝ → ℝ} {a b : ℝ}
    (hD : DiffusionAssump D a b) : StrictConvexOn ℝ (Ico 0 1) (phiFunc D) := by
  refine StrictMonoOn.strictConvexOn_of_deriv (convex_Ico 0 1) hD.continuousOn_phiFunc ?_
  rw [interior_Ico]; intro m₁ hm₁ m₂ hm₂ h₁₂
  rw [(hD.hasDerivAt_phiFunc hm₁).deriv, (hD.hasDerivAt_phiFunc hm₂).deriv]
  exact (mul_lt_mul_of_pos_right h₁₂ (hD.pos m₁ hm₁)).trans_le (mul_le_mul_of_nonneg_left
    (hD.monotoneOn (Ioo_subset_Ico_self hm₁) (Ioo_subset_Ico_self hm₂) h₁₂.le) hm₂.1.le)

/-- Asymptotic blow-up $\lim_{m \nearrow 1} \Phi(m) = +\infty$. -/
theorem DiffusionAssump.tendsto_phiFunc_one {D : ℝ → ℝ} {a b : ℝ}
    (hD : DiffusionAssump D a b) : Tendsto (phiFunc D) (𝓝[<] 1) atTop := by
  obtain ⟨L₁, hL₁_pos, hL₁⟩ := hD.tendsto_one_mul
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.mem_nhdsWithin_iff.mp
    (hL₁.eventually (Ici_mem_nhds (half_lt_self hL₁_pos)))
  let m₁ := max (1 / 2) (1 - δ / 2); let c := (1 / 2) * (L₁ / 2)
  have hm₁ : m₁ ∈ Ioo (0 : ℝ) 1 :=
    ⟨lt_max_of_lt_left (by norm_num), max_lt (by norm_num) (by linarith)⟩
  have hb1 : 0 < b - 1 := sub_pos.mpr hD.one_lt_b
  have hRHS : Tendsto (fun m : ℝ ↦
      phiFunc D m₁ + c * (b - 1)⁻¹ * ((1 - m) ^ (1 - b) - (1 - m₁) ^ (1 - b)))
      (𝓝[<] 1) atTop := by
    simpa only [sub_eq_add_neg] using tendsto_atTop_add_const_left (𝓝[<] 1) (phiFunc D m₁)
      ((tendsto_atTop_add_const_right (𝓝[<] 1) (-(1 - m₁) ^ (1 - b))
        (((tendsto_one_sub_rpow_nhdsLT hb1).inv_tendsto_nhdsGT_zero).congr'
          (eventually_nhdsWithin_of_forall fun m hm ↦ by
            change ((1 - m) ^ (b - 1))⁻¹ = (1 - m) ^ (1 - b)
            rw [← Real.rpow_neg (sub_pos.mpr hm).le, neg_sub]))).const_mul_atTop
        (mul_pos (mul_pos (by norm_num) (half_pos hL₁_pos)) (inv_pos.mpr hb1)))
  refine tendsto_atTop_mono' _ ?_ hRHS
  filter_upwards [inter_mem_nhdsWithin (Iio 1) (Ici_mem_nhds hm₁.2)] with m hm
  have hint {x y} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y < 1) : IntervalIntegrable (fun ρ ↦ ρ * D ρ)
      volume x y := ((uIcc_of_le hxy).symm ▸ continuousOn_id.mul (hD.continuousOn.mono
    fun ρ (hρ : ρ ∈ Icc x y) ↦ ⟨hx.trans hρ.1, hρ.2.trans_lt hy⟩)).intervalIntegrable
  have hmono : (∫ ρ in m₁..m, c * (1 - ρ) ^ (-b)) ≤ ∫ ρ in m₁..m, ρ * D ρ :=
    intervalIntegral.integral_mono_on hm.2 (((uIcc_of_le hm.2).symm ▸ (ContinuousOn.rpow_const
      (continuousOn_const.sub continuousOn_id) fun ρ (hρ : ρ ∈ Icc m₁ m) ↦
        Or.inl (sub_pos.mpr (hρ.2.trans_lt hm.1)).ne')).intervalIntegrable.const_mul c)
      (hint hm₁.1.le hm.2 hm.1) fun ρ hρ ↦ by
        have h1ρ : 0 < 1 - ρ := sub_pos.mpr (hρ.2.trans_lt hm.1)
        have hD_low : (L₁ / 2) * (1 - ρ) ^ (-b) ≤ D ρ := by
          rw [Real.rpow_neg h1ρ.le, ← div_eq_mul_inv, div_le_iff₀ (Real.rpow_pos_of_pos h1ρ b),
            mul_comm]
          exact hball ⟨Metric.mem_ball.mpr <| by
            rw [Real.dist_eq, abs_sub_comm, abs_of_pos h1ρ]
            linarith [hρ.1, le_max_right (1 / 2 : ℝ) (1 - δ / 2), hδ_pos], hρ.2.trans_lt hm.1⟩
        exact ((mul_le_mul_of_nonneg_left hD_low (by norm_num)).trans (mul_le_mul_of_nonneg_right
          ((le_max_left (1 / 2 : ℝ) (1 - δ / 2)).trans hρ.1) (hD.nonneg ρ
            ⟨hm₁.1.le.trans hρ.1, hρ.2.trans_lt hm.1⟩))).trans_eq' (by dsimp [c]; ring)
  have heval : ∫ ρ in m₁..m, c * (1 - ρ) ^ (-b) =
      c * (b - 1)⁻¹ * ((1 - m) ^ (1 - b) - (1 - m₁) ^ (1 - b)) := by
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_sub_left
      (fun x ↦ x ^ (-b)) 1, integral_rpow (Or.inr ⟨by linarith [hD.one_lt_b], fun h ↦
        (sub_pos.mpr hm.1).not_ge (uIcc_of_le (sub_le_sub_left hm.2 1) ▸ h).1⟩),
      show -b + 1 = 1 - b by ring]
    field_simp [hb1.ne', (by linarith [hD.one_lt_b] : 1 - b ≠ 0)]; ring
  rw [phiFunc_apply D m, ← intervalIntegral.integral_add_adjacent_intervals
    (hint le_rfl hm₁.1.le hm₁.2) (hint hm₁.1.le hm.2 hm.1), ← phiFunc_apply]; linarith

private lemma phiInv_spec {D : ℝ → ℝ} {a b : ℝ} (hD : DiffusionAssump D a b)
    {y : ℝ} (hy : 0 ≤ y) : phiInv D y ∈ Ico 0 1 ∧ phiFunc D (phiInv D y) = y := by
  obtain ⟨m₁, hm₁_gt, hm₁_pos, hm₁_lt⟩ := ((hD.tendsto_phiFunc_one.eventually
    (Ioi_mem_atTop y)).and (Ioo_mem_nhdsLT zero_lt_one)).exists
  obtain ⟨m₀, hm₀, hm₀_eq⟩ := intermediate_value_Icc hm₁_pos.le
    (hD.continuousOn_phiFunc.mono (Icc_subset_Ico_right hm₁_lt))
    (by rw [phiFunc_zero]; exact ⟨hy, hm₁_gt.le⟩)
  have hm₀_ico : m₀ ∈ Ico (0 : ℝ) 1 := ⟨hm₀.1, hm₀.2.trans_lt hm₁_lt⟩
  rw [phiInv_def]; dsimp only
  rw [sSup_sub_le_eq hD.strictMonoOn_phiFunc hm₀_ico hm₀_eq
    (fun _ hm ↦ ⟨hm.1, hm.2.trans_lt hm₀_ico.2⟩) (fun _ hm ↦ hm.1) hm₀_ico.1]
  exact ⟨hm₀_ico, hm₀_eq⟩

/-- Range membership $\Phi^{-1}(y) \in [0, 1)$ for $y \ge 0$. -/
theorem DiffusionAssump.phiInv_mem_Ico {D : ℝ → ℝ} {a b : ℝ} (hD : DiffusionAssump D a b)
    {y : ℝ} (hy : 0 ≤ y) : phiInv D y ∈ Ico 0 1 := (phiInv_spec hD hy).1

/-- Left/right inverse identity $\Phi(\Phi^{-1}(y)) = y$ for $y \ge 0$. -/
theorem DiffusionAssump.phiFunc_phiInv {D : ℝ → ℝ} {a b : ℝ} (hD : DiffusionAssump D a b)
    {y : ℝ} (hy : 0 ≤ y) : phiFunc D (phiInv D y) = y := (phiInv_spec hD hy).2

/-- Inverse identity $\Phi^{-1}(\Phi(m)) = m$ for $m \in [0, 1)$. -/
theorem DiffusionAssump.phiInv_phiFunc {D : ℝ → ℝ} {a b : ℝ} (hD : DiffusionAssump D a b)
    {m : ℝ} (hm : m ∈ Ico 0 1) : phiInv D (phiFunc D m) = m :=
  have hy : 0 ≤ phiFunc D m :=
    phiFunc_zero D ▸ hD.strictMonoOn_phiFunc.monotoneOn ⟨le_rfl, zero_lt_one⟩ hm hm.1
  hD.strictMonoOn_phiFunc.injOn (hD.phiInv_mem_Ico hy) hm (hD.phiFunc_phiInv hy)

/-- Interior range membership $\Phi^{-1}(y) \in (0, 1)$ for $y > 0$. -/
theorem DiffusionAssump.phiInv_mem_Ioo {D : ℝ → ℝ} {a b : ℝ} (hD : DiffusionAssump D a b)
    {y : ℝ} (hy : 0 < y) : phiInv D y ∈ Ioo 0 1 :=
  have hm := hD.phiInv_mem_Ico hy.le
  ⟨lt_of_le_of_ne hm.1 fun h0 ↦
    by linarith [h0.symm ▸ hD.phiFunc_phiInv hy.le, phiFunc_zero D], hm.2⟩

/-- Base value $\Phi^{-1}(0) = 0$. -/
theorem DiffusionAssump.phiInv_zero {D : ℝ → ℝ} {a b : ℝ} (hD : DiffusionAssump D a b) :
    phiInv D 0 = 0 := by simpa only [phiFunc_zero] using hD.phiInv_phiFunc ⟨le_rfl, zero_lt_one⟩

/-- Strict monotonicity of $\Phi^{-1}$ on $[0, \infty)$. -/
theorem DiffusionAssump.strictMonoOn_phiInv {D : ℝ → ℝ} {a b : ℝ}
    (hD : DiffusionAssump D a b) : StrictMonoOn (phiInv D) (Ici 0) := fun _ hy₁ _ hy₂ h₁₂ ↦
  lt_of_not_ge fun hle ↦ h₁₂.not_ge <| hD.phiFunc_phiInv hy₂ ▸ hD.phiFunc_phiInv hy₁ ▸
    hD.strictMonoOn_phiFunc.monotoneOn (hD.phiInv_mem_Ico hy₂) (hD.phiInv_mem_Ico hy₁) hle

/-- Continuity of $\Phi^{-1}$ on $[0, \infty)$. -/
theorem DiffusionAssump.continuousOn_phiInv {D : ℝ → ℝ} {a b : ℝ}
    (hD : DiffusionAssump D a b) : ContinuousOn (phiInv D) (Ici 0) :=
  ODE.strictMono_inv_continuousOn hD.strictMonoOn_phiFunc (fun _ hy ↦ hD.phiInv_mem_Ico hy)
    (fun _ hy ↦ hD.phiFunc_phiInv hy) (convex_Ico 0 1)

lemma DiffusionAssump.continuousAt_phiInv {D : ℝ → ℝ} {a b : ℝ}
    (hD : DiffusionAssump D a b) {y : ℝ} (hy : 0 < y) : ContinuousAt (phiInv D) y :=
  hD.continuousOn_phiInv.continuousAt (Ici_mem_nhds hy)

/-- Derivative $(\Phi^{-1})'(y) = (\Phi^{-1}(y) \, D(\Phi^{-1}(y)))^{-1}$ for $y > 0$. -/
theorem DiffusionAssump.hasDerivAt_phiInv {D : ℝ → ℝ} {a b : ℝ}
    (hD : DiffusionAssump D a b) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (phiInv D) ((phiInv D y * D (phiInv D y))⁻¹) y :=
  have hm := hD.phiInv_mem_Ioo hy
  HasDerivAt.of_local_left_inverse (hD.continuousAt_phiInv hy) (hD.hasDerivAt_phiFunc hm)
    (mul_pos hm.1 (hD.pos _ hm)).ne'
    (by filter_upwards [Ioi_mem_nhds hy] with z hz using hD.phiFunc_phiInv hz.le)

/-- Mean-value / concavity bound on increments of $\Phi^{-1}$ for $0 < y_1 \le y_2$. -/
theorem DiffusionAssump.phiInv_sub_le {D : ℝ → ℝ} {a b : ℝ}
    (hD : DiffusionAssump D a b) {y₁ y₂ : ℝ} (hy₁ : 0 < y₁) (hy₁₂ : y₁ ≤ y₂) :
    phiInv D y₂ - phiInv D y₁ ≤ (phiInv D y₁ * D (phiInv D y₁))⁻¹ * (y₂ - y₁) := by
  rcases eq_or_lt_of_le hy₁₂ with rfl | hlt; · simp
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (phiInv D)
    (fun y ↦ (phiInv D y * D (phiInv D y))⁻¹) hlt (hD.continuousOn_phiInv.mono
      fun _ hy ↦ hy₁.le.trans hy.1) (fun _ hy ↦ hD.hasDerivAt_phiInv (hy₁.trans hy.1))
  have hm₁ := hD.phiInv_mem_Ioo hy₁; have hmc := hD.phiInv_mem_Ioo (hy₁.trans hc.1)
  have hm_le := (hD.strictMonoOn_phiInv hy₁.le (hy₁.trans hc.1).le hc.1).le
  rw [← div_mul_cancel₀ (phiInv D y₂ - phiInv D y₁) (sub_pos.mpr hlt).ne', ← hslope]
  exact mul_le_mul_of_nonneg_right (inv_anti₀ (mul_pos hm₁.1 (hD.pos _ hm₁)) (mul_le_mul hm_le
    (hD.monotoneOn (Ioo_subset_Ico_self hm₁) (Ioo_subset_Ico_self hmc) hm_le)
    (hD.pos _ hm₁).le hmc.1.le)) (sub_nonneg.mpr hy₁₂)

/-- Base value $\Psi_D(0) = 0$. -/
theorem kirchhoff_zero (D : ℝ → ℝ) : kirchhoff D 0 = 0 := by
  rw [kirchhoff_apply, intervalIntegral.integral_same]

/-- Derivative $\Psi_D'(m) = D(m)$ within $[0, 1)$. -/
theorem DiffusionAssump.hasDerivWithinAt_kirchhoff {D : ℝ → ℝ} {a b : ℝ}
    (hD : DiffusionAssump D a b) {m : ℝ} (hm : m ∈ Ico 0 1) :
    HasDerivWithinAt (kirchhoff D) (D m) (Ico 0 1) m :=
  kirchhoff_def D ▸ hasDerivWithinAt_integral_right_Ico hm hD.continuousOn

lemma DiffusionAssump.hasDerivAt_kirchhoff {D : ℝ → ℝ} {a b : ℝ}
    (hD : DiffusionAssump D a b) {m : ℝ} (hm : m ∈ Ioo 0 1) :
    HasDerivAt (kirchhoff D) (D m) m :=
  (hD.hasDerivWithinAt_kirchhoff (Ioo_subset_Ico_self hm)).hasDerivAt
    (mem_of_superset (Ioo_mem_nhds hm.1 hm.2) Ioo_subset_Ico_self)

lemma DiffusionAssump.continuousOn_kirchhoff {D : ℝ → ℝ} {a b : ℝ}
    (hD : DiffusionAssump D a b) : ContinuousOn (kirchhoff D) (Ico 0 1) := fun _ hm ↦
  (hD.hasDerivWithinAt_kirchhoff hm).continuousWithinAt

/-- Strict monotonicity of the Kirchhoff transform $\Psi_D$ on $[0, 1)$. -/
theorem DiffusionAssump.strictMonoOn_kirchhoff {D : ℝ → ℝ} {a b : ℝ}
    (hD : DiffusionAssump D a b) : StrictMonoOn (kirchhoff D) (Ico 0 1) :=
  strictMonoOn_of_deriv_pos (convex_Ico 0 1) hD.continuousOn_kirchhoff fun m hm ↦ by
    rw [interior_Ico] at hm; rw [(hD.hasDerivAt_kirchhoff hm).deriv]; exact hD.pos m hm

/-- Agreement $F_{\mathrm{ext}}(s) = F(s)$ on $(-\infty, 1]$ (in particular on $(0, 1]$). -/
theorem cumulRecipExt_eq_cumulRecip (f : ℝ → ℝ) {s : ℝ} (hs : s ≤ 1) :
    cumulRecipExt f s = cumulRecip f s := by
  rw [cumulRecipExt_apply, cumulRecip_apply]
  exact intervalIntegral.integral_congr fun ρ hρ ↦ by rw [fExt_of_le_one f (uIcc_of_le hs ▸ hρ).2]

/-- Agreement $\ell_{\mathrm{ext}}(s) = \ell(s)$ on $(-\infty, 1]$ (in particular on $(0, 1]$). -/
theorem ellExt_eq_ell (f : ℝ → ℝ) (lam γ : ℝ) {s : ℝ} (hs : s ≤ 1) :
    ellExt f lam γ s = ell f lam γ s := by
  rw [ellExt_apply, ell_apply, cumulRecipExt_eq_cumulRecip f hs]

lemma SourceBaseAssump.hasDerivAt_cumulRecipExt {f : ℝ → ℝ} {κ : ℝ}
    (hf : SourceBaseAssump f κ) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (cumulRecipExt f) (-(fExt f s)⁻¹) s :=
  have hcont := hf.fExt_contDiffOn.continuousOn.inv₀ fun ρ hρ ↦ (hf.fExt_pos ρ hρ).ne'
  cumulRecipExt_def f ▸ intervalIntegral.integral_hasDerivAt_left
    ((hcont.mono fun _ (hρ : _ ∈ uIcc s 1) ↦
      (lt_min hs zero_lt_one).trans_le hρ.1).intervalIntegrable)
    (hcont.stronglyMeasurableAtFilter isOpen_Ioi s hs) (hcont.continuousAt (Ioi_mem_nhds hs))

/-- Smooth $C^1$ regularity of `cumulRecipExt f` on $(0, \infty)$. -/
theorem SourceBaseAssump.contDiffOn_cumulRecipExt {f : ℝ → ℝ} {κ : ℝ}
    (hf : SourceBaseAssump f κ) : ContDiffOn ℝ 1 (cumulRecipExt f) (Ioi 0) :=
  (contDiffOn_one_iff_derivWithin isOpen_Ioi.uniqueDiffOn).mpr
    ⟨fun _ hs ↦ (hf.hasDerivAt_cumulRecipExt hs).differentiableAt.differentiableWithinAt,
     (hf.fExt_contDiffOn.continuousOn.inv₀ fun s hs ↦ (hf.fExt_pos s hs).ne').neg.congr
       fun s hs ↦ by rw [derivWithin_of_isOpen isOpen_Ioi hs,
         (hf.hasDerivAt_cumulRecipExt hs).deriv]; rfl⟩

/-- Smooth $C^1$ regularity of `ellExt f lam γ` on $(0, \infty)$. -/
theorem SourceBaseAssump.contDiffOn_ellExt {f : ℝ → ℝ} {κ : ℝ}
    (hf : SourceBaseAssump f κ) (lam γ : ℝ) : ContDiffOn ℝ 1 (ellExt f lam γ) (Ioi 0) :=
  ellExt_def f lam γ ▸ contDiffOn_const.mul
    ((contDiffOn_const.sub contDiffOn_id).sub (contDiffOn_const.mul hf.contDiffOn_cumulRecipExt))

/-- Smooth $C^1$ regularity of `geField` on $(-\infty, 1) \times (0, \infty)$. -/
theorem contDiffOn_geField {D f : ℝ → ℝ} {a b κ : ℝ}
    (hD : DiffusionAssump D a b) (hf : SourceBaseAssump f κ) (lam γ v : ℝ) :
    ContDiffOn ℝ 1 (geField D f lam γ v) (Iio 1 ×ˢ Ioi 0) :=
  geField_def D f lam γ v ▸ (contDiffOn_const.mul (((hf.contDiffOn_ellExt lam γ).comp
    contDiff_snd.contDiffOn fun _ ↦ And.right).sub contDiff_fst.contDiffOn)).prodMk
    (((contDiffOn_const.mul (hf.fExt_contDiffOn.comp contDiff_snd.contDiffOn
      fun _ ↦ And.right)).mul contDiff_fst.contDiffOn).mul
      (hD.dExt_contDiffOn.comp contDiff_fst.contDiffOn fun _ ↦ And.left))

/-- Local Lipschitz regularity of `geField` on the open convex domain
$(-\infty, 1) \times (0, \infty)$. -/
theorem locallyLipschitzOn_geField {D f : ℝ → ℝ} {a b κ : ℝ}
    (hD : DiffusionAssump D a b) (hf : SourceBaseAssump f κ) (lam γ v : ℝ) :
    LocallyLipschitzOn (Iio 1 ×ˢ Ioi 0) (geField D f lam γ v) :=
  (contDiffOn_geField hD hf lam γ v).locallyLipschitzOn ((convex_Iio 1).prod (convex_Ioi 0))

end NullclineAndPotentials

/-! ## 4. Section 2.1 Travelling-Wave Ansatz Reduction -/

section Reduction

private lemma deriv_kirchhoff_zero_of_right {D : ℝ → ℝ} {M : ℝ → ℝ}
    (hψ_c1 : ContDiff ℝ 1 (fun ζ ↦ kirchhoff D (M ζ))) (h_right : ∀ ξ ≥ 0, M ξ = 0) :
    deriv (fun ζ ↦ kirchhoff D (M ζ)) 0 = 0 := by
  refine tendsto_nhds_unique ((hψ_c1.continuous_deriv le_rfl).continuousAt.tendsto.mono_left
    (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)) (tendsto_const_nhds.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with ξ (hξ : 0 < ξ)
  exact ((hasDerivAt_const ξ (0 : ℝ)).congr_of_eventuallyEq (Eventually.mono (Ioi_mem_nhds hξ)
    fun ζ hζ ↦ by rw [h_right ζ hζ.le, kirchhoff_zero])).deriv.symm

/-- Boundary flux condition: any `IsReducedTW` automatically satisfies the flux boundary
condition $D(M) M'(\xi) \to 0$ as $\xi \nearrow 0$. -/
theorem IsReducedTW.tendsto_kirchhoffDeriv_nhdsLT_zero {D f : ℝ → ℝ} {lam γ v sInf : ℝ}
    {M S : ℝ → ℝ} (hRed : IsReducedTW D f lam γ v sInf M S) :
    Tendsto (fun ξ ↦ deriv (fun ζ ↦ kirchhoff D (M ζ)) ξ) (𝓝[<] 0) (𝓝 0) := by
  rw [isReducedTW_def] at hRed; obtain ⟨_, _, _, hψ_c1, _, _, _, _, _, h_right⟩ := hRed
  have h0 := deriv_kirchhoff_zero_of_right hψ_c1 fun ξ hξ ↦ (h_right ξ hξ).1
  exact (h0 ▸ (hψ_c1.continuous_deriv le_rfl).continuousAt.tendsto).mono_left nhdsWithin_le_nhds

/-- Boundary flux condition: any `IsReducedTW` with $S(-\infty) = s_{-\infty}$ automatically
satisfies the flux boundary condition $D(M) M'(\xi) \to 0$ as $\xi \to -\infty$. -/
theorem IsReducedTW.tendsto_kirchhoffDeriv_atBot {D f : ℝ → ℝ} {a b κ lam γ v : ℝ}
    {M S : ℝ → ℝ} (hD : DiffusionAssump D a b) (hf : SourceAssump f κ lam)
    (hγ₀ : 0 < γ) (hRed : IsReducedTW D f lam γ v (sMinusInf f lam) M S) :
    Tendsto (fun ξ ↦ deriv (fun ζ ↦ kirchhoff D (M ζ)) ξ) atBot (𝓝 0) := by
  obtain ⟨hv, _, _, _, _, h_neg, _, hM_bot, hS_bot, _⟩ :=
    Eq.mp (isReducedTW_def D f lam γ v (sMinusInf f lam) M S) hRed
  have hF_bot := (hf.base.hasDerivAt_cumulRecip
    hf.sMinusInf_mem_Ioo_one).continuousAt.tendsto.comp hS_bot
  have h0 : (v / γ) * ((1 - sMinusInf f lam - lam * cumulRecip f (sMinusInf f lam)) - γ * 0) =
      0 := mul_eq_zero_of_right _
    (by have := hf.gFunc_sMinusInf; rw [gFunc_apply] at this; linarith)
  refine (h0 ▸ (((tendsto_const_nhds.sub hS_bot).sub (hF_bot.const_mul lam)).sub
    (hM_bot.const_mul γ)).const_mul (v / γ)).congr' ?_
  filter_upwards [eventually_lt_atBot (0 : ℝ)] with ξ hξ
  obtain ⟨hM_oo, _, hM_der⟩ := h_neg ξ hξ
  rw [show (fun ζ ↦ kirchhoff D (M ζ)) = kirchhoff D ∘ M from rfl,
    ((hD.hasDerivAt_kirchhoff hM_oo).comp ξ hM_der).deriv]
  dsimp only [Function.comp_apply]; field_simp [hv.ne', hγ₀.ne', (hD.pos (M ξ) hM_oo).ne']

private lemma flux_integral_sub_of_isPDETravellingWave {D f : ℝ → ℝ} {a b κ lam v : ℝ}
    {M S : ℝ → ℝ} (hD : DiffusionAssump D a b) (hf : SourceAssump f κ lam)
    (hMS_mem : ∀ ξ : ℝ, M ξ ∈ Ico (0 : ℝ) 1 ∧ S ξ ∈ Icc (0 : ℝ) 1)
    (hM_cont : Continuous M) (hψ_c1 : ContDiff ℝ 1 (fun ξ ↦ kirchhoff D (M ξ)))
    (hS_c1 : ContDiff ℝ 1 S)
    (hPDE : ∀ ξ < 0, -v * deriv M ξ =
      deriv (fun η ↦ deriv (fun ζ ↦ kirchhoff D (M ζ)) η) ξ + (f (S ξ) - lam) * M ξ)
    (hM_diff : ∀ ξ < 0, DifferentiableAt ℝ M ξ)
    (hq_diff : ∀ ξ < 0, DifferentiableAt ℝ (fun η ↦ deriv (fun ζ ↦ kirchhoff D (M ζ)) η) ξ)
    (hM_pos : ∀ ξ < 0, 0 < M ξ) {A B : ℝ} (hAB : A ≤ B) (hB : B < 0) :
    let q : ℝ → ℝ := deriv (fun ζ ↦ kirchhoff D (M ζ))
    IntervalIntegrable (deriv q) volume A B ∧ ∫ t in A..B, deriv q t = q B - q A := by
  intro q; have hq_cont := hψ_c1.continuous_deriv le_rfl
  have hM_oo : ∀ ξ < 0, M ξ ∈ Ioo 0 1 := fun ξ hξ ↦ ⟨hM_pos ξ hξ, (hMS_mem ξ).1.2⟩
  have hD_pos : ∀ ξ < 0, 0 < D (M ξ) := fun ξ hξ ↦ hD.pos (M ξ) (hM_oo ξ hξ)
  have hM'_eq : ∀ ξ < 0, deriv M ξ = q ξ / D (M ξ) := fun ξ hξ ↦ by
    rw [show q ξ = D (M ξ) * deriv M ξ from ((hD.hasDerivAt_kirchhoff (hM_oo ξ hξ)).comp ξ
      (hM_diff ξ hξ).hasDerivAt).deriv, mul_div_cancel_left₀ _ (hD_pos ξ hξ).ne']
  let h : ℝ → ℝ := fun ξ ↦ -v * (q ξ / D (M ξ)) - (f (S ξ) - lam) * M ξ
  have h_cont : ContinuousOn h (Iio 0) :=
    (continuousOn_const.mul (hq_cont.continuousOn.div
      (hD.continuousOn.comp hM_cont.continuousOn fun ξ _ ↦ (hMS_mem ξ).1)
      fun ξ hξ ↦ (hD_pos ξ hξ).ne')).sub
      (((hf.base.continuousOn.comp hS_c1.continuous.continuousOn
        fun ξ _ ↦ (hMS_mem ξ).2).sub continuousOn_const).mul hM_cont.continuousOn)
  have hAB_sub : uIcc A B ⊆ Iio 0 := uIcc_of_le hAB ▸ fun _ hξ ↦ hξ.2.trans_lt hB
  have hq_int : IntervalIntegrable (deriv q) volume A B :=
    (h_cont.mono hAB_sub).intervalIntegrable.congr fun ξ hξ ↦ by
      have hξ0 : ξ < 0 := hAB_sub (uIoc_subset_uIcc hξ)
      dsimp only [h]; rw [← hM'_eq ξ hξ0]; linarith [hPDE ξ hξ0]
  exact ⟨hq_int, intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hAB hq_cont.continuousOn
    (fun t ht ↦ (hq_diff t (lt_trans ht.2 hB)).hasDerivAt) hq_int⟩

/-- Travelling-wave ansatz reduction: any PDE--ODE travelling wave
`(M, S)` with `M > 0` on `(-∞, 0)` yields the accumulated biomass `ω(ξ) = ∫ t in Iic ξ, M t`
satisfying `ω'(ξ) = M(ξ)` and the Rankine--Hugoniot relation
`ω(+∞) = v / (λ γ) * (1 - s_{-∞})`, the left limit `S(-∞) = s_{-∞}`, and the reduced
autonomous ODE system `IsReducedTW D f lam γ v (sMinusInf f lam) M S`. -/
theorem isReducedTW_of_isPDETravellingWave {D f : ℝ → ℝ} {a b κ lam γ v : ℝ}
    {M S : ℝ → ℝ} (hD : DiffusionAssump D a b) (hf : SourceAssump f κ lam)
    (hγ₀ : 0 < γ) (hTW : IsPDETravellingWave D f lam γ v M S)
    (hM_pos : ∀ ξ < 0, 0 < M ξ) :
    let ω : ℝ → ℝ := fun ξ ↦ ∫ t in Iic ξ, M t
    (∀ ξ : ℝ, HasDerivAt ω (M ξ) ξ) ∧
      Tendsto ω atTop (𝓝 (v / (lam * γ) * (1 - sMinusInf f lam))) ∧
      Tendsto S atBot (𝓝 (sMinusInf f lam)) ∧
      IsReducedTW D f lam γ v (sMinusInf f lam) M S := by
  obtain ⟨hv, hMS_mem, hM_cont, hψ_c1, hS_c1, hPDE, hM_diff, hq_diff, hS_ode, hM_bot, hq_bot,
    h_right, hM_int⟩ := Eq.mp (isPDETravellingWave_def D f lam γ v M S) hTW
  intro ω; let q : ℝ → ℝ := deriv (fun ζ ↦ kirchhoff D (M ζ))
  have hq_cont := hψ_c1.continuous_deriv le_rfl
  have hM_oo : ∀ ξ < 0, M ξ ∈ Ioo 0 1 := fun ξ hξ ↦ ⟨hM_pos ξ hξ, (hMS_mem ξ).1.2⟩
  have hS_diff := hS_c1.differentiable_one
  have hS'_eq : ∀ ξ : ℝ, deriv S ξ = (γ / v) * f (S ξ) * M ξ := fun ξ ↦ by
    have := hS_ode ξ; field_simp [hv.ne'] at this ⊢; linarith
  have hM_int_all : ∀ ξ : ℝ, IntegrableOn M (Iic ξ) := fun ξ ↦ (hM_int.union
    hM_cont.continuousOn.integrableOn_Icc).mono_set fun t ht ↦
      (le_or_gt t 0).elim Or.inl fun ht0 ↦ Or.inr ⟨ht0.le, ht⟩
  have hω_eq : ∀ ξ : ℝ, ω ξ = ω 0 + ∫ t in (0 : ℝ)..ξ, M t := fun ξ ↦ (le_or_gt 0 ξ).elim
    (fun _ ↦ by linarith [intervalIntegral.integral_Iic_sub_Iic (hM_int_all 0) (hM_int_all ξ)])
    fun _ ↦ by linarith [intervalIntegral.integral_Iic_sub_Iic (hM_int_all ξ) (hM_int_all 0),
      intervalIntegral.integral_symm (f := M) (μ := volume) 0 ξ]
  have hω_deriv : ∀ ξ : ℝ, HasDerivAt ω (M ξ) ξ := fun ξ ↦ (funext hω_eq).symm ▸ by
    simpa using (intervalIntegral.integral_hasDerivAt_right (hM_cont.intervalIntegrable 0 ξ)
      (hM_cont.stronglyMeasurableAtFilter volume (𝓝 ξ)) hM_cont.continuousAt).const_add (ω 0)
  have hω_bot : Tendsto ω atBot (𝓝 0) := tendsto_integral_Iic_zero tendsto_id
  have hq_zero : q 0 = 0 := deriv_kirchhoff_zero_of_right hψ_c1 fun ξ hξ ↦ (h_right ξ hξ).1
  let sInfLim := ⨅ ξ : ℝ, S ξ
  have hS_bdd : BddBelow (range S) := ⟨0, by rintro _ ⟨ξ, rfl⟩; exact (hMS_mem ξ).2.1⟩
  have hS_bot : Tendsto S atBot (𝓝 sInfLim) := tendsto_atBot_ciInf (monotone_of_deriv_nonneg
    hS_diff fun ξ ↦ hS'_eq ξ ▸ mul_nonneg (mul_nonneg (div_nonneg hγ₀.le hv.le)
      (hf.base.mem_Icc (S ξ) (hMS_mem ξ).2).1) (hMS_mem ξ).1.1) hS_bdd
  have hS_ge_inf : ∀ ξ : ℝ, sInfLim ≤ S ξ := fun ξ ↦ ciInf_le hS_bdd ξ
  let G : ℝ → ℝ := fun t ↦ -v * M t - (v / γ) * S t + lam * ω t
  have hG_cont : Continuous G := ((continuous_const.mul hM_cont).sub (continuous_const.mul
    hS_c1.continuous)).add (continuous_const.mul (continuous_iff_continuousAt.mpr
      fun t ↦ (hω_deriv t).continuousAt))
  have hq_ident : ∀ ξ < 0, q ξ = G ξ + (v / γ) * sInfLim := fun ξ hξ ↦ by
    have hform : ∀ A ≤ ξ, q ξ - q A = G ξ - G A := fun A hA ↦ by
      obtain ⟨hq_int, hevq⟩ := flux_integral_sub_of_isPDETravellingWave hD hf hMS_mem
        hM_cont hψ_c1 hS_c1 hPDE hM_diff hq_diff hM_pos hA hξ
      exact hevq.symm.trans (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hA
        hG_cont.continuousOn (fun t ht ↦ ((((hM_diff t (lt_trans ht.2 hξ)).hasDerivAt.const_mul
          (-v)).sub ((hS_diff t).hasDerivAt.const_mul (v / γ))).add ((hω_deriv t).const_mul
            lam)).congr_deriv (by rw [hPDE t (ht.2.trans hξ), hS'_eq t]
                                  field_simp [hv.ne', hγ₀.ne']; ring))
        hq_int)
    exact tendsto_nhds_unique
      (by simpa only [sub_zero] using (tendsto_const_nhds (x := q ξ)).sub hq_bot)
      ((by simpa [G] using tendsto_const_nhds.sub (((hM_bot.const_mul (-v)).sub
        (hS_bot.const_mul (v / γ))).add (hω_bot.const_mul lam)) :
          Tendsto (fun A ↦ G ξ - G A) atBot (𝓝 (G ξ + (v / γ) * sInfLim))).congr'
        ((eventually_le_atBot ξ).mono fun A hA ↦ (hform A hA).symm))
  have hω0_eq : ω 0 = v / (lam * γ) * (1 - sInfLim) := by
    have hq0 := tendsto_nhds_unique
      ((show Tendsto q (𝓝[<] 0) (𝓝 (q 0)) from (hq_cont.continuousAt (x := 0)).tendsto.mono_left
        nhdsWithin_le_nhds).mono_right (le_of_eq (congrArg 𝓝 hq_zero)))
      ((((hG_cont.continuousAt (x := 0)).tendsto.add tendsto_const_nhds).mono_left
        (nhdsWithin_le_nhds (s := Iio (0 : ℝ)))).congr'
        (eventually_nhdsWithin_of_forall fun ξ hξ ↦ (hq_ident ξ hξ).symm))
    simp only [G, (h_right 0 le_rfl).1, (h_right 0 le_rfl).2] at hq0
    field_simp [hf.lam_pos.ne', hγ₀.ne'] at hq0 ⊢; linarith
  have hS_pos : ∀ ξ : ℝ, 0 < S ξ := fun ξ ↦ (le_or_gt 0 ξ).elim
    (fun hξ ↦ (h_right ξ hξ).2 ▸ zero_lt_one) fun hξ ↦ by
      by_contra hle; have hS_zero : S ξ = 0 := le_antisymm (not_lt.mp hle) (hMS_mem ξ).2.1
      obtain ⟨L_f, hLf⟩ := hf.base.contDiffOn.exists_lipschitzOnWith one_ne_zero
        (convex_Icc 0 1) isCompact_Icc
      let C := (γ / v) * L_f; let g : ℝ → ℝ := fun t ↦ S t * Real.exp (-C * t)
      have hg_d : ∀ t, HasDerivAt g ((deriv S t - C * S t) * Real.exp (-C * t)) t := fun t ↦
        ((hS_diff t).hasDerivAt.mul (hasDerivAt_const_mul (-C)).exp).congr_deriv (by ring)
      have h0_le := (antitoneOn_of_deriv_nonpos (convex_Icc ξ 0)
        (fun t _ ↦ (hg_d t).continuousAt.continuousWithinAt)
        (fun t _ ↦ (hg_d t).differentiableAt.differentiableWithinAt) fun t _ ↦ by
          rw [(hg_d t).deriv]; refine mul_nonpos_of_nonpos_of_nonneg ?_ (Real.exp_pos _).le
          have hdist := hLf.dist_le_mul (S t) (hMS_mem t).2 0 ⟨le_rfl, zero_le_one⟩
          simp only [hf.base.map_zero, Real.dist_eq, sub_zero, abs_of_nonneg
            (hf.base.mem_Icc (S t) (hMS_mem t).2).1, abs_of_nonneg (hMS_mem t).2.1] at hdist
          rw [hS'_eq t]; dsimp [C]; nlinarith [mul_nonneg (div_nonneg hγ₀.le hv.le)
            (hf.base.mem_Icc (S t) (hMS_mem t).2).1, (hMS_mem t).1.2, div_nonneg hγ₀.le hv.le])
        ⟨le_rfl, hξ.le⟩ ⟨hξ.le, le_rfl⟩ hξ.le
      simp [g, (h_right 0 le_rfl).2, hS_zero] at h0_le; norm_num at h0_le
  have hS_strictMono : StrictMonoOn S (Iic 0) := strictMonoOn_of_deriv_pos (convex_Iic 0)
    hS_c1.continuous.continuousOn fun t ht ↦ hS'_eq t ▸ mul_pos (mul_pos (div_pos hγ₀ hv)
      (hf.base.pos (S t) ⟨hS_pos t, (hMS_mem t).2.2⟩)) (hM_pos t (by rwa [interior_Iic] at ht))
  have hS_lt_one : ∀ ξ < 0, S ξ < 1 := fun ξ hξ ↦ by
    simpa [(h_right 0 le_rfl).2] using hS_strictMono hξ.le le_rfl hξ
  have hF_S : ∀ ξ ≤ 0, cumulRecip f (S ξ) = (γ / v) * (ω 0 - ω ξ) := fun ξ hξ ↦ by
    have hev := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hξ
      (hf.base.continuousOn_cumulRecip.comp hS_c1.continuous.continuousOn
        fun t _ ↦ ⟨hS_pos t, (hMS_mem t).2.2⟩) (fun t ht ↦ ((hf.base.hasDerivAt_cumulRecip
          ⟨hS_pos t, hS_lt_one t ht.2⟩).comp t (hS_diff t).hasDerivAt).congr_deriv (by
            rw [hS'_eq t]; field_simp [(hf.base.pos (S t) ⟨hS_pos t, (hMS_mem t).2.2⟩).ne',
              hv.ne'])) ((hM_cont.intervalIntegrable ξ 0).const_mul (-(γ / v)))
    dsimp only [Function.comp_apply] at hev; rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hω_deriv t)
      (hM_cont.intervalIntegrable ξ 0), (h_right 0 le_rfl).2, cumulRecip_one, zero_sub] at hev
    linarith
  have hω_F : ∀ ξ ≤ 0, ω ξ = (v / γ) * ((1 - sInfLim) / lam - cumulRecip f (S ξ)) :=
    fun ξ hξ ↦ by have := hF_S ξ hξ; rw [hω0_eq] at this; field_simp [hv.ne', hγ₀.ne',
      hf.lam_pos.ne'] at this ⊢; linarith
  have hF_lim2 : Tendsto (fun ξ ↦ cumulRecip f (S ξ)) atBot (𝓝 ((1 - sInfLim) / lam)) :=
    ((show (γ / v) * (ω 0 - 0) = (1 - sInfLim) / lam by
      rw [hω0_eq]; field_simp [hv.ne', hγ₀.ne', hf.lam_pos.ne']; ring) ▸
      ((tendsto_const_nhds.sub hω_bot).const_mul (γ / v))).congr'
      ((eventually_le_atBot (0 : ℝ)).mono fun ξ hξ ↦ (hF_S ξ hξ).symm)
  have hsInf_pos : 0 < sInfLim := lt_of_le_of_ne (le_ciInf fun ξ ↦ (hMS_mem ξ).2.1) fun h0 ↦
    not_tendsto_atTop_of_tendsto_nhds hF_lim2 (hf.base.tendsto_cumulRecip_zero.comp
      (tendsto_nhdsWithin_iff.mpr ⟨h0 ▸ hS_bot, Eventually.of_forall hS_pos⟩))
  have hsInf_lt : sInfLim < 1 := (hS_ge_inf (-1)).trans_lt (hS_lt_one (-1) (by norm_num))
  have hsInf_eq : sInfLim = sMinusInf f lam := hf.sMinusInf_unique ⟨hsInf_pos, hsInf_lt⟩ (by
    rw [gFunc_apply, tendsto_nhds_unique ((hf.base.hasDerivAt_cumulRecip
      ⟨hsInf_pos, hsInf_lt⟩).continuousAt.tendsto.comp hS_bot) hF_lim2]
    field_simp [hf.lam_pos.ne']; ring)
  have hS_bot' : Tendsto S atBot (𝓝 (sMinusInf f lam)) := hsInf_eq ▸ hS_bot
  refine ⟨hω_deriv, (hsInf_eq ▸ hω0_eq) ▸ tendsto_const_nhds.congr'
      ((eventually_ge_atTop (0 : ℝ)).mono fun ξ hξ ↦ by
        rw [hω_eq ξ, intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun t ht ↦
          (h_right t (uIcc_of_le hξ ▸ ht).1).1, intervalIntegral.integral_zero, add_zero]),
    hS_bot', Eq.mpr (isReducedTW_def D f lam γ v (sMinusInf f lam) M S)
    ⟨hv, fun ξ ↦ ⟨(hMS_mem ξ).1, ⟨hsInf_eq ▸ hS_ge_inf ξ, (hMS_mem ξ).2.2⟩⟩, hM_cont, hψ_c1,
    hS_c1, fun ξ hξ ↦ ?_, hS_ode, hM_bot, hS_bot', h_right⟩⟩
  refine ⟨hM_oo ξ hξ, ⟨hsInf_eq ▸ (hS_ge_inf (ξ - 1)).trans_lt
    (hS_strictMono (show ξ - 1 ≤ 0 by linarith) hξ.le (by linarith)), hS_lt_one ξ hξ⟩, ?_⟩
  have hq_ξ := hq_ident ξ hξ; dsimp only [G] at hq_ξ
  rw [hω_F ξ hξ.le, hsInf_eq, show q ξ = D (M ξ) * deriv M ξ from
    ((hD.hasDerivAt_kirchhoff (hM_oo ξ hξ)).comp ξ (hM_diff ξ hξ).hasDerivAt).deriv] at hq_ξ
  exact (show deriv M ξ = (v / (γ * D (M ξ))) * ((1 - S ξ - lam * cumulRecip f (S ξ)) - γ * M ξ)
    by field_simp [hv.ne', hγ₀.ne', (hD.pos (M ξ) (hM_oo ξ hξ)).ne', hf.lam_pos.ne'] at hq_ξ ⊢
       linarith) ▸ (hM_diff ξ hξ).hasDerivAt

/-- Inverse reconstruction: any reduced travelling-wave solution `(M, S)` of `(2.11)`--`(2.12)`
with $S(-\infty) = s_{-\infty}$ solves the original PDE--ODE travelling-wave system on
$(-\infty, 0)$ together with the flux boundary condition and $L^1((-\infty, 0])$ integrability
of $M$. -/
theorem isPDETravellingWave_of_isReducedTW {D f : ℝ → ℝ} {a b κ lam γ v : ℝ}
    {M S : ℝ → ℝ} (hD : DiffusionAssump D a b) (hf : SourceAssump f κ lam)
    (hγ₀ : 0 < γ) (hRed : IsReducedTW D f lam γ v (sMinusInf f lam) M S) :
    IsPDETravellingWave D f lam γ v M S := by
  obtain ⟨hv, hMS_mem, hM_cont, hψ_c1, hS_c1, h_neg, hS_ode, hM_bot, hS_bot, h_right⟩ :=
    Eq.mp (isReducedTW_def D f lam γ v (sMinusInf f lam) M S) hRed
  let s₀ := sMinusInf f lam
  have hs₀ : s₀ ∈ Ioo 0 1 := hf.sMinusInf_mem_Ioo_one
  have hS_diff := hS_c1.differentiable_one
  let q : ℝ → ℝ := deriv (fun ζ ↦ kirchhoff D (M ζ))
  let r : ℝ → ℝ := fun η ↦ (v / γ) * (1 - S η - lam * cumulRecip f (S η)) - v * M η
  have hq_eq_r : ∀ η < 0, q η = r η := fun η hη ↦ by
    obtain ⟨hM_oo, _, hM_der⟩ := h_neg η hη
    rw [show q η = deriv (kirchhoff D ∘ M) η from rfl,
      ((hD.hasDerivAt_kirchhoff hM_oo).comp η hM_der).deriv]
    dsimp only [Function.comp_apply, r]
    field_simp [hv.ne', hγ₀.ne', (hD.pos (M η) hM_oo).ne']
  have h_pde_diff : ∀ ξ < 0,
      HasDerivAt q (-(f (S ξ) - lam) * M ξ - v * deriv M ξ) ξ ∧
        DifferentiableAt ℝ M ξ := fun ξ hξ ↦ by
    obtain ⟨_, hS_oo, hM_der⟩ := h_neg ξ hξ
    have hS_oo01 : S ξ ∈ Ioo 0 1 := ⟨hs₀.1.trans hS_oo.1, hS_oo.2⟩
    have hfS_pos : 0 < f (S ξ) := hf.base.pos (S ξ) (Ioo_subset_Ioc_self hS_oo01)
    have hF_der : HasDerivAt (fun η ↦ cumulRecip f (S η)) (-(f (S ξ))⁻¹ * deriv S ξ) ξ :=
      (hf.base.hasDerivAt_cumulRecip hS_oo01).comp ξ (hS_diff ξ).hasDerivAt
    have hr_der : HasDerivAt r
        ((v / γ) * (0 - deriv S ξ - lam * (-(f (S ξ))⁻¹ * deriv S ξ)) - v * deriv M ξ) ξ :=
      ((((hasDerivAt_const ξ (1 : ℝ)).sub (hS_diff ξ).hasDerivAt).sub
        (hF_der.const_mul lam)).const_mul (v / γ)).sub
        (hM_der.differentiableAt.hasDerivAt.const_mul v)
    have hder_eq :
        (v / γ) * (0 - deriv S ξ - lam * (-(f (S ξ))⁻¹ * deriv S ξ)) - v * deriv M ξ =
          -(f (S ξ) - lam) * M ξ - v * deriv M ξ := by
      have hS' : deriv S ξ = (γ / v) * f (S ξ) * M ξ := by
        have := hS_ode ξ; field_simp [hv.ne'] at this ⊢; linarith
      rw [hS']; field_simp [hv.ne', hγ₀.ne', hfS_pos.ne']; ring
    exact ⟨(hr_der.congr_deriv hder_eq).congr_of_eventuallyEq
      (eventually_of_mem (Iio_mem_nhds hξ) fun η hη ↦ hq_eq_r η hη), hM_der.differentiableAt⟩
  have hf₀_pos : 0 < f s₀ := hf.base.pos s₀ (Ioo_subset_Ioc_self hs₀)
  have hM_int : IntegrableOn M (Iic 0) := by
    let C : ℝ := v / (γ * f s₀)
    have hC_pos : 0 < C := div_pos hv (mul_pos hγ₀ hf₀_pos)
    refine integrableOn_Iic_of_intervalIntegral_norm_bounded C 0
      (fun A ↦ hM_cont.integrableOn_Icc.mono_set Ioc_subset_Icc_self) tendsto_id
      ((eventually_le_atBot (0 : ℝ)).mono fun A hA ↦ ?_)
    have hmono : (∫ ξ in A..0, ‖M ξ‖) ≤ ∫ ξ in A..0, C * deriv S ξ :=
      intervalIntegral.integral_mono_on hA (hM_cont.norm.intervalIntegrable A 0)
        ((hS_c1.continuous_deriv le_rfl).intervalIntegrable A 0 |>.const_mul C) fun ξ _ ↦ by
          have hf_le : f s₀ ≤ f (S ξ) := hf.base.monotoneOn (Ioo_subset_Icc_self hs₀)
            ⟨hs₀.1.le.trans (hMS_mem ξ).2.1, (hMS_mem ξ).2.2⟩ (hMS_mem ξ).2.1
          have h_bd : γ * f s₀ * M ξ ≤ v * deriv S ξ := hS_ode ξ ▸ mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hf_le hγ₀.le) (hMS_mem ξ).1.1
          rw [Real.norm_of_nonneg (hMS_mem ξ).1.1, show C * deriv S ξ =
            (γ * f s₀)⁻¹ * (v * deriv S ξ) by dsimp [C]; ring]
          calc M ξ = (γ * f s₀)⁻¹ * (γ * f s₀ * M ξ) := by field_simp [hγ₀.ne', hf₀_pos.ne']
            _ ≤ (γ * f s₀)⁻¹ * (v * deriv S ξ) :=
              mul_le_mul_of_nonneg_left h_bd (inv_pos.mpr (mul_pos hγ₀ hf₀_pos)).le
    have hS_int : ∫ ξ in A..0, C * deriv S ξ = C * (1 - S A) := by
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t _ ↦ (hS_diff t).hasDerivAt) ((hS_c1.continuous_deriv le_rfl).intervalIntegrable A 0),
        (h_right 0 le_rfl).2]
    exact hmono.trans (hS_int ▸ mul_le_of_le_one_right hC_pos.le
      (by linarith [hs₀.1.le.trans (hMS_mem A).2.1]))
  refine Eq.mpr (isPDETravellingWave_def D f lam γ v M S)
    ⟨hv, fun ξ ↦ ⟨(hMS_mem ξ).1, ⟨hs₀.1.le.trans (hMS_mem ξ).2.1, (hMS_mem ξ).2.2⟩⟩,
      hM_cont, hψ_c1, hS_c1, fun ξ hξ ↦ by linarith [(h_pde_diff ξ hξ).1.deriv],
      fun ξ hξ ↦ (h_pde_diff ξ hξ).2, fun ξ hξ ↦ (h_pde_diff ξ hξ).1.differentiableAt,
      hS_ode, hM_bot, hRed.tendsto_kirchhoffDeriv_atBot hD hf hγ₀, h_right, hM_int⟩

/-- Any `IsPDETravellingWave` satisfies the second-order PDE--ODE equation and differentiability
for all `ξ ≠ 0`, since `M = 0` and `D(M) M' = 0` identically on `(0, ∞)`. -/
theorem IsPDETravellingWave.pde_of_ne_zero {D f : ℝ → ℝ} {lam γ v : ℝ} {M S : ℝ → ℝ}
    (hTW : IsPDETravellingWave D f lam γ v M S) {ξ : ℝ} (hξ : ξ ≠ 0) :
    DifferentiableAt ℝ M ξ ∧
      DifferentiableAt ℝ (fun η ↦ deriv (fun ζ ↦ kirchhoff D (M ζ)) η) ξ ∧
      -v * deriv M ξ =
        deriv (fun η ↦ deriv (fun ζ ↦ kirchhoff D (M ζ)) η) ξ + (f (S ξ) - lam) * M ξ := by
  obtain ⟨_, _, _, _, _, hPDE, hM_diff, hq_diff, _, _, _, h_right, _⟩ :=
    Eq.mp (isPDETravellingWave_def D f lam γ v M S) hTW
  rcases lt_or_gt_of_ne hξ with hξ_neg | hξ_pos
  · exact ⟨hM_diff ξ hξ_neg, hq_diff ξ hξ_neg, hPDE ξ hξ_neg⟩
  · have hM_der0 : HasDerivAt M 0 ξ := (hasDerivAt_const ξ (0 : ℝ)).congr_of_eventuallyEq
      (eventually_of_mem (Ioi_mem_nhds hξ_pos) fun η hη ↦ (h_right η hη.le).1)
    have hq_ev : (fun η ↦ deriv (fun ζ ↦ kirchhoff D (M ζ)) η) =ᶠ[𝓝 ξ] fun _ ↦ (0 : ℝ) :=
      eventually_of_mem (Ioi_mem_nhds hξ_pos) fun η hη ↦
        ((hasDerivAt_const η (0 : ℝ)).congr_of_eventuallyEq
          (eventually_of_mem (Ioi_mem_nhds hη) fun ζ hζ ↦ by
            rw [(h_right ζ hζ.le).1, kirchhoff_zero])).deriv
    have hq_der0 : HasDerivAt (fun η ↦ deriv (fun ζ ↦ kirchhoff D (M ζ)) η) 0 ξ :=
      (hasDerivAt_const ξ (0 : ℝ)).congr_of_eventuallyEq hq_ev
    refine ⟨hM_der0.differentiableAt, hq_der0.differentiableAt, ?_⟩
    rw [hM_der0.deriv, hq_der0.deriv, (h_right ξ hξ_pos.le).1]; ring

end Reduction

end Papers.arxiv_2202_07748
