module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean-Pierre Eckmann, Farbod Hassani, Hatem
   Zaag, "Instabilities Appearing in Cosmological Effective Field theories: When and How?",
   arXiv:2205.01055, https://arxiv.org/abs/2205.01055 (DOI:
   https://doi.org/10.1088/1361-6544/ace769). Original paper copyright (c) 2022-2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_01055.CurvatureElliptic
public import Papers.arxiv_2205_01055.CurvatureScaling

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Analysis.ODE.SecondOrder

/-!
# Curvature Ordinary Differential Equation: Uniqueness and Maximal Smooth Trajectories

Maximal smooth trajectories, uniqueness, and quadratic wave realizations for the critical-point
curvature equation
$$\ddot{b}(t) = 2 \alpha b(t)^2$$
associated with the $\beta = 0$ cosmological wave equation
$\partial_t^2 u = \alpha (\partial_x u)^2$ (`main.tex`, Section 2
and Appendix A), building on the elliptic integral and scaling modules
`Papers.arxiv_2205_01055.CurvatureElliptic` and `Papers.arxiv_2205_01055.CurvatureScaling`.

## Main declarations

- `Papers.arxiv_2205_01055.curvature_ode_unique_on_Ico`: uniqueness on $[0, T)$ via
  `TauCeti.max_norm_le_exp_of_second_order`.
- `Papers.arxiv_2205_01055.exists_smooth_curvature_pos_vel`: smooth blowing-up trajectory when
  $g_2 > 0$.
- `Papers.arxiv_2205_01055.exists_smooth_curvature_zero_vel`: smooth turning-point trajectory when
  $g_2 = 0$ and $f_2 \ne 0$.
- `Papers.arxiv_2205_01055.exists_smooth_curvature_neg_vel_ne_zero`: smooth
  decreasing-then-increasing blowing-up trajectory when $g_2 < 0$ and $c \ne 0$.
- `Papers.arxiv_2205_01055.smooth_curvature_neg_vel_energy_zero`: explicit global decaying
  trajectory when $g_2 < 0$ and $c = 0$.
- `Papers.arxiv_2205_01055.isCosmologicalWaveSolBefore_quadratic_profile`,
  `Papers.arxiv_2205_01055.isGlobalCosmologicalWaveSol_quadratic_profile`: quadratic space-time
  PDE realizations of curvature trajectories.

## Source correspondence

`main.tex` (`arXiv:2205.01055`):
- `\label{eq:bddalpha}`,
  `\label{eq:dotbminusalpha}` (lines 652–717): `curvature_ode_unique_on_Ico`,
  `exists_smooth_curvature_pos_vel`, `exists_smooth_curvature_zero_vel`,
  `exists_smooth_curvature_neg_vel_ne_zero`, `smooth_curvature_neg_vel_energy_zero`,
  `isCosmologicalWaveSolBefore_quadratic_profile`, `isGlobalCosmologicalWaveSol_quadratic_profile`.

## Formalization notes

See `Papers/arxiv_2205_01055/Defs.lean` (`\label{prop:peteralpha}` and Appendix A): in the
zero-energy case $c = 0$ with $g_2 < 0$, the turning-time integral $t_-$ diverges
(`not_intervalIntegrable_vTypeTurningTime_of_energy_eq_zero`) while the curvature trajectory
decays globally to $0$ without blowing up (`smooth_curvature_neg_vel_energy_zero`).
-/

public section

noncomputable section

namespace Papers.arxiv_2205_01055

open Filter Function MeasureTheory Set
open scoped ContDiff Topology

/-! ### 1. Uniqueness, Maximal Smooth Trajectories, and Quadratic PDE Realizations -/

section Trajectories

/-- **Uniqueness for $\ddot{b} = 2 \alpha b^2$ on $[0, T)$.** Any two trajectories on $[0, T)$
sharing the same initial position and initial velocity and satisfying the second-order differential
relation with `HasDerivWithinAt` on $[0, T)$ coincide throughout $[0, T)$. -/
theorem curvature_ode_unique_on_Ico {α T : ℝ} {b₁ b₁' b₂ b₂' : ℝ → ℝ}
    (hb₁ : ∀ t ∈ Ico 0 T, HasDerivWithinAt b₁ (b₁' t) (Ico 0 T) t)
    (hb₁' : ∀ t ∈ Ico 0 T, HasDerivWithinAt b₁' (2 * α * (b₁ t) ^ 2) (Ico 0 T) t)
    (hb₂ : ∀ t ∈ Ico 0 T, HasDerivWithinAt b₂ (b₂' t) (Ico 0 T) t)
    (hb₂' : ∀ t ∈ Ico 0 T, HasDerivWithinAt b₂' (2 * α * (b₂ t) ^ 2) (Ico 0 T) t)
    (h0 : b₁ 0 = b₂ 0) (hv0 : b₁' 0 = b₂' 0) :
    EqOn b₁ b₂ (Ico 0 T) := by
  intro t ht
  have hsub_t : Icc 0 t ⊆ Ico 0 T := fun s hs ↦ ⟨hs.1, hs.2.trans_lt ht.2⟩
  have hb₁_cont : ContinuousOn b₁ (Icc 0 t) :=
    ContinuousOn.mono (fun s hs ↦ (hb₁ s hs).continuousWithinAt) hsub_t
  have hb₂_cont : ContinuousOn b₂ (Icc 0 t) :=
    ContinuousOn.mono (fun s hs ↦ (hb₂ s hs).continuousWithinAt) hsub_t
  obtain ⟨s₀, _, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 ht.1)
    ((continuousOn_const.mul (hb₁_cont.add hb₂_cont)).abs)
  let C : ℝ := |2 * α * (b₁ s₀ + b₂ s₀)|
  have hy : ∀ s ∈ Icc 0 t, HasDerivWithinAt (fun r ↦ b₁ r - b₂ r) (b₁' s - b₂' s) (Icc 0 t) s :=
    fun s hs ↦ ((hb₁ s ⟨hs.1, hs.2.trans_lt ht.2⟩).sub
      (hb₂ s ⟨hs.1, hs.2.trans_lt ht.2⟩)).mono fun _ hr ↦ ⟨hr.1, hr.2.trans_lt ht.2⟩
  have hv : ∀ s ∈ Icc 0 t, HasDerivWithinAt (fun r ↦ b₁' r - b₂' r)
      (2 * α * (b₁ s) ^ 2 - 2 * α * (b₂ s) ^ 2) (Icc 0 t) s :=
    fun s hs ↦ ((hb₁' s ⟨hs.1, hs.2.trans_lt ht.2⟩).sub
      (hb₂' s ⟨hs.1, hs.2.trans_lt ht.2⟩)).mono fun _ hr ↦ ⟨hr.1, hr.2.trans_lt ht.2⟩
  have hbound : ∀ s ∈ Icc 0 t,
      ‖2 * α * (b₁ s) ^ 2 - 2 * α * (b₂ s) ^ 2‖ ≤ C * ‖b₁ s - b₂ s‖ := by
    intro s hs
    rw [show 2 * α * (b₁ s) ^ 2 - 2 * α * (b₂ s) ^ 2 =
      (2 * α * (b₁ s + b₂ s)) * (b₁ s - b₂ s) by ring,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right (hmax hs) (abs_nonneg _)
  have hexp := TauCeti.max_norm_le_exp_of_second_order hy hv hbound ⟨ht.1, le_rfl⟩
  simp only [h0, hv0, sub_self, norm_zero, max_self, zero_mul] at hexp
  exact sub_eq_zero.1 (norm_le_zero_iff.1 ((le_max_left _ _).trans hexp))

private lemma contDiffOn_infty_of_deriv_comp {U V : Set ℝ} (hU : IsOpen U) {Z G : ℝ → ℝ}
    (hZ_cont : ContinuousOn Z U) (hmaps : MapsTo Z U V) (hG : ContDiffOn ℝ ∞ G V)
    (hZ_deriv : ∀ s ∈ U, HasDerivAt Z (G (Z s)) s) : ContDiffOn ℝ ∞ Z U := by
  refine contDiffOn_infty.2 fun n ↦ ?_
  induction n with
  | zero => exact contDiffOn_zero.2 hZ_cont
  | succ n ih =>
    refine (contDiffOn_succ_iff_deriv_of_isOpen (n := (n : ℕ∞)) hU).2
      ⟨fun s hs ↦ (hZ_deriv s hs).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    exact ((hG.of_le (by simp)).comp ih hmaps).congr fun s hs ↦ (hZ_deriv s hs).deriv

private lemma exists_smooth_curvature_zero_vel_aux {α f₂ : ℝ} (hα : 0 < α) (hf₂ : f₂ ≠ 0) :
    let t₁ := vTypeBlowupTime α f₂ 0
    ∃ B : ℝ → ℝ,
      ContDiffOn ℝ ∞ B (Ioo (-t₁) t₁) ∧ B 0 = f₂ ∧ HasDerivAt B 0 0 ∧
      (∀ t ∈ Ioo (-t₁) t₁, deriv (deriv B) t = 2 * α * (B t) ^ 2) ∧
      StrictAntiOn B (Ioc (-t₁) 0) ∧ StrictMonoOn B (Ico 0 t₁) ∧
      Tendsto B (𝓝[<] t₁) atTop ∧
      (∀ z : ℝ, desingPrim α f₂ z ∈ Ioo (-t₁) t₁ ∧ B (desingPrim α f₂ z) = f₂ + z ^ 2 ∧
        deriv B (desingPrim α f₂ z) = 2 * z / desingWeight α f₂ z) := by
  intro t₁
  have ht₁_eq : t₁ = ∫ u in Ioi (0 : ℝ), desingWeight α f₂ u :=
    vTypeBlowupTime_zero_vel_eq_integral_desingWeight hα hf₂
  have ht₁_pos : 0 < t₁ := vTypeBlowupTime_pos hα (Or.inr hf₂)
  have hS_mono : StrictMono (desingPrim α f₂) := strictMono_desingPrim hα hf₂
  have hS_cont : Continuous (desingPrim α f₂) := (contDiff_desingPrim hα hf₂).continuous
  have hS_top : Tendsto (desingPrim α f₂) atTop (𝓝 t₁) := by
    rw [ht₁_eq]; exact tendsto_desingPrim_atTop hα hf₂
  have hS_bot : Tendsto (desingPrim α f₂) atBot (𝓝 (-t₁)) :=
    ((hS_top.comp tendsto_neg_atBot_atTop).neg).congr fun z ↦ by simp [desingPrim_neg]
  have hS_lt_top : ∀ z : ℝ, desingPrim α f₂ z < t₁ := fun z ↦
    (hS_mono (lt_add_one z)).trans_le
      (ge_of_tendsto hS_top (eventually_ge_atTop (z + 1) |>.mono fun _ hu ↦ hS_mono.monotone hu))
  have hS_mem : ∀ z : ℝ, desingPrim α f₂ z ∈ Ioo (-t₁) t₁ := fun z ↦
    ⟨by have h := hS_lt_top (-z); rw [desingPrim_neg] at h; linarith, hS_lt_top z⟩
  have hrange : range (desingPrim α f₂) = Ioo (-t₁) t₁ := by
    ext s; refine ⟨by rintro ⟨z, rfl⟩; exact hS_mem z, fun hs ↦ ?_⟩
    obtain ⟨M₁, hM₁⟩ := eventually_atBot.1 ((tendsto_order.1 hS_bot).2 s hs.1)
    obtain ⟨M₂, hM₂⟩ := eventually_atTop.1 ((tendsto_order.1 hS_top).1 s hs.2)
    let a := min M₁ 0
    let b := max M₂ 1
    have hab : a ≤ b := (min_le_right M₁ 0).trans (zero_le_one.trans (le_max_right M₂ 1))
    obtain ⟨z, _, hz⟩ := intermediate_value_Icc hab hS_cont.continuousOn
      ⟨(hM₁ a (min_le_left _ _)).le, (hM₂ b (le_max_left _ _)).le⟩
    exact ⟨z, hz⟩
  let e : ℝ ≃o Ioo (-t₁) t₁ :=
    (StrictMono.orderIso (desingPrim α f₂) hS_mono).trans (Set.orderIsoOfEq _ _ hrange)
  let Z : ℝ → ℝ := fun s ↦ if hs : s ∈ Ioo (-t₁) t₁ then e.symm ⟨s, hs⟩ else 0
  have hZ_eq : ∀ s (hs : s ∈ Ioo (-t₁) t₁), Z s = e.symm ⟨s, hs⟩ := fun s hs ↦ dite_eq_left hs
  have hZ_left : ∀ z : ℝ, Z (desingPrim α f₂ z) = z := fun z ↦ by
    rw [hZ_eq _ (hS_mem z)]; exact e.symm_apply_apply z
  have hZ_right : ∀ s ∈ Ioo (-t₁) t₁, desingPrim α f₂ (Z s) = s := fun s hs ↦ by
    rw [hZ_eq s hs]; exact congrArg Subtype.val (e.apply_symm_apply ⟨s, hs⟩)
  have hZ_contAt : ∀ s ∈ Ioo (-t₁) t₁, ContinuousAt Z s := by
    intro s hs
    refine ContinuousWithinAt.continuousAt ?_ (isOpen_Ioo.mem_nhds hs)
    rw [continuousWithinAt_iff_continuousAt_domRestrict _ hs]
    exact e.symm.continuous.continuousAt.congr (Eventually.of_forall fun p ↦ (hZ_eq p.1 p.2).symm)
  have hZ_deriv : ∀ s ∈ Ioo (-t₁) t₁, HasDerivAt Z ((desingWeight α f₂ (Z s))⁻¹) s := fun s hs ↦
    HasDerivAt.of_local_left_inverse (hZ_contAt s hs) (hasDerivAt_desingPrim hα hf₂ (Z s))
      (desingWeight_pos hα hf₂ (Z s)).ne'
      (by filter_upwards [isOpen_Ioo.mem_nhds hs] with r hr using hZ_right r hr)
  let G : ℝ → ℝ := fun z ↦ (desingWeight α f₂ z)⁻¹
  have hG_smooth : ContDiff ℝ ∞ G :=
    (contDiff_desingWeight hα hf₂).inv fun z ↦ (desingWeight_pos hα hf₂ z).ne'
  have hZ_smooth : ContDiffOn ℝ ∞ Z (Ioo (-t₁) t₁) :=
    contDiffOn_infty_of_deriv_comp isOpen_Ioo
      (fun s hs ↦ (hZ_contAt s hs).continuousWithinAt) (mapsTo_univ _ _)
      hG_smooth.contDiffOn hZ_deriv
  let B : ℝ → ℝ := fun s ↦ f₂ + (Z s) ^ 2
  have hB_smooth : ContDiffOn ℝ ∞ B (Ioo (-t₁) t₁) := contDiffOn_const.add (hZ_smooth.pow 2)
  have hZ0 : Z 0 = 0 := by
    simpa [show desingPrim α f₂ 0 = 0 by simp [desingPrim_def]] using hZ_left 0
  have h0_mem : (0 : ℝ) ∈ Ioo (-t₁) t₁ := ⟨by linarith, ht₁_pos⟩
  have hB_deriv : ∀ s ∈ Ioo (-t₁) t₁, HasDerivAt B (2 * Z s * G (Z s)) s := fun s hs ↦ by
    convert (hasDerivAt_const s f₂).fun_add ((hZ_deriv s hs).fun_pow 2) using 1; ring
  have hB_deriv_S : ∀ z : ℝ, deriv B (desingPrim α f₂ z) = 2 * z / desingWeight α f₂ z := fun z ↦ by
    rw [(hB_deriv _ (hS_mem z)).deriv, hZ_left z]; simp [G, div_eq_mul_inv]
  have hB_ode : ∀ s ∈ Ioo (-t₁) t₁, deriv (deriv B) s = 2 * α * (B s) ^ 2 := by
    have hP_deriv : ∀ z : ℝ, HasDerivAt (fun u ↦ (α / 3) * ((f₂ + u ^ 2) ^ 2 +
        (f₂ + u ^ 2) * f₂ + f₂ ^ 2)) ((2 * α / 3) * z * (2 * (f₂ + z ^ 2) + f₂)) z := by
      intro z
      rw [show (fun u : ℝ ↦ (α / 3) * ((f₂ + u ^ 2) ^ 2 + (f₂ + u ^ 2) * f₂ + f₂ ^ 2)) =
        fun u ↦ (α / 3) * u ^ 4 + α * f₂ * u ^ 2 + α * f₂ ^ 2 by ext u; ring]
      convert (((hasDerivAt_pow 4 z).const_mul (α / 3)).fun_add
        ((hasDerivAt_pow 2 z).const_mul (α * f₂))).add_const (α * f₂ ^ 2) using 1
      norm_num; ring
    have hG_eq : ∀ z : ℝ, G z =
        Real.sqrt ((α / 3) * ((f₂ + z ^ 2) ^ 2 + (f₂ + z ^ 2) * f₂ + f₂ ^ 2)) := by
      intro z
      have hden_pos : 0 ≤ α * ((f₂ + z ^ 2) ^ 2 + (f₂ + z ^ 2) * f₂ + f₂ ^ 2) := by
        have h := (desingDen_pos hα hf₂ z).le; rwa [desingDen_def] at h
      dsimp only [G]; rw [desingWeight_def, desingDen_def]
      rw [inv_div, ← Real.sqrt_div hden_pos, div_eq_mul_inv]
      congr 1; ring
    have hH_deriv : ∀ z : ℝ, HasDerivAt (fun u ↦ (2 * u) * G u)
        (2 * G z + (2 * α / 3) * z ^ 2 * (2 * (f₂ + z ^ 2) + f₂) / G z) z := by
      intro z
      have hPpos : 0 < (α / 3) * ((f₂ + z ^ 2) ^ 2 + (f₂ + z ^ 2) * f₂ + f₂ ^ 2) := by
        have := desingDen_pos hα hf₂ z; rw [desingDen_def] at this; linarith
      have hGd : HasDerivAt G (((2 * α / 3) * z * (2 * (f₂ + z ^ 2) + f₂)) / (2 * G z)) z := by
        rw [funext hG_eq]; simpa [← hG_eq z] using (hP_deriv z).sqrt hPpos.ne'
      have hGne : G z ≠ 0 := (inv_pos.2 (desingWeight_pos hα hf₂ z)).ne'
      convert (((hasDerivAt_id' z).const_mul 2).mul hGd) using 1
      field_simp
    intro s hs
    have heq : deriv B =ᶠ[𝓝 s] fun r ↦ 2 * Z r * G (Z r) := by
      filter_upwards [isOpen_Ioo.mem_nhds hs] with r hr using (hB_deriv r hr).deriv
    rw [heq.deriv_eq]
    have hd2 : HasDerivAt (fun r ↦ 2 * Z r * G (Z r))
        ((2 * G (Z s) + (2 * α / 3) * (Z s) ^ 2 * (2 * (f₂ + (Z s) ^ 2) + f₂) / G (Z s)) *
          G (Z s)) s := (hH_deriv (Z s)).comp s (hZ_deriv s hs)
    rw [hd2.deriv]
    have hGne : G (Z s) ≠ 0 := (inv_pos.2 (desingWeight_pos hα hf₂ (Z s))).ne'
    have hGsq : (G (Z s)) ^ 2 =
        (α / 3) * ((f₂ + (Z s) ^ 2) ^ 2 + (f₂ + (Z s) ^ 2) * f₂ + f₂ ^ 2) := by
      rw [hG_eq (Z s), Real.sq_sqrt]
      have := desingDen_pos hα hf₂ (Z s); rw [desingDen_def] at this; linarith
    calc (2 * G (Z s) + 2 * α / 3 * Z s ^ 2 * (2 * (f₂ + Z s ^ 2) + f₂) / G (Z s)) * G (Z s)
        = 2 * (G (Z s)) ^ 2 + (2 * α / 3) * Z s ^ 2 * (2 * (f₂ + Z s ^ 2) + f₂) := by field_simp
      _ = 2 * α * (B s) ^ 2 := by rw [hGsq]; unfold B; ring
  have hZ_mono : StrictMonoOn Z (Ioo (-t₁) t₁) := fun s₁ hs₁ s₂ hs₂ h12 ↦ by
    rw [hZ_eq s₁ hs₁, hZ_eq s₂ hs₂]; exact e.symm.strictMono h12
  have hB_anti : StrictAntiOn B (Ioc (-t₁) 0) := by
    intro s₁ hs₁ s₂ hs₂ h12
    have hs₁' : s₁ ∈ Ioo (-t₁) t₁ := ⟨hs₁.1, hs₁.2.trans_lt ht₁_pos⟩
    have hs₂' : s₂ ∈ Ioo (-t₁) t₁ := ⟨hs₁.1.trans h12, hs₂.2.trans_lt ht₁_pos⟩
    have hz12 : Z s₁ < Z s₂ := hZ_mono hs₁' hs₂' h12
    have hz2_le : Z s₂ ≤ 0 := by
      rw [← hZ0]; rcases eq_or_lt_of_le hs₂.2 with rfl | hlt
      · exact le_rfl
      · exact (hZ_mono hs₂' h0_mem hlt).le
    unfold B; nlinarith
  have hB_mono : StrictMonoOn B (Ico 0 t₁) := by
    intro s₁ hs₁ s₂ hs₂ h12
    have hs₁' : s₁ ∈ Ioo (-t₁) t₁ := ⟨by linarith [hs₁.1], hs₁.2⟩
    have hs₂' : s₂ ∈ Ioo (-t₁) t₁ := ⟨by linarith [hs₁.1], hs₂.2⟩
    have hz12 : Z s₁ < Z s₂ := hZ_mono hs₁' hs₂' h12
    have hz1_ge : 0 ≤ Z s₁ := by
      rw [← hZ0]; rcases eq_or_lt_of_le hs₁.1 with rfl | hgt
      · exact le_rfl
      · exact (hZ_mono h0_mem hs₁' hgt).le
    unfold B; nlinarith
  have hZ_top : Tendsto Z (𝓝[<] t₁) atTop := by
    rw [tendsto_atTop]; intro M
    filter_upwards [Ioo_mem_nhdsLT (hS_mem M).2] with s hs
    rw [← hZ_left M]
    exact (hZ_mono (hS_mem M) ⟨(hS_mem M).1.trans hs.1, hs.2⟩ hs.1).le
  refine ⟨B, hB_smooth, by simp [B, hZ0], by simpa [hZ0] using hB_deriv 0 h0_mem,
    hB_ode, hB_anti, hB_mono,
    tendsto_atTop_add_const_left _ f₂ ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hZ_top),
    fun z ↦ ⟨hS_mem z, by dsimp [B]; rw [hZ_left z], hB_deriv_S z⟩⟩

/-- **Smooth turning-point trajectory (`g₂ = 0`, `f₂ ≠ 0`).** For $\alpha > 0$ and $f_2 \ne 0$,
there exists a function $B : \mathbb{R} \to \mathbb{R}$ that is $C^\infty$ on $(-t_+, t_+)$ (where
$t_+ = \mathrm{vTypeBlowupTime}\,\alpha\,f_2\,0$), satisfies $B(0) = f_2$, $B'(0) = 0$, and
$B''(t) = 2 \alpha B(t)^2$ on $(-t_+, t_+)$, strictly decreases on $(-t_+, 0]$, strictly increases
on $[0, t_+)$, and diverges to $+\infty$ as $t \to t_+^-$. -/
theorem exists_smooth_curvature_zero_vel {α f₂ : ℝ} (hα : 0 < α) (hf₂ : f₂ ≠ 0) :
    let t₁ := vTypeBlowupTime α f₂ 0
    ∃ B : ℝ → ℝ,
      ContDiffOn ℝ ∞ B (Ioo (-t₁) t₁) ∧ B 0 = f₂ ∧ HasDerivAt B 0 0 ∧
      (∀ t ∈ Ioo (-t₁) t₁, deriv (deriv B) t = 2 * α * (B t) ^ 2) ∧
      StrictAntiOn B (Ioc (-t₁) 0) ∧ StrictMonoOn B (Ico 0 t₁) ∧
      Tendsto B (𝓝[<] t₁) atTop := by
  obtain ⟨B, h1, h2, h3, h4, h5, h6, h7, _⟩ := exists_smooth_curvature_zero_vel_aux hα hf₂
  exact ⟨B, h1, h2, h3, h4, h5, h6, h7⟩

/-- **Smooth decreasing-then-increasing trajectory (`g₂ < 0`, `c ≠ 0`).** For $\alpha > 0$,
$g_2 < 0$, and $c = \mathrm{vTypeEnergy}\,\alpha\,f_2\,g_2 \ne 0$, let $b_*$ be the turning
curvature, $t_-$ the turning time, and $t_+ = \mathrm{vTypeBlowupTime}\,\alpha\,b_*\,0$. There
exists $\delta > 0$ and a function $B : \mathbb{R} \to \mathbb{R}$ that is $C^\infty$ on
$(-\delta, t_- + t_+)$, solves $B'' = 2 \alpha B^2$ with $B(0) = f_2$ and $B'(0) = g_2$, strictly
decreases on $[0, t_-]$ to $B(t_-) = b_*$ with $B'(t_-) = 0$, strictly increases on
$[t_-, t_- + t_+)$, and diverges to $+\infty$ as $t \to (t_- + t_+)^-$. -/
theorem exists_smooth_curvature_neg_vel_ne_zero {α f₂ g₂ : ℝ} (hα : 0 < α) (hg₂ : g₂ < 0)
    (hc : vTypeEnergy α f₂ g₂ ≠ 0) :
    let c := vTypeEnergy α f₂ g₂
    let bStar := vTypeTurningCurvature α c
    let tₘ := vTypeTurningTime α f₂ g₂
    let tₚ := vTypeBlowupTime α bStar 0
    ∃ δ > 0, ∃ B : ℝ → ℝ,
      ContDiffOn ℝ ∞ B (Ioo (-δ) (tₘ + tₚ)) ∧ B 0 = f₂ ∧ HasDerivAt B g₂ 0 ∧
      (∀ t ∈ Ioo (-δ) (tₘ + tₚ), deriv (deriv B) t = 2 * α * (B t) ^ 2) ∧
      StrictAntiOn B (Icc 0 tₘ) ∧ B tₘ = bStar ∧ HasDerivAt B 0 tₘ ∧
      StrictMonoOn B (Ico tₘ (tₘ + tₚ)) ∧ Tendsto B (𝓝[<] (tₘ + tₚ)) atTop := by
  intro c bStar tₘ tₚ
  have hb_ne : bStar ≠ 0 := fun h0 ↦ hc ((vTypeTurningCurvature_eq_zero_iff hα.ne').1 h0)
  have hb_lt : bStar < f₂ := vTypeTurningCurvature_lt_of_ne_zero hα hg₂.ne
  have htₘ_lt : tₘ < tₚ := vTypeTurningTime_lt_vTypeBlowupTime hα hg₂ hc
  obtain ⟨B₀, hB₀_smooth, hB₀_0, hB₀_d0, hB₀_ode, hB₀_anti, hB₀_mono, hB₀_top, hB₀_S⟩ :=
    exists_smooth_curvature_zero_vel_aux hα hb_ne
  let δ : ℝ := tₚ - tₘ
  let B : ℝ → ℝ := fun t ↦ B₀ (t - tₘ)
  have hmaps : MapsTo (fun t : ℝ ↦ t - tₘ) (Ioo (-δ) (tₘ + tₚ)) (Ioo (-tₚ) tₚ) :=
    fun t ht ↦ ⟨by dsimp [δ] at ht; linarith [ht.1], by linarith [ht.2]⟩
  let z₀ : ℝ := Real.sqrt (f₂ - bStar)
  have hz₀_pos : 0 < z₀ := Real.sqrt_pos.2 (sub_pos.2 hb_lt)
  have hneg_tₘ : -tₘ = desingPrim α bStar (-z₀) := by
    dsimp only [tₘ, bStar, c, z₀]
    rw [vTypeTurningTime_eq_desingPrim hα hg₂ hc, desingPrim_neg]
  have hB_zero : B 0 = f₂ := by
    dsimp [B]; rw [zero_sub, hneg_tₘ, (hB₀_S (-z₀)).2.1]
    dsimp [z₀]; rw [neg_sq, Real.sq_sqrt (sub_pos.2 hb_lt).le]; ring
  have hB_dzero : HasDerivAt B g₂ 0 := by
    have h0_in : ((0 : ℝ) - tₘ) ∈ Ioo (-tₚ) tₚ :=
      ⟨by linarith, by linarith [vTypeTurningTime_pos hα hg₂ hc]⟩
    have hdiff : DifferentiableAt ℝ B₀ ((0 : ℝ) - tₘ) :=
      (hB₀_smooth.differentiableOn (by simp) ((0 : ℝ) - tₘ) h0_in).differentiableAt
        (isOpen_Ioo.mem_nhds h0_in)
    have hd_shift : HasDerivAt B (deriv B₀ (-tₘ)) 0 := by
      have hd : HasDerivAt (fun t : ℝ ↦ B₀ (t - tₘ)) (deriv B₀ (0 - tₘ) * 1) 0 :=
        hdiff.hasDerivAt.comp (0 : ℝ) ((hasDerivAt_id' (0 : ℝ)).sub_const tₘ)
      simpa [B] using hd
    refine hd_shift.congr_deriv ?_
    rw [hneg_tₘ, (hB₀_S (-z₀)).2.2, desingWeight_neg]
    rw [desingWeight_def, desingDen_def]
    have hz₀_sq : z₀ ^ 2 = f₂ - bStar := Real.sq_sqrt (sub_pos.2 hb_lt).le
    rw [show bStar + z₀ ^ 2 = f₂ by linarith]
    have hcube_diff : (4 / 3) * α * (f₂ ^ 3 - bStar ^ 3) = g₂ ^ 2 := by
      rw [← radicand_eq_sub_turning_cube hα.ne' f₂]; dsimp [c]; rw [vTypeEnergy_def]; ring
    have hden_pos : 0 < α * (f₂ ^ 2 + f₂ * bStar + bStar ^ 2) :=
      mul_pos hα (cubic_factor_quad_pos hb_ne f₂)
    have hsq_rhs : (2 * z₀ / (Real.sqrt 3 /
        Real.sqrt (α * (f₂ ^ 2 + f₂ * bStar + bStar ^ 2)))) ^ 2 = g₂ ^ 2 := by
      have hsqrt3_ne : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
      rw [show 2 * z₀ / (Real.sqrt 3 / Real.sqrt (α * (f₂ ^ 2 + f₂ * bStar + bStar ^ 2))) =
        2 * z₀ * Real.sqrt (α * (f₂ ^ 2 + f₂ * bStar + bStar ^ 2)) / Real.sqrt 3 by field_simp,
        div_pow, mul_pow, mul_pow, hz₀_sq, Real.sq_sqrt hden_pos.le,
        Real.sq_sqrt (by norm_num), ← hcube_diff]
      ring
    have habs : |2 * z₀ / (Real.sqrt 3 /
        Real.sqrt (α * (f₂ ^ 2 + f₂ * bStar + bStar ^ 2)))| = |g₂| := by
      rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq_eq_abs, hsq_rhs]
    rw [abs_of_pos (by positivity), abs_of_neg hg₂] at habs
    rw [show 2 * -z₀ / (Real.sqrt 3 / Real.sqrt (α * (f₂ ^ 2 + f₂ * bStar + bStar ^ 2))) =
      -(2 * z₀ / (Real.sqrt 3 / Real.sqrt (α * (f₂ ^ 2 + f₂ * bStar + bStar ^ 2)))) by ring,
      habs, neg_neg]
  have hB_ode : ∀ t ∈ Ioo (-δ) (tₘ + tₚ), deriv (deriv B) t = 2 * α * (B t) ^ 2 := by
    intro t ht
    rw [show deriv B = fun s ↦ deriv B₀ (s - tₘ) from funext (deriv_comp_sub_const B₀ tₘ),
      deriv_comp_sub_const (deriv B₀) tₘ t, hB₀_ode (t - tₘ) (hmaps ht)]
  have hB_top : Tendsto B (𝓝[<] (tₘ + tₚ)) atTop := by
    refine hB₀_top.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
    · have hc_at : ContinuousAt (fun t : ℝ ↦ t - tₘ) (tₘ + tₚ) :=
        (continuous_id.sub continuous_const).continuousAt
      have hc_tend : Tendsto (fun t : ℝ ↦ t - tₘ) (𝓝 (tₘ + tₚ)) (𝓝 tₚ) := by
        simpa using hc_at.tendsto
      exact hc_tend.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t (ht : t < tₘ + tₚ) using mem_Iio.2 (by linarith)
  have hB₀_dtₘ : HasDerivAt B₀ 0 (tₘ - tₘ) := by rwa [sub_self]
  have hB_dtₘ : HasDerivAt B 0 tₘ := by
    have hd : HasDerivAt (fun t : ℝ ↦ B₀ (t - tₘ)) (0 * 1) tₘ :=
      HasDerivAt.comp tₘ hB₀_dtₘ ((hasDerivAt_id' tₘ).sub_const tₘ)
    simpa [B] using hd
  exact ⟨δ, sub_pos.2 htₘ_lt, B,
    hB₀_smooth.comp (contDiff_id.sub contDiff_const).contDiffOn hmaps,
    hB_zero, hB_dzero, hB_ode,
    fun s₁ hs₁ s₂ hs₂ h12 ↦ hB₀_anti ⟨by linarith [hs₁.1], by linarith [hs₁.2]⟩
      ⟨by linarith [hs₂.1], by linarith [hs₂.2]⟩ (by linarith),
    by simp [B, hB₀_0], hB_dtₘ,
    fun s₁ hs₁ s₂ hs₂ h12 ↦ hB₀_mono ⟨by linarith [hs₁.1], by linarith [hs₁.2]⟩
      ⟨by linarith [hs₂.1], by linarith [hs₂.2]⟩ (by linarith),
    hB_top⟩

/-- **Smooth strictly increasing trajectory (`g₂ > 0`).** For $\alpha > 0$ and $g_2 > 0$, let
$t_+ = \mathrm{vTypeBlowupTime}\,\alpha\,f_2\,g_2$. There exists $\delta > 0$ and a function
$B : \mathbb{R} \to \mathbb{R}$ that is $C^\infty$ on $(-\delta, t_+)$, solves
$B'' = 2 \alpha B^2$ with $B(0) = f_2$ and $B'(0) = g_2$, strictly increases on $[0, t_+)$, and
diverges to $+\infty$ as $t \to t_+^-$. -/
theorem exists_smooth_curvature_pos_vel {α f₂ g₂ : ℝ} (hα : 0 < α) (hg₂ : 0 < g₂) :
    let tₚ := vTypeBlowupTime α f₂ g₂
    ∃ δ > 0, ∃ B : ℝ → ℝ,
      ContDiffOn ℝ ∞ B (Ioo (-δ) tₚ) ∧ B 0 = f₂ ∧ HasDerivAt B g₂ 0 ∧
      (∀ t ∈ Ioo (-δ) tₚ, deriv (deriv B) t = 2 * α * (B t) ^ 2) ∧
      StrictMonoOn B (Ico 0 tₚ) ∧ Tendsto B (𝓝[<] tₚ) atTop := by
  intro tₚ
  let c := vTypeEnergy α f₂ g₂
  let bStar := vTypeTurningCurvature α c
  have hb_lt : bStar < f₂ := vTypeTurningCurvature_lt_of_ne_zero hα hg₂.ne'
  let m : ℝ := (bStar + f₂) / 2
  have hm_gt : bStar < m := by dsimp [m]; linarith
  have hm_lt : m < f₂ := by dsimp [m]; linarith
  let P : ℝ → ℝ := fun y ↦ (4 / 3) * α * (y ^ 3 - f₂ ^ 3) + g₂ ^ 2
  have hP_pos : ∀ y ∈ Ioi bStar, 0 < P y := by
    intro y (hy : bStar < y)
    have hid : P y = (4 / 3) * α * (y ^ 3 - bStar ^ 3) := by
      rw [show P y = (4 / 3) * α * y ^ 3 + 2 * c by dsimp [P, c]; rw [vTypeEnergy_def]; ring,
        radicand_eq_sub_turning_cube hα.ne' y]
    rw [hid]; nlinarith [(Odd.strictMono_pow (by decide : Odd 3)) hy]
  let w : ℝ → ℝ := fun y ↦ 1 / Real.sqrt (P y)
  have hw_pos : ∀ y ∈ Ioi bStar, 0 < w y :=
    fun y hy ↦ div_pos one_pos (Real.sqrt_pos.2 (hP_pos y hy))
  have hP_smooth : ContDiff ℝ ∞ P := by dsimp [P]; fun_prop
  have hw_cont : ContinuousOn w (Ioi bStar) :=
    (contDiffOn_const.div (hP_smooth.contDiffOn.sqrt fun y hy ↦ (hP_pos y hy).ne')
      fun y hy ↦ (Real.sqrt_pos.2 (hP_pos y hy)).ne').continuousOn
  let Ψ : ℝ → ℝ := fun y ↦ ∫ b in f₂..y, w b
  have hΨ_deriv : ∀ y ∈ Ioi m, HasDerivAt Ψ (w y) y := by
    intro y (hy : m < y)
    have hsub : uIcc f₂ y ⊆ Ioi bStar := fun z hz ↦ hm_gt.trans ((lt_min hm_lt hy).trans_le hz.1)
    exact (intervalIntegral.integral_hasStrictDerivAt_right
      ((hw_cont.mono hsub).intervalIntegrable)
      (hw_cont.stronglyMeasurableAtFilter isOpen_Ioi y (hm_gt.trans hy))
      (hw_cont.continuousAt (isOpen_Ioi.mem_nhds (hm_gt.trans hy)))).hasDerivAt
  have hΨ_mono : StrictMonoOn Ψ (Ioi m) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioi m)
      (fun y hy ↦ (hΨ_deriv y hy).continuousAt.continuousWithinAt) fun y hy ↦ ?_
    rw [interior_Ioi] at hy; rw [(hΨ_deriv y hy).deriv]; exact hw_pos y (hm_gt.trans hy)
  let δ : ℝ := ∫ b in m..f₂, w b
  have hδ : 0 < δ := intervalIntegral.integral_pos hm_lt
    (hw_cont.mono fun _ hz ↦ hm_gt.trans_le hz.1)
    (fun z hz ↦ (hw_pos z (hm_gt.trans_le hz.1.le)).le)
    ⟨f₂, right_mem_Icc.2 hm_lt.le, hw_pos f₂ hb_lt⟩
  have hΨ_top : Tendsto Ψ atTop (𝓝 tₚ) := by
    rw [show tₚ = ∫ b in Ioi f₂, w b from vTypeBlowupTime_eq_expanded α f₂ g₂]
    exact intervalIntegral_tendsto_integral_Ioi f₂
      ((integrableOn_vTypeBlowupTime hα (Or.inl hg₂.ne')).congr_fun
        (fun y _ ↦ by dsimp [w, P]; rw [vTypeEnergy_def]; congr 2; ring) measurableSet_Ioi)
      tendsto_id
  have hΨ_bot : Tendsto Ψ (𝓝[>] m) (𝓝 (-δ)) := by
    rw [show -δ = Ψ m by dsimp [Ψ, δ]; rw [intervalIntegral.integral_symm, neg_neg]]
    have heq : EqOn (fun y ↦ (∫ b in m..y, w b) + Ψ m) Ψ (Icc m f₂) := by
      intro y hy; dsimp [Ψ]
      have hi1 : IntervalIntegrable w volume m y :=
        (hw_cont.mono fun z hz ↦ hm_gt.trans_le
          (uIcc_subset_Icc (left_mem_Icc.2 hy.1) (right_mem_Icc.2 hy.1) hz).1).intervalIntegrable
      have hi2 : IntervalIntegrable w volume y f₂ :=
        (hw_cont.mono fun z hz ↦ hm_gt.trans_le
          (uIcc_subset_Icc ⟨hy.1, hy.2⟩ ⟨hm_lt.le, le_rfl⟩ hz).1).intervalIntegrable
      have hadj : (∫ b in m..y, w b) + ∫ b in y..f₂, w b = ∫ b in m..f₂, w b :=
        intervalIntegral.integral_add_adjacent_intervals hi1 hi2
      have hs1 : ∫ b in f₂..m, w b = -∫ b in m..f₂, w b := intervalIntegral.integral_symm m f₂
      have hs2 : ∫ b in f₂..y, w b = -∫ b in y..f₂, w b := intervalIntegral.integral_symm y f₂
      rw [hs1, hs2, ← hadj]
      ring
    have hprim_cont : ContinuousOn (fun y ↦ ∫ b in m..y, w b) (Icc m f₂) := by
      rw [← uIcc_of_le hm_lt.le]
      exact intervalIntegral.continuousOn_primitive_interval'
        ((hw_cont.mono fun z hz ↦ hm_gt.trans_le
          (by rw [uIcc_of_le hm_lt.le] at hz; exact hz.1)).intervalIntegrable) left_mem_uIcc
    have hpos_cont : ContinuousOn (fun y ↦ (∫ b in m..y, w b) + Ψ m) (Icc m f₂) :=
      ContinuousOn.add hprim_cont continuousOn_const
    exact ((hpos_cont.congr fun y hy ↦ (heq hy).symm) m
      (left_mem_Icc.2 hm_lt.le)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE hm_lt)
      |>.mono Ioi_subset_Ici_self
  have hΨ_mem : ∀ y ∈ Ioi m, Ψ y ∈ Ioo (-δ) tₚ := by
    intro y (hy : m < y)
    have hy2 : m < (m + y) / 2 := by linarith
    have hev1 : ∀ᶠ z in 𝓝[>] m, Ψ z ≤ Ψ ((m + y) / 2) := by
      filter_upwards [Ioo_mem_nhdsGT hy2] with z hz using (hΨ_mono hz.1 hy2 hz.2).le
    have hev2 : ∀ᶠ z in atTop, Ψ (y + 1) ≤ Ψ z := by
      filter_upwards [eventually_ge_atTop (y + 1)] with z hz using
        hΨ_mono.monotoneOn (by exact lt_trans hy (lt_add_one y))
          (by exact lt_of_lt_of_le (lt_trans hy (lt_add_one y)) hz) hz
    exact ⟨(le_of_tendsto hΨ_bot hev1).trans_lt (hΨ_mono hy2 (by exact hy) (by linarith)),
      (hΨ_mono hy (by exact lt_trans hy (lt_add_one y)) (lt_add_one y)).trans_le
        (ge_of_tendsto hΨ_top hev2)⟩
  have himg : Ψ '' Ioi m = Ioo (-δ) tₚ := by
    ext s; refine ⟨by rintro ⟨y, hy, rfl⟩; exact hΨ_mem y hy, fun hs ↦ ?_⟩
    obtain ⟨r, hr_pos, hr⟩ := Metric.eventually_nhds_iff.1
      (eventually_nhdsWithin_iff.1 ((tendsto_order.1 hΨ_bot).2 s hs.1))
    let y₁ := min f₂ (m + r / 2)
    have hy₁_m : m < y₁ := lt_min hm_lt (by linarith)
    have hy₁_lt : Ψ y₁ < s := hr (by
      rw [Real.dist_eq, abs_of_pos (sub_pos.2 hy₁_m)]
      linarith [min_le_right f₂ (m + r / 2)]) hy₁_m
    obtain ⟨M, hM⟩ := eventually_atTop.1 ((tendsto_order.1 hΨ_top).1 s hs.2)
    let y₂ := max (y₁ + 1) M
    have hy₂_gt : y₁ < y₂ := by linarith [le_max_left (y₁ + 1) M]
    obtain ⟨y, hy_mem, hy_eq⟩ := intermediate_value_Icc hy₂_gt.le
      (fun z hz ↦ (hΨ_deriv z (hy₁_m.trans_le hz.1)).continuousAt.continuousWithinAt)
      ⟨hy₁_lt.le, (hM y₂ (le_max_right _ _)).le⟩
    exact ⟨y, hy₁_m.trans_le hy_mem.1, hy_eq⟩
  let e : Ioi m ≃o Ioo (-δ) tₚ :=
    (StrictMonoOn.orderIso Ψ (Ioi m) hΨ_mono).trans (Set.orderIsoOfEq _ _ himg)
  let B : ℝ → ℝ := fun t ↦ if ht : t ∈ Ioo (-δ) tₚ then (e.symm ⟨t, ht⟩ : ℝ) else f₂
  have hB_eq : ∀ t (ht : t ∈ Ioo (-δ) tₚ), B t = (e.symm ⟨t, ht⟩ : ℝ) :=
    fun t ht ↦ dite_eq_left ht
  have hB_mem : ∀ t ∈ Ioo (-δ) tₚ, m < B t := fun t ht ↦ by
    rw [hB_eq t ht]; exact (e.symm ⟨t, ht⟩).2
  have hB_left : ∀ y (hy : y ∈ Ioi m), B (Ψ y) = y := fun y hy ↦ by
    rw [hB_eq _ (hΨ_mem y hy)]; exact congrArg Subtype.val (e.symm_apply_apply ⟨y, hy⟩)
  have hB_right : ∀ t ∈ Ioo (-δ) tₚ, Ψ (B t) = t := fun t ht ↦ by
    rw [hB_eq t ht]; exact congrArg Subtype.val (e.apply_symm_apply ⟨t, ht⟩)
  have hB_contAt : ∀ t ∈ Ioo (-δ) tₚ, ContinuousAt B t := by
    intro t ht
    refine ContinuousWithinAt.continuousAt ?_ (isOpen_Ioo.mem_nhds ht)
    rw [continuousWithinAt_iff_continuousAt_domRestrict _ ht]
    exact (continuous_subtype_val.comp e.symm.continuous).continuousAt.congr
      (Eventually.of_forall fun p ↦ (hB_eq p.1 p.2).symm)
  let G : ℝ → ℝ := fun y ↦ Real.sqrt (P y)
  have hB_deriv : ∀ t ∈ Ioo (-δ) tₚ, HasDerivAt B (G (B t)) t := fun t ht ↦ by
    simpa [w, G] using HasDerivAt.of_local_left_inverse (hB_contAt t ht)
      (hΨ_deriv (B t) (hB_mem t ht)) (hw_pos (B t) (hm_gt.trans (hB_mem t ht))).ne'
      (by filter_upwards [isOpen_Ioo.mem_nhds ht] with r hr using hB_right r hr)
  have hB_smooth : ContDiffOn ℝ ∞ B (Ioo (-δ) tₚ) :=
    contDiffOn_infty_of_deriv_comp isOpen_Ioo (fun t ht ↦ (hB_contAt t ht).continuousWithinAt)
      (fun t ht ↦ hm_gt.trans (hB_mem t ht))
      (hP_smooth.contDiffOn.sqrt fun y hy ↦ (hP_pos y hy).ne') hB_deriv
  have h0_mem : (0 : ℝ) ∈ Ioo (-δ) tₚ := ⟨by linarith, vTypeBlowupTime_pos hα (Or.inl hg₂.ne')⟩
  have hB0 : B 0 = f₂ := by simpa [show Ψ f₂ = 0 by simp [Ψ]] using hB_left f₂ hm_lt
  have hB_d0 : HasDerivAt B g₂ 0 := by
    have hd := hB_deriv 0 h0_mem
    have hGf₂ : G f₂ = g₂ := by
      dsimp [G, P]; rw [sub_self, mul_zero, zero_add, Real.sqrt_sq hg₂.le]
    rwa [hB0, hGf₂] at hd
  have hB_ode : ∀ t ∈ Ioo (-δ) tₚ, deriv (deriv B) t = 2 * α * (B t) ^ 2 := by
    intro t ht
    have heq : deriv B =ᶠ[𝓝 t] fun s ↦ G (B s) := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs using (hB_deriv s hs).deriv
    rw [heq.deriv_eq]
    have hy_mem : bStar < B t := hm_gt.trans (hB_mem t ht)
    have hP_d : HasDerivAt P (4 * α * (B t) ^ 2) (B t) := by
      dsimp [P]
      convert ((((hasDerivAt_pow 3 (B t)).sub_const (f₂ ^ 3)).const_mul ((4 / 3) * α)).add_const
        (g₂ ^ 2)) using 1; norm_num; ring
    have hd2 : HasDerivAt (fun s ↦ G (B s))
        (4 * α * (B t) ^ 2 / (2 * G (B t)) * G (B t)) t :=
      (hP_d.sqrt (hP_pos (B t) hy_mem).ne').comp t (hB_deriv t ht)
    rw [hd2.deriv]
    have hGne : G (B t) ≠ 0 := (Real.sqrt_pos.2 (hP_pos (B t) hy_mem)).ne'
    field_simp; ring
  have hB_top : Tendsto B (𝓝[<] tₚ) atTop := by
    rw [tendsto_atTop]; intro M
    let M' := max M f₂
    have hM'_m : m < M' := hm_lt.trans_le (le_max_right M f₂)
    filter_upwards [Ioo_mem_nhdsLT (hΨ_mem M' hM'_m).2] with s hs
    have hs' : s ∈ Ioo (-δ) tₚ := ⟨(hΨ_mem M' hM'_m).1.trans hs.1, hs.2⟩
    refine (le_max_left M f₂).trans ?_
    change M' ≤ B s
    rw [← hB_left M' hM'_m, hB_eq _ (hΨ_mem M' hM'_m), hB_eq s hs']
    exact Subtype.coe_le_coe.2 (e.symm.monotone hs.1.le)
  exact ⟨δ, hδ, B, hB_smooth, hB0, hB_d0, hB_ode,
    fun s₁ hs₁ s₂ hs₂ h12 ↦ by
      rw [hB_eq s₁ ⟨by linarith [hs₁.1], hs₁.2⟩, hB_eq s₂ ⟨by linarith [hs₁.1], hs₂.2⟩]
      exact Subtype.coe_lt_coe.2 (e.symm.strictMono h12),
    hB_top⟩

/-- **Global decaying curvature trajectory (`g₂ < 0`, `vTypeEnergy α f₂ g₂ = 0`).** When
$\alpha > 0$, $g_2 < 0$, and $c = 0$, the profile
$B_0(t) = \frac{3}{\alpha (t + \sqrt{3 / (\alpha f_2)})^2}$ is $C^\infty$ on $(-t_0, \infty)$,
strictly positive on $[0, \infty)$, solves $B_0'' = 2 \alpha B_0^2$ with $B_0(0) = f_2$ and
$B_0'(0) = g_2$, and decays to $0$ as $t \to +\infty$. -/
theorem smooth_curvature_neg_vel_energy_zero {α f₂ g₂ : ℝ} (hα : 0 < α) (hg₂ : g₂ < 0)
    (hc : vTypeEnergy α f₂ g₂ = 0) :
    let t₀ := Real.sqrt (3 / (α * f₂))
    let B₀ : ℝ → ℝ := fun t ↦ 3 / (α * (t + t₀) ^ 2)
    0 < f₂ ∧ 0 < t₀ ∧ ContDiffOn ℝ ∞ B₀ (Ioi (-t₀)) ∧ B₀ 0 = f₂ ∧
      (∀ t ∈ Ioi (-t₀), HasDerivAt B₀ (-6 / (α * (t + t₀) ^ 3)) t) ∧ HasDerivAt B₀ g₂ 0 ∧
      (∀ t ∈ Ioi (-t₀), HasDerivAt (fun s ↦ -6 / (α * (s + t₀) ^ 3)) (2 * α * (B₀ t) ^ 2) t) ∧
      (∀ t ≥ 0, 0 < B₀ t) ∧ Tendsto B₀ atTop (𝓝 0) := by
  intro t₀ B₀
  obtain ⟨hf₂_pos, hg₂_eq⟩ := pos_and_vel_eq_of_energy_eq_zero hα hg₂ hc
  have ht₀_pos : 0 < t₀ := by dsimp [t₀]; positivity
  have ht₀_sq : t₀ ^ 2 = 3 / (α * f₂) := Real.sq_sqrt (by positivity)
  have hden_ne : ∀ t ∈ Ioi (-t₀), α * (t + t₀) ^ 2 ≠ 0 := by
    intro t (ht : -t₀ < t)
    have hpos : 0 < t + t₀ := by linarith
    positivity
  have hB₀_smooth : ContDiffOn ℝ ∞ B₀ (Ioi (-t₀)) :=
    contDiffOn_const.div
      (contDiffOn_const.mul ((contDiffOn_id.add contDiffOn_const).pow 2)) hden_ne
  have hB₀_0 : B₀ 0 = f₂ := by
    dsimp [B₀]; rw [zero_add, ht₀_sq]; have := hα.ne'; have := hf₂_pos.ne'; field_simp
  have hB₀_d1 : ∀ t ∈ Ioi (-t₀), HasDerivAt B₀ (-6 / (α * (t + t₀) ^ 3)) t := by
    intro t (ht : -t₀ < t)
    have hpos : 0 < t + t₀ := by linarith
    have hd_den : HasDerivAt (fun s ↦ α * (s + t₀) ^ 2) (α * (2 * (t + t₀) ^ 1 * 1)) t :=
      (((hasDerivAt_id t).add_const t₀).fun_pow 2).const_mul α
    convert (hasDerivAt_const t (3 : ℝ)).fun_div hd_den (hden_ne t ht) using 1
    field_simp; ring
  have hB₀_d0 : HasDerivAt B₀ g₂ 0 := by
    refine (hB₀_d1 0 (neg_lt_zero.2 ht₀_pos)).congr_deriv ?_
    rw [zero_add, hg₂_eq]
    have hsq : (6 / (α * t₀ ^ 3)) ^ 2 = (4 / 3) * α * f₂ ^ 3 := by
      rw [show (6 / (α * t₀ ^ 3)) ^ 2 = 36 / (α ^ 2 * (t₀ ^ 2) ^ 3) by ring, ht₀_sq]
      have := hα.ne'; have := hf₂_pos.ne'; field_simp; ring
    rw [← hsq, Real.sqrt_sq (by positivity)]; ring
  have hB₀_d2 : ∀ t ∈ Ioi (-t₀),
      HasDerivAt (fun s ↦ -6 / (α * (s + t₀) ^ 3)) (2 * α * (B₀ t) ^ 2) t := by
    intro t (ht : -t₀ < t)
    have hpos : 0 < t + t₀ := by linarith
    have hd_den : HasDerivAt (fun s ↦ α * (s + t₀) ^ 3) (α * (3 * (t + t₀) ^ 2 * 1)) t :=
      (((hasDerivAt_id t).add_const t₀).fun_pow 3).const_mul α
    convert (hasDerivAt_const t (-6 : ℝ)).fun_div hd_den (by positivity) using 1
    dsimp [B₀]; field_simp; ring
  have hB₀_top : Tendsto B₀ atTop (𝓝 0) := by
    have ht1 : Tendsto (fun t : ℝ ↦ α * (t + t₀) ^ 2) atTop atTop :=
      Filter.Tendsto.const_mul_atTop hα ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp
        (tendsto_atTop_add_const_right atTop t₀ tendsto_id))
    simpa [B₀, div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp ht1).const_mul 3
  exact ⟨hf₂_pos, ht₀_pos, hB₀_smooth, hB₀_0, hB₀_d1, hB₀_d0, hB₀_d2,
    fun t ht ↦ by dsimp [B₀]; positivity, hB₀_top⟩

/-- **Quadratic space-time PDE realization on $[0, T) \times \mathbb{R}$.** Given a $C^\infty$
curvature trajectory $B$ on $(-\delta, T)$ ($\delta > 0$, $T > 0$) solving $B'' = 2 \alpha B^2$
with $B(0) = f_2$ and $B'(0) = g_2$, the quadratic profile
$u(t, x) = f_0 + g_0 t + \frac{1}{2} B(t) x^2$ is $C^\infty$ on $[0, T) \times \mathbb{R}$, solves
`IsCosmologicalWaveSolBefore α 0 T`, and has spatial curvature $\partial_x^2 u(t, 0) = B(t)$. -/
theorem isCosmologicalWaveSolBefore_quadratic_profile {α T δ f₀ g₀ f₂ g₂ : ℝ} {B : ℝ → ℝ}
    (hT : 0 < T) (hδ : 0 < δ) (hB_smooth : ContDiffOn ℝ ∞ B (Ioo (-δ) T))
    (hB0 : B 0 = f₂) (hBd0 : HasDerivAt B g₂ 0)
    (hB_ode : ∀ t ∈ Ioo (-δ) T, deriv (deriv B) t = 2 * α * (B t) ^ 2) :
    let u : ℝ → ℝ → ℝ := fun t x ↦ f₀ + g₀ * t + (1 / 2) * B t * x ^ 2
    ContDiffOn ℝ ∞ (uncurry u) (Ico 0 T ×ˢ univ) ∧
      IsCosmologicalWaveSolBefore α 0 T
        (fun x ↦ f₀ + (1 / 2) * f₂ * x ^ 2) (fun x ↦ g₀ + (1 / 2) * g₂ * x ^ 2) u ∧
      ∀ t, deriv (deriv (u t)) 0 = B t := by
  intro u
  have hsub : Ico 0 T ⊆ Ioo (-δ) T := fun t ht ↦ ⟨by linarith [ht.1], ht.2⟩
  have hB_fst : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ B p.1) (Ico 0 T ×ˢ univ) :=
    (hB_smooth.mono hsub).comp contDiffOn_fst fun p (hp : p ∈ Ico 0 T ×ˢ univ) ↦ hp.1
  have hu_smooth : ContDiffOn ℝ ∞ (uncurry u) (Ico 0 T ×ˢ univ) :=
    (contDiffOn_const.add (contDiffOn_const.mul contDiffOn_fst)).add
      ((contDiffOn_const.mul hB_fst).mul (contDiffOn_snd.pow 2))
  have hux : ∀ t x, deriv (u t) x = B t * x := fun t x ↦ by
    have hd : HasDerivAt (u t) (B t * x) x := by
      dsimp [u]
      convert (hasDerivAt_const x (f₀ + g₀ * t)).fun_add
        ((hasDerivAt_pow 2 x).const_mul ((1 / 2) * B t)) using 1; norm_num; ring
    exact hd.deriv
  have huxx : ∀ t x, deriv (deriv (u t)) x = B t := fun t x ↦ by
    rw [funext (hux t)]; simp
  refine ⟨hu_smooth, isCosmologicalWaveSolBefore_iff.2 ⟨hT, hu_smooth.of_le (by simp),
    (hu_smooth.of_le (by simp)).mono (prod_mono Ioo_subset_Ico_self Subset.rfl),
    fun x ↦ by simp [u, hB0], ?_, ?_⟩, fun t ↦ huxx t 0⟩
  · intro x
    have hd : HasDerivAt (fun t ↦ u t x) (g₀ + (1 / 2) * g₂ * x ^ 2) 0 := by
      dsimp [u]
      convert ((hasDerivAt_const (0 : ℝ) f₀).fun_add
        ((hasDerivAt_id' (0 : ℝ)).const_mul g₀)).fun_add
          ((hBd0.const_mul (1 / 2)).mul_const (x ^ 2)) using 1
      ring
    exact hd.hasDerivWithinAt
  · intro t ht x
    have hdt1 : ∀ s ∈ Ioo (-δ) T, deriv (fun r ↦ u r x) s = g₀ + (1 / 2) * deriv B s * x ^ 2 := by
      intro s hs
      have hBs : HasDerivAt B (deriv B s) s :=
        ((hB_smooth.differentiableOn (by simp) s hs).differentiableAt
          (isOpen_Ioo.mem_nhds hs)).hasDerivAt
      have hd : HasDerivAt (fun r ↦ u r x) (g₀ + (1 / 2) * deriv B s * x ^ 2) s := by
        dsimp [u]
        convert ((hasDerivAt_const s f₀).fun_add ((hasDerivAt_id' s).const_mul g₀)).fun_add
          ((hBs.const_mul (1 / 2)).mul_const (x ^ 2)) using 1
        ring
      exact hd.deriv
    have heq : (fun s ↦ deriv (fun r ↦ u r x) s) =ᶠ[𝓝 t]
        fun s ↦ g₀ + (1 / 2) * deriv B s * x ^ 2 := by
      filter_upwards [isOpen_Ioo.mem_nhds (hsub ⟨ht.1.le, ht.2⟩)] with s hs using hdt1 s hs
    rw [heq.deriv_eq]
    have hB't : HasDerivAt (deriv B) (deriv (deriv B) t) t := by
      have hB_c2 : ContDiffOn ℝ ((1 : ℕ∞) + 1) B (Ioo (-δ) T) := hB_smooth.of_le (by simp)
      have hB'_c1 : ContDiffOn ℝ 1 (deriv B) (Ioo (-δ) T) :=
        ((contDiffOn_succ_iff_deriv_of_isOpen (n := (1 : ℕ∞)) isOpen_Ioo).1 hB_c2).2.2
      exact ((hB'_c1.differentiableOn one_ne_zero t (hsub ⟨ht.1.le, ht.2⟩)).differentiableAt
        (isOpen_Ioo.mem_nhds (hsub ⟨ht.1.le, ht.2⟩))).hasDerivAt
    have hd2 : HasDerivAt (fun s ↦ g₀ + (1 / 2) * deriv B s * x ^ 2)
        ((1 / 2) * deriv (deriv B) t * x ^ 2) t := by
      convert (hasDerivAt_const t g₀).fun_add ((hB't.const_mul (1 / 2)).mul_const (x ^ 2)) using 1
      ring
    rw [hd2.deriv, hB_ode t (hsub ⟨ht.1.le, ht.2⟩), hux t x, zero_mul, add_zero]; ring

/-- **Global quadratic space-time PDE realization on $[0, \infty) \times \mathbb{R}$.** Given a
$C^\infty$ curvature trajectory $B$ on $(-\delta, \infty)$ ($\delta > 0$) solving
$B'' = 2 \alpha B^2$ with $B(0) = f_2$ and $B'(0) = g_2$, the quadratic profile
$u(t, x) = f_0 + g_0 t + \frac{1}{2} B(t) x^2$ is $C^\infty$ on $[0, \infty) \times \mathbb{R}$,
solves `IsGlobalCosmologicalWaveSol α 0`, and satisfies $\partial_x^2 u(t, 0) = B(t)$. -/
theorem isGlobalCosmologicalWaveSol_quadratic_profile {α δ f₀ g₀ f₂ g₂ : ℝ} {B : ℝ → ℝ}
    (hδ : 0 < δ) (hB_smooth : ContDiffOn ℝ ∞ B (Ioi (-δ)))
    (hB0 : B 0 = f₂) (hBd0 : HasDerivAt B g₂ 0)
    (hB_ode : ∀ t ∈ Ioi (-δ), deriv (deriv B) t = 2 * α * (B t) ^ 2) :
    let u : ℝ → ℝ → ℝ := fun t x ↦ f₀ + g₀ * t + (1 / 2) * B t * x ^ 2
    ContDiffOn ℝ ∞ (uncurry u) (Ici 0 ×ˢ univ) ∧
      IsGlobalCosmologicalWaveSol α 0
        (fun x ↦ f₀ + (1 / 2) * f₂ * x ^ 2) (fun x ↦ g₀ + (1 / 2) * g₂ * x ^ 2) u ∧
      ∀ t, deriv (deriv (u t)) 0 = B t := by
  intro u
  have hneg : -δ < 0 := neg_lt_zero.2 hδ
  have hsub : Ici (0 : ℝ) ⊆ Ioi (-δ) := fun t (ht : 0 ≤ t) ↦ hneg.trans_le ht
  have hB_fst : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ B p.1) (Ici 0 ×ˢ univ) :=
    (hB_smooth.mono hsub).comp contDiffOn_fst fun p (hp : p ∈ Ici 0 ×ˢ univ) ↦ hp.1
  have hu_smooth : ContDiffOn ℝ ∞ (uncurry u) (Ici 0 ×ˢ univ) :=
    (contDiffOn_const.add (contDiffOn_const.mul contDiffOn_fst)).add
      ((contDiffOn_const.mul hB_fst).mul (contDiffOn_snd.pow 2))
  have hloc : ∀ T > 0, IsCosmologicalWaveSolBefore α 0 T
      (fun x ↦ f₀ + (1 / 2) * f₂ * x ^ 2) (fun x ↦ g₀ + (1 / 2) * g₂ * x ^ 2) u ∧
      ∀ t, deriv (deriv (u t)) 0 = B t := by
    intro T hT
    have h := isCosmologicalWaveSolBefore_quadratic_profile (f₀ := f₀) (g₀ := g₀) hT hδ
      (hB_smooth.mono Ioo_subset_Ioi_self) hB0 hBd0 (fun t ht ↦ hB_ode t ht.1)
    exact ⟨h.2.1, h.2.2⟩
  have h1 := isCosmologicalWaveSolBefore_iff.1 (hloc 1 one_pos).1
  refine ⟨hu_smooth, isGlobalCosmologicalWaveSol_iff.2 ⟨hu_smooth.of_le (by simp),
    (hu_smooth.of_le (by simp)).mono (prod_mono Ioi_subset_Ici_self Subset.rfl),
    h1.2.2.2.1, h1.2.2.2.2.1, ?_⟩, (hloc 1 one_pos).2⟩
  intro t ht x
  exact (isCosmologicalWaveSolBefore_iff.1 (hloc (t + 1) (by linarith)).1).2.2.2.2.2
    t ⟨ht, lt_add_one t⟩ x

end Trajectories

end Papers.arxiv_2205_01055
