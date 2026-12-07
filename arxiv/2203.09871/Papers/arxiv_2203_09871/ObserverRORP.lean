module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lassi Paunonen, Jukka-Pekka Humaloja, "On
   Robust Regulation of PDEs: from Abstract Methods to PDE Controllers", arXiv:2203.09871 (v2),
   https://arxiv.org/abs/2203.09871v2, DOI: https://doi.org/10.1109/CDC51059.2022.9993119.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_09871.ObserverStability

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Robust Output Regulation (`SolvesRORP`) for the Observer-Based Controller

Harmonic steady-state regulation and unconditional proof of `SolvesRORP`
(`generalObserver_robustRegulation`, `generalObserverController_solvesRORP`, Parts (b) and (c) of
Theorem 3.2 in Paunonen and Humaloja 2022, `arXiv:2203.09871v2`).
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set
open scoped InnerProductSpace NNReal Topology

namespace Papers.arxiv_2203_09871

/-! ### 1. Lebesgue Differentiation and Complex Exponential Integral Helpers -/

private theorem iUnion_Ioc_nat :
    Ioi (0 : ℝ) = ⋃ n : ℕ, Ioc (n : ℝ) ((n : ℝ) + 1) := by
  ext t
  simp only [mem_Ioi, mem_iUnion, mem_Ioc]
  refine ⟨fun ht ↦ ?_, fun ⟨n, h1, _⟩ ↦ lt_of_le_of_lt (Nat.cast_nonneg n) h1⟩
  by_cases h_int : ((⌊t⌋₊ : ℕ) : ℝ) = t
  · have hpos : 1 ≤ ⌊t⌋₊ := by
      by_contra h0
      have hz : ⌊t⌋₊ = 0 := by omega
      rw [hz, Nat.cast_zero] at h_int
      linarith
    refine ⟨⌊t⌋₊ - 1, ?_, ?_⟩
    · have hlt : (((⌊t⌋₊ - 1 : ℕ) : ℝ)) < ((⌊t⌋₊ : ℕ) : ℝ) := by
        exact_mod_cast Nat.sub_lt hpos zero_lt_one
      rwa [h_int] at hlt
    · have hle : ((⌊t⌋₊ : ℕ) : ℝ) ≤ ((⌊t⌋₊ - 1 : ℕ) : ℝ) + 1 := by
        rw [Nat.cast_sub hpos]; ring_nf; exact le_rfl
      rwa [h_int] at hle
  · exact ⟨⌊t⌋₊, lt_of_le_of_ne (Nat.floor_le ht.le) h_int, (Nat.lt_floor_add_one t).le⟩

private theorem ae_eq_zero_Ioi_of_integral_Ioc_eq_zero {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : ℝ → E} (hf : MemL2Loc f)
    (hint0 : ∀ t : ℝ, 0 ≤ t → ∫ s in Ioc 0 t, f s = 0) :
    f =ᵐ[volume.restrict (Ioi 0)] 0 := by
  have hcover : Ioi (0 : ℝ) = ⋃ N : ℕ, Ioo (0 : ℝ) ((N : ℝ) + 1) := by
    ext t
    simp only [mem_Ioi, mem_iUnion, mem_Ioo]
    exact ⟨fun ht ↦ ⟨⌊t⌋₊, ht, Nat.lt_floor_add_one t⟩, fun ⟨_, ht, _⟩ ↦ ht⟩
  rw [EventuallyEq, hcover, ae_restrict_iUnion_iff]
  intro N
  have hT : (0 : ℝ) ≤ (N : ℝ) + 1 := by positivity
  have hiN : IntervalIntegrable f volume 0 ((N : ℝ) + 1) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mpr (hf.integrableOn hT)
  have hderiv := hiN.ae_hasDerivAt_integral
  rw [ae_restrict_iff' measurableSet_Ioo]
  filter_upwards [hderiv] with x hx hx_mem
  have hx_u : x ∈ uIcc 0 ((N : ℝ) + 1) := by
    rw [uIcc_of_le hT]; exact ⟨hx_mem.1.le, hx_mem.2.le⟩
  have h0_u : (0 : ℝ) ∈ uIcc 0 ((N : ℝ) + 1) := by
    rw [uIcc_of_le hT]; exact ⟨le_rfl, hT⟩
  have hd1 : HasDerivAt (fun y ↦ ∫ t in (0 : ℝ)..y, f t) (f x) x := hx hx_u 0 h0_u
  have hd0 : HasDerivAt (fun y ↦ ∫ t in (0 : ℝ)..y, f t) 0 x := by
    refine (hasDerivAt_const x (0 : E)).congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds hx_mem.1 hx_mem.2] with y hy
    rw [intervalIntegral.integral_of_le hy.1.le, hint0 y hy.1.le]
  exact hd1.unique hd0

private theorem exp_integral_Ioc_mul (c : ℂ) {t : ℝ} (ht : 0 ≤ t) :
    c * (∫ s in Ioc 0 t, Complex.exp (c * (s : ℂ))) = Complex.exp (c * (t : ℂ)) - 1 := by
  have hderiv : ∀ s ∈ uIcc 0 t,
      HasDerivAt (fun r : ℝ ↦ Complex.exp (c * (r : ℂ)))
        (c * Complex.exp (c * (s : ℂ))) s := fun s _ ↦ by
    have h1 : HasDerivAt (fun r : ℝ ↦ c * (r : ℂ)) c s := by
      simpa only [id_eq, Complex.ofReal_one, mul_one] using
        ((hasDerivAt_id s).ofReal_comp).const_mul c
    simpa only [mul_comm (Complex.exp _)] using h1.cexp
  have hint : IntervalIntegrable (fun r : ℝ ↦ c * Complex.exp (c * (r : ℂ))) volume 0 t :=
    (continuous_const.mul (Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal))).intervalIntegrable 0 t
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  rw [Complex.ofReal_zero, mul_zero, Complex.exp_zero, intervalIntegral.integral_of_le ht] at hftc
  have hcmul : (∫ r in Ioc 0 t, c * Complex.exp (c * (r : ℂ))) =
      c * ∫ r in Ioc 0 t, Complex.exp (c * (r : ℂ)) :=
    integral_const_mul c _
  rw [← hcmul, hftc]

/-! ### 4. Parts (b) & (c): Harmonic Steady-State Regulation and `SolvesRORP` -/

section RobustOutputRegulation

variable {Z0 X U U_d Y : Type*}
  [NormedAddCommGroup Z0] [InnerProductSpace ℂ Z0] [CompleteSpace Z0]
  [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
  [NormedAddCommGroup U] [InnerProductSpace ℂ U] [CompleteSpace U]
  [NormedAddCommGroup U_d] [InnerProductSpace ℂ U_d] [CompleteSpace U_d]
  [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]

private def IsCLPair (plant' : PlantWithDisturbance X U U_d Y)
    (ctrl : AbstractController Z0 U Y)
    (p0 : X × Z0) (w : ℝ → U_d) (r : ℝ → Y)
    (x : ℝ → X) (z : ℝ → Z0) (y : ℝ → Y) : Prop :=
  plant'.IsPlantTrajectory p0.1 (fun t ↦ ctrl.outputOp (z t)) w x y ∧
    ctrl.IsControllerTrajectory p0.2 (fun t ↦ y t - r t) z

private theorem IsCLPair.zero (plant' : PlantWithDisturbance X U U_d Y)
    (ctrl : AbstractController Z0 U Y) :
    IsCLPair plant' ctrl 0 0 0 0 0 0 := by
  refine ⟨⟨MemL2Loc.of_continuousOn (by simpa using continuousOn_const),
      MemL2Loc.zero, continuousOn_const, rfl, fun t phi _ ↦ by simp,
      MemL2Loc.zero, ?_⟩,
    ⟨by simpa using MemL2Loc.zero, continuousOn_const, rfl, fun t psi _ ↦ by simp⟩⟩
  filter_upwards with t
  refine ⟨plant'.obsLambda.domain.zero_mem, ?_⟩
  simp only [Pi.zero_apply, map_zero, add_zero]
  exact (plant'.obsLambda.map_zero).symm

private theorem IsCLPair.add {plant' : PlantWithDisturbance X U U_d Y}
    {ctrl : AbstractController Z0 U Y}
    {p1 p2 : X × Z0} {w1 w2 : ℝ → U_d} {r1 r2 : ℝ → Y}
    {x1 x2 : ℝ → X} {z1 z2 : ℝ → Z0} {y1 y2 : ℝ → Y}
    (h1 : IsCLPair plant' ctrl p1 w1 r1 x1 z1 y1)
    (h2 : IsCLPair plant' ctrl p2 w2 r2 x2 z2 y2) :
    IsCLPair plant' ctrl (p1 + p2) (fun t ↦ w1 t + w2 t) (fun t ↦ r1 t + r2 t)
      (fun t ↦ x1 t + x2 t) (fun t ↦ z1 t + z2 t) (fun t ↦ y1 t + y2 t) := by
  obtain ⟨⟨hu1, hw1, hx1c, hx10, hx1w, hy1, hy1_ae⟩, ⟨he1, hz1c, hz10, hz1w⟩⟩ := h1
  obtain ⟨⟨hu2, hw2, hx2c, hx20, hx2w, hy2, hy2_ae⟩, ⟨he2, hz2c, hz20, hz2w⟩⟩ := h2
  have hu_add : (fun t ↦ ctrl.outputOp (z1 t + z2 t)) =
      fun t ↦ ctrl.outputOp (z1 t) + ctrl.outputOp (z2 t) := funext fun t ↦ map_add _ _ _
  have he_add : (fun t ↦ (y1 t + y2 t) - (r1 t + r2 t)) =
      fun t ↦ (y1 t - r1 t) + (y2 t - r2 t) := funext fun t ↦ by abel
  refine ⟨⟨hu_add ▸ hu1.add hu2, hw1.add hw2, hx1c.add hx2c, by simp [hx10, hx20],
      fun t phi ht ↦ ?_, hy1.add hy2, ?_⟩,
    ⟨he_add ▸ he1.add he2, hz1c.add hz2c, by simp [hz10, hz20], fun t psi ht ↦ ?_⟩⟩
  · have hw_a := hx1w t phi ht
    have hw_b := hx2w t phi ht
    have hix1 : IntegrableOn x1 (Ioc 0 t) volume :=
      ((hx1c.mono (Icc_subset_Ici_self : Icc 0 t ⊆ Ici 0)).integrableOn_compact
        isCompact_Icc).mono_set Ioc_subset_Icc_self
    have hix2 : IntegrableOn x2 (Ioc 0 t) volume :=
      ((hx2c.mono (Icc_subset_Ici_self : Icc 0 t ⊆ Ici 0)).integrableOn_compact
        isCompact_Icc).mono_set Ioc_subset_Icc_self
    have hi_a : IntegrableOn
        (fun s ↦ ⟪x1 s, plant'.generator.adjoint phi⟫_ℂ +
          ⟪ctrl.outputOp (z1 s), plant'.controlAdj phi⟫_ℂ +
          ⟪w1 s, plant'.distControlAdj phi⟫_ℂ) (Ioc 0 t) volume :=
      ((integrable_inner_left hix1 _).add (integrable_inner_left (hu1.integrableOn ht) _)).add
        (integrable_inner_left (hw1.integrableOn ht) _)
    have hi_b : IntegrableOn
        (fun s ↦ ⟪x2 s, plant'.generator.adjoint phi⟫_ℂ +
          ⟪ctrl.outputOp (z2 s), plant'.controlAdj phi⟫_ℂ +
          ⟪w2 s, plant'.distControlAdj phi⟫_ℂ) (Ioc 0 t) volume :=
      ((integrable_inner_left hix2 _).add (integrable_inner_left (hu2.integrableOn ht) _)).add
        (integrable_inner_left (hw2.integrableOn ht) _)
    rw [show (x1 t + x2 t) - (p1 + p2).1 = (x1 t - p1.1) + (x2 t - p2.1) by
        change (x1 t + x2 t) - (p1.1 + p2.1) = _; abel,
      inner_add_left, hw_a, hw_b, ← integral_add hi_a hi_b]
    refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
    simp only [map_add, inner_add_left]; ring
  · filter_upwards [hy1_ae, hy2_ae] with t ⟨hx1_d, hy1_t⟩ ⟨hx2_d, hy2_t⟩
    have hxd : x1 t + x2 t ∈ plant'.obsLambda.domain :=
      plant'.obsLambda.domain.add_mem hx1_d hx2_d
    refine ⟨hxd, ?_⟩
    have hsub : (⟨x1 t + x2 t, hxd⟩ : plant'.obsLambda.domain) =
        ⟨x1 t, hx1_d⟩ + ⟨x2 t, hx2_d⟩ := Subtype.ext rfl
    rw [hsub, plant'.obsLambda.map_add, hy1_t, hy2_t, map_add, map_add, map_add]; abel
  · have hw_a := hz1w t psi ht
    have hw_b := hz2w t psi ht
    have hiz1 : IntegrableOn z1 (Ioc 0 t) volume :=
      ((hz1c.mono (Icc_subset_Ici_self : Icc 0 t ⊆ Ici 0)).integrableOn_compact
        isCompact_Icc).mono_set Ioc_subset_Icc_self
    have hiz2 : IntegrableOn z2 (Ioc 0 t) volume :=
      ((hz2c.mono (Icc_subset_Ici_self : Icc 0 t ⊆ Ici 0)).integrableOn_compact
        isCompact_Icc).mono_set Ioc_subset_Icc_self
    have hi_a : IntegrableOn
        (fun s ↦ ⟪z1 s, ctrl.generator.adjoint psi⟫_ℂ +
          ⟪ctrl.inputOp (y1 s - r1 s), (psi : Z0)⟫_ℂ) (Ioc 0 t) volume :=
      (integrable_inner_left hiz1 _).add
        (integrable_inner_left ((he1.comp_clm ctrl.inputOp).integrableOn ht) _)
    have hi_b : IntegrableOn
        (fun s ↦ ⟪z2 s, ctrl.generator.adjoint psi⟫_ℂ +
          ⟪ctrl.inputOp (y2 s - r2 s), (psi : Z0)⟫_ℂ) (Ioc 0 t) volume :=
      (integrable_inner_left hiz2 _).add
        (integrable_inner_left ((he2.comp_clm ctrl.inputOp).integrableOn ht) _)
    rw [show (z1 t + z2 t) - (p1 + p2).2 = (z1 t - p1.2) + (z2 t - p2.2) by
        change (z1 t + z2 t) - (p1.2 + p2.2) = _; abel,
      inner_add_left, hw_a, hw_b, ← integral_add hi_a hi_b]
    refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
    dsimp only
    rw [show (y1 s + y2 s) - (r1 s + r2 s) = (y1 s - r1 s) + (y2 s - r2 s) by abel,
      map_add, inner_add_left, inner_add_left]; ring

private theorem IsCLPair.smul {plant' : PlantWithDisturbance X U U_d Y}
    {ctrl : AbstractController Z0 U Y} (c : ℂ)
    {p0 : X × Z0} {w : ℝ → U_d} {r : ℝ → Y}
    {x : ℝ → X} {z : ℝ → Z0} {y : ℝ → Y}
    (h : IsCLPair plant' ctrl p0 w r x z y) :
    IsCLPair plant' ctrl (c • p0) (fun t ↦ c • w t) (fun t ↦ c • r t)
      (fun t ↦ c • x t) (fun t ↦ c • z t) (fun t ↦ c • y t) := by
  obtain ⟨⟨hu, hw, hxc, hx0, hxw, hy, hy_ae⟩, ⟨he, hzc, hz0, hzw⟩⟩ := h
  have hu_sm : (fun t ↦ ctrl.outputOp (c • z t)) = fun t ↦ c • ctrl.outputOp (z t) :=
    funext fun t ↦ map_smul _ _ _
  have he_sm : (fun t ↦ c • y t - c • r t) = fun t ↦ c • (y t - r t) :=
    funext fun t ↦ (smul_sub c (y t) (r t)).symm
  refine ⟨⟨hu_sm ▸ hu.const_smul c, hw.const_smul c, hxc.const_smul c, by simp [hx0],
      fun t phi ht ↦ ?_, hy.const_smul c, ?_⟩,
    ⟨he_sm ▸ he.const_smul c, hzc.const_smul c, by simp [hz0], fun t psi ht ↦ ?_⟩⟩
  · rw [show c • x t - (c • p0).1 = c • (x t - p0.1) from (smul_sub c (x t) p0.1).symm,
      inner_smul_left, hxw t phi ht, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
    simp only [map_smul, inner_smul_left]; ring
  · filter_upwards [hy_ae] with t ⟨hxd, hyt⟩
    have hcd : c • x t ∈ plant'.obsLambda.domain := plant'.obsLambda.domain.smul_mem c hxd
    refine ⟨hcd, ?_⟩
    have hsub : (⟨c • x t, hcd⟩ : plant'.obsLambda.domain) = c • ⟨x t, hxd⟩ := Subtype.ext rfl
    rw [hsub, plant'.obsLambda.map_smul, hyt, map_smul, map_smul, map_smul, smul_add, smul_add]
  · rw [show c • z t - (c • p0).2 = c • (z t - p0.2) from (smul_sub c (z t) p0.2).symm,
      inner_smul_left, hzw t psi ht, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
    dsimp only
    rw [← smul_sub c (y s) (r s), map_smul, inner_smul_left, inner_smul_left]; ring

private theorem IsCLPair.sub {plant' : PlantWithDisturbance X U U_d Y}
    {ctrl : AbstractController Z0 U Y}
    {p1 p2 : X × Z0} {w1 w2 : ℝ → U_d} {r1 r2 : ℝ → Y}
    {x1 x2 : ℝ → X} {z1 z2 : ℝ → Z0} {y1 y2 : ℝ → Y}
    (h1 : IsCLPair plant' ctrl p1 w1 r1 x1 z1 y1)
    (h2 : IsCLPair plant' ctrl p2 w2 r2 x2 z2 y2) :
    IsCLPair plant' ctrl (p1 - p2) (fun t ↦ w1 t - w2 t) (fun t ↦ r1 t - r2 t)
      (fun t ↦ x1 t - x2 t) (fun t ↦ z1 t - z2 t) (fun t ↦ y1 t - y2 t) := by
  simpa only [sub_eq_add_neg, neg_one_smul] using h1.add (h2.smul (-1 : ℂ))

private theorem IsCLPair.shift {plant' : PlantWithDisturbance X U U_d Y}
    {ctrl : AbstractController Z0 U Y}
    {p0 : X × Z0} {w : ℝ → U_d} {r : ℝ → Y}
    {x : ℝ → X} {z : ℝ → Z0} {y : ℝ → Y}
    (h : IsCLPair plant' ctrl p0 w r x z y) {τ : ℝ} (hτ : 0 ≤ τ) :
    IsCLPair plant' ctrl (x τ, z τ) (fun t ↦ w (t + τ)) (fun t ↦ r (t + τ))
      (fun t ↦ x (t + τ)) (fun t ↦ z (t + τ)) (fun t ↦ y (t + τ)) := by
  obtain ⟨⟨hu, hw, hxc, hx0, hxw, hy, hy_ae⟩, ⟨he, hzc, hz0, hzw⟩⟩ := h
  have hsh_map : Continuous (fun t : ℝ ↦ t + τ) := continuous_id.add continuous_const
  refine ⟨⟨hu.shift hτ, hw.shift hτ,
      hxc.comp hsh_map.continuousOn (fun t (ht : 0 ≤ t) ↦ add_nonneg ht hτ),
      by simp, fun t phi ht ↦ ?_, hy.shift hτ, ?_⟩,
    ⟨he.shift hτ, hzc.comp hsh_map.continuousOn (fun t (ht : 0 ≤ t) ↦ add_nonneg ht hτ),
      by simp, fun t psi ht ↦ ?_⟩⟩
  · have h1 := hxw (t + τ) phi (add_nonneg ht hτ)
    have h2 := hxw τ phi hτ
    let f_p : ℝ → ℂ := fun s ↦ ⟪x s, plant'.generator.adjoint phi⟫_ℂ +
      ⟪ctrl.outputOp (z s), plant'.controlAdj phi⟫_ℂ + ⟪w s, plant'.distControlAdj phi⟫_ℂ
    have hi_tot : IntegrableOn f_p (Ioc 0 (t + τ)) volume :=
      ((integrable_inner_left
        (((hxc.mono (Icc_subset_Ici_self : Icc 0 (t + τ) ⊆ Ici 0)).integrableOn_compact
          isCompact_Icc).mono_set Ioc_subset_Icc_self) _).add
        (integrable_inner_left (hu.integrableOn (add_nonneg ht hτ)) _)).add
        (integrable_inner_left (hw.integrableOn (add_nonneg ht hτ)) _)
    have hii1 : IntervalIntegrable f_p volume 0 τ :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hτ).mpr
        (hi_tot.mono_set (Ioc_subset_Ioc_right (by linarith)))
    have hii2 : IntervalIntegrable f_p volume τ (t + τ) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).mpr
        (hi_tot.mono_set (fun s hs ↦ ⟨lt_of_le_of_lt hτ hs.1, hs.2⟩))
    have hsplit := intervalIntegral.integral_add_adjacent_intervals hii1 hii2
    rw [intervalIntegral.integral_of_le hτ,
      intervalIntegral.integral_of_le (by linarith : τ ≤ t + τ),
      intervalIntegral.integral_of_le (add_nonneg ht hτ)] at hsplit
    have hcomp := intervalIntegral.integral_comp_add_right f_p τ (a := 0) (b := t)
    rw [zero_add, intervalIntegral.integral_of_le ht,
      intervalIntegral.integral_of_le (by linarith : τ ≤ t + τ)] at hcomp
    rw [show x (t + τ) - x τ = (x (t + τ) - p0.1) - (x τ - p0.1) by abel,
      inner_sub_left, h1, h2]
    change (∫ s in Ioc 0 (t + τ), f_p s) - (∫ s in Ioc 0 τ, f_p s) =
      ∫ s in Ioc 0 t, f_p (s + τ)
    rw [← hsplit, hcomp]; ring
  · filter_upwards [ae_restrict_Ioi_shift hτ hy_ae] with t ⟨hxd, hyt⟩
    exact ⟨hxd, hyt⟩
  · have h1 := hzw (t + τ) psi (add_nonneg ht hτ)
    have h2 := hzw τ psi hτ
    let f_c : ℝ → ℂ := fun s ↦ ⟪z s, ctrl.generator.adjoint psi⟫_ℂ +
      ⟪ctrl.inputOp (y s - r s), (psi : Z0)⟫_ℂ
    have hi_tot : IntegrableOn f_c (Ioc 0 (t + τ)) volume :=
      (integrable_inner_left
        (((hzc.mono (Icc_subset_Ici_self : Icc 0 (t + τ) ⊆ Ici 0)).integrableOn_compact
          isCompact_Icc).mono_set Ioc_subset_Icc_self) _).add
        (integrable_inner_left ((he.comp_clm ctrl.inputOp).integrableOn (add_nonneg ht hτ)) _)
    have hii1 : IntervalIntegrable f_c volume 0 τ :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hτ).mpr
        (hi_tot.mono_set (Ioc_subset_Ioc_right (by linarith)))
    have hii2 : IntervalIntegrable f_c volume τ (t + τ) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).mpr
        (hi_tot.mono_set (fun s hs ↦ ⟨lt_of_le_of_lt hτ hs.1, hs.2⟩))
    have hsplit := intervalIntegral.integral_add_adjacent_intervals hii1 hii2
    rw [intervalIntegral.integral_of_le hτ,
      intervalIntegral.integral_of_le (by linarith : τ ≤ t + τ),
      intervalIntegral.integral_of_le (add_nonneg ht hτ)] at hsplit
    have hcomp := intervalIntegral.integral_comp_add_right f_c τ (a := 0) (b := t)
    rw [zero_add, intervalIntegral.integral_of_le ht,
      intervalIntegral.integral_of_le (by linarith : τ ≤ t + τ)] at hcomp
    rw [show z (t + τ) - z τ = (z (t + τ) - p0.2) - (z τ - p0.2) by abel,
      inner_sub_left, h1, h2]
    change (∫ s in Ioc 0 (t + τ), f_c s) - (∫ s in Ioc 0 τ, f_c s) =
      ∫ s in Ioc 0 t, f_c (s + τ)
    rw [← hsplit, hcomp]; ring

private theorem IsCLPair.finset_sum {ι : Type*} (s : Finset ι)
    {plant' : PlantWithDisturbance X U U_d Y}
    {ctrl : AbstractController Z0 U Y}
    {p : ι → X × Z0} {w : ι → ℝ → U_d} {r : ι → ℝ → Y}
    {x : ι → ℝ → X} {z : ι → ℝ → Z0} {y : ι → ℝ → Y}
    (h : ∀ i ∈ s, IsCLPair plant' ctrl (p i) (w i) (r i) (x i) (z i) (y i)) :
    IsCLPair plant' ctrl (∑ i ∈ s, p i) (fun t ↦ ∑ i ∈ s, w i t) (fun t ↦ ∑ i ∈ s, r i t)
      (fun t ↦ ∑ i ∈ s, x i t) (fun t ↦ ∑ i ∈ s, z i t) (fun t ↦ ∑ i ∈ s, y i t) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact IsCLPair.zero plant' ctrl
  | insert a s has ih =>
    have ha := h a (Finset.mem_insert_self a s)
    have hs := ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi)
    have hadd := ha.add hs
    simpa only [Finset.sum_insert has] using hadd

private theorem unforced_closedLoop_output_expWeightedL2
    {plant' : PlantWithDisturbance X U U_d Y}
    {ctrl : AbstractController Z0 U Y}
    (cl' : ClosedLoopRegulationSystem plant' ctrl)
    {M' ω' : ℝ} (hM' : 1 ≤ M') (hω' : ω' < 0) (hb' : cl'.semigroup.HasGrowthBound ω' M')
    {p0 : X × Z0} {x : ℝ → X} {z : ℝ → Z0} {y : ℝ → Y}
    (hpair : IsCLPair plant' ctrl p0 0 0 x z y) :
    MemExpWeightedL2 (-ω' / 2) y := by
  obtain ⟨x_u, z_u, y_u, hp_u, hc_u, _, hunf_u⟩ :=
    cl'.closedLoop_wellPosed p0.1 p0.2 0 0 MemL2Loc.zero MemL2Loc.zero
  obtain ⟨hx_eq, hz_eq, _⟩ := cl'.closedLoop_unique hpair.1 hpair.2 hp_u hc_u
  have hstate_eq : ∀ {t : ℝ}, 0 ≤ t → (x t, z t) = cl'.semigroup.realOperator t p0 := by
    intro t ht
    rw [hx_eq ht, hz_eq ht]
    exact hunf_u rfl rfl t ht
  have hp_norm : ∀ {t : ℝ}, 0 ≤ t →
      ‖x t‖ ≤ M' * Real.exp (ω' * t) * ‖p0‖ ∧ ‖z t‖ ≤ M' * Real.exp (ω' * t) * ‖p0‖ := by
    intro t ht
    have h1 : ‖(x t, z t)‖ ≤ M' * Real.exp (ω' * t) * ‖p0‖ := by
      rw [hstate_eq ht]
      exact ((cl'.semigroup.realOperator t).le_opNorm p0).trans
        (mul_le_mul_of_nonneg_right (hb'.bound t ht) (norm_nonneg p0))
    exact ⟨(norm_fst_le (x t, z t)).trans h1, (norm_snd_le (x t, z t)).trans h1⟩
  obtain ⟨C_obs, hCobs_nn, hunf_obs⟩ := plant'.unforced_obs_l2
  obtain ⟨C_io, hCio_nn, hctrl_io⟩ := plant'.controlChannel.traj_obs_l2
  let α : ℝ := -ω' / 2
  let K_unit : ℝ := Real.exp (-ω') *
    (2 * C_obs ^ 2 * M' ^ 2 + 2 * C_io ^ 2 * ‖ctrl.outputOp‖ ^ 2 * M' ^ 2) * ‖p0‖ ^ 2
  rw [memExpWeightedL2_iff, iUnion_Ioc_nat]
  have hi_n : ∀ n : ℕ,
      IntegrableOn (fun t ↦ Real.exp (2 * α * t) * ‖y t‖ ^ 2)
        (Ioc (n : ℝ) ((n : ℝ) + 1)) volume := by
    intro n
    have hy_int := hpair.1.2.2.2.2.2.1.integrableOn_norm_sq
      (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1)
    have hy_sub : IntegrableOn (fun t ↦ ‖y t‖ ^ 2) (Ioc (n : ℝ) ((n : ℝ) + 1)) volume :=
      hy_int.mono_set (fun t ht ↦ ⟨lt_of_le_of_lt (Nat.cast_nonneg n) ht.1, ht.2⟩)
    have hexp_cont : ContinuousOn (fun t : ℝ ↦ Real.exp (2 * α * t))
        (Icc (n : ℝ) ((n : ℝ) + 1)) :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
    refine ((hy_sub.const_mul (Real.exp (2 * α * ((n : ℝ) + 1)))).mono' ?_ ?_)
    · exact ((hexp_cont.mono Ioc_subset_Icc_self).aestronglyMeasurable
        measurableSet_Ioc).mul hy_sub.aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _) (sq_nonneg _))]
      refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (sq_nonneg _)
      have hα_pos : 0 ≤ 2 * α := by dsimp [α]; linarith
      exact mul_le_mul_of_nonneg_left ht.2 hα_pos
  refine integrableOn_iUnion_of_summable_integral_norm hi_n ?_
  have hslice_le : ∀ n : ℕ,
      (∫ t in Ioc (n : ℝ) ((n : ℝ) + 1), ‖Real.exp (2 * α * t) * ‖y t‖ ^ 2‖) ≤
        K_unit * (Real.exp ω') ^ n := by
    intro n
    have hsh_pair := hpair.shift (Nat.cast_nonneg n)
    have hsh_mild := (plant'.isPlantTrajectory_zero_dist_iff).mp hsh_pair.1
    obtain ⟨y0_n, hy0n_l2, hy0n_ae, hy0n_b⟩ := hunf_obs (x (n : ℝ))
    obtain ⟨yu_n, hyun_l2, hyun_ae, hyun_b⟩ := hctrl_io hsh_mild.1
    have hy_sh_ae : (fun s ↦ y (s + (n : ℝ))) =ᵐ[volume.restrict (Ioi 0)]
        fun s ↦ y0_n s + yu_n s := by
      have hcan := plant'.isPlantTrajectory_eq_plantState hsh_pair.1
      filter_upwards [ae_restrict_mem measurableSet_Ioi, hsh_mild.2.2.2.2.2, hy0n_ae, hyun_ae]
        with s hs_pos ⟨hxs, hys⟩ ⟨hx0, hy0s⟩ ⟨hxu, hyus⟩
      rw [plant'.controlChannel_feedthrough_eq] at hyus
      have hms : x (s + (n : ℝ)) =
          plant'.semigroup.realOperator s (x (n : ℝ)) +
            plant'.controlChannel.inputMap s (fun r ↦ ctrl.outputOp (z (r + (n : ℝ)))) := by
        have hm0 := hcan hs_pos.le
        change x (s + (n : ℝ)) = plant'.semigroup.realOperator s (x (n : ℝ)) +
          plant'.controlChannel.inputMap s (fun r ↦ ctrl.outputOp (z (r + (n : ℝ)))) +
          plant'.distChannel.inputMap s (fun _ ↦ 0) at hm0
        rwa [plant'.distChannel.inputMap_zero_fun s, add_zero] at hm0
      have hsub : (⟨x (s + (n : ℝ)), hxs⟩ : plant'.obsLambda.domain) =
          ⟨plant'.semigroup.realOperator s (x (n : ℝ)), hx0⟩ +
            ⟨plant'.controlChannel.inputMap s (fun r ↦ ctrl.outputOp (z (r + (n : ℝ)))), hxu⟩ :=
        Subtype.ext hms
      rw [hys, hy0s, hyus, hsub, plant'.obsLambda.map_add]; abel
    have hunit_y : (∫ s in Ioc (0 : ℝ) 1, ‖y (s + (n : ℝ))‖ ^ 2) ≤
        (2 * C_obs ^ 2 * M' ^ 2 + 2 * C_io ^ 2 * ‖ctrl.outputOp‖ ^ 2 * M' ^ 2) *
          Real.exp (2 * ω' * (n : ℝ)) * ‖p0‖ ^ 2 := by
      have hm : (∫ s in Ioc (0 : ℝ) 1, ‖y (s + (n : ℝ))‖ ^ 2) ≤
          ∫ s in Ioc (0 : ℝ) 1, (2 * ‖y0_n s‖ ^ 2 + 2 * ‖yu_n s‖ ^ 2) := by
        refine integral_mono_ae (hsh_mild.2.2.2.2.1.integrableOn_norm_sq zero_le_one)
          (((hy0n_l2.integrableOn_norm_sq zero_le_one).const_mul 2).add
            ((hyun_l2.integrableOn_norm_sq zero_le_one).const_mul 2)) ?_
        filter_upwards [ae_restrict_of_ae_restrict_of_subset
          (Ioc_subset_Ioi_self : Ioc (0 : ℝ) 1 ⊆ Ioi 0) hy_sh_ae] with s hs_eq
        rw [hs_eq]
        have htri := norm_add_le (y0_n s) (yu_n s)
        have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
        linarith [sq_nonneg (‖y0_n s‖ - ‖yu_n s‖)]
      rw [integral_add ((hy0n_l2.integrableOn_norm_sq zero_le_one).const_mul 2)
        ((hyun_l2.integrableOn_norm_sq zero_le_one).const_mul 2),
        integral_const_mul, integral_const_mul] at hm
      have hxn_sq : ‖x (n : ℝ)‖ ^ 2 ≤ M' ^ 2 * Real.exp (2 * ω' * (n : ℝ)) * ‖p0‖ ^ 2 := by
        have hexp2 : Real.exp (ω' * (n : ℝ)) ^ 2 = Real.exp (2 * ω' * (n : ℝ)) := by
          rw [sq, ← Real.exp_add]; ring_nf
        have h' := pow_le_pow_left₀ (norm_nonneg _) (hp_norm (Nat.cast_nonneg n)).1 2
        rw [mul_pow, mul_pow, hexp2] at h'
        exact h'
      have hun_sq : (∫ s in Ioc (0 : ℝ) 1, ‖ctrl.outputOp (z (s + (n : ℝ)))‖ ^ 2) ≤
          ‖ctrl.outputOp‖ ^ 2 * M' ^ 2 * Real.exp (2 * ω' * (n : ℝ)) * ‖p0‖ ^ 2 := by
        have hm_u : (∫ s in Ioc (0 : ℝ) 1, ‖ctrl.outputOp (z (s + (n : ℝ)))‖ ^ 2) ≤
            ∫ _ in Ioc (0 : ℝ) 1,
              (‖ctrl.outputOp‖ * (M' * Real.exp (ω' * (n : ℝ)) * ‖p0‖)) ^ 2 := by
          refine integral_mono_ae (hsh_mild.1.integrableOn_norm_sq zero_le_one)
            (integrableOn_const (hs := measure_Ioc_lt_top.ne)) ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
          have hsn : 0 ≤ s + (n : ℝ) := add_nonneg hs.1.le (Nat.cast_nonneg n)
          have hexp_sn : Real.exp (ω' * (s + (n : ℝ))) ≤ Real.exp (ω' * (n : ℝ)) :=
            Real.exp_le_exp.mpr (by nlinarith [hs.1, hω'])
          have hzs := (hp_norm hsn).2.trans (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hexp_sn (zero_le_one.trans hM')) (norm_nonneg p0))
          have hu_s := (ctrl.outputOp.le_opNorm _).trans
            (mul_le_mul_of_nonneg_left hzs (norm_nonneg _))
          exact pow_le_pow_left₀ (norm_nonneg _) hu_s 2
        rw [setIntegral_const, Measure.real, Real.volume_Ioc, sub_zero,
          ENNReal.toReal_ofReal zero_le_one, smul_eq_mul, one_mul,
          mul_pow, mul_pow, mul_pow] at hm_u
        have hexp2 : Real.exp (ω' * (n : ℝ)) ^ 2 = Real.exp (2 * ω' * (n : ℝ)) := by
          rw [sq, ← Real.exp_add]; ring_nf
        rw [hexp2] at hm_u
        linarith
      have hb1 : C_obs ^ 2 * ‖x (n : ℝ)‖ ^ 2 ≤
          C_obs ^ 2 * (M' ^ 2 * Real.exp (2 * ω' * (n : ℝ)) * ‖p0‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hxn_sq (sq_nonneg C_obs)
      have hb2 : C_io ^ 2 * (∫ s in Ioc (0 : ℝ) 1, ‖ctrl.outputOp (z (s + (n : ℝ)))‖ ^ 2) ≤
          C_io ^ 2 * (‖ctrl.outputOp‖ ^ 2 * M' ^ 2 * Real.exp (2 * ω' * (n : ℝ)) * ‖p0‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hun_sq (sq_nonneg C_io)
      linarith [hy0n_b, hyun_b]
    have hshift_int : (∫ t in Ioc (n : ℝ) ((n : ℝ) + 1), ‖y t‖ ^ 2) =
        ∫ s in Ioc (0 : ℝ) 1, ‖y (s + (n : ℝ))‖ ^ 2 := by
      have hsh := intervalIntegral.integral_comp_add_right
        (fun t ↦ ‖y t‖ ^ 2) (n : ℝ) (a := 0) (b := 1)
      rw [zero_add, add_comm (1 : ℝ) (n : ℝ),
        intervalIntegral.integral_of_le zero_le_one,
        intervalIntegral.integral_of_le (by linarith : (n : ℝ) ≤ (n : ℝ) + 1)] at hsh
      exact hsh.symm
    have hexp_slice : (∫ t in Ioc (n : ℝ) ((n : ℝ) + 1),
          ‖Real.exp (2 * α * t) * ‖y t‖ ^ 2‖) ≤
        Real.exp (2 * α * ((n : ℝ) + 1)) * ∫ t in Ioc (n : ℝ) ((n : ℝ) + 1), ‖y t‖ ^ 2 := by
      rw [← integral_const_mul]
      have hy_sub : IntegrableOn (fun t ↦ ‖y t‖ ^ 2) (Ioc (n : ℝ) ((n : ℝ) + 1)) volume :=
        (hpair.1.2.2.2.2.2.1.integrableOn_norm_sq (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1)).mono_set
          (fun t ht ↦ ⟨lt_of_le_of_lt (Nat.cast_nonneg n) ht.1, ht.2⟩)
      refine integral_mono_ae (hi_n n).norm (hy_sub.const_mul _) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _) (sq_nonneg _))]
      refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (sq_nonneg _)
      have hα_pos : 0 ≤ 2 * α := by dsimp [α]; linarith
      exact mul_le_mul_of_nonneg_left ht.2 hα_pos
    calc ∫ t in Ioc (n : ℝ) ((n : ℝ) + 1), ‖Real.exp (2 * α * t) * ‖y t‖ ^ 2‖
        ≤ Real.exp (2 * α * ((n : ℝ) + 1)) *
            ((2 * C_obs ^ 2 * M' ^ 2 + 2 * C_io ^ 2 * ‖ctrl.outputOp‖ ^ 2 * M' ^ 2) *
              Real.exp (2 * ω' * (n : ℝ)) * ‖p0‖ ^ 2) := by
          rw [hshift_int] at hexp_slice
          exact hexp_slice.trans (mul_le_mul_of_nonneg_left hunit_y (Real.exp_nonneg _))
      _ = K_unit * (Real.exp ω') ^ n := by
          dsimp only [K_unit, α]
          have hexp_eq : Real.exp (2 * (-ω' / 2) * ((n : ℝ) + 1)) *
                Real.exp (2 * ω' * (n : ℝ)) =
              Real.exp (-ω') * (Real.exp ω') ^ n := by
            rw [← Real.exp_nat_mul, mul_comm (n : ℝ) ω', ← Real.exp_add, ← Real.exp_add]
            congr 1; ring
          calc Real.exp (2 * (-ω' / 2) * ((n : ℝ) + 1)) *
                ((2 * C_obs ^ 2 * M' ^ 2 + 2 * C_io ^ 2 * ‖ctrl.outputOp‖ ^ 2 * M' ^ 2) *
                  Real.exp (2 * ω' * (n : ℝ)) * ‖p0‖ ^ 2)
              = (Real.exp (2 * (-ω' / 2) * ((n : ℝ) + 1)) * Real.exp (2 * ω' * (n : ℝ))) *
                  (2 * C_obs ^ 2 * M' ^ 2 + 2 * C_io ^ 2 * ‖ctrl.outputOp‖ ^ 2 * M' ^ 2) *
                  ‖p0‖ ^ 2 := by ring
            _ = K_unit * (Real.exp ω') ^ n := by rw [hexp_eq]; dsimp [K_unit]; ring
  have hgeom : Summable (fun n : ℕ ↦ K_unit * (Real.exp ω') ^ n) :=
    (summable_geometric_of_lt_one (Real.exp_nonneg ω')
      (Real.exp_lt_one_iff.mpr hω')).mul_left K_unit
  exact Summable.of_nonneg_of_le (fun n ↦ integral_nonneg fun _ ↦ norm_nonneg _) hslice_le hgeom

/-- **Parts (b) & (c) — Robust output regulation for `generalObserverController` with
arbitrary bounded output operator `K_out`**: since only the controller internal dynamics
`(G1, G2, K)` enter the internal model ODE and closed-loop stability, replacing the nominal
output gain by any `K_out` preserves output regulation whenever the resulting closed loop is
exponentially stable (used for Subsection 4.3 gain perturbations and finite-rank truncations). -/
theorem generalObserver_withOutputOp_robustRegulation {q : ℕ}
    {sys : RegularLinearSystem X U Y}
    (stab : FeedbackStabilizable sys)
    (ω : ExosystemFrequencies q)
    (G1 : Z0 →L[ℂ] Z0) (G2 : Y →L[ℂ] Z0) (G2_inv : Z0 →L[ℂ] Y)
    (hG2_inv : ∀ e : Y, G2_inv (G2 e) = e)
    (K1 : Z0 →L[ℂ] U) (K2 : X →L[ℂ] U)
    (K_out : GeneralObserverSpace Z0 X →L[ℂ] U)
    (h_im : ∀ (k : Fin (q + 1)) (s : ℝ), s ^ 2 = 1 →
      ∀ (z0 : Z0) (e0 : Y),
        (((s * ω.freq k : ℝ) : ℂ) * Complex.I) • z0 - G1 z0 = G2 e0 → e0 = 0)
    (plant' : PlantWithDisturbance X U U_d Y)
    (cl' : ClosedLoopRegulationSystem plant'
      { generalObserverController stab G1 G2 K1 K2 with outputOp := K_out })
    (hstab' : IsExponentiallyStable cl'.semigroup) :
    ∃ α_tilde : ℝ, 0 < α_tilde ∧
      ∀ (x0 : X) (z0 : GeneralObserverSpace Z0 X)
        (a : Fin (q + 1) → Y) (b : Fin (q + 1) → U_d)
        (θ φ : Fin (q + 1) → ℝ),
        let y_ref := sinusoidalSignal ω a θ
        let w_dist := sinusoidalSignal ω b φ
        ∀ (x : ℝ → X) (z : ℝ → GeneralObserverSpace Z0 X) (y : ℝ → Y),
          plant'.IsPlantTrajectory x0
            (fun t ↦ ({ generalObserverController stab G1 G2 K1 K2 with
              outputOp := K_out }).outputOp (z t)) w_dist x y →
          ({ generalObserverController stab G1 G2 K1 K2 with
              outputOp := K_out }).IsControllerTrajectory z0
            (fun t ↦ y t - y_ref t) z →
          MemExpWeightedL2 α_tilde (fun t ↦ y t - y_ref t) := by
  let ctrl := { generalObserverController stab G1 G2 K1 K2 with outputOp := K_out }
  obtain ⟨M', ω', hM'_ge, hω'_neg, hb'⟩ := hstab'
  -- Step 1: Single complex-exponential steady state at frequency `ν = s * ω.freq k` (`s^2 = 1`):
  have hharmonic : ∀ (k : Fin (q + 1)) (s_sgn : ℝ), s_sgn ^ 2 = 1 →
      ∀ (d0 : U_d) (r0 : Y),
      let μ : ℂ := ((s_sgn * ω.freq k : ℝ) : ℂ) * Complex.I
      let w_h : ℝ → U_d := fun t ↦ Complex.exp (μ * (t : ℂ)) • d0
      let r_h : ℝ → Y := fun t ↦ Complex.exp (μ * (t : ℂ)) • r0
      ∃ (p_star : X × GeneralObserverSpace Z0 X)
        (x_h : ℝ → X) (z_h : ℝ → GeneralObserverSpace Z0 X) (y_h : ℝ → Y),
        IsCLPair plant' ctrl p_star w_h r_h x_h z_h y_h ∧
          y_h =ᵐ[volume.restrict (Ioi 0)] r_h := by
    intro k s_sgn hs_sq d0 r0 μ w_h r_h
    have hwh_cont : Continuous w_h :=
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).smul
        continuous_const
    have hrh_cont : Continuous r_h :=
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).smul
        continuous_const
    have hwh_l2 : MemL2Loc w_h := MemL2Loc.of_continuousOn hwh_cont.continuousOn
    have hrh_l2 : MemL2Loc r_h := MemL2Loc.of_continuousOn hrh_cont.continuousOn
    obtain ⟨x_p, z_p, y_p, hp_p, hc_p, _, _⟩ :=
      cl'.closedLoop_wellPosed 0 0 w_h r_h hwh_l2 hrh_l2
    have hpair_p : IsCLPair plant' ctrl 0 w_h r_h x_p z_p y_p := ⟨hp_p, hc_p⟩
    let p_p : ℝ → X × GeneralObserverSpace Z0 X := fun t ↦ (x_p t, z_p t)
    -- Unforced semigroup relation for `p_p(s + τ)`:
    have hpp_cocycle : ∀ {s τ : ℝ}, 0 ≤ s → 0 ≤ τ →
        p_p (s + τ) = cl'.semigroup.realOperator s (p_p τ) +
          Complex.exp (μ * (τ : ℂ)) • p_p s := by
      intro s τ hs hτ
      have hsh := hpair_p.shift hτ
      have hw_sh : (fun r ↦ w_h (r + τ)) = fun r ↦ Complex.exp (μ * (τ : ℂ)) • w_h r := by
        funext r; dsimp [w_h]
        rw [Complex.ofReal_add, mul_add, Complex.exp_add, mul_comm (Complex.exp (μ * (r : ℂ))),
          mul_smul]
      have hr_sh : (fun r ↦ r_h (r + τ)) = fun r ↦ Complex.exp (μ * (τ : ℂ)) • r_h r := by
        funext r; dsimp [r_h]
        rw [Complex.ofReal_add, mul_add, Complex.exp_add, mul_comm (Complex.exp (μ * (r : ℂ))),
          mul_smul]
      rw [hw_sh, hr_sh] at hsh
      obtain ⟨xu, zu, yu, hpu, hcu, _, hunf⟩ :=
        cl'.closedLoop_wellPosed (x_p τ) (z_p τ) 0 0 MemL2Loc.zero MemL2Loc.zero
      have hpair_u : IsCLPair plant' ctrl (p_p τ) 0 0 xu zu yu := ⟨hpu, hcu⟩
      have hcomb := hpair_u.add (hpair_p.smul (Complex.exp (μ * (τ : ℂ))))
      simp only [smul_zero, add_zero, Pi.zero_apply, zero_add] at hcomb
      dsimp only [p_p] at hcomb
      obtain ⟨hx_eq, hz_eq, _⟩ := cl'.closedLoop_unique hsh.1 hsh.2 hcomb.1 hcomb.2
      have hu_s : (xu s, zu s) = cl'.semigroup.realOperator s (p_p τ) := hunf rfl rfl s hs
      have hx_s : x_p (s + τ) = xu s + Complex.exp (μ * (τ : ℂ)) • x_p s := hx_eq hs
      have hz_s : z_p (s + τ) = zu s + Complex.exp (μ * (τ : ℂ)) • z_p s := hz_eq hs
      dsimp only [p_p]
      rw [hx_s, hz_s, ← Prod.mk_add_mk, hu_s]
      rfl
    -- Choose `τ0 > 0` with `‖T_e'(τ0)‖ ≤ 1 / 2`:
    let τ0 : ℝ := (2 * M') / (-ω')
    have hτ0_pos : 0 < τ0 := div_pos (by linarith) (neg_pos.mpr hω'_neg)
    have hnorm_τ0 : ‖cl'.semigroup.realOperator τ0‖ ≤ 1 / 2 := by
      have hprod : 2 * M' ≤ (-ω') * τ0 := by
        dsimp only [τ0]
        rw [mul_div_cancel₀ _ (neg_pos.mpr hω'_neg).ne']
      have hexp_gt : 2 * M' ≤ Real.exp ((-ω') * τ0) :=
        hprod.trans ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
      have h1 := mul_le_mul_of_nonneg_right hexp_gt (Real.exp_nonneg (ω' * τ0))
      rw [← Real.exp_add, show (-ω') * τ0 + ω' * τ0 = 0 by ring, Real.exp_zero] at h1
      exact (hb'.bound τ0 hτ0_pos.le).trans (by linarith)
    let T_τ0 : (X × GeneralObserverSpace Z0 X) →L[ℂ] (X × GeneralObserverSpace Z0 X) :=
      cl'.semigroup.complexLinearOperator cl'.isComplexLinear τ0.toNNReal
    have hTτ0_eq : ∀ p, T_τ0 p = cl'.semigroup.realOperator τ0 p := fun p ↦ by
      rw [cl'.semigroup.complexLinearOperator_apply, cl'.semigroup.realOperator_def]
    let F_map : (X × GeneralObserverSpace Z0 X) → (X × GeneralObserverSpace Z0 X) :=
      fun p ↦ Complex.exp (-(μ * (τ0 : ℂ))) • (T_τ0 p + p_p τ0)
    have hexp_norm1 : ∀ r : ℝ, ‖Complex.exp (-(μ * (r : ℂ)))‖ = 1 := fun r ↦ by
      have h : -(μ * (r : ℂ)) = ((-(s_sgn * ω.freq k * r) : ℝ) : ℂ) * Complex.I := by
        dsimp [μ]; push_cast; ring
      rw [h]; exact Complex.norm_exp_ofReal_mul_I _
    have hF_contract : ContractingWith (1 / 2 : ℝ≥0) F_map := by
      refine ⟨by norm_num, lipschitzWith_iff_norm_sub_le.mpr fun p1 p2 ↦ ?_⟩
      have hdiff : F_map p1 - F_map p2 =
          Complex.exp (-(μ * (τ0 : ℂ))) • cl'.semigroup.realOperator τ0 (p1 - p2) := by
        dsimp [F_map]; rw [← smul_sub, add_sub_add_right_eq_sub, ← map_sub, hTτ0_eq]
      rw [hdiff, norm_smul, hexp_norm1 τ0, one_mul, NNReal.coe_div, NNReal.coe_one,
        NNReal.coe_ofNat]
      exact ((cl'.semigroup.realOperator τ0).le_opNorm (p1 - p2)).trans
        (mul_le_mul_of_nonneg_right hnorm_τ0 (norm_nonneg _))
    obtain ⟨p_star, hp_fp, _, _⟩ :=
      hF_contract.exists_fixedPoint (0 : X × GeneralObserverSpace Z0 X)
        (edist_lt_top _ _).ne
    have hp_uniq : ∀ {q_pt : X × GeneralObserverSpace Z0 X},
        F_map q_pt = q_pt → q_pt = p_star := fun {q_pt} hq ↦ by
      have hlip := lipschitzWith_iff_norm_sub_le.mp hF_contract.2 q_pt p_star
      rw [hq, hp_fp, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat] at hlip
      have h0 : ‖q_pt - p_star‖ = 0 := by linarith [norm_nonneg (q_pt - p_star)]
      exact sub_eq_zero.mp (norm_eq_zero.mp h0)
    obtain ⟨xu_s, zu_s, yu_s, hpu_s, hcu_s, _, hunf_s⟩ :=
      cl'.closedLoop_wellPosed p_star.1 p_star.2 0 0 MemL2Loc.zero MemL2Loc.zero
    have hpair_us : IsCLPair plant' ctrl p_star 0 0 xu_s zu_s yu_s := ⟨hpu_s, hcu_s⟩
    let x_h : ℝ → X := fun t ↦ xu_s t + x_p t
    let z_h : ℝ → GeneralObserverSpace Z0 X := fun t ↦ zu_s t + z_p t
    let y_h : ℝ → Y := fun t ↦ yu_s t + y_p t
    have hpair_h : IsCLPair plant' ctrl p_star w_h r_h x_h z_h y_h := by
      simpa only [add_zero, Pi.zero_apply, zero_add] using hpair_us.add hpair_p
    -- Show `(x_h t, z_h t) = exp(μ t) • p_star` for all `t ≥ 0`:
    let p_h : ℝ → X × GeneralObserverSpace Z0 X := fun t ↦ (x_h t, z_h t)
    have hph_def : ∀ {t : ℝ}, 0 ≤ t → p_h t = cl'.semigroup.realOperator t p_star + p_p t := by
      intro t ht
      change (xu_s t + x_p t, zu_s t + z_p t) = _
      rw [← Prod.mk_add_mk, hunf_s rfl rfl t ht]
    have hp_star_tau0 : cl'.semigroup.realOperator τ0 p_star + p_p τ0 =
        Complex.exp (μ * (τ0 : ℂ)) • p_star := by
      have h1 : Complex.exp (μ * (τ0 : ℂ)) • F_map p_star =
          Complex.exp (μ * (τ0 : ℂ)) • p_star := congrArg _ hp_fp
      dsimp only [F_map] at h1
      rw [smul_smul, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_smul, hTτ0_eq] at h1
      exact h1
    have hph_exp : ∀ {t : ℝ}, 0 ≤ t → p_h t = Complex.exp (μ * (t : ℂ)) • p_star := by
      intro t ht
      have hfp_t : F_map (Complex.exp (-(μ * (t : ℂ))) • p_h t) =
          Complex.exp (-(μ * (t : ℂ))) • p_h t := by
        dsimp only [F_map]
        rw [map_smul, hTτ0_eq]
        -- Two evaluations of `p_h (t + τ0)`:
        have h_way1 : p_h (t + τ0) =
            cl'.semigroup.realOperator τ0 (p_h t) + Complex.exp (μ * (t : ℂ)) • p_p τ0 := by
          rw [hph_def (add_nonneg ht hτ0_pos.le), add_comm t τ0,
            cl'.semigroup.realOperator_add_apply τ0 t hτ0_pos.le ht,
            hpp_cocycle hτ0_pos.le ht, hph_def ht, map_add]; abel
        have h_way2 : p_h (t + τ0) = Complex.exp (μ * (τ0 : ℂ)) • p_h t := by
          rw [hph_def (add_nonneg ht hτ0_pos.le),
            cl'.semigroup.realOperator_add_apply t τ0 ht hτ0_pos.le,
            hpp_cocycle ht hτ0_pos.le, ← add_assoc,
            ← map_add (cl'.semigroup.realOperator t),
            hp_star_tau0, cl'.isComplexLinear.realOperator_map_smul t, ← smul_add,
            ← hph_def ht]
        have h_eq : cl'.semigroup.realOperator τ0 (p_h t) +
            Complex.exp (μ * (t : ℂ)) • p_p τ0 = Complex.exp (μ * (τ0 : ℂ)) • p_h t :=
          h_way1.symm.trans h_way2
        have hpull : Complex.exp (-(μ * (t : ℂ))) • cl'.semigroup.realOperator τ0 (p_h t) +
            p_p τ0 =
            Complex.exp (-(μ * (t : ℂ))) •
              (cl'.semigroup.realOperator τ0 (p_h t) + Complex.exp (μ * (t : ℂ)) • p_p τ0) := by
          rw [smul_add, smul_smul, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_smul]
        rw [hpull, h_eq, smul_smul, smul_smul, ← Complex.exp_add, ← Complex.exp_add]
        congr 2; ring
      have heq_star : Complex.exp (-(μ * (t : ℂ))) • p_h t = p_star := hp_uniq hfp_t
      rw [← heq_star, smul_smul, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_smul]
    -- Step 1b: Prove `y_h =ᵐ r_h` from the internal-model ODE on `z1_h`:
    refine ⟨p_star, x_h, z_h, y_h, hpair_h, ?_⟩
    let z1_star : Z0 := (WithLp.ofLp p_star.2).1
    have hz1h_eq : ∀ {t : ℝ}, 0 ≤ t →
        (WithLp.ofLp (z_h t)).1 = Complex.exp (μ * (t : ℂ)) • z1_star := fun {t} ht ↦ by
      have h2 : z_h t = Complex.exp (μ * (t : ℂ)) • p_star.2 := congrArg Prod.snd (hph_exp ht)
      rw [h2]; rfl
    let e_h : ℝ → Y := fun t ↦ y_h t - r_h t
    have heh_l2 : MemL2Loc e_h := hpair_h.2.1
    -- Integral relation `G2 (∫_0^t e_h) = (∫_0^t exp(μ s) ds) • (μ • z1_star - G1 z1_star)`:
    have hint_rel : ∀ {t : ℝ}, 0 ≤ t →
        G2 (∫ s in Ioc 0 t, e_h s) =
          (∫ s in Ioc 0 t, Complex.exp (μ * (s : ℂ))) • (μ • z1_star - G1 z1_star) := by
      intro t ht
      have hode := generalObserver_fst_ode stab G1 G2 K1 K2 hpair_h.2 ht
      rw [hz1h_eq ht] at hode
      have hi_G1 : IntegrableOn (fun s ↦ G1 (WithLp.ofLp (z_h s)).1) (Ioc 0 t) volume :=
        (((G1.comp (WithLp.fstL 2 ℂ Z0 X)).continuous.comp_continuousOn hpair_h.2.2.1 |>.mono
          (Icc_subset_Ici_self : Icc 0 t ⊆ Ici 0)).integrableOn_compact
          isCompact_Icc).mono_set Ioc_subset_Icc_self
      have hi_G2 : IntegrableOn (fun s ↦ G2 (e_h s)) (Ioc 0 t) volume :=
        G2.integrable_comp (heh_l2.integrableOn ht)
      rw [integral_add hi_G1 hi_G2, G2.integral_comp_comm (heh_l2.integrableOn ht)] at hode
      have hG1_int : (∫ s in Ioc 0 t, G1 (WithLp.ofLp (z_h s)).1) =
          (∫ s in Ioc 0 t, Complex.exp (μ * (s : ℂ))) • G1 z1_star := by
        have hcongr : (∫ s in Ioc 0 t, G1 (WithLp.ofLp (z_h s)).1) =
            ∫ s in Ioc 0 t, Complex.exp (μ * (s : ℂ)) • G1 z1_star :=
          setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by
            rw [hz1h_eq hs.1.le, map_smul]
        rw [hcongr, integral_smul_const]
      rw [hG1_int] at hode
      have hlhs_exp : Complex.exp (μ * (t : ℂ)) • z1_star - z1_star =
          (∫ s in Ioc 0 t, Complex.exp (μ * (s : ℂ))) • (μ • z1_star) := by
        rw [smul_smul, mul_comm _ μ, exp_integral_Ioc_mul μ ht, sub_smul, one_smul]
      change Complex.exp (μ * (t : ℂ)) • z1_star - z1_star = _ at hode
      rw [hlhs_exp] at hode
      rw [smul_sub]
      exact eq_sub_of_add_eq' hode.symm
    -- Pick a small `t0 > 0` where `∫_0^{t0} exp(μ s) ds ≠ 0`:
    have hexp_cont : Continuous (fun s : ℝ ↦ Complex.exp (μ * (s : ℂ))) :=
      Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
    have hexp_avg := tendsto_average_right_zero hexp_cont.continuousOn
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero] at hexp_avg
    have hev_nz : ∀ᶠ h : ℝ in nhdsWithin 0 (Ioi 0),
        ∫ s in Ioc 0 h, Complex.exp (μ * (s : ℂ)) ≠ 0 := by
      have hball := (Metric.tendsto_nhds.mp hexp_avg) (1 / 2) (by norm_num)
      filter_upwards [hball, self_mem_nhdsWithin] with h hh _ hint_z
      rw [hint_z, smul_zero, dist_zero_left, norm_one] at hh
      linarith
    obtain ⟨t0, ht0_nz, ht0_pos⟩ := (hev_nz.and self_mem_nhdsWithin).exists
    let c0 : ℂ := ∫ s in Ioc 0 t0, Complex.exp (μ * (s : ℂ))
    have hmu_z1_zero : μ • z1_star - G1 z1_star = 0 := by
      have hrel0 := hint_rel (mem_Ioi.mp ht0_pos).le
      change G2 (∫ s in Ioc 0 t0, e_h s) = c0 • (μ • z1_star - G1 z1_star) at hrel0
      have hdiv : μ • z1_star - G1 z1_star = G2 (c0⁻¹ • ∫ s in Ioc 0 t0, e_h s) := by
        rw [map_smul, hrel0, smul_smul, inv_mul_cancel₀ ht0_nz, one_smul]
      have he0_zero : c0⁻¹ • (∫ s in Ioc 0 t0, e_h s) = 0 :=
        h_im k s_sgn hs_sq z1_star _ hdiv
      rw [hdiv, he0_zero, map_zero]
    have heh_int_zero : ∀ t : ℝ, 0 ≤ t → ∫ s in Ioc 0 t, e_h s = 0 := fun t ht ↦ by
      have hrel := hint_rel ht
      rw [hmu_z1_zero, smul_zero] at hrel
      rw [← hG2_inv (∫ s in Ioc 0 t, e_h s), hrel, map_zero]
    have heh_ae0 := ae_eq_zero_Ioi_of_integral_Ioc_eq_zero heh_l2 heh_int_zero
    filter_upwards [heh_ae0] with t ht
    exact sub_eq_zero.mp ht
  -- Step 2: Superpose the `2 * (q + 1)` harmonics for arbitrary sinusoidal signals:
  refine ⟨-ω' / 2, by linarith, ?_⟩
  intro x0 z0 a b θ φ y_ref w_dist x z y hp_tr hc_tr
  let d_pos : Fin (q + 1) → U_d := fun k ↦
    ((1 / 2 : ℂ) * Complex.exp ((φ k : ℂ) * Complex.I)) • b k
  let d_neg : Fin (q + 1) → U_d := fun k ↦
    ((1 / 2 : ℂ) * Complex.exp (-((φ k : ℂ) * Complex.I))) • b k
  let r_pos : Fin (q + 1) → Y := fun k ↦
    ((1 / 2 : ℂ) * Complex.exp ((θ k : ℂ) * Complex.I)) • a k
  let r_neg : Fin (q + 1) → Y := fun k ↦
    ((1 / 2 : ℂ) * Complex.exp (-((θ k : ℂ) * Complex.I))) • a k
  have hpos_ex := fun k : Fin (q + 1) ↦ hharmonic k 1 (by norm_num) (d_pos k) (r_pos k)
  have hneg_ex := fun k : Fin (q + 1) ↦ hharmonic k (-1) (by norm_num) (d_neg k) (r_neg k)
  let p_pos := fun k ↦ (hpos_ex k).choose
  let x_pos := fun k ↦ (hpos_ex k).choose_spec.choose
  let z_pos := fun k ↦ (hpos_ex k).choose_spec.choose_spec.choose
  let y_pos := fun k ↦ (hpos_ex k).choose_spec.choose_spec.choose_spec.choose
  have hspec_pos := fun k ↦ (hpos_ex k).choose_spec.choose_spec.choose_spec.choose_spec
  let p_neg := fun k ↦ (hneg_ex k).choose
  let x_neg := fun k ↦ (hneg_ex k).choose_spec.choose
  let z_neg := fun k ↦ (hneg_ex k).choose_spec.choose_spec.choose
  let y_neg := fun k ↦ (hneg_ex k).choose_spec.choose_spec.choose_spec.choose
  have hspec_neg := fun k ↦ (hneg_ex k).choose_spec.choose_spec.choose_spec.choose_spec
  have hsum_pos := IsCLPair.finset_sum (Finset.univ : Finset (Fin (q + 1)))
    (fun k _ ↦ (hspec_pos k).1)
  have hsum_neg := IsCLPair.finset_sum (Finset.univ : Finset (Fin (q + 1)))
    (fun k _ ↦ (hspec_neg k).1)
  have hsum_ss := hsum_pos.add hsum_neg
  have hw_eq : (fun t : ℝ ↦ (∑ k : Fin (q + 1),
        Complex.exp ((((1 * ω.freq k : ℝ) : ℂ) * Complex.I) * (t : ℂ)) • d_pos k) +
      ∑ k : Fin (q + 1),
        Complex.exp ((((-1 * ω.freq k : ℝ) : ℂ) * Complex.I) * (t : ℂ)) • d_neg k) = w_dist := by
    funext t
    dsimp only [w_dist, d_pos, d_neg]
    simp only [sinusoidalSignal_def]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [real_cos_smul_eq_half_exp (ω.freq k) t (φ k) (b k)]
    congr 2 <;> [congr 1; congr 1] <;> push_cast <;> ring
  have hr_eq : (fun t : ℝ ↦ (∑ k : Fin (q + 1),
        Complex.exp ((((1 * ω.freq k : ℝ) : ℂ) * Complex.I) * (t : ℂ)) • r_pos k) +
      ∑ k : Fin (q + 1),
        Complex.exp ((((-1 * ω.freq k : ℝ) : ℂ) * Complex.I) * (t : ℂ)) • r_neg k) = y_ref := by
    funext t
    dsimp only [y_ref, r_pos, r_neg]
    simp only [sinusoidalSignal_def]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [real_cos_smul_eq_half_exp (ω.freq k) t (θ k) (a k)]
    congr 2 <;> [congr 1; congr 1] <;> push_cast <;> ring
  rw [hw_eq, hr_eq] at hsum_ss
  let y_ss : ℝ → Y := fun t ↦ (∑ k : Fin (q + 1), y_pos k t) + ∑ k : Fin (q + 1), y_neg k t
  have hy_ss_ae : y_ss =ᵐ[volume.restrict (Ioi 0)] y_ref := by
    have hae_pos : ∀ᵐ t ∂(volume.restrict (Ioi 0)), ∀ k : Fin (q + 1),
        y_pos k t = Complex.exp ((((1 * ω.freq k : ℝ) : ℂ) * Complex.I) * (t : ℂ)) • r_pos k :=
      ae_all_iff.mpr fun k ↦ (hspec_pos k).2
    have hae_neg : ∀ᵐ t ∂(volume.restrict (Ioi 0)), ∀ k : Fin (q + 1),
        y_neg k t = Complex.exp ((((-1 * ω.freq k : ℝ) : ℂ) * Complex.I) * (t : ℂ)) • r_neg k :=
      ae_all_iff.mpr fun k ↦ (hspec_neg k).2
    filter_upwards [hae_pos, hae_neg] with t ht_pos ht_neg
    dsimp only [y_ss]
    rw [Finset.sum_congr rfl fun k _ ↦ ht_pos k, Finset.sum_congr rfl fun k _ ↦ ht_neg k]
    exact congrFun hr_eq t
  -- Step 3: Subtract steady state from `(x, z, y)` and bound unforced output error:
  have hpair_xy : IsCLPair plant' ctrl (x0, z0) w_dist y_ref x z y := ⟨hp_tr, hc_tr⟩
  have hdiff_pair := hpair_xy.sub hsum_ss
  simp only [sub_self] at hdiff_pair
  have hl2_tilde := unforced_closedLoop_output_expWeightedL2 cl' hM'_ge hω'_neg hb' hdiff_pair
  refine hl2_tilde.congr_ae ?_
  filter_upwards [hy_ss_ae] with t ht
  dsimp only [y_ss] at ht ⊢
  rw [ht]

/-- **Parts (b) & (c) — Robust output regulation for any exponentially stable closed loop**:
if `(i s ω_k I - G_1) z_0 = G_2 e_0 → e_0 = 0` (`s^2 = 1`) and `G2` admits a bounded left inverse
`G2_inv`, then for *any* plant `plant'` and closed-loop system `clPert` with `IsExponentiallyStable
clPert.semigroup`, all sinusoidal reference and disturbance trajectories achieve
`MemExpWeightedL2 α_tilde (fun t ↦ y t - y_ref t)`. -/
theorem generalObserver_robustRegulation {q : ℕ}
    {sys : RegularLinearSystem X U Y}
    (stab : FeedbackStabilizable sys)
    (ω : ExosystemFrequencies q)
    (G1 : Z0 →L[ℂ] Z0) (G2 : Y →L[ℂ] Z0) (G2_inv : Z0 →L[ℂ] Y)
    (hG2_inv : ∀ e : Y, G2_inv (G2 e) = e)
    (K1 : Z0 →L[ℂ] U) (K2 : X →L[ℂ] U)
    (h_im : ∀ (k : Fin (q + 1)) (s : ℝ), s ^ 2 = 1 →
      ∀ (z0 : Z0) (e0 : Y),
        (((s * ω.freq k : ℝ) : ℂ) * Complex.I) • z0 - G1 z0 = G2 e0 → e0 = 0)
    (plant' : PlantWithDisturbance X U U_d Y)
    (clPert : ClosedLoopRegulationSystem plant' (generalObserverController stab G1 G2 K1 K2))
    (hstab' : IsExponentiallyStable clPert.semigroup) :
    ∃ α_tilde : ℝ, 0 < α_tilde ∧
      ∀ (x0 : X) (z0 : GeneralObserverSpace Z0 X)
        (a : Fin (q + 1) → Y) (b : Fin (q + 1) → U_d)
        (θ φ : Fin (q + 1) → ℝ),
        let y_ref := sinusoidalSignal ω a θ
        let w_dist := sinusoidalSignal ω b φ
        ∀ (x : ℝ → X) (z : ℝ → GeneralObserverSpace Z0 X) (y : ℝ → Y),
          plant'.IsPlantTrajectory x0
            (fun t ↦ (generalObserverController stab G1 G2 K1 K2).outputOp (z t)) w_dist x y →
          (generalObserverController stab G1 G2 K1 K2).IsControllerTrajectory z0
            (fun t ↦ y t - y_ref t) z →
          MemExpWeightedL2 α_tilde (fun t ↦ y t - y_ref t) :=
  generalObserver_withOutputOp_robustRegulation stab ω G1 G2 G2_inv hG2_inv K1 K2
    (generalObserverController stab G1 G2 K1 K2).outputOp h_im plant' clPert hstab'

/-- **Full Solution of the Robust Output Regulation Problem (`SolvesRORP`)** for
`generalObserverController` with arbitrary output operator `K_out`, given closed-loop exponential
stability. -/
theorem generalObserver_withOutputOp_solvesRORP {q : ℕ}
    (plant : PlantWithDisturbance X U U_d Y)
    (stab : FeedbackStabilizable plant.toRegularLinearSystem)
    (ω : ExosystemFrequencies q)
    (G1 : Z0 →L[ℂ] Z0) (G2 : Y →L[ℂ] Z0) (G2_inv : Z0 →L[ℂ] Y)
    (hG2_inv : ∀ e : Y, G2_inv (G2 e) = e)
    (K1 : Z0 →L[ℂ] U) (K2 : X →L[ℂ] U)
    (K_out : GeneralObserverSpace Z0 X →L[ℂ] U)
    (h_im : ∀ (k : Fin (q + 1)) (s : ℝ), s ^ 2 = 1 →
      ∀ (z0 : Z0) (e0 : Y),
        (((s * ω.freq k : ℝ) : ℂ) * Complex.I) • z0 - G1 z0 = G2 e0 → e0 = 0)
    (cl : ClosedLoopRegulationSystem plant
      { generalObserverController stab G1 G2 K1 K2 with outputOp := K_out })
    (hstab_cl : IsExponentiallyStable cl.semigroup) :
    SolvesRORP plant
      { generalObserverController stab G1 G2 K1 K2 with outputOp := K_out } cl ω :=
  ⟨hstab_cl,
    generalObserver_withOutputOp_robustRegulation stab ω G1 G2 G2_inv hG2_inv K1 K2 K_out
      h_im plant cl hstab_cl,
    fun plant' cl' hstab' ↦
      generalObserver_withOutputOp_robustRegulation stab ω G1 G2 G2_inv hG2_inv K1 K2 K_out
        h_im plant' cl' hstab'⟩

/-- **Full Solution of the Robust Output Regulation Problem (`SolvesRORP`)** for
`generalObserverController` (`Theorem 3.2`). -/
theorem generalObserverController_solvesRORP {q : ℕ}
    (plant : PlantWithDisturbance X U U_d Y)
    (stab : FeedbackStabilizable plant.toRegularLinearSystem)
    (ω : ExosystemFrequencies q)
    (G1 : Z0 →L[ℂ] Z0) (G2 : Y →L[ℂ] Z0) (G2_inv : Z0 →L[ℂ] Y)
    (hG2_inv : ∀ e : Y, G2_inv (G2 e) = e)
    (B1 : U →L[ℂ] Z0) (HK : X →L[ℂ] Z0) (K1 : Z0 →L[ℂ] U)
    (h_sylv : ∀ (dx X_int : X) (U_int : U) (Y_int : Y),
      (∀ ω₀ : ℝ,
        stab.transferFunPKI ((ω₀ : ℂ) * Complex.I) dx =
          ((ω₀ : ℂ) * Complex.I) • stab.transferFunPKI ((ω₀ : ℂ) * Complex.I) X_int +
            stab.transferFunPK ((ω₀ : ℂ) * Complex.I) U_int - Y_int) →
      HK dx = G1 (HK X_int) + B1 U_int - G2 Y_int)
    (h_im : ∀ (k : Fin (q + 1)) (s : ℝ), s ^ 2 = 1 →
      ∀ (z0 : Z0) (e0 : Y),
        (((s * ω.freq k : ℝ) : ℂ) * Complex.I) • z0 - G1 z0 = G2 e0 → e0 = 0)
    (h_stab : IsExponentiallyStable
      (TauCeti.Semigroups.StronglyContinuousSemigroup.ofBounded
        ((G1 + B1.comp K1).restrictScalars ℝ))) :
    let K2 := stab.K0 + K1.comp HK
    let ctrl := generalObserverController stab G1 G2 K1 K2
    let cl := canonicalClosedLoop plant ctrl
    SolvesRORP plant ctrl cl ω := by
  intro K2 ctrl cl
  have hstab_cl : IsExponentiallyStable cl.semigroup :=
    generalObserverClosedLoop_isExponentiallyStable plant stab G1 G2 B1 HK K1 h_sylv h_stab
  refine ⟨hstab_cl,
    generalObserver_robustRegulation stab ω G1 G2 G2_inv hG2_inv K1 K2 h_im plant cl hstab_cl,
    fun plant' cl' hstab' ↦
      generalObserver_robustRegulation stab ω G1 G2 G2_inv hG2_inv K1 K2 h_im plant' cl' hstab'⟩

end RobustOutputRegulation

end Papers.arxiv_2203_09871
