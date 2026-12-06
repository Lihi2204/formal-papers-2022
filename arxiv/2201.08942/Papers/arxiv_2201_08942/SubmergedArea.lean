module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed A. Shabara, Ossama Abdelkhalik,
   "On The Dynamics Of Variable-Shape Wave Energy Converters", arXiv:2201.08942 (v2),
   https://arxiv.org/abs/2201.08942, DOI: https://doi.org/10.48550/arXiv.2201.08942. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2201_08942.SubmergedVolume

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Analysis.Calculus.MeanValue

/-!
# Submerged Surface Area Discretization for Spherical Variable-Shape WECs

Formalization of Subsection 4.2.2 of Mohamed A. Shabara and Ossama Abdelkhalik,
*On The Dynamics Of Variable-Shape Wave Energy Converters* (`arXiv:2201.08942v2`,
`bare_jrnl_new_sample4.tex`).

## Main declarations

- **Area Darboux sums, midpoint rule & zone integral**: `areaSupRadius`, `areaInfRadius`,
  `printedUpperAreaSum`, `upperSubmergedAreaSum`, `lowerSubmergedAreaSum`,
  `midpointSubmergedArea`, `submergedZoneAreaIntegral`.
- **Counterexample, integral sandwich, convergence, accuracy & Archimedes benchmarks**:
  `printedUpperAreaSum_undeformed_sphere`, `printed_eq88_undeformed_sphere_ne_surface_area`,
  `lowerSubmergedAreaSum_le_midpoint_le_upperSubmergedAreaSum`,
  `lowerSubmergedAreaSum_le_integral_le_upperSubmergedAreaSum`,
  `abs_midpointSubmergedArea_sub_integral_le_half_diff`,
  `tendsto_submergedAreaSum_diff_zero`, `exists_submergedAreaSum_diff_lt`,
  `submergedAreaSum_first_order_error`, `midpointSubmergedArea_second_order_error`,
  `submergedZoneAreaIntegral_undeformed_sphere`, `submergedArea_undeformed_sphere`,
  `submergedArea_undeformed_full_sphere`, `submergedArea_undeformed_hemisphere`.

## Source correspondence

From `bare_jrnl_new_sample4.tex` (`arXiv:2201.08942v2`):
- Eqs. (103)–(104): `areaSupRadius`, `areaInfRadius`.
- Eqs. (105)–(108): `printedUpperAreaSum`, `upperSubmergedAreaSum`, `lowerSubmergedAreaSum`,
  `midpointSubmergedArea`, `submergedZoneAreaIntegral`,
  `printed_eq88_undeformed_sphere_ne_surface_area`,
  `lowerSubmergedAreaSum_le_midpoint_le_upperSubmergedAreaSum`,
  `lowerSubmergedAreaSum_le_integral_le_upperSubmergedAreaSum`,
  `abs_midpointSubmergedArea_sub_integral_le_half_diff`,
  `tendsto_submergedAreaSum_diff_zero`, `submergedAreaSum_first_order_error`,
  `midpointSubmergedArea_second_order_error`, `submergedZoneAreaIntegral_undeformed_sphere`,
  `submergedArea_undeformed_sphere`.
-/

public section

namespace Papers.arxiv_2201_08942

open Matrix

private lemma area_sInf_image_Icc_le {f : ℝ → ℝ} {a b x : ℝ}
    (hf : ContinuousOn f (Set.Icc a b)) (hx : x ∈ Set.Icc a b) :
    sInf (f '' Set.Icc a b) ≤ f x :=
  csInf_le (isCompact_Icc.image_of_continuousOn hf).bddBelow ⟨x, hx, rfl⟩

private lemma area_le_sSup_image_Icc {f : ℝ → ℝ} {a b x : ℝ}
    (hf : ContinuousOn f (Set.Icc a b)) (hx : x ∈ Set.Icc a b) :
    f x ≤ sSup (f '' Set.Icc a b) :=
  le_csSup (isCompact_Icc.image_of_continuousOn hf).bddAbove ⟨x, hx, rfl⟩

private lemma area_sInf_image_Icc_nonneg {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hnonneg : ∀ x ∈ Set.Icc a b, 0 ≤ f x) : 0 ≤ sInf (f '' Set.Icc a b) :=
  le_csInf ((Set.nonempty_Icc.mpr hab).image f) fun _ ⟨x, hx, hy⟩ ↦ hy ▸ hnonneg x hx

private lemma area_image_Icc_eq_singleton {f : ℝ → ℝ} {a b c : ℝ} (hab : a ≤ b)
    (hconst : ∀ x ∈ Set.Icc a b, f x = c) : f '' Set.Icc a b = {c} := by
  ext y; exact ⟨fun ⟨x, hx, hy⟩ ↦ hy ▸ Set.mem_singleton_iff.mpr (hconst x hx),
    fun hy ↦ ⟨a, ⟨le_rfl, hab⟩, Set.mem_singleton_iff.mp hy ▸ hconst a ⟨le_rfl, hab⟩⟩⟩

private lemma area_slice_Icc_subset {n : ℕ} {φ_top : ℝ} {φ_part : Fin (n + 1) → ℝ}
    (hmono : Monotone φ_part) (h0 : φ_part 0 = φ_top) (hlast : φ_part (Fin.last n) = Real.pi)
    (i : Fin n) : Set.Icc (φ_part i.castSucc) (φ_part i.succ) ⊆ Set.Icc φ_top Real.pi :=
  Set.Icc_subset_Icc (h0 ▸ hmono (Fin.zero_le i.castSucc)) (hlast ▸ hmono (Fin.le_last i.succ))

section SubmergedArea


/-- Supremum radial distance `\bar{R}_i = \sup_{φ ∈ [φ_{i-1}, φ_i]} ‖r_{dms}(φ)‖`. -/
noncomputable def areaSupRadius {n : ℕ} (r_dms : ℝ → Fin 3 → ℝ) (φ_part : Fin (n + 1) → ℝ)
    (i : Fin n) : ℝ :=
  sSup ((fun φ ↦ Real.sqrt (dotProduct (r_dms φ) (r_dms φ))) ''
    Set.Icc (φ_part i.castSucc) (φ_part i.succ))

theorem areaSupRadius_def {n : ℕ} (r_dms : ℝ → Fin 3 → ℝ) (φ_part : Fin (n + 1) → ℝ)
    (i : Fin n) :
    areaSupRadius r_dms φ_part i =
      sSup ((fun φ ↦ Real.sqrt (dotProduct (r_dms φ) (r_dms φ))) ''
        Set.Icc (φ_part i.castSucc) (φ_part i.succ))  := by rfl

/-- Infimum radial distance `\bar{r}_i = \inf_{φ ∈ [φ_{i-1}, φ_i]} ‖r_{dms}(φ)‖`. -/
noncomputable def areaInfRadius {n : ℕ} (r_dms : ℝ → Fin 3 → ℝ) (φ_part : Fin (n + 1) → ℝ)
    (i : Fin n) : ℝ :=
  sInf ((fun φ ↦ Real.sqrt (dotProduct (r_dms φ) (r_dms φ))) ''
    Set.Icc (φ_part i.castSucc) (φ_part i.succ))

theorem areaInfRadius_def {n : ℕ} (r_dms : ℝ → Fin 3 → ℝ) (φ_part : Fin (n + 1) → ℝ)
    (i : Fin n) :
    areaInfRadius r_dms φ_part i =
      sInf ((fun φ ↦ Real.sqrt (dotProduct (r_dms φ) (r_dms φ))) ''
        Set.Icc (φ_part i.castSucc) (φ_part i.succ))  := by rfl

/-- Quadratic-in-radius upper surface area sum `∑ 2 π \bar{R}_i^2 Δh_i`. -/
noncomputable def printedUpperAreaSum {n : ℕ} (r_dms : ℝ → Fin 3 → ℝ)
    (φ_part : Fin (n + 1) → ℝ) : ℝ :=
  ∑ i : Fin n, 2 * Real.pi * areaSupRadius r_dms φ_part i ^ 2 *
    diskHeight (fun φ ↦ r_dms φ 2) φ_part i

theorem printedUpperAreaSum_def {n : ℕ} (r_dms : ℝ → Fin 3 → ℝ) (φ_part : Fin (n + 1) → ℝ) :
    printedUpperAreaSum r_dms φ_part =
      ∑ i : Fin n, 2 * Real.pi * areaSupRadius r_dms φ_part i ^ 2 *
        diskHeight (fun φ ↦ r_dms φ 2) φ_part i  := by rfl

/-- Repaired linear-in-radius upper Darboux surface area sum `∑ 2 π \bar{R}_i Δh_i`. -/
noncomputable def upperSubmergedAreaSum {n : ℕ} (r_dms : ℝ → Fin 3 → ℝ)
    (φ_part : Fin (n + 1) → ℝ) : ℝ :=
  ∑ i : Fin n, 2 * Real.pi * areaSupRadius r_dms φ_part i *
    diskHeight (fun φ ↦ r_dms φ 2) φ_part i

theorem upperSubmergedAreaSum_def {n : ℕ} (r_dms : ℝ → Fin 3 → ℝ) (φ_part : Fin (n + 1) → ℝ) :
    upperSubmergedAreaSum r_dms φ_part =
      ∑ i : Fin n, 2 * Real.pi * areaSupRadius r_dms φ_part i *
        diskHeight (fun φ ↦ r_dms φ 2) φ_part i  := by rfl

/-- Repaired linear-in-radius lower Darboux surface area sum `∑ 2 π \bar{r}_i Δh_i`. -/
noncomputable def lowerSubmergedAreaSum {n : ℕ} (r_dms : ℝ → Fin 3 → ℝ)
    (φ_part : Fin (n + 1) → ℝ) : ℝ :=
  ∑ i : Fin n, 2 * Real.pi * areaInfRadius r_dms φ_part i *
    diskHeight (fun φ ↦ r_dms φ 2) φ_part i

theorem lowerSubmergedAreaSum_def {n : ℕ} (r_dms : ℝ → Fin 3 → ℝ) (φ_part : Fin (n + 1) → ℝ) :
    lowerSubmergedAreaSum r_dms φ_part =
      ∑ i : Fin n, 2 * Real.pi * areaInfRadius r_dms φ_part i *
        diskHeight (fun φ ↦ r_dms φ 2) φ_part i  := by rfl

/-- Midpoint surface area approximation `(U_A + L_A) / 2`. -/
noncomputable def midpointSubmergedArea {n : ℕ} (r_dms : ℝ → Fin 3 → ℝ)
    (φ_part : Fin (n + 1) → ℝ) : ℝ :=
  (upperSubmergedAreaSum r_dms φ_part + lowerSubmergedAreaSum r_dms φ_part) / 2

theorem midpointSubmergedArea_def {n : ℕ} (r_dms : ℝ → Fin 3 → ℝ) (φ_part : Fin (n + 1) → ℝ) :
    midpointSubmergedArea r_dms φ_part =
      (upperSubmergedAreaSum r_dms φ_part + lowerSubmergedAreaSum r_dms φ_part) / 2  := by rfl

/-- Submerged spherical-zone area integral `∫_{φ_top}^π 2 π ‖r_{dms}(φ)‖ (-r_{dms_3}'(φ)) dφ`. -/
noncomputable def submergedZoneAreaIntegral (r_dms : ℝ → Fin 3 → ℝ) (φ_top : ℝ) : ℝ :=
  ∫ φ in φ_top..Real.pi,
    2 * Real.pi * Real.sqrt (dotProduct (r_dms φ) (r_dms φ)) * (-deriv (fun ψ ↦ r_dms ψ 2) φ)

theorem submergedZoneAreaIntegral_def (r_dms : ℝ → Fin 3 → ℝ) :
    submergedZoneAreaIntegral r_dms = fun φ_top ↦
      ∫ φ in φ_top..Real.pi,
        2 * Real.pi * Real.sqrt (dotProduct (r_dms φ) (r_dms φ)) *
          (-deriv (fun ψ ↦ r_dms ψ 2) φ)  := by rfl

@[simp, grind =] theorem submergedZoneAreaIntegral_apply (r_dms : ℝ → Fin 3 → ℝ) (φ_top : ℝ) :
    submergedZoneAreaIntegral r_dms φ_top =
      ∫ φ in φ_top..Real.pi,
        2 * Real.pi * Real.sqrt (dotProduct (r_dms φ) (r_dms φ)) *
          (-deriv (fun ψ ↦ r_dms ψ 2) φ)  := by rfl

private lemma undeformed_sphere_norm_eq {r : ℝ} (hr : 0 ≤ r) (φ : ℝ) :
    let v : Fin 3 → ℝ := ![r * Real.sin φ, 0, r * Real.cos φ]
    Real.sqrt (dotProduct v v) = r := by
  intro v
  have hdot : dotProduct v v = r ^ 2 := by
    simp only [v, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two]
    calc r * Real.sin φ * (r * Real.sin φ) + 0 * 0 + r * Real.cos φ * (r * Real.cos φ)
        = r ^ 2 * (Real.sin φ ^ 2 + Real.cos φ ^ 2) := by ring
      _ = r ^ 2 := by rw [Real.sin_sq_add_cos_sq, mul_one]
  rw [hdot, Real.sqrt_sq hr]

private lemma continuousOn_vecNorm {φ_top : ℝ} {r_dms : ℝ → Fin 3 → ℝ}
    (hcont : ContinuousOn r_dms (Set.Icc φ_top Real.pi)) :
    ContinuousOn (fun φ ↦ Real.sqrt (dotProduct (r_dms φ) (r_dms φ)))
      (Set.Icc φ_top Real.pi) := by
  have hc : ∀ a : Fin 3, ContinuousOn (fun φ ↦ r_dms φ a) (Set.Icc φ_top Real.pi) :=
    fun a ↦ (continuous_apply a).comp_continuousOn hcont
  have hdot : ContinuousOn (fun φ ↦ dotProduct (r_dms φ) (r_dms φ))
      (Set.Icc φ_top Real.pi) := by
    have heq : (fun φ ↦ dotProduct (r_dms φ) (r_dms φ)) =
        fun φ ↦ r_dms φ 0 * r_dms φ 0 + (r_dms φ 1 * r_dms φ 1 + r_dms φ 2 * r_dms φ 2) := by
      ext φ; simp [dotProduct, Fin.sum_univ_three]; ring
    rw [heq]; exact ((hc 0).mul (hc 0)).add (((hc 1).mul (hc 1)).add ((hc 2).mul (hc 2)))
  exact hdot.sqrt

/-- Exact evaluation of `printedUpperAreaSum` on an undeformed sphere of radius `r ≥ 0`
for any monotone partition of `[φ_top, π]`. -/
theorem printedUpperAreaSum_undeformed_sphere {n : ℕ} {r φ_top : ℝ} {φ_part : Fin (n + 1) → ℝ}
    (hr : 0 ≤ r) (hmono : Monotone φ_part) (h0 : φ_part 0 = φ_top)
    (hlast : φ_part (Fin.last n) = Real.pi) :
    printedUpperAreaSum (fun φ ↦ ![r * Real.sin φ, 0, r * Real.cos φ]) φ_part =
      2 * Real.pi * r ^ 3 * (Real.cos φ_top + 1) := by
  let r_dms : ℝ → Fin 3 → ℝ := fun φ ↦ ![r * Real.sin φ, 0, r * Real.cos φ]
  have hsup : ∀ i : Fin n, areaSupRadius r_dms φ_part i = r := fun i ↦ by
    rw [areaSupRadius, area_image_Icc_eq_singleton (hmono (Fin.castSucc_le_succ i))
      fun φ _ ↦ undeformed_sphere_norm_eq hr φ, csSup_singleton]
  rw [printedUpperAreaSum]
  have hcongr : ∑ i : Fin n, 2 * Real.pi * areaSupRadius r_dms φ_part i ^ 2 *
      diskHeight (fun φ ↦ r_dms φ 2) φ_part i =
      2 * Real.pi * r ^ 2 * ∑ i : Fin n, diskHeight (fun φ ↦ r_dms φ 2) φ_part i := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by rw [hsup i]
  rw [hcongr, sum_diskHeight_eq, h0, hlast]; simp [r_dms, Real.cos_pi]; ring

/-- Counterexample showing that the quadratic-in-radius sum `2 π \bar{R}_i^2 Δh_i` evaluates on the
full undeformed sphere of radius `r = 2` to `4 π r^3 = 32 π ≠ 16 π = 4 π r^2`. -/
theorem printed_eq88_undeformed_sphere_ne_surface_area {n : ℕ} (hn : 1 ≤ n) :
    let r : ℝ := 2
    let r_dms : ℝ → Fin 3 → ℝ := fun φ ↦ ![r * Real.sin φ, 0, r * Real.cos φ]
    let φ_part : Fin (n + 1) → ℝ := uniformColatitudePart 0 n
    printedUpperAreaSum r_dms φ_part = 4 * Real.pi * r ^ 3 ∧
      printedUpperAreaSum r_dms φ_part = 32 * Real.pi ∧
      printedUpperAreaSum r_dms φ_part ≠ 4 * Real.pi * r ^ 2 ∧
      4 * Real.pi * r ^ 2 = 16 * Real.pi := by
  dsimp only
  have hval : printedUpperAreaSum (fun φ ↦ ![2 * Real.sin φ, 0, 2 * Real.cos φ])
      (uniformColatitudePart 0 n) = 32 * Real.pi := by
    rw [printedUpperAreaSum_undeformed_sphere (by norm_num)
      (uniformColatitudePart_monotone Real.pi_pos.le n) (uniformColatitudePart_zero 0 n)
      (uniformColatitudePart_last 0 hn), Real.cos_zero]; ring
  refine ⟨by rw [hval]; ring, hval, ?_, by ring⟩
  rw [hval]; intro heq
  have : (32 : ℝ) * Real.pi = 16 * Real.pi := by linarith
  nlinarith [Real.pi_pos]

/-- Ordering `0 ≤ L_A ≤ A_{mid} ≤ U_A` for the repaired linear-in-radius surface area Darboux
sums. -/
theorem lowerSubmergedAreaSum_le_midpoint_le_upperSubmergedAreaSum {n : ℕ} {φ_top : ℝ}
    {r_dms : ℝ → Fin 3 → ℝ} {φ_part : Fin (n + 1) → ℝ}
    (hmono : Monotone φ_part) (h0 : φ_part 0 = φ_top) (hlast : φ_part (Fin.last n) = Real.pi)
    (hcont : ContinuousOn r_dms (Set.Icc φ_top Real.pi))
    (hr3_anti : AntitoneOn (fun φ ↦ r_dms φ 2) (Set.Icc φ_top Real.pi)) :
    0 ≤ lowerSubmergedAreaSum r_dms φ_part ∧
      lowerSubmergedAreaSum r_dms φ_part ≤ midpointSubmergedArea r_dms φ_part ∧
      midpointSubmergedArea r_dms φ_part ≤ upperSubmergedAreaSum r_dms φ_part := by
  have hnorm_cont := continuousOn_vecNorm hcont
  have hL_nonneg : 0 ≤ lowerSubmergedAreaSum r_dms φ_part := Finset.sum_nonneg fun i _ ↦
    mul_nonneg (mul_nonneg (by positivity)
      (area_sInf_image_Icc_nonneg (hmono (Fin.castSucc_le_succ i)) fun φ _ ↦ Real.sqrt_nonneg _))
      (diskHeight_nonneg hmono h0 hlast hr3_anti i)
  have hLU : lowerSubmergedAreaSum r_dms φ_part ≤ upperSubmergedAreaSum r_dms φ_part :=
    Finset.sum_le_sum fun i _ ↦ by
      have hab := hmono (Fin.castSucc_le_succ i)
      have hsub := area_slice_Icc_subset hmono h0 hlast i
      have hle := (area_sInf_image_Icc_le (f := fun φ ↦ Real.sqrt (dotProduct (r_dms φ) (r_dms φ)))
          (hnorm_cont.mono hsub) ⟨le_rfl, hab⟩).trans
        (area_le_sSup_image_Icc (f := fun φ ↦ Real.sqrt (dotProduct (r_dms φ) (r_dms φ)))
          (hnorm_cont.mono hsub) ⟨le_rfl, hab⟩)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle (by positivity))
        (diskHeight_nonneg hmono h0 hlast hr3_anti i)
  exact ⟨hL_nonneg, by rw [midpointSubmergedArea]; linarith,
    by rw [midpointSubmergedArea]; linarith⟩

/-- Convergence `U_A - L_A → 0` as `n → ∞` along uniform colatitude partitions for the repaired
linear-in-radius surface area Darboux sums. -/
theorem tendsto_submergedAreaSum_diff_zero {φ_top : ℝ} {r_dms : ℝ → Fin 3 → ℝ}
    (hφ : φ_top ≤ Real.pi) (hcont : ContinuousOn r_dms (Set.Icc φ_top Real.pi))
    (hr3_anti : AntitoneOn (fun φ ↦ r_dms φ 2) (Set.Icc φ_top Real.pi)) :
    Filter.Tendsto (fun n ↦
        upperSubmergedAreaSum r_dms (uniformColatitudePart φ_top n) -
        lowerSubmergedAreaSum r_dms (uniformColatitudePart φ_top n))
      Filter.atTop (nhds 0) := by
  have ht := tendsto_darboux_diff_zero (2 * Real.pi) (by positivity) hφ
    (continuousOn_vecNorm hcont) hr3_anti
  refine ht.congr fun n ↦ ?_
  simp only [upperSubmergedAreaSum, lowerSubmergedAreaSum, areaSupRadius, areaInfRadius,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- For every tolerance `ε_A > 0`, sufficiently fine uniform colatitude partitions satisfy
`U_A - L_A < ε_A`. -/
theorem exists_submergedAreaSum_diff_lt {φ_top : ℝ} {r_dms : ℝ → Fin 3 → ℝ}
    (hφ : φ_top ≤ Real.pi) (hcont : ContinuousOn r_dms (Set.Icc φ_top Real.pi))
    (hr3_anti : AntitoneOn (fun φ ↦ r_dms φ 2) (Set.Icc φ_top Real.pi))
    {ε_A : ℝ} (hε : 0 < ε_A) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀,
      upperSubmergedAreaSum r_dms (uniformColatitudePart φ_top n) -
        lowerSubmergedAreaSum r_dms (uniformColatitudePart φ_top n) < ε_A := by
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp
    (tendsto_submergedAreaSum_diff_zero hφ hcont hr3_anti) ε_A hε
  refine ⟨N₀, fun n hn ↦ ?_⟩
  have hd := hN₀ n hn
  rw [Real.dist_eq, sub_zero] at hd
  exact (le_abs_self _).trans_lt hd

/-- Exact evaluation `2 π r^2 (\cos φ_top + 1)` of `submergedZoneAreaIntegral` on an undeformed
sphere of radius `r ≥ 0`. -/
theorem submergedZoneAreaIntegral_undeformed_sphere {r : ℝ} (hr : 0 ≤ r) (φ_top : ℝ) :
    submergedZoneAreaIntegral (fun φ ↦ ![r * Real.sin φ, 0, r * Real.cos φ]) φ_top =
      2 * Real.pi * r ^ 2 * (Real.cos φ_top + 1) := by
  rw [submergedZoneAreaIntegral_apply]
  have heq : (∫ φ in φ_top..Real.pi,
      2 * Real.pi * Real.sqrt (dotProduct ![r * Real.sin φ, 0, r * Real.cos φ]
        ![r * Real.sin φ, 0, r * Real.cos φ]) *
        (-deriv (fun ψ ↦ (![r * Real.sin ψ, 0, r * Real.cos ψ] : Fin 3 → ℝ) 2) φ)) =
      ∫ φ in φ_top..Real.pi, 2 * Real.pi * r ^ 2 * Real.sin φ :=
    intervalIntegral.integral_congr fun φ _ ↦ by
      have hd : deriv (fun ψ ↦ (![r * Real.sin ψ, 0, r * Real.cos ψ] : Fin 3 → ℝ) 2) φ =
          -r * Real.sin φ := by
        change deriv (fun ψ ↦ r * Real.cos ψ) φ = -r * Real.sin φ
        rw [((Real.hasDerivAt_cos φ).const_mul r).deriv]; ring
      rw [undeformed_sphere_norm_eq hr φ, hd]; ring
  have hF : ∀ φ ∈ Set.uIcc φ_top Real.pi, HasDerivAt (fun x ↦ -2 * Real.pi * r ^ 2 * Real.cos x)
      (2 * Real.pi * r ^ 2 * Real.sin φ) φ := fun φ _ ↦
    ((Real.hasDerivAt_cos φ).const_mul (-2 * Real.pi * r ^ 2)).congr_deriv (by ring)
  rw [heq, intervalIntegral.integral_eq_sub_of_hasDerivAt hF
    ((continuous_const.mul Real.continuous_sin).intervalIntegrable _ _), Real.cos_pi]; ring

private lemma area_deriv_eq_derivWithin_Ioo {φ_top φ : ℝ} {z : ℝ → ℝ} (hφ_lt : φ_top < Real.pi)
    (hz_cd : ContDiffOn ℝ 1 z (Set.Icc φ_top Real.pi)) (h_oo : φ ∈ Set.Ioo φ_top Real.pi) :
    deriv z φ = derivWithin z (Set.Icc φ_top Real.pi) φ :=
  ((hz_cd.differentiableOn one_ne_zero φ (Set.Ioo_subset_Icc_self h_oo)).differentiableAt
    (Icc_mem_nhds h_oo.1 h_oo.2)).hasDerivAt.hasDerivWithinAt.derivWithin
    (uniqueDiffOn_Icc hφ_lt φ (Set.Ioo_subset_Icc_self h_oo)) |>.symm

private lemma area_iInt {u v : ℝ} {F : ℝ → ℝ} (huv : u ≤ v) (hF : ContinuousOn F (Set.Icc u v)) :
    IntervalIntegrable F MeasureTheory.volume u v := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le huv]
  exact hF.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self

private lemma area_integral_neg_derivWithin_eq_diskHeight {n : ℕ} {φ_top : ℝ} {z : ℝ → ℝ}
    {φ_part : Fin (n + 1) → ℝ} (hφ_lt : φ_top < Real.pi) (hmono : Monotone φ_part)
    (h0 : φ_part 0 = φ_top) (hlast : φ_part (Fin.last n) = Real.pi)
    (hz_cd : ContDiffOn ℝ 1 z (Set.Icc φ_top Real.pi)) (i : Fin n) :
    ∫ φ in φ_part i.castSucc..φ_part i.succ, (-derivWithin z (Set.Icc φ_top Real.pi) φ) =
      diskHeight z φ_part i := by
  let u := φ_part i.castSucc; let v := φ_part i.succ
  have huv : u ≤ v := hmono (Fin.castSucc_le_succ i)
  have hsub := area_slice_Icc_subset hmono h0 hlast i
  let dz := derivWithin z (Set.Icc φ_top Real.pi)
  have hint := area_iInt huv ((hz_cd.continuousOn_derivWithin (uniqueDiffOn_Icc hφ_lt)
    le_rfl).mono hsub).neg
  have hderiv : ∀ φ ∈ Set.Ioo u v, HasDerivAt (fun x ↦ -z x) (-dz φ) φ := fun φ hφ_ab ↦ by
    have h_oo : φ ∈ Set.Ioo φ_top Real.pi := ⟨lt_of_le_of_lt (hsub ⟨le_rfl, huv⟩).1 hφ_ab.1,
      lt_of_lt_of_le hφ_ab.2 (hsub ⟨huv, le_rfl⟩).2⟩
    have hd := ((hz_cd.differentiableOn one_ne_zero φ
      (Set.Ioo_subset_Icc_self h_oo)).differentiableAt (Icc_mem_nhds h_oo.1 h_oo.2)).hasDerivAt
    rw [show dz φ = deriv z φ from (area_deriv_eq_derivWithin_Ioo hφ_lt hz_cd h_oo).symm]
    exact (hd.deriv ▸ hd).neg
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le huv
    (hz_cd.continuousOn.mono hsub).neg hderiv hint, diskHeight_apply]
  simp only [Pi.neg_apply, u, v]; ring

private lemma submergedZoneAreaIntegral_eq_slice_sum {n : ℕ} {φ_top : ℝ}
    {r_dms : ℝ → Fin 3 → ℝ} {φ_part : Fin (n + 1) → ℝ} (hφ_lt : φ_top < Real.pi)
    (hmono : Monotone φ_part) (h0 : φ_part 0 = φ_top) (hlast : φ_part (Fin.last n) = Real.pi)
    (hg_cont : ContinuousOn (fun φ ↦ Real.sqrt (dotProduct (r_dms φ) (r_dms φ)))
      (Set.Icc φ_top Real.pi))
    (hz_cd : ContDiffOn ℝ 1 (fun φ ↦ r_dms φ 2) (Set.Icc φ_top Real.pi)) :
    submergedZoneAreaIntegral r_dms φ_top =
      ∑ i : Fin n, ∫ φ in φ_part i.castSucc..φ_part i.succ,
        2 * Real.pi * Real.sqrt (dotProduct (r_dms φ) (r_dms φ)) *
          (-derivWithin (fun ψ ↦ r_dms ψ 2) (Set.Icc φ_top Real.pi) φ) := by
  let g := fun φ ↦ Real.sqrt (dotProduct (r_dms φ) (r_dms φ))
  let dz := derivWithin (fun ψ ↦ r_dms ψ 2) (Set.Icc φ_top Real.pi)
  have hdz_cont := hz_cd.continuousOn_derivWithin (uniqueDiffOn_Icc hφ_lt) le_rfl
  have hae : (∫ φ in φ_top..Real.pi, 2 * Real.pi * g φ * (-deriv (fun ψ ↦ r_dms ψ 2) φ)) =
      ∫ φ in φ_top..Real.pi, 2 * Real.pi * g φ * (-dz φ) := by
    refine intervalIntegral.integral_congr_ae (MeasureTheory.ae_iff.mpr ?_)
    refine MeasureTheory.measure_mono_null (fun φ hbad ↦ ?_)
      (MeasureTheory.measure_singleton Real.pi)
    by_contra hneb; apply hbad; intro hmem; rw [Set.uIoc_of_le hφ_lt.le] at hmem
    rw [area_deriv_eq_derivWithin_Ioo hφ_lt hz_cd ⟨hmem.1, lt_of_le_of_ne hmem.2 hneb⟩]
  let a : ℕ → ℝ := fun k ↦ if hk : k ≤ n then φ_part ⟨k, Nat.lt_succ_of_le hk⟩ else Real.pi
  have hsum := intervalIntegral.sum_integral_adjacent_intervals (μ := MeasureTheory.volume)
    (a := a) (n := n) (f := fun φ ↦ 2 * Real.pi * g φ * (-dz φ)) fun k hk ↦ by
      have hak : a k ≤ a (k + 1) := by
        simpa [a, hk.le, Nat.succ_le_of_lt hk] using
          hmono (by simp : (⟨k, Nat.lt_succ_of_lt hk⟩ : Fin (n + 1)) ≤ ⟨k + 1, _⟩)
      refine (((continuousOn_const.mul hg_cont).mul hdz_cont.neg).mono ?_).intervalIntegrable
      rw [Set.uIcc_of_le hak]
      simpa [a, hk.le, Nat.succ_le_of_lt hk, Fin.castSucc, Fin.succ] using
        area_slice_Icc_subset hmono h0 hlast ⟨k, hk⟩
  have hslice : (∑ i : Fin n, ∫ φ in φ_part i.castSucc..φ_part i.succ, 2 * Real.pi * g φ * (-dz φ))
      = ∑ k ∈ Finset.range n, ∫ x in a k..a (k + 1), 2 * Real.pi * g x * (-dz x) := by
    rw [← Fin.sum_univ_eq_sum_range (fun k ↦ ∫ x in a k..a (k + 1), 2 * Real.pi * g x * (-dz x))]
    exact Finset.sum_congr rfl fun i _ ↦ by
      simp only [a, i.isLt.le, ↓reduceDIte, Nat.succ_le_of_lt i.isLt]; rfl
  rw [submergedZoneAreaIntegral_apply, hae, hslice, hsum]
  simp [a, show (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) = Fin.last n from rfl, h0, hlast]

/-- Darboux sandwich `L_A ≤ submergedZoneAreaIntegral ≤ U_A` for the repaired linear-in-radius
surface area sums along any monotone partition of `[φ_top, π]`. -/
theorem lowerSubmergedAreaSum_le_integral_le_upperSubmergedAreaSum {n : ℕ} {φ_top : ℝ}
    {r_dms : ℝ → Fin 3 → ℝ} {φ_part : Fin (n + 1) → ℝ} (hφ : φ_top ≤ Real.pi)
    (hmono : Monotone φ_part) (h0 : φ_part 0 = φ_top) (hlast : φ_part (Fin.last n) = Real.pi)
    (hcont : ContinuousOn r_dms (Set.Icc φ_top Real.pi))
    (hr3_cd : ContDiffOn ℝ 1 (fun φ ↦ r_dms φ 2) (Set.Icc φ_top Real.pi))
    (hr3_anti : AntitoneOn (fun φ ↦ r_dms φ 2) (Set.Icc φ_top Real.pi)) :
    lowerSubmergedAreaSum r_dms φ_part ≤ submergedZoneAreaIntegral r_dms φ_top ∧
      submergedZoneAreaIntegral r_dms φ_top ≤ upperSubmergedAreaSum r_dms φ_part := by
  rcases eq_or_lt_of_le hφ with rfl | hφ_lt
  · have hall : ∀ k : Fin (n + 1), φ_part k = Real.pi := fun k ↦
      le_antisymm (hlast ▸ hmono (Fin.le_last k)) (h0 ▸ hmono (Fin.zero_le k))
    simp [lowerSubmergedAreaSum, upperSubmergedAreaSum, hall]
  · let g := fun φ ↦ Real.sqrt (dotProduct (r_dms φ) (r_dms φ))
    let dz := derivWithin (fun ψ ↦ r_dms ψ 2) (Set.Icc φ_top Real.pi)
    have hg_cont := continuousOn_vecNorm hcont
    have hdz_cont := hr3_cd.continuousOn_derivWithin (uniqueDiffOn_Icc hφ_lt) le_rfl
    have hbounds : ∀ i : Fin n,
        2 * Real.pi * areaInfRadius r_dms φ_part i * diskHeight (fun φ ↦ r_dms φ 2) φ_part i ≤
          ∫ φ in φ_part i.castSucc..φ_part i.succ, 2 * Real.pi * g φ * (-dz φ) ∧
        ∫ φ in φ_part i.castSucc..φ_part i.succ, 2 * Real.pi * g φ * (-dz φ) ≤
          2 * Real.pi * areaSupRadius r_dms φ_part i * diskHeight (fun φ ↦ r_dms φ 2) φ_part i := by
      intro i; let u := φ_part i.castSucc; let v := φ_part i.succ
      have huv : u ≤ v := hmono (Fin.castSucc_le_succ i)
      have hsub := area_slice_Icc_subset hmono h0 hlast i
      have hint_mid := area_iInt (F := fun φ ↦ 2 * Real.pi * g φ * (-dz φ)) huv
        ((continuousOn_const.mul (hg_cont.mono hsub)).mul (hdz_cont.mono hsub).neg)
      have hci : ∀ c : ℝ, IntervalIntegrable (fun φ ↦ 2 * Real.pi * c * (-dz φ))
          MeasureTheory.volume u v := fun c ↦
        area_iInt huv (continuousOn_const.mul (hdz_cont.mono hsub).neg)
      have hftc := area_integral_neg_derivWithin_eq_diskHeight hφ_lt hmono h0 hlast hr3_cd i
      have hlow := intervalIntegral.integral_mono_on huv (hci (areaInfRadius r_dms φ_part i))
        hint_mid fun φ hφ_ab ↦ mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (area_sInf_image_Icc_le (hg_cont.mono hsub) hφ_ab)
            (by positivity)) (neg_nonneg.mpr hr3_anti.derivWithin_nonpos)
      have hup := intervalIntegral.integral_mono_on huv hint_mid
        (hci (areaSupRadius r_dms φ_part i)) fun φ hφ_ab ↦ mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (area_le_sSup_image_Icc (hg_cont.mono hsub) hφ_ab)
            (by positivity)) (neg_nonneg.mpr hr3_anti.derivWithin_nonpos)
      rw [intervalIntegral.integral_const_mul, hftc] at hlow hup; exact ⟨hlow, hup⟩
    rw [submergedZoneAreaIntegral_eq_slice_sum hφ_lt hmono h0 hlast hg_cont hr3_cd,
      lowerSubmergedAreaSum_def, upperSubmergedAreaSum_def]
    exact ⟨Finset.sum_le_sum fun i _ ↦ (hbounds i).1, Finset.sum_le_sum fun i _ ↦ (hbounds i).2⟩

/-- Midpoint error-halving bound against `submergedZoneAreaIntegral`:
`|midpointSubmergedArea - submergedZoneAreaIntegral| ≤ (U_A - L_A) / 2`. -/
theorem abs_midpointSubmergedArea_sub_integral_le_half_diff {n : ℕ} {φ_top : ℝ}
    {r_dms : ℝ → Fin 3 → ℝ} {φ_part : Fin (n + 1) → ℝ} (hφ : φ_top ≤ Real.pi)
    (hmono : Monotone φ_part) (h0 : φ_part 0 = φ_top) (hlast : φ_part (Fin.last n) = Real.pi)
    (hcont : ContinuousOn r_dms (Set.Icc φ_top Real.pi))
    (hr3_cd : ContDiffOn ℝ 1 (fun φ ↦ r_dms φ 2) (Set.Icc φ_top Real.pi))
    (hr3_anti : AntitoneOn (fun φ ↦ r_dms φ 2) (Set.Icc φ_top Real.pi)) :
    |midpointSubmergedArea r_dms φ_part - submergedZoneAreaIntegral r_dms φ_top| ≤
      (upperSubmergedAreaSum r_dms φ_part - lowerSubmergedAreaSum r_dms φ_part) / 2 := by
  obtain ⟨hL, hU⟩ := lowerSubmergedAreaSum_le_integral_le_upperSubmergedAreaSum hφ hmono h0 hlast
    hcont hr3_cd hr3_anti
  rw [midpointSubmergedArea_def, abs_le]; constructor <;> linarith

/-- First-order `O(1/n)` accuracy of `upperSubmergedAreaSum` and `lowerSubmergedAreaSum` on uniform
colatitude partitions for profiles with `L`-Lipschitz radial norm on `[φ_top, π]`. -/
theorem submergedAreaSum_first_order_error {n : ℕ} {φ_top L : ℝ} {r_dms : ℝ → Fin 3 → ℝ}
    (hφ : φ_top ≤ Real.pi) (hn : 1 ≤ n) (hL : 0 ≤ L)
    (hcont : ContinuousOn r_dms (Set.Icc φ_top Real.pi))
    (hr3_cd : ContDiffOn ℝ 1 (fun φ ↦ r_dms φ 2) (Set.Icc φ_top Real.pi))
    (hr3_anti : AntitoneOn (fun φ ↦ r_dms φ 2) (Set.Icc φ_top Real.pi))
    (hlip : ∀ x ∈ Set.Icc φ_top Real.pi, ∀ y ∈ Set.Icc φ_top Real.pi,
      |Real.sqrt (dotProduct (r_dms x) (r_dms x)) -
        Real.sqrt (dotProduct (r_dms y) (r_dms y))| ≤ L * |x - y|) :
    let B := 2 * Real.pi * L * (r_dms φ_top 2 - r_dms Real.pi 2) * (Real.pi - φ_top) / (n : ℝ)
    upperSubmergedAreaSum r_dms (uniformColatitudePart φ_top n) -
        lowerSubmergedAreaSum r_dms (uniformColatitudePart φ_top n) ≤ B ∧
      |upperSubmergedAreaSum r_dms (uniformColatitudePart φ_top n) -
          submergedZoneAreaIntegral r_dms φ_top| ≤ B ∧
      |submergedZoneAreaIntegral r_dms φ_top -
          lowerSubmergedAreaSum r_dms (uniformColatitudePart φ_top n)| ≤ B := by
  dsimp only
  let p := uniformColatitudePart φ_top n
  let g := fun φ ↦ Real.sqrt (dotProduct (r_dms φ) (r_dms φ))
  have hmono := uniformColatitudePart_monotone hφ n
  have h0 := uniformColatitudePart_zero φ_top n
  have hlast := uniformColatitudePart_last φ_top hn
  have hdiff : upperSubmergedAreaSum r_dms p - lowerSubmergedAreaSum r_dms p ≤
      2 * Real.pi * L * (r_dms φ_top 2 - r_dms Real.pi 2) * (Real.pi - φ_top) / (n : ℝ) := by
    rw [upperSubmergedAreaSum_def, lowerSubmergedAreaSum_def, ← Finset.sum_sub_distrib]
    have hstep : ∀ i : Fin n,
        2 * Real.pi * areaSupRadius r_dms p i * diskHeight (fun φ ↦ r_dms φ 2) p i -
          2 * Real.pi * areaInfRadius r_dms p i * diskHeight (fun φ ↦ r_dms φ 2) p i ≤
        2 * Real.pi * (L * ((Real.pi - φ_top) / (n : ℝ))) *
          diskHeight (fun φ ↦ r_dms φ 2) p i := fun i ↦ by
      have huv := hmono (Fin.castSucc_le_succ i)
      have hsub := area_slice_Icc_subset hmono h0 hlast i
      have hne := (Set.nonempty_Icc.mpr huv).image g
      have hsup_le : areaSupRadius r_dms p i ≤
          areaInfRadius r_dms p i + L * (p i.succ - p i.castSucc) := by
        refine csSup_le hne fun _ ⟨x, hx, hyx⟩ ↦ hyx ▸ ?_
        have hinf : g x - L * (p i.succ - p i.castSucc) ≤ areaInfRadius r_dms p i := by
          refine le_csInf hne fun _ ⟨y, hy, hyy⟩ ↦ hyy ▸ ?_
          have hxy : |x - y| ≤ p i.succ - p i.castSucc :=
            abs_sub_le_iff.mpr ⟨by linarith [hx.2, hy.1], by linarith [hy.2, hx.1]⟩
          linarith [(le_abs_self (g x - g y)).trans
            ((hlip x (hsub hx) y (hsub hy)).trans (mul_le_mul_of_nonneg_left hxy hL))]
        linarith
      rw [uniformColatitudePart_succ_sub φ_top i] at hsup_le
      rw [show 2 * Real.pi * areaSupRadius r_dms p i * diskHeight (fun φ ↦ r_dms φ 2) p i -
        2 * Real.pi * areaInfRadius r_dms p i * diskHeight (fun φ ↦ r_dms φ 2) p i =
        2 * Real.pi * (areaSupRadius r_dms p i - areaInfRadius r_dms p i) *
          diskHeight (fun φ ↦ r_dms φ 2) p i by ring]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
        (diskHeight_nonneg hmono h0 hlast hr3_anti i)
    refine (Finset.sum_le_sum fun i _ ↦ hstep i).trans_eq ?_
    rw [← Finset.mul_sum, sum_diskHeight_eq]; dsimp only [p]; rw [h0, hlast]; ring
  obtain ⟨hL_int, hU_int⟩ := lowerSubmergedAreaSum_le_integral_le_upperSubmergedAreaSum hφ hmono
    h0 hlast hcont hr3_cd hr3_anti
  exact ⟨hdiff, abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩

private lemma area_contDiffOn_two_bounds {φ_top : ℝ} {f : ℝ → ℝ} (hφ_lt : φ_top < Real.pi)
    (hf_cd : ContDiffOn ℝ 2 f (Set.Icc φ_top Real.pi)) :
    ∃ M₁ ≥ 0, ∃ M₂ ≥ 0,
      (∀ x ∈ Set.Icc φ_top Real.pi, |derivWithin f (Set.Icc φ_top Real.pi) x| ≤ M₁) ∧
      (∀ x ∈ Set.Icc φ_top Real.pi, ∀ y ∈ Set.Icc φ_top Real.pi,
        |derivWithin f (Set.Icc φ_top Real.pi) x - derivWithin f (Set.Icc φ_top Real.pi) y| ≤
          M₂ * |x - y|) ∧
      (∀ m ∈ Set.Icc φ_top Real.pi, ∀ x ∈ Set.Icc φ_top Real.pi,
        |f x - (f m + derivWithin f (Set.Icc φ_top Real.pi) m * (x - m))| ≤ M₂ * (x - m) ^ 2) := by
  let s := Set.Icc φ_top Real.pi
  have hs := uniqueDiffOn_Icc hφ_lt; have hne := Set.nonempty_Icc.mpr hφ_lt.le
  have hf' : ContDiffOn ℝ 1 (derivWithin f s) s := hf_cd.derivWithin hs le_rfl
  obtain ⟨x₁, _, hx₁⟩ := isCompact_Icc.exists_isMaxOn hne hf'.continuousOn.abs
  obtain ⟨x₂, _, hx₂⟩ :=
    isCompact_Icc.exists_isMaxOn hne (hf'.continuousOn_derivWithin hs le_rfl).abs
  set M₁ := |derivWithin f s x₁|; set M₂ := |derivWithin (derivWithin f s) s x₂|
  have hlip : ∀ x ∈ s, ∀ y ∈ s, |derivWithin f s x - derivWithin f s y| ≤ M₂ * |x - y| := by
    intro x hx y hy
    simpa [Real.norm_eq_abs] using
      (convex_Icc φ_top Real.pi).norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun w hw ↦ (hf'.differentiableOn one_ne_zero w hw).hasDerivWithinAt)
        (fun w hw ↦ by simpa [Real.norm_eq_abs] using hx₂ hw) hy hx
  refine ⟨M₁, abs_nonneg _, M₂, abs_nonneg _, fun x hx ↦ hx₁ hx, hlip, fun m hm x hx ↦ ?_⟩
  let t := Set.uIcc m x
  have ht_sub : t ⊆ s := Set.ordConnected_Icc.uIcc_subset hm hx
  have hf1 : ContDiffOn ℝ 1 f s := hf_cd.of_le (by norm_num)
  have hmvt := (convex_uIcc m x).norm_image_sub_le_of_norm_hasDerivWithin_le'
    (fun w hw ↦ ((hf1.differentiableOn one_ne_zero w (ht_sub hw)).hasDerivWithinAt).mono ht_sub)
    (φ := derivWithin f s m) (C := M₂ * ‖x - m‖)
    (fun w hw ↦ by
      rw [Real.norm_eq_abs, Real.norm_eq_abs]
      have hwm : |w - m| ≤ |x - m| := by
        rcases Set.mem_uIcc.mp hw with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
          exact abs_le.mpr ⟨by linarith [le_abs_self (x - m), neg_le_abs (x - m)],
            by linarith [le_abs_self (x - m), neg_le_abs (x - m)]⟩
      exact (hlip w (ht_sub hw) m hm).trans (mul_le_mul_of_nonneg_left hwm (abs_nonneg _)))
    Set.left_mem_uIcc Set.right_mem_uIcc
  rw [Real.norm_eq_abs, Real.norm_eq_abs, smul_eq_mul, mul_assoc, abs_mul_abs_self, ← sq] at hmvt
  exact ( by ring_nf : f x - (f m + derivWithin f s m * (x - m)) =
    f x - f m - (x - m) * derivWithin f s m ) ▸ hmvt

private lemma area_midpoint_sup_inf_approx {g : ℝ → ℝ} {u v slope_m δ : ℝ} (huv : u ≤ v)
    (hg_cont : ContinuousOn g (Set.Icc u v))
    (htaylor : ∀ x ∈ Set.Icc u v, |g x - (g ((u + v) / 2) + slope_m * (x - (u + v) / 2))| ≤ δ) :
    |(sSup (g '' Set.Icc u v) + sInf (g '' Set.Icc u v)) / 2 - g ((u + v) / 2)| ≤ δ := by
  let m := (u + v) / 2; let L := fun x ↦ g m + slope_m * (x - m)
  have hne := (Set.nonempty_Icc.mpr huv).image g
  have hLu_Lv : L u + L v = 2 * g m := by simp only [L, m]; ring
  have hL_le : ∀ x ∈ Set.Icc u v, L x - δ ≤ g x ∧ g x ≤ L x + δ := fun x hx ↦
    ⟨by linarith [(abs_le.mp (htaylor x hx)).1], by linarith [(abs_le.mp (htaylor x hx)).2]⟩
  rcases le_or_gt 0 slope_m with hpos | hneg
  · have hsup_le := csSup_le hne fun _ ⟨x, hx, hy⟩ ↦ hy ▸
      (hL_le x hx).2.trans (by simp only [L]; nlinarith [hx.2] : L x + δ ≤ L v + δ)
    have hsup_ge := (hL_le v ⟨huv, le_rfl⟩).1.trans (area_le_sSup_image_Icc hg_cont ⟨huv, le_rfl⟩)
    have hinf_ge := le_csInf hne fun _ ⟨x, hx, hy⟩ ↦ hy ▸
      (by simp only [L]; nlinarith [hx.1] : L u - δ ≤ L x - δ).trans (hL_le x hx).1
    have hinf_le := (area_sInf_image_Icc_le hg_cont ⟨le_rfl, huv⟩).trans (hL_le u ⟨le_rfl, huv⟩).2
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · have hsup_le := csSup_le hne fun _ ⟨x, hx, hy⟩ ↦ hy ▸
      (hL_le x hx).2.trans (by simp only [L]; nlinarith [hx.1] : L x + δ ≤ L u + δ)
    have hsup_ge := (hL_le u ⟨le_rfl, huv⟩).1.trans (area_le_sSup_image_Icc hg_cont ⟨le_rfl, huv⟩)
    have hinf_ge := le_csInf hne fun _ ⟨x, hx, hy⟩ ↦ hy ▸
      (by simp only [L]; nlinarith [hx.2] : L v - δ ≤ L x - δ).trans (hL_le x hx).1
    have hinf_le := (area_sInf_image_Icc_le hg_cont ⟨huv, le_rfl⟩).trans (hL_le v ⟨huv, le_rfl⟩).2
    exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Second-order `O(1/n^2)` accuracy of `midpointSubmergedArea` relative to
`submergedZoneAreaIntegral` along uniform colatitude partitions for `C^2` radial-norm and antitone
vertical profiles on `[φ_top, π]`. -/
theorem midpointSubmergedArea_second_order_error {φ_top : ℝ} {r_dms : ℝ → Fin 3 → ℝ}
    (hφ : φ_top ≤ Real.pi)
    (hg_cd : ContDiffOn ℝ 2 (fun φ ↦ Real.sqrt (dotProduct (r_dms φ) (r_dms φ)))
      (Set.Icc φ_top Real.pi))
    (hr3_cd : ContDiffOn ℝ 2 (fun φ ↦ r_dms φ 2) (Set.Icc φ_top Real.pi))
    (hr3_anti : AntitoneOn (fun φ ↦ r_dms φ 2) (Set.Icc φ_top Real.pi)) :
    ∃ C ≥ 0, ∀ n ≥ 1,
      |midpointSubmergedArea r_dms (uniformColatitudePart φ_top n) -
          submergedZoneAreaIntegral r_dms φ_top| ≤ C / (n : ℝ) ^ 2 := by
  rcases eq_or_lt_of_le hφ with rfl | hφ_lt
  · exact ⟨0, le_rfl, fun n _ ↦ by
      simp [midpointSubmergedArea, upperSubmergedAreaSum, lowerSubmergedAreaSum,
        uniformColatitudePart_def]⟩
  · let s := Set.Icc φ_top Real.pi
    let g := fun φ ↦ Real.sqrt (dotProduct (r_dms φ) (r_dms φ))
    let z := fun φ ↦ r_dms φ 2; let g' := derivWithin g s; let dz := derivWithin z s
    have hz1 : ContDiffOn ℝ 1 z s := hr3_cd.of_le (by norm_num)
    have hdz_cont : ContinuousOn dz s :=
      hz1.continuousOn_derivWithin (uniqueDiffOn_Icc hφ_lt) le_rfl
    obtain ⟨M₁, hM₁, M₂, hM₂, hg'_bd, _, hg_tay⟩ := area_contDiffOn_two_bounds hφ_lt hg_cd
    obtain ⟨_, _, K₂, hK₂, _, hdz_lip, _⟩ := area_contDiffOn_two_bounds hφ_lt hr3_cd
    have hΔz : 0 ≤ z φ_top - z Real.pi := sub_nonneg.mpr (hr3_anti ⟨le_rfl, hφ⟩ ⟨hφ, le_rfl⟩ hφ)
    let C := Real.pi * (M₂ * (z φ_top - z Real.pi) + M₁ * K₂ * (Real.pi - φ_top)) *
      (Real.pi - φ_top) ^ 2
    refine ⟨C, by positivity, fun n hn ↦ ?_⟩
    let p := uniformColatitudePart φ_top n; let h := (Real.pi - φ_top) / (n : ℝ)
    have hh_nonneg : 0 ≤ h := div_nonneg (sub_nonneg.mpr hφ) (Nat.cast_nonneg n)
    have hmono := uniformColatitudePart_monotone hφ n
    have h0 := uniformColatitudePart_zero φ_top n; have hlast := uniformColatitudePart_last φ_top hn
    have hmid_sum : midpointSubmergedArea r_dms p = ∑ i : Fin n,
        2 * Real.pi * ((areaSupRadius r_dms p i + areaInfRadius r_dms p i) / 2) *
          diskHeight z p i := by
      rw [midpointSubmergedArea_def, upperSubmergedAreaSum_def, lowerSubmergedAreaSum_def,
        ← Finset.sum_add_distrib, Finset.sum_div]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hmid_sum, submergedZoneAreaIntegral_eq_slice_sum hφ_lt hmono h0 hlast hg_cd.continuousOn
      hz1, ← Finset.sum_sub_distrib]
    have hslice : ∀ i : Fin n,
        |2 * Real.pi * ((areaSupRadius r_dms p i + areaInfRadius r_dms p i) / 2) *
            diskHeight z p i -
          ∫ φ in p i.castSucc..p i.succ, 2 * Real.pi * g φ * (-dz φ)| ≤
        Real.pi * M₂ * h ^ 2 * diskHeight z p i + Real.pi * M₁ * K₂ * h ^ 3 := fun i ↦ by
      let u := p i.castSucc; let v := p i.succ; let m := (u + v) / 2
      have huv : u ≤ v := hmono (Fin.castSucc_le_succ i)
      have hvh : v - u = h := uniformColatitudePart_succ_sub φ_top i
      have hsub := area_slice_Icc_subset hmono h0 hlast i
      have hm_s : m ∈ s := hsub ⟨by dsimp [m]; linarith, by dsimp [m]; linarith⟩
      have hrad : ∀ x ∈ Set.Icc u v, |x - m| ≤ h / 2 ∧ (x - m) ^ 2 ≤ h ^ 2 / 4 := fun x hx ↦ by
        have habs : |x - m| ≤ h / 2 :=
          abs_le.mpr ⟨by dsimp [m]; linarith [hx.1], by dsimp [m]; linarith [hx.2]⟩
        exact ⟨habs, by nlinarith [abs_nonneg (x - m), sq_abs (x - m)]⟩
      have hsup_inf := area_midpoint_sup_inf_approx huv (hg_cd.continuousOn.mono hsub)
        (slope_m := g' m) (δ := M₂ * (h ^ 2 / 4)) fun x hx ↦
          (hg_tay m hm_s x (hsub hx)).trans (mul_le_mul_of_nonneg_left (hrad x hx).2 hM₂)
      have hd_nonneg := diskHeight_nonneg hmono h0 hlast hr3_anti i
      have herr1 : |2 * Real.pi * ((areaSupRadius r_dms p i + areaInfRadius r_dms p i) / 2) *
            diskHeight z p i - 2 * Real.pi * g m * diskHeight z p i| ≤
          Real.pi / 2 * M₂ * h ^ 2 * diskHeight z p i := by
        rw [show 2 * Real.pi * ((areaSupRadius r_dms p i + areaInfRadius r_dms p i) / 2) *
            diskHeight z p i - 2 * Real.pi * g m * diskHeight z p i =
          2 * Real.pi * (((areaSupRadius r_dms p i + areaInfRadius r_dms p i) / 2) - g m) *
            diskHeight z p i by ring, abs_mul, abs_mul,
          abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * Real.pi), abs_of_nonneg hd_nonneg]
        exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsup_inf (by positivity))
          hd_nonneg).trans_eq (by ring)
      have hftc := area_integral_neg_derivWithin_eq_diskHeight hφ_lt hmono h0 hlast hz1 i
      have hodd : ∫ φ in u..v, 2 * Real.pi * g' m * (-dz m) * (φ - m) = 0 := by
        have hP : ∀ φ ∈ Set.uIcc u v,
            HasDerivAt (fun x ↦ Real.pi * g' m * (-dz m) * (x - m) ^ 2)
              (2 * Real.pi * g' m * (-dz m) * (φ - m)) φ := fun φ _ ↦
          ((((hasDerivAt_id φ).sub_const m).pow 2).const_mul
            (Real.pi * g' m * (-dz m))).congr_deriv (by simp; ring)
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hP
          ((continuous_const.mul (continuous_id.sub continuous_const)).intervalIntegrable _ _)]
        dsimp only [m]; ring
      let rem := fun φ ↦ 2 * Real.pi * g φ * (-dz φ) - 2 * Real.pi * g m * (-dz φ) -
        2 * Real.pi * g' m * (-dz m) * (φ - m)
      let bnd := fun φ ↦ 2 * Real.pi * (M₂ * (h ^ 2 / 4) * (-dz φ) + M₁ * K₂ * (h ^ 2 / 4))
      have h1 := area_iInt (F := fun φ ↦ 2 * Real.pi * g φ * (-dz φ)) huv
        ((continuousOn_const.mul (hg_cd.continuousOn.mono hsub)).mul (hdz_cont.mono hsub).neg)
      have h2 := area_iInt (F := fun φ ↦ 2 * Real.pi * g m * (-dz φ)) huv
        (continuousOn_const.mul (hdz_cont.mono hsub).neg)
      have h3 := area_iInt (F := fun φ ↦ 2 * Real.pi * g' m * (-dz m) * (φ - m)) huv
        (continuousOn_const.mul (continuousOn_id.sub continuousOn_const))
      have hd1 := area_iInt (F := fun φ ↦ M₂ * (h ^ 2 / 4) * (-dz φ)) huv
        (continuousOn_const.mul (hdz_cont.mono hsub).neg)
      have hd2 := area_iInt (F := fun _ ↦ M₁ * K₂ * (h ^ 2 / 4)) huv continuousOn_const
      have hint_rem : IntervalIntegrable rem MeasureTheory.volume u v := (h1.sub h2).sub h3
      have hint_bnd : IntervalIntegrable bnd MeasureTheory.volume u v :=
        (hd1.add hd2).const_mul (2 * Real.pi)
      have hpt : ∀ φ ∈ Set.Icc u v, |rem φ| ≤ bnd φ := fun φ hφ_uv ↦ by
        have hφ_s := hsub hφ_uv
        have hdz_nn : 0 ≤ -dz φ := neg_nonneg.mpr hr3_anti.derivWithin_nonpos
        have ht1 : |(g φ - (g m + g' m * (φ - m))) * (-dz φ)| ≤ M₂ * (h ^ 2 / 4) * (-dz φ) := by
          rw [abs_mul, abs_of_nonneg hdz_nn]
          exact mul_le_mul_of_nonneg_right
            ((hg_tay m hm_s φ hφ_s).trans (mul_le_mul_of_nonneg_left (hrad φ hφ_uv).2 hM₂)) hdz_nn
        have ht2 : |g' m * (φ - m) * (dz m - dz φ)| ≤ M₁ * K₂ * (h ^ 2 / 4) := by
          rw [abs_mul, abs_mul]
          have hdz_bd : |dz m - dz φ| ≤ K₂ * (h / 2) := (hdz_lip m hm_s φ hφ_s).trans
            (by rw [abs_sub_comm]; exact mul_le_mul_of_nonneg_left (hrad φ hφ_uv).1 hK₂)
          exact (mul_le_mul (mul_le_mul (hg'_bd m hm_s) (hrad φ hφ_uv).1 (abs_nonneg _) hM₁)
            hdz_bd (abs_nonneg _) (by positivity)).trans_eq (by ring)
        rw [show rem φ = 2 * Real.pi * ((g φ - (g m + g' m * (φ - m))) * (-dz φ) +
          g' m * (φ - m) * (dz m - dz φ)) by simp only [rem]; ring,
          abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
        exact mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add ht1 ht2))
          (by positivity)
      have hint_abs : |∫ φ in u..v, rem φ| ≤ ∫ φ in u..v, bnd φ := by
        refine abs_le.mpr ⟨?_, ?_⟩
        · rw [← intervalIntegral.integral_neg]
          exact intervalIntegral.integral_mono_on huv hint_bnd.neg hint_rem
            fun φ hφ_uv ↦ (abs_le.mp (hpt φ hφ_uv)).1
        · exact intervalIntegral.integral_mono_on huv hint_rem hint_bnd
            fun φ hφ_uv ↦ (abs_le.mp (hpt φ hφ_uv)).2
      have hrem_eq : ∫ φ in u..v, rem φ =
          (∫ φ in u..v, 2 * Real.pi * g φ * (-dz φ)) - 2 * Real.pi * g m * diskHeight z p i := by
        change ∫ φ in u..v, ((2 * Real.pi * g φ * (-dz φ) - 2 * Real.pi * g m * (-dz φ)) -
          2 * Real.pi * g' m * (-dz m) * (φ - m)) = _
        rw [intervalIntegral.integral_sub (h1.sub h2) h3, intervalIntegral.integral_sub h1 h2,
          hodd, sub_zero, intervalIntegral.integral_const_mul, hftc]
      have hbnd_val : ∫ φ in u..v, bnd φ =
          Real.pi / 2 * M₂ * h ^ 2 * diskHeight z p i + Real.pi / 2 * M₁ * K₂ * h ^ 3 := by
        simp only [bnd]
        rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add hd1 hd2,
          intervalIntegral.integral_const_mul, hftc, intervalIntegral.integral_const,
          smul_eq_mul, hvh]; ring
      rw [hrem_eq, hbnd_val, abs_sub_comm] at hint_abs
      have htri := (abs_sub_le
        (2 * Real.pi * ((areaSupRadius r_dms p i + areaInfRadius r_dms p i) / 2) *
          diskHeight z p i)
        (2 * Real.pi * g m * diskHeight z p i)
        (∫ φ in u..v, 2 * Real.pi * g φ * (-dz φ))).trans (add_le_add herr1 hint_abs)
      have hpos_h3 : 0 ≤ Real.pi * M₁ * K₂ * h ^ 3 := by positivity
      change |2 * Real.pi * ((areaSupRadius r_dms p i + areaInfRadius r_dms p i) / 2) *
          diskHeight z p i - ∫ φ in u..v, 2 * Real.pi * g φ * (-dz φ)| ≤ _
      linarith
    refine ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun i _ ↦ hslice i)).trans_eq ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, sum_diskHeight_eq]
    dsimp only [p]
    rw [h0, hlast, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    dsimp only [C, h, z]; field_simp [hn0]

/-- Exact evaluation `2 π r^2 (\cos φ_top + 1)` of `lowerSubmergedAreaSum`,
`midpointSubmergedArea`, and `upperSubmergedAreaSum` on an undeformed sphere of radius `r ≥ 0`. -/
theorem submergedArea_undeformed_sphere {n : ℕ} {r φ_top : ℝ} {φ_part : Fin (n + 1) → ℝ}
    (hr : 0 ≤ r) (hmono : Monotone φ_part) (h0 : φ_part 0 = φ_top)
    (hlast : φ_part (Fin.last n) = Real.pi) :
    let r_dms : ℝ → Fin 3 → ℝ := fun φ ↦ ![r * Real.sin φ, 0, r * Real.cos φ]
    lowerSubmergedAreaSum r_dms φ_part = 2 * Real.pi * r ^ 2 * (Real.cos φ_top + 1) ∧
      midpointSubmergedArea r_dms φ_part = 2 * Real.pi * r ^ 2 * (Real.cos φ_top + 1) ∧
      upperSubmergedAreaSum r_dms φ_part = 2 * Real.pi * r ^ 2 * (Real.cos φ_top + 1) := by
  dsimp only
  let r_dms : ℝ → Fin 3 → ℝ := fun φ ↦ ![r * Real.sin φ, 0, r * Real.cos φ]
  have hsup : ∀ i : Fin n, areaSupRadius r_dms φ_part i = r := fun i ↦ by
    rw [areaSupRadius, area_image_Icc_eq_singleton (hmono (Fin.castSucc_le_succ i))
      fun φ _ ↦ undeformed_sphere_norm_eq hr φ, csSup_singleton]
  have hinf : ∀ i : Fin n, areaInfRadius r_dms φ_part i = r := fun i ↦ by
    rw [areaInfRadius, area_image_Icc_eq_singleton (hmono (Fin.castSucc_le_succ i))
      fun φ _ ↦ undeformed_sphere_norm_eq hr φ, csInf_singleton]
  have hU : upperSubmergedAreaSum r_dms φ_part = 2 * Real.pi * r ^ 2 * (Real.cos φ_top + 1) := by
    rw [upperSubmergedAreaSum]; simp only [hsup]
    rw [← Finset.mul_sum, sum_diskHeight_eq, h0, hlast]; simp [r_dms, Real.cos_pi]; ring
  have hL : lowerSubmergedAreaSum r_dms φ_part = 2 * Real.pi * r ^ 2 * (Real.cos φ_top + 1) := by
    rw [lowerSubmergedAreaSum]; simp only [hinf]
    rw [← Finset.mul_sum, sum_diskHeight_eq, h0, hlast]; simp [r_dms, Real.cos_pi]; ring
  exact ⟨hL, by rw [midpointSubmergedArea, hU, hL]; ring, hU⟩

/-- Full sphere area specialization (`φ_top = 0`): `4 π r^2`. -/
theorem submergedArea_undeformed_full_sphere {n : ℕ} {r : ℝ} (hr : 0 ≤ r) (hn : 1 ≤ n) :
    midpointSubmergedArea (fun φ ↦ ![r * Real.sin φ, 0, r * Real.cos φ])
      (uniformColatitudePart 0 n) = 4 * Real.pi * r ^ 2 := by
  rw [(submergedArea_undeformed_sphere hr (uniformColatitudePart_monotone Real.pi_pos.le n)
    (uniformColatitudePart_zero 0 n) (uniformColatitudePart_last 0 hn)).2.1, Real.cos_zero]; ring

/-- Hemisphere area specialization (`φ_top = π/2`): `2 π r^2`. -/
theorem submergedArea_undeformed_hemisphere {n : ℕ} {r : ℝ} (hr : 0 ≤ r) (hn : 1 ≤ n) :
    midpointSubmergedArea (fun φ ↦ ![r * Real.sin φ, 0, r * Real.cos φ])
      (uniformColatitudePart (Real.pi / 2) n) = 2 * Real.pi * r ^ 2 := by
  rw [(submergedArea_undeformed_sphere hr
    (uniformColatitudePart_monotone (by linarith [Real.pi_pos]) n)
    (uniformColatitudePart_zero (Real.pi / 2) n)
    (uniformColatitudePart_last (Real.pi / 2) hn)).2.1, Real.cos_pi_div_two]; ring

end SubmergedArea

attribute [nolint defsWithUnderscore]
  areaSupRadius areaInfRadius printedUpperAreaSum upperSubmergedAreaSum
  lowerSubmergedAreaSum midpointSubmergedArea submergedZoneAreaIntegral

end Papers.arxiv_2201_08942
