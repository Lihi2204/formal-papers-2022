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

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Submerged Volume Darboux Discretization for Spherical Variable-Shape WECs

Formalization of Subsection 4.2.1 of Mohamed A. Shabara and Ossama Abdelkhalik,
*On The Dynamics Of Variable-Shape Wave Energy Converters* (`arXiv:2201.08942v2`,
`bare_jrnl_new_sample4.tex`).

## Main declarations

- **Disk partition & Darboux sums**: `diskHeight`, `sum_diskHeight_eq`, `diskHeight_nonneg`,
  `isGreatest_wet_height_at_top_colatitude`, `printedDiskHeight`, `diskSupRadius`, `diskInfRadius`,
  `upperSubmergedVolSum`, `lowerSubmergedVolSum`, `printedUpperSubmergedVolSum`,
  `printedLowerSubmergedVolSum`, `exactSubmergedVol`, `uniformColatitudePart`.
- **Counterexample, sandwich & convergence**:
  `printed_signed_diskHeight_makes_upper_lt_lower`,
  `lowerSubmergedVolSum_le_exact_le_upperSubmergedVolSum`, `tendsto_darboux_diff_zero`,
  `tendsto_submergedVolSum_diff_zero`, `tendsto_upperSubmergedVolSum_exact`,
  `tendsto_lowerSubmergedVolSum_exact`, `exists_submergedVolSum_diff_lt`.
- **Archimedes spherical-cap benchmarks & non-vacuity**:
  `exactSubmergedVol_undeformed_sphere`, `exactSubmergedVol_undeformed_hemisphere`,
  `exactSubmergedVol_undeformed_full_sphere`, `undeformed_sphere_submergedVol_sandwich`.

## Source correspondence

From `bare_jrnl_new_sample4.tex` (`arXiv:2201.08942v2`):
- Eqs. (96)–(102): `diskHeight`, `isGreatest_wet_height_at_top_colatitude`, `diskSupRadius`,
  `diskInfRadius`, `upperSubmergedVolSum`, `lowerSubmergedVolSum`,
  `printed_signed_diskHeight_makes_upper_lt_lower`,
  `lowerSubmergedVolSum_le_exact_le_upperSubmergedVolSum`, `tendsto_submergedVolSum_diff_zero`,
  `exists_submergedVolSum_diff_lt`, `exactSubmergedVol_undeformed_sphere`.
-/

public section

namespace Papers.arxiv_2201_08942

open Matrix


section SubmergedVolume

private lemma sInf_image_Icc_le {f : ℝ → ℝ} {a b x : ℝ}
    (hf : ContinuousOn f (Set.Icc a b)) (hx : x ∈ Set.Icc a b) :
    sInf (f '' Set.Icc a b) ≤ f x :=
  csInf_le (isCompact_Icc.image_of_continuousOn hf).bddBelow ⟨x, hx, rfl⟩

private lemma le_sSup_image_Icc {f : ℝ → ℝ} {a b x : ℝ}
    (hf : ContinuousOn f (Set.Icc a b)) (hx : x ∈ Set.Icc a b) :
    f x ≤ sSup (f '' Set.Icc a b) :=
  le_csSup (isCompact_Icc.image_of_continuousOn hf).bddAbove ⟨x, hx, rfl⟩

private lemma sInf_image_Icc_nonneg {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hnonneg : ∀ x ∈ Set.Icc a b, 0 ≤ f x) : 0 ≤ sInf (f '' Set.Icc a b) :=
  le_csInf ((Set.nonempty_Icc.mpr hab).image f) fun _ ⟨x, hx, hy⟩ ↦ hy ▸ hnonneg x hx

private lemma sSup_image_Icc_le_const {f : ℝ → ℝ} {a b M : ℝ} (hab : a ≤ b)
    (hle : ∀ x ∈ Set.Icc a b, f x ≤ M) : sSup (f '' Set.Icc a b) ≤ M :=
  csSup_le ((Set.nonempty_Icc.mpr hab).image f) fun _ ⟨x, hx, hy⟩ ↦ hy ▸ hle x hx

private lemma image_Icc_eq_singleton {f : ℝ → ℝ} {a b c : ℝ} (hab : a ≤ b)
    (hconst : ∀ x ∈ Set.Icc a b, f x = c) : f '' Set.Icc a b = {c} := by
  ext y; exact ⟨fun ⟨x, hx, hy⟩ ↦ hy ▸ Set.mem_singleton_iff.mpr (hconst x hx),
    fun hy ↦ ⟨a, ⟨le_rfl, hab⟩, Set.mem_singleton_iff.mp hy ▸ hconst a ⟨le_rfl, hab⟩⟩⟩

/-- Positive height `r_{dms_3}(\phi_{i-1}) - r_{dms_3}(\phi_i)` of the `i`-th horizontal disk. -/
def diskHeight {n : ℕ} (r_dms3 : ℝ → ℝ) (φ_part : Fin (n + 1) → ℝ) (i : Fin n) : ℝ :=
  r_dms3 (φ_part i.castSucc) - r_dms3 (φ_part i.succ)

theorem diskHeight_def {n : ℕ} (r_dms3 : ℝ → ℝ) (φ_part : Fin (n + 1) → ℝ) :
    diskHeight r_dms3 φ_part = fun i ↦ r_dms3 (φ_part i.castSucc) - r_dms3 (φ_part i.succ)  :=
  by rfl
@[simp, grind =] theorem diskHeight_apply {n : ℕ} (r_dms3 : ℝ → ℝ) (φ_part : Fin (n + 1) → ℝ)
    (i : Fin n) :
    diskHeight r_dms3 φ_part i = r_dms3 (φ_part i.castSucc) - r_dms3 (φ_part i.succ)  := by rfl

/-- Telescoping sum of `diskHeight` across a partition equals `r_dms3(φ_0) - r_dms3(φ_n)`. -/
theorem sum_diskHeight_eq {n : ℕ} (r_dms3 : ℝ → ℝ) (φ_part : Fin (n + 1) → ℝ) :
    ∑ i : Fin n, diskHeight r_dms3 φ_part i = r_dms3 (φ_part 0) - r_dms3 (φ_part (Fin.last n)) := by
  let f : ℕ → ℝ := fun k ↦ if hk : k ≤ n then r_dms3 (φ_part ⟨k, Nat.lt_succ_of_le hk⟩) else 0
  have h1 : ∑ i : Fin n, diskHeight r_dms3 φ_part i = ∑ k ∈ Finset.range n, (f k - f (k + 1)) := by
    trans ∑ i : Fin n, (f i - f (i + 1))
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [f, i.isLt.le, Nat.succ_le_of_lt i.isLt, diskHeight, Fin.castSucc, Fin.succ]; rfl
    · simp only [Fin.sum_univ_eq_sum_range (fun k ↦ f k - f (k + 1))]
  rw [h1, Finset.sum_range_sub' f n]; simp [f, Fin.last]

private lemma part_mem_Icc {n : ℕ} {φ_top : ℝ} {φ_part : Fin (n + 1) → ℝ}
    (hmono : Monotone φ_part) (h0 : φ_part 0 = φ_top) (hlast : φ_part (Fin.last n) = Real.pi)
    (k : Fin (n + 1)) : φ_part k ∈ Set.Icc φ_top Real.pi :=
  ⟨h0 ▸ hmono (Fin.zero_le k), hlast ▸ hmono (Fin.le_last k)⟩

private lemma slice_Icc_subset {n : ℕ} {φ_top : ℝ} {φ_part : Fin (n + 1) → ℝ}
    (hmono : Monotone φ_part) (h0 : φ_part 0 = φ_top) (hlast : φ_part (Fin.last n) = Real.pi)
    (i : Fin n) : Set.Icc (φ_part i.castSucc) (φ_part i.succ) ⊆ Set.Icc φ_top Real.pi :=
  Set.Icc_subset_Icc (part_mem_Icc hmono h0 hlast i.castSucc).1
    (part_mem_Icc hmono h0 hlast i.succ).2

/-- Nonnegativity of `diskHeight` along a monotone colatitude partition for an antitone height
profile `r_dms3`. -/
theorem diskHeight_nonneg {n : ℕ} {φ_top : ℝ} {r_dms3 : ℝ → ℝ}
    {φ_part : Fin (n + 1) → ℝ} (hmono : Monotone φ_part) (h0 : φ_part 0 = φ_top)
    (hlast : φ_part (Fin.last n) = Real.pi) (hr3_anti : AntitoneOn r_dms3 (Set.Icc φ_top Real.pi))
    (i : Fin n) : 0 ≤ diskHeight r_dms3 φ_part i :=
  sub_nonneg.mpr (hr3_anti (part_mem_Icc hmono h0 hlast i.castSucc)
    (part_mem_Icc hmono h0 hlast i.succ) (hmono (Fin.castSucc_le_succ i)))

/-- For an antitone vertical coordinate profile `r_dms3` on `[φ_top, π]` (`φ_top ≤ π`), the
highest wet vertical coordinate on `[φ_top, π]` is attained at `φ_top`:
`IsGreatest (r_dms3 '' Set.Icc φ_top Real.pi) (r_dms3 φ_top)`. -/
theorem isGreatest_wet_height_at_top_colatitude {φ_top : ℝ} {r_dms3 : ℝ → ℝ}
    (hφ : φ_top ≤ Real.pi) (hr3_anti : AntitoneOn r_dms3 (Set.Icc φ_top Real.pi)) :
    IsGreatest (r_dms3 '' Set.Icc φ_top Real.pi) (r_dms3 φ_top) :=
  ⟨⟨φ_top, ⟨le_rfl, hφ⟩, rfl⟩, fun _ ⟨_, hφ_mem, hy⟩ ↦
    hy ▸ hr3_anti ⟨le_rfl, hφ⟩ hφ_mem hφ_mem.1⟩

/-- Printed signed disk height `r_{dms_3}(\phi_i) - r_{dms_3}(\phi_{i-1})` from the source text. -/
def printedDiskHeight {n : ℕ} (r_dms3 : ℝ → ℝ) (φ_part : Fin (n + 1) → ℝ) (i : Fin n) : ℝ :=
  r_dms3 (φ_part i.succ) - r_dms3 (φ_part i.castSucc)

theorem printedDiskHeight_def {n : ℕ} (r_dms3 : ℝ → ℝ) (φ_part : Fin (n + 1) → ℝ) :
    printedDiskHeight r_dms3 φ_part =
      fun i ↦ r_dms3 (φ_part i.succ) - r_dms3 (φ_part i.castSucc)  := by rfl

/-- Supremum outer radius `\bar{R}_i` of `r_{dms_1}` on slice `i`. -/
noncomputable def diskSupRadius {n : ℕ} (r_dms1 : ℝ → ℝ) (φ_part : Fin (n + 1) → ℝ)
    (i : Fin n) : ℝ := sSup (r_dms1 '' Set.Icc (φ_part i.castSucc) (φ_part i.succ))

theorem diskSupRadius_def {n : ℕ} (r_dms1 : ℝ → ℝ) (φ_part : Fin (n + 1) → ℝ) (i : Fin n) :
    diskSupRadius r_dms1 φ_part i =
      sSup (r_dms1 '' Set.Icc (φ_part i.castSucc) (φ_part i.succ))  := by rfl

/-- Infimum inner radius `\bar{r}_i` of `r_{dms_1}` on slice `i`. -/
noncomputable def diskInfRadius {n : ℕ} (r_dms1 : ℝ → ℝ) (φ_part : Fin (n + 1) → ℝ)
    (i : Fin n) : ℝ := sInf (r_dms1 '' Set.Icc (φ_part i.castSucc) (φ_part i.succ))

theorem diskInfRadius_def {n : ℕ} (r_dms1 : ℝ → ℝ) (φ_part : Fin (n + 1) → ℝ) (i : Fin n) :
    diskInfRadius r_dms1 φ_part i =
      sInf (r_dms1 '' Set.Icc (φ_part i.castSucc) (φ_part i.succ))  := by rfl

/-- Upper Darboux disk sum `U(r_{dms_3}, V_s) = ∑ π \bar{R}_i^2 Δh_i`. -/
noncomputable def upperSubmergedVolSum {n : ℕ} (r_dms1 r_dms3 : ℝ → ℝ)
    (φ_part : Fin (n + 1) → ℝ) : ℝ :=
  ∑ i : Fin n, Real.pi * diskSupRadius r_dms1 φ_part i ^ 2 * diskHeight r_dms3 φ_part i

theorem upperSubmergedVolSum_def {n : ℕ} (r_dms1 r_dms3 : ℝ → ℝ) (φ_part : Fin (n + 1) → ℝ) :
    upperSubmergedVolSum r_dms1 r_dms3 φ_part =
      ∑ i : Fin n, Real.pi * diskSupRadius r_dms1 φ_part i ^ 2 * diskHeight r_dms3 φ_part i  :=
  by rfl

/-- Lower Darboux disk sum `L(r_{dms_3}, V_s) = ∑ π \bar{r}_i^2 Δh_i`. -/
noncomputable def lowerSubmergedVolSum {n : ℕ} (r_dms1 r_dms3 : ℝ → ℝ)
    (φ_part : Fin (n + 1) → ℝ) : ℝ :=
  ∑ i : Fin n, Real.pi * diskInfRadius r_dms1 φ_part i ^ 2 * diskHeight r_dms3 φ_part i

theorem lowerSubmergedVolSum_def {n : ℕ} (r_dms1 r_dms3 : ℝ → ℝ) (φ_part : Fin (n + 1) → ℝ) :
    lowerSubmergedVolSum r_dms1 r_dms3 φ_part =
      ∑ i : Fin n, Real.pi * diskInfRadius r_dms1 φ_part i ^ 2 * diskHeight r_dms3 φ_part i  :=
  by rfl

/-- Printed upper volume sum using `printedDiskHeight`. -/
noncomputable def printedUpperSubmergedVolSum {n : ℕ} (r_dms1 r_dms3 : ℝ → ℝ)
    (φ_part : Fin (n + 1) → ℝ) : ℝ :=
  ∑ i : Fin n, Real.pi * diskSupRadius r_dms1 φ_part i ^ 2 * printedDiskHeight r_dms3 φ_part i

theorem printedUpperSubmergedVolSum_def {n : ℕ} (r_dms1 r_dms3 : ℝ → ℝ)
    (φ_part : Fin (n + 1) → ℝ) :
    printedUpperSubmergedVolSum r_dms1 r_dms3 φ_part = ∑ i : Fin n,
      Real.pi * diskSupRadius r_dms1 φ_part i ^ 2 * printedDiskHeight r_dms3 φ_part i  := by rfl

/-- Printed lower volume sum using `printedDiskHeight`. -/
noncomputable def printedLowerSubmergedVolSum {n : ℕ} (r_dms1 r_dms3 : ℝ → ℝ)
    (φ_part : Fin (n + 1) → ℝ) : ℝ :=
  ∑ i : Fin n, Real.pi * diskInfRadius r_dms1 φ_part i ^ 2 * printedDiskHeight r_dms3 φ_part i

theorem printedLowerSubmergedVolSum_def {n : ℕ} (r_dms1 r_dms3 : ℝ → ℝ)
    (φ_part : Fin (n + 1) → ℝ) :
    printedLowerSubmergedVolSum r_dms1 r_dms3 φ_part = ∑ i : Fin n,
      Real.pi * diskInfRadius r_dms1 φ_part i ^ 2 * printedDiskHeight r_dms3 φ_part i  := by rfl

/-- Exact axisymmetric submerged volume `∫_{φ_top}^π π r_{dms_1}(φ)^2 (-r_{dms_3}'(φ)) dφ`. -/
noncomputable def exactSubmergedVol (r_dms1 r_dms3 : ℝ → ℝ) (φ_top : ℝ) : ℝ :=
  ∫ φ in φ_top..Real.pi, Real.pi * r_dms1 φ ^ 2 * (-deriv r_dms3 φ)

theorem exactSubmergedVol_def (r_dms1 r_dms3 : ℝ → ℝ) (φ_top : ℝ) :
    exactSubmergedVol r_dms1 r_dms3 φ_top =
      ∫ φ in φ_top..Real.pi, Real.pi * r_dms1 φ ^ 2 * (-deriv r_dms3 φ)  := by rfl

/-- Uniform colatitude partition of `[φ_top, π]` into `n` subintervals. -/
noncomputable def uniformColatitudePart (φ_top : ℝ) (n : ℕ) (k : Fin (n + 1)) : ℝ :=
  φ_top + (k : ℝ) / (n : ℝ) * (Real.pi - φ_top)

theorem uniformColatitudePart_def (φ_top : ℝ) (n : ℕ) :
    uniformColatitudePart φ_top n =
      fun k : Fin (n + 1) ↦ φ_top + (k : ℝ) / (n : ℝ) * (Real.pi - φ_top)  := by rfl
@[simp, grind =] theorem uniformColatitudePart_zero (φ_top : ℝ) (n : ℕ) :
    uniformColatitudePart φ_top n 0 = φ_top := by simp [uniformColatitudePart]
@[simp, grind =] theorem uniformColatitudePart_last (φ_top : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    uniformColatitudePart φ_top n (Fin.last n) = Real.pi := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp [uniformColatitudePart, hn0]

/-- Monotonicity of `uniformColatitudePart` when `φ_top ≤ π`. -/
theorem uniformColatitudePart_monotone {φ_top : ℝ} (hφ : φ_top ≤ Real.pi) (n : ℕ) :
    Monotone (uniformColatitudePart φ_top n) := by
  intro j k hjk
  have hsub : 0 ≤ Real.pi - φ_top := sub_nonneg.mpr hφ
  have hdiv : (j : ℝ) / (n : ℝ) ≤ (k : ℝ) / (n : ℝ) :=
    div_le_div_of_nonneg_right (by exact_mod_cast hjk) (Nat.cast_nonneg n)
  simp only [uniformColatitudePart]; nlinarith

/-- Uniform step width of `uniformColatitudePart`. -/
theorem uniformColatitudePart_succ_sub (φ_top : ℝ) {n : ℕ} (i : Fin n) :
    uniformColatitudePart φ_top n i.succ - uniformColatitudePart φ_top n i.castSucc =
      (Real.pi - φ_top) / (n : ℝ) := by
  simp only [uniformColatitudePart, Fin.val_succ, Fin.val_castSucc]; push_cast; ring

/-- Counterexample showing that using the printed signed disk height `r_{dms_3,i} - r_{dms_3,i-1}`
on the undeformed semi-submerged sphere (`r = 2`, `φ_top = π/2`, `n = 1`) reverses the Darboux
order and gives a negative upper sum: `U_printed = -8 π < 0 = L_printed`. -/
theorem printed_signed_diskHeight_makes_upper_lt_lower :
    let r_dms1 : ℝ → ℝ := fun φ ↦ 2 * Real.sin φ
    let r_dms3 : ℝ → ℝ := fun φ ↦ 2 * Real.cos φ
    let φ_part : Fin 2 → ℝ := uniformColatitudePart (Real.pi / 2) 1
    Monotone φ_part ∧ φ_part 0 = Real.pi / 2 ∧ φ_part (Fin.last 1) = Real.pi ∧
      r_dms3 (φ_part (Fin.last 1)) ≤ r_dms3 (φ_part 0) ∧
      printedUpperSubmergedVolSum r_dms1 r_dms3 φ_part = -8 * Real.pi ∧
      printedLowerSubmergedVolSum r_dms1 r_dms3 φ_part = 0 ∧
      printedUpperSubmergedVolSum r_dms1 r_dms3 φ_part <
        printedLowerSubmergedVolSum r_dms1 r_dms3 φ_part ∧
      printedUpperSubmergedVolSum r_dms1 r_dms3 φ_part < 0 := by
  dsimp only
  have hφ_le : Real.pi / 2 ≤ Real.pi := by linarith [Real.pi_pos]
  have hmono := uniformColatitudePart_monotone hφ_le 1
  have h0 : uniformColatitudePart (Real.pi / 2) 1 0 = Real.pi / 2 := by simp
  have hlast := uniformColatitudePart_last (Real.pi / 2) le_rfl
  have horder : 2 * Real.cos (uniformColatitudePart (Real.pi / 2) 1 (Fin.last 1)) ≤
      2 * Real.cos (uniformColatitudePart (Real.pi / 2) 1 0) := by
    rw [hlast, h0, Real.cos_pi, Real.cos_pi_div_two]; linarith
  have hc : ContinuousOn (fun φ ↦ (2 : ℝ) * Real.sin φ) (Set.Icc (Real.pi / 2) Real.pi) :=
    (continuous_const.mul Real.continuous_sin).continuousOn
  have hS_eq : Set.Icc (uniformColatitudePart (Real.pi / 2) 1 (0 : Fin 1).castSucc)
      (uniformColatitudePart (Real.pi / 2) 1 (0 : Fin 1).succ) = Set.Icc (Real.pi / 2) Real.pi :=
    by rw [show (0 : Fin 1).castSucc = 0 from rfl, show (0 : Fin 1).succ = Fin.last 1 from rfl,
      h0, hlast]
  have hsup : diskSupRadius (fun φ ↦ 2 * Real.sin φ) (uniformColatitudePart (Real.pi / 2) 1) 0 =
      2 := by
    rw [diskSupRadius, hS_eq]
    refine le_antisymm (sSup_image_Icc_le_const hφ_le fun φ _ ↦ by linarith [Real.sin_le_one φ]) ?_
    simpa [Real.sin_pi_div_two] using le_sSup_image_Icc hc ⟨le_rfl, hφ_le⟩
  have hinf : diskInfRadius (fun φ ↦ 2 * Real.sin φ) (uniformColatitudePart (Real.pi / 2) 1) 0 =
      0 := by
    rw [diskInfRadius, hS_eq]
    refine le_antisymm ?_ (sInf_image_Icc_nonneg hφ_le fun φ hφ ↦ mul_nonneg (by norm_num)
      (Real.sin_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos, hφ.1], hφ.2⟩))
    simpa [Real.sin_pi] using sInf_image_Icc_le hc ⟨hφ_le, le_rfl⟩
  have hprintedU : printedUpperSubmergedVolSum (fun φ ↦ 2 * Real.sin φ) (fun φ ↦ 2 * Real.cos φ)
      (uniformColatitudePart (Real.pi / 2) 1) = -8 * Real.pi := by
    simp only [printedUpperSubmergedVolSum, printedDiskHeight, Fin.sum_univ_one, hsup]
    rw [show (0 : Fin 1).succ = Fin.last 1 from rfl, hlast,
      show (0 : Fin 1).castSucc = 0 from rfl, h0, Real.cos_pi, Real.cos_pi_div_two]; ring
  have hprintedL : printedLowerSubmergedVolSum (fun φ ↦ 2 * Real.sin φ) (fun φ ↦ 2 * Real.cos φ)
      (uniformColatitudePart (Real.pi / 2) 1) = 0 := by
    simp only [printedLowerSubmergedVolSum, Fin.sum_univ_one, hinf]; ring
  exact ⟨hmono, h0, hlast, horder, hprintedU, hprintedL,
    by rw [hprintedU, hprintedL]; nlinarith [Real.pi_pos],
    by rw [hprintedU]; nlinarith [Real.pi_pos]⟩

private lemma deriv_eq_derivWithin_Ioo {φ_top φ : ℝ} {r_dms3 : ℝ → ℝ}
    (hφ_lt : φ_top < Real.pi) (hr3_cd : ContDiffOn ℝ 1 r_dms3 (Set.Icc φ_top Real.pi))
    (h_oo : φ ∈ Set.Ioo φ_top Real.pi) :
    deriv r_dms3 φ = derivWithin r_dms3 (Set.Icc φ_top Real.pi) φ :=
  ((hr3_cd.differentiableOn one_ne_zero φ (Set.Ioo_subset_Icc_self h_oo)).differentiableAt
    (Icc_mem_nhds h_oo.1 h_oo.2)).hasDerivAt.hasDerivWithinAt.derivWithin
    (uniqueDiffOn_Icc hφ_lt φ (Set.Ioo_subset_Icc_self h_oo)) |>.symm

private lemma integral_deriv_eq_derivWithin {φ_top a b : ℝ} {r_dms1 r_dms3 : ℝ → ℝ}
    (hφ_lt : φ_top < Real.pi) (hab : a ≤ b) (hsub : Set.Icc a b ⊆ Set.Icc φ_top Real.pi)
    (hr3_cd : ContDiffOn ℝ 1 r_dms3 (Set.Icc φ_top Real.pi)) :
    ∫ φ in a..b, Real.pi * r_dms1 φ ^ 2 * (-deriv r_dms3 φ) =
      ∫ φ in a..b,
        Real.pi * r_dms1 φ ^ 2 * (-derivWithin r_dms3 (Set.Icc φ_top Real.pi) φ) := by
  refine intervalIntegral.integral_congr_ae (MeasureTheory.ae_iff.mpr ?_)
  have hnull : {φ | ¬(φ ∈ Set.uIoc a b →
      Real.pi * r_dms1 φ ^ 2 * (-deriv r_dms3 φ) =
        Real.pi * r_dms1 φ ^ 2 * (-derivWithin r_dms3 (Set.Icc φ_top Real.pi) φ))} ⊆ {b} := by
    intro φ hbad; by_contra hneb; apply hbad; intro hmem
    rw [Set.uIoc_of_le hab] at hmem
    rw [deriv_eq_derivWithin_Ioo hφ_lt hr3_cd ⟨lt_of_le_of_lt (hsub ⟨le_rfl, hab⟩).1 hmem.1,
       lt_of_lt_of_le (lt_of_le_of_ne hmem.2 hneb) (hsub ⟨hab, le_rfl⟩).2⟩]
  exact MeasureTheory.measure_mono_null hnull (MeasureTheory.measure_singleton b)

private lemma derivWithin_nonpos_of_antitoneOn {φ_top φ : ℝ} {r_dms3 : ℝ → ℝ}
    (hφ_lt : φ_top < Real.pi) (hr3_cd : ContDiffOn ℝ 1 r_dms3 (Set.Icc φ_top Real.pi))
    (hr3_anti : AntitoneOn r_dms3 (Set.Icc φ_top Real.pi)) (hmem : φ ∈ Set.Icc φ_top Real.pi) :
    0 ≤ -derivWithin r_dms3 (Set.Icc φ_top Real.pi) φ := by
  let g := derivWithin r_dms3 (Set.Icc φ_top Real.pi) φ
  have hd_within : HasDerivWithinAt r_dms3 g (Set.Icc φ_top Real.pi) φ :=
    (hr3_cd.differentiableOn one_ne_zero φ hmem).hasDerivWithinAt
  rcases lt_or_eq_of_le hmem.2 with hφ_lt_pi | hφ_eq_pi
  · have htend := (hasDerivWithinAt_iff_tendsto_slope' (Set.notMem_Ioi.mpr le_rfl)).mp
      (hd_within.mono_of_mem_nhdsWithin (Icc_mem_nhdsGT_of_mem ⟨hmem.1, hφ_lt_pi⟩))
    have hev : ∀ᶠ x in nhdsWithin φ (Set.Ioi φ), slope r_dms3 φ x ≤ 0 := by
      filter_upwards [Ioo_mem_nhdsGT hφ_lt_pi] with x hx
      rw [slope_def_field]
      exact div_nonpos_of_nonpos_of_nonneg
        (sub_nonpos.mpr (hr3_anti hmem ⟨hmem.1.trans hx.1.le, hx.2.le⟩ hx.1.le))
        (sub_nonneg.mpr hx.1.le)
    exact neg_nonneg.mpr (le_of_tendsto htend hev)
  · have hφ_gt_top : φ_top < φ := hφ_eq_pi ▸ hφ_lt
    have htend := (hasDerivWithinAt_iff_tendsto_slope' (Set.notMem_Iio.mpr le_rfl)).mp
      (hd_within.mono_of_mem_nhdsWithin (Icc_mem_nhdsLT_of_mem ⟨hφ_gt_top, hmem.2⟩))
    have hev : ∀ᶠ x in nhdsWithin φ (Set.Iio φ), slope r_dms3 φ x ≤ 0 := by
      filter_upwards [Ioo_mem_nhdsLT hφ_gt_top] with x hx
      rw [slope_def_field]
      exact div_nonpos_of_nonneg_of_nonpos
        (sub_nonneg.mpr (hr3_anti ⟨hx.1.le, hx.2.le.trans hmem.2⟩ hmem hx.2.le))
        (sub_nonpos.mpr hx.2.le)
    exact neg_nonneg.mpr (le_of_tendsto htend hev)

private lemma exactSubmergedVol_eq_slice_sum {n : ℕ} {φ_top : ℝ} {r_dms1 r_dms3 : ℝ → ℝ}
    {φ_part : Fin (n + 1) → ℝ} (hφ_lt : φ_top < Real.pi) (hmono : Monotone φ_part)
    (h0 : φ_part 0 = φ_top) (hlast : φ_part (Fin.last n) = Real.pi)
    (hr1_cont : ContinuousOn r_dms1 (Set.Icc φ_top Real.pi))
    (hr3_cd : ContDiffOn ℝ 1 r_dms3 (Set.Icc φ_top Real.pi)) :
    exactSubmergedVol r_dms1 r_dms3 φ_top =
      ∑ i : Fin n, ∫ φ in φ_part i.castSucc..φ_part i.succ,
        Real.pi * r_dms1 φ ^ 2 * (-derivWithin r_dms3 (Set.Icc φ_top Real.pi) φ) := by
  let g := derivWithin r_dms3 (Set.Icc φ_top Real.pi)
  have hg_cont : ContinuousOn g (Set.Icc φ_top Real.pi) :=
    hr3_cd.continuousOn_derivWithin (uniqueDiffOn_Icc hφ_lt) le_rfl
  let a : ℕ → ℝ := fun k ↦ if hk : k ≤ n then φ_part ⟨k, Nat.lt_succ_of_le hk⟩ else Real.pi
  have hsum_g := intervalIntegral.sum_integral_adjacent_intervals (μ := MeasureTheory.volume)
    (a := a) (n := n) (f := fun φ ↦ Real.pi * r_dms1 φ ^ 2 * (-g φ)) fun k hk ↦ by
      have hak : a k ≤ a (k + 1) := by
        simpa [a, hk.le, Nat.succ_le_of_lt hk] using
          hmono (by simp : (⟨k, Nat.lt_succ_of_lt hk⟩ : Fin (n + 1)) ≤ ⟨k + 1, _⟩)
      have hci : ContinuousOn (fun φ ↦ Real.pi * r_dms1 φ ^ 2 * (-g φ))
          (Set.Icc φ_top Real.pi) := (continuousOn_const.mul (hr1_cont.pow 2)).mul hg_cont.neg
      refine (hci.mono ?_).intervalIntegrable
      rw [Set.uIcc_of_le hak]
      have h1 : a k ∈ Set.Icc φ_top Real.pi := by
        simpa [a, hk.le] using part_mem_Icc hmono h0 hlast ⟨k, Nat.lt_succ_of_le hk.le⟩
      have h2 : a (k + 1) ∈ Set.Icc φ_top Real.pi := by
        simpa [a, Nat.succ_le_of_lt hk] using
          part_mem_Icc hmono h0 hlast ⟨k + 1, Nat.succ_lt_succ hk⟩
      exact Set.Icc_subset_Icc h1.1 h2.2
  have ha0 : a 0 = φ_top := by simp [a, h0]
  have han : a n = Real.pi := by
    simp [a, show (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) = Fin.last n from rfl, hlast]
  have hmain := integral_deriv_eq_derivWithin (r_dms1 := r_dms1)
    hφ_lt hφ_lt.le Set.Subset.rfl hr3_cd
  have hsum_slice : ∑ i : Fin n, ∫ φ in φ_part i.castSucc..φ_part i.succ,
      Real.pi * r_dms1 φ ^ 2 * (-g φ) =
      ∑ k ∈ Finset.range n, ∫ x in a k..a (k + 1), Real.pi * r_dms1 x ^ 2 * (-g x) := by
    trans ∑ i : Fin n, ∫ φ in a i..a (i + 1), Real.pi * r_dms1 φ ^ 2 * (-g φ)
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [a, i.isLt.le, ↓reduceDIte, Nat.succ_le_of_lt i.isLt]; rfl
    · simp only [Fin.sum_univ_eq_sum_range
        (fun k ↦ ∫ x in a k..a (k + 1), Real.pi * r_dms1 x ^ 2 * (-g x))]
  rw [exactSubmergedVol, hmain, hsum_slice, hsum_g, ha0, han]

/-- **Darboux Sandwich for Submerged Volume**:
for any nonincreasing `C^1` vertical coordinate profile `r_{dms_3}` and continuous nonnegative
radial profile `r_{dms_1}` on `[φ_top, π]`, the exact submerged volume lies between the lower and
upper Darboux disk sums. -/
theorem lowerSubmergedVolSum_le_exact_le_upperSubmergedVolSum {n : ℕ} {φ_top : ℝ}
    {r_dms1 r_dms3 : ℝ → ℝ} {φ_part : Fin (n + 1) → ℝ} (hφ : φ_top ≤ Real.pi)
    (hmono : Monotone φ_part) (h0 : φ_part 0 = φ_top) (hlast : φ_part (Fin.last n) = Real.pi)
    (hr1_cont : ContinuousOn r_dms1 (Set.Icc φ_top Real.pi))
    (hr1_nonneg : ∀ φ ∈ Set.Icc φ_top Real.pi, 0 ≤ r_dms1 φ)
    (hr3_cd : ContDiffOn ℝ 1 r_dms3 (Set.Icc φ_top Real.pi))
    (hr3_anti : AntitoneOn r_dms3 (Set.Icc φ_top Real.pi)) :
    0 ≤ lowerSubmergedVolSum r_dms1 r_dms3 φ_part ∧
      lowerSubmergedVolSum r_dms1 r_dms3 φ_part ≤ exactSubmergedVol r_dms1 r_dms3 φ_top ∧
      exactSubmergedVol r_dms1 r_dms3 φ_top ≤ upperSubmergedVolSum r_dms1 r_dms3 φ_part := by
  have hlower_nonneg : 0 ≤ lowerSubmergedVolSum r_dms1 r_dms3 φ_part :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (mul_nonneg Real.pi_pos.le (sq_nonneg _))
      (diskHeight_nonneg hmono h0 hlast hr3_anti i)
  rcases eq_or_lt_of_le hφ with rfl | hφ_lt
  · have hall : ∀ k : Fin (n + 1), φ_part k = Real.pi := fun k ↦
      le_antisymm (hlast ▸ hmono (Fin.le_last k)) (h0 ▸ hmono (Fin.zero_le k))
    simp [lowerSubmergedVolSum, upperSubmergedVolSum, exactSubmergedVol, diskHeight, hall]
  · let g : ℝ → ℝ := derivWithin r_dms3 (Set.Icc φ_top Real.pi)
    have hg_cont : ContinuousOn g (Set.Icc φ_top Real.pi) :=
      hr3_cd.continuousOn_derivWithin (uniqueDiffOn_Icc hφ_lt) le_rfl
    have hslice_bounds : ∀ i : Fin n,
        Real.pi * diskInfRadius r_dms1 φ_part i ^ 2 * diskHeight r_dms3 φ_part i ≤
          ∫ φ in φ_part i.castSucc..φ_part i.succ, Real.pi * r_dms1 φ ^ 2 * (-g φ) ∧
        ∫ φ in φ_part i.castSucc..φ_part i.succ, Real.pi * r_dms1 φ ^ 2 * (-g φ) ≤
          Real.pi * diskSupRadius r_dms1 φ_part i ^ 2 * diskHeight r_dms3 φ_part i := by
      intro i; set u := φ_part i.castSucc; set v := φ_part i.succ
      have huv : u ≤ v := hmono (Fin.castSucc_le_succ i)
      rcases eq_or_lt_of_le huv with heq | _huv_lt
      · simp [u, v, diskHeight, heq]
      · have hsub : Set.Icc u v ⊆ Set.Icc φ_top Real.pi := slice_Icc_subset hmono h0 hlast i
        have hr1_ab : ContinuousOn r_dms1 (Set.Icc u v) := hr1_cont.mono hsub
        have hg_nonneg : ∀ φ ∈ Set.Icc u v, 0 ≤ -g φ := fun φ hφ_ab ↦
          derivWithin_nonpos_of_antitoneOn hφ_lt hr3_cd hr3_anti (hsub hφ_ab)
        have hIoc : ∀ {F : ℝ → ℝ}, ContinuousOn F (Set.Icc u v) →
            IntervalIntegrable F MeasureTheory.volume u v := fun hF ↦ by
          rw [intervalIntegrable_iff_integrableOn_Ioc_of_le huv]
          exact hF.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
        have hint_g : IntervalIntegrable (fun φ ↦ -g φ) MeasureTheory.volume u v :=
          hIoc (hg_cont.mono hsub).neg
        have hint_mid : IntervalIntegrable (fun φ ↦ Real.pi * r_dms1 φ ^ 2 * (-g φ))
            MeasureTheory.volume u v :=
          hIoc ((continuousOn_const.mul (hr1_ab.pow 2)).mul (hg_cont.mono hsub).neg)
        have hftc : ∫ φ in u..v, (-g φ) = diskHeight r_dms3 φ_part i := by
          have hderiv_neg : ∀ φ ∈ Set.Ioo u v, HasDerivAt (fun x ↦ -r_dms3 x) (-g φ) φ := by
            intro φ hφ_ab
            have h_oo : φ ∈ Set.Ioo φ_top Real.pi :=
              ⟨lt_of_le_of_lt (hsub ⟨le_rfl, huv⟩).1 hφ_ab.1,
               lt_of_lt_of_le hφ_ab.2 (hsub ⟨huv, le_rfl⟩).2⟩
            have hd := ((hr3_cd.differentiableOn one_ne_zero φ
              (Set.Ioo_subset_Icc_self h_oo)).differentiableAt
              (Icc_mem_nhds h_oo.1 h_oo.2)).hasDerivAt
            rw [show g φ = deriv r_dms3 φ from (deriv_eq_derivWithin_Ioo hφ_lt hr3_cd h_oo).symm]
            exact (hd.deriv ▸ hd).neg
          rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le huv
            (hr3_cd.continuousOn.mono hsub).neg hderiv_neg hint_g]
          simp [diskHeight, u, v]; ring
        have hinf_nonneg := sInf_image_Icc_nonneg huv fun φ hφ_ab ↦ hr1_nonneg φ (hsub hφ_ab)
        have hci : ∀ c : ℝ, IntervalIntegrable (fun φ ↦ Real.pi * c ^ 2 * (-g φ))
            MeasureTheory.volume u v := fun c ↦
          hIoc (continuousOn_const.mul (hg_cont.mono hsub).neg)
        have hlow := intervalIntegral.integral_mono_on huv
          (hci (diskInfRadius r_dms1 φ_part i)) hint_mid fun φ hφ_ab ↦ by
            have hsq := sq_le_sq' (by linarith [hinf_nonneg, hr1_nonneg φ (hsub hφ_ab)])
              (sInf_image_Icc_le hr1_ab hφ_ab)
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq Real.pi_pos.le)
              (hg_nonneg φ hφ_ab)
        have hup := intervalIntegral.integral_mono_on huv hint_mid
          (hci (diskSupRadius r_dms1 φ_part i)) fun φ hφ_ab ↦ by
            have hle_sup := le_sSup_image_Icc hr1_ab hφ_ab
            have hsq := sq_le_sq'
              (by linarith [(hr1_nonneg φ (hsub hφ_ab)).trans hle_sup, hr1_nonneg φ (hsub hφ_ab)])
              hle_sup
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq Real.pi_pos.le)
              (hg_nonneg φ hφ_ab)
        rw [intervalIntegral.integral_const_mul, hftc] at hlow hup; exact ⟨hlow, hup⟩
    rw [exactSubmergedVol_eq_slice_sum hφ_lt hmono h0 hlast hr1_cont hr3_cd,
      lowerSubmergedVolSum, upperSubmergedVolSum]
    exact ⟨hlower_nonneg, Finset.sum_le_sum fun i _ ↦ (hslice_bounds i).1,
      Finset.sum_le_sum fun i _ ↦ (hslice_bounds i).2⟩

/-- Uniform Darboux oscillation sum convergence to `0` on `[φ_top, π]` for any continuous
function `g` weighted by `diskHeight h` of an antitone profile `h`. -/
theorem tendsto_darboux_diff_zero {φ_top : ℝ} (C : ℝ) (hC : 0 ≤ C) {g h : ℝ → ℝ}
    (hφ : φ_top ≤ Real.pi) (hg_cont : ContinuousOn g (Set.Icc φ_top Real.pi))
    (hh_anti : AntitoneOn h (Set.Icc φ_top Real.pi)) :
    Filter.Tendsto (fun n : ℕ ↦ ∑ i : Fin n,
        C * (sSup (g '' Set.Icc (uniformColatitudePart φ_top n i.castSucc)
              (uniformColatitudePart φ_top n i.succ)) -
            sInf (g '' Set.Icc (uniformColatitudePart φ_top n i.castSucc)
              (uniformColatitudePart φ_top n i.succ))) *
          diskHeight h (uniformColatitudePart φ_top n) i)
      Filter.atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  rcases eq_or_lt_of_le hφ with rfl | _hφ_lt
  · refine ⟨1, fun n _ ↦ ?_⟩
    have hdiff0 : ∀ i : Fin n, diskHeight h (uniformColatitudePart Real.pi n) i = 0 := fun i ↦ by
      simp [diskHeight, uniformColatitudePart]
    have hsum0 : ∑ i : Fin n, C * (sSup (g '' Set.Icc
        (uniformColatitudePart Real.pi n i.castSucc) (uniformColatitudePart Real.pi n i.succ)) -
        sInf (g '' Set.Icc (uniformColatitudePart Real.pi n i.castSucc)
          (uniformColatitudePart Real.pi n i.succ))) *
        diskHeight h (uniformColatitudePart Real.pi n) i = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by rw [hdiff0 i, mul_zero]
    rw [Real.dist_eq, sub_zero, hsum0, abs_zero]; exact hε
  · set ΔH : ℝ := h φ_top - h Real.pi
    have hΔH_nonneg : 0 ≤ ΔH := sub_nonneg.mpr (hh_anti ⟨le_rfl, hφ⟩ ⟨hφ, le_rfl⟩ hφ)
    set η : ℝ := ε / (2 * (C + 1) * (ΔH + 1))
    obtain ⟨δ, hδ_pos, hδ_spec⟩ := Metric.uniformContinuousOn_iff.mp
      (isCompact_Icc.uniformContinuousOn_of_continuous hg_cont) η (by positivity)
    obtain ⟨N, hN⟩ := exists_nat_gt ((Real.pi - φ_top) / δ)
    refine ⟨max 1 N, fun n hn ↦ ?_⟩
    have hn1 : 1 ≤ n := le_trans (le_max_left 1 N) hn
    have hstep_lt : (Real.pi - φ_top) / (n : ℝ) < δ := (div_lt_iff₀ (Nat.cast_pos.mpr hn1)).mpr
      (((div_lt_iff₀ hδ_pos).mp (lt_of_lt_of_le hN
        (by exact_mod_cast le_trans (le_max_right 1 N) hn))).trans_eq (mul_comm _ _))
    have hmono := uniformColatitudePart_monotone hφ n
    have h0 := uniformColatitudePart_zero φ_top n
    have hlast := uniformColatitudePart_last φ_top hn1
    set p := uniformColatitudePart φ_top n
    have hterm_nonneg : ∀ i : Fin n, 0 ≤ C * (sSup (g '' Set.Icc (p i.castSucc) (p i.succ)) -
        sInf (g '' Set.Icc (p i.castSucc) (p i.succ))) * diskHeight h p i := fun i ↦ by
      have hab := hmono (Fin.castSucc_le_succ i); have hsub := slice_Icc_subset hmono h0 hlast i
      exact mul_nonneg (mul_nonneg hC (sub_nonneg.mpr ((sInf_image_Icc_le (hg_cont.mono hsub)
        ⟨le_rfl, hab⟩).trans (le_sSup_image_Icc (hg_cont.mono hsub) ⟨le_rfl, hab⟩))))
        (diskHeight_nonneg hmono h0 hlast hh_anti i)
    have hterm_le : ∀ i : Fin n, C * (sSup (g '' Set.Icc (p i.castSucc) (p i.succ)) -
        sInf (g '' Set.Icc (p i.castSucc) (p i.succ))) * diskHeight h p i ≤
        C * η * diskHeight h p i := by
      intro i; have hab := hmono (Fin.castSucc_le_succ i)
      have hsub := slice_Icc_subset hmono h0 hlast i
      have hne : (Set.Icc (p i.castSucc) (p i.succ)).Nonempty := Set.nonempty_Icc.mpr hab
      obtain ⟨x_max, hx_max, hxmax_g⟩ := isCompact_Icc.exists_isMaxOn hne (hg_cont.mono hsub)
      obtain ⟨x_min, hx_min, hxmin_g⟩ := isCompact_Icc.exists_isMinOn hne (hg_cont.mono hsub)
      have hxmax : g x_max = sSup (g '' Set.Icc (p i.castSucc) (p i.succ)) :=
        le_antisymm (le_sSup_image_Icc (hg_cont.mono hsub) hx_max)
          (csSup_le (hne.image g) fun _ ⟨z, hz, hy⟩ ↦ hy ▸ hxmax_g hz)
      have hxmin : g x_min = sInf (g '' Set.Icc (p i.castSucc) (p i.succ)) :=
        le_antisymm (le_csInf (hne.image g) fun _ ⟨z, hz, hy⟩ ↦ hy ▸ hxmin_g hz)
          (sInf_image_Icc_le (hg_cont.mono hsub) hx_min)
      have hdist : dist x_max x_min < δ := by
        rw [Real.dist_eq]; have hstep := uniformColatitudePart_succ_sub φ_top i
        have habs : |x_max - x_min| ≤ p i.succ - p i.castSucc :=
          abs_sub_le_iff.mpr ⟨by linarith [hx_max.2, hx_min.1], by linarith [hx_min.2, hx_max.1]⟩
        linarith
      have hosc : sSup (g '' Set.Icc (p i.castSucc) (p i.succ)) -
          sInf (g '' Set.Icc (p i.castSucc) (p i.succ)) ≤ η := by
        rw [← hxmax, ← hxmin]
        exact (le_abs_self _).trans ((Real.dist_eq _ _).symm.trans_le
          (hδ_spec x_max (hsub hx_max) x_min (hsub hx_min) hdist).le)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hosc hC)
        (diskHeight_nonneg hmono h0 hlast hh_anti i)
    have hsum_le : ∑ i : Fin n, C * (sSup (g '' Set.Icc (p i.castSucc) (p i.succ)) -
        sInf (g '' Set.Icc (p i.castSucc) (p i.succ))) * diskHeight h p i ≤ C * η * ΔH := by
      calc _ ≤ ∑ i : Fin n, C * η * diskHeight h p i := Finset.sum_le_sum fun i _ ↦ hterm_le i
        _ = C * η * ∑ i : Fin n, diskHeight h p i := by rw [← Finset.mul_sum]
        _ = C * η * ΔH := by rw [sum_diskHeight_eq, h0, hlast]
    have hbound_lt : C * η * ΔH < ε := by
      have hcalc : (C + 1) * (ΔH + 1) * η = ε / 2 := by
        simp only [η]
        field_simp [show (0 : ℝ) < C + 1 by linarith, show (0 : ℝ) < ΔH + 1 by linarith]
      have hle : C * η * ΔH ≤ (C + 1) * (ΔH + 1) * η := by
        calc C * η * ΔH = C * ΔH * η := by ring
          _ ≤ (C + 1) * (ΔH + 1) * η := mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
      linarith
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (Finset.sum_nonneg fun i _ ↦ hterm_nonneg i)]
    exact hsum_le.trans_lt hbound_lt

/-- **Convergence of Submerged Volume Darboux Sums**: along uniform partitions of `[φ_top, π]`,
`U_n - L_n → 0` as `n → ∞`. -/
theorem tendsto_submergedVolSum_diff_zero {φ_top : ℝ} {r_dms1 r_dms3 : ℝ → ℝ}
    (hφ : φ_top ≤ Real.pi) (hr1_cont : ContinuousOn r_dms1 (Set.Icc φ_top Real.pi))
    (hr1_nonneg : ∀ φ ∈ Set.Icc φ_top Real.pi, 0 ≤ r_dms1 φ)
    (hr3_anti : AntitoneOn r_dms3 (Set.Icc φ_top Real.pi)) :
    Filter.Tendsto (fun n ↦
        upperSubmergedVolSum r_dms1 r_dms3 (uniformColatitudePart φ_top n) -
        lowerSubmergedVolSum r_dms1 r_dms3 (uniformColatitudePart φ_top n))
      Filter.atTop (nhds 0) := by
  obtain ⟨x_max, _, hxmax⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr hφ) hr1_cont
  set M : ℝ := max 0 (r_dms1 x_max)
  have hr1_le_M : ∀ φ ∈ Set.Icc φ_top Real.pi, r_dms1 φ ≤ M :=
    fun φ hφ_mem ↦ (hxmax hφ_mem).trans (le_max_right 0 _)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_darboux_diff_zero (2 * Real.pi * M) (by positivity) hφ hr1_cont hr3_anti) ?_ ?_
  · intro n
    rcases eq_or_lt_of_le (Nat.zero_le n) with rfl | hn_pos
    · simp [upperSubmergedVolSum, lowerSubmergedVolSum]
    · have hmono := uniformColatitudePart_monotone hφ n
      have h0 := uniformColatitudePart_zero φ_top n
      have hlast := uniformColatitudePart_last φ_top hn_pos
      dsimp only; rw [upperSubmergedVolSum_def, lowerSubmergedVolSum_def, ← Finset.sum_sub_distrib]
      refine Finset.sum_nonneg fun i _ ↦ ?_
      have hab := hmono (Fin.castSucc_le_succ i); have hsub := slice_Icc_subset hmono h0 hlast i
      have hinf_nonneg := sInf_image_Icc_nonneg hab fun φ hφ_ab ↦ hr1_nonneg φ (hsub hφ_ab)
      have hinf_le_sup := (sInf_image_Icc_le (hr1_cont.mono hsub) ⟨le_rfl, hab⟩).trans
        (le_sSup_image_Icc (hr1_cont.mono hsub) ⟨le_rfl, hab⟩)
      have hmul := mul_nonneg (sub_nonneg.mpr (mul_le_mul_of_nonneg_left
        (sq_le_sq' (by linarith) hinf_le_sup) Real.pi_pos.le))
        (diskHeight_nonneg hmono h0 hlast hr3_anti i)
      simpa only [diskSupRadius, diskInfRadius, sub_mul] using hmul
  · intro n
    rcases eq_or_lt_of_le (Nat.zero_le n) with rfl | hn_pos
    · simp [upperSubmergedVolSum, lowerSubmergedVolSum]
    · have hmono := uniformColatitudePart_monotone hφ n
      have h0 := uniformColatitudePart_zero φ_top n
      have hlast := uniformColatitudePart_last φ_top hn_pos
      set p := uniformColatitudePart φ_top n
      dsimp only; rw [upperSubmergedVolSum_def, lowerSubmergedVolSum_def, ← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hab := hmono (Fin.castSucc_le_succ i); have hsub := slice_Icc_subset hmono h0 hlast i
      have hinf_nonneg : 0 ≤ diskInfRadius r_dms1 p i :=
        sInf_image_Icc_nonneg hab fun φ hφ_ab ↦ hr1_nonneg φ (hsub hφ_ab)
      have hinf_le_sup : diskInfRadius r_dms1 p i ≤ diskSupRadius r_dms1 p i :=
        (sInf_image_Icc_le (hr1_cont.mono hsub) ⟨le_rfl, hab⟩).trans
          (le_sSup_image_Icc (hr1_cont.mono hsub) ⟨le_rfl, hab⟩)
      have hsup_le_M : diskSupRadius r_dms1 p i ≤ M :=
        sSup_image_Icc_le_const hab fun φ hφ_ab ↦ hr1_le_M φ (hsub hφ_ab)
      have hdiff_sq : Real.pi * diskSupRadius r_dms1 p i ^ 2 -
          Real.pi * diskInfRadius r_dms1 p i ^ 2 ≤
          2 * Real.pi * M * (diskSupRadius r_dms1 p i - diskInfRadius r_dms1 p i) := by
        rw [show Real.pi * diskSupRadius r_dms1 p i ^ 2 - Real.pi * diskInfRadius r_dms1 p i ^ 2 =
          Real.pi * (diskSupRadius r_dms1 p i + diskInfRadius r_dms1 p i) *
            (diskSupRadius r_dms1 p i - diskInfRadius r_dms1 p i) by ring]
        exact mul_le_mul_of_nonneg_right
          (by nlinarith [Real.pi_pos, hsup_le_M, hinf_le_sup]) (sub_nonneg.mpr hinf_le_sup)
      simpa [diskSupRadius, diskInfRadius, sub_mul, mul_assoc] using
        mul_le_mul_of_nonneg_right hdiff_sq (diskHeight_nonneg hmono h0 hlast hr3_anti i)

/-- Convergence of upper submerged volume Darboux sums to `exactSubmergedVol`. -/
theorem tendsto_upperSubmergedVolSum_exact {φ_top : ℝ} {r_dms1 r_dms3 : ℝ → ℝ}
    (hφ : φ_top ≤ Real.pi) (hr1_cont : ContinuousOn r_dms1 (Set.Icc φ_top Real.pi))
    (hr1_nonneg : ∀ φ ∈ Set.Icc φ_top Real.pi, 0 ≤ r_dms1 φ)
    (hr3_cd : ContDiffOn ℝ 1 r_dms3 (Set.Icc φ_top Real.pi))
    (hr3_anti : AntitoneOn r_dms3 (Set.Icc φ_top Real.pi)) :
    Filter.Tendsto (fun n ↦ upperSubmergedVolSum r_dms1 r_dms3 (uniformColatitudePart φ_top n))
      Filter.atTop (nhds (exactSubmergedVol r_dms1 r_dms3 φ_top)) := by
  have hadd := (tendsto_submergedVolSum_diff_zero hφ hr1_cont hr1_nonneg hr3_anti).const_add
    (exactSubmergedVol r_dms1 r_dms3 φ_top)
  rw [add_zero] at hadd
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hadd ?_ ?_ <;>
  · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    linarith [lowerSubmergedVolSum_le_exact_le_upperSubmergedVolSum hφ
      (uniformColatitudePart_monotone hφ n) (uniformColatitudePart_zero φ_top n)
      (uniformColatitudePart_last φ_top hn) hr1_cont hr1_nonneg hr3_cd hr3_anti]

/-- Convergence of lower submerged volume Darboux sums to `exactSubmergedVol`. -/
theorem tendsto_lowerSubmergedVolSum_exact {φ_top : ℝ} {r_dms1 r_dms3 : ℝ → ℝ}
    (hφ : φ_top ≤ Real.pi) (hr1_cont : ContinuousOn r_dms1 (Set.Icc φ_top Real.pi))
    (hr1_nonneg : ∀ φ ∈ Set.Icc φ_top Real.pi, 0 ≤ r_dms1 φ)
    (hr3_cd : ContDiffOn ℝ 1 r_dms3 (Set.Icc φ_top Real.pi))
    (hr3_anti : AntitoneOn r_dms3 (Set.Icc φ_top Real.pi)) :
    Filter.Tendsto (fun n ↦ lowerSubmergedVolSum r_dms1 r_dms3 (uniformColatitudePart φ_top n))
      Filter.atTop (nhds (exactSubmergedVol r_dms1 r_dms3 φ_top)) := by
  have hsub := tendsto_const_nhds (x := exactSubmergedVol r_dms1 r_dms3 φ_top) |>.sub
    (tendsto_submergedVolSum_diff_zero hφ hr1_cont hr1_nonneg hr3_anti)
  rw [sub_zero] at hsub
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hsub tendsto_const_nhds ?_ ?_ <;>
  · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    linarith [lowerSubmergedVolSum_le_exact_le_upperSubmergedVolSum hφ
      (uniformColatitudePart_monotone hφ n) (uniformColatitudePart_zero φ_top n)
      (uniformColatitudePart_last φ_top hn) hr1_cont hr1_nonneg hr3_cd hr3_anti]

/-- For every tolerance `ε > 0`, sufficiently fine uniform partitions satisfy `U_n - L_n < ε`. -/
theorem exists_submergedVolSum_diff_lt {φ_top : ℝ} {r_dms1 r_dms3 : ℝ → ℝ}
    (hφ : φ_top ≤ Real.pi) (hr1_cont : ContinuousOn r_dms1 (Set.Icc φ_top Real.pi))
    (hr1_nonneg : ∀ φ ∈ Set.Icc φ_top Real.pi, 0 ≤ r_dms1 φ)
    (hr3_anti : AntitoneOn r_dms3 (Set.Icc φ_top Real.pi)) {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀,
      upperSubmergedVolSum r_dms1 r_dms3 (uniformColatitudePart φ_top n) -
        lowerSubmergedVolSum r_dms1 r_dms3 (uniformColatitudePart φ_top n) < ε := by
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp
    (tendsto_submergedVolSum_diff_zero hφ hr1_cont hr1_nonneg hr3_anti) ε hε
  refine ⟨N₀, fun n hn ↦ ?_⟩
  have hd := hN₀ n hn; rw [Real.dist_eq, sub_zero] at hd; exact (le_abs_self _).trans_lt hd

/-- **Archimedes Spherical-Cap Benchmark**: exact submerged volume of an undeformed sphere of
radius `r` wetted from colatitude `φ_top` to `π`. -/
theorem exactSubmergedVol_undeformed_sphere (r φ_top : ℝ) :
    exactSubmergedVol (fun φ ↦ r * Real.sin φ) (fun φ ↦ r * Real.cos φ) φ_top =
      Real.pi * r ^ 3 / 3 * (2 + 3 * Real.cos φ_top - Real.cos φ_top ^ 3) := by
  rw [exactSubmergedVol]
  have heq : ∫ φ in φ_top..Real.pi,
      Real.pi * (r * Real.sin φ) ^ 2 * (-deriv (fun x ↦ r * Real.cos x) φ) =
      ∫ φ in φ_top..Real.pi, Real.pi * r ^ 3 * Real.sin φ ^ 3 := by
    refine intervalIntegral.integral_congr fun φ _ ↦ ?_
    have hd : deriv (fun x ↦ r * Real.cos x) φ = -r * Real.sin φ := by
      rw [((Real.hasDerivAt_cos φ).const_mul r).deriv]; ring
    rw [hd]; ring
  rw [heq]
  let F : ℝ → ℝ := fun φ ↦ Real.pi * r ^ 3 * (-Real.cos φ + Real.cos φ ^ 3 / 3)
  have hF : ∀ φ ∈ Set.uIcc φ_top Real.pi,
      HasDerivAt F (Real.pi * r ^ 3 * Real.sin φ ^ 3) φ := by
    intro φ _
    have hd1 : HasDerivAt (fun x ↦ -Real.cos x) (Real.sin φ) φ := by
      convert (Real.hasDerivAt_cos φ).neg using 1; simp only [neg_neg]
    have hd2 : HasDerivAt (fun x ↦ Real.cos x ^ 3 / 3) (-(Real.cos φ ^ 2 * Real.sin φ)) φ := by
      convert ((Real.hasDerivAt_cos φ).pow 3).div_const 3 using 1; ring
    have hd := (hd1.add hd2).const_mul (Real.pi * r ^ 3)
    have hpyth : 1 - Real.cos φ ^ 2 = Real.sin φ ^ 2 := by linarith [Real.sin_sq_add_cos_sq φ]
    have halg : Real.pi * r ^ 3 * (Real.sin φ + -(Real.cos φ ^ 2 * Real.sin φ)) =
        Real.pi * r ^ 3 * Real.sin φ ^ 3 := by
      calc Real.pi * r ^ 3 * (Real.sin φ + -(Real.cos φ ^ 2 * Real.sin φ))
          = Real.pi * r ^ 3 * (Real.sin φ * (1 - Real.cos φ ^ 2)) := by ring
        _ = Real.pi * r ^ 3 * Real.sin φ ^ 3 := by rw [hpyth]; ring
    exact halg ▸ hd
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
    ((continuous_const.mul (Real.continuous_sin.pow 3)).intervalIntegrable _ _)]
  simp only [F, Real.cos_pi]; ring

/-- Hemisphere specialization (`φ_top = π/2`): `2 / 3 * π * r^3`. -/
theorem exactSubmergedVol_undeformed_hemisphere (r : ℝ) :
    exactSubmergedVol (fun φ ↦ r * Real.sin φ) (fun φ ↦ r * Real.cos φ) (Real.pi / 2) =
      2 / 3 * Real.pi * r ^ 3 := by
  rw [exactSubmergedVol_undeformed_sphere, Real.cos_pi_div_two]; ring

/-- Full sphere specialization (`φ_top = 0`): `4 / 3 * π * r^3`. -/
theorem exactSubmergedVol_undeformed_full_sphere (r : ℝ) :
    exactSubmergedVol (fun φ ↦ r * Real.sin φ) (fun φ ↦ r * Real.cos φ) 0 =
      4 / 3 * Real.pi * r ^ 3 := by
  rw [exactSubmergedVol_undeformed_sphere, Real.cos_zero]; ring

/-- Joint non-vacuity check: for `0 ≤ r` and `φ_top ∈ [0, π]`, the undeformed sphere satisfies
all Darboux volume sandwich hypotheses on uniform partitions. -/
theorem undeformed_sphere_submergedVol_sandwich {r φ_top : ℝ} (hr : 0 ≤ r)
    (hφ0 : 0 ≤ φ_top) (hφπ : φ_top ≤ Real.pi) {n : ℕ} (hn : 1 ≤ n) :
    0 ≤ lowerSubmergedVolSum (fun φ ↦ r * Real.sin φ) (fun φ ↦ r * Real.cos φ)
      (uniformColatitudePart φ_top n) ∧
    lowerSubmergedVolSum (fun φ ↦ r * Real.sin φ) (fun φ ↦ r * Real.cos φ)
      (uniformColatitudePart φ_top n) ≤
      Real.pi * r ^ 3 / 3 * (2 + 3 * Real.cos φ_top - Real.cos φ_top ^ 3) ∧
    Real.pi * r ^ 3 / 3 * (2 + 3 * Real.cos φ_top - Real.cos φ_top ^ 3) ≤
      upperSubmergedVolSum (fun φ ↦ r * Real.sin φ) (fun φ ↦ r * Real.cos φ)
        (uniformColatitudePart φ_top n) := by
  have hsub : Set.Icc φ_top Real.pi ⊆ Set.Icc 0 Real.pi := Set.Icc_subset_Icc_left hφ0
  have hsin : ContinuousOn (fun φ ↦ r * Real.sin φ) (Set.Icc φ_top Real.pi) :=
    (continuous_const.mul Real.continuous_sin).continuousOn
  have hcos : ContDiffOn ℝ 1 (fun φ ↦ r * Real.cos φ) (Set.Icc φ_top Real.pi) :=
    (contDiff_const.mul Real.contDiff_cos).contDiffOn
  have hs := lowerSubmergedVolSum_le_exact_le_upperSubmergedVolSum hφπ
    (uniformColatitudePart_monotone hφπ n) (uniformColatitudePart_zero φ_top n)
    (uniformColatitudePart_last φ_top hn) hsin
    (fun φ hφ_mem ↦ mul_nonneg hr (Real.sin_nonneg_of_mem_Icc (hsub hφ_mem))) hcos
    (fun x hx y hy hxy ↦ mul_le_mul_of_nonneg_left
      (Real.strictAntiOn_cos.antitoneOn (hsub hx) (hsub hy) hxy) hr)
  rwa [exactSubmergedVol_undeformed_sphere] at hs

end SubmergedVolume

attribute [nolint defsWithUnderscore]
  diskHeight printedDiskHeight diskSupRadius diskInfRadius upperSubmergedVolSum
  lowerSubmergedVolSum printedUpperSubmergedVolSum printedLowerSubmergedVolSum
  exactSubmergedVol uniformColatitudePart

end Papers.arxiv_2201_08942
