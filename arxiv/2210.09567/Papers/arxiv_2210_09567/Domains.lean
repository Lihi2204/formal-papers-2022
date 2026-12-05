module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liudmyla Kryvonos, "Almost optimal
   polynomial approximation on convex sets in $\mathbb{C}$", arXiv:2210.09567 (v1),
   https://arxiv.org/abs/2210.09567. Original paper copyright (c) 2022 Liudmyla Kryvonos,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5 of CC BY 4.0). Modifications: mathematical statements and proofs translated
   and formalized in Lean 4; no endorsement by the original author is implied.
   See README.md.
-/

public import Papers.arxiv_2210_09567.Defs
public import TauCeti.Geometry.Polygon.Simple

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Topology.Algebra.Polynomial

/-!
# Double-Sector Domains, Origin Analyticity, Slit/Sector Discs, and Convex Polygons

Domain geometry carriers for `arXiv:2210.09567v1`: symmetric double-sector ("bowtie") domains and
origin-analyticity witnesses, open sector and slit unit discs, and convex polygons with open sides
and exterior angle bisector rays.

## Main declarations

* `Papers.«arxiv-2210.09567».doubleSectorSet`,
  `Papers.«arxiv-2210.09567».mem_doubleSectorSet_iff_abs_im_le`,
  `Papers.«arxiv-2210.09567».interior_doubleSectorSet_eq`,
  `Papers.«arxiv-2210.09567».frontier_doubleSectorSet_eq`,
  `Papers.«arxiv-2210.09567».isConnected_compl_doubleSectorSet`,
  `Papers.«arxiv-2210.09567».IsAnalyticAtOriginOn`, `Papers.«arxiv-2210.09567».rightSectorId`,
  `Papers.«arxiv-2210.09567».memDiskAlgebraOn_rightSectorId`,
  `Papers.«arxiv-2210.09567».not_isAnalyticAtOriginOn_rightSectorId`.
* `Papers.«arxiv-2210.09567».openSectorDisc`, `Papers.«arxiv-2210.09567».slitUnitDisc`.
* `Papers.«arxiv-2210.09567».IsConvexPolygon`, `Papers.«arxiv-2210.09567».openPolygonSide`,
  `Papers.«arxiv-2210.09567».inwardBisectorUnit`, `Papers.«arxiv-2210.09567».exteriorBisectorRay`.

## Source correspondence

In `main.tex` (`arXiv:2210.09567v1`):
* Section 1, lines 96--102 (`\label{AngleDom}`): `doubleSectorSet`,
  `mem_doubleSectorSet_iff_abs_im_le`, `isCompact_doubleSectorSet`, `interior_doubleSectorSet_eq`,
  `frontier_doubleSectorSet_eq`, `isConnected_compl_doubleSectorSet`, `IsAnalyticAtOriginOn`,
  `rightSectorId`.
* Section 1, lines 107--118 (`\label{polygon}`) and Section 5, lines 457--472:
  `openSectorDisc`, `slitUnitDisc`, `IsConvexPolygon`, `openPolygonSide`, `inwardBisectorUnit`,
  `exteriorBisectorRay`.
-/

public section

namespace Papers.arxiv_2210_09567

open Complex Filter Metric Polynomial Set Topology
open scoped Pointwise Real

private lemma isConnected_norm_gt_one : IsConnected {w : ℂ | 1 < ‖w‖} := by
  let p : ℝ × ℝ → ℂ := fun x ↦ (x.1 : ℂ) * Complex.exp ((x.2 : ℂ) * Complex.I)
  have himg : p '' (Ioi (1 : ℝ) ×ˢ (univ : Set ℝ)) = {w : ℂ | 1 < ‖w‖} := by
    apply Set.ext; intro w
    refine ⟨?_, fun hw ↦ ⟨(‖w‖, w.arg), ⟨hw, mem_univ _⟩, Complex.norm_mul_exp_arg_mul_I w⟩⟩
    rintro ⟨⟨ρ, θ⟩, ⟨hρ, -⟩, rfl⟩; simp only [p, Set.mem_ofPred_eq, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (zero_lt_one.trans hρ).le, Complex.norm_exp_ofReal_mul_I, mul_one]
    exact hρ
  exact himg ▸ (isConnected_Ioi.prod isConnected_univ).image p (by fun_prop)

/-- Compact symmetric double-sector ("bowtie") set of opening angle $\alpha\pi$ and radius $R$. -/
def doubleSectorSet (α R : ℝ) : Set ℂ :=
  {z : ℂ | ‖z‖ ≤ R ∧ (z = 0 ∨ |z.arg| ≤ α * Real.pi / 2 ∨ |(-z).arg| ≤ α * Real.pi / 2)}

/-- Definitional formula for `doubleSectorSet`. -/
theorem doubleSectorSet_def (α R : ℝ) : doubleSectorSet α R =
    {z : ℂ | ‖z‖ ≤ R ∧ (z = 0 ∨ |z.arg| ≤ α * Real.pi / 2 ∨ |(-z).arg| ≤ α * Real.pi / 2)} := by rfl

/-- The origin belongs to `doubleSectorSet α R` whenever $0 \le R$. -/
theorem zero_mem_doubleSectorSet (α : ℝ) {R : ℝ} (hR : 0 ≤ R) :
    (0 : ℂ) ∈ doubleSectorSet α R := ⟨by simpa using hR, Or.inl rfl⟩

@[simp, grind =] theorem neg_mem_doubleSectorSet_iff (α R : ℝ) (z : ℂ) :
    -z ∈ doubleSectorSet α R ↔ z ∈ doubleSectorSet α R := by
  simp only [doubleSectorSet, Set.mem_ofPred_eq, norm_neg, neg_eq_zero, neg_neg]; tauto

private lemma arg_doubleSector_pos_re_iff {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) {z : ℂ}
    (hz_re : 0 < z.re) : (z = 0 ∨ |z.arg| ≤ α * Real.pi / 2 ∨ |(-z).arg| ≤ α * Real.pi / 2) ↔
      |z.im| ≤ z.re * Real.tan (α * Real.pi / 2) := by
  set φ₀ : ℝ := α * Real.pi / 2
  have hφ₀_lt : φ₀ < Real.pi / 2 := by dsimp [φ₀]; nlinarith [Real.pi_pos]
  have hz_ne : z ≠ 0 := fun h0 ↦ by simp [h0] at hz_re
  have hz_arg_lt : |z.arg| < Real.pi / 2 := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hz_re)
  have hneg_false : ¬ |(-z).arg| ≤ φ₀ := fun hle ↦ by
    have hcos_pos := Real.cos_pos_of_mem_Ioo (abs_lt.mp (hle.trans_lt hφ₀_lt))
    have hre_eq := (div_eq_iff (norm_ne_zero_iff.mpr (neg_ne_zero.mpr hz_ne))).mp
      (Complex.cos_arg (neg_ne_zero.mpr hz_ne)).symm
    have hpos_neg : 0 < (-z).re := by nlinarith [norm_pos_iff.mpr (neg_ne_zero.mpr hz_ne)]
    simp only [Complex.neg_re, Left.neg_pos_iff] at hpos_neg; linarith
  simp only [hz_ne, hneg_false, false_or, or_false]
  have htan_arg : Real.tan z.arg = z.im / z.re := by
    rw [Real.tan_eq_sin_div_cos, Complex.sin_arg, Complex.cos_arg hz_ne,
      div_div_div_cancel_right₀ (norm_ne_zero_iff.mpr hz_ne)]
  have htan_abs : Real.tan |z.arg| = |z.im| / z.re := by
    rcases le_total 0 z.arg with h0 | h0
    · have hsin := Real.sin_nonneg_of_nonneg_of_le_pi h0
        (by linarith [(abs_lt.mp hz_arg_lt).2, Real.pi_pos])
      have := (div_eq_iff (norm_ne_zero_iff.mpr hz_ne)).mp (Complex.sin_arg z).symm
      rw [abs_of_nonneg h0, abs_of_nonneg (by nlinarith [norm_nonneg z] : 0 ≤ z.im), htan_arg]
    · have hsin : Real.sin z.arg ≤ 0 := by
        have := Real.sin_nonneg_of_nonneg_of_le_pi (neg_nonneg.mpr h0)
          (by linarith [(abs_lt.mp hz_arg_lt).1, Real.pi_pos])
        rwa [Real.sin_neg, Left.nonneg_neg_iff] at this
      have := (div_eq_iff (norm_ne_zero_iff.mpr hz_ne)).mp (Complex.sin_arg z).symm
      rw [abs_of_nonpos h0, Real.tan_neg, htan_arg,
        abs_of_nonpos (by nlinarith [norm_nonneg z] : z.im ≤ 0), neg_div]
  have hmono := Real.strictMonoOn_tan.le_iff_le
    ⟨by linarith [abs_nonneg z.arg, Real.pi_pos], hz_arg_lt⟩
    ⟨by dsimp [φ₀]; nlinarith [Real.pi_pos], hφ₀_lt⟩
  rw [← hmono, htan_abs, div_le_iff₀ hz_re, mul_comm]

/-- **Tangent-cone characterization of `doubleSectorSet`** for $0 < \alpha < 1$. -/
theorem mem_doubleSectorSet_iff_abs_im_le {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (R : ℝ) (z : ℂ) :
    z ∈ doubleSectorSet α R ↔ ‖z‖ ≤ R ∧ |z.im| ≤ |z.re| * Real.tan (α * Real.pi / 2) := by
  rcases lt_trichotomy 0 z.re with hz_pos | hz_zero | hz_neg
  · simp only [doubleSectorSet, Set.mem_ofPred_eq, abs_of_pos hz_pos]
    exact and_congr_right' (arg_doubleSector_pos_re_iff hα₀ hα₁ hz_pos)
  · by_cases hz0 : z = 0
    · subst hz0; simp [doubleSectorSet]
    · simp only [doubleSectorSet, Set.mem_ofPred_eq, ← hz_zero, abs_zero, zero_mul]
      refine and_congr_right fun _ ↦ iff_of_false ?_
        (not_le.mpr (abs_pos.mpr fun him ↦ hz0 (Complex.ext hz_zero.symm him)))
      rintro (rfl | h1 | h2)
      · exact hz0 rfl
      · have hcos := Real.cos_pos_of_mem_Ioo (abs_lt.mp (h1.trans_lt (by nlinarith [Real.pi_pos])))
        have hre := Complex.cos_arg hz0; rw [← hz_zero, zero_div] at hre; linarith
      · have hcos := Real.cos_pos_of_mem_Ioo (abs_lt.mp (h2.trans_lt (by nlinarith [Real.pi_pos])))
        have hre := Complex.cos_arg (neg_ne_zero.mpr hz0)
        rw [Complex.neg_re, ← hz_zero, neg_zero, zero_div] at hre; linarith
  · rw [← neg_mem_doubleSectorSet_iff]; have hneg_pos : 0 < (-z).re := by simp [hz_neg]
    simp only [doubleSectorSet, Set.mem_ofPred_eq, norm_neg, abs_of_neg hz_neg]
    simpa [Complex.neg_re, Complex.neg_im, abs_neg] using
      and_congr_right' (arg_doubleSector_pos_re_iff hα₀ hα₁ hneg_pos)

/-- Closedness of `doubleSectorSet α R` for $0 < \alpha < 1$. -/
theorem isClosed_doubleSectorSet {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (R : ℝ) :
    IsClosed (doubleSectorSet α R) := by
  have heq : doubleSectorSet α R =
      {z : ℂ | ‖z‖ ≤ R ∧ |z.im| ≤ |z.re| * Real.tan (α * Real.pi / 2)} :=
    Set.ext (mem_doubleSectorSet_iff_abs_im_le hα₀ hα₁ R)
  rw [heq]; exact (isClosed_le continuous_norm continuous_const).inter
    (isClosed_le (continuous_abs.comp Complex.continuous_im)
      ((continuous_abs.comp Complex.continuous_re).mul continuous_const))

/-- Compactness of `doubleSectorSet α R` for $0 < \alpha < 1$. -/
theorem isCompact_doubleSectorSet {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (R : ℝ) :
    IsCompact (doubleSectorSet α R) :=
  (isCompact_closedBall (0 : ℂ) R).of_isClosed_subset (isClosed_doubleSectorSet hα₀ hα₁ R)
    fun _ hz ↦ mem_closedBall_zero_iff.mpr hz.1

/-- Explicit formula for `interior (doubleSectorSet α R)` ($0 < \alpha < 1$, $0 < R$). -/
theorem interior_doubleSectorSet_eq {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) {R : ℝ} (hR : 0 < R) :
    interior (doubleSectorSet α R) =
      {z : ℂ | ‖z‖ < R ∧ |z.im| < |z.re| * Real.tan (α * Real.pi / 2)} := by
  set U : Set ℂ := {z : ℂ | ‖z‖ < R ∧ |z.im| < |z.re| * Real.tan (α * Real.pi / 2)}
  have hU_open : IsOpen U := (isOpen_lt continuous_norm continuous_const).inter
    (isOpen_lt (continuous_abs.comp Complex.continuous_im)
      ((continuous_abs.comp Complex.continuous_re).mul continuous_const))
  refine Subset.antisymm ?_ (interior_maximal (fun z hz ↦
    (mem_doubleSectorSet_iff_abs_im_le hα₀ hα₁ R z).mpr ⟨hz.1.le, hz.2.le⟩) hU_open)
  intro z hz; obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hz)
  set δ : ℝ := ε / 2; have hδ : 0 < δ := half_pos hε
  have hzp : z + (δ : ℂ) * Complex.I ∈ doubleSectorSet α R := hball (by
    rw [mem_ball_iff_norm, add_sub_cancel_left, norm_mul, Complex.norm_real, Complex.norm_I,
      mul_one, Real.norm_of_nonneg hδ.le]; exact half_lt_self hε)
  have hzm : z - (δ : ℂ) * Complex.I ∈ doubleSectorSet α R := hball (by
    rw [mem_ball_iff_norm, sub_sub_cancel_left, norm_neg, norm_mul, Complex.norm_real,
      Complex.norm_I, mul_one, Real.norm_of_nonneg hδ.le]; exact half_lt_self hε)
  have h1 := ((mem_doubleSectorSet_iff_abs_im_le hα₀ hα₁ R _).mp hzp).2
  have h2 := ((mem_doubleSectorSet_iff_abs_im_le hα₀ hα₁ R _).mp hzm).2
  simp only [Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im,
    mul_one, Complex.ofReal_im, Complex.I_re, mul_zero, add_zero, Complex.add_re, Complex.sub_re,
    Complex.mul_re, sub_zero] at h1 h2
  have him_lt : |z.im| < |z.re| * Real.tan (α * Real.pi / 2) := by
    rcases le_total 0 z.im with him | him
    · linarith [abs_of_nonneg (by positivity : 0 ≤ z.im + δ), abs_of_nonneg him]
    · linarith [abs_of_nonpos (by linarith : z.im - δ ≤ 0), abs_of_nonpos him]
  refine ⟨?_, him_lt⟩
  by_cases hz0 : z = 0
  · simpa [hz0] using hR
  · have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
    set η : ℝ := ε / (2 * ‖z‖); let w : ℂ := ((1 + η : ℝ) : ℂ) * z
    have hw_mem : w ∈ doubleSectorSet α R := hball (by
      rw [mem_ball_iff_norm, (by dsimp [w]; push_cast; ring : w - z = (η : ℂ) * z), norm_mul,
        Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      have : η * ‖z‖ = ε / 2 := by dsimp [η]; field_simp [hz_pos.ne']
      linarith)
    have hw_norm := ((mem_doubleSectorSet_iff_abs_im_le hα₀ hα₁ R w).mp hw_mem).1
    dsimp only [w] at hw_norm
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at hw_norm
    have : 0 < η * ‖z‖ := by positivity
    nlinarith

/-- Explicit formula for `frontier (doubleSectorSet α R)` ($0 < \alpha < 1$, $0 < R$). -/
theorem frontier_doubleSectorSet_eq {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) {R : ℝ} (hR : 0 < R) :
    frontier (doubleSectorSet α R) =
      {z : ℂ | (‖z‖ ≤ R ∧ |z.im| = |z.re| * Real.tan (α * Real.pi / 2)) ∨
        (‖z‖ = R ∧ |z.im| ≤ |z.re| * Real.tan (α * Real.pi / 2))} := by
  rw [frontier, (isClosed_doubleSectorSet hα₀ hα₁ R).closure_eq,
    interior_doubleSectorSet_eq hα₀ hα₁ hR]
  apply Set.ext; intro z; rw [Set.mem_sdiff, mem_doubleSectorSet_iff_abs_im_le hα₀ hα₁ R z]
  simp only [Set.mem_ofPred_eq, not_and_or, not_lt]
  exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ ↦ h3.elim (fun h ↦ Or.inr ⟨le_antisymm h1 h, h2⟩)
    (fun h ↦ Or.inl ⟨h1, le_antisymm h2 h⟩),
    fun h ↦ h.elim (fun ⟨h1, h2⟩ ↦ ⟨⟨h1, h2.le⟩, Or.inr h2.ge⟩)
      (fun ⟨h1, h2⟩ ↦ ⟨⟨h1.le, h2⟩, Or.inl h1.ge⟩)⟩

/-- Connectedness of `(doubleSectorSet α R)ᶜ` for $0 < \alpha < 1$ and $0 < R$. -/
theorem isConnected_compl_doubleSectorSet {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) {R : ℝ}
    (hR : 0 < R) : IsConnected (doubleSectorSet α R)ᶜ := by
  let U : Set ℂ := (doubleSectorSet α R)ᶜ; let extDisk : Set ℂ := {w : ℂ | R < ‖w‖}
  have hext_eq : extDisk = (fun w : ℂ ↦ (R : ℂ) * w) '' {w : ℂ | 1 < ‖w‖} := by
    apply Set.ext; intro z; simp only [extDisk, Set.mem_ofPred_eq, mem_image]
    refine ⟨fun hz ↦ ⟨z / (R : ℂ), ?_, mul_div_cancel₀ z (Complex.ofReal_ne_zero.mpr hR.ne')⟩, ?_⟩
    · rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hR.le]; exact (one_lt_div hR).mpr hz
    · rintro ⟨w, hw, rfl⟩; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hR.le]
      nlinarith [Set.mem_ofPred_eq.mp hw]
  have hext_conn : IsConnected extDisk := hext_eq ▸ isConnected_norm_gt_one.image _
    (continuous_const.mul continuous_id).continuousOn
  have hext_sub : extDisk ⊆ U := fun _ hz hmem ↦ not_le.mpr hz hmem.1
  let z_base : ℂ := ((R + 1 : ℝ) : ℂ); have hz_base_ext : z_base ∈ extDisk := by
    simp only [extDisk, z_base, Set.mem_ofPred_eq, Complex.norm_real,
      Real.norm_of_nonneg (by positivity : 0 ≤ R + 1)]; linarith
  let ray : ℂ → Set ℂ := fun z ↦ (fun t : ℝ ↦ (t : ℂ) * z) '' Ici (1 : ℝ)
  have hray_sub : ∀ z ∈ U, ray z ⊆ U := by
    rintro z hz _ ⟨t, ht, rfl⟩ hmem; have ht1 : 1 ≤ t := mem_Ici.mp ht
    have hz' : ¬ (‖z‖ ≤ R ∧ |z.im| ≤ |z.re| * Real.tan (α * Real.pi / 2)) := fun h ↦
      hz ((mem_doubleSectorSet_iff_abs_im_le hα₀ hα₁ R z).mpr h)
    rw [mem_doubleSectorSet_iff_abs_im_le hα₀ hα₁ R] at hmem; push Not at hz'
    by_cases hnorm : R < ‖z‖
    · have htnorm : ‖(t : ℂ) * z‖ = t * ‖z‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      nlinarith [hmem.1]
    · push Not at hnorm; have him_gt := hz' hnorm
      have habs_re : |((t : ℂ) * z).re| = t * |z.re| := by
        simp [abs_mul, abs_of_nonneg (by linarith : 0 ≤ t)]
      have habs_im : |((t : ℂ) * z).im| = t * |z.im| := by
        simp [abs_mul, abs_of_nonneg (by linarith : 0 ≤ t)]
      have h2 := hmem.2; rw [habs_im, habs_re] at h2; nlinarith
  have hray_meets : ∀ z ∈ U, (extDisk ∩ ray z).Nonempty := fun z hz ↦ by
    have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr fun h0 ↦ hz (h0 ▸ zero_mem_doubleSectorSet α hR.le)
    let t₀ : ℝ := max 1 ((R + 1) / ‖z‖); have ht₀ : 1 ≤ t₀ := le_max_left _ _
    refine ⟨(t₀ : ℂ) * z, ?_, t₀, ht₀, rfl⟩
    simp only [extDisk, Set.mem_ofPred_eq, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (zero_le_one.trans ht₀)]
    have hge : R + 1 ≤ t₀ * ‖z‖ := by
      have := mul_le_mul_of_nonneg_right (le_max_right 1 ((R + 1) / ‖z‖)) hz_pos.le
      rwa [div_mul_cancel₀ _ hz_pos.ne'] at this
    linarith
  have hunion : U = ⋃ z : U, (extDisk ∪ ray z.1) := by
    apply Set.ext; intro w; simp only [mem_iUnion, mem_union]
    exact ⟨fun hw ↦ ⟨⟨w, hw⟩, Or.inr ⟨1, le_rfl, by simp⟩⟩,
      fun ⟨⟨z, hz⟩, hw⟩ ↦ hw.elim (fun h ↦ hext_sub h) (fun h ↦ hray_sub z hz h)⟩
  change IsConnected U; rw [hunion]
  refine ⟨⟨z_base, mem_iUnion.mpr ⟨⟨z_base, hext_sub hz_base_ext⟩, Or.inl hz_base_ext⟩⟩,
    isPreconnected_iUnion ⟨z_base, mem_iInter.mpr fun _ ↦ Or.inl hz_base_ext⟩ fun z ↦ ?_⟩
  exact (IsConnected.union (hray_meets z.1 z.2) hext_conn
    (isConnected_Ici.image _ (by fun_prop))).isPreconnected

/-- Analyticity of $f$ at $0$ relative to $K \subseteq \mathbb{C}$. -/
def IsAnalyticAtOriginOn (K : Set ℂ) (f : ℂ → ℂ) : Prop :=
  ∃ U : Set ℂ, IsOpen U ∧ (0 : ℂ) ∈ U ∧ ∃ F : ℂ → ℂ, DifferentiableOn ℂ F U ∧ EqOn F f (U ∩ K)

/-- Definitional formula for `IsAnalyticAtOriginOn`. -/
theorem isAnalyticAtOriginOn_def (K : Set ℂ) (f : ℂ → ℂ) :
    IsAnalyticAtOriginOn K f = (∃ U : Set ℂ, IsOpen U ∧ (0 : ℂ) ∈ U ∧
      ∃ F : ℂ → ℂ, DifferentiableOn ℂ F U ∧ EqOn F f (U ∩ K)) := by rfl

@[simp, grind =] theorem isAnalyticAtOriginOn_iff {K : Set ℂ} {f : ℂ → ℂ} :
    IsAnalyticAtOriginOn K f ↔ ∃ U : Set ℂ, IsOpen U ∧ (0 : ℂ) ∈ U ∧
      ∃ F : ℂ → ℂ, DifferentiableOn ℂ F U ∧ EqOn F f (U ∩ K) := by rfl

/-- Every polynomial function is analytic at $0$ on any subset $K \subseteq \mathbb{C}$. -/
theorem isAnalyticAtOriginOn_eval_polynomial (K : Set ℂ) (P : ℂ[X]) :
    IsAnalyticAtOriginOn K (fun z ↦ P.eval z) :=
  ⟨univ, isOpen_univ, mem_univ 0, fun z ↦ P.eval z, P.differentiableOn, fun _ _ ↦ rfl⟩

/-- Piecewise-linear function equal to $z$ on $\{\mathrm{Re}\,z \ge 0\}$ and $0$ on
$\{\mathrm{Re}\,z < 0\}$, providing a canonical non-vacuity witness in
$A(\mathrm{doubleSectorSet}\,\alpha\,R)$ that is not analytic at $0$. -/
noncomputable def rightSectorId (z : ℂ) : ℂ := if 0 ≤ z.re then z else 0

/-- Definitional formula for `rightSectorId`. -/
theorem rightSectorId_def (z : ℂ) : rightSectorId z = if 0 ≤ z.re then z else 0 := by rfl

/-- `rightSectorId` belongs to $A(\mathrm{doubleSectorSet}\,\alpha\,R)$ for $0 < \alpha < 1$,
$0 < R$. -/
theorem memDiskAlgebraOn_rightSectorId {α R : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (hR : 0 < R) :
    MemDiskAlgebraOn (doubleSectorSet α R) rightSectorId := by
  rw [memDiskAlgebraOn_iff]
  refine ⟨fun z hz ↦ ?_, ?_⟩
  · rcases lt_trichotomy 0 z.re with hpos | hzero | hneg
    · have hev : rightSectorId =ᶠ[𝓝 z] id :=
        Filter.Eventually.mono ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hpos)
          fun w hw ↦ by simp [rightSectorId, le_of_lt hw]
      exact (continuousAt_id.congr hev.symm).continuousWithinAt
    · have hz0 : z = 0 := by
        have him := ((mem_doubleSectorSet_iff_abs_im_le hα₀ hα₁ R z).mp hz).2
        rw [← hzero, abs_zero, zero_mul] at him
        exact Complex.ext hzero.symm (abs_nonpos_iff.mp him)
      subst hz0
      have h0 : rightSectorId 0 = 0 := by simp [rightSectorId]
      refine Metric.continuousWithinAt_iff.mpr fun ε hε ↦ ⟨ε, hε, fun w _ hw ↦ ?_⟩
      rw [h0, dist_zero_right]
      by_cases hre : 0 ≤ w.re
      · simpa [rightSectorId, hre] using hw
      · simp [rightSectorId, hre, hε]
    · have hev : rightSectorId =ᶠ[𝓝 z] fun _ ↦ 0 :=
        Filter.Eventually.mono ((isOpen_lt Complex.continuous_re continuous_const).mem_nhds hneg)
          fun w hw ↦ by simp [rightSectorId, not_le.mpr hw]
      exact (continuousAt_const.congr hev.symm).continuousWithinAt
  · rw [interior_doubleSectorSet_eq hα₀ hα₁ hR]; intro z hz
    have htan_pos : 0 < Real.tan (α * Real.pi / 2) := Real.tan_pos_of_pos_of_lt_pi_div_two
      (by positivity) (by nlinarith [Real.pi_pos])
    have hz_re_ne : z.re ≠ 0 := fun h0 ↦ by
      have := hz.2; rw [h0, abs_zero, zero_mul] at this; linarith [abs_nonneg z.im]
    rcases lt_or_gt_of_ne hz_re_ne with hneg | hpos
    · have hev : rightSectorId =ᶠ[𝓝 z] fun _ ↦ 0 :=
        Filter.Eventually.mono ((isOpen_lt Complex.continuous_re continuous_const).mem_nhds hneg)
          fun w hw ↦ by simp [rightSectorId, not_le.mpr hw]
      exact ((differentiableAt_const (0 : ℂ)).congr_of_eventuallyEq hev).differentiableWithinAt
    · have hev : rightSectorId =ᶠ[𝓝 z] id :=
        Filter.Eventually.mono ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hpos)
          fun w hw ↦ by simp [rightSectorId, hw.le]
      exact (differentiableAt_id.congr_of_eventuallyEq hev).differentiableWithinAt

/-- `rightSectorId` is not analytic at $0$ on `doubleSectorSet α R` ($0 < \alpha < 1$, $0 < R$). -/
theorem not_isAnalyticAtOriginOn_rightSectorId {α R : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hR : 0 < R) : ¬ IsAnalyticAtOriginOn (doubleSectorSet α R) rightSectorId := by
  rintro ⟨U, hUo, h0U, F, hFd, hEq⟩
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hUo 0 h0U
  set r : ℝ := min (δ / 2) (R / 2)
  have hr : 0 < r := lt_min (half_pos hδ) (half_pos hR)
  have hball_sub : ball (0 : ℂ) r ⊆ U := fun z hz ↦
    hball (lt_of_lt_of_le hz ((min_le_left _ _).trans_lt (half_lt_self hδ)).le)
  have hFa : AnalyticOnNhd ℂ F (ball (0 : ℂ) r) :=
    (analyticOnNhd_iff_differentiableOn isOpen_ball).mpr (hFd.mono hball_sub)
  have hfreq : ∃ᶠ z in 𝓝[≠] (0 : ℂ), F z = z := by
    rw [Filter.frequently_iff]; intro V hV
    rw [mem_nhdsWithin_iff] at hV; obtain ⟨ε, hε, hVε⟩ := hV
    set t : ℝ := min (r / 2) (ε / 2)
    have ht : 0 < t := lt_min (half_pos hr) (half_pos hε)
    have ht_mem_K : (t : ℂ) ∈ doubleSectorSet α R := by
      rw [mem_doubleSectorSet_iff_abs_im_le hα₀ hα₁ R]
      refine ⟨?_, ?_⟩
      · rw [Complex.norm_real, Real.norm_of_nonneg ht.le]
        exact ((min_le_left _ _).trans (half_le_self hr.le)).trans
          ((min_le_right _ _).trans (half_le_self hR.le))
      · simp only [ofReal_im, abs_zero, ofReal_re]
        exact mul_nonneg (abs_nonneg t) (Real.tan_pos_of_pos_of_lt_pi_div_two (by positivity)
          (by nlinarith [Real.pi_pos])).le
    have ht_ball : (t : ℂ) ∈ ball (0 : ℂ) r := by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg ht.le]
      exact (min_le_left _ _).trans_lt (half_lt_self hr)
    refine ⟨(t : ℂ), hVε ⟨?_, Complex.ofReal_ne_zero.mpr ht.ne'⟩, ?_⟩
    · rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg ht.le]
      exact (min_le_right _ _).trans_lt (half_lt_self hε)
    · exact (hEq ⟨hball_sub ht_ball, ht_mem_K⟩).trans (by simp [rightSectorId, ht.le])
  have hF_id := hFa.eqOn_of_preconnected_of_frequently_eq analyticOnNhd_id
    (convex_ball 0 r).isPreconnected (mem_ball_self hr) hfreq
  set s : ℝ := r / 2; have hs : 0 < s := half_pos hr
  have hneg_ball : (-(s : ℂ)) ∈ ball (0 : ℂ) r := by
    rw [mem_ball_zero_iff, norm_neg, Complex.norm_real, Real.norm_of_nonneg hs.le]
    exact half_lt_self hr
  have hneg_K : (-(s : ℂ)) ∈ doubleSectorSet α R := by
    rw [neg_mem_doubleSectorSet_iff, mem_doubleSectorSet_iff_abs_im_le hα₀ hα₁ R]
    refine ⟨?_, ?_⟩
    · rw [Complex.norm_real, Real.norm_of_nonneg hs.le]
      exact (half_le_self hr.le).trans ((min_le_right _ _).trans (half_le_self hR.le))
    · simp only [ofReal_im, abs_zero, ofReal_re]
      exact mul_nonneg (abs_nonneg s) (Real.tan_pos_of_pos_of_lt_pi_div_two (by positivity)
        (by nlinarith [Real.pi_pos])).le
  have h1 : F (-(s : ℂ)) = -(s : ℂ) := hF_id hneg_ball
  have h2 : F (-(s : ℂ)) = 0 := (hEq ⟨hball_sub hneg_ball, hneg_K⟩).trans
    (by simp [rightSectorId, hs])
  exact hs.ne' (Complex.ofReal_eq_zero.mp (neg_eq_zero.mp (h1.symm.trans h2)))

/-- Open sector disc $A_\Theta := \{z \neq 0 : |z| < 1 \text{ and } -\Theta < \arg z < \Theta\}$. -/
def openSectorDisc (Θ : ℝ) : Set ℂ := {z : ℂ | z ≠ 0 ∧ ‖z‖ < 1 ∧ -Θ < z.arg ∧ z.arg < Θ}

/-- Definitional formula for `openSectorDisc`. -/
theorem openSectorDisc_def (Θ : ℝ) :
    openSectorDisc Θ = {z : ℂ | z ≠ 0 ∧ ‖z‖ < 1 ∧ -Θ < z.arg ∧ z.arg < Θ} := by rfl

@[simp, grind =] theorem mem_openSectorDisc_iff {Θ : ℝ} {z : ℂ} :
    z ∈ openSectorDisc Θ ↔ z ≠ 0 ∧ ‖z‖ < 1 ∧ -Θ < z.arg ∧ z.arg < Θ := by rfl

/-- Open slit unit disc $A_\pi := \mathbb{D} \setminus (-1, 0]$. -/
def slitUnitDisc : Set ℂ := {z : ℂ | z ≠ 0 ∧ ‖z‖ < 1 ∧ z.arg ≠ Real.pi}

/-- Definitional formula for `slitUnitDisc`. -/
theorem slitUnitDisc_def : slitUnitDisc = {z : ℂ | z ≠ 0 ∧ ‖z‖ < 1 ∧ z.arg ≠ Real.pi} := by rfl

@[simp, grind =] theorem mem_slitUnitDisc_iff {z : ℂ} :
    z ∈ slitUnitDisc ↔ z ≠ 0 ∧ ‖z‖ < 1 ∧ z.arg ≠ Real.pi := by rfl

/-- Identity `slitUnitDisc = openSectorDisc Real.pi`. -/
theorem slitUnitDisc_eq_openSectorDisc_pi : slitUnitDisc = openSectorDisc Real.pi := by
  apply Set.ext; intro z; simp only [mem_slitUnitDisc_iff, mem_openSectorDisc_iff]
  exact and_congr_right fun _ ↦ and_congr_right fun _ ↦
    ⟨fun hne ↦ ⟨Complex.neg_pi_lt_arg z, lt_of_le_of_ne (Complex.arg_le_pi z) hne⟩, fun h ↦ h.2.ne⟩

/-- Identity `slitUnitDisc = ball 0 1 \ {z | z.re ≤ 0 ∧ z.im = 0}`. -/
theorem slitUnitDisc_eq_ball_diff :
    slitUnitDisc = ball (0 : ℂ) 1 \ {z : ℂ | z.re ≤ 0 ∧ z.im = 0} := by
  apply Set.ext; intro z
  simp only [mem_slitUnitDisc_iff, Set.mem_sdiff, mem_ball_zero_iff, Set.mem_ofPred_eq]
  refine ⟨fun ⟨hz0, hn, ha⟩ ↦ ⟨hn, fun ⟨hre, him⟩ ↦ (lt_or_eq_of_le hre).elim
    (fun hlt ↦ ha (Complex.arg_eq_pi_iff.mpr ⟨hlt, him⟩)) (fun heq ↦ hz0 (Complex.ext heq him))⟩,
    fun ⟨hn, hnot⟩ ↦ ⟨fun h0 ↦ hnot (by simp [h0]), hn, fun hpi ↦ ?_⟩⟩
  obtain ⟨hre, him⟩ := Complex.arg_eq_pi_iff.mp hpi; exact hnot ⟨hre.le, him⟩

/-- Openness of `slitUnitDisc`. -/
theorem isOpen_slitUnitDisc : IsOpen slitUnitDisc := by
  rw [slitUnitDisc_eq_ball_diff]
  exact isOpen_ball.sdiff ((isClosed_le Complex.continuous_re continuous_const).inter
    (isClosed_eq Complex.continuous_im continuous_const))

/-- Openness of `openSectorDisc Θ` for $\Theta \le \pi$. -/
theorem isOpen_openSectorDisc {Θ : ℝ} (hΘ₁ : Θ ≤ Real.pi) : IsOpen (openSectorDisc Θ) := by
  have heq : openSectorDisc Θ = slitUnitDisc ∩ Complex.arg ⁻¹' Ioo (-Θ) Θ := by
    apply Set.ext; intro z
    simp only [mem_openSectorDisc_iff, mem_inter_iff, mem_slitUnitDisc_iff, mem_preimage, mem_Ioo]
    exact ⟨fun ⟨hz0, hn, hgt, hlt⟩ ↦ ⟨⟨hz0, hn, (hlt.trans_le hΘ₁).ne⟩, hgt, hlt⟩,
      fun ⟨⟨hz0, hn, _⟩, hgt, hlt⟩ ↦ ⟨hz0, hn, hgt, hlt⟩⟩
  rw [heq]; have hcont : ContinuousOn Complex.arg slitUnitDisc := fun z hz ↦ by
    have hslit : z ∈ Complex.slitPlane := by
      rw [Complex.mem_slitPlane_iff]; by_contra! hcon
      rw [slitUnitDisc_eq_ball_diff, Set.mem_sdiff, Set.mem_ofPred_eq] at hz; exact hz.2 hcon
    exact (Complex.continuousAt_arg hslit).continuousWithinAt
  exact hcont.isOpen_inter_preimage isOpen_slitUnitDisc isOpen_Ioo

/-- Convex planar polygon $K \subseteq \mathbb{C}$ with simple nondegenerate vertex cycle `poly`. -/
def IsConvexPolygon {k : ℕ} [NeZero k] (poly : Polygon ℂ k) (K : Set ℂ) : Prop :=
  poly.IsSimple ℝ ∧ poly.HasNondegenerateVertices ℝ ∧
    K = convexHull ℝ (range poly) ∧ frontier K = poly.boundary ℝ

/-- Definitional formula for `IsConvexPolygon`. -/
theorem isConvexPolygon_def {k : ℕ} [NeZero k] (poly : Polygon ℂ k) (K : Set ℂ) :
    IsConvexPolygon poly K = (poly.IsSimple ℝ ∧ poly.HasNondegenerateVertices ℝ ∧
      K = convexHull ℝ (range poly) ∧ frontier K = poly.boundary ℝ) := by rfl

@[simp, grind =] theorem isConvexPolygon_iff {k : ℕ} [NeZero k] {poly : Polygon ℂ k} {K : Set ℂ} :
    IsConvexPolygon poly K ↔ poly.IsSimple ℝ ∧ poly.HasNondegenerateVertices ℝ ∧
      K = convexHull ℝ (range poly) ∧ frontier K = poly.boundary ℝ := by rfl

/-- Every convex polygon has at least three vertices. -/
theorem IsConvexPolygon.three_le {k : ℕ} [NeZero k] {poly : Polygon ℂ k} {K : Set ℂ}
    (h : IsConvexPolygon poly K) : 3 ≤ k := h.1.three_le

/-- Every convex polygon is convex over $\mathbb{R}$. -/
theorem IsConvexPolygon.convex {k : ℕ} [NeZero k] {poly : Polygon ℂ k} {K : Set ℂ}
    (h : IsConvexPolygon poly K) : Convex ℝ K := h.2.2.1 ▸ convex_convexHull ℝ (range poly)

/-- Every convex polygon is compact in $\mathbb{C}$. -/
theorem IsConvexPolygon.isCompact {k : ℕ} [NeZero k] {poly : Polygon ℂ k} {K : Set ℂ}
    (h : IsConvexPolygon poly K) : IsCompact K :=
  h.2.2.1 ▸ (finite_range poly).isCompact_convexHull ℝ

/-- Open $i$-th side segment of a polygon `poly : Polygon ℂ k`. -/
noncomputable def openPolygonSide {k : ℕ} (poly : Polygon ℂ k) (i : Fin k) : Set ℂ :=
  poly.edgePath ℝ i '' Ioo (0 : ℝ) 1

/-- Definitional formula for `openPolygonSide`. -/
theorem openPolygonSide_def {k : ℕ} (poly : Polygon ℂ k) (i : Fin k) :
    openPolygonSide poly i = poly.edgePath ℝ i '' Ioo (0 : ℝ) 1 := by rfl

@[simp, grind =] theorem mem_openPolygonSide_iff {k : ℕ} {poly : Polygon ℂ k} {i : Fin k} {z : ℂ} :
    z ∈ openPolygonSide poly i ↔ ∃ t : ℝ, (0 < t ∧ t < 1) ∧ poly.edgePath ℝ i t = z := by
  simp [openPolygonSide]

/-- Every open polygon side lies in `poly.boundary ℝ`. -/
theorem openPolygonSide_subset_boundary {k : ℕ} (poly : Polygon ℂ k) (i : Fin k) :
    openPolygonSide poly i ⊆ poly.boundary ℝ := fun _ ⟨t, ht, hEq⟩ ↦
  Polygon.mem_boundary_iff.mpr ⟨i, t, Ioo_subset_Icc_self ht, hEq⟩

/-- Unit inward angle-bisector vector at vertex `i` of `poly : Polygon ℂ k`. -/
noncomputable def inwardBisectorUnit {k : ℕ} (poly : Polygon ℂ k) (i : Fin k) : ℂ :=
  let uNext := (poly (finRotate k i) - poly i) / (‖poly (finRotate k i) - poly i‖ : ℂ)
  let uPrev := (poly ((finRotate k).symm i) - poly i) / (‖poly ((finRotate k).symm i) - poly i‖ : ℂ)
  (uNext + uPrev) / (‖uNext + uPrev‖ : ℂ)

/-- Definitional formula for `inwardBisectorUnit`. -/
theorem inwardBisectorUnit_def {k : ℕ} (poly : Polygon ℂ k) (i : Fin k) :
    inwardBisectorUnit poly i =
      (((poly (finRotate k i) - poly i) / (‖poly (finRotate k i) - poly i‖ : ℂ) +
          (poly ((finRotate k).symm i) - poly i) / (‖poly ((finRotate k).symm i) - poly i‖ : ℂ)) /
        (‖(poly (finRotate k i) - poly i) / (‖poly (finRotate k i) - poly i‖ : ℂ) +
            (poly ((finRotate k).symm i) - poly i) /
              (‖poly ((finRotate k).symm i) - poly i‖ : ℂ)‖ : ℂ)) := by rfl

/-- When `poly` has nondegenerate vertices, `inwardBisectorUnit poly i` has unit norm. -/
theorem norm_inwardBisectorUnit_eq_one {k : ℕ} [NeZero k] {poly : Polygon ℂ k}
    (hnd : poly.HasNondegenerateVertices ℝ) (i : Fin k) : ‖inwardBisectorUnit poly i‖ = 1 := by
  set j : Fin k := (finRotate k).symm i
  have hj1 : j + 1 = i := by rw [← finRotate_apply j, Equiv.apply_symm_apply]
  have hj2 : j + 2 = finRotate k i := by
    have hstep : j + 2 = (j + 1) + 1 := by
      obtain ⟨m, rfl⟩ : ∃ m, k = m + 3 := ⟨k - 3, by have := hnd.three_le; omega⟩
      have h11 : (1 : Fin (m + 3)) + 1 = 2 := by
        rw [Fin.ext_iff, Fin.val_add, Fin.val_one, Fin.val_two, Nat.mod_eq_of_lt (by omega)]
      rw [add_assoc, h11]
    rw [hstep, hj1, ← finRotate_apply]
  set a : ℂ := poly (finRotate k i) - poly i; set b : ℂ := poly j - poly i
  let tri : Fin 3 → ℂ := ![poly j, poly (j + 1), poly (j + 2)]
  have hind : AffineIndependent ℝ tri := hnd j
  have hli := (affineIndependent_iff_linearIndependent_vsub ℝ tri (1 : Fin 3)).mp hind
  have ha_ne : a ≠ 0 := fun ha0 ↦ hind.injective.ne (by decide : (2 : Fin 3) ≠ 1)
    (by dsimp [tri]; rw [hj2, hj1]; exact sub_eq_zero.mp ha0)
  have hb_ne : b ≠ 0 := fun hb0 ↦ hind.injective.ne (by decide : (0 : Fin 3) ≠ 1)
    (by dsimp [tri]; rw [hj1]; exact sub_eq_zero.mp hb0)
  set v : ℂ := a / (‖a‖ : ℂ) + b / (‖b‖ : ℂ); have hv_ne : v ≠ 0 := fun hv0 ↦ by
    let idx0 : {x : Fin 3 // x ≠ 1} := ⟨0, by decide⟩
    let idx2 : {x : Fin 3 // x ≠ 1} := ⟨2, by decide⟩
    have hidx_ne : idx0 ≠ idx2 := by decide
    have hlin : (‖b‖⁻¹ : ℝ) • (tri idx0.1 -ᵥ tri 1) + (‖a‖⁻¹ : ℝ) • (tri idx2.1 -ᵥ tri 1) = 0 := by
      have ha_div : (‖a‖⁻¹ : ℝ) • a = a / (‖a‖ : ℂ) := by
        rw [Complex.real_smul, Complex.ofReal_inv, div_eq_mul_inv, mul_comm]
      have hb_div : (‖b‖⁻¹ : ℝ) • b = b / (‖b‖ : ℂ) := by
        rw [Complex.real_smul, Complex.ofReal_inv, div_eq_mul_inv, mul_comm]
      have hv_eq : (‖b‖⁻¹ : ℝ) • b + (‖a‖⁻¹ : ℝ) • a = 0 := by
        rw [ha_div, hb_div, add_comm]; exact hv0
      change (‖b‖⁻¹ : ℝ) • (poly j - poly (j + 1)) + (‖a‖⁻¹ : ℝ) • (poly (j + 2) - poly (j + 1)) = 0
      rwa [hj1, hj2]
    have hpair := linearIndependent_iff'.mp hli {idx0, idx2}
      (fun x ↦ if x = idx0 then ‖b‖⁻¹ else ‖a‖⁻¹)
    rw [Finset.sum_pair hidx_ne] at hpair; simp only [↓reduceIte, hidx_ne.symm] at hpair
    have hzero := hpair hlin idx0 (by simp)
    simp only [↓reduceIte, inv_eq_zero, norm_eq_zero] at hzero; exact hb_ne hzero
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne; change ‖v / (‖v‖ : ℂ)‖ = 1
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hv_pos.le, div_self hv_pos.ne']

/-- Closed exterior angle-bisector ray starting at `poly i` opposite `inwardBisectorUnit`. -/
noncomputable def exteriorBisectorRay {k : ℕ} (poly : Polygon ℂ k) (i : Fin k) : Set ℂ :=
  {z : ℂ | ∃ t : ℝ, 0 ≤ t ∧ z = poly i - (t : ℂ) * inwardBisectorUnit poly i}

/-- Definitional formula for `exteriorBisectorRay`. -/
theorem exteriorBisectorRay_def {k : ℕ} (poly : Polygon ℂ k) (i : Fin k) :
    exteriorBisectorRay poly i =
      {z : ℂ | ∃ t : ℝ, 0 ≤ t ∧ z = poly i - (t : ℂ) * inwardBisectorUnit poly i} := by rfl

@[simp, grind =] theorem mem_exteriorBisectorRay_iff {k : ℕ} {poly : Polygon ℂ k} {i : Fin k}
    {z : ℂ} : z ∈ exteriorBisectorRay poly i ↔
      ∃ t : ℝ, 0 ≤ t ∧ z = poly i - (t : ℂ) * inwardBisectorUnit poly i := by rfl

/-- Every polygon vertex belongs to its own exterior bisector ray. -/
theorem vertex_mem_exteriorBisectorRay {k : ℕ} (poly : Polygon ℂ k) (i : Fin k) :
    poly i ∈ exteriorBisectorRay poly i := ⟨0, le_rfl, by simp⟩

end Papers.arxiv_2210_09567
