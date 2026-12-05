module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Suzanne Boyd and Alexander J. Mitchell,
"The Boundedness Locus and baby Mandelbrot sets for some generalized McMullen maps",
arXiv:2206.10102 (v3), https://arxiv.org/abs/2206.10102, DOI: 10.1142/S0218127423501079.
Original paper copyright (c) 2022-2023 Suzanne Boyd and Alexander J. Mitchell, licensed under CC
BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Dynamics.PolynomialLike.Defs
public import PaperLib.Dynamics.Polynomial.PolynomialLike.Straightening
public import Papers.arxiv_2206_10102.Defs
public import Papers.arxiv_2206_10102.HalfEllipseTriv
public import Papers.arxiv_2206_10102.PolarBoundary
public import Papers.arxiv_2206_10102.SectorTriv

import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import TauCeti.Analysis.Contour.Winding.Number.Translate
import TauCeti.Analysis.Convex.SimplyConnected

/-!
# Unified Joukowski Renormalization Bridge for Generalized McMullen Maps

Unified Joukowski polynomial-like renormalization bridge for $R_{n,a,c}(z) = z^n + a / z^n + c$
(`arXiv:2206.10102v3`, Sections 3–5) under standard Lean axioms, factoring $R_{n,a,c}$ on polar
sectors `genSectorU' n R a k` through $z \mapsto z^n / \sqrt{a}$ onto the rotated half-ellipse
`genHalfEllipseU n R a c` and assembling Mandelbrot-like families in both parameter planes.
Source correspondence: `Boyd_Mitchell_arxiv_June_2023.tex`.
-/

public section
namespace Papers.arxiv_2206_10102
open Complex Filter Function Metric Set Topology

/-! ### Generalized polar sector domains and rotated half-ellipse codomains -/

/-- Lower angular bound $(\mathrm{arg}(a) + 4\pi k - \pi) / (2n)$ of the $k$-th sector. -/
noncomputable def sectorAngleLo (n : ℕ) (a : ℂ) (k : ℕ) : ℝ :=
  (a.arg + 4 * Real.pi * k - Real.pi) / (2 * n)
theorem sectorAngleLo_def (n : ℕ) (a : ℂ) (k : ℕ) :
    sectorAngleLo n a k = (a.arg + 4 * Real.pi * k - Real.pi) / (2 * n) := by rfl
@[simp, grind =] theorem sectorAngleLo_zero_right (n : ℕ) (a : ℂ) :
    sectorAngleLo n a 0 = (a.arg - Real.pi) / (2 * n) := by simp [sectorAngleLo_def]
/-- Upper angular bound $(\mathrm{arg}(a) + 4\pi k + \pi) / (2n)$ of the $k$-th sector. -/
noncomputable def sectorAngleHi (n : ℕ) (a : ℂ) (k : ℕ) : ℝ :=
  (a.arg + 4 * Real.pi * k + Real.pi) / (2 * n)
theorem sectorAngleHi_def (n : ℕ) (a : ℂ) (k : ℕ) :
    sectorAngleHi n a k = (a.arg + 4 * Real.pi * k + Real.pi) / (2 * n) := by rfl
@[simp, grind =] theorem sectorAngleHi_zero_right (n : ℕ) (a : ℂ) :
    sectorAngleHi n a 0 = (a.arg + Real.pi) / (2 * n) := by simp [sectorAngleHi_def]
theorem sectorAngleHi_sub_sectorAngleLo {n : ℕ} (hn : n ≠ 0) (a : ℂ) (k : ℕ) :
    sectorAngleHi n a k - sectorAngleLo n a k = Real.pi / n := by
  rw [sectorAngleHi_def, sectorAngleLo_def]; field_simp [Nat.cast_ne_zero.mpr hn]; ring
theorem sectorAngleLo_lt_sectorAngleHi {n : ℕ} (hn : n ≠ 0) (a : ℂ) (k : ℕ) :
    sectorAngleLo n a k < sectorAngleHi n a k := by
  have := Nat.pos_of_ne_zero hn; rw [← sub_pos, sectorAngleHi_sub_sectorAngleLo hn]; positivity
theorem sectorAngleHi_sub_sectorAngleLo_lt_two_pi {n : ℕ} (hn : n ≠ 0) (a : ℂ) (k : ℕ) :
    sectorAngleHi n a k - sectorAngleLo n a k < 2 * Real.pi := by
  rw [sectorAngleHi_sub_sectorAngleLo hn]
  linarith [div_le_self Real.pi_pos.le (Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hn)), Real.pi_pos]
/-- Generalized open polar sector domain for `genMcMullen n a c` with outer radius $R$. -/
noncomputable def genSectorU' (n : ℕ) (R : ℝ) (a : ℂ) (k : ℕ) : Set ℂ :=
  polarSector (‖a‖ ^ ((1 : ℝ) / n) / R) R (sectorAngleLo n a k) (sectorAngleHi n a k)
theorem genSectorU'_def (n : ℕ) (R : ℝ) (a : ℂ) (k : ℕ) : genSectorU' n R a k =
    polarSector (‖a‖ ^ ((1 : ℝ) / n) / R) R (sectorAngleLo n a k) (sectorAngleHi n a k) := by rfl
@[simp, grind =] theorem mem_genSectorU'_iff {n : ℕ} {R : ℝ} {a : ℂ} {k : ℕ} {z : ℂ} :
    z ∈ genSectorU' n R a k ↔ ∃ r ∈ Ioo (‖a‖ ^ ((1 : ℝ) / n) / R) R,
      ∃ θ ∈ Ioo (sectorAngleLo n a k) (sectorAngleHi n a k), polarMap (r, θ) = z := by
  rw [genSectorU'_def, mem_polarSector_iff]
/-- Generalized closed polar sector corresponding to `genSectorU' n R a k`. -/
noncomputable def genClosedSectorU' (n : ℕ) (R : ℝ) (a : ℂ) (k : ℕ) : Set ℂ :=
  closedPolarSector (‖a‖ ^ ((1 : ℝ) / n) / R) R (sectorAngleLo n a k) (sectorAngleHi n a k)
theorem genClosedSectorU'_def (n : ℕ) (R : ℝ) (a : ℂ) (k : ℕ) : genClosedSectorU' n R a k =
    closedPolarSector (‖a‖ ^ ((1 : ℝ) / n) / R) R (sectorAngleLo n a k) (sectorAngleHi n a k) := by
  rfl
@[simp, grind =] theorem mem_genClosedSectorU'_iff {n : ℕ} {R : ℝ} {a : ℂ} {k : ℕ} {z : ℂ} :
    z ∈ genClosedSectorU' n R a k ↔ ∃ r ∈ Icc (‖a‖ ^ ((1 : ℝ) / n) / R) R,
      ∃ θ ∈ Icc (sectorAngleLo n a k) (sectorAngleHi n a k), polarMap (r, θ) = z := by
  rw [genClosedSectorU'_def, mem_closedPolarSector_iff]
theorem zero_notMem_genSectorU' (n : ℕ) (R : ℝ) (a : ℂ) (k : ℕ) :
    (0 : ℂ) ∉ genSectorU' n R a k := fun hz ↦ by
  obtain ⟨r, ⟨hr1, hr2⟩, θ, _, hpol⟩ := mem_genSectorU'_iff.mp hz
  have hr0 : r = 0 := abs_eq_zero.mp ((norm_polarMap (r, θ)).symm.trans (by rw [hpol, norm_zero]))
  rw [hr0] at hr1 hr2; linarith [div_nonneg (Real.rpow_nonneg (norm_nonneg a) ((1 : ℝ) / n)) hr2.le]
private lemma ne_zero_of_mem_genSectorU' {n k : ℕ} {R : ℝ} {a z : ℂ}
    (hz : z ∈ genSectorU' n R a k) : z ≠ 0 := fun h0 ↦ zero_notMem_genSectorU' n R a k (h0 ▸ hz)
theorem filledJuliaSetOn_genSectorU'_subset_filledJuliaSet (n : ℕ) (R : ℝ) (a c : ℂ) (k : ℕ) :
    Dynamics.filledJuliaSetOn (genMcMullen n a c) (genSectorU' n R a k) ⊆ filledJuliaSet n a c :=
  fun _ hz ↦ mem_filledJuliaSet_of_forall_mem_bounded isBounded_polarSector
    (zero_notMem_genSectorU' n R a k) (Dynamics.mem_filledJuliaSetOn_iff.mp hz)
private lemma rpow_one_div_pow_nat {x : ℝ} (hx : 0 ≤ x) {n : ℕ} (hn : n ≠ 0) :
    (x ^ ((1 : ℝ) / n)) ^ n = x := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx, one_div_mul_cancel (by positivity), Real.rpow_one]
private lemma innerRadius_pos {R : ℝ} (hR : 0 < R) {a : ℂ} (ha : a ≠ 0) (n : ℕ) :
    0 < ‖a‖ ^ ((1 : ℝ) / n) / R := div_pos (Real.rpow_pos_of_pos (norm_pos_iff.mpr ha) _) hR
private lemma innerRadius_lt_outerRadius {n : ℕ} (hn : n ≠ 0) {R : ℝ} (hR : 0 < R) {a : ℂ}
    (haR : ‖a‖ < R ^ (2 * n)) : ‖a‖ ^ ((1 : ℝ) / n) / R < R := by
  rw [div_lt_iff₀ hR, ← sq]; exact lt_of_pow_lt_pow_left₀ n (by positivity)
    (by rwa [rpow_one_div_pow_nat (norm_nonneg a) hn, ← pow_mul])
private lemma one_lt_reducedRadius {n : ℕ} {R : ℝ} (hR : 0 < R) {a : ℂ} (ha : a ≠ 0)
    (haR : ‖a‖ < R ^ (2 * n)) : 1 < R ^ n / Real.sqrt ‖a‖ := by
  rw [one_lt_div (Real.sqrt_pos.mpr (norm_pos_iff.mpr ha))]; exact lt_of_pow_lt_pow_left₀ 2
    (by positivity) (by rwa [Real.sq_sqrt (norm_nonneg a), ← pow_mul, mul_comm n 2])
theorem closure_genSectorU'_eq_genClosedSectorU' {n : ℕ} (hn : n ≠ 0) {R : ℝ} (hR : 0 < R) {a : ℂ}
    (haR : ‖a‖ < R ^ (2 * n)) (k : ℕ) : closure (genSectorU' n R a k) = genClosedSectorU' n R a k :=
  closure_polarSector_eq_closedPolarSector (innerRadius_lt_outerRadius hn hR haR)
    (sectorAngleLo_lt_sectorAngleHi hn a k)
/-- Generalized rotated right half-ellipse codomain $(u \mapsto c + \sqrt{a}\,u)(\mathbf{E}^+)$. -/
noncomputable def genHalfEllipseU (n : ℕ) (R : ℝ) (a c : ℂ) : Set ℂ :=
  (fun u ↦ c + sqrtC a * u) '' stdHalfEllipse (R ^ n / Real.sqrt ‖a‖)
theorem genHalfEllipseU_def (n : ℕ) (R : ℝ) (a c : ℂ) : genHalfEllipseU n R a c =
    (fun u ↦ c + sqrtC a * u) '' stdHalfEllipse (R ^ n / Real.sqrt ‖a‖) := by rfl
@[simp, grind =] theorem mem_genHalfEllipseU_image_iff {n : ℕ} {R : ℝ} {a c w : ℂ} :
    w ∈ genHalfEllipseU n R a c ↔
      ∃ u ∈ stdHalfEllipse (R ^ n / Real.sqrt ‖a‖), c + sqrtC a * u = w := by rfl
/-- Open ellipse interior with foci $v_\pm = c \pm 2\sqrt{a}$. -/
noncomputable def genEllipseInterior (n : ℕ) (R : ℝ) (a c : ℂ) : Set ℂ :=
  {w : ℂ | ‖w - critValMinus a c‖ + ‖w - critValPlus a c‖ < 2 * (R ^ n + ‖a‖ / R ^ n)}
theorem genEllipseInterior_def (n : ℕ) (R : ℝ) (a c : ℂ) : genEllipseInterior n R a c =
    {w : ℂ | ‖w - critValMinus a c‖ + ‖w - critValPlus a c‖ < 2 * (R ^ n + ‖a‖ / R ^ n)} := by rfl
@[simp, grind =] theorem mem_genEllipseInterior_iff {n : ℕ} {R : ℝ} {a c w : ℂ} :
    w ∈ genEllipseInterior n R a c ↔
      ‖w - critValMinus a c‖ + ‖w - critValPlus a c‖ < 2 * (R ^ n + ‖a‖ / R ^ n) := by rfl
/-- Ellipse boundary curve $\mathcal{E}$ with foci $v_\pm = c \pm 2\sqrt{a}$. -/
noncomputable def genEllipseCurve (n : ℕ) (R : ℝ) (a c : ℂ) : Set ℂ :=
  {w : ℂ | ‖w - critValMinus a c‖ + ‖w - critValPlus a c‖ = 2 * (R ^ n + ‖a‖ / R ^ n)}
theorem genEllipseCurve_def (n : ℕ) (R : ℝ) (a c : ℂ) : genEllipseCurve n R a c =
    {w : ℂ | ‖w - critValMinus a c‖ + ‖w - critValPlus a c‖ = 2 * (R ^ n + ‖a‖ / R ^ n)} := by rfl
@[simp, grind =] theorem mem_genEllipseCurve_iff {n : ℕ} {R : ℝ} {a c w : ℂ} :
    w ∈ genEllipseCurve n R a c ↔
      ‖w - critValMinus a c‖ + ‖w - critValPlus a c‖ = 2 * (R ^ n + ‖a‖ / R ^ n) := by rfl
theorem div_sqrtC_eq_mul_exp_div {a : ℂ} (ha : a ≠ 0) (z : ℂ) :
    z / sqrtC a = (z * Complex.exp (-Complex.I * (a.arg / 2))) / (Real.sqrt ‖a‖ : ℂ) := by
  rw [sqrtC_eq_polar ha, mul_comm (Real.sqrt ‖a‖ : ℂ), ← div_div, div_eq_mul_inv z,
    ← Complex.exp_neg, neg_mul]
theorem div_sqrtC_re_pos_iff {a : ℂ} (ha : a ≠ 0) {z : ℂ} :
    0 < (z / sqrtC a).re ↔ 0 < (z * Complex.exp (-Complex.I * (a.arg / 2))).re := by
  rw [div_sqrtC_eq_mul_exp_div ha, Complex.div_ofReal_re,
    div_pos_iff_of_pos_right (Real.sqrt_pos.mpr (norm_pos_iff.mpr ha))]
private lemma focal_sum_rescale {R : ℝ} (hR : 0 < R) {a : ℂ} (ha : a ≠ 0) (n : ℕ) (c w : ℂ) :
    ‖w - critValMinus a c‖ + ‖w - critValPlus a c‖ =
        Real.sqrt ‖a‖ * (‖(w - c) / sqrtC a - 2‖ + ‖(w - c) / sqrtC a + 2‖) ∧
      2 * (R ^ n + ‖a‖ / R ^ n) =
        Real.sqrt ‖a‖ * (2 * (R ^ n / Real.sqrt ‖a‖ + (R ^ n / Real.sqrt ‖a‖)⁻¹)) := by
  have hsC := sqrtC_ne_zero ha; have hs := Real.sqrt_pos.mpr (norm_pos_iff.mpr ha)
  refine ⟨?_, by field_simp [hs.ne', pow_ne_zero n hR.ne']; rw [Real.sq_sqrt (norm_nonneg a)]⟩
  rw [show w - critValPlus a c = sqrtC a * ((w - c) / sqrtC a - 2) by
        rw [critValPlus_def]; field_simp [hsC]; ring,
      show w - critValMinus a c = sqrtC a * ((w - c) / sqrtC a + 2) by
        rw [critValMinus_def]; field_simp [hsC]; ring, norm_mul, norm_mul, norm_sqrtC]; ring
theorem mem_genHalfEllipseU_iff {n : ℕ} {R : ℝ} (hR : 0 < R) {a : ℂ} (ha : a ≠ 0) {c w : ℂ} :
    w ∈ genHalfEllipseU n R a c ↔
      w ∈ genEllipseInterior n R a c ∧ 0 < ((w - c) / sqrtC a).re := by
  have hsC := sqrtC_ne_zero ha; obtain ⟨hf1, hf2⟩ := focal_sum_rescale hR ha n c w
  rw [mem_genHalfEllipseU_image_iff, mem_genEllipseInterior_iff, hf1, hf2,
    mul_lt_mul_iff_right₀ (Real.sqrt_pos.mpr (norm_pos_iff.mpr ha))]
  refine ⟨fun ⟨_, hu, h⟩ ↦ ?_, fun h ↦ ⟨(w - c) / sqrtC a, mem_stdHalfEllipse_iff.mpr h,
    by rw [mul_div_cancel₀ _ hsC, add_sub_cancel]⟩⟩
  rcases h with rfl; rwa [add_sub_cancel_left, mul_div_cancel_left₀ _ hsC, ← mem_stdHalfEllipse_iff]
theorem mem_genHalfEllipseU_iff_rot {n : ℕ} {R : ℝ} (hR : 0 < R) {a : ℂ} (ha : a ≠ 0) {c w : ℂ} :
    w ∈ genHalfEllipseU n R a c ↔ w ∈ genEllipseInterior n R a c ∧
      0 < ((w - c) * Complex.exp (-Complex.I * (a.arg / 2))).re := by
  rw [mem_genHalfEllipseU_iff hR ha, div_sqrtC_re_pos_iff ha]
theorem mem_genHalfEllipseU_ofReal_iff {n : ℕ} {R : ℝ} (hR : 0 < R) {a : ℝ} (ha : 0 < a)
    {c w : ℂ} : w ∈ genHalfEllipseU n R (a : ℂ) c ↔
      w ∈ genEllipseInterior n R (a : ℂ) c ∧ c.re < w.re := by
  rw [mem_genHalfEllipseU_iff hR (Complex.ofReal_ne_zero.mpr ha.ne'), sqrtC_ofReal_nonneg ha.le,
    Complex.div_ofReal_re, div_pos_iff_of_pos_right (Real.sqrt_pos.mpr ha), Complex.sub_re, sub_pos]
theorem genEllipse_foci_sq_sub_sq {R : ℝ} (hR : R ≠ 0) (n : ℕ) (a c : ℂ) :
    ((R : ℂ) ^ n + a / (R : ℂ) ^ n) ^ 2 - ((R : ℂ) ^ n - a / (R : ℂ) ^ n) ^ 2 = (2 * sqrtC a) ^ 2 ∧
      (R ^ n + ‖a‖ / R ^ n) ^ 2 - (R ^ n - ‖a‖ / R ^ n) ^ 2 = ‖critValPlus a c - c‖ ^ 2 := by
  have hRnC : ((R : ℂ) ^ n) ≠ 0 := pow_ne_zero n (Complex.ofReal_ne_zero.mpr hR)
  refine ⟨by rw [mul_pow, sqrtC_sq]; field_simp [hRnC]; ring, ?_⟩
  rw [critValPlus_def, add_sub_cancel_left, norm_mul, Complex.norm_two, norm_sqrtC, mul_pow,
    Real.sq_sqrt (norm_nonneg a)]; field_simp [pow_ne_zero n hR]; ring
theorem mem_genEllipseCurve_iff_quad {n : ℕ} {R : ℝ} (hR : 0 < R) {a : ℂ} (ha : a ≠ 0)
    (haR : ‖a‖ < R ^ (2 * n)) (c w : ℂ) : w ∈ genEllipseCurve n R a c ↔
    (((w - c) * Complex.exp (-Complex.I * (a.arg / 2))).re / (R ^ n + ‖a‖ / R ^ n)) ^ 2 +
      (((w - c) * Complex.exp (-Complex.I * (a.arg / 2))).im / (R ^ n - ‖a‖ / R ^ n)) ^ 2 = 1 := by
  have hρ := one_lt_reducedRadius hR ha haR; have hs := Real.sqrt_pos.mpr (norm_pos_iff.mpr ha)
  obtain ⟨hf1, hf2⟩ := focal_sum_rescale hR ha n c w
  let u := (w - c) / sqrtC a; let ρ := R ^ n / Real.sqrt ‖a‖
  have heq : ‖u - 2‖ + ‖u + 2‖ = 2 * (ρ + ρ⁻¹) ↔
      (u.re / (ρ + ρ⁻¹)) ^ 2 + (u.im / (ρ - ρ⁻¹)) ^ 2 = 1 := by
    rw [le_antisymm_iff, le_antisymm_iff, ← not_lt (a := ‖u - 2‖ + ‖u + 2‖),
      ← not_lt (a := (u.re / (ρ + ρ⁻¹)) ^ 2 + (u.im / (ρ - ρ⁻¹)) ^ 2),
      (focal_sum_le_iff_quad_le hρ u).symm,
      (mem_stdEllipse_iff_quad hρ u).symm.trans mem_stdEllipse_iff]
  have hAB : Real.sqrt ‖a‖ * (ρ + ρ⁻¹) = R ^ n + ‖a‖ / R ^ n ∧
      Real.sqrt ‖a‖ * (ρ - ρ⁻¹) = R ^ n - ‖a‖ / R ^ n := by
    dsimp [ρ]; constructor <;> field_simp [hs.ne', pow_ne_zero n hR.ne'] <;>
      rw [Real.sq_sqrt (norm_nonneg a)]
  rw [mem_genEllipseCurve_iff, hf1, hf2, mul_right_inj' hs.ne', heq]
  simp only [u, div_sqrtC_eq_mul_exp_div ha, div_ofReal_re, div_ofReal_im, div_div, hAB.1, hAB.2]
theorem critValPlus_mem_genHalfEllipseU {n : ℕ} {R : ℝ} (hR : 0 < R) {a : ℂ} (ha : a ≠ 0)
    (haR : ‖a‖ < R ^ (2 * n)) (c : ℂ) : critValPlus a c ∈ genHalfEllipseU n R a c :=
  ⟨2, two_mem_stdHalfEllipse (one_lt_reducedRadius hR ha haR), by rw [critValPlus_def, mul_comm]⟩
theorem isOpen_genHalfEllipseU {n : ℕ} {R : ℝ} {a : ℂ} (ha : a ≠ 0) (c : ℂ) :
    IsOpen (genHalfEllipseU n R a c) :=
  ((Homeomorph.mulLeft₀ (sqrtC a) (sqrtC_ne_zero ha)).trans (Homeomorph.addLeft c)).isOpenMap _
    isOpen_stdHalfEllipse
theorem closure_genHalfEllipseU_eq {n : ℕ} {R : ℝ} {a : ℂ} (ha : a ≠ 0) (c : ℂ) :
    closure (genHalfEllipseU n R a c) =
      (fun u ↦ c + sqrtC a * u) '' closure (stdHalfEllipse (R ^ n / Real.sqrt ‖a‖)) :=
  (((Homeomorph.mulLeft₀ _ (sqrtC_ne_zero ha)).trans (Homeomorph.addLeft c)).image_closure _).symm
private lemma mem_genHalfEllipseU_sub_iff {n : ℕ} {R : ℝ} {a c z : ℂ} :
    z ∈ genHalfEllipseU n R a c ↔ z - c ∈ genHalfEllipseU n R a 0 := by
  simp [mem_genHalfEllipseU_image_iff, eq_sub_iff_add_eq, add_comm c]

/-! ### Joukowski factorization, power-rescaling bijection, and degree-2 polynomial-like maps -/
theorem genMcMullen_eq_joukowski (n : ℕ) {a : ℂ} (ha : a ≠ 0) (c : ℂ) {z : ℂ} (hz : z ≠ 0) :
    genMcMullen n a c z = c + sqrtC a * joukowski (z ^ n / sqrtC a) := by
  rw [genMcMullen_def, joukowski_def, inv_div]
  field_simp [sqrtC_ne_zero ha, pow_ne_zero n hz]; rw [sqrtC_sq]; ring
theorem genMcMullen_mem_genEllipseCurve_of_norm_eq (n : ℕ) {R : ℝ} (hR : 0 < R) {a : ℂ}
    (ha : a ≠ 0) (c : ℂ) {z : ℂ} (hz : ‖z‖ = R) :
    genMcMullen n a c z ∈ genEllipseCurve n R a c := by
  have hsC := sqrtC_ne_zero ha; have hz0 := norm_ne_zero_iff.mp (hz.trans_ne hR.ne')
  obtain ⟨hf1, hf2⟩ := focal_sum_rescale hR ha n c (genMcMullen n a c z)
  have hdiv : (genMcMullen n a c z - c) / sqrtC a = joukowski (z ^ n / sqrtC a) := by
    rw [genMcMullen_eq_joukowski n ha c hz0, add_sub_cancel_left, mul_div_cancel_left₀ _ hsC]
  rw [mem_genEllipseCurve_iff, hf1, hf2, hdiv,
    norm_joukowski_sub_two_add_add_two (div_ne_zero (pow_ne_zero n hz0) hsC),
    norm_div, norm_pow, hz, norm_sqrtC]
private lemma polarMap_pow_div_sqrtC {a : ℂ} (ha : a ≠ 0) (n k : ℕ) (r θ : ℝ) :
    polarMap (r, θ) ^ n / sqrtC a =
      polarMap (r ^ n / Real.sqrt ‖a‖, n * θ - a.arg / 2 - 2 * Real.pi * k) := by
  have hs : sqrtC a = polarMap (Real.sqrt ‖a‖, a.arg / 2) := by
    rw [sqrtC_eq_polar ha, polarMap_apply]; push_cast; rfl
  have hper : ∀ s φ : ℝ, polarMap (s, φ - 2 * Real.pi * k) = polarMap (s, φ) := fun s φ ↦ by
    rw [polarMap_apply, polarMap_apply, show I * (φ : ℂ) =
      I * ((φ - 2 * Real.pi * k : ℝ) : ℂ) + (k : ℂ) * (2 * Real.pi * I) by push_cast; ring,
      exp_add, exp_nat_mul, exp_two_pi_mul_I, one_pow, mul_one]
  rw [polarMap_pow, hs, div_eq_mul_inv, polarMap_inv, polarMap_mul, hper]; rfl
theorem injOn_pow_div_sqrtC_genClosedSectorU' {n : ℕ} (hn : n ≠ 0) {R : ℝ} (hR : 0 < R) {a : ℂ}
    (ha : a ≠ 0) (k : ℕ) : InjOn (fun z : ℂ ↦ z ^ n / sqrtC a) (genClosedSectorU' n R a k) := by
  have hn_pos := Nat.cast_pos (α := ℝ).mpr (Nat.pos_of_ne_zero hn)
  have hs := Real.sqrt_pos.mpr (norm_pos_iff.mpr ha); have hr₁_pos := innerRadius_pos hR ha n
  intro z₁ hz₁ z₂ hz₂ heq
  obtain ⟨r_a, hr_a, θ_a, hθ_a, rfl⟩ := mem_genClosedSectorU'_iff.mp hz₁
  obtain ⟨r_b, hr_b, θ_b, hθ_b, rfl⟩ := mem_genClosedSectorU'_iff.mp hz₂
  dsimp only at heq; rw [polarMap_pow_div_sqrtC ha n k, polarMap_pow_div_sqrtC ha n k] at heq
  have hφ_mem : ∀ {θ : ℝ}, θ ∈ Icc (sectorAngleLo n a k) (sectorAngleHi n a k) →
      n * θ - a.arg / 2 - 2 * Real.pi * k ∈ Ico (-(Real.pi / 2)) (-(Real.pi / 2) + 2 * Real.pi) :=
    fun ⟨hlo, hhi⟩ ↦ by
      rw [sectorAngleLo_def, div_le_iff₀ (by positivity : (0 : ℝ) < 2 * n)] at hlo
      rw [sectorAngleHi_def, le_div_iff₀ (by positivity : (0 : ℝ) < 2 * n)] at hhi
      exact ⟨by linarith, by linarith [Real.pi_pos]⟩
  have hinj := injOn_polarMap (-(Real.pi / 2))
    (x₁ := (r_a ^ n / Real.sqrt ‖a‖, n * θ_a - a.arg / 2 - 2 * Real.pi * k))
    ⟨div_pos (pow_pos (hr₁_pos.trans_le hr_a.1) n) hs, hφ_mem hθ_a⟩
    (x₂ := (r_b ^ n / Real.sqrt ‖a‖, n * θ_b - a.arg / 2 - 2 * Real.pi * k))
    ⟨div_pos (pow_pos (hr₁_pos.trans_le hr_b.1) n) hs, hφ_mem hθ_b⟩ heq
  have hr_eq : r_a = r_b := (pow_left_inj₀ (hr₁_pos.trans_le hr_a.1).le
    (hr₁_pos.trans_le hr_b.1).le hn).mp ((div_left_inj₀ hs.ne').mp (congrArg Prod.fst hinj))
  rw [hr_eq, mul_left_cancel₀ hn_pos.ne' (by linarith [congrArg Prod.snd hinj] : n * θ_a = n * θ_b)]
theorem bijOn_pow_div_sqrtC_genSectorU' {n : ℕ} (hn : n ≠ 0) {R : ℝ} (hR : 0 < R)
    {a : ℂ} (ha : a ≠ 0) (haR : ‖a‖ < R ^ (2 * n)) (k : ℕ) :
    BijOn (fun z : ℂ ↦ z ^ n / sqrtC a) (genSectorU' n R a k)
      (rightHalfAnnulus (R ^ n / Real.sqrt ‖a‖)) := by
  have hn_pos := Nat.cast_pos (α := ℝ).mpr (Nat.pos_of_ne_zero hn)
  have hs := Real.sqrt_pos.mpr (norm_pos_iff.mpr ha); have hr₁_pos := innerRadius_pos hR ha n
  have hρ0 := zero_lt_one.trans (one_lt_reducedRadius hR ha haR)
  have hr₁_pow : (‖a‖ ^ ((1 : ℝ) / n) / R) ^ n / Real.sqrt ‖a‖ = (R ^ n / Real.sqrt ‖a‖)⁻¹ := by
    rw [div_pow, rpow_one_div_pow_nat (norm_nonneg a) hn, inv_div]
    field_simp [hs.ne', pow_ne_zero n hR.ne']; exact (Real.sq_sqrt (norm_nonneg a)).symm
  refine ⟨?_, (injOn_pow_div_sqrtC_genClosedSectorU' hn hR ha k).mono
    polarSector_subset_closedPolarSector, ?_⟩
  · intro z hz; obtain ⟨r, ⟨hr1, hr2⟩, θ, ⟨hθ1, hθ2⟩, rfl⟩ := mem_genSectorU'_iff.mp hz
    rw [sectorAngleLo_def, div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * n)] at hθ1
    rw [sectorAngleHi_def, lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * n)] at hθ2
    dsimp only; rw [rightHalfAnnulus_eq_polarSector hρ0, polarMap_pow_div_sqrtC ha n k]
    exact polarMap_mem_polarSector
      ⟨hr₁_pow ▸ div_lt_div_of_pos_right (pow_lt_pow_left₀ hr1 hr₁_pos.le hn) hs,
        div_lt_div_of_pos_right (pow_lt_pow_left₀ hr2 (hr₁_pos.trans hr1).le hn) hs⟩
      ⟨by linarith, by linarith⟩
  · intro w hw; rw [rightHalfAnnulus_eq_polarSector hρ0] at hw
    obtain ⟨s, ⟨hs1, hs2⟩, φ, ⟨hφ1, hφ2⟩, rfl⟩ := mem_polarSector_iff.mp hw
    have hs_pos : 0 < s := (inv_pos.mpr hρ0).trans hs1
    let r := (s * Real.sqrt ‖a‖) ^ ((1 : ℝ) / n); let θ := (φ + a.arg / 2 + 2 * Real.pi * k) / n
    have hr_pos : 0 < r := Real.rpow_pos_of_pos (mul_pos hs_pos hs) _
    have hr_pow : r ^ n / Real.sqrt ‖a‖ = s := by
      dsimp [r]; rw [rpow_one_div_pow_nat (mul_pos hs_pos hs).le hn, mul_div_cancel_right₀ _ hs.ne']
    have hθ_eq : n * θ - a.arg / 2 - 2 * Real.pi * k = φ := by
      dsimp [θ]; field_simp [hn_pos.ne']; ring
    refine ⟨polarMap (r, θ), mem_genSectorU'_iff.mpr ⟨r,
      ⟨lt_of_pow_lt_pow_left₀ n hr_pos.le
        ((div_lt_div_iff_of_pos_right hs).mp (by rwa [hr₁_pow, hr_pow])),
        lt_of_pow_lt_pow_left₀ n hR.le ((div_lt_div_iff_of_pos_right hs).mp (by rwa [hr_pow]))⟩,
      θ, ⟨by rw [sectorAngleLo_def, div_lt_iff₀ (by positivity)]; dsimp [θ]
             field_simp [hn_pos.ne']; linarith,
          by rw [sectorAngleHi_def, lt_div_iff₀ (by positivity)]; dsimp [θ]
             field_simp [hn_pos.ne']; linarith⟩, rfl⟩,
      by dsimp only; rw [polarMap_pow_div_sqrtC ha n k, hr_pow, hθ_eq]⟩
theorem image_genMcMullen_genSectorU' {n : ℕ} (hn : n ≠ 0) {R : ℝ} (hR : 0 < R)
    {a : ℂ} (ha : a ≠ 0) (haR : ‖a‖ < R ^ (2 * n)) (c : ℂ) (k : ℕ) :
    genMcMullen n a c '' genSectorU' n R a k = genHalfEllipseU n R a c := by
  have heq : EqOn (genMcMullen n a c)
      ((fun u ↦ c + sqrtC a * u) ∘ joukowski ∘ fun z ↦ z ^ n / sqrtC a) (genSectorU' n R a k) :=
    fun _ hz ↦ genMcMullen_eq_joukowski n ha c (ne_zero_of_mem_genSectorU' hz)
  rw [image_congr heq, image_comp, image_comp,
    (bijOn_pow_div_sqrtC_genSectorU' hn hR ha haR k).image_eq,
    image_joukowski_rightHalfAnnulus (one_lt_reducedRadius hR ha haR), genHalfEllipseU_def]
theorem image_genMcMullen_genSectorU'_eq_zero {n : ℕ} (hn : n ≠ 0) {R : ℝ} (hR : 0 < R)
    {a : ℂ} (ha : a ≠ 0) (haR : ‖a‖ < R ^ (2 * n)) (c : ℂ) (k : ℕ) :
    genMcMullen n a c '' genSectorU' n R a k = genMcMullen n a c '' genSectorU' n R a 0 := by
  rw [image_genMcMullen_genSectorU' hn hR ha haR, image_genMcMullen_genSectorU' hn hR ha haR]
private lemma critPt_even_pow_div_sqrtC {n : ℕ} (hn : n ≠ 0) {a : ℂ} (ha : a ≠ 0) (k : ℕ) :
    (critPt n a (2 * k)) ^ n / sqrtC a = 1 := by
  rw [critPt_pow hn, pow_mul, neg_one_sq, one_pow, one_mul, div_self (sqrtC_ne_zero ha)]
theorem critPt_even_mem_genSectorU' {n : ℕ} (hn : n ≠ 0) {R : ℝ} (hR : 0 < R) {a : ℂ} (ha : a ≠ 0)
    (haR : ‖a‖ < R ^ (2 * n)) (k : ℕ) : critPt n a (2 * k) ∈ genSectorU' n R a k := by
  have ha_pos := norm_pos_iff.mpr ha
  let r₀ := ‖a‖ ^ ((1 : ℝ) / (2 * n)); let θ₀ := (a.arg + 4 * Real.pi * k) / (2 * n)
  have hr₀_pos : 0 < r₀ := Real.rpow_pos_of_pos ha_pos _
  have hr₀_pow : r₀ ^ (2 * n) = ‖a‖ := by
    dsimp [r₀]; rw [← Real.rpow_natCast, ← Real.rpow_mul ha_pos.le, show (1 : ℝ) / (2 * n) *
      ((2 * n : ℕ) : ℝ) = 1 by push_cast; field_simp [Nat.cast_ne_zero.mpr hn], Real.rpow_one]
  have hpol : polarMap (r₀, θ₀) = critPt n a (2 * k) := by
    rw [polarMap_eq_exp hr₀_pos, critPt_def, ite_eq_right ha]; congr 1
    rw [show Real.log r₀ = Real.log ‖a‖ / (2 * n) by dsimp [r₀]; rw [Real.log_rpow ha_pos]; ring,
      Complex.log]; dsimp [θ₀]; push_cast; ring
  refine mem_genSectorU'_iff.mpr ⟨r₀, ⟨lt_of_pow_lt_pow_left₀ (2 * n) hr₀_pos.le ?_,
    lt_of_pow_lt_pow_left₀ (2 * n) hR.le (hr₀_pow ▸ haR)⟩, θ₀,
    ⟨sectorAngleLo_def n a k ▸ div_lt_div_of_pos_right (by linarith [Real.pi_pos]) (by positivity),
      sectorAngleHi_def n a k ▸ div_lt_div_of_pos_right (by linarith [Real.pi_pos])
        (by positivity)⟩, hpol⟩
  rw [hr₀_pow, div_pow, mul_comm 2 n, pow_mul, rpow_one_div_pow_nat ha_pos.le hn, mul_comm n 2,
    div_lt_iff₀ (pow_pos hR (2 * n)), sq]; exact mul_lt_mul_of_pos_left haR ha_pos
theorem forall_iterate_critPt_mem_genSectorU'_iff {n : ℕ} (hn : n ≠ 0) {R : ℝ} (hR : 0 < R)
    {a : ℂ} (ha : a ≠ 0) (haR : ‖a‖ < R ^ (2 * n)) (c : ℂ) (k : ℕ) :
    (∀ m : ℕ, (genMcMullen n a c)^[m] (critPt n a (2 * k)) ∈ genSectorU' n R a k) ↔
      (∀ m : ℕ, (genMcMullen n a c)^[m] (critValPlus a c) ∈ genSectorU' n R a k) :=
  ⟨fun h m ↦ by simpa [iterate_succ_apply, genMcMullen_critPt_even hn a c k] using h (m + 1),
    fun h m ↦ match m with
      | 0 => critPt_even_mem_genSectorU' hn hR ha haR k
      | m + 1 => by simpa [iterate_succ_apply, genMcMullen_critPt_even hn a c k] using h m⟩
theorem deriv_genMcMullen_eq_zero_iff_mem_genSectorU' {n : ℕ} (hn : n ≠ 0) {R : ℝ} (hR : 0 < R)
    {a : ℂ} (ha : a ≠ 0) (haR : ‖a‖ < R ^ (2 * n)) (c : ℂ) (k : ℕ) {z : ℂ}
    (hz : z ∈ genSectorU' n R a k) : deriv (genMcMullen n a c) z = 0 ↔ z = critPt n a (2 * k) := by
  refine ⟨fun hd ↦ ?_, fun h ↦ h ▸ deriv_genMcMullen_critPt hn ha c (2 * k)⟩
  have hpow := (deriv_genMcMullen_eq_zero_iff hn a c (ne_zero_of_mem_genSectorU' hz)).mp hd
  have hbij := bijOn_pow_div_sqrtC_genSectorU' hn hR ha haR k
  have hsq : (z ^ n / sqrtC a) ^ 2 = 1 := by
    rw [div_pow, ← pow_mul, mul_comm n 2, hpow, sqrtC_sq, div_self ha]
  have hw1 : z ^ n / sqrtC a = 1 := (sq_eq_one_iff.mp hsq).resolve_right fun hneg ↦ by
    linarith [(mem_rightHalfAnnulus_iff.mp (hbij.mapsTo hz)).2.2, show (z ^ n / sqrtC a).re = -1 by
      rw [hneg]; norm_num]
  exact hbij.injOn hz (critPt_even_mem_genSectorU' hn hR ha haR k)
    (hw1.trans (critPt_even_pow_div_sqrtC hn ha k).symm)
theorem genMcMullen_fiber_critValPlus {n : ℕ} (hn : n ≠ 0) {R : ℝ} (hR : 0 < R)
    {a : ℂ} (ha : a ≠ 0) (haR : ‖a‖ < R ^ (2 * n)) (c : ℂ) (k : ℕ) :
    genSectorU' n R a k ∩ genMcMullen n a c ⁻¹' {critValPlus a c} = {critPt n a (2 * k)} := by
  have hbij := bijOn_pow_div_sqrtC_genSectorU' hn hR ha haR k
  ext z; simp only [mem_inter_iff, mem_preimage, mem_singleton_iff]
  refine ⟨fun ⟨hz, hfz⟩ ↦ ?_, fun h ↦ h ▸ ⟨critPt_even_mem_genSectorU' hn hR ha haR k,
    genMcMullen_critPt_even hn a c k⟩⟩
  rw [genMcMullen_eq_joukowski n ha c (ne_zero_of_mem_genSectorU' hz), critValPlus_def] at hfz
  have hj2 : joukowski (z ^ n / sqrtC a) = 2 :=
    mul_left_cancel₀ (sqrtC_ne_zero ha) (by linear_combination hfz)
  exact hbij.injOn hz (critPt_even_mem_genSectorU' hn hR ha haR k) ((mem_singleton_iff.mp
    (joukowski_fiber_two (one_lt_reducedRadius hR ha haR) ▸ ⟨hbij.mapsTo hz, hj2⟩)).trans
    (critPt_even_pow_div_sqrtC hn ha k).symm)
theorem genMcMullen_fiber_ncard_eq_two {n : ℕ} (hn : n ≠ 0) {R : ℝ} (hR : 0 < R)
    {a : ℂ} (ha : a ≠ 0) (haR : ‖a‖ < R ^ (2 * n)) (c : ℂ) (k : ℕ) {w : ℂ}
    (hw : w ∈ genHalfEllipseU n R a c) (hne : w ≠ critValPlus a c) :
    (genSectorU' n R a k ∩ genMcMullen n a c ⁻¹' {w}).ncard = 2 := by
  have hbij := bijOn_pow_div_sqrtC_genSectorU' hn hR ha haR k
  obtain ⟨u, hu, rfl⟩ := mem_genHalfEllipseU_image_iff.mp hw
  have himg : (fun z : ℂ ↦ z ^ n / sqrtC a) ''
      (genSectorU' n R a k ∩ genMcMullen n a c ⁻¹' {c + sqrtC a * u}) =
      rightHalfAnnulus (R ^ n / Real.sqrt ‖a‖) ∩ joukowski ⁻¹' {u} := by
    ext v; simp only [mem_image, mem_inter_iff, mem_preimage, mem_singleton_iff]
    refine ⟨?_, fun ⟨hv, hjv⟩ ↦ ?_⟩
    · rintro ⟨z, ⟨hz, hfz⟩, rfl⟩
      rw [genMcMullen_eq_joukowski n ha c (ne_zero_of_mem_genSectorU' hz)] at hfz
      exact ⟨hbij.mapsTo hz, mul_left_cancel₀ (sqrtC_ne_zero ha) (add_left_cancel hfz)⟩
    · obtain ⟨z, hz, rfl⟩ := hbij.surjOn hv
      exact ⟨z, ⟨hz, by rw [genMcMullen_eq_joukowski n ha c (ne_zero_of_mem_genSectorU' hz), hjv]⟩,
        rfl⟩
  rw [← (hbij.injOn.mono inter_subset_left).ncard_image, himg]
  exact joukowski_fiber_ncard_eq_two (one_lt_reducedRadius hR ha haR) hu
    (fun h2 ↦ hne (by rw [h2, critValPlus_def, mul_comm]))
theorem mapsTo_genMcMullen_frontier_genSectorU' {n : ℕ} (hn : n ≠ 0) {R : ℝ} (hR : 0 < R)
    {a : ℂ} (ha : a ≠ 0) (haR : ‖a‖ < R ^ (2 * n)) (c : ℂ) (k : ℕ) :
    MapsTo (genMcMullen n a c) (frontier (genSectorU' n R a k)) (genHalfEllipseU n R a c)ᶜ := by
  have hr₁_pos := innerRadius_pos hR ha n
  have hopen : IsOpen (genSectorU' n R a k) :=
    isOpen_polarSector hr₁_pos (sectorAngleHi_sub_sectorAngleLo_lt_two_pi hn a k)
  intro z hz hmem
  have hz_cl := closure_genSectorU'_eq_genClosedSectorU' hn hR haR k ▸ hz.1
  obtain ⟨u, hu, hu_eq⟩ := mem_genHalfEllipseU_image_iff.mp hmem
  rw [genMcMullen_eq_joukowski n ha c (ne_zero_of_mem_closedPolarSector hr₁_pos hz_cl)] at hu_eq
  have hju := mul_left_cancel₀ (sqrtC_ne_zero ha) (add_left_cancel hu_eq.symm)
  obtain ⟨z', hz', heq⟩ := (bijOn_pow_div_sqrtC_genSectorU' hn hR ha haR k).surjOn
    ((joukowski_mem_stdHalfEllipse_iff (one_lt_reducedRadius hR ha haR)).mp (hju ▸ hu))
  exact (by simpa [hopen.interior_eq] using hz.2 : z ∉ genSectorU' n R a k)
    (injOn_pow_div_sqrtC_genClosedSectorU' hn hR ha k hz_cl
      (polarSector_subset_closedPolarSector hz') heq.symm ▸ hz')
/-- **Master Degree-2 Polynomial-Like Theorem** for `genMcMullen n a c` on `genSectorU' n R a k`. -/
theorem isPolynomialLikeDegTwo_genSectorU' {n : ℕ} (hn : 1 ≤ n) {R : ℝ} (hR : 0 < R)
    {a : ℂ} (ha : a ≠ 0) (haR : ‖a‖ < R ^ (2 * n)) (c : ℂ) (k : ℕ)
    (hcl : closure (genSectorU' n R a k) ⊆ genHalfEllipseU n R a c) :
    Dynamics.IsPolynomialLikeDegTwo (genMcMullen n a c)
      (genSectorU' n R a k) (genHalfEllipseU n R a c) := by
  have hn0 := Nat.ne_zero_of_lt hn; have hr₁_pos := innerRadius_pos hR ha n
  have hθ_2pi := sectorAngleHi_sub_sectorAngleLo_lt_two_pi hn0 a k
  have hopen_dom : IsOpen (genSectorU' n R a k) := isOpen_polarSector hr₁_pos hθ_2pi
  have hbdd_cod : Bornology.IsBounded (genHalfEllipseU n R a c) :=
    ((isBounded_stdHalfEllipse.isCompact_closure.image
      (continuous_const.add (continuous_const.mul continuous_id))).isBounded).subset
      (image_mono subset_closure)
  have hconv_cod : Convex ℝ (genHalfEllipseU n R a c) := by
    rintro _ ⟨u₁, hu₁, rfl⟩ _ ⟨u₂, hu₂, rfl⟩ s t hs ht hst
    refine ⟨s • u₁ + t • u₂, convex_stdHalfEllipse hu₁ hu₂ hs ht hst, ?_⟩
    have hstC : (s : ℂ) + (t : ℂ) = 1 := by exact_mod_cast hst
    simp only [Complex.real_smul]; linear_combination -c * hstC
  have hcont_cl : ContinuousOn (genMcMullen n a c) (closure (genSectorU' n R a k)) := fun z hz ↦
    (differentiableAt_genMcMullen n a c (ne_zero_of_mem_closedPolarSector hr₁_pos
      (closure_genSectorU'_eq_genClosedSectorU' hn0 hR haR k ▸ hz))).continuousAt.continuousWithinAt
  refine ⟨⟨⟨hopen_dom, isOpen_genHalfEllipseU ha c⟩, ⟨isBounded_polarSector, hbdd_cod⟩,
      ⟨isSimplyConnected_polarSector hr₁_pos (innerRadius_lt_outerRadius hn0 hR haR)
          (sectorAngleLo_lt_sectorAngleHi hn0 a k) hθ_2pi,
        hconv_cod.isSimplyConnected ⟨critValPlus a c, critValPlus_mem_genHalfEllipseU hR ha haR c⟩⟩,
      hcl, fun z hz ↦ (differentiableAt_genMcMullen n a c
        (ne_zero_of_mem_genSectorU' hz)).differentiableWithinAt,
      image_genMcMullen_genSectorU' hn0 hR ha haR c k,
      fun _ hK hKU ↦ Dynamics.isCompact_inter_preimage_of_mapsTo_frontier hopen_dom
        isBounded_polarSector hcont_cl (mapsTo_genMcMullen_frontier_genSectorU' hn0 hR ha haR c k)
        hK hKU⟩,
    ⟨critPt n a (2 * k), ⟨critPt_even_mem_genSectorU' hn0 hR ha haR k,
      deriv_genMcMullen_critPt hn0 ha c (2 * k)⟩, fun z ⟨hz, hd⟩ ↦
        (deriv_genMcMullen_eq_zero_iff_mem_genSectorU' hn0 hR ha haR c k hz).mp hd⟩,
    fun w hw c₀ hc₀ hd ↦ ?_⟩
  rcases (deriv_genMcMullen_eq_zero_iff_mem_genSectorU' hn0 hR ha haR c k hc₀).mp hd with rfl
  rw [genMcMullen_critPt_even hn0 a c k]; exact ⟨fun hw_eq ↦
    hw_eq ▸ genMcMullen_fiber_critValPlus hn0 hR ha haR c k,
    genMcMullen_fiber_ncard_eq_two hn0 hR ha haR c k hw⟩
private lemma sectorTriv_fiber {n : ℕ} (hn : n ≠ 0) {R : ℝ} (hR : 0 < R) {a : ℂ} (ha : a ≠ 0)
    (haR : ‖a‖ < R ^ (2 * n)) (k : ℕ) :
    let φ := polarSectorTriv (‖a‖ ^ ((1 : ℝ) / n) / R) R (sectorAngleLo n a k) (sectorAngleHi n a k)
    InjOn φ (closedBall 0 1) ∧ φ '' ball 0 1 = genSectorU' n R a k ∧
      φ '' closedBall 0 1 = closure (genSectorU' n R a k) := by
  have hr := innerRadius_lt_outerRadius hn hR haR; have hθ := sectorAngleLo_lt_sectorAngleHi hn a k
  exact ⟨injOn_polarSectorTriv_closedBall (innerRadius_pos hR ha n) hr hθ
      (sectorAngleHi_sub_sectorAngleLo_lt_two_pi hn a k), image_polarSectorTriv_ball hr hθ,
    (image_polarSectorTriv_closedBall hr hθ).trans
      (closure_genSectorU'_eq_genClosedSectorU' hn hR haR k).symm⟩
private lemma halfEllipseTriv_fiber {n : ℕ} {R : ℝ} (hR : 0 < R) {a : ℂ} (ha : a ≠ 0)
    (haR : ‖a‖ < R ^ (2 * n)) (c : ℂ) :
    let φ := fun z ↦ c + sqrtC a * stdHalfEllipseTriv (R ^ n / Real.sqrt ‖a‖) z
    InjOn φ (closedBall 0 1) ∧ φ '' ball 0 1 = genHalfEllipseU n R a c ∧
      φ '' closedBall 0 1 = closure (genHalfEllipseU n R a c) := by
  have hρ := one_lt_reducedRadius hR ha haR
  refine ⟨fun z₁ hz₁ z₂ hz₂ heq ↦ injOn_stdHalfEllipseTriv_closedBall hρ hz₁ hz₂
    (mul_left_cancel₀ (sqrtC_ne_zero ha) (add_left_cancel heq)), ?_, ?_⟩
  · change ((fun u ↦ c + sqrtC a * u) ∘ stdHalfEllipseTriv _) '' ball 0 1 = _
    rw [image_comp, image_stdHalfEllipseTriv_ball hρ, genHalfEllipseU_def]
  · change ((fun u ↦ c + sqrtC a * u) ∘ stdHalfEllipseTriv _) '' closedBall 0 1 = _
    rw [image_comp, image_stdHalfEllipseTriv_closedBall hρ, closure_genHalfEllipseU_eq ha c]

/-! ### Master fixed-`a`, varying-`c` Mandelbrot-like family theorem -/
private lemma differentiableAt_genMcMullen_prod (n : ℕ) {f_a f_c f_z : ℂ × ℂ → ℂ} {p : ℂ × ℂ}
    (ha : DifferentiableAt ℂ f_a p) (hc : DifferentiableAt ℂ f_c p)
    (hz : DifferentiableAt ℂ f_z p) (hz0 : f_z p ≠ 0) :
    DifferentiableAt ℂ (fun q ↦ genMcMullen n (f_a q) (f_c q) (f_z q)) p := by
  simp only [genMcMullen_def, div_eq_mul_inv]
  exact ((hz.pow n).add (ha.mul ((hz.pow n).inv (pow_ne_zero n hz0)))).add hc
theorem isOpen_cplaneParamDomain (n : ℕ) (R : ℝ) {a : ℂ} (ha : a ≠ 0) (k : ℕ) :
    IsOpen {c : ℂ | closure (genSectorU' n R a k) ⊆ genHalfEllipseU n R a c} := by
  rw [isOpen_iff_mem_nhds]; intro c₀ hc₀
  have hprod : ({c₀} : Set ℂ) ×ˢ closure (genSectorU' n R a k) ⊆
      {p : ℂ × ℂ | p.2 - p.1 ∈ genHalfEllipseU n R a 0} := fun ⟨c, z⟩ ⟨hc, hz⟩ ↦ by
    dsimp only at hc hz; rw [mem_singleton_iff.mp hc]; exact mem_genHalfEllipseU_sub_iff.mp (hc₀ hz)
  obtain ⟨N₁, _, hN₁_open, _, hc₀N₁, hKN₂, hsub⟩ := generalized_tube_lemma isCompact_singleton
    isBounded_polarSector.isCompact_closure
    ((isOpen_genHalfEllipseU ha 0).preimage (continuous_snd.sub continuous_fst)) hprod
  refine Filter.mem_of_superset (hN₁_open.mem_nhds (hc₀N₁ (mem_singleton c₀))) fun c hc z hz ↦
    mem_genHalfEllipseU_sub_iff.mpr (hsub (mk_mem_prod hc (hKN₂ hz)))
/-- **Master Fixed-$a$, Varying-$c$ Mandelbrot-Like Family Theorem** over translated sectors. -/
theorem isMandelbrotLikeFamily_cplane_sector {n : ℕ} (hn : 2 ≤ n) {R : ℝ} (hR : 0 < R)
    {a : ℂ} (ha : a ≠ 0) (haR : ‖a‖ < R ^ (2 * n)) (k : ℕ)
    (hW : ∀ c ∈ (fun u ↦ u - 2 * sqrtC a) '' genClosedSectorU' n R a k,
      closure (genSectorU' n R a k) ⊆ genHalfEllipseU n R a c) :
    Dynamics.IsMandelbrotLikeFamily (fun c z ↦ genMcMullen n a c z) (fun _ ↦ genSectorU' n R a k)
      (fun c ↦ genHalfEllipseU n R a c)
      {c : ℂ | closure (genSectorU' n R a k) ⊆ genHalfEllipseU n R a c}
      ((fun u ↦ u - 2 * sqrtC a) '' genClosedSectorU' n R a k) (fun _ ↦ critPt n a (2 * k))
      (fun t ↦ polarRectBoundary (‖a‖ ^ ((1 : ℝ) / n) / R) R
        (sectorAngleLo n a k) (sectorAngleHi n a k) t - 2 * sqrtC a) := by
  have hn1 : 1 ≤ n := Nat.one_le_of_lt hn; have hn0 : n ≠ 0 := by omega
  let r₁ := ‖a‖ ^ ((1 : ℝ) / n) / R; let s := -(2 * sqrtC a)
  let θ₁ := sectorAngleLo n a k; let θ₂ := sectorAngleHi n a k
  have hr₁ := innerRadius_pos hR ha n; have hr := innerRadius_lt_outerRadius hn0 hR haR
  have hθ₁ := sectorAngleLo_lt_sectorAngleHi hn0 a k
  have hθ₂ := sectorAngleHi_sub_sectorAngleLo_lt_two_pi hn0 a k
  have hΛ_open := isOpen_cplaneParamDomain n R ha k
  have hW_eq : (fun u ↦ u - 2 * sqrtC a) '' genClosedSectorU' n R a k =
      (fun z ↦ z + s) '' closedPolarSector r₁ R θ₁ θ₂ := by
    simp only [s, sub_eq_add_neg, genClosedSectorU'_def, r₁, θ₁, θ₂]
  have hγ_eq : (fun t ↦ polarRectBoundary r₁ R θ₁ θ₂ t - 2 * sqrtC a) =
      (fun t ↦ polarRectBoundary r₁ R θ₁ θ₂ t + s) := by funext t; simp only [s, sub_eq_add_neg]
  have hint_W := interior_translate_closedPolarSector_eq hr₁ hr hθ₁ hθ₂ s
  have hfr_W : frontier ((fun z ↦ z + s) '' closedPolarSector r₁ R θ₁ θ₂) =
      frontier ((fun z ↦ z + s) '' polarSector r₁ R θ₁ θ₂) := by
    change frontier (Homeomorph.addRight s '' closedPolarSector r₁ R θ₁ θ₂) = _
    rw [← (Homeomorph.addRight s).image_frontier,
      frontier_closedPolarSector_eq_frontier_polarSector hr₁ hr hθ₁ hθ₂,
      frontier_translate_polarSector_eq]; rfl
  refine ⟨⟨hΛ_open, hW_eq ▸ isCompact_translate_closedPolarSector s, hW,
      by rw [hW_eq, hint_W, closure_translate_polarSector_eq hr hθ₁ s],
      by rw [hW_eq, hint_W]; exact isJordanDomain_translate_polarSector hr₁ hr hθ₁ hθ₂ s⟩,
    ⟨hγ_eq ▸ isPiecewiseC1On_polarRectBoundary_add r₁ R θ₁ θ₂ s,
      hγ_eq ▸ polarRectBoundary_add_zero_eq_one r₁ R θ₁ θ₂ s,
      by rw [hγ_eq, hW_eq, hfr_W]; exact image_polarRectBoundary_add_eq_frontier hr₁ hr hθ₁ hθ₂ s,
      fun c hc ↦ by rw [hW_eq, hint_W] at hc; rw [hγ_eq]
                    exact windingNumber_polarRectBoundary_add_eq_one hr₁ hr hθ₁ hθ₂ hc,
      fun c hc ↦ by rw [hW_eq] at hc; rw [hγ_eq]
                    exact windingNumber_polarRectBoundary_add_eq_zero hr.le hθ₁.le hc⟩,
    ⟨fun c hc ↦ isPolynomialLikeDegTwo_genSectorU' hn1 hR ha haR c k hc,
      fun c _ ↦ ⟨critPt_even_mem_genSectorU' hn0 hR ha haR k,
        deriv_genMcMullen_critPt hn0 ha c (2 * k)⟩, differentiableOn_const _⟩,
    ⟨hΛ_open.prod (isOpen_polarSector hr₁ hθ₂), ?_, fun _ hp ↦ (differentiableAt_genMcMullen_prod n
      (differentiableAt_const a) differentiableAt_fst differentiableAt_snd
      (ne_zero_of_mem_genSectorU' hp.2)).differentiableWithinAt⟩,
    ⟨fun _ ↦ polarSectorTriv r₁ R θ₁ θ₂,
      fun c z ↦ c + sqrtC a * stdHalfEllipseTriv (R ^ n / Real.sqrt ‖a‖) z,
      ((continuous_polarSectorTriv r₁ R θ₁ θ₂).comp continuous_snd).continuousOn,
      (continuous_fst.add (continuous_const.mul
        ((continuous_stdHalfEllipseTriv _).comp continuous_snd))).continuousOn,
      fun _ _ ↦ sectorTriv_fiber hn0 hR ha haR k, fun c _ ↦ halfEllipseTriv_fiber hR ha haR c⟩,
    ⟨?_, ?_⟩⟩
  · suffices {p : ℂ × ℂ | p.1 ∈ {c | closure (genSectorU' n R a k) ⊆ genHalfEllipseU n R a c} ∧
        p.2 ∈ genHalfEllipseU n R a p.1} = _ from this.symm ▸ IsOpen.inter
      (hΛ_open.preimage continuous_fst)
      ((isOpen_genHalfEllipseU (n := n) (R := R) ha 0).preimage (continuous_snd.sub continuous_fst))
    ext ⟨c, z⟩; exact and_congr_right fun _ ↦ mem_genHalfEllipseU_sub_iff
  · intro c hc
    have hc_W : c ∈ (fun u ↦ u - 2 * sqrtC a) '' genClosedSectorU' n R a k :=
      (hW_eq ▸ (isCompact_translate_closedPolarSector s).isClosed).closure_eq ▸ hc.1
    rw [hW_eq, hfr_W, frontier_translate_polarSector_eq] at hc; obtain ⟨v, hv_fr, rfl⟩ := hc
    have hval : genMcMullen n a (v + s) (critPt n a (2 * k)) = v := by
      rw [genMcMullen_critPt_even hn0, critValPlus_def]; simp [s]
    dsimp only; rw [hval]; exact ⟨hW (v + s) hc_W hv_fr.1,
      fun hv_in ↦ hv_fr.2 ((isOpen_polarSector hr₁ hθ₂).interior_eq.symm ▸ hv_in)⟩
  · have hloop : (fun t ↦ genMcMullen n a (polarRectBoundary r₁ R θ₁ θ₂ t - 2 * sqrtC a)
        (critPt n a (2 * k)) - critPt n a (2 * k)) =
        (fun t ↦ polarRectBoundary r₁ R θ₁ θ₂ t + -critPt n a (2 * k)) := by
      funext t; rw [genMcMullen_critPt_even hn0, critValPlus_def]; ring
    have htr := TauCeti.Contour.windingNumber_translate (γ := polarRectBoundary r₁ R θ₁ θ₂)
      (a := 0) (b := 1) (z₀ := critPt n a (2 * k)) (-critPt n a (2 * k))
    rw [add_neg_cancel] at htr; rw [hloop, htr]
    exact windingNumber_polarRectBoundary_eq_one hr₁ hr hθ₁ hθ₂
      (critPt_even_mem_genSectorU' hn0 hR ha haR k)

/-! ### Varying-`a`, fixed-`c` tube openness, holomorphicity, and tubular trivializations -/
private lemma mem_genSectorU'_zero_slitPlane_iff {n : ℕ} (hn : 1 ≤ n) {R : ℝ} (hR : 0 < R)
    {a : ℂ} (ha : a ∈ Complex.slitPlane) {z : ℂ} : z ∈ genSectorU' n R a 0 ↔
      z ∈ Complex.slitPlane ∧ ‖a‖ ^ ((1 : ℝ) / n) / R < ‖z‖ ∧ ‖z‖ < R ∧
        sectorAngleLo n a 0 < z.arg ∧ z.arg < sectorAngleHi n a 0 := by
  have ha0 := Complex.slitPlane_ne_zero ha; have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  have harg_lt := lt_of_le_of_ne (Complex.arg_le_pi a) (Complex.mem_slitPlane_iff_arg.mp ha).1
  have hlo : -Real.pi < sectorAngleLo n a 0 := by
    rw [sectorAngleLo_zero_right, lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * n)]
    nlinarith [Complex.neg_pi_lt_arg a, Real.pi_pos]
  have hhi : sectorAngleHi n a 0 < Real.pi := by
    rw [sectorAngleHi_zero_right, div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * n)]
    nlinarith [Real.pi_pos]
  have hr₁_pos := innerRadius_pos hR ha0 n
  rw [genSectorU'_def, mem_polarSector_iff_norm_arg hr₁_pos.le hlo.le hhi.le]
  exact ⟨fun ⟨h1, h2, h3, h4⟩ ↦ ⟨Complex.mem_slitPlane_iff_arg.mpr
    ⟨(h4.trans hhi).ne, norm_ne_zero_iff.mp (hr₁_pos.trans h1).ne'⟩, h1, h2, h3, h4⟩, And.right⟩
private lemma continuousAt_sectorParams_fst {n : ℕ} (hn : 1 ≤ n) (R : ℝ) {p : ℂ × ℂ}
    (hp : p.1 ∈ Complex.slitPlane) :
    ContinuousAt (fun q : ℂ × ℂ ↦ ‖q.1‖ ^ ((1 : ℝ) / n) / R) p ∧
      ContinuousAt (fun q : ℂ × ℂ ↦ sectorAngleLo n q.1 0) p ∧
      ContinuousAt (fun q : ℂ × ℂ ↦ sectorAngleHi n q.1 0) p := by
  have hc_arg : ContinuousAt (fun q : ℂ × ℂ ↦ q.1.arg) p :=
    ContinuousAt.comp (f := Prod.fst) (g := Complex.arg)
      (Complex.continuousAt_arg hp) continuous_fst.continuousAt
  refine ⟨((continuous_norm.comp continuous_fst).rpow continuous_const
      (fun _ ↦ Or.inr (by positivity)) |>.div_const R).continuousAt, ?_, ?_⟩
  · simp only [sectorAngleLo_zero_right]; exact (hc_arg.sub continuousAt_const).div_const (2 * n)
  · simp only [sectorAngleHi_zero_right]; exact (hc_arg.add continuousAt_const).div_const (2 * n)
theorem isOpen_domainTube_aplane {n : ℕ} (hn : 1 ≤ n) {R : ℝ} (hR : 0 < R) {Λ : Set ℂ}
    (hΛ : IsOpen Λ) (hΛ_sub : Λ ⊆ {a : ℂ | a ∈ Complex.slitPlane ∧ ‖a‖ < R ^ (2 * n)}) :
    IsOpen {p : ℂ × ℂ | p.1 ∈ Λ ∧ p.2 ∈ genSectorU' n R p.1 0} := by
  rw [isOpen_iff_mem_nhds]; rintro ⟨a, z⟩ ⟨haΛ, hz⟩; have ha_slit := (hΛ_sub haΛ).1
  obtain ⟨hz_slit, h1, h2, h3, h4⟩ := (mem_genSectorU'_zero_slitPlane_iff hn hR ha_slit).mp hz
  obtain ⟨hc_r₁, hc_lo, hc_hi⟩ := continuousAt_sectorParams_fst hn R (p := (a, z)) ha_slit
  have hc_arg2 : ContinuousAt (fun p : ℂ × ℂ ↦ p.2.arg) (a, z) :=
    ContinuousAt.comp (f := Prod.snd) (g := Complex.arg)
      (Complex.continuousAt_arg hz_slit) continuous_snd.continuousAt
  refine Filter.mem_of_superset (Filter.inter_mem
    ((hΛ.prod Complex.isOpen_slitPlane).mem_nhds ⟨haΛ, hz_slit⟩)
    (Filter.inter_mem (hc_r₁.eventually_lt (continuous_norm.comp continuous_snd).continuousAt h1)
      (Filter.inter_mem ((continuous_norm.comp continuous_snd).continuousAt.eventually_lt
        continuousAt_const h2)
        (Filter.inter_mem (hc_lo.eventually_lt hc_arg2 h3) (hc_arg2.eventually_lt hc_hi h4)))))
    fun ⟨a', z'⟩ ⟨⟨ha'Λ, hz'_slit⟩, h1', h2', h3', h4'⟩ ↦
      ⟨ha'Λ, (mem_genSectorU'_zero_slitPlane_iff hn hR (hΛ_sub ha'Λ).1).mpr
        ⟨hz'_slit, h1', h2', h3', h4'⟩⟩
theorem isOpen_codomainTube_aplane (n : ℕ) {R : ℝ} (hR : 0 < R) (c : ℂ) {Λ : Set ℂ}
    (hΛ : IsOpen Λ) (hΛ_sub : Λ ⊆ {a : ℂ | a ∈ Complex.slitPlane ∧ ‖a‖ < R ^ (2 * n)}) :
    IsOpen {p : ℂ × ℂ | p.1 ∈ Λ ∧ p.2 ∈ genHalfEllipseU n R p.1 c} := by
  rw [isOpen_iff_mem_nhds]; rintro ⟨a, w⟩ ⟨haΛ, hw⟩
  have ha_slit := (hΛ_sub haΛ).1; have ha0 := Complex.slitPlane_ne_zero ha_slit
  obtain ⟨hfoc, hre⟩ := (mem_genHalfEllipseU_iff hR ha0).mp hw
  rw [mem_genEllipseInterior_iff] at hfoc
  have hc_sqrt : ContinuousAt (fun p : ℂ × ℂ ↦ sqrtC p.1) (a, w) :=
    ContinuousAt.comp (f := Prod.fst) (g := sqrtC)
      (differentiableAt_sqrtC ha_slit).continuousAt continuous_fst.continuousAt
  have hc_lhs : ContinuousAt
      (fun p : ℂ × ℂ ↦ ‖p.2 - critValMinus p.1 c‖ + ‖p.2 - critValPlus p.1 c‖) (a, w) := by
    simp only [critValMinus_def, critValPlus_def]; fun_prop
  have hc_rhs : ContinuousAt (fun p : ℂ × ℂ ↦ 2 * (R ^ n + ‖p.1‖ / R ^ n)) (a, w) := by fun_prop
  have hc_re : ContinuousAt (fun p : ℂ × ℂ ↦ ((p.2 - c) / sqrtC p.1).re) (a, w) :=
    Complex.continuous_re.continuousAt.comp
      ((continuous_snd.continuousAt.sub continuousAt_const).div hc_sqrt (sqrtC_ne_zero ha0))
  refine Filter.mem_of_superset (Filter.inter_mem ((hΛ.preimage continuous_fst).mem_nhds haΛ)
    (Filter.inter_mem (hc_lhs.eventually_lt hc_rhs hfoc)
      (continuousAt_const.eventually_lt hc_re hre))) fun ⟨a', w'⟩ ⟨ha'Λ, hfoc', hre'⟩ ↦
    ⟨ha'Λ, (mem_genHalfEllipseU_iff hR (Complex.slitPlane_ne_zero (hΛ_sub ha'Λ).1)).mpr
      ⟨hfoc', hre'⟩⟩
theorem differentiableOn_uncurry_genMcMullen_aplane (n : ℕ) (R : ℝ) (c : ℂ) (Λ : Set ℂ) :
    DifferentiableOn ℂ (Function.uncurry fun a z ↦ genMcMullen n a c z)
      {p : ℂ × ℂ | p.1 ∈ Λ ∧ p.2 ∈ genSectorU' n R p.1 0} := fun _ hp ↦
  (differentiableAt_genMcMullen_prod n differentiableAt_fst (differentiableAt_const c)
    differentiableAt_snd (ne_zero_of_mem_genSectorU' hp.2)).differentiableWithinAt
theorem differentiableOn_critPt_aplane (n : ℕ) {Λ : Set ℂ} (hΛ_slit : Λ ⊆ Complex.slitPlane) :
    DifferentiableOn ℂ (fun a ↦ critPt n a 0) Λ := fun _ ha ↦
  (differentiableAt_critPt n 0 (hΛ_slit ha)).differentiableWithinAt
private lemma continuousAt_aplaneSectorTriv {n : ℕ} (hn : 1 ≤ n) (R : ℝ) {p : ℂ × ℂ}
    (hp : p.1 ∈ Complex.slitPlane) :
    ContinuousAt (fun q : ℂ × ℂ ↦ polarSectorTriv (‖q.1‖ ^ ((1 : ℝ) / n) / R) R
      (sectorAngleLo n q.1 0) (sectorAngleHi n q.1 0) q.2) p := by
  obtain ⟨hc_r₁, hc_lo, hc_hi⟩ := continuousAt_sectorParams_fst hn R hp
  exact continuous_polarSectorTriv_uncurry.continuousAt.comp (hc_r₁.prodMk
    (continuousAt_const.prodMk (hc_lo.prodMk (hc_hi.prodMk continuous_snd.continuousAt))))
/-- Continuous tubular trivializations of $(\mathrm{genSectorU'}, \mathrm{genHalfEllipseU})$. -/
theorem exists_tubularTrivialization_aplane {n : ℕ} (hn : 1 ≤ n) {R : ℝ} (hR : 0 < R) (c : ℂ)
    {Λ : Set ℂ} (hΛ_sub : Λ ⊆ {a : ℂ | a ∈ Complex.slitPlane ∧ ‖a‖ < R ^ (2 * n)}) :
    ∃ Φ' Φ : ℂ → ℂ → ℂ, ContinuousOn (uncurry Φ') (Λ ×ˢ closedBall 0 1) ∧
      ContinuousOn (uncurry Φ) (Λ ×ˢ closedBall 0 1) ∧
      (∀ a ∈ Λ, InjOn (Φ' a) (closedBall 0 1) ∧ Φ' a '' ball 0 1 = genSectorU' n R a 0 ∧
        Φ' a '' closedBall 0 1 = closure (genSectorU' n R a 0)) ∧
      (∀ a ∈ Λ, InjOn (Φ a) (closedBall 0 1) ∧ Φ a '' ball 0 1 = genHalfEllipseU n R a c ∧
        Φ a '' closedBall 0 1 = closure (genHalfEllipseU n R a c)) := by
  have hn0 := Nat.ne_zero_of_lt hn
  refine ⟨fun a z ↦ polarSectorTriv (‖a‖ ^ ((1 : ℝ) / n) / R) R
      (sectorAngleLo n a 0) (sectorAngleHi n a 0) z,
    fun a z ↦ c + sqrtC a * stdHalfEllipseTriv (R ^ n / Real.sqrt ‖a‖) z,
    fun p hp ↦ (continuousAt_aplaneSectorTriv hn R (hΛ_sub hp.1).1).continuousWithinAt, ?_,
    fun a ha ↦ sectorTriv_fiber hn0 hR (Complex.slitPlane_ne_zero (hΛ_sub ha).1) (hΛ_sub ha).2 0,
    fun a ha ↦ halfEllipseTriv_fiber hR (Complex.slitPlane_ne_zero (hΛ_sub ha).1) (hΛ_sub ha).2 c⟩
  rintro ⟨a, z⟩ ⟨haΛ, _⟩; have ha_slit := (hΛ_sub haΛ).1
  have hs0 := (Real.sqrt_pos.mpr (norm_pos_iff.mpr (Complex.slitPlane_ne_zero ha_slit))).ne'
  have hc_sqrt : ContinuousAt (fun p : ℂ × ℂ ↦ sqrtC p.1) (a, z) :=
    ContinuousAt.comp (f := Prod.fst) (g := sqrtC)
      (differentiableAt_sqrtC ha_slit).continuousAt continuous_fst.continuousAt
  have hc_ρ : ContinuousAt (fun p : ℂ × ℂ ↦ R ^ n / Real.sqrt ‖p.1‖) (a, z) :=
    continuousAt_const.div
      ((Real.continuous_sqrt.comp (continuous_norm.comp continuous_fst)).continuousAt) hs0
  exact (continuousAt_const.add (hc_sqrt.mul ((continuousOn_stdHalfEllipseTriv_uncurry.continuousAt
    ((isOpen_ne.preimage continuous_fst).mem_nhds (div_ne_zero (pow_ne_zero n hR.ne') hs0))).comp
    (hc_ρ.prodMk continuous_snd.continuousAt)))).continuousWithinAt
theorem isOpen_aplaneParamDomain {n : ℕ} (hn : 1 ≤ n) {R : ℝ} (hR : 0 < R) (c : ℂ) :
    IsOpen {a : ℂ | a ∈ Complex.slitPlane ∧ ‖a‖ < R ^ (2 * n) ∧
      closure (genSectorU' n R a 0) ⊆ genHalfEllipseU n R a c} := by
  let S₀ : Set ℂ := {a : ℂ | a ∈ Complex.slitPlane ∧ ‖a‖ < R ^ (2 * n)}
  have hS₀_open : IsOpen S₀ := Complex.isOpen_slitPlane.inter (isOpen_Iio.preimage continuous_norm)
  have hcod_open := isOpen_codomainTube_aplane n hR c hS₀_open subset_rfl
  let Φ' : ℂ → ℂ → ℂ := fun a z ↦
    polarSectorTriv (‖a‖ ^ ((1 : ℝ) / n) / R) R (sectorAngleLo n a 0) (sectorAngleHi n a 0) z
  have hO_open : IsOpen {q : ℂ × ℂ | q.1 ∈ S₀ ∧ Φ' q.1 q.2 ∈ genHalfEllipseU n R q.1 c} := by
    rw [isOpen_iff_mem_nhds]; rintro ⟨a, z⟩ hq
    exact (continuous_fst.continuousAt.prodMk
      (continuousAt_aplaneSectorTriv hn R hq.1.1)).preimage_mem_nhds (hcod_open.mem_nhds hq)
  have hΦ'_cl : ∀ a ∈ S₀, Φ' a '' Metric.closedBall 0 1 = closure (genSectorU' n R a 0) :=
    fun a ⟨ha_slit, haR⟩ ↦ (sectorTriv_fiber (Nat.ne_zero_of_lt hn) hR
      (Complex.slitPlane_ne_zero ha_slit) haR 0).2.2
  rw [isOpen_iff_mem_nhds]; rintro a₀ ⟨ha₀_slit, ha₀R, hcl₀⟩
  have hprod : ({a₀} : Set ℂ) ×ˢ Metric.closedBall (0 : ℂ) 1 ⊆
      {q : ℂ × ℂ | q.1 ∈ S₀ ∧ Φ' q.1 q.2 ∈ genHalfEllipseU n R q.1 c} := fun ⟨a, z⟩ ⟨ha, hz⟩ ↦ by
    dsimp only at ha hz; rw [mem_singleton_iff.mp ha]
    exact ⟨⟨ha₀_slit, ha₀R⟩, hcl₀ ((hΦ'_cl a₀ ⟨ha₀_slit, ha₀R⟩) ▸ mem_image_of_mem _ hz)⟩
  obtain ⟨N₁, _, hN₁_open, _, ha₀N₁, hball_sub, hN_sub⟩ :=
    generalized_tube_lemma isCompact_singleton (isCompact_closedBall (0 : ℂ) 1) hO_open hprod
  refine Filter.mem_of_superset (Filter.inter_mem (hS₀_open.mem_nhds ⟨ha₀_slit, ha₀R⟩)
    (hN₁_open.mem_nhds (ha₀N₁ (mem_singleton a₀)))) fun a ⟨haS, haN₁⟩ ↦ ⟨haS.1, haS.2, ?_⟩
  rw [← hΦ'_cl a haS]; rintro _ ⟨z, hz, rfl⟩; exact (hN_sub (mk_mem_prod haN₁ (hball_sub hz))).2
/-- **Master Varying-$a$, Fixed-$c$ Mandelbrot-Like Family Reduction** over closed polar sectors. -/
theorem isMandelbrotLikeFamily_aplane_sector {n : ℕ} (hn : 1 ≤ n) {R : ℝ} (hR : 0 < R) (c : ℂ)
    {r₁ r₂ θ₁ θ₂ : ℝ} (hr₁ : 0 < r₁) (hr : r₁ < r₂) (hr₂ : r₂ < R ^ (2 * n))
    (hθ₁_gt : -Real.pi < θ₁) (hθ : θ₁ < θ₂) (hθ₂_lt : θ₂ < Real.pi)
    (hW : ∀ a ∈ closedPolarSector r₁ r₂ θ₁ θ₂,
      closure (genSectorU' n R a 0) ⊆ genHalfEllipseU n R a c)
    (hfr : ∀ a ∈ frontier (closedPolarSector r₁ r₂ θ₁ θ₂), critValPlus a c ∉ genSectorU' n R a 0)
    (hwind : TauCeti.Contour.windingNumber (fun t ↦ critValPlus (polarRectBoundary r₁ r₂ θ₁ θ₂ t) c
      - critPt n (polarRectBoundary r₁ r₂ θ₁ θ₂ t) 0) 0 1 0 = 1) :
    Dynamics.IsMandelbrotLikeFamily (fun a z ↦ genMcMullen n a c z) (fun a ↦ genSectorU' n R a 0)
      (fun a ↦ genHalfEllipseU n R a c)
      {a : ℂ | a ∈ Complex.slitPlane ∧ ‖a‖ < R ^ (2 * n) ∧
        closure (genSectorU' n R a 0) ⊆ genHalfEllipseU n R a c}
      (closedPolarSector r₁ r₂ θ₁ θ₂) (fun a ↦ critPt n a 0) (polarRectBoundary r₁ r₂ θ₁ θ₂) := by
  have hn0 := Nat.ne_zero_of_lt hn; have hθ_2pi : θ₂ - θ₁ < 2 * Real.pi := by linarith
  let Λ := {a : ℂ | a ∈ slitPlane ∧ ‖a‖ < R ^ (2 * n) ∧
    closure (genSectorU' n R a 0) ⊆ genHalfEllipseU n R a c}
  have hΛ_open := isOpen_aplaneParamDomain hn hR c
  have hΛ_sub : Λ ⊆ {a | a ∈ slitPlane ∧ ‖a‖ < R ^ (2 * n)} := fun _ ha ↦ ⟨ha.1, ha.2.1⟩
  have hW_sub : closedPolarSector r₁ r₂ θ₁ θ₂ ⊆ Λ := fun a ha ↦ by
    obtain ⟨hn_lo, hn_hi, _, ha_hi⟩ :=
      (mem_closedPolarSector_iff_norm_arg hr₁ hθ₁_gt hθ₂_lt.le).mp ha
    exact ⟨Complex.mem_slitPlane_iff_arg.mpr ⟨(ha_hi.trans_lt hθ₂_lt).ne,
      norm_ne_zero_iff.mp (hr₁.trans_le hn_lo).ne'⟩, hn_hi.trans_lt hr₂, hW a ha⟩
  have hint := interior_closedPolarSector_eq_polarSector hr₁ hr hθ hθ_2pi
  have hfr_eq := frontier_closedPolarSector_eq_frontier_polarSector hr₁ hr hθ hθ_2pi
  have hcrit0 : ∀ a : ℂ, genMcMullen n a c (critPt n a 0) = critValPlus a c :=
    fun a ↦ genMcMullen_critPt_even hn0 a c 0
  refine ⟨⟨hΛ_open, isCompact_closedPolarSector, hW_sub,
      by rw [hint, closure_polarSector_eq_closedPolarSector hr hθ],
      hint ▸ isJordanDomain_polarSector hr₁ hr hθ hθ_2pi⟩,
    ⟨isPiecewiseC1On_polarRectBoundary r₁ r₂ θ₁ θ₂, polarRectBoundary_zero_eq_one r₁ r₂ θ₁ θ₂,
      hfr_eq ▸ image_polarRectBoundary_eq_frontier_polarSector hr₁ hr hθ hθ_2pi,
      fun a ha ↦ windingNumber_polarRectBoundary_eq_one hr₁ hr hθ hθ_2pi (hint ▸ ha),
      fun a ha ↦ windingNumber_polarRectBoundary_eq_zero hr.le hθ.le ha⟩,
    ⟨fun a ha ↦ isPolynomialLikeDegTwo_genSectorU' hn hR
        (Complex.slitPlane_ne_zero ha.1) ha.2.1 c 0 ha.2.2,
      fun a ha ↦ ⟨critPt_even_mem_genSectorU' hn0 hR (Complex.slitPlane_ne_zero ha.1) ha.2.1 0,
        deriv_genMcMullen_critPt hn0 (Complex.slitPlane_ne_zero ha.1) c 0⟩,
      differentiableOn_critPt_aplane n fun _ ha ↦ ha.1⟩,
    ⟨isOpen_domainTube_aplane hn hR hΛ_open hΛ_sub,
      isOpen_codomainTube_aplane n hR c hΛ_open hΛ_sub,
      differentiableOn_uncurry_genMcMullen_aplane n R c Λ⟩,
    exists_tubularTrivialization_aplane hn hR c hΛ_sub,
    ⟨fun a ha ↦ ?_, by simpa only [hcrit0] using hwind⟩⟩
  obtain ⟨ha_slit, haR, _⟩ := hW_sub (isClosed_closedPolarSector.closure_eq ▸ ha.1)
  dsimp only; rw [hcrit0]
  exact ⟨critValPlus_mem_genHalfEllipseU hR (Complex.slitPlane_ne_zero ha_slit) haR c, hfr a ha⟩

/-! ### Explicit hypotheses for Douady–Hubbard Theorems 2.2 and 2.3 -/

/-- Statement of the Douady–Hubbard Straightening Theorem for degree-$2$ polynomial-like maps
(Theorem 2.2 of `arXiv:2206.10102v3`; Douady–Hubbard 1985): every degree-$2$ polynomial-like map
is topologically conjugate on its filled Julia set to a quadratic polynomial on its filled Julia
set. -/
abbrev DouadyHubbardStraighteningDegTwo : Prop :=
  ∀ {f : ℂ → ℂ} {U' U : Set ℂ},
    Dynamics.IsPolynomialLikeDegTwo f U' U →
      ∃ c₀ : ℂ, ∃ φ : Dynamics.filledJuliaSetOn f U' ≃ₜ
          (Complex.quadraticPoly c₀).filledJuliaSet,
        ∀ z : Dynamics.filledJuliaSetOn f U',
          (φ ⟨f z.1, Dynamics.mapsTo_filledJuliaSetOn f U' z.2⟩ : ℂ) =
            Complex.quadraticMap c₀ (φ z : ℂ)

/-- Statement of the Douady–Hubbard Mandelbrot-like Family Homeomorphism Theorem (Theorem 2.3 of
`arXiv:2206.10102v3`; Douady–Hubbard 1985): for any Mandelbrot-like analytic family of degree-$2$
polynomial-like maps, the parameter locus in $W$ whose critical orbit remains in $U'_\lambda$ is
homeomorphic to `Complex.mandelbrotSet`. -/
abbrev DouadyHubbardMandelbrotLikeHomeomorph : Prop :=
  ∀ {f : ℂ → ℂ → ℂ} {U' U : ℂ → Set ℂ} {Λ W : Set ℂ} {crit : ℂ → ℂ} {γ : ℝ → ℂ},
    Dynamics.IsMandelbrotLikeFamily f U' U Λ W crit γ →
      Nonempty ({x ∈ W | ∀ m : ℕ, (f x)^[m] (crit x) ∈ U' x} ≃ₜ Complex.mandelbrotSet)

/-- Critical-value orbit form of `DouadyHubbardMandelbrotLikeHomeomorph`. -/
theorem DouadyHubbardMandelbrotLikeHomeomorph.nonempty_homeomorph_critVal
    (hDH : DouadyHubbardMandelbrotLikeHomeomorph)
    {f : ℂ → ℂ → ℂ} {U' U : ℂ → Set ℂ} {Λ W : Set ℂ} {crit : ℂ → ℂ} {γ : ℝ → ℂ}
    (hfam : Dynamics.IsMandelbrotLikeFamily f U' U Λ W crit γ)
    (hcrit : ∀ x ∈ W, crit x ∈ U' x) :
    Nonempty ({x ∈ W | ∀ m : ℕ, (f x)^[m] (f x (crit x)) ∈ U' x} ≃ₜ Complex.mandelbrotSet) := by
  obtain ⟨e⟩ := hDH hfam
  refine ⟨(Homeomorph.setCongr ?_).trans e⟩
  ext x
  simp only [Set.mem_sep_iff]
  refine and_congr_right fun hx ↦ ⟨fun h m ↦ ?_, fun h m ↦ ?_⟩
  · cases m with
    | zero => simpa using hcrit x hx
    | succ m => simpa only [Function.iterate_succ_apply] using h m
  · simpa only [Function.iterate_succ_apply] using h (m + 1)

end Papers.arxiv_2206_10102
end
