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

public import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap
public import Papers.arxiv_2210_09567.Domains
public import TauCeti.Analysis.Calculus.ContDiff.PiecewiseC1On.AbsolutelyContinuous
public import TauCeti.Analysis.Contour.Winding.AbsolutelyContinuous.LocallyConstant

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.Analysis.Contour.ModelSector.Closed
import TauCeti.Analysis.Contour.StarConvex
import TauCeti.Analysis.Contour.Winding.AbsolutelyContinuous.TangentJump

/-!
# Double-Sector Quadratic Characterization, Lifted Contours, and Winding Numbers

Quadratic pullback geometry ($z \mapsto z^2$), right half-plane square root, scaled 3-piece model
sector contours and their square-root lifts into the two lobes of `doubleSectorSet α R`, and the
winding-number computation supporting `Papers.«arxiv-2210.09567».DoubleSectorPositive`.

## Main declarations

* `Papers.«arxiv-2210.09567».quadSector`, `Papers.«arxiv-2210.09567».quadSectorInt`,
  `Papers.«arxiv-2210.09567».lobeInt`, `Papers.«arxiv-2210.09567».innerScaledSector`.
* `Papers.«arxiv-2210.09567».csqrtRight`, `Papers.«arxiv-2210.09567».scaledSectorCurve`,
  `Papers.«arxiv-2210.09567».liftedSectorCurve`.
* `Papers.«arxiv-2210.09567».isPiecewiseC1On_liftedSectorCurve`,
  `Papers.«arxiv-2210.09567».windingNumber_liftedSectorCurve_eq_one`.
* Shared polar/angle helpers: `dsAlphaBounds`, `dsPolarRe`, `dsPolarIm`, `dsPolarNorm`.

## Source correspondence

In `main.tex` (`arXiv:2210.09567v1`), proved under standard Lean
axioms:
* Section 4, lines 330--347: quadratic pullback geometry and lifted sector contours for Theorem 2
  (`\label{AngleDom}`, case $\alpha \le 1 - \alpha$).
-/

public section

namespace Papers.arxiv_2210_09567

open Complex Filter MeasureTheory Metric Polynomial Set Topology
open scoped Interval Pointwise Real

/-! ### 1. Quadratic Sector Characterization and Right Half-Plane Square Root -/

/-- Closed quadratic image sector $\{w \in \mathbb{C} \mid \|w\| \le R^2,\;
\cos(\alpha\pi)|w.\mathrm{im}| \le \sin(\alpha\pi) w.\mathrm{re}\}$ of `doubleSectorSet α R`. -/
def quadSector (α R : ℝ) : Set ℂ :=
  {w : ℂ | ‖w‖ ≤ R ^ 2 ∧ Real.cos (α * Real.pi) * |w.im| ≤ Real.sin (α * Real.pi) * w.re}

/-- Membership characterization for `quadSector`. -/
lemma mem_quadSector_iff {α R : ℝ} {w : ℂ} :
    w ∈ quadSector α R ↔
      ‖w‖ ≤ R ^ 2 ∧ Real.cos (α * Real.pi) * |w.im| ≤ Real.sin (α * Real.pi) * w.re := by rfl

/-- Open quadratic image sector $\{w \in \mathbb{C} \mid \|w\| < R^2,\;
\cos(\alpha\pi)|w.\mathrm{im}| < \sin(\alpha\pi) w.\mathrm{re}\}$. -/
def quadSectorInt (α R : ℝ) : Set ℂ :=
  {w : ℂ | ‖w‖ < R ^ 2 ∧ Real.cos (α * Real.pi) * |w.im| < Real.sin (α * Real.pi) * w.re}

/-- Membership characterization for `quadSectorInt`. -/
lemma mem_quadSectorInt_iff {α R : ℝ} {w : ℂ} :
    w ∈ quadSectorInt α R ↔
      ‖w‖ < R ^ 2 ∧ Real.cos (α * Real.pi) * |w.im| < Real.sin (α * Real.pi) * w.re := by rfl

/-- Open right (`b = true`) or left (`b = false`) lobe of `interior (doubleSectorSet α R)`. -/
def lobeInt (α R : ℝ) (b : Bool) : Set ℂ :=
  {z : ℂ | ‖z‖ < R ∧ 0 < ((if b then (1 : ℂ) else -1) * z).re ∧
    |z.im| < |z.re| * Real.tan (α * Real.pi / 2)}

/-- Membership characterization for `lobeInt`. -/
lemma mem_lobeInt_iff {α R : ℝ} {b : Bool} {z : ℂ} :
    z ∈ lobeInt α R b ↔
      ‖z‖ < R ∧ 0 < ((if b then (1 : ℂ) else -1) * z).re ∧
        |z.im| < |z.re| * Real.tan (α * Real.pi / 2) := by rfl

/-- Elementary trigonometric bounds for $0 < \alpha \le 1 - \alpha$. -/
lemma dsAlphaBounds {α : ℝ} (hα₀ : 0 < α) (hα_le : α ≤ 1 - α) :
    α ≤ 1 / 2 ∧ α < 1 ∧ 0 < Real.sin (α * Real.pi) ∧ 0 ≤ Real.cos (α * Real.pi) ∧
      0 < Real.sin (α * Real.pi / 2) ∧ 0 < Real.cos (α * Real.pi / 2) :=
  ⟨by linarith, by linarith,
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos]),
    Real.cos_nonneg_of_mem_Icc ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩,
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos]),
    Real.cos_pos_of_mem_Ioo ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩⟩

/-- Real part of a polar complex number $s e^{i\theta}$. -/
lemma dsPolarRe (s θ : ℝ) : ((s : ℂ) * Complex.exp ((θ : ℂ) * I)).re = s * Real.cos θ := by
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_re, zero_mul,
    sub_zero]

/-- Imaginary part of a polar complex number $s e^{i\theta}$. -/
lemma dsPolarIm (s θ : ℝ) : ((s : ℂ) * Complex.exp ((θ : ℂ) * I)).im = s * Real.sin θ := by
  rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_im, zero_mul,
    add_zero]

/-- Norm of a polar complex number $s e^{i\theta}$ for $s \ge 0$. -/
lemma dsPolarNorm {s : ℝ} (hs : 0 ≤ s) (θ : ℝ) :
    ‖(s : ℂ) * Complex.exp ((θ : ℂ) * I)‖ = s := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs, Complex.norm_exp_ofReal_mul_I, mul_one]

private lemma quad_sector_cone_identity (α : ℝ) (z : ℂ) :
    Real.cos (α * Real.pi) * |(z ^ 2).im| - Real.sin (α * Real.pi) * (z ^ 2).re =
      2 * (Real.cos (α * Real.pi / 2) * |z.im| - Real.sin (α * Real.pi / 2) * |z.re|) *
        (Real.cos (α * Real.pi / 2) * |z.re| + Real.sin (α * Real.pi / 2) * |z.im|) := by
  have hcos : Real.cos (α * Real.pi) =
      Real.cos (α * Real.pi / 2) ^ 2 - Real.sin (α * Real.pi / 2) ^ 2 := by
    conv_lhs => rw [show α * Real.pi = 2 * (α * Real.pi / 2) by ring, Real.cos_two_mul']
  have hsin : Real.sin (α * Real.pi) =
      2 * Real.sin (α * Real.pi / 2) * Real.cos (α * Real.pi / 2) := by
    conv_lhs => rw [show α * Real.pi = 2 * (α * Real.pi / 2) by ring, Real.sin_two_mul]
  have him : |(z ^ 2).im| = 2 * |z.re| * |z.im| := by
    rw [sq, Complex.mul_im, show z.re * z.im + z.im * z.re = 2 * (z.re * z.im) by ring,
      abs_mul, abs_mul, abs_of_pos (by norm_num)]; ring
  have hre : (z ^ 2).re = |z.re| ^ 2 - |z.im| ^ 2 := by
    rw [sq, Complex.mul_re, sq_abs, sq_abs]; ring
  rw [hcos, hsin, him, hre]; ring

private lemma quad_cone_factor_pos {α : ℝ} (hS : 0 < Real.sin (α * Real.pi / 2))
    (hC : 0 < Real.cos (α * Real.pi / 2)) {z : ℂ} (hz : z ≠ 0) :
    0 < Real.cos (α * Real.pi / 2) * |z.re| + Real.sin (α * Real.pi / 2) * |z.im| := by
  have : 0 < |z.re| ∨ 0 < |z.im| := by
    by_contra! hc; exact hz (Complex.ext (abs_nonpos_iff.mp hc.1) (abs_nonpos_iff.mp hc.2))
  rcases this with hr | hi <;> positivity

/-- Quadratic characterization of membership in `doubleSectorSet α R`. -/
lemma sq_mem_quadSector_iff {α R : ℝ} (hα₀ : 0 < α) (hα_le : α ≤ 1 - α) (hR : 0 ≤ R)
    (z : ℂ) : z ∈ doubleSectorSet α R ↔ z ^ 2 ∈ quadSector α R := by
  obtain ⟨_, hα₁, _, _, hS, hC⟩ := dsAlphaBounds hα₀ hα_le
  rw [mem_doubleSectorSet_iff_abs_im_le hα₀ hα₁ R z]
  simp only [quadSector, Set.mem_ofPred_eq, Complex.norm_pow]
  refine and_congr ⟨fun h ↦ pow_le_pow_left₀ (norm_nonneg z) h 2,
    fun h ↦ by nlinarith [norm_nonneg z]⟩ ?_
  rw [Real.tan_eq_sin_div_cos, ← mul_div_assoc, le_div_iff₀' hC, mul_comm |z.re|]
  have hid := quad_sector_cone_identity α z
  by_cases hz : z = 0
  · subst hz; simp
  · have hpos := quad_cone_factor_pos hS hC hz
    let d := 2 * (Real.cos (α * Real.pi / 2) * |z.im| - Real.sin (α * Real.pi / 2) * |z.re|)
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have hd : d ≤ 0 := by dsimp [d]; linarith
      linarith [mul_nonpos_of_nonpos_of_nonneg hd hpos.le]
    · have hd0 := nonpos_of_mul_nonpos_left (show d * _ ≤ 0 by dsimp [d]; linarith) hpos
      dsimp [d] at hd0; linarith

/-- Quadratic characterization of membership in `interior (doubleSectorSet α R)`. -/
lemma sq_mem_quadSectorInt_iff {α R : ℝ} (hα₀ : 0 < α) (hα_le : α ≤ 1 - α) (hR : 0 < R)
    (z : ℂ) : z ∈ interior (doubleSectorSet α R) ↔ z ^ 2 ∈ quadSectorInt α R := by
  obtain ⟨_, hα₁, _, _, hS, hC⟩ := dsAlphaBounds hα₀ hα_le
  rw [interior_doubleSectorSet_eq hα₀ hα₁ hR]
  simp only [quadSectorInt, Set.mem_ofPred_eq, Complex.norm_pow]
  refine and_congr ⟨fun h ↦ pow_lt_pow_left₀ h (norm_nonneg z) (by norm_num),
    fun h ↦ by nlinarith [norm_nonneg z]⟩ ?_
  rw [Real.tan_eq_sin_div_cos, ← mul_div_assoc, lt_div_iff₀' hC, mul_comm |z.re|]
  have hid := quad_sector_cone_identity α z
  by_cases hz : z = 0
  · subst hz; simp
  · have hpos := quad_cone_factor_pos hS hC hz
    let d := 2 * (Real.cos (α * Real.pi / 2) * |z.im| - Real.sin (α * Real.pi / 2) * |z.re|)
    refine ⟨fun h ↦ by linarith [mul_neg_of_neg_of_pos (show d < 0 by dsimp [d]; linarith) hpos],
      fun h ↦ ?_⟩
    by_contra! hge
    linarith [mul_nonneg (show 0 ≤ d by dsimp [d]; linarith) hpos.le]

/-- Each open lobe `lobeInt α R b` is open. -/
lemma isOpen_lobeInt (α R : ℝ) (b : Bool) : IsOpen (lobeInt α R b) :=
  (isOpen_lt continuous_norm continuous_const).inter
    ((isOpen_lt continuous_const
      (Complex.continuous_re.comp (continuous_const.mul continuous_id))).inter
      (isOpen_lt (continuous_abs.comp Complex.continuous_im)
        ((continuous_abs.comp Complex.continuous_re).mul continuous_const)))

/-- Each open lobe `lobeInt α R b` is convex. -/
lemma convex_lobeInt (α R : ℝ) (b : Bool) : Convex ℝ (lobeInt α R b) := by
  let sgn : ℂ := if b then 1 else -1
  have heq : lobeInt α R b = Metric.ball 0 R ∩ ({z : ℂ | 0 < (sgn * z).re} ∩
      ({z : ℂ | z.im < (sgn * z).re * Real.tan (α * Real.pi / 2)} ∩
        {z : ℂ | -z.im < (sgn * z).re * Real.tan (α * Real.pi / 2)})) := by
    ext z; simp only [lobeInt, sgn, Set.mem_ofPred_eq, mem_inter_iff, mem_ball_zero_iff]
    refine and_congr_right fun _ ↦ and_congr_right fun hre ↦ ?_
    have habs : |z.re| = ((if b then (1 : ℂ) else -1) * z).re := by
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte, neg_one_mul, Complex.neg_re] at hre ⊢
        exact abs_of_neg (by linarith)
      · simp only [↓reduceIte, one_mul] at hre ⊢; exact abs_of_pos hre
    rw [habs, abs_lt]; exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h2, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, h1⟩⟩
  rw [heq]
  let Lre : ℂ →ₗ[ℝ] ℝ := Complex.reLm.comp (LinearMap.mulLeft ℝ sgn)
  let L1 : ℂ →ₗ[ℝ] ℝ := Complex.imLm - Real.tan (α * Real.pi / 2) • Lre
  let L2 : ℂ →ₗ[ℝ] ℝ := -Complex.imLm - Real.tan (α * Real.pi / 2) • Lre
  refine (convex_ball 0 R).inter (((convex_Ioi 0).linear_preimage Lre).inter ?_)
  convert ((convex_Iio 0).linear_preimage L1).inter ((convex_Iio 0).linear_preimage L2) using 2 <;>
    (ext z; simp [L1, L2, Lre, sub_lt_iff_lt_add, mul_comm])

/-- Each open lobe is contained in `interior (doubleSectorSet α R)`. -/
lemma lobeInt_subset_interior {α R : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (hR : 0 < R)
    (b : Bool) : lobeInt α R b ⊆ interior (doubleSectorSet α R) := by
  rw [interior_doubleSectorSet_eq hα₀ hα₁ hR]; exact fun _ hz ↦ ⟨hz.1, hz.2.2⟩

/-- Principal right half-plane holomorphic square root $w \mapsto \exp(\log w / 2)$. -/
noncomputable def csqrtRight (w : ℂ) : ℂ := Complex.exp (Complex.log w / 2)

/-- `csqrtRight w` never vanishes. -/
lemma csqrtRight_ne_zero (w : ℂ) : csqrtRight w ≠ 0 := Complex.exp_ne_zero _

/-- Squaring `csqrtRight w` recovers `w` for $w \neq 0$. -/
lemma csqrtRight_sq {w : ℂ} (hw : w ≠ 0) : csqrtRight w ^ 2 = w := by
  rw [csqrtRight, ← Complex.exp_nat_mul, show (2 : ℕ) * (Complex.log w / 2) = Complex.log w by ring,
    Complex.exp_log hw]

/-- Norm of `csqrtRight w` equals $\sqrt{\|w\|}$ for $w \neq 0$. -/
lemma norm_csqrtRight {w : ℂ} (hw : w ≠ 0) : ‖csqrtRight w‖ = Real.sqrt ‖w‖ := by
  rw [csqrtRight, Complex.norm_exp]
  have hre : (Complex.log w / 2).re = Real.log ‖w‖ / 2 := by
    rw [div_eq_mul_inv, show (2 : ℂ)⁻¹ = ((2⁻¹ : ℝ) : ℂ) by norm_num, mul_comm,
      Complex.re_ofReal_mul, Complex.log_re]; ring
  rw [hre]; symm
  rw [Real.sqrt_eq_iff_eq_sq (norm_nonneg w) (Real.exp_nonneg _), ← Real.exp_nat_mul,
    show (2 : ℕ) * (Real.log ‖w‖ / 2) = Real.log ‖w‖ by ring, Real.exp_log (norm_pos_iff.mpr hw)]

private lemma re_csqrtRight_pos {w : ℂ} (hw : 0 < w.re) : 0 < (csqrtRight w).re := by
  have harg : |w.arg| < Real.pi / 2 := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hw)
  rw [csqrtRight, Complex.exp_re, show (Complex.log w / 2).im = w.arg / 2 by
    rw [div_eq_mul_inv, show (2 : ℂ)⁻¹ = ((2⁻¹ : ℝ) : ℂ) by norm_num, mul_comm,
      Complex.im_ofReal_mul, Complex.log_im]; ring]
  exact mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo
    ⟨by linarith [(abs_lt.mp harg).1, Real.pi_pos], by linarith [(abs_lt.mp harg).2, Real.pi_pos]⟩)

private lemma csqrtRight_ofReal_pos {x : ℝ} (hx : 0 < x) :
    csqrtRight (x : ℂ) = (Real.sqrt x : ℂ) := by
  have hexp : Real.exp (Real.log x / 2) = Real.sqrt x :=
    ((Real.sqrt_eq_iff_eq_sq hx.le (Real.exp_nonneg _)).mpr <| by
      rw [← Real.exp_nat_mul, show (2 : ℕ) * (Real.log x / 2) = Real.log x by ring,
        Real.exp_log hx]).symm
  rw [csqrtRight, ← Complex.ofReal_log hx.le,
    show (Real.log x : ℂ) / 2 = ((Real.log x / 2 : ℝ) : ℂ) by push_cast; ring,
    ← Complex.ofReal_exp, hexp]

private lemma eq_csqrtRight_of_sq_eq {u w : ℂ} (hu : 0 < u.re) (hw : 0 < w.re) (hsq : u ^ 2 = w) :
    u = csqrtRight w := by
  have hw0 : w ≠ 0 := fun h ↦ by simp [h] at hw
  have hfac : (u - csqrtRight w) * (u + csqrtRight w) = 0 := by
    rw [show (u - csqrtRight w) * (u + csqrtRight w) = u ^ 2 - csqrtRight w ^ 2 by ring, hsq,
      csqrtRight_sq hw0, sub_self]
  have hsum_ne : u + csqrtRight w ≠ 0 := fun h0 ↦ by
    have := congrArg Complex.re h0; simp only [Complex.add_re, Complex.zero_re] at this
    linarith [re_csqrtRight_pos hw]
  exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_right hsum_ne)

/-- Complex derivative of `csqrtRight` on the open right half-plane
$\{w \mid 0 < w.\mathrm{re}\}$. -/
lemma hasDerivAt_csqrtRight {w : ℂ} (hw : 0 < w.re) :
    HasDerivAt csqrtRight (2 * csqrtRight w)⁻¹ w := by
  have hw0 : w ≠ 0 := fun h ↦ by simp [h] at hw
  refine (((Complex.hasDerivAt_log
    (Complex.mem_slitPlane_iff.mpr (Or.inl hw))).div_const (2 : ℂ)).cexp).congr_deriv ?_
  set c : ℂ := csqrtRight w
  have hsq : c * c = w := by simpa [c, sq] using csqrtRight_sq hw0
  have hcs0 : c ≠ 0 := Complex.exp_ne_zero _
  change c * (w⁻¹ / 2) = (2 * c)⁻¹
  rw [← hsq]; field_simp [hcs0]

/-- Real $C^1$ smoothness of `csqrtRight` on the open right half-plane. -/
lemma contDiffOn_csqrtRight : ContDiffOn ℝ 1 csqrtRight {w : ℂ | 0 < w.re} := by
  have hd : DifferentiableOn ℂ csqrtRight {w : ℂ | 0 < w.re} := fun _ hw ↦
    (hasDerivAt_csqrtRight hw).differentiableAt.differentiableWithinAt
  exact ((hd.contDiffOn (isOpen_lt continuous_const Complex.continuous_re)).of_le
    (by simp : (1 : WithTop ℕ∞) ≤ ⊤)).restrict_scalars ℝ

/-! ### 2. Scaled 3-Piece Model Sector Contour and Square-Root Lifts -/

/-- Sign factor `+1` for `true` (right lobe) and `-1` for `false` (left lobe). -/
noncomputable def signBool (b : Bool) : ℂ := if b then 1 else -1

/-- Norm of `signBool b` is $1$. -/
lemma norm_signBool (b : Bool) : ‖signBool b‖ = 1 := by cases b <;> simp [signBool]

/-- Square of `signBool b` is $1$. -/
lemma signBool_sq (b : Bool) : signBool b ^ 2 = 1 := by cases b <;> simp [signBool]

private lemma signBool_mul_self (b : Bool) (z : ℂ) : signBool b * (signBool b * z) = z := by
  rw [← mul_assoc, ← sq, signBool_sq, one_mul]

/-- Interior anchor point $R^2 / 2$ of the quadratic sector. -/
noncomputable def wCenter (R : ℝ) : ℂ := ((R ^ 2 / 2 : ℝ) : ℂ)

/-- Definitional formula for `wCenter`. -/
lemma wCenter_def (R : ℝ) : wCenter R = ((R ^ 2 / 2 : ℝ) : ℂ) := by rfl

/-- Real part of `wCenter R`. -/
lemma wCenter_re (R : ℝ) : (wCenter R).re = R ^ 2 / 2 := by rfl

/-- Imaginary part of `wCenter R`. -/
lemma wCenter_im (R : ℝ) : (wCenter R).im = 0 := by rfl

/-- Scaled 3-piece model sector contour in the quadratic $w$-plane, shrunk by $\eta$ toward
`wCenter R`. -/
noncomputable def scaledSectorCurve (α R η : ℝ) : ℝ → ℂ :=
  TauCeti.Contour.modelSector ((η : ℂ) * wCenter R) ((1 - η) * R ^ 2)
    (-(α * Real.pi)) (2 * α * Real.pi)

/-- Square-root lift of `scaledSectorCurve α R η` into lobe `b` of `doubleSectorSet α R`. -/
noncomputable def liftedSectorCurve (α R η : ℝ) (b : Bool) : ℝ → ℂ :=
  fun t ↦ signBool b * csqrtRight (scaledSectorCurve α R η t)

/-- Pointwise formula for `liftedSectorCurve`. -/
lemma liftedSectorCurve_apply (α R η : ℝ) (b : Bool) (t : ℝ) :
    liftedSectorCurve α R η b t = signBool b * csqrtRight (scaledSectorCurve α R η t) := by rfl

/-- Continuity of `scaledSectorCurve` on its closed parameter interval. -/
lemma continuousOn_scaledSectorCurve {α R η : ℝ} (hR : 0 < R) (hη1 : η ≤ 1 / 4) :
    ContinuousOn (scaledSectorCurve α R η)
      (uIcc (-((1 - η) * R ^ 2)) ((1 - η) * R ^ 2 + 2 * α * Real.pi)) := by
  have h1η : 0 < 1 - η := by linarith
  exact (TauCeti.Contour.isPiecewiseC1On_modelSector (z₀ := (η : ℂ) * wCenter R)
    (by positivity : 0 ≤ (1 - η) * R ^ 2) (-(α * Real.pi)) (2 * α * Real.pi)).continuousOn

/-- Piece 0 formula ($t \le 0$) for `scaledSectorCurve`. -/
lemma scaledSectorCurve_piece0 {α R η t : ℝ} (hR : 0 < R) (hη1 : η ≤ 1 / 4) (ht0 : t ≤ 0) :
    scaledSectorCurve α R η t =
      (η : ℂ) * wCenter R - (t : ℂ) * Complex.exp (((α * Real.pi : ℝ) : ℂ) * I) := by
  have h1η : 0 < 1 - η := by linarith
  have htr : t ≤ (1 - η) * R ^ 2 := ht0.trans (by positivity)
  rw [scaledSectorCurve, TauCeti.Contour.modelSector_of_le htr]
  rcases lt_or_eq_of_le ht0 with hlt | rfl
  · rw [TauCeti.Contour.twoRayCorner_of_neg hlt,
      show -(α * Real.pi) + 2 * α * Real.pi = α * Real.pi by ring]
  · rw [TauCeti.Contour.twoRayCorner_of_nonneg le_rfl]; simp

/-- Piece 1 formula ($0 \le t \le (1 - \eta) R^2$) for `scaledSectorCurve`. -/
lemma scaledSectorCurve_piece1 {α R η t : ℝ} (ht0 : 0 ≤ t) (htr : t ≤ (1 - η) * R ^ 2) :
    scaledSectorCurve α R η t =
      (η : ℂ) * wCenter R + (t : ℂ) * Complex.exp (((-(α * Real.pi) : ℝ) : ℂ) * I) := by
  rw [scaledSectorCurve, TauCeti.Contour.modelSector_of_le htr,
    TauCeti.Contour.twoRayCorner_of_nonneg ht0]

/-- Piece 2 formula ($(1 - \eta) R^2 \le t$) for `scaledSectorCurve`. -/
lemma scaledSectorCurve_piece2 {α R η t : ℝ} (hR : 0 < R) (hη1 : η ≤ 1 / 4)
    (htr : (1 - η) * R ^ 2 ≤ t) :
    scaledSectorCurve α R η t =
      circleMap ((η : ℂ) * wCenter R) ((1 - η) * R ^ 2)
        (-(α * Real.pi) + (t - (1 - η) * R ^ 2)) := by
  have h1η : 0 < 1 - η := by linarith
  rcases eq_or_lt_of_le htr with rfl | hlt
  · rw [scaledSectorCurve, TauCeti.Contour.modelSector_of_le le_rfl,
      TauCeti.Contour.twoRayCorner_of_nonneg (by positivity)]
    simp [circleMap]
  · rw [scaledSectorCurve, TauCeti.Contour.modelSector_of_lt hlt]

/-- Convex-combination representation of points on `scaledSectorCurve α R η`. -/
lemma scaledSectorCurve_eq_combo {α R η : ℝ} (hα₀ : 0 < α) (hα_le : α ≤ 1 - α)
    (hR : 0 < R) (hη1 : η ≤ 1 / 4) {t : ℝ}
    (ht : t ∈ uIcc (-((1 - η) * R ^ 2)) ((1 - η) * R ^ 2 + 2 * α * Real.pi)) :
    ∃ w ∈ quadSector α R, ‖w‖ ≤ R ^ 2 ∧
      scaledSectorCurve α R η t = (η : ℂ) * wCenter R + ((1 - η : ℝ) : ℂ) * w := by
  obtain ⟨_, _, hsin, _, _, _⟩ := dsAlphaBounds hα₀ hα_le
  have h1η : 0 < 1 - η := by linarith
  set r : ℝ := (1 - η) * R ^ 2
  have hr_pos : 0 < r := by dsimp [r]; positivity
  rw [uIcc_of_le (by linarith [hr_pos, mul_pos hα₀ Real.pi_pos])] at ht
  rcases le_or_gt t r with htr | htr
  · rcases lt_or_ge t 0 with ht0 | ht0
    · let s : ℝ := -t / (1 - η)
      have hs0 : 0 ≤ s := div_nonneg (by linarith) h1η.le
      have hsR : s ≤ R ^ 2 := (div_le_iff₀ h1η).mpr (by dsimp [r] at ht; linarith [ht.1])
      let w : ℂ := (s : ℂ) * Complex.exp (((α * Real.pi : ℝ) : ℂ) * I)
      refine ⟨w, ⟨(dsPolarNorm hs0 _).trans_le hsR, ?_⟩, (dsPolarNorm hs0 _).trans_le hsR, ?_⟩
      · dsimp only [w]
        rw [dsPolarRe, dsPolarIm, abs_of_nonneg (mul_nonneg hs0 hsin.le)]; linarith
      · rw [scaledSectorCurve, TauCeti.Contour.modelSector_of_le htr,
          TauCeti.Contour.twoRayCorner_of_neg ht0,
          show -(α * Real.pi) + 2 * α * Real.pi = α * Real.pi by ring]
        dsimp only [w]
        rw [← mul_assoc, (by exact_mod_cast mul_div_cancel₀ (-t) h1η.ne' :
          ((1 - η : ℝ) : ℂ) * (s : ℂ) = -(t : ℂ))]; ring
    · let s : ℝ := t / (1 - η)
      have hs0 : 0 ≤ s := div_nonneg ht0 h1η.le
      have hsR : s ≤ R ^ 2 := (div_le_iff₀ h1η).mpr (by dsimp [r] at htr; linarith)
      let w : ℂ := (s : ℂ) * Complex.exp (((-(α * Real.pi) : ℝ) : ℂ) * I)
      refine ⟨w, ⟨(dsPolarNorm hs0 _).trans_le hsR, ?_⟩, (dsPolarNorm hs0 _).trans_le hsR, ?_⟩
      · dsimp only [w]
        rw [dsPolarRe, dsPolarIm, Real.cos_neg, Real.sin_neg, mul_neg, abs_neg,
          abs_of_nonneg (mul_nonneg hs0 hsin.le)]; linarith
      · rw [scaledSectorCurve, TauCeti.Contour.modelSector_of_le htr,
          TauCeti.Contour.twoRayCorner_of_nonneg ht0]
        dsimp only [w]
        rw [← mul_assoc, (by exact_mod_cast mul_div_cancel₀ t h1η.ne' :
          ((1 - η : ℝ) : ℂ) * (s : ℂ) = (t : ℂ))]
  · let φ : ℝ := -(α * Real.pi) + (t - r)
    have hφ : |φ| ≤ α * Real.pi := by rw [abs_le]; dsimp [φ]; constructor <;> linarith [ht.2]
    let w : ℂ := ((R ^ 2 : ℝ) : ℂ) * Complex.exp ((φ : ℂ) * I)
    have hw_norm : ‖w‖ = R ^ 2 := dsPolarNorm (by positivity) φ
    refine ⟨w, ⟨hw_norm.le, ?_⟩, hw_norm.le, ?_⟩
    · dsimp only [w]; rw [dsPolarRe, dsPolarIm, abs_mul, abs_of_pos (sq_pos_of_pos hR)]
      have habs_sin : |Real.sin φ| = Real.sin |φ| := by
        rcases le_total 0 φ with h0 | h0
        · rw [abs_of_nonneg h0, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h0
            (by nlinarith [(abs_le.mp hφ).2, Real.pi_pos]))]
        · have hsn := Real.sin_nonneg_of_nonneg_of_le_pi (neg_nonneg.mpr h0)
            (by nlinarith [(abs_le.mp hφ).1, Real.pi_pos])
          rw [Real.sin_neg, Left.nonneg_neg_iff] at hsn
          rw [abs_of_nonpos h0, Real.sin_neg, abs_of_nonpos hsn]
      rw [habs_sin, ← Real.cos_abs φ]
      have hsub := Real.sin_sub (α * Real.pi) |φ|
      have hsin_nn := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith : 0 ≤ α * Real.pi - |φ|)
        (by nlinarith [abs_nonneg φ, Real.pi_pos])
      nlinarith [sq_pos_of_pos hR]
    · rw [scaledSectorCurve, TauCeti.Contour.modelSector_of_lt htr]
      simp only [circleMap, w, r, φ]; push_cast; ring

/-- Real-part lower bound, norm upper bound, and interior inclusion for `scaledSectorCurve`. -/
lemma scaledSectorCurve_props {α R η : ℝ} (hα₀ : 0 < α) (hα_le : α ≤ 1 - α)
    (hR : 0 < R) (hη0 : 0 < η) (hη1 : η ≤ 1 / 4) {t : ℝ}
    (ht : t ∈ uIcc (-((1 - η) * R ^ 2)) ((1 - η) * R ^ 2 + 2 * α * Real.pi)) :
    η * R ^ 2 / 2 ≤ (scaledSectorCurve α R η t).re ∧
      ‖scaledSectorCurve α R η t‖ ≤ (1 - η / 2) * R ^ 2 ∧
      scaledSectorCurve α R η t ∈ quadSectorInt α R := by
  obtain ⟨_, _, hsin, hcos, _, _⟩ := dsAlphaBounds hα₀ hα_le
  have h1η : 0 < 1 - η := by linarith
  obtain ⟨w, ⟨hw1, hw2⟩, _, heq⟩ := scaledSectorCurve_eq_combo hα₀ hα_le hR hη1 ht
  have hw_re_nn : 0 ≤ w.re := nonneg_of_mul_nonneg_right
    ((mul_nonneg hcos (abs_nonneg _)).trans hw2) hsin
  have hre_eq : (scaledSectorCurve α R η t).re = η * (R ^ 2 / 2) + (1 - η) * w.re := by
    rw [heq]; simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      wCenter_re, wCenter_im, mul_zero, zero_mul, sub_zero]
  have him_eq : |(scaledSectorCurve α R η t).im| = (1 - η) * |w.im| := by
    have him0 : (scaledSectorCurve α R η t).im = (1 - η) * w.im := by
      rw [heq]; simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        wCenter_re, wCenter_im, mul_zero, zero_mul, add_zero, zero_add]
    rw [him0, abs_mul, abs_of_pos h1η]
  have hnorm_le : ‖scaledSectorCurve α R η t‖ ≤ (1 - η / 2) * R ^ 2 := by
    rw [heq]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, wCenter, Complex.norm_real,
      Real.norm_of_nonneg hη0.le, Real.norm_of_nonneg h1η.le,
      Real.norm_of_nonneg (by positivity : 0 ≤ R ^ 2 / 2)]
    exact (by gcongr : η * (R ^ 2 / 2) + (1 - η) * ‖w‖ ≤
      η * (R ^ 2 / 2) + (1 - η) * R ^ 2).trans_eq (by ring)
  refine ⟨by linarith [mul_nonneg h1η.le hw_re_nn], hnorm_le,
    hnorm_le.trans_lt (by linarith [mul_pos hη0 (sq_pos_of_pos hR)]), ?_⟩
  rw [hre_eq, him_eq]
  linarith [show 0 < Real.sin (α * Real.pi) * (η * (R ^ 2 / 2)) by positivity,
    mul_le_mul_of_nonneg_left hw2 h1η.le]

/-- Squaring `liftedSectorCurve` recovers `scaledSectorCurve` along the contour parameter range. -/
lemma liftedSectorCurve_sq {α R η : ℝ} (hα₀ : 0 < α) (hα_le : α ≤ 1 - α) (hR : 0 < R)
    (hη0 : 0 < η) (hη1 : η ≤ 1 / 4) (b : Bool) {t : ℝ}
    (ht : t ∈ uIcc (-((1 - η) * R ^ 2)) ((1 - η) * R ^ 2 + 2 * α * Real.pi)) :
    (liftedSectorCurve α R η b t) ^ 2 = scaledSectorCurve α R η t := by
  have hre := (scaledSectorCurve_props hα₀ hα_le hR hη0 hη1 ht).1
  have hw0 : scaledSectorCurve α R η t ≠ 0 := fun h0 ↦
    (lt_of_lt_of_le (by positivity) hre).ne' (by simp [h0])
  rw [liftedSectorCurve, mul_pow, signBool_sq, one_mul, csqrtRight_sq hw0]

/-- Every point of `liftedSectorCurve α R η b` lies in the open lobe `lobeInt α R b`. -/
lemma liftedSectorCurve_mem_lobeInt {α R η : ℝ} (hα₀ : 0 < α) (hα_le : α ≤ 1 - α)
    (hR : 0 < R) (hη0 : 0 < η) (hη1 : η ≤ 1 / 4) (b : Bool) {t : ℝ}
    (ht : t ∈ uIcc (-((1 - η) * R ^ 2)) ((1 - η) * R ^ 2 + 2 * α * Real.pi)) :
    liftedSectorCurve α R η b t ∈ lobeInt α R b := by
  obtain ⟨hre, _, hmem⟩ := scaledSectorCurve_props hα₀ hα_le hR hη0 hη1 ht
  have hw_pos : 0 < (scaledSectorCurve α R η t).re := lt_of_lt_of_le (by positivity) hre
  have hsq := liftedSectorCurve_sq hα₀ hα_le hR hη0 hη1 b ht
  have hint := (sq_mem_quadSectorInt_iff hα₀ hα_le hR _).mpr (hsq ▸ hmem)
  obtain ⟨_, hα₁, _⟩ := dsAlphaBounds hα₀ hα_le
  rw [interior_doubleSectorSet_eq hα₀ hα₁ hR] at hint
  refine ⟨hint.1, ?_, hint.2⟩
  have hcs_pos := re_csqrtRight_pos hw_pos
  cases b <;> simp [liftedSectorCurve, signBool, hcs_pos]

/-- Piecewise-$C^1$ regularity of the lifted sector contour. -/
lemma isPiecewiseC1On_liftedSectorCurve {α R η : ℝ} (hα₀ : 0 < α) (hα_le : α ≤ 1 - α)
    (hR : 0 < R) (hη0 : 0 < η) (hη1 : η ≤ 1 / 4) (b : Bool) :
    TauCeti.IsPiecewiseC1On (liftedSectorCurve α R η b)
      (-((1 - η) * R ^ 2)) ((1 - η) * R ^ 2 + 2 * α * Real.pi) := by
  have h1η : 0 < 1 - η := by linarith
  have hΓ := TauCeti.Contour.isPiecewiseC1On_modelSector (z₀ := (η : ℂ) * wCenter R)
    (by positivity : 0 ≤ (1 - η) * R ^ 2) (-(α * Real.pi)) (2 * α * Real.pi)
  exact (contDiffOn_csqrtRight.comp_isPiecewiseC1On hΓ fun t ht ↦
    lt_of_lt_of_le (by positivity) (scaledSectorCurve_props hα₀ hα_le hR hη0 hη1 ht).1).const_smul
    (signBool b)

/-- Closedness of the lifted sector contour at its parameter endpoints. -/
lemma liftedSectorCurve_closed {α R η : ℝ} (hα₀ : 0 < α) (hR : 0 < R) (hη1 : η ≤ 1 / 4)
    (b : Bool) :
    liftedSectorCurve α R η b (-((1 - η) * R ^ 2)) =
      liftedSectorCurve α R η b ((1 - η) * R ^ 2 + 2 * α * Real.pi) := by
  have h1η : 0 < 1 - η := by linarith
  simp only [liftedSectorCurve, scaledSectorCurve]
  rw [TauCeti.Contour.modelSector_closed _ (by positivity) _ (by positivity)]

/-! ### 3. Winding Number of the Lifted Sector Contours -/

/-- Open inner scaled sector enclosed by `scaledSectorCurve α R η`. -/
def innerScaledSector (α R η : ℝ) : Set ℂ :=
  {w : ℂ | ‖w - (η : ℂ) * wCenter R‖ < (1 - η) * R ^ 2 ∧
    Real.cos (α * Real.pi) * |w.im| < Real.sin (α * Real.pi) * (w - (η : ℂ) * wCenter R).re}

/-- Membership characterization for `innerScaledSector`. -/
lemma mem_innerScaledSector_iff {α R η : ℝ} {w : ℂ} :
    w ∈ innerScaledSector α R η ↔
      ‖w - (η : ℂ) * wCenter R‖ < (1 - η) * R ^ 2 ∧
        Real.cos (α * Real.pi) * |w.im| <
          Real.sin (α * Real.pi) * (w - (η : ℂ) * wCenter R).re := by
  rfl

private lemma convex_innerScaledSector {α R η : ℝ} (hα₀ : 0 < α) (hα_le : α ≤ 1 - α) :
    Convex ℝ (innerScaledSector α R η) := by
  obtain ⟨_, _, _, hcos, _, _⟩ := dsAlphaBounds hα₀ hα_le
  intro x ⟨hx1, hx2⟩ y ⟨hy1, hy2⟩ a c ha hc hac
  have hsub : a • x + c • y - (η : ℂ) * wCenter R =
      a • (x - (η : ℂ) * wCenter R) + c • (y - (η : ℂ) * wCenter R) := by
    rw [show a • x + c • y - (η : ℂ) * wCenter R =
      a • x + c • y - (a + c) • ((η : ℂ) * wCenter R) by rw [hac, one_smul],
      add_smul, smul_sub, smul_sub]; abel
  refine ⟨?_, ?_⟩
  · rw [hsub]
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · simp only [zero_smul, zero_add] at hac ⊢; rw [hac, one_smul]; exact hy1
    · refine ((norm_add_le _ _).trans ?_).trans_lt
        ((add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hx1 ha_pos)
          (mul_le_mul_of_nonneg_left hy1.le hc)).trans_eq (by rw [← add_mul, hac, one_mul]))
      rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hc]
  · have hre_comb : (a • x + c • y - (η : ℂ) * wCenter R).re =
        a * (x - (η : ℂ) * wCenter R).re + c * (y - (η : ℂ) * wCenter R).re := by
      rw [hsub, Complex.add_re, Complex.real_smul, Complex.real_smul, Complex.re_ofReal_mul,
        Complex.re_ofReal_mul]
    rw [hre_comb]
    have him : |(a • x + c • y).im| ≤ a * |x.im| + c * |y.im| := by
      rw [Complex.add_im, Complex.real_smul, Complex.real_smul, Complex.im_ofReal_mul,
        Complex.im_ofReal_mul]
      exact (abs_add_le _ _).trans (by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hc])
    have hmul : Real.cos (α * Real.pi) * |(a • x + c • y).im| ≤
        a * (Real.cos (α * Real.pi) * |x.im|) + c * (Real.cos (α * Real.pi) * |y.im|) :=
      (mul_le_mul_of_nonneg_left him hcos).trans_eq (by ring)
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · simp only [zero_mul, zero_add] at hac hmul ⊢; rw [hac, one_mul] at hmul ⊢; linarith
    · linarith [mul_lt_mul_of_pos_left hx2 ha_pos, mul_le_mul_of_nonneg_left hy2.le hc]

private lemma innerScaledSector_re_pos {α R η : ℝ} (hα₀ : 0 < α) (hα_le : α ≤ 1 - α) (hR : 0 < R)
    (hη0 : 0 < η) {w : ℂ} (hw : w ∈ innerScaledSector α R η) : 0 < w.re := by
  obtain ⟨_, _, hsin, hcos, _, _⟩ := dsAlphaBounds hα₀ hα_le
  have hpos := pos_of_mul_pos_right ((mul_nonneg hcos (abs_nonneg w.im)).trans_lt hw.2) hsin.le
  simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, wCenter_re,
    wCenter_im, mul_zero, sub_zero] at hpos
  linarith [show 0 < η * (R ^ 2 / 2) by positivity]

/-- The scaled sector contour is disjoint from the open inner scaled sector. -/
lemma innerScaledSector_disjoint_curve {α R η : ℝ} (hα₀ : 0 < α) (hα_le : α ≤ 1 - α)
    (hR : 0 < R) (hη1 : η ≤ 1 / 4) (t : ℝ) :
    scaledSectorCurve α R η t ∉ innerScaledSector α R η := by
  obtain ⟨_, _, hsin, _, _, _⟩ := dsAlphaBounds hα₀ hα_le
  have h1η : 0 < 1 - η := by linarith
  set r : ℝ := (1 - η) * R ^ 2
  have hr_pos : 0 < r := by dsimp [r]; positivity
  rintro ⟨hmem1, hmem2⟩
  rcases le_or_gt t r with htr | htr
  · rcases lt_or_ge t 0 with ht0 | ht0
    · have heq : scaledSectorCurve α R η t =
          (η : ℂ) * wCenter R + ((-t : ℝ) : ℂ) * Complex.exp (((α * Real.pi : ℝ) : ℂ) * I) := by
        rw [scaledSectorCurve, TauCeti.Contour.modelSector_of_le htr,
          TauCeti.Contour.twoRayCorner_of_neg ht0,
          show -(α * Real.pi) + 2 * α * Real.pi = α * Real.pi by ring]; push_cast; ring
      have him : |(scaledSectorCurve α R η t).im| = (-t) * Real.sin (α * Real.pi) := by
        rw [heq, Complex.add_im, show ((η : ℂ) * wCenter R).im = 0 by
          simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, wCenter_re, wCenter_im,
            mul_zero, zero_mul, add_zero], zero_add,
          dsPolarIm, abs_mul, abs_of_pos (by linarith : 0 < -t), abs_of_pos hsin]
      have hre : (scaledSectorCurve α R η t - (η : ℂ) * wCenter R).re =
          (-t) * Real.cos (α * Real.pi) := by rw [heq, add_sub_cancel_left, dsPolarRe]
      rw [him, hre] at hmem2
      exact lt_irrefl _ ((by ring : Real.cos (α * Real.pi) * (-t * Real.sin (α * Real.pi)) =
        Real.sin (α * Real.pi) * (-t * Real.cos (α * Real.pi))) ▸ hmem2)
    · have heq : scaledSectorCurve α R η t =
          (η : ℂ) * wCenter R + (t : ℂ) * Complex.exp (((-(α * Real.pi) : ℝ) : ℂ) * I) := by
        rw [scaledSectorCurve, TauCeti.Contour.modelSector_of_le htr,
          TauCeti.Contour.twoRayCorner_of_nonneg ht0]
      have him : |(scaledSectorCurve α R η t).im| = t * Real.sin (α * Real.pi) := by
        rw [heq, Complex.add_im, show ((η : ℂ) * wCenter R).im = 0 by
          simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, wCenter_re, wCenter_im,
            mul_zero, zero_mul, add_zero], zero_add,
          dsPolarIm, Real.sin_neg, mul_neg, abs_neg, abs_mul, abs_of_nonneg ht0, abs_of_pos hsin]
      have hre : (scaledSectorCurve α R η t - (η : ℂ) * wCenter R).re =
          t * Real.cos (α * Real.pi) := by rw [heq, add_sub_cancel_left, dsPolarRe, Real.cos_neg]
      rw [him, hre] at hmem2
      exact lt_irrefl _ ((by ring : Real.cos (α * Real.pi) * (t * Real.sin (α * Real.pi)) =
        Real.sin (α * Real.pi) * (t * Real.cos (α * Real.pi))) ▸ hmem2)
  · have heq : scaledSectorCurve α R η t - (η : ℂ) * wCenter R =
        (r : ℂ) * Complex.exp (((-(α * Real.pi) + (t - r) : ℝ) : ℂ) * I) := by
      rw [scaledSectorCurve, TauCeti.Contour.modelSector_of_lt htr]
      simp only [circleMap, add_sub_cancel_left]
    rw [heq, dsPolarNorm hr_pos.le] at hmem1; exact lt_irrefl _ hmem1

/-- The winding number of `liftedSectorCurve α R η b` around any $z \in \mathrm{lobeInt}$
whose square lies in `innerScaledSector α R η` equals $1$. -/
lemma windingNumber_liftedSectorCurve_eq_one {α R η : ℝ} (hα₀ : 0 < α)
    (hα_le : α ≤ 1 - α) (hR : 0 < R) (hη0 : 0 < η) (hη1 : η ≤ 1 / 4) (b : Bool) {z : ℂ}
    (hz_lobe : z ∈ lobeInt α R b) (hz_in : z ^ 2 ∈ innerScaledSector α R η) :
    TauCeti.Contour.windingNumber (liftedSectorCurve α R η b)
      (-((1 - η) * R ^ 2)) ((1 - η) * R ^ 2 + 2 * α * Real.pi) z = 1 := by
  obtain ⟨_, _, hsin, _, _, _⟩ := dsAlphaBounds hα₀ hα_le
  have hαπ_pos : 0 < α * Real.pi := mul_pos hα₀ Real.pi_pos
  have hαπ_le : α * Real.pi ≤ Real.pi / 2 := by nlinarith [Real.pi_pos]
  have h1η : 0 < 1 - η := by linarith
  have h1η2 : 0 < 1 - η / 2 := by linarith
  set a : ℝ := -((1 - η) * R ^ 2); set b_end : ℝ := (1 - η) * R ^ 2 + 2 * α * Real.pi
  set r : ℝ := (1 - η) * R ^ 2
  have hr_pos : 0 < r := by dsimp [r]; positivity
  have hab : a < b_end := by dsimp [a, b_end]; linarith
  let γ := liftedSectorCurve α R η b
  have hpw := isPiecewiseC1On_liftedSectorCurve hα₀ hα_le hR hη0 hη1 b
  have hac := hpw.absolutelyContinuousOnInterval
  have hclosed := liftedSectorCurve_closed hα₀ hR hη1 b
  set t₀ : ℝ := r + α * Real.pi
  have ht₀ : t₀ ∈ Ioo a b_end := ⟨by dsimp [a, t₀, r]; linarith, by dsimp [b_end, t₀, r]; linarith⟩
  set ρ_sq : ℝ := (1 - η / 2) * R ^ 2
  have hρ_sq_pos : 0 < ρ_sq := by dsimp [ρ_sq]; positivity
  set ρ : ℝ := Real.sqrt ρ_sq
  have hρ_pos : 0 < ρ := Real.sqrt_pos.mpr hρ_sq_pos
  have hΓ_t₀ : scaledSectorCurve α R η t₀ = (ρ_sq : ℂ) := by
    rw [scaledSectorCurve, TauCeti.Contour.modelSector_of_lt (by dsimp [t₀]; linarith),
      show -(α * Real.pi) + (t₀ - r) = 0 by dsimp [t₀]; ring]
    simp only [circleMap, Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one, wCenter, ρ_sq]
    push_cast; ring
  have hcs_t₀ : csqrtRight (ρ_sq : ℂ) = (ρ : ℂ) := csqrtRight_ofReal_pos hρ_sq_pos
  have hγ_t₀ : γ t₀ = signBool b * (ρ : ℂ) := by dsimp [γ, liftedSectorCurve]; rw [hΓ_t₀, hcs_t₀]
  have hd_arc : ∀ᶠ t in 𝓝 t₀, γ t = signBool b *
      csqrtRight (circleMap ((η : ℂ) * wCenter R) r (-(α * Real.pi) + (t - r))) := by
    filter_upwards [Ioi_mem_nhds (by dsimp [t₀]; linarith : r < t₀)] with t ht
    dsimp only [γ, liftedSectorCurve]; rw [scaledSectorCurve, TauCeti.Contour.modelSector_of_lt ht]
  let v : ℂ := signBool b * ((2 * (ρ : ℂ))⁻¹ * ((r : ℂ) * I))
  have hv_ne : v ≠ 0 := mul_ne_zero (by cases b <;> simp [signBool])
    (mul_ne_zero (inv_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr hρ_pos.ne')))
      (mul_ne_zero (Complex.ofReal_ne_zero.mpr hr_pos.ne') I_ne_zero))
  have hd_t₀ : HasDerivAt γ v t₀ := by
    have h1 : HasDerivAt (fun t : ℝ ↦ -(α * Real.pi) + (t - r)) 1 t₀ := by
      simpa using ((hasDerivAt_id t₀).sub_const r).const_add (-(α * Real.pi))
    have h1_0 : -(α * Real.pi) + (t₀ - r) = 0 := by dsimp [t₀]; ring
    have h2 : HasDerivAt (fun t : ℝ ↦ circleMap ((η : ℂ) * wCenter R) r (-(α * Real.pi) + (t - r)))
        ((r : ℂ) * I) t₀ := by
      have hc1 := HasDerivAt.scomp t₀
        (hasDerivAt_circleMap ((η : ℂ) * wCenter R) r (-(α * Real.pi) + (t₀ - r))) h1
      exact hc1.congr_deriv (by simp only [h1_0, circleMap, Complex.ofReal_zero, zero_mul,
        Complex.exp_zero, mul_one, zero_add, one_smul])
    have heq_cm : circleMap ((η : ℂ) * wCenter R) r (-(α * Real.pi) + (t₀ - r)) = (ρ_sq : ℂ) := by
      rw [← hΓ_t₀, scaledSectorCurve, TauCeti.Contour.modelSector_of_lt (by dsimp [t₀]; linarith)]
    have hre_pos : 0 < (circleMap ((η : ℂ) * wCenter R) r (-(α * Real.pi) + (t₀ - r))).re := by
      rw [heq_cm]; simpa using hρ_sq_pos
    have h3 := ((hasDerivAt_csqrtRight hre_pos).scomp t₀ h2).const_mul (signBool b)
    rw [heq_cm, hcs_t₀, smul_eq_mul] at h3
    exact (h3.congr_of_eventuallyEq hd_arc).congr_deriv (by dsimp [v]; ring)
  have huniq : ∀ t ∈ Icc a b_end, γ t = γ t₀ → t = t₀ := by
    intro t ht heq
    have hsq_eq : scaledSectorCurve α R η t = (ρ_sq : ℂ) := by
      have ht_u : t ∈ uIcc a b_end := uIcc_of_le hab.le ▸ ht
      have hsq1 : (γ t) ^ 2 = scaledSectorCurve α R η t :=
        liftedSectorCurve_sq hα₀ hα_le hR hη0 hη1 b ht_u
      have hsq2 : (γ t₀) ^ 2 = (ρ_sq : ℂ) := by
        rw [hγ_t₀, mul_pow, signBool_sq, one_mul]; exact_mod_cast Real.sq_sqrt hρ_sq_pos.le
      exact hsq1.symm.trans ((congrArg (· ^ 2) heq).trans hsq2)
    rcases le_or_gt t r with htr | htr
    · rcases lt_or_ge t 0 with ht0 | ht0
      · rw [scaledSectorCurve, TauCeti.Contour.modelSector_of_le htr,
          TauCeti.Contour.twoRayCorner_of_neg ht0] at hsq_eq
        have him := congrArg Complex.im hsq_eq
        rw [show -(α * Real.pi) + 2 * α * Real.pi = α * Real.pi by ring] at him
        simp only [wCenter_re, wCenter_im, Complex.sub_im, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, add_zero, mul_zero, Complex.exp_ofReal_mul_I_im] at him
        linarith [mul_pos (show 0 < -t by linarith) hsin]
      · rw [scaledSectorCurve, TauCeti.Contour.modelSector_of_le htr,
          TauCeti.Contour.twoRayCorner_of_nonneg ht0] at hsq_eq
        rcases eq_or_lt_of_le ht0 with rfl | ht_pos
        · have hre := congrArg Complex.re hsq_eq
          simp only [wCenter_re, wCenter_im, Complex.ofReal_zero, zero_mul, add_zero,
            Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, sub_zero, ρ_sq] at hre
          linarith [mul_lt_mul_of_pos_right (show η / 2 < 1 - η / 2 by linarith) (sq_pos_of_pos hR)]
        · have him := congrArg Complex.im hsq_eq
          simp only [wCenter_re, wCenter_im, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
            Complex.ofReal_im, zero_mul, add_zero, mul_zero, Complex.exp_ofReal_mul_I_im,
            Real.sin_neg] at him
          linarith [mul_pos ht_pos hsin]
    · rw [scaledSectorCurve, TauCeti.Contour.modelSector_of_lt htr] at hsq_eq
      have hsub : (r : ℂ) * Complex.exp (((-(α * Real.pi) + (t - r) : ℝ) : ℂ) * I) = (r : ℂ) := by
        have : (ρ_sq : ℂ) - (η : ℂ) * wCenter R = (r : ℂ) := by
          simp only [wCenter, ρ_sq, r]; push_cast; ring
        simpa [circleMap] using congrArg (· - (η : ℂ) * wCenter R) hsq_eq |>.trans this
      have hexp := mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hr_pos.ne') (by simpa using hsub :
        (r : ℂ) * Complex.exp (((-(α * Real.pi) + (t - r) : ℝ) : ℂ) * I) = (r : ℂ) * 1)
      set φ : ℝ := -(α * Real.pi) + (t - r)
      have hφ_im : Real.sin φ = 0 := by simpa using congrArg im hexp
      have hφ_b : -(Real.pi / 2) ≤ φ ∧ φ ≤ Real.pi / 2 := by
        dsimp [φ, b_end] at ht ⊢; constructor <;> linarith [ht.2]
      by_contra hne
      rcases lt_or_gt_of_ne (fun h0 : φ = 0 ↦ hne (by dsimp [φ, t₀] at h0 ⊢; linarith)) with h | h
      · linarith [Real.sin_pos_of_pos_of_lt_pi (neg_pos.mpr h) (by linarith [hφ_b.1, Real.pi_pos]),
          Real.sin_neg φ]
      · linarith [Real.sin_pos_of_pos_of_lt_pi h (by linarith [hφ_b.2, Real.pi_pos])]
  have hjump := hac.eventually_windingNumber_add_I_mul_eq_add_one_of_forall_eq
    hab hclosed ht₀ hd_t₀ hv_ne huniq
  have hIv : I * v = -signBool b * ((r / (2 * ρ) : ℝ) : ℂ) := by
    dsimp [v]; push_cast
    rw [show I * (signBool b * ((2 * (ρ : ℂ))⁻¹ * ((r : ℂ) * I))) =
      signBool b * (I * I * (r : ℂ) * (2 * (ρ : ℂ))⁻¹) by ring, I_mul_I]; ring
  have hin_ev : ∀ᶠ h : ℝ in 𝓝[>] 0, 0 < h ∧
      γ t₀ + h • (I * v) ∈ (fun w ↦ signBool b * csqrtRight w) '' innerScaledSector α R η := by
    filter_upwards [Ioo_mem_nhdsGT (lt_min zero_lt_one
      (show 0 < 2 * ρ ^ 2 / r by positivity))] with h ⟨hh0, hh_lt⟩
    have hh1 : h < 1 := lt_of_lt_of_le hh_lt (min_le_left _ _)
    have hhr : h * r < 2 * ρ ^ 2 := (lt_div_iff₀ hr_pos).mp
      (lt_of_lt_of_le hh_lt (min_le_right _ _))
    set δh : ℝ := h * (r / (2 * ρ))
    have hδ_lt : δh < ρ := by
      have heq_δ : δh * (2 * ρ) = h * r := by dsimp only [δh]; field_simp [hρ_pos.ne']
      by_contra! hge
      linarith [mul_le_mul_of_nonneg_right hge (by positivity : 0 ≤ 2 * ρ),
        show ρ * (2 * ρ) = 2 * ρ ^ 2 by ring]
    set s : ℝ := ρ - δh; have hs_pos : 0 < s := sub_pos.mpr hδ_lt
    have hexp_s : s ^ 2 - η * (R ^ 2 / 2) = r - h * r + δh ^ 2 := by
      rw [show s ^ 2 - η * (R ^ 2 / 2) = ρ ^ 2 - 2 * ρ * (h * (r / (2 * ρ))) + δh ^ 2 -
        η * (R ^ 2 / 2) by dsimp only [s, δh]; ring, Real.sq_sqrt hρ_sq_pos.le]
      dsimp only [ρ_sq, r]; field_simp [hρ_pos.ne']; ring
    have hδ_sq_lt : δh ^ 2 < h * r := by
      rw [show δh ^ 2 = (h * r) * (h * r / (4 * ρ ^ 2)) by dsimp only [δh]; ring]
      exact mul_lt_of_lt_one_right (by positivity)
        ((div_lt_one (by positivity)).mpr (by linarith [sq_pos_of_pos hρ_pos]))
    have hpos_diff : 0 < s ^ 2 - η * (R ^ 2 / 2) := by
      rw [hexp_s]
      linarith [mul_pos (show 0 < 1 - h by linarith) hr_pos, sq_nonneg δh,
        show (1 - h) * r = r - h * r by ring]
    refine ⟨hh0, ((s ^ 2 : ℝ) : ℂ), ⟨?_, ?_⟩, ?_⟩
    · rw [show ((s ^ 2 : ℝ) : ℂ) - (η : ℂ) * wCenter R = ((s ^ 2 - η * (R ^ 2 / 2) : ℝ) : ℂ) by
        simp only [wCenter]; push_cast; ring, Complex.norm_real, Real.norm_of_nonneg hpos_diff.le]
      linarith [hexp_s]
    · simp only [wCenter_re, wCenter_im, Complex.ofReal_im, abs_zero, mul_zero, Complex.sub_re,
        Complex.ofReal_re, Complex.mul_re, sub_zero]; exact mul_pos hsin hpos_diff
    · dsimp only; rw [csqrtRight_ofReal_pos (sq_pos_of_pos hs_pos), Real.sqrt_sq hs_pos.le,
        hγ_t₀, hIv, real_smul]; dsimp only [s, δh]; push_cast; ring
  obtain ⟨h, ⟨_, _, hw_jump⟩, hh0, hw_in⟩ := (hjump.and hin_ev).exists
  have hw_neg_zero : TauCeti.Contour.windingNumber γ a b_end (γ t₀ - h • (I * v)) = 0 := by
    refine TauCeti.Contour.windingNumber_eq_zero_of_starConvex
      ((convex_closedBall (0 : ℂ) ρ).starConvex (mem_closedBall_self hρ_pos.le))
      hpw hclosed (fun t ht ↦ ?_) ?_
    · rw [mem_closedBall_zero_iff]
      have hw_pr := scaledSectorCurve_props hα₀ hα_le hR hη0 hη1 ht
      have hw0 : scaledSectorCurve α R η t ≠ 0 := fun hz0 ↦
        (lt_of_lt_of_le (by positivity) hw_pr.1).ne' (by simp [hz0])
      dsimp [γ, liftedSectorCurve]; rw [norm_mul, norm_signBool, one_mul, norm_csqrtRight hw0]
      exact Real.sqrt_le_sqrt hw_pr.2.1
    · rw [mem_closedBall_zero_iff, not_le, hγ_t₀, hIv, real_smul,
        show signBool b * (ρ : ℂ) - (h : ℂ) * (-signBool b * ((r / (2 * ρ) : ℝ) : ℂ)) =
          signBool b * ((ρ + h * (r / (2 * ρ)) : ℝ) : ℂ) by push_cast; ring,
        norm_mul, norm_signBool, one_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      linarith [show 0 < h * (r / (2 * ρ)) by positivity]
  let S_lift : Set ℂ := (fun w ↦ signBool b * csqrtRight w) '' innerScaledSector α R η
  have hpre : IsPreconnected S_lift := (convex_innerScaledSector hα₀ hα_le).isPreconnected.image _
    (continuousOn_const.mul (contDiffOn_csqrtRight.continuousOn.mono
      fun _ hw ↦ innerScaledSector_re_pos hα₀ hα_le hR hη0 hw))
  have hS_sub : S_lift ⊆ (γ '' uIcc a b_end)ᶜ := by
    rintro _ ⟨w, hw, rfl⟩ ⟨t, ht, hEq⟩; dsimp only at hEq
    have hw_re := innerScaledSector_re_pos hα₀ hα_le hR hη0 hw
    have hw0 : w ≠ 0 := fun h0 ↦ by simp [h0] at hw_re
    have hsq1 : (signBool b * csqrtRight w) ^ 2 = w := by
      rw [mul_pow, signBool_sq, one_mul, csqrtRight_sq hw0]
    have hsq2 : (γ t) ^ 2 = scaledSectorCurve α R η t :=
      liftedSectorCurve_sq hα₀ hα_le hR hη0 hη1 b ht
    exact innerScaledSector_disjoint_curve hα₀ hα_le hR hη1 t
      ((by rw [← hsq1, ← hEq, hsq2] : w = scaledSectorCurve α R η t) ▸ hw)
  have hz_S : z ∈ S_lift := ⟨z ^ 2, hz_in, by
    have hz_re : 0 < (signBool b * z).re := by simpa [signBool] using hz_lobe.2.1
    have heq := eq_csqrtRight_of_sq_eq hz_re (innerScaledSector_re_pos hα₀ hα_le hR hη0 hz_in)
      (by rw [mul_pow, signBool_sq, one_mul])
    dsimp only; rw [← heq, signBool_mul_self]⟩
  exact (hac.windingNumber_eq_of_mem_connectedComponentIn hclosed
    (hpre.subset_connectedComponentIn hw_in hS_sub hz_S)).trans
    (by rw [hw_jump, hw_neg_zero, zero_add])

end Papers.arxiv_2210_09567
