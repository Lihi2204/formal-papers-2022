module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael W. Fisher, Gabriela Hug, Florian
   Dörfler, "Approximation by Simple Poles -- Part I: Density and Geometric Convergence Rate in
   Hardy Space", arXiv:2207.03982 (v1), https://arxiv.org/abs/2207.03982. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.HardySpace.Disk
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Real.Pi.Irrational
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Archimedes Spiral Pole Geometry (`arXiv:2207.03982v1`)

Formalization of the Archimedes spiral parametrization, conjugate-symmetric pole selection,
winding-spacing identities, spiral covering of the complex plane and open unit disk, and analytic
monotonicity and asymptotic limit of consecutive squared pole distances from Sections 3.3 and 4.3
of `arXiv:2207.03982v1`, proved under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2207.03982».spiralPoint`, `Papers.«arxiv-2207.03982».spiralConst`,
  `Papers.«arxiv-2207.03982».spiralAngle`, `Papers.«arxiv-2207.03982».spiralRadius`,
  `Papers.«arxiv-2207.03982».spiralPole`, `Papers.«arxiv-2207.03982».spiralPairDistSq`
  (with `*_def` equations and algebraic/positivity identities).
- `Papers.«arxiv-2207.03982».norm_spiralPoint`, `Papers.«arxiv-2207.03982».spiralPole_neg`,
  `Papers.«arxiv-2207.03982».norm_spiralPole`,
  `Papers.«arxiv-2207.03982».spiralPole_mem_openUnitDisk`,
  `Papers.«arxiv-2207.03982».spiralPole_injOn`: norm, conjugation symmetry, unit-disk membership,
  and injectivity on nonzero indices via irrationality of $\pi$.
- `Papers.«arxiv-2207.03982».dist_spiralPoint_add_two_pi`,
  `Papers.«arxiv-2207.03982».exists_spiralPoint_dist_lt`: constant $2\pi c$ winding spacing and
  radial-ray spiral approximation within $2\pi c$.
- `Papers.«arxiv-2207.03982».tendsto_spiralPairDistSq_atTop`,
  `Papers.«arxiv-2207.03982».strictMonoOn_spiralPairDistSq`,
  `Papers.«arxiv-2207.03982».spiralPairDistSq_lt`,
  `Papers.«arxiv-2207.03982».dist_spiralPole_succ_sq`: strict monotonicity of the continuous
  squared consecutive-pole distance function on $[1, \infty)$ toward $(2\pi c_m)^2$.
-/

public section

noncomputable section

open Filter Topology

namespace Papers.arxiv_2207_03982

/-! ### Definitions and Basic API -/

section DefinitionsAndAPI

/-- Point on the Archimedes spiral $r = c\theta$ at angle $\theta \in \mathbb{R}$. -/
def spiralPoint (c θ : ℝ) : ℂ := ((c * θ : ℝ) : ℂ) * Complex.exp (Complex.I * (θ : ℂ))
/-- Defining equation for `spiralPoint`. -/
theorem spiralPoint_def (c θ : ℝ) :
    spiralPoint c θ = ((c * θ : ℝ) : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) := by rfl

/-- Spiral scale constant $c_m = \frac{1}{2\sqrt{\pi (m/2 + 1)}}$ for $m \in \mathbb{N}$. -/
def spiralConst (m : ℕ) : ℝ := 1 / (2 * Real.sqrt (Real.pi * ((m : ℝ) / 2 + 1)))
/-- Defining equation for `spiralConst`. -/
theorem spiralConst_def (m : ℕ) :
    spiralConst m = 1 / (2 * Real.sqrt (Real.pi * ((m : ℝ) / 2 + 1))) := by rfl

/-- Spiral angle $\theta_k = 2\sqrt{\pi k}$ for index $k \in \mathbb{N}$. -/
def spiralAngle (k : ℕ) : ℝ := 2 * Real.sqrt (Real.pi * k)
/-- Defining equation for `spiralAngle`. -/
theorem spiralAngle_def (k : ℕ) : spiralAngle k = 2 * Real.sqrt (Real.pi * k) := by rfl

/-- Spiral radius $r_k = \sqrt{\frac{k}{m/2 + 1}}$ for parameter $m$ and index $k$. -/
def spiralRadius (m k : ℕ) : ℝ := Real.sqrt ((k : ℝ) / ((m : ℝ) / 2 + 1))
/-- Defining equation for `spiralRadius`. -/
theorem spiralRadius_def (m k : ℕ) :
    spiralRadius m k = Real.sqrt ((k : ℝ) / ((m : ℝ) / 2 + 1)) := by rfl

/-- Conjugate-symmetric Archimedes spiral pole $p_k$ for $k \in \mathbb{Z}$. -/
def spiralPole (m : ℕ) (k : ℤ) : ℂ :=
  if 0 ≤ k then spiralPoint (spiralConst m) (spiralAngle k.natAbs)
  else star (spiralPoint (spiralConst m) (spiralAngle k.natAbs))
/-- Defining equation for `spiralPole`. -/
theorem spiralPole_def (m : ℕ) (k : ℤ) :
    spiralPole m k = if 0 ≤ k then spiralPoint (spiralConst m) (spiralAngle k.natAbs)
      else star (spiralPoint (spiralConst m) (spiralAngle k.natAbs)) := by rfl

/-- Continuous extension $g(x)$ of the squared consecutive-pole distance $d(p_k, p_{k+1})^2$ for
$x \ge 1$. -/
def spiralPairDistSq (m : ℕ) (x : ℝ) : ℝ :=
  (1 / ((m : ℝ) / 2 + 1)) * (2 * x + 1 - 2 * Real.sqrt (x * (x + 1)) *
    Real.cos (2 * Real.sqrt Real.pi * (Real.sqrt (x + 1) - Real.sqrt x)))
/-- Defining equation for `spiralPairDistSq`. -/
theorem spiralPairDistSq_def (m : ℕ) (x : ℝ) :
    spiralPairDistSq m x = (1 / ((m : ℝ) / 2 + 1)) * (2 * x + 1 -
      2 * Real.sqrt (x * (x + 1)) *
        Real.cos (2 * Real.sqrt Real.pi * (Real.sqrt (x + 1) - Real.sqrt x))) := by rfl

/-- The spiral scale constant $c_m$ is strictly positive for every $m \in \mathbb{N}$. -/
theorem spiralConst_pos (m : ℕ) : 0 < spiralConst m := by rw [spiralConst_def]; positivity

/-- The spiral angle $\theta_k$ is nonnegative for every $k \in \mathbb{N}$. -/
theorem spiralAngle_nonneg (k : ℕ) : 0 ≤ spiralAngle k := by rw [spiralAngle_def]; positivity

/-- The spiral angle $\theta_k$ is strictly positive whenever $k > 0$. -/
theorem spiralAngle_pos {k : ℕ} (hk : 0 < k) : 0 < spiralAngle k := by
  rw [spiralAngle_def]
  exact mul_pos two_pos (Real.sqrt_pos.mpr (mul_pos Real.pi_pos (Nat.cast_pos.mpr hk)))

/-- Product identity $c_m \theta_k = r_k$ relating spiral scale, angle, and radius. -/
theorem spiralConst_mul_spiralAngle (m k : ℕ) :
    spiralConst m * spiralAngle k = spiralRadius m k := by
  rw [spiralConst_def, spiralAngle_def, spiralRadius_def]
  have hm : (0 : ℝ) < (m : ℝ) / 2 + 1 := by positivity
  rw [Real.sqrt_mul Real.pi_pos.le, Real.sqrt_mul Real.pi_pos.le,
    Real.sqrt_div (Nat.cast_nonneg k)]
  field_simp [Real.sqrt_ne_zero'.mpr Real.pi_pos]

/-- Squared winding spacing $(2\pi c_m)^2 = \frac{\pi}{m/2 + 1}$. -/
theorem two_pi_mul_spiralConst_sq (m : ℕ) :
    (2 * Real.pi * spiralConst m) ^ 2 = Real.pi / ((m : ℝ) / 2 + 1) := by
  rw [spiralConst_def]
  have hm : (0 : ℝ) < (m : ℝ) / 2 + 1 := by positivity
  rw [mul_one_div, div_pow, mul_pow, mul_pow, Real.sq_sqrt (mul_nonneg Real.pi_pos.le hm.le)]
  field_simp [Real.pi_ne_zero]

/-- Modulus of a point on the Archimedes spiral $r = c\theta$. -/
@[simp, grind =]
theorem norm_spiralPoint (c θ : ℝ) : ‖spiralPoint c θ‖ = |c * θ| := by
  rw [spiralPoint_def, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm Complex.I,
    Complex.norm_exp_ofReal_mul_I, mul_one]

/-- Modulus of `spiralPoint c θ` when $c \ge 0$ and $\theta \ge 0$. -/
theorem norm_spiralPoint_of_nonneg {c θ : ℝ} (hc : 0 ≤ c) (hθ : 0 ≤ θ) :
    ‖spiralPoint c θ‖ = c * θ := by
  rw [norm_spiralPoint, abs_of_nonneg (mul_nonneg hc hθ)]

/-- Complex conjugate of a point on the Archimedes spiral $r = c\theta$. -/
theorem star_spiralPoint (c θ : ℝ) :
    star (spiralPoint c θ) = ((c * θ : ℝ) : ℂ) * Complex.exp (-Complex.I * (θ : ℂ)) := by
  rw [spiralPoint_def]
  change starRingEnd ℂ (((c * θ : ℝ) : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) = _
  rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, Complex.conj_I,
    Complex.conj_ofReal]

/-- Negating the pole index $k$ reflects `spiralPole m k` by complex conjugation. -/
@[simp, grind =]
theorem spiralPole_neg (m : ℕ) (k : ℤ) : spiralPole m (-k) = star (spiralPole m k) := by
  rcases lt_trichotomy k 0 with hk | rfl | hk
  · simp only [spiralPole_def, not_le.mpr hk, ↓reduceIte, neg_nonneg.mpr hk.le,
      Int.natAbs_neg, star_star]
  · simp [spiralPole_def, spiralAngle_def, spiralPoint_def]
  · simp only [spiralPole_def, hk.le, ↓reduceIte, not_le.mpr (neg_lt_zero.mpr hk), Int.natAbs_neg]

/-- Modulus of the spiral pole $p_k$ equals the spiral radius $r_{|k|}$. -/
@[simp, grind =]
theorem norm_spiralPole (m : ℕ) (k : ℤ) : ‖spiralPole m k‖ = spiralRadius m k.natAbs := by
  rw [spiralPole_def]; split_ifs
  · rw [norm_spiralPoint_of_nonneg (spiralConst_pos m).le (spiralAngle_nonneg _),
      spiralConst_mul_spiralAngle]
  · rw [norm_star, norm_spiralPoint_of_nonneg (spiralConst_pos m).le (spiralAngle_nonneg _),
      spiralConst_mul_spiralAngle]

/-- Every spiral pole with $|k| \le m / 2$ lies strictly inside the open unit disk. -/
theorem spiralPole_mem_openUnitDisk {m : ℕ} {k : ℤ} (hk : k.natAbs ≤ m / 2) :
    spiralPole m k ∈ Complex.openUnitDisk := by
  rw [Complex.mem_openUnitDisk_iff, norm_spiralPole, spiralRadius_def,
    Real.sqrt_lt' one_pos, one_pow, div_lt_one (by positivity)]
  have hle : (k.natAbs : ℝ) ≤ ((m / 2 : ℕ) : ℝ) := Nat.cast_le.mpr hk
  have hdiv : 2 * ((m / 2 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.mul_div_le m 2
  linarith

private lemma spiralPoint_eq_star_self_false {c : ℝ} (hc : 0 < c) {n : ℕ} (hn : 0 < n)
    (hpt : spiralPoint c (spiralAngle n) = star (spiralPoint c (spiralAngle n))) : False := by
  rw [star_spiralPoint, spiralPoint_def] at hpt
  have hexp : Complex.exp (Complex.I * (spiralAngle n : ℂ)) =
      Complex.exp (-Complex.I * (spiralAngle n : ℂ)) :=
    mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (mul_pos hc (spiralAngle_pos hn)).ne') hpt
  have hexp1 : Complex.exp (Complex.I * ((2 * spiralAngle n : ℝ) : ℂ)) = 1 := by
    rw [show Complex.I * ((2 * spiralAngle n : ℝ) : ℂ) =
        Complex.I * (spiralAngle n : ℂ) + Complex.I * (spiralAngle n : ℂ) by push_cast; ring,
      Complex.exp_add]
    nth_rw 2 [hexp]
    rw [← Complex.exp_add, show Complex.I * (spiralAngle n : ℂ) +
      -Complex.I * (spiralAngle n : ℂ) = 0 by ring, Complex.exp_zero]
  obtain ⟨j, hj⟩ := Complex.exp_eq_one_iff.mp hexp1
  have hθ_eq : spiralAngle n = (j : ℝ) * Real.pi := by
    have him : 2 * spiralAngle n = (j : ℝ) * (2 * Real.pi) := by
      simpa [mul_comm, mul_assoc] using congrArg Complex.im hj
    linarith
  have hj_pos : 0 < j :=
    Int.cast_pos.mp (pos_of_mul_pos_left (hθ_eq ▸ spiralAngle_pos hn) Real.pi_pos.le)
  set q : ℕ := j.natAbs
  have hj_eq : j = (q : ℤ) := (Int.natAbs_of_nonneg hj_pos.le).symm
  have hj_cast : (j : ℝ) = (q : ℝ) := by exact_mod_cast hj_eq
  rw [spiralAngle_def, hj_cast] at hθ_eq
  have hsq_pi : 4 * (Real.pi * (n : ℝ)) = (q : ℝ) ^ 2 * Real.pi ^ 2 := by
    have h1 : (2 * Real.sqrt (Real.pi * (n : ℝ))) ^ 2 = ((q : ℝ) * Real.pi) ^ 2 := by rw [hθ_eq]
    rw [mul_pow, Real.sq_sqrt (mul_nonneg Real.pi_pos.le (Nat.cast_nonneg n)), mul_pow] at h1
    linarith
  have hdiv : Real.pi = (4 * (n : ℝ)) / (q : ℝ) ^ 2 :=
    (eq_div_iff (pow_ne_zero 2 (Nat.cast_ne_zero.mpr (Int.natAbs_pos.mpr hj_pos.ne').ne'))).mpr
      (mul_left_cancel₀ Real.pi_ne_zero (by linear_combination -hsq_pi))
  refine irrational_pi ⟨((4 * n : ℕ) : ℚ) / ((q ^ 2 : ℕ) : ℚ), ?_⟩
  push_cast; exact hdiv.symm

/-- The spiral pole map $k \mapsto p_k$ is injective on nonzero integers
$\{k \in \mathbb{Z} : k \ne 0\}$. -/
theorem spiralPole_injOn (m : ℕ) : Set.InjOn (spiralPole m) {k : ℤ | k ≠ 0} := by
  intro k₁ _ k₂ hk₂ heq
  have hk₂' : k₂ ≠ 0 := hk₂
  have hnorm : ‖spiralPole m k₁‖ = ‖spiralPole m k₂‖ := congrArg norm heq
  rw [norm_spiralPole, norm_spiralPole, spiralRadius_def, spiralRadius_def] at hnorm
  have h1 : 0 ≤ (k₁.natAbs : ℝ) / ((m : ℝ) / 2 + 1) := by positivity
  have h2 : 0 ≤ (k₂.natAbs : ℝ) / ((m : ℝ) / 2 + 1) := by positivity
  have hsq : (k₁.natAbs : ℝ) / ((m : ℝ) / 2 + 1) = (k₂.natAbs : ℝ) / ((m : ℝ) / 2 + 1) := by
    rw [← Real.sq_sqrt h1, hnorm, Real.sq_sqrt h2]
  have habs : k₁.natAbs = k₂.natAbs :=
    Nat.cast_injective ((div_left_inj₀ (by positivity : (m : ℝ) / 2 + 1 ≠ 0)).mp hsq)
  by_contra hne
  have hneg : k₁ = -k₂ := (Int.natAbs_eq_natAbs_iff.mp habs).resolve_left hne
  have hself : spiralPole m k₂ = star (spiralPole m k₂) := by
    calc spiralPole m k₂ = spiralPole m k₁ := heq.symm
      _ = spiralPole m (-k₂) := by rw [hneg]
      _ = star (spiralPole m k₂) := spiralPole_neg m k₂
  have hpt : spiralPoint (spiralConst m) (spiralAngle k₂.natAbs) =
      star (spiralPoint (spiralConst m) (spiralAngle k₂.natAbs)) := by
    rcases le_or_gt 0 k₂ with hk2_pos | hk2_neg
    · simp only [spiralPole_def, hk2_pos, ↓reduceIte] at hself; exact hself
    · simp only [spiralPole_def, not_le.mpr hk2_neg, ↓reduceIte] at hself; exact star_inj.mp hself
  exact spiralPoint_eq_star_self_false (spiralConst_pos m) (Int.natAbs_pos.mpr hk₂') hpt

end DefinitionsAndAPI

/-! ### Winding Spacing and Spiral Covering -/

section WindingAndCovering

/-- Polar law-of-cosines formula for the squared Euclidean distance between two points on the
Archimedes spiral $r = c\theta$. -/
theorem dist_spiralPoint_sq (c θ₁ θ₂ : ℝ) :
    dist (spiralPoint c θ₁) (spiralPoint c θ₂) ^ 2 =
      c ^ 2 * (θ₁ ^ 2 + θ₂ ^ 2 - 2 * θ₁ * θ₂ * Real.cos (θ₁ - θ₂)) := by
  rw [dist_eq_norm, ← Complex.normSq_eq_norm_sq]
  simp only [spiralPoint_def, mul_comm Complex.I, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, sub_zero,
    zero_mul, add_zero]
  rw [Real.cos_sub θ₁ θ₂]
  linear_combination (c ^ 2 * θ₁ ^ 2) * Real.cos_sq_add_sin_sq θ₁ +
    (c ^ 2 * θ₂ ^ 2) * Real.cos_sq_add_sin_sq θ₂

/-- Constant $2\pi c$ spacing between successive windings of the Archimedes spiral $r = c\theta$
for $c > 0$. -/
theorem dist_spiralPoint_add_two_pi {c : ℝ} (hc : 0 < c) (θ₁ : ℝ) :
    dist (spiralPoint c θ₁) (spiralPoint c (θ₁ + 2 * Real.pi)) = 2 * Real.pi * c := by
  have hsq : dist (spiralPoint c θ₁) (spiralPoint c (θ₁ + 2 * Real.pi)) ^ 2 =
      (2 * Real.pi * c) ^ 2 := by
    rw [dist_spiralPoint_sq, show θ₁ - (θ₁ + 2 * Real.pi) = -(2 * Real.pi) by ring,
      Real.cos_neg, Real.cos_two_pi]; ring
  rw [← Real.sqrt_sq dist_nonneg, hsq, Real.sqrt_sq (by positivity)]

/-- Every complex number $z \in \mathbb{C}$ lies within distance $2\pi c$ of a point on the
Archimedes spiral $r = c\theta$ ($\theta \ge 0$) with modulus at most $\|z\|$. -/
theorem exists_spiralPoint_dist_lt {c : ℝ} (hc : 0 < c) (z : ℂ) :
    ∃ θ : ℝ, 0 ≤ θ ∧ ‖spiralPoint c θ‖ ≤ ‖z‖ ∧ dist z (spiralPoint c θ) < 2 * Real.pi * c := by
  by_cases hr : ‖z‖ < 2 * Real.pi * c
  · exact ⟨0, le_rfl, by simp [spiralPoint_def], by simpa [spiralPoint_def] using hr⟩
  · push Not at hr
    set α : ℝ := if 0 ≤ Complex.arg z then Complex.arg z else Complex.arg z + 2 * Real.pi
    have hα : 0 ≤ α ∧ α < 2 * Real.pi := by
      dsimp only [α]; split_ifs with h <;> constructor <;>
        linarith [Complex.neg_pi_lt_arg z, Complex.arg_le_pi z, Real.pi_pos]
    have hexp_α : Complex.exp (Complex.I * (α : ℂ)) =
        Complex.exp ((Complex.arg z : ℂ) * Complex.I) := by
      dsimp only [α]; split_ifs
      · rw [mul_comm]
      · rw [show Complex.I * ((Complex.arg z + 2 * Real.pi : ℝ) : ℂ) =
            (Complex.arg z : ℂ) * Complex.I + 2 * Real.pi * Complex.I by push_cast; ring,
          Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    have h2pic : 0 < 2 * Real.pi * c := by positivity
    set t : ℝ := (‖z‖ - c * α) / (2 * Real.pi * c)
    have ht0 : 0 ≤ t := div_nonneg (by nlinarith) h2pic.le
    set n : ℕ := Nat.floor t
    set θ : ℝ := α + 2 * Real.pi * (n : ℝ)
    have hθ0 : 0 ≤ θ := add_nonneg hα.1 (mul_nonneg Real.two_pi_pos.le (Nat.cast_nonneg n))
    have hcθ_le : c * θ ≤ ‖z‖ := by
      have hmul := (le_div_iff₀' h2pic).mp (Nat.floor_le ht0); dsimp only [θ]; linarith
    have hsub_lt : ‖z‖ - c * θ < 2 * Real.pi * c := by
      have hmul := (div_lt_iff₀' h2pic).mp (Nat.lt_floor_add_one t); dsimp only [θ]; linarith
    have hexp_θ : Complex.exp (Complex.I * (θ : ℂ)) = Complex.exp (Complex.I * (α : ℂ)) := by
      dsimp only [θ]
      rw [show Complex.I * ((α + 2 * Real.pi * (n : ℝ) : ℝ) : ℂ) =
          Complex.I * (α : ℂ) + (n : ℕ) * (2 * Real.pi * Complex.I) by push_cast; ring,
        Complex.exp_add, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow, mul_one]
    refine ⟨θ, hθ0, (norm_spiralPoint_of_nonneg hc.le hθ0).symm ▸ hcθ_le, ?_⟩
    rw [dist_eq_norm, show z = ((‖z‖ : ℝ) : ℂ) * Complex.exp (Complex.I * (α : ℂ)) by
        rw [hexp_α, Complex.norm_mul_exp_arg_mul_I], spiralPoint_def, hexp_θ, ← sub_mul,
      ← Complex.ofReal_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr hcθ_le), mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I,
      mul_one]
    exact hsub_lt

end WindingAndCovering

/-! ### Monotonicity and Limit of Consecutive Pole Distance -/

section PairDistMonotonicity

private def spiralCore (x : ℝ) : ℝ :=
  2 * x + 1 - 2 * Real.sqrt (x * (x + 1)) *
    Real.cos (2 * Real.sqrt Real.pi * (Real.sqrt (x + 1) - Real.sqrt x))

private lemma spiralPairDistSq_eq_mul_spiralCore (m : ℕ) (x : ℝ) :
    spiralPairDistSq m x = (1 / ((m : ℝ) / 2 + 1)) * spiralCore x := rfl

/-- Scaling relation expressing `spiralPairDistSq m x` as `spiralPairDistSq 0 x` divided by
$m / 2 + 1$. -/
theorem spiralPairDistSq_eq_div (m : ℕ) (x : ℝ) :
    spiralPairDistSq m x = spiralPairDistSq 0 x / ((m : ℝ) / 2 + 1) := by
  rw [spiralPairDistSq_def, spiralPairDistSq_def]; push_cast; ring

private lemma tendsto_spiralCore_atTop : Tendsto spiralCore atTop (𝓝 Real.pi) := by
  let a : ℝ → ℝ := fun x ↦ 2 * Real.sqrt Real.pi * (Real.sqrt (x + 1) - Real.sqrt x)
  have hden_atTop : Tendsto (fun x : ℝ ↦ Real.sqrt (x + 1) + Real.sqrt x) atTop atTop :=
    tendsto_atTop_mono (fun x ↦ le_add_of_nonneg_left (Real.sqrt_nonneg (x + 1)))
      Real.tendsto_sqrt_atTop
  have ha_eq : ∀ᶠ x : ℝ in atTop,
      a x = 2 * Real.sqrt Real.pi / (Real.sqrt (x + 1) + Real.sqrt x) := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    have hdiff : (Real.sqrt (x + 1) - Real.sqrt x) * (Real.sqrt (x + 1) + Real.sqrt x) = 1 := by
      nlinarith [Real.sq_sqrt (by linarith : 0 ≤ x + 1), Real.sq_sqrt hx]
    dsimp only [a]; field_simp [(by positivity : Real.sqrt (x + 1) + Real.sqrt x ≠ 0)]; linarith
  have ha_pos : ∀ᶠ x : ℝ in atTop, 0 < a x / 2 := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    have := Real.sqrt_lt_sqrt hx (by linarith : x < x + 1)
    have := Real.sqrt_pos.mpr Real.pi_pos
    dsimp only [a]; nlinarith
  have ha_tendsto : Tendsto (fun x : ℝ ↦ a x / 2) atTop (𝓝[≠] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ha_pos.mono fun x hx ↦ hx.ne'⟩
    have h0 : Tendsto (fun x : ℝ ↦ Real.sqrt Real.pi * (1 / (Real.sqrt (x + 1) + Real.sqrt x)))
        atTop (𝓝 (Real.sqrt Real.pi * 0)) :=
      tendsto_const_nhds.mul (tendsto_const_nhds.div_atTop hden_atTop)
    rw [mul_zero] at h0
    exact h0.congr' (ha_eq.mono fun x hx ↦ by dsimp only; rw [hx]; ring)
  have hsinc_sq : Tendsto (fun x : ℝ ↦ (Real.sin (a x / 2) / (a x / 2)) ^ 2) atTop (𝓝 1) := by
    simpa only [Function.comp_def, one_pow] using
      (Real.tendsto_sin_div_nhdsNE_zero.comp ha_tendsto).pow 2
  have hinv_x : Tendsto (fun x : ℝ ↦ 1 + 1 / x) atTop (𝓝 (1 + 0)) :=
    (tendsto_const_nhds (x := (1 : ℝ))).add
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_id)
  rw [add_zero] at hinv_x
  have hcoef : Tendsto (fun x : ℝ ↦ 4 * Real.sqrt (x * (x + 1)) * (a x / 2) ^ 2)
      atTop (𝓝 Real.pi) := by
    have hlim : Tendsto (fun x : ℝ ↦
        4 * Real.pi * Real.sqrt (1 + 1 / x) / (Real.sqrt (1 + 1 / x) + 1) ^ 2)
        atTop (𝓝 (4 * Real.pi * Real.sqrt 1 / (Real.sqrt 1 + 1) ^ 2)) :=
      (tendsto_const_nhds.mul hinv_x.sqrt).div
        ((hinv_x.sqrt.add tendsto_const_nhds).pow 2) (by rw [Real.sqrt_one]; norm_num)
    rw [show 4 * Real.pi * Real.sqrt 1 / (Real.sqrt 1 + 1) ^ 2 = Real.pi by
      rw [Real.sqrt_one]; ring] at hlim
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ), ha_eq] with x hx hax
    have hx0 : 0 < x := by linarith
    rw [hax, show Real.sqrt (x * (x + 1)) = x * Real.sqrt (1 + 1 / x) by
        rw [show x * (x + 1) = x ^ 2 * (1 + 1 / x) by field_simp [hx0.ne'],
          Real.sqrt_mul (sq_nonneg x), Real.sqrt_sq hx0.le],
      show Real.sqrt (x + 1) + Real.sqrt x = Real.sqrt x * (Real.sqrt (1 + 1 / x) + 1) by
        rw [show x + 1 = x * (1 + 1 / x) by field_simp [hx0.ne'], Real.sqrt_mul hx0.le]; ring,
      div_pow, div_pow, mul_pow, mul_pow, Real.sq_sqrt Real.pi_pos.le, Real.sq_sqrt hx0.le]
    field_simp [hx0.ne', (by positivity : Real.sqrt (1 + 1 / x) + 1 ≠ 0)]
  have hfirst : Tendsto (fun x : ℝ ↦ (Real.sqrt (x + 1) - Real.sqrt x) ^ 2) atTop (𝓝 0) := by
    have h1 := ((tendsto_nhdsWithin_iff.mp ha_tendsto).1.div_const (Real.sqrt Real.pi)).pow 2
    rw [zero_div, zero_pow two_ne_zero] at h1
    refine h1.congr' (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only [a]; field_simp [Real.sqrt_ne_zero'.mpr Real.pi_pos]
  have hsum := hfirst.add (hcoef.mul hsinc_sq)
  rw [zero_add, mul_one] at hsum
  refine hsum.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ), ha_pos] with x hx ha0
  have hcos : Real.cos (a x) = 1 - 2 * Real.sin (a x / 2) ^ 2 := by
    have h := Real.cos_two_mul (a x / 2); rw [show 2 * (a x / 2) = a x by ring] at h
    linarith [Real.sin_sq_add_cos_sq (a x / 2)]
  have hsqrt_sq : (Real.sqrt (x + 1) - Real.sqrt x) ^ 2 =
      2 * x + 1 - 2 * Real.sqrt (x * (x + 1)) := by
    calc (Real.sqrt (x + 1) - Real.sqrt x) ^ 2
        = Real.sqrt (x + 1) ^ 2 - 2 * (Real.sqrt x * Real.sqrt (x + 1)) +
            Real.sqrt x ^ 2 := by ring
      _ = 2 * x + 1 - 2 * Real.sqrt (x * (x + 1)) := by
            rw [Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith),
              ← Real.sqrt_mul (by linarith)]; ring
  dsimp only [spiralCore]
  change (Real.sqrt (x + 1) - Real.sqrt x) ^ 2 +
      (4 * Real.sqrt (x * (x + 1)) * (a x / 2) ^ 2) * (Real.sin (a x / 2) / (a x / 2)) ^ 2 =
    2 * x + 1 - 2 * Real.sqrt (x * (x + 1)) * Real.cos (a x)
  rw [hsqrt_sq, hcos, div_pow]; field_simp [(by linarith : a x ≠ 0)]; ring

/-- Limit of `spiralPairDistSq m x` as $x \to \infty$ is $(2\pi c_m)^2$. -/
theorem tendsto_spiralPairDistSq_atTop (m : ℕ) :
    Tendsto (spiralPairDistSq m) atTop (𝓝 ((2 * Real.pi * spiralConst m) ^ 2)) := by
  rw [two_pi_mul_spiralConst_sq]
  have h := (tendsto_const_nhds (x := 1 / ((m : ℝ) / 2 + 1))).mul tendsto_spiralCore_atTop
  rwa [one_div_mul_eq_div] at h

private lemma cos_le_taylor4 {t : ℝ} (ht : 0 ≤ t) :
    Real.cos t ≤ 1 - t ^ 2 / 2 + t ^ 4 / 24 := by
  let f : ℝ → ℝ := fun s ↦ (1 - s ^ 2 / 2 + s ^ 4 / 24) - Real.cos s
  have hderiv : ∀ s : ℝ, HasDerivAt f (Real.sin s - (s - s ^ 3 / 6)) s := fun s ↦ by
    have hp := ((hasDerivAt_const s 1).sub ((hasDerivAt_pow 2 s).div_const 2)).add
      ((hasDerivAt_pow 4 s).div_const 24)
    convert hp.sub (Real.hasDerivAt_cos s) using 1; ring
  have hmono : StrictMonoOn f (Set.Ici 0) :=
    strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici 0) (by fun_prop)
      (fun s _ ↦ (hderiv s).hasDerivWithinAt) fun s hs ↦ by
        rw [interior_Ici, Set.mem_Ioi] at hs; exact sub_pos.mpr (Real.sin_gt_sub_cube hs)
  rcases ht.eq_or_lt with rfl | ht_pos
  · simp
  · have hlt : f 0 < f t := hmono (by simp) ht ht_pos
    dsimp only [f] at hlt; norm_num at hlt; linarith

private lemma sin_le_taylor5 {t : ℝ} (ht : 0 ≤ t) :
    Real.sin t ≤ t - t ^ 3 / 6 + t ^ 5 / 120 := by
  let f : ℝ → ℝ := fun s ↦ (s - s ^ 3 / 6 + s ^ 5 / 120) - Real.sin s
  have hderiv : ∀ s : ℝ, HasDerivAt f ((1 - s ^ 2 / 2 + s ^ 4 / 24) - Real.cos s) s := fun s ↦ by
    have hp := ((hasDerivAt_id' s).sub ((hasDerivAt_pow 3 s).div_const 6)).add
      ((hasDerivAt_pow 5 s).div_const 120)
    convert hp.sub (Real.hasDerivAt_sin s) using 1; ring
  have hmono : MonotoneOn f (Set.Ici 0) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0) (by fun_prop)
      (fun s _ ↦ (hderiv s).hasDerivWithinAt) fun s hs ↦ by
        rw [interior_Ici, Set.mem_Ioi] at hs; exact sub_nonneg.mpr (cos_le_taylor4 hs.le)
  have hle : f 0 ≤ f t := hmono (by simp) ht ht
  dsimp only [f] at hle; norm_num at hle; linarith

private lemma hasDerivAt_spiralCore {x : ℝ} (hx : 0 < x) :
    HasDerivAt spiralCore
      (2 - ((2 * x + 1) / Real.sqrt (x * (x + 1))) *
        Real.cos (2 * Real.sqrt Real.pi * (Real.sqrt (x + 1) - Real.sqrt x)) -
        (2 * Real.sqrt Real.pi * (Real.sqrt (x + 1) - Real.sqrt x)) *
          Real.sin (2 * Real.sqrt Real.pi * (Real.sqrt (x + 1) - Real.sqrt x))) x := by
  have hx1 : 0 < x + 1 := by linarith
  have hsq1 := ((hasDerivAt_id' x).add (hasDerivAt_const x 1)).sqrt hx1.ne'
  have ha := (hsq1.sub ((hasDerivAt_id' x).sqrt hx.ne')).const_mul (2 * Real.sqrt Real.pi)
  have hprod_sq := ((hasDerivAt_id' x).mul ((hasDerivAt_id' x).add (hasDerivAt_const x 1))).sqrt
    (mul_pos hx hx1).ne'
  have hterm := (hprod_sq.const_mul 2).mul ha.cos
  have hlin := ((hasDerivAt_id' x).const_mul 2).add (hasDerivAt_const x 1)
  change HasDerivAt (fun t : ℝ ↦ 2 * t + 1 - 2 * Real.sqrt (t * (t + 1)) *
    Real.cos (2 * Real.sqrt Real.pi * (Real.sqrt (t + 1) - Real.sqrt t))) _ x
  convert hlin.sub hterm using 1
  dsimp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply]
  rw [Real.sqrt_mul hx.le (x + 1)]
  field_simp [Real.sqrt_ne_zero'.mpr hx, Real.sqrt_ne_zero'.mpr hx1]; ring

private lemma spiralCore_bracket_pos {u : ℝ} (hu0 : 0 < u) (hu_lt : u < 1 / 5) :
    0 < 4 * Real.pi ^ 2 / 3 * (1 - 3 * u ^ 2) - 4 + 8 * Real.pi * u -
      8 * Real.pi ^ 3 / 15 * u * (1 - u ^ 2) := by
  have hpi_lo : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hpi_hi : Real.pi < 16 / 5 := lt_trans Real.pi_lt_d2 (by norm_num)
  have hpi2 : (9 : ℝ) < Real.pi ^ 2 := by nlinarith
  have hpi3 : Real.pi ^ 3 < (16 / 5 : ℝ) ^ 3 := by nlinarith
  have hu2 : u ^ 2 < 1 / 25 := by nlinarith
  have hterm1 : (264 / 25 : ℝ) < 4 * Real.pi ^ 2 / 3 * (1 - 3 * u ^ 2) := by nlinarith
  have hterm2 : (0 : ℝ) < 8 * Real.pi * u := by positivity
  have hmul := mul_lt_mul hpi3 (by nlinarith [sq_nonneg u] : u * (1 - u ^ 2) ≤ 1 / 5)
    (by nlinarith : 0 < u * (1 - u ^ 2)) (by positivity)
  linarith

private lemma spiralCore_deriv_pos {x : ℝ} (hx : 1 ≤ x) :
    0 < 2 - ((2 * x + 1) / Real.sqrt (x * (x + 1))) *
      Real.cos (2 * Real.sqrt Real.pi * (Real.sqrt (x + 1) - Real.sqrt x)) -
      (2 * Real.sqrt Real.pi * (Real.sqrt (x + 1) - Real.sqrt x)) *
        Real.sin (2 * Real.sqrt Real.pi * (Real.sqrt (x + 1) - Real.sqrt x)) := by
  have hx0 : 0 < x := by linarith
  set z : ℝ := 1 / x
  have hz0 : 0 < z := one_div_pos.mpr hx0
  have hz1 : z ≤ 1 := div_le_one_of_le₀ hx hx0.le
  set s : ℝ := Real.sqrt (1 + z)
  have hs_sq : s ^ 2 = 1 + z := Real.sq_sqrt (by linarith)
  have hs_gt1 : 1 < s := Real.sqrt_one ▸ Real.sqrt_lt_sqrt zero_le_one (by linarith)
  have hs_lt : s < 3 / 2 := (Real.sqrt_lt' (by norm_num)).mpr (by linarith)
  set u : ℝ := (s - 1) / (s + 1)
  have hu0 : 0 < u := div_pos (by linarith) (by linarith)
  have hu_lt : u < 1 / 5 := (div_lt_div_iff₀ (by linarith) (by norm_num)).mpr (by linarith)
  have h1u2_pos : 0 < 1 - u ^ 2 := by nlinarith
  have hratio_eq : (2 * x + 1) / Real.sqrt (x * (x + 1)) = 2 * (1 + u ^ 2) / (1 - u ^ 2) := by
    have hsq_xx1 : Real.sqrt (x * (x + 1)) = x * s := by
      rw [show x * (x + 1) = x ^ 2 * (1 + z) by dsimp only [z]; field_simp [hx0.ne'],
        Real.sqrt_mul (sq_nonneg x), Real.sqrt_sq hx0.le]
    have h1 : 2 * (1 + u ^ 2) / (1 - u ^ 2) = (s ^ 2 + 1) / s := by
      dsimp only [u]; rw [div_eq_div_iff (by nlinarith) (by linarith : s ≠ 0)]
      field_simp [(by linarith : s + 1 ≠ 0)]; ring
    rw [hsq_xx1, h1, hs_sq]; dsimp only [z]; field_simp [hx0.ne', (by linarith : s ≠ 0)]; ring
  set t : ℝ := 2 * Real.sqrt Real.pi * (Real.sqrt (x + 1) - Real.sqrt x)
  have ht0 : 0 < t := mul_pos (by positivity) (sub_pos.mpr (Real.sqrt_lt_sqrt hx0.le (by linarith)))
  have ht_sq : t ^ 2 = 4 * Real.pi * u := by
    have hdiff : Real.sqrt (x + 1) - Real.sqrt x = (s - 1) / Real.sqrt z := by
      have h1 : Real.sqrt (x + 1) = Real.sqrt x * s := by
        rw [show x + 1 = x * (1 + z) by dsimp only [z]; field_simp [hx0.ne'], Real.sqrt_mul hx0.le]
      have h2 : Real.sqrt x * Real.sqrt z = 1 := by
        rw [← Real.sqrt_mul hx0.le, mul_one_div_cancel hx0.ne', Real.sqrt_one]
      field_simp [(Real.sqrt_ne_zero'.mpr hz0)]
      calc (Real.sqrt (x + 1) - Real.sqrt x) * Real.sqrt z
          = (Real.sqrt x * Real.sqrt z) * (s - 1) := by rw [h1]; ring
        _ = s - 1 := by rw [h2, one_mul]
    dsimp only [t]
    rw [hdiff, mul_pow, mul_pow, div_pow, Real.sq_sqrt Real.pi_pos.le, Real.sq_sqrt hz0.le]
    have hzs : z = (s - 1) * (s + 1) := by linarith [hs_sq]
    dsimp only [u]; rw [hzs]; field_simp [(by linarith : s - 1 ≠ 0), (by linarith : s + 1 ≠ 0)]
    ring
  have h1 := mul_le_mul_of_nonneg_left (cos_le_taylor4 ht0.le) (by positivity : 0 ≤ 2 * (1 + u ^ 2))
  have h2 := mul_le_mul_of_nonneg_left (sin_le_taylor5 ht0.le)
    (by positivity : 0 ≤ (1 - u ^ 2) * t)
  have hpoly : 2 * (1 - u ^ 2) - 2 * (1 + u ^ 2) * (1 - t ^ 2 / 2 + t ^ 4 / 24) -
      (1 - u ^ 2) * t * (t - t ^ 3 / 6 + t ^ 5 / 120) =
      u ^ 2 * (4 * Real.pi ^ 2 / 3 * (1 - 3 * u ^ 2) - 4 + 8 * Real.pi * u -
        8 * Real.pi ^ 3 / 15 * u * (1 - u ^ 2)) := by
    calc 2 * (1 - u ^ 2) - 2 * (1 + u ^ 2) * (1 - t ^ 2 / 2 + t ^ 4 / 24) -
          (1 - u ^ 2) * t * (t - t ^ 3 / 6 + t ^ 5 / 120)
        = -4 * u ^ 2 + 2 * u ^ 2 * (t ^ 2) + (1 - 3 * u ^ 2) / 12 * (t ^ 2) ^ 2 -
            (1 - u ^ 2) / 120 * (t ^ 2) ^ 3 := by ring
      _ = u ^ 2 * (4 * Real.pi ^ 2 / 3 * (1 - 3 * u ^ 2) - 4 + 8 * Real.pi * u -
            8 * Real.pi ^ 3 / 15 * u * (1 - u ^ 2)) := by rw [ht_sq]; ring
  have hnum_pos : 0 < 2 * (1 - u ^ 2) - 2 * (1 + u ^ 2) * Real.cos t -
      (1 - u ^ 2) * t * Real.sin t :=
    by linarith [mul_pos (sq_pos_of_pos hu0) (spiralCore_bracket_pos hu0 hu_lt)]
  rw [hratio_eq]
  change 0 < 2 - (2 * (1 + u ^ 2) / (1 - u ^ 2)) * Real.cos t - t * Real.sin t
  rw [show 2 - (2 * (1 + u ^ 2) / (1 - u ^ 2)) * Real.cos t - t * Real.sin t =
      (2 * (1 - u ^ 2) - 2 * (1 + u ^ 2) * Real.cos t - (1 - u ^ 2) * t * Real.sin t) /
        (1 - u ^ 2) by field_simp [h1u2_pos.ne']]
  exact div_pos hnum_pos h1u2_pos

/-- The squared consecutive-pole distance function `spiralPairDistSq m` is strictly increasing on
$[1, \infty)$. -/
theorem strictMonoOn_spiralPairDistSq (m : ℕ) :
    StrictMonoOn (spiralPairDistSq m) (Set.Ici 1) := by
  suffices h : StrictMonoOn spiralCore (Set.Ici 1) by
    intro x hx y hy hxy
    rw [spiralPairDistSq_eq_mul_spiralCore, spiralPairDistSq_eq_mul_spiralCore]
    exact mul_lt_mul_of_pos_left (h hx hy hxy) (by positivity)
  refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici 1) ?_
    (fun x hx ↦ (hasDerivAt_spiralCore (by
      rw [interior_Ici, Set.mem_Ioi] at hx; linarith)).hasDerivWithinAt)
    (fun x hx ↦ spiralCore_deriv_pos (by
      rw [interior_Ici, Set.mem_Ioi] at hx; exact le_of_lt hx))
  refine ContinuousOn.sub (by fun_prop)
    (ContinuousOn.mul (ContinuousOn.const_mul (ContinuousOn.sqrt (by fun_prop)) 2)
      (Real.continuous_cos.comp_continuousOn (ContinuousOn.const_mul
        (ContinuousOn.sub (ContinuousOn.sqrt (by fun_prop)) (ContinuousOn.sqrt continuousOn_id))
        _)))

/-- For all $x \ge 1$, `spiralPairDistSq m x < (2 * Real.pi * spiralConst m) ^ 2`. -/
theorem spiralPairDistSq_lt (m : ℕ) {x : ℝ} (hx : 1 ≤ x) :
    spiralPairDistSq m x < (2 * Real.pi * spiralConst m) ^ 2 := by
  have hx1 : x + 1 ∈ Set.Ici (1 : ℝ) := by rw [Set.mem_Ici]; linarith
  have hle : spiralPairDistSq m (x + 1) ≤ (2 * Real.pi * spiralConst m) ^ 2 := by
    refine ge_of_tendsto (tendsto_spiralPairDistSq_atTop m) ?_
    filter_upwards [eventually_ge_atTop (x + 1)] with y hy
    exact (strictMonoOn_spiralPairDistSq m).monotoneOn hx1 (by rw [Set.mem_Ici]; linarith) hy
  exact lt_of_lt_of_le (strictMonoOn_spiralPairDistSq m hx hx1 (by linarith)) hle

/-- Squared Euclidean distance between consecutive nonnegative spiral poles $p_k$ and $p_{k+1}$
equals `spiralPairDistSq m k`. -/
theorem dist_spiralPole_succ_sq (m k : ℕ) :
    dist (spiralPole m k) (spiralPole m (k + 1)) ^ 2 = spiralPairDistSq m k := by
  have hpk : spiralPole m k = spiralPoint (spiralConst m) (spiralAngle k) := by
    simp [spiralPole_def]
  have hpk1 : spiralPole m (k + 1) = spiralPoint (spiralConst m) (spiralAngle (k + 1)) := by
    simp only [spiralPole_def, (by positivity : (0 : ℤ) ≤ (k : ℤ) + 1), ↓reduceIte,
      (by omega : ((k : ℤ) + 1).natAbs = k + 1)]
  rw [hpk, hpk1, dist_spiralPoint_sq, spiralPairDistSq_def]
  have hm : (0 : ℝ) < (m : ℝ) / 2 + 1 := by positivity
  have h1 : (spiralConst m * spiralAngle k) ^ 2 = (k : ℝ) / ((m : ℝ) / 2 + 1) := by
    rw [spiralConst_mul_spiralAngle, spiralRadius_def, Real.sq_sqrt (by positivity)]
  have h2 : (spiralConst m * spiralAngle (k + 1)) ^ 2 = ((k : ℝ) + 1) / ((m : ℝ) / 2 + 1) := by
    rw [spiralConst_mul_spiralAngle, spiralRadius_def, Real.sq_sqrt (by positivity)]
    push_cast; ring
  have h12 : spiralConst m ^ 2 * (2 * spiralAngle k * spiralAngle (k + 1)) =
      2 * Real.sqrt ((k : ℝ) * ((k : ℝ) + 1)) / ((m : ℝ) / 2 + 1) := by
    rw [show spiralConst m ^ 2 * (2 * spiralAngle k * spiralAngle (k + 1)) =
        2 * ((spiralConst m * spiralAngle k) * (spiralConst m * spiralAngle (k + 1))) by ring,
      spiralConst_mul_spiralAngle, spiralConst_mul_spiralAngle, spiralRadius_def, spiralRadius_def,
      ← Real.sqrt_mul (by positivity),
      show ((k : ℝ) / ((m : ℝ) / 2 + 1)) * (((k + 1 : ℕ) : ℝ) / ((m : ℝ) / 2 + 1)) =
        ((k : ℝ) * ((k : ℝ) + 1)) / ((m : ℝ) / 2 + 1) ^ 2 by push_cast; field_simp [hm.ne'],
      Real.sqrt_div (by positivity), Real.sqrt_sq hm.le]
    ring
  have hcos : Real.cos (spiralAngle k - spiralAngle (k + 1)) =
      Real.cos (2 * Real.sqrt Real.pi * (Real.sqrt ((k : ℝ) + 1) - Real.sqrt (k : ℝ))) := by
    rw [← Real.cos_neg, neg_sub, spiralAngle_def, spiralAngle_def,
      Real.sqrt_mul Real.pi_pos.le, Real.sqrt_mul Real.pi_pos.le]; push_cast; ring_nf
  calc spiralConst m ^ 2 * (spiralAngle k ^ 2 + spiralAngle (k + 1) ^ 2 -
        2 * spiralAngle k * spiralAngle (k + 1) * Real.cos (spiralAngle k - spiralAngle (k + 1)))
      = (spiralConst m * spiralAngle k) ^ 2 + (spiralConst m * spiralAngle (k + 1)) ^ 2 -
          spiralConst m ^ 2 * (2 * spiralAngle k * spiralAngle (k + 1)) *
            Real.cos (spiralAngle k - spiralAngle (k + 1)) := by ring
    _ = (1 / ((m : ℝ) / 2 + 1)) * (2 * (k : ℝ) + 1 - 2 * Real.sqrt ((k : ℝ) * ((k : ℝ) + 1)) *
          Real.cos (2 * Real.sqrt Real.pi *
            (Real.sqrt ((k : ℝ) + 1) - Real.sqrt (k : ℝ)))) := by rw [h1, h2, h12, hcos]; ring

end PairDistMonotonicity

end Papers.arxiv_2207_03982
