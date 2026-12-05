module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xh. Z. Krasniqi, P. Kórus, B. Szal,
   "Approximation by double second type delayed arithmetic mean of periodic functions in
   $H_{p}^{(\omega, \omega)}$ space", arXiv:2203.01989, https://arxiv.org/abs/2203.01989.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Definitions for Double Delayed Arithmetic Means in Generalized Hölder Spaces

Canonical definitions for the periodic $L^p(\mathbb{T}^2)$ space, moduli of continuity,
generalized Hölder spaces $H_p^{(\omega_1, \omega_2)}$, Lipschitz and Hölder classes
$\mathrm{Lip}(\omega_1, \omega_2, p)$, $\mathrm{Lip}(\alpha, \beta, p)$, $H_{(\alpha, \beta)}$,
weighted spaces $W(L^p((-\pi, \pi)^2); \beta_1, \beta_2)$ and
$H_{p; \beta_1, \beta_2}^{(\omega_1, \omega_2)}$, double Fourier partial sums, double Cesàro and
delayed arithmetic means, Fejér and delayed kernels, and error differences.

## Main declarations

* `T2`, `haarT2`, `mkT2`, `periodicLift2D`, `lpNorm2D`, `shift2D`, `shiftDiff2D`: canonical 2-torus
  `(AddCircle (2 * π)) × (AddCircle (2 * π))` with normalized Haar probability measure and $L^p$
  norm.
* `ModulusOfContinuity`, `ModulusOfContinuity.pow`, `ModulusOfContinuity.ofIccTwoPi`: moduli of
  continuity and scaling bounds.
* `holderModulusSeminorm`, `holderModulusNorm`, `MemGeneralizedHolder`, `integralModulus`,
  `InLipModulus`, `InLipExp`, `InHolderClass`, `holderClassNorm`: generalized Hölder and Lipschitz
  function spaces.
* `weight2D`, `weightedLpNorm2D`, `weightedHolderSeminorm`, `weightedHolderNorm`,
  `MemWeightedGeneralizedHolder`: weighted generalized Hölder spaces.
* `fourierLambda`, `fourierCoeffA`, `fourierCoeffB`, `fourierCoeffC`, `fourierCoeffD`,
  `doubleFourierPartialSum`, `doubleCesaroMean`, `doubleDelayedMean`, `doubleFejerKernel`,
  `secondDelayedKernel`, `evenDelayedKernel`, `phiDiff`, `HShiftDiff`, `approxErr`,
  `evenApproxErr`: double Fourier series, delayed arithmetic means, kernels, and differences.

## Source correspondence

Corresponds to Sections 2 and 4 of `arXiv:2203.01989` (lines 100–364 and 1892–1935).

## Formalization Notes

At line 1895 of `arXiv:2203.01989`, the outer exponent in the definition of
`‖f‖_{p; β₁, β₂}` is printed as `p` rather than `1 / p`; `weightedLpNorm2D` uses the intended
`1 / p` exponent for `1 ≤ p < ∞`.
-/

public section

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Real

namespace Papers.arxiv_2203_01989

/-! ### 1. Periodic Torus Carrier `T2` and $L^p$ Norm -/

/-- The 2-torus `(ℝ / 2πℤ) × (ℝ / 2πℤ)` modeling $2\pi$-periodic functions in each variable. -/
abbrev T2 : Type := AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi)

/-- Positivity fact for `2 * π`, used for normalized Haar measure on `AddCircle (2 * π)`. -/
scoped instance instFactTwoPiPos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

/-- Normalized Haar probability measure on `T2`, matching `(2π)⁻² ∫₀^{2π} ∫₀^{2π} · dx dy`. -/
def haarT2 : Measure T2 := AddCircle.haarAddCircle.prod AddCircle.haarAddCircle

theorem haarT2_def : haarT2 = AddCircle.haarAddCircle.prod AddCircle.haarAddCircle := by rfl

instance instIsProbabilityMeasureHaarT2 : IsProbabilityMeasure haarT2 := by
  dsimp [haarT2]; infer_instance

instance instIsAddRightInvariantHaarT2 : haarT2.IsAddRightInvariant := by
  dsimp [haarT2]; infer_instance

instance instIsAddLeftInvariantHaarT2 : haarT2.IsAddLeftInvariant := by
  dsimp [haarT2]; infer_instance

/-- Coerce a real pair `(t₁, t₂)` to the 2-torus `T2`. -/
def mkT2 (t₁ t₂ : ℝ) : T2 := ((t₁ : AddCircle (2 * Real.pi)), (t₂ : AddCircle (2 * Real.pi)))

theorem mkT2_def (t₁ t₂ : ℝ) :
    mkT2 t₁ t₂ = ((t₁ : AddCircle (2 * Real.pi)), (t₂ : AddCircle (2 * Real.pi))) := by rfl

@[simp] theorem mkT2_fst (t₁ t₂ : ℝ) : (mkT2 t₁ t₂).1 = (t₁ : AddCircle (2 * Real.pi)) := by rfl

@[simp] theorem mkT2_snd (t₁ t₂ : ℝ) : (mkT2 t₁ t₂).2 = (t₂ : AddCircle (2 * Real.pi)) := by rfl

@[simp] theorem mkT2_zero : mkT2 0 0 = (0 : T2) := by rfl

@[simp] theorem mkT2_add (t₁ t₂ s₁ s₂ : ℝ) :
    mkT2 (t₁ + s₁) (t₂ + s₂) = mkT2 t₁ t₂ + mkT2 s₁ s₂ := by rfl

@[simp] theorem mkT2_sub (t₁ t₂ s₁ s₂ : ℝ) :
    mkT2 (t₁ - s₁) (t₂ - s₂) = mkT2 t₁ t₂ - mkT2 s₁ s₂ := by rfl

@[simp] theorem mkT2_neg (t₁ t₂ : ℝ) : mkT2 (-t₁) (-t₂) = -mkT2 t₁ t₂ := by rfl

/-- Lift a function `f : ℝ → ℝ → ℝ` that is $2\pi$-periodic in each argument to `T2 → ℝ`. -/
def periodicLift2D (f : ℝ → ℝ → ℝ)
    (hx : ∀ x y, f (x + 2 * Real.pi) y = f x y)
    (hy : ∀ x y, f x (y + 2 * Real.pi) = f x y) (z : T2) : ℝ :=
  Function.Periodic.lift
    (show Function.Periodic
        (fun x ↦ Function.Periodic.lift (show Function.Periodic (f x) (2 * Real.pi) from hy x)
          z.2) (2 * Real.pi) from
      fun x ↦ by
        induction z.2 using QuotientAddGroup.induction_on with
        | _ y =>
          dsimp only
          rw [Function.Periodic.lift_coe, Function.Periodic.lift_coe, hx x y]) z.1

@[simp] theorem periodicLift2D_mkT2 (f : ℝ → ℝ → ℝ)
    (hx : ∀ x y, f (x + 2 * Real.pi) y = f x y)
    (hy : ∀ x y, f x (y + 2 * Real.pi) = f x y) (x y : ℝ) :
    periodicLift2D f hx hy (mkT2 x y) = f x y := by
  simp [periodicLift2D, mkT2, Function.Periodic.lift_coe]

/-- The $L^p(\mathbb{T}^2)$ norm `‖f‖_p` for `1 ≤ p ≤ ∞` on normalized Haar measure `haarT2`. -/
def lpNorm2D (f : T2 → ℝ) (p : ℝ≥0∞) : ℝ := (eLpNorm f p haarT2).toReal

theorem lpNorm2D_def (f : T2 → ℝ) (p : ℝ≥0∞) :
    lpNorm2D f p = (eLpNorm f p haarT2).toReal := by rfl

@[simp] theorem lpNorm2D_zero (p : ℝ≥0∞) : lpNorm2D (0 : T2 → ℝ) p = 0 := by
  simp [lpNorm2D]

theorem lpNorm2D_nonneg (f : T2 → ℝ) (p : ℝ≥0∞) : 0 ≤ lpNorm2D f p := ENNReal.toReal_nonneg

@[simp] theorem lpNorm2D_neg (f : T2 → ℝ) (p : ℝ≥0∞) : lpNorm2D (-f) p = lpNorm2D f p := by
  simp [lpNorm2D]

theorem lpNorm2D_const_mul (c : ℝ) (f : T2 → ℝ) (p : ℝ≥0∞) :
    lpNorm2D (fun z ↦ c * f z) p = |c| * lpNorm2D f p := by
  rw [lpNorm2D_def, lpNorm2D_def]
  have hsmul : (fun z ↦ c * f z) = c • f := rfl
  rw [hsmul, eLpNorm_const_smul, ENNReal.toReal_mul, Real.eNorm_eq_ofReal_abs,
    ENNReal.toReal_ofReal (abs_nonneg c)]

/-- Translation of `f : T2 → ℝ` by `(t₁, t₂) : ℝ × ℝ`. -/
def shift2D (t₁ t₂ : ℝ) (f : T2 → ℝ) (z : T2) : ℝ := f (z + mkT2 t₁ t₂)

theorem shift2D_def (t₁ t₂ : ℝ) (f : T2 → ℝ) :
    shift2D t₁ t₂ f = fun z ↦ f (z + mkT2 t₁ t₂) := by rfl

@[simp] theorem shift2D_apply (t₁ t₂ : ℝ) (f : T2 → ℝ) (z : T2) :
    shift2D t₁ t₂ f z = f (z + mkT2 t₁ t₂) := by rfl

/-- Translation difference `z ↦ f (z + (t₁, t₂)) - f z`. -/
def shiftDiff2D (t₁ t₂ : ℝ) (f : T2 → ℝ) (z : T2) : ℝ := f (z + mkT2 t₁ t₂) - f z

theorem shiftDiff2D_def (t₁ t₂ : ℝ) (f : T2 → ℝ) :
    shiftDiff2D t₁ t₂ f = fun z ↦ f (z + mkT2 t₁ t₂) - f z := by rfl

@[simp] theorem shiftDiff2D_apply (t₁ t₂ : ℝ) (f : T2 → ℝ) (z : T2) :
    shiftDiff2D t₁ t₂ f z = f (z + mkT2 t₁ t₂) - f z := by rfl

theorem lpNorm2D_shift2D (t₁ t₂ : ℝ) {f : T2 → ℝ} (hf : AEStronglyMeasurable f haarT2)
    (p : ℝ≥0∞) : lpNorm2D (shift2D t₁ t₂ f) p = lpNorm2D f p := by
  rw [lpNorm2D_def, lpNorm2D_def, shift2D_def]
  congr 1
  exact eLpNorm_comp_measurePreserving hf (measurePreserving_add_right haarT2 (mkT2 t₁ t₂))

theorem lpNorm2D_add_le {f g : T2 → ℝ} {p : ℝ≥0∞} (hp : 1 ≤ p)
    (hf : MemLp f p haarT2) (hg : MemLp g p haarT2) :
    lpNorm2D (f + g) p ≤ lpNorm2D f p + lpNorm2D g p := by
  rw [lpNorm2D_def, lpNorm2D_def, lpNorm2D_def, ← ENNReal.toReal_add hf.eLpNorm_ne_top
    hg.eLpNorm_ne_top]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hf.eLpNorm_ne_top, hg.eLpNorm_ne_top⟩)
    (eLpNorm_add_le hp)

theorem lpNorm2D_sub_le {f g : T2 → ℝ} {p : ℝ≥0∞} (hp : 1 ≤ p)
    (hf : MemLp f p haarT2) (hg : MemLp g p haarT2) :
    lpNorm2D (f - g) p ≤ lpNorm2D f p + lpNorm2D g p := by
  simpa [sub_eq_add_neg] using lpNorm2D_add_le hp hf hg.neg

/-! ### 2. Moduli of Continuity -/

/-- A modulus of continuity `ω` on `[0, ∞)` (representing continuous, non-decreasing, subadditive
functions vanishing at `0` and strictly positive on `(0, ∞)`). -/
structure ModulusOfContinuity where
  /-- Underlying real function. -/
  toFun : ℝ → ℝ
  /-- Vanishes at `0`. -/
  map_zero' : toFun 0 = 0
  /-- Strictly positive on `(0, ∞)`. -/
  pos_of_pos' : ∀ {t : ℝ}, 0 < t → 0 < toFun t
  /-- Continuous on `[0, ∞)`. -/
  continuousOn' : ContinuousOn toFun (Ici 0)
  /-- Non-decreasing on `[0, ∞)`. -/
  monotoneOn' : MonotoneOn toFun (Ici 0)
  /-- Subadditive on `[0, ∞)`. -/
  add_le' : ∀ {a b : ℝ}, 0 ≤ a → 0 ≤ b → toFun (a + b) ≤ toFun a + toFun b

instance : CoeFun ModulusOfContinuity (fun _ ↦ ℝ → ℝ) := ⟨ModulusOfContinuity.toFun⟩

namespace ModulusOfContinuity

@[simp] theorem map_zero (ω : ModulusOfContinuity) : ω 0 = 0 := ω.map_zero'

theorem pos_of_pos (ω : ModulusOfContinuity) {t : ℝ} (ht : 0 < t) : 0 < ω t :=
  ω.pos_of_pos' ht

theorem nonneg (ω : ModulusOfContinuity) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ ω t := by
  rcases ht.eq_or_lt with rfl | h
  · simp
  · exact (ω.pos_of_pos h).le

theorem continuousOn (ω : ModulusOfContinuity) : ContinuousOn ω (Ici 0) := ω.continuousOn'

theorem monotoneOn (ω : ModulusOfContinuity) : MonotoneOn ω (Ici 0) := ω.monotoneOn'

theorem add_le (ω : ModulusOfContinuity) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ω (a + b) ≤ ω a + ω b := ω.add_le' ha hb

theorem le_of_le (ω : ModulusOfContinuity) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : ω a ≤ ω b :=
  ω.monotoneOn ha (ha.trans hab) hab

theorem two_mul_le (ω : ModulusOfContinuity) {t : ℝ} (ht : 0 ≤ t) : ω (2 * t) ≤ 2 * ω t := by
  simpa [two_mul] using ω.add_le ht ht

private lemma nat_mul_le (ω : ModulusOfContinuity) (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    ω (n * t) ≤ n * ω t := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, add_mul, one_mul, add_mul, one_mul]
    exact (ω.add_le (mul_nonneg (Nat.cast_nonneg n) ht) ht).trans (by gcongr)

/-- Scaling bound `ω (c * δ) ≤ (c + 1) * ω δ` for `0 ≤ c` and `0 ≤ δ`. -/
theorem mul_le_add_one_mul (ω : ModulusOfContinuity) {c δ : ℝ} (hc : 0 ≤ c) (hδ : 0 ≤ δ) :
    ω (c * δ) ≤ (c + 1) * ω δ := by
  let n : ℕ := Nat.floor c + 1
  have hc_lt : c ≤ (n : ℝ) := by dsimp [n]; push_cast; exact (Nat.lt_floor_add_one c).le
  have hn_le : (n : ℝ) ≤ c + 1 := by
    dsimp [n]; push_cast; linarith [Nat.floor_le hc]
  calc
    ω (c * δ) ≤ ω ((n : ℝ) * δ) :=
      ω.le_of_le (mul_nonneg hc hδ) (mul_le_mul_of_nonneg_right hc_lt hδ)
    _ ≤ (n : ℝ) * ω δ := ω.nat_mul_le n hδ
    _ ≤ (c + 1) * ω δ := mul_le_mul_of_nonneg_right hn_le (ω.nonneg hδ)

/-- For `0 < a ≤ b`, `ω b / b ≤ 2 * (ω a / a)`. -/
theorem div_le_two_mul_div (ω : ModulusOfContinuity) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ω b / b ≤ 2 * (ω a / a) := by
  have hb : 0 < b := ha.trans_le hab
  have h1 : ω b ≤ (b / a + 1) * ω a := by
    simpa [div_mul_cancel₀ _ ha.ne'] using
      ω.mul_le_add_one_mul (div_nonneg hb.le ha.le) ha.le
  have h2 : b / a + 1 ≤ 2 * (b / a) := by
    have : 1 ≤ b / a := (one_le_div ha).mpr hab
    linarith
  calc
    ω b / b ≤ ((b / a + 1) * ω a) / b := div_le_div_of_nonneg_right h1 hb.le
    _ ≤ (2 * (b / a) * ω a) / b := by
      gcongr; exact ω.nonneg ha.le
    _ = 2 * (ω a / a) := by field_simp

/-- Power modulus `t ↦ t ^ α` for `0 < α ≤ 1`. -/
def pow (α : ℝ) (hα0 : 0 < α) (hα1 : α ≤ 1) : ModulusOfContinuity where
  toFun t := t ^ α
  map_zero' := Real.zero_rpow hα0.ne'
  pos_of_pos' ht := Real.rpow_pos_of_pos ht α
  continuousOn' := (continuous_id.rpow_const fun _ ↦ Or.inr hα0.le).continuousOn
  monotoneOn' _ ha _ _ hab := Real.rpow_le_rpow ha hab hα0.le
  add_le' ha hb := Real.rpow_add_le_add_rpow ha hb hα0.le hα1

@[simp] theorem pow_apply (α : ℝ) (hα0 : 0 < α) (hα1 : α ≤ 1) (t : ℝ) :
    pow α hα0 hα1 t = t ^ α := by
  dsimp [pow]

/-- Extend a modulus of continuity given on `[0, 2π]` constantly past `2π` to `[0, ∞)`. -/
def ofIccTwoPi (ω : ℝ → ℝ) (h0 : ω 0 = 0)
    (hpos : ∀ {t : ℝ}, t ∈ Ioc 0 (2 * Real.pi) → 0 < ω t)
    (hcont : ContinuousOn ω (Icc 0 (2 * Real.pi)))
    (hmono : MonotoneOn ω (Icc 0 (2 * Real.pi)))
    (hadd : ∀ {a b : ℝ}, 0 ≤ a → 0 ≤ b → a + b ≤ 2 * Real.pi → ω (a + b) ≤ ω a + ω b) :
    ModulusOfContinuity where
  toFun t := ω (min t (2 * Real.pi))
  map_zero' := by simp [Real.two_pi_pos.le, h0]
  pos_of_pos' {t} ht := hpos ⟨lt_min ht Real.two_pi_pos, min_le_right _ _⟩
  continuousOn' := by
    refine hcont.comp (continuous_id.min continuous_const).continuousOn fun t ht ↦ ?_
    exact ⟨le_min ht Real.two_pi_pos.le, min_le_right _ _⟩
  monotoneOn' a ha b hb hab := by
    refine hmono ⟨le_min ha Real.two_pi_pos.le, min_le_right _ _⟩
      ⟨le_min hb Real.two_pi_pos.le, min_le_right _ _⟩ (min_le_min_right _ hab)
  add_le' {a b} ha hb := by
    set a' := min a (2 * Real.pi)
    set b' := min b (2 * Real.pi)
    have ha'0 : 0 ≤ a' := le_min ha Real.two_pi_pos.le
    have hb'0 : 0 ≤ b' := le_min hb Real.two_pi_pos.le
    by_cases hsum : a' + b' ≤ 2 * Real.pi
    · have hmin : min (a + b) (2 * Real.pi) ≤ a' + b' := by
        rcases le_total a (2 * Real.pi) with ha2 | ha2 <;>
          rcases le_total b (2 * Real.pi) with hb2 | hb2
        · simp only [a', b', min_eq_left ha2, min_eq_left hb2]; exact min_le_left _ _
        · exact (min_le_right _ _).trans (by simp only [b', min_eq_right hb2]; linarith)
        · exact (min_le_right _ _).trans (by simp only [a', min_eq_right ha2]; linarith)
        · exact (min_le_right _ _).trans
            (by simp only [a', b', min_eq_right ha2, min_eq_right hb2]; linarith [Real.two_pi_pos])
      refine (hmono ⟨le_min (add_nonneg ha hb) Real.two_pi_pos.le, min_le_right _ _⟩
        ⟨add_nonneg ha'0 hb'0, hsum⟩ hmin).trans (hadd ha'0 hb'0 hsum)
    · let c := 2 * Real.pi - a'
      have ha'2 : a' ≤ 2 * Real.pi := min_le_right _ _
      have hb'2 : b' ≤ 2 * Real.pi := min_le_right _ _
      have hc0 : 0 ≤ c := sub_nonneg.mpr ha'2
      have hcb' : c ≤ b' := by linarith
      have hsum2 : a' + c = 2 * Real.pi := by ring
      calc
        ω (min (a + b) (2 * Real.pi)) ≤ ω (2 * Real.pi) :=
          hmono ⟨le_min (add_nonneg ha hb) Real.two_pi_pos.le, min_le_right _ _⟩
            ⟨Real.two_pi_pos.le, le_rfl⟩ (min_le_right _ _)
        _ = ω (a' + c) := by rw [hsum2]
        _ ≤ ω a' + ω c := hadd ha'0 hc0 hsum2.le
        _ ≤ ω a' + ω b' := by
          have := hmono ⟨hc0, hcb'.trans hb'2⟩ ⟨hb'0, hb'2⟩ hcb'
          linarith

theorem ofIccTwoPi_apply_of_le (ω : ℝ → ℝ) (h0 hpos hcont hmono hadd) {t : ℝ}
    (ht : t ≤ 2 * Real.pi) :
    ofIccTwoPi ω h0 hpos hcont hmono hadd t = ω t := by
  change ω (min t (2 * Real.pi)) = ω t
  rw [min_eq_left ht]

end ModulusOfContinuity

/-! ### 3. Generalized Hölder and Lipschitz Spaces -/

/-- Quotient set `{ ‖f(x+t₁, y+t₂) - f(x, y)‖_p / (ω₁ |t₁| + ω₂ |t₂|) | t₁ ≠ 0, t₂ ≠ 0 }`. -/
def holderQuotientSet (f : T2 → ℝ) (p : ℝ≥0∞) (ω₁ ω₂ : ModulusOfContinuity) : Set ℝ :=
  { r : ℝ | ∃ t₁ t₂ : ℝ, t₁ ≠ 0 ∧ t₂ ≠ 0 ∧
    r = lpNorm2D (shiftDiff2D t₁ t₂ f) p / (ω₁ |t₁| + ω₂ |t₂|) }

theorem holderQuotientSet_def (f : T2 → ℝ) (p : ℝ≥0∞) (ω₁ ω₂ : ModulusOfContinuity) :
    holderQuotientSet f p ω₁ ω₂ = { r : ℝ | ∃ t₁ t₂ : ℝ, t₁ ≠ 0 ∧ t₂ ≠ 0 ∧
      r = lpNorm2D (shiftDiff2D t₁ t₂ f) p / (ω₁ |t₁| + ω₂ |t₂|) } := by rfl

/-- The generalized Hölder seminorm `A(f; ω₁, ω₂)`. -/
def holderModulusSeminorm (f : T2 → ℝ) (p : ℝ≥0∞) (ω₁ ω₂ : ModulusOfContinuity) : ℝ :=
  sSup (holderQuotientSet f p ω₁ ω₂)

theorem holderModulusSeminorm_def (f : T2 → ℝ) (p : ℝ≥0∞) (ω₁ ω₂ : ModulusOfContinuity) :
    holderModulusSeminorm f p ω₁ ω₂ = sSup (holderQuotientSet f p ω₁ ω₂) := by rfl

/-- The generalized Hölder norm `‖f‖_p^{(ω₁, ω₂)} = ‖f‖_p + A(f; ω₁, ω₂)`. -/
def holderModulusNorm (f : T2 → ℝ) (p : ℝ≥0∞) (ω₁ ω₂ : ModulusOfContinuity) : ℝ :=
  lpNorm2D f p + holderModulusSeminorm f p ω₁ ω₂

theorem holderModulusNorm_def (f : T2 → ℝ) (p : ℝ≥0∞) (ω₁ ω₂ : ModulusOfContinuity) :
    holderModulusNorm f p ω₁ ω₂ =
      lpNorm2D f p + holderModulusSeminorm f p ω₁ ω₂ := by rfl

/-- Membership `f ∈ H_p^{(ω₁, ω₂)}`: `f ∈ L^p(T2)` and `A(f; ω₁, ω₂) < ∞` (`BddAbove`). -/
def MemGeneralizedHolder (f : T2 → ℝ) (p : ℝ≥0∞) (ω₁ ω₂ : ModulusOfContinuity) : Prop :=
  MemLp f p haarT2 ∧ BddAbove (holderQuotientSet f p ω₁ ω₂)

theorem memGeneralizedHolder_def (f : T2 → ℝ) (p : ℝ≥0∞) (ω₁ ω₂ : ModulusOfContinuity) :
    MemGeneralizedHolder f p ω₁ ω₂ ↔
      MemLp f p haarT2 ∧ BddAbove (holderQuotientSet f p ω₁ ω₂) := by rfl

theorem holderModulusSeminorm_nonneg (f : T2 → ℝ) (p : ℝ≥0∞) (ω₁ ω₂ : ModulusOfContinuity) :
    0 ≤ holderModulusSeminorm f p ω₁ ω₂ := by
  refine Real.sSup_nonneg ?_
  rintro _ ⟨t₁, t₂, ht₁, ht₂, rfl⟩
  exact div_nonneg (lpNorm2D_nonneg _ _)
    (add_nonneg (ω₁.nonneg (abs_nonneg t₁)) (ω₂.nonneg (abs_nonneg t₂)))

theorem holderModulusNorm_nonneg (f : T2 → ℝ) (p : ℝ≥0∞) (ω₁ ω₂ : ModulusOfContinuity) :
    0 ≤ holderModulusNorm f p ω₁ ω₂ :=
  add_nonneg (lpNorm2D_nonneg f p) (holderModulusSeminorm_nonneg f p ω₁ ω₂)

theorem lpNorm2D_shiftDiff2D_le_of_mem {f : T2 → ℝ} {p : ℝ≥0∞} {ω₁ ω₂ : ModulusOfContinuity}
    (hf : MemGeneralizedHolder f p ω₁ ω₂) {t₁ t₂ : ℝ} (ht₁ : t₁ ≠ 0) (ht₂ : t₂ ≠ 0) :
    lpNorm2D (shiftDiff2D t₁ t₂ f) p ≤
      holderModulusSeminorm f p ω₁ ω₂ * (ω₁ |t₁| + ω₂ |t₂|) := by
  have hden : 0 < ω₁ |t₁| + ω₂ |t₂| :=
    add_pos (ω₁.pos_of_pos (abs_pos.mpr ht₁)) (ω₂.pos_of_pos (abs_pos.mpr ht₂))
  have hle : lpNorm2D (shiftDiff2D t₁ t₂ f) p / (ω₁ |t₁| + ω₂ |t₂|) ≤
      holderModulusSeminorm f p ω₁ ω₂ :=
    le_csSup hf.2 ⟨t₁, t₂, ht₁, ht₂, rfl⟩
  exact (div_le_iff₀ hden).mp hle

theorem memGeneralizedHolder_iff_exists_bound {f : T2 → ℝ} {p : ℝ≥0∞}
    {ω₁ ω₂ : ModulusOfContinuity} :
    MemGeneralizedHolder f p ω₁ ω₂ ↔
      MemLp f p haarT2 ∧ ∃ C ≥ 0, ∀ t₁ t₂ : ℝ, t₁ ≠ 0 → t₂ ≠ 0 →
        lpNorm2D (shiftDiff2D t₁ t₂ f) p ≤ C * (ω₁ |t₁| + ω₂ |t₂|) := by
  constructor
  · intro hf
    refine ⟨hf.1, holderModulusSeminorm f p ω₁ ω₂, holderModulusSeminorm_nonneg f p ω₁ ω₂,
      fun t₁ t₂ ht₁ ht₂ ↦ lpNorm2D_shiftDiff2D_le_of_mem hf ht₁ ht₂⟩
  · rintro ⟨hfLp, C, hC, hbound⟩
    refine ⟨hfLp, C, ?_⟩
    rintro _ ⟨t₁, t₂, ht₁, ht₂, rfl⟩
    have hden : 0 < ω₁ |t₁| + ω₂ |t₂| :=
      add_pos (ω₁.pos_of_pos (abs_pos.mpr ht₁)) (ω₂.pos_of_pos (abs_pos.mpr ht₂))
    exact (div_le_iff₀ hden).mpr (hbound t₁ t₂ ht₁ ht₂)

/-- The integral modulus of continuity `Ω_p(δ₁, δ₂; f)`. -/
def integralModulus (p : ℝ≥0∞) (δ₁ δ₂ : ℝ) (f : T2 → ℝ) : ℝ :=
  sSup { r : ℝ | ∃ h₁ h₂ : ℝ, 0 ≤ h₁ ∧ h₁ ≤ δ₁ ∧ 0 ≤ h₂ ∧ h₂ ≤ δ₂ ∧
    r = lpNorm2D (shiftDiff2D h₁ h₂ f) p }

theorem integralModulus_def (p : ℝ≥0∞) (δ₁ δ₂ : ℝ) (f : T2 → ℝ) :
    integralModulus p δ₁ δ₂ f =
      sSup { r : ℝ | ∃ h₁ h₂ : ℝ, 0 ≤ h₁ ∧ h₁ ≤ δ₁ ∧ 0 ≤ h₂ ∧ h₂ ≤ δ₂ ∧
        r = lpNorm2D (shiftDiff2D h₁ h₂ f) p } := by rfl

/-- `f ∈ Lip(ω₁, ω₂, p)`: `‖f(x+t₁, y+t₂) - f(x, y)‖_p = O(ω₁ |t₁| + ω₂ |t₂|)`. -/
def InLipModulus (f : T2 → ℝ) (p : ℝ≥0∞) (ω₁ ω₂ : ModulusOfContinuity) : Prop :=
  MemLp f p haarT2 ∧ ∃ C > 0, ∀ t₁ t₂ : ℝ,
    lpNorm2D (shiftDiff2D t₁ t₂ f) p ≤ C * (ω₁ |t₁| + ω₂ |t₂|)

theorem inLipModulus_def (f : T2 → ℝ) (p : ℝ≥0∞) (ω₁ ω₂ : ModulusOfContinuity) :
    InLipModulus f p ω₁ ω₂ ↔
      MemLp f p haarT2 ∧ ∃ C > 0, ∀ t₁ t₂ : ℝ,
        lpNorm2D (shiftDiff2D t₁ t₂ f) p ≤ C * (ω₁ |t₁| + ω₂ |t₂|) := by rfl

/-- `f ∈ Lip(α, β, p)` (`0 ≤ α ≤ 1`, `0 ≤ β ≤ 1`):
`‖f(x+t₁, y+t₂) - f(x, y)‖_p = O(|t₁|^α) + O(|t₂|^β)`. -/
def InLipExp (f : T2 → ℝ) (p : ℝ≥0∞) (α β : ℝ) : Prop :=
  MemLp f p haarT2 ∧ ∃ C > 0, ∀ t₁ t₂ : ℝ,
    lpNorm2D (shiftDiff2D t₁ t₂ f) p ≤ C * (|t₁| ^ α + |t₂| ^ β)

theorem inLipExp_def (f : T2 → ℝ) (p : ℝ≥0∞) (α β : ℝ) :
    InLipExp f p α β ↔
      MemLp f p haarT2 ∧ ∃ C > 0, ∀ t₁ t₂ : ℝ,
        lpNorm2D (shiftDiff2D t₁ t₂ f) p ≤ C * (|t₁| ^ α + |t₂| ^ β) := by rfl

/-- `f ∈ H_{(α, β)}`: continuous $2\pi$-periodic functions satisfying
`|f(x+t₁, y+t₂) - f(x, y)| = O(|t₁|^α) + O(|t₂|^β)`. -/
def InHolderClass (f : T2 → ℝ) (α β : ℝ) : Prop :=
  Continuous f ∧ ∃ C > 0, ∀ (z : T2) (t₁ t₂ : ℝ),
    |shiftDiff2D t₁ t₂ f z| ≤ C * (|t₁| ^ α + |t₂| ^ β)

theorem inHolderClass_def (f : T2 → ℝ) (α β : ℝ) :
    InHolderClass f α β ↔
      Continuous f ∧ ∃ C > 0, ∀ (z : T2) (t₁ t₂ : ℝ),
        |shiftDiff2D t₁ t₂ f z| ≤ C * (|t₁| ^ α + |t₂| ^ β) := by rfl

/-- Uniform norm `‖f‖_C = sup_{z ∈ T2} |f z|`. -/
def supNorm2D (f : T2 → ℝ) : ℝ :=
  sSup ((fun z : T2 ↦ |f z|) '' univ)

theorem supNorm2D_def (f : T2 → ℝ) :
    supNorm2D f = sSup ((fun z : T2 ↦ |f z|) '' univ) := by rfl

/-- Quotient set for the Hölder norm `‖f‖_{α, β}`. -/
def holderClassQuotientSet (f : T2 → ℝ) (α β : ℝ) : Set ℝ :=
  { r : ℝ | ∃ (z : T2) (t₁ t₂ : ℝ), t₁ ≠ 0 ∧ t₂ ≠ 0 ∧
    r = |shiftDiff2D t₁ t₂ f z| / (|t₁| ^ α + |t₂| ^ β) }

theorem holderClassQuotientSet_def (f : T2 → ℝ) (α β : ℝ) :
    holderClassQuotientSet f α β = { r : ℝ | ∃ (z : T2) (t₁ t₂ : ℝ), t₁ ≠ 0 ∧ t₂ ≠ 0 ∧
      r = |shiftDiff2D t₁ t₂ f z| / (|t₁| ^ α + |t₂| ^ β) } := by rfl

/-- The Hölder class norm `‖f‖_{α, β} = ‖f‖_C + sup_{t₁ ≠ 0, t₂ ≠ 0} ...`. -/
def holderClassNorm (f : T2 → ℝ) (α β : ℝ) : ℝ :=
  supNorm2D f + sSup (holderClassQuotientSet f α β)

theorem holderClassNorm_def (f : T2 → ℝ) (α β : ℝ) :
    holderClassNorm f α β = supNorm2D f + sSup (holderClassQuotientSet f α β) := by rfl

/-! ### 4. Weighted $L^p$ and Generalized Hölder Spaces (Section 4) -/

/-- Periodic function `z ↦ |sin (z / 2)|` on `AddCircle (2 * π)`. -/
def absSinHalf (x : AddCircle (2 * Real.pi)) : ℝ :=
  Function.Periodic.lift
    (show Function.Periodic (fun t : ℝ ↦ |Real.sin (t / 2)|) (2 * Real.pi) from fun t ↦ by
      dsimp only
      have h : (t + 2 * Real.pi) / 2 = t / 2 + Real.pi := by ring
      rw [h, Real.sin_add_pi, abs_neg]) x

@[simp] theorem absSinHalf_coe (t : ℝ) :
    absSinHalf (t : AddCircle (2 * Real.pi)) = |Real.sin (t / 2)| := by
  change Function.Periodic.lift _ (t : AddCircle (2 * Real.pi)) = _
  rw [Function.Periodic.lift_coe]

theorem absSinHalf_nonneg (x : AddCircle (2 * Real.pi)) : 0 ≤ absSinHalf x := by
  induction x using QuotientAddGroup.induction_on with
  | _ t => rw [absSinHalf_coe]; exact abs_nonneg _

theorem absSinHalf_le_one (x : AddCircle (2 * Real.pi)) : absSinHalf x ≤ 1 := by
  induction x using QuotientAddGroup.induction_on with
  | _ t => rw [absSinHalf_coe]; exact Real.abs_sin_le_one _

/-- Weight `|sin (x / 2)| ^ β₁ * |sin (y / 2)| ^ β₂` on `T2`. -/
def weight2D (β₁ β₂ : ℝ) (z : T2) : ℝ :=
  absSinHalf z.1 ^ β₁ * absSinHalf z.2 ^ β₂

theorem weight2D_def (β₁ β₂ : ℝ) (z : T2) :
    weight2D β₁ β₂ z = absSinHalf z.1 ^ β₁ * absSinHalf z.2 ^ β₂ := by rfl

@[simp] theorem weight2D_zero_zero (z : T2) : weight2D 0 0 z = 1 := by
  simp [weight2D]

theorem weight2D_nonneg (β₁ β₂ : ℝ) (z : T2) : 0 ≤ weight2D β₁ β₂ z :=
  mul_nonneg (Real.rpow_nonneg (absSinHalf_nonneg z.1) _)
    (Real.rpow_nonneg (absSinHalf_nonneg z.2) _)

theorem weight2D_le_one {β₁ β₂ : ℝ} (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂) (z : T2) :
    weight2D β₁ β₂ z ≤ 1 := by
  rw [weight2D_def]
  have h1 : absSinHalf z.1 ^ β₁ ≤ 1 :=
    Real.rpow_le_one (absSinHalf_nonneg z.1) (absSinHalf_le_one z.1) hβ₁
  have h2 : absSinHalf z.2 ^ β₂ ≤ 1 :=
    Real.rpow_le_one (absSinHalf_nonneg z.2) (absSinHalf_le_one z.2) hβ₂
  have h2_nn : 0 ≤ absSinHalf z.2 ^ β₂ := Real.rpow_nonneg (absSinHalf_nonneg z.2) _
  calc
    absSinHalf z.1 ^ β₁ * absSinHalf z.2 ^ β₂ ≤ 1 * absSinHalf z.2 ^ β₂ := by gcongr
    _ ≤ 1 := by linarith

/-- Weighted $L^p$ norm `‖f‖_{p; β₁, β₂}` with outer exponent `1 / p` for `1 ≤ p < ∞` and
essential supremum for `p = ∞`. -/
def weightedLpNorm2D (f : T2 → ℝ) (p : ℝ≥0∞) (β₁ β₂ : ℝ) : ℝ :=
  lpNorm2D (fun z ↦ weight2D β₁ β₂ z * f z) p

theorem weightedLpNorm2D_def (f : T2 → ℝ) (p : ℝ≥0∞) (β₁ β₂ : ℝ) :
    weightedLpNorm2D f p β₁ β₂ = lpNorm2D (fun z ↦ weight2D β₁ β₂ z * f z) p := by rfl

@[simp] theorem weightedLpNorm2D_zero_zero (f : T2 → ℝ) (p : ℝ≥0∞) :
    weightedLpNorm2D f p 0 0 = lpNorm2D f p := by
  simp [weightedLpNorm2D]

theorem weightedLpNorm2D_nonneg (f : T2 → ℝ) (p : ℝ≥0∞) (β₁ β₂ : ℝ) :
    0 ≤ weightedLpNorm2D f p β₁ β₂ := lpNorm2D_nonneg _ p

/-- Weighted generalized Hölder quotient set for `A(f; ω₁, ω₂; β₁, β₂)`. -/
def weightedHolderQuotientSet (f : T2 → ℝ) (p : ℝ≥0∞) (ω₁ ω₂ : ModulusOfContinuity)
    (β₁ β₂ : ℝ) : Set ℝ :=
  { r : ℝ | ∃ t₁ t₂ : ℝ, t₁ ≠ 0 ∧ t₂ ≠ 0 ∧
    r = weightedLpNorm2D (shiftDiff2D t₁ t₂ f) p β₁ β₂ / (ω₁ |t₁| + ω₂ |t₂|) }

theorem weightedHolderQuotientSet_def (f : T2 → ℝ) (p : ℝ≥0∞) (ω₁ ω₂ : ModulusOfContinuity)
    (β₁ β₂ : ℝ) :
    weightedHolderQuotientSet f p ω₁ ω₂ β₁ β₂ =
      { r : ℝ | ∃ t₁ t₂ : ℝ, t₁ ≠ 0 ∧ t₂ ≠ 0 ∧
        r = weightedLpNorm2D (shiftDiff2D t₁ t₂ f) p β₁ β₂ / (ω₁ |t₁| + ω₂ |t₂|) } := by rfl

/-- Weighted generalized Hölder seminorm `A(f; ω₁, ω₂; β₁, β₂)`. -/
def weightedHolderSeminorm (f : T2 → ℝ) (p : ℝ≥0∞) (ω₁ ω₂ : ModulusOfContinuity)
    (β₁ β₂ : ℝ) : ℝ :=
  sSup (weightedHolderQuotientSet f p ω₁ ω₂ β₁ β₂)

theorem weightedHolderSeminorm_def (f : T2 → ℝ) (p : ℝ≥0∞) (ω₁ ω₂ : ModulusOfContinuity)
    (β₁ β₂ : ℝ) :
    weightedHolderSeminorm f p ω₁ ω₂ β₁ β₂ =
      sSup (weightedHolderQuotientSet f p ω₁ ω₂ β₁ β₂) := by rfl

/-- Weighted generalized Hölder norm `‖f‖_{p; β₁, β₂}^{(ω₁, ω₂)}`. -/
def weightedHolderNorm (f : T2 → ℝ) (p : ℝ≥0∞) (ω₁ ω₂ : ModulusOfContinuity)
    (β₁ β₂ : ℝ) : ℝ :=
  weightedLpNorm2D f p β₁ β₂ + weightedHolderSeminorm f p ω₁ ω₂ β₁ β₂

theorem weightedHolderNorm_def (f : T2 → ℝ) (p : ℝ≥0∞) (ω₁ ω₂ : ModulusOfContinuity)
    (β₁ β₂ : ℝ) :
    weightedHolderNorm f p ω₁ ω₂ β₁ β₂ =
      weightedLpNorm2D f p β₁ β₂ + weightedHolderSeminorm f p ω₁ ω₂ β₁ β₂ := by rfl

/-- Membership `f ∈ H_{p; β₁, β₂}^{(ω₁, ω₂)}`: `f` is integrable on `T2` (so its Fourier
coefficients are defined), `w * f ∈ L^p(T2)`, and `A(f; ω₁, ω₂; β₁, β₂) < ∞`. -/
def MemWeightedGeneralizedHolder (f : T2 → ℝ) (p : ℝ≥0∞) (ω₁ ω₂ : ModulusOfContinuity)
    (β₁ β₂ : ℝ) : Prop :=
  Integrable f haarT2 ∧ MemLp (fun z ↦ weight2D β₁ β₂ z * f z) p haarT2 ∧
    BddAbove (weightedHolderQuotientSet f p ω₁ ω₂ β₁ β₂)

theorem memWeightedGeneralizedHolder_def (f : T2 → ℝ) (p : ℝ≥0∞) (ω₁ ω₂ : ModulusOfContinuity)
    (β₁ β₂ : ℝ) :
    MemWeightedGeneralizedHolder f p ω₁ ω₂ β₁ β₂ ↔
      Integrable f haarT2 ∧ MemLp (fun z ↦ weight2D β₁ β₂ z * f z) p haarT2 ∧
        BddAbove (weightedHolderQuotientSet f p ω₁ ω₂ β₁ β₂) := by rfl

@[simp] theorem weightedHolderSeminorm_zero_zero (f : T2 → ℝ) (p : ℝ≥0∞)
    (ω₁ ω₂ : ModulusOfContinuity) :
    weightedHolderSeminorm f p ω₁ ω₂ 0 0 = holderModulusSeminorm f p ω₁ ω₂ := by
  simp [weightedHolderSeminorm, weightedHolderQuotientSet, holderModulusSeminorm, holderQuotientSet]

@[simp] theorem weightedHolderNorm_zero_zero (f : T2 → ℝ) (p : ℝ≥0∞)
    (ω₁ ω₂ : ModulusOfContinuity) :
    weightedHolderNorm f p ω₁ ω₂ 0 0 = holderModulusNorm f p ω₁ ω₂ := by
  simp [weightedHolderNorm, holderModulusNorm]

/-! ### 5. Double Fourier Series, Delayed Arithmetic Means, and Kernels -/

/-- The Fourier normalization factor `λ_{k, ℓ}`: `1/4` at `(0, 0)`, `1/2` on axes, `1` inside. -/
def fourierLambda (k l : ℕ) : ℝ :=
  if k = 0 ∧ l = 0 then 1 / 4 else if k = 0 ∨ l = 0 then 1 / 2 else 1

theorem fourierLambda_def (k l : ℕ) :
    fourierLambda k l =
      if k = 0 ∧ l = 0 then 1 / 4 else if k = 0 ∨ l = 0 then 1 / 2 else 1 := by rfl

/-- Double cosine-cosine Fourier coefficient `a_{k, ℓ}`. -/
def fourierCoeffA (f : T2 → ℝ) (k l : ℕ) : ℝ :=
  (1 / Real.pi ^ 2) * ∫ u in (-Real.pi)..Real.pi, ∫ v in (-Real.pi)..Real.pi,
    f (mkT2 u v) * Real.cos (k * u) * Real.cos (l * v)

theorem fourierCoeffA_def (f : T2 → ℝ) (k l : ℕ) :
    fourierCoeffA f k l =
      (1 / Real.pi ^ 2) * ∫ u in (-Real.pi)..Real.pi, ∫ v in (-Real.pi)..Real.pi,
        f (mkT2 u v) * Real.cos (k * u) * Real.cos (l * v) := by rfl

/-- Double sine-cosine Fourier coefficient `b_{k, ℓ}`. -/
def fourierCoeffB (f : T2 → ℝ) (k l : ℕ) : ℝ :=
  (1 / Real.pi ^ 2) * ∫ u in (-Real.pi)..Real.pi, ∫ v in (-Real.pi)..Real.pi,
    f (mkT2 u v) * Real.sin (k * u) * Real.cos (l * v)

theorem fourierCoeffB_def (f : T2 → ℝ) (k l : ℕ) :
    fourierCoeffB f k l =
      (1 / Real.pi ^ 2) * ∫ u in (-Real.pi)..Real.pi, ∫ v in (-Real.pi)..Real.pi,
        f (mkT2 u v) * Real.sin (k * u) * Real.cos (l * v) := by rfl

/-- Double cosine-sine Fourier coefficient `c_{k, ℓ}`. -/
def fourierCoeffC (f : T2 → ℝ) (k l : ℕ) : ℝ :=
  (1 / Real.pi ^ 2) * ∫ u in (-Real.pi)..Real.pi, ∫ v in (-Real.pi)..Real.pi,
    f (mkT2 u v) * Real.cos (k * u) * Real.sin (l * v)

theorem fourierCoeffC_def (f : T2 → ℝ) (k l : ℕ) :
    fourierCoeffC f k l =
      (1 / Real.pi ^ 2) * ∫ u in (-Real.pi)..Real.pi, ∫ v in (-Real.pi)..Real.pi,
        f (mkT2 u v) * Real.cos (k * u) * Real.sin (l * v) := by rfl

/-- Double sine-sine Fourier coefficient `d_{k, ℓ}`. -/
def fourierCoeffD (f : T2 → ℝ) (k l : ℕ) : ℝ :=
  (1 / Real.pi ^ 2) * ∫ u in (-Real.pi)..Real.pi, ∫ v in (-Real.pi)..Real.pi,
    f (mkT2 u v) * Real.sin (k * u) * Real.sin (l * v)

theorem fourierCoeffD_def (f : T2 → ℝ) (k l : ℕ) :
    fourierCoeffD f k l =
      (1 / Real.pi ^ 2) * ∫ u in (-Real.pi)..Real.pi, ∫ v in (-Real.pi)..Real.pi,
        f (mkT2 u v) * Real.sin (k * u) * Real.sin (l * v) := by rfl

private def partialSumReal (f : T2 → ℝ) (n m : ℕ) (x y : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), ∑ l ∈ Finset.range (m + 1),
    fourierLambda k l * (
      fourierCoeffA f k l * Real.cos (k * x) * Real.cos (l * y) +
      fourierCoeffB f k l * Real.sin (k * x) * Real.cos (l * y) +
      fourierCoeffC f k l * Real.cos (k * x) * Real.sin (l * y) +
      fourierCoeffD f k l * Real.sin (k * x) * Real.sin (l * y))

private lemma partialSumReal_periodic_x (f : T2 → ℝ) (n m : ℕ) (x y : ℝ) :
    partialSumReal f n m (x + 2 * Real.pi) y = partialSumReal f n m x y := by
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  have hcx : Real.cos ((k : ℝ) * (x + 2 * Real.pi)) = Real.cos ((k : ℝ) * x) := by
    rw [mul_add, Real.cos_add_nat_mul_two_pi]
  have hsx : Real.sin ((k : ℝ) * (x + 2 * Real.pi)) = Real.sin ((k : ℝ) * x) := by
    rw [mul_add, Real.sin_add_nat_mul_two_pi]
  rw [hcx, hsx]

private lemma partialSumReal_periodic_y (f : T2 → ℝ) (n m : ℕ) (x y : ℝ) :
    partialSumReal f n m x (y + 2 * Real.pi) = partialSumReal f n m x y := by
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  have hcy : Real.cos ((l : ℝ) * (y + 2 * Real.pi)) = Real.cos ((l : ℝ) * y) := by
    rw [mul_add, Real.cos_add_nat_mul_two_pi]
  have hsy : Real.sin ((l : ℝ) * (y + 2 * Real.pi)) = Real.sin ((l : ℝ) * y) := by
    rw [mul_add, Real.sin_add_nat_mul_two_pi]
  rw [hcy, hsy]

/-- `(n, m)`-th rectangular Fourier partial sum `S_{n, m}(f; x, y)`. -/
def doubleFourierPartialSum (f : T2 → ℝ) (n m : ℕ) (z : T2) : ℝ :=
  periodicLift2D (partialSumReal f n m) (partialSumReal_periodic_x f n m)
    (partialSumReal_periodic_y f n m) z

@[simp] theorem doubleFourierPartialSum_mkT2 (f : T2 → ℝ) (n m : ℕ) (x y : ℝ) :
    doubleFourierPartialSum f n m (mkT2 x y) =
      ∑ k ∈ Finset.range (n + 1), ∑ l ∈ Finset.range (m + 1),
        fourierLambda k l * (
          fourierCoeffA f k l * Real.cos (k * x) * Real.cos (l * y) +
          fourierCoeffB f k l * Real.sin (k * x) * Real.cos (l * y) +
          fourierCoeffC f k l * Real.cos (k * x) * Real.sin (l * y) +
          fourierCoeffD f k l * Real.sin (k * x) * Real.sin (l * y)) := by
  dsimp [doubleFourierPartialSum]
  rw [periodicLift2D_mkT2]
  rfl

/-- Rectangular arithmetic (Cesàro) mean `σ_{m, n}` of a sequence `U : ℕ → ℕ → ℝ` (for `m, n : ℤ`,
returning `0` if `m < 0` or `n < 0` so `(m - 1)` when `m = 0` equals `0` cleanly). -/
def seqCesaroMean (U : ℕ → ℕ → ℝ) (m n : ℤ) : ℝ :=
  if 0 ≤ m ∧ 0 ≤ n then
    (1 / (((m.toNat + 1 : ℕ) : ℝ) * ((n.toNat + 1 : ℕ) : ℝ))) *
      ∑ k ∈ Finset.range (m.toNat + 1), ∑ l ∈ Finset.range (n.toNat + 1), U k l
  else 0

theorem seqCesaroMean_def (U : ℕ → ℕ → ℝ) (m n : ℤ) :
    seqCesaroMean U m n = if 0 ≤ m ∧ 0 ≤ n then
      (1 / (((m.toNat + 1 : ℕ) : ℝ) * ((n.toNat + 1 : ℕ) : ℝ))) *
        ∑ k ∈ Finset.range (m.toNat + 1), ∑ l ∈ Finset.range (n.toNat + 1), U k l
    else 0 := by rfl

@[simp] theorem seqCesaroMean_of_neg_left (U : ℕ → ℕ → ℝ) {m : ℤ} (hm : m < 0) (n : ℤ) :
    seqCesaroMean U m n = 0 := by
  simp [seqCesaroMean_def, hm.not_ge]

@[simp] theorem seqCesaroMean_of_neg_right (U : ℕ → ℕ → ℝ) (m : ℤ) {n : ℤ} (hn : n < 0) :
    seqCesaroMean U m n = 0 := by
  simp [seqCesaroMean_def, hn.not_ge]

/-- General double delayed arithmetic mean `σ_{m, k; n, ℓ}` of a sequence `U` via eq. (1). -/
def seqDelayedMean (U : ℕ → ℕ → ℝ) (m k n l : ℕ) : ℝ :=
  (1 + (m : ℝ) / k) * (1 + (n : ℝ) / l) * seqCesaroMean U (m + k - 1) (n + l - 1) -
  (1 + (m : ℝ) / k) * ((n : ℝ) / l) * seqCesaroMean U (m + k - 1) (n - 1) -
  ((m : ℝ) / k) * (1 + (n : ℝ) / l) * seqCesaroMean U (m - 1) (n + l - 1) +
  (((m : ℝ) * n) / ((k : ℝ) * l)) * seqCesaroMean U (m - 1) (n - 1)

theorem seqDelayedMean_def (U : ℕ → ℕ → ℝ) (m k n l : ℕ) :
    seqDelayedMean U m k n l =
      (1 + (m : ℝ) / k) * (1 + (n : ℝ) / l) * seqCesaroMean U (m + k - 1) (n + l - 1) -
      (1 + (m : ℝ) / k) * ((n : ℝ) / l) * seqCesaroMean U (m + k - 1) (n - 1) -
      ((m : ℝ) / k) * (1 + (n : ℝ) / l) * seqCesaroMean U (m - 1) (n + l - 1) +
      (((m : ℝ) * n) / ((k : ℝ) * l)) * seqCesaroMean U (m - 1) (n - 1) := by rfl

/-- Double Cesàro (Fejér) mean `σ_{m, n}(f; x, y)` of the double Fourier series of `f`. -/
def doubleFourierCesaroMean (f : T2 → ℝ) (m n : ℤ) (z : T2) : ℝ :=
  seqCesaroMean (fun k l ↦ doubleFourierPartialSum f k l z) m n

/-- Double delayed arithmetic mean `σ_{m, k; n, ℓ}(f; x, y)` of the double Fourier series of `f`. -/
def doubleFourierDelayedMean (f : T2 → ℝ) (m k n l : ℕ) (z : T2) : ℝ :=
  seqDelayedMean (fun i j ↦ doubleFourierPartialSum f i j z) m k n l

theorem doubleFourierCesaroMean_def (f : T2 → ℝ) (m n : ℤ) (z : T2) :
    doubleFourierCesaroMean f m n z =
      seqCesaroMean (fun k l ↦ doubleFourierPartialSum f k l z) m n := by rfl

theorem doubleFourierDelayedMean_def (f : T2 → ℝ) (m k n l : ℕ) (z : T2) :
    doubleFourierDelayedMean f m k n l z =
      seqDelayedMean (fun i j ↦ doubleFourierPartialSum f i j z) m k n l := by rfl

/-- Double Fejér kernel `F_{m, n}(t₁, t₂)` (eq. (4)). -/
def doubleFejerKernel (m n : ℕ) (t₁ t₂ : ℝ) : ℝ :=
  (1 / (((m + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ))) *
    ((1 - Real.cos ((m + 1 : ℕ) * t₁)) * (1 - Real.cos ((n + 1 : ℕ) * t₂))) /
    (4 * Real.sin (t₁ / 2) * Real.sin (t₂ / 2)) ^ 2

theorem doubleFejerKernel_def (m n : ℕ) (t₁ t₂ : ℝ) :
    doubleFejerKernel m n t₁ t₂ =
      (1 / (((m + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ))) *
        ((1 - Real.cos ((m + 1 : ℕ) * t₁)) * (1 - Real.cos ((n + 1 : ℕ) * t₂))) /
        (4 * Real.sin (t₁ / 2) * Real.sin (t₂ / 2)) ^ 2 := by rfl

/-- Symmetric four-point combination `h_{x, y}(t₁, t₂)`. -/
def hSymm (f : T2 → ℝ) (z : T2) (t₁ t₂ : ℝ) : ℝ :=
  f (z + mkT2 t₁ t₂) + f (z + mkT2 (-t₁) t₂) + f (z + mkT2 t₁ (-t₂)) + f (z + mkT2 (-t₁) (-t₂))

theorem hSymm_def (f : T2 → ℝ) (z : T2) (t₁ t₂ : ℝ) :
    hSymm f z t₁ t₂ =
      f (z + mkT2 t₁ t₂) + f (z + mkT2 (-t₁) t₂) +
      f (z + mkT2 t₁ (-t₂)) + f (z + mkT2 (-t₁) (-t₂)) := by rfl

/-- Trigonometric factor `S(t₁, t₂) = sin(2 m t₁) sin(m t₁) sin(2 n t₂) sin(n t₂)`. -/
def sinProdS (m n : ℕ) (t₁ t₂ : ℝ) : ℝ :=
  Real.sin (2 * m * t₁) * Real.sin (m * t₁) * Real.sin (2 * n * t₂) * Real.sin (n * t₂)

theorem sinProdS_def (m n : ℕ) (t₁ t₂ : ℝ) :
    sinProdS m n t₁ t₂ =
      Real.sin (2 * m * t₁) * Real.sin (m * t₁) *
      Real.sin (2 * n * t₂) * Real.sin (n * t₂) := by rfl

/-- Second-type delayed kernel `F_{m, 2m; n, 2n}(t₁, t₂)` (eq. (6)). -/
def secondDelayedKernel (m n : ℕ) (t₁ t₂ : ℝ) : ℝ :=
  sinProdS m n t₁ t₂ / ((m : ℝ) * n * (4 * Real.sin (t₁ / 2) * Real.sin (t₂ / 2)) ^ 2)

theorem secondDelayedKernel_def (m n : ℕ) (t₁ t₂ : ℝ) :
    secondDelayedKernel m n t₁ t₂ =
      sinProdS m n t₁ t₂ / ((m : ℝ) * n * (4 * Real.sin (t₁ / 2) * Real.sin (t₂ / 2)) ^ 2) := by
  rfl

/-- Even-type delayed kernel `L_{m, rm; n, qn}(t₁, t₂)` (Section 4). -/
def evenDelayedKernel (m r n q : ℕ) (t₁ t₂ : ℝ) : ℝ :=
  (4 / ((r : ℝ) * q)) *
    (Real.sin (((r + 2 : ℕ) : ℝ) * m * t₁ / 2) * Real.sin ((r : ℝ) * m * t₁ / 2) *
     Real.sin (((q + 2 : ℕ) : ℝ) * n * t₂ / 2) * Real.sin ((q : ℝ) * n * t₂ / 2)) /
    (4 * Real.sin (t₁ / 2) * Real.sin (t₂ / 2)) ^ 2

theorem evenDelayedKernel_def (m r n q : ℕ) (t₁ t₂ : ℝ) :
    evenDelayedKernel m r n q t₁ t₂ =
      (4 / ((r : ℝ) * q)) *
        (Real.sin (((r + 2 : ℕ) : ℝ) * m * t₁ / 2) * Real.sin ((r : ℝ) * m * t₁ / 2) *
         Real.sin (((q + 2 : ℕ) : ℝ) * n * t₂ / 2) * Real.sin ((q : ℝ) * n * t₂ / 2)) /
        (4 * Real.sin (t₁ / 2) * Real.sin (t₂ / 2)) ^ 2 := by rfl

/-- Symmetric second-order centered difference `φ_{x, y}(t₁, t₂)`. -/
def phiDiff (f : T2 → ℝ) (z : T2) (t₁ t₂ : ℝ) : ℝ :=
  (1 / 4 : ℝ) * (hSymm f z t₁ t₂ - 4 * f z)

theorem phiDiff_def (f : T2 → ℝ) (z : T2) (t₁ t₂ : ℝ) :
    phiDiff f z t₁ t₂ = (1 / 4 : ℝ) * (hSymm f z t₁ t₂ - 4 * f z) := by rfl

/-- Shifted difference `H_{x, z₁, y, z₂}(t₁, t₂) = φ_{x+z₁, y+z₂}(t₁, t₂) - φ_{x, y}(t₁, t₂)`. -/
def HShiftDiff (f : T2 → ℝ) (z : T2) (z₁ z₂ t₁ t₂ : ℝ) : ℝ :=
  phiDiff f (z + mkT2 z₁ z₂) t₁ t₂ - phiDiff f z t₁ t₂

theorem HShiftDiff_def (f : T2 → ℝ) (z : T2) (z₁ z₂ t₁ t₂ : ℝ) :
    HShiftDiff f z z₁ z₂ t₁ t₂ = phiDiff f (z + mkT2 z₁ z₂) t₁ t₂ - phiDiff f z t₁ t₂ := by rfl

/-- Approximation error `D_{m, n}(x, y) = σ_{m, 2m; n, 2n}(f; x, y) - f(x, y)`. -/
def approxErr (f : T2 → ℝ) (m n : ℕ) (z : T2) : ℝ :=
  doubleFourierDelayedMean f m (2 * m) n (2 * n) z - f z

theorem approxErr_def (f : T2 → ℝ) (m n : ℕ) (z : T2) :
    approxErr f m n z = doubleFourierDelayedMean f m (2 * m) n (2 * n) z - f z := by rfl

/-- General even-type approximation error `D_{m, rm; n, qn}(x, y)`. -/
def evenApproxErr (f : T2 → ℝ) (m r n q : ℕ) (z : T2) : ℝ :=
  doubleFourierDelayedMean f m (r * m) n (q * n) z - f z

theorem evenApproxErr_def (f : T2 → ℝ) (m r n q : ℕ) (z : T2) :
    evenApproxErr f m r n q z = doubleFourierDelayedMean f m (r * m) n (q * n) z - f z := by rfl

end Papers.arxiv_2203_01989
