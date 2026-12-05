module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomasz Bochacik, "A note on the
   probabilistic stability of randomized Taylor schemes", arXiv:2205.10908,
   https://arxiv.org/abs/2205.10908, DOI: https://doi.org/10.1553/etna_vol58s101. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_10908.StabilityRegions

import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Counterexamples to Monotonicity, Inclusion, Half-Plane Containment, and Convexity

Formalizes the counterexamples in Section 3 (`\label{remark:inclusions}`, `\label{remark:as-ref}`,
`\label{remark:Cminus}`, and `\label{remark:convex}`) of Tomasz Bochacik, *A note on the
probabilistic stability of randomized Taylor schemes* (`arXiv:2205.10908`), showing that the
stability regions $\mathcal{R}^r_{ref}$, $\mathcal{R}^r_{MS}$, and $\mathcal{R}^r_{AS}$ are not
nested in $r$, neither $\mathcal{R}^r_{AS}$ nor $\mathcal{R}^r_{ref}$ is contained in the other,
none is contained in the open left half-plane $\mathbb{C}_-$, and none is convex in general. Also
records concrete witnesses for the missing-square typographical slip in `\eqref{eq:F}` and
`\eqref{eq:MS}`.

## Main declarations

- `not_refRegion_subset_succ`, `not_msRegion_subset_succ`, `not_asRegion_subset_succ`:
  non-monotonicity in $r$ (`\label{remark:inclusions}`).
- `not_asRegion_subset_refRegion`, `not_refRegion_subset_asRegion`: incomparability of
  $\mathcal{R}^0_{AS}$ and $\mathcal{R}^0_{ref}$ (`\label{remark:as-ref}`).
- `witness_posRe_mem_inter`, `not_msRegion_subset_leftHalfPlane`,
  `not_refRegion_subset_leftHalfPlane`, `not_asRegion_subset_leftHalfPlane`: counterexamples in
  $\mathbb{C}_+$ for $r = 1$ (`\label{remark:Cminus}`).
- `union_stabilityRegions_inter_real_subset_neg`, `not_convex_msRegion`, `not_convex_refRegion`,
  `not_convex_asRegion`: non-convexity for $r = 1$ (`\label{remark:convex}`).
- `erratum_eq_F_missing_square`, `erratum_eq_MS_membership_inequivalent`: counterexamples showing
  that omitting the square in the integrand of $F_r(z)$ changes its value and membership set.

## Source correspondence

- `AAM.tex` (`\label{sec:main}`):
  - `\label{remark:inclusions}`: `not_refRegion_subset_succ`, `not_msRegion_subset_succ`,
    `not_asRegion_subset_succ`.
  - `\label{remark:as-ref}`: `not_asRegion_subset_refRegion`, `not_refRegion_subset_asRegion`.
  - `\label{remark:Cminus}`: `witness_posRe_mem_inter`, `not_msRegion_subset_leftHalfPlane`,
    `not_refRegion_subset_leftHalfPlane`, `not_asRegion_subset_leftHalfPlane`.
  - `\label{remark:convex}`: `union_stabilityRegions_inter_real_subset_neg`,
    `not_convex_msRegion`, `not_convex_refRegion`, `not_convex_asRegion`.
  - `\eqref{eq:F}`, `\eqref{eq:MS}`: `erratum_eq_F_missing_square`,
    `erratum_eq_MS_membership_inequivalent`.

## Formalization notes

- In `\eqref{eq:F}` (line 281) and `\eqref{eq:MS}` (line 286), the expanded integrand omits the
  exponent $2$ on the modulus; `erratum_eq_F_missing_square` and
  `erratum_eq_MS_membership_inequivalent` exhibit $r = 0$, $z = -5/3$ where the unsquared integral
  is $397/450 < 1$ while $F_0(-5/3) = 283/243 > 1$.
-/

@[expose] public section

namespace Papers.arxiv_2205_10908

open MeasureTheory Filter Complex
open scoped Topology Interval

/-! ### 1. Exact Rational Evaluation for `hatF`, `F`, and Quadratic Modulus Coefficients -/

/-- Complex multiplication on pairs of rationals `(re, im)`. -/
def cmulQ (a b : ℚ × ℚ) : ℚ × ℚ :=
  (a.1 * b.1 - a.2 * b.2, a.1 * b.2 + a.2 * b.1)

/-- Complex addition on pairs of rationals `(re, im)`. -/
def caddQ (a b : ℚ × ℚ) : ℚ × ℚ :=
  (a.1 + b.1, a.2 + b.2)

/-- Natural-number power on rational pairs. -/
def cpowQ (z : ℚ × ℚ) : ℕ → ℚ × ℚ
  | 0 => (1, 0)
  | n + 1 => cmulQ (cpowQ z n) z

/-- Rational evaluation of the truncated exponential Taylor polynomial `∑_{j ≤ K} z^j / j!`. -/
def expTaylorQ : ℕ → ℚ × ℚ → ℚ × ℚ
  | 0, _ => (1, 0)
  | K + 1, z =>
    caddQ (expTaylorQ K z)
      ((cpowQ z (K + 1)).1 / ((K + 1).factorial : ℚ),
       (cpowQ z (K + 1)).2 / ((K + 1).factorial : ℚ))

/-- Exact rational value of `hatF r z ^ 2` at a rational complex point `z : ℚ × ℚ`. -/
def hatFSqQ (r : ℕ) (z : ℚ × ℚ) : ℚ :=
  let s := expTaylorQ (r + 2) z
  s.1 ^ 2 + s.2 ^ 2

/-- Quadratic coefficients `(A, B, C)` such that
`‖ampFactor r z t‖^2 = A + B t^{r+1} + C t^{2r+2}`. -/
def polyCoeffsQ (r : ℕ) (z : ℚ × ℚ) : ℚ × ℚ × ℚ :=
  let c0 := expTaylorQ (r + 1) z
  let p := cpowQ z (r + 2)
  let c1 : ℚ × ℚ := (p.1 / ((r + 1).factorial : ℚ), p.2 / ((r + 1).factorial : ℚ))
  (c0.1 ^ 2 + c0.2 ^ 2, 2 * (c0.1 * c1.1 + c0.2 * c1.2), c1.1 ^ 2 + c1.2 ^ 2)

/-- Exact rational value of `F r z` at a rational complex point `z : ℚ × ℚ`. -/
def fValQ (r : ℕ) (z : ℚ × ℚ) : ℚ :=
  let (A, B, C) := polyCoeffsQ r z
  A + B / ((r : ℚ) + 2) + C / (2 * (r : ℚ) + 3)

/-- Embedding of a rational pair `(x, y)` into `ℂ` as `x + y * I`. -/
def ofRatPair (z : ℚ × ℚ) : ℂ :=
  (z.1 : ℂ) + (z.2 : ℂ) * Complex.I

lemma cmulQ_def (a b : ℚ × ℚ) :
    cmulQ a b = (a.1 * b.1 - a.2 * b.2, a.1 * b.2 + a.2 * b.1) := rfl

lemma caddQ_def (a b : ℚ × ℚ) :
    caddQ a b = (a.1 + b.1, a.2 + b.2) := rfl

lemma cpowQ_zero (z : ℚ × ℚ) : cpowQ z 0 = (1, 0) := rfl

lemma cpowQ_succ (z : ℚ × ℚ) (n : ℕ) : cpowQ z (n + 1) = cmulQ (cpowQ z n) z := rfl

lemma expTaylorQ_zero (z : ℚ × ℚ) : expTaylorQ 0 z = (1, 0) := rfl

lemma expTaylorQ_succ (K : ℕ) (z : ℚ × ℚ) :
    expTaylorQ (K + 1) z =
      caddQ (expTaylorQ K z)
        ((cpowQ z (K + 1)).1 / ((K + 1).factorial : ℚ),
         (cpowQ z (K + 1)).2 / ((K + 1).factorial : ℚ)) := rfl

lemma hatFSqQ_def (r : ℕ) (z : ℚ × ℚ) :
    hatFSqQ r z = (expTaylorQ (r + 2) z).1 ^ 2 + (expTaylorQ (r + 2) z).2 ^ 2 := rfl

lemma polyCoeffsQ_def (r : ℕ) (z : ℚ × ℚ) :
    polyCoeffsQ r z =
      let c0 := expTaylorQ (r + 1) z
      let p := cpowQ z (r + 2)
      let c1 : ℚ × ℚ := (p.1 / ((r + 1).factorial : ℚ), p.2 / ((r + 1).factorial : ℚ))
      (c0.1 ^ 2 + c0.2 ^ 2, 2 * (c0.1 * c1.1 + c0.2 * c1.2), c1.1 ^ 2 + c1.2 ^ 2) := rfl

lemma fValQ_def (r : ℕ) (z : ℚ × ℚ) :
    fValQ r z =
      let (A, B, C) := polyCoeffsQ r z
      A + B / ((r : ℚ) + 2) + C / (2 * (r : ℚ) + 3) := rfl

lemma ofRatPair_def (z : ℚ × ℚ) :
    ofRatPair z = (z.1 : ℂ) + (z.2 : ℂ) * Complex.I := rfl

private lemma ofRatPair_cmulQ (a b : ℚ × ℚ) :
    ofRatPair (cmulQ a b) = ofRatPair a * ofRatPair b := by
  apply Complex.ext <;> simp [ofRatPair, cmulQ]

private lemma ofRatPair_caddQ (a b : ℚ × ℚ) :
    ofRatPair (caddQ a b) = ofRatPair a + ofRatPair b := by
  apply Complex.ext <;> simp [ofRatPair, caddQ]

private lemma ofRatPair_cpowQ (z : ℚ × ℚ) (n : ℕ) :
    ofRatPair (cpowQ z n) = ofRatPair z ^ n := by
  induction n with
  | zero => simp [cpowQ, ofRatPair]
  | succ n ih => rw [cpowQ, ofRatPair_cmulQ, ih, pow_succ]

private lemma normSq_ofRatPair (p : ℚ × ℚ) :
    Complex.normSq (ofRatPair p) = ((p.1 ^ 2 + p.2 ^ 2 : ℚ) : ℝ) := by
  simp only [ofRatPair, Complex.normSq_apply, Complex.add_re, Complex.ratCast_re,
    Complex.mul_re, Complex.I_re, mul_zero, Complex.I_im, mul_one, sub_self, add_zero,
    Complex.add_im, Complex.ratCast_im, Complex.mul_im, zero_add]
  push_cast
  ring

theorem ofRatPair_expTaylorQ (K : ℕ) (z : ℚ × ℚ) :
    ofRatPair (expTaylorQ K z) = Dahlquist.expTaylorPoly K (ofRatPair z) := by
  rw [Dahlquist.expTaylorPoly_def]
  induction K with
  | zero => simp [expTaylorQ, ofRatPair]
  | succ K ih =>
    simp only [expTaylorQ, ofRatPair_caddQ, Finset.sum_range_succ, ih]
    congr 1
    rw [← ofRatPair_cpowQ]
    apply Complex.ext <;> simp [ofRatPair, div_eq_mul_inv]

theorem hatF_sq_eq_hatFSqQ (r : ℕ) (z : ℚ × ℚ) :
    hatF r (ofRatPair z) ^ 2 = (hatFSqQ r z : ℝ) := by
  rw [hatF_def, ← Complex.normSq_eq_norm_sq, ← ofRatPair_expTaylorQ, hatFSqQ, normSq_ofRatPair]

theorem norm_ampFactor_sq_eq_polyCoeffsQ (r : ℕ) (z : ℚ × ℚ) (t : ℝ) :
    ‖ampFactor r (ofRatPair z) t‖ ^ 2 =
      ((polyCoeffsQ r z).1 : ℝ) + ((polyCoeffsQ r z).2.1 : ℝ) * t ^ (r + 1) +
        ((polyCoeffsQ r z).2.2 : ℝ) * (t ^ (r + 1)) ^ 2 := by
  let c0 : ℂ := Dahlquist.expTaylorPoly (r + 1) (ofRatPair z)
  let c1 : ℂ := ofRatPair z ^ (r + 2) / ((r + 1).factorial : ℂ)
  have hf : ampFactor r (ofRatPair z) t = c0 + (t ^ (r + 1) : ℝ) • c1 := by
    simp only [ampFactor_def, c0, c1, Complex.real_smul]
    push_cast
    ring
  rw [hf, ← Complex.normSq_eq_norm_sq, Complex.normSq_add, Complex.normSq_eq_norm_sq,
    Complex.normSq_eq_norm_sq]
  have hc0 : ‖c0‖ ^ 2 = ((polyCoeffsQ r z).1 : ℝ) := by
    rw [← Complex.normSq_eq_norm_sq]
    dsimp [c0]
    rw [← ofRatPair_expTaylorQ, polyCoeffsQ, normSq_ofRatPair]
  have hc1 : ‖c1‖ ^ 2 = ((polyCoeffsQ r z).2.2 : ℝ) := by
    rw [← Complex.normSq_eq_norm_sq]
    dsimp [c1]
    rw [← ofRatPair_cpowQ, polyCoeffsQ]
    have hq : ofRatPair (cpowQ z (r + 2)) / ((r + 1).factorial : ℂ) =
        ofRatPair ((cpowQ z (r + 2)).1 / ((r + 1).factorial : ℚ),
          (cpowQ z (r + 2)).2 / ((r + 1).factorial : ℚ)) := by
      apply Complex.ext <;> simp [ofRatPair, div_eq_mul_inv]
    rw [hq, normSq_ofRatPair]
  have hcross_c : (c0 * star c1).re = ((polyCoeffsQ r z).2.1 : ℝ) / 2 := by
    dsimp [c0, c1]
    rw [← ofRatPair_expTaylorQ, ← ofRatPair_cpowQ, polyCoeffsQ]
    have hq : ofRatPair (cpowQ z (r + 2)) / ((r + 1).factorial : ℂ) =
        ofRatPair ((cpowQ z (r + 2)).1 / ((r + 1).factorial : ℚ),
          (cpowQ z (r + 2)).2 / ((r + 1).factorial : ℚ)) := by
      apply Complex.ext <;> simp [ofRatPair, div_eq_mul_inv]
    rw [hq]
    simp only [ofRatPair, Complex.mul_re, Complex.add_re, Complex.ratCast_re,
      Complex.I_re, mul_zero, Complex.I_im, mul_one, sub_self, add_zero, Complex.add_im,
      Complex.ratCast_im, Complex.mul_im, zero_add, Complex.conj_re, Complex.conj_im]
    push_cast
    ring
  have hsmul : ‖(t ^ (r + 1) : ℝ) • c1‖ ^ 2 = ((polyCoeffsQ r z).2.2 : ℝ) * (t ^ (r + 1)) ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hc1, mul_comm]
  have hcross : (c0 * (starRingEnd ℂ) ((t ^ (r + 1) : ℝ) • c1)).re =
      ((polyCoeffsQ r z).2.1 : ℝ) / 2 * t ^ (r + 1) := by
    rw [Complex.real_smul, map_mul, Complex.conj_ofReal]
    have heq : c0 * (↑(t ^ (r + 1)) * (starRingEnd ℂ) c1) =
        (c0 * star c1) * (t ^ (r + 1) : ℝ) := by
      change c0 * (↑(t ^ (r + 1)) * star c1) = (c0 * star c1) * ↑(t ^ (r + 1))
      ring
    rw [heq, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, hcross_c]
  rw [hc0, hsmul, hcross]
  ring

theorem F_eq_fValQ (r : ℕ) (z : ℚ × ℚ) :
    F r (ofRatPair z) = (fValQ r z : ℝ) := by
  rw [F_eq_closedForm, fValQ]
  have h0 : ‖Dahlquist.expTaylorPoly (r + 1) (ofRatPair z)‖ ^ 2 = ((polyCoeffsQ r z).1 : ℝ) := by
    rw [← Complex.normSq_eq_norm_sq, ← ofRatPair_expTaylorQ, polyCoeffsQ, normSq_ofRatPair]
  have h1 :
      ‖ofRatPair z ^ (r + 2) / ((r + 1).factorial : ℂ)‖ ^ 2 =
        ((polyCoeffsQ r z).2.2 : ℝ) := by
    rw [← Complex.normSq_eq_norm_sq, ← ofRatPair_cpowQ, polyCoeffsQ]
    have hq : ofRatPair (cpowQ z (r + 2)) / ((r + 1).factorial : ℂ) =
        ofRatPair ((cpowQ z (r + 2)).1 / ((r + 1).factorial : ℚ),
          (cpowQ z (r + 2)).2 / ((r + 1).factorial : ℚ)) := by
      apply Complex.ext <;> simp [ofRatPair, div_eq_mul_inv]
    rw [hq, normSq_ofRatPair]
  have hc : (Dahlquist.expTaylorPoly (r + 1) (ofRatPair z) *
      star (ofRatPair z ^ (r + 2) / ((r + 1).factorial : ℂ))).re =
      ((polyCoeffsQ r z).2.1 : ℝ) / 2 := by
    rw [← ofRatPair_expTaylorQ, ← ofRatPair_cpowQ, polyCoeffsQ]
    have hq : ofRatPair (cpowQ z (r + 2)) / ((r + 1).factorial : ℂ) =
        ofRatPair ((cpowQ z (r + 2)).1 / ((r + 1).factorial : ℚ),
          (cpowQ z (r + 2)).2 / ((r + 1).factorial : ℚ)) := by
      apply Complex.ext <;> simp [ofRatPair, div_eq_mul_inv]
    rw [hq, Complex.star_def]
    simp only [ofRatPair, Complex.mul_re, Complex.add_re, Complex.ratCast_re,
      Complex.I_re, mul_zero, Complex.I_im, mul_one, sub_self, add_zero, Complex.add_im,
      Complex.ratCast_im, Complex.mul_im, zero_add, Complex.conj_re, Complex.conj_im]
    push_cast
    ring
  rw [h0, h1, hc]
  push_cast
  ring

/-! ### 2. Interval Integral Bounds for `G r z` -/

private lemma quad_le_max_endpoints {A B C u₀ u₁ u : ℝ} (hC : 0 ≤ C)
    (hu0 : u₀ ≤ u) (hu1 : u ≤ u₁) :
    A + B * u + C * u ^ 2 ≤ max (A + B * u₀ + C * u₀ ^ 2) (A + B * u₁ + C * u₁ ^ 2) := by
  by_cases heq : u₀ = u₁
  · subst heq
    have : u = u₀ := le_antisymm hu1 hu0
    subst this
    exact le_max_left _ _
  · have hpos : 0 < u₁ - u₀ := sub_pos.mpr (lt_of_le_of_ne (hu0.trans hu1) heq)
    have hid :
        (u₁ - u₀) * (A + B * u + C * u ^ 2) + C * (u₁ - u₀) * (u - u₀) * (u₁ - u) =
          (u₁ - u) * (A + B * u₀ + C * u₀ ^ 2) + (u - u₀) * (A + B * u₁ + C * u₁ ^ 2) := by
      ring
    have hrem : 0 ≤ C * (u₁ - u₀) * (u - u₀) * (u₁ - u) :=
      mul_nonneg (mul_nonneg (mul_nonneg hC hpos.le) (sub_nonneg.mpr hu0)) (sub_nonneg.mpr hu1)
    have hle1 : A + B * u₀ + C * u₀ ^ 2 ≤
        max (A + B * u₀ + C * u₀ ^ 2) (A + B * u₁ + C * u₁ ^ 2) := le_max_left _ _
    have hle2 : A + B * u₁ + C * u₁ ^ 2 ≤
        max (A + B * u₀ + C * u₀ ^ 2) (A + B * u₁ + C * u₁ ^ 2) := le_max_right _ _
    have hcomb :
        (u₁ - u) * (A + B * u₀ + C * u₀ ^ 2) + (u - u₀) * (A + B * u₁ + C * u₁ ^ 2) ≤
          (u₁ - u₀) * max (A + B * u₀ + C * u₀ ^ 2) (A + B * u₁ + C * u₁ ^ 2) := by
      nlinarith [sub_nonneg.mpr hu1, sub_nonneg.mpr hu0]
    nlinarith

theorem le_quad_lower {A B C u₀ u₁ u : ℝ} (hC : 0 ≤ C) (hu0 : u₀ ≤ u) (hu1 : u ≤ u₁) :
    (A + B * u₀ + C * u₀ ^ 2) + min 0 (B + 2 * C * u₀) * (u₁ - u₀) ≤
      A + B * u + C * u ^ 2 := by
  have hid :
      A + B * u + C * u ^ 2 =
        (A + B * u₀ + C * u₀ ^ 2) + (B + 2 * C * u₀) * (u - u₀) + C * (u - u₀) ^ 2 := by
    ring
  have hsq : 0 ≤ C * (u - u₀) ^ 2 := mul_nonneg hC (sq_nonneg _)
  have hm1 : min 0 (B + 2 * C * u₀) ≤ 0 := min_le_left _ _
  have hm2 : min 0 (B + 2 * C * u₀) ≤ B + 2 * C * u₀ := min_le_right _ _
  nlinarith [sub_nonneg.mpr hu0, sub_nonneg.mpr hu1]

private lemma ampFactor_ae_ne_zero_Ioc (r : ℕ) (z : ℂ) (a b : ℝ) :
    ∀ᵐ t : ℝ ∂(volume.restrict (Set.uIoc a b)), ampFactor r z t ≠ 0 := by
  by_cases hz : z = 0
  · subst hz; exact Eventually.of_forall fun t ↦ by simp [ampFactor_zero]
  · let q : ℂ := -(Dahlquist.expTaylorPoly (r + 1) z / (z ^ (r + 2) / ((r + 1).factorial : ℂ)))
    let α : ℝ := ‖q‖ ^ (((r + 1 : ℕ) : ℝ)⁻¹)
    have hr_pos : (0 : ℝ) < ((r + 1 : ℕ) : ℝ) := by positivity
    have hsub : {t : ℝ | ampFactor r z t = 0} ⊆ {α, -α} := by
      intro t ht
      rw [Set.mem_ofPred_eq, ampFactor_def] at ht
      have hc₁ : z ^ (r + 2) / ((r + 1).factorial : ℂ) ≠ 0 :=
        div_ne_zero (pow_ne_zero _ hz) (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
      have h1 : (t : ℂ) ^ (r + 1) * (z ^ (r + 2) / ((r + 1).factorial : ℂ)) =
          -Dahlquist.expTaylorPoly (r + 1) z := by linear_combination ht
      have hqt : (t : ℂ) ^ (r + 1) = q := by
        dsimp [q]; rw [← neg_div]; exact (eq_div_iff hc₁).mpr h1
      have hnorm : |t| ^ (r + 1) = ‖q‖ := by
        have := congrArg norm hqt
        simpa [norm_pow, Complex.norm_real, Real.norm_eq_abs] using this
      have habs : |t| = α := by
        dsimp [α]
        calc |t| = (|t| ^ (r + 1)) ^ (((r + 1 : ℕ) : ℝ)⁻¹) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg t),
                mul_inv_cancel₀ hr_pos.ne', Real.rpow_one]
          _ = ‖q‖ ^ (((r + 1 : ℕ) : ℝ)⁻¹) := by rw [hnorm]
      exact (abs_eq (abs_nonneg t |>.trans_eq habs)).mp habs
    have hnull_vol : volume {t : ℝ | ampFactor r z t = 0} = 0 :=
      measure_mono_null hsub ((Set.toFinite ({α, -α} : Set ℝ)).measure_zero volume)
    rw [ae_iff, Measure.restrict_apply']
    · exact measure_mono_null Set.inter_subset_left (by simpa using hnull_vol)
    · exact measurableSet_uIoc

private lemma G_eq_half_integral_log_norm_sq (r : ℕ) (z : ℂ) :
    G r z = (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..1, Real.log (‖ampFactor r z t‖ ^ 2) := by
  rw [G_def]
  have hcongr :
      ∫ t in (0 : ℝ)..1, Real.log (‖ampFactor r z t‖ ^ 2) =
        ∫ t in (0 : ℝ)..1, (2 : ℝ) * Real.log ‖ampFactor r z t‖ := by
    refine intervalIntegral.integral_congr_ae ?_
    have h_ae : ∀ᵐ t ∂(volume.restrict (Set.uIoc (0 : ℝ) 1)),
        Real.log (‖ampFactor r z t‖ ^ 2) = (2 : ℝ) * Real.log ‖ampFactor r z t‖ := by
      filter_upwards [ampFactor_ae_ne_zero_Ioc r z 0 1] with t hne
      rw [Real.log_pow]
      ring
    exact ae_imp_of_ae_restrict h_ae
  rw [hcongr, intervalIntegral.integral_const_mul]
  ring

private lemma intervalIntegrable_log_norm_ampFactor_sq_subset (r : ℕ) (z : ℂ) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    IntervalIntegrable (fun t : ℝ ↦ Real.log (‖ampFactor r z t‖ ^ 2)) volume a b := by
  have h01 : IntervalIntegrable (fun t : ℝ ↦ Real.log ‖ampFactor r z t‖) volume 0 1 := by
    have h := integrable_log_norm_ampFactor (isUniform_canonicalTau 0) r z
    have hmap := (isUniform_canonicalTau 0).map_eq
    have hae : AEStronglyMeasurable (fun t : ℝ ↦ Real.log ‖ampFactor r z t‖)
        (Measure.map (canonicalTau 0) canonicalMeasure) := by
      rw [hmap]
      exact (continuous_ampFactor r z).norm.measurable.log.aestronglyMeasurable
    have hint_u : Integrable (fun t : ℝ ↦ Real.log ‖ampFactor r z t‖) unitUniformMeasure := by
      rw [unitUniformMeasure_def, ← hmap]
      exact (integrable_map_measure hae (isUniform_canonicalTau 0).aemeasurable).mpr h
    rw [unitUniformMeasure_eq_restrict] at hint_u
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le (zero_le_one : (0 : ℝ) ≤ 1)).mpr hint_u
  have h01_sq : IntervalIntegrable (fun t : ℝ ↦ Real.log (‖ampFactor r z t‖ ^ 2)) volume 0 1 := by
    refine (h01.const_mul 2).congr_ae ?_
    filter_upwards [ampFactor_ae_ne_zero_Ioc r z 0 1] with t hne
    rw [Real.log_pow]
    ring
  exact h01_sq.mono_set (by
    rw [Set.uIcc_of_le hab, Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
    exact fun t ht ↦ ⟨ha.trans ht.1, ht.2.trans hb⟩)

theorem integral_split_uniform {f : ℝ → ℝ} {N : ℕ} (hN : 0 < N)
    (hf : ∀ i ∈ Finset.range N,
      IntervalIntegrable f volume ((i : ℝ) / (N : ℝ)) (((i + 1 : ℕ) : ℝ) / (N : ℝ))) :
    ∫ t in (0 : ℝ)..1, f t =
      ∑ i ∈ Finset.range N,
        ∫ t in ((i : ℝ) / (N : ℝ))..(((i + 1 : ℕ) : ℝ) / (N : ℝ)), f t := by
  have hrec : ∀ k : ℕ, k ≤ N →
      ∫ t in (0 : ℝ)..((k : ℝ) / (N : ℝ)), f t =
        ∑ i ∈ Finset.range k,
          ∫ t in ((i : ℝ) / (N : ℝ))..(((i + 1 : ℕ) : ℝ) / (N : ℝ)), f t := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ← ih (Nat.le_of_succ_le hk)]
      have hint_prefix : ∀ m ≤ k, IntervalIntegrable f volume 0 ((m : ℝ) / (N : ℝ)) := by
        intro m hm
        induction m with
        | zero => simp
        | succ m ihm =>
          exact (ihm (Nat.le_of_succ_le hm)).trans
            (hf m (Finset.mem_range.mpr (Nat.lt_of_succ_lt (hm.trans_lt hk))))
      have hint1 : IntervalIntegrable f volume 0 ((k : ℝ) / (N : ℝ)) := hint_prefix k le_rfl
      have hint2 := hf k (Finset.mem_range.mpr hk)
      exact (intervalIntegral.integral_add_adjacent_intervals hint1 hint2).symm
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  simpa [div_self hN_ne] using hrec N le_rfl

private lemma prod_list_range_eq_finset_prod {α : Type*} [CommMonoid α] (f : ℕ → α) (N : ℕ) :
    ((List.range N).map f).prod = ∏ i ∈ Finset.range N, f i := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, List.prod_append,
      List.prod_singleton, Finset.prod_range_succ, ih]

/-- Rational upper-bound grid certificate for `G r (ofRatPair z) < 0`. -/
def upperBinQ (r : ℕ) (z : ℚ × ℚ) (N i : ℕ) : ℚ :=
  let (A, B, C) := polyCoeffsQ r z
  let ua := ((i : ℚ) / (N : ℚ)) ^ (r + 1)
  let ub := (((i + 1 : ℕ) : ℚ) / (N : ℚ)) ^ (r + 1)
  max (A + B * ua + C * ua ^ 2) (A + B * ub + C * ub ^ 2)

/-- Boolean checker verifying `∏_{i < N} upperBinQ r z N i < 1`. -/
def checkUpperGrid (r : ℕ) (z : ℚ × ℚ) (N : ℕ) : Bool :=
  let bins := (List.range N).map (upperBinQ r z N)
  bins.all (fun m ↦ decide (0 < m)) && decide (bins.prod < 1)

lemma upperBinQ_def (r : ℕ) (z : ℚ × ℚ) (N i : ℕ) :
    upperBinQ r z N i =
      let (A, B, C) := polyCoeffsQ r z
      let ua := ((i : ℚ) / (N : ℚ)) ^ (r + 1)
      let ub := (((i + 1 : ℕ) : ℚ) / (N : ℚ)) ^ (r + 1)
      max (A + B * ua + C * ua ^ 2) (A + B * ub + C * ub ^ 2) := rfl

lemma checkUpperGrid_def (r : ℕ) (z : ℚ × ℚ) (N : ℕ) :
    checkUpperGrid r z N =
      let bins := (List.range N).map (upperBinQ r z N)
      bins.all (fun m ↦ decide (0 < m)) && decide (bins.prod < 1) := rfl

theorem G_lt_zero_of_checkUpperGrid {r : ℕ} {z : ℚ × ℚ} {N : ℕ} (hN : 0 < N)
    (hcert : checkUpperGrid r z N = true) :
    G r (ofRatPair z) < 0 := by
  unfold checkUpperGrid at hcert
  rw [Bool.and_eq_true, List.all_eq_true, decide_eq_true_iff] at hcert
  rcases hcert with ⟨hall_pos, hprod_lt⟩
  have hC_nonneg : (0 : ℝ) ≤ ((polyCoeffsQ r z).2.2 : ℝ) := by
    dsimp [polyCoeffsQ]
    positivity
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hbin_pos (i : ℕ) (hi : i < N) : (0 : ℝ) < (upperBinQ r z N i : ℝ) := by
    have hmem : upperBinQ r z N i ∈ (List.range N).map (upperBinQ r z N) :=
      List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩
    exact_mod_cast decide_eq_true_iff.mp (hall_pos _ hmem)
  have hbin_le (i : ℕ) (hi : i < N) :
      ∫ t in ((i : ℝ) / (N : ℝ))..(((i + 1 : ℕ) : ℝ) / (N : ℝ)),
        Real.log (‖ampFactor r (ofRatPair z) t‖ ^ 2) ≤
      (1 / (N : ℝ)) * Real.log (upperBinQ r z N i : ℝ) := by
    have hab : (i : ℝ) / (N : ℝ) ≤ ((i + 1 : ℕ) : ℝ) / (N : ℝ) := by
      gcongr; exact Nat.cast_le.mpr (Nat.le_succ i)
    have ha0 : (0 : ℝ) ≤ (i : ℝ) / (N : ℝ) := by positivity
    have hb1 : ((i + 1 : ℕ) : ℝ) / (N : ℝ) ≤ 1 := by
      rw [div_le_one hN_pos]; exact Nat.cast_le.mpr hi
    have hint_l := intervalIntegrable_log_norm_ampFactor_sq_subset r (ofRatPair z) ha0 hab hb1
    have hconst_val :
        ∫ _ in ((i : ℝ) / (N : ℝ))..(((i + 1 : ℕ) : ℝ) / (N : ℝ)),
          Real.log (upperBinQ r z N i : ℝ) =
        (1 / (N : ℝ)) * Real.log (upperBinQ r z N i : ℝ) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
      congr 1
      push_cast
      field_simp [hN_pos.ne']
      ring
    rw [← hconst_val]
    refine intervalIntegral.integral_mono_ae_restrict hab hint_l intervalIntegrable_const ?_
    have hae_ne : ∀ᵐ t : ℝ ∂(volume.restrict
        (Set.Icc ((i : ℝ) / (N : ℝ)) (((i + 1 : ℕ) : ℝ) / (N : ℝ)))),
        ampFactor r (ofRatPair z) t ≠ 0 := by
      have h := ampFactor_ae_ne_zero_Ioc r (ofRatPair z)
        ((i : ℝ) / (N : ℝ)) (((i + 1 : ℕ) : ℝ) / (N : ℝ))
      rw [Set.uIoc_of_le hab] at h
      rw [ae_iff, Measure.restrict_apply' measurableSet_Icc]
      rw [ae_iff, Measure.restrict_apply' measurableSet_Ioc] at h
      have hsub : {t : ℝ | ¬ ampFactor r (ofRatPair z) t ≠ 0} ∩
          Set.Icc ((i : ℝ) / (N : ℝ)) (((i + 1 : ℕ) : ℝ) / (N : ℝ)) ⊆
        ({t : ℝ | ¬ ampFactor r (ofRatPair z) t ≠ 0} ∩
          Set.Ioc ((i : ℝ) / (N : ℝ)) (((i + 1 : ℕ) : ℝ) / (N : ℝ))) ∪
        {(i : ℝ) / (N : ℝ)} := by
        intro t ⟨ht1, ht2⟩
        rcases eq_or_lt_of_le ht2.1 with rfl | hlt
        · exact Or.inr rfl
        · exact Or.inl ⟨ht1, hlt, ht2.2⟩
      exact measure_mono_null hsub (measure_union_null h (measure_singleton _))
    filter_upwards [hae_ne, ae_restrict_mem measurableSet_Icc] with t hne ht
    have hsq_pos : 0 < ‖ampFactor r (ofRatPair z) t‖ ^ 2 :=
      sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hne)
    refine Real.log_le_log hsq_pos ?_
    rw [norm_ampFactor_sq_eq_polyCoeffsQ]
    have hu0 : ((i : ℝ) / (N : ℝ)) ^ (r + 1) ≤ t ^ (r + 1) :=
      pow_le_pow_left₀ ha0 ht.1 (r + 1)
    have hu1 : t ^ (r + 1) ≤ (((i + 1 : ℕ) : ℝ) / (N : ℝ)) ^ (r + 1) :=
      pow_le_pow_left₀ (ha0.trans ht.1) ht.2 (r + 1)
    have hq := quad_le_max_endpoints (A := ((polyCoeffsQ r z).1 : ℝ))
      (B := ((polyCoeffsQ r z).2.1 : ℝ)) hC_nonneg hu0 hu1
    simpa [upperBinQ] using hq
  rw [G_eq_half_integral_log_norm_sq,
    integral_split_uniform hN fun i hi ↦ intervalIntegrable_log_norm_ampFactor_sq_subset r
      (ofRatPair z) (by positivity) (by gcongr; exact Nat.cast_le.mpr (Nat.le_succ i))
      (by rw [div_le_one hN_pos]; exact Nat.cast_le.mpr (Finset.mem_range.mp hi))]
  have hsum_le :
      (∑ i ∈ Finset.range N,
        ∫ t in ((i : ℝ) / (N : ℝ))..(((i + 1 : ℕ) : ℝ) / (N : ℝ)),
          Real.log (‖ampFactor r (ofRatPair z) t‖ ^ 2)) ≤
      (1 / (N : ℝ)) * ∑ i ∈ Finset.range N, Real.log (upperBinQ r z N i : ℝ) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i hi ↦ hbin_le i (Finset.mem_range.mp hi)
  have hlog_prod :
      ∑ i ∈ Finset.range N, Real.log (upperBinQ r z N i : ℝ) =
        Real.log (((List.range N).map (upperBinQ r z N)).prod : ℝ) := by
    push_cast
    rw [List.map_map]
    change ∑ i ∈ Finset.range N, Real.log (upperBinQ r z N i : ℝ) =
      Real.log ((List.range N).map (fun i ↦ (upperBinQ r z N i : ℝ))).prod
    rw [prod_list_range_eq_finset_prod (fun i ↦ (upperBinQ r z N i : ℝ)) N,
      Real.log_prod fun i hi ↦ (hbin_pos i (Finset.mem_range.mp hi)).ne']
  have hprod_pos : (0 : ℝ) < (((List.range N).map (upperBinQ r z N)).prod : ℝ) := by
    push_cast
    rw [List.map_map]
    change (0 : ℝ) < ((List.range N).map (fun i ↦ (upperBinQ r z N i : ℝ))).prod
    rw [prod_list_range_eq_finset_prod (fun i ↦ (upperBinQ r z N i : ℝ)) N]
    exact Finset.prod_pos fun i hi ↦ hbin_pos i (Finset.mem_range.mp hi)
  have hlog_lt : Real.log (((List.range N).map (upperBinQ r z N)).prod : ℝ) < 0 := by
    rw [Real.log_neg_iff hprod_pos]
    exact_mod_cast hprod_lt
  have hmul_lt :
      (1 / (N : ℝ)) * ∑ i ∈ Finset.range N, Real.log (upperBinQ r z N i : ℝ) < 0 := by
    rw [hlog_prod]
    exact mul_neg_of_pos_of_neg (one_div_pos.mpr hN_pos) hlog_lt
  linarith

private def lowerBinQ (r : ℕ) (z : ℚ × ℚ) (N i : ℕ) : ℚ :=
  let (A, B, C) := polyCoeffsQ r z
  let ua := ((i : ℚ) / (N : ℚ)) ^ (r + 1)
  let ub := (((i + 1 : ℕ) : ℚ) / (N : ℚ)) ^ (r + 1)
  (A + B * ua + C * ua ^ 2) + min 0 (B + 2 * C * ua) * (ub - ua)

private def checkLowerGrid (r : ℕ) (z : ℚ × ℚ) (N : ℕ) : Bool :=
  let bins := (List.range N).map (lowerBinQ r z N)
  bins.all (fun m ↦ decide (0 < m)) && decide (1 < bins.prod)

private theorem G_gt_zero_of_checkLowerGrid {r : ℕ} {z : ℚ × ℚ} {N : ℕ} (hN : 0 < N)
    (hcert : checkLowerGrid r z N = true) :
    0 < G r (ofRatPair z) := by
  unfold checkLowerGrid at hcert
  rw [Bool.and_eq_true, List.all_eq_true, decide_eq_true_iff] at hcert
  rcases hcert with ⟨hall_pos, hprod_gt⟩
  have hC_nonneg : (0 : ℝ) ≤ ((polyCoeffsQ r z).2.2 : ℝ) := by
    dsimp [polyCoeffsQ]; positivity
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hbin_pos (i : ℕ) (hi : i < N) : (0 : ℝ) < (lowerBinQ r z N i : ℝ) := by
    have hmem : lowerBinQ r z N i ∈ (List.range N).map (lowerBinQ r z N) :=
      List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩
    exact_mod_cast decide_eq_true_iff.mp (hall_pos _ hmem)
  have hbin_ge (i : ℕ) (hi : i < N) :
      (1 / (N : ℝ)) * Real.log (lowerBinQ r z N i : ℝ) ≤
      ∫ t in ((i : ℝ) / (N : ℝ))..(((i + 1 : ℕ) : ℝ) / (N : ℝ)),
        Real.log (‖ampFactor r (ofRatPair z) t‖ ^ 2) := by
    have hab : (i : ℝ) / (N : ℝ) ≤ ((i + 1 : ℕ) : ℝ) / (N : ℝ) := by
      gcongr; exact Nat.cast_le.mpr (Nat.le_succ i)
    have ha0 : (0 : ℝ) ≤ (i : ℝ) / (N : ℝ) := by positivity
    have hb1 : ((i + 1 : ℕ) : ℝ) / (N : ℝ) ≤ 1 := by
      rw [div_le_one hN_pos]; exact Nat.cast_le.mpr hi
    have hint_r := intervalIntegrable_log_norm_ampFactor_sq_subset r (ofRatPair z) ha0 hab hb1
    have hconst_val :
        ∫ _ in ((i : ℝ) / (N : ℝ))..(((i + 1 : ℕ) : ℝ) / (N : ℝ)),
          Real.log (lowerBinQ r z N i : ℝ) =
        (1 / (N : ℝ)) * Real.log (lowerBinQ r z N i : ℝ) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
      congr 1
      push_cast
      field_simp [hN_pos.ne']
      ring
    rw [← hconst_val]
    refine intervalIntegral.integral_mono_on hab intervalIntegrable_const hint_r fun t ht ↦ ?_
    refine Real.log_le_log (hbin_pos i hi) ?_
    rw [norm_ampFactor_sq_eq_polyCoeffsQ]
    have hu0 : ((i : ℝ) / (N : ℝ)) ^ (r + 1) ≤ t ^ (r + 1) :=
      pow_le_pow_left₀ ha0 ht.1 (r + 1)
    have hu1 : t ^ (r + 1) ≤ (((i + 1 : ℕ) : ℝ) / (N : ℝ)) ^ (r + 1) :=
      pow_le_pow_left₀ (ha0.trans ht.1) ht.2 (r + 1)
    have hq := le_quad_lower (A := ((polyCoeffsQ r z).1 : ℝ)) (B := ((polyCoeffsQ r z).2.1 : ℝ))
      hC_nonneg hu0 hu1
    simpa [lowerBinQ] using hq
  rw [G_eq_half_integral_log_norm_sq,
    integral_split_uniform hN fun i hi ↦ intervalIntegrable_log_norm_ampFactor_sq_subset r
      (ofRatPair z) (by positivity) (by gcongr; exact Nat.cast_le.mpr (Nat.le_succ i))
      (by rw [div_le_one hN_pos]; exact Nat.cast_le.mpr (Finset.mem_range.mp hi))]
  have hsum_ge :
      (1 / (N : ℝ)) * ∑ i ∈ Finset.range N, Real.log (lowerBinQ r z N i : ℝ) ≤
      ∑ i ∈ Finset.range N,
        ∫ t in ((i : ℝ) / (N : ℝ))..(((i + 1 : ℕ) : ℝ) / (N : ℝ)),
          Real.log (‖ampFactor r (ofRatPair z) t‖ ^ 2) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i hi ↦ hbin_ge i (Finset.mem_range.mp hi)
  have hlog_prod :
      ∑ i ∈ Finset.range N, Real.log (lowerBinQ r z N i : ℝ) =
        Real.log (((List.range N).map (lowerBinQ r z N)).prod : ℝ) := by
    push_cast
    rw [List.map_map]
    change ∑ i ∈ Finset.range N, Real.log (lowerBinQ r z N i : ℝ) =
      Real.log ((List.range N).map (fun i ↦ (lowerBinQ r z N i : ℝ))).prod
    rw [prod_list_range_eq_finset_prod (fun i ↦ (lowerBinQ r z N i : ℝ)) N,
      Real.log_prod fun i hi ↦ (hbin_pos i (Finset.mem_range.mp hi)).ne']
  have hlog_gt : 0 < Real.log (((List.range N).map (lowerBinQ r z N)).prod : ℝ) := by
    refine Real.log_pos ?_
    exact_mod_cast hprod_gt
  have hmul_gt :
      0 < (1 / (N : ℝ)) * ∑ i ∈ Finset.range N, Real.log (lowerBinQ r z N i : ℝ) := by
    rw [hlog_prod]
    exact mul_pos (one_div_pos.mpr hN_pos) hlog_gt
  linarith

/-! ### 3. Exact Negative Value `G 0 (-2.1) < 0` (`\label{remark:as-ref}`) -/

private lemma integral_log_abs_from_zero' (c : ℝ) :
    ∫ s in (0 : ℝ)..c, Real.log |s| = c * Real.log |c| - c := by
  rcases lt_trichotomy c 0 with hc | rfl | hc
  · have hcongr : ∫ s in (0 : ℝ)..c, Real.log |s| = ∫ s in (0 : ℝ)..c, Real.log s := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards with s hs
      rw [Set.uIoc_of_ge hc.le] at hs
      rw [abs_of_nonpos hs.2, Real.log_neg_eq_log]
    rw [hcongr, integral_log]
    simp only [zero_mul, sub_zero, add_zero, abs_of_neg hc, Real.log_neg_eq_log]
  · simp
  · have hcongr : ∫ s in (0 : ℝ)..c, Real.log |s| = ∫ s in (0 : ℝ)..c, Real.log s := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards with s hs
      rw [Set.uIoc_of_le hc.le] at hs
      rw [abs_of_pos hs.1]
    rw [hcongr, integral_log]
    simp only [zero_mul, sub_zero, add_zero, abs_of_pos hc]

/-- Exact evaluation and upper bound `G 0 (-21 / 10 : ℂ) < 0`. -/
theorem G_zero_neg21_lt_zero : G 0 ((-21 / 10 : ℝ) : ℂ) < 0 := by
  have hamp (t : ℝ) :
      ‖ampFactor 0 ((-21 / 10 : ℝ) : ℂ) t‖ = (441 / 100 : ℝ) * |t - 110 / 441| := by
    rw [ampFactor_real_eq, Complex.norm_real, Real.norm_eq_abs, Finset.sum_range_succ,
      Finset.sum_range_one]
    simp only [Nat.zero_add, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one,
      Nat.factorial_one]
    have hid : (1 : ℝ) + (-21 / 10) + t * (-21 / 10) ^ 2 =
        (441 / 100 : ℝ) * (t - 110 / 441) := by ring
    rw [hid, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 441 / 100)]
  have hint_log : IntervalIntegrable (fun t : ℝ ↦ Real.log |t - 110 / 441|) volume 0 1 := by
    have h0 (c : ℝ) : IntervalIntegrable (fun s : ℝ ↦ Real.log |s|) volume 0 c := by
      refine intervalIntegral.intervalIntegrable_log'.congr fun s hs ↦ ?_
      rcases le_total 0 c with h | h
      · rw [Set.uIoc_of_le h] at hs; rw [abs_of_pos hs.1]
      · rw [Set.uIoc_of_ge h] at hs; rw [abs_of_nonpos hs.2, Real.log_neg_eq_log]
    have hshift := (h0 (0 - 110 / 441)).symm.trans (h0 (1 - 110 / 441))
    simpa [sub_eq_add_neg] using hshift.comp_sub_right (110 / 441 : ℝ)
  have hG_eq :
      G 0 ((-21 / 10 : ℝ) : ℂ) =
        (331 / 441 : ℝ) * Real.log (331 / 100) + (110 / 441 : ℝ) * Real.log (110 / 100) - 1 := by
    rw [G_def]
    have hcongr :
        ∫ t in (0 : ℝ)..1, Real.log ‖ampFactor 0 ((-21 / 10 : ℝ) : ℂ) t‖ =
          ∫ t in (0 : ℝ)..1, (Real.log (441 / 100) + Real.log |t - 110 / 441|) := by
      have hae : ∀ᵐ t : ℝ ∂(volume.restrict (Set.uIoc (0 : ℝ) 1)), t ≠ 110 / 441 := by
        rw [Set.uIoc_of_le (zero_le_one : (0 : ℝ) ≤ 1),
          ae_iff, Measure.restrict_apply' measurableSet_Ioc]
        have hsub : {t : ℝ | ¬ t ≠ (110 / 441 : ℝ)} ∩ Set.Ioc 0 1 ⊆ {(110 / 441 : ℝ)} := by
          intro t ht; simpa using ht.1
        exact measure_mono_null hsub (measure_singleton _)
      refine intervalIntegral.integral_congr_ae (ae_imp_of_ae_restrict (hae.mono fun t hne ↦ ?_))
      rw [hamp t, Real.log_mul (by norm_num) (abs_pos.mpr (sub_ne_zero.mpr hne)).ne']
    rw [hcongr, intervalIntegral.integral_add intervalIntegrable_const hint_log,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul]
    have hsub_int : ∫ t in (0 : ℝ)..1, Real.log |t - 110 / 441| =
        (331 / 441 : ℝ) * Real.log (331 / 441) + (110 / 441 : ℝ) * Real.log (110 / 441) - 1 := by
      have hc := intervalIntegral.integral_comp_sub_right (fun s ↦ Real.log |s|) (110 / 441 : ℝ)
        (a := 0) (b := 1)
      rw [hc]
      have hsplit :
          ∫ s in ((0 : ℝ) - 110 / 441)..((1 : ℝ) - 110 / 441), Real.log |s| =
            (∫ s in (0 : ℝ)..(1 - 110 / 441), Real.log |s|) -
              (∫ s in (0 : ℝ)..(0 - 110 / 441), Real.log |s|) := by
        have h0a : IntervalIntegrable (fun s : ℝ ↦ Real.log |s|) volume (0 - 110 / 441) 0 := by
          refine intervalIntegral.intervalIntegrable_log'.congr fun s hs ↦ ?_
          rw [Set.uIoc_of_le (by norm_num)] at hs; rw [abs_of_nonpos hs.2, Real.log_neg_eq_log]
        have h0b : IntervalIntegrable (fun s : ℝ ↦ Real.log |s|) volume 0 (1 - 110 / 441) := by
          refine intervalIntegral.intervalIntegrable_log'.congr fun s hs ↦ ?_
          rw [Set.uIoc_of_le (by norm_num)] at hs; rw [abs_of_pos hs.1]
        have hadj := intervalIntegral.integral_add_adjacent_intervals h0a h0b
        have hsymm : ∫ s in ((0 : ℝ) - 110 / 441)..0, Real.log |s| =
            -∫ s in (0 : ℝ)..(0 - 110 / 441), Real.log |s| :=
          intervalIntegral.integral_symm _ _
        linarith
      rw [hsplit, integral_log_abs_from_zero', integral_log_abs_from_zero']
      have ha1 : |(1 : ℝ) - 110 / 441| = 331 / 441 := by norm_num
      have ha2 : |(0 : ℝ) - 110 / 441| = 110 / 441 := by norm_num
      rw [ha1, ha2]
      ring
    rw [hsub_int]
    have hlog441 : Real.log (441 / 100 : ℝ) = 2 * Real.log (21 / 10 : ℝ) := by
      rw [show (441 / 100 : ℝ) = (21 / 10 : ℝ) ^ 2 by norm_num, Real.log_pow]
      ring
    have hlog331_441 : Real.log (331 / 441 : ℝ) =
        Real.log (331 / 100 : ℝ) - 2 * Real.log (21 / 10 : ℝ) := by
      rw [show (331 / 441 : ℝ) = (331 / 100 : ℝ) / (21 / 10 : ℝ) ^ 2 by norm_num,
        Real.log_div (by norm_num) (by norm_num), Real.log_pow]
      ring
    have hlog110_441 : Real.log (110 / 441 : ℝ) =
        Real.log (110 / 100 : ℝ) - 2 * Real.log (21 / 10 : ℝ) := by
      rw [show (110 / 441 : ℝ) = (110 / 100 : ℝ) / (21 / 10 : ℝ) ^ 2 by norm_num,
        Real.log_div (by norm_num) (by norm_num), Real.log_pow]
      ring
    rw [hlog441, hlog331_441, hlog110_441]
    ring
  have hlog110 : Real.log (110 / 100 : ℝ) ≤ 1 / 10 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 110 / 100)]
  have hlog331 : Real.log (331 / 100 : ℝ) ≤ 331 / (100 * Real.exp 1) := by
    have hdiv : Real.log ((331 / 100 : ℝ) / Real.exp 1) = Real.log (331 / 100) - 1 := by
      rw [Real.log_div (by norm_num) (Real.exp_ne_zero 1), Real.log_exp]
    have hle := Real.log_le_sub_one_of_pos
      (div_pos (by norm_num : (0 : ℝ) < 331 / 100) (Real.exp_pos 1))
    have hrew : (331 / 100 : ℝ) / Real.exp 1 = 331 / (100 * Real.exp 1) := by ring
    linarith
  have hexp_gt : (8 / 3 : ℝ) ≤ Real.exp 1 := by
    have hsum := Real.sum_le_exp_of_nonneg (zero_le_one : (0 : ℝ) ≤ 1) 4
    simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hsum
    norm_num at hsum
    linarith
  have hquot : 331 / (100 * Real.exp 1) ≤ 331 / (100 * (8 / 3)) := by gcongr
  rw [hG_eq]
  nlinarith

/-! ### 4. Counterexamples to Monotonicity, Inclusion, Half-Plane Containment, and Convexity -/

/-- Counterexample (`\label{remark:inclusions}`, part a): `z_a = -0.6 + 2.8i` lies in
`refRegion 2 \ refRegion 3`, so `refRegion r ⊆ refRegion (r + 1)` fails in general. -/
theorem not_refRegion_subset_succ : ∃ r : ℕ, ¬ (refRegion r ⊆ refRegion (r + 1)) := by
  refine ⟨2, fun hsub ↦ ?_⟩
  let za : ℂ := ofRatPair (-3 / 5, 14 / 5)
  have h2 : hatF 2 za ^ 2 = 253409 / 360000 := by
    rw [hatF_sq_eq_hatFSqQ]; norm_num [hatFSqQ, expTaylorQ, cpowQ, cmulQ, caddQ]
  have h3 : hatF 3 za ^ 2 = 5828357 / 5625000 := by
    rw [hatF_sq_eq_hatFSqQ]; norm_num [hatFSqQ, expTaylorQ, cpowQ, cmulQ, caddQ]
  have hmem2 : za ∈ refRegion 2 := by
    rw [mem_refRegion_iff]; nlinarith [hatF_nonneg 2 za]
  have hnot3 : za ∉ refRegion 3 := by
    rw [mem_refRegion_iff]; nlinarith [hatF_nonneg 3 za]
  exact hnot3 (hsub hmem2)

/-- Counterexample (`\label{remark:inclusions}`, part b): `z_b = -0.03 + 1.9i` lies in
`msRegion 2 \ msRegion 3`, so `msRegion r ⊆ msRegion (r + 1)` fails in general. -/
theorem not_msRegion_subset_succ : ∃ r : ℕ, ¬ (msRegion r ⊆ msRegion (r + 1)) := by
  refine ⟨2, fun hsub ↦ ?_⟩
  let zb : ℂ := ofRatPair (-3 / 100, 19 / 10)
  have h2 : F 2 zb = 2460549996776228711 / 2520000000000000000 := by
    rw [F_eq_fValQ]; norm_num [fValQ, polyCoeffsQ, expTaylorQ, cpowQ, cmulQ, caddQ]
  have h3 : F 3 zb = 531703423127449318399669 / 518400000000000000000000 := by
    rw [F_eq_fValQ]; norm_num [fValQ, polyCoeffsQ, expTaylorQ, cpowQ, cmulQ, caddQ]
  have hmem2 : zb ∈ msRegion 2 := by rw [mem_msRegion_iff]; linarith
  have hnot3 : zb ∉ msRegion 3 := by rw [mem_msRegion_iff]; linarith
  exact hnot3 (hsub hmem2)

/-- Counterexample (`\label{remark:inclusions}`, part c): `z_c = -0.25 + 2.75i` lies in
`asRegion 3 \ asRegion 4`, so `asRegion r ⊆ asRegion (r + 1)` fails in general. -/
theorem not_asRegion_subset_succ : ∃ r : ℕ, ¬ (asRegion r ⊆ asRegion (r + 1)) := by
  refine ⟨3, fun hsub ↦ ?_⟩
  let zc : ℂ := ofRatPair (-1 / 4, 11 / 4)
  have hcert3 : checkUpperGrid 3 (-1 / 4, 11 / 4) 8 = true := by
    norm_num [checkUpperGrid, upperBinQ, polyCoeffsQ, expTaylorQ, cpowQ, cmulQ, caddQ,
      List.range_succ]
  have hcert4 : checkLowerGrid 4 (-1 / 4, 11 / 4) 12 = true := by
    norm_num [checkLowerGrid, lowerBinQ, polyCoeffsQ, expTaylorQ, cpowQ, cmulQ, caddQ,
      List.range_succ]
  have hG3 : G 3 zc < 0 := G_lt_zero_of_checkUpperGrid (by norm_num : 0 < 8) hcert3
  have hG4 : 0 < G 4 zc := G_gt_zero_of_checkLowerGrid (by norm_num : 0 < 12) hcert4
  have hmem3 : zc ∈ asRegion 3 := (mem_asRegion_iff 3 zc).mpr hG3
  have hnot4 : zc ∉ asRegion 4 := by rw [mem_asRegion_iff]; linarith
  exact hnot4 (hsub hmem3)

/-- Counterexample (`\label{remark:as-ref}`, first part): `z_1 = -2.1` lies in
`asRegion 0 \ refRegion 0`. -/
theorem not_asRegion_subset_refRegion : ∃ r : ℕ, ¬ (asRegion r ⊆ refRegion r) := by
  refine ⟨0, fun hsub ↦ ?_⟩
  let z1 : ℂ := ((-21 / 10 : ℝ) : ℂ)
  have hmem_as : z1 ∈ asRegion 0 := (mem_asRegion_iff 0 z1).mpr G_zero_neg21_lt_zero
  have hhat : hatF 0 z1 = 221 / 200 := by
    have hz1 : z1 = ofRatPair (-21 / 10, 0) := by simp [z1, ofRatPair]
    have hsq : hatF 0 z1 ^ 2 = (221 / 200 : ℝ) ^ 2 := by
      rw [hz1, hatF_sq_eq_hatFSqQ]; norm_num [hatFSqQ, expTaylorQ, cpowQ, cmulQ, caddQ]
    nlinarith [hatF_nonneg 0 z1]
  have hnot_ref : z1 ∉ refRegion 0 := by rw [mem_refRegion_iff]; linarith
  exact hnot_ref (hsub hmem_as)

/-- Counterexample (`\label{remark:as-ref}`, second part): `z_2 = -1 + 1.6i` lies in
`refRegion 0 \ asRegion 0`. -/
theorem not_refRegion_subset_asRegion : ∃ r : ℕ, ¬ (refRegion r ⊆ asRegion r) := by
  refine ⟨0, fun hsub ↦ ?_⟩
  let z2 : ℂ := ofRatPair (-1, 8 / 5)
  have hhat : hatF 0 z2 ^ 2 = (39 / 50 : ℝ) ^ 2 := by
    rw [hatF_sq_eq_hatFSqQ]; norm_num [hatFSqQ, expTaylorQ, cpowQ, cmulQ, caddQ]
  have hmem_ref : z2 ∈ refRegion 0 := by
    rw [mem_refRegion_iff]; nlinarith [hatF_nonneg 0 z2]
  have hcert0 : checkLowerGrid 0 (-1, 8 / 5) 10 = true := by
    norm_num [checkLowerGrid, lowerBinQ, polyCoeffsQ, expTaylorQ, cpowQ, cmulQ, caddQ,
      List.range_succ]
  have hG0 : 0 < G 0 z2 := G_gt_zero_of_checkLowerGrid (by norm_num : 0 < 10) hcert0
  have hnot_as : z2 ∉ asRegion 0 := by rw [mem_asRegion_iff]; linarith
  exact hnot_as (hsub hmem_ref)

/-- Witness (`\label{remark:Cminus}`): `z = 0.01 + i` lies in
`msRegion 1 ∩ refRegion 1 ∩ asRegion 1` and has strictly positive real part. -/
theorem witness_posRe_mem_inter :
    let z : ℂ := (1 / 100 : ℂ) + Complex.I
    0 < z.re ∧ z ∈ msRegion 1 ∩ refRegion 1 ∩ asRegion 1 := by
  dsimp only
  let z : ℂ := ofRatPair (1 / 100, 1)
  have hz_eq : (1 / 100 : ℂ) + Complex.I = z := by simp [z, ofRatPair]
  rw [hz_eq]
  have hre : 0 < z.re := by simp [z, ofRatPair]
  have hF1 : F 1 z = 19772000147001 / 20000000000000 := by
    rw [F_eq_fValQ]; norm_num [fValQ, polyCoeffsQ, expTaylorQ, cpowQ, cmulQ, caddQ]
  have hms : z ∈ msRegion 1 := by rw [mem_msRegion_iff]; linarith
  have hboth := msRegion_subset_refRegion_inter_asRegion 1 hms
  exact ⟨hre, ⟨hms, hboth.1⟩, hboth.2⟩

/-- Counterexample (`\label{remark:Cminus}`): `msRegion 1` is not contained in the open left
half-plane `{z : ℂ | z.re < 0}`. -/
theorem not_msRegion_subset_leftHalfPlane : ∃ r : ℕ, ¬ (msRegion r ⊆ {z : ℂ | z.re < 0}) := by
  refine ⟨1, fun hsub ↦ ?_⟩
  obtain ⟨hre, hmem⟩ := witness_posRe_mem_inter
  have hlt : ((1 / 100 : ℂ) + Complex.I).re < 0 := hsub hmem.1.1
  linarith

/-- Counterexample (`\label{remark:Cminus}`): `refRegion 1` is not contained in
`{z : ℂ | z.re < 0}`. -/
theorem not_refRegion_subset_leftHalfPlane : ∃ r : ℕ, ¬ (refRegion r ⊆ {z : ℂ | z.re < 0}) := by
  refine ⟨1, fun hsub ↦ ?_⟩
  obtain ⟨hre, hmem⟩ := witness_posRe_mem_inter
  have hlt : ((1 / 100 : ℂ) + Complex.I).re < 0 := hsub hmem.1.2
  linarith

/-- Counterexample (`\label{remark:Cminus}`): `asRegion 1` is not contained in
`{z : ℂ | z.re < 0}`. -/
theorem not_asRegion_subset_leftHalfPlane : ∃ r : ℕ, ¬ (asRegion r ⊆ {z : ℂ | z.re < 0}) := by
  refine ⟨1, fun hsub ↦ ?_⟩
  obtain ⟨hre, hmem⟩ := witness_posRe_mem_inter
  have hlt : ((1 / 100 : ℂ) + Complex.I).re < 0 := hsub hmem.2
  linarith

/-- Real-axis restriction (`\label{remark:convex}`): for every `r : ℕ`, any real point
`(x : ℂ)` in `msRegion r ∪ refRegion r ∪ asRegion r` satisfies `x < 0`. -/
theorem union_stabilityRegions_inter_real_subset_neg (r : ℕ) (x : ℝ)
    (hx : (x : ℂ) ∈ msRegion r ∪ refRegion r ∪ asRegion r) :
    x < 0 := by
  by_contra hge
  push Not at hge
  have hge1 : ∀ t ∈ Set.Icc (0 : ℝ) 1, 1 ≤ ‖ampFactor r (x : ℂ) t‖ := by
    intro t ht
    have hre := ampFactor_real_nonneg_ge_one r hge ht.1
    exact hre.trans (Complex.re_le_norm _)
  have hF_ge : 1 ≤ F r (x : ℂ) := by
    rw [F_def]
    calc (1 : ℝ) = ∫ _ in (0 : ℝ)..1, (1 : ℝ) := by simp
      _ ≤ ∫ t in (0 : ℝ)..1, ‖ampFactor r (x : ℂ) t‖ ^ 2 := by
          refine intervalIntegral.integral_mono_on (zero_le_one : (0 : ℝ) ≤ 1)
            intervalIntegrable_const
            ((continuous_ampFactor r (x : ℂ)).norm.pow 2 |>.intervalIntegrable 0 1)
            fun t ht ↦ ?_
          have h1 := hge1 t ht
          nlinarith
  have hG_ge : 0 ≤ G r (x : ℂ) := by
    rw [G_def]
    refine intervalIntegral.integral_nonneg (zero_le_one : (0 : ℝ) ≤ 1) fun t ht ↦ ?_
    exact Real.log_nonneg (hge1 t ht)
  have hhat_ge : 1 ≤ hatF r (x : ℂ) := by
    rw [hatF_def, Dahlquist.expTaylorPoly_def]
    dsimp only
    have hreal : (∑ j ∈ Finset.range (r + 3), (x : ℂ) ^ j / (j.factorial : ℂ)) =
        ((∑ j ∈ Finset.range (r + 3), x ^ j / (j.factorial : ℝ) : ℝ) : ℂ) := by
      push_cast
      rfl
    rw [hreal, Complex.norm_real, Real.norm_eq_abs]
    have hsum_ge : (1 : ℝ) ≤ ∑ j ∈ Finset.range (r + 3), x ^ j / (j.factorial : ℝ) := by
      rw [Finset.sum_range_succ']
      simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one]
      have hnonneg : (0 : ℝ) ≤ ∑ k ∈ Finset.range (r + 2),
          x ^ (k + 1) / ((k + 1).factorial : ℝ) :=
        Finset.sum_nonneg fun k _ ↦ by positivity
      linarith
    exact hsum_ge.trans (le_abs_self _)
  rcases hx with (hms | href) | has
  · rw [mem_msRegion_iff] at hms; linarith
  · rw [mem_refRegion_iff] at href; linarith
  · rw [mem_asRegion_iff] at has; linarith

/-- Counterexample (`\label{remark:convex}`): `msRegion 1` is not convex over `ℝ`. -/
theorem not_convex_msRegion : ∃ r : ℕ, ¬ Convex ℝ (msRegion r) := by
  refine ⟨1, fun hconv ↦ ?_⟩
  let z1 : ℂ := (1 / 100 : ℂ) + Complex.I
  let z2 : ℂ := star z1
  obtain ⟨_, hmem⟩ := witness_posRe_mem_inter
  have hz1 : z1 ∈ msRegion 1 := hmem.1.1
  have hz2 : z2 ∈ msRegion 1 := (star_mem_msRegion_iff 1 z1).mpr hz1
  have hmid : (1 / 2 : ℝ) • z1 + (1 / 2 : ℝ) • z2 ∈ msRegion 1 :=
    hconv hz1 hz2 (by norm_num) (by norm_num) (by norm_num)
  have hmid_eq : (1 / 2 : ℝ) • z1 + (1 / 2 : ℝ) • z2 = ((1 / 100 : ℝ) : ℂ) := by
    apply Complex.ext
    · simp [z1, z2, Complex.real_smul]; norm_num
    · simp [z1, z2, Complex.real_smul]
  rw [hmid_eq] at hmid
  have hneg := union_stabilityRegions_inter_real_subset_neg 1 (1 / 100) (Or.inl (Or.inl hmid))
  linarith

/-- Counterexample (`\label{remark:convex}`): `refRegion 1` is not convex over `ℝ`. -/
theorem not_convex_refRegion : ∃ r : ℕ, ¬ Convex ℝ (refRegion r) := by
  refine ⟨1, fun hconv ↦ ?_⟩
  let z1 : ℂ := (1 / 100 : ℂ) + Complex.I
  let z2 : ℂ := star z1
  obtain ⟨_, hmem⟩ := witness_posRe_mem_inter
  have hz1 : z1 ∈ refRegion 1 := hmem.1.2
  have hz2 : z2 ∈ refRegion 1 := (star_mem_refRegion_iff 1 z1).mpr hz1
  have hmid : (1 / 2 : ℝ) • z1 + (1 / 2 : ℝ) • z2 ∈ refRegion 1 :=
    hconv hz1 hz2 (by norm_num) (by norm_num) (by norm_num)
  have hmid_eq : (1 / 2 : ℝ) • z1 + (1 / 2 : ℝ) • z2 = ((1 / 100 : ℝ) : ℂ) := by
    apply Complex.ext
    · simp [z1, z2, Complex.real_smul]; norm_num
    · simp [z1, z2, Complex.real_smul]
  rw [hmid_eq] at hmid
  have hneg := union_stabilityRegions_inter_real_subset_neg 1 (1 / 100) (Or.inl (Or.inr hmid))
  linarith

/-- Counterexample (`\label{remark:convex}`): `asRegion 1` is not convex over `ℝ`. -/
theorem not_convex_asRegion : ∃ r : ℕ, ¬ Convex ℝ (asRegion r) := by
  refine ⟨1, fun hconv ↦ ?_⟩
  let z1 : ℂ := (1 / 100 : ℂ) + Complex.I
  let z2 : ℂ := star z1
  obtain ⟨_, hmem⟩ := witness_posRe_mem_inter
  have hz1 : z1 ∈ asRegion 1 := hmem.2
  have hz2 : z2 ∈ asRegion 1 := (star_mem_asRegion_iff 1 z1).mpr hz1
  have hmid : (1 / 2 : ℝ) • z1 + (1 / 2 : ℝ) • z2 ∈ asRegion 1 :=
    hconv hz1 hz2 (by norm_num) (by norm_num) (by norm_num)
  have hmid_eq : (1 / 2 : ℝ) • z1 + (1 / 2 : ℝ) • z2 = ((1 / 100 : ℝ) : ℂ) := by
    apply Complex.ext
    · simp [z1, z2, Complex.real_smul]; norm_num
    · simp [z1, z2, Complex.real_smul]
  rw [hmid_eq] at hmid
  have hneg := union_stabilityRegions_inter_real_subset_neg 1 (1 / 100) (Or.inr hmid)
  linarith

/-! ### 5. Counterexamples to the Missing-Square Slip in `\eqref{eq:F}` and `\eqref{eq:MS}` -/

/-- Counterexample to the unsquared integrand in `\eqref{eq:F}` (line 281): at `r = 0` and
`z = -5/3`, `∫_0^1 |f_{0,z}(t)| dt = 397/450` whereas
`F 0 z = ∫_0^1 |f_{0,z}(t)|^2 dt = 283/243`. -/
theorem erratum_eq_F_missing_square :
    let z : ℂ := ((-5 / 3 : ℝ) : ℂ)
    (∫ t in (0 : ℝ)..1, ‖ampFactor 0 z t‖) = 397 / 450 ∧
      F 0 z = 283 / 243 ∧
      (∫ t in (0 : ℝ)..1, ‖ampFactor 0 z t‖) ≠ F 0 z := by
  dsimp only
  let z : ℂ := ((-5 / 3 : ℝ) : ℂ)
  have hF : F 0 z = 283 / 243 := by
    have hz_eq : z = ofRatPair (-5 / 3, 0) := by simp [z, ofRatPair]
    rw [hz_eq, F_eq_fValQ]
    norm_num [fValQ, polyCoeffsQ, expTaylorQ, cpowQ, cmulQ, caddQ]
  have hamp (t : ℝ) : ‖ampFactor 0 z t‖ = |(25 / 9 : ℝ) * t - 2 / 3| := by
    dsimp [z]
    rw [ampFactor_real_eq, Complex.norm_real, Real.norm_eq_abs, Finset.sum_range_succ,
      Finset.sum_range_one]
    simp only [Nat.zero_add, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one,
      Nat.factorial_one]
    congr 1
    ring
  have hi1 : IntervalIntegrable (fun t : ℝ ↦ |(25 / 9 : ℝ) * t - 2 / 3|) volume 0 (6 / 25) :=
    (Continuous.intervalIntegrable (by fun_prop) 0 (6 / 25))
  have hi2 : IntervalIntegrable (fun t : ℝ ↦ |(25 / 9 : ℝ) * t - 2 / 3|) volume (6 / 25) 1 :=
    (Continuous.intervalIntegrable (by fun_prop) (6 / 25) 1)
  have hint1 : ∫ t in (0 : ℝ)..(6 / 25), |(25 / 9 : ℝ) * t - 2 / 3| =
      ∫ t in (0 : ℝ)..(6 / 25), (2 / 3 - (25 / 9 : ℝ) * t) := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le (by norm_num)] at ht
    rw [abs_of_nonpos (by linarith [ht.2])]
    ring
  have hint2 : ∫ t in (6 / 25 : ℝ)..1, |(25 / 9 : ℝ) * t - 2 / 3| =
      ∫ t in (6 / 25 : ℝ)..1, ((25 / 9 : ℝ) * t - 2 / 3) := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le (by norm_num)] at ht
    exact abs_of_nonneg (by linarith [ht.1])
  have hint1_eval : ∫ t in (0 : ℝ)..(6 / 25), (2 / 3 - (25 / 9 : ℝ) * t) = 2 / 25 := by
    rw [intervalIntegral.integral_sub (f := fun _ : ℝ ↦ (2 / 3 : ℝ))
      (g := fun t : ℝ ↦ (25 / 9 : ℝ) * t) intervalIntegrable_const
      ((continuous_const.mul continuous_id').intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, integral_id]
    norm_num
  have hint2_eval : ∫ t in (6 / 25 : ℝ)..1, ((25 / 9 : ℝ) * t - 2 / 3) = 361 / 450 := by
    rw [intervalIntegral.integral_sub (f := fun t : ℝ ↦ (25 / 9 : ℝ) * t)
      (g := fun _ : ℝ ↦ (2 / 3 : ℝ))
      ((continuous_const.mul continuous_id').intervalIntegrable _ _) intervalIntegrable_const,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, integral_id]
    norm_num
  have hunsquared : (∫ t in (0 : ℝ)..1, ‖ampFactor 0 z t‖) = 397 / 450 := by
    simp_rw [hamp]
    rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2, hint1, hint2,
      hint1_eval, hint2_eval]
    norm_num
  exact ⟨hunsquared, hF, by dsimp [z] at hunsquared hF; linarith⟩

/-- Counterexample to the unsquared characterization in `\eqref{eq:MS}` (line 286):
`z = -5/3` satisfies `∫_0^1 |f_{0,z}(t)| dt < 1` yet `z ∉ msRegion 0`. -/
theorem erratum_eq_MS_membership_inequivalent :
    let z : ℂ := ((-5 / 3 : ℝ) : ℂ)
    (∫ t in (0 : ℝ)..1, ‖ampFactor 0 z t‖) < 1 ∧ z ∉ msRegion 0 := by
  dsimp only
  obtain ⟨hunsquared, hF, _⟩ := erratum_eq_F_missing_square
  refine ⟨by linarith, fun hmem ↦ ?_⟩
  rw [mem_msRegion_iff] at hmem
  linarith

end Papers.arxiv_2205_10908
