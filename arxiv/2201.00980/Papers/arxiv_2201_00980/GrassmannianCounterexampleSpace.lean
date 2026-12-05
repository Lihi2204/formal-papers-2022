module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. Mahesh Krishna, "Discrete and Continuous
   Welch Bounds for Banach Spaces with Applications", Journal of Classical Analysis, Vol. 22,
   No. 2 (2023), 81-111, arXiv:2201.00980 (https://arxiv.org/abs/2201.00980),
   DOI: https://doi.org/10.7153/jca-2023-22-07. Original paper copyright (c) 2022 the author(s),
   licensed under CC-BY-4.0 (http://creativecommons.org/licenses/by/4.0/), provided without
   warranties (https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs formalized in Lean 4; no endorsement by the original author is implied.
   See README.md.
-/

public import Papers.arxiv_2201_00980.GrassmannianCounterexampleDefs
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Smooth Strictly Convex 2D Real Banach Space `CEPlane`

Constructs the smooth strictly convex 2-dimensional real Banach space `CEPlane` with polar norm
`‖(r cos φ, r sin φ)‖ = r * ceG φ`, establishes supporting duality and uniqueness of supporting
functionals, characterizes admissible unit-norm diagonalizable nonnegative discrete approximate
Schauder frames of length `3` on `CEPlane` in terms of `ceDetS`, and reduces admissibility and
frame correlation to monotone Weierstrass coordinates `(h, u)`.

All results are proved under standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2201_00980

/-! ### Analytic properties of the radial gauge `ceG` -/

private lemma cos_add_mul_two_pi (k : ℕ) (x : ℝ) :
    Real.cos (x + (k : ℝ) * (2 * Real.pi)) = Real.cos x := by
  rw [show (k : ℝ) * (2 * Real.pi) = ((k : ℤ) : ℝ) * (2 * Real.pi) by simp]
  exact Real.cos_add_int_mul_two_pi x k

private lemma sin_add_mul_two_pi (k : ℕ) (x : ℝ) :
    Real.sin (x + (k : ℝ) * (2 * Real.pi)) = Real.sin x := by
  rw [show (k : ℝ) * (2 * Real.pi) = ((k : ℤ) : ℝ) * (2 * Real.pi) by simp]
  exact Real.sin_add_int_mul_two_pi x k

private lemma ceG_add_pi (φ : ℝ) : ceG (φ + Real.pi) = ceG φ := by
  simp only [ceG_def]
  have c2 : Real.cos (2 * (φ + Real.pi)) = Real.cos (2 * φ) := by
    rw [show 2 * (φ + Real.pi) = 2 * φ + ((1 : ℕ) : ℝ) * (2 * Real.pi) by push_cast; ring]
    exact cos_add_mul_two_pi 1 (2 * φ)
  have c4 : Real.cos (4 * (φ + Real.pi)) = Real.cos (4 * φ) := by
    rw [show 4 * (φ + Real.pi) = 4 * φ + ((2 : ℕ) : ℝ) * (2 * Real.pi) by push_cast; ring]
    exact cos_add_mul_two_pi 2 (4 * φ)
  have s4 : Real.sin (4 * (φ + Real.pi)) = Real.sin (4 * φ) := by
    rw [show 4 * (φ + Real.pi) = 4 * φ + ((2 : ℕ) : ℝ) * (2 * Real.pi) by push_cast; ring]
    exact sin_add_mul_two_pi 2 (4 * φ)
  have c6 : Real.cos (6 * (φ + Real.pi)) = Real.cos (6 * φ) := by
    rw [show 6 * (φ + Real.pi) = 6 * φ + ((3 : ℕ) : ℝ) * (2 * Real.pi) by push_cast; ring]
    exact cos_add_mul_two_pi 3 (6 * φ)
  have s6 : Real.sin (6 * (φ + Real.pi)) = Real.sin (6 * φ) := by
    rw [show 6 * (φ + Real.pi) = 6 * φ + ((3 : ℕ) : ℝ) * (2 * Real.pi) by push_cast; ring]
    exact sin_add_mul_two_pi 3 (6 * φ)
  have c8 : Real.cos (8 * (φ + Real.pi)) = Real.cos (8 * φ) := by
    rw [show 8 * (φ + Real.pi) = 8 * φ + ((4 : ℕ) : ℝ) * (2 * Real.pi) by push_cast; ring]
    exact cos_add_mul_two_pi 4 (8 * φ)
  have s8 : Real.sin (8 * (φ + Real.pi)) = Real.sin (8 * φ) := by
    rw [show 8 * (φ + Real.pi) = 8 * φ + ((4 : ℕ) : ℝ) * (2 * Real.pi) by push_cast; ring]
    exact sin_add_mul_two_pi 4 (8 * φ)
  have c10 : Real.cos (10 * (φ + Real.pi)) = Real.cos (10 * φ) := by
    rw [show 10 * (φ + Real.pi) = 10 * φ + ((5 : ℕ) : ℝ) * (2 * Real.pi) by push_cast; ring]
    exact cos_add_mul_two_pi 5 (10 * φ)
  have s10 : Real.sin (10 * (φ + Real.pi)) = Real.sin (10 * φ) := by
    rw [show 10 * (φ + Real.pi) = 10 * φ + ((5 : ℕ) : ℝ) * (2 * Real.pi) by push_cast; ring]
    exact sin_add_mul_two_pi 5 (10 * φ)
  rw [c2, c4, s4, c6, s6, c8, s8, c10, s10]

private lemma ceG_sub_pi (φ : ℝ) : ceG (φ - Real.pi) = ceG φ := by
  have h := ceG_add_pi (φ - Real.pi)
  rw [sub_add_cancel] at h
  exact h.symm

private lemma ceG_add_int_mul_pi (φ : ℝ) (k : ℤ) : ceG (φ + k * Real.pi) = ceG φ := by
  induction k using Int.induction_on with
  | zero => simp
  | succ n ih =>
    push_cast at ih ⊢
    rw [show φ + ((n : ℝ) + 1) * Real.pi = (φ + (n : ℝ) * Real.pi) + Real.pi by ring,
      ceG_add_pi, ih]
  | pred n ih =>
    push_cast at ih ⊢
    rw [show φ + (-(n : ℝ) - 1) * Real.pi = (φ + -(n : ℝ) * Real.pi) - Real.pi by ring,
      ceG_sub_pi, ih]

private lemma ceG_ge_four_fifths (φ : ℝ) : (4 / 5 : ℝ) ≤ ceG φ := by
  rw [ceG_def]
  linarith [Real.neg_one_le_cos (2 * φ), Real.neg_one_le_cos (4 * φ), Real.neg_one_le_sin (4 * φ),
    Real.cos_le_one (6 * φ), Real.sin_le_one (6 * φ), Real.cos_le_one (8 * φ),
    Real.sin_le_one (8 * φ), Real.cos_le_one (10 * φ), Real.neg_one_le_sin (10 * φ)]

private lemma ceG_pos (φ : ℝ) : 0 < ceG φ :=
  lt_of_lt_of_le (by norm_num) (ceG_ge_four_fifths φ)

private lemma hasDerivAt_cos_mul (c φ : ℝ) :
    HasDerivAt (fun x ↦ Real.cos (c * x)) (-(c * Real.sin (c * φ))) φ := by
  have h1 : HasDerivAt (fun x ↦ c * x) c φ := by simpa using (hasDerivAt_id φ).const_mul c
  convert h1.cos using 1; ring

private lemma hasDerivAt_sin_mul (c φ : ℝ) :
    HasDerivAt (fun x ↦ Real.sin (c * x)) (c * Real.cos (c * φ)) φ := by
  have h1 : HasDerivAt (fun x ↦ c * x) c φ := by simpa using (hasDerivAt_id φ).const_mul c
  convert h1.sin using 1; ring

private lemma hasDerivAt_ceG (φ : ℝ) : HasDerivAt ceG (ceG' φ) φ := by
  have hfun : ceG = fun x ↦
      1 + (55 / 500 : ℝ) * Real.cos (2 * x)
        + (1 / 500 : ℝ) * Real.cos (4 * x) + (11 / 500 : ℝ) * Real.sin (4 * x)
        - (4 / 500 : ℝ) * Real.cos (6 * x) - (4 / 500 : ℝ) * Real.sin (6 * x)
        - (2 / 500 : ℝ) * Real.cos (8 * x) - (1 / 500 : ℝ) * Real.sin (8 * x)
        - (1 / 500 : ℝ) * Real.cos (10 * x) + (1 / 500 : ℝ) * Real.sin (10 * x) :=
    funext ceG_def
  rw [hfun, ceG'_def]
  have hd := (((((((((hasDerivAt_const φ (1 : ℝ)).add
    ((hasDerivAt_cos_mul 2 φ).const_mul (55 / 500 : ℝ))).add
    ((hasDerivAt_cos_mul 4 φ).const_mul (1 / 500 : ℝ))).add
    ((hasDerivAt_sin_mul 4 φ).const_mul (11 / 500 : ℝ))).sub
    ((hasDerivAt_cos_mul 6 φ).const_mul (4 / 500 : ℝ))).sub
    ((hasDerivAt_sin_mul 6 φ).const_mul (4 / 500 : ℝ))).sub
    ((hasDerivAt_cos_mul 8 φ).const_mul (2 / 500 : ℝ))).sub
    ((hasDerivAt_sin_mul 8 φ).const_mul (1 / 500 : ℝ))).sub
    ((hasDerivAt_cos_mul 10 φ).const_mul (1 / 500 : ℝ))).add
    ((hasDerivAt_sin_mul 10 φ).const_mul (1 / 500 : ℝ))
  convert hd using 1; ring

private lemma hasDerivAt_ceG' (φ : ℝ) : HasDerivAt ceG' (ceG'' φ) φ := by
  have hfun : ceG' = fun x ↦
      -(110 / 500 : ℝ) * Real.sin (2 * x)
        - (4 / 500 : ℝ) * Real.sin (4 * x) + (44 / 500 : ℝ) * Real.cos (4 * x)
        + (24 / 500 : ℝ) * Real.sin (6 * x) - (24 / 500 : ℝ) * Real.cos (6 * x)
        + (16 / 500 : ℝ) * Real.sin (8 * x) - (8 / 500 : ℝ) * Real.cos (8 * x)
        + (10 / 500 : ℝ) * Real.sin (10 * x) + (10 / 500 : ℝ) * Real.cos (10 * x) :=
    funext ceG'_def
  rw [hfun, ceG''_def]
  have hd := (((((((((hasDerivAt_sin_mul 2 φ).const_mul (-(110 / 500 : ℝ))).sub
    ((hasDerivAt_sin_mul 4 φ).const_mul (4 / 500 : ℝ))).add
    ((hasDerivAt_cos_mul 4 φ).const_mul (44 / 500 : ℝ))).add
    ((hasDerivAt_sin_mul 6 φ).const_mul (24 / 500 : ℝ))).sub
    ((hasDerivAt_cos_mul 6 φ).const_mul (24 / 500 : ℝ))).add
    ((hasDerivAt_sin_mul 8 φ).const_mul (16 / 500 : ℝ))).sub
    ((hasDerivAt_cos_mul 8 φ).const_mul (8 / 500 : ℝ))).add
    ((hasDerivAt_sin_mul 10 φ).const_mul (10 / 500 : ℝ))).add
    ((hasDerivAt_cos_mul 10 φ).const_mul (10 / 500 : ℝ))
  convert hd using 1; ring

private lemma unitComplex_pow (t : ℝ) (k : ℕ) :
    (⟨Real.cos t, Real.sin t⟩ : ℂ) ^ k = ⟨Real.cos (k * t), Real.sin (k * t)⟩ := by
  induction k with
  | zero => apply Complex.ext <;> simp
  | succ k ih =>
    rw [pow_succ, ih]
    apply Complex.ext
    · simp only [Complex.mul_re, Nat.cast_add, Nat.cast_one, add_mul, one_mul, Real.cos_add]
    · simp only [Complex.mul_im, Nat.cast_add, Nat.cast_one, add_mul, one_mul, Real.sin_add]; ring

private lemma ceG_add_ceG''_pos (φ : ℝ) : 0 < ceG φ + ceG'' φ := by
  set w : ℂ := ⟨Real.cos (2 * φ), Real.sin (2 * φ)⟩
  set w' : ℂ := ⟨Real.cos (2 * φ), -Real.sin (2 * φ)⟩
  have hww' : w * w' = 1 := by
    apply Complex.ext
    · simp only [w, w', Complex.mul_re, Complex.one_re]
      linarith [Real.cos_sq_add_sin_sq (2 * φ)]
    · simp only [w, w', Complex.mul_im, Complex.one_im]; ring
  have hw_ne : w ≠ 0 := by intro h0; rw [h0, zero_mul] at hww'; exact zero_ne_one hww'
  have hw'_eq : w' = w⁻¹ := eq_inv_of_mul_eq_one_right hww'
  set P : ℂ := ⟨7, 2⟩ + ⟨2, 8⟩ * w + ⟨-3, 11⟩ * w ^ 2 + ⟨6, -1⟩ * w ^ 3 +
    ⟨-4, -10⟩ * w ^ 4 + ⟨16, 33⟩ * w ^ 5
  set P' : ℂ := ⟨7, -2⟩ + ⟨2, -8⟩ * w' + ⟨-3, -11⟩ * w' ^ 2 + ⟨6, 1⟩ * w' ^ 3 +
    ⟨-4, 10⟩ * w' ^ 4 + ⟨16, -33⟩ * w' ^ 5
  have hP_nonneg : 0 ≤ (P * P').re := by
    have hP'_eq : P' = star P := by
      simp only [P, P', Complex.star_def, map_add, map_mul, map_pow]
      have hstarw : starRingEnd ℂ w = w' := by apply Complex.ext <;> simp [w, w']
      rw [hstarw]; apply Complex.ext <;> simp
    rw [hP'_eq, show (P * star P).re = P.re ^ 2 + P.im ^ 2 by
      simp only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring]
    positivity
  have hPP' : P * P' = (1749 : ℂ) +
      ((⟨-325, -1⟩ : ℂ) * w + ⟨-325, 1⟩ * w') +
      ((⟨-30, 321⟩ : ℂ) * w ^ 2 + ⟨-30, -321⟩ * w' ^ 2) +
      ((⟨267, -282⟩ : ℂ) * w ^ 3 + ⟨267, 282⟩ * w' ^ 3) +
      ((⟨248, -124⟩ : ℂ) * w ^ 4 + ⟨248, 124⟩ * w' ^ 4) +
      ((⟨178, 199⟩ : ℂ) * w ^ 5 + ⟨178, -199⟩ * w' ^ 5) := by
    simp only [P, P', hw'_eq]
    have hmk : ∀ a b : ℝ, (⟨a, b⟩ : ℂ) = (a : ℂ) + (b : ℂ) * Complex.I :=
      fun a b ↦ by apply Complex.ext <;> simp
    simp only [hmk]
    field_simp [hw_ne]; ring_nf; simp [Complex.I_sq]; ring
  have hpow : ∀ k : ℕ, w ^ k = ⟨Real.cos (k * (2 * φ)), Real.sin (k * (2 * φ))⟩ :=
    unitComplex_pow (2 * φ)
  have hpow' : ∀ k : ℕ, w' ^ k = ⟨Real.cos (k * (2 * φ)), -Real.sin (k * (2 * φ))⟩ := fun k ↦ by
    simpa [Real.cos_neg, Real.sin_neg, mul_neg] using unitComplex_pow (-(2 * φ)) k
  have hp2 : w ^ 2 = ⟨Real.cos (4 * φ), Real.sin (4 * φ)⟩ := by
    rw [hpow 2]; congr 2 <;> (push_cast; ring)
  have hp2' : w' ^ 2 = ⟨Real.cos (4 * φ), -Real.sin (4 * φ)⟩ := by
    rw [hpow' 2]; congr 1 <;> [congr 1; congr 2] <;> (push_cast; ring)
  have hp3 : w ^ 3 = ⟨Real.cos (6 * φ), Real.sin (6 * φ)⟩ := by
    rw [hpow 3]; congr 2 <;> (push_cast; ring)
  have hp3' : w' ^ 3 = ⟨Real.cos (6 * φ), -Real.sin (6 * φ)⟩ := by
    rw [hpow' 3]; congr 1 <;> [congr 1; congr 2] <;> (push_cast; ring)
  have hp4 : w ^ 4 = ⟨Real.cos (8 * φ), Real.sin (8 * φ)⟩ := by
    rw [hpow 4]; congr 2 <;> (push_cast; ring)
  have hp4' : w' ^ 4 = ⟨Real.cos (8 * φ), -Real.sin (8 * φ)⟩ := by
    rw [hpow' 4]; congr 1 <;> [congr 1; congr 2] <;> (push_cast; ring)
  have hp5 : w ^ 5 = ⟨Real.cos (10 * φ), Real.sin (10 * φ)⟩ := by
    rw [hpow 5]; congr 2 <;> (push_cast; ring)
  have hp5' : w' ^ 5 = ⟨Real.cos (10 * φ), -Real.sin (10 * φ)⟩ := by
    rw [hpow' 5]; congr 1 <;> [congr 1; congr 2] <;> (push_cast; ring)
  have hre : (P * P').re = 1749 - 650 * Real.cos (2 * φ) + 2 * Real.sin (2 * φ) -
      60 * Real.cos (4 * φ) - 642 * Real.sin (4 * φ) +
      534 * Real.cos (6 * φ) + 564 * Real.sin (6 * φ) +
      496 * Real.cos (8 * φ) + 248 * Real.sin (8 * φ) +
      356 * Real.cos (10 * φ) - 398 * Real.sin (10 * φ) := by
    rw [hPP', hp2, hp2', hp3, hp3', hp4, hp4', hp5, hp5']
    simp only [w, w', Complex.add_re, Complex.mul_re, Complex.re_ofNat]
    ring
  have h2000 : 2000 * (ceG φ + ceG'' φ) - (P * P').re =
      251 - 10 * Real.cos (2 * φ) - 2 * Real.sin (2 * φ) - 18 * Real.sin (4 * φ) +
      26 * Real.cos (6 * φ) - 4 * Real.sin (6 * φ) + 8 * Real.cos (8 * φ) +
      4 * Real.sin (8 * φ) + 40 * Real.cos (10 * φ) + 2 * Real.sin (10 * φ) := by
    rw [ceG_def, ceG''_def, hre]; ring
  linarith [Real.cos_le_one (2 * φ), Real.sin_le_one (2 * φ), Real.sin_le_one (4 * φ),
    Real.neg_one_le_cos (6 * φ), Real.sin_le_one (6 * φ), Real.neg_one_le_cos (8 * φ),
    Real.neg_one_le_sin (8 * φ), Real.neg_one_le_cos (10 * φ), Real.neg_one_le_sin (10 * φ)]

/-! ### Supporting-hyperplane inequality via the radial curvature ODE -/

private def ceSupDiff (φ s : ℝ) : ℝ :=
  ceG s - (ceG φ * Real.cos (s - φ) + ceG' φ * Real.sin (s - φ))

private def ceSupDiff' (φ s : ℝ) : ℝ :=
  ceG' s - (-(ceG φ * Real.sin (s - φ)) + ceG' φ * Real.cos (s - φ))

private lemma hasDerivAt_ceSupDiff (φ s : ℝ) :
    HasDerivAt (ceSupDiff φ) (ceSupDiff' φ s) s := by
  have hs : HasDerivAt (fun x ↦ x - φ) 1 s := (hasDerivAt_id s).sub_const φ
  have hd := (hasDerivAt_ceG s).sub
    ((hs.cos.const_mul (ceG φ)).add (hs.sin.const_mul (ceG' φ)))
  convert hd using 1
  · funext y; simp [ceSupDiff]
  · simp only [ceSupDiff']; ring

private lemma hasDerivAt_ceSupDiff' (φ s : ℝ) :
    HasDerivAt (ceSupDiff' φ) (ceG'' s + ceG s - ceSupDiff φ s) s := by
  have hs : HasDerivAt (fun x ↦ x - φ) 1 s := (hasDerivAt_id s).sub_const φ
  have hd := (hasDerivAt_ceG' s).sub
    (((hs.sin.const_mul (ceG φ)).neg).add (hs.cos.const_mul (ceG' φ)))
  convert hd using 1
  · funext y; simp [ceSupDiff']
  · simp only [ceSupDiff]; ring

private lemma ceSupDiff_pos_Ioo_right {φ θ : ℝ} (h1 : φ < θ) (h2 : θ < φ + Real.pi) :
    0 < ceSupDiff φ θ := by
  let F : ℝ → ℝ := fun s ↦ ceSupDiff' φ s * Real.sin (θ - s) + ceSupDiff φ s * Real.cos (θ - s)
  have hF_deriv : ∀ s, HasDerivAt F ((ceG'' s + ceG s) * Real.sin (θ - s)) s := fun s ↦ by
    have hs : HasDerivAt (fun x ↦ θ - x) (-1) s := (hasDerivAt_id s).const_sub θ
    convert ((hasDerivAt_ceSupDiff' φ s).mul hs.sin).add
      ((hasDerivAt_ceSupDiff φ s).mul hs.cos) using 1
    ring
  have hF_mono : StrictMonoOn F (Set.Icc φ θ) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc φ θ)
      (fun s _ ↦ (hF_deriv s).continuousAt.continuousWithinAt) fun s hs ↦ ?_
    rw [interior_Icc] at hs
    rw [(hF_deriv s).deriv]
    exact mul_pos (by linarith [ceG_add_ceG''_pos s])
      (Real.sin_pos_of_pos_of_lt_pi (by linarith [hs.2]) (by linarith [hs.1, h2]))
  have hlt := hF_mono (Set.left_mem_Icc.mpr h1.le) (Set.right_mem_Icc.mpr h1.le) h1
  have hFφ : F φ = 0 := by simp [F, ceSupDiff, ceSupDiff']
  have hFθ : F θ = ceSupDiff φ θ := by simp [F, sub_self]
  linarith

private lemma ceSupDiff_pos_Ioo_left {φ θ : ℝ} (h1 : φ - Real.pi < θ) (h2 : θ < φ) :
    0 < ceSupDiff φ θ := by
  let G : ℝ → ℝ := fun s ↦ ceSupDiff' φ s * Real.sin (s - θ) - ceSupDiff φ s * Real.cos (s - θ)
  have hG_deriv : ∀ s, HasDerivAt G ((ceG'' s + ceG s) * Real.sin (s - θ)) s := fun s ↦ by
    have hs : HasDerivAt (fun x ↦ x - θ) 1 s := (hasDerivAt_id s).sub_const θ
    convert ((hasDerivAt_ceSupDiff' φ s).mul hs.sin).sub
      ((hasDerivAt_ceSupDiff φ s).mul hs.cos) using 1
    ring
  have hG_mono : StrictMonoOn G (Set.Icc θ φ) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc θ φ)
      (fun s _ ↦ (hG_deriv s).continuousAt.continuousWithinAt) fun s hs ↦ ?_
    rw [interior_Icc] at hs
    rw [(hG_deriv s).deriv]
    exact mul_pos (by linarith [ceG_add_ceG''_pos s])
      (Real.sin_pos_of_pos_of_lt_pi (by linarith [hs.1]) (by linarith [hs.2, h1]))
  have hlt := hG_mono (Set.left_mem_Icc.mpr h2.le) (Set.right_mem_Icc.mpr h2.le) h2
  have hGφ : G φ = 0 := by simp [G, ceSupDiff, ceSupDiff']
  have hGθ : G θ = -ceSupDiff φ θ := by simp [G, sub_self]
  linarith

private lemma cePsi_dot_cos_sin_eq (φ θ : ℝ) :
    (cePsi φ).1 * Real.cos θ + (cePsi φ).2 * Real.sin θ =
      ceG φ * Real.cos (θ - φ) + ceG' φ * Real.sin (θ - φ) := by
  simp only [cePsi_fst, cePsi_snd, Real.cos_sub, Real.sin_sub]; ring

private lemma cePsi_dot_cos_sin_le_ceG (φ θ : ℝ) :
    (cePsi φ).1 * Real.cos θ + (cePsi φ).2 * Real.sin θ ≤ ceG θ := by
  rw [cePsi_dot_cos_sin_eq]
  set k : ℤ := ⌊(θ - φ + Real.pi) / (2 * Real.pi)⌋
  have h2pi : 0 < 2 * Real.pi := by positivity
  have h1 : (k : ℝ) * (2 * Real.pi) ≤ θ - φ + Real.pi := (le_div_iff₀ h2pi).mp (Int.floor_le _)
  have h2 : θ - φ + Real.pi < ((k : ℝ) + 1) * (2 * Real.pi) :=
    (div_lt_iff₀ h2pi).mp (Int.lt_floor_add_one _)
  let θ' : ℝ := θ - k * (2 * Real.pi)
  have hθ'_ge : φ - Real.pi ≤ θ' := by simp only [θ']; linarith
  have hθ'_lt : θ' < φ + Real.pi := by simp only [θ']; linarith
  have hceG_eq : ceG θ = ceG θ' := by
    have h := ceG_add_int_mul_pi θ' (2 * k)
    rw [show θ' + ((2 * k : ℤ) : ℝ) * Real.pi = θ by simp only [θ']; push_cast; ring] at h
    exact h
  have hcos_eq : Real.cos (θ - φ) = Real.cos (θ' - φ) := by
    rw [show θ - φ = (θ' - φ) + (k : ℝ) * (2 * Real.pi) by simp only [θ']; ring]
    exact Real.cos_add_int_mul_two_pi (θ' - φ) k
  have hsin_eq : Real.sin (θ - φ) = Real.sin (θ' - φ) := by
    rw [show θ - φ = (θ' - φ) + (k : ℝ) * (2 * Real.pi) by simp only [θ']; ring]
    exact Real.sin_add_int_mul_two_pi (θ' - φ) k
  rw [hceG_eq, hcos_eq, hsin_eq]
  rcases lt_trichotomy θ' φ with hlt | heq | hgt
  · rcases lt_or_eq_of_le hθ'_ge with hgt' | heq'
    · have hpos := ceSupDiff_pos_Ioo_left hgt' hlt
      unfold ceSupDiff at hpos
      linarith
    · rw [← heq', ceG_sub_pi, show φ - Real.pi - φ = -Real.pi by ring, Real.cos_neg,
        Real.cos_pi, Real.sin_neg, Real.sin_pi]
      linarith [ceG_pos φ]
  · rw [heq]; simp
  · have hpos := ceSupDiff_pos_Ioo_right hgt hθ'_lt
    unfold ceSupDiff at hpos
    linarith

/-! ### The smooth strictly convex 2-dimensional real Banach space `CEPlane` -/

/-- Two-dimensional real vector space `ℝ²` equipped with the smooth strictly convex polar norm
`‖(r cos φ, r sin φ)‖ = r * ceG φ`. -/
@[ext]
structure CEPlane where
  /-- First coordinate. -/
  fst : ℝ
  /-- Second coordinate. -/
  snd : ℝ

instance : AddCommGroup CEPlane where
  add v w := ⟨v.1 + w.1, v.2 + w.2⟩
  add_assoc u v w := CEPlane.ext (add_assoc u.1 v.1 w.1) (add_assoc u.2 v.2 w.2)
  zero := ⟨0, 0⟩
  zero_add v := CEPlane.ext (zero_add v.1) (zero_add v.2)
  add_zero v := CEPlane.ext (add_zero v.1) (add_zero v.2)
  nsmul n v := ⟨n * v.1, n * v.2⟩
  nsmul_zero v := CEPlane.ext (by change ((0 : ℕ) : ℝ) * v.1 = 0; simp)
    (by change ((0 : ℕ) : ℝ) * v.2 = 0; simp)
  nsmul_succ n v := CEPlane.ext
    (by change ((n + 1 : ℕ) : ℝ) * v.1 = (n : ℝ) * v.1 + v.1; push_cast; ring)
    (by change ((n + 1 : ℕ) : ℝ) * v.2 = (n : ℝ) * v.2 + v.2; push_cast; ring)
  neg v := ⟨-v.1, -v.2⟩
  sub v w := ⟨v.1 - w.1, v.2 - w.2⟩
  sub_eq_add_neg v w := CEPlane.ext (sub_eq_add_neg v.1 w.1) (sub_eq_add_neg v.2 w.2)
  zsmul n v := ⟨n * v.1, n * v.2⟩
  zsmul_zero' v := CEPlane.ext (by change ((0 : ℤ) : ℝ) * v.1 = 0; simp)
    (by change ((0 : ℤ) : ℝ) * v.2 = 0; simp)
  zsmul_succ' n v := CEPlane.ext
    (by change (((n.succ : ℕ) : ℤ) : ℝ) * v.1 = ((n : ℤ) : ℝ) * v.1 + v.1; push_cast; ring)
    (by change (((n.succ : ℕ) : ℤ) : ℝ) * v.2 = ((n : ℤ) : ℝ) * v.2 + v.2; push_cast; ring)
  zsmul_neg' n v := CEPlane.ext
    (by change ((Int.negSucc n : ℤ) : ℝ) * v.1 = -((((n.succ : ℕ) : ℤ) : ℝ) * v.1); push_cast; ring)
    (by change ((Int.negSucc n : ℤ) : ℝ) * v.2 = -((((n.succ : ℕ) : ℤ) : ℝ) * v.2); push_cast; ring)
  neg_add_cancel v := CEPlane.ext (neg_add_cancel v.1) (neg_add_cancel v.2)
  add_comm v w := CEPlane.ext (add_comm v.1 w.1) (add_comm v.2 w.2)

instance : Module ℝ CEPlane where
  smul c v := ⟨c * v.1, c * v.2⟩
  one_smul v := CEPlane.ext (one_mul v.1) (one_mul v.2)
  mul_smul a b v := CEPlane.ext (mul_assoc a b v.1) (mul_assoc a b v.2)
  smul_zero c := CEPlane.ext (mul_zero c) (mul_zero c)
  smul_add c v w := CEPlane.ext (mul_add c v.1 w.1) (mul_add c v.2 w.2)
  add_smul a b v := CEPlane.ext (add_mul a b v.1) (add_mul a b v.2)
  zero_smul v := CEPlane.ext (zero_mul v.1) (zero_mul v.2)

@[simp] theorem CEPlane.zero_fst : (0 : CEPlane).1 = 0 := rfl
@[simp] theorem CEPlane.zero_snd : (0 : CEPlane).2 = 0 := rfl
@[simp] theorem CEPlane.add_fst (v w : CEPlane) : (v + w).1 = v.1 + w.1 := rfl
@[simp] theorem CEPlane.add_snd (v w : CEPlane) : (v + w).2 = v.2 + w.2 := rfl
@[simp] theorem CEPlane.neg_fst (v : CEPlane) : (-v).1 = -v.1 := rfl
@[simp] theorem CEPlane.neg_snd (v : CEPlane) : (-v).2 = -v.2 := rfl
@[simp] theorem CEPlane.sub_fst (v w : CEPlane) : (v - w).1 = v.1 - w.1 := rfl
@[simp] theorem CEPlane.sub_snd (v w : CEPlane) : (v - w).2 = v.2 - w.2 := rfl
@[simp] theorem CEPlane.smul_fst (c : ℝ) (v : CEPlane) : (c • v).1 = c * v.1 := rfl
@[simp] theorem CEPlane.smul_snd (c : ℝ) (v : CEPlane) : (c • v).2 = c * v.2 := rfl

instance : Norm CEPlane where
  norm v := Real.sqrt (v.1 ^ 2 + v.2 ^ 2) * ceG (Complex.arg ⟨v.1, v.2⟩)

/-- Explicit polar norm formula on `CEPlane`. -/
theorem cePlane_norm_eq (v : CEPlane) :
    ‖v‖ = Real.sqrt (v.1 ^ 2 + v.2 ^ 2) * ceG (Complex.arg ⟨v.1, v.2⟩) :=
  rfl

private lemma cePlane_toComplex_ne_zero {v : CEPlane} (hv : v ≠ 0) : (⟨v.1, v.2⟩ : ℂ) ≠ 0 :=
  fun h ↦ hv (CEPlane.ext (congrArg Complex.re h) (congrArg Complex.im h))

private lemma complex_norm_mk (x y : ℝ) : ‖(⟨x, y⟩ : ℂ)‖ = Real.sqrt (x ^ 2 + y ^ 2) := by
  rw [Complex.norm_def, Complex.normSq_apply]; simp only [sq]

private lemma ceG_arg_neg {z : ℂ} (hz : z ≠ 0) : ceG (Complex.arg (-z)) = ceG (Complex.arg z) := by
  by_cases him : 0 < z.im ∨ z.im = 0 ∧ z.re < 0
  · rw [Complex.arg_neg_eq_arg_sub_pi_iff.mpr him, ceG_sub_pi]
  · push Not at him
    have hother : z.im < 0 ∨ z.im = 0 ∧ 0 < z.re := by
      rcases lt_or_eq_of_le him.1 with hlt | heq
      · exact Or.inl hlt
      · exact Or.inr ⟨heq, lt_of_le_of_ne (him.2 heq) fun hre ↦ hz (Complex.ext hre.symm heq)⟩
    rw [Complex.arg_neg_eq_arg_add_pi_iff.mpr hother, ceG_add_pi]

private lemma cePlane_norm_nonneg (v : CEPlane) : 0 ≤ ‖v‖ := by
  rw [cePlane_norm_eq]
  exact mul_nonneg (Real.sqrt_nonneg _) (ceG_pos _).le

private lemma cePlane_norm_eq_zero_iff (v : CEPlane) : ‖v‖ = 0 ↔ v = 0 := by
  constructor
  · intro h
    by_contra hv
    rw [cePlane_norm_eq] at h
    have hsq : 0 < v.1 ^ 2 + v.2 ^ 2 := by
      by_contra hle; push Not at hle
      exact hv (CEPlane.ext
        (by rw [CEPlane.zero_fst]; nlinarith [sq_nonneg v.1, sq_nonneg v.2])
        (by rw [CEPlane.zero_snd]; nlinarith [sq_nonneg v.1, sq_nonneg v.2]))
    linarith [mul_pos (Real.sqrt_pos.mpr hsq) (ceG_pos (Complex.arg ⟨v.1, v.2⟩))]
  · rintro rfl; simp [cePlane_norm_eq]

private lemma cePlane_norm_smul (c : ℝ) (v : CEPlane) : ‖c • v‖ = ‖c‖ * ‖v‖ := by
  by_cases hc : c = 0
  · subst hc; simp [cePlane_norm_eq]
  by_cases hv : v = 0
  · subst hv; simp [cePlane_norm_eq]
  rw [cePlane_norm_eq, cePlane_norm_eq, Real.norm_eq_abs]
  have hsqrt : Real.sqrt ((c • v).1 ^ 2 + (c • v).2 ^ 2) =
      |c| * Real.sqrt (v.1 ^ 2 + v.2 ^ 2) := by
    simp only [CEPlane.smul_fst, CEPlane.smul_snd]
    rw [show (c * v.1) ^ 2 + (c * v.2) ^ 2 = c ^ 2 * (v.1 ^ 2 + v.2 ^ 2) by ring,
      Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]
  have harg : ceG (Complex.arg ⟨(c • v).1, (c • v).2⟩) = ceG (Complex.arg ⟨v.1, v.2⟩) := by
    have hmk : (⟨(c • v).1, (c • v).2⟩ : ℂ) = (c : ℂ) * ⟨v.1, v.2⟩ := by
      apply Complex.ext <;> simp
    rw [hmk]
    rcases lt_or_gt_of_ne hc with hneg | hpos
    · rw [show (c : ℂ) * ⟨v.1, v.2⟩ = ((-c : ℝ) : ℂ) * -(⟨v.1, v.2⟩ : ℂ) by push_cast; ring,
        Complex.arg_real_mul _ (neg_pos.mpr hneg), ceG_arg_neg (cePlane_toComplex_ne_zero hv)]
    · rw [Complex.arg_real_mul _ hpos]
  rw [hsqrt, harg, mul_assoc]

private lemma cePsi_dot_le_norm (φ : ℝ) (v : CEPlane) :
    (cePsi φ).1 * v.1 + (cePsi φ).2 * v.2 ≤ ‖v‖ := by
  by_cases hv : v = 0
  · subst hv; simp [cePlane_norm_eq]
  set z : ℂ := ⟨v.1, v.2⟩
  have hz : z ≠ 0 := cePlane_toComplex_ne_zero hv
  set r : ℝ := Real.sqrt (v.1 ^ 2 + v.2 ^ 2)
  have hnorm : ‖z‖ = r := complex_norm_mk v.1 v.2
  have hv1 : v.1 = r * Real.cos (Complex.arg z) := by
    rw [← hnorm, Complex.cos_arg hz, mul_div_cancel₀ _ (norm_ne_zero_iff.mpr hz)]
  have hv2 : v.2 = r * Real.sin (Complex.arg z) := by
    rw [← hnorm, Complex.sin_arg, mul_div_cancel₀ _ (norm_ne_zero_iff.mpr hz)]
  rw [cePlane_norm_eq]
  calc
    (cePsi φ).1 * v.1 + (cePsi φ).2 * v.2
        = r * ((cePsi φ).1 * Real.cos (Complex.arg z) +
          (cePsi φ).2 * Real.sin (Complex.arg z)) := by
          rw [hv1, hv2]; ring
    _ ≤ r * ceG (Complex.arg z) :=
          mul_le_mul_of_nonneg_left (cePsi_dot_cos_sin_le_ceG φ (Complex.arg z))
            (Real.sqrt_nonneg _)

private lemma cePsi_arg_dot_eq_norm {v : CEPlane} (hv : v ≠ 0) :
    (cePsi (Complex.arg ⟨v.1, v.2⟩)).1 * v.1 + (cePsi (Complex.arg ⟨v.1, v.2⟩)).2 * v.2 = ‖v‖ := by
  set z : ℂ := ⟨v.1, v.2⟩
  have hz : z ≠ 0 := cePlane_toComplex_ne_zero hv
  set r : ℝ := Real.sqrt (v.1 ^ 2 + v.2 ^ 2)
  have hnorm : ‖z‖ = r := complex_norm_mk v.1 v.2
  have hv1 : v.1 = r * Real.cos (Complex.arg z) := by
    rw [← hnorm, Complex.cos_arg hz, mul_div_cancel₀ _ (norm_ne_zero_iff.mpr hz)]
  have hv2 : v.2 = r * Real.sin (Complex.arg z) := by
    rw [← hnorm, Complex.sin_arg, mul_div_cancel₀ _ (norm_ne_zero_iff.mpr hz)]
  rw [cePlane_norm_eq]
  calc
    (cePsi (Complex.arg z)).1 * v.1 + (cePsi (Complex.arg z)).2 * v.2
        = r * ((cePsi (Complex.arg z)).1 * Real.cos (Complex.arg z) +
              (cePsi (Complex.arg z)).2 * Real.sin (Complex.arg z)) := by
          rw [hv1, hv2]; ring
    _ = r * ceG (Complex.arg z) := by
          rw [cePsi_dot_cos_sin_eq]; simp

private lemma cePlane_norm_triangle (v w : CEPlane) : ‖v + w‖ ≤ ‖v‖ + ‖w‖ := by
  by_cases hvw : v + w = 0
  · rw [hvw, (cePlane_norm_eq_zero_iff 0).mpr rfl]
    exact add_nonneg (cePlane_norm_nonneg v) (cePlane_norm_nonneg w)
  set φ := Complex.arg ⟨(v + w).1, (v + w).2⟩
  calc
    ‖v + w‖ = (cePsi φ).1 * (v + w).1 + (cePsi φ).2 * (v + w).2 :=
      (cePsi_arg_dot_eq_norm hvw).symm
    _ = ((cePsi φ).1 * v.1 + (cePsi φ).2 * v.2) + ((cePsi φ).1 * w.1 + (cePsi φ).2 * w.2) := by
      simp only [CEPlane.add_fst, CEPlane.add_snd]; ring
    _ ≤ ‖v‖ + ‖w‖ := add_le_add (cePsi_dot_le_norm φ v) (cePsi_dot_le_norm φ w)

/-- Normed vector space axioms for the polar norm on `CEPlane`. -/
theorem cePlane_normedSpaceCore : NormedSpace.Core ℝ CEPlane where
  norm_nonneg := cePlane_norm_nonneg
  norm_smul := cePlane_norm_smul
  norm_triangle := cePlane_norm_triangle
  norm_eq_zero_iff := cePlane_norm_eq_zero_iff

instance : NormedAddCommGroup CEPlane := NormedAddCommGroup.ofCore cePlane_normedSpaceCore

instance : NormedSpace ℝ CEPlane := NormedSpace.ofCore cePlane_normedSpaceCore

private def cePlaneEquiv : CEPlane ≃ₗ[ℝ] (Fin 2 → ℝ) where
  toFun v := ![v.1, v.2]
  invFun w := ⟨w 0, w 1⟩
  map_add' v w := by ext i; fin_cases i <;> simp
  map_smul' c v := by ext i; fin_cases i <;> simp
  left_inv v := by ext <;> simp
  right_inv w := by ext i; fin_cases i <;> simp

instance : FiniteDimensional ℝ CEPlane :=
  Module.Finite.equiv cePlaneEquiv.symm

/-- `CEPlane` has real dimension `2`. -/
theorem finrank_cePlane : Module.finrank ℝ CEPlane = 2 := by
  rw [cePlaneEquiv.finrank_eq, Module.finrank_fin_fun]

instance : CompleteSpace CEPlane := FiniteDimensional.completeSpace ℝ CEPlane

/-! ### Supporting vectors, supporting functionals, and uniqueness -/

/-- Unit-sphere curve `ceVec φ = (cos φ / ceG φ, sin φ / ceG φ)` in `CEPlane`. -/
def ceVec (φ : ℝ) : CEPlane :=
  ⟨(ceU φ).1, (ceU φ).2⟩

@[simp] theorem ceVec_fst (φ : ℝ) : (ceVec φ).1 = Real.cos φ / ceG φ := by simp [ceVec]
@[simp] theorem ceVec_snd (φ : ℝ) : (ceVec φ).2 = Real.sin φ / ceG φ := by simp [ceVec]

private lemma ceG_arg_cos_sin (φ : ℝ) : ceG (Complex.arg ⟨Real.cos φ, Real.sin φ⟩) = ceG φ := by
  set z : ℂ := ⟨Real.cos φ, Real.sin φ⟩
  have hnorm : ‖z‖ = 1 := by rw [complex_norm_mk, Real.cos_sq_add_sin_sq, Real.sqrt_one]
  have hz : z ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hnorm; norm_num at hnorm
  set θ := Complex.arg z
  have hcos : Real.cos θ = Real.cos φ := by simpa [z, hnorm] using Complex.cos_arg hz
  have hsin : Real.sin θ = Real.sin φ := by simpa [z, hnorm] using Complex.sin_arg z
  have hexp : Complex.exp (θ * Complex.I) = Complex.exp (φ * Complex.I) := by
    rw [Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, hcos, hsin]
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp
  have hθ : θ = φ + ((2 * k : ℤ) : ℝ) * Real.pi := by
    have hIm := congrArg Complex.im hk
    simp only [Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, Complex.add_im, Complex.intCast_im, Complex.intCast_re, Complex.re_ofNat,
      Complex.im_ofNat] at hIm
    push_cast; linarith
  rw [hθ, ceG_add_int_mul_pi]

/-- Every `ceVec φ` has unit norm in `CEPlane`. -/
theorem norm_ceVec (φ : ℝ) : ‖ceVec φ‖ = 1 := by
  have hGpos : 0 < ceG φ := ceG_pos φ
  have hv : ceVec φ = (1 / ceG φ) • (⟨Real.cos φ, Real.sin φ⟩ : CEPlane) := by
    ext <;> simp [div_eq_inv_mul]
  rw [hv, norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hGpos),
    cePlane_norm_eq, Real.cos_sq_add_sin_sq, Real.sqrt_one, one_mul, ceG_arg_cos_sin]
  field_simp [hGpos.ne']

private lemma abs_cePsi_dot_le (φ : ℝ) (v : CEPlane) :
    |(cePsi φ).1 * v.1 + (cePsi φ).2 * v.2| ≤ ‖v‖ := by
  rw [abs_le]
  refine ⟨?_, cePsi_dot_le_norm φ v⟩
  have hneg := cePsi_dot_le_norm φ (-v)
  rw [norm_neg] at hneg
  simp only [CEPlane.neg_fst, CEPlane.neg_snd] at hneg
  linarith

/-- Unique supporting dual functional `ceDual φ : StrongDual ℝ CEPlane` at `ceVec φ`. -/
def ceDual (φ : ℝ) : StrongDual ℝ CEPlane :=
  LinearMap.mkContinuous
    { toFun := fun v : CEPlane ↦ (cePsi φ).1 * v.1 + (cePsi φ).2 * v.2
      map_add' := fun v w ↦ by simp only [CEPlane.add_fst, CEPlane.add_snd]; ring
      map_smul' := fun c v ↦ by
        simp only [CEPlane.smul_fst, CEPlane.smul_snd, RingHom.id_apply, smul_eq_mul]; ring }
    1 (fun v ↦ by simpa [Real.norm_eq_abs] using abs_cePsi_dot_le φ v)

@[simp] theorem ceDual_apply (φ : ℝ) (v : CEPlane) :
    ceDual φ v = (cePsi φ).1 * v.1 + (cePsi φ).2 * v.2 := by
  simp [ceDual]

/-- Evaluating `ceDual φ` on `ceVec θ` yields the Gram entry `ceA φ θ`. -/
theorem ceDual_apply_ceVec (φ θ : ℝ) : ceDual φ (ceVec θ) = ceA φ θ := by
  rw [ceDual_apply, ceA_def, ceVec_fst, ceVec_snd, ceU_fst, ceU_snd]

/-- `ceDual φ` evaluates to `1` on `ceVec φ`. -/
theorem ceDual_apply_self (φ : ℝ) : ceDual φ (ceVec φ) = 1 := by
  rw [ceDual_apply_ceVec, ceA_def, cePsi_fst, cePsi_snd, ceU_fst, ceU_snd]
  have hGne : ceG φ ≠ 0 := (ceG_pos φ).ne'
  field_simp [hGne]
  linear_combination ceG φ * Real.cos_sq_add_sin_sq φ

/-- Every supporting dual functional `ceDual φ` has dual operator norm `1`. -/
theorem norm_ceDual (φ : ℝ) : ‖ceDual φ‖ = 1 := by
  apply le_antisymm
  · exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
      simpa [Real.norm_eq_abs] using abs_cePsi_dot_le φ v
  · have h1 : |(ceDual φ) (ceVec φ)| ≤ ‖ceDual φ‖ * ‖ceVec φ‖ :=
      ContinuousLinearMap.le_opNorm (ceDual φ) (ceVec φ)
    rw [ceDual_apply_self, norm_ceVec, abs_one, mul_one] at h1
    exact h1

private lemma ceVec_add_pi (φ : ℝ) : ceVec (φ + Real.pi) = -ceVec φ := by
  ext <;> simp [Real.cos_add_pi, Real.sin_add_pi, ceG_add_pi, neg_div]

private lemma eq_ceDual_of_norm_eq_one_of_apply_ceVec {f : StrongDual ℝ CEPlane} {φ : ℝ}
    (hfnorm : ‖f‖ = 1) (hf1 : f (ceVec φ) = 1) : f = ceDual φ := by
  set a : ℝ := f ⟨1, 0⟩
  set b : ℝ := f ⟨0, 1⟩
  have hf_coord : ∀ v : CEPlane, f v = a * v.1 + b * v.2 := fun v ↦ by
    have hv : v = v.1 • (⟨1, 0⟩ : CEPlane) + v.2 • (⟨0, 1⟩ : CEPlane) := by ext <;> simp
    conv_lhs => rw [hv]
    simp [a, b, mul_comm]
  let g : ℝ → ℝ := fun t ↦ (a * Real.cos t + b * Real.sin t) / ceG t
  have hg_eq : ∀ t, g t = f (ceVec t) := fun t ↦ by
    rw [hf_coord (ceVec t), ceVec_fst, ceVec_snd]; simp only [g]; ring
  have hmax : IsLocalMax g φ := Filter.Eventually.of_forall fun t ↦ by
    rw [hg_eq t, hg_eq φ, hf1]
    have hle : |f (ceVec t)| ≤ ‖f‖ * ‖ceVec t‖ := ContinuousLinearMap.le_opNorm f (ceVec t)
    rw [hfnorm, norm_ceVec, mul_one] at hle
    exact le_trans (le_abs_self _) hle
  have hnum_deriv : HasDerivAt (fun t ↦ a * Real.cos t + b * Real.sin t)
      (-a * Real.sin φ + b * Real.cos φ) φ := by
    convert ((Real.hasDerivAt_cos φ).const_mul a).add ((Real.hasDerivAt_sin φ).const_mul b) using 1
    ring
  have hGne : ceG φ ≠ 0 := (ceG_pos φ).ne'
  have hderiv_zero := hmax.hasDerivAt_eq_zero (hnum_deriv.div (hasDerivAt_ceG φ) hGne)
  have heq1 : a * Real.cos φ + b * Real.sin φ = ceG φ := by
    have h := hg_eq φ
    rw [hf1] at h
    exact (div_eq_one_iff_eq hGne).mp h
  have heq2 : -a * Real.sin φ + b * Real.cos φ = ceG' φ := by
    have h0 := (div_eq_zero_iff.mp hderiv_zero).resolve_right (pow_ne_zero 2 hGne)
    rw [heq1] at h0
    exact sub_eq_zero.mp ((mul_eq_zero.mp (by linarith :
      ((-a * Real.sin φ + b * Real.cos φ) - ceG' φ) * ceG φ = 0)).resolve_right hGne)
  have ha : a = (cePsi φ).1 := by
    rw [cePsi_fst]
    linear_combination Real.cos φ * heq1 - Real.sin φ * heq2 - a * Real.cos_sq_add_sin_sq φ
  have hb : b = (cePsi φ).2 := by
    rw [cePsi_snd]
    linear_combination Real.sin φ * heq1 + Real.cos φ * heq2 - b * Real.cos_sq_add_sin_sq φ
  ext v
  rw [hf_coord v, ceDual_apply, ha, hb]

private lemma exists_sign_angle_of_norm_eq_one {v : CEPlane} (hv : ‖v‖ = 1) :
    ∃ (φ : ℝ) (ε : ℝ), φ ∈ Set.Ico 0 Real.pi ∧ (ε = 1 ∨ ε = -1) ∧ v = ε • ceVec φ := by
  have hv0 : v ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hv; norm_num at hv
  set z : ℂ := ⟨v.1, v.2⟩
  have hz : z ≠ 0 := cePlane_toComplex_ne_zero hv0
  set θ := Complex.arg z
  have hnorm : ‖z‖ = Real.sqrt (v.1 ^ 2 + v.2 ^ 2) := complex_norm_mk v.1 v.2
  have h1 : Real.sqrt (v.1 ^ 2 + v.2 ^ 2) * ceG θ = 1 := by
    rw [cePlane_norm_eq] at hv
    exact hv
  have hGne : ceG θ ≠ 0 := (ceG_pos θ).ne'
  have hsqrt : Real.sqrt (v.1 ^ 2 + v.2 ^ 2) = 1 / ceG θ := by field_simp [hGne]; linarith
  have hv_eq : v = ceVec θ := by
    ext
    · have hc := Complex.cos_arg hz
      rw [hnorm, hsqrt, one_div, div_inv_eq_mul] at hc
      rw [ceVec_fst]
      exact (eq_div_iff hGne).mpr (by simpa [z, θ] using hc.symm)
    · have hs := Complex.sin_arg z
      rw [hnorm, hsqrt, one_div, div_inv_eq_mul] at hs
      rw [ceVec_snd]
      exact (eq_div_iff hGne).mpr (by simpa [z, θ] using hs.symm)
  have hθ_gt : -Real.pi < θ := Complex.neg_pi_lt_arg z
  have hθ_le : θ ≤ Real.pi := Complex.arg_le_pi z
  by_cases hneg : θ < 0
  · exact ⟨θ + Real.pi, -1, ⟨by linarith, by linarith⟩, Or.inr rfl, by
      rw [hv_eq, ceVec_add_pi, neg_one_smul, neg_neg]⟩
  · push Not at hneg
    rcases lt_or_eq_of_le hθ_le with hlt | heq
    · exact ⟨θ, 1, ⟨hneg, hlt⟩, Or.inl rfl, by simpa using hv_eq⟩
    · exact ⟨0, -1, ⟨le_rfl, Real.pi_pos⟩, Or.inr rfl, by
        rw [hv_eq, heq, ← zero_add Real.pi, ceVec_add_pi, neg_one_smul]⟩

/-! ### Frame operator spectral characterization on `CEPlane` (`n = 3`) -/

private def ceS00 (φ : Fin 3 → ℝ) : ℝ := ∑ j : Fin 3, (cePsi (φ j)).1 * (ceU (φ j)).1
private def ceS01 (φ : Fin 3 → ℝ) : ℝ := ∑ j : Fin 3, (cePsi (φ j)).2 * (ceU (φ j)).1
private def ceS10 (φ : Fin 3 → ℝ) : ℝ := ∑ j : Fin 3, (cePsi (φ j)).1 * (ceU (φ j)).2
private def ceS11 (φ : Fin 3 → ℝ) : ℝ := ∑ j : Fin 3, (cePsi (φ j)).2 * (ceU (φ j)).2

private lemma discreteFrameOp_ce_fst (φ : Fin 3 → ℝ) (v : CEPlane) :
    (discreteFrameOp (fun j ↦ ceDual (φ j)) (fun j ↦ ceVec (φ j)) v).1 =
      ceS00 φ * v.1 + ceS01 φ * v.2 := by
  rw [discreteFrameOp_apply, Fin.sum_univ_three]
  simp only [ceS00, ceS01, Fin.sum_univ_three, CEPlane.add_fst, CEPlane.smul_fst, ceDual_apply,
    ceVec_fst, ceU_fst]
  ring

private lemma discreteFrameOp_ce_snd (φ : Fin 3 → ℝ) (v : CEPlane) :
    (discreteFrameOp (fun j ↦ ceDual (φ j)) (fun j ↦ ceVec (φ j)) v).2 =
      ceS10 φ * v.1 + ceS11 φ * v.2 := by
  rw [discreteFrameOp_apply, Fin.sum_univ_three]
  simp only [ceS10, ceS11, Fin.sum_univ_three, CEPlane.add_snd, CEPlane.smul_snd, ceDual_apply,
    ceVec_snd, ceU_snd]
  ring

private lemma ceA_self (φ : ℝ) : ceA φ φ = 1 := by rw [← ceDual_apply_ceVec, ceDual_apply_self]

private lemma ceS_trace (φ : Fin 3 → ℝ) : ceS00 φ + ceS11 φ = 3 := by
  simp only [ceS00, ceS11, ← Finset.sum_add_distrib]
  have h1 : ∀ j : Fin 3,
      (cePsi (φ j)).1 * (ceU (φ j)).1 + (cePsi (φ j)).2 * (ceU (φ j)).2 = 1 :=
    fun j ↦ by rw [← ceA_def, ceA_self]
  simp_rw [h1]
  simp

private lemma ceS_det (φ : Fin 3 → ℝ) : ceS00 φ * ceS11 φ - ceS01 φ * ceS10 φ = ceDetS φ := by
  have htr2 : ceS00 φ ^ 2 + 2 * (ceS01 φ * ceS10 φ) + ceS11 φ ^ 2 =
      ∑ j : Fin 3, ∑ k : Fin 3, ceA (φ j) (φ k) * ceA (φ k) (φ j) := by
    simp only [ceS00, ceS01, ceS10, ceS11, ceA_def, Fin.sum_univ_three]; ring
  have hsum : ∑ j : Fin 3, ∑ k : Fin 3, ceA (φ j) (φ k) * ceA (φ k) (φ j) =
      3 + 2 * (ceA (φ 0) (φ 1) * ceA (φ 1) (φ 0) +
        ceA (φ 0) (φ 2) * ceA (φ 2) (φ 0) + ceA (φ 1) (φ 2) * ceA (φ 2) (φ 1)) := by
    simp only [Fin.sum_univ_three, ceA_self]; ring
  rw [ceDetS_def]
  linarith [htr2, hsum, show (ceS00 φ + ceS11 φ) ^ 2 = 9 by rw [ceS_trace φ]; norm_num]

private lemma basis_of_two_vecs {v₀ v₁ : CEPlane} (hdet : v₀.1 * v₁.2 - v₀.2 * v₁.1 ≠ 0) :
    ∃ b : Module.Basis (Fin 2) ℝ CEPlane, b 0 = v₀ ∧ b 1 = v₁ := by
  set d := v₀.1 * v₁.2 - v₀.2 * v₁.1
  let e : CEPlane ≃ₗ[ℝ] (Fin 2 → ℝ) :=
    { toFun := fun x ↦ ![(v₁.2 * x.1 - v₁.1 * x.2) / d, (-v₀.2 * x.1 + v₀.1 * x.2) / d]
      invFun := fun c ↦ c 0 • v₀ + c 1 • v₁
      map_add' := fun x y ↦ by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun r x ↦ by ext i; fin_cases i <;> simp <;> ring
      left_inv := fun x ↦ by
        ext <;> simp only [CEPlane.add_fst, CEPlane.add_snd, CEPlane.smul_fst, CEPlane.smul_snd,
          Matrix.cons_val_zero,
            Matrix.cons_val_one] <;> field_simp [hdet] <;> simp only [d] <;> ring
      right_inv := fun c ↦ by
        ext i; fin_cases i
        · change (v₁.2 * (c 0 * v₀.1 + c 1 * v₁.1) - v₁.1 * (c 0 * v₀.2 + c 1 * v₁.2)) / d = c 0
          field_simp [hdet]; simp only [d]; ring
        · change (-v₀.2 * (c 0 * v₀.1 + c 1 * v₁.1) + v₀.1 * (c 0 * v₀.2 + c 1 * v₁.2)) / d = c 1
          field_simp [hdet]; simp only [d]; ring }
  refine ⟨Module.Basis.ofEquivFun e, ?_, ?_⟩
  · apply e.injective
    ext i; fin_cases i <;> simp [e, d]
  · apply e.injective
    ext i; fin_cases i <;> simp [e, d]

private lemma isDiagNonnegSpec_and_bij_of_two_eigenvecs {S : CEPlane →ₗ[ℝ] CEPlane}
    {v₀ v₁ : CEPlane} {μ₀ μ₁ : ℝ} (hdet : v₀.1 * v₁.2 - v₀.2 * v₁.1 ≠ 0)
    (hμ₀ : 0 < μ₀) (hμ₁ : 0 < μ₁) (he₀ : S v₀ = μ₀ • v₀) (he₁ : S v₁ = μ₁ • v₁) :
    Function.Bijective S ∧ IsDiagNonnegSpec S := by
  obtain ⟨b, hb0, hb1⟩ := basis_of_two_vecs hdet
  let ev2 : Fin 2 → ℝ := ![μ₀, μ₁]
  have hev2 : ∀ i : Fin 2, S (b i) = ev2 i • b i := fun i ↦ by
    fin_cases i
    · simpa [ev2, hb0] using he₀
    · simpa [ev2, hb1] using he₁
  have hev2_pos : ∀ i : Fin 2, 0 < ev2 i := fun i ↦ by
    fin_cases i
    · simpa [ev2] using hμ₀
    · simpa [ev2] using hμ₁
  have hS_repr : ∀ (z : CEPlane) (i : Fin 2), b.repr (S z) i = b.repr z i * ev2 i := by
    intro z i
    have hz : S z = ∑ j : Fin 2, (b.repr z j * ev2 j) • b j := by
      conv_lhs => rw [← b.sum_repr z]
      simp only [map_sum, map_smul, hev2, smul_smul]
    rw [hz, Fin.sum_univ_two, map_add, map_smul, map_smul, b.repr_self, b.repr_self]
    fin_cases i <;> simp
  have hbij : Function.Bijective S := by
    refine ⟨fun x y hxy ↦ b.ext_elem fun i ↦ ?_, fun y ↦ ?_⟩
    · have hcoord : b.repr (S x) i = b.repr (S y) i := congrArg (fun z ↦ b.repr z i) hxy
      rw [hS_repr x i, hS_repr y i] at hcoord
      exact mul_right_cancel₀ (hev2_pos i).ne' hcoord
    · refine ⟨∑ i : Fin 2, (b.repr y i / ev2 i) • b i, ?_⟩
      simp only [map_sum, map_smul, hev2, smul_smul]
      simp_rw [fun i : Fin 2 ↦ div_mul_cancel₀ (b.repr y i) (hev2_pos i).ne']
      exact b.sum_repr y
  refine ⟨hbij, ?_⟩
  rw [isDiagNonnegSpec_iff]
  let eFin : Fin 2 ≃ Fin (Module.finrank ℝ CEPlane) := finCongr finrank_cePlane.symm
  exact ⟨b.reindex eFin, fun i ↦ ev2 (eFin.symm i), fun i ↦ (hev2_pos _).le,
    fun i ↦ by simpa using hev2 (eFin.symm i)⟩

/-- If `0 < ceDetS φ < 9 / 4`, then `(ceDual ∘ φ, ceVec ∘ φ)` is an admissible unit-norm
diagonalizable nonnegative discrete ASF for `CEPlane`. -/
theorem isUnitDiagNonnegASF_ceDual_ceVec {φ : Fin 3 → ℝ} (hpos : 0 < ceDetS φ)
    (hlt : ceDetS φ < 9 / 4) :
    IsUnitDiagNonnegASF (fun j ↦ ceDual (φ j)) (fun j ↦ ceVec (φ j)) := by
  set S := discreteFrameOp (fun j ↦ ceDual (φ j)) (fun j ↦ ceVec (φ j))
  set a := ceS00 φ
  set b := ceS01 φ
  set c := ceS10 φ
  set d := ceS11 φ
  have htr : a + d = 3 := ceS_trace φ
  have hdet : a * d - b * c = ceDetS φ := ceS_det φ
  have hS : ∀ v : CEPlane, S v = ⟨a * v.1 + b * v.2, c * v.1 + d * v.2⟩ := fun v ↦
    CEPlane.ext (discreteFrameOp_ce_fst φ v) (discreteFrameOp_ce_snd φ v)
  have hspec_bij : Function.Bijective S ∧ IsDiagNonnegSpec S := by
    by_cases hb : b ≠ 0
    · set δ := Real.sqrt (9 - 4 * ceDetS φ)
      have hδ_pos : 0 < δ := Real.sqrt_pos.mpr (by linarith)
      have hδ_sq : δ ^ 2 = 9 - 4 * ceDetS φ := Real.sq_sqrt (by linarith)
      have hδ_lt : δ < 3 := by nlinarith
      set μ₀ := (3 + δ) / 2
      set μ₁ := (3 - δ) / 2
      have hμ₀ : 0 < μ₀ := by dsimp only [μ₀]; linarith
      have hμ₁ : 0 < μ₁ := by dsimp only [μ₁]; linarith
      have hchar0 : (a - μ₀) * (d - μ₀) = b * c := by dsimp only [μ₀]; nlinarith
      have hchar1 : (a - μ₁) * (d - μ₁) = b * c := by dsimp only [μ₁]; nlinarith
      refine isDiagNonnegSpec_and_bij_of_two_eigenvecs (v₀ := ⟨b, μ₀ - a⟩) (v₁ := ⟨b, μ₁ - a⟩)
        (μ₀ := μ₀) (μ₁ := μ₁) ?_ hμ₀ hμ₁ ?_ ?_
      · rw [show b * (μ₁ - a) - (μ₀ - a) * b = -b * δ by dsimp only [μ₀, μ₁]; ring]
        exact mul_ne_zero (neg_ne_zero.mpr hb) hδ_pos.ne'
      · rw [hS]; ext <;> simp only [CEPlane.smul_fst, CEPlane.smul_snd] <;> nlinarith
      · rw [hS]; ext <;> simp only [CEPlane.smul_fst, CEPlane.smul_snd] <;> nlinarith
    · push Not at hb
      have had : a * d = ceDetS φ := by rw [hb, zero_mul, sub_zero] at hdet; exact hdet
      have hne : a ≠ d := fun heq ↦ by rw [heq] at htr had; nlinarith
      refine isDiagNonnegSpec_and_bij_of_two_eigenvecs (v₀ := ⟨a - d, c⟩) (v₁ := ⟨0, 1⟩)
        (μ₀ := a) (μ₁ := d) (by simp [sub_ne_zero.mpr hne]) (by nlinarith) (by nlinarith) ?_ ?_
      · rw [hS, hb]; ext <;> simp only [CEPlane.smul_fst, CEPlane.smul_snd] <;> ring
      · rw [hS, hb]; ext <;> simp only [CEPlane.smul_fst, CEPlane.smul_snd] <;> ring
  rw [isUnitDiagNonnegASF_iff]
  exact ⟨isDiscreteASF_iff.mpr hspec_bij.1, fun j ↦ norm_ceDual (φ j), fun j ↦ norm_ceVec (φ j),
    fun j ↦ ceDual_apply_self (φ j), hspec_bij.2⟩

/-- Frame correlation of `(ceDual ∘ φ, ceVec ∘ φ)` equals the off-diagonal maximum of `|ceA|`. -/
theorem discreteFrameCorrelation_ceDual_ceVec (φ : Fin 3 → ℝ) :
    discreteFrameCorrelation (by decide : 1 < 3)
        (fun j ↦ ceDual (φ j)) (fun j ↦ ceVec (φ j)) =
      discreteOffDiagMax (by decide : 1 < 3) (fun j k ↦ |ceA (φ j) (φ k)|) := by
  rw [discreteFrameCorrelation_eq]
  congr 1; funext j k
  rw [ceDual_apply_ceVec, Real.norm_eq_abs]

/-! ### Necessity and monotone Weierstrass coordinate reduction -/

private lemma ceDetS_comp_perm (ψ : Fin 3 → ℝ) (σ : Equiv.Perm (Fin 3)) :
    ceDetS (ψ ∘ σ) = ceDetS ψ := by
  have hform : ∀ φ : Fin 3 → ℝ, 2 * ceDetS φ =
      9 - ∑ j : Fin 3, ∑ k : Fin 3, ceA (φ j) (φ k) * ceA (φ k) (φ j) := fun φ ↦ by
    simp only [ceDetS_def, Fin.sum_univ_three, ceA_self]; ring
  have hsum : ∑ j : Fin 3, ∑ k : Fin 3,
      ceA (ψ (σ j)) (ψ (σ k)) * ceA (ψ (σ k)) (ψ (σ j)) =
      ∑ j : Fin 3, ∑ k : Fin 3, ceA (ψ j) (ψ k) * ceA (ψ k) (ψ j) := by
    rw [Equiv.sum_comp σ (fun j ↦ ∑ k : Fin 3, ceA (ψ j) (ψ (σ k)) * ceA (ψ (σ k)) (ψ j))]
    exact Finset.sum_congr rfl fun j _ ↦
      Equiv.sum_comp σ (fun k ↦ ceA (ψ j) (ψ k) * ceA (ψ k) (ψ j))
  have h1 := hform (ψ ∘ σ)
  simp only [Function.comp_apply] at h1
  linarith [hform ψ]

private lemma discreteOffDiagMax_comp_perm (g : Fin 3 → Fin 3 → ℝ) (σ : Equiv.Perm (Fin 3)) :
    discreteOffDiagMax (by decide : 1 < 3) (fun j k ↦ g (σ j) (σ k)) =
      discreteOffDiagMax (by decide : 1 < 3) g := by
  apply le_antisymm
  · rw [discreteOffDiagMax_le_iff]
    exact fun j k hjk ↦ le_discreteOffDiagMax (by decide : 1 < 3) g (σ.injective.ne hjk)
  · rw [discreteOffDiagMax_le_iff]
    intro j k hjk
    simpa using le_discreteOffDiagMax (by decide : 1 < 3) (fun a b ↦ g (σ a) (σ b))
      (σ.symm.injective.ne hjk)

private lemma ceDetS_bounds_of_isUnitDiagNonnegASF {ψ : Fin 3 → ℝ}
    (hbij : Function.Bijective (discreteFrameOp (fun j ↦ ceDual (ψ j)) (fun j ↦ ceVec (ψ j))))
    (hspec : IsDiagNonnegSpec (discreteFrameOp (fun j ↦ ceDual (ψ j)) (fun j ↦ ceVec (ψ j)))) :
    0 < ceDetS ψ ∧ (ceDetS ψ < 9 / 4 ∨
      (ceDetS ψ = 9 / 4 ∧ ∑ j : Fin 3, (ceU (ψ j)).1 * (cePsi (ψ j)).1 = 3 / 2)) := by
  set S := discreteFrameOp (fun j ↦ ceDual (ψ j)) (fun j ↦ ceVec (ψ j))
  obtain ⟨b, ev, hev_nonneg, hev_eq⟩ := isDiagNonnegSpec_iff.mp hspec
  let eFin : Fin (Module.finrank ℝ CEPlane) ≃ Fin 2 := finCongr finrank_cePlane
  let b₂ : Module.Basis (Fin 2) ℝ CEPlane := b.reindex eFin
  set μ₀ := ev (eFin.symm 0)
  set μ₁ := ev (eFin.symm 1)
  have hS0 : S (b₂ 0) = μ₀ • b₂ 0 := by simpa [b₂, μ₀] using hev_eq (eFin.symm 0)
  have hS1 : S (b₂ 1) = μ₁ • b₂ 1 := by simpa [b₂, μ₁] using hev_eq (eFin.symm 1)
  have hμ₀_pos : 0 < μ₀ := lt_of_le_of_ne (hev_nonneg _) fun h0 ↦
    b₂.ne_zero 0 (hbij.1 (by rw [hS0, ← h0, zero_smul, map_zero]))
  have hμ₁_pos : 0 < μ₁ := lt_of_le_of_ne (hev_nonneg _) fun h0 ↦
    b₂.ne_zero 1 (hbij.1 (by rw [hS1, ← h0, zero_smul, map_zero]))
  set p := (b₂ 0).1; set q := (b₂ 0).2; set r := (b₂ 1).1; set s := (b₂ 1).2
  have hdetP : p * s - q * r ≠ 0 := by
    intro h0
    have hli := b₂.linearIndependent
    by_cases hp : p ≠ 0
    · have hc := Fintype.linearIndependent_iff.mp hli ![r, -p] (by
        simpa [Fin.sum_univ_two] using (CEPlane.ext
          (by change r * p + -p * r = 0; ring)
          (by change r * q + -p * s = 0; linarith) :
          r • b₂ 0 + (-p) • b₂ 1 = 0)) 1
      exact hp (by simpa using hc)
    · push Not at hp
      have hq : q ≠ 0 := fun hq0 ↦ b₂.ne_zero 0 (CEPlane.ext hp hq0)
      have hr : r = 0 := by
        rw [hp, zero_mul, zero_sub] at h0
        exact (mul_eq_zero.mp (neg_eq_zero.mp h0)).resolve_left hq
      have hc := Fintype.linearIndependent_iff.mp hli ![s, -q] (by
        simpa [Fin.sum_univ_two] using (CEPlane.ext
          (by change s * p + -q * r = 0; rw [hp, hr]; ring)
          (by change s * q + -q * s = 0; ring) :
          s • b₂ 0 + (-q) • b₂ 1 = 0)) 1
      exact hq (by simpa using hc)
  have ha0 : ceS00 ψ * p + ceS01 ψ * q = μ₀ * p := by
    simpa only [S, discreteFrameOp_ce_fst, CEPlane.smul_fst] using congrArg CEPlane.fst hS0
  have ha1 : ceS10 ψ * p + ceS11 ψ * q = μ₀ * q := by
    simpa only [S, discreteFrameOp_ce_snd, CEPlane.smul_snd] using congrArg CEPlane.snd hS0
  have hb0 : ceS00 ψ * r + ceS01 ψ * s = μ₁ * r := by
    simpa only [S, discreteFrameOp_ce_fst, CEPlane.smul_fst] using congrArg CEPlane.fst hS1
  have hb1 : ceS10 ψ * r + ceS11 ψ * s = μ₁ * s := by
    simpa only [S, discreteFrameOp_ce_snd, CEPlane.smul_snd] using congrArg CEPlane.snd hS1
  have htr_eq : μ₀ + μ₁ = 3 := by
    have hmul : (ceS00 ψ + ceS11 ψ) * (p * s - q * r) = (μ₀ + μ₁) * (p * s - q * r) := by
      linear_combination s * ha0 - r * ha1 - q * hb0 + p * hb1
    linarith [mul_right_cancel₀ hdetP hmul, ceS_trace ψ]
  have hdet_eq : ceDetS ψ = μ₀ * μ₁ := by
    have hmul : (ceS00 ψ * ceS11 ψ - ceS01 ψ * ceS10 ψ) * (p * s - q * r) =
        (μ₀ * μ₁) * (p * s - q * r) := by
      calc (ceS00 ψ * ceS11 ψ - ceS01 ψ * ceS10 ψ) * (p * s - q * r)
          = (ceS00 ψ * p + ceS01 ψ * q) * (ceS10 ψ * r + ceS11 ψ * s) -
            (ceS10 ψ * p + ceS11 ψ * q) * (ceS00 ψ * r + ceS01 ψ * s) := by ring
        _ = (μ₀ * p) * (μ₁ * s) - (μ₀ * q) * (μ₁ * r) := by rw [ha0, ha1, hb0, hb1]
        _ = (μ₀ * μ₁) * (p * s - q * r) := by ring
    linarith [mul_right_cancel₀ hdetP hmul, ceS_det ψ]
  refine ⟨by rw [hdet_eq]; exact mul_pos hμ₀_pos hμ₁_pos, ?_⟩
  rcases lt_or_eq_of_le (by nlinarith [sq_nonneg (μ₀ - μ₁)] : ceDetS ψ ≤ 9 / 4) with hlt | heq
  · exact Or.inl hlt
  · right; refine ⟨heq, ?_⟩
    have hμeq : μ₀ = 3 / 2 ∧ μ₁ = 3 / 2 := by
      have h0 : μ₀ - μ₁ = 0 := sq_eq_zero_iff.mp (by nlinarith)
      exact ⟨by linarith, by linarith⟩
    have hS_scalar : ∀ x : CEPlane, S x = (3 / 2 : ℝ) • x := fun x ↦ by
      conv_lhs => rw [← b₂.sum_repr x]
      rw [Fin.sum_univ_two, map_add, map_smul, map_smul, hS0, hS1, hμeq.1, hμeq.2,
        smul_comm ((b₂.repr x) 0), smul_comm ((b₂.repr x) 1), ← smul_add]
      congr 1; simpa only [Fin.sum_univ_two] using b₂.sum_repr x
    have he1 := congrArg CEPlane.fst (hS_scalar ⟨1, 0⟩)
    rw [discreteFrameOp_ce_fst] at he1
    simp only [CEPlane.smul_fst, mul_one, mul_zero, add_zero] at he1
    have hcomm : ∑ j : Fin 3, (ceU (ψ j)).1 * (cePsi (ψ j)).1 = ceS00 ψ :=
      Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
    rw [hcomm, he1]

private lemma exists_half_u_of_monotone_angles {φ : Fin 3 → ℝ} (hmono : Monotone φ)
    (hrange : ∀ i, φ i ∈ Set.Ico 0 Real.pi) :
    ∃ (h : Fin 3 → Bool) (u : Fin 3 → ℝ),
      (h = ![false, false, false] ∨ h = ![false, false, true] ∨
        h = ![false, true, true] ∨ h = ![true, true, true]) ∧
      (∀ i, u i ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ i j : Fin 3, i < j → h i = h j → u i ≤ u j) ∧
      (∀ i, ceHalfPhi (h i) (u i) = φ i) := by
  classical
  let h : Fin 3 → Bool := fun i ↦ decide (Real.pi / 2 < φ i)
  let u : Fin 3 → ℝ := fun i ↦
    if h i then 1 - Real.tan ((Real.pi - φ i) / 2) else Real.tan (φ i / 2)
  have hpi : 0 < Real.pi := Real.pi_pos
  have hh_mono : ∀ i j : Fin 3, i ≤ j → h i = true → h j = true := fun i j hij hi ↦ by
    simp only [h, decide_eq_true_eq] at hi ⊢; exact lt_of_lt_of_le hi (hmono hij)
  have hh_cases : h = ![false, false, false] ∨ h = ![false, false, true] ∨
      h = ![false, true, true] ∨ h = ![true, true, true] := by
    cases h0 : h 0 <;> cases h1 : h 1 <;> cases h2 : h 2
    · exact Or.inl (by ext i; fin_cases i <;> simp [h0, h1, h2])
    · exact Or.inr (Or.inl (by ext i; fin_cases i <;> simp [h0, h1, h2]))
    · exfalso; have := hh_mono 1 2 (by decide) h1; rw [h2] at this; cases this
    · exact Or.inr (Or.inr (Or.inl (by ext i; fin_cases i <;> simp [h0, h1, h2])))
    · exfalso; have := hh_mono 0 1 (by decide) h0; rw [h1] at this; cases this
    · exfalso; have := hh_mono 0 1 (by decide) h0; rw [h1] at this; cases this
    · exfalso; have := hh_mono 0 2 (by decide) h0; rw [h2] at this; cases this
    · exact Or.inr (Or.inr (Or.inr (by ext i; fin_cases i <;> simp [h0, h1, h2])))
  have hu_mem : ∀ i, u i ∈ Set.Icc (0 : ℝ) 1 := fun i ↦ by
    have h0 := (hrange i).1; have hlt := (hrange i).2
    by_cases hi : h i = true
    · have hgt : Real.pi / 2 < φ i := by simpa [h] using hi
      simp only [u, hi, ↓reduceIte]
      have htan0 : 0 ≤ Real.tan ((Real.pi - φ i) / 2) := by
        rw [← Real.tan_zero]
        exact (Real.strictMonoOn_tan ⟨by linarith, by linarith⟩
          ⟨by linarith, by linarith⟩ (by linarith)).le
      have htan1 : Real.tan ((Real.pi - φ i) / 2) ≤ 1 := by
        rw [← Real.tan_pi_div_four]
        exact (Real.strictMonoOn_tan ⟨by linarith, by linarith⟩
          ⟨by linarith, by linarith⟩ (by linarith)).le
      exact ⟨by linarith, by linarith⟩
    · have hfalse : h i = false := Bool.eq_false_iff.mpr hi
      have hle : φ i ≤ Real.pi / 2 := le_of_not_gt (by simpa [h] using hi)
      simp only [u, hfalse, Bool.false_eq_true, ↓reduceIte]
      refine ⟨?_, ?_⟩
      · rw [← Real.tan_zero]
        exact Real.strictMonoOn_tan.monotoneOn ⟨by linarith, by linarith⟩
          ⟨by linarith, by linarith⟩ (by linarith)
      · rw [← Real.tan_pi_div_four]
        exact Real.strictMonoOn_tan.monotoneOn ⟨by linarith, by linarith⟩
          ⟨by linarith, by linarith⟩ (by linarith)
  have hu_mono : ∀ i j : Fin 3, i < j → h i = h j → u i ≤ u j := fun i j hij hEq ↦ by
    have hφle : φ i ≤ φ j := hmono hij.le
    by_cases hi : h i = true
    · have hj : h j = true := hEq ▸ hi
      have hgi : Real.pi / 2 < φ i := by simpa [h] using hi
      have hgj : Real.pi / 2 < φ j := by simpa [h] using hj
      simp only [u, hi, hj, ↓reduceIte]
      have htan := Real.strictMonoOn_tan.monotoneOn
        ⟨by linarith [(hrange j).2], by linarith⟩
        ⟨by linarith [(hrange i).2], by linarith⟩
        (by linarith : (Real.pi - φ j) / 2 ≤ (Real.pi - φ i) / 2)
      linarith
    · have hif : h i = false := Bool.eq_false_iff.mpr hi
      have hjf : h j = false := hEq ▸ hif
      have hlei : φ i ≤ Real.pi / 2 := le_of_not_gt (by simpa [h] using hi)
      have hlej : φ j ≤ Real.pi / 2 :=
        le_of_not_gt (by simpa [h] using (show h j ≠ true by simp [hjf]))
      simp only [u, hif, hjf, Bool.false_eq_true, ↓reduceIte]
      exact Real.strictMonoOn_tan.monotoneOn
        ⟨by linarith [(hrange i).1], by linarith⟩
        ⟨by linarith [(hrange j).1], by linarith⟩ (by linarith)
  have hinv : ∀ i, ceHalfPhi (h i) (u i) = φ i := fun i ↦ by
    by_cases hi : h i = true
    · have hgt : Real.pi / 2 < φ i := by simpa [h] using hi
      have hlt : φ i < Real.pi := (hrange i).2
      simp only [u, hi, ↓reduceIte, ceHalfPhi_true, sub_sub_cancel]
      rw [Real.arctan_tan (by linarith) (by linarith)]; ring
    · have hif : h i = false := Bool.eq_false_iff.mpr hi
      have h0 : 0 ≤ φ i := (hrange i).1
      have hle : φ i ≤ Real.pi / 2 := le_of_not_gt (by simpa [h] using hi)
      simp only [u, hif, Bool.false_eq_true, ↓reduceIte, ceHalfPhi_false]
      rw [Real.arctan_tan (by linarith) (by linarith)]; ring
  exact ⟨h, u, hh_cases, hu_mem, hu_mono, hinv⟩

/-- Every admissible unit-norm diagonalizable nonnegative discrete ASF `(f, τ)` of length `3` on
`CEPlane` reduces to sorted monotone Weierstrass coordinates `(h, u)` with `0 < ceDetS φ ≤ 9 / 4`
(and `S₀₀ = 3 / 2` in the boundary case `ceDetS φ = 9 / 4`) and identical frame correlation. -/
theorem exists_half_u_of_isUnitDiagNonnegASF {f : Fin 3 → StrongDual ℝ CEPlane}
    {τ : Fin 3 → CEPlane} (hadm : IsUnitDiagNonnegASF f τ) :
    ∃ (h : Fin 3 → Bool) (u : Fin 3 → ℝ),
      (h = ![false, false, false] ∨ h = ![false, false, true] ∨
        h = ![false, true, true] ∨ h = ![true, true, true]) ∧
      (∀ i, u i ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ i j : Fin 3, i < j → h i = h j → u i ≤ u j) ∧
      (let φ := fun i ↦ ceHalfPhi (h i) (u i);
        0 < ceDetS φ ∧
        (ceDetS φ < 9 / 4 ∨
          (ceDetS φ = 9 / 4 ∧ ∑ j : Fin 3, (ceU (φ j)).1 * (cePsi (φ j)).1 = 3 / 2)) ∧
        discreteFrameCorrelation (by decide : 1 < 3) f τ =
          discreteOffDiagMax (by decide : 1 < 3) (fun j k ↦ |ceA (φ j) (φ k)|)) := by
  obtain ⟨hbij, hfnorm, hτnorm, hdiag, hspec⟩ := isUnitDiagNonnegASF_iff.mp hadm
  have hrep : ∀ j : Fin 3, ∃ (ψ : ℝ) (ε : ℝ),
      ψ ∈ Set.Ico 0 Real.pi ∧ (ε = 1 ∨ ε = -1) ∧ τ j = ε • ceVec ψ ∧ f j = ε • ceDual ψ := by
    intro j
    obtain ⟨ψ, ε, hψ, hε, hτ⟩ := exists_sign_angle_of_norm_eq_one (hτnorm j)
    have hε_sq : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
    have hε_abs : |ε| = 1 := by rcases hε with rfl | rfl <;> norm_num
    have hεf_norm : ‖ε • f j‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, hε_abs, one_mul, hfnorm j]
    have hεf_apply : (ε • f j) (ceVec ψ) = 1 := by
      have h1 := hdiag j
      rw [hτ, map_smul, smul_eq_mul] at h1
      simpa [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul] using h1
    have hf_eq : f j = ε • ceDual ψ := by
      rw [← eq_ceDual_of_norm_eq_one_of_apply_ceVec hεf_norm hεf_apply, smul_smul, hε_sq, one_smul]
    exact ⟨ψ, ε, hψ, hε, hτ, hf_eq⟩
  choose ψ ε hψ_mem hε_sign hτ_eq hf_eq using hrep
  have hε_sq : ∀ j, ε j * ε j = 1 := fun j ↦ by rcases hε_sign j with h | h <;> simp [h]
  have hε_abs : ∀ j, |ε j| = 1 := fun j ↦ by rcases hε_sign j with h | h <;> simp [h]
  have hop_eq : discreteFrameOp f τ =
      discreteFrameOp (fun j ↦ ceDual (ψ j)) (fun j ↦ ceVec (ψ j)) := by
    apply LinearMap.ext; intro x
    simp only [discreteFrameOp_apply, hf_eq, hτ_eq, FunLike.coe_smul, Pi.smul_apply,
      smul_eq_mul, smul_smul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [show ε j * ceDual (ψ j) x * ε j = (ε j * ε j) * ceDual (ψ j) x by ring, hε_sq j, one_mul]
  rw [isDiscreteASF_iff] at hbij
  rw [hop_eq] at hbij hspec
  obtain ⟨hdet_pos, hdet_ub⟩ := ceDetS_bounds_of_isUnitDiagNonnegASF hbij hspec
  have hcorr_eq : discreteFrameCorrelation (by decide : 1 < 3) f τ =
      discreteOffDiagMax (by decide : 1 < 3) (fun j k ↦ |ceA (ψ j) (ψ k)|) := by
    rw [discreteFrameCorrelation_eq]
    congr 1; funext j k
    rw [hf_eq j, hτ_eq k, FunLike.coe_smul, Pi.smul_apply, map_smul, smul_eq_mul,
      smul_eq_mul, ceDual_apply_ceVec, Real.norm_eq_abs, abs_mul, abs_mul, hε_abs j, hε_abs k,
      one_mul, one_mul]
  let σ : Equiv.Perm (Fin 3) := Tuple.sort ψ
  let φ : Fin 3 → ℝ := ψ ∘ σ
  obtain ⟨h, u, hh_cases, hu_mem, hu_mono, hinv⟩ :=
    exists_half_u_of_monotone_angles (Tuple.monotone_sort ψ) (fun i ↦ hψ_mem (σ i))
  refine ⟨h, u, hh_cases, hu_mem, hu_mono, ?_⟩
  dsimp only
  simp_rw [hinv]
  have hdet_eq : ceDetS φ = ceDetS ψ := ceDetS_comp_perm ψ σ
  have hsum_eq : ∑ j : Fin 3, (ceU (φ j)).1 * (cePsi (φ j)).1 =
      ∑ j : Fin 3, (ceU (ψ j)).1 * (cePsi (ψ j)).1 :=
    Equiv.sum_comp σ (fun j ↦ (ceU (ψ j)).1 * (cePsi (ψ j)).1)
  refine ⟨hdet_eq.symm ▸ hdet_pos, ?_, ?_⟩
  · rcases hdet_ub with hlt | ⟨heq, hs00⟩
    · exact Or.inl (hdet_eq.symm ▸ hlt)
    · exact Or.inr ⟨hdet_eq.symm ▸ heq, hsum_eq.trans hs00⟩
  · rw [hcorr_eq]
    exact (discreteOffDiagMax_comp_perm (fun j k ↦ |ceA (ψ j) (ψ k)|) σ).symm

end Papers.arxiv_2201_00980
