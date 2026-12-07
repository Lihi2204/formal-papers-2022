module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Katsuaki Morisawa, Takiko Sasaki, Hiroyuki
   Takamura, "The combined effect in one space dimension beyond the general theory for nonlinear
   wave equations", arXiv:2205.07198, https://arxiv.org/abs/2205.07198, DOI:
   https://doi.org/10.3934/cpaa.2023040. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_07198.ClassicalEquivalence
public import Papers.arxiv_2205_07198.AprioriLinear
public import Papers.arxiv_2205_07198.AprioriZero

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Huygens-Subtracted Picard Sequence for Zero-Mass Initial Velocity

Constructs the Section 5 Huygens-subtracted Picard iterates `(zeroUSeq, zeroWSeq)` and their
spatial derivatives `(zeroUxSeq, zeroWxSeq)` (`(U_j, W_j, (U_j)_x, (W_j)_x)` in Section 5 of
`MST_arXiv3.tex`), proves free-wave `InExteriorConeOn` and
`normSupOn` bounds when `\int_{\mathbb{R}} g(x)\,dx = 0`, verifies global continuity, spatial
differentiability, and lightcone support of every iterate, and packages weighted norm helpers
for the contraction proof in `LowerBoundZero`.

## Main declarations

- `Papers.arxiv_2205_07198.zeroSupOnR`, `zeroDataBound`: compact-support initial data norms.
- `Papers.arxiv_2205_07198.zero_freeWave_inExteriorConeOn`,
  `zero_freeWaveDt_inExteriorConeOn`, `zero_freeWaveDx_inExteriorConeOn`,
  `zero_freeWaveDtx_inExteriorConeOn`: exterior-cone support for the free wave and derivatives.
- `Papers.arxiv_2205_07198.zeroUSeq`, `zeroWSeq`, `zeroUxSeq`, `zeroWxSeq`: Picard iterates.
- `Papers.arxiv_2205_07198.zeroPicard_continuous`, `zeroPicard_hasDerivAt_x`,
  `zeroPicard_inLightConeOn`: regularity, spatial derivatives, and lightcone support.
- `Papers.arxiv_2205_07198.zero_duhamelDt_signedPow_diff_four_bound`,
  `zero_duhamelDt_signedPow_diff_three_bound`: weighted difference estimates for `signedPow`.

## Source correspondence

- Section 5 (`Proof of Theorem \ref{thm:lower-bound_zero}`, equations (5.1)–(5.3), lines
  1173–1213, and unnumbered free-wave bounds, lines 1294–1331) in
  `MST_arXiv3.tex` (`arXiv:2205.07198v4`).

## Formalization Notes

None.
-/

namespace Papers.arxiv_2205_07198

open MeasureTheory Set

public section

/-! ### Initial Data Bounds and Free-Wave Exterior-Cone Support -/

/-- Supremum of `|h x|` over `[-R, R]`. -/
noncomputable def zeroSupOnR (R : ℝ) (h : ℝ → ℝ) : ℝ :=
  sSup ((fun x ↦ |h x|) '' Icc (-R) R)

@[simp]
theorem zeroSupOnR_apply (R : ℝ) (h : ℝ → ℝ) :
    zeroSupOnR R h = sSup ((fun x ↦ |h x|) '' Icc (-R) R) := by
  unfold zeroSupOnR; rfl

theorem zeroSupOnR_nonneg (R : ℝ) (h : ℝ → ℝ) : 0 ≤ zeroSupOnR R h := by
  rw [zeroSupOnR_apply]
  exact Real.sSup_nonneg (by rintro r ⟨_, _, rfl⟩; exact abs_nonneg _)

theorem zero_abs_le_zeroSupOnR_of_support {R : ℝ} (hR : 0 ≤ R) {h : ℝ → ℝ}
    (hh : Continuous h) (hvan : ∀ x, R < |x| → h x = 0) (x : ℝ) :
    |h x| ≤ zeroSupOnR R h := by
  rw [zeroSupOnR_apply]
  have hbdd : BddAbove ((fun y ↦ |h y|) '' Icc (-R) R) :=
    (isCompact_Icc.image_of_continuousOn hh.abs.continuousOn).bddAbove
  by_cases hx : |x| ≤ R
  · exact le_csSup hbdd ⟨x, abs_le.mp hx, rfl⟩
  · push Not at hx
    rw [hvan x hx, abs_zero]
    exact le_trans (abs_nonneg (h 0)) (le_csSup hbdd ⟨0, ⟨by linarith, hR⟩, rfl⟩)

/-- Combined `C^2 × C^1` initial data bound `≥ 1` on `[-R, R]`. -/
noncomputable def zeroDataBound (R : ℝ) (f g : ℝ → ℝ) : ℝ :=
  1 + zeroSupOnR R f + zeroSupOnR R (deriv f) + zeroSupOnR R (deriv (deriv f)) +
    zeroSupOnR R g + zeroSupOnR R (deriv g) + ∫ x in (-R)..R, |g x|

@[simp]
theorem zeroDataBound_apply (R : ℝ) (f g : ℝ → ℝ) :
    zeroDataBound R f g =
      1 + zeroSupOnR R f + zeroSupOnR R (deriv f) + zeroSupOnR R (deriv (deriv f)) +
        zeroSupOnR R g + zeroSupOnR R (deriv g) + ∫ x in (-R)..R, |g x| := by
  unfold zeroDataBound; rfl

theorem one_le_zeroDataBound {R : ℝ} (hR : 0 ≤ R) (f g : ℝ → ℝ) :
    1 ≤ zeroDataBound R f g := by
  rw [zeroDataBound_apply]
  have hint : 0 ≤ ∫ x in (-R)..R, |g x| :=
    intervalIntegral.integral_nonneg (by linarith) fun _ _ ↦ abs_nonneg _
  linarith [zeroSupOnR_nonneg R f, zeroSupOnR_nonneg R (deriv f),
    zeroSupOnR_nonneg R (deriv (deriv f)), zeroSupOnR_nonneg R g, zeroSupOnR_nonneg R (deriv g)]

private lemma zero_deriv_vanish {h : ℝ → ℝ} {R : ℝ} (hvan : ∀ z, R < |z| → h z = 0)
    (y : ℝ) (hy : R < |y|) : deriv h y = 0 := by
  have hev : h =ᶠ[nhds y] 0 := Filter.eventuallyEq_of_mem
    (isOpen_lt continuous_const continuous_abs |>.mem_nhds hy) fun z hz ↦ hvan z hz
  simp [hev.deriv_eq]

private lemma zero_abs_half_sum4 {a b c d M₁ M₂ : ℝ} (ha : |a| ≤ M₁) (hb : |b| ≤ M₁)
    (hc : |c| ≤ M₂) (hd : |d| ≤ M₂) : |(1 / 2 : ℝ) * (a + b + c + d)| ≤ M₁ + M₂ := by
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  linarith [abs_add_le (a + b + c) d, abs_add_le (a + b) c, abs_add_le a b]

theorem zero_freeWave_inExteriorConeOn {f g : ℝ → ℝ} {R T : ℝ} (hR : 0 ≤ R)
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 1 g) (hsupp : HasInitialSupport f g R)
    (hg_zero : ∫ x, g x = 0) :
    InExteriorConeOn R T (fun p ↦ freeWave f g p.1 p.2) := by
  have hg_int : ∫ y in (-R)..R, g y = 0 :=
    (intervalIntegral_eq_integral_of_support hR (hasInitialSupport_iff.mp hsupp).2).trans hg_zero
  exact inExteriorConeOn_of_inLightCone_inHuygensRegion (freeWave_inLightCone hR hsupp)
    fun _ _ hD ↦ freeWave_eq_zero_of_inHuygensRegion hsupp hf.continuous hg.continuous hg_int hD

theorem zero_freeWaveDt_inExteriorConeOn {f g : ℝ → ℝ} {R T : ℝ}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 1 g) (hsupp : HasInitialSupport f g R) :
    InExteriorConeOn R T (fun p ↦ freeWaveDt f g p.1 p.2) :=
  inExteriorConeOn_of_inLightCone_inHuygensRegion (freeWaveDt_inLightCone hsupp)
    fun _ _ hD ↦ freeWaveDt_eq_zero_of_inHuygensRegion hsupp (hf.of_le (by norm_num))
      hg.continuous hD

theorem zero_freeWaveDx_inExteriorConeOn {f g : ℝ → ℝ} {R T : ℝ}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 1 g) (hsupp : HasInitialSupport f g R) :
    InExteriorConeOn R T (fun p ↦ freeWaveDx f g p.1 p.2) :=
  inExteriorConeOn_of_inLightCone_inHuygensRegion (freeWaveDx_inLightCone hsupp)
    fun _ _ hD ↦ freeWaveDx_eq_zero_of_inHuygensRegion hsupp (hf.of_le (by norm_num))
      hg.continuous hD

theorem zero_freeWaveDtx_inExteriorConeOn {f g : ℝ → ℝ} {R T : ℝ}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 1 g) (hsupp : HasInitialSupport f g R) :
    InExteriorConeOn R T (fun p ↦ freeWaveDtx f g p.1 p.2) :=
  inExteriorConeOn_of_inLightCone_inHuygensRegion (freeWaveDtx_inLightCone hsupp)
    fun _ _ hD ↦ freeWaveDtx_eq_zero_of_inHuygensRegion hsupp hf hg hD

theorem zero_abs_freeWave_le {f g : ℝ → ℝ} {R : ℝ} (hR : 0 ≤ R) (hf : ContDiff ℝ 2 f)
    (hg : ContDiff ℝ 1 g) (hsupp : HasInitialSupport f g R) (x t : ℝ) :
    |freeWave f g x t| ≤ zeroDataBound R f g := by
  have hs := hasInitialSupport_iff.mp hsupp
  have hf_bd := zero_abs_le_zeroSupOnR_of_support hR hf.continuous hs.1
  have hg_van : ∀ y, R < |y| → |g y| = 0 := fun y hy ↦ by rw [hs.2 y hy, abs_zero]
  have hg_ind : (fun y ↦ |g y|) = Set.indicator (Icc (-R) R) (fun y ↦ |g y|) := by
    ext y; by_cases hy : y ∈ Icc (-R) R
    · simp [hy]
    · simp only [hy, not_false_eq_true, indicator_of_notMem]
      rw [mem_Icc, not_and_or, not_le, not_le] at hy
      rcases hy with hlt | hgt
      · exact hg_van y (by rw [abs_of_neg (by linarith)]; linarith)
      · exact hg_van y (by rw [abs_of_pos (by linarith)]; linarith)
  have hg_int : Integrable (fun y ↦ |g y|) volume := by
    rw [hg_ind]
    exact (hg.continuous.abs.continuousOn.integrableOn_compact isCompact_Icc).integrable_indicator
      measurableSet_Icc
  have hg_bd : |∫ y in (x - t)..(x + t), g y| ≤ ∫ y in (-R)..R, |g y| := by
    rw [intervalIntegral_eq_integral_of_support hR hg_van]
    have hn : ∀ a b : ℝ, a ≤ b → |∫ y in a..b, g y| ≤ ∫ y, |g y| := fun a b hab ↦ by
      rw [intervalIntegral.integral_of_le hab]
      have hle := MeasureTheory.norm_integral_le_integral_norm (μ := volume.restrict (Ioc a b)) g
      rw [Real.norm_eq_abs] at hle
      exact le_trans hle (setIntegral_le_integral hg_int
        (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _))
    rcases le_total (x - t) (x + t) with hab | hba
    · exact hn _ _ hab
    · rw [intervalIntegral.integral_symm, abs_neg]; exact hn _ _ hba
  have hint_nn : 0 ≤ ∫ y in (-R)..R, |g y| :=
    intervalIntegral.integral_nonneg (by linarith) fun _ _ ↦ abs_nonneg _
  have hbd : |freeWave f g x t| ≤ zeroSupOnR R f + ∫ y in (-R)..R, |g y| := by
    rw [freeWave_apply]
    have h1 := abs_add_le ((1 / 2 : ℝ) * (f (x + t) + f (x - t)))
      ((1 / 2 : ℝ) * ∫ y in (x - t)..(x + t), g y)
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at h1
    have h2 := abs_add_le (f (x + t)) (f (x - t))
    linarith [hf_bd (x + t), hf_bd (x - t), h1, h2, hg_bd, hint_nn]
  rw [zeroDataBound_apply]
  linarith [hbd, zeroSupOnR_nonneg R (deriv f), zeroSupOnR_nonneg R (deriv (deriv f)),
    zeroSupOnR_nonneg R g, zeroSupOnR_nonneg R (deriv g)]

theorem zero_abs_freeWaveDt_le {f g : ℝ → ℝ} {R : ℝ} (hR : 0 ≤ R) (hf : ContDiff ℝ 2 f)
    (hg : ContDiff ℝ 1 g) (hsupp : HasInitialSupport f g R) (x t : ℝ) :
    |freeWaveDt f g x t| ≤ zeroDataBound R f g := by
  have hs := hasInitialSupport_iff.mp hsupp
  have hdf := zero_abs_le_zeroSupOnR_of_support hR (hf.continuous_deriv (by norm_num))
    (zero_deriv_vanish hs.1)
  have hgb := zero_abs_le_zeroSupOnR_of_support hR hg.continuous hs.2
  have hbd := zero_abs_half_sum4 (hdf (x + t)) (by rw [abs_neg]; exact hdf (x - t))
    (hgb (x + t)) (hgb (x - t))
  rw [show deriv f (x + t) + -deriv f (x - t) + g (x + t) + g (x - t) =
      deriv f (x + t) - deriv f (x - t) + g (x + t) + g (x - t) by ring,
    ← freeWaveDt_apply] at hbd
  have hint_nn : 0 ≤ ∫ y in (-R)..R, |g y| :=
    intervalIntegral.integral_nonneg (by linarith) fun _ _ ↦ abs_nonneg _
  rw [zeroDataBound_apply]
  linarith [hbd, zeroSupOnR_nonneg R f, zeroSupOnR_nonneg R (deriv (deriv f)),
    zeroSupOnR_nonneg R (deriv g)]

theorem zero_abs_freeWaveDx_le {f g : ℝ → ℝ} {R : ℝ} (hR : 0 ≤ R) (hf : ContDiff ℝ 2 f)
    (hg : ContDiff ℝ 1 g) (hsupp : HasInitialSupport f g R) (x t : ℝ) :
    |freeWaveDx f g x t| ≤ zeroDataBound R f g := by
  have hs := hasInitialSupport_iff.mp hsupp
  have hdf := zero_abs_le_zeroSupOnR_of_support hR (hf.continuous_deriv (by norm_num))
    (zero_deriv_vanish hs.1)
  have hgb := zero_abs_le_zeroSupOnR_of_support hR hg.continuous hs.2
  have hbd := zero_abs_half_sum4 (hdf (x + t)) (hdf (x - t))
    (hgb (x + t)) (by rw [abs_neg]; exact hgb (x - t))
  rw [show deriv f (x + t) + deriv f (x - t) + g (x + t) + -g (x - t) =
      deriv f (x + t) + deriv f (x - t) + g (x + t) - g (x - t) by ring,
    ← freeWaveDx_apply] at hbd
  have hint_nn : 0 ≤ ∫ y in (-R)..R, |g y| :=
    intervalIntegral.integral_nonneg (by linarith) fun _ _ ↦ abs_nonneg _
  rw [zeroDataBound_apply]
  linarith [hbd, zeroSupOnR_nonneg R f, zeroSupOnR_nonneg R (deriv (deriv f)),
    zeroSupOnR_nonneg R (deriv g)]

theorem zero_abs_freeWaveDtx_le {f g : ℝ → ℝ} {R : ℝ} (hR : 0 ≤ R) (hf : ContDiff ℝ 2 f)
    (hg : ContDiff ℝ 1 g) (hsupp : HasInitialSupport f g R) (x t : ℝ) :
    |freeWaveDtx f g x t| ≤ zeroDataBound R f g := by
  have hs := hasInitialSupport_iff.mp hsupp
  have hddf := zero_abs_le_zeroSupOnR_of_support hR
    ((contDiff_succ_iff_deriv.mp hf).2.2.continuous_deriv le_rfl)
    (zero_deriv_vanish (zero_deriv_vanish hs.1))
  have hdg := zero_abs_le_zeroSupOnR_of_support hR (hg.continuous_deriv le_rfl)
    (zero_deriv_vanish hs.2)
  have hbd := zero_abs_half_sum4 (hddf (x + t)) (by rw [abs_neg]; exact hddf (x - t))
    (hdg (x + t)) (hdg (x - t))
  rw [show deriv (deriv f) (x + t) + -deriv (deriv f) (x - t) + deriv g (x + t) +
      deriv g (x - t) = deriv (deriv f) (x + t) - deriv (deriv f) (x - t) + deriv g (x + t) +
        deriv g (x - t) by ring,
    ← freeWaveDtx_apply] at hbd
  have hint_nn : 0 ≤ ∫ y in (-R)..R, |g y| :=
    intervalIntegral.integral_nonneg (by linarith) fun _ _ ↦ abs_nonneg _
  rw [zeroDataBound_apply]
  linarith [hbd, zeroSupOnR_nonneg R f, zeroSupOnR_nonneg R (deriv f), zeroSupOnR_nonneg R g]

theorem zero_inExteriorConeOn_smul {R T : ℝ} (c : ℝ) {U : ℝ × ℝ → ℝ}
    (hsupp : InExteriorConeOn R T U) : InExteriorConeOn R T (fun r ↦ c * U r) := by
  rw [inExteriorConeOn_iff] at hsupp ⊢
  intro x t ht hcond; rw [hsupp x t ht hcond, mul_zero]

theorem zero_normSupOn_le_of_abs_le {T M : ℝ} (hT : 0 ≤ T) {U : ℝ × ℝ → ℝ}
    (h : ∀ x t, t ∈ Icc (0 : ℝ) T → |U (x, t)| ≤ M) :
    normSupOn T U ≤ M := by
  rw [normSupOn_def]
  refine csSup_le ⟨|U (0, 0)|, 0, 0, ⟨le_rfl, hT⟩, rfl⟩ ?_
  rintro r ⟨x, t, ht, rfl⟩; exact h x t ht

theorem zero_normSupOn_smul_le {T M : ℝ} (hT : 0 ≤ T) (c : ℝ) {U : ℝ × ℝ → ℝ}
    (h : ∀ x t, |U (x, t)| ≤ M) :
    normSupOn T (fun r ↦ c * U r) ≤ |c| * M :=
  zero_normSupOn_le_of_abs_le hT fun x t _ ↦ by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (h x t) (abs_nonneg c)

/-! ### Huygens-Subtracted Picard Iterates -/

private noncomputable def zeroPairSeq (A B p q : ℝ) (f g : ℝ → ℝ) (ε : ℝ) :
    ℕ → (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ)
  | 0 => (fun _ ↦ 0, fun _ ↦ 0)
  | j + 1 =>
    let pair := zeroPairSeq A B p q f g ε j
    let v : ℝ × ℝ → ℝ := fun z ↦
      A * |pair.2 z + ε * freeWaveDt f g z.1 z.2| ^ p +
        B * |pair.1 z + ε * freeWave f g z.1 z.2| ^ q
    (fun r ↦ duhamelOp v r.1 r.2, fun r ↦ duhamelDt v r.1 r.2)

/-- Iterated Duhamel correction `U_j = u_j - ε u⁰` in the strong Huygens regime. -/
noncomputable def zeroUSeq (A B p q : ℝ) (f g : ℝ → ℝ) (ε : ℝ) (j : ℕ) : ℝ × ℝ → ℝ :=
  (zeroPairSeq A B p q f g ε j).1

/-- Iterated Duhamel time-derivative correction `W_j = w_j - ε u⁰_t`. -/
noncomputable def zeroWSeq (A B p q : ℝ) (f g : ℝ → ℝ) (ε : ℝ) (j : ℕ) : ℝ × ℝ → ℝ :=
  (zeroPairSeq A B p q f g ε j).2

/-- Iterated spatial derivative `(U_j)_x = \overline{L'}(A |W_{j-1} + ε u⁰_t|^p + ...)`. -/
noncomputable def zeroUxSeq (A B p q : ℝ) (f g : ℝ → ℝ) (ε : ℝ) : ℕ → ℝ × ℝ → ℝ
  | 0 => fun _ ↦ 0
  | j + 1 => fun r ↦ duhamelDx (fun z ↦
      A * |zeroWSeq A B p q f g ε j z + ε * freeWaveDt f g z.1 z.2| ^ p +
        B * |zeroUSeq A B p q f g ε j z + ε * freeWave f g z.1 z.2| ^ q) r.1 r.2

/-- Iterated spatial derivative `(W_j)_x`. -/
noncomputable def zeroWxSeq (A B p q : ℝ) (f g : ℝ → ℝ) (ε : ℝ) : ℕ → ℝ × ℝ → ℝ
  | 0 => fun _ ↦ 0
  | j + 1 => fun r ↦ duhamelDt (fun z ↦
      A * p * signedPow p (zeroWSeq A B p q f g ε j z + ε * freeWaveDt f g z.1 z.2) *
          (zeroWxSeq A B p q f g ε j z + ε * freeWaveDtx f g z.1 z.2) +
        B * q * signedPow q (zeroUSeq A B p q f g ε j z + ε * freeWave f g z.1 z.2) *
          (zeroUxSeq A B p q f g ε j z + ε * freeWaveDx f g z.1 z.2)) r.1 r.2

@[simp]
theorem zeroUSeq_zero (A B p q : ℝ) (f g : ℝ → ℝ) (ε : ℝ) (r : ℝ × ℝ) :
    zeroUSeq A B p q f g ε 0 r = 0 := by unfold zeroUSeq zeroPairSeq; rfl

@[simp]
theorem zeroWSeq_zero (A B p q : ℝ) (f g : ℝ → ℝ) (ε : ℝ) (r : ℝ × ℝ) :
    zeroWSeq A B p q f g ε 0 r = 0 := by unfold zeroWSeq zeroPairSeq; rfl

@[simp]
theorem zeroUxSeq_zero (A B p q : ℝ) (f g : ℝ → ℝ) (ε : ℝ) (r : ℝ × ℝ) :
    zeroUxSeq A B p q f g ε 0 r = 0 := by unfold zeroUxSeq; rfl

@[simp]
theorem zeroWxSeq_zero (A B p q : ℝ) (f g : ℝ → ℝ) (ε : ℝ) (r : ℝ × ℝ) :
    zeroWxSeq A B p q f g ε 0 r = 0 := by unfold zeroWxSeq; rfl

@[simp]
theorem zeroUSeq_succ (A B p q : ℝ) (f g : ℝ → ℝ) (ε : ℝ) (j : ℕ) (r : ℝ × ℝ) :
    zeroUSeq A B p q f g ε (j + 1) r = duhamelOp (fun z ↦
      A * |zeroWSeq A B p q f g ε j z + ε * freeWaveDt f g z.1 z.2| ^ p +
        B * |zeroUSeq A B p q f g ε j z + ε * freeWave f g z.1 z.2| ^ q) r.1 r.2 := by
  conv_lhs => unfold zeroUSeq; rw [zeroPairSeq.eq_2]
  rfl

@[simp]
theorem zeroWSeq_succ (A B p q : ℝ) (f g : ℝ → ℝ) (ε : ℝ) (j : ℕ) (r : ℝ × ℝ) :
    zeroWSeq A B p q f g ε (j + 1) r = duhamelDt (fun z ↦
      A * |zeroWSeq A B p q f g ε j z + ε * freeWaveDt f g z.1 z.2| ^ p +
        B * |zeroUSeq A B p q f g ε j z + ε * freeWave f g z.1 z.2| ^ q) r.1 r.2 := by
  conv_lhs => unfold zeroWSeq; rw [zeroPairSeq.eq_2]
  rfl

@[simp]
theorem zeroUxSeq_succ (A B p q : ℝ) (f g : ℝ → ℝ) (ε : ℝ) (j : ℕ) (r : ℝ × ℝ) :
    zeroUxSeq A B p q f g ε (j + 1) r = duhamelDx (fun z ↦
      A * |zeroWSeq A B p q f g ε j z + ε * freeWaveDt f g z.1 z.2| ^ p +
        B * |zeroUSeq A B p q f g ε j z + ε * freeWave f g z.1 z.2| ^ q) r.1 r.2 := by
  unfold zeroUxSeq; rfl

@[simp]
theorem zeroWxSeq_succ (A B p q : ℝ) (f g : ℝ → ℝ) (ε : ℝ) (j : ℕ) (r : ℝ × ℝ) :
    zeroWxSeq A B p q f g ε (j + 1) r = duhamelDt (fun z ↦
      A * p * signedPow p (zeroWSeq A B p q f g ε j z + ε * freeWaveDt f g z.1 z.2) *
          (zeroWxSeq A B p q f g ε j z + ε * freeWaveDtx f g z.1 z.2) +
        B * q * signedPow q (zeroUSeq A B p q f g ε j z + ε * freeWave f g z.1 z.2) *
          (zeroUxSeq A B p q f g ε j z + ε * freeWaveDx f g z.1 z.2)) r.1 r.2 := by
  conv_lhs => rw [zeroWxSeq.eq_2]

private lemma zero_rhs_cont {A B p q : ℝ} (hp : 1 < p) (hq : 1 < q) {f g : ℝ → ℝ}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 1 g) {U W Ux Wx : ℝ × ℝ → ℝ} (hU : Continuous U)
    (hW : Continuous W) (hUx : Continuous Ux) (hWx : Continuous Wx) (ε : ℝ) :
    Continuous (fun z : ℝ × ℝ ↦ A * |W z + ε * freeWaveDt f g z.1 z.2| ^ p +
      B * |U z + ε * freeWave f g z.1 z.2| ^ q) ∧
    Continuous (fun z : ℝ × ℝ ↦
      A * p * signedPow p (W z + ε * freeWaveDt f g z.1 z.2) *
          (Wx z + ε * freeWaveDtx f g z.1 z.2) +
        B * q * signedPow q (U z + ε * freeWave f g z.1 z.2) *
          (Ux z + ε * freeWaveDx f g z.1 z.2)) := by
  have hf1 : ContDiff ℝ 1 f := hf.of_le (by norm_num)
  refine ⟨(continuous_const.mul ((hW.add (continuous_const.mul
      (continuous_freeWaveDt hf1 hg.continuous))).abs.rpow_const fun _ ↦ Or.inr (by linarith))).add
      (continuous_const.mul ((hU.add (continuous_const.mul
        (continuous_freeWave hf.continuous hg.continuous))).abs.rpow_const fun _ ↦
          Or.inr (by linarith))),
    ((continuous_const.mul ((continuous_signedPow hp).comp (hW.add (continuous_const.mul
      (continuous_freeWaveDt hf1 hg.continuous))))).mul
      (hWx.add (continuous_const.mul (continuous_freeWaveDtx hf hg)))).add
      ((continuous_const.mul ((continuous_signedPow hq).comp (hU.add (continuous_const.mul
        (continuous_freeWave hf.continuous hg.continuous))))).mul
        (hUx.add (continuous_const.mul (continuous_freeWaveDx hf1 hg.continuous))))⟩

theorem zeroPicard_continuous {A B p q : ℝ} (hp : 1 < p) (hq : 1 < q)
    {f g : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 1 g) (ε : ℝ) (j : ℕ) :
    Continuous (zeroUSeq A B p q f g ε j) ∧ Continuous (zeroWSeq A B p q f g ε j) ∧
      Continuous (zeroUxSeq A B p q f g ε j) ∧ Continuous (zeroWxSeq A B p q f g ε j) := by
  induction j with
  | zero =>
    refine ⟨continuous_const.congr fun r ↦ (zeroUSeq_zero ..).symm,
      continuous_const.congr fun r ↦ (zeroWSeq_zero ..).symm,
      continuous_const.congr fun r ↦ (zeroUxSeq_zero ..).symm,
      continuous_const.congr fun r ↦ (zeroWxSeq_zero ..).symm⟩
  | succ j ih =>
    obtain ⟨hv, hvx⟩ := zero_rhs_cont (A := A) (B := B) hp hq hf hg ih.1 ih.2.1 ih.2.2.1 ih.2.2.2 ε
    refine ⟨(continuous_duhamelOp hv).congr fun r ↦ (zeroUSeq_succ ..).symm,
      (continuous_duhamelDt hv).congr fun r ↦ (zeroWSeq_succ ..).symm,
      (continuous_duhamelDx hv).congr fun r ↦ (zeroUxSeq_succ ..).symm,
      (continuous_duhamelDt hvx).congr fun r ↦ (zeroWxSeq_succ ..).symm⟩

theorem zeroPicard_hasDerivAt_x {A B p q : ℝ} (hp : 1 < p) (hq : 1 < q)
    {f g : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 1 g) (ε : ℝ) (j : ℕ) (x t : ℝ) :
    HasDerivAt (fun y ↦ zeroUSeq A B p q f g ε j (y, t)) (zeroUxSeq A B p q f g ε j (x, t)) x ∧
      HasDerivAt (fun y ↦ zeroWSeq A B p q f g ε j (y, t))
        (zeroWxSeq A B p q f g ε j (x, t)) x := by
  induction j generalizing x t with
  | zero =>
    simp only [zeroUSeq_zero, zeroUxSeq_zero, zeroWSeq_zero, zeroWxSeq_zero]
    exact ⟨hasDerivAt_const x 0, hasDerivAt_const x 0⟩
  | succ j ih =>
    rcases zeroPicard_continuous (A := A) (B := B) hp hq hf hg ε j with ⟨hcU, hcW, hcUx, hcWx⟩
    obtain ⟨hv_cont, hvx_cont⟩ := zero_rhs_cont (A := A) (B := B) hp hq hf hg hcU hcW hcUx hcWx ε
    have hv_deriv : ∀ y s, HasDerivAt (fun z ↦
        A * |zeroWSeq A B p q f g ε j (z, s) + ε * freeWaveDt f g z s| ^ p +
          B * |zeroUSeq A B p q f g ε j (z, s) + ε * freeWave f g z s| ^ q)
        (A * p * signedPow p (zeroWSeq A B p q f g ε j (y, s) + ε * freeWaveDt f g y s) *
            (zeroWxSeq A B p q f g ε j (y, s) + ε * freeWaveDtx f g y s) +
          B * q * signedPow q (zeroUSeq A B p q f g ε j (y, s) + ε * freeWave f g y s) *
            (zeroUxSeq A B p q f g ε j (y, s) + ε * freeWaveDx f g y s)) y := by
      intro y s
      have hp_d := ((hasDerivAt_abs_rpow hp _).comp y
        (((ih y s).2).add ((hasDerivAt_freeWaveDt_x hf hg y s).const_mul ε))).const_mul A
      have hq_d := ((hasDerivAt_abs_rpow hq _).comp y
        (((ih y s).1).add ((hasDerivAt_freeWave_x hf hg y s).const_mul ε))).const_mul B
      exact ((hp_d.add hq_d).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv
        (by dsimp only [Pi.add_apply]; ring)
    refine ⟨?_, ?_⟩
    · simpa only [zeroUSeq_succ, zeroUxSeq_succ] using hasDerivAt_duhamelOp_x hv_cont x t
    · simpa only [zeroWSeq_succ, zeroWxSeq_succ] using
        hasDerivAt_duhamelDt_x hv_cont hvx_cont hv_deriv x t

theorem zeroPicard_inLightConeOn {A B p q R T : ℝ} (hp : 1 < p) (hq : 1 < q) (hR : 0 ≤ R)
    {f g : ℝ → ℝ} (hsupp : HasInitialSupport f g R) (ε : ℝ) (j : ℕ) :
    InLightConeOn R T (zeroUSeq A B p q f g ε j) ∧
      InLightConeOn R T (zeroWSeq A B p q f g ε j) ∧
      InLightConeOn R T (zeroUxSeq A B p q f g ε j) ∧
      InLightConeOn R T (zeroWxSeq A B p q f g ε j) := by
  have hfw := inLightCone_to_inLightConeOn (T := T) (freeWave_inLightCone hR hsupp)
  have hfwt := inLightCone_to_inLightConeOn (T := T) (freeWaveDt_inLightCone hsupp)
  have hfwx := inLightCone_to_inLightConeOn (T := T) (freeWaveDx_inLightCone hsupp)
  have hfwtx := inLightCone_to_inLightConeOn (T := T) (freeWaveDtx_inLightCone hsupp)
  induction j with
  | zero =>
    simp only [inLightConeOn_iff]
    exact ⟨fun _ _ _ _ ↦ zeroUSeq_zero .., fun _ _ _ _ ↦ zeroWSeq_zero ..,
      fun _ _ _ _ ↦ zeroUxSeq_zero .., fun _ _ _ _ ↦ zeroWxSeq_zero ..⟩
  | succ j ih =>
    rcases ih with ⟨ihU, ihW, ihUx, ihWx⟩
    have hv_supp : InLightConeOn R T fun z ↦
        A * |zeroWSeq A B p q f g ε j z + ε * freeWaveDt f g z.1 z.2| ^ p +
          B * |zeroUSeq A B p q f g ε j z + ε * freeWave f g z.1 z.2| ^ q := by
      rw [inLightConeOn_iff]; intro x t ht hgt
      rw [inLightConeOn_iff.mp ihW x t ht hgt, inLightConeOn_iff.mp hfwt x t ht hgt,
        inLightConeOn_iff.mp ihU x t ht hgt, inLightConeOn_iff.mp hfw x t ht hgt,
        mul_zero, add_zero, abs_zero, Real.zero_rpow (by linarith),
        Real.zero_rpow (by linarith), mul_zero, mul_zero, add_zero]
    have hvx_supp : InLightConeOn R T fun z ↦
        A * p * signedPow p (zeroWSeq A B p q f g ε j z + ε * freeWaveDt f g z.1 z.2) *
            (zeroWxSeq A B p q f g ε j z + ε * freeWaveDtx f g z.1 z.2) +
          B * q * signedPow q (zeroUSeq A B p q f g ε j z + ε * freeWave f g z.1 z.2) *
            (zeroUxSeq A B p q f g ε j z + ε * freeWaveDx f g z.1 z.2) := by
      rw [inLightConeOn_iff]; intro x t ht hgt
      rw [inLightConeOn_iff.mp ihWx x t ht hgt, inLightConeOn_iff.mp hfwtx x t ht hgt,
        inLightConeOn_iff.mp ihUx x t ht hgt, inLightConeOn_iff.mp hfwx x t ht hgt,
        mul_zero, add_zero, mul_zero, mul_zero, add_zero]
    have hu := duhamelOp_inLightConeOn hv_supp
    have hw := duhamelDt_inLightConeOn hv_supp
    have hux := duhamelDx_inLightConeOn hv_supp
    have hwx := duhamelDt_inLightConeOn hvx_supp
    simp only [inLightConeOn_iff] at hu hw hux hwx ⊢
    refine ⟨fun x t ht hgt ↦ by rw [zeroUSeq_succ]; exact hu x t ht hgt,
      fun x t ht hgt ↦ by rw [zeroWSeq_succ]; exact hw x t ht hgt,
      fun x t ht hgt ↦ by rw [zeroUxSeq_succ]; exact hux x t ht hgt,
      fun x t ht hgt ↦ by rw [zeroWxSeq_succ]; exact hwx x t ht hgt⟩

/-! ### Weighted Norm Algebra and Nonlinear Difference Helpers -/

theorem zero_normThree_mono_abs {R T : ℝ} (hR : 0 < R) (hT : 0 ≤ T) {U₁ U₂ : ℝ × ℝ → ℝ}
    (hU₂ : ContinuousOn U₂ (univ ×ˢ Icc (0 : ℝ) T)) (hsupp₂ : InLightConeOn R T U₂)
    (hle : ∀ x t, t ∈ Icc (0 : ℝ) T → |U₁ (x, t)| ≤ |U₂ (x, t)|) :
    normThree R T U₁ ≤ normThree R T U₂ := by
  have hbdd := bddAbove_normThree hR hT hU₂ hsupp₂
  refine normThree_le_of_forall hT fun x t ht ↦ ?_
  rw [normThree_def]
  exact le_trans (mul_le_mul_of_nonneg_left (hle x t ht)
    (inv_nonneg.mpr (by linarith [ht.1, abs_nonneg x]))) (le_csSup hbdd ⟨x, t, ht, rfl⟩)

theorem zero_normFour_mono_abs {R T : ℝ} (hR : 0 < R) (hT : 0 ≤ T) {W₁ W₂ : ℝ × ℝ → ℝ}
    (hW₂ : ContinuousOn W₂ (univ ×ˢ Icc (0 : ℝ) T)) (hsupp₂ : InLightConeOn R T W₂)
    (hle : ∀ x t, t ∈ Icc (0 : ℝ) T → |W₁ (x, t)| ≤ |W₂ (x, t)|) :
    normFour R T W₁ ≤ normFour R T W₂ := by
  have hbdd := bddAbove_normFour hR hT hW₂ hsupp₂
  refine normFour_le_of_forall hT fun x t ht ↦ ?_
  rw [normFour_def]
  exact le_trans (mul_le_mul_of_nonneg_left (hle x t ht)
    (le_of_lt (huygensWeight_pos (x := x) hR ht.1))) (le_csSup hbdd ⟨x, t, ht, rfl⟩)

theorem zero_normThree_add_le {R T : ℝ} (hR : 0 < R) (hT : 0 ≤ T) {U₁ U₂ : ℝ × ℝ → ℝ}
    (hU₁ : ContinuousOn U₁ (univ ×ˢ Icc (0 : ℝ) T)) (hsupp₁ : InLightConeOn R T U₁)
    (hU₂ : ContinuousOn U₂ (univ ×ˢ Icc (0 : ℝ) T)) (hsupp₂ : InLightConeOn R T U₂) :
    normThree R T (fun r ↦ U₁ r + U₂ r) ≤ normThree R T U₁ + normThree R T U₂ := by
  have hb₁ := bddAbove_normThree hR hT hU₁ hsupp₁
  have hb₂ := bddAbove_normThree hR hT hU₂ hsupp₂
  refine normThree_le_of_forall hT fun x t ht ↦ ?_
  have hpos : 0 ≤ (t + |x| + R)⁻¹ := inv_nonneg.mpr (by linarith [ht.1, abs_nonneg x])
  rw [normThree_def, normThree_def]
  calc (t + |x| + R)⁻¹ * |U₁ (x, t) + U₂ (x, t)|
      ≤ (t + |x| + R)⁻¹ * (|U₁ (x, t)| + |U₂ (x, t)|) :=
        mul_le_mul_of_nonneg_left (abs_add_le _ _) hpos
    _ = (t + |x| + R)⁻¹ * |U₁ (x, t)| + (t + |x| + R)⁻¹ * |U₂ (x, t)| := by ring
    _ ≤ sSup _ + sSup _ :=
        add_le_add (le_csSup hb₁ ⟨x, t, ht, rfl⟩) (le_csSup hb₂ ⟨x, t, ht, rfl⟩)

theorem zero_normFour_add_le {R T : ℝ} (hR : 0 < R) (hT : 0 ≤ T) {W₁ W₂ : ℝ × ℝ → ℝ}
    (hW₁ : ContinuousOn W₁ (univ ×ˢ Icc (0 : ℝ) T)) (hsupp₁ : InLightConeOn R T W₁)
    (hW₂ : ContinuousOn W₂ (univ ×ˢ Icc (0 : ℝ) T)) (hsupp₂ : InLightConeOn R T W₂) :
    normFour R T (fun r ↦ W₁ r + W₂ r) ≤ normFour R T W₁ + normFour R T W₂ := by
  have hb₁ := bddAbove_normFour hR hT hW₁ hsupp₁
  have hb₂ := bddAbove_normFour hR hT hW₂ hsupp₂
  refine normFour_le_of_forall hT fun x t ht ↦ ?_
  have hw := le_of_lt (huygensWeight_pos (x := x) hR ht.1)
  rw [normFour_def, normFour_def]
  calc huygensWeight R x t * |W₁ (x, t) + W₂ (x, t)|
      ≤ huygensWeight R x t * (|W₁ (x, t)| + |W₂ (x, t)|) :=
        mul_le_mul_of_nonneg_left (abs_add_le _ _) hw
    _ = huygensWeight R x t * |W₁ (x, t)| + huygensWeight R x t * |W₂ (x, t)| := by ring
    _ ≤ sSup _ + sSup _ :=
        add_le_add (le_csSup hb₁ ⟨x, t, ht, rfl⟩) (le_csSup hb₂ ⟨x, t, ht, rfl⟩)

theorem zero_normThree_smul_le {R T : ℝ} (hR : 0 < R) (hT : 0 ≤ T) (c : ℝ) {U : ℝ × ℝ → ℝ}
    (hU : ContinuousOn U (univ ×ˢ Icc (0 : ℝ) T)) (hsupp : InLightConeOn R T U) :
    normThree R T (fun r ↦ c * U r) ≤ |c| * normThree R T U := by
  have hbdd := bddAbove_normThree hR hT hU hsupp
  refine normThree_le_of_forall hT fun x t ht ↦ ?_
  rw [abs_mul, normThree_def]
  calc (t + |x| + R)⁻¹ * (|c| * |U (x, t)|) = |c| * ((t + |x| + R)⁻¹ * |U (x, t)|) := by ring
    _ ≤ |c| * sSup _ := mul_le_mul_of_nonneg_left (le_csSup hbdd ⟨x, t, ht, rfl⟩) (abs_nonneg c)

theorem zero_normFour_smul_le {R T : ℝ} (hR : 0 < R) (hT : 0 ≤ T) (c : ℝ) {W : ℝ × ℝ → ℝ}
    (hW : ContinuousOn W (univ ×ˢ Icc (0 : ℝ) T)) (hsupp : InLightConeOn R T W) :
    normFour R T (fun r ↦ c * W r) ≤ |c| * normFour R T W := by
  have hbdd := bddAbove_normFour hR hT hW hsupp
  refine normFour_le_of_forall hT fun x t ht ↦ ?_
  rw [abs_mul, normFour_def]
  calc huygensWeight R x t * (|c| * |W (x, t)|)
      = |c| * (huygensWeight R x t * |W (x, t)|) := by ring
    _ ≤ |c| * sSup _ := mul_le_mul_of_nonneg_left (le_csSup hbdd ⟨x, t, ht, rfl⟩) (abs_nonneg c)

theorem zero_normThree_duhamelDx_le {R T : ℝ} (hR : 0 < R) (hT : 0 ≤ T) {v : ℝ × ℝ → ℝ}
    (hv : Continuous v) (hv_supp : InLightConeOn R T v) :
    normThree R T (fun r ↦ duhamelDx v r.1 r.2) ≤
      normThree R T (fun r ↦ duhamelDt (fun z ↦ |v z|) r.1 r.2) := by
  refine zero_normThree_mono_abs hR hT (continuous_duhamelDt hv.abs).continuousOn
    (duhamelDt_inLightConeOn (abs_inLightConeOn hv_supp)) fun x t ht ↦ ?_
  rw [abs_of_nonneg (duhamelDt_nonneg ht.1 fun _ _ _ ↦ abs_nonneg _)]
  exact abs_duhamelDx_le hv ht.1

private lemma zero_inLightConeOn_add {R T : ℝ} {f₁ f₂ : ℝ × ℝ → ℝ}
    (h₁ : InLightConeOn R T f₁) (h₂ : InLightConeOn R T f₂) :
    InLightConeOn R T (fun r ↦ f₁ r + f₂ r) := by
  rw [inLightConeOn_iff] at h₁ h₂ ⊢
  intro x t ht hgt; rw [h₁ x t ht hgt, h₂ x t ht hgt, add_zero]

theorem zero_normThree_duhamelOp_le_add {R T : ℝ} (hR : 0 < R) (hT : 0 ≤ T)
    {v g₁ g₂ : ℝ × ℝ → ℝ} (hv : Continuous v) (hg₁ : Continuous g₁) (hg₂ : Continuous g₂)
    (hs₁ : InLightConeOn R T g₁) (hs₂ : InLightConeOn R T g₂)
    (hle : ∀ x t, t ∈ Icc (0 : ℝ) T → |v (x, t)| ≤ g₁ (x, t) + g₂ (x, t)) :
    normThree R T (fun r ↦ duhamelOp v r.1 r.2) ≤
      normThree R T (fun r ↦ duhamelOp g₁ r.1 r.2) +
        normThree R T (fun r ↦ duhamelOp g₂ r.1 r.2) := by
  have hc₁ : ContinuousOn (fun r ↦ duhamelOp g₁ r.1 r.2) (univ ×ˢ Icc (0 : ℝ) T) :=
    (continuous_duhamelOp hg₁).continuousOn
  have hc₂ : ContinuousOn (fun r ↦ duhamelOp g₂ r.1 r.2) (univ ×ˢ Icc (0 : ℝ) T) :=
    (continuous_duhamelOp hg₂).continuousOn
  have hl₁ := duhamelOp_inLightConeOn hs₁
  have hl₂ := duhamelOp_inLightConeOn hs₂
  refine le_trans (zero_normThree_mono_abs hR hT (hc₁.add hc₂)
    (zero_inLightConeOn_add hl₁ hl₂) fun x t ht ↦ ?_) (zero_normThree_add_le hR hT hc₁ hl₁ hc₂ hl₂)
  have hm := duhamelOp_mono hv.abs (show Continuous (fun p ↦ g₁ p + g₂ p) from hg₁.add hg₂)
    (x := x) ht.1 fun y s hs _ ↦ hle y s ⟨hs.1, le_trans hs.2 ht.2⟩
  rw [duhamelOp_add hg₁ hg₂] at hm
  exact le_trans (abs_duhamelOp_le hv ht.1) (le_trans hm (le_abs_self _))

theorem zero_normFour_duhamelDt_le_add {R T : ℝ} (hR : 0 < R) (hT : 0 ≤ T)
    {v g₁ g₂ : ℝ × ℝ → ℝ} (hv : Continuous v) (hg₁ : Continuous g₁) (hg₂ : Continuous g₂)
    (hs₁ : InLightConeOn R T g₁) (hs₂ : InLightConeOn R T g₂)
    (hle : ∀ x t, t ∈ Icc (0 : ℝ) T → |v (x, t)| ≤ g₁ (x, t) + g₂ (x, t)) :
    normFour R T (fun r ↦ duhamelDt v r.1 r.2) ≤
      normFour R T (fun r ↦ duhamelDt g₁ r.1 r.2) +
        normFour R T (fun r ↦ duhamelDt g₂ r.1 r.2) := by
  have hc₁ : ContinuousOn (fun r ↦ duhamelDt g₁ r.1 r.2) (univ ×ˢ Icc (0 : ℝ) T) :=
    (continuous_duhamelDt hg₁).continuousOn
  have hc₂ : ContinuousOn (fun r ↦ duhamelDt g₂ r.1 r.2) (univ ×ˢ Icc (0 : ℝ) T) :=
    (continuous_duhamelDt hg₂).continuousOn
  have hl₁ := duhamelDt_inLightConeOn hs₁
  have hl₂ := duhamelDt_inLightConeOn hs₂
  refine le_trans (zero_normFour_mono_abs hR hT (hc₁.add hc₂)
    (zero_inLightConeOn_add hl₁ hl₂) fun x t ht ↦ ?_) (zero_normFour_add_le hR hT hc₁ hl₁ hc₂ hl₂)
  have hm := duhamelDt_mono hv.abs (show Continuous (fun p ↦ g₁ p + g₂ p) from hg₁.add hg₂)
    (x := x) ht.1 fun y s hs ↦ hle y s ⟨hs.1, le_trans hs.2 ht.2⟩
  rw [duhamelDt_add hg₁ hg₂] at hm
  exact le_trans (abs_duhamelDt_le hv ht.1) (le_trans hm (le_abs_self _))

theorem zero_normThree_duhamelDx_le_add {R T : ℝ} (hR : 0 < R) (hT : 0 ≤ T)
    {v g₁ g₂ : ℝ × ℝ → ℝ} (hv : Continuous v) (hg₁ : Continuous g₁) (hg₂ : Continuous g₂)
    (hs₁ : InLightConeOn R T g₁) (hs₂ : InLightConeOn R T g₂)
    (hle : ∀ x t, t ∈ Icc (0 : ℝ) T → |v (x, t)| ≤ g₁ (x, t) + g₂ (x, t)) :
    normThree R T (fun r ↦ duhamelDx v r.1 r.2) ≤
      normThree R T (fun r ↦ duhamelDt g₁ r.1 r.2) +
        normThree R T (fun r ↦ duhamelDt g₂ r.1 r.2) := by
  have hc₁ : ContinuousOn (fun r ↦ duhamelDt g₁ r.1 r.2) (univ ×ˢ Icc (0 : ℝ) T) :=
    (continuous_duhamelDt hg₁).continuousOn
  have hc₂ : ContinuousOn (fun r ↦ duhamelDt g₂ r.1 r.2) (univ ×ˢ Icc (0 : ℝ) T) :=
    (continuous_duhamelDt hg₂).continuousOn
  have hl₁ := duhamelDt_inLightConeOn hs₁
  have hl₂ := duhamelDt_inLightConeOn hs₂
  refine le_trans (zero_normThree_mono_abs hR hT (hc₁.add hc₂)
    (zero_inLightConeOn_add hl₁ hl₂) fun x t ht ↦ ?_) (zero_normThree_add_le hR hT hc₁ hl₁ hc₂ hl₂)
  have hm := duhamelDt_mono hv.abs (show Continuous (fun p ↦ g₁ p + g₂ p) from hg₁.add hg₂)
    (x := x) ht.1 fun y s hs ↦ hle y s ⟨hs.1, le_trans hs.2 ht.2⟩
  rw [duhamelDt_add hg₁ hg₂] at hm
  exact le_trans (abs_duhamelDx_le hv ht.1) (le_trans hm (le_abs_self _))

theorem zero_abs_le_of_normThree {R T : ℝ} (hR : 1 ≤ R) (hT : 0 ≤ T) {U : ℝ × ℝ → ℝ}
    (hU : ContinuousOn U (univ ×ˢ Icc (0 : ℝ) T)) (hsupp : InLightConeOn R T U)
    {x t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    |U (x, t)| ≤ (2 * (T + R)) * normThree R T U := by
  by_cases hgt : t + R < |x|
  · rw [inLightConeOn_iff.mp hsupp x t ht hgt, abs_zero]
    exact mul_nonneg (by linarith) (normThree_nonneg R T U)
  · push Not at hgt
    calc |U (x, t)| ≤ normThree R T U * (t + |x| + R) :=
          abs_le_normThree (x := x) (by linarith) hU hsupp ht
      _ ≤ normThree R T U * (2 * (T + R)) :=
          mul_le_mul_of_nonneg_left (by linarith [ht.2]) (normThree_nonneg R T U)
      _ = (2 * (T + R)) * normThree R T U := by ring

theorem zero_abs_le_of_normFour {R T : ℝ} (hR : 1 ≤ R) (hT : 0 ≤ T) {W : ℝ × ℝ → ℝ}
    (hW : ContinuousOn W (univ ×ˢ Icc (0 : ℝ) T)) (hsupp : InLightConeOn R T W)
    {x t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    |W (x, t)| ≤ (2 * (T + R)) * normFour R T W := by
  by_cases hgt : t + R < |x|
  · rw [inLightConeOn_iff.mp hsupp x t ht hgt, abs_zero]
    exact mul_nonneg (by linarith) (normFour_nonneg R T W)
  · push Not at hgt
    have hfac : (if R ≤ t - |x| then 1 else t + |x| + R) ≤ 2 * (T + R) := by
      split_ifs <;> linarith [ht.2]
    calc |W (x, t)| ≤ normFour R T W * (if R ≤ t - |x| then 1 else t + |x| + R) :=
          abs_le_normFour (x := x) (by linarith) hW hsupp ht
      _ ≤ normFour R T W * (2 * (T + R)) :=
          mul_le_mul_of_nonneg_left hfac (normFour_nonneg R T W)
      _ = (2 * (T + R)) * normFour R T W := by ring

theorem zero_rpow_add_le {a b r : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hr : 0 ≤ r) :
    (a + b) ^ r ≤ (2 : ℝ) ^ r * (a ^ r + b ^ r) := by
  have hrpow : (a + b) ^ r ≤ (2 : ℝ) ^ r * (max a b) ^ r := by
    rw [← Real.mul_rpow zero_le_two (le_trans ha (le_max_left a b))]
    exact Real.rpow_le_rpow (by linarith) (by linarith [le_max_left a b, le_max_right a b]) hr
  have hsum : (max a b) ^ r ≤ a ^ r + b ^ r := by
    rcases le_total a b with hab | hba
    · rw [max_eq_right hab]; linarith [Real.rpow_nonneg ha r]
    · rw [max_eq_left hba]; linarith [Real.rpow_nonneg hb r]
  exact le_trans hrpow (mul_le_mul_of_nonneg_left hsum (Real.rpow_nonneg zero_le_two r))

theorem zero_abs_add_rpow_le {x y r : ℝ} (hr : 0 ≤ r) :
    |x + y| ^ r ≤ (2 : ℝ) ^ r * (|x| ^ r + |y| ^ r) :=
  le_trans (Real.rpow_le_rpow (abs_nonneg _) (abs_add_le x y) hr)
    (zero_rpow_add_le (abs_nonneg x) (abs_nonneg y) hr)

theorem zero_normFour_duhamelDt_ext1_le {b R T : ℝ} (hR : 1 ≤ R) (hT : 0 < T) (hb : 0 ≤ b)
    {U0 W : ℝ × ℝ → ℝ} (hU0 : ContinuousOn U0 (univ ×ˢ Icc (0 : ℝ) T))
    (hsupp0 : InExteriorConeOn R T U0) (hW : ContinuousOn W (univ ×ˢ Icc (0 : ℝ) T))
    (hsuppW : InLightConeOn R T W) :
    normFour R T (fun r ↦ duhamelDt (fun z ↦ |U0 z| * |W z| ^ b) r.1 r.2) ≤
      (R * (2 : ℝ) ^ b) * normSupOn T U0 * (normFour R T W) ^ b * (T + R) ^ b := by
  simpa only [add_zero, Real.rpow_one, Real.rpow_zero, mul_one] using
    normFour_duhamelDt_exterior_mul2_four_le (a := 1) (b₁ := b) (b₂ := 0)
      hR hT zero_lt_one hb le_rfl hU0 hsupp0 hW hsuppW hW hsuppW

theorem zero_normFour_duhamelDt_ext1_three_le {b R T : ℝ} (hR : 1 ≤ R) (hT : 0 < T) (hb : 0 ≤ b)
    {U0 U : ℝ × ℝ → ℝ} (hU0 : ContinuousOn U0 (univ ×ˢ Icc (0 : ℝ) T))
    (hsupp0 : InExteriorConeOn R T U0) (hU : ContinuousOn U (univ ×ˢ Icc (0 : ℝ) T))
    (hsuppU : InLightConeOn R T U) :
    normFour R T (fun r ↦ duhamelDt (fun z ↦ |U0 z| * |U z| ^ b) r.1 r.2) ≤
      (R * (2 : ℝ) ^ b) * normSupOn T U0 * (normThree R T U) ^ b * (T + R) ^ b := by
  simpa only [add_zero, Real.rpow_one, Real.rpow_zero, mul_one] using
    normFour_duhamelDt_exterior_mul2_three_le (a := 1) (b₁ := b) (b₂ := 0)
      hR hT zero_lt_one hb le_rfl hU0 hsupp0 hU hsuppU hU hsuppU

private lemma zero_normFour_duhamelDt_le_of_pointwise {R T M : ℝ} (hR : 1 ≤ R) (hT : 0 ≤ T)
    (hM : 0 ≤ M) {v : ℝ × ℝ → ℝ} (hv : Continuous v)
    (hpt : ∀ x t, t ∈ Icc (0 : ℝ) T → |v (x, t)| ≤ M) :
    normFour R T (fun r ↦ duhamelDt v r.1 r.2) ≤ T * M := by
  refine normFour_le_of_forall hT fun x t ht ↦ ?_
  have hw := huygensWeight_le_one (x := x) hR ht.1
  have hmono : duhamelDt (fun z ↦ |v z|) x t ≤ duhamelDt (fun _ ↦ M) x t :=
    duhamelDt_mono hv.abs continuous_const ht.1 fun y s hs ↦ hpt y s ⟨hs.1, le_trans hs.2 ht.2⟩
  have hconst : duhamelDt (fun _ ↦ M) x t = t * M := by
    rw [duhamelDt_apply]; simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero]; ring
  have habs : |duhamelDt v x t| ≤ T * M := by
    calc |duhamelDt v x t| ≤ duhamelDt (fun z ↦ |v z|) x t := abs_duhamelDt_le hv ht.1
      _ ≤ t * M := by rwa [← hconst]
      _ ≤ T * M := mul_le_mul_of_nonneg_right ht.2 hM
  calc huygensWeight R x t * |duhamelDt v x t|
      ≤ 1 * (T * M) := mul_le_mul hw habs (abs_nonneg _) zero_le_one
    _ = T * M := one_mul _

private lemma zero_signedPow_diff_mul_le {p B₁ B₂ S d a₁ a₀ b : ℝ} (hp : 1 < p) (hB₁ : 0 ≤ B₁)
    (hB₂ : 0 ≤ B₂) (hS : 0 ≤ S) (hd : 0 ≤ d) (ha₁ : |a₁| ≤ B₁) (ha₀ : |a₀| ≤ B₁) (hb : |b| ≤ B₂)
    (hdiff : |a₁ - a₀| ≤ S * d) :
    |signedPow p a₁ - signedPow p a₀| * |b| ≤
      (if p < 2 then 2 * B₂ * S ^ (p - 1)
        else (p - 1) * (2 : ℝ) ^ (p - 1) * B₁ ^ (p - 2) * B₂ * S) * d ^ min (p - 1) 1 := by
  by_cases hlt : p < 2
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hlt h), min_eq_left (by linarith)]
    have hs := rem_regularity_lt_two hp hlt a₁ a₀
    have hrp : |a₁ - a₀| ^ (p - 1) ≤ S ^ (p - 1) * d ^ (p - 1) := by
      rw [← Real.mul_rpow hS hd]; exact Real.rpow_le_rpow (abs_nonneg _) hdiff (by linarith)
    calc |signedPow p a₁ - signedPow p a₀| * |b|
        ≤ (2 * |a₁ - a₀| ^ (p - 1)) * B₂ := mul_le_mul hs hb (abs_nonneg _) (by positivity)
      _ ≤ (2 * (S ^ (p - 1) * d ^ (p - 1))) * B₂ := by gcongr
      _ = (2 * B₂ * S ^ (p - 1)) * d ^ (p - 1) := by ring
  · push Not at hlt
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt.mpr hlt)), min_eq_right (by linarith),
      Real.rpow_one]
    have hs := rem_regularity_ge_two hlt a₁ a₀
    have hp1 : |a₁| ^ (p - 2) ≤ B₁ ^ (p - 2) := Real.rpow_le_rpow (abs_nonneg _) ha₁ (by linarith)
    have hp0 : |a₀| ^ (p - 2) ≤ B₁ ^ (p - 2) := Real.rpow_le_rpow (abs_nonneg _) ha₀ (by linarith)
    have h2 : (2 : ℝ) ^ (p - 2) * (2 : ℝ) = (2 : ℝ) ^ (p - 1) := by
      have : p - 1 = (p - 2) + 1 := by ring
      rw [this, Real.rpow_add zero_lt_two, Real.rpow_one]
    have hfac : |signedPow p a₁ - signedPow p a₀| ≤
        (p - 1) * (2 : ℝ) ^ (p - 1) * B₁ ^ (p - 2) * S * d := by
      calc |signedPow p a₁ - signedPow p a₀|
          ≤ (p - 1) * (2 : ℝ) ^ (p - 2) * (|a₁| ^ (p - 2) + |a₀| ^ (p - 2)) * |a₁ - a₀| := hs
        _ ≤ (p - 1) * (2 : ℝ) ^ (p - 2) * (B₁ ^ (p - 2) + B₁ ^ (p - 2)) * (S * d) := by gcongr
        _ = (p - 1) * ((2 : ℝ) ^ (p - 2) * 2) * B₁ ^ (p - 2) * S * d := by ring
        _ = (p - 1) * (2 : ℝ) ^ (p - 1) * B₁ ^ (p - 2) * S * d := by rw [h2]
    calc |signedPow p a₁ - signedPow p a₀| * |b|
        ≤ ((p - 1) * (2 : ℝ) ^ (p - 1) * B₁ ^ (p - 2) * S * d) * B₂ :=
          mul_le_mul hfac hb (abs_nonneg _) (by positivity)
      _ = ((p - 1) * (2 : ℝ) ^ (p - 1) * B₁ ^ (p - 2) * B₂ * S) * d := by ring

private lemma zero_duhamelDt_signedPow_diff_gen {p R T ε M₁ M₂ D : ℝ} (hp : 1 < p)
    (hR : 1 ≤ R) (hT : 0 < T) (hε : 0 < ε) (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂) (hD : 0 ≤ D)
    (nrm : (ℝ × ℝ → ℝ) → ℝ) (hnrm_nn : ∀ f, 0 ≤ nrm f)
    (hnrm_le : ∀ {f : ℝ × ℝ → ℝ}, ContinuousOn f (univ ×ˢ Icc (0 : ℝ) T) → InLightConeOn R T f →
      ∀ {x t}, t ∈ Icc (0 : ℝ) T → |f (x, t)| ≤ (2 * (T + R)) * nrm f) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {V₁ V₀ Vx₁ v0 v0x : ℝ × ℝ → ℝ},
      Continuous V₁ → InLightConeOn R T V₁ → Continuous V₀ → InLightConeOn R T V₀ →
      Continuous Vx₁ → InLightConeOn R T Vx₁ →
      Continuous v0 → InExteriorConeOn R T v0 → Continuous v0x → InExteriorConeOn R T v0x →
      nrm V₁ ≤ M₁ → nrm V₀ ≤ M₁ → nrm Vx₁ ≤ M₂ → normSupOn T v0 ≤ D → normSupOn T v0x ≤ D →
      normFour R T (fun r ↦ duhamelDt (fun z ↦
        |signedPow p (V₁ z + ε * v0 z) - signedPow p (V₀ z + ε * v0 z)| *
          |Vx₁ z + ε * v0x z|) r.1 r.2) ≤
        K * (nrm (fun r ↦ V₁ r - V₀ r)) ^ min (p - 1) 1 := by
  let B₁ : ℝ := 2 * (T + R) * M₁ + ε * D
  let B₂ : ℝ := 2 * (T + R) * M₂ + ε * D
  let Cpt : ℝ := if p < 2 then 2 * B₂ * (2 * (T + R)) ^ (p - 1)
    else (p - 1) * (2 : ℝ) ^ (p - 1) * B₁ ^ (p - 2) * B₂ * (2 * (T + R))
  have hCpt : 0 ≤ Cpt := by dsimp only [Cpt]; split_ifs <;> positivity
  refine ⟨T * Cpt, mul_nonneg (le_of_lt hT) hCpt, fun {V₁ V₀ Vx₁ v0 v0x} hV₁ hsV₁ hV₀ hsV₀
      hVx hsWx hv0 hsv0 hv0x hsv0x hV₁_bd hV₀_bd hVx_bd hv0_bd hv0x_bd ↦ ?_⟩
  have hdiff_s : InLightConeOn R T fun r ↦ V₁ r - V₀ r := by
    rw [inLightConeOn_iff]; intro x t ht hgt
    rw [inLightConeOn_iff.mp hsV₁ x t ht hgt, inLightConeOn_iff.mp hsV₀ x t ht hgt, sub_zero]
  have hv_c : Continuous fun z ↦
      |signedPow p (V₁ z + ε * v0 z) - signedPow p (V₀ z + ε * v0 z)| * |Vx₁ z + ε * v0x z| :=
    (((continuous_signedPow hp).comp (hV₁.add (continuous_const.mul hv0))).sub
      ((continuous_signedPow hp).comp (hV₀.add (continuous_const.mul hv0)))).abs.mul
      (hVx.add (continuous_const.mul hv0x)).abs
  have hbd := zero_normFour_duhamelDt_le_of_pointwise hR (le_of_lt hT)
    (mul_nonneg hCpt (Real.rpow_nonneg (hnrm_nn _) _)) hv_c fun x t ht ↦ by
    have hv0_at : |v0 (x, t)| ≤ D := le_trans (abs_le_normSupOn (by linarith) hv0.continuousOn
      (inExteriorConeOn_to_inLightConeOn hsv0) ht) hv0_bd
    have hv0x_at : |v0x (x, t)| ≤ D := le_trans (abs_le_normSupOn (by linarith) hv0x.continuousOn
      (inExteriorConeOn_to_inLightConeOn hsv0x) ht) hv0x_bd
    have ha₁ : |V₁ (x, t) + ε * v0 (x, t)| ≤ B₁ := le_trans (abs_add_le _ _) (by
      rw [abs_mul, abs_of_pos hε]
      exact add_le_add (le_trans (hnrm_le hV₁.continuousOn hsV₁ ht)
        (mul_le_mul_of_nonneg_left hV₁_bd (by linarith)))
        (mul_le_mul_of_nonneg_left hv0_at (le_of_lt hε)))
    have ha₀ : |V₀ (x, t) + ε * v0 (x, t)| ≤ B₁ := le_trans (abs_add_le _ _) (by
      rw [abs_mul, abs_of_pos hε]
      exact add_le_add (le_trans (hnrm_le hV₀.continuousOn hsV₀ ht)
        (mul_le_mul_of_nonneg_left hV₀_bd (by linarith)))
        (mul_le_mul_of_nonneg_left hv0_at (le_of_lt hε)))
    have hb : |Vx₁ (x, t) + ε * v0x (x, t)| ≤ B₂ := le_trans (abs_add_le _ _) (by
      rw [abs_mul, abs_of_pos hε]
      exact add_le_add (le_trans (hnrm_le hVx.continuousOn hsWx ht)
        (mul_le_mul_of_nonneg_left hVx_bd (by linarith)))
        (mul_le_mul_of_nonneg_left hv0x_at (le_of_lt hε)))
    have hdiff : |(V₁ (x, t) + ε * v0 (x, t)) - (V₀ (x, t) + ε * v0 (x, t))| ≤
        (2 * (T + R)) * nrm (fun r ↦ V₁ r - V₀ r) := by
      rw [show (V₁ (x, t) + ε * v0 (x, t)) - (V₀ (x, t) + ε * v0 (x, t)) =
        V₁ (x, t) - V₀ (x, t) by ring]
      exact hnrm_le (hV₁.sub hV₀).continuousOn hdiff_s ht
    have hpt := zero_signedPow_diff_mul_le hp (by positivity) (by positivity) (by linarith)
      (hnrm_nn _) ha₁ ha₀ hb hdiff
    rwa [abs_of_nonneg (by positivity)]
  calc normFour R T _ ≤ T * (Cpt * (nrm (fun r ↦ V₁ r - V₀ r)) ^ min (p - 1) 1) := hbd
    _ = (T * Cpt) * (nrm (fun r ↦ V₁ r - V₀ r)) ^ min (p - 1) 1 := by ring

theorem zero_duhamelDt_signedPow_diff_four_bound {p R T ε M_W M_Wx D : ℝ} (hp : 1 < p)
    (hR : 1 ≤ R) (hT : 0 < T) (hε : 0 < ε) (hMW : 0 ≤ M_W) (hMWx : 0 ≤ M_Wx) (hD : 0 ≤ D) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {W₁ W₀ Wx₁ w0 w0x : ℝ × ℝ → ℝ},
      Continuous W₁ → InLightConeOn R T W₁ → Continuous W₀ → InLightConeOn R T W₀ →
      Continuous Wx₁ → InLightConeOn R T Wx₁ →
      Continuous w0 → InExteriorConeOn R T w0 → Continuous w0x → InExteriorConeOn R T w0x →
      normFour R T W₁ ≤ M_W → normFour R T W₀ ≤ M_W → normFour R T Wx₁ ≤ M_Wx →
      normSupOn T w0 ≤ D → normSupOn T w0x ≤ D →
      normFour R T (fun r ↦ duhamelDt (fun z ↦
        |signedPow p (W₁ z + ε * w0 z) - signedPow p (W₀ z + ε * w0 z)| *
          |Wx₁ z + ε * w0x z|) r.1 r.2) ≤
        K * (normFour R T (fun r ↦ W₁ r - W₀ r)) ^ min (p - 1) 1 :=
  zero_duhamelDt_signedPow_diff_gen hp hR hT hε hMW hMWx hD (normFour R T)
    (normFour_nonneg R T)
    (fun {_} hf hs {_ _} ht ↦ zero_abs_le_of_normFour hR (le_of_lt hT) hf hs ht)

theorem zero_duhamelDt_signedPow_diff_three_bound {q R T ε M_U M_Ux D : ℝ} (hq : 1 < q)
    (hR : 1 ≤ R) (hT : 0 < T) (hε : 0 < ε) (hMU : 0 ≤ M_U) (hMUx : 0 ≤ M_Ux) (hD : 0 ≤ D) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {U₁ U₀ Ux₁ u0 u0x : ℝ × ℝ → ℝ},
      Continuous U₁ → InLightConeOn R T U₁ → Continuous U₀ → InLightConeOn R T U₀ →
      Continuous Ux₁ → InLightConeOn R T Ux₁ →
      Continuous u0 → InExteriorConeOn R T u0 → Continuous u0x → InExteriorConeOn R T u0x →
      normThree R T U₁ ≤ M_U → normThree R T U₀ ≤ M_U → normThree R T Ux₁ ≤ M_Ux →
      normSupOn T u0 ≤ D → normSupOn T u0x ≤ D →
      normFour R T (fun r ↦ duhamelDt (fun z ↦
        |signedPow q (U₁ z + ε * u0 z) - signedPow q (U₀ z + ε * u0 z)| *
          |Ux₁ z + ε * u0x z|) r.1 r.2) ≤
        K * (normThree R T (fun r ↦ U₁ r - U₀ r)) ^ min (q - 1) 1 :=
  zero_duhamelDt_signedPow_diff_gen hq hR hT hε hMU hMUx hD (normThree R T)
    (normThree_nonneg R T)
    (fun {_} hf hs {_ _} ht ↦ zero_abs_le_of_normThree hR (le_of_lt hT) hf hs ht)

end

end Papers.arxiv_2205_07198
