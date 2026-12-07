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
public import Papers.arxiv_2205_07198.AprioriNonZero

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Picard Iteration and Weighted Norm Helpers for Non-Zero Initial Velocity Mass

Defines the initial-data bound `nonZeroDataBound`, global Picard iteration sequences
`(uSeq, wSeq, uxSeq, wxSeq)` on `ℝ × ℝ`, weighted norm algebra and `duhamelDx` estimates,
difference bounds for `signedPow`, and geometric-series uniform convergence tools for
Section 3 of `arXiv:2205.07198v4`, under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2205_07198.supOnR`, `nonZeroDataBound`: uniform `C^2 × C^1` initial-data bound
  and `normOne` / `normTwo` estimates on the free wave and its derivatives.
- `Papers.arxiv_2205_07198.uSeq`, `wSeq`, `uxSeq`, `wxSeq`: global Picard iterates with
  continuity, global spatial derivatives, and `InLightConeOn R T` support.
- `Papers.arxiv_2205_07198.normOne_duhamelDx_le_duhamelDt`, `duhamelDx_normOne_le_normTwoPow`,
  `duhamelDx_normOne_le_normOne`: `normOne` bounds for the conjugate Duhamel operator.
- `Papers.arxiv_2205_07198.exists_signedPow_diff_normTwoPow_bound`,
  `Papers.arxiv_2205_07198.exists_signedPow_diff_normOne_bound`: geometric bounds for
  `signedPow` differences.
- `Papers.arxiv_2205_07198.summable_of_le_mul_add_geom`, `geomTsumLim`: contraction recurrence
  and uniform telescoping limit construction.

## Source correspondence

- Section 3 (`Proof of Theorem \ref{thm:lower-bound_non-zero}`, lines 671–958) in
  `MST_arXiv3.tex` (`arXiv:2205.07198v4`).

## Formalization Notes

None.
-/

namespace Papers.arxiv_2205_07198

open MeasureTheory Set

public section

/-! ### Initial-Data Bound and Free-Wave Norm Estimates -/

/-- Supremum of `|h x|` over `[-R, R]`. -/
noncomputable def supOnR (R : ℝ) (h : ℝ → ℝ) : ℝ :=
  sSup ((fun x ↦ |h x|) '' Icc (-R) R)

theorem supOnR_def (R : ℝ) (h : ℝ → ℝ) :
    supOnR R h = sSup ((fun x ↦ |h x|) '' Icc (-R) R) := by unfold supOnR; rfl

@[simp]
theorem supOnR_apply (R : ℝ) (h : ℝ → ℝ) :
    supOnR R h = sSup ((fun x ↦ |h x|) '' Icc (-R) R) := by unfold supOnR; rfl

/-- Uniform initial-data constant `M ≥ 1` controlling `f, f', f'', g, g'` and `∫_{-R}^R |g|`. -/
noncomputable def nonZeroDataBound (R : ℝ) (f g : ℝ → ℝ) : ℝ :=
  1 + 3 * R * (supOnR R f + supOnR R (deriv f) + supOnR R (deriv (deriv f)) +
    supOnR R g + supOnR R (deriv g) + ∫ x in (-R)..R, |g x|)

theorem nonZeroDataBound_def (R : ℝ) (f g : ℝ → ℝ) :
    nonZeroDataBound R f g =
      1 + 3 * R * (supOnR R f + supOnR R (deriv f) + supOnR R (deriv (deriv f)) +
        supOnR R g + supOnR R (deriv g) + ∫ x in (-R)..R, |g x|) := by
  unfold nonZeroDataBound; rfl

private lemma supOnR_nonneg (R : ℝ) (h : ℝ → ℝ) : 0 ≤ supOnR R h := by
  rw [supOnR_apply]; exact Real.sSup_nonneg (by rintro r ⟨x, _, rfl⟩; exact abs_nonneg _)

private lemma dataBound_terms_nonneg (R : ℝ) (hR : 0 ≤ R) (f g : ℝ → ℝ) :
    0 ≤ supOnR R f ∧ 0 ≤ supOnR R (deriv f) ∧ 0 ≤ supOnR R (deriv (deriv f)) ∧
      0 ≤ supOnR R g ∧ 0 ≤ supOnR R (deriv g) ∧ 0 ≤ ∫ x in (-R)..R, |g x| :=
  ⟨supOnR_nonneg R f, supOnR_nonneg R (deriv f), supOnR_nonneg R (deriv (deriv f)),
    supOnR_nonneg R g, supOnR_nonneg R (deriv g),
    intervalIntegral.integral_nonneg (by linarith) fun _ _ ↦ abs_nonneg _⟩

theorem one_le_nonZeroDataBound {R : ℝ} (hR : 0 ≤ R) (f g : ℝ → ℝ) :
    1 ≤ nonZeroDataBound R f g := by
  rw [nonZeroDataBound_def]
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := dataBound_terms_nonneg R hR f g; nlinarith

private lemma abs_le_supOnR_of_support {R : ℝ} {h : ℝ → ℝ}
    (hh : Continuous h) (hvan : ∀ x, R < |x| → h x = 0) (x : ℝ) : |h x| ≤ supOnR R h := by
  by_cases hx : R < |x|
  · rw [hvan x hx, abs_zero]; exact supOnR_nonneg R h
  · push Not at hx; rw [supOnR_apply]
    exact le_csSup (isCompact_Icc.bddAbove_image hh.abs.continuousOn) ⟨x, abs_le.mp hx, rfl⟩

private lemma deriv_vanish_of_support {R : ℝ} {h : ℝ → ℝ}
    (hvan : ∀ x, R < |x| → h x = 0) : ∀ x, R < |x| → deriv h x = 0 := fun x hx ↦ by
  have hev : h =ᶠ[nhds x] 0 := Filter.eventuallyEq_of_mem
    ((isOpen_lt continuous_const continuous_abs).mem_nhds hx) (fun z hz ↦ hvan z hz)
  simp [hev.deriv_eq]

private lemma abs_integral_freeWave_le {R : ℝ} (hR : 0 ≤ R) {g : ℝ → ℝ}
    (hg : Continuous g) (hg_supp : ∀ x, R < |x| → g x = 0) {x t : ℝ} (ht : 0 ≤ t) :
    |∫ y in (x - t)..(x + t), g y| ≤ ∫ y in (-R)..R, |g y| := by
  have hab : x - t ≤ x + t := by linarith
  have h1 := intervalIntegral.abs_integral_le_integral_abs (f := g) (μ := volume) hab
  have h_eq : (fun y ↦ |g y|) = (Icc (-R) R).indicator (fun y ↦ |g y|) := by
    ext y; by_cases hy : y ∈ Icc (-R) R
    · simp [hy]
    · simp only [hy, not_false_eq_true, indicator_of_notMem]
      rcases not_and_or.mp (mt mem_Icc.mpr hy) with hlt | hgt
      · have hlt' := not_le.mp hlt
        simp [hg_supp y (by rw [abs_of_neg (by linarith)]; linarith)]
      · have hgt' := not_le.mp hgt
        simp [hg_supp y (by rw [abs_of_pos (by linarith)]; linarith)]
  have h_int : Integrable (fun y ↦ |g y|) volume := by
    rw [h_eq]; exact (integrable_indicator_iff measurableSet_Icc).mpr hg.abs.integrableOn_Icc
  have h2 : ∫ y in (x - t)..(x + t), |g y| ≤ ∫ y, |g y| := by
    rw [intervalIntegral.integral_of_le hab]
    exact MeasureTheory.setIntegral_le_integral h_int
      (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
  have h3 := intervalIntegral_eq_integral_of_support (g := fun y ↦ |g y|) hR fun y hy ↦ by
    rw [hg_supp y hy, abs_zero]
  linarith

private lemma normTwo_free_comb_le {R T ε : ℝ} {a b : ℝ → ℝ} (hR : 0 ≤ R) (hε : 0 < ε)
    (ha_c : Continuous a) (hb_c : Continuous b)
    (ha_v : ∀ x, R < |x| → a x = 0) (hb_v : ∀ x, R < |x| → b x = 0) :
    normTwo R T (fun r ↦
        ε * ((1 / 2 : ℝ) * (a (r.1 + r.2) - a (r.1 - r.2) + b (r.1 + r.2) + b (r.1 - r.2)))) ≤
      3 * R * (supOnR R a + supOnR R b) * ε := by
  have hnn : 0 ≤ 3 * R * (supOnR R a + supOnR R b) * ε :=
    mul_nonneg (mul_nonneg (by linarith) (add_nonneg (supOnR_nonneg R a) (supOnR_nonneg R b)))
      (le_of_lt hε)
  refine normTwo_le_of_forall hnn fun x t ht ↦ ?_
  by_cases hboth : R < |x + t| ∧ R < |x - t|
  · simp only [ha_v _ hboth.1, ha_v _ hboth.2, hb_v _ hboth.1, hb_v _ hboth.2,
      sub_zero, add_zero, mul_zero, abs_zero]; exact hnn
  · rw [not_and_or, not_lt, not_lt] at hboth
    have hx_le : t - |x| ≤ R := by
      rcases hboth with hp | hm
      · linarith [(abs_le.mp hp).2, neg_abs_le x]
      · linarith [(abs_le.mp hm).1, le_abs_self x]
    have ha1 := abs_le_supOnR_of_support ha_c ha_v (x + t)
    have ha2 := abs_le_supOnR_of_support ha_c ha_v (x - t)
    have hb1 := abs_le_supOnR_of_support hb_c hb_v (x + t)
    have hb2 := abs_le_supOnR_of_support hb_c hb_v (x - t)
    have hbase : |(1 / 2 : ℝ) * (a (x + t) - a (x - t) + b (x + t) + b (x - t))| ≤
        supOnR R a + supOnR R b := by
      rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2)]
      have hsub : |a (x + t) - a (x - t)| ≤ |a (x + t)| + |a (x - t)| := by
        simpa [sub_eq_add_neg, abs_neg] using abs_add_le (a (x + t)) (-a (x - t))
      linarith [abs_add_le (a (x + t) - a (x - t) + b (x + t)) (b (x - t)),
        abs_add_le (a (x + t) - a (x - t)) (b (x + t))]
    have htri : 0 ≤ t - |x| + 2 * R := by
      rcases hboth with hp | hm
      · have h1 : |x| ≤ |x + t| + |(-t)| := by simpa using abs_add_le (x + t) (-t)
        rw [abs_neg, abs_of_nonneg ht.1] at h1; linarith
      · have h1 : |x| ≤ |x - t| + |t| := by simpa using abs_add_le (x - t) t
        rw [abs_of_nonneg ht.1] at h1; linarith
    rw [abs_mul, abs_of_pos hε]
    calc (t - |x| + 2 * R) *
            (ε * |(1 / 2 : ℝ) * (a (x + t) - a (x - t) + b (x + t) + b (x - t))|)
        ≤ (3 * R) * (ε * (supOnR R a + supOnR R b)) :=
          mul_le_mul (by linarith) (mul_le_mul_of_nonneg_left hbase (le_of_lt hε))
            (by positivity) (by linarith)
      _ = 3 * R * (supOnR R a + supOnR R b) * ε := by ring

/-- `normOne` estimate for `ε u⁰` on `ℝ × [0, T]`. -/
theorem freeWave_normOne_le {R T ε : ℝ} {f g : ℝ → ℝ}
    (hR : 1 ≤ R) (hε : 0 < ε) (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 1 g)
    (hsupp : HasInitialSupport f g R) :
    normOne T (fun r ↦ ε * freeWave f g r.1 r.2) ≤ nonZeroDataBound R f g * ε := by
  have hM := mul_nonneg (le_trans zero_le_one (one_le_nonZeroDataBound (R := R) (by linarith) f g))
    (le_of_lt hε)
  refine normOne_le_of_forall hM fun x t ht ↦ ?_
  dsimp only; rw [abs_mul, abs_of_pos hε]
  have hs := hasInitialSupport_iff.mp hsupp
  have hf1 := abs_le_supOnR_of_support hf.continuous hs.1 (x + t)
  have hf2 := abs_le_supOnR_of_support hf.continuous hs.1 (x - t)
  have hg_int := abs_integral_freeWave_le (R := R) (by linarith) hg.continuous hs.2 (x := x) ht.1
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := dataBound_terms_nonneg R (by linarith) f g
  have h12 : |(1 / 2 : ℝ) * (f (x + t) + f (x - t))| ≤ supOnR R f := by
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2)]
    linarith [abs_add_le (f (x + t)) (f (x - t))]
  have h3' : |(1 / 2 : ℝ) * ∫ y in (x - t)..(x + t), g y| ≤ ∫ y in (-R)..R, |g y| := by
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2)]; linarith
  have hbase : |freeWave f g x t| ≤ supOnR R f + ∫ y in (-R)..R, |g y| := by
    rw [freeWave_apply]; exact le_trans (abs_add_le _ _) (add_le_add h12 h3')
  have hle_M : supOnR R f + ∫ y in (-R)..R, |g y| ≤ nonZeroDataBound R f g := by
    rw [nonZeroDataBound_def]; nlinarith
  rw [mul_comm]; exact mul_le_mul_of_nonneg_right (le_trans hbase hle_M) (le_of_lt hε)

/-- `normOne` estimate for `ε u⁰_x` on `ℝ × [0, T]`. -/
theorem freeWaveDx_normOne_le {R T ε : ℝ} {f g : ℝ → ℝ}
    (hR : 1 ≤ R) (hε : 0 < ε) (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 1 g)
    (hsupp : HasInitialSupport f g R) :
    normOne T (fun r ↦ ε * freeWaveDx f g r.1 r.2) ≤ nonZeroDataBound R f g * ε := by
  have hM := mul_nonneg (le_trans zero_le_one (one_le_nonZeroDataBound (R := R) (by linarith) f g))
    (le_of_lt hε)
  refine normOne_le_of_forall hM fun x t _ ↦ ?_
  dsimp only; rw [abs_mul, abs_of_pos hε]
  have hs := hasInitialSupport_iff.mp hsupp
  have hdf_c : Continuous (deriv f) := hf.continuous_deriv (by decide)
  have hdf1 := abs_le_supOnR_of_support hdf_c (deriv_vanish_of_support hs.1) (x + t)
  have hdf2 := abs_le_supOnR_of_support hdf_c (deriv_vanish_of_support hs.1) (x - t)
  have hg1 := abs_le_supOnR_of_support hg.continuous hs.2 (x + t)
  have hg2 := abs_le_supOnR_of_support hg.continuous hs.2 (x - t)
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := dataBound_terms_nonneg R (by linarith) f g
  have hbase : |freeWaveDx f g x t| ≤ supOnR R (deriv f) + supOnR R g := by
    rw [freeWaveDx_apply, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2)]
    have hsub : |deriv f (x + t) + deriv f (x - t) + g (x + t) - g (x - t)| ≤
        |deriv f (x + t) + deriv f (x - t) + g (x + t)| + |g (x - t)| := by
      simpa [sub_eq_add_neg, abs_neg] using
        abs_add_le (deriv f (x + t) + deriv f (x - t) + g (x + t)) (-g (x - t))
    linarith [abs_add_le (deriv f (x + t) + deriv f (x - t)) (g (x + t)),
      abs_add_le (deriv f (x + t)) (deriv f (x - t))]
  have hle_M : supOnR R (deriv f) + supOnR R g ≤ nonZeroDataBound R f g := by
    rw [nonZeroDataBound_def]; nlinarith
  rw [mul_comm]; exact mul_le_mul_of_nonneg_right (le_trans hbase hle_M) (le_of_lt hε)

/-- `normTwo` weighted estimate for `ε u⁰_t` on `ℝ × [0, T]`. -/
theorem freeWaveDt_normTwo_le {R T ε : ℝ} {f g : ℝ → ℝ}
    (hR : 1 ≤ R) (hε : 0 < ε) (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 1 g)
    (hsupp : HasInitialSupport f g R) :
    normTwo R T (fun r ↦ ε * freeWaveDt f g r.1 r.2) ≤ nonZeroDataBound R f g * ε := by
  have hs := hasInitialSupport_iff.mp hsupp
  have hbd := normTwo_free_comb_le (T := T) (by linarith) hε (hf.continuous_deriv (by decide))
    hg.continuous (deriv_vanish_of_support hs.1) hs.2
  simp_rw [← freeWaveDt_apply] at hbd
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := dataBound_terms_nonneg R (by linarith) f g
  exact le_trans hbd (mul_le_mul_of_nonneg_right (by rw [nonZeroDataBound_def]; nlinarith)
    (le_of_lt hε))

/-- `normTwo` weighted estimate for `ε u⁰_{tx}` on `ℝ × [0, T]`. -/
theorem freeWaveDtx_normTwo_le {R T ε : ℝ} {f g : ℝ → ℝ}
    (hR : 1 ≤ R) (hε : 0 < ε) (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 1 g)
    (hsupp : HasInitialSupport f g R) :
    normTwo R T (fun r ↦ ε * freeWaveDtx f g r.1 r.2) ≤ nonZeroDataBound R f g * ε := by
  have hs := hasInitialSupport_iff.mp hsupp
  have hddf_c : Continuous (deriv (deriv f)) :=
    ((contDiff_succ_iff_deriv.mp hf).2.2).continuous_deriv le_rfl
  have hbd := normTwo_free_comb_le (T := T) (by linarith) hε hddf_c (hg.continuous_deriv le_rfl)
    (deriv_vanish_of_support (deriv_vanish_of_support hs.1)) (deriv_vanish_of_support hs.2)
  simp_rw [← freeWaveDtx_apply] at hbd
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := dataBound_terms_nonneg R (by linarith) f g
  exact le_trans hbd (mul_le_mul_of_nonneg_right (by rw [nonZeroDataBound_def]; nlinarith)
    (le_of_lt hε))

/-! ### Global Picard Iteration Sequences -/

private noncomputable def uWSeq (A B p q : ℝ) (f g : ℝ → ℝ) (ε : ℝ) :
    ℕ → (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ) :=
  Nat.rec (fun r ↦ ε * freeWave f g r.1 r.2, fun r ↦ ε * freeWaveDt f g r.1 r.2)
    fun _ prev ↦
      let src : ℝ × ℝ → ℝ := fun z ↦ A * |prev.2 z| ^ p + B * |prev.1 z| ^ q
      (fun r ↦ ε * freeWave f g r.1 r.2 + duhamelOp src r.1 r.2,
       fun r ↦ ε * freeWaveDt f g r.1 r.2 + duhamelDt src r.1 r.2)

/-- Picard iterate `u_j` (0-indexed: `uSeq ... 0 = ε u⁰`). -/
noncomputable def uSeq (A B p q : ℝ) (f g : ℝ → ℝ) (ε : ℝ) (j : ℕ) (r : ℝ × ℝ) : ℝ :=
  (uWSeq A B p q f g ε j).1 r

/-- Picard iterate `w_j` (0-indexed: `wSeq ... 0 = ε u⁰_t`). -/
noncomputable def wSeq (A B p q : ℝ) (f g : ℝ → ℝ) (ε : ℝ) (j : ℕ) (r : ℝ × ℝ) : ℝ :=
  (uWSeq A B p q f g ε j).2 r

/-- Spatial derivative Picard iterate `(u_j)_x`. -/
noncomputable def uxSeq (A B p q : ℝ) (f g : ℝ → ℝ) (ε : ℝ) : ℕ → ℝ × ℝ → ℝ
  | 0 => fun r ↦ ε * freeWaveDx f g r.1 r.2
  | j + 1 => fun r ↦ ε * freeWaveDx f g r.1 r.2 +
      duhamelDx (fun z ↦ A * |wSeq A B p q f g ε j z| ^ p + B * |uSeq A B p q f g ε j z| ^ q)
        r.1 r.2

/-- Spatial derivative Picard iterate `(w_j)_x`. -/
noncomputable def wxSeq (A B p q : ℝ) (f g : ℝ → ℝ) (ε : ℝ) : ℕ → ℝ × ℝ → ℝ :=
  Nat.rec (fun r ↦ ε * freeWaveDtx f g r.1 r.2) fun j prev r ↦
    ε * freeWaveDtx f g r.1 r.2 +
      duhamelDt (fun z ↦
        A * p * signedPow p (wSeq A B p q f g ε j z) * prev z +
        B * q * signedPow q (uSeq A B p q f g ε j z) * uxSeq A B p q f g ε j z) r.1 r.2

theorem uSeq_zero (A B p q : ℝ) (f g : ℝ → ℝ) (ε : ℝ) (r : ℝ × ℝ) :
    uSeq A B p q f g ε 0 r = ε * freeWave f g r.1 r.2 := by unfold uSeq uWSeq; rfl

theorem wSeq_zero (A B p q : ℝ) (f g : ℝ → ℝ) (ε : ℝ) (r : ℝ × ℝ) :
    wSeq A B p q f g ε 0 r = ε * freeWaveDt f g r.1 r.2 := by unfold wSeq uWSeq; rfl

theorem uxSeq_zero (A B p q : ℝ) (f g : ℝ → ℝ) (ε : ℝ) (r : ℝ × ℝ) :
    uxSeq A B p q f g ε 0 r = ε * freeWaveDx f g r.1 r.2 := by unfold uxSeq; rfl

theorem wxSeq_zero (A B p q : ℝ) (f g : ℝ → ℝ) (ε : ℝ) (r : ℝ × ℝ) :
    wxSeq A B p q f g ε 0 r = ε * freeWaveDtx f g r.1 r.2 := by unfold wxSeq; rfl

theorem uSeq_succ (A B p q : ℝ) (f g : ℝ → ℝ) (ε : ℝ) (j : ℕ) (r : ℝ × ℝ) :
    uSeq A B p q f g ε (j + 1) r = ε * freeWave f g r.1 r.2 +
      duhamelOp (fun z ↦ A * |wSeq A B p q f g ε j z| ^ p + B * |uSeq A B p q f g ε j z| ^ q)
        r.1 r.2 := by unfold uSeq wSeq uWSeq; rfl

theorem wSeq_succ (A B p q : ℝ) (f g : ℝ → ℝ) (ε : ℝ) (j : ℕ) (r : ℝ × ℝ) :
    wSeq A B p q f g ε (j + 1) r = ε * freeWaveDt f g r.1 r.2 +
      duhamelDt (fun z ↦ A * |wSeq A B p q f g ε j z| ^ p + B * |uSeq A B p q f g ε j z| ^ q)
        r.1 r.2 := by unfold uSeq wSeq uWSeq; rfl

theorem uxSeq_succ (A B p q : ℝ) (f g : ℝ → ℝ) (ε : ℝ) (j : ℕ) (r : ℝ × ℝ) :
    uxSeq A B p q f g ε (j + 1) r = ε * freeWaveDx f g r.1 r.2 +
      duhamelDx (fun z ↦ A * |wSeq A B p q f g ε j z| ^ p + B * |uSeq A B p q f g ε j z| ^ q)
        r.1 r.2 := by unfold uxSeq; rfl

theorem wxSeq_succ (A B p q : ℝ) (f g : ℝ → ℝ) (ε : ℝ) (j : ℕ) (r : ℝ × ℝ) :
    wxSeq A B p q f g ε (j + 1) r = ε * freeWaveDtx f g r.1 r.2 +
      duhamelDt (fun z ↦
        A * p * signedPow p (wSeq A B p q f g ε j z) * wxSeq A B p q f g ε j z +
        B * q * signedPow q (uSeq A B p q f g ε j z) * uxSeq A B p q f g ε j z) r.1 r.2 := by
  unfold wxSeq; rfl

private lemma src_cont {A B p q : ℝ} (hp : 1 < p) (hq : 1 < q) {u w : ℝ × ℝ → ℝ}
    (hu : Continuous u) (hw : Continuous w) :
    Continuous (fun z ↦ A * |w z| ^ p + B * |u z| ^ q) :=
  (continuous_const.mul (hw.abs.rpow_const fun _ ↦ Or.inr (by linarith))).add
    (continuous_const.mul (hu.abs.rpow_const fun _ ↦ Or.inr (by linarith)))

private lemma srcX_cont {A B p q : ℝ} (hp : 1 < p) (hq : 1 < q) {u w ux wx : ℝ × ℝ → ℝ}
    (hu : Continuous u) (hw : Continuous w) (hux : Continuous ux) (hwx : Continuous wx) :
    Continuous (fun z ↦ A * p * signedPow p (w z) * wx z + B * q * signedPow q (u z) * ux z) :=
  ((continuous_const.mul ((continuous_signedPow hp).comp hw)).mul hwx).add
    ((continuous_const.mul ((continuous_signedPow hq).comp hu)).mul hux)

/-- Global continuity of all four Picard sequences on `ℝ × ℝ`. -/
theorem continuous_picardSeqs {A B p q ε : ℝ} {f g : ℝ → ℝ}
    (hp : 1 < p) (hq : 1 < q) (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 1 g) (j : ℕ) :
    Continuous (uSeq A B p q f g ε j) ∧ Continuous (wSeq A B p q f g ε j) ∧
      Continuous (uxSeq A B p q f g ε j) ∧ Continuous (wxSeq A B p q f g ε j) := by
  have hf1 : ContDiff ℝ 1 f := hf.of_le (by norm_num)
  induction j with
  | zero =>
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [funext (uSeq_zero A B p q f g ε)]
      exact continuous_const.mul (continuous_freeWave hf.continuous hg.continuous)
    · rw [funext (wSeq_zero A B p q f g ε)]
      exact continuous_const.mul (continuous_freeWaveDt hf1 hg.continuous)
    · rw [funext (uxSeq_zero A B p q f g ε)]
      exact continuous_const.mul (continuous_freeWaveDx hf1 hg.continuous)
    · rw [funext (wxSeq_zero A B p q f g ε)]
      exact continuous_const.mul (continuous_freeWaveDtx hf hg)
  | succ j ih =>
    rcases ih with ⟨hu_c, hw_c, hux_c, hwx_c⟩
    have hsrc := src_cont (A := A) (B := B) hp hq hu_c hw_c
    have hsrc_x := srcX_cont (A := A) (B := B) hp hq hu_c hw_c hux_c hwx_c
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [funext (uSeq_succ A B p q f g ε j)]
      exact (continuous_const.mul (continuous_freeWave hf.continuous hg.continuous)).add
        (continuous_duhamelOp hsrc)
    · rw [funext (wSeq_succ A B p q f g ε j)]
      exact (continuous_const.mul (continuous_freeWaveDt hf1 hg.continuous)).add
        (continuous_duhamelDt hsrc)
    · rw [funext (uxSeq_succ A B p q f g ε j)]
      exact (continuous_const.mul (continuous_freeWaveDx hf1 hg.continuous)).add
        (continuous_duhamelDx hsrc)
    · rw [funext (wxSeq_succ A B p q f g ε j)]
      exact (continuous_const.mul (continuous_freeWaveDtx hf hg)).add (continuous_duhamelDt hsrc_x)

/-- Spatial differentiability of `uSeq` and `wSeq` with derivatives `uxSeq` and `wxSeq`. -/
theorem hasDerivAt_picardSeqs_x {A B p q ε : ℝ} {f g : ℝ → ℝ}
    (hp : 1 < p) (hq : 1 < q) (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 1 g) (j : ℕ) :
    (∀ x t,
        HasDerivAt (fun y ↦ uSeq A B p q f g ε j (y, t)) (uxSeq A B p q f g ε j (x, t)) x) ∧
      (∀ x t,
        HasDerivAt (fun y ↦ wSeq A B p q f g ε j (y, t)) (wxSeq A B p q f g ε j (x, t)) x) := by
  induction j with
  | zero =>
    refine ⟨fun x t ↦ ?_, fun x t ↦ ?_⟩
    · simp_rw [uSeq_zero, uxSeq_zero]; exact (hasDerivAt_freeWave_x hf hg x t).const_mul ε
    · simp_rw [wSeq_zero, wxSeq_zero]; exact (hasDerivAt_freeWaveDt_x hf hg x t).const_mul ε
  | succ j ih =>
    rcases ih with ⟨ihu, ihw⟩
    obtain ⟨hu_c, hw_c, hux_c, hwx_c⟩ := continuous_picardSeqs (A := A) (B := B) (p := p)
      (q := q) (ε := ε) hp hq hf hg j
    have hsrc_dx : ∀ y s, HasDerivAt
        (fun z ↦ A * |wSeq A B p q f g ε j (z, s)| ^ p + B * |uSeq A B p q f g ε j (z, s)| ^ q)
        (A * p * signedPow p (wSeq A B p q f g ε j (y, s)) * wxSeq A B p q f g ε j (y, s) +
         B * q * signedPow q (uSeq A B p q f g ε j (y, s)) * uxSeq A B p q f g ε j (y, s)) y :=
      fun y s ↦ (((hasDerivAt_abs_rpow hp _).comp y (ihw y s)).const_mul A |>.add
        (((hasDerivAt_abs_rpow hq _).comp y (ihu y s)).const_mul B)).congr_deriv (by ring)
    refine ⟨fun x t ↦ ?_, fun x t ↦ ?_⟩
    · simp_rw [uSeq_succ, uxSeq_succ]
      exact ((hasDerivAt_freeWave_x hf hg x t).const_mul ε).add
        (hasDerivAt_duhamelOp_x (src_cont hp hq hu_c hw_c) x t)
    · simp_rw [wSeq_succ, wxSeq_succ]
      exact ((hasDerivAt_freeWaveDt_x hf hg x t).const_mul ε).add
        (hasDerivAt_duhamelDt_x (src_cont hp hq hu_c hw_c)
          (srcX_cont hp hq hu_c hw_c hux_c hwx_c) hsrc_dx x t)

/-- Lightcone support `InLightConeOn R T` for all four Picard sequences. -/
theorem picardSeqs_inLightConeOn {A B p q R T ε : ℝ} {f g : ℝ → ℝ}
    (hp : 1 < p) (hq : 1 < q) (hR : 0 ≤ R) (hsupp : HasInitialSupport f g R) (j : ℕ) :
    InLightConeOn R T (uSeq A B p q f g ε j) ∧
      InLightConeOn R T (wSeq A B p q f g ε j) ∧
      InLightConeOn R T (uxSeq A B p q f g ε j) ∧
      InLightConeOn R T (wxSeq A B p q f g ε j) := by
  induction j with
  | zero =>
    refine ⟨inLightConeOn_iff.mpr fun x t ht hgt ↦ ?_, inLightConeOn_iff.mpr fun x t ht hgt ↦ ?_,
      inLightConeOn_iff.mpr fun x t ht hgt ↦ ?_, inLightConeOn_iff.mpr fun x t ht hgt ↦ ?_⟩
    · rw [uSeq_zero, inLightCone_iff.mp (freeWave_inLightCone hR hsupp) x t ht.1 hgt, mul_zero]
    · rw [wSeq_zero, inLightCone_iff.mp (freeWaveDt_inLightCone hsupp) x t ht.1 hgt, mul_zero]
    · rw [uxSeq_zero, inLightCone_iff.mp (freeWaveDx_inLightCone hsupp) x t ht.1 hgt, mul_zero]
    · rw [wxSeq_zero, inLightCone_iff.mp (freeWaveDtx_inLightCone hsupp) x t ht.1 hgt, mul_zero]
  | succ j ih =>
    rcases ih with ⟨ihu, ihw, ihux, ihwx⟩
    have hsrc_s : InLightConeOn R T (fun z ↦
        A * |wSeq A B p q f g ε j z| ^ p + B * |uSeq A B p q f g ε j z| ^ q) :=
      inLightConeOn_iff.mpr fun x t ht hgt ↦ by
        rw [inLightConeOn_iff.mp ihw x t ht hgt, inLightConeOn_iff.mp ihu x t ht hgt]
        simp [Real.zero_rpow (by linarith : p ≠ 0), Real.zero_rpow (by linarith : q ≠ 0)]
    have hsrc_xs : InLightConeOn R T (fun z ↦
        A * p * signedPow p (wSeq A B p q f g ε j z) * wxSeq A B p q f g ε j z +
        B * q * signedPow q (uSeq A B p q f g ε j z) * uxSeq A B p q f g ε j z) :=
      inLightConeOn_iff.mpr fun x t ht hgt ↦ by
        rw [inLightConeOn_iff.mp ihw x t ht hgt, inLightConeOn_iff.mp ihu x t ht hgt,
          inLightConeOn_iff.mp ihwx x t ht hgt, inLightConeOn_iff.mp ihux x t ht hgt,
          signedPow_zero hp, signedPow_zero hq]; ring
    refine ⟨inLightConeOn_iff.mpr fun x t ht hgt ↦ ?_, inLightConeOn_iff.mpr fun x t ht hgt ↦ ?_,
      inLightConeOn_iff.mpr fun x t ht hgt ↦ ?_, inLightConeOn_iff.mpr fun x t ht hgt ↦ ?_⟩
    · rw [uSeq_succ, inLightCone_iff.mp (freeWave_inLightCone hR hsupp) x t ht.1 hgt,
        inLightConeOn_iff.mp (duhamelOp_inLightConeOn hsrc_s) x t ht hgt]; ring
    · rw [wSeq_succ, inLightCone_iff.mp (freeWaveDt_inLightCone hsupp) x t ht.1 hgt,
        inLightConeOn_iff.mp (duhamelDt_inLightConeOn hsrc_s) x t ht hgt]; ring
    · rw [uxSeq_succ, inLightCone_iff.mp (freeWaveDx_inLightCone hsupp) x t ht.1 hgt,
        inLightConeOn_iff.mp (duhamelDx_inLightConeOn hsrc_s) x t ht hgt]; ring
    · rw [wxSeq_succ, inLightCone_iff.mp (freeWaveDtx_inLightCone hsupp) x t ht.1 hgt,
        inLightConeOn_iff.mp (duhamelDt_inLightConeOn hsrc_xs) x t ht hgt]; ring

/-! ### Weighted Norm Algebra, Lightcone Helpers, and `duhamelDx` Bounds -/

theorem inLightConeOn_sub {R T : ℝ} {f₁ f₂ : ℝ × ℝ → ℝ}
    (hf₁ : InLightConeOn R T f₁) (hf₂ : InLightConeOn R T f₂) :
    InLightConeOn R T (fun z ↦ f₁ z - f₂ z) := inLightConeOn_iff.mpr fun x t ht hgt ↦ by
  simp [inLightConeOn_iff.mp hf₁ x t ht hgt, inLightConeOn_iff.mp hf₂ x t ht hgt]

theorem normOne_add_le {R T : ℝ} {u₁ u₂ : ℝ × ℝ → ℝ}
    (hu₁_cont : ContinuousOn u₁ (univ ×ˢ Icc (0 : ℝ) T)) (hu₁_supp : InLightConeOn R T u₁)
    (hu₂_cont : ContinuousOn u₂ (univ ×ˢ Icc (0 : ℝ) T)) (hu₂_supp : InLightConeOn R T u₂) :
    normOne T (fun r ↦ u₁ r + u₂ r) ≤ normOne T u₁ + normOne T u₂ :=
  normOne_le_of_forall (add_nonneg (normOne_nonneg T u₁) (normOne_nonneg T u₂)) fun _ _ ht ↦
    le_trans (abs_add_le _ _)
      (add_le_add (abs_le_normOne hu₁_cont hu₁_supp ht) (abs_le_normOne hu₂_cont hu₂_supp ht))

theorem normOne_sub_le {R T : ℝ} {u₁ u₂ : ℝ × ℝ → ℝ}
    (hu₁_cont : ContinuousOn u₁ (univ ×ˢ Icc (0 : ℝ) T)) (hu₁_supp : InLightConeOn R T u₁)
    (hu₂_cont : ContinuousOn u₂ (univ ×ˢ Icc (0 : ℝ) T)) (hu₂_supp : InLightConeOn R T u₂) :
    normOne T (fun r ↦ u₁ r - u₂ r) ≤ normOne T u₁ + normOne T u₂ :=
  normOne_le_of_forall (add_nonneg (normOne_nonneg T u₁) (normOne_nonneg T u₂)) fun _ _ ht ↦
    le_trans (abs_sub_le _ 0 _) (by
      simpa using add_le_add (abs_le_normOne hu₁_cont hu₁_supp ht)
        (abs_le_normOne hu₂_cont hu₂_supp ht))

theorem normTwo_add_le {R T : ℝ} (hR : 0 ≤ R) (hT : 0 ≤ T) {w₁ w₂ : ℝ × ℝ → ℝ}
    (hw₁_cont : ContinuousOn w₁ (univ ×ˢ Icc (0 : ℝ) T)) (hw₁_supp : InLightConeOn R T w₁)
    (hw₂_cont : ContinuousOn w₂ (univ ×ˢ Icc (0 : ℝ) T)) (hw₂_supp : InLightConeOn R T w₂) :
    normTwo R T (fun r ↦ w₁ r + w₂ r) ≤ normTwo R T w₁ + normTwo R T w₂ := by
  have hw_nn := add_nonneg (normTwo_nonneg hR hT hw₁_cont hw₁_supp)
    (normTwo_nonneg hR hT hw₂_cont hw₂_supp)
  refine normTwo_le_of_forall hw_nn fun x t ht ↦ ?_
  by_cases hcone : t + R < |x|
  · rw [inLightConeOn_iff.mp hw₁_supp x t ht hcone, inLightConeOn_iff.mp hw₂_supp x t ht hcone,
      add_zero, abs_zero, mul_zero]; exact hw_nn
  · push Not at hcone
    calc (t - |x| + 2 * R) * |w₁ (x, t) + w₂ (x, t)|
        ≤ (t - |x| + 2 * R) * (|w₁ (x, t)| + |w₂ (x, t)|) :=
          mul_le_mul_of_nonneg_left (abs_add_le _ _) (by linarith)
      _ = (t - |x| + 2 * R) * |w₁ (x, t)| + (t - |x| + 2 * R) * |w₂ (x, t)| := by ring
      _ ≤ normTwo R T w₁ + normTwo R T w₂ :=
          add_le_add (mul_abs_le_normTwo hw₁_cont hw₁_supp ht)
            (mul_abs_le_normTwo hw₂_cont hw₂_supp ht)

theorem normTwo_sub_le {R T : ℝ} (hR : 0 ≤ R) (hT : 0 ≤ T) {w₁ w₂ : ℝ × ℝ → ℝ}
    (hw₁_cont : ContinuousOn w₁ (univ ×ˢ Icc (0 : ℝ) T)) (hw₁_supp : InLightConeOn R T w₁)
    (hw₂_cont : ContinuousOn w₂ (univ ×ˢ Icc (0 : ℝ) T)) (hw₂_supp : InLightConeOn R T w₂) :
    normTwo R T (fun r ↦ w₁ r - w₂ r) ≤ normTwo R T w₁ + normTwo R T w₂ := by
  have h2 := normTwo_add_le hR hT hw₁_cont hw₁_supp hw₂_cont.neg
    (inLightConeOn_iff.mpr fun x t ht hgt ↦ by simp [inLightConeOn_iff.mp hw₂_supp x t ht hgt])
  have hneg : normTwo R T (fun r ↦ -w₂ r) = normTwo R T w₂ := by simp only [normTwo_apply, abs_neg]
  simpa [sub_eq_add_neg, hneg] using h2

theorem normOne_mul_le {R T α : ℝ} (hα : 0 ≤ α) {u₁ u₂ : ℝ × ℝ → ℝ}
    (hu₁_cont : ContinuousOn u₁ (univ ×ˢ Icc (0 : ℝ) T)) (hu₁_supp : InLightConeOn R T u₁)
    (hu₂_cont : ContinuousOn u₂ (univ ×ˢ Icc (0 : ℝ) T)) (hu₂_supp : InLightConeOn R T u₂) :
    normOne T (fun z ↦ |u₁ z| ^ α * |u₂ z|) ≤ (normOne T u₁) ^ α * normOne T u₂ := by
  refine normOne_le_of_forall
    (mul_nonneg (Real.rpow_nonneg (normOne_nonneg T u₁) α) (normOne_nonneg T u₂)) fun x t ht ↦ ?_
  rw [abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) α) (abs_nonneg _))]
  exact mul_le_mul (Real.rpow_le_rpow (abs_nonneg _) (abs_le_normOne hu₁_cont hu₁_supp ht) hα)
    (abs_le_normOne hu₂_cont hu₂_supp ht) (abs_nonneg _)
    (Real.rpow_nonneg (normOne_nonneg T u₁) α)

/-- Pointwise bound `|w(x, t)| ≤ R⁻¹ * normTwo R T w` on `ℝ × [0, T]`. -/
theorem abs_le_inv_mul_normTwo {R T : ℝ} (hR : 0 < R) {w : ℝ × ℝ → ℝ}
    (hw_cont : ContinuousOn w (univ ×ˢ Icc (0 : ℝ) T)) (hw_supp : InLightConeOn R T w)
    {x t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) : |w (x, t)| ≤ R⁻¹ * normTwo R T w := by
  have hw2_nn := normTwo_nonneg (le_of_lt hR) (le_trans ht.1 ht.2) hw_cont hw_supp
  by_cases hcone : t + R < |x|
  · rw [inLightConeOn_iff.mp hw_supp x t ht hcone, abs_zero]; positivity
  · push Not at hcone
    have hmul : R * |w (x, t)| ≤ normTwo R T w :=
      le_trans (mul_le_mul_of_nonneg_right (by linarith [ht.1]) (abs_nonneg _))
        (mul_abs_le_normTwo hw_cont hw_supp ht)
    rw [inv_mul_eq_div, le_div_iff₀ hR]; linarith

/-- Conjugate Duhamel bound `‖\overline{L'}(v)‖₁ ≤ ‖L'(|v|)‖₁` on `ℝ × [0, T]`. -/
theorem normOne_duhamelDx_le_duhamelDt {R T : ℝ} (hT : 0 ≤ T) {v : ℝ × ℝ → ℝ}
    (hv_cont : ContinuousOn v (univ ×ˢ Icc (0 : ℝ) T)) (hv_supp : InLightConeOn R T v) :
    normOne T (fun r ↦ duhamelDx v r.1 r.2) ≤
      normOne T (fun r ↦ duhamelDt (fun z ↦ |v z|) r.1 r.2) := by
  set v₀ : ℝ × ℝ → ℝ := fun r ↦ v (r.1, clampTime T r.2)
  have hv₀_cont : Continuous v₀ :=
    hv_cont.comp_continuous (continuous_fst.prodMk ((continuous_clampTime T).comp continuous_snd))
      fun r ↦ ⟨trivial, clampTime_mem_Icc hT r.2⟩
  have hv₀_supp : InLightConeOn R T v₀ := inLightConeOn_iff.mpr fun x t ht hgt ↦ by
    dsimp only [v₀]; rw [clampTime_of_mem_Icc ht]; exact inLightConeOn_iff.mp hv_supp x t ht hgt
  have hdt_cont : ContinuousOn (fun r ↦ duhamelDt (fun z ↦ |v z|) r.1 r.2)
      (univ ×ˢ Icc (0 : ℝ) T) :=
    (continuous_duhamelDt hv₀_cont.abs).continuousOn.congr
      fun r hr ↦ (duhamelDt_clampTime (fun z ↦ |v z|) r.1 hr.2).symm
  have hdt_supp : InLightConeOn R T (fun r ↦ duhamelDt (fun z ↦ |v z|) r.1 r.2) :=
    inLightConeOn_iff.mpr fun x t ht hgt ↦ by
      rw [← duhamelDt_clampTime (fun z ↦ |v z|) x ht]
      exact inLightConeOn_iff.mp (duhamelDt_inLightConeOn (inLightConeOn_iff.mpr fun y s hs hy ↦ by
        have h0 := inLightConeOn_iff.mp hv₀_supp y s hs hy; dsimp only [v₀] at h0; simp [h0]))
        x t ht hgt
  refine normOne_le_of_forall (normOne_nonneg T _) fun x t ht ↦ ?_
  rw [← duhamelDx_clampTime v x ht]
  have h1 := abs_duhamelDx_le hv₀_cont (x := x) ht.1
  rw [show duhamelDt (fun p ↦ |v₀ p|) x t = duhamelDt (fun z ↦ |v z|) x t from
    duhamelDt_clampTime (fun z ↦ |v z|) x ht] at h1
  have h2 := abs_le_normOne hdt_cont hdt_supp (x := x) ht
  rw [abs_of_nonneg (duhamelDt_nonneg ht.1 fun _ _ _ ↦ abs_nonneg _)] at h2
  exact le_trans h1 h2

/-- Linear weighted `normOne` bound for `duhamelDx` via `normTwoPow`. -/
theorem duhamelDx_normOne_le_normTwoPow {p R : ℝ} (hp : 1 < p) (hR : 1 ≤ R) :
    ∃ C > 0, ∀ {T : ℝ}, 0 < T → ∀ {v : ℝ × ℝ → ℝ},
      ContinuousOn v (univ ×ˢ Icc (0 : ℝ) T) → InLightConeOn R T v →
      normOne T (fun q ↦ duhamelDx v q.1 q.2) ≤ C * normTwoPow R T p v * (T + R) := by
  obtain ⟨C, hC, hdt⟩ := duhamelDt_normOne_le_normTwoPow (p := p) hp hR
  exact ⟨C, hC, fun {_} hT _ hv_cont hv_supp ↦
    le_trans (normOne_duhamelDx_le_duhamelDt (le_of_lt hT) hv_cont hv_supp)
      (hdt hT hv_cont hv_supp)⟩

/-- Linear weighted `normOne` bound for `duhamelDx` via `normOne`. -/
theorem duhamelDx_normOne_le_normOne {R : ℝ} (hR : 1 ≤ R) :
    ∃ C > 0, ∀ {T : ℝ}, 0 < T → ∀ {v : ℝ × ℝ → ℝ},
      ContinuousOn v (univ ×ˢ Icc (0 : ℝ) T) → InLightConeOn R T v →
      normOne T (fun q ↦ duhamelDx v q.1 q.2) ≤ C * normOne T v * (T + R) ^ 2 := by
  obtain ⟨C, hC, hdt⟩ := duhamelDt_normOne_le_normOne hR
  exact ⟨C, hC, fun {_} hT _ hv_cont hv_supp ↦
    le_trans (normOne_duhamelDx_le_duhamelDt (le_of_lt hT) hv_cont hv_supp)
      (hdt hT hv_cont hv_supp)⟩

/-- Pointwise bound `|duhamelOp v x t| ≤ t^2 * δ` when `|v| ≤ δ` on `ℝ × [0, t]`. -/
theorem abs_duhamelOp_le_sq_mul {v : ℝ × ℝ → ℝ} (hv : Continuous v) {x t δ : ℝ}
    (ht : 0 ≤ t) (hδ : 0 ≤ δ) (hbd : ∀ y s, s ∈ Icc (0 : ℝ) t → |v (y, s)| ≤ δ) :
    |duhamelOp v x t| ≤ t ^ 2 * δ := by
  refine le_trans (abs_duhamelOp_le hv ht) (le_trans (duhamelOp_mono hv.abs continuous_const ht
    fun y s hs _ ↦ hbd y s hs) ?_)
  rw [duhamelOp_apply]
  have h1 : (fun s : ℝ ↦ ∫ _ in (x - t + s)..(x + t - s), δ) = fun s ↦ (2 * δ) * (t - s) := by
    ext s; rw [intervalIntegral.integral_const, smul_eq_mul]; ring
  have h2 : ∫ s in (0 : ℝ)..t, (t - s) = t ^ 2 / 2 := by
    have hsub := intervalIntegral.integral_comp_sub_left (fun u ↦ u) t (a := 0) (b := t)
    simp only [sub_zero, sub_self, integral_id] at hsub; rw [hsub]; ring
  rw [h1, intervalIntegral.integral_const_mul, h2]; nlinarith [sq_nonneg t]

/-- Pointwise bound `|duhamelDt v x t| ≤ t * δ` when `|v| ≤ δ` on `ℝ × [0, t]`. -/
theorem abs_duhamelDt_le_mul {v : ℝ × ℝ → ℝ} (hv : Continuous v) {x t δ : ℝ}
    (ht : 0 ≤ t) (hbd : ∀ y s, s ∈ Icc (0 : ℝ) t → |v (y, s)| ≤ δ) :
    |duhamelDt v x t| ≤ t * δ := by
  refine le_trans (abs_duhamelDt_le hv ht) ?_
  rw [duhamelDt_apply]
  have hi : IntervalIntegrable (fun s ↦ |v (x + t - s, s)| + |v (x - t + s, s)|) volume 0 t :=
    ((hv.abs.comp (by fun_prop)).add (hv.abs.comp (by fun_prop))).intervalIntegrable 0 t
  have hmono := intervalIntegral.integral_mono_on ht hi intervalIntegrable_const
    (fun s hs ↦ by linarith [hbd (x + t - s) s hs, hbd (x - t + s) s hs] :
      ∀ s ∈ Icc (0 : ℝ) t, |v (x + t - s, s)| + |v (x - t + s, s)| ≤ 2 * δ)
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hmono
  linarith [mul_le_mul_of_nonneg_left hmono (by positivity : (0 : ℝ) ≤ 1 / 2)]

/-! ### Difference Bounds for `signedPow` -/

private lemma half_rpow_pow_le {D α e : ℝ} (hD : 0 ≤ D) (hα : α ≤ e) (j : ℕ) :
    (D * (1 / 2 : ℝ) ^ j) ^ e ≤ D ^ e * ((1 / 2 : ℝ) ^ α) ^ j := by
  rw [Real.mul_rpow hD (by positivity), ← Real.rpow_natCast (1 / 2 : ℝ) j,
    ← Real.rpow_mul (by positivity), mul_comm (j : ℝ), Real.rpow_mul (by positivity),
    Real.rpow_natCast]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (Real.rpow_le_rpow_of_exponent_ge (by positivity : (0 : ℝ) < 1 / 2) (by norm_num) hα) j)
    (Real.rpow_nonneg hD e)

private lemma half_pow_le_rpow {α : ℝ} (hα : α ≤ 1) (j : ℕ) :
    (1 / 2 : ℝ) ^ j ≤ ((1 / 2 : ℝ) ^ α) ^ j := by
  have h := half_rpow_pow_le (by norm_num : (0 : ℝ) ≤ 1) hα j
  simpa [one_mul, Real.one_rpow, Real.rpow_one] using h

/-- Uniform geometric bound on `normTwoPow R T p` of `(signedPow p w₁ - signedPow p w₂) * wx`. -/
theorem exists_signedPow_diff_normTwoPow_bound {p B D α : ℝ} (hp : 1 < p) (hB : 0 ≤ B)
    (hD : 0 ≤ D) (hα1 : α ≤ 1) (hαp : α ≤ p - 1) :
    ∃ K ≥ 0, ∀ {R T : ℝ} {j : ℕ} {w₁ w₂ wx : ℝ × ℝ → ℝ},
      0 < R → ContinuousOn w₁ (univ ×ˢ Icc (0 : ℝ) T) → InLightConeOn R T w₁ →
      ContinuousOn w₂ (univ ×ˢ Icc (0 : ℝ) T) → InLightConeOn R T w₂ →
      ContinuousOn wx (univ ×ˢ Icc (0 : ℝ) T) → InLightConeOn R T wx →
      normTwo R T w₁ ≤ B → normTwo R T w₂ ≤ B → normTwo R T wx ≤ B →
      normTwo R T (fun z ↦ w₁ z - w₂ z) ≤ D * (1 / 2 : ℝ) ^ j →
      normTwoPow R T p (fun z ↦ (signedPow p (w₁ z) - signedPow p (w₂ z)) * wx z) ≤
        K * ((1 / 2 : ℝ) ^ α) ^ j := by
  rcases le_or_gt 2 p with hp2 | hp2
  · refine ⟨(p - 1) * (2 : ℝ) ^ (p - 2) * (2 * B ^ (p - 2)) * B * D, by positivity, ?_⟩
    intro R T j w₁ w₂ wx hR hw₁_c hw₁_s hw₂_c hw₂_s hwx_c hwx_s h1 h2 hx hdiff
    have hdiff_c : ContinuousOn (fun z ↦ w₁ z - w₂ z) (univ ×ˢ Icc (0 : ℝ) T) := hw₁_c.sub hw₂_c
    have hdiff_s := inLightConeOn_sub hw₁_s hw₂_s
    refine le_trans (normTwoPow_le_of_forall (by positivity) fun x t ht ↦ ?_)
      (mul_le_mul_of_nonneg_left (half_pow_le_rpow hα1 j) (by positivity))
    by_cases hcone : t + R < |x|
    · rw [inLightConeOn_iff.mp hwx_s x t ht hcone, mul_zero, abs_zero, mul_zero]; positivity
    · push Not at hcone; have ha : 0 < t - |x| + 2 * R := by linarith
      have hp_sp : (t - |x| + 2 * R) ^ p =
          (t - |x| + 2 * R) ^ (p - 2) * (t - |x| + 2 * R) * (t - |x| + 2 * R) := by
        conv_lhs => rw [show p = (p - 2) + 1 + 1 by ring, Real.rpow_add ha,
          Real.rpow_add ha, Real.rpow_one]
      have hr1 : (t - |x| + 2 * R) ^ (p - 2) * |w₁ (x, t)| ^ (p - 2) ≤ B ^ (p - 2) := by
        rw [← Real.mul_rpow (le_of_lt ha) (abs_nonneg _)]
        exact Real.rpow_le_rpow (by positivity)
          (le_trans (mul_abs_le_normTwo hw₁_c hw₁_s (x := x) ht) h1) (by linarith)
      have hr2 : (t - |x| + 2 * R) ^ (p - 2) * |w₂ (x, t)| ^ (p - 2) ≤ B ^ (p - 2) := by
        rw [← Real.mul_rpow (le_of_lt ha) (abs_nonneg _)]
        exact Real.rpow_le_rpow (by positivity)
          (le_trans (mul_abs_le_normTwo hw₂_c hw₂_s (x := x) ht) h2) (by linarith)
      have hwx := le_trans (mul_abs_le_normTwo hwx_c hwx_s (x := x) ht) hx
      have hwd := le_trans (mul_abs_le_normTwo hdiff_c hdiff_s (x := x) ht) hdiff
      rw [abs_mul]
      calc (t - |x| + 2 * R) ^ p *
              (|signedPow p (w₁ (x, t)) - signedPow p (w₂ (x, t))| * |wx (x, t)|)
          ≤ (t - |x| + 2 * R) ^ p * (((p - 1) * (2 : ℝ) ^ (p - 2) *
              (|w₁ (x, t)| ^ (p - 2) + |w₂ (x, t)| ^ (p - 2)) * |w₁ (x, t) - w₂ (x, t)|) *
              |wx (x, t)|) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
            (rem_regularity_ge_two hp2 (w₁ (x, t)) (w₂ (x, t))) (abs_nonneg _)) (by positivity)
        _ = (p - 1) * (2 : ℝ) ^ (p - 2) *
              ((t - |x| + 2 * R) ^ (p - 2) * |w₁ (x, t)| ^ (p - 2) +
               (t - |x| + 2 * R) ^ (p - 2) * |w₂ (x, t)| ^ (p - 2)) *
              ((t - |x| + 2 * R) * |w₁ (x, t) - w₂ (x, t)|) *
              ((t - |x| + 2 * R) * |wx (x, t)|) := by rw [hp_sp]; ring
        _ ≤ (p - 1) * (2 : ℝ) ^ (p - 2) * (B ^ (p - 2) + B ^ (p - 2)) *
              (D * (1 / 2 : ℝ) ^ j) * B := by gcongr
        _ = _ := by ring
  · refine ⟨2 * B * D ^ (p - 1), by positivity, ?_⟩
    intro R T j w₁ w₂ wx hR hw₁_c hw₁_s hw₂_c hw₂_s hwx_c hwx_s _ _ hx hdiff
    have hdiff_c : ContinuousOn (fun z ↦ w₁ z - w₂ z) (univ ×ˢ Icc (0 : ℝ) T) := hw₁_c.sub hw₂_c
    have hdiff_s := inLightConeOn_sub hw₁_s hw₂_s
    have h1 : normTwoPow R T p
          (fun z ↦ (signedPow p (w₁ z) - signedPow p (w₂ z)) * wx z) ≤
        2 * B * (D * (1 / 2 : ℝ) ^ j) ^ (p - 1) := by
      refine normTwoPow_le_of_forall (by positivity) fun x t ht ↦ ?_
      by_cases hcone : t + R < |x|
      · rw [inLightConeOn_iff.mp hwx_s x t ht hcone, mul_zero, abs_zero, mul_zero]; positivity
      · push Not at hcone; have ha : 0 < t - |x| + 2 * R := by linarith
        have hp_sp : (t - |x| + 2 * R) ^ p = (t - |x| + 2 * R) ^ (p - 1) * (t - |x| + 2 * R) := by
          conv_lhs => rw [show p = (p - 1) + 1 by ring, Real.rpow_add ha, Real.rpow_one]
        have hrd : (t - |x| + 2 * R) ^ (p - 1) * |w₁ (x, t) - w₂ (x, t)| ^ (p - 1) ≤
            (D * (1 / 2 : ℝ) ^ j) ^ (p - 1) := by
          rw [← Real.mul_rpow (le_of_lt ha) (abs_nonneg _)]
          exact Real.rpow_le_rpow (by positivity)
            (le_trans (mul_abs_le_normTwo hdiff_c hdiff_s (x := x) ht) hdiff) (by linarith)
        have hwx := le_trans (mul_abs_le_normTwo hwx_c hwx_s (x := x) ht) hx
        rw [abs_mul]
        calc (t - |x| + 2 * R) ^ p *
                (|signedPow p (w₁ (x, t)) - signedPow p (w₂ (x, t))| * |wx (x, t)|)
            ≤ (t - |x| + 2 * R) ^ p *
                ((2 * |w₁ (x, t) - w₂ (x, t)| ^ (p - 1)) * |wx (x, t)|) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
                (rem_regularity_lt_two hp hp2 (w₁ (x, t)) (w₂ (x, t))) (abs_nonneg _))
                (by positivity)
          _ = 2 * ((t - |x| + 2 * R) ^ (p - 1) * |w₁ (x, t) - w₂ (x, t)| ^ (p - 1)) *
                ((t - |x| + 2 * R) * |wx (x, t)|) := by rw [hp_sp]; ring
          _ ≤ 2 * (D * (1 / 2 : ℝ) ^ j) ^ (p - 1) * B := by gcongr
          _ = 2 * B * (D * (1 / 2 : ℝ) ^ j) ^ (p - 1) := by ring
    exact le_trans h1 (by
      rw [mul_assoc (2 * B)]
      exact mul_le_mul_of_nonneg_left (half_rpow_pow_le hD hαp j) (by positivity))

/-- Uniform geometric bound on `normOne T` of `(signedPow q u₁ - signedPow q u₂) * ux`. -/
theorem exists_signedPow_diff_normOne_bound {q B D α : ℝ} (hq : 1 < q) (hB : 0 ≤ B)
    (hD : 0 ≤ D) (hα1 : α ≤ 1) (hαq : α ≤ q - 1) :
    ∃ K ≥ 0, ∀ {R T : ℝ} {j : ℕ} {u₁ u₂ ux : ℝ × ℝ → ℝ},
      ContinuousOn u₁ (univ ×ˢ Icc (0 : ℝ) T) → InLightConeOn R T u₁ →
      ContinuousOn u₂ (univ ×ˢ Icc (0 : ℝ) T) → InLightConeOn R T u₂ →
      ContinuousOn ux (univ ×ˢ Icc (0 : ℝ) T) → InLightConeOn R T ux →
      normOne T u₁ ≤ B → normOne T u₂ ≤ B → normOne T ux ≤ B →
      normOne T (fun z ↦ u₁ z - u₂ z) ≤ D * (1 / 2 : ℝ) ^ j →
      normOne T (fun z ↦ (signedPow q (u₁ z) - signedPow q (u₂ z)) * ux z) ≤
        K * ((1 / 2 : ℝ) ^ α) ^ j := by
  rcases le_or_gt 2 q with hq2 | hq2
  · refine ⟨(q - 1) * (2 : ℝ) ^ (q - 2) * (2 * B ^ (q - 2)) * B * D, by positivity, ?_⟩
    intro R T j u₁ u₂ ux hu₁_c hu₁_s hu₂_c hu₂_s hux_c hux_s h1 h2 hx hdiff
    have hdiff_c : ContinuousOn (fun z ↦ u₁ z - u₂ z) (univ ×ˢ Icc (0 : ℝ) T) := hu₁_c.sub hu₂_c
    have hdiff_s := inLightConeOn_sub hu₁_s hu₂_s
    refine le_trans (normOne_le_of_forall (by positivity) fun x t ht ↦ ?_)
      (mul_le_mul_of_nonneg_left (half_pow_le_rpow hα1 j) (by positivity))
    have ha₁ := Real.rpow_le_rpow (abs_nonneg _)
      (le_trans (abs_le_normOne hu₁_c hu₁_s (x := x) ht) h1) (by linarith : 0 ≤ q - 2)
    have ha₂ := Real.rpow_le_rpow (abs_nonneg _)
      (le_trans (abs_le_normOne hu₂_c hu₂_s (x := x) ht) h2) (by linarith : 0 ≤ q - 2)
    have hda := le_trans (abs_le_normOne hdiff_c hdiff_s (x := x) ht) hdiff
    have hxa := le_trans (abs_le_normOne hux_c hux_s (x := x) ht) hx
    rw [abs_mul]
    calc |signedPow q (u₁ (x, t)) - signedPow q (u₂ (x, t))| * |ux (x, t)|
        ≤ ((q - 1) * (2 : ℝ) ^ (q - 2) * (|u₁ (x, t)| ^ (q - 2) + |u₂ (x, t)| ^ (q - 2)) *
            |u₁ (x, t) - u₂ (x, t)|) * |ux (x, t)| :=
          mul_le_mul_of_nonneg_right (rem_regularity_ge_two hq2 (u₁ (x, t)) (u₂ (x, t)))
            (abs_nonneg _)
      _ ≤ ((q - 1) * (2 : ℝ) ^ (q - 2) * (B ^ (q - 2) + B ^ (q - 2)) *
            (D * (1 / 2 : ℝ) ^ j)) * B := by gcongr
      _ = _ := by ring
  · refine ⟨2 * B * D ^ (q - 1), by positivity, ?_⟩
    intro R T j u₁ u₂ ux hu₁_c hu₁_s hu₂_c hu₂_s hux_c hux_s _ _ hx hdiff
    have hdiff_c : ContinuousOn (fun z ↦ u₁ z - u₂ z) (univ ×ˢ Icc (0 : ℝ) T) := hu₁_c.sub hu₂_c
    have hdiff_s := inLightConeOn_sub hu₁_s hu₂_s
    have h1 : normOne T (fun z ↦ (signedPow q (u₁ z) - signedPow q (u₂ z)) * ux z) ≤
        2 * B * (D * (1 / 2 : ℝ) ^ j) ^ (q - 1) := by
      refine normOne_le_of_forall (by positivity) fun x t ht ↦ ?_
      have hda := Real.rpow_le_rpow (abs_nonneg _)
        (le_trans (abs_le_normOne hdiff_c hdiff_s (x := x) ht) hdiff) (by linarith : 0 ≤ q - 1)
      have hxa := le_trans (abs_le_normOne hux_c hux_s (x := x) ht) hx
      rw [abs_mul]
      calc |signedPow q (u₁ (x, t)) - signedPow q (u₂ (x, t))| * |ux (x, t)|
          ≤ (2 * |u₁ (x, t) - u₂ (x, t)| ^ (q - 1)) * |ux (x, t)| :=
            mul_le_mul_of_nonneg_right (rem_regularity_lt_two hq hq2 (u₁ (x, t)) (u₂ (x, t)))
              (abs_nonneg _)
        _ ≤ (2 * (D * (1 / 2 : ℝ) ^ j) ^ (q - 1)) * B := by gcongr
        _ = 2 * B * (D * (1 / 2 : ℝ) ^ j) ^ (q - 1) := by ring
    exact le_trans h1 (by
      rw [mul_assoc (2 * B)]
      exact mul_le_mul_of_nonneg_left (half_rpow_pow_le hD hαq j) (by positivity))

/-! ### Geometric Contraction Recurrence and Telescoping Uniform Limits -/

/-- A sequence satisfying `0 ≤ a_j` and `a_{j+1} ≤ θ a_j + K r^j` with `0 ≤ θ < 1` and
`0 ≤ r < 1` is dominated by a geometric sequence `B₀ s^j` with `0 ≤ s < 1`. -/
theorem summable_of_le_mul_add_geom {a : ℕ → ℝ} {θ r K : ℝ}
    (ha : ∀ j, 0 ≤ a j) (hθ0 : 0 ≤ θ) (hθ1 : θ < 1)
    (hr0 : 0 ≤ r) (hr1 : r < 1) (hK : 0 ≤ K)
    (hstep : ∀ j, a (j + 1) ≤ θ * a j + K * r ^ j) :
    ∃ B₀ ≥ 0, ∃ s, 0 ≤ s ∧ s < 1 ∧ ∀ j, a j ≤ B₀ * s ^ j := by
  let s : ℝ := (max θ r + 1) / 2
  have hmax_lt : max θ r < 1 := max_lt hθ1 hr1
  have hs0 : 0 ≤ s := by have : 0 ≤ max θ r := le_max_of_le_left hθ0; dsimp only [s]; linarith
  have hs1 : s < 1 := by dsimp only [s]; linarith
  have hθ_lt_s : θ < s := by have : θ ≤ max θ r := le_max_left θ r; dsimp only [s]; linarith
  have hr_le_s : r ≤ s := by have : r ≤ max θ r := le_max_right θ r; dsimp only [s]; linarith
  let B₀ : ℝ := max (a 0) (K / (s - θ))
  refine ⟨B₀, le_trans (ha 0) (le_max_left _ _), s, hs0, hs1, fun j ↦ ?_⟩
  induction j with
  | zero => simp [B₀]
  | succ j ih =>
    have hdiv : K / (s - θ) ≤ B₀ := le_max_right _ _
    rw [div_le_iff₀ (sub_pos.mpr hθ_lt_s)] at hdiv
    calc a (j + 1) ≤ θ * a j + K * r ^ j := hstep j
      _ ≤ θ * (B₀ * s ^ j) + K * s ^ j := add_le_add (mul_le_mul_of_nonneg_left ih hθ0)
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr0 hr_le_s j) hK)
      _ = (θ * B₀ + K) * s ^ j := by ring
      _ ≤ (s * B₀) * s ^ j := mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hs0 j)
      _ = B₀ * s ^ (j + 1) := by rw [pow_succ]; ring

/-- Telescoping time-clamped limit of a sequence `F : ℕ → ℝ × ℝ → ℝ` on `ℝ × [0, T]`. -/
noncomputable def geomTsumLim (F : ℕ → ℝ × ℝ → ℝ) (T : ℝ) (p : ℝ × ℝ) : ℝ :=
  F 0 (p.1, clampTime T p.2) +
    ∑' j : ℕ, (F (j + 1) (p.1, clampTime T p.2) - F j (p.1, clampTime T p.2))

theorem geomTsumLim_def (F : ℕ → ℝ × ℝ → ℝ) (T : ℝ) (p : ℝ × ℝ) :
    geomTsumLim F T p = F 0 (p.1, clampTime T p.2) +
      ∑' j : ℕ, (F (j + 1) (p.1, clampTime T p.2) - F j (p.1, clampTime T p.2)) := by
  unfold geomTsumLim; rfl

@[simp]
theorem geomTsumLim_apply (F : ℕ → ℝ × ℝ → ℝ) (T : ℝ) (p : ℝ × ℝ) :
    geomTsumLim F T p = F 0 (p.1, clampTime T p.2) +
      ∑' j : ℕ, (F (j + 1) (p.1, clampTime T p.2) - F j (p.1, clampTime T p.2)) := by
  unfold geomTsumLim; rfl

/-- Global continuity of `geomTsumLim F T` under a uniform geometric difference bound on
`ℝ × [0, T]`. -/
theorem continuous_geomTsumLim {F : ℕ → ℝ × ℝ → ℝ} {T K r : ℝ} (hT : 0 ≤ T)
    (hF : ∀ j, Continuous (F j)) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hdiff : ∀ j x t, t ∈ Icc (0 : ℝ) T → |F (j + 1) (x, t) - F j (x, t)| ≤ K * r ^ j) :
    Continuous (geomTsumLim F T) := by
  have hclamp : Continuous fun p : ℝ × ℝ ↦ (p.1, clampTime T p.2) :=
    continuous_fst.prodMk ((continuous_clampTime T).comp continuous_snd)
  have hts : Continuous fun p : ℝ × ℝ ↦
      ∑' j : ℕ, (F (j + 1) (p.1, clampTime T p.2) - F j (p.1, clampTime T p.2)) := by
    refine continuous_tsum (fun j ↦ ((hF (j + 1)).comp hclamp).sub ((hF j).comp hclamp))
      ((summable_geometric_of_lt_one hr0 hr1).mul_left K) fun j p ↦ ?_
    simpa [Real.norm_eq_abs] using hdiff j p.1 (clampTime T p.2) (clampTime_mem_Icc hT p.2)
  have heq : geomTsumLim F T = fun p ↦ F 0 (p.1, clampTime T p.2) +
      ∑' j : ℕ, (F (j + 1) (p.1, clampTime T p.2) - F j (p.1, clampTime T p.2)) := by
    ext p; exact geomTsumLim_apply F T p
  rw [heq]; exact ((hF 0).comp hclamp).add hts

/-- Uniform geometric error bound between `F N` and `geomTsumLim F T` on `ℝ × [0, T]`. -/
theorem abs_sub_geomTsumLim_le {F : ℕ → ℝ × ℝ → ℝ} {T K r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hdiff : ∀ j x t, t ∈ Icc (0 : ℝ) T → |F (j + 1) (x, t) - F j (x, t)| ≤ K * r ^ j)
    (N : ℕ) {x t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    |F N (x, t) - geomTsumLim F T (x, t)| ≤ (K / (1 - r)) * r ^ N := by
  let g : ℕ → ℝ := fun j ↦ F (j + 1) (x, t) - F j (x, t)
  have hg_sum : Summable (fun j ↦ ‖g j‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun j ↦ by simpa [Real.norm_eq_abs] using hdiff j x t ht)
      ((summable_geometric_of_lt_one hr0 hr1).mul_left K)
  have hsplit := hg_sum.of_norm.sum_add_tsum_nat_add N
  have hpart : ∑ j ∈ Finset.range N, g j = F N (x, t) - F 0 (x, t) :=
    Finset.sum_range_sub (fun j ↦ F j (x, t)) N
  have hlim : geomTsumLim F T (x, t) - F N (x, t) = ∑' j : ℕ, g (j + N) := by
    rw [geomTsumLim_apply, clampTime_of_mem_Icc ht]
    change F 0 (x, t) + ∑' j, g j - F N (x, t) = ∑' j, g (j + N); linarith [hsplit, hpart]
  have htail_sum : Summable (fun j ↦ ‖g (j + N)‖) := (summable_nat_add_iff N).mpr hg_sum
  have hle : ‖∑' j : ℕ, g (j + N)‖ ≤ ∑' j : ℕ, (K * r ^ N) * r ^ j := by
    refine le_trans (norm_tsum_le_tsum_norm htail_sum) (Summable.tsum_le_tsum (fun j ↦ ?_)
      htail_sum ((summable_geometric_of_lt_one hr0 hr1).mul_left (K * r ^ N)))
    rw [Real.norm_eq_abs]
    calc |g (j + N)| ≤ K * r ^ (j + N) := hdiff (j + N) x t ht
      _ = (K * r ^ N) * r ^ j := by rw [pow_add]; ring
  rw [abs_sub_comm, hlim, ← Real.norm_eq_abs]
  refine le_trans hle ?_
  rw [tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1, div_eq_mul_inv]; ring_nf; rfl

/-- Pointwise and uniform spatial convergence of `F j (·, t)` to `geomTsumLim F T (·, t)`. -/
theorem tendstoUniformlyOn_geomTsumLim {F : ℕ → ℝ × ℝ → ℝ} {T K r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hdiff : ∀ j x t, t ∈ Icc (0 : ℝ) T → |F (j + 1) (x, t) - F j (x, t)| ≤ K * r ^ j)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) (y : ℝ) :
    TendstoUniformlyOn (fun j z ↦ F j (z, t)) (fun z ↦ geomTsumLim F T (z, t))
      Filter.atTop (uIcc 0 y) := by
  rw [Metric.tendstoUniformlyOn_iff]; intro δ hδ
  let B : ℝ := max 1 (K / (1 - r))
  have hB : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_left 1 _)
  have hev := (Metric.tendsto_nhds.mp (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1))
    (δ / B) (div_pos hδ hB)
  filter_upwards [hev] with j hj z _
  rw [Real.dist_eq, abs_sub_comm]
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg hr0 j)] at hj
  calc |F j (z, t) - geomTsumLim F T (z, t)|
      ≤ (K / (1 - r)) * r ^ j := abs_sub_geomTsumLim_le hr0 hr1 hdiff j ht (x := z)
    _ ≤ B * r ^ j := mul_le_mul_of_nonneg_right (le_max_right 1 _) (pow_nonneg hr0 j)
    _ < B * (δ / B) := mul_lt_mul_of_pos_left hj hB
    _ = δ := mul_div_cancel₀ δ (ne_of_gt hB)

end

end Papers.arxiv_2205_07198
