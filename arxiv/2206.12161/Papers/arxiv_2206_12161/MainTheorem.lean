module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Horatio Boedihardjo, Xi Geng, "On the lack
   of Gaussian tail for rough line integrals along fractional Brownian paths", arXiv:2206.12161,
   https://arxiv.org/abs/2206.12161, DOI: https://doi.org/10.1007/s00440-023-01242-4. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Probability.StochasticProcess.FractionalGraph
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2206_12161.RoughLineIntegral
public import Papers.arxiv_2206_12161.SobolevFunctional

import PaperLib.Probability.GaussianTail.MillsRatio
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Probability.Distributions.Gaussian.Real
import Papers.arxiv_2206_12161.ConditionalVariance
import Papers.arxiv_2206_12161.RoughLineConvergence
import Papers.arxiv_2206_12161.TailEstimates

/-!
# Main Theorem, Remark 1.2, Corollary 1.3, and Non-Vacuity Witness

Formalizes Section 1 (`\label{thm:main}`, `\label{eq:NonDegPhi}`, `\label{eq:MainEst}`, Remark 1.2,
Corollary 1.3, `\label{eq:LineIntSDE}`, uniform ellipticity example, and sharpness of the
Cass–Litterer–Lyons `1 + 2H` exponent) and the final Step 3 assembly of Section 3.3
(`\label{subsec:Step3}`, `\label{eq:S3Pf}`) of Boedihardjo–Geng (`arXiv:2206.12161`),
unconditionally under standard Lean axioms.

## Main declarations

* `nonDegPhi`, `nonDegPhi_iff_exists`: literal non-degeneracy condition `\label{eq:NonDegPhi}`
  and its equivalence with uniform window non-degeneracy for bounded `φ'`.
* `nonDegPhi_of_periodic_nonconstant`, `uniformlyElliptic_sin_spec`: Remark 1.2 (periodic
  non-constant functions satisfy `\label{eq:NonDegPhi}`) and the uniformly elliptic `C_b^∞`
  example `φ(y) = 2 + sin y`.
* `roughLineIntegral_const_ae_eq`, `hasLaw_roughLineIntegral_const`: Section 4 remark showing
  exact Gaussian law for constant `φ`.
* `roughLineIntegral_tail_lower_of_contDiff2`, `roughLineIntegral_tail_lower`,
  `roughLineIntegral_not_gaussian_tail`: Theorem `\label{thm:main}` (`\label{eq:MainEst}`) for all
  `λ > 0` and all `γ > 2H + 1`, and lack of Gaussian tail.
* `roughSDE_tail_lower`, `roughSDE_cll_exponent_optimal`, `roughSDE_counterexample_d_eq_one`:
  Corollary 1.3 for `d ≥ 2, N ≥ 2` with explicit dyadic ODE solutions converging a.s. and in `L^p`,
  optimality of the `1 + 2H` CLL exponent, and the `d = 1` Gaussian-tail counterexample.
* `exists_mainTheorem_witness`: canonical non-vacuity witness on `Fin 2 → ℝ≥0 → ℝ` jointly
  inhabiting all hypotheses of Theorem `\label{thm:main}`.

## Source correspondence (`main.tex`)

* Theorem `\label{thm:main}`, `\label{eq:NonDegPhi}`, `\label{eq:MainEst}` (lines 149–163) and
  Section `\label{subsec:Step3}` (lines 1276–1335): `nonDegPhi`, `nonDegPhi_iff_exists`,
  `roughLineIntegral_tail_lower_of_contDiff2`, `roughLineIntegral_tail_lower`,
  `roughLineIntegral_not_gaussian_tail`.
* Remark 1.2 (lines 165–170) & Section 4 (lines 1356–1360): `nonDegPhi_of_periodic_nonconstant`,
  `roughLineIntegral_const_ae_eq`, `hasLaw_roughLineIntegral_const`.
* Uniformly elliptic example (lines 226–229): `uniformlyElliptic_sin_spec`.
* Corollary 1.3 & `\label{eq:LineIntSDE}` (lines 175–210): `roughSDE_tail_lower`,
  `roughSDE_cll_exponent_optimal`, `roughSDE_counterexample_d_eq_one`.

## Formalization notes

See `Papers/arxiv-2206.12161/README.md` (`## Formalization Notes`) for the `d ≥ 2` dimension
requirement in Corollary 1.3 (`roughSDE_counterexample_d_eq_one`).
-/

public section

namespace Papers.arxiv_2206_12161

open Filter MeasureTheory ProbabilityTheory Set Real
open scoped Topology NNReal ENNReal

/-! ### Section 1: Non-degeneracy `\label{eq:NonDegPhi}`, Remark 1.2, and examples -/

section NonDegAndExamples

/-- The literal non-degeneracy condition `\label{eq:NonDegPhi}` (`main.tex` line 155):
`sup_{r > 0} inf_{x ∈ ℝ} sup_{y ∈ [x, x + r]} |φ'(y)| > 0`. -/
noncomputable def nonDegPhi (φ : ℝ → ℝ) : Prop :=
  0 < ⨆ r : {r : ℝ // 0 < r}, ⨅ x : ℝ, ⨆ y : Set.Icc x (x + r.1), |deriv φ y.1|

/-- Definitional unfolding of `nonDegPhi`. -/
theorem nonDegPhi_def (φ : ℝ → ℝ) :
    nonDegPhi φ ↔
      0 < ⨆ r : {r : ℝ // 0 < r}, ⨅ x : ℝ, ⨆ y : Set.Icc x (x + r.1), |deriv φ y.1| := by
  rfl

/-- Under a global bound `|φ'(y)| ≤ M₁`, the literal supremum-infimum-supremum condition
`\label{eq:NonDegPhi}` is equivalent to the existence of window length `r > 0` and threshold
`η > 0` such that every interval `[x, x + r]` contains a point `y` with `|φ'(y)| ≥ η`. -/
theorem nonDegPhi_iff_exists {φ : ℝ → ℝ} {M₁ : ℝ} (hM₁ : ∀ y : ℝ, |deriv φ y| ≤ M₁) :
    nonDegPhi φ ↔ ∃ r > 0, ∃ η > 0, ∀ x : ℝ, ∃ y ∈ Set.Icc x (x + r), η ≤ |deriv φ y| := by
  have hM₁_nn : 0 ≤ M₁ := (abs_nonneg _).trans (hM₁ 0)
  have hne_Icc (r : {r : ℝ // 0 < r}) (x : ℝ) : Nonempty (Set.Icc x (x + r.1)) :=
    ⟨⟨x, left_mem_Icc.mpr (by linarith [r.2])⟩⟩
  have hbdd_y (r : {r : ℝ // 0 < r}) (x : ℝ) :
      BddAbove (Set.range fun y : Set.Icc x (x + r.1) ↦ |deriv φ y.1|) :=
    ⟨M₁, by rintro _ ⟨y, rfl⟩; exact hM₁ y.1⟩
  have hsup_nonneg (r : {r : ℝ // 0 < r}) (x : ℝ) :
      0 ≤ ⨆ y : Set.Icc x (x + r.1), |deriv φ y.1| := by
    have := hne_Icc r x
    exact le_ciSup_of_le (hbdd_y r x) ⟨x, left_mem_Icc.mpr (by linarith [r.2])⟩ (abs_nonneg _)
  have hsup_le (r : {r : ℝ // 0 < r}) (x : ℝ) :
      (⨆ y : Set.Icc x (x + r.1), |deriv φ y.1|) ≤ M₁ := by
    have := hne_Icc r x
    exact ciSup_le fun y ↦ hM₁ y.1
  have hbdd_x (r : {r : ℝ // 0 < r}) :
      BddBelow (Set.range fun x : ℝ ↦ ⨆ y : Set.Icc x (x + r.1), |deriv φ y.1|) :=
    ⟨0, by rintro _ ⟨x, rfl⟩; exact hsup_nonneg r x⟩
  have hinf_le (r : {r : ℝ // 0 < r}) :
      (⨅ x : ℝ, ⨆ y : Set.Icc x (x + r.1), |deriv φ y.1|) ≤ M₁ :=
    ciInf_le_of_le (hbdd_x r) 0 (hsup_le r 0)
  have hbdd_r : BddAbove (Set.range fun r : {r : ℝ // 0 < r} ↦
      ⨅ x : ℝ, ⨆ y : Set.Icc x (x + r.1), |deriv φ y.1|) :=
    ⟨M₁, by rintro _ ⟨r, rfl⟩; exact hinf_le r⟩
  have : Nonempty {r : ℝ // 0 < r} := ⟨⟨1, one_pos⟩⟩
  rw [nonDegPhi_def]
  constructor
  · intro hpos
    obtain ⟨r, hr⟩ := exists_lt_of_lt_ciSup hpos
    refine ⟨r.1, r.2, (⨅ x : ℝ, ⨆ y : Set.Icc x (x + r.1), |deriv φ y.1|) / 2, half_pos hr,
      fun x ↦ ?_⟩
    have hlt : (⨅ x' : ℝ, ⨆ y : Set.Icc x' (x' + r.1), |deriv φ y.1|) / 2 <
        ⨆ y : Set.Icc x (x + r.1), |deriv φ y.1| :=
      lt_of_lt_of_le (half_lt_self hr) (ciInf_le (hbdd_x r) x)
    have := hne_Icc r x
    obtain ⟨y, hy⟩ := exists_lt_of_lt_ciSup hlt
    exact ⟨y.1, y.2, hy.le⟩
  · rintro ⟨r, hr, η, hη, hwin⟩
    have hinf_ge : η ≤ ⨅ x : ℝ, ⨆ y : Set.Icc x (x + r), |deriv φ y.1| := by
      refine le_ciInf fun x ↦ ?_
      obtain ⟨y, hy, hge⟩ := hwin x
      exact le_ciSup_of_le (hbdd_y ⟨r, hr⟩ x) ⟨y, hy⟩ hge
    exact lt_of_lt_of_le hη (le_ciSup_of_le hbdd_r ⟨r, hr⟩ hinf_ge)

private lemma periodic_deriv {φ : ℝ → ℝ} {T : ℝ} (hper : Function.Periodic φ T) :
    Function.Periodic (deriv φ) T := fun x ↦ by
  have heq : (fun y ↦ φ (y + T)) = φ := funext hper
  have h1 : deriv (fun y ↦ φ (y + T)) x = deriv φ (x + T) := deriv_comp_add_const φ T x
  rw [← h1, heq]

/-- **Remark 1.2 (`main.tex` lines 165–170 & Section 4 line 1357)**: every non-constant periodic
`C¹` function `φ : ℝ → ℝ` has bounded derivative and satisfies `\label{eq:NonDegPhi}`. -/
theorem nonDegPhi_of_periodic_nonconstant {φ : ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hφ : ContDiff ℝ 1 φ) (hper : Function.Periodic φ T) (hnc : ∃ a b : ℝ, φ a ≠ φ b) :
    (∃ M₁ : ℝ, ∀ y : ℝ, |deriv φ y| ≤ M₁) ∧ nonDegPhi φ := by
  have hd_cont : Continuous (deriv φ) := hφ.continuous_deriv le_rfl
  have hd_per : Function.Periodic (deriv φ) T := periodic_deriv hper
  have hbdd : ∃ M₁ : ℝ, ∀ y : ℝ, |deriv φ y| ≤ M₁ := by
    obtain ⟨M₁, hM₁⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hd_cont.continuousOn (s := Set.Icc (0 : ℝ) T))
    refine ⟨M₁, fun y ↦ ?_⟩
    set k : ℤ := ⌊y / T⌋
    set z : ℝ := y - (k : ℝ) * T
    have hz : z ∈ Set.Icc (0 : ℝ) T := by
      refine ⟨?_, ?_⟩
      · have h1 : (k : ℝ) ≤ y / T := Int.floor_le (y / T)
        have h2 := mul_le_mul_of_nonneg_right h1 hT.le
        rw [div_mul_cancel₀ _ hT.ne'] at h2
        linarith
      · have h1 : y / T < (k : ℝ) + 1 := Int.lt_floor_add_one (y / T)
        have h2 := mul_lt_mul_of_pos_right h1 hT
        rw [div_mul_cancel₀ _ hT.ne'] at h2
        linarith
    have hy_eq : deriv φ y = deriv φ z := by
      have hsum : z + (k : ℝ) * T = y := by ring
      rw [← hsum, hd_per.int_mul k z]
    rw [hy_eq]
    simpa [Real.norm_eq_abs] using hM₁ z hz
  obtain ⟨M₁, hM₁⟩ := hbdd
  refine ⟨⟨M₁, hM₁⟩, (nonDegPhi_iff_exists hM₁).mpr ?_⟩
  obtain ⟨a, b, hab⟩ := hnc
  have hex : ∃ y₀ : ℝ, deriv φ y₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    have hconst : φ a = φ b :=
      is_const_of_deriv_eq_zero (hφ.differentiable one_ne_zero) hall a b
    exact hab hconst
  obtain ⟨y₀, hy₀⟩ := hex
  refine ⟨T, hT, |deriv φ y₀|, abs_pos.mpr hy₀, fun x ↦ ?_⟩
  set k : ℤ := ⌈(x - y₀) / T⌉
  refine ⟨y₀ + (k : ℝ) * T, ⟨?_, ?_⟩, ?_⟩
  · have h1 : (x - y₀) / T ≤ (k : ℝ) := Int.le_ceil _
    have h2 := mul_le_mul_of_nonneg_right h1 hT.le
    rw [div_mul_cancel₀ _ hT.ne'] at h2
    linarith
  · have h1 : (k : ℝ) < (x - y₀) / T + 1 := Int.ceil_lt_add_one _
    have h2 := mul_lt_mul_of_pos_right h1 hT
    rw [add_mul, div_mul_cancel₀ _ hT.ne', one_mul] at h2
    linarith
  · rw [hd_per.int_mul k y₀]

/-- **Uniformly elliptic `C_b^∞` example (`main.tex` lines 226–229)**: for any shift `c : ℝ`,
`φ(y) = 2 + sin (c + y)` is `C_b^∞` with uniform derivative bounds, strictly bounded below by `1`
(so the SDE diffusion matrix `diag(1, φ)` is uniformly positive definite with `C_b^∞` inverse), and
satisfies `\label{eq:NonDegPhi}`. -/
theorem uniformlyElliptic_sin_spec (c : ℝ) :
    let φ : ℝ → ℝ := fun y ↦ 2 + Real.sin (c + y)
    ContDiff ℝ ⊤ φ ∧
    (∀ n : ℕ, ∃ B : ℝ, ∀ y : ℝ, |iteratedDeriv n φ y| ≤ B) ∧
    (∀ y : ℝ, 1 ≤ φ y) ∧
    nonDegPhi φ := by
  intro φ
  have hcd : ContDiff ℝ ⊤ φ :=
    contDiff_const.add (Real.contDiff_sin.comp (contDiff_const.add contDiff_id))
  have hbdd : ∀ n : ℕ, ∃ B : ℝ, ∀ y : ℝ, |iteratedDeriv n φ y| ≤ B := fun n ↦ by
    cases n with
    | zero =>
      refine ⟨3, fun y ↦ ?_⟩
      rw [iteratedDeriv_zero]
      have h1 := Real.abs_sin_le_one (c + y)
      rw [abs_le] at h1 ⊢
      constructor <;> linarith
    | succ k =>
      refine ⟨1, fun y ↦ ?_⟩
      have hdφ : deriv φ = fun z ↦ Real.cos (z + c) := by
        funext z
        have h1 : HasDerivAt (fun t ↦ 2 + Real.sin (c + t)) (Real.cos (c + z)) z := by
          have ha : HasDerivAt (fun t : ℝ ↦ c + t) 1 z := by
            simpa using (hasDerivAt_id z).const_add c
          simpa using ((Real.hasDerivAt_sin (c + z)).comp z ha).const_add 2
        rw [h1.deriv, add_comm]
      rw [iteratedDeriv_succ', hdφ]
      have hshift : iteratedDeriv k (fun z ↦ Real.cos (z + c)) y =
          iteratedDeriv k Real.cos (y + c) :=
        congrFun (iteratedDeriv_comp_add_const k Real.cos c) y
      rw [hshift]
      have hsin_cos : ∀ m : ℕ, ∀ z : ℝ,
          |iteratedDeriv m Real.sin z| ≤ 1 ∧ |iteratedDeriv m Real.cos z| ≤ 1 := fun m ↦ by
        induction m with
        | zero =>
          intro z; simp [Real.abs_sin_le_one, Real.abs_cos_le_one]
        | succ j ih =>
          intro z
          constructor
          · rw [iteratedDeriv_succ', Real.deriv_sin]
            exact (ih z).2
          · rw [iteratedDeriv_succ',
              show deriv Real.cos = fun t ↦ -Real.sin t from funext fun _ ↦ Real.deriv_cos]
            have hneg : iteratedDeriv j (fun t ↦ -Real.sin t) z = -iteratedDeriv j Real.sin z :=
              iteratedDeriv_neg j Real.sin z
            rw [hneg, abs_neg]
            exact (ih z).1
      exact (hsin_cos k (y + c)).2
  have hell : ∀ y : ℝ, 1 ≤ φ y := fun y ↦ by
    dsimp only [φ]; linarith [Real.neg_one_le_sin (c + y)]
  have hper : Function.Periodic φ (2 * Real.pi) := fun y ↦ by
    dsimp only [φ]; rw [← add_assoc, Real.sin_add_two_pi]
  have hnc : ∃ a b : ℝ, φ a ≠ φ b := by
    refine ⟨-c, Real.pi / 2 - c, ?_⟩
    dsimp only [φ]
    rw [show c + -c = 0 by ring, show c + (Real.pi / 2 - c) = Real.pi / 2 by ring,
      Real.sin_zero, Real.sin_pi_div_two]
    norm_num
  exact ⟨hcd, hbdd, hell,
    (nonDegPhi_of_periodic_nonconstant Real.two_pi_pos (hcd.of_le (by norm_num)) hper hnc).2⟩

/-- **Section 4 remark (`main.tex` line 1359)**: for a constant integrand `φ = const c`, the rough
line integral `∫_0^1 c dY_t` equals `c * Y_1` almost surely. -/
theorem roughLineIntegral_const_ae_eq {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {H c : ℝ} (hH0 : 0 < H) {X Y : ℝ≥0 → Ω → ℝ} (hY : IsFractionalBrownianMotion H Y P) :
    roughLineIntegral (fun _ ↦ c) X Y =ᵐ[P] fun ω ↦ c * Y 1 ω := by
  have hcell (m : ℕ) (j : Fin (2 ^ m)) :
      FbmSobolevSpace.dyadicCellAvg (fun _ ↦ c) m j = c := by
    rw [FbmSobolevSpace.dyadicCellAvg_def, MeasureTheory.setIntegral_const, smul_eq_mul,
      Measure.real, Real.volume_Ioc]
    have h2m : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
    have hdiff : ((j.1 + 1 : ℕ) : ℝ) / (2 : ℝ) ^ m - (j.1 : ℝ) / (2 : ℝ) ^ m =
        ((2 : ℝ) ^ m)⁻¹ := by
      push_cast; field_simp [h2m.ne']; ring
    rw [hdiff, ENNReal.toReal_ofReal (by positivity), mul_inv_cancel_left₀ h2m.ne']
  have hstep (m : ℕ) (ω : Ω) : dyadicRoughLineIntegral (fun _ ↦ c) X Y m ω =
      c * (Y 1 ω - Y 0 ω) := by
    rw [dyadicRoughLineIntegral_def, dyadicBilinearIntegral_def]
    simp_rw [hcell, ← Finset.mul_sum]
    congr 1
    have htel : ∀ N : ℕ, ∑ j : Fin N,
        (Y (⟨((j.1 + 1 : ℕ) : ℝ) / (2 : ℝ) ^ m, by positivity⟩ : ℝ≥0) ω -
          Y (⟨(j.1 : ℝ) / (2 : ℝ) ^ m, by positivity⟩ : ℝ≥0) ω) =
        Y (⟨(N : ℝ) / (2 : ℝ) ^ m, by positivity⟩ : ℝ≥0) ω - Y 0 ω := fun N ↦ by
      induction N with
      | zero =>
        rw [Finset.univ_eq_empty, Finset.sum_empty]
        have h0 : (⟨((0 : ℕ) : ℝ) / (2 : ℝ) ^ m, by positivity⟩ : ℝ≥0) = (0 : ℝ≥0) := by
          ext; simp
        rw [h0]
        exact (sub_self _).symm
      | succ k ih =>
        rw [Fin.sum_univ_castSucc]
        simp only [Fin.val_castSucc, Fin.val_last]
        rw [ih]
        ring
    have hN := htel (2 ^ m)
    have h2m : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
    have h1 : (⟨((2 ^ m : ℕ) : ℝ) / (2 : ℝ) ^ m, by positivity⟩ : ℝ≥0) = 1 :=
      NNReal.eq (by push_cast; exact div_self h2m.ne')
    rw [h1] at hN
    exact hN
  filter_upwards [hY.eval_zero_ae_eq_zero hH0] with ω hY0
  rw [roughLineIntegral_def]
  have hconst : (fun m ↦ dyadicRoughLineIntegral (fun _ ↦ c) X Y m ω) =
      fun _ ↦ c * Y 1 ω := funext fun m ↦ by rw [hstep m ω, hY0, sub_zero]
  rw [hconst]
  exact tendsto_const_nhds.limUnder_eq

/-- For a constant integrand `φ = const c`, the rough line integral has exact centered Gaussian law
`gaussianReal 0 (c ^ 2).toNNReal` (hence possesses Gaussian tail). -/
theorem hasLaw_roughLineIntegral_const {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {H c : ℝ} (hH0 : 0 < H) {X Y : ℝ≥0 → Ω → ℝ} (hY : IsFractionalBrownianMotion H Y P) :
    HasLaw (roughLineIntegral (fun _ ↦ c) X Y) (gaussianReal 0 (c ^ 2).toNNReal) P := by
  have hY1 : HasLaw (Y 1) (gaussianReal 0 1) P := by
    simpa [Real.one_rpow] using hY.hasLaw_eval hH0.ne' 1
  have hmul : HasLaw (fun ω ↦ c * Y 1 ω) (gaussianReal 0 (c ^ 2).toNNReal) P :=
    { aemeasurable := (measurable_const_mul c).comp_aemeasurable hY1.aemeasurable
      map_eq := by
        rw [show (fun ω ↦ c * Y 1 ω) = (c * ·) ∘ Y 1 from rfl,
          ← AEMeasurable.map_map_of_aemeasurable (measurable_const_mul c).aemeasurable
            hY1.aemeasurable,
          hY1.map_eq, gaussianReal_map_const_mul c]
        congr 1
        · ring
        · ext; simp [Real.coe_toNNReal _ (sq_nonneg c)] }
  exact hmul.congr (roughLineIntegral_const_ae_eq hH0 hY)

end NonDegAndExamples

/-! ### Section 2: Main Theorem (`\label{thm:main}`, `\label{eq:MainEst}`) -/

section MainTheoremSection

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- Sharp `C_b^2` version of Theorem `\label{thm:main}` (`\label{eq:MainEst}`, Section 3.3 Step 3):
for a two-dimensional fractional Brownian motion `(X, Y)` with Hurst parameter `H ∈ (1 / 4, 1 / 2)`,
a `C²` function `φ` with uniformly bounded value and first two derivatives satisfying uniform
non-degeneracy of `φ'`, and any `γ > 2H + 1`, there exist `C₁ > 0` and `C₂ > 0` such that
`C₁ * exp (-C₂ * λ^γ) ≤ P(|∫_0^1 φ(X_t) dY_t| > λ)` for every `λ > 0`. -/
theorem roughLineIntegral_tail_lower_of_contDiff2
    {H M₀ M₁ M₂ r η γ : ℝ} (hH0 : 1 / 4 < H) (hH1 : H < 1 / 2)
    (hγ : 2 * H + 1 < γ)
    {X Y : ℝ≥0 → Ω → ℝ} (hX : IsFractionalBrownianMotion H X P)
    (hY : IsFractionalBrownianMotion H Y P)
    (hXm : ∀ t : ℝ≥0, Measurable (X t)) (hYm : ∀ t : ℝ≥0, Measurable (Y t))
    (hXY : IndepFun (fun ω (t : ℝ≥0) ↦ X t ω) (fun ω (t : ℝ≥0) ↦ Y t ω) P)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ)
    (hM₀ : ∀ y : ℝ, |φ y| ≤ M₀) (hM₁ : ∀ y : ℝ, |deriv φ y| ≤ M₁)
    (hM₂ : ∀ y : ℝ, |deriv (deriv φ) y| ≤ M₂)
    (hr : 0 < r) (hη : 0 < η)
    (hnondeg : ∀ x : ℝ, ∃ y ∈ Set.Icc x (x + r), η ≤ |deriv φ y|) :
    ∃ C₁ > 0, ∃ C₂ > 0, ∀ lam : ℝ, 0 < lam →
      C₁ * Real.exp (-C₂ * lam ^ γ) ≤
        P.real {ω | lam < |roughLineIntegral φ X Y ω|} := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  have hH_pos : 0 < H := by linarith
  have h12H : 0 < 1 - 2 * H := by linarith
  obtain ⟨α, hα0, _, hα_le⟩ :=
    exists_alpha_weibull_exponent_le hH_pos hH1 (show 1 + 2 * H < γ by linarith)
  have hα_pos : 0 < α := by linarith
  have hden : 0 < 1 + 2 * α - 2 * H := by linarith
  obtain ⟨Cg₁, hCg₁, Cg₂, hCg₂, hstep1⟩ :=
    roughLineIntegral_tail_ge_exp_condVar_tail hH0 hH1 hX hY hXm hYm hXY hφ hM₀ hM₁ hM₂
  obtain ⟨Cv₁, hCv₁, Cv₂, hCv₂, r₀, hr₀, hstep2⟩ :=
    sobolevVarFunctional_tail_lower hH0 hH1 hα0 hX hφ hM₀ hM₁ hM₂ hr hη hnondeg
  obtain ⟨K, hK, hopt⟩ := weibull_tail_optimization hH1 hα_pos hCg₂ hCv₂
  set A : ℝ := Cg₂ * (1 - 2 * H) / (2 * α * Cv₂)
  have hA : 0 < A := by positivity
  set p : ℝ := (1 - 2 * H) / (1 + 2 * α - 2 * H)
  have hp : 0 < p := div_pos h12H hden
  set rStar : ℝ → ℝ := fun lam ↦
    (Cg₂ * (1 - 2 * H) * lam ^ 2 / (2 * α * Cv₂)) ^ p
  have hrStar_pos : ∀ lam > 0, 0 < rStar lam := fun lam hlam ↦
    Real.rpow_pos_of_pos (by positivity) p
  set lam₁ : ℝ := max 1 (Real.sqrt (r₀ ^ p⁻¹ / A))
  have hlam₁_ge1 : 1 ≤ lam₁ := le_max_left _ _
  have hlam₁_pos : 0 < lam₁ := lt_of_lt_of_le zero_lt_one hlam₁_ge1
  have hrStar_ge : ∀ lam : ℝ, lam₁ ≤ lam → r₀ ≤ rStar lam := fun lam hlam ↦ by
    have hlam_pos : 0 < lam := lt_of_lt_of_le hlam₁_pos hlam
    have hsq : r₀ ^ p⁻¹ / A ≤ lam ^ 2 := by
      have h1 : Real.sqrt (r₀ ^ p⁻¹ / A) ≤ lam := (le_max_right _ _).trans hlam
      have h2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
      rwa [Real.sq_sqrt (div_nonneg (Real.rpow_nonneg hr₀.le _) hA.le)] at h2
    have hbase : r₀ ^ p⁻¹ ≤ Cg₂ * (1 - 2 * H) * lam ^ 2 / (2 * α * Cv₂) := by
      have hmul := mul_le_mul_of_nonneg_left hsq hA.le
      rw [mul_div_cancel₀ _ hA.ne'] at hmul
      exact hmul.trans_eq (by dsimp only [A]; ring)
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hr₀.le _) hbase hp.le
    rwa [← Real.rpow_mul hr₀.le, inv_mul_cancel₀ hp.ne', Real.rpow_one] at hpow
  -- Large-`lam` estimate (`lam ≥ lam₁`) from Step 1 + Step 2 + Step 3 optimization.
  have hlarge : ∀ lam : ℝ, lam₁ ≤ lam →
      (Cg₁ * Cv₁) * Real.exp (-K * lam ^ γ) ≤
        P.real {ω | lam < |roughLineIntegral φ X Y ω|} := fun lam hlam ↦ by
    have hlam1 : 1 ≤ lam := hlam₁_ge1.trans hlam
    have hlam_pos : 0 < lam := lt_of_lt_of_le zero_lt_one hlam1
    set r : ℝ := rStar lam
    have hr_pos : 0 < r := hrStar_pos lam hlam_pos
    have hr_ge : r₀ ≤ r := hrStar_ge lam hlam
    have h1 := hstep1 lam hlam_pos r hr_pos
    have h2 := hstep2 r hr_ge
    have hopt_lam := hopt lam hlam_pos
    have hpow_le : lam ^ (4 * α / (1 + 2 * α - 2 * H)) ≤ lam ^ γ :=
      Real.rpow_le_rpow_of_exponent_le hlam1 hα_le
    have hexp_eq :
        Real.exp (-Cg₂ * lam ^ 2 / r) * Real.exp (-Cv₂ * r ^ (2 * α / (1 - 2 * H))) =
          Real.exp (-K * lam ^ (4 * α / (1 + 2 * α - 2 * H))) := by
      rw [← Real.exp_add]
      congr 1
      have harg : Cg₂ * lam ^ 2 / r + Cv₂ * r ^ (2 * α / (1 - 2 * H)) =
          K * lam ^ (4 * α / (1 + 2 * α - 2 * H)) := hopt_lam
      linarith [show -Cg₂ * lam ^ 2 / r = -(Cg₂ * lam ^ 2 / r) by ring]
    calc (Cg₁ * Cv₁) * Real.exp (-K * lam ^ γ)
        ≤ (Cg₁ * Cv₁) * Real.exp (-K * lam ^ (4 * α / (1 + 2 * α - 2 * H))) := by
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
          nlinarith
      _ = Cg₁ * Real.exp (-Cg₂ * lam ^ 2 / r) *
            (Cv₁ * Real.exp (-Cv₂ * r ^ (2 * α / (1 - 2 * H)))) := by
          rw [← hexp_eq]; ring
      _ ≤ Cg₁ * Real.exp (-Cg₂ * lam ^ 2 / r) *
            P.real {ω | r < sobolevVarFunctional H φ (fun t ↦ X t.toNNReal ω)} :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ ≤ P.real {ω | lam < |roughLineIntegral φ X Y ω|} := h1
  -- Extend from `lam ≥ lam₁` to all `lam > 0` by monotonicity of tail probabilities.
  set C₁ : ℝ := (Cg₁ * Cv₁) * Real.exp (-K * lam₁ ^ γ)
  have hC₁ : 0 < C₁ := by positivity
  refine ⟨C₁, hC₁, K, hK, fun lam hlam ↦ ?_⟩
  by_cases hge : lam₁ ≤ lam
  · have hexp_le1 : Real.exp (-K * lam₁ ^ γ) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [Real.rpow_nonneg hlam₁_pos.le γ])
    have hC_le : C₁ ≤ Cg₁ * Cv₁ := by
      dsimp only [C₁]
      exact mul_le_of_le_one_right (by positivity) hexp_le1
    exact (mul_le_mul_of_nonneg_right hC_le (Real.exp_pos _).le).trans (hlarge lam hge)
  · push Not at hge
    have hexp_le1 : Real.exp (-K * lam ^ γ) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [Real.rpow_nonneg hlam.le γ])
    have hsub : {ω | lam₁ < |roughLineIntegral φ X Y ω|} ⊆
        {ω | lam < |roughLineIntegral φ X Y ω|} := fun ω hω ↦ hge.trans hω
    calc C₁ * Real.exp (-K * lam ^ γ)
        ≤ C₁ := mul_le_of_le_one_right hC₁.le hexp_le1
      _ ≤ P.real {ω | lam₁ < |roughLineIntegral φ X Y ω|} := hlarge lam₁ le_rfl
      _ ≤ P.real {ω | lam < |roughLineIntegral φ X Y ω|} := measureReal_mono hsub

/-- **Theorem 1.1 (`\label{thm:main}`, `\label{eq:NonDegPhi}`, `\label{eq:MainEst}`)**:
let `(X, Y)` be a two-dimensional fractional Brownian motion with Hurst parameter
`H ∈ (1 / 4, 1 / 2)`, and let `φ : ℝ → ℝ` be a `C_b^∞` function satisfying `\label{eq:NonDegPhi}`.
Then for every `γ > 2H + 1`, there exist `C₁ > 0` and `C₂ > 0` such that
`P(|∫_0^1 φ(X_t) dY_t| > λ) ≥ C₁ exp(-C₂ λ^γ)` for all `λ > 0`. -/
theorem roughLineIntegral_tail_lower
    {H γ : ℝ} (hH0 : 1 / 4 < H) (hH1 : H < 1 / 2) (hγ : 2 * H + 1 < γ)
    {X Y : ℝ≥0 → Ω → ℝ} (hX : IsFractionalBrownianMotion H X P)
    (hY : IsFractionalBrownianMotion H Y P)
    (hXm : ∀ t : ℝ≥0, Measurable (X t)) (hYm : ∀ t : ℝ≥0, Measurable (Y t))
    (hXY : IndepFun (fun ω (t : ℝ≥0) ↦ X t ω) (fun ω (t : ℝ≥0) ↦ Y t ω) P)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ⊤ φ)
    (hφ_bdd : ∀ n : ℕ, ∃ B : ℝ, ∀ y : ℝ, |iteratedDeriv n φ y| ≤ B)
    (hnondeg : nonDegPhi φ) :
    ∃ C₁ > 0, ∃ C₂ > 0, ∀ lam : ℝ, 0 < lam →
      C₁ * Real.exp (-C₂ * lam ^ γ) ≤
        P.real {ω | lam < |roughLineIntegral φ X Y ω|} := by
  obtain ⟨M₀, hM₀⟩ := hφ_bdd 0
  obtain ⟨M₁, hM₁⟩ := hφ_bdd 1
  obtain ⟨M₂, hM₂⟩ := hφ_bdd 2
  simp only [iteratedDeriv_zero] at hM₀
  simp only [iteratedDeriv_one] at hM₁
  have hM₂' : ∀ y : ℝ, |deriv (deriv φ) y| ≤ M₂ := fun y ↦ by
    simpa [iteratedDeriv_succ, iteratedDeriv_one] using hM₂ y
  obtain ⟨r, hr, η, hη, hwin⟩ := (nonDegPhi_iff_exists hM₁).mp hnondeg
  exact roughLineIntegral_tail_lower_of_contDiff2 hH0 hH1 hγ hX hY hXm hYm hXY
    (hφ.of_le (by norm_num)) hM₀ hM₁ hM₂' hr hη hwin

/-- Helper: a Weibull lower bound `C₁ exp(-C₂ λ^γ)` for `γ < δ` rules out any upper bound
`D₁ exp(-D₂ λ^δ)` for all `λ > 0`. -/
private lemma not_exp_tail_upper_of_weibull_lower {f : ℝ → ℝ} {γ δ C₁ C₂ : ℝ}
    (hγ0 : 0 < γ) (hγδ : γ < δ) (hC₁ : 0 < C₁) (hC₂ : 0 < C₂)
    (hlow : ∀ lam > 0, C₁ * Real.exp (-C₂ * lam ^ γ) ≤ f lam) :
    ¬∃ D₁ > 0, ∃ D₂ > 0, ∀ lam > 0, f lam ≤ D₁ * Real.exp (-D₂ * lam ^ δ) := by
  rintro ⟨D₁, hD₁, D₂, hD₂, hupp⟩
  have hdiff : 0 < δ - γ := sub_pos.mpr hγδ
  set R : ℝ := max 0 (Real.log (D₁ / C₁))
  set B : ℝ := max (2 * C₂ / D₂) (2 * R / D₂)
  set lam : ℝ := max 1 ((B + 1) ^ (1 / (δ - γ)))
  have hlam1 : 1 ≤ lam := le_max_left _ _
  have hlam0 : 0 < lam := lt_of_lt_of_le zero_lt_one hlam1
  have hlam_diff : B + 1 ≤ lam ^ (δ - γ) := by
    have h1 : (B + 1) ^ (1 / (δ - γ)) ≤ lam := le_max_right _ _
    have hB1 : 0 ≤ B + 1 := by
      have : 0 ≤ B := le_trans (by positivity) (le_max_left _ _)
      linarith
    have h2 := Real.rpow_le_rpow (Real.rpow_nonneg hB1 _) h1 hdiff.le
    rwa [← Real.rpow_mul hB1, one_div_mul_cancel hdiff.ne', Real.rpow_one] at h2
  have hlam_γ_ge1 : 1 ≤ lam ^ γ := Real.one_le_rpow hlam1 hγ0.le
  have hlam_δ : lam ^ δ = lam ^ γ * lam ^ (δ - γ) := by
    rw [← Real.rpow_add hlam0]; congr 1; ring
  have h1 : 2 * C₂ / D₂ ≤ B := le_max_left _ _
  have h2 : 2 * R / D₂ ≤ B := le_max_right _ _
  have hD₂B : 2 * C₂ ≤ D₂ * B := (div_le_iff₀ hD₂).mp h1 |>.trans_eq (mul_comm _ _)
  have hD₂R : 2 * R ≤ D₂ * B := (div_le_iff₀ hD₂).mp h2 |>.trans_eq (mul_comm _ _)
  have hbig : C₂ * lam ^ γ + R < D₂ * lam ^ δ := by
    have hmul : D₂ * (B + 1) ≤ D₂ * lam ^ (δ - γ) := mul_le_mul_of_nonneg_left hlam_diff hD₂.le
    have hDB1 : C₂ + R < D₂ * (B + 1) := by linarith
    have hmulγ : (C₂ + R) * lam ^ γ < (D₂ * lam ^ (δ - γ)) * lam ^ γ :=
      mul_lt_mul_of_pos_right (lt_of_lt_of_le hDB1 hmul) (by positivity)
    have hR_le : R ≤ R * lam ^ γ := le_mul_of_one_le_right (le_max_left _ _) hlam_γ_ge1
    rw [hlam_δ]
    linarith
  have hineq := (hlow lam hlam0).trans (hupp lam hlam0)
  have hdiv : Real.exp (D₂ * lam ^ δ - C₂ * lam ^ γ) ≤ D₁ / C₁ := by
    have h3 : C₁ * Real.exp (-C₂ * lam ^ γ) * Real.exp (D₂ * lam ^ δ) ≤ D₁ := by
      have h4 := mul_le_mul_of_nonneg_right hineq (Real.exp_pos (D₂ * lam ^ δ)).le
      have h5 : D₁ * Real.exp (-D₂ * lam ^ δ) * Real.exp (D₂ * lam ^ δ) = D₁ := by
        rw [mul_assoc, ← Real.exp_add]; simp
      linarith
    have h6 : Real.exp (D₂ * lam ^ δ - C₂ * lam ^ γ) =
        Real.exp (-C₂ * lam ^ γ) * Real.exp (D₂ * lam ^ δ) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [h6]
    exact (le_div_iff₀ hC₁).mpr (by linarith)
  have hlog : D₂ * lam ^ δ - C₂ * lam ^ γ ≤ Real.log (D₁ / C₁) := by
    rw [← Real.log_exp (D₂ * lam ^ δ - C₂ * lam ^ γ)]
    exact Real.log_le_log (Real.exp_pos _) hdiv
  linarith [le_max_right (0 : ℝ) (Real.log (D₁ / C₁))]

/-- **Lack of Gaussian tail**: under the hypotheses of Theorem `\label{thm:main}`, the rough line
integral `∫_0^1 φ(X_t) dY_t` does not admit any Gaussian upper tail bound `C₁ exp(-C₂ λ²)` for
`λ > 0`. -/
theorem roughLineIntegral_not_gaussian_tail
    {H : ℝ} (hH0 : 1 / 4 < H) (hH1 : H < 1 / 2)
    {X Y : ℝ≥0 → Ω → ℝ} (hX : IsFractionalBrownianMotion H X P)
    (hY : IsFractionalBrownianMotion H Y P)
    (hXm : ∀ t : ℝ≥0, Measurable (X t)) (hYm : ∀ t : ℝ≥0, Measurable (Y t))
    (hXY : IndepFun (fun ω (t : ℝ≥0) ↦ X t ω) (fun ω (t : ℝ≥0) ↦ Y t ω) P)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ⊤ φ)
    (hφ_bdd : ∀ n : ℕ, ∃ B : ℝ, ∀ y : ℝ, |iteratedDeriv n φ y| ≤ B)
    (hnondeg : nonDegPhi φ) :
    ¬∃ D₁ > 0, ∃ D₂ > 0, ∀ lam : ℝ, 0 < lam →
      P.real {ω | lam < |roughLineIntegral φ X Y ω|} ≤ D₁ * Real.exp (-D₂ * lam ^ (2 : ℝ)) := by
  set γ : ℝ := (2 * H + 1 + 2) / 2
  have hγ_low : 2 * H + 1 < γ := by dsimp only [γ]; linarith
  have hγ_high : γ < 2 := by dsimp only [γ]; linarith
  obtain ⟨C₁, hC₁, C₂, hC₂, hlow⟩ :=
    roughLineIntegral_tail_lower hH0 hH1 hγ_low hX hY hXm hYm hXY hφ hφ_bdd hnondeg
  exact not_exp_tail_upper_of_weibull_lower (by linarith) hγ_high hC₁ hC₂ hlow

end MainTheoremSection

/-! ### Section 3: Corollary 1.3 (`\label{eq:LineIntSDE}`), CLL sharpness, `d = 1` counterexample -/

section CorollarySDE

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- Explicit `C_b^∞` vector fields `(V_α)_{α=1}^d` in `ℝ^N` (`d ≥ 2, N ≥ 2`) realizing the
uniformly elliptic rough line integral SDE `\label{eq:LineIntSDE}` (`main.tex` lines 175–186) in
the first two coordinates with `φ(w) = 2 + sin w`. -/
noncomputable def lineIntSDEVectorFields {d N : ℕ} (hd : 2 ≤ d) (hN : 2 ≤ N)
    (α : Fin d) (u : EuclideanSpace ℝ (Fin N)) : EuclideanSpace ℝ (Fin N) :=
  if α = ⟨0, by omega⟩ then EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ)
  else if α = ⟨1, by omega⟩ then
    (2 + Real.sin (u ⟨0, by omega⟩)) • EuclideanSpace.single ⟨1, by omega⟩ (1 : ℝ)
  else 0

/-- Definitional unfolding of `lineIntSDEVectorFields`. -/
theorem lineIntSDEVectorFields_def {d N : ℕ} (hd : 2 ≤ d) (hN : 2 ≤ N)
    (α : Fin d) (u : EuclideanSpace ℝ (Fin N)) :
    lineIntSDEVectorFields hd hN α u =
      if α = ⟨0, by omega⟩ then EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ)
      else if α = ⟨1, by omega⟩ then
        (2 + Real.sin (u ⟨0, by omega⟩)) • EuclideanSpace.single ⟨1, by omega⟩ (1 : ℝ)
      else 0 := by
  rfl

/-- Every vector field in `lineIntSDEVectorFields` is `C_b^∞` on `ℝ^N`: smooth of class `C^∞` with
uniformly bounded `iteratedFDeriv` of every order `n : ℕ`. -/
theorem lineIntSDEVectorFields_contDiff_bounded {d N : ℕ} (hd : 2 ≤ d) (hN : 2 ≤ N) (α : Fin d) :
    ContDiff ℝ ⊤ (lineIntSDEVectorFields hd hN α) ∧
      ∀ n : ℕ, ∃ M : ℝ, ∀ u : EuclideanSpace ℝ (Fin N),
        ‖iteratedFDeriv ℝ n (lineIntSDEVectorFields hd hN α) u‖ ≤ M := by
  let heval_clm : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ :=
    EuclideanSpace.proj (⟨0, by omega⟩ : Fin N)
  have hproj_norm : ‖heval_clm‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ ?_
    simpa [heval_clm, Real.norm_eq_abs] using PiLp.norm_apply_le u ⟨0, by omega⟩
  rw [show lineIntSDEVectorFields hd hN α = fun u ↦ lineIntSDEVectorFields hd hN α u from rfl]
  simp_rw [lineIntSDEVectorFields_def]
  split_ifs with h0 h1
  · refine ⟨contDiff_const, fun n ↦ ?_⟩
    cases n with
    | zero =>
      refine ⟨1, fun u ↦ ?_⟩
      simp [norm_iteratedFDeriv_zero, PiLp.norm_single]
    | succ k =>
      refine ⟨0, fun u ↦ ?_⟩
      simp [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k)]
  · let φ : ℝ → ℝ := fun y ↦ 2 + Real.sin y
    let e₁ : EuclideanSpace ℝ (Fin N) := EuclideanSpace.single ⟨1, by omega⟩ (1 : ℝ)
    have he₁_norm : ‖e₁‖ = 1 := by simp [e₁, PiLp.norm_single]
    have hφ_spec := uniformlyElliptic_sin_spec 0
    have hφ_cd : ContDiff ℝ ⊤ φ := by simpa [φ] using hφ_spec.1
    have hφ_bdd : ∀ n : ℕ, ∃ B : ℝ, ∀ y : ℝ, |iteratedDeriv n φ y| ≤ B := by
      simpa [φ] using hφ_spec.2.1
    have hcd : ContDiff ℝ ⊤ (fun u : EuclideanSpace ℝ (Fin N) ↦ φ (heval_clm u) • e₁) :=
      (hφ_cd.comp heval_clm.contDiff).smul contDiff_const
    refine ⟨hcd, fun n ↦ ?_⟩
    obtain ⟨B, hB⟩ := hφ_bdd n
    have hB_nn : 0 ≤ B := (abs_nonneg _).trans (hB 0)
    refine ⟨B, fun u ↦ ?_⟩
    have hcomp : (fun v : EuclideanSpace ℝ (Fin N) ↦ φ (heval_clm v) • e₁) =
        (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) e₁) ∘ (φ ∘ heval_clm) := by
      funext v; simp
    have h1 : iteratedFDeriv ℝ n (fun v ↦ φ (heval_clm v) • e₁) u =
        (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) e₁).compContinuousMultilinearMap
          (iteratedFDeriv ℝ n (φ ∘ heval_clm) u) := by
      rw [hcomp]
      exact (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) e₁).iteratedFDeriv_comp_left
        (hφ_cd.comp heval_clm.contDiff).contDiffAt (by exact_mod_cast le_top)
    have h2 : ‖(ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) e₁)‖ ≤ 1 := by
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun r ↦ ?_
      simp [norm_smul, he₁_norm]
    have h3 : iteratedFDeriv ℝ n (φ ∘ heval_clm) u =
        (iteratedFDeriv ℝ n φ (heval_clm u)).compContinuousLinearMap (fun _ ↦ heval_clm) :=
      heval_clm.iteratedFDeriv_comp_right hφ_cd u (by exact_mod_cast le_top)
    change ‖iteratedFDeriv ℝ n (fun v ↦ φ (heval_clm v) • e₁) u‖ ≤ B
    rw [h1, h3]
    calc ‖(ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) e₁).compContinuousMultilinearMap
            ((iteratedFDeriv ℝ n φ (heval_clm u)).compContinuousLinearMap (fun _ ↦ heval_clm))‖
        ≤ ‖ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) e₁‖ *
            ‖(iteratedFDeriv ℝ n φ (heval_clm u)).compContinuousLinearMap (fun _ ↦ heval_clm)‖ :=
          ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _
      _ ≤ 1 * (‖iteratedFDeriv ℝ n φ (heval_clm u)‖ * ∏ _ : Fin n, ‖heval_clm‖) := by
          gcongr
          exact ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
      _ ≤ 1 * (‖iteratedFDeriv ℝ n φ (heval_clm u)‖ * 1) := by
          gcongr
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          exact pow_le_one₀ (norm_nonneg _) hproj_norm
      _ = |iteratedDeriv n φ (heval_clm u)| := by
          rw [one_mul, mul_one, norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs]
      _ ≤ B := hB (heval_clm u)
  · refine ⟨contDiff_const, fun n ↦ ⟨0, fun u ↦ ?_⟩⟩
    cases n with
    | zero => simp
    | succ k => simp [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k)]

/-- Exact dyadic piecewise-linear ODE solution `U_t^{(m)}` on `[0, 1]` to
`dU_t^{(m)} = ∑_α V_α(U_t^{(m)}) dB_t^{α,(m)}`, `U_0^{(m)} = x`, for `lineIntSDEVectorFields`. -/
noncomputable def dyadicLineIntSDESol {d N : ℕ} (hd : 2 ≤ d) (hN : 2 ≤ N)
    (B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin N))
    (m : ℕ) (t : ℝ) (ω : Ω) : EuclideanSpace ℝ (Fin N) :=
  let i0 : Fin d := ⟨0, by omega⟩
  let i1 : Fin d := ⟨1, by omega⟩
  let j0 : Fin N := ⟨0, by omega⟩
  let j1 : Fin N := ⟨1, by omega⟩
  let x0 : ℝ → ℝ := fun s ↦ B s.toNNReal ω i0 - B 0 ω i0
  let y0 : ℝ → ℝ := fun s ↦ B s.toNNReal ω i1
  let h : ℝ := (2 : ℝ) ^ (-(m : ℝ))
  let k : ℕ := ⌊t * (2 : ℝ) ^ m⌋₊
  let prevSum : ℝ :=
    ∑ r ∈ Finset.range (min k (2 ^ m)),
      (∫ u in ((r : ℝ) * h)..(((r + 1 : ℕ) : ℝ) * h),
        (2 + Real.sin (x j0 + dyadicPLI m x0 u))) *
        ((dyadicPLI m y0 (((r + 1 : ℕ) : ℝ) * h) - dyadicPLI m y0 ((r : ℝ) * h)) / h)
  let remInt : ℝ :=
    if hk : k < 2 ^ m then
      (∫ u in ((k : ℝ) * h)..t, (2 + Real.sin (x j0 + dyadicPLI m x0 u))) *
        ((dyadicPLI m y0 (((k + 1 : ℕ) : ℝ) * h) - dyadicPLI m y0 ((k : ℝ) * h)) / h)
    else 0
  x + dyadicPLI m x0 t • EuclideanSpace.single j0 (1 : ℝ) +
    (prevSum + remInt) • EuclideanSpace.single j1 (1 : ℝ)

/-- Time-`1` rough-path SDE solution `U_1` for `lineIntSDEVectorFields` starting at `x`. -/
noncomputable def lineIntSDESolOne {d N : ℕ} (hd : 2 ≤ d) (hN : 2 ≤ N)
    (B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin N))
    (ω : Ω) : EuclideanSpace ℝ (Fin N) :=
  let i0 : Fin d := ⟨0, by omega⟩
  let i1 : Fin d := ⟨1, by omega⟩
  let j0 : Fin N := ⟨0, by omega⟩
  let j1 : Fin N := ⟨1, by omega⟩
  x + (B 1 ω i0 - B 0 ω i0) • EuclideanSpace.single j0 (1 : ℝ) +
    roughLineIntegral (fun y ↦ 2 + Real.sin (x j0 + y))
      (fun t ω' ↦ B t ω' i0) (fun t ω' ↦ B t ω' i1) ω • EuclideanSpace.single j1 (1 : ℝ)

private lemma hasDerivAt_dyadicPLI_on_open {m k : ℕ} (hk : k < 2 ^ m) (z : ℝ → ℝ)
    {t : ℝ} (ht : t ∈ Set.Ioo ((k : ℝ) * (2 : ℝ) ^ (-(m : ℝ)))
      (((k + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-(m : ℝ)))) :
    let h : ℝ := (2 : ℝ) ^ (-(m : ℝ))
    HasDerivAt (dyadicPLI m z)
      ((dyadicPLI m z (((k + 1 : ℕ) : ℝ) * h) - dyadicPLI m z ((k : ℝ) * h)) / h) t := by
  intro h
  have hh_pos : 0 < h := Real.rpow_pos_of_pos two_pos _
  have hloc : dyadicPLI m z =ᶠ[𝓝 t] fun u ↦
      z ((k : ℝ) * h) + (u - (k : ℝ) * h) / h * (z (((k + 1 : ℕ) : ℝ) * h) - z ((k : ℝ) * h)) := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with u hu
    exact dyadicPLI_eq_linear_on hk z hu.1.le hu.2.le
  have hval_lo : dyadicPLI m z ((k : ℝ) * h) = z ((k : ℝ) * h) := by
    have hle : (k : ℝ) * h ≤ ((k + 1 : ℕ) : ℝ) * h := by
      gcongr; exact_mod_cast Nat.le_succ k
    rw [dyadicPLI_eq_linear_on hk z le_rfl hle, sub_self, zero_div, zero_mul, add_zero]
  have hval_hi : dyadicPLI m z (((k + 1 : ℕ) : ℝ) * h) = z (((k + 1 : ℕ) : ℝ) * h) := by
    have hle : (k : ℝ) * h ≤ ((k + 1 : ℕ) : ℝ) * h := by
      gcongr; exact_mod_cast Nat.le_succ k
    have hsub : (((k + 1 : ℕ) : ℝ) * h - (k : ℝ) * h) / h = 1 := by
      push_cast; rw [show ((k : ℝ) + 1) * h - (k : ℝ) * h = h by ring, div_self hh_pos.ne']
    rw [dyadicPLI_eq_linear_on hk z hle le_rfl, hsub, one_mul, add_sub_cancel]
  rw [hval_lo, hval_hi]
  have hd : HasDerivAt (fun u : ℝ ↦
      z ((k : ℝ) * h) + (u - (k : ℝ) * h) / h * (z (((k + 1 : ℕ) : ℝ) * h) - z ((k : ℝ) * h)))
      ((z (((k + 1 : ℕ) : ℝ) * h) - z ((k : ℝ) * h)) / h) t := by
    have h1 : HasDerivAt (fun u : ℝ ↦ (u - (k : ℝ) * h) / h) (1 / h) t :=
      ((hasDerivAt_id t).sub_const _).div_const h
    have h2 := (h1.mul_const (z (((k + 1 : ℕ) : ℝ) * h) - z ((k : ℝ) * h))).const_add
      (z ((k : ℝ) * h))
    simpa [one_div, inv_mul_eq_div] using h2
  exact hd.congr_of_eventuallyEq hloc

/-- **Exact dyadic ODE verification**: `dyadicLineIntSDESol` satisfies `U_0^{(m)} = x` and solves
the exact dyadic piecewise-linear ODE `dU_t^{(m)} / dt = ∑_α (dB_t^{α,(m)} / dt) • V_α(U_t^{(m)})`
on every open dyadic subinterval `(k / 2^m, (k + 1) / 2^m)`. -/
theorem dyadicLineIntSDESol_solves_ode {d N : ℕ} (hd : 2 ≤ d) (hN : 2 ≤ N)
    (B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin N))
    (m : ℕ) (ω : Ω) :
    dyadicLineIntSDESol hd hN B x m 0 ω = x ∧
    ∀ k : ℕ, k < 2 ^ m →
      ∀ t ∈ Set.Ioo ((k : ℝ) * (2 : ℝ) ^ (-(m : ℝ)))
        (((k + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-(m : ℝ))),
        HasDerivAt (fun u ↦ dyadicLineIntSDESol hd hN B x m u ω)
          (∑ α : Fin d,
            deriv (dyadicPLI m (fun s ↦ B s.toNNReal ω α)) t •
              lineIntSDEVectorFields hd hN α (dyadicLineIntSDESol hd hN B x m t ω)) t := by
  let i0 : Fin d := ⟨0, by omega⟩
  let i1 : Fin d := ⟨1, by omega⟩
  let j0 : Fin N := ⟨0, by omega⟩
  let j1 : Fin N := ⟨1, by omega⟩
  let x0 : ℝ → ℝ := fun s ↦ B s.toNNReal ω i0 - B 0 ω i0
  let y0 : ℝ → ℝ := fun s ↦ B s.toNNReal ω i1
  let h : ℝ := (2 : ℝ) ^ (-(m : ℝ))
  have hh_pos : 0 < h := Real.rpow_pos_of_pos two_pos _
  have h2m_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  have hh_inv : h * (2 : ℝ) ^ m = 1 := by
    dsimp only [h]; rw [Real.rpow_neg two_pos.le, Real.rpow_natCast, inv_mul_cancel₀ h2m_pos.ne']
  constructor
  · unfold dyadicLineIntSDESol
    simp
  · intro k hk t ht
    have hfloor_loc : ∀ u ∈ Set.Ioo ((k : ℝ) * h) (((k + 1 : ℕ) : ℝ) * h),
        ⌊u * (2 : ℝ) ^ m⌋₊ = k := fun u hu ↦ by
      rw [Nat.floor_eq_iff (mul_nonneg (le_trans (by positivity) hu.1.le) h2m_pos.le)]
      constructor
      · calc (k : ℝ) = (k : ℝ) * (h * (2 : ℝ) ^ m) := by rw [hh_inv, mul_one]
          _ = ((k : ℝ) * h) * (2 : ℝ) ^ m := by ring
          _ ≤ u * (2 : ℝ) ^ m := mul_le_mul_of_nonneg_right hu.1.le h2m_pos.le
      · calc u * (2 : ℝ) ^ m < (((k + 1 : ℕ) : ℝ) * h) * (2 : ℝ) ^ m :=
              mul_lt_mul_of_pos_right hu.2 h2m_pos
          _ = ((k + 1 : ℕ) : ℝ) * (h * (2 : ℝ) ^ m) := by ring
          _ = (k : ℝ) + 1 := by rw [hh_inv, mul_one]; push_cast; rfl
    have hloc : (fun u ↦ dyadicLineIntSDESol hd hN B x m u ω) =ᶠ[𝓝 t] fun u ↦
        x + dyadicPLI m x0 u • EuclideanSpace.single j0 (1 : ℝ) +
          ((∑ r ∈ Finset.range k,
              (∫ s in ((r : ℝ) * h)..(((r + 1 : ℕ) : ℝ) * h),
                (2 + Real.sin (x j0 + dyadicPLI m x0 s))) *
                ((dyadicPLI m y0 (((r + 1 : ℕ) : ℝ) * h) - dyadicPLI m y0 ((r : ℝ) * h)) / h)) +
            (∫ s in ((k : ℝ) * h)..u, (2 + Real.sin (x j0 + dyadicPLI m x0 s))) *
              ((dyadicPLI m y0 (((k + 1 : ℕ) : ℝ) * h) - dyadicPLI m y0 ((k : ℝ) * h)) / h)) •
            EuclideanSpace.single j1 (1 : ℝ) := by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with u hu
      have hfl := hfloor_loc u hu
      unfold dyadicLineIntSDESol
      simp only [hfl, Nat.min_eq_left hk.le, hk, ↓reduceDIte]
      rfl
    have hd_x0 : HasDerivAt (dyadicPLI m x0)
        ((dyadicPLI m x0 (((k + 1 : ℕ) : ℝ) * h) - dyadicPLI m x0 ((k : ℝ) * h)) / h) t :=
      hasDerivAt_dyadicPLI_on_open hk x0 ht
    have hdx_eq : deriv (dyadicPLI m (fun s ↦ B s.toNNReal ω i0)) t =
        (dyadicPLI m x0 (((k + 1 : ℕ) : ℝ) * h) - dyadicPLI m x0 ((k : ℝ) * h)) / h := by
      have hdxB := (hasDerivAt_dyadicPLI_on_open hk (fun s ↦ B s.toNNReal ω i0) ht).deriv
      have hshift (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
          dyadicPLI m x0 s = dyadicPLI m (fun r ↦ B r.toNNReal ω i0) s - B 0 ω i0 := by
        have hlin : ∀ u ∈ Set.Icc (0 : ℝ) 1,
            dyadicPLI m (fun r ↦ B r.toNNReal ω i0 - B 0 ω i0) u =
              dyadicPLI m (fun r ↦ B r.toNNReal ω i0) u - B 0 ω i0 := fun u hu ↦ by
          rcases hu.1.eq_or_lt with rfl | hu0
          · simp [dyadicPLI_zero]
          · rcases hu.2.eq_or_lt with rfl | hu1
            · simp [dyadicPLI_one]
            · set r : ℕ := ⌊u * (2 : ℝ) ^ m⌋₊
              have hr : r < 2 ^ m :=
                (Nat.floor_lt (mul_nonneg hu0.le h2m_pos.le)).mpr
                  (by exact_mod_cast mul_lt_of_lt_one_left h2m_pos hu1)
              have hlo : (r : ℝ) * h ≤ u := by
                have := Nat.floor_le (mul_nonneg hu0.le h2m_pos.le)
                calc (r : ℝ) * h ≤ (u * (2 : ℝ) ^ m) * h :=
                      mul_le_mul_of_nonneg_right this hh_pos.le
                  _ = u * (h * (2 : ℝ) ^ m) := by ring
                  _ = u := by rw [hh_inv, mul_one]
              have hhi : u ≤ ((r + 1 : ℕ) : ℝ) * h := by
                have : u * (2 : ℝ) ^ m ≤ ((r + 1 : ℕ) : ℝ) := by
                  push_cast; exact (Nat.lt_floor_add_one _).le
                calc u = u * (h * (2 : ℝ) ^ m) := by rw [hh_inv, mul_one]
                  _ = (u * (2 : ℝ) ^ m) * h := by ring
                  _ ≤ ((r + 1 : ℕ) : ℝ) * h := mul_le_mul_of_nonneg_right this hh_pos.le
              rw [dyadicPLI_eq_linear_on hr _ hlo hhi, dyadicPLI_eq_linear_on hr _ hlo hhi]
              ring
        exact hlin s hs
      have hlo_mem : (k : ℝ) * h ∈ Set.Icc (0 : ℝ) 1 := by
        refine ⟨by positivity, ?_⟩
        calc (k : ℝ) * h ≤ (2 ^ m : ℝ) * h :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast hk.le) hh_pos.le
          _ = 1 := by rw [mul_comm, hh_inv]
      have hhi_mem : ((k + 1 : ℕ) : ℝ) * h ∈ Set.Icc (0 : ℝ) 1 := by
        refine ⟨by positivity, ?_⟩
        calc ((k + 1 : ℕ) : ℝ) * h ≤ (2 ^ m : ℝ) * h :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast hk) hh_pos.le
          _ = 1 := by rw [mul_comm, hh_inv]
      rw [hdxB, hshift _ hhi_mem, hshift _ hlo_mem]
      ring
    have hdy_eq : deriv (dyadicPLI m (fun s ↦ B s.toNNReal ω i1)) t =
        (dyadicPLI m y0 (((k + 1 : ℕ) : ℝ) * h) - dyadicPLI m y0 ((k : ℝ) * h)) / h :=
      (hasDerivAt_dyadicPLI_on_open hk y0 ht).deriv
    have hcont_int : ContinuousOn (fun s ↦ 2 + Real.sin (x j0 + dyadicPLI m x0 s))
        (Set.Icc (0 : ℝ) 1) :=
      continuousOn_const.add (Real.continuous_sin.comp_continuousOn
        (continuousOn_const.add (continuousOn_dyadicPLI_Icc m x0)))
    have ht_Ioo01 : t ∈ Set.Ioo (0 : ℝ) 1 := by
      refine ⟨lt_of_le_of_lt (by positivity) ht.1, lt_of_lt_of_le ht.2 ?_⟩
      calc ((k + 1 : ℕ) : ℝ) * h ≤ (2 ^ m : ℝ) * h :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hk) hh_pos.le
        _ = 1 := by rw [mul_comm, hh_inv]
    have hcont_at : ContinuousAt (fun s ↦ 2 + Real.sin (x j0 + dyadicPLI m x0 s)) t :=
      hcont_int.continuousAt (Icc_mem_nhds ht_Ioo01.1 ht_Ioo01.2)
    have hInt_deriv : HasDerivAt (fun u ↦ ∫ s in ((k : ℝ) * h)..u,
        (2 + Real.sin (x j0 + dyadicPLI m x0 s)))
        (2 + Real.sin (x j0 + dyadicPLI m x0 t)) t := by
      refine intervalIntegral.integral_hasDerivAt_right ?_ ?_ hcont_at
      · refine (hcont_int.mono ?_).intervalIntegrable
        rw [Set.uIcc_of_le ht.1.le]
        exact fun u hu ↦ ⟨le_trans (by positivity) hu.1, hu.2.trans ht_Ioo01.2.le⟩
      · have hsm := (hcont_int.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter_nhdsWithin
          (μ := volume) measurableSet_Ioo t
        rwa [nhdsWithin_eq_nhds.mpr (isOpen_Ioo.mem_nhds ht_Ioo01)] at hsm
    -- Directly compute the derivative of the local expression and compare with `∑ α, ...`.
    have hd_local : HasDerivAt (fun u ↦
        x + dyadicPLI m x0 u • EuclideanSpace.single j0 (1 : ℝ) +
          ((∑ r ∈ Finset.range k,
              (∫ s in ((r : ℝ) * h)..(((r + 1 : ℕ) : ℝ) * h),
                (2 + Real.sin (x j0 + dyadicPLI m x0 s))) *
                ((dyadicPLI m y0 (((r + 1 : ℕ) : ℝ) * h) - dyadicPLI m y0 ((r : ℝ) * h)) / h)) +
            (∫ s in ((k : ℝ) * h)..u, (2 + Real.sin (x j0 + dyadicPLI m x0 s))) *
              ((dyadicPLI m y0 (((k + 1 : ℕ) : ℝ) * h) - dyadicPLI m y0 ((k : ℝ) * h)) / h)) •
            EuclideanSpace.single j1 (1 : ℝ))
        (deriv (dyadicPLI m (fun s ↦ B s.toNNReal ω i0)) t •
            EuclideanSpace.single j0 (1 : ℝ) +
          (deriv (dyadicPLI m (fun s ↦ B s.toNNReal ω i1)) t *
            (2 + Real.sin (x j0 + dyadicPLI m x0 t))) •
            EuclideanSpace.single j1 (1 : ℝ)) t := by
      have hterm1 : HasDerivAt (fun u ↦ x + dyadicPLI m x0 u • EuclideanSpace.single j0 (1 : ℝ))
          (deriv (dyadicPLI m (fun s ↦ B s.toNNReal ω i0)) t •
            EuclideanSpace.single j0 (1 : ℝ)) t := by
        rw [hdx_eq]
        exact (hd_x0.smul_const (EuclideanSpace.single j0 (1 : ℝ))).const_add x
      have hterm2 : HasDerivAt (fun u ↦
          ((∑ r ∈ Finset.range k,
              (∫ s in ((r : ℝ) * h)..(((r + 1 : ℕ) : ℝ) * h),
                (2 + Real.sin (x j0 + dyadicPLI m x0 s))) *
                ((dyadicPLI m y0 (((r + 1 : ℕ) : ℝ) * h) - dyadicPLI m y0 ((r : ℝ) * h)) / h)) +
            (∫ s in ((k : ℝ) * h)..u, (2 + Real.sin (x j0 + dyadicPLI m x0 s))) *
              ((dyadicPLI m y0 (((k + 1 : ℕ) : ℝ) * h) - dyadicPLI m y0 ((k : ℝ) * h)) / h)) •
            EuclideanSpace.single j1 (1 : ℝ))
          ((deriv (dyadicPLI m (fun s ↦ B s.toNNReal ω i1)) t *
            (2 + Real.sin (x j0 + dyadicPLI m x0 t))) •
            EuclideanSpace.single j1 (1 : ℝ)) t := by
        have hsc := (hInt_deriv.mul_const
          ((dyadicPLI m y0 (((k + 1 : ℕ) : ℝ) * h) - dyadicPLI m y0 ((k : ℝ) * h)) / h)).const_add
          (∑ r ∈ Finset.range k,
            (∫ s in ((r : ℝ) * h)..(((r + 1 : ℕ) : ℝ) * h),
              (2 + Real.sin (x j0 + dyadicPLI m x0 s))) *
              ((dyadicPLI m y0 (((r + 1 : ℕ) : ℝ) * h) - dyadicPLI m y0 ((r : ℝ) * h)) / h))
        rw [hdy_eq, mul_comm (a := (dyadicPLI m y0 (((k + 1 : ℕ) : ℝ) * h) -
          dyadicPLI m y0 ((k : ℝ) * h)) / h)]
        exact hsc.smul_const (EuclideanSpace.single j1 (1 : ℝ))
      exact hterm1.add hterm2
    have hsum_eq :
        (∑ α : Fin d,
          deriv (dyadicPLI m (fun s ↦ B s.toNNReal ω α)) t •
            lineIntSDEVectorFields hd hN α (dyadicLineIntSDESol hd hN B x m t ω)) =
        deriv (dyadicPLI m (fun s ↦ B s.toNNReal ω i0)) t • EuclideanSpace.single j0 (1 : ℝ) +
          (deriv (dyadicPLI m (fun s ↦ B s.toNNReal ω i1)) t *
            (2 + Real.sin (x j0 + dyadicPLI m x0 t))) • EuclideanSpace.single j1 (1 : ℝ) := by
      have hi01 : i0 ≠ i1 := by intro heq; exact absurd (congrArg Fin.val heq) (by norm_num)
      have hj01 : j0 ≠ j1 := by intro heq; exact absurd (congrArg Fin.val heq) (by norm_num)
      have hcoord0 : (dyadicLineIntSDESol hd hN B x m t ω).ofLp ⟨0, by omega⟩ =
          x j0 + dyadicPLI m x0 t := by
        unfold dyadicLineIntSDESol
        simp [j0, j1, hj01, x0]
        rfl
      rw [Finset.sum_eq_add i0 i1 hi01
        (fun α _ hne ↦ by simp [lineIntSDEVectorFields_def, i0, i1, hne.1, hne.2])
        (fun h ↦ absurd (Finset.mem_univ i0) h)
        (fun h ↦ absurd (Finset.mem_univ i1) h)]
      simp only [lineIntSDEVectorFields_def, i0, i1, ↓reduceIte, hi01.symm, smul_smul]
      rw [hcoord0]
    rw [hsum_eq]
    exact hd_local.congr_of_eventuallyEq hloc

/-- **Corollary 1.3 (`main.tex` lines 190–210)**: for every `d ≥ 2`, `N ≥ 2`, every `d`-dimensional
fractional Brownian motion `B` with Hurst parameter `H ∈ (1 / 4, 1 / 2)`, every initial condition
`x ∈ ℝ^N`, and every `γ > 1 + 2H`, the `C_b^∞` vector fields `lineIntSDEVectorFields hd hN` have
dyadic ODE solutions `U^{(m)}` converging a.s. and in `L^p` (`∀ p ≥ 1`) at time `1` to `U_1`, and
there exist `C₁, C₂ > 0` such that `P(‖U_1 - x‖ > λ) ≥ C₁ exp(-C₂ λ^γ)` for all `λ > 0`. -/
theorem roughSDE_tail_lower {d N : ℕ} (hd : 2 ≤ d) (hN : 2 ≤ N)
    {H γ : ℝ} (hH0 : 1 / 4 < H) (hH1 : H < 1 / 2) (hγ : 1 + 2 * H < γ)
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hB : IsFractionalBrownianMotionVec H B P)
    (hBm : ∀ (α : Fin d) (t : ℝ≥0), Measurable (fun ω ↦ B t ω α))
    (x : EuclideanSpace ℝ (Fin N)) :
    let V := lineIntSDEVectorFields hd hN
    let Um := dyadicLineIntSDESol hd hN B x
    let U₁ := lineIntSDESolOne hd hN B x
    (∀ α, ContDiff ℝ ⊤ (V α) ∧ ∀ n, ∃ M, ∀ u, ‖iteratedFDeriv ℝ n (V α) u‖ ≤ M) ∧
    (∀ᵐ ω ∂P, Tendsto (fun m ↦ Um m 1 ω) atTop (𝓝 (U₁ ω))) ∧
    (∀ p : ℝ, 1 ≤ p → Tendsto (fun m ↦ ∫ ω, ‖Um m 1 ω - U₁ ω‖ ^ p ∂P) atTop (𝓝 0)) ∧
    ∃ C₁ > 0, ∃ C₂ > 0, ∀ lam : ℝ, 0 < lam →
      C₁ * Real.exp (-C₂ * lam ^ γ) ≤ P.real {ω | lam < ‖U₁ ω - x‖} := by
  intro V Um U₁
  have : IsProbabilityMeasure P := hB.isProbabilityMeasure
  let i0 : Fin d := ⟨0, by omega⟩
  let i1 : Fin d := ⟨1, by omega⟩
  let j0 : Fin N := ⟨0, by omega⟩
  let j1 : Fin N := ⟨1, by omega⟩
  have hi01 : i0 ≠ i1 := by intro heq; exact absurd (congrArg Fin.val heq) (by norm_num)
  have hj01 : j0 ≠ j1 := by intro heq; exact absurd (congrArg Fin.val heq) (by norm_num)
  let X : ℝ≥0 → Ω → ℝ := fun t ω ↦ B t ω i0
  let Y : ℝ≥0 → Ω → ℝ := fun t ω ↦ B t ω i1
  have hX : IsFractionalBrownianMotion H X P := hB.coord i0
  have hY : IsFractionalBrownianMotion H Y P := hB.coord i1
  have hXY : IndepFun (fun ω (t : ℝ≥0) ↦ X t ω) (fun ω (t : ℝ≥0) ↦ Y t ω) P :=
    hB.iIndepFun_coord.indepFun hi01
  let φ : ℝ → ℝ := fun y ↦ 2 + Real.sin (x j0 + y)
  have hφ_spec := uniformlyElliptic_sin_spec (x j0)
  have hφ_cd : ContDiff ℝ ⊤ φ := hφ_spec.1
  have hφ_bdd : ∀ n, ∃ B, ∀ y, |iteratedDeriv n φ y| ≤ B := hφ_spec.2.1
  have hφ_nd : nonDegPhi φ := hφ_spec.2.2.2
  obtain ⟨M₀, hM₀⟩ := hφ_bdd 0
  obtain ⟨M₁, hM₁⟩ := hφ_bdd 1
  obtain ⟨M₂, hM₂⟩ := hφ_bdd 2
  simp only [iteratedDeriv_zero] at hM₀
  simp only [iteratedDeriv_one] at hM₁
  have hM₂' : ∀ y : ℝ, |deriv (deriv φ) y| ≤ M₂ := fun y ↦ by
    simpa [iteratedDeriv_succ, iteratedDeriv_one] using hM₂ y
  -- Identify `Um m 1 ω` when `X 0 ω = 0` via `dyadicRoughLineIntegral φ X Y m ω`.
  have hUm_eq : ∀ᵐ ω ∂P, ∀ m : ℕ,
      Um m 1 ω = x + (X 1 ω - X 0 ω) • EuclideanSpace.single j0 (1 : ℝ) +
        dyadicRoughLineIntegral φ X Y m ω • EuclideanSpace.single j1 (1 : ℝ) := by
    filter_upwards [hX.eval_zero_ae_eq_zero (by linarith)] with ω hX0 m
    have h2m_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
    have hh_pos : (0 : ℝ) < (2 : ℝ) ^ (-(m : ℝ)) := Real.rpow_pos_of_pos two_pos _
    have hfl1 : ⌊(1 : ℝ) * (2 : ℝ) ^ m⌋₊ = 2 ^ m := by
      rw [one_mul]; exact_mod_cast Nat.floor_natCast (2 ^ m)
    have hx_eq : (fun s : ℝ ↦ B s.toNNReal ω ⟨0, by omega⟩ - B 0 ω ⟨0, by omega⟩) =
        fun s ↦ X s.toNNReal ω := by
      funext s; change B s.toNNReal ω i0 - X 0 ω = B s.toNNReal ω i0; rw [hX0, sub_zero]
    unfold Um dyadicLineIntSDESol
    simp only [hfl1, le_refl, Nat.min_eq_left, lt_self_iff_false, ↓reduceDIte, add_zero]
    rw [hx_eq]
    have hx1 : dyadicPLI m (fun s ↦ X s.toNNReal ω) 1 = X 1 ω - X 0 ω := by
      rw [dyadicPLI_one, hX0, sub_zero]; simp [X]
    rw [hx1]
    congr 2
    rw [dyadicRoughLineIntegral_def, dyadicBilinearIntegral_def, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj_lo : (j.1 : ℝ) * (2 : ℝ) ^ (-(m : ℝ)) = (j.1 : ℝ) / (2 : ℝ) ^ m := by
      rw [Real.rpow_neg two_pos.le, Real.rpow_natCast, div_eq_mul_inv]
    have hj_hi : ((j.1 + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-(m : ℝ)) =
        ((j.1 + 1 : ℕ) : ℝ) / (2 : ℝ) ^ m := by
      rw [Real.rpow_neg two_pos.le, Real.rpow_natCast, div_eq_mul_inv]
    have hle_j : (j.1 : ℝ) / (2 : ℝ) ^ m ≤ ((j.1 + 1 : ℕ) : ℝ) / (2 : ℝ) ^ m := by
      gcongr; exact_mod_cast Nat.le_succ j.1
    have hlo_val : dyadicPLI m (fun s ↦ Y s.toNNReal ω) ((j.1 : ℝ) * (2 : ℝ) ^ (-(m : ℝ))) =
        Y (⟨(j.1 : ℝ) / (2 : ℝ) ^ m, by positivity⟩ : ℝ≥0) ω := by
      have hle : (j.1 : ℝ) * (2 : ℝ) ^ (-(m : ℝ)) ≤
          ((j.1 + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-(m : ℝ)) := by
        gcongr; exact_mod_cast Nat.le_succ j.1
      rw [dyadicPLI_eq_linear_on j.2 _ le_rfl hle]
      simp only [sub_self, zero_div, zero_mul, add_zero, hj_lo]
      exact congrArg (fun q ↦ Y q ω) (NNReal.eq (Real.coe_toNNReal _ (by positivity)))
    have hhi_val : dyadicPLI m (fun s ↦ Y s.toNNReal ω)
        (((j.1 + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-(m : ℝ))) =
        Y (⟨((j.1 + 1 : ℕ) : ℝ) / (2 : ℝ) ^ m, by positivity⟩ : ℝ≥0) ω := by
      have hle : (j.1 : ℝ) * (2 : ℝ) ^ (-(m : ℝ)) ≤
          ((j.1 + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-(m : ℝ)) := by
        gcongr; exact_mod_cast Nat.le_succ j.1
      have hsub : (((j.1 + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-(m : ℝ)) -
          (j.1 : ℝ) * (2 : ℝ) ^ (-(m : ℝ))) / (2 : ℝ) ^ (-(m : ℝ)) = 1 := by
        push_cast
        rw [show ((j.1 : ℝ) + 1) * (2 : ℝ) ^ (-(m : ℝ)) - (j.1 : ℝ) * (2 : ℝ) ^ (-(m : ℝ)) =
          (2 : ℝ) ^ (-(m : ℝ)) by ring, div_self hh_pos.ne']
      rw [dyadicPLI_eq_linear_on j.2 _ hle le_rfl, hsub, one_mul, add_sub_cancel, hj_hi]
      exact congrArg (fun q ↦ Y q ω) (NNReal.eq (Real.coe_toNNReal _ (by positivity)))
    rw [show (fun s : ℝ ↦ (B s.toNNReal ω).ofLp ⟨1, by omega⟩) = fun s ↦ Y s.toNNReal ω from rfl,
      hlo_val, hhi_val, hj_lo, hj_hi, intervalIntegral.integral_of_le hle_j,
      FbmSobolevSpace.dyadicCellAvg_def]
    rw [show (2 : ℝ) ^ (-(m : ℝ)) = ((2 : ℝ) ^ m)⁻¹ by
      rw [Real.rpow_neg two_pos.le, Real.rpow_natCast], div_inv_eq_mul]
    ring
  refine ⟨fun α ↦ lineIntSDEVectorFields_contDiff_bounded hd hN α, ?_, ?_, ?_⟩
  · filter_upwards [hUm_eq, tendsto_ae_dyadicRoughLineIntegral hH0 hH1 hX hY
        (hBm i0) (hBm i1) hXY (hφ_cd.of_le (by norm_num)) hM₀ hM₁ hM₂'] with ω hUm hlim
    simp_rw [hUm]
    exact tendsto_const_nhds.add (hlim.smul_const _)
  · intro p hp
    have hLp := (tendsto_Lp_dyadicRoughLineIntegral hH0 hH1 hX hY (hBm i0) (hBm i1) hXY
      (hφ_cd.of_le (by norm_num)) hM₀ hM₁ hM₂' hp).2
    refine hLp.congr fun m ↦ ?_
    refine integral_congr_ae ?_
    filter_upwards [hUm_eq] with ω hUm
    rw [hUm m]
    have hsub : x + (X 1 ω - X 0 ω) • EuclideanSpace.single j0 (1 : ℝ) +
          dyadicRoughLineIntegral φ X Y m ω • EuclideanSpace.single j1 (1 : ℝ) - U₁ ω =
        (dyadicRoughLineIntegral φ X Y m ω - roughLineIntegral φ X Y ω) •
          EuclideanSpace.single j1 (1 : ℝ) := by
      unfold U₁ lineIntSDESolOne
      simp only [X, Y, i0, i1, j0, j1, sub_smul]
      abel
    rw [hsub, norm_smul, PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs]
  · obtain ⟨C₁, hC₁, C₂, hC₂, hlow⟩ :=
      roughLineIntegral_tail_lower hH0 hH1 (by linarith) hX hY (hBm i0) (hBm i1) hXY
        hφ_cd hφ_bdd hφ_nd
    refine ⟨C₁, hC₁, C₂, hC₂, fun lam hlam ↦ (hlow lam hlam).trans (measureReal_mono fun ω hω ↦ ?_)⟩
    have hcoord : (U₁ ω - x) j1 = roughLineIntegral φ X Y ω := by
      unfold U₁ lineIntSDESolOne
      simp [j0, j1, hj01.symm, X, Y, φ]
      rfl
    have hle : |roughLineIntegral φ X Y ω| ≤ ‖U₁ ω - x‖ := by
      rw [← hcoord]
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (U₁ ω - x) j1
    exact lt_of_lt_of_le hω hle

/-- **Sharpness of the Cass–Litterer–Lyons `1 + 2H` exponent (Corollary 1.3, `main.tex` lines
204–209)**: for `d ≥ 2`, `N ≥ 2`, and `H ∈ (1 / 4, 1 / 2)`, no Weibull upper tail bound
`C₁ exp(-C₂ λ^δ)` with `δ > 1 + 2H` can hold for all `C_b^∞` vector fields. -/
theorem roughSDE_cll_exponent_optimal {d N : ℕ} (hd : 2 ≤ d) (hN : 2 ≤ N)
    {H δ : ℝ} (hH0 : 1 / 4 < H) (hH1 : H < 1 / 2) (hδ : 1 + 2 * H < δ)
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hB : IsFractionalBrownianMotionVec H B P)
    (hBm : ∀ (α : Fin d) (t : ℝ≥0), Measurable (fun ω ↦ B t ω α))
    (x : EuclideanSpace ℝ (Fin N)) :
    ¬∃ D₁ > 0, ∃ D₂ > 0, ∀ lam : ℝ, 0 < lam →
      P.real {ω | lam < ‖lineIntSDESolOne hd hN B x ω - x‖} ≤
        D₁ * Real.exp (-D₂ * lam ^ δ) := by
  set γ : ℝ := (1 + 2 * H + δ) / 2
  have hγ_low : 1 + 2 * H < γ := by dsimp only [γ]; linarith
  have hγ_high : γ < δ := by dsimp only [γ]; linarith
  obtain ⟨_, _, _, C₁, hC₁, C₂, hC₂, hlow⟩ :=
    roughSDE_tail_lower hd hN hH0 hH1 hγ_low hB hBm x
  exact not_exp_tail_upper_of_weibull_lower (by linarith) hγ_high hC₁ hC₂ hlow

/-- **Counterexample for `d = 1` in Corollary 1.3 (`main.tex` lines 190–210)**: for a
one-dimensional driving fractional Brownian motion `B` (`d = 1`) and any bounded vector field `V` in
`ℝ^N` (`‖V u‖ ≤ M`), every Doss–Sussmann flow solution `Φ(B_1, x)` (where `Φ'(s) = V(Φ(s))`,
`Φ(0) = x`) satisfies a Gaussian upper tail `P(‖Φ(B_1) - x‖ > λ) ≤ exp(-λ² / (2 (M + 1)²))`,
refuting any sub-Gaussian lower tail `C₁ exp(-C₂ λ^γ)` for `γ ∈ (1 + 2H, 2)`. -/
theorem roughSDE_counterexample_d_eq_one {N : ℕ} {H M : ℝ} (hH0 : 0 < H) (hM : 0 ≤ M)
    {B : ℝ≥0 → Ω → ℝ} (hB : IsFractionalBrownianMotion H B P)
    {V : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hV_bdd : ∀ u, ‖V u‖ ≤ M)
    {Φ : ℝ → EuclideanSpace ℝ (Fin N)} {x : EuclideanSpace ℝ (Fin N)}
    (hΦ0 : Φ 0 = x) (hΦ_ode : ∀ s : ℝ, HasDerivAt Φ (V (Φ s)) s) :
    (∀ lam : ℝ, 0 < lam →
      P.real {ω | lam < ‖Φ (B 1 ω) - x‖} ≤
        Real.exp (-lam ^ (2 : ℝ) / (2 * (M + 1) ^ 2))) ∧
    ∀ γ : ℝ, 0 < γ → γ < 2 →
      ¬∃ C₁ > 0, ∃ C₂ > 0, ∀ lam : ℝ, 0 < lam →
        C₁ * Real.exp (-C₂ * lam ^ γ) ≤ P.real {ω | lam < ‖Φ (B 1 ω) - x‖} := by
  have : IsProbabilityMeasure P := hB.isProbabilityMeasure
  have hM1 : 0 < M + 1 := by linarith
  have hlip : ∀ s : ℝ, ‖Φ s - x‖ ≤ M * |s| := fun s ↦ by
    have h := Convex.norm_image_sub_le_of_norm_deriv_le (s := Set.univ)
      (fun r _ ↦ (hΦ_ode r).differentiableAt)
      (fun r _ ↦ by rw [(hΦ_ode r).deriv]; exact hV_bdd (Φ r))
      convex_univ (mem_univ 0) (mem_univ s)
    simpa [hΦ0, Real.norm_eq_abs] using h
  have hupper : ∀ lam : ℝ, 0 < lam →
      P.real {ω | lam < ‖Φ (B 1 ω) - x‖} ≤
        Real.exp (-lam ^ (2 : ℝ) / (2 * (M + 1) ^ 2)) := fun lam hlam ↦ by
    set t : ℝ := lam / (M + 1)
    have ht : 0 < t := div_pos hlam hM1
    have hsub : {ω | lam < ‖Φ (B 1 ω) - x‖} ⊆ {ω | t < |B 1 ω|} := fun ω hω ↦ by
      have h1 : lam < (M + 1) * |B 1 ω| :=
        lt_of_lt_of_le (lt_of_lt_of_le hω (hlip (B 1 ω)))
          (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _))
      exact (div_lt_iff₀ hM1).mpr (by linarith)
    have hY1 : HasLaw (B 1) (gaussianReal 0 1) P := by
      simpa [Real.one_rpow] using hB.hasLaw_eval hH0.ne' 1
    have hlaw_eq : P.real {ω | t < |B 1 ω|} = (gaussianReal 0 1).real {z : ℝ | t < |z|} := by
      have hmeas : MeasurableSet {z : ℝ | t < |z|} :=
        isOpen_lt continuous_const continuous_abs |>.measurableSet
      rw [Measure.real, Measure.real, ← hY1.map_eq, Measure.map_apply_of_aemeasurable
        hY1.aemeasurable hmeas]
      rfl
    have htwo : (gaussianReal 0 1).real {z : ℝ | t < |z|} ≤ Real.exp (-t ^ 2 / 2) := by
      have hcov : {z : ℝ | t < |z|} ⊆ Set.Ioi t ∪ Set.Iio (-t) := fun z hz ↦ by
        rcases lt_abs.mp (show t < |z| from hz) with h | h
        · exact Or.inl h
        · exact Or.inr (show z < -t by linarith)
      have hneg : (gaussianReal 0 1).real (Set.Iio (-t)) = (gaussianReal 0 1).real (Set.Ioi t) := by
        have hmap : (gaussianReal 0 1).map (fun z : ℝ ↦ -z) = gaussianReal 0 1 := by
          rw [show (fun z : ℝ ↦ -z) = ((-1 : ℝ) * ·) from by funext z; ring,
            gaussianReal_map_const_mul]
          congr 1
          · ring
          · ext; norm_num
        rw [Measure.real, Measure.real]
        nth_rw 1 [← hmap]
        rw [Measure.map_apply continuous_neg.measurable measurableSet_Iio]
        congr 2
        ext z
        simp only [Set.mem_preimage, Set.mem_Iio, Set.mem_Ioi]
        constructor <;> intro hz <;> linarith
      have hpos_bound : (gaussianReal 0 1).real (Set.Ioi t) ≤ (1 / 2) * Real.exp (-t ^ 2 / 2) := by
        rw [← ProbabilityTheory.gaussianQ_eq_measureReal_Ioi t]
        exact ProbabilityTheory.gaussianQ_le_half_mul_exp_neg_sq_div_two ht.le
      calc (gaussianReal 0 1).real {z : ℝ | t < |z|}
          ≤ (gaussianReal 0 1).real (Set.Ioi t ∪ Set.Iio (-t)) :=
            measureReal_mono hcov (measure_ne_top _ _)
        _ ≤ (gaussianReal 0 1).real (Set.Ioi t) + (gaussianReal 0 1).real (Set.Iio (-t)) :=
            measureReal_union_le _ _
        _ = 2 * (gaussianReal 0 1).real (Set.Ioi t) := by rw [hneg]; ring
        _ ≤ Real.exp (-t ^ 2 / 2) := by linarith
    have hexp_eq : -t ^ 2 / 2 = -lam ^ (2 : ℝ) / (2 * (M + 1) ^ 2) := by
      dsimp only [t]; rw [Real.rpow_two]; field_simp [hM1.ne']
    calc P.real {ω | lam < ‖Φ (B 1 ω) - x‖}
        ≤ P.real {ω | t < |B 1 ω|} := measureReal_mono hsub
      _ = (gaussianReal 0 1).real {z : ℝ | t < |z|} := hlaw_eq
      _ ≤ Real.exp (-t ^ 2 / 2) := htwo
      _ = Real.exp (-lam ^ (2 : ℝ) / (2 * (M + 1) ^ 2)) := by rw [hexp_eq]
  refine ⟨hupper, fun γ hγ0 hγ2 ⟨C₁, hC₁, C₂, hC₂, hlow⟩ ↦ ?_⟩
  exact not_exp_tail_upper_of_weibull_lower hγ0 hγ2 hC₁ hC₂ hlow
    ⟨1, one_pos, (2 * (M + 1) ^ 2)⁻¹, by positivity, fun lam hlam ↦ by
      have h := hupper lam hlam
      rwa [one_mul, show -(2 * (M + 1) ^ 2)⁻¹ * lam ^ (2 : ℝ) =
        -lam ^ (2 : ℝ) / (2 * (M + 1) ^ 2) by ring]⟩

end CorollarySDE

/-! ### Section 4: Canonical non-vacuity witness for Theorem `\label{thm:main}` -/

section NonVacuityWitness

/-- **Canonical non-vacuity witness**: for every `H ∈ (1 / 4, 1 / 2)`, the canonical product path
space `Fin 2 → ℝ≥0 → ℝ` carries a probability measure `P`, everywhere-continuous pointwise
measurable independent fractional Brownian motions `(X, Y)` with Hurst parameter `H`, and a
uniformly elliptic `C_b^∞` function `φ` jointly satisfying every hypothesis of Theorem
`\label{thm:main}` (and its conclusion for all `γ > 2H + 1`). -/
theorem exists_mainTheorem_witness {H : ℝ} (hH0 : 1 / 4 < H) (hH1 : H < 1 / 2) :
    ∃ (P : Measure (Fin 2 → ℝ≥0 → ℝ)) (_ : IsProbabilityMeasure P)
      (X Y : ℝ≥0 → (Fin 2 → ℝ≥0 → ℝ) → ℝ) (φ : ℝ → ℝ),
      IsFractionalBrownianMotion H X P ∧
      IsFractionalBrownianMotion H Y P ∧
      (∀ t : ℝ≥0, Measurable (X t)) ∧
      (∀ t : ℝ≥0, Measurable (Y t)) ∧
      IndepFun (fun ω (t : ℝ≥0) ↦ X t ω) (fun ω (t : ℝ≥0) ↦ Y t ω) P ∧
      ContDiff ℝ ⊤ φ ∧
      (∀ n : ℕ, ∃ B : ℝ, ∀ y : ℝ, |iteratedDeriv n φ y| ≤ B) ∧
      nonDegPhi φ ∧
      ∀ γ : ℝ, 2 * H + 1 < γ →
        ∃ C₁ > 0, ∃ C₂ > 0, ∀ lam : ℝ, 0 < lam →
          C₁ * Real.exp (-C₂ * lam ^ γ) ≤
            P.real {ω | lam < |roughLineIntegral φ X Y ω|} := by
  obtain ⟨P, hP_prob, B, hB, _⟩ :=
    exists_continuous_isFractionalBrownianMotionVec 2 (by linarith : 0 < H) (by linarith : H ≤ 1)
  obtain ⟨B₀, hind, _, hB₀_meas⟩ := hB.exists_measurable_continuous_modification
  have hB₀ : IsFractionalBrownianMotionVec H B₀ P := hB.congr_indistinguishable hind
  let X : ℝ≥0 → (Fin 2 → ℝ≥0 → ℝ) → ℝ := fun t ω ↦ B₀ t ω 0
  let Y : ℝ≥0 → (Fin 2 → ℝ≥0 → ℝ) → ℝ := fun t ω ↦ B₀ t ω 1
  have hcoord_meas (i : Fin 2) (t : ℝ≥0) : Measurable (fun ω ↦ B₀ t ω i) :=
    (EuclideanSpace.proj i).continuous.measurable.comp
      (hB₀_meas.comp (measurable_const.prodMk measurable_id))
  have hX : IsFractionalBrownianMotion H X P := hB₀.coord 0
  have hY : IsFractionalBrownianMotion H Y P := hB₀.coord 1
  have hXY : IndepFun (fun ω (t : ℝ≥0) ↦ X t ω) (fun ω (t : ℝ≥0) ↦ Y t ω) P :=
    hB₀.iIndepFun_coord.indepFun (show (0 : Fin 2) ≠ 1 by decide)
  have hXm : ∀ t : ℝ≥0, Measurable (X t) := hcoord_meas 0
  have hYm : ∀ t : ℝ≥0, Measurable (Y t) := hcoord_meas 1
  let φ : ℝ → ℝ := fun y ↦ 2 + Real.sin y
  have hφ_spec := uniformlyElliptic_sin_spec 0
  have hφ_cd : ContDiff ℝ ⊤ φ := by simpa [φ] using hφ_spec.1
  have hφ_bdd : ∀ n, ∃ B, ∀ y, |iteratedDeriv n φ y| ≤ B := by simpa [φ] using hφ_spec.2.1
  have hφ_nd : nonDegPhi φ := by simpa [φ] using hφ_spec.2.2.2
  exact ⟨P, hP_prob, X, Y, φ, hX, hY, hXm, hYm, hXY, hφ_cd, hφ_bdd, hφ_nd,
    fun γ hγ ↦ roughLineIntegral_tail_lower hH0 hH1 hγ hX hY hXm hYm hXY
      hφ_cd hφ_bdd hφ_nd⟩

end NonVacuityWitness

end Papers.arxiv_2206_12161
