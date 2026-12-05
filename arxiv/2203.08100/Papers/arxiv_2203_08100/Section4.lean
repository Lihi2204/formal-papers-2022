module

public import Papers.arxiv_2203_08100.Defs

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Generalized Transport System Erratum and Counterexample (`arXiv:2203.08100`, Section 4.2)

Explicit verification and counterexample for the generalized wave-speed transport system
`\eqref{fs-c}` in Section 4.2 of Yuusuke Sugiyama, *Local solvability for a quasilinear wave
equation with the far field degeneracy: 1D case* (`arXiv:2203.08100`,
`main.tex` lines 880–904).

Taking `T = 1`, `a = 1`, `α = 0`, `β = 0`, `c(θ) = θ`,
`F(θ) = -2 * θ * (1 - (θ - 2) ^ 2 - θ * (θ - 2))`, and `u(t, x) = 2 + Real.tanh x`, we verify
every assumption of Section 4.2 (regularity and bounds on `u`, `c`, `F`, initial data
`(u(0, ·), ∂_t u(0, ·))`, and the generalized PDE `∂_t² u = ∂_x (c(u)² ∂_x u) + F(u) ∂_x u`),
disprove both equations of the printed system `\eqref{fs-c}` at `(1, 0) ∈ [0, 1] × ℝ`
(`-2 ≠ -6`), and verify that `(u, R, S)` satisfies the repaired generalized system via
`Papers.arxiv_2203_08100.repaired_fs_c_identity`.

## Main declarations

* `Papers.arxiv_2203_08100.counterexampleC`, `Papers.arxiv_2203_08100.counterexampleC_def`,
  `Papers.arxiv_2203_08100.counterexampleF`, `Papers.arxiv_2203_08100.counterexampleF_def`,
  `Papers.arxiv_2203_08100.counterexampleU`, `Papers.arxiv_2203_08100.counterexampleU_def`,
  `Papers.arxiv_2203_08100.counterexampleR`, `Papers.arxiv_2203_08100.counterexampleR_def`,
  `Papers.arxiv_2203_08100.counterexampleS`, `Papers.arxiv_2203_08100.counterexampleS_def`:
  explicit counterexample functions and Riemann invariants on `[0, 1] × ℝ`.
* `Papers.arxiv_2203_08100.counterexampleU_regularity`,
  `Papers.arxiv_2203_08100.counterexampleC_assumptions`,
  `Papers.arxiv_2203_08100.counterexampleF_assumptions`,
  `Papers.arxiv_2203_08100.counterexample_init_assumptions`,
  `Papers.arxiv_2203_08100.counterexampleU_solves_pde`,
  `Papers.arxiv_2203_08100.counterexample_fs_c_assumptions`: verification that `(u, c, F)`
  satisfies all
  standing and local assumptions of Section 4.2 and solves the generalized PDE on `[0, 1] × ℝ`.
* `Papers.arxiv_2203_08100.counterexample_printed_fs_c`: disproof of both printed equations of
  `\eqref{fs-c}` at `(1, 0) ∈ [0, 1] × ℝ` (`-2 ≠ -6`).
* `Papers.arxiv_2203_08100.counterexample_repaired_fs_c`: verification that `(u, R, S)` satisfies
  the
  repaired generalized transport system on `[0, 1] × ℝ`.

## Source correspondence

* `main.tex` (`arXiv:2203.08100`):
  * Lines 180–200: `gammaExp` and initial-data conditions `\eqref{ini-con}`–`\eqref{ab2}`.
  * Lines 880–891: generalized assumptions `\eqref{c-con1}`–`\eqref{c-con3}` and
    `\eqref{f-con23}`–`\eqref{f-con24}`.
  * Lines 892–904: Riemann invariants and printed generalized transport system `\eqref{fs-c}`.

## Formalization Notes

* In `main.tex` lines 897–904 (`\eqref{fs-c}`), the printed generalized transport system writes
  `u^a` instead of `c(u)` on the left-hand sides and writes `(RS - S^2)` and `(RS - R^2)`
  instead of `(R^2 - RS)` and `(S^2 - RS)` on the right-hand sides. For `a = 1`, `c(θ) = θ`,
  `F(θ) = -2θ(1 - (θ - 2)^2 - θ(θ - 2))`, and `u(t, x) = 2 + tanh x` on `[0, 1] × ℝ`, all
  assumptions of Section 4.2 hold, yet at `(1, 0)` both printed equations give `-2 = -6`.
  The repaired identities hold on `[0, 1] × ℝ` by
  `Papers.arxiv_2203_08100.repaired_fs_c_identity`.
-/

public section

open Filter Set Topology
open scoped ContDiff

namespace Papers.arxiv_2203_08100

/-! ### 1. Counterexample Functions and Smoothness of `Real.tanh` -/

/-- Generalized wave speed `c(θ) = θ` for the Section 4.2 counterexample. -/
def counterexampleC (θ : ℝ) : ℝ := θ

/-- Definitional unfolding of `counterexampleC`. -/
theorem counterexampleC_def (θ : ℝ) : counterexampleC θ = θ := by rw [counterexampleC]

/-- Lower-order coefficient `F(θ) = -2 θ (1 - (θ - 2)^2 - θ (θ - 2))` for the counterexample. -/
def counterexampleF (θ : ℝ) : ℝ := -2 * θ * (1 - (θ - 2) ^ 2 - θ * (θ - 2))

/-- Definitional unfolding of `counterexampleF`. -/
theorem counterexampleF_def (θ : ℝ) :
    counterexampleF θ = -2 * θ * (1 - (θ - 2) ^ 2 - θ * (θ - 2)) := by rw [counterexampleF]

/-- Traveling-free steady profile `u(t, x) = 2 + tanh x` for the Section 4.2 counterexample. -/
noncomputable def counterexampleU (p : ℝ × ℝ) : ℝ := 2 + Real.tanh p.2

/-- Definitional unfolding of `counterexampleU`. -/
theorem counterexampleU_def (p : ℝ × ℝ) : counterexampleU p = 2 + Real.tanh p.2 := by
  rw [counterexampleU]

/-- Generalized first Riemann invariant `R = ∂_t u + c(u) ∂_x u` for `counterexampleU`. -/
noncomputable def counterexampleR (p : ℝ × ℝ) : ℝ :=
  timeDeriv 1 counterexampleU p + counterexampleC (counterexampleU p) * spaceDeriv counterexampleU p

/-- Definitional unfolding of `counterexampleR`. -/
theorem counterexampleR_def (p : ℝ × ℝ) :
    counterexampleR p =
      timeDeriv 1 counterexampleU p +
        counterexampleC (counterexampleU p) * spaceDeriv counterexampleU p := by
  rw [counterexampleR]

/-- Generalized second Riemann invariant `S = ∂_t u - c(u) ∂_x u` for `counterexampleU`. -/
noncomputable def counterexampleS (p : ℝ × ℝ) : ℝ :=
  timeDeriv 1 counterexampleU p - counterexampleC (counterexampleU p) * spaceDeriv counterexampleU p

/-- Definitional unfolding of `counterexampleS`. -/
theorem counterexampleS_def (p : ℝ × ℝ) :
    counterexampleS p =
      timeDeriv 1 counterexampleU p -
        counterexampleC (counterexampleU p) * spaceDeriv counterexampleU p := by
  rw [counterexampleS]

private lemma contDiff_tanh {n : ℕ∞ω} : ContDiff ℝ n Real.tanh := by
  have htanh : Real.tanh = Real.sinh / Real.cosh := funext Real.tanh_eq_sinh_div_cosh
  rw [htanh]
  exact Real.contDiff_sinh.div Real.contDiff_cosh (fun x ↦ (Real.cosh_pos x).ne')

private lemma hasDerivAt_tanh (x : ℝ) :
    HasDerivAt Real.tanh (1 - Real.tanh x ^ 2) x := by
  have htanh : Real.tanh = Real.sinh / Real.cosh := funext Real.tanh_eq_sinh_div_cosh
  have hcosh : Real.cosh x ≠ 0 := (Real.cosh_pos x).ne'
  have hdiv := (Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x) hcosh
  rw [← htanh] at hdiv
  convert hdiv using 1
  rw [Real.tanh_eq_sinh_div_cosh]
  field_simp

private lemma hasDerivAt_two_add_tanh (x : ℝ) :
    HasDerivAt (fun y ↦ 2 + Real.tanh y) (1 - Real.tanh x ^ 2) x := by
  simpa using (hasDerivAt_tanh x).const_add 2

private lemma hasDerivAt_one_sub_tanh_sq (x : ℝ) :
    HasDerivAt (fun y ↦ 1 - Real.tanh y ^ 2) (-2 * Real.tanh x * (1 - Real.tanh x ^ 2)) x := by
  have hsq : HasDerivAt (fun y ↦ Real.tanh y ^ 2) (2 * Real.tanh x * (1 - Real.tanh x ^ 2)) x := by
    simpa [pow_one, mul_assoc] using (hasDerivAt_tanh x).fun_pow 2
  convert (hasDerivAt_const x (1 : ℝ)).fun_sub hsq using 1
  ring

private lemma hasDerivAt_ceR_slice (x : ℝ) :
    HasDerivAt (fun y ↦ (2 + Real.tanh y) * (1 - Real.tanh y ^ 2))
      ((1 - 4 * Real.tanh x - 3 * Real.tanh x ^ 2) * (1 - Real.tanh x ^ 2)) x := by
  convert (hasDerivAt_two_add_tanh x).mul (hasDerivAt_one_sub_tanh_sq x) using 1
  ring

private lemma counterexampleU_contDiff {n : ℕ∞ω} : ContDiff ℝ n counterexampleU := by
  have hu : counterexampleU = fun p : ℝ × ℝ ↦ 2 + Real.tanh p.2 :=
    funext counterexampleU_def
  rw [hu]
  exact contDiff_const.add (contDiff_tanh.comp contDiff_snd)

private lemma timeDeriv_counterexampleU (p : ℝ × ℝ) :
    timeDeriv 1 counterexampleU p = 0 := by
  rw [timeDeriv_def]
  have hslice : (fun s : ℝ ↦ counterexampleU (s, p.2)) = fun _ ↦ 2 + Real.tanh p.2 :=
    funext fun s ↦ counterexampleU_def (s, p.2)
  rw [hslice]
  simp

private lemma spaceDeriv_counterexampleU (p : ℝ × ℝ) :
    spaceDeriv counterexampleU p = 1 - Real.tanh p.2 ^ 2 := by
  rw [spaceDeriv_def]
  have hslice : (fun y : ℝ ↦ counterexampleU (p.1, y)) = fun y ↦ 2 + Real.tanh y :=
    funext fun y ↦ counterexampleU_def (p.1, y)
  rw [hslice]
  exact (hasDerivAt_two_add_tanh p.2).deriv

/-! ### 2. Verification of Section 4.2 Assumptions and Generalized PDE -/

/-- Regularity and slab bounds for `counterexampleU`: `u ∈ C²([0, 1] × ℝ)` and `1 ≤ u ≤ 3`. -/
theorem counterexampleU_regularity :
    ContDiffOn ℝ 2 counterexampleU (Set.Icc 0 1 ×ˢ Set.univ) ∧
      ∀ p ∈ Set.Icc 0 1 ×ˢ Set.univ, 1 ≤ counterexampleU p ∧ counterexampleU p ≤ 3 := by
  refine ⟨counterexampleU_contDiff.contDiffOn, fun p _ ↦ ?_⟩
  rw [counterexampleU_def]
  have hlt := abs_lt.mp (Real.abs_tanh_lt_one p.2)
  exact ⟨by linarith, by linarith⟩

/-- Verification of the generalized wave-speed hypotheses `\eqref{c-con1}`–`\eqref{c-con3}` for
`counterexampleC` with `a = 1`. -/
theorem counterexampleC_assumptions :
    ContinuousOn counterexampleC (Set.Ici 0) ∧
      ContDiffOn ℝ 2 counterexampleC (Set.Ioi 0) ∧
      ∀ K > 0, ∃ C₁ > 0, ∃ C₂ > 0, ∃ C₃ > 0, ∃ C₄ > 0,
        (∀ θ ∈ Set.Icc 0 K, C₁ * θ ^ (1 : ℝ) ≤ counterexampleC θ ∧ counterexampleC θ ≤ C₂) ∧
        (∀ θ ∈ Set.Ioc 0 K, |deriv counterexampleC θ| ≤ C₃ * θ ^ ((1 : ℝ) - 1)) ∧
        (∀ θ ∈ Set.Ioc 0 K, |deriv (deriv counterexampleC) θ| ≤ C₄ * θ ^ ((1 : ℝ) - 2)) := by
  have hc_id : counterexampleC = id := funext counterexampleC_def
  refine ⟨?_, ?_, fun K hK ↦ ?_⟩
  · rw [hc_id]; exact continuous_id.continuousOn
  · rw [hc_id]; exact contDiff_id.contDiffOn
  · refine ⟨1, one_pos, K + 1, by linarith, 1, one_pos, 1, one_pos, ?_, ?_, ?_⟩
    · intro θ hθ
      rw [counterexampleC_def, Real.rpow_one, one_mul]
      exact ⟨le_rfl, by linarith [hθ.2]⟩
    · intro θ _
      have hdc : deriv counterexampleC θ = 1 := by rw [hc_id]; simp
      rw [hdc, sub_self, Real.rpow_zero, mul_one, abs_one]
    · intro θ hθ
      have hddc : deriv (deriv counterexampleC) θ = 0 := by
        have hdc_fun : deriv counterexampleC = fun _ ↦ (1 : ℝ) := by
          rw [hc_id]; ext y; simp
        rw [hdc_fun, deriv_const]
      rw [hddc, abs_zero, one_mul]
      exact (Real.rpow_pos_of_pos hθ.1 _).le

/-- Verification of the generalized source hypotheses `\eqref{f-con23}`–`\eqref{f-con24}` for
`counterexampleF` with `a = 1`. -/
theorem counterexampleF_assumptions :
    ContinuousOn counterexampleF (Set.Ici 0) ∧
      ContDiffOn ℝ 1 counterexampleF (Set.Ioi 0) ∧
      ∀ K > 0, ∃ C₅ > 0, ∃ C₆ > 0,
        (∀ θ ∈ Set.Icc 0 K, |counterexampleF θ| ≤ C₅ * θ ^ (1 : ℝ)) ∧
        (∀ θ ∈ Set.Ioc 0 K, |deriv counterexampleF θ| ≤ C₆ * θ ^ ((1 : ℝ) - 1)) := by
  have hF_cd : ContDiff ℝ 1 counterexampleF := by
    have hF_eq : counterexampleF = fun θ ↦ -2 * θ * (1 - (θ - 2) ^ 2 - θ * (θ - 2)) :=
      funext counterexampleF_def
    rw [hF_eq]
    fun_prop
  refine ⟨hF_cd.continuous.continuousOn, hF_cd.contDiffOn, fun K hK ↦ ?_⟩
  refine ⟨4 * K ^ 2 + 12 * K + 6, by positivity, 12 * K ^ 2 + 24 * K + 6, by positivity, ?_, ?_⟩
  · intro θ hθ
    have hF_poly : counterexampleF θ = θ * (4 * θ ^ 2 - 12 * θ + 6) := by
      rw [counterexampleF_def]; ring
    have hq_bound : |4 * θ ^ 2 - 12 * θ + 6| ≤ 4 * K ^ 2 + 12 * K + 6 := by
      have hθ0 : 0 ≤ θ := hθ.1
      have hθK : θ ≤ K := hθ.2
      have hsq : θ ^ 2 ≤ K ^ 2 := by nlinarith
      calc |4 * θ ^ 2 - 12 * θ + 6|
          ≤ |4 * θ ^ 2 - 12 * θ| + |6| := abs_add_le _ _
        _ ≤ (|4 * θ ^ 2| + |12 * θ|) + 6 := by
            gcongr
            · exact abs_sub _ _
            · norm_num
        _ = 4 * θ ^ 2 + 12 * θ + 6 := by
            rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
        _ ≤ 4 * K ^ 2 + 12 * K + 6 := by linarith
    rw [hF_poly, abs_mul, abs_of_nonneg hθ.1, Real.rpow_one, mul_comm]
    exact mul_le_mul_of_nonneg_right hq_bound hθ.1
  · intro θ hθ
    have hF_poly_fun : counterexampleF = fun t ↦ 4 * t ^ 3 - 12 * t ^ 2 + 6 * t :=
      funext fun t ↦ by rw [counterexampleF_def]; ring
    have hderiv : deriv counterexampleF θ = 12 * θ ^ 2 - 24 * θ + 6 := by
      rw [hF_poly_fun]
      have hd1 : HasDerivAt (fun t : ℝ ↦ 4 * t ^ 3) (12 * θ ^ 2) θ := by
        convert ((hasDerivAt_pow 3 θ).const_mul 4) using 1; ring
      have hd2 : HasDerivAt (fun t : ℝ ↦ 12 * t ^ 2) (24 * θ) θ := by
        convert ((hasDerivAt_pow 2 θ).const_mul 12) using 1; ring
      have hd3 : HasDerivAt (fun t : ℝ ↦ 6 * t) 6 θ := by
        simpa using (hasDerivAt_id θ).const_mul 6
      exact ((hd1.fun_sub hd2).fun_add hd3).deriv
    rw [hderiv, sub_self, Real.rpow_zero, mul_one]
    have hθ0 : 0 ≤ θ := hθ.1.le
    have hθK : θ ≤ K := hθ.2
    have hsq : θ ^ 2 ≤ K ^ 2 := by nlinarith
    calc |12 * θ ^ 2 - 24 * θ + 6|
        ≤ |12 * θ ^ 2 - 24 * θ| + |6| := abs_add_le _ _
      _ ≤ (|12 * θ ^ 2| + |24 * θ|) + 6 := by
          gcongr
          · exact abs_sub _ _
          · norm_num
      _ = 12 * θ ^ 2 + 24 * θ + 6 := by
          rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
      _ ≤ 12 * K ^ 2 + 24 * K + 6 := by linarith

/-- Verification of initial-data regularity (`ContDiff ℝ 2`, `IsC1b`) and `\eqref{ini-con}`–
`\eqref{ab2}` for `(counterexampleU (0, ·), timeDeriv 1 counterexampleU (0, ·))` with `a = 1`,
`α = 0`, `β = 0`, `c₁ = 1`, `c₂ = 3`, `c₃ = 3`, `c₄ = 10`. -/
theorem counterexample_init_assumptions :
    ContDiff ℝ 2 (fun x ↦ counterexampleU (0, x)) ∧
      IsC1b (fun x ↦ timeDeriv 1 counterexampleU (0, x)) ∧
      (0 : ℝ) ≤ 0 ∧ (1 : ℝ) * 0 ≤ 0 ∧
      (∀ x : ℝ, (1 : ℝ) * japaneseBracket x ^ (-(0 : ℝ)) ≤ counterexampleU (0, x) ∧
        counterexampleU (0, x) ≤ 3) ∧
      (∀ x : ℝ, |timeDeriv 1 counterexampleU (0, x) +
          counterexampleU (0, x) ^ (1 : ℝ) * deriv (fun y ↦ counterexampleU (0, y)) x| ≤
          3 * japaneseBracket x ^ (-(0 : ℝ))) ∧
      (∀ x : ℝ, |timeDeriv 1 counterexampleU (0, x) -
          counterexampleU (0, x) ^ (1 : ℝ) * deriv (fun y ↦ counterexampleU (0, y)) x| ≤
          3 * japaneseBracket x ^ (-(0 : ℝ))) ∧
      (∀ x : ℝ, |deriv (fun y ↦ timeDeriv 1 counterexampleU (0, y) +
          counterexampleU (0, y) ^ (1 : ℝ) * deriv (fun z ↦ counterexampleU (0, z)) y) x| ≤
          10 * japaneseBracket x ^ (-gammaExp 1 0)) ∧
      (∀ x : ℝ, |deriv (fun y ↦ timeDeriv 1 counterexampleU (0, y) -
          counterexampleU (0, y) ^ (1 : ℝ) * deriv (fun z ↦ counterexampleU (0, z)) y) x| ≤
          10 * japaneseBracket x ^ (-gammaExp 1 0)) := by
  have hu0_eq : (fun x : ℝ ↦ counterexampleU (0, x)) = fun x ↦ 2 + Real.tanh x :=
    funext fun x ↦ counterexampleU_def (0, x)
  have hu0_cd : ContDiff ℝ 2 (fun x ↦ counterexampleU (0, x)) := by
    rw [hu0_eq]; exact contDiff_const.add contDiff_tanh
  have hu1_eq : (fun x : ℝ ↦ timeDeriv 1 counterexampleU (0, x)) = fun _ ↦ 0 :=
    funext fun x ↦ timeDeriv_counterexampleU (0, x)
  have hu1_c1b : IsC1b (fun x ↦ timeDeriv 1 counterexampleU (0, x)) := by
    rw [isC1b_iff, hu1_eq]
    refine ⟨contDiff_const, 1, fun x ↦ ?_⟩
    simp [timeDeriv_counterexampleU]
  have hdu0 : ∀ x : ℝ, deriv (fun y ↦ counterexampleU (0, y)) x = 1 - Real.tanh x ^ 2 := by
    intro x
    rw [hu0_eq]
    exact (hasDerivAt_two_add_tanh x).deriv
  have hg_eq : (fun y : ℝ ↦ timeDeriv 1 counterexampleU (0, y) +
      counterexampleU (0, y) ^ (1 : ℝ) * deriv (fun z ↦ counterexampleU (0, z)) y) =
      fun y ↦ (2 + Real.tanh y) * (1 - Real.tanh y ^ 2) := by
    ext y
    rw [timeDeriv_counterexampleU, zero_add, counterexampleU_def, Real.rpow_one, hdu0]
  have hgm_eq : (fun y : ℝ ↦ timeDeriv 1 counterexampleU (0, y) -
      counterexampleU (0, y) ^ (1 : ℝ) * deriv (fun z ↦ counterexampleU (0, z)) y) =
      fun y ↦ -((2 + Real.tanh y) * (1 - Real.tanh y ^ 2)) := by
    ext y
    rw [timeDeriv_counterexampleU, zero_sub, counterexampleU_def, Real.rpow_one, hdu0]
  have hpm_bound : ∀ x : ℝ, |(2 + Real.tanh x) * (1 - Real.tanh x ^ 2)| ≤ 3 := by
    intro x
    have hlt := abs_lt.mp (Real.abs_tanh_lt_one x)
    have hw_sq_lt : Real.tanh x ^ 2 < 1 := Real.tanh_sq_lt_one x
    have hw_sq_nn : 0 ≤ Real.tanh x ^ 2 := sq_nonneg _
    rw [abs_of_nonneg (mul_nonneg (by linarith) (by linarith))]
    nlinarith
  have hd_bound : ∀ x : ℝ,
      |(1 - 4 * Real.tanh x - 3 * Real.tanh x ^ 2) * (1 - Real.tanh x ^ 2)| ≤ 10 := by
    intro x
    have hlt := abs_lt.mp (Real.abs_tanh_lt_one x)
    have hw_sq_lt : Real.tanh x ^ 2 < 1 := Real.tanh_sq_lt_one x
    have hw_sq_nn : 0 ≤ Real.tanh x ^ 2 := sq_nonneg _
    have hfac1 : |1 - 4 * Real.tanh x - 3 * Real.tanh x ^ 2| ≤ 8 := by
      rw [abs_le]; constructor <;> linarith
    have hfac2 : |1 - Real.tanh x ^ 2| ≤ 1 := by
      rw [abs_of_nonneg (by linarith)]; linarith
    rw [abs_mul]
    calc |1 - 4 * Real.tanh x - 3 * Real.tanh x ^ 2| * |1 - Real.tanh x ^ 2|
        ≤ 8 * 1 := mul_le_mul hfac1 hfac2 (abs_nonneg _) (by norm_num)
      _ ≤ 10 := by norm_num
  refine ⟨hu0_cd, hu1_c1b, le_rfl, by norm_num, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    have hlt := abs_lt.mp (Real.abs_tanh_lt_one x)
    rw [neg_zero, Real.rpow_zero, mul_one, counterexampleU_def]
    exact ⟨by linarith, by linarith⟩
  · intro x
    rw [timeDeriv_counterexampleU, zero_add, counterexampleU_def, Real.rpow_one, hdu0, neg_zero,
      Real.rpow_zero, mul_one]
    exact hpm_bound x
  · intro x
    rw [timeDeriv_counterexampleU, zero_sub, counterexampleU_def, Real.rpow_one, hdu0, neg_zero,
      Real.rpow_zero, mul_one, abs_neg]
    exact hpm_bound x
  · intro x
    rw [hg_eq, (hasDerivAt_ceR_slice x).deriv, gammaExp_of_one_le le_rfl, neg_zero,
      Real.rpow_zero, mul_one]
    exact hd_bound x
  · intro x
    rw [hgm_eq, deriv.fun_neg, abs_neg, (hasDerivAt_ceR_slice x).deriv,
      gammaExp_of_one_le le_rfl, neg_zero, Real.rpow_zero, mul_one]
    exact hd_bound x

/-- `counterexampleU` solves the generalized quasilinear wave equation
`∂_t² u = ∂_x(c(u)² ∂_x u) + F(u) ∂_x u` on `[0, 1] × ℝ`. -/
theorem counterexampleU_solves_pde :
    ∀ p ∈ Set.Icc 0 1 ×ˢ Set.univ,
      timeDeriv 1 (timeDeriv 1 counterexampleU) p =
        spaceDeriv (fun q ↦ counterexampleC (counterexampleU q) ^ 2 *
          spaceDeriv counterexampleU q) p +
          counterexampleF (counterexampleU p) * spaceDeriv counterexampleU p := by
  intro p _
  have htt : timeDeriv 1 (timeDeriv 1 counterexampleU) p = 0 := by
    have h0 : timeDeriv 1 counterexampleU = fun _ ↦ 0 := funext timeDeriv_counterexampleU
    rw [h0, timeDeriv_const]
  have hflux_eq : (fun y : ℝ ↦ counterexampleC (counterexampleU (p.1, y)) ^ 2 *
      spaceDeriv counterexampleU (p.1, y)) =
      fun y ↦ (2 + Real.tanh y) ^ 2 * (1 - Real.tanh y ^ 2) := by
    ext y
    rw [counterexampleC_def, counterexampleU_def, spaceDeriv_counterexampleU]
  have hflux_deriv :
      spaceDeriv (fun q ↦ counterexampleC (counterexampleU q) ^ 2 *
        spaceDeriv counterexampleU q) p =
        2 * (2 + Real.tanh p.2) *
          (1 - Real.tanh p.2 ^ 2 - (2 + Real.tanh p.2) * Real.tanh p.2) *
          (1 - Real.tanh p.2 ^ 2) := by
    rw [spaceDeriv_def, hflux_eq]
    have h1 : HasDerivAt (fun y ↦ (2 + Real.tanh y) ^ 2)
        (2 * (2 + Real.tanh p.2) * (1 - Real.tanh p.2 ^ 2)) p.2 := by
      simpa [pow_one, mul_assoc] using (hasDerivAt_two_add_tanh p.2).fun_pow 2
    convert (h1.mul (hasDerivAt_one_sub_tanh_sq p.2)).deriv using 1
    ring
  rw [htt, hflux_deriv, counterexampleF_def, counterexampleU_def, spaceDeriv_counterexampleU]
  ring

/-- Bundled verification that `(counterexampleU, counterexampleC, counterexampleF)` satisfies
every hypothesis of Section 4.2 (`\eqref{c-con1}`–`\eqref{c-con3}`,
`\eqref{f-con23}`–`\eqref{f-con24}`, initial-data bounds `\eqref{ini-con}`–`\eqref{ab2}`,
regularity, and the generalized PDE on `[0, 1] × ℝ`). -/
theorem counterexample_fs_c_assumptions :
    (ContDiffOn ℝ 2 counterexampleU (Set.Icc 0 1 ×ˢ Set.univ) ∧
      ∀ p ∈ Set.Icc 0 1 ×ˢ Set.univ, 1 ≤ counterexampleU p ∧ counterexampleU p ≤ 3) ∧
    (ContinuousOn counterexampleC (Set.Ici 0) ∧
      ContDiffOn ℝ 2 counterexampleC (Set.Ioi 0) ∧
      ∀ K > 0, ∃ C₁ > 0, ∃ C₂ > 0, ∃ C₃ > 0, ∃ C₄ > 0,
        (∀ θ ∈ Set.Icc 0 K, C₁ * θ ^ (1 : ℝ) ≤ counterexampleC θ ∧ counterexampleC θ ≤ C₂) ∧
        (∀ θ ∈ Set.Ioc 0 K, |deriv counterexampleC θ| ≤ C₃ * θ ^ ((1 : ℝ) - 1)) ∧
        (∀ θ ∈ Set.Ioc 0 K, |deriv (deriv counterexampleC) θ| ≤ C₄ * θ ^ ((1 : ℝ) - 2))) ∧
    (ContinuousOn counterexampleF (Set.Ici 0) ∧
      ContDiffOn ℝ 1 counterexampleF (Set.Ioi 0) ∧
      ∀ K > 0, ∃ C₅ > 0, ∃ C₆ > 0,
        (∀ θ ∈ Set.Icc 0 K, |counterexampleF θ| ≤ C₅ * θ ^ (1 : ℝ)) ∧
        (∀ θ ∈ Set.Ioc 0 K, |deriv counterexampleF θ| ≤ C₆ * θ ^ ((1 : ℝ) - 1))) ∧
    (ContDiff ℝ 2 (fun x ↦ counterexampleU (0, x)) ∧
      IsC1b (fun x ↦ timeDeriv 1 counterexampleU (0, x)) ∧
      (0 : ℝ) ≤ 0 ∧ (1 : ℝ) * 0 ≤ 0 ∧
      (∀ x : ℝ, (1 : ℝ) * japaneseBracket x ^ (-(0 : ℝ)) ≤ counterexampleU (0, x) ∧
        counterexampleU (0, x) ≤ 3) ∧
      (∀ x : ℝ, |timeDeriv 1 counterexampleU (0, x) +
          counterexampleU (0, x) ^ (1 : ℝ) * deriv (fun y ↦ counterexampleU (0, y)) x| ≤
          3 * japaneseBracket x ^ (-(0 : ℝ))) ∧
      (∀ x : ℝ, |timeDeriv 1 counterexampleU (0, x) -
          counterexampleU (0, x) ^ (1 : ℝ) * deriv (fun y ↦ counterexampleU (0, y)) x| ≤
          3 * japaneseBracket x ^ (-(0 : ℝ))) ∧
      (∀ x : ℝ, |deriv (fun y ↦ timeDeriv 1 counterexampleU (0, y) +
          counterexampleU (0, y) ^ (1 : ℝ) * deriv (fun z ↦ counterexampleU (0, z)) y) x| ≤
          10 * japaneseBracket x ^ (-gammaExp 1 0)) ∧
      (∀ x : ℝ, |deriv (fun y ↦ timeDeriv 1 counterexampleU (0, y) -
          counterexampleU (0, y) ^ (1 : ℝ) * deriv (fun z ↦ counterexampleU (0, z)) y) x| ≤
          10 * japaneseBracket x ^ (-gammaExp 1 0))) ∧
    (∀ p ∈ Set.Icc 0 1 ×ˢ Set.univ,
      timeDeriv 1 (timeDeriv 1 counterexampleU) p =
        spaceDeriv (fun q ↦ counterexampleC (counterexampleU q) ^ 2 *
          spaceDeriv counterexampleU q) p +
          counterexampleF (counterexampleU p) * spaceDeriv counterexampleU p) :=
  ⟨counterexampleU_regularity, counterexampleC_assumptions, counterexampleF_assumptions,
    counterexample_init_assumptions, counterexampleU_solves_pde⟩

/-! ### 3. Disproof of Printed `\eqref{fs-c}` and Verification of Repaired System -/

private lemma counterexampleR_eq (p : ℝ × ℝ) :
    counterexampleR p = (2 + Real.tanh p.2) * (1 - Real.tanh p.2 ^ 2) := by
  rw [counterexampleR_def, timeDeriv_counterexampleU, zero_add, counterexampleC_def,
    counterexampleU_def, spaceDeriv_counterexampleU]

private lemma counterexampleS_eq (p : ℝ × ℝ) :
    counterexampleS p = -((2 + Real.tanh p.2) * (1 - Real.tanh p.2 ^ 2)) := by
  rw [counterexampleS_def, timeDeriv_counterexampleU, zero_sub, counterexampleC_def,
    counterexampleU_def, spaceDeriv_counterexampleU]

/-- **Disproof of printed `\eqref{fs-c}`** (`main.tex` lines 897–904): at
`(1, 0) ∈ [0, 1] × ℝ`, both printed equations evaluate to `-2 = -6` and therefore fail. -/
theorem counterexample_printed_fs_c :
    ((1 : ℝ), (0 : ℝ)) ∈ Set.Icc (0 : ℝ) 1 ×ˢ (Set.univ : Set ℝ) ∧
    timeDeriv 1 counterexampleR (1, 0) -
      counterexampleU (1, 0) ^ (1 : ℝ) * spaceDeriv counterexampleR (1, 0) = -2 ∧
    (deriv counterexampleC (counterexampleU (1, 0)) /
        (2 * counterexampleC (counterexampleU (1, 0)))) *
        (counterexampleR (1, 0) * counterexampleS (1, 0) - counterexampleS (1, 0) ^ 2) +
      counterexampleF (counterexampleU (1, 0)) *
        (counterexampleR (1, 0) - counterexampleS (1, 0)) /
        (2 * counterexampleC (counterexampleU (1, 0))) = -6 ∧
    timeDeriv 1 counterexampleR (1, 0) -
      counterexampleU (1, 0) ^ (1 : ℝ) * spaceDeriv counterexampleR (1, 0) ≠
      (deriv counterexampleC (counterexampleU (1, 0)) /
        (2 * counterexampleC (counterexampleU (1, 0)))) *
        (counterexampleR (1, 0) * counterexampleS (1, 0) - counterexampleS (1, 0) ^ 2) +
      counterexampleF (counterexampleU (1, 0)) *
        (counterexampleR (1, 0) - counterexampleS (1, 0)) /
        (2 * counterexampleC (counterexampleU (1, 0))) ∧
    timeDeriv 1 counterexampleS (1, 0) +
      counterexampleU (1, 0) ^ (1 : ℝ) * spaceDeriv counterexampleS (1, 0) = -2 ∧
    (deriv counterexampleC (counterexampleU (1, 0)) /
        (2 * counterexampleC (counterexampleU (1, 0)))) *
        (counterexampleR (1, 0) * counterexampleS (1, 0) - counterexampleR (1, 0) ^ 2) +
      counterexampleF (counterexampleU (1, 0)) *
        (counterexampleR (1, 0) - counterexampleS (1, 0)) /
        (2 * counterexampleC (counterexampleU (1, 0))) = -6 ∧
    timeDeriv 1 counterexampleS (1, 0) +
      counterexampleU (1, 0) ^ (1 : ℝ) * spaceDeriv counterexampleS (1, 0) ≠
      (deriv counterexampleC (counterexampleU (1, 0)) /
        (2 * counterexampleC (counterexampleU (1, 0)))) *
        (counterexampleR (1, 0) * counterexampleS (1, 0) - counterexampleR (1, 0) ^ 2) +
      counterexampleF (counterexampleU (1, 0)) *
        (counterexampleR (1, 0) - counterexampleS (1, 0)) /
        (2 * counterexampleC (counterexampleU (1, 0))) := by
  have hmem : ((1 : ℝ), (0 : ℝ)) ∈ Set.Icc (0 : ℝ) 1 ×ˢ (Set.univ : Set ℝ) :=
    ⟨⟨zero_le_one, le_rfl⟩, mem_univ _⟩
  have hu10 : counterexampleU (1, 0) = 2 := by
    rw [counterexampleU_def]; simp
  have hc10 : counterexampleC (counterexampleU (1, 0)) = 2 := by
    rw [counterexampleC_def, hu10]
  have hdc10 : deriv counterexampleC (counterexampleU (1, 0)) = 1 := by
    have hc_id : counterexampleC = id := funext counterexampleC_def
    rw [hc_id]; simp
  have hF10 : counterexampleF (counterexampleU (1, 0)) = -4 := by
    rw [hu10, counterexampleF_def]; norm_num
  have hR10 : counterexampleR (1, 0) = 2 := by
    rw [counterexampleR_eq]; simp
  have hS10 : counterexampleS (1, 0) = -2 := by
    rw [counterexampleS_eq]; simp
  have hRt10 : timeDeriv 1 counterexampleR (1, 0) = 0 := by
    rw [timeDeriv_def]
    have hslice : (fun s : ℝ ↦ counterexampleR (s, (0 : ℝ))) = fun _ ↦ 2 :=
      funext fun s ↦ by rw [counterexampleR_eq]; simp
    rw [hslice]; simp
  have hSt10 : timeDeriv 1 counterexampleS (1, 0) = 0 := by
    rw [timeDeriv_def]
    have hslice : (fun s : ℝ ↦ counterexampleS (s, (0 : ℝ))) = fun _ ↦ -2 :=
      funext fun s ↦ by rw [counterexampleS_eq]; simp
    rw [hslice]; simp
  have hRx_at0 :
      HasDerivAt (fun y : ℝ ↦ (2 + Real.tanh y) * (1 - Real.tanh y ^ 2)) 1 0 := by
    simpa using hasDerivAt_ceR_slice 0
  have hRx10 : spaceDeriv counterexampleR (1, 0) = 1 := by
    rw [spaceDeriv_def]
    have hslice : (fun y : ℝ ↦ counterexampleR (1, y)) =
        fun y ↦ (2 + Real.tanh y) * (1 - Real.tanh y ^ 2) :=
      funext fun y ↦ counterexampleR_eq (1, y)
    rw [hslice]
    exact hRx_at0.deriv
  have hSx10 : spaceDeriv counterexampleS (1, 0) = -1 := by
    rw [spaceDeriv_def]
    have hslice : (fun y : ℝ ↦ counterexampleS (1, y)) =
        fun y ↦ -((2 + Real.tanh y) * (1 - Real.tanh y ^ 2)) :=
      funext fun y ↦ counterexampleS_eq (1, y)
    rw [hslice]
    exact hRx_at0.neg.deriv
  have hlhs1 : timeDeriv 1 counterexampleR (1, 0) -
      counterexampleU (1, 0) ^ (1 : ℝ) * spaceDeriv counterexampleR (1, 0) = -2 := by
    rw [hRt10, hu10, Real.rpow_one, hRx10]; norm_num
  have hrhs1 : (deriv counterexampleC (counterexampleU (1, 0)) /
      (2 * counterexampleC (counterexampleU (1, 0)))) *
      (counterexampleR (1, 0) * counterexampleS (1, 0) - counterexampleS (1, 0) ^ 2) +
      counterexampleF (counterexampleU (1, 0)) *
      (counterexampleR (1, 0) - counterexampleS (1, 0)) /
      (2 * counterexampleC (counterexampleU (1, 0))) = -6 := by
    rw [hdc10, hc10, hR10, hS10, hF10]; norm_num
  have hlhs2 : timeDeriv 1 counterexampleS (1, 0) +
      counterexampleU (1, 0) ^ (1 : ℝ) * spaceDeriv counterexampleS (1, 0) = -2 := by
    rw [hSt10, hu10, Real.rpow_one, hSx10]; norm_num
  have hrhs2 : (deriv counterexampleC (counterexampleU (1, 0)) /
      (2 * counterexampleC (counterexampleU (1, 0)))) *
      (counterexampleR (1, 0) * counterexampleS (1, 0) - counterexampleR (1, 0) ^ 2) +
      counterexampleF (counterexampleU (1, 0)) *
      (counterexampleR (1, 0) - counterexampleS (1, 0)) /
      (2 * counterexampleC (counterexampleU (1, 0))) = -6 := by
    rw [hdc10, hc10, hR10, hS10, hF10]; norm_num
  refine ⟨hmem, hlhs1, hrhs1, ?_, hlhs2, hrhs2, ?_⟩
  · rw [hlhs1, hrhs1]; norm_num
  · rw [hlhs2, hrhs2]; norm_num

/-- Verification via `repaired_fs_c_identity` that `(counterexampleU, counterexampleR,
counterexampleS)` satisfies the repaired generalized transport equations everywhere on
`[0, 1] × ℝ`. -/
theorem counterexample_repaired_fs_c :
    ∀ p ∈ Set.Icc 0 1 ×ˢ Set.univ,
      timeDeriv 1 counterexampleR p -
        counterexampleC (counterexampleU p) * spaceDeriv counterexampleR p =
        (deriv counterexampleC (counterexampleU p) /
          (2 * counterexampleC (counterexampleU p))) *
          (counterexampleR p ^ 2 - counterexampleR p * counterexampleS p) +
          counterexampleF (counterexampleU p) *
            (counterexampleR p - counterexampleS p) /
            (2 * counterexampleC (counterexampleU p)) ∧
      timeDeriv 1 counterexampleS p +
        counterexampleC (counterexampleU p) * spaceDeriv counterexampleS p =
        (deriv counterexampleC (counterexampleU p) /
          (2 * counterexampleC (counterexampleU p))) *
          (counterexampleS p ^ 2 - counterexampleR p * counterexampleS p) +
          counterexampleF (counterexampleU p) *
            (counterexampleR p - counterexampleS p) /
            (2 * counterexampleC (counterexampleU p)) := by
  have hu2 := counterexampleU_regularity.1
  have hupos : ∀ p ∈ Set.Icc 0 1 ×ˢ Set.univ, 0 < counterexampleU p := fun p hp ↦
    lt_of_lt_of_le zero_lt_one (counterexampleU_regularity.2 p hp).1
  have hc1 : ContDiffOn ℝ 1 counterexampleC (Set.Ioi 0) :=
    counterexampleC_assumptions.2.1.of_le (by norm_num)
  have hcne : ∀ p ∈ Set.Icc 0 1 ×ˢ Set.univ, counterexampleC (counterexampleU p) ≠ 0 :=
    fun p hp ↦ by rw [counterexampleC_def]; exact (hupos p hp).ne'
  exact repaired_fs_c_identity zero_lt_one hu2 hc1 hupos hcne counterexampleU_solves_pde
    (fun p _ ↦ counterexampleR_def p) (fun p _ ↦ counterexampleS_def p)

end Papers.arxiv_2203_08100
