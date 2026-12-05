module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arghya Datta, "On the distribution of
   polynomials having a given number of irreducible factors over finite fields",
   arXiv:2206.12743, https://arxiv.org/abs/2206.12743, DOI:
   https://doi.org/10.1007/s40993-022-00423-9. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_12743.EulerCofactor
public import Papers.arxiv_2206_12743.RootFreeEstimates

import PaperLib.Analysis.SpecialFunctions.StirlingGamma
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.ExponentialBounds
import Papers.arxiv_2206_12743.ContourLemmas
import Papers.arxiv_2206_12743.GenFun
import Papers.arxiv_2206_12743.SelbergDelange

/-!
# Degree-`≥ 3` Auxiliary Polynomials and Saddle-Point Bounds over `ZMod 2` (`arxiv-2206.12743`)

Analytic comparison machinery over $\mathbb{F}_2$ (`ZMod 2`), proved under standard Lean axioms,
isolating the simple pole of $h(z)$ (`rootFreeEulerH (ZMod 2)`) at $z = 4$ induced by the unique
monic quadratic irreducible $X^2 + X + 1 \in \mathbb{F}_2[X]$. Passing to the degree-$\ge 3$ Euler
factor `degGeEulerH (ZMod 2) 3` extends the disk of holomorphicity from $|z| < 4$ to $|z| < 8$,
covering the saddle-point radius $r = j / \log n \le 2 e < 8$.

## Main declarations

* `degGeThreePolyQ`, `degGeThreePolyQ_def`, `degGeThreePolyQ_zero`, `degGeThreePolyQ_one`:
  degree-$\ge 3$ auxiliary polynomial $Q_{3, j}(X)$ over `ZMod 2` and boundary evaluations.
* `polyQ_zmod_two_sub_quarter_eq_degGeThreePolyQ`, `hasDerivAt_degGeThreePolyQ_of_two_le`,
  `exists_abs_degGeThreePolyQ_le`: exact recurrence $Q_j(X) - \frac{1}{4} Q_{j - 1}(X) =
  Q_{3, j}(X)$ over `ZMod 2`, derivative identity, and uniform factorial-monomial bound on
  $1 \le j \le 2 e X$.
* `exists_degGeMonicOmegaCount_three_zmod_two_sub_le`: uniform saddle-point approximation for
  `degGeMonicOmegaCount (ZMod 2) 3 n j` across $j \le 2 e \log n$.
* `exists_three_polyQ_sub_four_degGeThreePolyQ_ge`, `exists_polyQ_zmod_two_div_sub_ge`: exponential
  lower bounds at the $z = 4$ pole on $5 Y \le k \le 2 e Y$ and mean-value shift differences.

## Source correspondence

* `main-6.tex` (`arXiv:2206.12743`): Remark `\label{Y}` (lines
  574–576) and Section B.3–B.5 (`\label{lj}`, lines 730–832).

## Formalization Notes

* Supports the `ZMod 2` sharpness counterexamples in `CharacteristicTwoSharpness.lean` showing why
  the standalone statements of `\label{l11}`, and `\label{l13}` require the standing
  hypothesis $q > 2$ from `\label{l10}` (documented in `README.md#formalization-notes`).
-/

public section

open Filter Set
open scoped Real Topology

namespace Papers.arxiv_2206_12743

open Polynomial

private lemma abs_re_div_factorial_le (z : ℂ) (m : ℕ) :
    |z.re / (m.factorial : ℝ)| ≤ ‖z / (m.factorial : ℂ)‖ := by
  rw [abs_div, show |(m.factorial : ℝ)| = (m.factorial : ℝ) from abs_of_nonneg (Nat.cast_nonneg _),
    norm_div, Complex.norm_natCast]
  exact div_le_div_of_nonneg_right (Complex.abs_re_le_norm z) (Nat.cast_nonneg _)

private lemma factorial_le_pow_mul_factorial_sub {N m : ℕ} (hm : m ≤ N) :
    N.factorial ≤ N ^ m * (N - m).factorial := by
  induction m with
  | zero => simp
  | succ k ih =>
    calc N.factorial ≤ N ^ k * (N - k).factorial := ih (Nat.le_of_succ_le hm)
      _ = N ^ k * ((N - (k + 1) + 1) * (N - (k + 1)).factorial) := by
          rw [show N - k = (N - (k + 1)) + 1 by omega, Nat.factorial_succ]
      _ ≤ N ^ k * (N * (N - (k + 1)).factorial) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))
      _ = N ^ (k + 1) * (N - (k + 1)).factorial := by rw [pow_succ]; ring

private lemma abs_sum_monomial_le_of_geom {a : ℕ → ℝ} {K R A : ℝ} (hK : 0 < K) (hR : 0 < R)
    (hA0 : 0 ≤ A) (hAR : A < R) (ha : ∀ m : ℕ, |a m| ≤ K * (1 / R) ^ m) {N : ℕ} {X : ℝ}
    (hX : 0 ≤ X) (hNX : (N : ℝ) ≤ A * X) :
    |∑ m ∈ Finset.range (N + 1), a m * (X ^ (N - m) / ((N - m).factorial : ℝ))| ≤
      (K * (1 - A / R)⁻¹) * (X ^ N / (N.factorial : ℝ)) := by
  set θ : ℝ := A / R
  have hθ0 : 0 ≤ θ := div_nonneg hA0 hR.le
  have hθ1 : θ < 1 := (div_lt_one hR).mpr hAR
  have hterm : ∀ m ∈ Finset.range (N + 1),
      |a m * (X ^ (N - m) / ((N - m).factorial : ℝ))| ≤
        (K * (X ^ N / (N.factorial : ℝ))) * θ ^ m := fun m hm ↦ by
    have hmN : m ≤ N := Nat.le_of_lt_succ (Finset.mem_range.mp hm)
    have hmon : X ^ (N - m) / ((N - m).factorial : ℝ) ≤ A ^ m * (X ^ N / (N.factorial : ℝ)) := by
      rw [← mul_div_assoc,
        div_le_div_iff₀ (Nat.cast_pos.mpr (N - m).factorial_pos) (Nat.cast_pos.mpr N.factorial_pos)]
      have hnat : (N.factorial : ℝ) ≤ (N : ℝ) ^ m * ((N - m).factorial : ℝ) := by
        exact_mod_cast factorial_le_pow_mul_factorial_sub hmN
      exact (mul_le_mul_of_nonneg_left hnat (pow_nonneg hX _)).trans
        ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (Nat.cast_nonneg N) hNX m) (by positivity)) (pow_nonneg hX _)).trans_eq
          (by rw [mul_pow, ← mul_assoc, mul_left_comm (X ^ (N - m)), ← pow_add,
            Nat.sub_add_cancel hmN]))
    rw [abs_mul, abs_of_nonneg (div_nonneg (pow_nonneg hX _) (Nat.cast_nonneg _))]
    have hθ_pow : (1 / R) ^ m * A ^ m = θ ^ m := by rw [← mul_pow]; dsimp [θ]; ring
    exact (mul_le_mul (ha m) hmon (by positivity) (by positivity)).trans_eq (by rw [← hθ_pow]; ring)
  exact (Finset.abs_sum_le_sum_abs _ _).trans (((Finset.sum_le_sum hterm).trans_eq
    (Finset.mul_sum _ _ _).symm).trans ((mul_le_mul_of_nonneg_left
      ((summable_geometric_of_lt_one hθ0 hθ1).sum_le_tsum _ fun _ _ ↦ pow_nonneg hθ0 _)
      (mul_nonneg hK.le (div_nonneg (pow_nonneg hX N) (Nat.cast_nonneg _)))).trans_eq
      (by rw [tsum_geometric_of_lt_one hθ0 hθ1]; dsimp [θ]; ring)))

private noncomputable def aZ2 (m : ℕ) : ℝ :=
  (iteratedDeriv m (rootFreeEulerH (ZMod 2)) 0).re / (m.factorial : ℝ)

private noncomputable def cZ2 (m : ℕ) : ℝ :=
  (iteratedDeriv m (degGeEulerH (ZMod 2) 3) 0).re / (m.factorial : ℝ)

/-- Degree-`≥ 3` auxiliary saddle-point polynomial $Q_{3, j}(X)$ over `ZMod 2` formed from the
Maclaurin coefficients of `degGeEulerH (ZMod 2) 3`. -/
noncomputable def degGeThreePolyQ (j : ℕ) (X : ℝ) : ℝ :=
  ∑ m ∈ Finset.range j,
    (iteratedDeriv m (degGeEulerH (ZMod 2) 3) 0).re /
      ((m.factorial : ℝ) * ((j - 1 - m).factorial : ℝ)) * X ^ (j - 1 - m)

/-- Definitional unfolding of `degGeThreePolyQ`. -/
theorem degGeThreePolyQ_def (j : ℕ) (X : ℝ) :
    degGeThreePolyQ j X =
      ∑ m ∈ Finset.range j,
        (iteratedDeriv m (degGeEulerH (ZMod 2) 3) 0).re /
          ((m.factorial : ℝ) * ((j - 1 - m).factorial : ℝ)) * X ^ (j - 1 - m) := by rfl

private lemma degGeThreePolyQ_eq_sum_cZ2 (j : ℕ) (X : ℝ) :
    degGeThreePolyQ j X =
      ∑ m ∈ Finset.range j, cZ2 m * (X ^ (j - 1 - m) / ((j - 1 - m).factorial : ℝ)) := by
  rw [degGeThreePolyQ_def]
  exact Finset.sum_congr rfl fun m _ ↦ by dsimp [cZ2]; ring

@[simp, grind =]
theorem degGeThreePolyQ_zero (X : ℝ) : degGeThreePolyQ 0 X = 0 := by
  simp [degGeThreePolyQ_def]

private lemma iteratedDeriv_degGeEulerH_three_zero_succ (k : ℕ) :
    iteratedDeriv (k + 1) (degGeEulerH (ZMod 2) 3) 0 =
      iteratedDeriv (k + 1) (rootFreeEulerH (ZMod 2)) 0 -
        ((k + 1 : ℂ) / 4) * iteratedDeriv k (rootFreeEulerH (ZMod 2)) 0 := by
  let f : ℂ → ℂ := fun z ↦ 1 - z / 4
  have heq : degGeEulerH (ZMod 2) 3 =ᶠ[𝓝 (0 : ℂ)] fun z ↦ f z * rootFreeEulerH (ZMod 2) z := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 4)] with z hz
    have hz4 : ‖z‖ < 4 := by simpa using hz
    have hne : 1 - z / 4 ≠ 0 := fun h0 ↦ by
      have hz_eq : z = 4 := by linear_combination -4 * h0
      rw [hz_eq] at hz4; norm_num at hz4
    rw [rootFreeEulerH_zmod_two_eq hz4]; dsimp only [f]
    rw [← mul_assoc, mul_inv_cancel₀ hne, one_mul]
  rw [heq.iteratedDeriv_eq (k + 1)]
  have hf_cd : ContDiffAt ℂ (k + 1) f 0 := by dsimp [f]; fun_prop
  have hg_cd : ContDiffAt ℂ (k + 1) (rootFreeEulerH (ZMod 2)) 0 :=
    (analyticOnNhd_rootFreeEulerH (ZMod 2) 0
      (by rw [Metric.mem_ball, dist_zero_right, Nat.card_zmod]; norm_num)).contDiffAt
  have hmul := iteratedDeriv_fun_mul (n := k + 1) (x := (0 : ℂ)) hf_cd hg_cd
  change iteratedDeriv (k + 1) (fun z ↦ f z * rootFreeEulerH (ZMod 2) z) 0 = _ at hmul
  have hf_deriv : deriv f = fun _ : ℂ ↦ (-1 / 4 : ℂ) := by
    ext w; dsimp [f]
    exact (((hasDerivAt_const w (1 : ℂ)).sub ((hasDerivAt_id w).div_const 4)).congr_deriv
      (by norm_num)).deriv
  have hf2 : ∀ r : ℕ, iteratedDeriv (r + 2) f 0 = 0 := fun r ↦ by
    rw [show r + 2 = (r + 1) + 1 by omega, iteratedDeriv_succ', hf_deriv, iteratedDeriv_const]; simp
  rw [hmul, Finset.sum_range_succ', Finset.sum_range_succ',
    show iteratedDeriv 0 f 0 = 1 by simp [f],
    show iteratedDeriv 1 f 0 = -1 / 4 by rw [iteratedDeriv_one, hf_deriv],
    Finset.sum_eq_zero fun r _ ↦ by rw [hf2 r, mul_zero, zero_mul]]
  simp only [zero_add, Nat.choose_zero_right, Nat.choose_one_right, Nat.sub_zero,
    Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
  ring

private lemma im_iteratedDeriv_degGeEulerH_three_zero (m : ℕ) :
    (iteratedDeriv m (degGeEulerH (ZMod 2) 3) 0).im = 0 := by
  rcases m with _ | k
  · simp [degGeEulerH_def, degGeOmegaCofactor_def]
  · rw [iteratedDeriv_degGeEulerH_three_zero_succ k, Complex.sub_im,
      im_iteratedDeriv_rootFreeEulerH_zero, Complex.mul_im, im_iteratedDeriv_rootFreeEulerH_zero,
      show (((k : ℂ) + 1) / 4) = (((k + 1 : ℝ) / 4 : ℝ) : ℂ) by push_cast; rfl, Complex.ofReal_im]
    ring

private lemma cZ2_zero_and_succ :
    cZ2 0 = 1 ∧ aZ2 0 = 1 ∧ ∀ k : ℕ, cZ2 (k + 1) = aZ2 (k + 1) - (1 / 4) * aZ2 k := by
  have hc0 : cZ2 0 = 1 := by
    have h0 := rootFreeEulerH_zmod_two_eq (z := 0) (by norm_num)
    simp only [rootFreeEulerH_zero, zero_div, sub_zero, inv_one, one_mul] at h0; simp [cZ2, ← h0]
  refine ⟨hc0, by simp [aZ2, rootFreeEulerH_zero], fun k ↦ ?_⟩
  have hre := congrArg Complex.re (iteratedDeriv_degGeEulerH_three_zero_succ k)
  rw [Complex.sub_re, show ((k + 1 : ℂ) / 4) = (((k + 1 : ℝ) / 4 : ℝ) : ℂ) by push_cast; rfl,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hre
  dsimp only [cZ2, aZ2]; rw [hre, Nat.factorial_succ]
  have hk1_ne : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hk_fac : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  push_cast; field_simp [hk1_ne, hk_fac]

@[simp, grind =]
theorem degGeThreePolyQ_one (X : ℝ) : degGeThreePolyQ 1 X = 1 := by
  rw [degGeThreePolyQ_eq_sum_cZ2, Finset.range_one, Finset.sum_singleton]
  simp [cZ2_zero_and_succ.1]

/-- Exact recurrence $Q_j(X) - \frac{1}{4} Q_{j - 1}(X) = Q_{3, j}(X)$ over `ZMod 2` for $j \ge 1$,
induced by $(1 - z / 4) h(z) = h_{\ge 3}(z)$. -/
theorem polyQ_zmod_two_sub_quarter_eq_degGeThreePolyQ {j : ℕ} (hj : 1 ≤ j) (X : ℝ) :
    polyQ (ZMod 2) j X - (1 / 4) * polyQ (ZMod 2) (j - 1) X = degGeThreePolyQ j X := by
  obtain ⟨hc0, ha0, hc_succ⟩ := cZ2_zero_and_succ
  have hQ_eq : ∀ r : ℕ, polyQ (ZMod 2) r X =
      ∑ m ∈ Finset.range r, aZ2 m * (X ^ (r - 1 - m) / ((r - 1 - m).factorial : ℝ)) := fun r ↦ by
    rw [polyQ_def]; exact Finset.sum_congr rfl fun m _ ↦ by dsimp [aZ2]; ring
  rcases j with _ | _ | k
  · omega
  · simp [degGeThreePolyQ_one]
  · rw [show k + 1 + 1 - 1 = k + 1 by omega, hQ_eq (k + 2), hQ_eq (k + 1),
      degGeThreePolyQ_eq_sum_cZ2, Finset.sum_range_succ' _ (k + 1),
      Finset.sum_range_succ' _ (k + 1), hc0, ha0]
    simp only [show ∀ m : ℕ, k + 2 - 1 - (m + 1) = k - m by omega,
      show ∀ m : ℕ, k + 1 - 1 - m = k - m by omega, show k + 2 - 1 - 0 = k + 1 by omega,
      hc_succ, Finset.mul_sum]
    rw [show (∑ x ∈ Finset.range (k + 1),
        (aZ2 (x + 1) - 1 / 4 * aZ2 x) * (X ^ (k - x) / ((k - x).factorial : ℝ))) =
        (∑ x ∈ Finset.range (k + 1), aZ2 (x + 1) * (X ^ (k - x) / ((k - x).factorial : ℝ))) -
          ∑ x ∈ Finset.range (k + 1),
            1 / 4 * (aZ2 x * (X ^ (k - x) / ((k - x).factorial : ℝ))) by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]
    ring

/-- Derivative identity $\frac{d}{dX} Q_{3, j}(X) = Q_{3, j - 1}(X)$ for $j \ge 2$. -/
theorem hasDerivAt_degGeThreePolyQ_of_two_le {j : ℕ} (hj : 2 ≤ j) (X : ℝ) :
    HasDerivAt (degGeThreePolyQ j) (degGeThreePolyQ (j - 1) X) X := by
  have hfun : degGeThreePolyQ j = fun y ↦
      polyQ (ZMod 2) j y - (1 / 4 : ℝ) * polyQ (ZMod 2) (j - 1) y :=
    funext fun y ↦ (polyQ_zmod_two_sub_quarter_eq_degGeThreePolyQ (by omega) y).symm
  have hd : ∀ r : ℕ, HasDerivAt (polyQ (ZMod 2) r) (polyQ (ZMod 2) (r - 1) X) X := fun r ↦ by
    simpa only [← deriv_polyQ, show ∀ m, r - 1 - 1 - m = r - 2 - m by omega, ← polyQ_def] using
      (hasDerivAt_polyQ (F := ZMod 2) r X).congr_deriv
        (by rw [polyQ_def]; simp only [Nat.sub_sub])
  rw [hfun]
  exact ((hd j).sub ((hd (j - 1)).const_mul (1 / 4 : ℝ))).congr_deriv
    (polyQ_zmod_two_sub_quarter_eq_degGeThreePolyQ (by omega) X)

private lemma exists_abs_cZ2_le :
    ∃ K₃ > 0, ∀ m : ℕ, |cZ2 m| ≤ K₃ * (1 / 7 : ℝ) ^ m := by
  have hR_pos : (0 : ℝ) < 7 := by norm_num
  let g : ℂ → ℂ := degGeEulerH (ZMod 2) 3
  have hg_diff : DifferentiableOn ℂ g (Metric.closedBall 0 7) :=
    (differentiableOn_degGeEulerH (ZMod 2) (by decide : 1 ≤ 3)).mono
      (Metric.closedBall_subset_ball (by rw [Nat.card_zmod]; norm_num))
  obtain ⟨z₀, _, hz₀_max⟩ := (isCompact_sphere (0 : ℂ) 7).exists_isMaxOn
    (NormedSpace.sphere_nonempty.mpr hR_pos.le)
    ((hg_diff.continuousOn.mono Metric.sphere_subset_closedBall).norm)
  set K₃ : ℝ := max ‖g z₀‖ 1
  refine ⟨K₃, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun m ↦ ?_⟩
  have hformula : iteratedDeriv m g 0 / (m.factorial : ℂ) =
      (2 * Real.pi * Complex.I)⁻¹ * ∮ z in C(0, 7), g z / z ^ (m + 1) := by
    rw [show (∮ z in C(0, 7), g z / z ^ (m + 1)) = ∮ z in C(0, 7), (1 / (z - 0) ^ (m + 1)) • g z
      from circleIntegral.integral_congr hR_pos.le fun z _ ↦ by
        simp only [sub_zero, smul_eq_mul, one_div]; exact div_eq_inv_mul _ _,
      hg_diff.circleIntegral_one_div_sub_center_pow_smul hR_pos m, smul_eq_mul]
    field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero, Complex.I_ne_zero]
  have hint : ‖∮ z in C(0, 7), g z / z ^ (m + 1)‖ ≤ 2 * Real.pi * 7 * (K₃ / (7 : ℝ) ^ (m + 1)) :=
    circleIntegral.norm_integral_le_of_norm_le_const hR_pos.le fun z hz ↦ by
      rw [norm_div, norm_pow, show ‖z‖ = 7 by simpa using hz]
      exact div_le_div_of_nonneg_right ((hz₀_max hz).trans (le_max_left _ _)) (by positivity)
  have hre : |cZ2 m| ≤ ‖iteratedDeriv m g 0 / (m.factorial : ℂ)‖ :=
    abs_re_div_factorial_le (iteratedDeriv m g 0) m
  refine hre.trans ?_
  rw [hformula, norm_mul, norm_inv, norm_mul, norm_mul, Complex.norm_ofNat,
    Complex.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
  exact (mul_le_mul_of_nonneg_left hint (by positivity)).trans_eq
    (by rw [pow_succ, one_div, inv_pow]; field_simp [Real.pi_ne_zero])

/-- Uniform factorial-monomial bound $|Q_{3, j}(X)| \le C_3 X^{j - 1} / (j - 1)!$ across
$1 \le j \le 2 e X$ ($X \ge 0$), using holomorphicity of `degGeEulerH (ZMod 2) 3` on $|z| \le 7$. -/
theorem exists_abs_degGeThreePolyQ_le :
    ∃ C₃ > 0, ∀ X : ℝ, 0 ≤ X →
      ∀ j : ℕ, 1 ≤ j → (j : ℝ) ≤ 2 * Real.exp 1 * X →
        |degGeThreePolyQ j X| ≤ C₃ * (X ^ (j - 1) / ((j - 1).factorial : ℝ)) := by
  obtain ⟨K₃, hK₃_pos, hK₃⟩ := exists_abs_cZ2_le
  have h2e_lt7 : 2 * Real.exp 1 < 7 := by linarith [Real.exp_one_lt_d9]
  refine ⟨K₃ * (1 - 2 * Real.exp 1 / 7)⁻¹,
    mul_pos hK₃_pos (inv_pos.mpr (sub_pos.mpr ((div_lt_one (by norm_num)).mpr h2e_lt7))),
    fun X hX j hj hjX ↦ ?_⟩
  rw [degGeThreePolyQ_eq_sum_cZ2,
    show Finset.range j = Finset.range ((j - 1) + 1) by rw [Nat.sub_add_cancel hj]]
  exact abs_sum_monomial_le_of_geom hK₃_pos (by norm_num) (by positivity) h2e_lt7 hK₃ hX
    ((Nat.cast_le.mpr (Nat.sub_le j 1)).trans hjX)

private lemma two_pi_I_inv_mul_circleIntegral_degGeThreeMainTerm
    {n j : ℕ} (hn : 1 ≤ n) (hj : 1 ≤ j) {r : ℝ} (hr0 : 0 < r) (hr8 : r < 8) :
    (2 * Real.pi * Complex.I)⁻¹ *
        (∮ z in C(0, r),
          (z * degGeEulerH (ZMod 2) 3 z * (Nat.card (ZMod 2) : ℂ) ^ n * (n : ℂ) ^ (z - 1)) /
            z ^ (j + 1)) =
      (((2 : ℝ) ^ n / (n : ℝ) * degGeThreePolyQ j (Real.log (n : ℝ)) : ℝ) : ℂ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hr_card : r < (Nat.card (ZMod 2) : ℝ) ^ 3 := by rw [Nat.card_zmod]; norm_num; exact hr8
  set c : ℂ := (Real.log (n : ℝ) : ℂ)
  have hcpow_sub : ∀ z : ℂ, (n : ℂ) ^ (z - 1) = Complex.exp (c * z) / (n : ℂ) := fun z ↦ by
    rw [Complex.cpow_def_of_ne_zero hn_ne, ← Complex.ofReal_natCast, ← Complex.ofReal_log hn_pos.le,
      mul_sub, mul_one, Complex.exp_sub]
    congr 1; rw [Complex.ofReal_log hn_pos.le, Complex.ofReal_natCast, Complex.exp_log hn_ne]
  let g : ℂ → ℂ := fun z ↦ degGeEulerH (ZMod 2) 3 z * Complex.exp (c * z)
  have hg_diff : DifferentiableOn ℂ g (Metric.closedBall 0 r) :=
    ((differentiableOn_degGeEulerH (ZMod 2) (by decide : 1 ≤ 3)).mono
      (Metric.closedBall_subset_ball hr_card)).mul
      (((differentiable_id.const_mul c).cexp).differentiableOn)
  have hcongr : (∮ z in C(0, r),
      (z * degGeEulerH (ZMod 2) 3 z * (Nat.card (ZMod 2) : ℂ) ^ n * (n : ℂ) ^ (z - 1)) /
        z ^ (j + 1)) =
      ((2 : ℂ) ^ n / (n : ℂ)) • ∮ z in C(0, r), (1 / (z - 0) ^ ((j - 1) + 1)) • g z := by
    rw [Nat.card_zmod, ← circleIntegral.integral_smul]
    refine circleIntegral.integral_congr hr0.le fun z hz ↦ ?_
    have hz_ne : z ≠ 0 := fun h0 ↦ hr0.ne (by simpa [h0] using hz)
    rw [hcpow_sub z, show j + 1 = 1 + ((j - 1) + 1) by omega, pow_add, pow_one, sub_zero]
    dsimp only [g]; simp only [smul_eq_mul, Nat.cast_ofNat]; field_simp [hz_ne, hn_ne]
  have hh_cd : ContDiffAt ℂ (j - 1) (degGeEulerH (ZMod 2) 3) 0 :=
    (analyticOnNhd_degGeEulerH (ZMod 2) (by decide : 1 ≤ 3) 0
      (by rw [Metric.mem_ball, dist_zero_right, Nat.card_zmod]; norm_num)).contDiffAt
  have hcexp_deriv : ∀ m : ℕ, iteratedDeriv m (fun z : ℂ ↦ Complex.exp (c * z)) =
      fun z : ℂ ↦ c ^ m * Complex.exp (c * z) := fun m ↦ by
    induction m with
    | zero => ext z; simp
    | succ m ih =>
      ext z; rw [iteratedDeriv_succ, ih]
      have hd : HasDerivAt (fun w : ℂ ↦ c * w) c z := by simpa using (hasDerivAt_id z).const_mul c
      exact ((hd.cexp.const_mul (c ^ m)).congr_deriv (by rw [pow_succ]; ring)).deriv
  have hleib : iteratedDeriv (j - 1) g 0 / ((j - 1).factorial : ℂ) =
      (degGeThreePolyQ j (Real.log (n : ℝ)) : ℂ) := by
    have hmul := iteratedDeriv_fun_mul (n := j - 1) (x := (0 : ℂ)) hh_cd
      (by fun_prop : ContDiffAt ℂ (j - 1) (fun z : ℂ ↦ Complex.exp (c * z)) 0)
    change iteratedDeriv (j - 1) g 0 = _ at hmul
    rw [hmul, show (j - 1) + 1 = j by omega, Finset.sum_div, degGeThreePolyQ_eq_sum_cZ2,
      Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hmj : m ≤ j - 1 := by have := Finset.mem_range.mp hm; omega
    rw [hcexp_deriv]; dsimp only
    rw [mul_zero, Complex.exp_zero, mul_one]
    have hreal_m : ((iteratedDeriv m (degGeEulerH (ZMod 2) 3) 0).re : ℂ) =
        iteratedDeriv m (degGeEulerH (ZMod 2) 3) 0 :=
      Complex.ext rfl (im_iteratedDeriv_degGeEulerH_three_zero m).symm
    have hchoose : (((j - 1).choose m : ℂ) * (m.factorial : ℂ) * ((j - 1 - m).factorial : ℂ)) =
        ((j - 1).factorial : ℂ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hmj
    dsimp only [c, cZ2]
    have hm_ne : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
    have hjm_ne : ((j - 1 - m).factorial : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (j - 1 - m).factorial_ne_zero
    have hj1_ne : ((j - 1).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (j - 1).factorial_ne_zero
    push_cast; rw [hreal_m]; field_simp [hm_ne, hjm_ne, hj1_ne]
    linear_combination iteratedDeriv m (degGeEulerH (ZMod 2) 3) 0 *
      Complex.log (n : ℂ) ^ (j - 1 - m) * hchoose
  rw [hcongr, hg_diff.circleIntegral_one_div_sub_center_pow_smul hr0 (j - 1), smul_eq_mul,
    smul_eq_mul, show (2 * (Real.pi : ℂ) * Complex.I)⁻¹ * (((2 : ℂ) ^ n / (n : ℂ)) *
      ((2 * (Real.pi : ℂ) * Complex.I / ((j - 1).factorial : ℂ)) * iteratedDeriv (j - 1) g 0)) =
      ((2 : ℂ) ^ n / (n : ℂ)) * (iteratedDeriv (j - 1) g 0 / ((j - 1).factorial : ℂ)) by
      field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero, Complex.I_ne_zero], hleib]
  push_cast; rfl

private lemma exp_div_pow_mul_sqrt_le_four_div_factorial {j : ℕ} (hj1 : 1 ≤ j) :
    Real.exp (j : ℝ) / ((j : ℝ) ^ j * Real.sqrt (j : ℝ)) ≤ 4 / (j.factorial : ℝ) := by
  have hj_pos_r : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr hj1
  have hst := (Real.Gamma_lt_sqrt_two_pi_mul_rpow_exp hj_pos_r).le
  have hgam : Real.Gamma (j : ℝ) = ((j - 1).factorial : ℝ) := by
    conv_lhs => rw [show (j : ℝ) = ((j - 1 : ℕ) : ℝ) + 1 by rw [Nat.cast_sub hj1]; simp]
    exact Real.Gamma_nat_eq_factorial (j - 1)
  rw [hgam] at hst
  have hfac : (j : ℝ) * ((j - 1).factorial : ℝ) = (j.factorial : ℝ) := by
    conv_rhs => rw [show j = (j - 1) + 1 by omega, Nat.factorial_succ]
    push_cast; rw [Nat.cast_sub hj1]; ring
  have hrpow : (j : ℝ) * (j : ℝ) ^ ((j : ℝ) - 1 / 2) = (j : ℝ) ^ j * Real.sqrt (j : ℝ) := by
    rw [← Real.rpow_one_add' hj_pos_r.le (by linarith), show 1 + ((j : ℝ) - 1 / 2) =
      (j : ℝ) + 1 / 2 by ring, Real.rpow_add hj_pos_r, Real.rpow_natCast, Real.sqrt_eq_rpow]
  have hsqrt_pi : Real.sqrt (2 * Real.pi) ≤ 3 := by
    rw [show (3 : ℝ) = Real.sqrt (3 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by linarith [Real.pi_le_four])
  have hexp_tw : Real.exp (1 / (12 * (j : ℝ))) ≤ 4 / 3 := by
    have h12 : Real.exp (1 / (12 * (j : ℝ))) ≤ Real.exp (1 / 12) := by
      refine Real.exp_le_exp.mpr ?_
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj1
      linarith
    have hneg : (11 / 12 : ℝ) ≤ Real.exp (-1 / 12) := by
      linarith [Real.add_one_le_exp (-1 / 12)]
    have hpos12 : Real.exp (1 / 12) ≤ 12 / 11 := by
      rw [show (1 / 12 : ℝ) = -(-1 / 12) by ring, Real.exp_neg,
        show (12 / 11 : ℝ) = (11 / 12)⁻¹ by norm_num]
      exact (inv_le_inv₀ (Real.exp_pos _) (by norm_num)).mpr hneg
    linarith
  have hfac_ub :
      (j.factorial : ℝ) ≤ 4 * ((j : ℝ) ^ j * Real.sqrt (j : ℝ)) * Real.exp (-(j : ℝ)) := by
    rw [← hfac, ← hrpow]
    calc (j : ℝ) * ((j - 1).factorial : ℝ)
        ≤ (j : ℝ) * (Real.sqrt (2 * Real.pi) * (j : ℝ) ^ ((j : ℝ) - 1 / 2) *
            Real.exp (-(j : ℝ)) * Real.exp (1 / (12 * (j : ℝ)))) :=
          mul_le_mul_of_nonneg_left hst hj_pos_r.le
      _ = (Real.sqrt (2 * Real.pi) * Real.exp (1 / (12 * (j : ℝ)))) *
            ((j : ℝ) * (j : ℝ) ^ ((j : ℝ) - 1 / 2)) * Real.exp (-(j : ℝ)) := by ring
      _ ≤ 4 * ((j : ℝ) * (j : ℝ) ^ ((j : ℝ) - 1 / 2)) * Real.exp (-(j : ℝ)) := by
          have hprod : Real.sqrt (2 * Real.pi) * Real.exp (1 / (12 * (j : ℝ))) ≤ 4 := by
            nlinarith [Real.sqrt_nonneg (2 * Real.pi), Real.exp_pos (1 / (12 * (j : ℝ)))]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hprod (by positivity))
            (by positivity)
  rw [div_le_div_iff₀ (by positivity) (Nat.cast_pos.mpr j.factorial_pos)]
  calc Real.exp (j : ℝ) * (j.factorial : ℝ)
      ≤ Real.exp (j : ℝ) *
          (4 * ((j : ℝ) ^ j * Real.sqrt (j : ℝ)) * Real.exp (-(j : ℝ))) :=
        mul_le_mul_of_nonneg_left hfac_ub (by positivity)
    _ = 4 * ((j : ℝ) ^ j * Real.sqrt (j : ℝ)) *
          (Real.exp (j : ℝ) * Real.exp (-(j : ℝ))) := by ring
    _ = 4 * ((j : ℝ) ^ j * Real.sqrt (j : ℝ)) := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]

/-- Uniform saddle-point approximation for degree-`≥ 3` monic polynomial counts over `ZMod 2` across
$j \le 2 e \log n$, exploiting holomorphicity of `degGeEulerH (ZMod 2) 3` on $|z| < 8$. -/
theorem exists_degGeMonicOmegaCount_three_zmod_two_sub_le :
    ∃ C > 0, ∀ n : ℕ, 1 ≤ n →
      ∀ j : ℕ, (j : ℝ) ≤ 2 * Real.exp 1 * Real.log (n : ℝ) →
        |(degGeMonicOmegaCount (ZMod 2) 3 n j : ℝ) -
            (2 : ℝ) ^ n / (n : ℝ) * degGeThreePolyQ j (Real.log (n : ℝ))| ≤
          C * ((2 : ℝ) ^ n / (n : ℝ)) *
            (Real.log (n : ℝ) ^ j / ((j.factorial : ℝ) * (n : ℝ))) := by
  have hcard : (Nat.card (ZMod 2) : ℝ) = 2 := by exact_mod_cast Nat.card_zmod 2
  have h2e_lt8 : 2 * Real.exp 1 < (Nat.card (ZMod 2) : ℝ) ^ 3 := by
    rw [hcard]; linarith [Real.exp_one_lt_d9]
  obtain ⟨C₁, hC₁_pos, hC₁⟩ :=
    exists_norm_degGeOmegaMoment_sub_le (F := ZMod 2) (d₀ := 3) (by decide) h2e_lt8
  obtain ⟨C₂, hC₂_pos, hC₂⟩ := exists_circleArcIntegral_norm_cpow_sub_le
  set C : ℝ := (2 * Real.pi)⁻¹ * (C₁ * C₂ * 4)
  refine ⟨C, by dsimp [C]; positivity, fun n hn j hj_bound ↦ ?_⟩
  rcases Nat.eq_zero_or_pos j with rfl | hj1
  · rw [degGeMonicOmegaCount_eq_zero_of_pos_of_zero hn, degGeThreePolyQ_zero,
      Nat.cast_zero, mul_zero, sub_zero, abs_zero]; positivity
  · rcases eq_or_lt_of_le hn with rfl | hn2
    · simp only [Nat.cast_one, Real.log_one, mul_zero] at hj_bound
      linarith [show (1 : ℝ) ≤ (j : ℝ) by exact_mod_cast hj1]
    · have hn1_lt : (1 : ℝ) < (n : ℝ) := by exact_mod_cast hn2
      have hn_pos : (0 : ℝ) < (n : ℝ) := zero_lt_one.trans hn1_lt
      have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos hn1_lt
      set r : ℝ := (j : ℝ) / Real.log (n : ℝ)
      have hj_pos_r : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr hj1
      have hr0 : 0 < r := div_pos hj_pos_r hlog_pos
      have hrlog : r * Real.log (n : ℝ) = (j : ℝ) := div_mul_cancel₀ (j : ℝ) hlog_pos.ne'
      have hr_le : r ≤ 2 * Real.exp 1 := (div_le_iff₀ hlog_pos).mpr hj_bound
      have hr8 : r < 8 := hr_le.trans_lt (by linarith [Real.exp_one_lt_d9])
      let f₁ : ℂ → ℂ := fun z ↦ degGeOmegaMoment (ZMod 2) 3 z n / z ^ (j + 1)
      let f₂ : ℂ → ℂ := fun z ↦
        (z * degGeEulerH (ZMod 2) 3 z * (Nat.card (ZMod 2) : ℂ) ^ n * (n : ℂ) ^ (z - 1)) /
          z ^ (j + 1)
      have hz_pow_ne : ∀ z ∈ Metric.sphere (0 : ℂ) r, z ^ (j + 1) ≠ 0 := fun z hz ↦
        pow_ne_zero _ fun h0 ↦ hr0.ne (by simpa [h0] using hz)
      have hf₁_cont : ContinuousOn f₁ (Metric.sphere 0 r) :=
        ((differentiable_degGeOmegaMoment (ZMod 2) 3 n).continuous.continuousOn).div
          (by fun_prop) hz_pow_ne
      have hf₂_cont : ContinuousOn f₂ (Metric.sphere 0 r) := by
        refine ContinuousOn.div ?_ (by fun_prop) hz_pow_ne
        have hr_card : r < (Nat.card (ZMod 2) : ℝ) ^ 3 := by rw [hcard]; norm_num; exact hr8
        have hh_diff := differentiableOn_degGeEulerH (ZMod 2) (by decide : 1 ≤ 3)
        have hh_cont := hh_diff.continuousOn.mono
          (Metric.sphere_subset_closedBall.trans (Metric.closedBall_subset_ball hr_card))
        have hcpow_cont : ContinuousOn (fun z : ℂ ↦ (n : ℂ) ^ (z - 1)) (Metric.sphere 0 r) :=
          Continuous.continuousOn <| by
            rw [show (fun z : ℂ ↦ (n : ℂ) ^ (z - 1)) =
              fun z : ℂ ↦ Complex.exp (Complex.log (n : ℂ) * (z - 1)) from
              funext fun z ↦ Complex.cpow_def_of_ne_zero hn_ne (z - 1)]; fun_prop
        exact ((continuousOn_id.mul hh_cont).mul continuousOn_const).mul hcpow_cont
      have habs_eq : |(degGeMonicOmegaCount (ZMod 2) 3 n j : ℝ) -
          (2 : ℝ) ^ n / (n : ℝ) * degGeThreePolyQ j (Real.log (n : ℝ))| =
          (2 * Real.pi)⁻¹ * ‖∮ z in C(0, r), (f₁ z - f₂ z)‖ := by
        have h := congrArg norm (by
          rw [Complex.ofReal_sub, Complex.ofReal_natCast,
            ← two_pi_I_inv_mul_circleIntegral_degGeOmegaMoment (F := ZMod 2) hr0 3 n j,
            ← two_pi_I_inv_mul_circleIntegral_degGeThreeMainTerm hn hj1 hr0 hr8, ← mul_sub,
            circleIntegral.integral_sub (hf₁_cont.circleIntegrable hr0.le)
              (hf₂_cont.circleIntegrable hr0.le)] :
          (((degGeMonicOmegaCount (ZMod 2) 3 n j : ℝ) -
            (2 : ℝ) ^ n / (n : ℝ) * degGeThreePolyQ j (Real.log (n : ℝ)) : ℝ) : ℂ) =
            (2 * Real.pi * Complex.I)⁻¹ * ∮ z in C(0, r), (f₁ z - f₂ z))
        rwa [Complex.norm_real, Real.norm_eq_abs, norm_mul, norm_inv, norm_mul, norm_mul,
          Complex.norm_ofNat, Complex.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one] at h
      set K₀ : ℝ := C₁ * (2 : ℝ) ^ n * Real.exp (j : ℝ) / ((n : ℝ) ^ 2 * r ^ (j + 1))
      let γ : ℝ → ℂ := fun θ ↦ (r : ℂ) * Complex.exp (Complex.I * θ)
      have hγ_cont : Continuous γ := by dsimp [γ]; fun_prop
      have hpt : ∀ θ : ℝ, ‖(f₁ - f₂) (γ θ)‖ ≤ K₀ * ‖(n : ℂ) ^ (γ θ - (r : ℂ))‖ := fun θ ↦ by
        have hz_norm : ‖γ θ‖ = r := by
          dsimp [γ]; rw [norm_mul, Complex.norm_of_nonneg hr0.le, mul_comm Complex.I,
            Complex.norm_exp_ofReal_mul_I, mul_one]
        have herr := hC₁ n hn (γ θ) (hz_norm.trans_le hr_le); rw [hcard] at herr
        have hrpow_split : (n : ℝ) ^ ((γ θ).re - 2) =
            (Real.exp (j : ℝ) / (n : ℝ) ^ 2) * ‖(n : ℂ) ^ (γ θ - (r : ℂ))‖ := by
          rw [show (γ θ).re - 2 = (r - 2) + ((γ θ).re - r) by ring, Real.rpow_add hn_pos,
            Real.rpow_sub hn_pos, Real.rpow_two, Real.rpow_def_of_pos hn_pos, mul_comm _ r, hrlog,
            ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hn_pos,
            Complex.sub_re, Complex.ofReal_re]
        dsimp only [Pi.sub_apply, f₁, f₂]; rw [← sub_div, norm_div, norm_pow, hz_norm]
        exact (div_le_div_of_nonneg_right herr (by positivity)).trans_eq
          (by rw [hrpow_split]; dsimp [K₀]; ring)
      have hcont_lhs : Continuous (fun θ : ℝ ↦ ‖(f₁ - f₂) (γ θ)‖) :=
        ((hf₁_cont.sub hf₂_cont).comp_continuous hγ_cont fun θ ↦ by
          dsimp [γ]; rw [Metric.mem_sphere, dist_zero_right, norm_mul,
            Complex.norm_of_nonneg hr0.le, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I,
            mul_one]).norm
      have hcont_rhs : Continuous (fun θ : ℝ ↦ K₀ * ‖(n : ℂ) ^ (γ θ - (r : ℂ))‖) := by
        rw [show (fun θ : ℝ ↦ K₀ * ‖(n : ℂ) ^ (γ θ - (r : ℂ))‖) =
          fun θ : ℝ ↦ K₀ * (n : ℝ) ^ ((γ θ - (r : ℂ)).re) from funext fun _ ↦ by
            rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hn_pos]]
        exact continuous_const.mul (continuous_const.rpow
          (Complex.continuous_re.comp (hγ_cont.sub continuous_const)) fun _ ↦ Or.inl hn_pos.ne')
      have hint_mono : (∫ θ in -Real.pi..Real.pi, ‖(f₁ - f₂) (γ θ)‖) ≤
          K₀ * ∫ θ in -Real.pi..Real.pi, ‖(n : ℂ) ^ (γ θ - (r : ℂ))‖ := by
        rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_mono_on (by linarith [Real.pi_pos])
          (hcont_lhs.intervalIntegrable _ _) (hcont_rhs.intervalIntegrable _ _) fun θ _ ↦ hpt θ
      have harc := hC₂ n hn2 r hr0; rw [hrlog] at harc
      have hexp_j_le := exp_div_pow_mul_sqrt_le_four_div_factorial hj1
      have halg_K : K₀ * (C₂ * (r / Real.sqrt (j : ℝ))) =
          C₁ * C₂ * ((2 : ℝ) ^ n / (n : ℝ)) * (Real.log (n : ℝ) ^ j / (n : ℝ)) *
            (Real.exp (j : ℝ) / ((j : ℝ) ^ j * Real.sqrt (j : ℝ))) := by
        dsimp only [K₀]; rw [pow_succ r j, show r ^ j = (j : ℝ) ^ j / Real.log (n : ℝ) ^ j by
          dsimp [r]; rw [div_pow]]
        field_simp [hn_pos.ne', hr0.ne', hj_pos_r.ne', hlog_pos.ne',
          (Real.sqrt_pos.mpr hj_pos_r).ne']
      rw [habs_eq]
      exact (mul_le_mul_of_nonneg_left ((norm_circleIntegral_zero_le_arcIntegral hr0
        (hf₁_cont.sub hf₂_cont)).trans ((mul_le_mul_of_nonneg_left hint_mono hr0.le).trans
          ((by ring : r * (K₀ * _) = K₀ * (r * _)).trans_le
            ((mul_le_mul_of_nonneg_left harc (by dsimp [K₀]; positivity)).trans_eq halg_K))))
        (by positivity)).trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          hexp_j_le (by positivity)) (by positivity)).trans_eq (by dsimp [C]; ring))

private lemma exists_abs_aZ2_sub_le :
    ∃ K_b > 0, ∀ m : ℕ,
      |aZ2 m - realDegGeEulerH (ZMod 2) 3 4 * (1 / 4 : ℝ) ^ m| ≤ K_b * (1 / 7 : ℝ) ^ m := by
  obtain ⟨K₃, hK₃_pos, hK₃⟩ := exists_abs_cZ2_le
  have hcard : (Nat.card (ZMod 2) : ℝ) = 2 := by exact_mod_cast Nat.card_zmod 2
  have h4_abs : |(4 : ℝ)| < (Nat.card (ZMod 2) : ℝ) ^ 3 := by rw [hcard]; norm_num
  have hts_c := Complex.hasSum_re (hasSum_taylorSeries_degGeEulerH (F := ZMod 2)
    (by decide : 1 ≤ 3) (by rw [Complex.norm_real, Real.norm_eq_abs]; exact h4_abs))
  rw [← ofReal_degGeEulerH (by decide : 1 ≤ 3) h4_abs, Complex.ofReal_re] at hts_c
  have hts : HasSum (fun r : ℕ ↦ cZ2 r * (4 : ℝ) ^ r) (realDegGeEulerH (ZMod 2) 3 4) :=
    hts_c.congr_fun fun r ↦ by
      dsimp only [cZ2]; simp only [smul_eq_mul, ← Complex.ofReal_pow, ← Complex.ofReal_natCast,
        ← Complex.ofReal_inv, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
        sub_zero, im_iteratedDeriv_degGeEulerH_three_zero r]; ring
  have ha_sum : ∀ m : ℕ,
      aZ2 m = (1 / 4 : ℝ) ^ m * ∑ r ∈ Finset.range (m + 1), cZ2 r * (4 : ℝ) ^ r := by
    obtain ⟨hc0, ha0, hc_succ⟩ := cZ2_zero_and_succ
    intro m; induction m with
    | zero => simp [ha0, hc0]
    | succ k ih =>
      have hlast : cZ2 (k + 1) = (1 / 4 : ℝ) ^ (k + 1) * (cZ2 (k + 1) * (4 : ℝ) ^ (k + 1)) := by
        rw [mul_left_comm, ← mul_pow, show (1 / 4 : ℝ) * 4 = 1 by norm_num, one_pow, mul_one]
      calc aZ2 (k + 1)
          = (1 / 4 : ℝ) * aZ2 k + cZ2 (k + 1) := by linarith [hc_succ k]
        _ = (1 / 4 : ℝ) * ((1 / 4 : ℝ) ^ k * ∑ r ∈ Finset.range (k + 1), cZ2 r * (4 : ℝ) ^ r) +
              (1 / 4 : ℝ) ^ (k + 1) * (cZ2 (k + 1) * (4 : ℝ) ^ (k + 1)) := by
            rw [ih, ← hlast]
        _ = (1 / 4 : ℝ) ^ (k + 1) *
              ((∑ r ∈ Finset.range (k + 1), cZ2 r * (4 : ℝ) ^ r) +
                cZ2 (k + 1) * (4 : ℝ) ^ (k + 1)) := by
            rw [pow_succ']; ring
        _ = (1 / 4 : ℝ) ^ (k + 1) * ∑ r ∈ Finset.range (k + 2), cZ2 r * (4 : ℝ) ^ r := by
            conv_rhs => rw [Finset.sum_range_succ]
  set K_b : ℝ := (4 / 3 : ℝ) * K₃
  refine ⟨K_b, by dsimp [K_b]; positivity, fun m ↦ ?_⟩
  have hmaj : Summable (fun k : ℕ ↦ K₃ * (4 / 7 : ℝ) ^ (k + (m + 1))) := by
    refine ((summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 4 / 7)
      (by norm_num : (4 / 7 : ℝ) < 1)).mul_left (K₃ * (4 / 7 : ℝ) ^ (m + 1))).congr fun k ↦ ?_
    rw [pow_add]; ring
  have hterm : ∀ k : ℕ, ‖cZ2 (k + (m + 1)) * (4 : ℝ) ^ (k + (m + 1))‖ ≤
      K₃ * (4 / 7 : ℝ) ^ (k + (m + 1)) := fun k ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (4 : ℝ) ^ (k + (m + 1)))]
    have h4pow : (1 / 7 : ℝ) ^ (k + (m + 1)) * (4 : ℝ) ^ (k + (m + 1)) =
        (4 / 7 : ℝ) ^ (k + (m + 1)) := by rw [← mul_pow]; norm_num
    exact (mul_le_mul_of_nonneg_right (hK₃ (k + (m + 1))) (by positivity)).trans_eq
      (by rw [mul_assoc, h4pow])
  have hsum_norm := hmaj.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm
  have htail_le : |realDegGeEulerH (ZMod 2) 3 4 -
      ∑ r ∈ Finset.range (m + 1), cZ2 r * (4 : ℝ) ^ r| ≤ K_b * (4 / 7 : ℝ) ^ m := by
    rw [show realDegGeEulerH (ZMod 2) 3 4 - ∑ r ∈ Finset.range (m + 1), cZ2 r * (4 : ℝ) ^ r =
      ∑' k : ℕ, cZ2 (k + (m + 1)) * (4 : ℝ) ^ (k + (m + 1)) by
        linarith [hts.summable.sum_add_tsum_nat_add (m + 1), hts.tsum_eq], ← Real.norm_eq_abs]
    refine (norm_tsum_le_tsum_norm hsum_norm).trans
      ((hsum_norm.tsum_le_tsum hterm hmaj).trans_eq ?_)
    rw [show (fun k : ℕ ↦ K₃ * (4 / 7 : ℝ) ^ (k + (m + 1))) =
      fun k : ℕ ↦ (K₃ * (4 / 7 : ℝ) ^ (m + 1)) * (4 / 7 : ℝ) ^ k from funext fun k ↦ by
        rw [pow_add]; ring,
      tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num), pow_succ]
    dsimp [K_b]; ring
  rw [ha_sum m, show (1 / 4 : ℝ) ^ m *
      (∑ r ∈ Finset.range (m + 1), cZ2 r * (4 : ℝ) ^ r) -
      realDegGeEulerH (ZMod 2) 3 4 * (1 / 4 : ℝ) ^ m = -(1 / 4 : ℝ) ^ m *
      (realDegGeEulerH (ZMod 2) 3 4 - ∑ r ∈ Finset.range (m + 1), cZ2 r * (4 : ℝ) ^ r) by ring,
    abs_mul, abs_neg, abs_of_pos (by positivity)]
  exact (mul_le_mul_of_nonneg_left htail_le (by positivity)).trans_eq
    (by rw [mul_left_comm, ← mul_pow]; norm_num)

private lemma four_pow_div_factorial_floor_ge {Y : ℝ} (hY1 : 1 ≤ Y) :
    (2 * Real.sqrt (2 * Real.pi) * Real.exp (13 / 12))⁻¹ *
        (Real.exp (4 * Y) / Real.sqrt Y) ≤
      (4 * Y) ^ ⌊4 * Y⌋₊ / ((⌊4 * Y⌋₊).factorial : ℝ) := by
  have hY_pos : 0 < Y := zero_lt_one.trans_le hY1
  set l₀ : ℕ := ⌊4 * Y⌋₊
  have hl₀_ge1 : 1 ≤ l₀ := Nat.le_floor (by push_cast; linarith)
  have hl₀_pos : (0 : ℝ) < (l₀ : ℝ) := Nat.cast_pos.mpr hl₀_ge1
  set c_st : ℝ := (2 * Real.sqrt (2 * Real.pi) * Real.exp (13 / 12))⁻¹
  have hst := (Real.Gamma_lt_sqrt_two_pi_mul_rpow_exp hl₀_pos).le
  have hgam : Real.Gamma (l₀ : ℝ) = ((l₀ - 1).factorial : ℝ) := by
    conv_lhs => rw [show (l₀ : ℝ) = ((l₀ - 1 : ℕ) : ℝ) + 1 by rw [Nat.cast_sub hl₀_ge1]; simp]
    exact Real.Gamma_nat_eq_factorial (l₀ - 1)
  rw [hgam] at hst
  have hexp_tw : Real.exp (1 / (12 * (l₀ : ℝ))) ≤ Real.exp (1 / 12) := by
    refine Real.exp_le_exp.mpr ?_
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have : (1 : ℝ) ≤ (l₀ : ℝ) := by exact_mod_cast hl₀_ge1
    linarith
  have hfac : (l₀ : ℝ) * ((l₀ - 1).factorial : ℝ) = (l₀.factorial : ℝ) := by
    conv_rhs => rw [show l₀ = (l₀ - 1) + 1 by omega, Nat.factorial_succ]
    push_cast; rw [Nat.cast_sub hl₀_ge1]; ring
  have hrpow : (l₀ : ℝ) * (l₀ : ℝ) ^ ((l₀ : ℝ) - 1 / 2) =
      (l₀ : ℝ) ^ l₀ * Real.sqrt (l₀ : ℝ) := by
    rw [← Real.rpow_one_add' hl₀_pos.le (by linarith), show 1 + ((l₀ : ℝ) - 1 / 2) =
      (l₀ : ℝ) + 1 / 2 by ring, Real.rpow_add hl₀_pos, Real.rpow_natCast, Real.sqrt_eq_rpow]
  have hl₀_le_4Y : (l₀ : ℝ) ≤ 4 * Y := Nat.floor_le (by positivity)
  have hsqrt_le : Real.sqrt (l₀ : ℝ) ≤ 2 * Real.sqrt Y := by
    rw [show (2 : ℝ) * Real.sqrt Y = Real.sqrt (4 * Y) by
      rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.sqrt_mul (by positivity),
        Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt hl₀_le_4Y
  have hexp_ge : Real.exp (-1) * Real.exp (4 * Y) ≤ Real.exp (l₀ : ℝ) := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith [Nat.sub_one_lt_floor (4 * Y)])
  have hfac_lo : (l₀.factorial : ℝ) ≤
      Real.sqrt (2 * Real.pi) * Real.exp (1 / 12) *
        ((l₀ : ℝ) ^ l₀ * Real.sqrt (l₀ : ℝ)) * Real.exp (-(l₀ : ℝ)) := by
    rw [← hfac, ← hrpow]
    calc (l₀ : ℝ) * ((l₀ - 1).factorial : ℝ)
        ≤ (l₀ : ℝ) * (Real.sqrt (2 * Real.pi) * (l₀ : ℝ) ^ ((l₀ : ℝ) - 1 / 2) *
            Real.exp (-(l₀ : ℝ)) * Real.exp (1 / 12)) :=
          mul_le_mul_of_nonneg_left
            (hst.trans (mul_le_mul_of_nonneg_left hexp_tw (by positivity))) hl₀_pos.le
      _ = Real.sqrt (2 * Real.pi) * Real.exp (1 / 12) *
            ((l₀ : ℝ) * (l₀ : ℝ) ^ ((l₀ : ℝ) - 1 / 2)) * Real.exp (-(l₀ : ℝ)) := by ring
  rw [← mul_div_assoc,
    div_le_div_iff₀ (Real.sqrt_pos.mpr hY_pos) (Nat.cast_pos.mpr l₀.factorial_pos)]
  calc c_st * Real.exp (4 * Y) * (l₀.factorial : ℝ)
      ≤ c_st * Real.exp (4 * Y) *
          (Real.sqrt (2 * Real.pi) * Real.exp (1 / 12) *
            ((l₀ : ℝ) ^ l₀ * Real.sqrt (l₀ : ℝ)) * Real.exp (-(l₀ : ℝ))) :=
        mul_le_mul_of_nonneg_left hfac_lo (by positivity)
    _ = (1 / 2 : ℝ) * (Real.exp (-1) * Real.exp (4 * Y)) *
          ((l₀ : ℝ) ^ l₀ * Real.sqrt (l₀ : ℝ)) * Real.exp (-(l₀ : ℝ)) := by
        dsimp [c_st]
        rw [show (13 / 12 : ℝ) = 1 / 12 + 1 by ring, Real.exp_add, Real.exp_neg]
        have hp_ne : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
        have he12_ne : Real.exp (1 / 12) ≠ 0 := (Real.exp_pos _).ne'
        have he1_ne : Real.exp 1 ≠ 0 := (Real.exp_pos _).ne'
        field_simp [hp_ne, he12_ne, he1_ne]
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    _ ≤ (1 / 2 : ℝ) * Real.exp (l₀ : ℝ) *
          ((l₀ : ℝ) ^ l₀ * Real.sqrt (l₀ : ℝ)) * Real.exp (-(l₀ : ℝ)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hexp_ge (by positivity)) (by positivity)) (by positivity)
    _ = (l₀ : ℝ) ^ l₀ * ((1 / 2 : ℝ) * Real.sqrt (l₀ : ℝ)) := by
        rw [show (1 / 2 : ℝ) * Real.exp (l₀ : ℝ) * ((l₀ : ℝ) ^ l₀ * Real.sqrt (l₀ : ℝ)) *
          Real.exp (-(l₀ : ℝ)) = (l₀ : ℝ) ^ l₀ * ((1 / 2 : ℝ) * Real.sqrt (l₀ : ℝ)) *
          (Real.exp (l₀ : ℝ) * Real.exp (-(l₀ : ℝ))) by ring, ← Real.exp_add,
          add_neg_cancel, Real.exp_zero, mul_one]
    _ ≤ (4 * Y) ^ l₀ * Real.sqrt Y :=
        mul_le_mul (pow_le_pow_left₀ hl₀_pos.le hl₀_le_4Y l₀) (by linarith)
          (by positivity) (by positivity)

/-- Exponential lower bound on $3 Q_k(Y) - 4 Q_{3, k}(Y)$ over `ZMod 2` across $5 Y \le k \le
2 e Y$, coming from the geometric pole $(1 / 4)^m$ in the Maclaurin coefficients of $h(z)$. -/
theorem exists_three_polyQ_sub_four_degGeThreePolyQ_ge :
    ∃ Y₀ ≥ 1, ∃ c₀ > 0, ∀ Y : ℝ, Y₀ ≤ Y →
      ∀ k : ℕ, 5 * Y ≤ (k : ℝ) → (k : ℝ) ≤ 2 * Real.exp 1 * Y →
        c₀ * (1 / 4 : ℝ) ^ k * (Real.exp (4 * Y) / Real.sqrt Y) ≤
          3 * polyQ (ZMod 2) k Y - 4 * degGeThreePolyQ k Y := by
  have hcard : (Nat.card (ZMod 2) : ℝ) = 2 := by exact_mod_cast Nat.card_zmod 2
  set L : ℝ := realDegGeEulerH (ZMod 2) 3 4
  have hL_pos : 0 < L :=
    realDegGeEulerH_pos (by decide : 1 ≤ 3) (by norm_num) (by rw [hcard]; norm_num)
  obtain ⟨K_b, hKb_pos, hKb⟩ := exists_abs_aZ2_sub_le
  obtain ⟨K₃, hK₃_pos, hK₃⟩ := exists_abs_cZ2_le
  have h2e_lt7 : 2 * Real.exp 1 < 7 := by linarith [Real.exp_one_lt_d9]
  set K_d : ℝ := 3 * K_b + 4 * K₃
  have hKd_pos : 0 < K_d := by dsimp [K_d]; positivity
  set C_d : ℝ := K_d * (1 - 2 * Real.exp 1 / 7)⁻¹
  have hCd_pos : 0 < C_d :=
    mul_pos hKd_pos (inv_pos.mpr (sub_pos.mpr ((div_lt_one (by norm_num)).mpr h2e_lt7)))
  set c_st : ℝ := (2 * Real.sqrt (2 * Real.pi) * Real.exp (13 / 12))⁻¹
  set c₀ : ℝ := 6 * L * c_st
  have hc₀_pos : 0 < c₀ := by dsimp [c₀, c_st]; positivity
  set Y₀ : ℝ := max 1 ((81 * C_d / c₀) ^ 2 + 1)
  refine ⟨Y₀, le_max_left _ _, c₀, hc₀_pos, fun Y hY k hk5 hk2e ↦ ?_⟩
  have hY1 : 1 ≤ Y := (le_max_left _ _).trans hY
  have hY_pos : 0 < Y := zero_lt_one.trans_le hY1
  have hk5_nat : 5 ≤ k := by exact_mod_cast (by linarith : (5 : ℝ) ≤ (k : ℝ))
  have hk1 : 1 ≤ k := by omega
  let b : ℕ → ℝ := fun m ↦ (3 * aZ2 m - 4 * cZ2 m) - 3 * L * (1 / 4 : ℝ) ^ m
  have hb_le : ∀ m : ℕ, |b m| ≤ K_d * (1 / 7 : ℝ) ^ m := fun m ↦ by
    rw [show b m = 3 * (aZ2 m - L * (1 / 4 : ℝ) ^ m) - 4 * cZ2 m by dsimp [b]; ring]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3),
      abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    dsimp [K_d]; linarith [hKb m, hK₃ m]
  have hdecomp : 3 * polyQ (ZMod 2) k Y - 4 * degGeThreePolyQ k Y =
      3 * L * (∑ m ∈ Finset.range k,
        (1 / 4 : ℝ) ^ m * (Y ^ (k - 1 - m) / ((k - 1 - m).factorial : ℝ))) +
        ∑ m ∈ Finset.range k, b m * (Y ^ (k - 1 - m) / ((k - 1 - m).factorial : ℝ)) := by
    rw [polyQ_def, degGeThreePolyQ_eq_sum_cZ2, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun m _ ↦ by dsimp [b, aZ2]; ring
  set l₀ : ℕ := ⌊4 * Y⌋₊
  have hl₀_le : l₀ ≤ k - 1 :=
    Nat.floor_le_of_le (by rw [Nat.cast_sub hk1, Nat.cast_one]; linarith)
  set m₀ : ℕ := k - 1 - l₀
  have hsingle : (1 / 4 : ℝ) ^ m₀ * (Y ^ l₀ / (l₀.factorial : ℝ)) ≤
      ∑ m ∈ Finset.range k, (1 / 4 : ℝ) ^ m * (Y ^ (k - 1 - m) / ((k - 1 - m).factorial : ℝ)) := by
    rw [show l₀ = k - 1 - m₀ by omega]
    exact Finset.single_le_sum (f := fun m : ℕ ↦
      (1 / 4 : ℝ) ^ m * (Y ^ (k - 1 - m) / ((k - 1 - m).factorial : ℝ)))
      (fun _ _ ↦ by positivity) (Finset.mem_range.mpr (by omega))
  have hmain_l₀ : 4 * c_st * (1 / 4 : ℝ) ^ k * (Real.exp (4 * Y) / Real.sqrt Y) ≤
      (1 / 4 : ℝ) ^ m₀ * (Y ^ l₀ / (l₀.factorial : ℝ)) := by
    have hpow_m₀ : (1 / 4 : ℝ) ^ m₀ * Y ^ l₀ = 4 * (1 / 4 : ℝ) ^ k * (4 * Y) ^ l₀ := by
      have hk_eq : k = m₀ + l₀ + 1 := by omega
      have hid4 : (1 / 4 : ℝ) ^ (m₀ + l₀ + 1) * (4 : ℝ) ^ l₀ = (1 / 4 : ℝ) ^ (m₀ + 1) := by
        rw [pow_succ, pow_add (1 / 4 : ℝ) m₀ l₀,
          mul_right_comm ((1 / 4 : ℝ) ^ m₀ * (1 / 4 : ℝ) ^ l₀),
          mul_assoc ((1 / 4 : ℝ) ^ m₀), ← mul_pow, show (1 / 4 : ℝ) * 4 = 1 by norm_num,
          one_pow, mul_one, ← pow_succ]
      calc (1 / 4 : ℝ) ^ m₀ * Y ^ l₀
          = 4 * ((1 / 4 : ℝ) ^ (m₀ + 1)) * Y ^ l₀ := by rw [pow_succ]; ring
        _ = 4 * ((1 / 4 : ℝ) ^ k * (4 : ℝ) ^ l₀) * Y ^ l₀ := by rw [hk_eq, hid4]
        _ = 4 * (1 / 4 : ℝ) ^ k * (4 * Y) ^ l₀ := by rw [mul_pow]; ring
    have hdiv_l₀ : c_st * (Real.exp (4 * Y) / Real.sqrt Y) ≤ (4 * Y) ^ l₀ / (l₀.factorial : ℝ) :=
      four_pow_div_factorial_floor_ge hY1
    calc 4 * c_st * (1 / 4 : ℝ) ^ k * (Real.exp (4 * Y) / Real.sqrt Y)
        = (4 * (1 / 4 : ℝ) ^ k) * (c_st * (Real.exp (4 * Y) / Real.sqrt Y)) := by ring
      _ ≤ (4 * (1 / 4 : ℝ) ^ k) * ((4 * Y) ^ l₀ / (l₀.factorial : ℝ)) :=
          mul_le_mul_of_nonneg_left hdiv_l₀ (by positivity)
      _ = (4 * (1 / 4 : ℝ) ^ k * (4 * Y) ^ l₀) / (l₀.factorial : ℝ) := by ring
      _ = (1 / 4 : ℝ) ^ m₀ * (Y ^ l₀ / (l₀.factorial : ℝ)) := by rw [← hpow_m₀, mul_div_assoc]
  have herr_b : |∑ m ∈ Finset.range k, b m * (Y ^ (k - 1 - m) / ((k - 1 - m).factorial : ℝ))| ≤
      c₀ * (1 / 4 : ℝ) ^ k * (Real.exp (4 * Y) / Real.sqrt Y) := by
    have hb1 : |∑ m ∈ Finset.range k, b m * (Y ^ (k - 1 - m) / ((k - 1 - m).factorial : ℝ))| ≤
        C_d * (Y ^ (k - 1) / ((k - 1).factorial : ℝ)) := by
      rw [show Finset.range k = Finset.range ((k - 1) + 1) by rw [Nat.sub_add_cancel hk1]]
      exact abs_sum_monomial_le_of_geom hKd_pos (by norm_num) (by positivity) h2e_lt7 hb_le
        hY_pos.le ((Nat.cast_le.mpr (Nat.sub_le k 1)).trans hk2e)
    have hpow_k1 : Y ^ (k - 1) / ((k - 1).factorial : ℝ) ≤
        (81 / Y) * (1 / 4 : ℝ) ^ k * Real.exp (4 * Y) := by
      have h1 : Y ^ (k - 1) / ((k - 1).factorial : ℝ) ≤
          (2 / 9 : ℝ) ^ (k - 1) * Real.exp (9 / 2 * Y) := by
        rw [show Y ^ (k - 1) / ((k - 1).factorial : ℝ) =
          (2 / 9 : ℝ) ^ (k - 1) * (((9 / 2 * Y) ^ (k - 1)) / ((k - 1).factorial : ℝ)) by
          rw [← mul_div_assoc, ← mul_pow]; congr 2; ring]
        exact mul_le_mul_of_nonneg_left
          (Real.pow_div_factorial_le_exp (9 / 2 * Y) (by positivity) (k - 1)) (by positivity)
      have hpow29 : (2 / 9 : ℝ) ^ (k - 1) = (9 / 2 : ℝ) * (1 / 4 : ℝ) ^ k * (8 / 9 : ℝ) ^ k := by
        conv_rhs => rw [show k = (k - 1) + 1 by omega, pow_succ, pow_succ]
        rw [show (9 / 2 : ℝ) * ((1 / 4 : ℝ) ^ (k - 1) * (1 / 4)) *
          ((8 / 9 : ℝ) ^ (k - 1) * (8 / 9)) =
          ((1 / 4 : ℝ) ^ (k - 1) * (8 / 9 : ℝ) ^ (k - 1)) * 1 by ring, mul_one, ← mul_pow]
        norm_num
      have h89 : (8 / 9 : ℝ) ^ k * Real.exp (Y / 2) ≤ 18 / Y := by
        have hlog89 : Real.log (8 / 9 : ℝ) ≤ -1 / 9 := by
          linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 8 / 9)]
        have hexp_le : (8 / 9 : ℝ) ^ k * Real.exp (Y / 2) ≤ Real.exp (-(Y / 18)) := by
          rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num), mul_comm, ← Real.exp_add]
          exact Real.exp_le_exp.mpr
            (by nlinarith [mul_le_mul_of_nonneg_left hlog89 (Nat.cast_nonneg k)])
        refine hexp_le.trans ?_
        rw [Real.exp_neg, show 18 / Y = (Y / 18)⁻¹ by field_simp [hY_pos.ne']]
        exact (inv_le_inv₀ (Real.exp_pos _) (by positivity)).mpr
          (by linarith [Real.add_one_le_exp (Y / 18)])
      calc Y ^ (k - 1) / ((k - 1).factorial : ℝ)
          ≤ (2 / 9 : ℝ) ^ (k - 1) * Real.exp (9 / 2 * Y) := h1
        _ = (9 / 2 : ℝ) * (1 / 4 : ℝ) ^ k * ((8 / 9 : ℝ) ^ k * Real.exp (Y / 2)) *
              Real.exp (4 * Y) := by
            rw [hpow29, show (9 / 2 : ℝ) * Y = Y / 2 + 4 * Y by ring, Real.exp_add]; ring
        _ ≤ (81 / Y) * (1 / 4 : ℝ) ^ k * Real.exp (4 * Y) :=
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h89 (by positivity))
              (by positivity)).trans_eq (by ring)
    have hsqrt_pos : 0 < Real.sqrt Y := Real.sqrt_pos.mpr hY_pos
    have hsqrtY_gt : 81 * C_d / c₀ < Real.sqrt Y := by
      have hY_gt : (81 * C_d / c₀) ^ 2 < Y := by
        have : (81 * C_d / c₀) ^ 2 + 1 ≤ Y := (le_max_right _ _).trans hY
        linarith
      exact (Real.sqrt_sq (by positivity)).symm.trans_lt (Real.sqrt_lt_sqrt (by positivity) hY_gt)
    have h81_le : C_d * (81 / Y) ≤ c₀ / Real.sqrt Y := by
      rw [show C_d * (81 / Y) = (81 * C_d / Real.sqrt Y) / Real.sqrt Y by
        conv_lhs => rw [← Real.mul_self_sqrt hY_pos.le]
        field_simp [hsqrt_pos.ne']]
      exact div_le_div_of_nonneg_right ((div_le_iff₀ hsqrt_pos).mpr
        (by linarith [(div_lt_iff₀ hc₀_pos).mp hsqrtY_gt])) hsqrt_pos.le
    calc |∑ m ∈ Finset.range k, b m * (Y ^ (k - 1 - m) / ((k - 1 - m).factorial : ℝ))|
        ≤ C_d * (Y ^ (k - 1) / ((k - 1).factorial : ℝ)) := hb1
      _ ≤ C_d * ((81 / Y) * (1 / 4 : ℝ) ^ k * Real.exp (4 * Y)) :=
          mul_le_mul_of_nonneg_left hpow_k1 hCd_pos.le
      _ = (C_d * (81 / Y)) * ((1 / 4 : ℝ) ^ k * Real.exp (4 * Y)) := by ring
      _ ≤ (c₀ / Real.sqrt Y) * ((1 / 4 : ℝ) ^ k * Real.exp (4 * Y)) :=
          mul_le_mul_of_nonneg_right h81_le (by positivity)
      _ = c₀ * (1 / 4 : ℝ) ^ k * (Real.exp (4 * Y) / Real.sqrt Y) := by ring
  have hmain_ge : 2 * c₀ * (1 / 4 : ℝ) ^ k * (Real.exp (4 * Y) / Real.sqrt Y) ≤
      3 * L * ∑ m ∈ Finset.range k,
        (1 / 4 : ℝ) ^ m * (Y ^ (k - 1 - m) / ((k - 1 - m).factorial : ℝ)) :=
    (by dsimp [c₀]; ring : 2 * c₀ * (1 / 4 : ℝ) ^ k * (Real.exp (4 * Y) / Real.sqrt Y) =
      3 * L * (4 * c_st * (1 / 4 : ℝ) ^ k * (Real.exp (4 * Y) / Real.sqrt Y))).trans_le
      (mul_le_mul_of_nonneg_left (hmain_l₀.trans hsingle) (by positivity))
  set B_err : ℝ :=
    ∑ m ∈ Finset.range k, b m * (Y ^ (k - 1 - m) / ((k - 1 - m).factorial : ℝ))
  rw [hdecomp]
  linarith [neg_abs_le B_err, herr_b, hmain_ge]

/-- Mean-value lower bound on $Q_k(\log(m + d)) / (m + d) - Q_k(\log m) / m$ over `ZMod 2` for
$d \in \{1, 2\}$ and $5 \log(m + d) \le k \le 2 e \log m$. -/
theorem exists_polyQ_zmod_two_div_sub_ge :
    ∃ M₀ : ℕ, 4 ≤ M₀ ∧ ∃ c₁ > 0, ∀ m d k : ℕ, M₀ ≤ m → 1 ≤ d → d ≤ 2 → 1 ≤ k →
      5 * Real.log ((m + d : ℕ) : ℝ) ≤ (k : ℝ) →
      (k : ℝ) ≤ 2 * Real.exp 1 * Real.log (m : ℝ) →
        c₁ * (1 / 4 : ℝ) ^ k * ((m : ℝ) ^ 2 / Real.sqrt (Real.log (m : ℝ))) ≤
          polyQ (ZMod 2) k (Real.log ((m + d : ℕ) : ℝ)) / ((m + d : ℕ) : ℝ) -
            polyQ (ZMod 2) k (Real.log (m : ℝ)) / (m : ℝ) := by
  obtain ⟨Y₀, _, c₀, hc₀_pos, hlo⟩ := exists_three_polyQ_sub_four_degGeThreePolyQ_ge
  set M₀ : ℕ := max 4 (⌈Real.exp Y₀⌉₊ + 1)
  refine ⟨M₀, le_max_left _ _, c₀ / 2, half_pos hc₀_pos, fun m d k hm hd1 hd2 hk1 hk5 hk2e ↦ ?_⟩
  have hm4 : 4 ≤ m := (le_max_left _ _).trans hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hlogm_gt : Y₀ < Real.log (m : ℝ) := by
    rw [← Real.log_exp Y₀]; refine Real.log_lt_log (Real.exp_pos _) ?_
    have h1 : ⌈Real.exp Y₀⌉₊ + 1 ≤ m := (le_max_right _ _).trans hm
    exact (Nat.le_ceil _).trans_lt ((by push_cast; linarith :
      (⌈Real.exp Y₀⌉₊ : ℝ) < ((⌈Real.exp Y₀⌉₊ + 1 : ℕ) : ℝ)).trans_le (by exact_mod_cast h1))
  let f : ℝ → ℝ := fun t ↦ polyQ (ZMod 2) k (Real.log t) / t
  let f' : ℝ → ℝ := fun t ↦
    (deriv (polyQ (ZMod 2) k) (Real.log t) - polyQ (ZMod 2) k (Real.log t)) / t ^ 2
  have hf_deriv : ∀ x : ℝ, 0 < x → HasDerivAt f (f' x) x := fun x hx ↦ by
    have hcomp : HasDerivAt (fun t : ℝ ↦ polyQ (ZMod 2) k (Real.log t))
        (deriv (polyQ (ZMod 2) k) (Real.log x) * x⁻¹) x := by
      rw [deriv_polyQ]
      exact (hasDerivAt_polyQ (F := ZMod 2) k (Real.log x)).comp x (Real.hasDerivAt_log hx.ne')
    exact (hcomp.div (hasDerivAt_id' x) hx.ne').congr_deriv (by dsimp [f']; field_simp [hx.ne'])
  have hlt_md : (m : ℝ) < ((m + d : ℕ) : ℝ) := by exact_mod_cast (by omega : m < m + d)
  obtain ⟨y, hy_mem, hy_slope⟩ := exists_hasDerivAt_eq_slope f f' hlt_md
    (fun x hx ↦ (hf_deriv x (hm_pos.trans_le hx.1)).continuousAt.continuousWithinAt)
    (fun x hx ↦ hf_deriv x (hm_pos.trans hx.1))
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd1
  have hdiff_f : f ((m + d : ℕ) : ℝ) - f (m : ℝ) = (d : ℝ) * f' y := by
    rw [show ((m + d : ℕ) : ℝ) - (m : ℝ) = (d : ℝ) by push_cast; ring] at hy_slope
    exact ((eq_div_iff hd_pos.ne').mp hy_slope).symm.trans (mul_comm _ _)
  set Y : ℝ := Real.log y
  have hy_pos : 0 < y := hm_pos.trans hy_mem.1
  have hlogm_lt_Y : Real.log (m : ℝ) < Y := Real.log_lt_log hm_pos hy_mem.1
  have hY_lt_logmd : Y < Real.log ((m + d : ℕ) : ℝ) := Real.log_lt_log hy_pos hy_mem.2
  have h3Q := hlo Y (hlogm_gt.le.trans hlogm_lt_Y.le) k ((by linarith : 5 * Y ≤ 5 * _).trans hk5)
    (hk2e.trans (mul_le_mul_of_nonneg_left hlogm_lt_Y.le (by positivity)))
  have hexp4Y : Real.exp (4 * Y) = y ^ 4 := by
    dsimp [Y]; rw [mul_comm, ← Real.rpow_def_of_pos hy_pos,
      show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hf'_lo : c₀ * (1 / 4 : ℝ) ^ k * (y ^ 2 / Real.sqrt Y) ≤ f' y := by
    have hd_sub : deriv (polyQ (ZMod 2) k) Y - polyQ (ZMod 2) k Y =
        3 * polyQ (ZMod 2) k Y - 4 * degGeThreePolyQ k Y := by
      have h := polyQ_zmod_two_sub_quarter_eq_degGeThreePolyQ hk1 Y
      have hd : deriv (polyQ (ZMod 2) k) Y = polyQ (ZMod 2) (k - 1) Y := by
        rw [deriv_polyQ, polyQ_def]; simp only [Nat.sub_sub]
      linarith
    have hd_sub' : deriv (polyQ (ZMod 2) k) (Real.log y) - polyQ (ZMod 2) k (Real.log y) =
        3 * polyQ (ZMod 2) k Y - 4 * degGeThreePolyQ k Y := hd_sub
    dsimp only [f']; rw [hd_sub']; rw [hexp4Y] at h3Q
    exact (by field_simp [hy_pos.ne'] : c₀ * (1 / 4 : ℝ) ^ k * (y ^ 2 / Real.sqrt Y) =
      (c₀ * (1 / 4 : ℝ) ^ k * (y ^ 4 / Real.sqrt Y)) / y ^ 2).trans_le
      (div_le_div_of_nonneg_right h3Q (sq_nonneg y))
  have hY_le_4logm : Real.sqrt Y ≤ 2 * Real.sqrt (Real.log (m : ℝ)) := by
    have hy_le_m2 : y ≤ (m : ℝ) ^ 2 := by
      have hm4_r : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm4
      have hd2_r : ((m + d : ℕ) : ℝ) ≤ (m : ℝ) + 2 := by exact_mod_cast (by omega : m + d ≤ m + 2)
      nlinarith [hy_mem.2]
    have h1 := Real.log_le_log hy_pos hy_le_m2; rw [Real.log_pow] at h1; push_cast at h1
    rw [show (2 : ℝ) * Real.sqrt (Real.log (m : ℝ)) = Real.sqrt (4 * Real.log (m : ℝ)) by
      rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.sqrt_mul (by positivity),
        Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by linarith)
  have hratio_ge : (m : ℝ) ^ 2 / (2 * Real.sqrt (Real.log (m : ℝ))) ≤ y ^ 2 / Real.sqrt Y :=
    div_le_div₀ (by positivity) (pow_le_pow_left₀ hm_pos.le hy_mem.1.le 2)
      (Real.sqrt_pos.mpr (by linarith)) hY_le_4logm
  change c₀ / 2 * (1 / 4 : ℝ) ^ k * ((m : ℝ) ^ 2 / Real.sqrt (Real.log (m : ℝ))) ≤
    f ((m + d : ℕ) : ℝ) - f (m : ℝ)
  rw [hdiff_f]
  exact (by ring : c₀ / 2 * (1 / 4 : ℝ) ^ k * ((m : ℝ) ^ 2 / Real.sqrt (Real.log (m : ℝ))) =
    1 * (c₀ * (1 / 4 : ℝ) ^ k * ((m : ℝ) ^ 2 / (2 * Real.sqrt (Real.log (m : ℝ)))))).trans_le
    ((mul_le_mul (by exact_mod_cast hd1) (mul_le_mul_of_nonneg_left hratio_ge (by positivity))
      (by positivity) (by positivity)).trans (mul_le_mul_of_nonneg_left hf'_lo hd_pos.le))

end Papers.arxiv_2206_12743
