module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rafał Kapica, Radosław Zawiski,
   "Conditions for asymptotic stability of first order scalar differential-difference equation
   with complex coefficients", arXiv:2204.08729, https://arxiv.org/abs/2204.08729, DOI:
   https://doi.org/10.24425/acs.2023.146962. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2204_08729.MainTheorem
public import Papers.arxiv_2204_08729.Fact2Stable
public import Papers.arxiv_2204_08729.Fact2Unstable

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Section 5: Literature Comparisons, Examples 1–4, Proposition 10, and Nonlinear Witnesses

Formalization of Section 5 of Kapica and Zawiski, *Conditions for asymptotic stability of first
order scalar differential-difference equation with complex coefficients*, `arXiv:2204.08729v2`
(2022-10-24), together with a nonlinear instability witness for `fact2_unstable`.

## Main declarations

* `barwell_cahlon_schmidt_mem_stabilityRegion`, `barwell_cahlon_schmidt_sufficiency`: derivation of
  the Barwell / Cahlon–Schmidt condition `‖γ‖ < -Re λ` from `stabilityRegion` and
  `corollary6_part2_unconditional`.
* `example1_stability_iff` (`\label{eq:example_1}`): exact stability threshold `γ < 20 - 5π` for
  $x'(t) = 20 i x(t) + \gamma x(t - 0.1)$ ($\gamma > 0$).
* `example2_stability` (`\label{eq:example_2_diff}`, `\label{eq:example_2_char}`): stability of
  $x'(t) = (1/4 + i\pi/4) x(t) - (1/\sqrt{2} + i/\sqrt{2}) x(t - 1)$.
* `example3Matrix`, `example3_characteristicDet_eq`, `example3_stability_iff`,
  `example3_noonburg_unit_delay_stable`, `example3_noonburg_semilinear_stable`
  (`\label{eq:example_3}`): exact maximal delay bound and Fact 2(i) exponential stability for
  Noonburg's system and its semilinear perturbation.
* `proposition7_whole_system_infty_admissibility` (`\label{prop:whole_system_infty_admissibility}`),
  `complexMulMat`, `characteristicDet_complexMulMat_eq`, `example4_mode_exponentiallyStable`
  (`\label{eq:k-th_component_of_diagonal_non-autonomous_system}`): diagonal modal stability
  characterization and exponential stability of realified $2 \times 2$ modes.
* `fact2_unstable_nonvacuous`: concrete nonlinear `IsUnstable` witness via `fact2_unstable`.

## Source correspondence

* `Kapica_Zawiski_roots_2022.10.24_arxiv.tex` (`arXiv:2204.08729`):
  - L645: `barwell_cahlon_schmidt_mem_stabilityRegion`, `barwell_cahlon_schmidt_sufficiency`.
  - `\label{eq:example_1}` (L647-653): `example1_stability_iff`.
  - `\label{eq:example_2_diff}`, `\label{eq:example_2_char}` (L654-663): `example2_stability`.
  - `\label{eq:example_3}` (L665-696): `example3Matrix`, `example3_characteristicDet_eq`,
    `example3_stability_iff`, `example3_noonburg_unit_delay_stable`,
    `example3_noonburg_semilinear_stable`.
  - `\label{eq:k-th_component_of_diagonal_non-autonomous_system}`,
    `\label{prop:whole_system_infty_admissibility}` (L697-728):
    `proposition7_whole_system_infty_admissibility`, `complexMulMat`,
    `characteristicDet_complexMulMat_eq`, `example4_mode_exponentiallyStable`.
-/

public section

open Filter Metric Set
open scoped ComplexConjugate Topology

namespace Papers.arxiv_2204_08729

/-! ### 1. Barwell / Cahlon–Schmidt Sufficiency Criterion -/

section BarwellCahlonSchmidt

/-- If `τ > 0` and `‖gam‖ < -lam.re`, then `lam.re < 1 / τ` and the shifted delayed coefficient
`gam * Complex.exp (-(lam.im * τ : ℂ) * Complex.I)` lies in `stabilityRegion τ lam.re` (in fact,
inside its open disk around the origin). -/
theorem barwell_cahlon_schmidt_mem_stabilityRegion {τ : ℝ} {lam gam : ℂ}
    (hτ : 0 < τ) (hnorm : ‖gam‖ < -lam.re) :
    lam.re < 1 / τ ∧
      gam * Complex.exp (-(lam.im * τ : ℂ) * Complex.I) ∈ stabilityRegion τ lam.re := by
  have ha_neg : lam.re < 0 := by linarith [norm_nonneg gam]
  have hat : lam.re < 1 / τ := ha_neg.trans (one_div_pos.mpr hτ)
  refine ⟨hat, ?_⟩
  rw [stabilityRegion_of_neg ha_neg, mem_lambdaNeg_iff]
  refine Or.inr ?_
  have hexp : Complex.exp (-(lam.im * τ : ℂ) * Complex.I) =
      Complex.exp (((-(lam.im * τ) : ℝ) : ℂ) * Complex.I) := by
    push_cast
    ring_nf
  rw [norm_mul, hexp, Complex.norm_exp_ofReal_mul_I, mul_one, abs_of_neg ha_neg]
  exact hnorm

/-- **Barwell / Cahlon–Schmidt sufficiency** (L645): for `τ > 0` and `‖gam‖ < -lam.re`, every root
of $s - \lambda - \gamma e^{-s\tau} = 0$ lies in $\mathbb{C}_-$. -/
theorem barwell_cahlon_schmidt_sufficiency {τ : ℝ} {lam gam : ℂ}
    (hτ : 0 < τ) (hnorm : ‖gam‖ < -lam.re) :
    ∀ s : ℂ, isCharRoot lam gam τ s → s ∈ cMinus :=
  (corollary6_part2_unconditional (τ := τ) (lam := lam) (gam := gam) hτ).1.mpr
    (barwell_cahlon_schmidt_mem_stabilityRegion hτ hnorm)

end BarwellCahlonSchmidt

/-! ### 2. Examples 1 and 2 -/

section Examples1And2

/-- **Example 1** (`\label{eq:example_1}`, L647-653): for $\gamma > 0$, every characteristic root
of $x'(t) = 20 i x(t) + \gamma x(t - 0.1)$ lies in $\mathbb{C}_-$ if and only if
$\gamma < 20 - 5\pi$. -/
theorem example1_stability_iff {γ : ℝ} (hγ : 0 < γ) :
    (∀ s : ℂ, isCharRoot (20 * Complex.I) (γ : ℂ) (1 / 10 : ℝ) s → s ∈ cMinus) ↔
      γ < 20 - 5 * Real.pi := by
  have hτ : (0 : ℝ) < 1 / 10 := by norm_num
  rw [(corollary6_part2_unconditional (τ := 1 / 10) (lam := 20 * Complex.I) (gam := γ) hτ).1]
  have hre : (20 * Complex.I).re = 0 := by simp
  have him : (20 * Complex.I).im = 20 := by simp
  have hlt : (0 : ℝ) < 1 / (1 / 10 : ℝ) := by norm_num
  have hexp : (γ : ℂ) * Complex.exp (-((20 * Complex.I).im * (1 / 10 : ℝ) : ℂ) * Complex.I) =
      (γ : ℂ) * (Complex.cos ((-2 : ℝ) : ℂ) + Complex.sin ((-2 : ℝ) : ℂ) * Complex.I) := by
    rw [him]
    have hmul : -(((20 : ℝ) : ℂ) * ((1 / 10 : ℝ) : ℂ)) * Complex.I =
        ((-2 : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [hmul, Complex.exp_mul_I]
  have harg : ((γ : ℂ) * Complex.exp (-((20 * Complex.I).im * (1 / 10 : ℝ) : ℂ) * Complex.I)).arg =
      -2 := by
    rw [hexp]
    refine Complex.arg_mul_cos_add_sin_mul_I hγ ⟨?_, ?_⟩
    · linarith [Real.pi_gt_three]
    · linarith [Real.pi_pos]
  have hnorm : ‖(γ : ℂ) * Complex.exp (-((20 * Complex.I).im * (1 / 10 : ℝ) : ℂ) * Complex.I)‖ =
      γ := by
    rw [norm_mul, Complex.norm_of_nonneg hγ.le]
    have hexp' : Complex.exp (-((20 * Complex.I).im * (1 / 10 : ℝ) : ℂ) * Complex.I) =
        Complex.exp (((-2 : ℝ) : ℂ) * Complex.I) := by
      rw [him]; push_cast; ring_nf
    rw [hexp', Complex.norm_exp_ofReal_mul_I, mul_one]
  have hcos_neg : Real.cos 2 < 0 := by
    have h2_mem : (2 : ℝ) ∈ Icc 0 Real.pi := ⟨by norm_num, by linarith [Real.pi_gt_three]⟩
    have hpi2_mem : Real.pi / 2 ∈ Icc 0 Real.pi :=
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    have hpi2_lt : Real.pi / 2 < 2 := by linarith [Real.pi_lt_four]
    have hanti := Real.strictAntiOn_cos hpi2_mem h2_mem hpi2_lt
    rwa [Real.cos_pi_div_two] at hanti
  have hre_neg :
      ((γ : ℂ) * Complex.exp (-((20 * Complex.I).im * (1 / 10 : ℝ) : ℂ) * Complex.I)).re < 0 := by
    rw [hexp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    have hcos_eq : (Complex.cos ((-2 : ℝ) : ℂ) + Complex.sin ((-2 : ℝ) : ℂ) * Complex.I).re =
        Real.cos 2 := by
      rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.add_re, Complex.ofReal_re,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
      ring_nf
      exact Real.cos_neg 2
    rw [hcos_eq]
    exact mul_neg_of_pos_of_neg hγ hcos_neg
  have hne : (γ : ℂ) * Complex.exp (-((20 * Complex.I).im * (1 / 10 : ℝ) : ℂ) * Complex.I) ≠ 0 := by
    intro h0
    rw [h0, Complex.zero_re] at hre_neg
    exact lt_irrefl 0 hre_neg
  have habs_arg :
      |((γ : ℂ) * Complex.exp (-((20 * Complex.I).im * (1 / 10 : ℝ) : ℂ) * Complex.I)).arg| =
      2 := by
    rw [harg]
    norm_num
  rw [hre, stabilityRegion_zero, mem_lambdaZero_iff]
  simp only [hlt, true_and, hne, ne_eq, not_false_eq_true, hre_neg, hnorm, habs_arg]
  have hpi_gt_two : 2 < Real.pi := by linarith [Real.pi_gt_three]
  constructor
  · intro ⟨_, hlt2⟩
    linarith
  · intro hlt2
    refine ⟨?_, ?_⟩
    · rw [lt_div_iff₀ (by norm_num)]
      linarith
    · linarith

/-- **Example 2** (`\label{eq:example_2_diff}`, `\label{eq:example_2_char}`, L654-663): every
characteristic root of $s - (\frac{1}{4} + i\frac{\pi}{4}) - (-\frac{1}{\sqrt{2}} -
\frac{i}{\sqrt{2}}) e^{-s} = 0$ lies in $\mathbb{C}_-$. -/
theorem example2_stability :
    ∀ s : ℂ, isCharRoot (1 / 4 + (Real.pi / 4) * Complex.I)
      (-(1 / Real.sqrt 2 : ℂ) - (1 / Real.sqrt 2 : ℂ) * Complex.I) 1 s → s ∈ cMinus := by
  have hτ : (0 : ℝ) < 1 := one_pos
  rw [(corollary6_part2_unconditional (τ := 1)
    (lam := 1 / 4 + (Real.pi / 4) * Complex.I)
    (gam := -(1 / Real.sqrt 2 : ℂ) - (1 / Real.sqrt 2 : ℂ) * Complex.I) hτ).1]
  have hre : (1 / 4 + (Real.pi / 4 : ℂ) * Complex.I).re = 1 / 4 := by
    simp [Complex.add_re, Complex.mul_re, ← Complex.ofReal_ofNat]
  have him : (1 / 4 + (Real.pi / 4 : ℂ) * Complex.I).im = Real.pi / 4 := by
    simp [Complex.add_im, Complex.mul_im]
  have hexp_val :
      (-(1 / Real.sqrt 2 : ℂ) - (1 / Real.sqrt 2 : ℂ) * Complex.I) *
        Complex.exp (-((1 / 4 + (Real.pi / 4 : ℂ) * Complex.I).im * (1 : ℝ) : ℂ) * Complex.I) =
      (-1 : ℂ) := by
    rw [him, Complex.ofReal_one, mul_one]
    have hexp_eq : Complex.exp (-((Real.pi / 4 : ℝ) : ℂ) * Complex.I) =
        Complex.cos ((-(Real.pi / 4 : ℝ) : ℝ) : ℂ) +
          Complex.sin ((-(Real.pi / 4 : ℝ) : ℝ) : ℂ) * Complex.I := by
      rw [← Complex.exp_mul_I]
      congr 1
      push_cast
      rfl
    have hcos : Complex.cos ((-(Real.pi / 4 : ℝ) : ℝ) : ℂ) = ((Real.sqrt 2 / 2 : ℝ) : ℂ) := by
      rw [← Complex.ofReal_cos, Real.cos_neg, Real.cos_pi_div_four]
    have hsin : Complex.sin ((-(Real.pi / 4 : ℝ) : ℝ) : ℂ) = -((Real.sqrt 2 / 2 : ℝ) : ℂ) := by
      rw [← Complex.ofReal_sin, Real.sin_neg, Real.sin_pi_div_four, Complex.ofReal_neg]
    rw [hexp_eq, hcos, hsin]
    have hsqrt2_ne : (Real.sqrt 2 : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num))
    push_cast
    field_simp [hsqrt2_ne]
    ring_nf
    rw [Complex.I_sq]
    ring
  refine ⟨by rw [hre]; norm_num, ?_⟩
  rw [hexp_val, hre]
  exact stabilityRegion_nonempty_witnesses.2.2

end Examples1And2

/-! ### 3. Example 3: Noonburg's Delay System and Semilinear Perturbation -/

section Example3

/-- Delay matrix $B = \begin{pmatrix} -1 & 1/8 \\ -1 & -1 \end{pmatrix}$ in Noonburg's example
(`\label{eq:example_3}`, L668-672). -/
noncomputable def example3Matrix : Matrix (Fin 2) (Fin 2) ℝ := ![![-1, 1 / 8], ![-1, -1]]

/-- Definitional unfolding of `example3Matrix`. -/
theorem example3Matrix_def :
    example3Matrix = ![![-1, 1 / 8], ![-1, -1]] := by
  unfold example3Matrix; rfl

/-- Entrywise evaluation of `example3Matrix`. -/
@[simp, grind =]
theorem example3Matrix_apply (i j : Fin 2) :
    example3Matrix i j = (![![-1, 1 / 8], ![-1, -1]] : Matrix (Fin 2) (Fin 2) ℝ) i j := by
  unfold example3Matrix; rfl

/-- Factorization of the characteristic determinant of $x'(t) = B x(t - \tau)$ for
$B = \mathrm{example3Matrix}$ over the conjugate pair of eigenvalues $-1 \pm i/\sqrt{8}$. -/
theorem example3_characteristicDet_eq (τ : ℝ) (s : ℂ) :
    characteristicDet 0 (toComplexMatrix example3Matrix) τ s =
      charFun 0 (-1 + (1 / Real.sqrt 8 : ℂ) * Complex.I) τ s *
        charFun 0 (-1 - (1 / Real.sqrt 8 : ℂ) * Complex.I) τ s := by
  have hdet : characteristicDet 0 (toComplexMatrix example3Matrix) τ s =
      (s + Complex.exp (-s * (τ : ℂ))) * (s + Complex.exp (-s * (τ : ℂ))) -
        (-Complex.exp (-s * (τ : ℂ)) / 8) * Complex.exp (-s * (τ : ℂ)) := by
    rw [characteristicDet_apply, Matrix.det_fin_two]
    simp only [characteristicMatrix_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
      Matrix.zero_apply, toComplexMatrix_apply, example3Matrix_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    norm_num
    ring
  rw [hdet, charFun_apply, charFun_apply]
  have hsq8 : (Real.sqrt 8 : ℂ) ^ 2 = 8 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hsqrt8_ne : (Real.sqrt 8 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num))
  field_simp [hsqrt8_ne]
  ring_nf
  rw [hsq8, Complex.I_sq]
  ring

private theorem arctan_lt_self_of_pos {x : ℝ} (hx : 0 < x) : Real.arctan x < x := by
  let g : ℝ → ℝ := fun t ↦ t - Real.arctan t
  have hg_mono : StrictMonoOn g (Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0)
      (continuous_id.sub Real.continuous_arctan).continuousOn fun t ht ↦ ?_
    rw [interior_Ici] at ht
    have ht_pos : 0 < t := ht
    have hd : HasDerivAt g (1 - 1 / (1 + t ^ 2)) t :=
      (hasDerivAt_id t).sub (Real.hasDerivAt_arctan t)
    rw [hd.deriv, sub_pos, div_lt_one (by positivity)]
    nlinarith [sq_pos_of_pos ht_pos]
  have hg0 : g 0 = 0 := by simp [g]
  have hlt := hg_mono le_rfl hx.le hx
  dsimp [g] at hlt
  linarith

/-- **Example 3** (`\label{eq:example_3}`, L690-695): for $\tau > 0$, all characteristic roots of
$x'(t) = B x(t - \tau)$ with $B = \mathrm{example3Matrix}$ lie in $\mathbb{C}_-$ if and only if
$\tau < \frac{2\sqrt{2}}{3} \left(\frac{\pi}{2} - \arctan \frac{1}{\sqrt{8}}\right)$. -/
theorem example3_stability_iff {τ : ℝ} (hτ : 0 < τ) :
    (∀ s : ℂ, characteristicDet 0 (toComplexMatrix example3Matrix) τ s = 0 → s ∈ cMinus) ↔
      τ < (2 * Real.sqrt 2 / 3) * (Real.pi / 2 - Real.arctan (1 / Real.sqrt 8)) := by
  set η : ℂ := -1 + (1 / Real.sqrt 8 : ℂ) * Complex.I
  have hconj_η : starRingEnd ℂ η = -1 - (1 / Real.sqrt 8 : ℂ) * Complex.I := by
    simp only [η, map_add, map_neg, map_one, map_mul, map_div₀, Complex.conj_I]
    have hconj_sqrt : starRingEnd ℂ (Real.sqrt 8 : ℂ) = (Real.sqrt 8 : ℂ) :=
      Complex.conj_ofReal _
    rw [hconj_sqrt]
    ring
  have hspec_iff :
      (∀ s : ℂ, characteristicDet 0 (toComplexMatrix example3Matrix) τ s = 0 → s ∈ cMinus) ↔
        (∀ s : ℂ, isCharRoot 0 η τ s → s ∈ cMinus) := by
    have hpair := corollary6_part2_unconditional (τ := τ) (lam := 0) (gam := η) hτ
    have hconj_eq : (∀ s : ℂ, isCharRoot (starRingEnd ℂ 0) (starRingEnd ℂ η) τ s → s ∈ cMinus) ↔
        (∀ s : ℂ, isCharRoot 0 η τ s → s ∈ cMinus) := by
      rw [hpair.2, hpair.1]
    rw [map_zero, hconj_η] at hconj_eq
    constructor
    · intro hall s hs
      refine hall s ?_
      rw [example3_characteristicDet_eq, (isCharRoot_iff 0 η τ s).mp hs, zero_mul]
    · intro hall s hs
      rw [example3_characteristicDet_eq, mul_eq_zero] at hs
      rcases hs with h1 | h2
      · exact hall s ((isCharRoot_iff 0 η τ s).mpr h1)
      · exact (hconj_eq.mpr hall) s
          ((isCharRoot_iff 0 (-1 - (1 / Real.sqrt 8 : ℂ) * Complex.I) τ s).mpr h2)
  rw [hspec_iff]
  have hcor := corollary6_part1 (τ := τ) (a := 0) (η := η) hτ (by positivity)
  rw [Complex.ofReal_zero] at hcor
  rw [hcor, stabilityRegion_zero, mem_lambdaZero_iff]
  have hη_re : η.re = -1 := by simp [η]
  have hη_im : η.im = 1 / Real.sqrt 8 := by
    simp [η]
    field_simp [(Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 8))]
    rw [Real.sq_sqrt (by norm_num)]
  have hη_ne : η ≠ 0 := by
    intro h0
    rw [h0, Complex.zero_re] at hη_re
    norm_num at hη_re
  have hη_re_lt : η.re < 0 := by rw [hη_re]; norm_num
  have hnorm_val : ‖η‖ = 3 * Real.sqrt 2 / 4 := by
    have hsq : ‖η‖ ^ 2 = (3 * Real.sqrt 2 / 4) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, hη_re, hη_im]
      ring_nf
      rw [inv_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    have hpos_r : (0 : ℝ) ≤ 3 * Real.sqrt 2 / 4 := by positivity
    nlinarith [norm_nonneg η]
  have hnorm_pos : 0 < ‖η‖ := norm_pos_iff.mpr hη_ne
  have hinv_norm : 1 / ‖η‖ = 2 * Real.sqrt 2 / 3 := by
    rw [hnorm_val]
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hne : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
    field_simp [hne]
    linarith
  have him_pos : 0 < η.im := by rw [hη_im]; positivity
  have harg_gt : Real.pi / 2 < η.arg := by
    have h1 : Real.pi / 2 < |η.arg| := by
      by_contra! hle
      exact absurd (Complex.abs_arg_le_pi_div_two_iff.mp hle) (not_le.mpr hη_re_lt)
    rwa [abs_of_nonneg (Complex.arg_nonneg_iff.mpr him_pos.le)] at h1
  have harg_lt : η.arg < Real.pi := Complex.arg_lt_pi_iff.mpr (Or.inr him_pos.ne')
  have htan : Real.tan (Real.pi - η.arg) = 1 / Real.sqrt 8 := by
    rw [Real.tan_pi_sub, Real.tan_eq_sin_div_cos, Complex.sin_arg, Complex.cos_arg hη_ne,
      hη_im, hη_re]
    field_simp [hnorm_pos.ne']
  have harg_eq : η.arg = Real.pi - Real.arctan (1 / Real.sqrt 8) := by
    have hbeta : Real.pi - η.arg = Real.arctan (1 / Real.sqrt 8) := by
      rw [← htan, Real.arctan_tan (by linarith) (by linarith [Real.pi_pos])]
    linarith
  have habs_arg : |η.arg| = Real.pi - Real.arctan (1 / Real.sqrt 8) := by
    rw [abs_of_nonneg (Complex.arg_nonneg_iff.mpr him_pos.le), harg_eq]
  have harctan_pos : 0 < Real.arctan (1 / Real.sqrt 8) := by
    rw [← Real.arctan_zero]
    exact Real.arctan_strictMono (by positivity)
  have hbound_lt : (2 * Real.sqrt 2 / 3) * (Real.pi / 2 - Real.arctan (1 / Real.sqrt 8)) <
      (2 * Real.sqrt 2 / 3) * (Real.pi / 2) := by
    have hk : 0 < 2 * Real.sqrt 2 / 3 := by positivity
    nlinarith
  have h1_iff : ‖η‖ < Real.pi / (2 * τ) ↔ τ < (2 * Real.sqrt 2 / 3) * (Real.pi / 2) := by
    rw [lt_div_iff₀ (by positivity), mul_comm ‖η‖, mul_comm 2 τ, mul_assoc,
      ← lt_div_iff₀ (by positivity : 0 < 2 * ‖η‖)]
    have hrhs : Real.pi / (2 * ‖η‖) = (2 * Real.sqrt 2 / 3) * (Real.pi / 2) := by
      calc Real.pi / (2 * ‖η‖) = (1 / ‖η‖) * (Real.pi / 2) := by ring
        _ = (2 * Real.sqrt 2 / 3) * (Real.pi / 2) := by rw [hinv_norm]
    rw [hrhs]
  have h2_iff : τ * ‖η‖ + Real.pi / 2 < |η.arg| ↔
      τ < (2 * Real.sqrt 2 / 3) * (Real.pi / 2 - Real.arctan (1 / Real.sqrt 8)) := by
    rw [habs_arg]
    have hsub : τ * ‖η‖ + Real.pi / 2 < Real.pi - Real.arctan (1 / Real.sqrt 8) ↔
        τ * ‖η‖ < Real.pi / 2 - Real.arctan (1 / Real.sqrt 8) := by
      constructor <;> intro h <;> linarith
    rw [hsub, ← lt_div_iff₀ hnorm_pos, div_eq_mul_inv, ← one_div, hinv_norm, mul_comm]
  simp only [hη_ne, ne_eq, not_false_eq_true, hη_re_lt, h1_iff, h2_iff, true_and]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.trans hbound_lt, h⟩⟩

private theorem one_lt_example3_critical_tau :
    (1 : ℝ) < (2 * Real.sqrt 2 / 3) * (Real.pi / 2 - Real.arctan (1 / Real.sqrt 8)) := by
  have hsqrt2_gt : (1.4 : ℝ) < Real.sqrt 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1.4)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hsqrt8_eq : Real.sqrt 8 = 2 * Real.sqrt 2 := by
    rw [show (8 : ℝ) = 2 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
  have harctan_lt : Real.arctan (1 / Real.sqrt 8) < 1 / Real.sqrt 8 :=
    arctan_lt_self_of_pos (by positivity)
  have hinv_lt : 1 / Real.sqrt 8 < 5 / 14 := by
    rw [hsqrt8_eq, div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hpi_gt : (3 / 2 : ℝ) < Real.pi / 2 := by linarith [Real.pi_gt_three]
  have hdiff_gt : (8 / 7 : ℝ) < Real.pi / 2 - Real.arctan (1 / Real.sqrt 8) := by
    linarith
  have hfac_gt : (28 / 30 : ℝ) < 2 * Real.sqrt 2 / 3 := by linarith
  calc
    (1 : ℝ) < (28 / 30 : ℝ) * (8 / 7 : ℝ) := by norm_num
    _ < (2 * Real.sqrt 2 / 3) * (Real.pi / 2 - Real.arctan (1 / Real.sqrt 8)) := by
        gcongr

private theorem jacobian_linear_add {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) :
    let f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
      fun x y ↦ Matrix.toEuclideanLin A x + Matrix.toEuclideanLin B y
    IsEquilibrium f 0 ∧ ContDiffAt ℝ 1 (Function.uncurry f) (0, 0) ∧
      jacobianFst f 0 = A ∧ jacobianSnd f 0 = B := by
  intro f
  let L₁ := (Matrix.toEuclideanLin A).toContinuousLinearMap
  let L₂ := (Matrix.toEuclideanLin B).toContinuousLinearMap
  let F₁ := L₁.comp (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin n))
    (EuclideanSpace ℝ (Fin n)))
  let F₂ := L₂.comp (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin n))
    (EuclideanSpace ℝ (Fin n)))
  have heq : IsEquilibrium f 0 := by simp [f]
  have hcd : ContDiffAt ℝ 1 (Function.uncurry f) (0, 0) := by
    have hfun : Function.uncurry f = fun p ↦ F₁ p + F₂ p := by
      funext p
      rfl
    rw [hfun]
    exact (F₁.contDiff.add F₂.contDiff).contDiffAt
  have hfst : jacobianFst f 0 = A := by
    have hfn : (fun u : EuclideanSpace ℝ (Fin n) ↦ f u 0) = fun u ↦ L₁ u := by
      funext u
      simp [f, L₁]
    apply Matrix.toEuclideanLin.injective
    rw [toEuclideanLin_jacobianFst, hfn, L₁.fderiv]
    ext v i
    simp [L₁]
  have hsnd : jacobianSnd f 0 = B := by
    have hfn : (fun v : EuclideanSpace ℝ (Fin n) ↦ f 0 v) = fun v ↦ L₂ v := by
      funext v
      simp [f, L₂]
    apply Matrix.toEuclideanLin.injective
    rw [toEuclideanLin_jacobianSnd, hfn, L₂.fderiv]
    ext v i
    simp [L₂]
  exact ⟨heq, hcd, hfst, hsnd⟩

private theorem example3_stable_of_linearization
    (f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (heq : IsEquilibrium f 0) (hf : ContDiffAt ℝ 1 (Function.uncurry f) (0, 0))
    (hfst : jacobianFst f 0 = 0) (hsnd : jacobianSnd f 0 = example3Matrix) :
    IsExponentiallyStable f 1 0 := by
  have hspec : ∀ s : ℂ, characteristicDet (jacobianFstC f 0) (jacobianSndC f 0) 1 s = 0 →
      s ∈ cMinus := by
    intro s hs
    have hA : jacobianFstC f 0 = 0 := by
      ext i j
      rw [jacobianFstC_apply, hfst]
      simp
    have hB : jacobianSndC f 0 = toComplexMatrix example3Matrix := by
      ext i j
      rw [jacobianSndC_apply, hsnd, toComplexMatrix_apply]
    rw [hA, hB] at hs
    exact (example3_stability_iff one_pos).mpr one_lt_example3_critical_tau s hs
  exact fact2_exponentiallyStable f 1 0 one_pos heq hf hspec

/-- **Example 3** (`\label{eq:example_3}`, L666-695): Noonburg's linear delay system
$x'(t) = B x(t - 1)$ with $B = \mathrm{example3Matrix}$ is exponentially stable at $0$. -/
theorem example3_noonburg_unit_delay_stable :
    IsExponentiallyStable
      (fun _ y : EuclideanSpace ℝ (Fin 2) ↦ Matrix.toEuclideanLin example3Matrix y) 1 0 := by
  let f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun _ y ↦ Matrix.toEuclideanLin example3Matrix y
  let L₂ := (Matrix.toEuclideanLin example3Matrix).toContinuousLinearMap
  have heq : IsEquilibrium f 0 := by simp [f]
  have hcd : ContDiffAt ℝ 1 (Function.uncurry f) (0, 0) := by
    have hfun : Function.uncurry f =
        L₂.comp (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 2))
          (EuclideanSpace ℝ (Fin 2))) := by
      funext p
      rfl
    rw [hfun]
    exact ContinuousLinearMap.contDiff _ |>.contDiffAt
  have hfst : jacobianFst f 0 = 0 := by
    have hfn : (fun u : EuclideanSpace ℝ (Fin 2) ↦ f u 0) = fun _ ↦ 0 := by
      funext u; simp [f]
    apply Matrix.toEuclideanLin.injective
    rw [toEuclideanLin_jacobianFst, hfn, fderiv_const_apply]
    ext v i
    simp
  have hsnd : jacobianSnd f 0 = example3Matrix := by
    have hfn : (fun v : EuclideanSpace ℝ (Fin 2) ↦ f 0 v) = fun v ↦ L₂ v := by
      funext v; rfl
    apply Matrix.toEuclideanLin.injective
    rw [toEuclideanLin_jacobianSnd, hfn, L₂.fderiv]
    ext v i
    simp [L₂]
  exact example3_stable_of_linearization f heq hcd hfst hsnd

/-- **Example 3** (Noonburg semilinear perturbation, L666-677): adding the higher-order
nonlinearity $\|x(t)\|^2 x(t - 1)$ preserves exponential stability at $0$ for $\tau = 1$ via
Fact 2(i) (`fact2_exponentiallyStable`). -/
theorem example3_noonburg_semilinear_stable :
    IsExponentiallyStable
      (fun x y : EuclideanSpace ℝ (Fin 2) ↦
        Matrix.toEuclideanLin example3Matrix y + (‖x‖ ^ 2) • y) 1 0 := by
  let f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun x y ↦ Matrix.toEuclideanLin example3Matrix y + (‖x‖ ^ 2) • y
  let L₂ := (Matrix.toEuclideanLin example3Matrix).toContinuousLinearMap
  have heq : IsEquilibrium f 0 := by simp [f]
  have hcd : ContDiffAt ℝ 1 (Function.uncurry f) (0, 0) := by
    have hfun : Function.uncurry f =
        fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
          L₂ p.2 + (‖p.1‖ ^ 2) • p.2 := by
      funext p
      rfl
    rw [hfun]
    exact ((L₂.comp (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 2))
      (EuclideanSpace ℝ (Fin 2)))).contDiff.add
      (((contDiff_norm_sq ℝ).comp contDiff_fst).smul contDiff_snd)).contDiffAt
  have hfst : jacobianFst f 0 = 0 := by
    have hfn : (fun u : EuclideanSpace ℝ (Fin 2) ↦ f u 0) = fun _ ↦ 0 := by
      funext u; simp [f]
    apply Matrix.toEuclideanLin.injective
    rw [toEuclideanLin_jacobianFst, hfn, fderiv_const_apply]
    ext v i
    simp
  have hsnd : jacobianSnd f 0 = example3Matrix := by
    have hfn : (fun v : EuclideanSpace ℝ (Fin 2) ↦ f 0 v) = fun v ↦ L₂ v := by
      funext v; simp [f, L₂]
    apply Matrix.toEuclideanLin.injective
    rw [toEuclideanLin_jacobianSnd, hfn, L₂.fderiv]
    ext v i
    simp [L₂]
  exact example3_stable_of_linearization f heq hcd hfst hsnd

end Example3

/-! ### 4. Example 4 and Proposition 10: Diagonal Retarded PDE Modes -/

section Example4AndProp7

/-- **Proposition 10** (`\label{prop:whole_system_infty_admissibility}`, L720-726): for $\tau > 0$
and sequences $(\lambda_k)_{k \in \mathbb{N}}, (\gamma_k)_{k \in \mathbb{N}} \subset \mathbb{C}$,
every $k$-th modal characteristic equation $s - \lambda_k - \gamma_k e^{-s\tau} = 0$ has all
roots in $\mathbb{C}_-$ if and only if $\mathrm{Re}\,\lambda_k < 1/\tau$ and
$\gamma_k e^{-i(\mathrm{Im}\,\lambda_k)\tau} \in \Lambda_{\tau, \mathrm{Re}\,\lambda_k}$ for all
$k \in \mathbb{N}$. -/
theorem proposition7_whole_system_infty_admissibility {τ : ℝ} (hτ : 0 < τ) (lam gam : ℕ → ℂ) :
    (∀ k : ℕ, ∀ s : ℂ, isCharRoot (lam k) (gam k) τ s → s ∈ cMinus) ↔
      ∀ k : ℕ, (lam k).re < 1 / τ ∧
        gam k * Complex.exp (-((lam k).im * τ : ℂ) * Complex.I) ∈
          stabilityRegion τ (lam k).re :=
  forall_congr' fun k ↦
    (corollary6_part2_unconditional (τ := τ) (lam := lam k) (gam := gam k) hτ).1

/-- Real $2 \times 2$ matrix representing multiplication by $z \in \mathbb{C}$ on
$\mathbb{R}^2 \cong \mathbb{C}$. -/
def complexMulMat (z : ℂ) : Matrix (Fin 2) (Fin 2) ℝ :=
  ![![z.re, -z.im], ![z.im, z.re]]

/-- Definitional unfolding of `complexMulMat`. -/
theorem complexMulMat_def (z : ℂ) :
    complexMulMat z = ![![z.re, -z.im], ![z.im, z.re]] := by
  unfold complexMulMat; rfl

/-- Entrywise evaluation of `complexMulMat`. -/
@[simp, grind =]
theorem complexMulMat_apply (z : ℂ) (i j : Fin 2) :
    complexMulMat z i j = (![![z.re, -z.im], ![z.im, z.re]] : Matrix (Fin 2) (Fin 2) ℝ) i j := by
  unfold complexMulMat; rfl

/-- Factorization of the characteristic determinant of the realified $2 \times 2$ linear delay
equation $x'(t) = M_\lambda x(t) + M_\gamma x(t - \tau)$ into scalar complex and conjugate
characteristic functions. -/
theorem characteristicDet_complexMulMat_eq (lam gam : ℂ) (τ : ℝ) (s : ℂ) :
    characteristicDet (toComplexMatrix (complexMulMat lam))
      (toComplexMatrix (complexMulMat gam)) τ s =
      charFun lam gam τ s * charFun (starRingEnd ℂ lam) (starRingEnd ℂ gam) τ s := by
  let c : ℂ := Complex.exp (-s * (τ : ℂ))
  let u : ℂ := s - (lam.re : ℂ) - c * (gam.re : ℂ)
  let v : ℂ := (lam.im : ℂ) + c * (gam.im : ℂ)
  have hdet :
      characteristicDet (toComplexMatrix (complexMulMat lam))
        (toComplexMatrix (complexMulMat gam)) τ s = u ^ 2 + v ^ 2 := by
    rw [characteristicDet_apply, Matrix.det_fin_two]
    simp only [characteristicMatrix_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
      toComplexMatrix_apply, complexMulMat_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    dsimp only [u, v, c]
    norm_num
    ring
  have h1 : charFun lam gam τ s = u - Complex.I * v := by
    apply Complex.ext <;> simp [charFun_apply, u, v, c] <;> ring
  have h2 : charFun (starRingEnd ℂ lam) (starRingEnd ℂ gam) τ s = u + Complex.I * v := by
    apply Complex.ext <;> simp [charFun_apply, u, v, c] <;> ring
  rw [hdet, h1, h2,
    show (u - Complex.I * v) * (u + Complex.I * v) = u ^ 2 - Complex.I ^ 2 * v ^ 2 by ring,
    Complex.I_sq]
  ring

/-- **Example 4** (`\label{eq:k-th_component_of_diagonal_non-autonomous_system}`, L711-728): under
Proposition 10's stability condition on $(\lambda_k, \gamma_k)$, the realified $\mathbb{R}^2$
linear delay mode $x'(t) = M_{\lambda_k} x(t) + M_{\gamma_k} x(t - \tau)$ is exponentially stable
at $0$. -/
theorem example4_mode_exponentiallyStable {τ : ℝ} (hτ : 0 < τ) (lam gam : ℕ → ℂ) (k : ℕ)
    (hstab : (lam k).re < 1 / τ ∧
      gam k * Complex.exp (-((lam k).im * τ : ℂ) * Complex.I) ∈ stabilityRegion τ (lam k).re) :
    IsExponentiallyStable
      (fun x y ↦ Matrix.toEuclideanLin (complexMulMat (lam k)) x +
        Matrix.toEuclideanLin (complexMulMat (gam k)) y) τ 0 := by
  let f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun x y ↦ Matrix.toEuclideanLin (complexMulMat (lam k)) x +
      Matrix.toEuclideanLin (complexMulMat (gam k)) y
  obtain ⟨heq, hcd, hfst, hsnd⟩ :=
    jacobian_linear_add (complexMulMat (lam k)) (complexMulMat (gam k))
  have hpair := corollary6_part2_unconditional (τ := τ) (lam := lam k) (gam := gam k) hτ
  have hspec : ∀ s : ℂ, characteristicDet (jacobianFstC f 0) (jacobianSndC f 0) τ s = 0 →
      s ∈ cMinus := by
    intro s hs
    have hA : jacobianFstC f 0 = toComplexMatrix (complexMulMat (lam k)) := by
      ext i j
      rw [jacobianFstC_apply, hfst, toComplexMatrix_apply]
    have hB : jacobianSndC f 0 = toComplexMatrix (complexMulMat (gam k)) := by
      ext i j
      rw [jacobianSndC_apply, hsnd, toComplexMatrix_apply]
    rw [hA, hB, characteristicDet_complexMulMat_eq, mul_eq_zero] at hs
    rcases hs with h1 | h2
    · exact (hpair.1.mpr hstab) s ((isCharRoot_iff _ _ _ _).mpr h1)
    · exact (hpair.2.mpr hstab) s ((isCharRoot_iff _ _ _ _).mpr h2)
  exact fact2_exponentiallyStable f τ 0 hτ heq hcd hspec

end Example4AndProp7

/-! ### 5. Nonlinear Fact 2(ii) Non-Vacuity Witness -/

section Fact2UnstableWitness

/-- Non-vacuity witness for `fact2_unstable`: on the nonlinear scalar delay system
$x'(t) = x(t) + \|x(t)\|^2 x(t)$ with delay $\tau = 1$ at equilibrium $x_0 = 0$, all linearized
characteristic roots lie in $\mathbb{C}_+$ (`s = 1`) and `IsUnstable f 1 0` holds. -/
theorem fact2_unstable_nonvacuous :
    let f : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      fun x _ ↦ x + (‖x‖ ^ 2) • x
    0 < (1 : ℝ) ∧ IsEquilibrium f 0 ∧ ContDiffAt ℝ 1 (Function.uncurry f) (0, 0) ∧
      (∀ s : ℂ, characteristicDet (jacobianFstC f 0) (jacobianSndC f 0) 1 s = 0 → s ∈ cPlus) ∧
      IsUnstable f 1 0 := by
  intro f
  have heq : IsEquilibrium f 0 := by simp [f]
  have hf : ContDiffAt ℝ 1 (Function.uncurry f) (0, 0) := by
    have hfun : Function.uncurry f =
        fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦ p.1 + (‖p.1‖ ^ 2) • p.1 :=
      rfl
    rw [hfun]
    exact (contDiff_fst.add ((contDiff_norm_sq ℝ).comp contDiff_fst |>.smul
      contDiff_fst)).contDiffAt
  have hfst : jacobianFst f 0 = (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    have hcubic : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin 1) ↦ (‖u‖ ^ 2) • u)
        (0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1)) 0 := by
      rw [hasFDerivAt_iff_isLittleO_nhds_zero]
      simp only [zero_add, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        zero_smul, sub_zero, zero_apply]
      refine Asymptotics.isLittleO_iff.mpr fun c hc ↦ ?_
      refine Metric.eventually_nhds_iff_ball.mpr
        ⟨Real.sqrt c, Real.sqrt_pos.mpr hc, fun y hy ↦ ?_⟩
      rw [mem_ball_zero_iff] at hy
      have hy_sq : ‖y‖ ^ 2 ≤ c := by
        have hsq : ‖y‖ ^ 2 < (Real.sqrt c) ^ 2 :=
          sq_lt_sq' (by linarith [norm_nonneg y, Real.sqrt_nonneg c]) hy
        linarith [Real.sq_sqrt hc.le]
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact mul_le_mul_of_nonneg_right hy_sq (norm_nonneg y)
    have hlin : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin 1) ↦ f u 0)
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))) 0 := by
      have hid : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin 1) ↦ u)
          (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))) 0 := hasFDerivAt_id 0
      dsimp only [f]
      have h := hid.fun_add hcubic
      rwa [add_zero] at h
    apply Matrix.toEuclideanLin.injective
    rw [toEuclideanLin_jacobianFst, hlin.fderiv]
    ext v i
    simp [Matrix.toEuclideanLin]
  have hsnd : jacobianSnd f 0 = 0 := by
    have hconst : (fun v : EuclideanSpace ℝ (Fin 1) ↦ f 0 v) = fun _ ↦ 0 := by
      funext v; simp [f]
    apply Matrix.toEuclideanLin.injective
    rw [toEuclideanLin_jacobianSnd, hconst, fderiv_const_apply]
    ext v i
    simp [Matrix.toEuclideanLin]
  have hspec : ∀ s : ℂ,
      characteristicDet (jacobianFstC f 0) (jacobianSndC f 0) 1 s = 0 → s ∈ cPlus := by
    intro s hs
    have hA : jacobianFstC f 0 = (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
      ext i j
      fin_cases i
      fin_cases j
      rw [jacobianFstC_apply, hfst]
      simp
    have hB : jacobianSndC f 0 = 0 := by
      ext i j
      rw [jacobianSndC_apply, hsnd]
      simp
    rw [characteristicDet_apply, characteristicMatrix_apply, hA, hB, smul_zero, sub_zero] at hs
    have hdet : (s • (1 : Matrix (Fin 1) (Fin 1) ℂ) - 1).det = s - 1 := by simp
    rw [hdet] at hs
    have hs_eq : s = 1 := by linear_combination hs
    rw [mem_cPlus_iff, hs_eq]
    norm_num
  exact ⟨one_pos, heq, hf, hspec, fact2_unstable f 1 0 one_pos heq hf hspec⟩

end Fact2UnstableWitness

end Papers.arxiv_2204_08729
