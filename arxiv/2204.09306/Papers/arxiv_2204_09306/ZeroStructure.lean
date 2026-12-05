module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
R. B. Paris, "On the nu-zeros of the Bessel functions of purely imaginary order",
arXiv:2204.09306 (staged 2022-04-20, corresponding to v1), https://arxiv.org/abs/2204.09306.
Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2204_09306.Zeros

import PaperLib.Analysis.Analytic.ZeroSet
import Mathlib.Algebra.Order.Round
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Topology.DiscreteSubset

/-!
# Countability, Compact Finiteness, and Large-$\nu$ Branch Exhaustiveness of Zero Sets

Global structure of the real $\nu$-zero sets of $L_{i\nu}(x)$, $K_{i\nu}(x)$, $F_{i\nu}(x)$, and
$G_{i\nu}(x)$ for fixed positive argument $x > 0$ in R. B. Paris,
*On the $\nu$-zeros of the Bessel functions of purely imaginary order* (`arXiv:2204.09306v1`):

1. **Countability and compact finiteness**: using real-analyticity in the order variable on `ℝ`
   and `AnalyticOnNhd.countable_setOf_eq_zero`, the real and positive zero sets of
   $L_{i\nu}(x)$, $K_{i\nu}(x)$, $F_{i\nu}(x)$, and $G_{i\nu}(x)$ are countable (guarding
   `L_{i\nu}` and `G_{i\nu}` at `ν ≠ 0` to exclude the `ν = 0` division pole), and have only
   finitely many zeros on any compact interval `[a, b]`.
2. **Large-$\nu$ branch exhaustiveness**: every sufficiently large positive zero `ν'` of
   $L_{i\nu}(x)$, $K_{i\nu}(x)$, $F_{i\nu}(x)$, or $G_{i\nu}(x)$ belongs to the asymptotic
   branch sequence `ν n` (`n ≥ N₀`), leaving only finitely many positive zeros outside the
   asymptotic branch enumeration.

## Main declarations

* `Papers.arxiv_2204_09306.besselLImag_countable_zeros`,
  `Papers.arxiv_2204_09306.besselLImag_countable_pos_zeros`,
  `Papers.arxiv_2204_09306.besselKImag_countable_zeros`,
  `Papers.arxiv_2204_09306.besselKImag_countable_pos_zeros`,
  `Papers.arxiv_2204_09306.besselKImagConn_countable_zeros`,
  `Papers.arxiv_2204_09306.besselFImag_countable_zeros`,
  `Papers.arxiv_2204_09306.besselFImag_countable_pos_zeros`,
  `Papers.arxiv_2204_09306.besselGImag_countable_zeros`,
  `Papers.arxiv_2204_09306.besselGImag_countable_pos_zeros`: countability of real and positive
  $\nu$-zero sets for fixed $x > 0$.
* `Papers.arxiv_2204_09306.besselLImag_finite_zeros_Icc`,
  `Papers.arxiv_2204_09306.besselKImag_finite_zeros_Icc`,
  `Papers.arxiv_2204_09306.besselFImag_finite_zeros_Icc`,
  `Papers.arxiv_2204_09306.besselGImag_finite_zeros_Icc`: finiteness of zeros on compact
  intervals `[a, b]`.
* `Papers.arxiv_2204_09306.besselLImag_branch_zeros_exhaustive`,
  `Papers.arxiv_2204_09306.besselKImag_branch_zeros_exhaustive`,
  `Papers.arxiv_2204_09306.besselKImagConn_branch_zeros_exhaustive`,
  `Papers.arxiv_2204_09306.besselFImag_branch_zeros_exhaustive`,
  `Papers.arxiv_2204_09306.besselGImag_branch_zeros_exhaustive`: large-$\nu$ exhaustiveness
  of the asymptotic branch sequences , , , ,
  showing that all sufficiently large positive zeros equal `ν n` for some `n ≥ N₀` and only
  finitely many positive zeros fall outside the branch range.

## Source correspondence

* `main.tex` (`arXiv:2204.09306v1`):
  - Abstract and Section 1 (lines 47, 96–99): countably infinite real $\nu$-zero sets and
    asymptotic enumeration `ν_n` of all large positive zeros.
  - Section 2.1 and Section 3: `besselLImag_branch_zeros_exhaustive`,
    `besselKImag_branch_zeros_exhaustive`, `besselKImagConn_branch_zeros_exhaustive`,
    `besselFImag_branch_zeros_exhaustive`, `besselGImag_branch_zeros_exhaustive`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Complex Filter Set
open scoped Topology

namespace Papers.arxiv_2204_09306

/-! ### Real-analyticity, countability, and compact finiteness of zero sets -/

private lemma analyticOnNhd_re_I_mul {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f univ) :
    AnalyticOnNhd ℝ (fun ν : ℝ ↦ (f (Complex.I * (ν : ℂ))).re) univ := by
  have h_lin : AnalyticOnNhd ℝ (fun ν : ℝ ↦ Complex.I * (ν : ℂ)) univ :=
    analyticOnNhd_const.mul (Complex.ofRealCLM.analyticOnNhd univ)
  have h_comp : AnalyticOnNhd ℝ (fun ν : ℝ ↦ f (Complex.I * (ν : ℂ))) univ :=
    (hf.restrictScalars).comp h_lin (mapsTo_univ _ _)
  exact (Complex.reCLM.analyticOnNhd univ).comp h_comp (mapsTo_univ _ _)

private lemma analyticOnNhd_im_I_mul {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f univ) :
    AnalyticOnNhd ℝ (fun ν : ℝ ↦ (f (Complex.I * (ν : ℂ))).im) univ := by
  have h_lin : AnalyticOnNhd ℝ (fun ν : ℝ ↦ Complex.I * (ν : ℂ)) univ :=
    analyticOnNhd_const.mul (Complex.ofRealCLM.analyticOnNhd univ)
  have h_comp : AnalyticOnNhd ℝ (fun ν : ℝ ↦ f (Complex.I * (ν : ℂ))) univ :=
    (hf.restrictScalars).comp h_lin (mapsTo_univ _ _)
  exact (Complex.imCLM.analyticOnNhd univ).comp h_comp (mapsTo_univ _ _)

private lemma exists_ne_zero_of_deriv_ne_zero {g : ℝ → ℝ} {ν₀ : ℝ} (hd : deriv g ν₀ ≠ 0) :
    ∃ ν : ℝ, g ν ≠ 0 := by
  by_contra h
  push Not at h
  have hfun : g = fun _ ↦ (0 : ℝ) := funext h
  rw [hfun] at hd
  simp at hd

private lemma countable_and_finite_Icc_of_analyticOnNhd {g : ℝ → ℝ}
    (hg : AnalyticOnNhd ℝ g univ) (hne : ∃ ν : ℝ, g ν ≠ 0) :
    {ν : ℝ | g ν = 0}.Countable ∧ ∀ a b : ℝ, {ν ∈ Icc a b | g ν = 0}.Finite := by
  have hct : {ν : ℝ | g ν = 0}.Countable := by
    simpa using hg.countable_setOf_eq_zero isPreconnected_univ (by simpa using hne)
  refine ⟨hct, fun a b ↦ ?_⟩
  rcases hg.eqOn_zero_or_eventually_ne_zero_of_preconnected isPreconnected_univ with hzero | hcod
  · obtain ⟨ν, hν⟩ := hne
    exact absurd (hzero (mem_univ ν)) hν
  · have hcod_univ : {ν : ℝ | g ν ≠ 0} ∈ codiscrete ℝ := hcod
    have hcod_Icc : {ν : ℝ | g ν ≠ 0} ∈ codiscreteWithin (Icc a b) :=
      codiscreteWithin_le_codiscrete_inf_principal (Icc a b) (mem_inf_of_left hcod_univ)
    have hfin := isCompact_Icc.finite_sdiff_of_mem_codiscreteWithin hcod_Icc
    exact hfin.subset fun ν hν ↦ ⟨hν.1, by simp [hν.2]⟩

private lemma besselI_re_countable_and_finite_Icc {x : ℝ} (hx : 0 < x) :
    {ν : ℝ | (Complex.besselI (Complex.I * (ν : ℂ)) (x : ℂ)).re = 0}.Countable ∧
      ∀ a b : ℝ, {ν ∈ Icc a b | (Complex.besselI (Complex.I * (ν : ℂ)) (x : ℂ)).re = 0}.Finite := by
  obtain ⟨N₀, _, _, ν, hprop, _⟩ := besselLImag_branch_zeros hx
  obtain ⟨hx2, _, hf0, _, hf', _⟩ := hprop N₀ le_rfl
  have hν_pos : 0 < ν N₀ := lt_trans (half_pos hx) hx2
  have hd := (besselI_re_branch_zero_deriv_ne_zero hx hν_pos hf0 hf').2
  exact countable_and_finite_Icc_of_analyticOnNhd
    (analyticOnNhd_re_I_mul (analyticOnNhd_besselI_order hx))
    (exists_ne_zero_of_deriv_ne_zero hd)

private lemma besselI_im_countable_and_finite_Icc {x : ℝ} (hx : 0 < x) :
    {ν : ℝ | (Complex.besselI (Complex.I * (ν : ℂ)) (x : ℂ)).im = 0}.Countable ∧
      ∀ a b : ℝ, {ν ∈ Icc a b | (Complex.besselI (Complex.I * (ν : ℂ)) (x : ℂ)).im = 0}.Finite := by
  obtain ⟨N₀, _, _, ν, hprop, _⟩ := besselKImag_branch_zeros hx
  obtain ⟨hx2, _, hf0, _, hf', _⟩ := hprop N₀ le_rfl
  have hν_pos : 0 < ν N₀ := lt_trans (half_pos hx) hx2
  have hd := (besselI_im_branch_zero_deriv_ne_zero hx hν_pos hf0 hf').2
  exact countable_and_finite_Icc_of_analyticOnNhd
    (analyticOnNhd_im_I_mul (analyticOnNhd_besselI_order hx))
    (exists_ne_zero_of_deriv_ne_zero hd)

private lemma besselJ_re_countable_and_finite_Icc {x : ℝ} (hx : 0 < x) :
    {ν : ℝ | (Complex.besselJ (Complex.I * (ν : ℂ)) (x : ℂ)).re = 0}.Countable ∧
      ∀ a b : ℝ, {ν ∈ Icc a b | (Complex.besselJ (Complex.I * (ν : ℂ)) (x : ℂ)).re = 0}.Finite := by
  obtain ⟨N₀, _, _, ν, hprop, _⟩ := besselFImag_branch_zeros hx
  obtain ⟨_, _, hf0, _, hf', _⟩ := hprop N₀ le_rfl
  have hd := (besselJ_re_branch_zero_deriv_ne_zero hx hf0 hf').2
  exact countable_and_finite_Icc_of_analyticOnNhd
    (analyticOnNhd_re_I_mul (analyticOnNhd_besselJ_order hx))
    (exists_ne_zero_of_deriv_ne_zero hd)

private lemma besselJ_im_countable_and_finite_Icc {x : ℝ} (hx : 0 < x) :
    {ν : ℝ | (Complex.besselJ (Complex.I * (ν : ℂ)) (x : ℂ)).im = 0}.Countable ∧
      ∀ a b : ℝ, {ν ∈ Icc a b | (Complex.besselJ (Complex.I * (ν : ℂ)) (x : ℂ)).im = 0}.Finite := by
  obtain ⟨N₀, _, _, ν, hprop, _⟩ := besselGImag_branch_zeros hx
  obtain ⟨hx2, _, hf0, _, hf', _⟩ := hprop N₀ le_rfl
  have hν_pos : 0 < ν N₀ := lt_trans (half_pos hx) hx2
  have hd := (besselJ_im_branch_zero_deriv_ne_zero hx hν_pos hf0 hf').2
  exact countable_and_finite_Icc_of_analyticOnNhd
    (analyticOnNhd_im_I_mul (analyticOnNhd_besselJ_order hx))
    (exists_ne_zero_of_deriv_ne_zero hd)

/-- Countability of the nonzero real $\nu$-zero set of $L_{i\nu}(x)$ for fixed $x > 0$. -/
theorem besselLImag_countable_zeros {x : ℝ} (hx : 0 < x) :
    Set.Countable {ν : ℝ | ν ≠ 0 ∧ besselLImag ν x = 0} := by
  refine (besselI_re_countable_and_finite_Icc hx).1.mono fun ν hν ↦ ?_
  exact (besselLImag_eq_zero_iff hν.1 hx.le).mp hν.2

/-- Countability of the positive $\nu$-zero set of $L_{i\nu}(x)$ for fixed $x > 0$. -/
theorem besselLImag_countable_pos_zeros {x : ℝ} (hx : 0 < x) :
    Set.Countable {ν : ℝ | 0 < ν ∧ besselLImag ν x = 0} := by
  refine (besselLImag_countable_zeros hx).mono fun _ hν ↦ ?_
  exact ⟨hν.1.ne', hν.2⟩

/-- Finiteness of nonzero $\nu$-zeros of $L_{i\nu}(x)$ on any compact interval `[a, b]` for fixed
$x > 0$. -/
theorem besselLImag_finite_zeros_Icc {x : ℝ} (hx : 0 < x) (a b : ℝ) :
    Set.Finite {ν ∈ Icc a b | ν ≠ 0 ∧ besselLImag ν x = 0} := by
  refine ((besselI_re_countable_and_finite_Icc hx).2 a b).subset fun ν hν ↦ ?_
  exact ⟨hν.1, (besselLImag_eq_zero_iff hν.2.1 hx.le).mp hν.2.2⟩

/-- Countability of the real $\nu$-zero set of `Real.besselKImag · x` for fixed $x > 0$. -/
theorem besselKImag_countable_zeros {x : ℝ} (hx : 0 < x) :
    Set.Countable {ν : ℝ | Real.besselKImag ν x = 0} := by
  refine ((besselI_im_countable_and_finite_Icc hx).1.insert 0).mono fun ν hν ↦ ?_
  by_cases h0 : ν = 0
  · exact Or.inl h0
  · exact Or.inr ((besselKImag_eq_zero_iff h0 hx).mp hν)

/-- Countability of the positive $\nu$-zero set of `Real.besselKImag · x` for fixed $x > 0$. -/
theorem besselKImag_countable_pos_zeros {x : ℝ} (hx : 0 < x) :
    Set.Countable {ν : ℝ | 0 < ν ∧ Real.besselKImag ν x = 0} :=
  (besselKImag_countable_zeros hx).mono fun _ hν ↦ hν.2

/-- Countability of the nonzero real $\nu$-zero set of `besselKImagConn · x` for fixed $x > 0$. -/
theorem besselKImagConn_countable_zeros {x : ℝ} (hx : 0 < x) :
    Set.Countable {ν : ℝ | ν ≠ 0 ∧ besselKImagConn ν x = 0} := by
  refine (besselI_im_countable_and_finite_Icc hx).1.mono fun ν hν ↦ ?_
  exact (besselKImagConn_eq_zero_iff hν.1 hx.le).mp hν.2

/-- Finiteness of $\nu$-zeros of `Real.besselKImag · x` on any compact interval `[a, b]` for fixed
$x > 0$. -/
theorem besselKImag_finite_zeros_Icc {x : ℝ} (hx : 0 < x) (a b : ℝ) :
    Set.Finite {ν ∈ Icc a b | Real.besselKImag ν x = 0} := by
  refine (((besselI_im_countable_and_finite_Icc hx).2 a b).insert 0).subset fun ν hν ↦ ?_
  by_cases h0 : ν = 0
  · exact Or.inl h0
  · exact Or.inr ⟨hν.1, (besselKImag_eq_zero_iff h0 hx).mp hν.2⟩

/-- Countability of the real $\nu$-zero set of $F_{i\nu}(x)$ for fixed $x > 0$. -/
theorem besselFImag_countable_zeros {x : ℝ} (hx : 0 < x) :
    Set.Countable {ν : ℝ | besselFImag ν x = 0} := by
  refine (besselJ_re_countable_and_finite_Icc hx).1.mono fun ν hν ↦ ?_
  exact (besselFImag_eq_zero_iff hx.le).mp hν

/-- Countability of the positive $\nu$-zero set of $F_{i\nu}(x)$ for fixed $x > 0$. -/
theorem besselFImag_countable_pos_zeros {x : ℝ} (hx : 0 < x) :
    Set.Countable {ν : ℝ | 0 < ν ∧ besselFImag ν x = 0} :=
  (besselFImag_countable_zeros hx).mono fun _ hν ↦ hν.2

/-- Finiteness of $\nu$-zeros of $F_{i\nu}(x)$ on any compact interval `[a, b]` for fixed
$x > 0$. -/
theorem besselFImag_finite_zeros_Icc {x : ℝ} (hx : 0 < x) (a b : ℝ) :
    Set.Finite {ν ∈ Icc a b | besselFImag ν x = 0} := by
  refine ((besselJ_re_countable_and_finite_Icc hx).2 a b).subset fun ν hν ↦ ?_
  exact ⟨hν.1, (besselFImag_eq_zero_iff hx.le).mp hν.2⟩

/-- Countability of the nonzero real $\nu$-zero set of $G_{i\nu}(x)$ for fixed $x > 0$. -/
theorem besselGImag_countable_zeros {x : ℝ} (hx : 0 < x) :
    Set.Countable {ν : ℝ | ν ≠ 0 ∧ besselGImag ν x = 0} := by
  refine (besselJ_im_countable_and_finite_Icc hx).1.mono fun ν hν ↦ ?_
  exact (besselGImag_eq_zero_iff hν.1 hx.le).mp hν.2

/-- Countability of the positive $\nu$-zero set of $G_{i\nu}(x)$ for fixed $x > 0$. -/
theorem besselGImag_countable_pos_zeros {x : ℝ} (hx : 0 < x) :
    Set.Countable {ν : ℝ | 0 < ν ∧ besselGImag ν x = 0} := by
  refine (besselGImag_countable_zeros hx).mono fun _ hν ↦ ?_
  exact ⟨hν.1.ne', hν.2⟩

/-- Finiteness of nonzero $\nu$-zeros of $G_{i\nu}(x)$ on any compact interval `[a, b]` for fixed
$x > 0$. -/
theorem besselGImag_finite_zeros_Icc {x : ℝ} (hx : 0 < x) (a b : ℝ) :
    Set.Finite {ν ∈ Icc a b | ν ≠ 0 ∧ besselGImag ν x = 0} := by
  refine ((besselJ_im_countable_and_finite_Icc hx).2 a b).subset fun ν hν ↦ ?_
  exact ⟨hν.1, (besselGImag_eq_zero_iff hν.2.1 hx.le).mp hν.2.2⟩

/-! ### Large-$\nu$ branch exhaustiveness and finite complement enumeration -/

private lemma exists_nat_branch_of_abs_cos_le {θ : ℝ} {N₀ : ℕ}
    (hθ : ((N₀ : ℝ) + 1) * Real.pi ≤ θ) (hcos : |Real.cos θ| ≤ 1 / 4) :
    ∃ n : ℕ, N₀ ≤ n ∧ |θ - ((n : ℝ) + 1 / 2) * Real.pi| < Real.pi / 2 := by
  let t : ℝ := θ / Real.pi - 1 / 2
  let k : ℤ := round t
  have hround : |t - (k : ℝ)| ≤ 1 / 2 := abs_sub_round t
  have hk_ge_real : (N₀ : ℝ) ≤ (k : ℝ) := by
    have ht_ge : (N₀ : ℝ) + 1 / 2 ≤ t := by
      have hdiv : (N₀ : ℝ) + 1 ≤ θ / Real.pi := (le_div_iff₀ Real.pi_pos).mpr hθ
      dsimp only [t]
      linarith
    linarith [(abs_le.mp hround).2]
  have hk_ge : (N₀ : ℤ) ≤ k := by exact_mod_cast hk_ge_real
  have hk_nn : 0 ≤ k := le_trans (Int.natCast_nonneg N₀) hk_ge
  let n : ℕ := k.toNat
  have hn_cast : (n : ℤ) = k := Int.toNat_of_nonneg hk_nn
  have hN₀n : N₀ ≤ n := by exact_mod_cast (hn_cast ▸ hk_ge)
  have hn_real : (n : ℝ) = (k : ℝ) := by exact_mod_cast hn_cast
  let δ : ℝ := ((n : ℝ) + 1 / 2) * Real.pi - θ
  have hδ_pi2 : |δ| ≤ Real.pi / 2 := by
    have heq : δ = -(Real.pi * (t - (k : ℝ))) := by
      dsimp only [δ, t]
      rw [hn_real]
      field_simp [Real.pi_pos.ne']
      ring
    rw [heq, abs_neg, abs_mul, abs_of_pos Real.pi_pos]
    calc Real.pi * |t - (k : ℝ)| ≤ Real.pi * (1 / 2) := by gcongr
      _ = Real.pi / 2 := by ring
  have hcos_eq : Real.cos θ = (-1 : ℝ) ^ n * Real.sin δ := by
    have hph : θ = (n : ℝ) * Real.pi - (δ - Real.pi / 2) := by
      dsimp only [δ]
      ring
    rw [hph, Real.cos_nat_mul_pi_sub,
      show δ - Real.pi / 2 = -(Real.pi / 2 - δ) by ring,
      Real.cos_neg, Real.cos_pi_div_two_sub]
  have hsin_le : |Real.sin δ| ≤ 1 / 4 := by
    have hpow : |(-1 : ℝ) ^ n| = 1 := by simp [abs_pow]
    rwa [hcos_eq, abs_mul, hpow, one_mul] at hcos
  have hδ_lt : |δ| < Real.pi / 2 := by
    have hmul := (Real.mul_abs_le_abs_sin hδ_pi2).trans hsin_le
    have h1 : |δ| ≤ Real.pi / 8 := by
      have hpos : 0 < Real.pi / 2 := half_pos Real.pi_pos
      calc |δ| = (Real.pi / 2) * (2 / Real.pi * |δ|) := by field_simp [Real.pi_pos.ne']
        _ ≤ (Real.pi / 2) * (1 / 4) := by gcongr
        _ = Real.pi / 8 := by ring
    linarith [Real.pi_pos]
  exact ⟨n, hN₀n, by rwa [abs_sub_comm]⟩

private lemma exists_nat_branch_of_abs_sin_le {θ : ℝ} {N₀ : ℕ}
    (hθ : ((N₀ : ℝ) + 1) * Real.pi ≤ θ) (hsin : |Real.sin θ| ≤ 1 / 4) :
    ∃ n : ℕ, N₀ ≤ n ∧ |θ - (n : ℝ) * Real.pi| < Real.pi / 2 := by
  let t : ℝ := θ / Real.pi
  let k : ℤ := round t
  have hround : |t - (k : ℝ)| ≤ 1 / 2 := abs_sub_round t
  have hk_ge_real : (N₀ : ℝ) + 1 / 2 ≤ (k : ℝ) := by
    have ht_ge : (N₀ : ℝ) + 1 ≤ t := (le_div_iff₀ Real.pi_pos).mpr hθ
    linarith [(abs_le.mp hround).2]
  have hk_gt_real : ((N₀ : ℤ) : ℝ) < (k : ℝ) := by exact_mod_cast (by linarith : (N₀ : ℝ) < k)
  have hk_ge : (N₀ : ℤ) ≤ k := Int.le_of_lt (by exact_mod_cast hk_gt_real)
  have hk_nn : 0 ≤ k := le_trans (Int.natCast_nonneg N₀) hk_ge
  let n : ℕ := k.toNat
  have hn_cast : (n : ℤ) = k := Int.toNat_of_nonneg hk_nn
  have hN₀n : N₀ ≤ n := by exact_mod_cast (hn_cast ▸ hk_ge)
  have hn_real : (n : ℝ) = (k : ℝ) := by exact_mod_cast hn_cast
  let δ : ℝ := (n : ℝ) * Real.pi - θ
  have hδ_pi2 : |δ| ≤ Real.pi / 2 := by
    have heq : δ = -(Real.pi * (t - (k : ℝ))) := by
      dsimp only [δ, t]
      rw [hn_real]
      field_simp [Real.pi_pos.ne']
      ring
    rw [heq, abs_neg, abs_mul, abs_of_pos Real.pi_pos]
    calc Real.pi * |t - (k : ℝ)| ≤ Real.pi * (1 / 2) := by gcongr
      _ = Real.pi / 2 := by ring
  have hsin_eq : Real.sin θ = -((-1 : ℝ) ^ n * Real.sin δ) := by
    have hph : θ = (n : ℝ) * Real.pi - δ := by
      dsimp only [δ]
      ring
    rw [hph, Real.sin_nat_mul_pi_sub]
  have hsin_δ_le : |Real.sin δ| ≤ 1 / 4 := by
    have hpow : |(-1 : ℝ) ^ n| = 1 := by simp [abs_pow]
    rwa [hsin_eq, abs_neg, abs_mul, hpow, one_mul] at hsin
  have hδ_lt : |δ| < Real.pi / 2 := by
    have hmul := (Real.mul_abs_le_abs_sin hδ_pi2).trans hsin_δ_le
    have h1 : |δ| ≤ Real.pi / 8 := by
      have hpos : 0 < Real.pi / 2 := half_pos Real.pi_pos
      calc |δ| = (Real.pi / 2) * (2 / Real.pi * |δ|) := by field_simp [Real.pi_pos.ne']
        _ ≤ (Real.pi / 2) * (1 / 4) := by gcongr
        _ = Real.pi / 8 := by ring
    linarith [Real.pi_pos]
  exact ⟨n, hN₀n, by rwa [abs_sub_comm]⟩

private lemma exists_exhaustive_cos_threshold {x : ℝ} (hx : 0 < x) (a : ℕ → ℝ)
    {g f : ℝ → ℝ} {R₀ C₀ : ℝ} (hR₀ : max 2 (x / 2 + 1) ≤ R₀) (hC₀ : 0 ≤ C₀)
    (hnorm : ∀ ν : ℝ, 0 < ν → (g ν = 0 ↔ f ν = 0))
    (hg : ∀ ν : ℝ, R₀ ≤ ν →
      |g ν - (Real.cos (phaseFn ν x) * evenSeriesPoly a ν -
        Real.sin (phaseFn ν x) * oddSeriesPoly a ν)| ≤ C₀ / ν ^ 7)
    {N₀ : ℕ} {ν : ℕ → ℝ}
    (huniq : ∀ n : ℕ, N₀ ≤ n → ∀ ν' : ℝ, x / 2 < ν' →
      |phaseFn ν' x - ((n : ℝ) + 1 / 2) * Real.pi| < Real.pi / 2 → f ν' = 0 → ν' = ν n) :
    ∃ R_exh > (0 : ℝ), ∀ ν' : ℝ, R_exh ≤ ν' → f ν' = 0 → ∃ n : ℕ, N₀ ≤ n ∧ ν' = ν n := by
  let K_E := |a 2| + |a 4| + |a 6|
  let K_O := |a 1| + |a 3| + |a 5|
  let R₁ := max R₀ (max (2 * K_E + 1) (max (16 * K_O + 1) (16 * C₀ + 1)))
  obtain ⟨R_ph, hR_ph⟩ :=
    ((tendsto_phaseFn_atTop hx).eventually_ge_atTop
      (((N₀ : ℝ) + 1) * Real.pi)).exists_forall_of_atTop
  let R_exh := max R₁ (max R_ph (x / 2 + 1))
  have hR₁_ge : R₀ ≤ R₁ := le_max_left _ _
  have hR₀_2 : 2 ≤ R₀ := (le_max_left _ _).trans hR₀
  have hR_exh_pos : 0 < R_exh := by
    have : (2 : ℝ) ≤ R_exh := (hR₀_2.trans hR₁_ge).trans (le_max_left _ _)
    linarith
  refine ⟨R_exh, hR_exh_pos, fun ν' hν' hf0 ↦ ?_⟩
  have hν'_R₁ : R₁ ≤ ν' := (le_max_left _ _).trans hν'
  have hν'_R₀ : R₀ ≤ ν' := hR₁_ge.trans hν'_R₁
  have hν'_ph : R_ph ≤ ν' := (le_max_left _ _).trans ((le_max_right _ _).trans hν')
  have hν'_x2 : x / 2 < ν' := by
    have : x / 2 + 1 ≤ ν' := (le_max_right _ _).trans ((le_max_right _ _).trans hν')
    linarith
  have hν'_pos : 0 < ν' := lt_trans (half_pos hx) hν'_x2
  have hν'1 : 1 ≤ ν' := by linarith [hR₀_2.trans hν'_R₀]
  have h2KE : 2 * K_E + 1 ≤ ν' := (le_max_left _ _).trans ((le_max_right _ _).trans hν'_R₁)
  have h16KO : 16 * K_O + 1 ≤ ν' :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hν'_R₁))
  have h16C0 : 16 * C₀ + 1 ≤ ν' :=
    (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hν'_R₁))
  have hE_ge : (1 / 2 : ℝ) ≤ evenSeriesPoly a ν' := by
    dsimp only [K_E] at h2KE
    have hsq : 2 * (|a 2| + |a 4| + |a 6|) ≤ ν' ^ 2 := by nlinarith
    have h1 : |evenSeriesPoly a ν' - 1| ≤ 1 / 2 := (abs_evenSeriesPoly_sub_one_le a hν'1).trans
      (by rw [div_le_div_iff₀ (sq_pos_of_pos hν'_pos) zero_lt_two]; linarith)
    linarith [(abs_le.mp h1).1]
  have hO_le : |oddSeriesPoly a ν'| ≤ 1 / 16 := by
    dsimp only [K_O] at h16KO
    exact (abs_oddSeriesPoly_le a hν'1).trans
      (by rw [div_le_div_iff₀ hν'_pos (by norm_num)]; linarith)
  have hC_le : C₀ / ν' ^ 7 ≤ 1 / 16 :=
    (div_le_div_of_nonneg_left hC₀ hν'_pos (le_self_pow₀ hν'1 (by norm_num))).trans
      (by rw [div_le_div_iff₀ hν'_pos (by norm_num)]; linarith)
  have hg0 : g ν' = 0 := (hnorm ν' hν'_pos).mpr hf0
  have hres := hg ν' hν'_R₀
  rw [hg0, zero_sub, abs_neg] at hres
  have hcos_E : |Real.cos (phaseFn ν' x) * evenSeriesPoly a ν'| ≤
      C₀ / ν' ^ 7 + |Real.sin (phaseFn ν' x)| * |oddSeriesPoly a ν'| := by
    have htri := abs_add_le
      (Real.cos (phaseFn ν' x) * evenSeriesPoly a ν' -
        Real.sin (phaseFn ν' x) * oddSeriesPoly a ν')
      (Real.sin (phaseFn ν' x) * oddSeriesPoly a ν')
    rw [sub_add_cancel] at htri
    exact htri.trans (add_le_add hres (by rw [abs_mul]))
  have hcos_le : |Real.cos (phaseFn ν' x)| ≤ 1 / 4 := by
    have hhalf : |Real.cos (phaseFn ν' x)| * (1 / 2 : ℝ) ≤
        |Real.cos (phaseFn ν' x) * evenSeriesPoly a ν'| := by
      rw [abs_mul]
      gcongr
      exact hE_ge.trans (le_abs_self _)
    have hsin1 : |Real.sin (phaseFn ν' x)| * |oddSeriesPoly a ν'| ≤ 1 / 16 :=
      (mul_le_mul (Real.abs_sin_le_one _) hO_le (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    linarith
  obtain ⟨n, hn, hph⟩ := exists_nat_branch_of_abs_cos_le (hR_ph ν' hν'_ph) hcos_le
  exact ⟨n, hn, huniq n hn ν' hν'_x2 hph hf0⟩

private lemma exists_exhaustive_sin_threshold {x : ℝ} (hx : 0 < x) (a : ℕ → ℝ)
    {g f : ℝ → ℝ} {R₀ C₀ : ℝ} (hR₀ : max 2 (x / 2 + 1) ≤ R₀) (hC₀ : 0 ≤ C₀)
    (hnorm : ∀ ν : ℝ, 0 < ν → (g ν = 0 ↔ f ν = 0))
    (hg : ∀ ν : ℝ, R₀ ≤ ν →
      |g ν - (Real.sin (phaseFn ν x) * evenSeriesPoly a ν +
        Real.cos (phaseFn ν x) * oddSeriesPoly a ν)| ≤ C₀ / ν ^ 7)
    {N₀ : ℕ} {ν : ℕ → ℝ}
    (huniq : ∀ n : ℕ, N₀ ≤ n → ∀ ν' : ℝ, x / 2 < ν' →
      |phaseFn ν' x - (n : ℝ) * Real.pi| < Real.pi / 2 → f ν' = 0 → ν' = ν n) :
    ∃ R_exh > (0 : ℝ), ∀ ν' : ℝ, R_exh ≤ ν' → f ν' = 0 → ∃ n : ℕ, N₀ ≤ n ∧ ν' = ν n := by
  let K_E := |a 2| + |a 4| + |a 6|
  let K_O := |a 1| + |a 3| + |a 5|
  let R₁ := max R₀ (max (2 * K_E + 1) (max (16 * K_O + 1) (16 * C₀ + 1)))
  obtain ⟨R_ph, hR_ph⟩ :=
    ((tendsto_phaseFn_atTop hx).eventually_ge_atTop
      (((N₀ : ℝ) + 1) * Real.pi)).exists_forall_of_atTop
  let R_exh := max R₁ (max R_ph (x / 2 + 1))
  have hR₁_ge : R₀ ≤ R₁ := le_max_left _ _
  have hR₀_2 : 2 ≤ R₀ := (le_max_left _ _).trans hR₀
  have hR_exh_pos : 0 < R_exh := by
    have : (2 : ℝ) ≤ R_exh := (hR₀_2.trans hR₁_ge).trans (le_max_left _ _)
    linarith
  refine ⟨R_exh, hR_exh_pos, fun ν' hν' hf0 ↦ ?_⟩
  have hν'_R₁ : R₁ ≤ ν' := (le_max_left _ _).trans hν'
  have hν'_R₀ : R₀ ≤ ν' := hR₁_ge.trans hν'_R₁
  have hν'_ph : R_ph ≤ ν' := (le_max_left _ _).trans ((le_max_right _ _).trans hν')
  have hν'_x2 : x / 2 < ν' := by
    have : x / 2 + 1 ≤ ν' := (le_max_right _ _).trans ((le_max_right _ _).trans hν')
    linarith
  have hν'_pos : 0 < ν' := lt_trans (half_pos hx) hν'_x2
  have hν'1 : 1 ≤ ν' := by linarith [hR₀_2.trans hν'_R₀]
  have h2KE : 2 * K_E + 1 ≤ ν' := (le_max_left _ _).trans ((le_max_right _ _).trans hν'_R₁)
  have h16KO : 16 * K_O + 1 ≤ ν' :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hν'_R₁))
  have h16C0 : 16 * C₀ + 1 ≤ ν' :=
    (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hν'_R₁))
  have hE_ge : (1 / 2 : ℝ) ≤ evenSeriesPoly a ν' := by
    dsimp only [K_E] at h2KE
    have hsq : 2 * (|a 2| + |a 4| + |a 6|) ≤ ν' ^ 2 := by nlinarith
    have h1 : |evenSeriesPoly a ν' - 1| ≤ 1 / 2 := (abs_evenSeriesPoly_sub_one_le a hν'1).trans
      (by rw [div_le_div_iff₀ (sq_pos_of_pos hν'_pos) zero_lt_two]; linarith)
    linarith [(abs_le.mp h1).1]
  have hO_le : |oddSeriesPoly a ν'| ≤ 1 / 16 := by
    dsimp only [K_O] at h16KO
    exact (abs_oddSeriesPoly_le a hν'1).trans
      (by rw [div_le_div_iff₀ hν'_pos (by norm_num)]; linarith)
  have hC_le : C₀ / ν' ^ 7 ≤ 1 / 16 :=
    (div_le_div_of_nonneg_left hC₀ hν'_pos (le_self_pow₀ hν'1 (by norm_num))).trans
      (by rw [div_le_div_iff₀ hν'_pos (by norm_num)]; linarith)
  have hg0 : g ν' = 0 := (hnorm ν' hν'_pos).mpr hf0
  have hres := hg ν' hν'_R₀
  rw [hg0, zero_sub, abs_neg] at hres
  have hsin_E : |Real.sin (phaseFn ν' x) * evenSeriesPoly a ν'| ≤
      C₀ / ν' ^ 7 + |Real.cos (phaseFn ν' x)| * |oddSeriesPoly a ν'| := by
    have htri := abs_add_le
      (Real.sin (phaseFn ν' x) * evenSeriesPoly a ν' +
        Real.cos (phaseFn ν' x) * oddSeriesPoly a ν')
      (-(Real.cos (phaseFn ν' x) * oddSeriesPoly a ν'))
    rw [add_neg_cancel_right, abs_neg] at htri
    exact htri.trans (add_le_add hres (by rw [abs_mul]))
  have hsin_le : |Real.sin (phaseFn ν' x)| ≤ 1 / 4 := by
    have hhalf : |Real.sin (phaseFn ν' x)| * (1 / 2 : ℝ) ≤
        |Real.sin (phaseFn ν' x) * evenSeriesPoly a ν'| := by
      rw [abs_mul]
      gcongr
      exact hE_ge.trans (le_abs_self _)
    have hcos1 : |Real.cos (phaseFn ν' x)| * |oddSeriesPoly a ν'| ≤ 1 / 16 :=
      (mul_le_mul (Real.abs_cos_le_one _) hO_le (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    linarith
  obtain ⟨n, hn, hph⟩ := exists_nat_branch_of_abs_sin_le (hR_ph ν' hν'_ph) hsin_le
  exact ⟨n, hn, huniq n hn ν' hν'_x2 hph hf0⟩

private lemma finite_sdiff_range_of_exhaustive {f : ℝ → ℝ} {N₀ : ℕ} {R_exh : ℝ}
    {ν : ℕ → ℝ} (hfin : {t ∈ Icc 0 R_exh | 0 < t ∧ f t = 0}.Finite)
    (hexh : ∀ t : ℝ, R_exh ≤ t → f t = 0 → ∃ n : ℕ, N₀ ≤ n ∧ t = ν n) :
    ({t : ℝ | 0 < t ∧ f t = 0} \ Set.range (fun k : ℕ ↦ ν (N₀ + k))).Finite := by
  refine hfin.subset fun t ht ↦ ?_
  rcases ht with ⟨⟨ht_pos, hft⟩, hnot_range⟩
  refine ⟨⟨ht_pos.le, ?_⟩, ht_pos, hft⟩
  by_contra hlt
  push Not at hlt
  obtain ⟨n, hn, rfl⟩ := hexh t hlt.le hft
  exact hnot_range ⟨n - N₀, by dsimp only; rw [Nat.add_sub_cancel' hn]⟩

/-- Exhaustive branch-zero theorem  for $L_{i\nu}(x)$ at fixed $x > 0$: in addition
to the branch sequence properties of `besselLImag_branch_zeros`, every sufficiently large zero
`ν' ≥ R_exh` equals `ν n` for some `n ≥ N₀`, and only finitely many positive zeros lie outside
`Set.range (fun k ↦ ν (N₀ + k))`. -/
theorem besselLImag_branch_zeros_exhaustive {x : ℝ} (hx : 0 < x) :
    ∃ N₀ : ℕ, ∃ C ≥ (0 : ℝ), ∃ R_exh > (0 : ℝ), ∃ ν : ℕ → ℝ,
      (∀ n : ℕ, N₀ ≤ n →
        x / 2 < ν n ∧
        |phaseFn (ν n) x - ((n : ℝ) + 1 / 2) * Real.pi| < Real.pi / 2 ∧
        besselLImag (ν n) x = 0 ∧
        besselLImag (-(ν n)) x = 0 ∧
        deriv (fun t ↦ besselLImag t x) (ν n) ≠ 0 ∧
        deriv (fun t ↦ besselLImag t x) (-(ν n)) ≠ 0 ∧
        (∀ ν' : ℝ, x / 2 < ν' →
          |phaseFn ν' x - ((n : ℝ) + 1 / 2) * Real.pi| < Real.pi / 2 →
          besselLImag ν' x = 0 → ν' = ν n) ∧
        |ν n - zeroAsympApprox3 (tanInvCoeffA0 (besselAsympCoeff · (x ^ 2 / 4)))
            (tanInvCoeffA1 (besselAsympCoeff · (x ^ 2 / 4)))
            (tanInvCoeffA2 (besselAsympCoeff · (x ^ 2 / 4))) x (mPlus n)| ≤
          C / (asympBaseXi x (mPlus n) ^ 7 *
            (1 + Real.log (phaseParam x * asympBaseXi x (mPlus n)))) ∧
        |ν n - zeroAsympApprox3 (tanInvCoeffA0 (besselAsympCoeff · (x ^ 2 / 4)))
            (tanInvCoeffA1 (besselAsympCoeff · (x ^ 2 / 4)))
            (tanInvCoeffA2 (besselAsympCoeff · (x ^ 2 / 4))) x (mPlus n)| ≤
          C * (Real.log (phaseParam x * mPlus n)) ^ 6 / mPlus n ^ 7) ∧
      StrictMono (fun k : ℕ ↦ ν (N₀ + k)) ∧
      (∀ ν' : ℝ, R_exh ≤ ν' → besselLImag ν' x = 0 → ∃ n : ℕ, N₀ ≤ n ∧ ν' = ν n) ∧
      ({ν' : ℝ | 0 < ν' ∧ besselLImag ν' x = 0} \
        Set.range (fun k : ℕ ↦ ν (N₀ + k))).Finite ∧
      Tendsto
        (fun n : ℕ ↦
          mPlus n ^ 5 *
            (ν n - zeroAsympApprox3 (tanInvCoeffA0 (besselAsympCoeff · (x ^ 2 / 4)))
              (tanInvCoeffA1 (besselAsympCoeff · (x ^ 2 / 4)))
              (tanInvCoeffA2 (besselAsympCoeff · (x ^ 2 / 4))) x (mPlus n)))
        atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ ↦ ν n / (mPlus n / Real.log (phaseParam x * mPlus n))) atTop (𝓝 1) ∧
      Tendsto (fun n : ℕ ↦ ν n / ((n : ℝ) * Real.pi / Real.log (n : ℝ))) atTop (𝓝 1) := by
  obtain ⟨N₀, C, hC, ν, hprop, hmono, hpow5, hxi, hpi⟩ := besselLImag_branch_zeros hx
  obtain ⟨R₀, hR₀, C₀, hC₀, hbd⟩ := exists_besselLNorm_asymp_bounds hx
  obtain ⟨R_exh, hR_exh_pos, hexh⟩ := exists_exhaustive_cos_threshold hx
    (besselAsympCoeff · (x ^ 2 / 4)) (g := besselLNorm x) (f := fun t ↦ besselLImag t x)
    hR₀ hC₀ (fun _ hν ↦ besselLNorm_eq_zero_iff hν) (fun t ht ↦ (hbd t ht).2.1)
    (fun n hn ↦ (hprop n hn).2.2.2.2.2.2.1)
  have hfin_Icc : {t ∈ Icc 0 R_exh | 0 < t ∧ besselLImag t x = 0}.Finite :=
    (besselLImag_finite_zeros_Icc hx 0 R_exh).subset fun t ⟨ht_Icc, ht_pos, hft⟩ ↦
      ⟨ht_Icc, ht_pos.ne', hft⟩
  exact ⟨N₀, C, hC, R_exh, hR_exh_pos, ν, hprop, hmono, hexh,
    finite_sdiff_range_of_exhaustive hfin_Icc hexh, hpow5, hxi, hpi⟩

/-- Exhaustive branch-zero theorem  for `Real.besselKImag · x` at fixed $x > 0$:
every sufficiently large zero `ν' ≥ R_exh` equals `ν n` for some `n ≥ N₀`, and only finitely
many positive zeros lie outside `Set.range (fun k ↦ ν (N₀ + k))`. -/
theorem besselKImag_branch_zeros_exhaustive {x : ℝ} (hx : 0 < x) :
    ∃ N₀ : ℕ, ∃ C ≥ (0 : ℝ), ∃ R_exh > (0 : ℝ), ∃ ν : ℕ → ℝ,
      (∀ n : ℕ, N₀ ≤ n →
        x / 2 < ν n ∧
        |phaseFn (ν n) x - (n : ℝ) * Real.pi| < Real.pi / 2 ∧
        Real.besselKImag (ν n) x = 0 ∧
        Real.besselKImag (-(ν n)) x = 0 ∧
        deriv (fun t ↦ Real.besselKImag t x) (ν n) ≠ 0 ∧
        deriv (fun t ↦ Real.besselKImag t x) (-(ν n)) ≠ 0 ∧
        (∀ ν' : ℝ, x / 2 < ν' → |phaseFn ν' x - (n : ℝ) * Real.pi| < Real.pi / 2 →
          Real.besselKImag ν' x = 0 → ν' = ν n) ∧
        |ν n - zeroAsympApprox3 (tanInvCoeffA0 (besselAsympCoeff · (x ^ 2 / 4)))
            (tanInvCoeffA1 (besselAsympCoeff · (x ^ 2 / 4)))
            (tanInvCoeffA2 (besselAsympCoeff · (x ^ 2 / 4))) x (mMinus n)| ≤
          C / (asympBaseXi x (mMinus n) ^ 7 *
            (1 + Real.log (phaseParam x * asympBaseXi x (mMinus n)))) ∧
        |ν n - zeroAsympApprox3 (tanInvCoeffA0 (besselAsympCoeff · (x ^ 2 / 4)))
            (tanInvCoeffA1 (besselAsympCoeff · (x ^ 2 / 4)))
            (tanInvCoeffA2 (besselAsympCoeff · (x ^ 2 / 4))) x (mMinus n)| ≤
          C * (Real.log (phaseParam x * mMinus n)) ^ 6 / mMinus n ^ 7) ∧
      StrictMono (fun k : ℕ ↦ ν (N₀ + k)) ∧
      (∀ ν' : ℝ, R_exh ≤ ν' → Real.besselKImag ν' x = 0 → ∃ n : ℕ, N₀ ≤ n ∧ ν' = ν n) ∧
      ({ν' : ℝ | 0 < ν' ∧ Real.besselKImag ν' x = 0} \
        Set.range (fun k : ℕ ↦ ν (N₀ + k))).Finite ∧
      Tendsto
        (fun n : ℕ ↦
          mMinus n ^ 5 *
            (ν n - zeroAsympApprox3 (tanInvCoeffA0 (besselAsympCoeff · (x ^ 2 / 4)))
              (tanInvCoeffA1 (besselAsympCoeff · (x ^ 2 / 4)))
              (tanInvCoeffA2 (besselAsympCoeff · (x ^ 2 / 4))) x (mMinus n)))
        atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ ↦ ν n / (mMinus n / Real.log (phaseParam x * mMinus n))) atTop (𝓝 1) ∧
      Tendsto (fun n : ℕ ↦ ν n / ((n : ℝ) * Real.pi / Real.log (n : ℝ))) atTop (𝓝 1) := by
  obtain ⟨N₀, C, hC, ν, hprop, hmono, hpow5, hxi, hpi⟩ := besselKImag_branch_zeros hx
  obtain ⟨R₀, hR₀, C₀, hC₀, hbd⟩ := exists_besselKNorm_asymp_bounds hx
  obtain ⟨R_exh, hR_exh_pos, hexh⟩ := exists_exhaustive_sin_threshold hx
    (besselAsympCoeff · (x ^ 2 / 4)) (g := besselKNorm x) (f := fun t ↦ Real.besselKImag t x)
    hR₀ hC₀ (fun _ hν ↦ besselKNorm_eq_zero_iff hν hx) (fun t ht ↦ (hbd t ht).2.1)
    (fun n hn ↦ (hprop n hn).2.2.2.2.2.2.1)
  have hfin_Icc : {t ∈ Icc 0 R_exh | 0 < t ∧ Real.besselKImag t x = 0}.Finite :=
    (besselKImag_finite_zeros_Icc hx 0 R_exh).subset fun t ⟨ht_Icc, _, hft⟩ ↦ ⟨ht_Icc, hft⟩
  exact ⟨N₀, C, hC, R_exh, hR_exh_pos, ν, hprop, hmono, hexh,
    finite_sdiff_range_of_exhaustive hfin_Icc hexh, hpow5, hxi, hpi⟩

/-- Connection-formula formulation of `besselKImag_branch_zeros_exhaustive` for
`besselKImagConn · x` at fixed $x > 0$. -/
theorem besselKImagConn_branch_zeros_exhaustive {x : ℝ} (hx : 0 < x) :
    ∃ N₀ : ℕ, ∃ C ≥ (0 : ℝ), ∃ R_exh > (0 : ℝ), ∃ ν : ℕ → ℝ,
      (∀ n : ℕ, N₀ ≤ n →
        x / 2 < ν n ∧
        |phaseFn (ν n) x - (n : ℝ) * Real.pi| < Real.pi / 2 ∧
        besselKImagConn (ν n) x = 0 ∧
        besselKImagConn (-(ν n)) x = 0 ∧
        deriv (fun t ↦ besselKImagConn t x) (ν n) ≠ 0 ∧
        deriv (fun t ↦ besselKImagConn t x) (-(ν n)) ≠ 0 ∧
        (∀ ν' : ℝ, x / 2 < ν' → |phaseFn ν' x - (n : ℝ) * Real.pi| < Real.pi / 2 →
          besselKImagConn ν' x = 0 → ν' = ν n) ∧
        |ν n - zeroAsympApprox3 (tanInvCoeffA0 (besselAsympCoeff · (x ^ 2 / 4)))
            (tanInvCoeffA1 (besselAsympCoeff · (x ^ 2 / 4)))
            (tanInvCoeffA2 (besselAsympCoeff · (x ^ 2 / 4))) x (mMinus n)| ≤
          C / (asympBaseXi x (mMinus n) ^ 7 *
            (1 + Real.log (phaseParam x * asympBaseXi x (mMinus n)))) ∧
        |ν n - zeroAsympApprox3 (tanInvCoeffA0 (besselAsympCoeff · (x ^ 2 / 4)))
            (tanInvCoeffA1 (besselAsympCoeff · (x ^ 2 / 4)))
            (tanInvCoeffA2 (besselAsympCoeff · (x ^ 2 / 4))) x (mMinus n)| ≤
          C * (Real.log (phaseParam x * mMinus n)) ^ 6 / mMinus n ^ 7) ∧
      StrictMono (fun k : ℕ ↦ ν (N₀ + k)) ∧
      (∀ ν' : ℝ, R_exh ≤ ν' → besselKImagConn ν' x = 0 → ∃ n : ℕ, N₀ ≤ n ∧ ν' = ν n) ∧
      ({ν' : ℝ | 0 < ν' ∧ besselKImagConn ν' x = 0} \
        Set.range (fun k : ℕ ↦ ν (N₀ + k))).Finite ∧
      Tendsto
        (fun n : ℕ ↦
          mMinus n ^ 5 *
            (ν n - zeroAsympApprox3 (tanInvCoeffA0 (besselAsympCoeff · (x ^ 2 / 4)))
              (tanInvCoeffA1 (besselAsympCoeff · (x ^ 2 / 4)))
              (tanInvCoeffA2 (besselAsympCoeff · (x ^ 2 / 4))) x (mMinus n)))
        atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ ↦ ν n / (mMinus n / Real.log (phaseParam x * mMinus n))) atTop (𝓝 1) ∧
      Tendsto (fun n : ℕ ↦ ν n / ((n : ℝ) * Real.pi / Real.log (n : ℝ))) atTop (𝓝 1) := by
  obtain ⟨N₀, C, hC, R_exh, hR_exh_pos, ν, hprop, hmono, hexh, hfin, hpow5, hxi, hpi⟩ :=
    besselKImag_branch_zeros_exhaustive hx
  refine ⟨N₀, C, hC, R_exh, hR_exh_pos, ν, fun n hn ↦ ?_, hmono, ?_, ?_, hpow5, hxi, hpi⟩
  · obtain ⟨hx2, hph, hf0, hf_neg, hf', hf'_neg, huniq, hxi_bd, hlog_bd⟩ := hprop n hn
    have hν_pos : 0 < ν n := lt_trans (half_pos hx) hx2
    have hev_pos : (fun t ↦ besselKImagConn t x) =ᶠ[𝓝 (ν n)] (fun t ↦ Real.besselKImag t x) := by
      filter_upwards [eventually_gt_nhds hν_pos] with t (ht : 0 < t)
      exact besselKImagConn_eq_besselKImag ht.ne' hx
    have hev_neg : (fun t ↦ besselKImagConn t x) =ᶠ[𝓝 (-(ν n))]
        (fun t ↦ Real.besselKImag t x) := by
      filter_upwards [eventually_lt_nhds (neg_lt_zero.mpr hν_pos)] with t (ht : t < 0)
      exact besselKImagConn_eq_besselKImag ht.ne hx
    refine ⟨hx2, hph, ?_, ?_, ?_, ?_, ?_, hxi_bd, hlog_bd⟩
    · rwa [besselKImagConn_eq_besselKImag hν_pos.ne' hx]
    · rwa [besselKImagConn_eq_besselKImag (neg_ne_zero.mpr hν_pos.ne') hx]
    · rwa [hev_pos.deriv_eq]
    · rwa [hev_neg.deriv_eq]
    · intro ν' hν'x2 hν'ph hconn
      have hν'_pos : 0 < ν' := lt_trans (half_pos hx) hν'x2
      rw [besselKImagConn_eq_besselKImag hν'_pos.ne' hx] at hconn
      exact huniq ν' hν'x2 hν'ph hconn
  · intro ν' hν' hconn
    have hν'_pos : 0 < ν' := lt_of_lt_of_le hR_exh_pos hν'
    rw [besselKImagConn_eq_besselKImag hν'_pos.ne' hx] at hconn
    exact hexh ν' hν' hconn
  · have hset : {ν' : ℝ | 0 < ν' ∧ besselKImagConn ν' x = 0} =
        {ν' : ℝ | 0 < ν' ∧ Real.besselKImag ν' x = 0} := by
      ext ν'
      simp only [Set.mem_ofPred_eq, and_congr_right_iff]
      intro hν'
      rw [besselKImagConn_eq_besselKImag hν'.ne' hx]
    rwa [hset]

/-- Exhaustive branch-zero theorem  for $F_{i\nu}(x)$ at fixed $x > 0$: every
sufficiently large zero `ν' ≥ R_exh` equals `ν n` for some `n ≥ N₀`, and only finitely many
positive zeros lie outside `Set.range (fun k ↦ ν (N₀ + k))`. -/
theorem besselFImag_branch_zeros_exhaustive {x : ℝ} (hx : 0 < x) :
    ∃ N₀ : ℕ, ∃ C ≥ (0 : ℝ), ∃ R_exh > (0 : ℝ), ∃ ν : ℕ → ℝ,
      (∀ n : ℕ, N₀ ≤ n →
        x / 2 < ν n ∧
        |phaseFn (ν n) x - ((n : ℝ) + 1 / 2) * Real.pi| < Real.pi / 2 ∧
        besselFImag (ν n) x = 0 ∧
        besselFImag (-(ν n)) x = 0 ∧
        deriv (fun t ↦ besselFImag t x) (ν n) ≠ 0 ∧
        deriv (fun t ↦ besselFImag t x) (-(ν n)) ≠ 0 ∧
        (∀ ν' : ℝ, x / 2 < ν' →
          |phaseFn ν' x - ((n : ℝ) + 1 / 2) * Real.pi| < Real.pi / 2 →
          besselFImag ν' x = 0 → ν' = ν n) ∧
        |ν n - zeroAsympApprox3 (tanInvCoeffA0 (besselAsympCoeff · (-(x ^ 2 / 4))))
            (tanInvCoeffA1 (besselAsympCoeff · (-(x ^ 2 / 4))))
            (tanInvCoeffA2 (besselAsympCoeff · (-(x ^ 2 / 4)))) x (mPlus n)| ≤
          C / (asympBaseXi x (mPlus n) ^ 7 *
            (1 + Real.log (phaseParam x * asympBaseXi x (mPlus n)))) ∧
        |ν n - zeroAsympApprox3 (tanInvCoeffA0 (besselAsympCoeff · (-(x ^ 2 / 4))))
            (tanInvCoeffA1 (besselAsympCoeff · (-(x ^ 2 / 4))))
            (tanInvCoeffA2 (besselAsympCoeff · (-(x ^ 2 / 4)))) x (mPlus n)| ≤
          C * (Real.log (phaseParam x * mPlus n)) ^ 6 / mPlus n ^ 7) ∧
      StrictMono (fun k : ℕ ↦ ν (N₀ + k)) ∧
      (∀ ν' : ℝ, R_exh ≤ ν' → besselFImag ν' x = 0 → ∃ n : ℕ, N₀ ≤ n ∧ ν' = ν n) ∧
      ({ν' : ℝ | 0 < ν' ∧ besselFImag ν' x = 0} \
        Set.range (fun k : ℕ ↦ ν (N₀ + k))).Finite ∧
      Tendsto
        (fun n : ℕ ↦
          mPlus n ^ 5 *
            (ν n - zeroAsympApprox3 (tanInvCoeffA0 (besselAsympCoeff · (-(x ^ 2 / 4))))
              (tanInvCoeffA1 (besselAsympCoeff · (-(x ^ 2 / 4))))
              (tanInvCoeffA2 (besselAsympCoeff · (-(x ^ 2 / 4)))) x (mPlus n)))
        atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ ↦ ν n / (mPlus n / Real.log (phaseParam x * mPlus n))) atTop (𝓝 1) ∧
      Tendsto (fun n : ℕ ↦ ν n / ((n : ℝ) * Real.pi / Real.log (n : ℝ))) atTop (𝓝 1) := by
  obtain ⟨N₀, C, hC, ν, hprop, hmono, hpow5, hxi, hpi⟩ := besselFImag_branch_zeros hx
  obtain ⟨R₀, hR₀, C₀, hC₀, hbd⟩ := exists_besselFNorm_asymp_bounds hx
  obtain ⟨R_exh, hR_exh_pos, hexh⟩ := exists_exhaustive_cos_threshold hx
    (besselAsympCoeff · (-(x ^ 2 / 4))) (g := besselFNorm x) (f := fun t ↦ besselFImag t x)
    hR₀ hC₀ (fun _ hν ↦ besselFNorm_eq_zero_iff hν) (fun t ht ↦ (hbd t ht).2.1)
    (fun n hn ↦ (hprop n hn).2.2.2.2.2.2.1)
  have hfin_Icc : {t ∈ Icc 0 R_exh | 0 < t ∧ besselFImag t x = 0}.Finite :=
    (besselFImag_finite_zeros_Icc hx 0 R_exh).subset fun t ⟨ht_Icc, _, hft⟩ ↦ ⟨ht_Icc, hft⟩
  exact ⟨N₀, C, hC, R_exh, hR_exh_pos, ν, hprop, hmono, hexh,
    finite_sdiff_range_of_exhaustive hfin_Icc hexh, hpow5, hxi, hpi⟩

/-- Exhaustive branch-zero theorem  for $G_{i\nu}(x)$ at fixed $x > 0$: every
sufficiently large zero `ν' ≥ R_exh` equals `ν n` for some `n ≥ N₀`, and only finitely many
positive zeros lie outside `Set.range (fun k ↦ ν (N₀ + k))`. -/
theorem besselGImag_branch_zeros_exhaustive {x : ℝ} (hx : 0 < x) :
    ∃ N₀ : ℕ, ∃ C ≥ (0 : ℝ), ∃ R_exh > (0 : ℝ), ∃ ν : ℕ → ℝ,
      (∀ n : ℕ, N₀ ≤ n →
        x / 2 < ν n ∧
        |phaseFn (ν n) x - (n : ℝ) * Real.pi| < Real.pi / 2 ∧
        besselGImag (ν n) x = 0 ∧
        besselGImag (-(ν n)) x = 0 ∧
        deriv (fun t ↦ besselGImag t x) (ν n) ≠ 0 ∧
        deriv (fun t ↦ besselGImag t x) (-(ν n)) ≠ 0 ∧
        (∀ ν' : ℝ, x / 2 < ν' → |phaseFn ν' x - (n : ℝ) * Real.pi| < Real.pi / 2 →
          besselGImag ν' x = 0 → ν' = ν n) ∧
        |ν n - zeroAsympApprox3 (tanInvCoeffA0 (besselAsympCoeff · (-(x ^ 2 / 4))))
            (tanInvCoeffA1 (besselAsympCoeff · (-(x ^ 2 / 4))))
            (tanInvCoeffA2 (besselAsympCoeff · (-(x ^ 2 / 4)))) x (mMinus n)| ≤
          C / (asympBaseXi x (mMinus n) ^ 7 *
            (1 + Real.log (phaseParam x * asympBaseXi x (mMinus n)))) ∧
        |ν n - zeroAsympApprox3 (tanInvCoeffA0 (besselAsympCoeff · (-(x ^ 2 / 4))))
            (tanInvCoeffA1 (besselAsympCoeff · (-(x ^ 2 / 4))))
            (tanInvCoeffA2 (besselAsympCoeff · (-(x ^ 2 / 4)))) x (mMinus n)| ≤
          C * (Real.log (phaseParam x * mMinus n)) ^ 6 / mMinus n ^ 7) ∧
      StrictMono (fun k : ℕ ↦ ν (N₀ + k)) ∧
      (∀ ν' : ℝ, R_exh ≤ ν' → besselGImag ν' x = 0 → ∃ n : ℕ, N₀ ≤ n ∧ ν' = ν n) ∧
      ({ν' : ℝ | 0 < ν' ∧ besselGImag ν' x = 0} \
        Set.range (fun k : ℕ ↦ ν (N₀ + k))).Finite ∧
      Tendsto
        (fun n : ℕ ↦
          mMinus n ^ 5 *
            (ν n - zeroAsympApprox3 (tanInvCoeffA0 (besselAsympCoeff · (-(x ^ 2 / 4))))
              (tanInvCoeffA1 (besselAsympCoeff · (-(x ^ 2 / 4))))
              (tanInvCoeffA2 (besselAsympCoeff · (-(x ^ 2 / 4)))) x (mMinus n)))
        atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ ↦ ν n / (mMinus n / Real.log (phaseParam x * mMinus n))) atTop (𝓝 1) ∧
      Tendsto (fun n : ℕ ↦ ν n / ((n : ℝ) * Real.pi / Real.log (n : ℝ))) atTop (𝓝 1) := by
  obtain ⟨N₀, C, hC, ν, hprop, hmono, hpow5, hxi, hpi⟩ := besselGImag_branch_zeros hx
  obtain ⟨R₀, hR₀, C₀, hC₀, hbd⟩ := exists_neg_besselGNorm_asymp_bounds hx
  obtain ⟨R_exh, hR_exh_pos, hexh⟩ := exists_exhaustive_sin_threshold hx
    (besselAsympCoeff · (-(x ^ 2 / 4))) (g := fun t ↦ -besselGNorm x t)
    (f := fun t ↦ besselGImag t x) hR₀ hC₀ (fun _ hν ↦ neg_besselGNorm_eq_zero_iff hν)
    (fun t ht ↦ (hbd t ht).2.1) (fun n hn ↦ (hprop n hn).2.2.2.2.2.2.1)
  have hfin_Icc : {t ∈ Icc 0 R_exh | 0 < t ∧ besselGImag t x = 0}.Finite :=
    (besselGImag_finite_zeros_Icc hx 0 R_exh).subset fun t ⟨ht_Icc, ht_pos, hft⟩ ↦
      ⟨ht_Icc, ht_pos.ne', hft⟩
  exact ⟨N₀, C, hC, R_exh, hR_exh_pos, ν, hprop, hmono, hexh,
    finite_sdiff_range_of_exhaustive hfin_Icc hexh, hpow5, hxi, hpi⟩

end Papers.arxiv_2204_09306

end
