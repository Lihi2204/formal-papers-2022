module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philippe Pébay, J. Maurice Rojas, David C.
   Thompson, "Sturm's Theorem with Endpoints", arXiv:2208.07904 (v1),
   https://arxiv.org/abs/2208.07904. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Algebra.Polynomial.Sturm.Sequence
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2208_07904.Basic
public import TauCeti.Algebra.Polynomial.Sturm.Signs

import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Polynomial
import TauCeti.Algebra.Polynomial.Sturm.Variation

/-!
# Local Sign Properties and Stability of Sturm Sequences

This module formalizes Lemma 1.4 from Section 1 of Philippe Pébay,
J. Maurice Rojas, and David C. Thompson, *"Sturm's Theorem with Endpoints"* (`arXiv:2208.07904v1`).

## Main results

* `Papers.arxiv_2208_07904.sign_alternation_simple_root` (Lemma 1.4(1)): local sign alternation
  between $p_0 = f$ and $p_1 = f'$ on $(c - \delta, c)$ and $(c, c + \delta)$ around a simple
  root $c$ of $f$.
* `Papers.arxiv_2208_07904.sturmSeq_stability_common_factor` and
  `Papers.arxiv_2208_07904.sturmVariations_eq_sturmSeq_div_of_eval_ne_zero` (repaired
  Lemma 1.4(2)): stability of the signed remainder sequence under cancelling a common divisor
  $g$ of $p_0 = f$ and $p_1 = f'$, and invariance of $V_f(c)$ when $g(c) \neq 0$.
* `Papers.arxiv_2208_07904.matching_sign_flips_simple_node` (Lemma 1.4(3)): at an interior
  node $i \ge 1$ with $p_i(c) = 0$ and $p_{i+1}(c) \neq 0$, $\sigma(p_{i-1}) = -\sigma(p_{i+1})$
  at $c$ and on $(c - \delta, c + \delta)$.
* `Papers.arxiv_2208_07904.propagation_of_zeroes` (Lemma 1.4(4)): if $p_i(c) = p_{i+1}(c) = 0$,
  then $p_j(c) = 0$ for all $j \ge i + 2$.
* `Papers.arxiv_2208_07904.lemma_key` (Lemma 1.4): combined statement of parts (1)–(4) for
  positive-degree polynomials $f \in \mathbb{R}[X]$ and $c \in \mathbb{R}$.
* `Papers.arxiv_2208_07904.lemma_key_nonvacuous`: non-vacuity witness instantiating
  positive-degree polynomials and points satisfying the hypotheses of parts (1)–(4).

## Source correspondence

* Lemma 1.4 (`main.tex:241-263`): `lemma_key`.
* Lemma 1.4(1) (`main.tex:247-250`): `sign_alternation_simple_root`.
* Lemma 1.4(2) (`main.tex:251-253`): `sturmSeq_stability_common_factor`,
  `sturmVariations_eq_sturmSeq_div_of_eval_ne_zero` (see `README.md`, Formalization Notes).
* Lemma 1.4(3) (`main.tex:254-259`): `matching_sign_flips_simple_node`.
* Lemma 1.4(4) (`main.tex:260-261`): `propagation_of_zeroes`.
-/

public section

namespace Papers.arxiv_2208_07904

open Polynomial

/-- Helper: if a polynomial `p` does not vanish at `c`, its sign is locally constant on
`(c - δ, c + δ)` for some `δ > 0`. -/
theorem exists_realSign_eval_eq_of_eval_ne_zero (p : ℝ[X]) {c : ℝ} (hpc : p.eval c ≠ 0) :
    ∃ δ > 0, ∀ x, |x - c| < δ → realSign (p.eval x) = realSign (p.eval c) := by
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp (p.continuousAt (a := c))
    |p.eval c| (abs_pos.mpr hpc)
  refine ⟨δ, hδ, fun x hx => ?_⟩
  have hdist : |p.eval x - p.eval c| < |p.eval c| := by
    simpa [Real.dist_eq] using hball (by simpa [Real.dist_eq] using hx)
  rcases lt_trichotomy (p.eval c) 0 with hneg | heq | hpos
  · rw [abs_of_neg hneg] at hdist
    have hpx : p.eval x < 0 := by linarith [(abs_lt.mp hdist).2]
    rw [realSign_neg hpx, realSign_neg hneg]
  · exact absurd heq hpc
  · rw [abs_of_pos hpos] at hdist
    have hpx : 0 < p.eval x := by linarith [(abs_lt.mp hdist).1]
    rw [realSign_pos hpx, realSign_pos hpos]

/-- Sign alternation over a simple root: if $p_0(c) = 0$ and $p_1(c) \neq 0$, then for all
sufficiently small $\varepsilon > 0$,
$\sigma(p_0(c - \varepsilon)) = -\sigma(p_1(c - \varepsilon))$ and
$\sigma(p_0(c + \varepsilon)) = \sigma(p_1(c + \varepsilon))$. -/
theorem sign_alternation_simple_root {f : ℝ[X]} {c : ℝ}
    (hp0 : (sturmPoly f 0).eval c = 0) (hp1 : (sturmPoly f 1).eval c ≠ 0) :
    ∃ δ > 0, ∀ ε, 0 < ε → ε < δ →
      realSign ((sturmPoly f 0).eval (c - ε)) =
        -realSign ((sturmPoly f 1).eval (c - ε)) ∧
      realSign ((sturmPoly f 0).eval (c + ε)) =
        realSign ((sturmPoly f 1).eval (c + ε)) := by
  simp only [sturmPoly_zero, sturmPoly_one] at hp0 hp1 ⊢
  obtain ⟨δ, hδ, hsign⟩ := exists_realSign_eval_eq_of_eval_ne_zero (derivative f) hp1
  refine ⟨δ, hδ, fun ε hε0 hεδ => ⟨?_, ?_⟩⟩
  · have hlt : c - ε < c := by linarith
    obtain ⟨ξ, hξ, hslope⟩ := exists_deriv_eq_slope (fun x => f.eval x) hlt
      f.continuousOn f.differentiable.differentiableOn
    rw [Polynomial.deriv] at hslope
    have hdiv : f.eval (c - ε) = -ε * (derivative f).eval ξ := by
      have hsub : c - (c - ε) = ε := by ring
      rw [hp0, hsub, zero_sub, eq_div_iff hε0.ne'] at hslope
      linarith
    have hξdist : |ξ - c| < δ := by
      rw [abs_lt]
      constructor <;> linarith [hξ.1, hξ.2]
    have hcedist : |(c - ε) - c| < δ := by
      simpa [abs_of_pos hε0] using hεδ
    rw [hdiv, realSign_mul, realSign_neg (neg_lt_zero.mpr hε0), hsign ξ hξdist,
      hsign (c - ε) hcedist]
    ring
  · have hlt : c < c + ε := by linarith
    obtain ⟨ξ, hξ, hslope⟩ := exists_deriv_eq_slope (fun x => f.eval x) hlt
      f.continuousOn f.differentiable.differentiableOn
    rw [Polynomial.deriv] at hslope
    have hdiv : f.eval (c + ε) = ε * (derivative f).eval ξ := by
      have hsub : (c + ε) - c = ε := by ring
      rw [hp0, hsub, sub_zero, eq_div_iff hε0.ne'] at hslope
      linarith
    have hξdist : |ξ - c| < δ := by
      rw [abs_lt]
      constructor <;> linarith [hξ.1, hξ.2]
    have hcedist : |(c + ε) - c| < δ := by
      simpa [abs_of_pos hε0] using hεδ
    rw [hdiv, realSign_mul, realSign_pos hε0, hsign ξ hξdist, hsign (c + ε) hcedist]
    ring

/-- Stability under common multiples: if $g \in \mathbb{R}[X]$ divides both $p_0 = f$ and
$p_1 = f'$ (with $f$ of positive degree), then $g \neq 0$, $g$ divides every Sturm polynomial
$p_i$, and Mathlib's signed remainder sequence `Polynomial.sturmSeq f f'` factors as
`(Polynomial.sturmSeq (f / g) (f' / g)).map (g * ·)`. -/
theorem sturmSeq_stability_common_factor {f g : ℝ[X]} (hd : 0 < f.natDegree)
    (hg0 : g ∣ sturmPoly f 0) (hg1 : g ∣ sturmPoly f 1) :
    g ≠ 0 ∧ (∀ i, g ∣ sturmPoly f i) ∧
      Polynomial.sturmSeq f (derivative f) =
        (Polynomial.sturmSeq (f / g) (derivative f / g)).map (g * ·) := by
  simp only [sturmPoly_zero, sturmPoly_one] at hg0 hg1
  have hf0 : f ≠ 0 := by
    intro hz
    rw [hz, natDegree_zero] at hd
    exact lt_irrefl 0 hd
  have hgne : g ≠ 0 := by
    intro hz
    rw [hz, zero_dvd_iff] at hg0
    exact hf0 hg0
  refine ⟨hgne, sturmPoly_dvd_of_dvd hg0 hg1, ?_⟩
  have h0 : g * (f / g) = f := EuclideanDomain.mul_div_cancel' hgne hg0
  have h1 : g * (derivative f / g) = derivative f := EuclideanDomain.mul_div_cancel' hgne hg1
  calc Polynomial.sturmSeq f (derivative f)
      = Polynomial.sturmSeq (g * (f / g)) (g * (derivative f / g)) := by rw [h0, h1]
    _ = (Polynomial.sturmSeq (f / g) (derivative f / g)).map (g * ·) :=
      Polynomial.sturmSeq_mul_left hgne (f / g) (derivative f / g)

/-- Consequence of `sturmSeq_stability_common_factor`: at every point `c` where `g.eval c ≠ 0`,
`sturmVariations f c` equals
`TauCeti.Sturm.signVariationsAt (Polynomial.sturmSeq (f / g) (f' / g)) c`. -/
theorem sturmVariations_eq_sturmSeq_div_of_eval_ne_zero {f g : ℝ[X]} (hd : 0 < f.natDegree)
    (hg0 : g ∣ sturmPoly f 0) (hg1 : g ∣ sturmPoly f 1) {c : ℝ} (hgc : g.eval c ≠ 0) :
    sturmVariations f c =
      TauCeti.Sturm.signVariationsAt (Polynomial.sturmSeq (f / g) (derivative f / g)) c := by
  have hf0 : f ≠ 0 := by
    intro hz
    rw [hz, natDegree_zero] at hd
    exact lt_irrefl 0 hd
  obtain ⟨hgne, _, hseq⟩ := sturmSeq_stability_common_factor hd hg0 hg1
  rw [sturmVariations_eq_sturmSeq hf0 c, hseq, TauCeti.Sturm.signVariationsAt_map_mul _ hgc]

/-- Matching sign flips over a simple node: if $p_i(c) = 0$ and $p_{i+1}(c) \neq 0$ for some
$i \ge 1$, then $\sigma(p_{i-1}(c)) = -\sigma(p_{i+1}(c))$, and for all sufficiently small
$\varepsilon > 0$, $\sigma(p_{i-1}(c - \varepsilon)) = -\sigma(p_{i+1}(c - \varepsilon))$ and
$\sigma(p_{i-1}(c + \varepsilon)) = -\sigma(p_{i+1}(c + \varepsilon))$. -/
theorem matching_sign_flips_simple_node {f : ℝ[X]} {i : ℕ} (hi : 1 ≤ i)
    {c : ℝ} (hpi : (sturmPoly f i).eval c = 0) (hpi1 : (sturmPoly f (i + 1)).eval c ≠ 0) :
    realSign ((sturmPoly f (i - 1)).eval c) = -realSign ((sturmPoly f (i + 1)).eval c) ∧
      ∃ δ > 0, ∀ ε, 0 < ε → ε < δ →
        realSign ((sturmPoly f (i - 1)).eval (c - ε)) =
          -realSign ((sturmPoly f (i + 1)).eval (c - ε)) ∧
        realSign ((sturmPoly f (i - 1)).eval (c + ε)) =
          -realSign ((sturmPoly f (i + 1)).eval (c + ε)) := by
  obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have hpk2_ne : sturmPoly f (k + 2) ≠ 0 := by
    intro hz
    rw [hz, eval_zero] at hpi1
    exact hpi1 rfl
  have hpk1_ne : sturmPoly f (k + 1) ≠ 0 := by
    intro hz
    exact hpk2_ne (sturmPoly_succ_succ_of_eq_zero hz)
  have hid := sturmPoly_div_mod_identity hpk1_ne
  have heval_c : (sturmPoly f k).eval c = -(sturmPoly f (k + 2)).eval c := by
    have hev := congrArg (eval c) hid
    simp only [eval_sub, eval_mul, hpi, mul_zero, zero_sub] at hev
    exact hev
  have hsign_c :
      realSign ((sturmPoly f k).eval c) = -realSign ((sturmPoly f (k + 2)).eval c) := by
    rw [heval_c, realSign_neg_arg]
  have hpk_ne_c : (sturmPoly f k).eval c ≠ 0 := by
    rw [heval_c]
    exact neg_ne_zero.mpr hpi1
  obtain ⟨δ₁, hδ₁, hs₁⟩ := exists_realSign_eval_eq_of_eval_ne_zero (sturmPoly f k) hpk_ne_c
  obtain ⟨δ₂, hδ₂, hs₂⟩ := exists_realSign_eval_eq_of_eval_ne_zero (sturmPoly f (k + 2)) hpi1
  refine ⟨hsign_c, min δ₁ δ₂, lt_min hδ₁ hδ₂, fun ε hε0 hεδ => ⟨?_, ?_⟩⟩
  · have hdist : |(c - ε) - c| < min δ₁ δ₂ := by
      simpa [abs_of_pos hε0] using hεδ
    rw [hs₁ (c - ε) (lt_of_lt_of_le hdist (min_le_left _ _)),
      hs₂ (c - ε) (lt_of_lt_of_le hdist (min_le_right _ _)), hsign_c]
  · have hdist : |(c + ε) - c| < min δ₁ δ₂ := by
      simpa [abs_of_pos hε0] using hεδ
    rw [hs₁ (c + ε) (lt_of_lt_of_le hdist (min_le_left _ _)),
      hs₂ (c + ε) (lt_of_lt_of_le hdist (min_le_right _ _)), hsign_c]

/-- Propagation of zeroes: if $p_i(c) = p_{i+1}(c) = 0$, then $p_j(c) = 0$ for all
$j \ge i + 2$. -/
theorem propagation_of_zeroes {f : ℝ[X]} {i : ℕ} {c : ℝ}
    (hpi : (sturmPoly f i).eval c = 0) (hpi1 : (sturmPoly f (i + 1)).eval c = 0)
    {j : ℕ} (hj : i + 2 ≤ j) :
    (sturmPoly f j).eval c = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, j = i + 2 + m := ⟨j - (i + 2), by omega⟩
  have hpair : ∀ n, (sturmPoly f (i + n)).eval c = 0 ∧ (sturmPoly f (i + n + 1)).eval c = 0 := by
    intro n
    induction n with
    | zero => exact ⟨hpi, hpi1⟩
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      have hidx : i + (n + 1) + 1 = (i + n) + 2 := by omega
      rw [hidx, sturmPoly_succ_succ]
      split_ifs with hzero
      · exact eval_zero
      · have hid := sturmPoly_div_mod_identity hzero
        have hev := congrArg (eval c) hid
        simp only [eval_sub, eval_mul, ih.1, ih.2, mul_zero, zero_sub] at hev
        rw [sturmPoly_succ_succ_of_ne_zero hzero] at hev
        linarith
  have hfinal : i + 2 + m = i + (m + 1) + 1 := by omega
  rw [hfinal]
  exact (hpair (m + 1)).2

/-- Key Lemma (Lemma 1.4): local sign properties, common-factor stability,
and zero propagation of the Sturm sequence of a positive-degree polynomial $f \in \mathbb{R}[X]$
at $c \in \mathbb{R}$ (with part (2) formulated using the repaired identity for
$(f / g, f' / g)$). -/
theorem lemma_key {f : ℝ[X]} (hd : 0 < f.natDegree) (c : ℝ) :
    (((sturmPoly f 0).eval c = 0 → (sturmPoly f 1).eval c ≠ 0 →
      ∃ δ > 0, ∀ ε, 0 < ε → ε < δ →
        realSign ((sturmPoly f 0).eval (c - ε)) =
          -realSign ((sturmPoly f 1).eval (c - ε)) ∧
        realSign ((sturmPoly f 0).eval (c + ε)) =
          realSign ((sturmPoly f 1).eval (c + ε))) ∧
    (∀ g : ℝ[X], g ∣ sturmPoly f 0 → g ∣ sturmPoly f 1 →
      g ≠ 0 ∧ (∀ i, g ∣ sturmPoly f i) ∧
        Polynomial.sturmSeq f (derivative f) =
          (Polynomial.sturmSeq (f / g) (derivative f / g)).map (g * ·)) ∧
    (∀ i : ℕ, 1 ≤ i → (sturmPoly f i).eval c = 0 → (sturmPoly f (i + 1)).eval c ≠ 0 →
      realSign ((sturmPoly f (i - 1)).eval c) = -realSign ((sturmPoly f (i + 1)).eval c) ∧
        ∃ δ > 0, ∀ ε, 0 < ε → ε < δ →
          realSign ((sturmPoly f (i - 1)).eval (c - ε)) =
            -realSign ((sturmPoly f (i + 1)).eval (c - ε)) ∧
          realSign ((sturmPoly f (i - 1)).eval (c + ε)) =
            -realSign ((sturmPoly f (i + 1)).eval (c + ε))) ∧
    (∀ i : ℕ, (sturmPoly f i).eval c = 0 → (sturmPoly f (i + 1)).eval c = 0 →
      ∀ j : ℕ, i + 2 ≤ j → (sturmPoly f j).eval c = 0)) :=
  ⟨fun hp0 hp1 => sign_alternation_simple_root hp0 hp1,
   fun _ hg0 hg1 => sturmSeq_stability_common_factor hd hg0 hg1,
   fun _ hi hpi hpi1 => matching_sign_flips_simple_node hi hpi hpi1,
   fun _ hpi hpi1 _ hj => propagation_of_zeroes hpi hpi1 hj⟩

/-- Non-vacuity witness for `lemma_key`: for $f(X) = (X - 1)^2(X - 3)$, we have
$\deg f = 3 > 0$, a simple root at $c_1 = 3$ (part (1)), a nontrivial common divisor
$g(X) = X - 1$ of degree $1 > 0$ (part (2)), a simple interior node at $i_3 = 1$,
$c_3 = 7 / 3$ (part (3)), and a multiple root at $i_4 = 0$, $c_4 = 1$ (part (4)). -/
theorem lemma_key_nonvacuous :
    ∃ (f : ℝ[X]) (c₁ : ℝ) (g : ℝ[X]) (i₃ : ℕ) (c₃ : ℝ) (i₄ : ℕ) (c₄ : ℝ),
      0 < f.natDegree ∧
      ((sturmPoly f 0).eval c₁ = 0 ∧ (sturmPoly f 1).eval c₁ ≠ 0) ∧
      (0 < g.natDegree ∧ g ∣ sturmPoly f 0 ∧ g ∣ sturmPoly f 1) ∧
      (1 ≤ i₃ ∧ (sturmPoly f i₃).eval c₃ = 0 ∧ (sturmPoly f (i₃ + 1)).eval c₃ ≠ 0) ∧
      ((sturmPoly f i₄).eval c₄ = 0 ∧ (sturmPoly f (i₄ + 1)).eval c₄ = 0) := by
  set f : ℝ[X] := (X - 1) ^ 2 * (X - 3)
  set g : ℝ[X] := X - 1
  have hf_exp : f = X ^ 3 - 5 * X ^ 2 + 7 * X - 3 := by
    rw [show f = (X - 1) ^ 2 * (X - 3) from rfl]
    ring
  have hdf : derivative f = (X - 1) * (3 * X - 7) := by
    rw [hf_exp]
    simp only [derivative_sub, derivative_add, derivative_X_pow, derivative_mul,
      derivative_ofNat, zero_mul, zero_add, derivative_X]
    norm_num
    simp only [C_ofNat]
    ring
  refine ⟨f, 3, g, 1, 7 / 3, 0, 1, ?_, ?_, ?_, ?_, ?_⟩
  · have hf_deg : f.natDegree = 3 := by rw [hf_exp]; compute_degree!
    omega
  · rw [sturmPoly_zero, sturmPoly_one, hdf]
    simp only [f, eval_mul, eval_pow, eval_sub, eval_X, eval_one, eval_ofNat]
    constructor <;> norm_num
  · have hg_deg : g.natDegree = 1 := by
      rw [show g = X - 1 from rfl]
      compute_degree!
    refine ⟨by omega, ?_, ?_⟩
    · refine ⟨(X - 1) * (X - 3), ?_⟩
      rw [sturmPoly_zero]
      simp only [f, g]
      ring
    · refine ⟨3 * X - 7, ?_⟩
      rw [sturmPoly_one, hdf]
  · have hdf_ne : sturmPoly f 1 ≠ 0 := by
      intro hz
      have hev := congrArg (eval 3) hz
      rw [sturmPoly_one, hdf] at hev
      simp only [eval_mul, eval_sub, eval_X, eval_one, eval_ofNat, eval_zero] at hev
      norm_num at hev
    refine ⟨le_rfl, ?_, ?_⟩
    · rw [sturmPoly_one, hdf]
      simp only [eval_mul, eval_sub, eval_X, eval_one, eval_ofNat]
      norm_num
    · rw [sturmPoly_succ_succ_of_ne_zero hdf_ne, sturmPoly_zero, sturmPoly_one]
      let r : ℝ[X] := C (-8 / 9 : ℝ) * (X - 1)
      have hdvd_sub : derivative f ∣ f - r := by
        refine ⟨C (1 / 3 : ℝ) * X - C (5 / 9 : ℝ), ?_⟩
        have hc1 : C (1 / 3 : ℝ) * 3 = 1 := by rw [← C_ofNat, ← map_mul]; norm_num
        have hc2 : C (1 / 3 : ℝ) * 10 + C (5 / 9 : ℝ) * 3 = 5 := by
          rw [← C_ofNat, ← C_ofNat, ← map_mul, ← map_mul, ← map_add]
          norm_num
          exact C_ofNat 5
        have hc3 : 7 - C (-8 / 9 : ℝ) = C (1 / 3 : ℝ) * 7 + C (5 / 9 : ℝ) * 10 := by
          rw [← C_ofNat, ← C_ofNat, ← map_mul, ← map_mul, ← map_sub, ← map_add]
          norm_num
        have hc4 : 3 - C (-8 / 9 : ℝ) = C (5 / 9 : ℝ) * 7 := by
          rw [← C_ofNat 3, ← C_ofNat 7, ← map_mul, ← map_sub]
          norm_num
        rw [hdf, hf_exp]
        dsimp [r]
        calc (X ^ 3 - 5 * X ^ 2 + 7 * X - 3 - C (-8 / 9 : ℝ) * (X - 1) : ℝ[X])
            = X ^ 3 - 5 * X ^ 2 + (7 - C (-8 / 9)) * X - (3 - C (-8 / 9)) := by ring
          _ = (C (1 / 3) * 3) * X ^ 3 -
                (C (1 / 3) * 10 + C (5 / 9) * 3) * X ^ 2 +
                (C (1 / 3) * 7 + C (5 / 9) * 10) * X -
                (C (5 / 9) * 7) := by
              rw [hc1, hc2, hc3, hc4]
              ring
          _ = (X - 1) * (3 * X - 7) * (C (1 / 3) * X - C (5 / 9)) := by ring
      have hdeg_lt : r.degree < (derivative f).degree := by
        refine Polynomial.degree_lt_degree ?_
        have hd1 : r.natDegree ≤ 1 := by dsimp [r]; compute_degree!
        have hd2 : (derivative f).natDegree = 2 := by
          have h : derivative f = 3 * X ^ 2 - 10 * X + 7 := by rw [hdf]; ring
          rw [h]
          compute_degree!
        omega
      have hmod : f % derivative f = r := by
        rw [Polynomial.mod_eq_of_dvd_sub hdvd_sub]
        exact (Polynomial.mod_eq_self_iff (by rwa [← sturmPoly_one])).mpr hdeg_lt
      rw [hmod]
      dsimp [r]
      simp only [eval_neg, eval_mul, eval_C, eval_sub, eval_X, eval_one]
      norm_num
  · rw [sturmPoly_zero, sturmPoly_one, hdf]
    simp only [f, eval_mul, eval_pow, eval_sub, eval_X, eval_one]
    constructor <;> norm_num

end Papers.arxiv_2208_07904
