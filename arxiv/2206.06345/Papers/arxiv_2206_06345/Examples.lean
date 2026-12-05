module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Gamal, Fu-Gui Shi, "Existence and
   uniqueness of fixed point on closed ball in multiplicative $\mathbf{G}_\mathcal{M}-$metric
   space", arXiv:2206.06345 (v1), https://arxiv.org/abs/2206.06345. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_06345.ContractionResults

import Mathlib.Tactic

/-!
# Examples and Non-Vacuity Witnesses on the Nonnegative Real Half-Line

This module formalizes Examples 3.3 and 3.7 of Mohamed Gamal and Fu-Gui Shi, *"Existence and
uniqueness of fixed point on closed ball in multiplicative $\mathbf{G}_{\mathcal{M}}$-metric
space"*, `arXiv:2206.06345v1`, under standard Lean axioms, together with repaired closed-ball
fixed-point witnesses establishing joint intended-domain non-vacuity for the main theorems and
corollaries.

## Main declarations

- **Nonnegative real half-line carrier $\mathcal{L} = [0, \infty)$**:
  - `Papers.arxiv_2206_06345.nonnegRealGMetric`,
    `Papers.arxiv_2206_06345.nonnegRealMulMetric`: the exponential multiplicative
    $G_{\mathcal{M}}$-metric $G(\nu, \varpi, \vartheta) = \exp(|\nu - \varpi| + |\varpi - \vartheta|
    + |\vartheta - \nu|)$ and multiplicative metric $d(\nu, \varpi) = \exp(|\nu - \varpi|)$ on
    `Set.Ici (0 : ℝ)`, with completeness, comparability, antitone limit lower-bound, and
    closed-ball common lower-bound theorems.
- **Piecewise power contraction on $[0, \infty)$ (Example 3.3)**:
  - `Papers.arxiv_2206_06345.example33Map`: the piecewise map $\nu \mapsto \nu / 4$ on
    $[0, 1/3)$ and $\nu \mapsto \nu - 1/3$ on $[1/3, \infty)$, together with its verified
    center-displacement and regional contraction/expansion inequalities
    (`example33_center_displacement`, `example33_step1_contraction`, `example33_step2_ge`),
    disproof of the claimed $[0, 11/2]$ closed-ball identity and contractiveness on that ball
    (`example33_eleven_halves_not_mem_closedGBall`, `example33_not_contraction_on_claimed_ball`),
    and repaired closed-ball fixed-point witnesses (`example33_repaired_closedGBall_eq`,
    `example33_repaired_fixedPt`, `example33_repaired_contraction_fixedPt`,
    `example33_repaired_closedMulBall_eq`, `example33_repaired_mulBall_fixedPt`).
- **Piecewise generalized $\Delta$-implicit contraction on $[0, \infty)$ (Example 3.7)**:
  - `Papers.arxiv_2206_06345.example37Map`: the piecewise map $\nu \mapsto \nu / 2$ on
    $[0, 1/2)$ and $\nu \mapsto \nu - 1/4$ on $[1/2, \infty)$, together with its verified
    center-displacement and regional $\Delta$-implicit inequalities
    (`example37_center_displacement`, `example37_step1_deltaImplicit`, `example37_step2_ge`),
    failure of the $\Delta$-implicit inequality on the claimed ball
    (`example37_not_global_deltaImplicit`, `example37_not_deltaImplicit_on_claimed_ball`), and
    repaired closed-ball fixed-point witness (`example37_repaired_closedGBall_eq`,
    `example37_repaired_fixedPt`).

## Source correspondence

- **Example 3.3** (lines 379–423): `nonnegRealGMetric`, `example33Map`,
  `example33_center_displacement`, `example33_step1_contraction`, `example33_step2_ge`,
  `example33_not_global_contraction`, `example33_eleven_halves_not_mem_closedGBall`,
  `example33_not_contraction_on_claimed_ball`, `example33_repaired_closedGBall_eq`,
  `example33_repaired_fixedPt`, `example33_repaired_contraction_fixedPt`,
  `example33_repaired_mulBall_fixedPt`.
- **Example 3.7** (lines 634–716): `example37Map`, `example37_center_displacement`,
  `example37_step1_deltaImplicit`, `example37_step2_ge`, `example37_not_global_deltaImplicit`,
  `example37_not_deltaImplicit_on_claimed_ball`, `example37_repaired_closedGBall_eq`,
  `example37_repaired_fixedPt`.

## Formalization notes

For $\nu_0 = 1/3$ and $\gamma = 11/2$ under
$G(\nu, \varpi, \vartheta) = \exp(|\nu - \varpi| + |\varpi - \vartheta| + |\vartheta - \nu|)$,
the closed ball $\{x \ge 0 \mid \exp(2|x - 1/3|) \le 11/2\}$ is
$[0, 1/3 + \frac{1}{2}\ln(11/2)] \approx [0, 1.1856]$ rather than $[0, 11/2]$, and contains the
points $1/3$, $1/2$, and $1$ in the non-contractive branch
(`example33_not_contraction_on_claimed_ball`, `example37_not_deltaImplicit_on_claimed_ball`).
Choosing $\nu_0 = 1/12$, $\gamma = e^{1/3}$ in Example 3.3 and $\nu_0 = 1/8$, $\gamma = e^{1/2}$
in Example 3.7 keeps each closed ball strictly inside the contractive branch
(`example33_repaired_fixedPt`, `example37_repaired_fixedPt`). See `## Formalization Notes` in
`Papers/arxiv_2206_06345/README.md` for complete details.
-/

public section

namespace Papers.arxiv_2206_06345

open Filter Set Metric GMetric
open scoped Topology

/-! ### Real Exponential and Perimeter Auxiliary Lemmas -/

section AuxHelpers

/-- Rational upper bound $\exp(x) \le 1 / (1 - x)$ for $x < 1$, from $1 - x \le \exp(-x)$. -/
private lemma exp_le_one_div_one_sub {x : ℝ} (hx : x < 1) : Real.exp x ≤ 1 / (1 - x) := by
  have hpos : 0 < 1 - x := sub_pos.mpr hx
  have hneg : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
  have hmul : Real.exp x * (1 - x) ≤ 1 := by
    calc
      Real.exp x * (1 - x) ≤ Real.exp x * Real.exp (-x) :=
        mul_le_mul_of_nonneg_left hneg (Real.exp_pos x).le
      _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  exact (le_div_iff₀ hpos).mpr hmul

private lemma exp_one_third_le_three_halves : Real.exp (1 / 3) ≤ 3 / 2 :=
  (exp_le_one_div_one_sub (by norm_num)).trans_eq (by norm_num)

private lemma exp_two_thirds_le : Real.exp (2 / 3) ≤ 33 / 16 := by
  have h12 : Real.exp (1 / 12) ≤ 12 / 11 :=
    (exp_le_one_div_one_sub (by norm_num)).trans_eq (by norm_num)
  have hpow : (Real.exp (1 / 12)) ^ 8 ≤ (12 / 11 : ℝ) ^ 8 :=
    pow_le_pow_left₀ (Real.exp_pos _).le h12 8
  have hexp : (Real.exp (1 / 12)) ^ 8 = Real.exp (2 / 3) := by rw [← Real.exp_nat_mul]; norm_num
  linarith [(by norm_num : (12 / 11 : ℝ) ^ 8 ≤ 33 / 16)]

private lemma exp_four_thirds_le_eleven_halves : Real.exp (4 / 3) ≤ 11 / 2 := by
  have hpow : (Real.exp (1 / 3)) ^ 4 ≤ (3 / 2 : ℝ) ^ 4 :=
    pow_le_pow_left₀ (Real.exp_pos _).le exp_one_third_le_three_halves 4
  have hexp : (Real.exp (1 / 3)) ^ 4 = Real.exp (4 / 3) := by rw [← Real.exp_nat_mul]; norm_num
  linarith [(by norm_num : (3 / 2 : ℝ) ^ 4 ≤ 11 / 2)]

private lemma perimeter_div_const (x y z c : ℝ) (hc : 0 < c) :
    |x / c - y / c| + |y / c - z / c| + |z / c - x / c| =
      (|x - y| + |y - z| + |z - x|) / c := by
  have hsub : ∀ a b : ℝ, |a / c - b / c| = |a - b| / c := fun a b ↦ by
    rw [← sub_div, abs_div, abs_of_pos hc]
  rw [hsub, hsub, hsub]; ring

private lemma perimeter_sub_const (x y z c : ℝ) :
    |(x - c) - (y - c)| + |(y - c) - (z - c)| + |(z - c) - (x - c)| =
      |x - y| + |y - z| + |z - x| := by
  have hsub : ∀ a b : ℝ, (a - c) - (b - c) = a - b := fun a b ↦ by ring
  rw [hsub, hsub, hsub]

private lemma perimeter_nonneg (x y z : ℝ) : 0 ≤ |x - y| + |y - z| + |z - x| := by positivity

private lemma antitone_lower_bound_of_tendsto_real {u : ℕ → ℝ} {s : ℝ}
    (hanti : Antitone u) (htend : Tendsto u atTop (𝓝 s)) (n : ℕ) : s ≤ u n :=
  le_of_tendsto htend (eventually_atTop.mpr ⟨n, fun _ hk ↦ hanti hk⟩)

end AuxHelpers

/-! ### Nonnegative Real Half-Line Carrier $\mathcal{L} = [0, \infty)$ -/

section NonnegRealCarrier

/-- Exponential multiplicative $G_{\mathcal{M}}$-metric
$G(\nu, \varpi, \vartheta) = \exp(|\nu - \varpi| + |\varpi - \vartheta| + |\vartheta - \nu|)$ on
$\mathcal{L} = [0, \infty)$ (`Set.Ici (0 : ℝ)`). -/
noncomputable def nonnegRealGMetric (ν ϖ ϑ : Set.Ici (0 : ℝ)) : ℝ :=
  mulGMetricOfMetric ν ϖ ϑ

/-- Definitional unfolding of `nonnegRealGMetric`. -/
lemma nonnegRealGMetric_def (ν ϖ ϑ : Set.Ici (0 : ℝ)) :
    nonnegRealGMetric ν ϖ ϑ = mulGMetricOfMetric ν ϖ ϑ := by rfl

/-- Explicit exponential perimeter formula for `nonnegRealGMetric` on `Set.Ici (0 : ℝ)`. -/
@[simp, grind =]
lemma nonnegRealGMetric_apply (ν ϖ ϑ : Set.Ici (0 : ℝ)) :
    nonnegRealGMetric ν ϖ ϑ =
      Real.exp (|(ν : ℝ) - ϖ| + |(ϖ : ℝ) - ϑ| + |(ϑ : ℝ) - ν|) := by
  simp only [nonnegRealGMetric_def, mulGMetricOfMetric, GMetric.mulGMetricOfMetric_apply,
    Subtype.dist_eq, Real.dist_eq]

/-- Repeated-pair evaluation $G(\nu, \varpi, \varpi) = \exp(2|\nu - \varpi|)$ for
`nonnegRealGMetric`. -/
lemma nonnegRealGMetric_pair_right (ν ϖ : Set.Ici (0 : ℝ)) :
    nonnegRealGMetric ν ϖ ϖ = Real.exp (2 * |(ν : ℝ) - ϖ|) := by
  simp only [nonnegRealGMetric_def, mulGMetricOfMetric, GMetric.mulGMetricOfMetric_pair_right,
    Subtype.dist_eq, Real.dist_eq]

/-- Exponential multiplicative metric $d(\nu, \varpi) = \exp(|\nu - \varpi|)$ on
$\mathcal{L} = [0, \infty)$ (`Set.Ici (0 : ℝ)`). -/
noncomputable def nonnegRealMulMetric (ν ϖ : Set.Ici (0 : ℝ)) : ℝ :=
  mulMetricOfMetric ν ϖ

/-- Definitional unfolding of `nonnegRealMulMetric`. -/
lemma nonnegRealMulMetric_def (ν ϖ : Set.Ici (0 : ℝ)) :
    nonnegRealMulMetric ν ϖ = mulMetricOfMetric ν ϖ := by rfl

/-- Explicit exponential distance formula for `nonnegRealMulMetric` on `Set.Ici (0 : ℝ)`. -/
@[simp, grind =]
lemma nonnegRealMulMetric_apply (ν ϖ : Set.Ici (0 : ℝ)) :
    nonnegRealMulMetric ν ϖ = Real.exp |(ν : ℝ) - ϖ| := by
  simp only [nonnegRealMulMetric_def, mulMetricOfMetric, Metric.mulMetricOfMetric_apply,
    Subtype.dist_eq, Real.dist_eq]

/-- `nonnegRealGMetric` satisfies the multiplicative $G_{\mathcal{M}}$-metric axioms on
`Set.Ici (0 : ℝ)`. -/
theorem isMultiplicativeGMetric_nonnegRealGMetric :
    IsMultiplicativeGMetric nonnegRealGMetric :=
  isMultiplicativeGMetric_mulGMetricOfMetric

/-- `(Set.Ici (0 : ℝ), nonnegRealGMetric)` is sequentially $G_{\mathcal{M}}$-complete. -/
theorem isGComplete_nonnegRealGMetric : IsGComplete nonnegRealGMetric := by
  let _ : CompleteSpace (Set.Ici (0 : ℝ)) := isClosed_Ici.completeSpace_coe
  exact GMetric.isMulGComplete_mulGMetricOfMetric

/-- `nonnegRealMulMetric` satisfies the multiplicative metric axioms on `Set.Ici (0 : ℝ)`. -/
theorem isMultiplicativeMetric_nonnegRealMulMetric :
    IsMultiplicativeMetric nonnegRealMulMetric :=
  isMultiplicativeMetric_mulMetricOfMetric

/-- `(Set.Ici (0 : ℝ), nonnegRealMulMetric)` is sequentially multiplicative-complete. -/
theorem isMulComplete_nonnegRealMulMetric : IsMulComplete nonnegRealMulMetric := by
  let _ : CompleteSpace (Set.Ici (0 : ℝ)) := isClosed_Ici.completeSpace_coe
  exact Metric.isMulComplete_mulMetricOfMetric

/-- Every pair of points in `Set.Ici (0 : ℝ)` is order-comparable. -/
theorem areComparable_nonnegReal (ν ϖ : Set.Ici (0 : ℝ)) : AreComparable ν ϖ :=
  areComparable_iff.mpr (le_total ν ϖ)

/-- Every triple of points in `Set.Ici (0 : ℝ)` is pairwise order-comparable. -/
theorem pairwiseComparableTriple_nonnegReal (ν ϖ ϑ : Set.Ici (0 : ℝ)) :
    PairwiseComparableTriple ν ϖ ϑ :=
  pairwiseComparableTriple_iff.mpr
    ⟨areComparable_nonnegReal ν ϖ, areComparable_nonnegReal ϖ ϑ, areComparable_nonnegReal ν ϑ⟩

/-- Every antitone sequence in `Set.Ici (0 : ℝ)` that $G_{\mathcal{M}}$-converges to $s$ under
`nonnegRealGMetric` satisfies $s \le x_n$ for all $n$. -/
theorem antitone_lower_bound_nonnegRealGMetric {xseq : ℕ → Set.Ici (0 : ℝ)}
    {s : Set.Ici (0 : ℝ)} (hanti : Antitone xseq)
    (hconv : GConvergesTo nonnegRealGMetric xseq s) (n : ℕ) : s ≤ xseq n := by
  change GMetric.MulGConvergesTo GMetric.mulGMetricOfMetric xseq s at hconv
  rw [GMetric.mulGMetricOfMetric_mulGConvergesTo_iff_tendsto] at hconv
  exact antitone_lower_bound_of_tendsto_real (fun _ _ h ↦ hanti h)
    (continuous_subtype_val.continuousAt.tendsto.comp hconv) n

/-- Every antitone sequence in `Set.Ici (0 : ℝ)` that converges to $s$ under
`nonnegRealMulMetric` satisfies $s \le x_n$ for all $n$. -/
theorem antitone_lower_bound_nonnegRealMulMetric {xseq : ℕ → Set.Ici (0 : ℝ)}
    {s : Set.Ici (0 : ℝ)} (hanti : Antitone xseq)
    (hconv : MulConvergesTo nonnegRealMulMetric xseq s) (n : ℕ) : s ≤ xseq n := by
  change Metric.MulConvergesTo Metric.mulMetricOfMetric xseq s at hconv
  rw [Metric.mulConvergesTo_mulMetricOfMetric_iff_tendsto] at hconv
  exact antitone_lower_bound_of_tendsto_real (fun _ _ h ↦ hanti h)
    (continuous_subtype_val.continuousAt.tendsto.comp hconv) n

/-- Every pair of points in `closedGBall nonnegRealGMetric ν₀ γ` admits `min ν ϖ` as a common
lower bound inside `closedGBall nonnegRealGMetric ν₀ γ`. -/
theorem exists_lower_bound_closedGBall_nonnegRealGMetric (ν₀ : Set.Ici (0 : ℝ)) (γ : ℝ) :
    ∀ ν ∈ closedGBall nonnegRealGMetric ν₀ γ, ∀ ϖ ∈ closedGBall nonnegRealGMetric ν₀ γ,
      ∃ t ∈ closedGBall nonnegRealGMetric ν₀ γ, t ≤ ν ∧ t ≤ ϖ := by
  intro ν hν ϖ hϖ
  refine ⟨min ν ϖ, ?_, min_le_left ν ϖ, min_le_right ν ϖ⟩
  rcases min_choice ν ϖ with h | h <;> rwa [h]

/-- Every pair of points in `closedMulBall nonnegRealMulMetric ν₀ γ` admits `min ν ϖ` as a common
lower bound inside `closedMulBall nonnegRealMulMetric ν₀ γ`. -/
theorem exists_lower_bound_closedMulBall_nonnegRealMulMetric (ν₀ : Set.Ici (0 : ℝ)) (γ : ℝ) :
    ∀ ν ∈ closedMulBall nonnegRealMulMetric ν₀ γ, ∀ ϖ ∈ closedMulBall nonnegRealMulMetric ν₀ γ,
      ∃ t ∈ closedMulBall nonnegRealMulMetric ν₀ γ, t ≤ ν ∧ t ≤ ϖ := by
  intro ν hν ϖ hϖ
  refine ⟨min ν ϖ, ?_, min_le_left ν ϖ, min_le_right ν ϖ⟩
  rcases min_choice ν ϖ with h | h <;> rwa [h]

end NonnegRealCarrier

/-! ### Piecewise Power Contraction on $[0, 1/3)$ vs. $[1/3, \infty)$ -/

section Example33

/-- Piecewise self-map on `[0, ∞)` sending $\nu \mapsto \nu / 4$ for $\nu < 1/3$ and
$\nu \mapsto \nu - 1/3$ for $\nu \ge 1/3$. -/
noncomputable def example33Map (ν : Set.Ici (0 : ℝ)) : Set.Ici (0 : ℝ) :=
  ⟨if (ν : ℝ) < 1 / 3 then (ν : ℝ) / 4 else (ν : ℝ) - 1 / 3, by
    rw [Set.mem_Ici]; split_ifs <;> linarith [Set.mem_Ici.mp ν.2]⟩

/-- Definitional unfolding of `example33Map`. -/
lemma example33Map_def (ν : Set.Ici (0 : ℝ)) :
    example33Map ν =
      ⟨if (ν : ℝ) < 1 / 3 then (ν : ℝ) / 4 else (ν : ℝ) - 1 / 3, by
        rw [Set.mem_Ici]; split_ifs <;> linarith [Set.mem_Ici.mp ν.2]⟩ := by rfl

/-- Evaluation of `example33Map` on the contractive branch $\nu < 1/3$. -/
lemma example33Map_coe_lt {ν : Set.Ici (0 : ℝ)} (h : (ν : ℝ) < 1 / 3) :
    (example33Map ν : ℝ) = (ν : ℝ) / 4 := by
  rw [example33Map_def]; dsimp only; split_ifs; rfl

/-- Evaluation of `example33Map` on the translation branch $1/3 \le \nu$. -/
lemma example33Map_coe_ge {ν : Set.Ici (0 : ℝ)} (h : 1 / 3 ≤ (ν : ℝ)) :
    (example33Map ν : ℝ) = (ν : ℝ) - 1 / 3 := by
  rw [example33Map_def]; dsimp only; split_ifs with hlt
  · linarith
  · rfl

/-- Zero is a fixed point of `example33Map`. -/
@[simp, grind =]
lemma example33Map_zero : example33Map ⟨0, le_rfl⟩ = ⟨0, le_rfl⟩ := by
  ext; rw [example33Map_coe_lt (by norm_num)]; norm_num

/-- Center-displacement calculation at $\nu_0 = 1/3$, $\gamma = 11/2$, and $\eta = 5/8$:
$(1 - \eta)\gamma = 33/16$ and $G(1/3, F(1/3), F(1/3)) = \exp(2/3) \le (1 - \eta)\gamma$. -/
theorem example33_center_displacement :
    (1 - (5 / 8 : ℝ)) * (11 / 2) = 33 / 16 ∧
      nonnegRealGMetric ⟨1 / 3, by norm_num⟩ (example33Map ⟨1 / 3, by norm_num⟩)
        (example33Map ⟨1 / 3, by norm_num⟩) = Real.exp (2 / 3) ∧
      Real.exp (2 / 3) ≤ (1 - (5 / 8 : ℝ)) * (11 / 2) := by
  have hF : (example33Map ⟨1 / 3, by norm_num⟩ : ℝ) = 0 := by
    rw [example33Map_coe_ge (by norm_num)]; norm_num
  refine ⟨by norm_num, ?_, by linarith [exp_two_thirds_le]⟩
  rw [nonnegRealGMetric_pair_right, hF]; congr 1; norm_num

/-- Regional contraction inequality on $[0, 1/3)$: when $\nu, \varpi, \vartheta < 1/3$,
`example33Map` contracts `nonnegRealGMetric` with exponent $\eta = 5/8$. -/
theorem example33_step1_contraction {ν ϖ ϑ : Set.Ici (0 : ℝ)}
    (hν : (ν : ℝ) < 1 / 3) (hϖ : (ϖ : ℝ) < 1 / 3) (hϑ : (ϑ : ℝ) < 1 / 3) :
    nonnegRealGMetric (example33Map ν) (example33Map ϖ) (example33Map ϑ) ≤
      (nonnegRealGMetric ν ϖ ϑ) ^ (5 / 8 : ℝ) := by
  rw [nonnegRealGMetric_apply, nonnegRealGMetric_apply, example33Map_coe_lt hν,
    example33Map_coe_lt hϖ, example33Map_coe_lt hϑ,
    perimeter_div_const _ _ _ 4 (by norm_num), ← Real.exp_mul]
  exact Real.exp_le_exp.mpr (by linarith [perimeter_nonneg (ν : ℝ) ϖ ϑ])

/-- Regional reverse inequality on $[1/3, \infty)$: when $1/3 \le \nu, \varpi, \vartheta$,
`example33Map` preserves `nonnegRealGMetric`, so $G(\nu, \varpi, \vartheta)^{5/8} \le
G(F\nu, F\varpi, F\vartheta)$. -/
theorem example33_step2_ge {ν ϖ ϑ : Set.Ici (0 : ℝ)}
    (hν : 1 / 3 ≤ (ν : ℝ)) (hϖ : 1 / 3 ≤ (ϖ : ℝ)) (hϑ : 1 / 3 ≤ (ϑ : ℝ)) :
    (nonnegRealGMetric ν ϖ ϑ) ^ (5 / 8 : ℝ) ≤
      nonnegRealGMetric (example33Map ν) (example33Map ϖ) (example33Map ϑ) := by
  rw [nonnegRealGMetric_apply, nonnegRealGMetric_apply, example33Map_coe_ge hν,
    example33Map_coe_ge hϖ, example33Map_coe_ge hϑ,
    perimeter_sub_const _ _ _ (1 / 3), ← Real.exp_mul]
  exact Real.exp_le_exp.mpr (by linarith [perimeter_nonneg (ν : ℝ) ϖ ϑ])

/-- Failure of global contractiveness of `example33Map` on `Set.Ici (0 : ℝ)` at the triple
$(1/3, 1, 1)$. -/
theorem example33_not_global_contraction :
    ¬ nonnegRealGMetric (example33Map ⟨1 / 3, by norm_num⟩)
        (example33Map ⟨1, by norm_num⟩) (example33Map ⟨1, by norm_num⟩) ≤
      (nonnegRealGMetric ⟨1 / 3, by norm_num⟩ ⟨1, by norm_num⟩ ⟨1, by norm_num⟩) ^
        (5 / 8 : ℝ) := by
  have h13 : (example33Map ⟨1 / 3, by norm_num⟩ : ℝ) = 0 := by
    rw [example33Map_coe_ge (by norm_num)]; norm_num
  have h1 : (example33Map ⟨1, by norm_num⟩ : ℝ) = 2 / 3 := by
    rw [example33Map_coe_ge (by norm_num)]; norm_num
  rw [nonnegRealGMetric_pair_right, nonnegRealGMetric_pair_right, h13, h1, ← Real.exp_mul,
    Real.exp_le_exp]; norm_num

/-- `example33Map` is not globally monotone on `Set.Ici (0 : ℝ)`, since $1/4 \le 1/3$ whereas
$F(1/4) = 1/16 > 0 = F(1/3)$. -/
theorem example33_not_global_monotone : ¬ Monotone example33Map := by
  intro hmono
  have hFle : (example33Map ⟨1 / 4, by norm_num⟩ : ℝ) ≤
      (example33Map ⟨1 / 3, by norm_num⟩ : ℝ) :=
    hmono (by change (1 / 4 : ℝ) ≤ 1 / 3; norm_num)
  rw [example33Map_coe_lt (by norm_num), example33Map_coe_ge (by norm_num)] at hFle
  norm_num at hFle

/-- The point $11/2$ does not belong to `closedGBall nonnegRealGMetric ⟨1 / 3, _⟩ (11 / 2)`,
since $G(1/3, 11/2, 11/2) = \exp(31/3) \ge 34/3 > 11/2$. -/
theorem example33_eleven_halves_not_mem_closedGBall :
    (⟨11 / 2, by norm_num⟩ : Set.Ici (0 : ℝ)) ∉
      closedGBall nonnegRealGMetric ⟨1 / 3, by norm_num⟩ (11 / 2) := by
  rw [GMetric.mem_closedMulGBall_iff, nonnegRealGMetric_pair_right]
  change ¬ Real.exp (2 * |(1 / 3 : ℝ) - 11 / 2|) ≤ 11 / 2
  rw [(by norm_num : (2 : ℝ) * |(1 / 3 : ℝ) - 11 / 2| = 31 / 3)]
  linarith [Real.add_one_le_exp (31 / 3)]

/-- Consequently, `closedGBall nonnegRealGMetric ⟨1 / 3, _⟩ (11 / 2)` is strictly smaller than
the interval $[0, 11/2]$. -/
theorem example33_claimed_closedGBall_ne_Icc :
    closedGBall nonnegRealGMetric ⟨1 / 3, by norm_num⟩ (11 / 2) ≠
      {x : Set.Ici (0 : ℝ) | (x : ℝ) ≤ 11 / 2} := by
  intro heq
  have hmem : (⟨11 / 2, by norm_num⟩ : Set.Ici (0 : ℝ)) ∈
      {x : Set.Ici (0 : ℝ) | (x : ℝ) ≤ 11 / 2} := by change (11 / 2 : ℝ) ≤ 11 / 2; norm_num
  rw [← heq] at hmem
  exact example33_eleven_halves_not_mem_closedGBall hmem

private lemma one_mem_claimed_closedGBall :
    (⟨1, by norm_num⟩ : Set.Ici (0 : ℝ)) ∈
      closedGBall nonnegRealGMetric ⟨1 / 3, by norm_num⟩ (11 / 2) := by
  rw [GMetric.mem_closedMulGBall_iff, nonnegRealGMetric_pair_right]
  change Real.exp (2 * |(1 / 3 : ℝ) - 1|) ≤ 11 / 2
  rw [(by norm_num : (2 : ℝ) * |(1 / 3 : ℝ) - 1| = 4 / 3)]
  exact exp_four_thirds_le_eleven_halves

/-- `example33Map` fails the power contraction inequality with $\eta = 5/8$ on a pairwise
comparable triple inside `closedGBall nonnegRealGMetric ⟨1 / 3, _⟩ (11 / 2)` (namely
$\nu = 1/3$, $\varpi = \vartheta = 1$). -/
theorem example33_not_contraction_on_claimed_ball :
    ∃ ν ∈ closedGBall nonnegRealGMetric ⟨1 / 3, by norm_num⟩ (11 / 2),
      ∃ ϖ ∈ closedGBall nonnegRealGMetric ⟨1 / 3, by norm_num⟩ (11 / 2),
      ∃ ϑ ∈ closedGBall nonnegRealGMetric ⟨1 / 3, by norm_num⟩ (11 / 2),
      PairwiseComparableTriple ν ϖ ϑ ∧
        ¬ nonnegRealGMetric (example33Map ν) (example33Map ϖ) (example33Map ϑ) ≤
          (nonnegRealGMetric ν ϖ ϑ) ^ (5 / 8 : ℝ) :=
  ⟨⟨1 / 3, by norm_num⟩,
    GMetric.center_mem_closedMulGBall isMultiplicativeGMetric_nonnegRealGMetric (by norm_num),
    ⟨1, by norm_num⟩, one_mem_claimed_closedGBall, ⟨1, by norm_num⟩, one_mem_claimed_closedGBall,
    pairwiseComparableTriple_nonnegReal _ _ _, example33_not_global_contraction⟩

/-- Repaired closed $G_{\mathcal{M}}$-ball characterization: for $\nu_0 = 1/12$ and
$\gamma = \exp(1/3)$, `closedGBall nonnegRealGMetric ν₀ γ` equals $[0, 1/4] \subset [0, 1/3)$. -/
theorem example33_repaired_closedGBall_eq :
    closedGBall nonnegRealGMetric ⟨1 / 12, by norm_num⟩ (Real.exp (1 / 3)) =
      {x : Set.Ici (0 : ℝ) | (x : ℝ) ≤ 1 / 4} := by
  ext x
  rw [GMetric.mem_closedMulGBall_iff, nonnegRealGMetric_pair_right, Real.exp_le_exp]
  change 2 * |(1 / 12 : ℝ) - (x : ℝ)| ≤ 1 / 3 ↔ (x : ℝ) ≤ 1 / 4
  have hx0 : (0 : ℝ) ≤ (x : ℝ) := x.2
  refine ⟨fun h ↦ by linarith [(abs_le.mp (by linarith : |(1 / 12 : ℝ) - x| ≤ 1 / 6)).1],
    fun h ↦ ?_⟩
  have habs : |(1 / 12 : ℝ) - (x : ℝ)| ≤ 1 / 6 := abs_le.mpr ⟨by linarith, by linarith⟩
  linarith

/-- `example33Map` is monotone on the repaired closed ball $[0, 1/4]$, even though it is not
globally monotone on $[0, \infty)$. -/
theorem example33_repaired_monotoneOn :
    MonotoneOn example33Map
      (closedGBall nonnegRealGMetric ⟨1 / 12, by norm_num⟩ (Real.exp (1 / 3))) := by
  rw [example33_repaired_closedGBall_eq]
  intro x hx y hy hxy
  change (example33Map x : ℝ) ≤ (example33Map y : ℝ)
  rw [example33Map_coe_lt (by linarith [Set.mem_ofPred.mp hx]),
    example33Map_coe_lt (by linarith [Set.mem_ofPred.mp hy])]
  linarith [Subtype.coe_le_coe.mpr hxy]

/-- Repaired closed-ball $m$-th root contraction witness for `example33Map`: for every $m > 0$,
with $\nu_0 = 1/12$, $\gamma = \exp(1/3)$, and $\eta = 5/8$, all ordered closed-ball hypotheses
hold jointly, establishing $0$ as the unique fixed point in the closed ball while `example33Map`
fails global $m$-th root contractiveness on `Set.Ici (0 : ℝ)`. -/
theorem example33_repaired_fixedPt {m : ℕ} (hm : 0 < m) :
    let ν₀ : Set.Ici (0 : ℝ) := ⟨1 / 12, by norm_num⟩
    let γ : ℝ := Real.exp (1 / 3)
    (⟨0, le_rfl⟩ : Set.Ici (0 : ℝ)) ∈ closedGBall nonnegRealGMetric ν₀ γ ∧
      Function.IsFixedPt example33Map ⟨0, le_rfl⟩ ∧
      (∀ ϖ ∈ closedGBall nonnegRealGMetric ν₀ γ,
        Function.IsFixedPt example33Map ϖ → ϖ = ⟨0, le_rfl⟩) ∧
      ¬ (∀ ν ϖ ϑ : Set.Ici (0 : ℝ),
        mthRoot m (nonnegRealGMetric (example33Map ν) (example33Map ϖ) (example33Map ϑ)) ≤
          (mthRoot m (nonnegRealGMetric ν ϖ ϑ)) ^ (5 / 8 : ℝ)) := by
  intro ν₀ γ
  have hF0_le : example33Map ν₀ ≤ ν₀ := by
    change (example33Map ν₀ : ℝ) ≤ (1 / 12 : ℝ)
    rw [example33Map_coe_lt (by norm_num)]; norm_num
  have hcontr : ∀ ν ∈ closedGBall nonnegRealGMetric ν₀ γ,
      ∀ ϖ ∈ closedGBall nonnegRealGMetric ν₀ γ,
      ∀ ϑ ∈ closedGBall nonnegRealGMetric ν₀ γ, PairwiseComparableTriple ν ϖ ϑ →
      mthRoot m (nonnegRealGMetric (example33Map ν) (example33Map ϖ) (example33Map ϑ)) ≤
        (mthRoot m (nonnegRealGMetric ν ϖ ϑ)) ^ (5 / 8 : ℝ) := by
    rw [example33_repaired_closedGBall_eq]
    intro ν hν ϖ hϖ ϑ hϑ _
    exact (mthRoot_le_rpow_iff hm (isMultiplicativeGMetric_nonnegRealGMetric.nonneg _ _ _)
      (isMultiplicativeGMetric_nonnegRealGMetric.nonneg _ _ _)).mpr
      (example33_step1_contraction (by linarith [Set.mem_ofPred.mp hν])
        (by linarith [Set.mem_ofPred.mp hϖ]) (by linarith [Set.mem_ofPred.mp hϑ]))
  have hball : nonnegRealGMetric ν₀ (example33Map ν₀) (example33Map ν₀) ≤
      γ ^ (1 - (5 / 8 : ℝ)) := by
    rw [nonnegRealGMetric_pair_right, example33Map_coe_lt (by norm_num), ← Real.exp_mul]
    exact Real.exp_le_exp.mpr (by norm_num)
  rcases existsUnique_fixedPt_closedGBall_of_ordered_rootContraction
    isMultiplicativeGMetric_nonnegRealGMetric isGComplete_nonnegRealGMetric hm
    (by norm_num : (0 : ℝ) ≤ 5 / 8) (by norm_num : (5 / 8 : ℝ) < 1)
    (Real.one_le_exp (by norm_num)) example33_repaired_monotoneOn hF0_le hcontr hball
    (fun _ _ _ hanti hconv n ↦ antitone_lower_bound_nonnegRealGMetric hanti hconv n)
    (exists_lower_bound_closedGBall_nonnegRealGMetric ν₀ γ) with ⟨νStar, _, _, _, huniq⟩
  have hzero_mem : (⟨0, le_rfl⟩ : Set.Ici (0 : ℝ)) ∈ closedGBall nonnegRealGMetric ν₀ γ := by
    rw [example33_repaired_closedGBall_eq]; change (0 : ℝ) ≤ 1 / 4; norm_num
  have hzero_eq : (⟨0, le_rfl⟩ : Set.Ici (0 : ℝ)) = νStar := huniq _ hzero_mem example33Map_zero
  refine ⟨hzero_mem, example33Map_zero,
    fun ϖ hϖ hϖ_fix ↦ (huniq ϖ hϖ hϖ_fix).trans hzero_eq.symm, fun hglob ↦ ?_⟩
  exact example33_not_global_contraction ((mthRoot_le_rpow_iff hm
    (isMultiplicativeGMetric_nonnegRealGMetric.nonneg _ _ _)
    (isMultiplicativeGMetric_nonnegRealGMetric.nonneg _ _ _)).mp
    (hglob ⟨1 / 3, by norm_num⟩ ⟨1, by norm_num⟩ ⟨1, by norm_num⟩))

/-- Repaired closed-ball power contraction ($m = 1$) witness for `example33Map`, invoking
`existsUnique_fixedPt_closedGBall_of_contraction` directly. -/
theorem example33_repaired_contraction_fixedPt :
    let ν₀ : Set.Ici (0 : ℝ) := ⟨1 / 12, by norm_num⟩
    let γ : ℝ := Real.exp (1 / 3)
    (⟨0, le_rfl⟩ : Set.Ici (0 : ℝ)) ∈ closedGBall nonnegRealGMetric ν₀ γ ∧
      Function.IsFixedPt example33Map ⟨0, le_rfl⟩ ∧
      (∀ ϖ ∈ closedGBall nonnegRealGMetric ν₀ γ,
        Function.IsFixedPt example33Map ϖ → ϖ = ⟨0, le_rfl⟩) ∧
      ¬ (∀ ν ϖ ϑ : Set.Ici (0 : ℝ),
        nonnegRealGMetric (example33Map ν) (example33Map ϖ) (example33Map ϑ) ≤
          (nonnegRealGMetric ν ϖ ϑ) ^ (5 / 8 : ℝ)) := by
  intro ν₀ γ
  have hcontr : ∀ ν ∈ closedGBall nonnegRealGMetric ν₀ γ,
      ∀ ϖ ∈ closedGBall nonnegRealGMetric ν₀ γ,
      ∀ ϑ ∈ closedGBall nonnegRealGMetric ν₀ γ,
      nonnegRealGMetric (example33Map ν) (example33Map ϖ) (example33Map ϑ) ≤
        (nonnegRealGMetric ν ϖ ϑ) ^ (5 / 8 : ℝ) := by
    rw [example33_repaired_closedGBall_eq]
    intro ν hν ϖ hϖ ϑ hϑ
    exact example33_step1_contraction (by linarith [Set.mem_ofPred.mp hν])
      (by linarith [Set.mem_ofPred.mp hϖ]) (by linarith [Set.mem_ofPred.mp hϑ])
  have hball : nonnegRealGMetric ν₀ (example33Map ν₀) (example33Map ν₀) ≤
      γ ^ (1 - (5 / 8 : ℝ)) := by
    rw [nonnegRealGMetric_pair_right, example33Map_coe_lt (by norm_num), ← Real.exp_mul]
    exact Real.exp_le_exp.mpr (by norm_num)
  rcases existsUnique_fixedPt_closedGBall_of_contraction
    isMultiplicativeGMetric_nonnegRealGMetric isGComplete_nonnegRealGMetric
    (by norm_num : (0 : ℝ) ≤ 5 / 8) (by norm_num : (5 / 8 : ℝ) < 1)
    (Real.one_le_exp (by norm_num)) hcontr hball with ⟨νStar, _, _, _, huniq⟩
  have hzero_mem : (⟨0, le_rfl⟩ : Set.Ici (0 : ℝ)) ∈ closedGBall nonnegRealGMetric ν₀ γ := by
    rw [example33_repaired_closedGBall_eq]; change (0 : ℝ) ≤ 1 / 4; norm_num
  have hzero_eq : (⟨0, le_rfl⟩ : Set.Ici (0 : ℝ)) = νStar := huniq _ hzero_mem example33Map_zero
  exact ⟨hzero_mem, example33Map_zero,
    fun ϖ hϖ hϖ_fix ↦ (huniq ϖ hϖ hϖ_fix).trans hzero_eq.symm, fun hglob ↦
      example33_not_global_contraction
        (hglob ⟨1 / 3, by norm_num⟩ ⟨1, by norm_num⟩ ⟨1, by norm_num⟩)⟩

/-- Closed multiplicative metric ball characterization for `nonnegRealMulMetric` at
$\nu_0 = 1/12$ and $\gamma = \exp(1/6)$: `closedMulBall nonnegRealMulMetric ν₀ γ` equals
$[0, 1/4]$. -/
theorem example33_repaired_closedMulBall_eq :
    closedMulBall nonnegRealMulMetric ⟨1 / 12, by norm_num⟩ (Real.exp (1 / 6)) =
      {x : Set.Ici (0 : ℝ) | (x : ℝ) ≤ 1 / 4} := by
  ext x
  rw [Metric.mem_closedMulBall_iff, nonnegRealMulMetric_apply, Real.exp_le_exp]
  change |(1 / 12 : ℝ) - (x : ℝ)| ≤ 1 / 6 ↔ (x : ℝ) ≤ 1 / 4
  have hx0 : (0 : ℝ) ≤ (x : ℝ) := x.2
  exact ⟨fun h ↦ by linarith [(abs_le.mp h).1], fun h ↦ abs_le.mpr ⟨by linarith, by linarith⟩⟩

/-- Intended-domain non-vacuity witness for ordered closed multiplicative metric ball $m$-th root
and power contractions: for every $m > 0$, with $\nu_0 = 1/12$, $\gamma = \exp(1/6)$, and
$\eta = 5/8$, `example33Map` admits $0$ as its unique fixed point in
`closedMulBall nonnegRealMulMetric ν₀ γ` while failing global contractiveness on
`Set.Ici (0 : ℝ)`. -/
theorem example33_repaired_mulBall_fixedPt {m : ℕ} (hm : 0 < m) :
    let ν₀ : Set.Ici (0 : ℝ) := ⟨1 / 12, by norm_num⟩
    let γ : ℝ := Real.exp (1 / 6)
    (⟨0, le_rfl⟩ : Set.Ici (0 : ℝ)) ∈ closedMulBall nonnegRealMulMetric ν₀ γ ∧
      Function.IsFixedPt example33Map ⟨0, le_rfl⟩ ∧
      (∀ ϖ ∈ closedMulBall nonnegRealMulMetric ν₀ γ,
        Function.IsFixedPt example33Map ϖ → ϖ = ⟨0, le_rfl⟩) ∧
      ¬ (∀ ν ϖ : Set.Ici (0 : ℝ),
        mthRoot m (nonnegRealMulMetric (example33Map ν) (example33Map ϖ)) ≤
          (mthRoot m (nonnegRealMulMetric ν ϖ)) ^ (5 / 8 : ℝ)) := by
  intro ν₀ γ
  have hmono : MonotoneOn example33Map (closedMulBall nonnegRealMulMetric ν₀ γ) := by
    rw [example33_repaired_closedMulBall_eq, ← example33_repaired_closedGBall_eq]
    exact example33_repaired_monotoneOn
  have hF0_le : example33Map ν₀ ≤ ν₀ := by
    change (example33Map ν₀ : ℝ) ≤ (1 / 12 : ℝ)
    rw [example33Map_coe_lt (by norm_num)]; norm_num
  have hcontr : ∀ ν ∈ closedMulBall nonnegRealMulMetric ν₀ γ,
      ∀ ϖ ∈ closedMulBall nonnegRealMulMetric ν₀ γ, AreComparable ν ϖ →
      mthRoot m (nonnegRealMulMetric (example33Map ν) (example33Map ϖ)) ≤
        (mthRoot m (nonnegRealMulMetric ν ϖ)) ^ (5 / 8 : ℝ) := by
    rw [example33_repaired_closedMulBall_eq]
    intro ν hν ϖ hϖ _
    refine (mthRoot_le_rpow_iff hm (isMultiplicativeMetric_nonnegRealMulMetric.nonneg _ _)
      (isMultiplicativeMetric_nonnegRealMulMetric.nonneg _ _)).mpr ?_
    rw [nonnegRealMulMetric_apply, nonnegRealMulMetric_apply,
      example33Map_coe_lt (by linarith [Set.mem_ofPred.mp hν]),
      example33Map_coe_lt (by linarith [Set.mem_ofPred.mp hϖ]), ← Real.exp_mul]
    have hdiv : |(ν : ℝ) / 4 - (ϖ : ℝ) / 4| = |(ν : ℝ) - ϖ| / 4 := by
      rw [← sub_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    rw [hdiv, Real.exp_le_exp]; linarith [abs_nonneg ((ν : ℝ) - ϖ)]
  have hball : nonnegRealMulMetric ν₀ (example33Map ν₀) ≤ γ ^ (1 - (5 / 8 : ℝ)) := by
    rw [nonnegRealMulMetric_apply, example33Map_coe_lt (by norm_num), ← Real.exp_mul]
    exact Real.exp_le_exp.mpr (by norm_num)
  rcases existsUnique_fixedPt_closedMulBall_of_ordered_rootContraction
    isMultiplicativeMetric_nonnegRealMulMetric isMulComplete_nonnegRealMulMetric hm
    (by norm_num : (0 : ℝ) ≤ 5 / 8) (by norm_num : (5 / 8 : ℝ) < 1)
    (Real.one_le_exp (by norm_num)) hmono hF0_le hcontr hball
    (fun _ _ _ hanti hconv n ↦ antitone_lower_bound_nonnegRealMulMetric hanti hconv n)
    (exists_lower_bound_closedMulBall_nonnegRealMulMetric ν₀ γ) with ⟨νStar, _, _, _, huniq⟩
  have hzero_mem : (⟨0, le_rfl⟩ : Set.Ici (0 : ℝ)) ∈ closedMulBall nonnegRealMulMetric ν₀ γ := by
    rw [example33_repaired_closedMulBall_eq]; change (0 : ℝ) ≤ 1 / 4; norm_num
  have hzero_eq : (⟨0, le_rfl⟩ : Set.Ici (0 : ℝ)) = νStar := huniq _ hzero_mem example33Map_zero
  refine ⟨hzero_mem, example33Map_zero,
    fun ϖ hϖ hϖ_fix ↦ (huniq ϖ hϖ hϖ_fix).trans hzero_eq.symm, fun hglob ↦ ?_⟩
  have hbad := (mthRoot_le_rpow_iff hm (isMultiplicativeMetric_nonnegRealMulMetric.nonneg _ _)
    (isMultiplicativeMetric_nonnegRealMulMetric.nonneg _ _)).mp
    (hglob ⟨1 / 3, by norm_num⟩ ⟨1, by norm_num⟩)
  rw [nonnegRealMulMetric_apply, nonnegRealMulMetric_apply, example33Map_coe_ge (by norm_num),
    example33Map_coe_ge (by norm_num), ← Real.exp_mul, Real.exp_le_exp] at hbad
  norm_num at hbad

end Example33

/-! ### Piecewise Generalized $\Delta$-Implicit Contraction on $[0, 1/2)$ vs. $[1/2, \infty)$ -/

section Example37

/-- Piecewise self-map on `[0, ∞)` sending $\nu \mapsto \nu / 2$ for $\nu < 1/2$ and
$\nu \mapsto \nu - 1/4$ for $\nu \ge 1/2$. -/
noncomputable def example37Map (ν : Set.Ici (0 : ℝ)) : Set.Ici (0 : ℝ) :=
  ⟨if (ν : ℝ) < 1 / 2 then (ν : ℝ) / 2 else (ν : ℝ) - 1 / 4, by
    rw [Set.mem_Ici]; split_ifs <;> linarith [Set.mem_Ici.mp ν.2]⟩

/-- Definitional unfolding of `example37Map`. -/
lemma example37Map_def (ν : Set.Ici (0 : ℝ)) :
    example37Map ν =
      ⟨if (ν : ℝ) < 1 / 2 then (ν : ℝ) / 2 else (ν : ℝ) - 1 / 4, by
        rw [Set.mem_Ici]; split_ifs <;> linarith [Set.mem_Ici.mp ν.2]⟩ := by rfl

/-- Evaluation of `example37Map` on the contractive branch $\nu < 1/2$. -/
lemma example37Map_coe_lt {ν : Set.Ici (0 : ℝ)} (h : (ν : ℝ) < 1 / 2) :
    (example37Map ν : ℝ) = (ν : ℝ) / 2 := by
  rw [example37Map_def]; dsimp only; split_ifs; rfl

/-- Evaluation of `example37Map` on the translation branch $1/2 \le \nu$. -/
lemma example37Map_coe_ge {ν : Set.Ici (0 : ℝ)} (h : 1 / 2 ≤ (ν : ℝ)) :
    (example37Map ν : ℝ) = (ν : ℝ) - 1 / 4 := by
  rw [example37Map_def]; dsimp only; split_ifs with hlt
  · linarith
  · rfl

/-- Zero is a fixed point of `example37Map`. -/
@[simp, grind =]
lemma example37Map_zero : example37Map ⟨0, le_rfl⟩ = ⟨0, le_rfl⟩ := by
  ext; rw [example37Map_coe_lt (by norm_num)]; norm_num

/-- Center-displacement calculation for `example37Map` at $\nu_0 = 1/3$, $\gamma = 11/2$, and
$\eta = 5/8$: $(1 - \eta)\gamma = 33/16$ and
$G(1/3, F(1/3), F(1/3)) = \exp(1/3) \le (1 - \eta)\gamma$. -/
theorem example37_center_displacement :
    (1 - (5 / 8 : ℝ)) * (11 / 2) = 33 / 16 ∧
      nonnegRealGMetric ⟨1 / 3, by norm_num⟩ (example37Map ⟨1 / 3, by norm_num⟩)
        (example37Map ⟨1 / 3, by norm_num⟩) = Real.exp (1 / 3) ∧
      Real.exp (1 / 3) ≤ (1 - (5 / 8 : ℝ)) * (11 / 2) := by
  have hF : (example37Map ⟨1 / 3, by norm_num⟩ : ℝ) = 1 / 6 := by
    rw [example37Map_coe_lt (by norm_num)]; norm_num
  refine ⟨by norm_num, ?_, by linarith [exp_one_third_le_three_halves]⟩
  rw [nonnegRealGMetric_pair_right, hF]; congr 1; norm_num

/-- Regional $\Delta$-implicit contraction inequality on $[0, 1/2)$: for every $m > 0$ and all
$\nu, \varpi, \vartheta < 1/2$, `example37Map` satisfies the generalized $\Delta$-implicit bound
with $\eta = 5/8$. -/
theorem example37_step1_deltaImplicit {m : ℕ} (hm : 0 < m) {ν ϖ ϑ : Set.Ici (0 : ℝ)}
    (hν : (ν : ℝ) < 1 / 2) (hϖ : (ϖ : ℝ) < 1 / 2) (hϑ : (ϑ : ℝ) < 1 / 2) :
    mthRoot m (nonnegRealGMetric (example37Map ν) (example37Map ϖ) (example37Map ϑ)) ≤
      deltaImplicitBound nonnegRealGMetric example37Map m (5 / 8) ν ϖ ϑ := by
  have hpow : nonnegRealGMetric (example37Map ν) (example37Map ϖ) (example37Map ϑ) ≤
      (nonnegRealGMetric ν ϖ ϑ) ^ (5 / 8 : ℝ) := by
    rw [nonnegRealGMetric_apply, nonnegRealGMetric_apply, example37Map_coe_lt hν,
      example37Map_coe_lt hϖ, example37Map_coe_lt hϑ,
      perimeter_div_const _ _ _ 2 (by norm_num), ← Real.exp_mul]
    exact Real.exp_le_exp.mpr (by linarith [perimeter_nonneg (ν : ℝ) ϖ ϑ])
  exact ((mthRoot_le_rpow_iff hm (isMultiplicativeGMetric_nonnegRealGMetric.nonneg _ _ _)
    (isMultiplicativeGMetric_nonnegRealGMetric.nonneg _ _ _)).mpr hpow).trans
    (rpow_mthRoot_le_deltaImplicitBound isMultiplicativeGMetric_nonnegRealGMetric
      example37Map m (by norm_num) ν ϖ ϑ)

/-- Regional reverse inequality on $[1/2, \infty)$: for every $m \in \mathbb{N}$ and
$1/2 \le \nu, \varpi, \vartheta$, $(\sqrt[m]{G(\nu, \varpi, \vartheta)})^{5/8} \le
\sqrt[m]{G(F\nu, F\varpi, F\vartheta)}$. -/
theorem example37_step2_ge (m : ℕ) {ν ϖ ϑ : Set.Ici (0 : ℝ)}
    (hν : 1 / 2 ≤ (ν : ℝ)) (hϖ : 1 / 2 ≤ (ϖ : ℝ)) (hϑ : 1 / 2 ≤ (ϑ : ℝ)) :
    (mthRoot m (nonnegRealGMetric ν ϖ ϑ)) ^ (5 / 8 : ℝ) ≤
      mthRoot m (nonnegRealGMetric (example37Map ν) (example37Map ϖ) (example37Map ϑ)) := by
  have hpow : (nonnegRealGMetric ν ϖ ϑ) ^ (5 / 8 : ℝ) ≤
      nonnegRealGMetric (example37Map ν) (example37Map ϖ) (example37Map ϑ) := by
    rw [nonnegRealGMetric_apply, nonnegRealGMetric_apply, example37Map_coe_ge hν,
      example37Map_coe_ge hϖ, example37Map_coe_ge hϑ,
      perimeter_sub_const _ _ _ (1 / 4), ← Real.exp_mul]
    exact Real.exp_le_exp.mpr (by linarith [perimeter_nonneg (ν : ℝ) ϖ ϑ])
  have hy0 : 0 ≤ nonnegRealGMetric ν ϖ ϑ := isMultiplicativeGMetric_nonnegRealGMetric.nonneg ν ϖ ϑ
  calc
    (mthRoot m (nonnegRealGMetric ν ϖ ϑ)) ^ (5 / 8 : ℝ)
      = ((nonnegRealGMetric ν ϖ ϑ) ^ (5 / 8 : ℝ)) ^ (1 / (m : ℝ)) := by
        rw [mthRoot_apply, ← Real.rpow_mul hy0, mul_comm, Real.rpow_mul hy0]
    _ ≤ (nonnegRealGMetric (example37Map ν) (example37Map ϖ) (example37Map ϑ)) ^ (1 / (m : ℝ)) :=
        Real.rpow_le_rpow (Real.rpow_nonneg hy0 _) hpow (by positivity)
    _ = mthRoot m (nonnegRealGMetric (example37Map ν) (example37Map ϖ) (example37Map ϑ)) :=
        (mthRoot_apply m _).symm

/-- Failure of the generalized $\Delta$-implicit contraction inequality for `example37Map` at the
triple $(1/2, 1, 1)$ for every $m > 0$. -/
theorem example37_not_global_deltaImplicit {m : ℕ} (hm : 0 < m) :
    ¬ mthRoot m (nonnegRealGMetric (example37Map ⟨1 / 2, by norm_num⟩)
        (example37Map ⟨1, by norm_num⟩) (example37Map ⟨1, by norm_num⟩)) ≤
      deltaImplicitBound nonnegRealGMetric example37Map m (5 / 8)
        ⟨1 / 2, by norm_num⟩ ⟨1, by norm_num⟩ ⟨1, by norm_num⟩ := by
  let ν : Set.Ici (0 : ℝ) := ⟨1 / 2, by norm_num⟩
  let ϖ : Set.Ici (0 : ℝ) := ⟨1, by norm_num⟩
  have hFν : (example37Map ν : ℝ) = 1 / 4 := by rw [example37Map_coe_ge (by norm_num)]; norm_num
  have hFϖ : (example37Map ϖ : ℝ) = 3 / 4 := by rw [example37Map_coe_ge (by norm_num)]; norm_num
  have hGF : nonnegRealGMetric (example37Map ν) (example37Map ϖ) (example37Map ϖ) = Real.exp 1 := by
    rw [nonnegRealGMetric_pair_right, hFν, hFϖ]; congr 1; norm_num
  have ht1 : nonnegRealGMetric ν ϖ ϖ = Real.exp 1 := by
    rw [nonnegRealGMetric_pair_right]; congr 1; norm_num
  have ht2 : nonnegRealGMetric ν (example37Map ν) (example37Map ν) = Real.exp (1 / 2) := by
    rw [nonnegRealGMetric_pair_right, hFν]; congr 1; norm_num
  have ht3 : nonnegRealGMetric ϖ (example37Map ϖ) (example37Map ϖ) = Real.exp (1 / 2) := by
    rw [nonnegRealGMetric_pair_right, hFϖ]; congr 1; norm_num
  have ht4 : nonnegRealGMetric ν (example37Map ϖ) (example37Map ϖ) = Real.exp (1 / 2) := by
    rw [nonnegRealGMetric_pair_right, hFϖ]; congr 1; norm_num
  let r : ℝ := mthRoot m (Real.exp 1)
  have hmono_root : ∀ {x : ℝ}, 0 ≤ x → x ≤ Real.exp 1 → mthRoot m x ≤ r := fun hx hxe ↦ by
    dsimp only [r]; rw [mthRoot_apply, mthRoot_apply]
    exact Real.rpow_le_rpow hx hxe (by positivity)
  have hexp_half : Real.exp (1 / 2) ≤ Real.exp 1 := Real.exp_le_exp.mpr (by norm_num)
  have hb5 : mthRoot m (min (nonnegRealGMetric ϖ (example37Map ν) (example37Map ν))
      (nonnegRealGMetric ν ϖ ϖ)) ≤ r :=
    hmono_root (le_min (isMultiplicativeGMetric_nonnegRealGMetric.nonneg _ _ _)
      (isMultiplicativeGMetric_nonnegRealGMetric.nonneg _ _ _)) ((min_le_right _ _).trans ht1.le)
  have hmax_le : max (max (max (max (mthRoot m (nonnegRealGMetric ν ϖ ϖ))
      (mthRoot m (nonnegRealGMetric ν (example37Map ν) (example37Map ν))))
      (mthRoot m (nonnegRealGMetric ϖ (example37Map ϖ) (example37Map ϖ))))
      (mthRoot m (nonnegRealGMetric ν (example37Map ϖ) (example37Map ϖ))))
      (mthRoot m (min (nonnegRealGMetric ϖ (example37Map ν) (example37Map ν))
        (nonnegRealGMetric ν ϖ ϖ))) ≤ r :=
    max_le (max_le (max_le (max_le (by rw [ht1])
      (by rw [ht2]; exact hmono_root (Real.exp_pos _).le hexp_half))
      (by rw [ht3]; exact hmono_root (Real.exp_pos _).le hexp_half))
      (by rw [ht4]; exact hmono_root (Real.exp_pos _).le hexp_half)) hb5
  have hdelta_le : deltaImplicitBound nonnegRealGMetric example37Map m (5 / 8) ν ϖ ϖ ≤
      r ^ (5 / 8 : ℝ) := by
    rw [deltaImplicitBound_apply]
    refine Real.rpow_le_rpow ?_ hmax_le (by norm_num)
    exact (mthRoot_nonneg (isMultiplicativeGMetric_nonnegRealGMetric.nonneg _ _ _)).trans
      ((((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans
        (le_max_left _ _))
  have hr_gt_one : 1 < r := by
    dsimp only [r]; rw [mthRoot_apply]
    exact Real.one_lt_rpow (Real.one_lt_exp_iff.mpr zero_lt_one)
      (one_div_pos.mpr (Nat.cast_pos.mpr hm))
  have hrpow_lt : r ^ (5 / 8 : ℝ) < r := by
    simpa only [Real.rpow_one] using
      Real.rpow_lt_rpow_of_exponent_lt hr_gt_one (by norm_num : (5 / 8 : ℝ) < 1)
  intro hle
  change mthRoot m (nonnegRealGMetric (example37Map ν) (example37Map ϖ) (example37Map ϖ)) ≤
    deltaImplicitBound nonnegRealGMetric example37Map m (5 / 8) ν ϖ ϖ at hle
  rw [hGF] at hle; exact (hle.trans hdelta_le).not_gt hrpow_lt

/-- `example37Map` fails the generalized $\Delta$-implicit contraction inequality with $\eta = 5/8$
on a pairwise comparable triple inside `closedGBall nonnegRealGMetric ⟨1 / 3, _⟩ (11 / 2)` (namely
$\nu = 1/2$, $\varpi = \vartheta = 1$). -/
theorem example37_not_deltaImplicit_on_claimed_ball {m : ℕ} (hm : 0 < m) :
    ∃ ν ∈ closedGBall nonnegRealGMetric ⟨1 / 3, by norm_num⟩ (11 / 2),
      ∃ ϖ ∈ closedGBall nonnegRealGMetric ⟨1 / 3, by norm_num⟩ (11 / 2),
      ∃ ϑ ∈ closedGBall nonnegRealGMetric ⟨1 / 3, by norm_num⟩ (11 / 2),
      PairwiseComparableTriple ν ϖ ϑ ∧
        ¬ mthRoot m (nonnegRealGMetric (example37Map ν) (example37Map ϖ) (example37Map ϑ)) ≤
          deltaImplicitBound nonnegRealGMetric example37Map m (5 / 8) ν ϖ ϑ := by
  have hhalf_mem : (⟨1 / 2, by norm_num⟩ : Set.Ici (0 : ℝ)) ∈
      closedGBall nonnegRealGMetric ⟨1 / 3, by norm_num⟩ (11 / 2) := by
    rw [GMetric.mem_closedMulGBall_iff, nonnegRealGMetric_pair_right]
    change Real.exp (2 * |(1 / 3 : ℝ) - 1 / 2|) ≤ 11 / 2
    rw [(by norm_num : (2 : ℝ) * |(1 / 3 : ℝ) - 1 / 2| = 1 / 3)]
    linarith [exp_one_third_le_three_halves]
  exact ⟨⟨1 / 2, by norm_num⟩, hhalf_mem, ⟨1, by norm_num⟩, one_mem_claimed_closedGBall,
    ⟨1, by norm_num⟩, one_mem_claimed_closedGBall, pairwiseComparableTriple_nonnegReal _ _ _,
    example37_not_global_deltaImplicit hm⟩

/-- Repaired closed $G_{\mathcal{M}}$-ball characterization for `example37Map`: for
$\nu_0 = 1/8$ and $\gamma = \exp(1/2)$, `closedGBall nonnegRealGMetric ν₀ γ` equals
$[0, 3/8] \subset [0, 1/2)$. -/
theorem example37_repaired_closedGBall_eq :
    closedGBall nonnegRealGMetric ⟨1 / 8, by norm_num⟩ (Real.exp (1 / 2)) =
      {x : Set.Ici (0 : ℝ) | (x : ℝ) ≤ 3 / 8} := by
  ext x
  rw [GMetric.mem_closedMulGBall_iff, nonnegRealGMetric_pair_right, Real.exp_le_exp]
  change 2 * |(1 / 8 : ℝ) - (x : ℝ)| ≤ 1 / 2 ↔ (x : ℝ) ≤ 3 / 8
  have hx0 : (0 : ℝ) ≤ (x : ℝ) := x.2
  refine ⟨fun h ↦ by linarith [(abs_le.mp (by linarith : |(1 / 8 : ℝ) - x| ≤ 1 / 4)).1],
    fun h ↦ ?_⟩
  have habs : |(1 / 8 : ℝ) - (x : ℝ)| ≤ 1 / 4 := abs_le.mpr ⟨by linarith, by linarith⟩
  linarith

/-- `example37Map` is monotone on the repaired closed ball $[0, 3/8]$. -/
theorem example37_repaired_monotoneOn :
    MonotoneOn example37Map
      (closedGBall nonnegRealGMetric ⟨1 / 8, by norm_num⟩ (Real.exp (1 / 2))) := by
  rw [example37_repaired_closedGBall_eq]
  intro x hx y hy hxy
  change (example37Map x : ℝ) ≤ (example37Map y : ℝ)
  rw [example37Map_coe_lt (by linarith [Set.mem_ofPred.mp hx]),
    example37Map_coe_lt (by linarith [Set.mem_ofPred.mp hy])]
  linarith [Subtype.coe_le_coe.mpr hxy]

/-- Repaired closed-ball generalized $\Delta$-implicit witness for `example37Map`: for every
$m > 0$, with $\nu_0 = 1/8$, $\gamma = \exp(1/2)$, and $\eta = 5/8$, invoking
`existsUnique_fixedPt_closedGBall_of_deltaImplicit` establishes $0$ as the unique fixed point in
`closedGBall nonnegRealGMetric ν₀ γ`, while `example37Map` is neither a global $m$-th root
contraction nor a global $\Delta$-implicit contraction on `Set.Ici (0 : ℝ)`. -/
theorem example37_repaired_fixedPt {m : ℕ} (hm : 0 < m) :
    let ν₀ : Set.Ici (0 : ℝ) := ⟨1 / 8, by norm_num⟩
    let γ : ℝ := Real.exp (1 / 2)
    MonotoneOn example37Map (closedGBall nonnegRealGMetric ν₀ γ) ∧
      example37Map ν₀ ≤ ν₀ ∧
      (⟨0, le_rfl⟩ : Set.Ici (0 : ℝ)) ∈ closedGBall nonnegRealGMetric ν₀ γ ∧
      Function.IsFixedPt example37Map ⟨0, le_rfl⟩ ∧
      (∀ ϖ ∈ closedGBall nonnegRealGMetric ν₀ γ,
        Function.IsFixedPt example37Map ϖ → ϖ = ⟨0, le_rfl⟩) ∧
      ¬ (∀ ν ϖ ϑ : Set.Ici (0 : ℝ),
        mthRoot m (nonnegRealGMetric (example37Map ν) (example37Map ϖ) (example37Map ϑ)) ≤
          (mthRoot m (nonnegRealGMetric ν ϖ ϑ)) ^ (5 / 8 : ℝ)) ∧
      ¬ (∀ ν ϖ ϑ : Set.Ici (0 : ℝ),
        mthRoot m (nonnegRealGMetric (example37Map ν) (example37Map ϖ) (example37Map ϑ)) ≤
          deltaImplicitBound nonnegRealGMetric example37Map m (5 / 8) ν ϖ ϑ) := by
  intro ν₀ γ
  have hF0_le : example37Map ν₀ ≤ ν₀ := by
    change (example37Map ν₀ : ℝ) ≤ (1 / 8 : ℝ)
    rw [example37Map_coe_lt (by norm_num)]; norm_num
  have hcontr : ∀ ν ∈ closedGBall nonnegRealGMetric ν₀ γ,
      ∀ ϖ ∈ closedGBall nonnegRealGMetric ν₀ γ,
      ∀ ϑ ∈ closedGBall nonnegRealGMetric ν₀ γ,
      mthRoot m (nonnegRealGMetric (example37Map ν) (example37Map ϖ) (example37Map ϑ)) ≤
        deltaImplicitBound nonnegRealGMetric example37Map m (5 / 8) ν ϖ ϑ := by
    rw [example37_repaired_closedGBall_eq]
    intro ν hν ϖ hϖ ϑ hϑ
    exact example37_step1_deltaImplicit hm (by linarith [Set.mem_ofPred.mp hν])
      (by linarith [Set.mem_ofPred.mp hϖ]) (by linarith [Set.mem_ofPred.mp hϑ])
  have hball : nonnegRealGMetric ν₀ (example37Map ν₀) (example37Map ν₀) ≤
      γ ^ (1 - (5 / 8 : ℝ)) := by
    rw [nonnegRealGMetric_pair_right, example37Map_coe_lt (by norm_num), ← Real.exp_mul]
    exact Real.exp_le_exp.mpr (by norm_num)
  rcases existsUnique_fixedPt_closedGBall_of_deltaImplicit
    isMultiplicativeGMetric_nonnegRealGMetric isGComplete_nonnegRealGMetric hm
    (by norm_num : (0 : ℝ) ≤ 5 / 8) (by norm_num : (5 / 8 : ℝ) < 1)
    (Real.one_le_exp (by norm_num)) hcontr hball with ⟨νStar, _, _, _, huniq⟩
  have hzero_mem : (⟨0, le_rfl⟩ : Set.Ici (0 : ℝ)) ∈ closedGBall nonnegRealGMetric ν₀ γ := by
    rw [example37_repaired_closedGBall_eq]; change (0 : ℝ) ≤ 3 / 8; norm_num
  have hzero_eq : (⟨0, le_rfl⟩ : Set.Ici (0 : ℝ)) = νStar := huniq _ hzero_mem example37Map_zero
  have hnot_delta : ¬ (∀ ν ϖ ϑ : Set.Ici (0 : ℝ),
      mthRoot m (nonnegRealGMetric (example37Map ν) (example37Map ϖ) (example37Map ϑ)) ≤
        deltaImplicitBound nonnegRealGMetric example37Map m (5 / 8) ν ϖ ϑ) := fun hglob ↦
    example37_not_global_deltaImplicit hm
      (hglob ⟨1 / 2, by norm_num⟩ ⟨1, by norm_num⟩ ⟨1, by norm_num⟩)
  have hnot_root : ¬ (∀ ν ϖ ϑ : Set.Ici (0 : ℝ),
      mthRoot m (nonnegRealGMetric (example37Map ν) (example37Map ϖ) (example37Map ϑ)) ≤
        (mthRoot m (nonnegRealGMetric ν ϖ ϑ)) ^ (5 / 8 : ℝ)) := fun hglob ↦
    hnot_delta fun ν ϖ ϑ ↦ (hglob ν ϖ ϑ).trans (rpow_mthRoot_le_deltaImplicitBound
      isMultiplicativeGMetric_nonnegRealGMetric example37Map m (by norm_num) ν ϖ ϑ)
  exact ⟨example37_repaired_monotoneOn, hF0_le, hzero_mem, example37Map_zero,
    fun ϖ hϖ hϖ_fix ↦ (huniq ϖ hϖ hϖ_fix).trans hzero_eq.symm, hnot_root, hnot_delta⟩

end Example37

end Papers.arxiv_2206_06345
