module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saylé C. Sigarreta, Saylí M. Sigarreta,
   Hugo Cruz-Suárez, "Probabilistic Methods in the Study of Topological Indices on Random Spider
   Trees", arXiv:2204.10840v1, https://arxiv.org/abs/2204.10840v1. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2204_10840.ZagrebAndForgotten

/-!
# Degree-Based Gini and Hoover Indices on Random Spider Trees

Exact expectations, variances, convergence in probability, and $L^r$ convergence ($r > 0$) for
the degree-based Gini index $G_n$ and degree-based Hoover index $H_n$ on random spider trees,
including the preferential attachment specialization $p = 1 / 2$ (`arXiv:2204.10840`,
Sections 3.2–3.3).

## Main declarations

* `Papers.arxiv_2204_10840.giniRV`,
  `Papers.arxiv_2204_10840.hooverRV`: stage-$n$ degree-based Gini and Hoover index processes
  $G_n$ and $H_n$ expressed in terms of the leaf count $L_n$.
* `Papers.arxiv_2204_10840.gini_mean`,
  `Papers.arxiv_2204_10840.gini_mean_tendsto`,
  `Papers.arxiv_2204_10840.gini_variance`,
  `Papers.arxiv_2204_10840.gini_tendstoInMeasure`,
  `Papers.arxiv_2204_10840.gini_tendsto_Lp`: exact mean, asymptotic mean (Proposition 8,
  `\label{p20}`), exact variance, convergence in probability (Theorem 3, `\label{y}`), and $L^r$
  convergence (Corollary 4, `\label{IQ}`) of $G_n$.
* `Papers.arxiv_2204_10840.hoover_eq_spider`,
  `Papers.arxiv_2204_10840.hoover_mean`,
  `Papers.arxiv_2204_10840.hoover_variance`,
  `Papers.arxiv_2204_10840.hoover_tendsto_Lp`: spider-tree formula, exact mean, exact variance,
  and $L^r$ convergence of $H_n$ (Proposition 9, `\label{T}`).
* `Papers.arxiv_2204_10840.hoover_preferential_tendsto_Lp`,
  `Papers.arxiv_2204_10840.hoover_preferential_mean_tendsto`: $L^r$ and mean convergence of
  $H_n$ to $1 / 4$ in the preferential attachment model $p = 1 / 2$ (Corollary 5).

## Source correspondence

* Section 3.2 (`\label{hu}`, `\label{ilo}`), Proposition 8 (`\label{p20}`), Theorem 3 (`\label{y}`),
  Corollary 4 (`\label{IQ}`): degree-based Gini index $G_n$.
* Section 3.3, Proposition 9 (`\label{T}`), Corollary 5: degree-based Hoover index $H_n$ and its
  preferential attachment specialization.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal

namespace Papers.arxiv_2204_10840

public section

/-! ### Process Definitions & Spider-Tree Identifications -/

/-- Degree-based Gini index $G_n$ of a stage-$n$ random spider tree with leaf count $L_n$:
$G_n = \frac{-L_n^2 + (2n + 5) L_n - 2n - 4}{2(n + 3)(n + 2)}$ (Equation `\eqref{ilo}`). -/
noncomputable def giniRV {Ω : Type*} (L : ℕ → Ω → ℕ) (n : ℕ) (ω : Ω) : ℝ :=
  (-(leafReal L n ω) ^ 2 + (2 * (n : ℝ) + 5) * leafReal L n ω - 2 * (n : ℝ) - 4) /
    (2 * ((n : ℝ) + 3) * ((n : ℝ) + 2))

theorem giniRV_apply {Ω : Type*} (L : ℕ → Ω → ℕ) (n : ℕ) (ω : Ω) :
    giniRV L n ω =
      (-(leafReal L n ω) ^ 2 + (2 * (n : ℝ) + 5) * leafReal L n ω - 2 * (n : ℝ) - 4) /
        (2 * ((n : ℝ) + 3) * ((n : ℝ) + 2)) := by
  unfold giniRV; rfl

/-- Degree-based Hoover index $H_n$ of a stage-$n$ random spider tree with leaf count $L_n$:
$H_n = \frac{(n + 1) L_n}{2(n + 3)(n + 2)}$ (Proposition 9(1), `\label{T}`). -/
noncomputable def hooverRV {Ω : Type*} (L : ℕ → Ω → ℕ) (n : ℕ) (ω : Ω) : ℝ :=
  (((n : ℝ) + 1) * leafReal L n ω) / (2 * ((n : ℝ) + 3) * ((n : ℝ) + 2))

theorem hooverRV_apply {Ω : Type*} (L : ℕ → Ω → ℕ) (n : ℕ) (ω : Ω) :
    hooverRV L n ω =
      (((n : ℝ) + 1) * leafReal L n ω) / (2 * ((n : ℝ) + 3) * ((n : ℝ) + 2)) := by
  unfold hooverRV; rfl

/-- Equation `\eqref{ilo}` on an explicit spider leg configuration: `degreeGiniIndex c.graph`
equals the rational function of $(n, L)$ defining `giniRV`. -/
theorem gini_eq_spider {n L : ℕ} (c : SpiderLegConfig n L) :
    degreeGiniIndex c.graph =
      (-(L : ℝ) ^ 2 + (2 * (n : ℝ) + 5) * (L : ℝ) - 2 * (n : ℝ) - 4) /
        (2 * ((n : ℝ) + 3) * ((n : ℝ) + 2)) :=
  c.degreeGiniIndex_eq

/-- On the canonical RST realization `rstConfig`, `degreeGiniIndex` coincides pointwise with
`giniRV rstLeafCount n ω`. -/
theorem degreeGiniIndex_rstConfig {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    (n : ℕ) (hn : 1 ≤ n) (ω : ℕ → ℕ) :
    degreeGiniIndex (rstConfig hp0 hp1 n hn ω).graph = giniRV rstLeafCount n ω := by
  rw [gini_eq_spider, giniRV_apply, leafReal_apply]

/-- **Proposition 9(1) (`\label{T}`)**: On any stage-$n$ spider tree with $L$ leaves, the
degree-based Hoover index is $H_n = \frac{(n + 1) L}{2(n + 3)(n + 2)}$. -/
theorem hoover_eq_spider {n L : ℕ} (c : SpiderLegConfig n L) :
    degreeHooverIndex c.graph =
      (((n : ℝ) + 1) * (L : ℝ)) / (2 * ((n : ℝ) + 3) * ((n : ℝ) + 2)) :=
  c.degreeHooverIndex_eq

/-- On the canonical RST realization `rstConfig`, `degreeHooverIndex` coincides pointwise with
`hooverRV rstLeafCount n ω`. -/
theorem degreeHooverIndex_rstConfig {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    (n : ℕ) (hn : 1 ≤ n) (ω : ℕ → ℕ) :
    degreeHooverIndex (rstConfig hp0 hp1 n hn ω).graph = hooverRV rstLeafCount n ω := by
  rw [hoover_eq_spider, hooverRV_apply, leafReal_apply]

/-! ### Private Helpers: Rational Asymptotics and Chebyshev Bridge -/

private lemma tendsto_quadratic_div_quadratic (a₂ a₁ a₀ b₂ b₁ b₀ : ℝ) (hb₂ : b₂ ≠ 0) :
    Tendsto
      (fun n : ℕ ↦ (a₂ * (n : ℝ) ^ 2 + a₁ * (n : ℝ) + a₀) /
        (b₂ * (n : ℝ) ^ 2 + b₁ * (n : ℝ) + b₀))
      atTop (𝓝 (a₂ / b₂)) := by
  have h1 : ∀ᶠ n : ℕ in atTop,
      (a₂ * (n : ℝ) ^ 2 + a₁ * (n : ℝ) + a₀) / (b₂ * (n : ℝ) ^ 2 + b₁ * (n : ℝ) + b₀) =
        (a₂ + a₁ * (1 / (n : ℝ)) + a₀ * (1 / (n : ℝ)) ^ 2) /
          (b₂ + b₁ * (1 / (n : ℝ)) + b₀ * (1 / (n : ℝ)) ^ 2) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hn0]
  refine Tendsto.congr' (EventuallyEq.symm h1) ?_
  have hinv : Tendsto (fun n : ℕ ↦ 1 / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  have hnum : Tendsto (fun n : ℕ ↦ a₂ + a₁ * (1 / (n : ℝ)) + a₀ * (1 / (n : ℝ)) ^ 2)
      atTop (𝓝 a₂) := by
    simpa using (tendsto_const_nhds.add (tendsto_const_nhds.mul hinv)).add
      (tendsto_const_nhds.mul (hinv.pow 2))
  have hden : Tendsto (fun n : ℕ ↦ b₂ + b₁ * (1 / (n : ℝ)) + b₀ * (1 / (n : ℝ)) ^ 2)
      atTop (𝓝 b₂) := by
    simpa using (tendsto_const_nhds.add (tendsto_const_nhds.mul hinv)).add
      (tendsto_const_nhds.mul (hinv.pow 2))
  exact hnum.div hden hb₂

private lemma tendsto_cubic_div_quartic (a₃ a₂ a₁ a₀ b₄ b₃ b₂ b₁ b₀ : ℝ) (hb₄ : b₄ ≠ 0) :
    Tendsto
      (fun n : ℕ ↦
        (a₃ * (n : ℝ) ^ 3 + a₂ * (n : ℝ) ^ 2 + a₁ * (n : ℝ) + a₀) /
          (b₄ * (n : ℝ) ^ 4 + b₃ * (n : ℝ) ^ 3 + b₂ * (n : ℝ) ^ 2 + b₁ * (n : ℝ) + b₀))
      atTop (𝓝 0) := by
  have h1 : ∀ᶠ n : ℕ in atTop,
      (a₃ * (n : ℝ) ^ 3 + a₂ * (n : ℝ) ^ 2 + a₁ * (n : ℝ) + a₀) /
        (b₄ * (n : ℝ) ^ 4 + b₃ * (n : ℝ) ^ 3 + b₂ * (n : ℝ) ^ 2 + b₁ * (n : ℝ) + b₀) =
        (a₃ * (1 / (n : ℝ)) + a₂ * (1 / (n : ℝ)) ^ 2 +
            a₁ * (1 / (n : ℝ)) ^ 3 + a₀ * (1 / (n : ℝ)) ^ 4) /
          (b₄ + b₃ * (1 / (n : ℝ)) + b₂ * (1 / (n : ℝ)) ^ 2 +
            b₁ * (1 / (n : ℝ)) ^ 3 + b₀ * (1 / (n : ℝ)) ^ 4) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hn0]
  refine Tendsto.congr' (EventuallyEq.symm h1) ?_
  have hinv : Tendsto (fun n : ℕ ↦ 1 / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  have hnum : Tendsto (fun n : ℕ ↦
      a₃ * (1 / (n : ℝ)) + a₂ * (1 / (n : ℝ)) ^ 2 +
        a₁ * (1 / (n : ℝ)) ^ 3 + a₀ * (1 / (n : ℝ)) ^ 4) atTop (𝓝 0) := by
    simpa using (((tendsto_const_nhds.mul hinv).add (tendsto_const_nhds.mul (hinv.pow 2))).add
      (tendsto_const_nhds.mul (hinv.pow 3))).add (tendsto_const_nhds.mul (hinv.pow 4))
  have hden : Tendsto (fun n : ℕ ↦
      b₄ + b₃ * (1 / (n : ℝ)) + b₂ * (1 / (n : ℝ)) ^ 2 +
        b₁ * (1 / (n : ℝ)) ^ 3 + b₀ * (1 / (n : ℝ)) ^ 4) atTop (𝓝 b₄) := by
    simpa using (((tendsto_const_nhds.add (tendsto_const_nhds.mul hinv)).add
      (tendsto_const_nhds.mul (hinv.pow 2))).add (tendsto_const_nhds.mul (hinv.pow 3))).add
      (tendsto_const_nhds.mul (hinv.pow 4))
  convert hnum.div hden hb₄ using 1
  rw [zero_div]

private lemma tendstoInMeasure_of_variance_tendsto_zero
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} {c : ℝ}
    (hmem : ∀ᶠ n in atTop, MemLp (X n) 2 P)
    (hvar : Tendsto (fun n ↦ Var[X n; P]) atTop (𝓝 0))
    (hmean : Tendsto (fun n ↦ P[X n]) atTop (𝓝 c)) :
    TendstoInMeasure P X atTop (fun _ ↦ c) := by
  rw [tendstoInMeasure_iff_norm]
  intro ε hε
  have hmean_close : ∀ᶠ n in atTop, |P[X n] - c| < ε / 2 := by
    filter_upwards [Metric.tendsto_nhds.mp hmean (ε / 2) (half_pos hε)] with n hn
    rwa [Real.dist_eq] at hn
  have hub : ∀ᶠ n in atTop, P {ω | ε ≤ ‖X n ω - c‖} ≤
      ENNReal.ofReal (Var[X n; P] / (ε / 2) ^ 2) := by
    filter_upwards [hmem, hmean_close] with n hmem_n hmc
    have hsub : {ω | ε ≤ ‖X n ω - c‖} ⊆ {ω | ε / 2 ≤ |X n ω - P[X n]|} := by
      intro ω hω
      simp only [Set.mem_ofPred_eq, Real.norm_eq_abs] at hω ⊢
      have htri : |X n ω - c| ≤ |X n ω - P[X n]| + |P[X n] - c| := by
        simpa using abs_add_le (X n ω - P[X n]) (P[X n] - c)
      linarith
    exact (measure_mono hsub).trans
      (ProbabilityTheory.meas_ge_le_variance_div_sq hmem_n (half_pos hε))
  have hlim_ub : Tendsto (fun n ↦ ENNReal.ofReal (Var[X n; P] / (ε / 2) ^ 2))
      atTop (𝓝 0) := by
    have hdiv : Tendsto (fun n ↦ Var[X n; P] / (ε / 2) ^ 2) atTop (𝓝 0) := by
      simpa using hvar.div_const ((ε / 2) ^ 2)
    have hcomp : Tendsto (fun n ↦ ENNReal.ofReal (Var[X n; P] / (ε / 2) ^ 2))
        atTop (𝓝 (ENNReal.ofReal 0)) :=
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp hdiv
    rwa [ENNReal.ofReal_zero] at hcomp
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_ub
    (Eventually.of_forall fun _ ↦ zero_le) hub

/-! ### Degree-Based Gini Index (Section 3.2, `\label{hu}`) -/

section DegreeGini

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {p : unitInterval} {L : ℕ → Ω → ℕ}

private lemma giniRV_eq_scaled_poly {Ω : Type*} (L : ℕ → Ω → ℕ) (n : ℕ) :
    giniRV L n =
      (1 / (2 * ((n : ℝ) + 3) * ((n : ℝ) + 2))) •
        ((-(fun ω ↦ leafReal L n ω ^ 2) +
          (2 * (n : ℝ) + 5) • fun ω ↦ leafReal L n ω ^ 1) +
          fun _ ↦ -2 * (n : ℝ) - 4) := by
  ext ω
  simp only [Pi.smul_apply, Pi.add_apply, Pi.neg_apply, smul_eq_mul, pow_one, giniRV_apply]
  ring

/-- Every power of `giniRV L n` is `MemLp` of every finite order $q \ge 1$ when $n \ge 1$. -/
theorem IsRSTLeafProcess.memLp_giniRV (hL : IsRSTLeafProcess P p L)
    {n : ℕ} (hn : 1 ≤ n) (q : ℝ≥0∞) :
    MemLp (giniRV L n) q P := by
  rw [giniRV_eq_scaled_poly]
  exact (((hL.memLp_leafReal_pow hn 2 q).neg.add
    ((hL.memLp_leafReal_pow hn 1 q).const_smul _)).add (memLp_const _)).const_smul _

/-- **Section 3.2 (`\label{hu}`, line 579)**: For $n \ge 1$, the expected degree-based Gini index
of a random spider tree is
$\mathbb{E}[G_n] = \frac{(2p - p^2) n^2 + (3p^2 - 4p + 4) n - 2p^2 + 2p + 2}{2(n + 3)(n + 2)}$. -/
theorem gini_mean (hL : IsRSTLeafProcess P p L) {n : ℕ} (hn : 1 ≤ n) :
    P[giniRV L n] =
      ((2 * (p : ℝ) - (p : ℝ) ^ 2) * (n : ℝ) ^ 2 +
        (3 * (p : ℝ) ^ 2 - 4 * (p : ℝ) + 4) * (n : ℝ) - 2 * (p : ℝ) ^ 2 + 2 * (p : ℝ) + 2) /
        (2 * ((n : ℝ) + 3) * ((n : ℝ) + 2)) := by
  have h1 := hL.integrable_leafReal_pow hn 1
  have h2 := hL.integrable_leafReal_pow hn 2
  have hadd1 := integral_add (h2.neg.add (h1.const_mul (2 * (n : ℝ) + 5)))
    (integrable_const (-2 * (n : ℝ) - 4))
  have hadd2 := integral_add h2.neg (h1.const_mul (2 * (n : ℝ) + 5))
  have hneg := integral_neg (f := fun ω ↦ leafReal L n ω ^ 2) (μ := P)
  dsimp only [Pi.add_apply, Pi.neg_apply] at hadd1 hadd2 hneg
  rw [giniRV_eq_scaled_poly]
  simp only [Pi.smul_apply, Pi.add_apply, Pi.neg_apply, smul_eq_mul]
  rw [integral_const_mul, hadd1, hadd2, hneg, integral_const_mul,
    integral_const, probReal_univ, one_smul,
    hL.integral_leafReal_pow_one hn, hL.integral_leafReal_pow_two hn]
  have hn3 : (n : ℝ) + 3 ≠ 0 := by positivity
  have hn2 : (n : ℝ) + 2 ≠ 0 := by positivity
  field_simp [hn3, hn2]
  ring

/-- **Proposition 8 (`\label{p20}`)**: As $n \to \infty$,
$\mathbb{E}[G_n] \to \frac{p(2 - p)}{2}$. -/
theorem gini_mean_tendsto (hL : IsRSTLeafProcess P p L) :
    Tendsto (fun n : ℕ ↦ P[giniRV L n]) atTop (𝓝 ((p : ℝ) * (2 - (p : ℝ)) / 2)) := by
  have hlim := tendsto_quadratic_div_quadratic
    (2 * (p : ℝ) - (p : ℝ) ^ 2)
    (3 * (p : ℝ) ^ 2 - 4 * (p : ℝ) + 4)
    (-2 * (p : ℝ) ^ 2 + 2 * (p : ℝ) + 2)
    2 10 12 (by norm_num)
  have heq : (2 * (p : ℝ) - (p : ℝ) ^ 2) / 2 = (p : ℝ) * (2 - (p : ℝ)) / 2 := by ring
  rw [heq] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [gini_mean hL hn]
  have hn3 : (n : ℝ) + 3 ≠ 0 := by positivity
  have hn2 : (n : ℝ) + 2 ≠ 0 := by positivity
  have hden : 2 * (n : ℝ) ^ 2 + 10 * (n : ℝ) + 12 = 2 * ((n : ℝ) + 3) * ((n : ℝ) + 2) := by ring
  rw [hden]
  field_simp [hn3, hn2]
  ring

/-- **Section 3.2 (`\label{hu}`, line 605)**: For $n \ge 1$, the variance of the degree-based Gini
index is
$\mathbb{V}[G_n] = \frac{4p(1 - p)^3 n^3 + 2p(11p - 6)(1 - p)^2 n^2 + 2p(1 - p)(19p^2 - 23p + 6) n
- 4p(1 - p)(5p^2 - 5p + 1)}{4(n + 3)^2 (n + 2)^2}$. -/
theorem gini_variance (hL : IsRSTLeafProcess P p L) {n : ℕ} (hn : 1 ≤ n) :
    Var[giniRV L n; P] =
      (4 * (p : ℝ) * (1 - (p : ℝ)) ^ 3 * (n : ℝ) ^ 3 +
        2 * (p : ℝ) * (11 * (p : ℝ) - 6) * (1 - (p : ℝ)) ^ 2 * (n : ℝ) ^ 2 +
        2 * (p : ℝ) * (1 - (p : ℝ)) * (19 * (p : ℝ) ^ 2 - 23 * (p : ℝ) + 6) * (n : ℝ) -
        4 * (p : ℝ) * (1 - (p : ℝ)) * (5 * (p : ℝ) ^ 2 - 5 * (p : ℝ) + 1)) /
        (4 * ((n : ℝ) + 3) ^ 2 * ((n : ℝ) + 2) ^ 2) := by
  let D : ℝ := 2 * ((n : ℝ) + 3) * ((n : ℝ) + 2)
  let a : ℝ := 2 * (n : ℝ) + 5
  let b : ℝ := -2 * (n : ℝ) - 4
  let X1 : Ω → ℝ := fun ω ↦ leafReal L n ω ^ 1
  let X2 : Ω → ℝ := fun ω ↦ leafReal L n ω ^ 2
  let X3 : Ω → ℝ := fun ω ↦ leafReal L n ω ^ 3
  let X4 : Ω → ℝ := fun ω ↦ leafReal L n ω ^ 4
  let N : Ω → ℝ := (-X2 + a • X1) + fun _ ↦ b
  have h1 : Integrable X1 P := hL.integrable_leafReal_pow hn 1
  have h2 : Integrable X2 P := hL.integrable_leafReal_pow hn 2
  have h3 : Integrable X3 P := hL.integrable_leafReal_pow hn 3
  have h4 : Integrable X4 P := hL.integrable_leafReal_pow hn 4
  have hN_memLp : MemLp N 2 P :=
    ((hL.memLp_leafReal_pow hn 2 2).neg.add
      ((hL.memLp_leafReal_pow hn 1 2).const_smul a)).add (memLp_const b)
  have hgini_eq : giniRV L n = fun ω ↦ (1 / D) * N ω := giniRV_eq_scaled_poly L n
  have hEN : P[N] = -P[X2] + a * P[X1] + b := by
    have hlin : N = fun ω ↦ -X2 ω + a * X1 ω + b := by
      ext ω; simp only [N, Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
    have ha1 := integral_add (h2.neg.add (h1.const_mul a)) (integrable_const b)
    have ha2 := integral_add h2.neg (h1.const_mul a)
    have hneg := integral_neg (f := X2) (μ := P)
    dsimp only [Pi.add_apply, Pi.neg_apply] at ha1 ha2 hneg
    rw [hlin, ha1, ha2, hneg, integral_const_mul, integral_const, probReal_univ, one_smul]
  have hEN2 : P[N ^ 2] =
      P[X4] - 2 * a * P[X3] + (a ^ 2 - 2 * b) * P[X2] + 2 * a * b * P[X1] + b ^ 2 := by
    have hpoly : N ^ 2 = fun ω ↦
        X4 ω - 2 * a * X3 ω + (a ^ 2 - 2 * b) * X2 ω + 2 * a * b * X1 ω + b ^ 2 := by
      ext ω
      simp only [Pi.pow_apply, Pi.add_apply, Pi.neg_apply, Pi.smul_apply,
        smul_eq_mul, N, X1, X2, X3, X4]
      ring
    have hb1 := integral_add
      (((h4.sub (h3.const_mul (2 * a))).add (h2.const_mul (a ^ 2 - 2 * b))).add
        (h1.const_mul (2 * a * b)))
      (integrable_const (b ^ 2))
    have hb2 := integral_add
      ((h4.sub (h3.const_mul (2 * a))).add (h2.const_mul (a ^ 2 - 2 * b)))
      (h1.const_mul (2 * a * b))
    have hb3 := integral_add (h4.sub (h3.const_mul (2 * a))) (h2.const_mul (a ^ 2 - 2 * b))
    have hb4 := integral_sub h4 (h3.const_mul (2 * a))
    dsimp only [Pi.add_apply, Pi.sub_apply] at hb1 hb2 hb3 hb4
    rw [hpoly, hb1, hb2, hb3, hb4, integral_const_mul, integral_const_mul, integral_const_mul,
      integral_const, probReal_univ, one_smul]
  rw [hgini_eq, variance_const_mul, variance_eq_sub hN_memLp, hEN2, hEN]
  dsimp [X1, X2, X3, X4]
  rw [hL.integral_leafReal_pow_one hn, hL.integral_leafReal_pow_two hn,
    hL.integral_leafReal_pow_three hn, hL.integral_leafReal_pow_four hn]
  dsimp [D, a, b]
  have hn3 : (n : ℝ) + 3 ≠ 0 := by positivity
  have hn2 : (n : ℝ) + 2 ≠ 0 := by positivity
  field_simp [hn3, hn2]
  ring

/-- **Theorem 3 (`\label{y}`)**: As $n \to \infty$,
$G_n \xrightarrow{P} \frac{p(2 - p)}{2}$. -/
theorem gini_tendstoInMeasure (hL : IsRSTLeafProcess P p L) :
    TendstoInMeasure P (giniRV L) atTop (fun _ ↦ (p : ℝ) * (2 - (p : ℝ)) / 2) := by
  refine tendstoInMeasure_of_variance_tendsto_zero
    (eventually_ge_atTop 1 |>.mono fun n hn ↦ hL.memLp_giniRV hn 2) ?_
    (gini_mean_tendsto hL)
  have hlim := tendsto_cubic_div_quartic
    (4 * (p : ℝ) * (1 - (p : ℝ)) ^ 3)
    (2 * (p : ℝ) * (11 * (p : ℝ) - 6) * (1 - (p : ℝ)) ^ 2)
    (2 * (p : ℝ) * (1 - (p : ℝ)) * (19 * (p : ℝ) ^ 2 - 23 * (p : ℝ) + 6))
    (-4 * (p : ℝ) * (1 - (p : ℝ)) * (5 * (p : ℝ) ^ 2 - 5 * (p : ℝ) + 1))
    4 40 148 240 144 (by norm_num)
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [gini_variance hL hn]
  have hn3 : (n : ℝ) + 3 ≠ 0 := by positivity
  have hn2 : (n : ℝ) + 2 ≠ 0 := by positivity
  have hden : 4 * (n : ℝ) ^ 4 + 40 * (n : ℝ) ^ 3 + 148 * (n : ℝ) ^ 2 + 240 * (n : ℝ) + 144 =
      4 * ((n : ℝ) + 3) ^ 2 * ((n : ℝ) + 2) ^ 2 := by ring
  rw [hden]
  field_simp [hn3, hn2]
  ring

/-- **Corollary 4 (`\label{IQ}`)**: For all $r > 0$,
$G_n \xrightarrow{L^r} \frac{p(2 - p)}{2}$ as $n \to \infty$. -/
theorem gini_tendsto_Lp (hL : IsRSTLeafProcess P p L) {r : ℝ} (hr : 0 < r) :
    Tendsto (fun n : ℕ ↦
      eLpNorm (fun ω ↦ giniRV L n ω - (p : ℝ) * (2 - (p : ℝ)) / 2) (ENNReal.ofReal r) P)
      atTop (𝓝 0) := by
  rw [← tendsto_add_atTop_iff_nat 1]
  refine tendsto_eLpNorm_zero_of_tendstoInMeasure_of_bound (M := 4) hr
    (fun n ↦ (hL.memLp_giniRV (Nat.le_add_left 1 n) 1).aestronglyMeasurable) ?_
    ((gini_tendstoInMeasure hL).comp (tendsto_add_atTop_nat 1))
  filter_upwards with n ω
  have hn : 1 ≤ n + 1 := Nat.le_add_left 1 n
  have h0 : (0 : ℝ) ≤ leafReal L (n + 1) ω := by
    rw [leafReal_apply]
    exact Nat.cast_nonneg _
  have hle : leafReal L (n + 1) ω ≤ ((n + 1 : ℕ) : ℝ) + 2 := by
    have := (hL.bounds (n + 1) hn ω).2
    rw [leafReal_apply]
    exact_mod_cast this
  have hden_pos : 0 < 2 * (((n + 1 : ℕ) : ℝ) + 3) * (((n + 1 : ℕ) : ℝ) + 2) := by positivity
  have hg_abs : |giniRV L (n + 1) ω| ≤ 3 := by
    rw [giniRV_apply, abs_div, abs_of_pos hden_pos, div_le_iff₀ hden_pos]
    have hsq : (leafReal L (n + 1) ω) ^ 2 ≤ (((n + 1 : ℕ) : ℝ) + 2) ^ 2 :=
      pow_le_pow_left₀ h0 hle 2
    rw [abs_le]
    constructor <;> nlinarith
  have hp_abs : |(p : ℝ) * (2 - (p : ℝ)) / 2| ≤ 1 := by
    have hp0 : (0 : ℝ) ≤ (p : ℝ) := p.2.1
    have hp1 : (p : ℝ) ≤ 1 := p.2.2
    rw [abs_le]
    constructor <;> nlinarith
  have htri := abs_sub (giniRV L (n + 1) ω) ((p : ℝ) * (2 - (p : ℝ)) / 2)
  linarith

end DegreeGini

/-! ### Degree-Based Hoover Index (Section 3.3, Proposition 9 `\label{T}` & Corollary 5) -/

section DegreeHoover

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {p : unitInterval} {L : ℕ → Ω → ℕ}

/-- Every `hooverRV L n` is `MemLp` of every finite order $q \ge 1$ when $n \ge 1$. -/
theorem IsRSTLeafProcess.memLp_hooverRV (hL : IsRSTLeafProcess P p L)
    {n : ℕ} (hn : 1 ≤ n) (q : ℝ≥0∞) :
    MemLp (hooverRV L n) q P := by
  have h1 : MemLp (leafReal L n) q P := by simpa using hL.memLp_leafReal_pow hn 1 q
  have heq : hooverRV L n =
      fun ω ↦ (((n : ℝ) + 1) / (2 * ((n : ℝ) + 3) * ((n : ℝ) + 2))) * leafReal L n ω := by
    ext ω; rw [hooverRV_apply]; ring
  rw [heq]
  exact h1.const_mul _

/-- **Proposition 9(2) (`\label{T}`, line 649)**: For $n \ge 1$, the expected degree-based Hoover
index of a random spider tree is
$\mathbb{E}[H_n] = \frac{p n^2 + 3n + 3 - p}{2(n + 3)(n + 2)}$. -/
theorem hoover_mean (hL : IsRSTLeafProcess P p L) {n : ℕ} (hn : 1 ≤ n) :
    P[hooverRV L n] =
      ((p : ℝ) * (n : ℝ) ^ 2 + 3 * (n : ℝ) + 3 - (p : ℝ)) /
        (2 * ((n : ℝ) + 3) * ((n : ℝ) + 2)) := by
  have hint1 : Integrable (leafReal L n) P := by
    simpa using hL.integrable_leafReal_pow hn 1
  have hmean1 : P[leafReal L n] = 3 + ((n : ℝ) - 1) * (p : ℝ) := by
    rw [rst_mean_leaves hL hn, Nat.cast_sub hn]
    push_cast; ring
  have heq : hooverRV L n = fun ω ↦
      (((n : ℝ) + 1) * leafReal L n ω) / (2 * ((n : ℝ) + 3) * ((n : ℝ) + 2)) :=
    funext (hooverRV_apply L n)
  rw [heq, integral_div, integral_const_mul, hmean1]
  have hn3 : (n : ℝ) + 3 ≠ 0 := by positivity
  have hn2 : (n : ℝ) + 2 ≠ 0 := by positivity
  field_simp [hn3, hn2]
  ring

/-- Asymptotic expected degree-based Hoover index: $\mathbb{E}[H_n] \to \frac{p}{2}$ as
$n \to \infty$. -/
theorem hoover_mean_tendsto (hL : IsRSTLeafProcess P p L) :
    Tendsto (fun n : ℕ ↦ P[hooverRV L n]) atTop (𝓝 ((p : ℝ) / 2)) := by
  have hlim := tendsto_quadratic_div_quadratic (p : ℝ) 3 (3 - (p : ℝ)) 2 10 12 (by norm_num)
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [hoover_mean hL hn]
  have hden : 2 * (n : ℝ) ^ 2 + 10 * (n : ℝ) + 12 = 2 * ((n : ℝ) + 3) * ((n : ℝ) + 2) := by ring
  rw [hden]
  field_simp
  ring

/-- **Proposition 9(3) (`\label{T}`, line 651)**: For $n \ge 1$, the variance of the degree-based
Hoover index is
$\mathbb{V}[H_n] = \frac{p(1 - p)(n^2 - 1)(n + 1)}{4(n + 3)^2 (n + 2)^2}$. -/
theorem hoover_variance (hL : IsRSTLeafProcess P p L) {n : ℕ} (hn : 1 ≤ n) :
    Var[hooverRV L n; P] =
      ((p : ℝ) * (1 - (p : ℝ)) * ((n : ℝ) ^ 2 - 1) * ((n : ℝ) + 1)) /
        (4 * ((n : ℝ) + 3) ^ 2 * ((n : ℝ) + 2) ^ 2) := by
  have heq : hooverRV L n = fun ω ↦
      (((n : ℝ) + 1) / (2 * ((n : ℝ) + 3) * ((n : ℝ) + 2))) * leafReal L n ω := by
    ext ω; rw [hooverRV_apply]; ring
  rw [heq, variance_const_mul, rst_variance_leaves hL hn, Nat.cast_sub hn]
  push_cast
  field_simp
  ring

/-- Convergence in probability of the degree-based Hoover index:
$H_n \xrightarrow{P} \frac{p}{2}$ as $n \to \infty$. -/
theorem hoover_tendstoInMeasure (hL : IsRSTLeafProcess P p L) :
    TendstoInMeasure P (hooverRV L) atTop (fun _ ↦ (p : ℝ) / 2) := by
  refine tendstoInMeasure_of_variance_tendsto_zero
    (eventually_ge_atTop 1 |>.mono fun n hn ↦ hL.memLp_hooverRV hn 2) ?_
    (hoover_mean_tendsto hL)
  have hlim := tendsto_cubic_div_quartic
    ((p : ℝ) * (1 - (p : ℝ)))
    ((p : ℝ) * (1 - (p : ℝ)))
    (-((p : ℝ) * (1 - (p : ℝ))))
    (-((p : ℝ) * (1 - (p : ℝ))))
    4 40 148 240 144 (by norm_num)
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [hoover_variance hL hn]
  have hden : 4 * (n : ℝ) ^ 4 + 40 * (n : ℝ) ^ 3 + 148 * (n : ℝ) ^ 2 + 240 * (n : ℝ) + 144 =
      4 * ((n : ℝ) + 3) ^ 2 * ((n : ℝ) + 2) ^ 2 := by ring
  rw [hden]
  field_simp
  ring

/-- **Proposition 9(4) (`\label{T}`, line 652)**: For all $r > 0$,
$H_n \xrightarrow{L^r} \frac{p}{2}$ as $n \to \infty$. -/
theorem hoover_tendsto_Lp (hL : IsRSTLeafProcess P p L) {r : ℝ} (hr : 0 < r) :
    Tendsto (fun n : ℕ ↦
      eLpNorm (fun ω ↦ hooverRV L n ω - (p : ℝ) / 2) (ENNReal.ofReal r) P)
      atTop (𝓝 0) := by
  rw [← tendsto_add_atTop_iff_nat 1]
  refine tendsto_eLpNorm_zero_of_tendstoInMeasure_of_bound (M := 2) hr
    (fun n ↦ (hL.memLp_hooverRV (Nat.le_add_left 1 n) 1).aestronglyMeasurable) ?_
    ((hoover_tendstoInMeasure hL).comp (tendsto_add_atTop_nat 1))
  filter_upwards with n ω
  have hn : 1 ≤ n + 1 := Nat.le_add_left 1 n
  rw [hooverRV_apply]
  have h0 : (0 : ℝ) ≤ leafReal L (n + 1) ω := by
    rw [leafReal_apply]
    exact Nat.cast_nonneg _
  have hle : leafReal L (n + 1) ω ≤ ((n + 1 : ℕ) : ℝ) + 2 := by
    have := (hL.bounds (n + 1) hn ω).2
    rw [leafReal_apply]
    exact_mod_cast this
  have hden_pos : 0 < 2 * (((n + 1 : ℕ) : ℝ) + 3) * (((n + 1 : ℕ) : ℝ) + 2) := by positivity
  have hh0 : 0 ≤ (((n + 1 : ℕ) : ℝ) + 1) * leafReal L (n + 1) ω /
      (2 * (((n + 1 : ℕ) : ℝ) + 3) * (((n + 1 : ℕ) : ℝ) + 2)) :=
    div_nonneg (mul_nonneg (by positivity) h0) hden_pos.le
  have hh1 : (((n + 1 : ℕ) : ℝ) + 1) * leafReal L (n + 1) ω /
      (2 * (((n + 1 : ℕ) : ℝ) + 3) * (((n + 1 : ℕ) : ℝ) + 2)) ≤ 1 := by
    rw [div_le_one hden_pos]
    nlinarith
  have hp0 : (0 : ℝ) ≤ (p : ℝ) := p.2.1
  have hp1 : (p : ℝ) ≤ 1 := p.2.2
  rw [abs_le]
  constructor <;> linarith

/-- **Corollary 5, part 1 (lines 659–661)**: In the preferential attachment model ($p = 1 / 2$),
for all $r > 0$, $H_n \xrightarrow{L^r} \frac{1}{4}$ as $n \to \infty$. -/
theorem hoover_preferential_tendsto_Lp (hL : IsRSTLeafProcess P p L) (hp : (p : ℝ) = 1 / 2)
    {r : ℝ} (hr : 0 < r) :
    Tendsto (fun n : ℕ ↦
      eLpNorm (fun ω ↦ hooverRV L n ω - 1 / 4) (ENNReal.ofReal r) P)
      atTop (𝓝 0) := by
  have h := hoover_tendsto_Lp hL hr
  have hval : (p : ℝ) / 2 = 1 / 4 := by linarith
  rwa [hval] at h

/-- **Corollary 5, part 2 (lines 659–661)**: In the preferential attachment model ($p = 1 / 2$),
$\mathbb{E}[H_n] \to \frac{1}{4}$ as $n \to \infty$. -/
theorem hoover_preferential_mean_tendsto (hL : IsRSTLeafProcess P p L) (hp : (p : ℝ) = 1 / 2) :
    Tendsto (fun n : ℕ ↦ P[hooverRV L n]) atTop (𝓝 (1 / 4)) := by
  have h := hoover_mean_tendsto hL
  have hval : (p : ℝ) / 2 = 1 / 4 := by linarith
  rwa [hval] at h

end DegreeHoover

/-! ### Concrete Instantiations on the Canonical RST Process -/

/-- The preferential attachment centroid recruitment parameter $p = 1 / 2 \in (0, 1)$ from
Section 2.2 (`\label{subsubsec2}`). -/
noncomputable def preferentialParam : unitInterval :=
  ⟨1 / 2, by norm_num, by norm_num⟩

@[simp]
theorem coe_preferentialParam : (preferentialParam : ℝ) = 1 / 2 := by
  unfold preferentialParam; rfl

/-- The canonical process `rstLeafCount` on `(ℕ → ℕ, rstMeasure preferentialParam)` realizes
the preferential attachment random spider tree model ($p = 1 / 2$). -/
theorem isRSTLeafProcess_preferential :
    IsRSTLeafProcess (rstMeasure preferentialParam) preferentialParam rstLeafCount :=
  isRSTLeafProcess_canonical (by rw [coe_preferentialParam]; norm_num)
    (by rw [coe_preferentialParam]; norm_num)

/-- Concrete $L^r$ convergence of the degree-based Gini index on the canonical RST probability
space `(ℕ → ℕ, rstMeasure p)` for every $0 < p < 1$ and $r > 0$. -/
theorem gini_tendsto_Lp_canonical {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    {r : ℝ} (hr : 0 < r) :
    Tendsto (fun n : ℕ ↦
      eLpNorm (fun ω ↦ giniRV rstLeafCount n ω - (p : ℝ) * (2 - (p : ℝ)) / 2)
        (ENNReal.ofReal r) (rstMeasure p))
      atTop (𝓝 0) :=
  gini_tendsto_Lp (isRSTLeafProcess_canonical hp0 hp1) hr

/-- Concrete $L^r$ convergence of the degree-based Hoover index on the canonical RST probability
space `(ℕ → ℕ, rstMeasure p)` for every $0 < p < 1$ and $r > 0$. -/
theorem hoover_tendsto_Lp_canonical {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    {r : ℝ} (hr : 0 < r) :
    Tendsto (fun n : ℕ ↦
      eLpNorm (fun ω ↦ hooverRV rstLeafCount n ω - (p : ℝ) / 2)
        (ENNReal.ofReal r) (rstMeasure p))
      atTop (𝓝 0) :=
  hoover_tendsto_Lp (isRSTLeafProcess_canonical hp0 hp1) hr

/-- Concrete Corollary 5 on `(ℕ → ℕ, rstMeasure preferentialParam)` ($p = 1 / 2$): both
$H_n \xrightarrow{L^r} 1 / 4$ ($r > 0$) and $\mathbb{E}[H_n] \to 1 / 4$. -/
theorem hoover_preferential_canonical {r : ℝ} (hr : 0 < r) :
    Tendsto (fun n : ℕ ↦
      eLpNorm (fun ω ↦ hooverRV rstLeafCount n ω - 1 / 4)
        (ENNReal.ofReal r) (rstMeasure preferentialParam))
      atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ ↦ (rstMeasure preferentialParam)[hooverRV rstLeafCount n])
      atTop (𝓝 (1 / 4)) :=
  ⟨hoover_preferential_tendsto_Lp isRSTLeafProcess_preferential coe_preferentialParam hr,
    hoover_preferential_mean_tendsto isRSTLeafProcess_preferential coe_preferentialParam⟩

end

end Papers.arxiv_2204_10840
