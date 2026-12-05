module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harlan Campbell, Paul Gustafson, "Defining
   a credible interval is not always possible with "point-null'' priors: A lesser-known
   correlate of the Jeffreys-Lindley paradox", arXiv:2210.00029 (v1),
   https://arxiv.org/abs/2210.00029. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_00029.PointNullCredible

/-!
# Stochastic Credible Intervals and Asymptotic Data Irrelevance

Formalizes Section 3 Part 2 (`eq:sto1`, `eq:sto2`, lines 387–473) of Campbell and Gustafson
(`arXiv:2210.00029v1`): randomized credible interval weights `γ` and `ψ` inside the incredibility
interval, finite-sample boundary calibration, and large-sample convergence `γ → 1 - α` and
`ψ → 1 - α` independent of the standardized test statistic `z`.

## Main declarations

* `Papers.«arxiv-2210.00029».stochasticLowerWeight` and `stochasticLowerWeight_def`: mixing
  probability `γ = (α - U) / (L - U)` assigned to `θ* = 0` in the randomized upper one-sided
  credible interval (`eq:sto1`).
* `Papers.«arxiv-2210.00029».stochasticPointNullWeight` and `stochasticPointNullWeight_def`:
  mixing probability `ψ = (q - α) / (2 * q - 1)` assigned to `{0}` in the randomized two-sided
  credible set (`eq:sto2`).
* `Papers.«arxiv-2210.00029».stochasticLowerWeight_calibration` and
  `tendsto_stochasticLowerWeight_eps_expected_leftTail`: exact finite-sample calibration of the
  randomized upper one-sided credible interval.
* `Papers.«arxiv-2210.00029».tendsto_stochasticLowerWeight_atTop` and
  `tendsto_stochasticPointNullWeight_atTop`: asymptotic convergence `γ → 1 - α` and `ψ → 1 - α`
  as `n → ∞` regardless of `z` (asymptotic irrelevance of data).

## Source correspondence

* `eq:sto1`, `eq:sto2`, and lines 387–465 in `main.tex`.
-/

public section

open scoped ENNReal NNReal Real

open MeasureTheory ProbabilityTheory Filter Topology

namespace Papers.arxiv_2210_00029

section StochasticDefinitions

/-- Mixing probability `γ = (α - U) / (L - U)` assigned to `θ* = 0` in the randomized upper
one-sided `(1 - α)` credible interval (`eq:sto1`, `main.tex:398`). -/
noncomputable def stochasticLowerWeight (α L U : ℝ) : ℝ :=
  (α - U) / (L - U)

/-- Mixing probability `ψ = (q - α) / (2 * q - 1)` assigned to the singleton interval `{0}` in
the randomized two-sided `(1 - α)` credible interval (`eq:sto2`, `main.tex:448`), where
`q = Pr(θ = 0 | data)`. -/
noncomputable def stochasticPointNullWeight (α q : ℝ) : ℝ :=
  (q - α) / (2 * q - 1)

lemma stochasticLowerWeight_def (α L U : ℝ) :
    stochasticLowerWeight α L U = (α - U) / (L - U) := by
  rw [stochasticLowerWeight]

lemma stochasticPointNullWeight_def (α q : ℝ) :
    stochasticPointNullWeight α q = (q - α) / (2 * q - 1) := by
  rw [stochasticPointNullWeight]

end StochasticDefinitions

section FiniteSampleProperties

/-- Equivalent positive-denominator form `γ = (U - α) / (U - L)`. -/
lemma stochasticLowerWeight_eq_sub (α L U : ℝ) :
    stochasticLowerWeight α L U = (U - α) / (U - L) := by
  rw [stochasticLowerWeight_def]
  have hnum : α - U = -(U - α) := by ring
  have hden : L - U = -(U - L) := by ring
  rw [hnum, hden, neg_div_neg_eq]

/-- Whenever `α ∈ (L, U)`, the mixing probability `γ` lies strictly in `(0, 1)`. -/
lemma stochasticLowerWeight_mem_Ioo {α L U : ℝ} (hL : L < α) (hU : α < U) :
    stochasticLowerWeight α L U ∈ Set.Ioo 0 1 := by
  rw [stochasticLowerWeight_eq_sub]
  have hden : 0 < U - L := by linarith
  refine ⟨div_pos (by linarith) hden, ?_⟩
  rw [div_lt_one hden]
  linarith

/-- Whenever `α < 1 / 2` and `1 - α < q` (which holds whenever both `α / 2` and `1 - α / 2`
lie inside `[L, U]` with `q = U - L > 1 - α`), the singleton weight `ψ = (q - α) / (2 * q - 1)`
lies strictly in `(0, 1)` (`main.tex:437–449`). -/
lemma stochasticPointNullWeight_mem_Ioo {α q : ℝ} (hα_half : α < 1 / 2)
    (hq : 1 - α < q) :
    stochasticPointNullWeight α q ∈ Set.Ioo 0 1 := by
  rw [stochasticPointNullWeight_def]
  have hden : 0 < 2 * q - 1 := by linarith
  refine ⟨div_pos (by linarith) hden, ?_⟩
  rw [div_lt_one hden]
  linarith

/-- Zero-exclusion probability `1 - ψ = (q + α - 1) / (2 * q - 1)` under the randomized
two-sided credible interval (`main.tex:442, 464`). -/
lemma one_sub_stochasticPointNullWeight (α : ℝ) {q : ℝ} (hq : 2 * q - 1 ≠ 0) :
    1 - stochasticPointNullWeight α q = (q + α - 1) / (2 * q - 1) := by
  rw [stochasticPointNullWeight_def]
  calc
    1 - (q - α) / (2 * q - 1) = (2 * q - 1) / (2 * q - 1) - (q - α) / (2 * q - 1) := by
      rw [div_self hq]
    _ = ((2 * q - 1) - (q - α)) / (2 * q - 1) := by rw [← sub_div]
    _ = (q + α - 1) / (2 * q - 1) := by ring

/-- Exact calibration at the atom boundary (`[0, ∞)` with weight `γ`, `(0, ∞)` with weight
`1 - γ`, `main.tex:417`): `γ * L + (1 - γ) * U = α`. -/
theorem stochasticLowerWeight_calibration (α : ℝ) {L U : ℝ} (hne : L ≠ U) :
    stochasticLowerWeight α L U * L + (1 - stochasticLowerWeight α L U) * U = α := by
  rw [stochasticLowerWeight_def]
  have hsub : L - U ≠ 0 := sub_ne_zero.mpr hne
  field_simp [hsub]
  ring

/-- Expected left-tail posterior probability under the `ε`-shifted randomized threshold (`eq:sto1`,
`main.tex:390–400`) taking value `0` with probability `γ` and `ε > 0` with probability `1 - γ`. -/
theorem stochasticLowerWeight_eps_expected_leftTail {p₀ p₁ : ℝ} (hp₀ : 0 < p₀) (hp₁ : 0 < p₁)
    (n : ℕ) (z : ℝ) {g₁ : ℝ} (hg₁ : 0 < g₁) (α : ℝ) {ε : ℝ} (hε : 0 < ε) :
    let μ := pointNullPosterior p₀ p₁ n z g₁
    let L := incredibilityLower p₀ p₁ n z g₁
    let U := incredibilityUpper p₀ p₁ n z g₁
    let γ := stochasticLowerWeight α L U
    γ * μ.real (Set.Iio 0) + (1 - γ) * μ.real (Set.Iio ε) = α + (1 - γ) * μ.real (Set.Ioo 0 ε) := by
  dsimp only
  set μ := pointNullPosterior p₀ p₁ n z g₁
  set L := incredibilityLower p₀ p₁ n z g₁
  set U := incredibilityUpper p₀ p₁ n z g₁
  set γ := stochasticLowerWeight α L U
  have hprob : IsProbabilityMeasure μ := isProbabilityMeasure_pointNullPosterior hp₀ hp₁ n z hg₁
  have hLU : L < U := by
    have hsub := incredibilityUpper_sub_lower hp₀ hp₁ n z hg₁
    have hpos := (pointNullPostModelProb₀_mem_Ioo hp₀ hp₁ n z hg₁).1
    linarith
  have hunion : Set.Iic (0 : ℝ) ∪ Set.Ioo 0 ε = Set.Iio ε := by
    ext t
    simp only [Set.mem_union, Set.mem_Iic, Set.mem_Ioo, Set.mem_Iio]
    constructor
    · rintro (h1 | ⟨_, h2⟩)
      · exact h1.trans_lt hε
      · exact h2
    · intro h
      rcases le_or_gt t 0 with hle | hgt
      · exact Or.inl hle
      · exact Or.inr ⟨hgt, h⟩
  have hdisj : Disjoint (Set.Iic (0 : ℝ)) (Set.Ioo 0 ε) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge (Set.mem_Iic.mp h1) (Set.mem_Ioo.mp h2).1
  have hU_def : U = μ.real (Set.Iic 0) := incredibilityUpper_def p₀ p₁ n z g₁
  have hL_def : L = μ.real (Set.Iio 0) := incredibilityLower_def p₀ p₁ n z g₁
  have hsplit : μ.real (Set.Iio ε) = U + μ.real (Set.Ioo 0 ε) := by
    rw [← hunion, measureReal_union hdisj measurableSet_Ioo, ← hU_def]
  rw [← hL_def, hsplit]
  have hcal := stochasticLowerWeight_calibration α hLU.ne
  linear_combination hcal

/-- As `ε → 0⁺`, the expected left-tail probability of the `ε`-shifted randomized threshold
converges to `α` (`main.tex:412`). -/
theorem tendsto_stochasticLowerWeight_eps_expected_leftTail {p₀ p₁ : ℝ} (hp₀ : 0 < p₀)
    (hp₁ : 0 < p₁) (n : ℕ) (z : ℝ) {g₁ : ℝ} (hg₁ : 0 < g₁) (α : ℝ) :
    let μ := pointNullPosterior p₀ p₁ n z g₁
    let L := incredibilityLower p₀ p₁ n z g₁
    let U := incredibilityUpper p₀ p₁ n z g₁
    let γ := stochasticLowerWeight α L U
    Tendsto (fun ε : ℝ ↦ γ * μ.real (Set.Iio 0) + (1 - γ) * μ.real (Set.Iio ε))
      (𝓝[>] 0) (𝓝 α) := by
  dsimp only
  set μ := pointNullPosterior p₀ p₁ n z g₁
  set L := incredibilityLower p₀ p₁ n z g₁
  set U := incredibilityUpper p₀ p₁ n z g₁
  set γ := stochasticLowerWeight α L U
  have hprob : IsProbabilityMeasure μ := isProbabilityMeasure_pointNullPosterior hp₀ hp₁ n z hg₁
  have h_eq :
      ∀ᶠ ε : ℝ in 𝓝[>] 0,
        γ * μ.real (Set.Iio 0) + (1 - γ) * μ.real (Set.Iio ε) =
          α + (1 - γ) * μ.real (Set.Ioo 0 ε) := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    exact stochasticLowerWeight_eps_expected_leftTail hp₀ hp₁ n z hg₁ α hε
  refine Tendsto.congr' (EventuallyEq.symm h_eq) ?_
  have h_zero : Tendsto (fun ε : ℝ ↦ μ.real (Set.Ioo 0 ε)) (𝓝[>] 0) (𝓝 0) := by
    have h_eq_cdf :
        ∀ᶠ ε : ℝ in 𝓝[>] 0, μ.real (Set.Ioc 0 ε) = cdf μ ε - cdf μ 0 := by
      filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      have hset : Set.Iic ε \ Set.Iic (0 : ℝ) = Set.Ioc 0 ε := by
        ext t
        simp only [Set.mem_sdiff, Set.mem_Iic, not_le, Set.mem_Ioc]
        exact and_comm
      rw [cdf_eq_real, cdf_eq_real, ← hset,
        measureReal_sdiff (Set.Iic_subset_Iic.mpr hε.le) measurableSet_Iic]
    have h_ioc : Tendsto (fun ε : ℝ ↦ μ.real (Set.Ioc 0 ε)) (𝓝[>] 0) (𝓝 0) := by
      refine Tendsto.congr' (EventuallyEq.symm h_eq_cdf) ?_
      have hrc : ContinuousWithinAt (cdf μ) (Set.Ioi 0) 0 :=
        ((cdf μ).right_continuous 0).mono Set.Ioi_subset_Ici_self
      have hsub := hrc.tendsto.sub (tendsto_const_nhds (x := (cdf μ : ℝ → ℝ) 0))
      simp only [sub_self] at hsub
      exact hsub
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h_ioc
      (fun _ ↦ measureReal_nonneg) (fun _ ↦ measureReal_mono Set.Ioo_subset_Ioc_self)
  have hmul : Tendsto (fun ε : ℝ ↦ α + (1 - γ) * μ.real (Set.Ioo 0 ε)) (𝓝[>] 0)
      (𝓝 (α + (1 - γ) * 0)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.mul h_zero)
  simpa using hmul

end FiniteSampleProperties

section AsymptoticDataIrrelevance

/-- Asymptotic irrelevance of data for randomized one-sided intervals (`main.tex:453–457`): for
fixed `z : ℝ` and `0 < p₀, 0 < p₁, 0 < g₁`, `γ_n → 1 - α` as `n → ∞`, so the zero-exclusion
probability `1 - γ_n → α` regardless of `z`. -/
theorem tendsto_stochasticLowerWeight_atTop {p₀ p₁ : ℝ} (hp₀ : 0 < p₀) (hp₁ : 0 < p₁)
    (z : ℝ) {g₁ : ℝ} (hg₁ : 0 < g₁) (α : ℝ) :
    Tendsto
      (fun n : ℕ ↦ stochasticLowerWeight α
        (incredibilityLower p₀ p₁ n z g₁) (incredibilityUpper p₀ p₁ n z g₁))
      atTop (𝓝 (1 - α)) := by
  have hL := tendsto_incredibilityLower_atTop hp₀ hp₁ z hg₁
  have hU := tendsto_incredibilityUpper_atTop hp₀ hp₁ z hg₁
  have hlim :
      Tendsto
        (fun n : ℕ ↦
          (α - incredibilityUpper p₀ p₁ n z g₁) /
            (incredibilityLower p₀ p₁ n z g₁ - incredibilityUpper p₀ p₁ n z g₁))
        atTop (𝓝 ((α - 1) / (0 - 1))) :=
    (tendsto_const_nhds.sub hU).div (hL.sub hU) (by norm_num)
  have hval : (α - 1) / (0 - 1) = 1 - α := by ring
  rw [hval] at hlim
  simpa [stochasticLowerWeight_def] using hlim

/-- Asymptotic irrelevance of data for randomized two-sided intervals (`main.tex:459–464`): for
fixed `z : ℝ` and `0 < p₀, 0 < p₁, 0 < g₁`, `ψ_n → 1 - α` as `n → ∞`, so the zero-exclusion
probability `1 - ψ_n → α` regardless of `z`. -/
theorem tendsto_stochasticPointNullWeight_atTop {p₀ p₁ : ℝ} (hp₀ : 0 < p₀) (hp₁ : 0 < p₁)
    (z : ℝ) {g₁ : ℝ} (hg₁ : 0 < g₁) (α : ℝ) :
    Tendsto
      (fun n : ℕ ↦ stochasticPointNullWeight α ((pointNullPosterior p₀ p₁ n z g₁).real {0}))
      atTop (𝓝 (1 - α)) := by
  have hq : Tendsto (fun n : ℕ ↦ (pointNullPosterior p₀ p₁ n z g₁).real {0}) atTop (𝓝 1) := by
    simp_rw [pointNullPosterior_real_singleton_zero hp₀ hp₁ _ z hg₁]
    exact tendsto_pointNullPostModelProb₀_atTop hp₀ p₁ z hg₁
  have hlim :
      Tendsto
        (fun n : ℕ ↦
          ((pointNullPosterior p₀ p₁ n z g₁).real {0} - α) /
            (2 * (pointNullPosterior p₀ p₁ n z g₁).real {0} - 1))
        atTop (𝓝 ((1 - α) / (2 * 1 - 1))) :=
    (hq.sub tendsto_const_nhds).div ((tendsto_const_nhds.mul hq).sub tendsto_const_nhds)
      (by norm_num)
  have hval : (1 - α) / (2 * 1 - 1) = 1 - α := by ring
  rw [hval] at hlim
  simpa [stochasticPointNullWeight_def] using hlim

end AsymptoticDataIrrelevance

end Papers.arxiv_2210_00029
