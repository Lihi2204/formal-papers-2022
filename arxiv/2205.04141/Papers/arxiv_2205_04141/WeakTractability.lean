module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Krieg, Paweł Siedlecki, Mario Ullrich,
   and Henryk Woźniakowski, "Exponential tractability of L_2-approximation with function values",
   arXiv:2205.04141 (v2), https://arxiv.org/abs/2205.04141 (Adv. Comput. Math. 49, 18 (2023),
   DOI 10.1007/s10444-023-10021-7). Original paper copyright (c) 2022-2023 the authors, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Papers.arxiv_2205_04141.TractabilityDefs

/-!
# Exponential Uniform Weak and Weak Tractability from Function Values

This module formalizes the equivalence between arbitrary continuous linear information
($\Lambda^{\mathrm{all}}$), nonlinear standard information ($\Lambda^{\mathrm{std}}$), and linear
standard information ($\Lambda^{\mathrm{std\text{-}lin}}$) for exponential uniform weak
tractability (EXP-UWT) and exponential weak tractability (EXP-WT) of multivariate
$L_2$-approximation problems on separable Banach function spaces, building on the
Dolbeault–Krieg–Ullrich $L_2$ sampling bound
(`MeasureTheory.dolbeault_krieg_ullrich_samplingWidth_le` via
`MeasureTheory.exists_nat_linearSamplingWidth_le_tsum_div`) and Pietsch's linear-to-Gelfand width
inequality (`Papers.arxiv_2205_04141.linearWidth_le_two_sqrt_mul_gelfandWidth`).

1. **Sublinear logarithmic complexity transfer for $(\alpha, \beta) \in (0, 1]^2$**: using the
   totalization-free $\ln \max(n, 1)$ formulation, whenever $n^{\mathrm{all}}(\varepsilon, F_d)$ is
   finite on $d \ge 1$, $\varepsilon \in (0, 1)$ and
   $\lim_{d + \varepsilon^{-1} \to \infty}
   \frac{\ln \max(n^{\mathrm{all}}(\varepsilon, F_d), 1)}{d^\alpha +
   (1 + \ln \varepsilon^{-1})^\beta} = 0$
   with $0 < \alpha \le 1$ and $0 < \beta \le 1$, both $n^{\mathrm{std\text{-}lin}}(\varepsilon,
   F_d)$ and $n^{\mathrm{std}}(\varepsilon, F_d)$ are globally finite on $d \ge 1$,
   $\varepsilon \in (0, 1)$ and satisfy the same zero asymptotic limit as
   $d + \varepsilon^{-1} \to \infty$.
2. **Equivalence of EXP-UWT and EXP-WT across information classes**: for every sequence of
   separable Banach spaces $(F_d)_{d \in \mathbb{N}}$ on nonempty measurable domains
   $(D_d, \mu_d)$ continuously embedded into $L_2(D_d, \mu_d)$ with continuous point evaluations,
   EXP-UWT (respectively EXP-WT) holds under $\Lambda^{\mathrm{all}}$ if and only if it holds under
   $\Lambda^{\mathrm{std}}$, and if and only if it holds under $\Lambda^{\mathrm{std\text{-}lin}}$.

## Main declarations

* `Papers.arxiv_2205_04141.stdLinComplexity_ne_top_of_tendsto_log_allComplexity`,
  `Papers.arxiv_2205_04141.stdComplexity_ne_top_of_tendsto_log_allComplexity`: global finiteness
  of linear and nonlinear standard information complexities on $d \ge 1$, $\varepsilon \in (0, 1)$
  from a $(\alpha, \beta) \in (0, 1]^2$ asymptotic decay limit on $n^{\mathrm{all}}$.
* `Papers.arxiv_2205_04141.tendsto_log_stdLinComplexity_of_tendsto_log_allComplexity`,
  `Papers.arxiv_2205_04141.tendsto_log_stdComplexity_of_tendsto_log_allComplexity`: zero
  asymptotic limit transfer from $\ln \max(n^{\mathrm{all}}, 1)$ to
  $\ln \max(n^{\mathrm{std\text{-}lin}}, 1)$ and $\ln \max(n^{\mathrm{std}}, 1)$ for
  $0 < \alpha \le 1$ and $0 < \beta \le 1$.
* `Papers.arxiv_2205_04141.IsExpUWTAll.isExpUWTStdLin`,
  `Papers.arxiv_2205_04141.IsExpUWTAll.isExpUWTStd`,
  `Papers.arxiv_2205_04141.IsExpWTAll.isExpWTStdLin`,
  `Papers.arxiv_2205_04141.IsExpWTAll.isExpWTStd`: transfer of exponential uniform weak
  tractability and exponential weak tractability from $\Lambda^{\mathrm{all}}$ to
  $\Lambda^{\mathrm{std\text{-}lin}}$ and $\Lambda^{\mathrm{std}}$.
* `Papers.arxiv_2205_04141.isExpUWTAll_iff_isExpUWTStd`,
  `Papers.arxiv_2205_04141.isExpUWTAll_iff_isExpUWTStdLin`,
  `Papers.arxiv_2205_04141.isExpUWTStd_iff_isExpUWTStdLin`,
  `Papers.arxiv_2205_04141.isExpWTAll_iff_isExpWTStd`,
  `Papers.arxiv_2205_04141.isExpWTAll_iff_isExpWTStdLin`,
  `Papers.arxiv_2205_04141.isExpWTStd_iff_isExpWTStdLin`: bidirectional equivalences among
  $\Lambda^{\mathrm{all}}$, $\Lambda^{\mathrm{std}}$, and $\Lambda^{\mathrm{std\text{-}lin}}$
  for EXP-UWT and EXP-WT.

## Source correspondence

From `20230202-std-exp-tract.tex`:
* `\label{eq:weak-std}` (Section 3, sublinear logarithmic complexity limit transfer for
  $0 < \alpha, \beta \le 1$):
  `Papers.arxiv_2205_04141.stdLinComplexity_ne_top_of_tendsto_log_allComplexity`,
  `Papers.arxiv_2205_04141.stdComplexity_ne_top_of_tendsto_log_allComplexity`,
  `Papers.arxiv_2205_04141.tendsto_log_stdLinComplexity_of_tendsto_log_allComplexity`,
  `Papers.arxiv_2205_04141.tendsto_log_stdComplexity_of_tendsto_log_allComplexity`.
* `\label{thm:main2}` (Section 3, EXP-UWT and EXP-WT transfer from $\Lambda^{\mathrm{all}}$ to
  $\Lambda^{\mathrm{std}}$ and $\Lambda^{\mathrm{std\text{-}lin}}$):
  `Papers.arxiv_2205_04141.IsExpUWTAll.isExpUWTStdLin`,
  `Papers.arxiv_2205_04141.IsExpUWTAll.isExpUWTStd`,
  `Papers.arxiv_2205_04141.IsExpWTAll.isExpWTStdLin`,
  `Papers.arxiv_2205_04141.IsExpWTAll.isExpWTStd`.
* `\label{sec:notions}` (Section 2, equivalence of EXP-UWT and EXP-WT between
  $\Lambda^{\mathrm{all}}$ and $\Lambda^{\mathrm{std}}$):
  `Papers.arxiv_2205_04141.isExpUWTAll_iff_isExpUWTStd`,
  `Papers.arxiv_2205_04141.isExpUWTAll_iff_isExpUWTStdLin`,
  `Papers.arxiv_2205_04141.isExpUWTStd_iff_isExpUWTStdLin`,
  `Papers.arxiv_2205_04141.isExpWTAll_iff_isExpWTStd`,
  `Papers.arxiv_2205_04141.isExpWTAll_iff_isExpWTStdLin`,
  `Papers.arxiv_2205_04141.isExpWTStd_iff_isExpWTStdLin`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2205_04141

open MeasureTheory TopologicalSpace
open scoped ENNReal NNReal

/-! ### 1. Tail Series and Elementary Asymptotic Helpers -/

section ElementaryHelpers

private lemma sum_range_one_div_sq_le_one {n : ℕ} (hn : 2 ≤ n) (N : ℕ) :
    (∑ j ∈ Finset.range N, (1 / ((n + j : ℕ) : ℝ) ^ 2)) ≤ 1 := by
  set m : ℕ := n - 1
  have hm1 : 1 ≤ m := by omega
  have hmn : m + 1 = n := by omega
  have hterm : ∀ j ∈ Finset.range N,
      1 / ((n + j : ℕ) : ℝ) ^ 2 ≤
        1 / ((m + j : ℕ) : ℝ) - 1 / ((m + (j + 1) : ℕ) : ℝ) := by
    intro j _
    have hmj_pos : (0 : ℝ) < ((m + j : ℕ) : ℝ) := by
      exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one (hm1.trans (Nat.le_add_right m j))
    have hnj_eq : ((m + (j + 1) : ℕ) : ℝ) = ((n + j : ℕ) : ℝ) := by
      exact_mod_cast (by omega : m + (j + 1) = n + j)
    have hnj_pos : (0 : ℝ) < ((n + j : ℕ) : ℝ) := by
      rw [← hnj_eq]
      exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one (by omega : 1 ≤ m + (j + 1))
    have hsub_eq :
        1 / ((m + j : ℕ) : ℝ) - 1 / ((m + (j + 1) : ℕ) : ℝ) =
          1 / (((m + j : ℕ) : ℝ) * ((n + j : ℕ) : ℝ)) := by
      rw [hnj_eq, div_sub_div _ _ hmj_pos.ne' hnj_pos.ne']
      have hdiff : ((n + j : ℕ) : ℝ) - ((m + j : ℕ) : ℝ) = 1 := by
        rw [← hmn]
        push_cast
        ring
      rw [one_mul, mul_one, hdiff]
    rw [hsub_eq]
    refine one_div_le_one_div_of_le (mul_pos hmj_pos hnj_pos) ?_
    have hle : ((m + j : ℕ) : ℝ) ≤ ((n + j : ℕ) : ℝ) := by exact_mod_cast (by omega : m + j ≤ n + j)
    nlinarith
  calc (∑ j ∈ Finset.range N, (1 / ((n + j : ℕ) : ℝ) ^ 2))
      ≤ ∑ j ∈ Finset.range N,
          (1 / ((m + j : ℕ) : ℝ) - 1 / ((m + (j + 1) : ℕ) : ℝ)) := Finset.sum_le_sum hterm
    _ = 1 / ((m + 0 : ℕ) : ℝ) - 1 / ((m + N : ℕ) : ℝ) :=
        Finset.sum_range_sub' (fun j ↦ 1 / ((m + j : ℕ) : ℝ)) N
    _ ≤ 1 / (m : ℝ) := by
        rw [add_zero]
        linarith [show (0 : ℝ) ≤ 1 / ((m + N : ℕ) : ℝ) by positivity]
    _ ≤ 1 := div_le_one_of_le₀ (Nat.one_le_cast.mpr hm1) (Nat.cast_nonneg m)

private lemma summable_one_div_add_sq {n : ℕ} (hn : 2 ≤ n) :
    Summable (fun j : ℕ ↦ 1 / ((n + j : ℕ) : ℝ) ^ 2) :=
  summable_of_sum_range_le (fun _ ↦ by positivity) (sum_range_one_div_sq_le_one hn)

private lemma tsum_one_div_add_sq_le_one {n : ℕ} (hn : 2 ≤ n) :
    (∑' j : ℕ, 1 / ((n + j : ℕ) : ℝ) ^ 2) ≤ 1 :=
  Real.tsum_le_of_sum_range_le (fun _ ↦ by positivity) (sum_range_one_div_sq_le_one hn)

private lemma log_max_one_nonneg (n : ℕ) : 0 ≤ Real.log ((max n 1 : ℕ) : ℝ) :=
  Real.log_nonneg (Nat.one_le_cast.mpr (le_max_right n 1))

private lemma log_toNat_mono_of_ne_top {a b : ℕ∞} (hab : a ≤ b) (hb : b ≠ ⊤) :
    Real.log ((max (ENat.toNat a) 1 : ℕ) : ℝ) ≤
      Real.log ((max (ENat.toNat b) 1 : ℕ) : ℝ) := by
  have ha : a ≠ ⊤ := (hab.trans_lt hb.lt_top).ne
  have hcast : ((ENat.toNat a : ℕ) : ℕ∞) ≤ ((ENat.toNat b : ℕ) : ℕ∞) := by
    rwa [ENat.natCast_toNat ha, ENat.natCast_toNat hb]
  have hle : max (ENat.toNat a) 1 ≤ max (ENat.toNat b) 1 :=
    max_le_max_right 1 (Nat.cast_le.mp hcast)
  have hpos : (0 : ℝ) < ((max (ENat.toNat a) 1 : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ 1))
  exact Real.log_le_log hpos (Nat.cast_le.mpr hle)

private lemma one_lt_one_add_log_inv {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) :
    1 < 1 + Real.log ε⁻¹ := by
  linarith [Real.log_pos ((one_lt_inv₀ hε.1).mpr hε.2)]

private lemma uwt_denom_pos {d : ℕ} (hd : 1 ≤ d) {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
    (α β : ℝ) : 0 < (d : ℝ) ^ α + (1 + Real.log ε⁻¹) ^ β :=
  add_pos (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hd)) α)
    (Real.rpow_pos_of_pos (zero_lt_one.trans (one_lt_one_add_log_inv hε)) β)

private lemma uwt_denom_le_add_inv {d : ℕ} (hd : 1 ≤ d) {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
    {α β : ℝ} (hα1 : α ≤ 1) (hβ1 : β ≤ 1) :
    (d : ℝ) ^ α + (1 + Real.log ε⁻¹) ^ β ≤ (d : ℝ) + ε⁻¹ := by
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hd
  have hL1 : 1 ≤ 1 + Real.log ε⁻¹ := (one_lt_one_add_log_inv hε).le
  have hd_pow : (d : ℝ) ^ α ≤ (d : ℝ) :=
    (Real.rpow_le_rpow_of_exponent_le hd1 hα1).trans_eq (Real.rpow_one _)
  have hL_pow : (1 + Real.log ε⁻¹) ^ β ≤ 1 + Real.log ε⁻¹ :=
    (Real.rpow_le_rpow_of_exponent_le hL1 hβ1).trans_eq (Real.rpow_one _)
  have hlog_inv : 1 + Real.log ε⁻¹ ≤ ε⁻¹ := by
    linarith [Real.log_le_sub_one_of_pos (inv_pos.mpr hε.1)]
  linarith

private lemma le_uwt_denom_of_two_mul_max_le {R α β : ℝ} (hR : 0 < R) (hα : 0 < α) (hβ : 0 < β)
    {d : ℕ} (hd : 1 ≤ d) {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
    (hV : 2 * max (R ^ (1 / α)) (Real.exp (R ^ (1 / β))) ≤ (d : ℝ) + ε⁻¹) :
    R ≤ (d : ℝ) ^ α + (1 + Real.log ε⁻¹) ^ β := by
  have hd_ge : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hd
  have hL_ge : 1 ≤ 1 + Real.log ε⁻¹ := (one_lt_one_add_log_inv hε).le
  have hmax_le : max (R ^ (1 / α)) (Real.exp (R ^ (1 / β))) ≤ ((d : ℝ) + ε⁻¹) / 2 := by
    linarith
  rcases le_total (d : ℝ) ε⁻¹ with hdε | hεd
  · have hexp_le : Real.exp (R ^ (1 / β)) ≤ ε⁻¹ :=
      (le_max_right _ _).trans (hmax_le.trans (by linarith))
    have hlog_R : R ^ (1 / β) ≤ 1 + Real.log ε⁻¹ := by
      have h1 : R ^ (1 / β) ≤ Real.log ε⁻¹ := by
        rw [← Real.log_exp (R ^ (1 / β))]
        exact Real.log_le_log (Real.exp_pos _) hexp_le
      linarith
    have hpow_R : R ≤ (1 + Real.log ε⁻¹) ^ β := by
      calc R = (R ^ (1 / β)) ^ β := by
            rw [← Real.rpow_mul hR.le, one_div_mul_cancel hβ.ne', Real.rpow_one]
        _ ≤ (1 + Real.log ε⁻¹) ^ β := Real.rpow_le_rpow (by positivity) hlog_R hβ.le
    exact hpow_R.trans (le_add_of_nonneg_left (Real.rpow_nonneg (zero_le_one.trans hd_ge) α))
  · have hr_le : R ^ (1 / α) ≤ (d : ℝ) :=
      (le_max_left _ _).trans (hmax_le.trans (by linarith))
    have hpow_R : R ≤ (d : ℝ) ^ α := by
      calc R = (R ^ (1 / α)) ^ α := by
            rw [← Real.rpow_mul hR.le, one_div_mul_cancel hα.ne', Real.rpow_one]
        _ ≤ (d : ℝ) ^ α := Real.rpow_le_rpow (by positivity) hr_le hα.le
    exact hpow_R.trans (le_add_of_nonneg_right (Real.rpow_nonneg (zero_le_one.trans hL_ge) β))

private lemma tendsto_tractabilityFilter_nhds_zero_iff_le (g : ℕ → ℝ → ℝ)
    (hg : ∀ d : ℕ, 1 ≤ d → ∀ ε ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ g d ε) :
    Filter.Tendsto (fun p : TractabilityIndex ↦ g p.1.1 p.1.2) tractabilityFilter (nhds 0) ↔
      ∀ η > (0 : ℝ), ∃ V : ℝ, ∀ d : ℕ, 1 ≤ d → ∀ ε ∈ Set.Ioo (0 : ℝ) 1,
        V ≤ (d : ℝ) + ε⁻¹ → g d ε ≤ η := by
  rw [tractabilityFilter_def, Metric.tendsto_nhds]
  constructor
  · intro h η hη
    obtain ⟨s, hs, hsub⟩ := Filter.mem_comap.mp (h η hη)
    obtain ⟨V, hV⟩ := Filter.mem_atTop_sets.mp hs
    refine ⟨V, fun d hd ε hε hVle ↦ ?_⟩
    have hmem : (⟨(d, ε), ⟨hd, hε⟩⟩ : TractabilityIndex) ∈
        {p : TractabilityIndex | dist (g p.1.1 p.1.2) 0 < η} := hsub (hV _ hVle)
    have hlt : g d ε < η := by
      simpa [Real.dist_0_eq_abs, abs_of_nonneg (hg d hd ε hε)] using hmem
    exact hlt.le
  · intro h η hη
    obtain ⟨V, hV⟩ := h (η / 2) (half_pos hη)
    refine Filter.mem_comap.mpr ⟨Set.Ici V, Filter.Ici_mem_atTop V, fun p hp ↦ ?_⟩
    change dist (g p.1.1 p.1.2) 0 < η
    rw [Real.dist_0_eq_abs, abs_of_nonneg (hg p.1.1 p.2.1 p.1.2 p.2.2)]
    exact (hV p.1.1 p.2.1 p.1.2 p.2.2 hp).trans_lt (half_lt_self hη)

private lemma two_le_of_exp_threshold_le {α h v₀ : ℝ} (hh0 : 0 < h) (hv₀_log2 : Real.log 2 < h * v₀)
    {d k : ℕ} (hd : 1 ≤ d) (hk : Real.exp (h * (v₀ + 2 * (d : ℝ) ^ α + 2)) ≤ (k : ℝ)) :
    2 ≤ k := by
  have hd_pos : 0 < (d : ℝ) ^ α :=
    Real.rpow_pos_of_pos (Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hd)) α
  have harg_gt : Real.log 2 < h * (v₀ + 2 * (d : ℝ) ^ α + 2) :=
    hv₀_log2.trans (by nlinarith)
  have h2_lt : (2 : ℝ) < (k : ℝ) := by
    calc (2 : ℝ) = Real.exp (Real.log 2) := (Real.exp_log zero_lt_two).symm
      _ < Real.exp (h * (v₀ + 2 * (d : ℝ) ^ α + 2)) := Real.exp_lt_exp.mpr harg_gt
      _ ≤ (k : ℝ) := hk
  exact (Nat.cast_lt.mp h2_lt).le

end ElementaryHelpers

/-! ### 2. Width Decay Extraction and Sublinear Logarithmic Limit Transfer -/

section WidthDecayExtraction

variable {𝕜 : Type*} {F : ℕ → Type*} {D : ℕ → Type*} [RCLike 𝕜]
  [∀ d, NormedAddCommGroup (F d)] [∀ d, NormedSpace 𝕜 (F d)]
  [∀ d, MeasurableSpace (D d)] {μ : ∀ d, Measure (D d)}
  [∀ d, FunctionSpaceL2 𝕜 (F d) (D d) (μ d)]

private lemma exists_v0_log_allComplexity_le {α β : ℝ} (hα1 : α ≤ 1) (hβ1 : β ≤ 1)
    (htend : Filter.Tendsto
      (fun p : TractabilityIndex ↦
        Real.log
            ((max (ENat.toNat (allComplexity 𝕜 (F p.1.1) (D p.1.1) (μ p.1.1) p.1.2)) 1 : ℕ) : ℝ) /
          ((p.1.1 : ℝ) ^ α + (1 + Real.log p.1.2⁻¹) ^ β))
      tractabilityFilter (nhds 0))
    {h : ℝ} (hh0 : 0 < h) :
    ∃ v₀ : ℝ, 1 < v₀ ∧ Real.log 2 < h * v₀ ∧
      ∀ d : ℕ, 1 ≤ d → ∀ ε ∈ Set.Ioo (0 : ℝ) 1,
        v₀ ≤ (d : ℝ) ^ α + (1 + Real.log ε⁻¹) ^ β →
          Real.log ((max (ENat.toNat (allComplexity 𝕜 (F d) (D d) (μ d) ε)) 1 : ℕ) : ℝ) ≤
            h * ((d : ℝ) ^ α + (1 + Real.log ε⁻¹) ^ β) := by
  have hchar := (tendsto_tractabilityFilter_nhds_zero_iff_le
    (fun d ε ↦
      Real.log ((max (ENat.toNat (allComplexity 𝕜 (F d) (D d) (μ d) ε)) 1 : ℕ) : ℝ) /
        ((d : ℝ) ^ α + (1 + Real.log ε⁻¹) ^ β))
    (fun d hd ε hε ↦
      div_nonneg (log_max_one_nonneg _) (uwt_denom_pos hd hε α β).le)).mp htend
  obtain ⟨W₁, hW₁⟩ := hchar h hh0
  set v₀ : ℝ := max W₁ (max 2 (Real.log 2 / h + 1))
  have hv₀_gt_one : 1 < v₀ := by
    have h2 : (2 : ℝ) ≤ v₀ := (le_max_left 2 _).trans (le_max_right W₁ _)
    linarith
  have hv₀_log2 : Real.log 2 < h * v₀ := by
    have hgt : Real.log 2 / h < v₀ := by
      have hle : Real.log 2 / h + 1 ≤ v₀ := (le_max_right 2 _).trans (le_max_right W₁ _)
      linarith
    exact (div_lt_iff₀' hh0).mp hgt
  refine ⟨v₀, hv₀_gt_one, hv₀_log2, fun d hd ε hε hv₀_le ↦ ?_⟩
  have hW₁_le : W₁ ≤ (d : ℝ) + ε⁻¹ :=
    (le_max_left W₁ _).trans (hv₀_le.trans (uwt_denom_le_add_inv hd hε hα1 hβ1))
  exact (div_le_iff₀ (uwt_denom_pos hd hε α β)).mp (hW₁ d hd ε hε hW₁_le)

private lemma gelfandWidth_le_of_v0 {α β h v₀ : ℝ} (hα0 : 0 < α) (hβ0 : 0 < β) (hh0 : 0 < h)
    (hv₀_gt_one : 1 < v₀) (hv₀_log2 : Real.log 2 < h * v₀)
    (hfin : ∀ d : ℕ, 1 ≤ d → ∀ ε ∈ Set.Ioo (0 : ℝ) 1,
      allComplexity 𝕜 (F d) (D d) (μ d) ε ≠ ⊤)
    (hv₀ : ∀ d : ℕ, 1 ≤ d → ∀ ε ∈ Set.Ioo (0 : ℝ) 1,
      v₀ ≤ (d : ℝ) ^ α + (1 + Real.log ε⁻¹) ^ β →
        Real.log ((max (ENat.toNat (allComplexity 𝕜 (F d) (D d) (μ d) ε)) 1 : ℕ) : ℝ) ≤
          h * ((d : ℝ) ^ α + (1 + Real.log ε⁻¹) ^ β))
    {d k : ℕ} (hd : 1 ≤ d) (hk : Real.exp (h * (v₀ + 2 * (d : ℝ) ^ α + 2)) ≤ (k : ℝ)) :
    gelfandWidth 𝕜 (F d) (D d) (μ d) k ≤
      Real.exp 1 * Real.exp (-((Real.log k / h - (d : ℝ) ^ α) ^ (1 / β))) := by
  have hk2 : 2 ≤ k := two_le_of_exp_threshold_le hh0 hv₀_log2 hd hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by
    exact_mod_cast Nat.lt_of_lt_of_le (by decide : 0 < 2) hk2
  have hlog_ge : h * (v₀ + 2 * (d : ℝ) ^ α + 2) ≤ Real.log k := by
    rw [← Real.log_exp (h * (v₀ + 2 * (d : ℝ) ^ α + 2))]
    exact Real.log_le_log (Real.exp_pos _) hk
  set X : ℝ := Real.log k / h
  have hX_ge : v₀ + 2 * (d : ℝ) ^ α + 2 ≤ X := (le_div_iff₀' hh0).mpr hlog_ge
  have hd_pow_ge : 1 ≤ (d : ℝ) ^ α := Real.one_le_rpow (Nat.one_le_cast.mpr hd) hα0.le
  have hsub_gt : 1 < X - (d : ℝ) ^ α := by linarith
  set z : ℝ := (X - (d : ℝ) ^ α) ^ (1 / β)
  have hz_gt : 1 < z := Real.one_lt_rpow hsub_gt (one_div_pos.mpr hβ0)
  set ε_k : ℝ := Real.exp (1 - z)
  have hε_mem : ε_k ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (by linarith)⟩
  have hlog_ε : 1 + Real.log ε_k⁻¹ = z := by
    have hinv : ε_k⁻¹ = Real.exp (z - 1) := by
      dsimp [ε_k]
      rw [← Real.exp_neg]
      ring_nf
    rw [hinv, Real.log_exp]
    ring
  have hdenom_eq : (d : ℝ) ^ α + (1 + Real.log ε_k⁻¹) ^ β = X := by
    rw [hlog_ε]
    dsimp [z]
    rw [← Real.rpow_mul (by linarith), one_div_mul_cancel hβ0.ne', Real.rpow_one]
    ring
  have hv₀_le_X : v₀ ≤ X := by linarith
  set m : ℕ := ENat.toNat (allComplexity 𝕜 (F d) (D d) (μ d) ε_k)
  have hlog_all : Real.log ((max m 1 : ℕ) : ℝ) ≤ Real.log k := by
    have h1 := hv₀ d hd ε_k hε_mem (hdenom_eq.symm ▸ hv₀_le_X)
    rw [hdenom_eq] at h1
    refine h1.trans_eq ?_
    dsimp [X]
    exact mul_div_cancel₀ (Real.log k) hh0.ne'
  have hm1_pos : (0 : ℝ) < ((max m 1 : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_right m 1))
  have hmax_le : max m 1 ≤ k :=
    Nat.cast_le.mp ((Real.log_le_log_iff hm1_pos hk_pos).mp hlog_all)
  have hmk : m ≤ k := (le_max_left m 1).trans hmax_le
  have hall_le : allComplexity 𝕜 (F d) (D d) (μ d) ε_k ≤ (k : ℕ∞) := by
    rw [← ENat.natCast_toNat (hfin d hd ε_k hε_mem)]
    exact Nat.cast_le.mpr hmk
  refine (allComplexity_le_nat_iff.mp hall_le).trans_eq ?_
  dsimp [ε_k, z, X]
  rw [sub_eq_add_neg, Real.exp_add]

private lemma linearWidth_le_two_exp_mul_one_div_sq {α β h v₀ : ℝ}
    (hα0 : 0 < α) (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hh0 : 0 < h) (hh16 : h ≤ 1 / 16)
    (hv₀_gt_one : 1 < v₀) (hv₀_log2 : Real.log 2 < h * v₀)
    (hfin : ∀ d : ℕ, 1 ≤ d → ∀ ε ∈ Set.Ioo (0 : ℝ) 1,
      allComplexity 𝕜 (F d) (D d) (μ d) ε ≠ ⊤)
    (hv₀ : ∀ d : ℕ, 1 ≤ d → ∀ ε ∈ Set.Ioo (0 : ℝ) 1,
      v₀ ≤ (d : ℝ) ^ α + (1 + Real.log ε⁻¹) ^ β →
        Real.log ((max (ENat.toNat (allComplexity 𝕜 (F d) (D d) (μ d) ε)) 1 : ℕ) : ℝ) ≤
          h * ((d : ℝ) ^ α + (1 + Real.log ε⁻¹) ^ β))
    {d k : ℕ} (hd : 1 ≤ d) (hk : Real.exp (h * (v₀ + 2 * (d : ℝ) ^ α + 2)) ≤ (k : ℝ)) :
    linearWidth 𝕜 (F d) (D d) (μ d) k ≤
      2 * Real.exp 1 * Real.exp (-(1 / 2) * ((Real.log k / h - (d : ℝ) ^ α) ^ (1 / β))) *
        (1 / (k : ℝ) ^ 2) := by
  have hk2 : 2 ≤ k := two_le_of_exp_threshold_le hh0 hv₀_log2 hd hk
  have hk1 : 1 ≤ k := by omega
  have hk_pos : (0 : ℝ) < (k : ℝ) := by
    exact_mod_cast Nat.lt_of_lt_of_le (by decide : 0 < 2) hk2
  have hgelf := gelfandWidth_le_of_v0 hα0 hβ0 hh0 hv₀_gt_one hv₀_log2 hfin hv₀ hd hk
  have hpietsch := (linearWidth_le_two_sqrt_mul_gelfandWidth (μ d) hk1).trans
    (mul_le_mul_of_nonneg_left hgelf (by positivity))
  set X : ℝ := Real.log k / h
  set z : ℝ := (X - (d : ℝ) ^ α) ^ (1 / β)
  have hlog_ge : h * (v₀ + 2 * (d : ℝ) ^ α + 2) ≤ Real.log k := by
    rw [← Real.log_exp (h * (v₀ + 2 * (d : ℝ) ^ α + 2))]
    exact Real.log_le_log (Real.exp_pos _) hk
  have hX_ge : v₀ + 2 * (d : ℝ) ^ α + 2 ≤ X := (le_div_iff₀' hh0).mpr hlog_ge
  have hd_pow_ge : 1 ≤ (d : ℝ) ^ α := Real.one_le_rpow (Nat.one_le_cast.mpr hd) hα0.le
  have hsub_ge : 1 ≤ X - (d : ℝ) ^ α := by linarith
  have hz_ge_sub : X - (d : ℝ) ^ α ≤ z := by
    calc X - (d : ℝ) ^ α = (X - (d : ℝ) ^ α) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (X - (d : ℝ) ^ α) ^ (1 / β) :=
          Real.rpow_le_rpow_of_exponent_le hsub_ge (one_le_one_div hβ0 hβ1)
  have hz_ge_half : X / 2 ≤ z := by linarith
  have hlog_eq : Real.log k = h * X := by
    dsimp [X]
    exact (mul_div_cancel₀ (Real.log k) hh0.ne').symm
  have hhX_le : h * X ≤ (1 / 16) * X :=
    mul_le_mul_of_nonneg_right hh16 (by linarith)
  have hexp_split : (1 / 2) * Real.log k - z ≤ -(1 / 2) * z - 2 * Real.log k := by
    rw [hlog_eq]
    linarith
  have hsqrt_eq : Real.sqrt k = Real.exp ((1 / 2) * Real.log k) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hk_pos]
    ring_nf
  have hexp_sq : Real.exp (-2 * Real.log k) = 1 / (k : ℝ) ^ 2 := by
    have h2log : -2 * Real.log k = -(Real.log ((k : ℝ) ^ (2 : ℕ))) := by
      rw [Real.log_pow]
      push_cast
      ring
    rw [h2log, Real.exp_neg, Real.exp_log (pow_pos hk_pos 2), one_div]
  refine hpietsch.trans ?_
  calc 2 * Real.sqrt k * (Real.exp 1 * Real.exp (-z))
      = 2 * Real.exp 1 * Real.exp ((1 / 2) * Real.log k - z) := by
          rw [hsqrt_eq, sub_eq_add_neg, Real.exp_add]
          ring
    _ ≤ 2 * Real.exp 1 * Real.exp (-(1 / 2) * z - 2 * Real.log k) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_split) (by positivity)
    _ = 2 * Real.exp 1 * Real.exp (-(1 / 2) * z) * (1 / (k : ℝ) ^ 2) := by
        rw [sub_eq_add_neg, ← neg_mul 2 (Real.log k), Real.exp_add, hexp_sq]
        ring

private lemma summable_linearWidth_of_v0 {α β h v₀ : ℝ}
    (hα0 : 0 < α) (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hh0 : 0 < h) (hh16 : h ≤ 1 / 16)
    (hv₀_gt_one : 1 < v₀) (hv₀_log2 : Real.log 2 < h * v₀)
    (hfin : ∀ d : ℕ, 1 ≤ d → ∀ ε ∈ Set.Ioo (0 : ℝ) 1,
      allComplexity 𝕜 (F d) (D d) (μ d) ε ≠ ⊤)
    (hv₀ : ∀ d : ℕ, 1 ≤ d → ∀ ε ∈ Set.Ioo (0 : ℝ) 1,
      v₀ ≤ (d : ℝ) ^ α + (1 + Real.log ε⁻¹) ^ β →
        Real.log ((max (ENat.toNat (allComplexity 𝕜 (F d) (D d) (μ d) ε)) 1 : ℕ) : ℝ) ≤
          h * ((d : ℝ) ^ α + (1 + Real.log ε⁻¹) ^ β))
    {d : ℕ} (hd : 1 ≤ d) :
    Summable (linearWidth 𝕜 (F d) (D d) (μ d)) := by
  set N₀ : ℕ := ⌈Real.exp (h * (v₀ + 2 * (d : ℝ) ^ α + 2))⌉₊
  have hN₀ : Real.exp (h * (v₀ + 2 * (d : ℝ) ^ α + 2)) ≤ (N₀ : ℝ) := Nat.le_ceil _
  have hN₀2 : 2 ≤ N₀ := two_le_of_exp_threshold_le hh0 hv₀_log2 hd hN₀
  have hshift : Summable (fun j : ℕ ↦ linearWidth 𝕜 (F d) (D d) (μ d) (j + N₀)) := by
    refine Summable.of_nonneg_of_le (fun j ↦ linearWidth_nonneg (j + N₀)) (fun j ↦ ?_)
      ((summable_one_div_add_sq hN₀2).mul_left (2 * Real.exp 1))
    rw [add_comm j N₀]
    have hkj : Real.exp (h * (v₀ + 2 * (d : ℝ) ^ α + 2)) ≤ ((N₀ + j : ℕ) : ℝ) :=
      hN₀.trans (by exact_mod_cast Nat.le_add_right N₀ j)
    have hlin := linearWidth_le_two_exp_mul_one_div_sq hα0 hβ0 hβ1 hh0 hh16
      hv₀_gt_one hv₀_log2 hfin hv₀ hd hkj
    have hexp_le_one :
        Real.exp (-(1 / 2) * ((Real.log (N₀ + j : ℕ) / h - (d : ℝ) ^ α) ^ (1 / β))) ≤ 1 := by
      refine Real.exp_le_one_iff.mpr ?_
      have hlog_ge : h * (v₀ + 2 * (d : ℝ) ^ α + 2) ≤ Real.log (N₀ + j : ℕ) := by
        rw [← Real.log_exp (h * (v₀ + 2 * (d : ℝ) ^ α + 2))]
        exact Real.log_le_log (Real.exp_pos _) hkj
      have hX_ge : v₀ + 2 * (d : ℝ) ^ α + 2 ≤ Real.log (N₀ + j : ℕ) / h :=
        (le_div_iff₀' hh0).mpr hlog_ge
      have hd_nn : 0 ≤ (d : ℝ) ^ α := Real.rpow_nonneg (Nat.cast_nonneg d) α
      have hbase_nn : 0 ≤ Real.log (N₀ + j : ℕ) / h - (d : ℝ) ^ α := by linarith
      have hrpow_nn : 0 ≤ (Real.log (N₀ + j : ℕ) / h - (d : ℝ) ^ α) ^ (1 / β) :=
        Real.rpow_nonneg hbase_nn (1 / β)
      linarith
    exact hlin.trans (mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right (by positivity) hexp_le_one) (by positivity))
  exact (_root_.summable_nat_add_iff N₀).mp hshift

end WidthDecayExtraction

section WeakLimitTransfer

variable {𝕜 : Type*} {F : ℕ → Type*} {D : ℕ → Type*} [RCLike 𝕜]
  [∀ d, NormedAddCommGroup (F d)] [∀ d, NormedSpace 𝕜 (F d)]
  [∀ d, CompleteSpace (F d)] [∀ d, SeparableSpace (F d)]
  [∀ d, MeasurableSpace (D d)] [∀ d, Nonempty (D d)]
  {μ : ∀ d, Measure (D d)} [∀ d, FunctionSpaceL2 𝕜 (F d) (D d) (μ d)]

private lemma exists_nat_linearSamplingWidth_le_two_exp {α β : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hfin : ∀ d : ℕ, 1 ≤ d → ∀ ε ∈ Set.Ioo (0 : ℝ) 1,
      allComplexity 𝕜 (F d) (D d) (μ d) ε ≠ ⊤)
    (htend : Filter.Tendsto
      (fun p : TractabilityIndex ↦
        Real.log
            ((max (ENat.toNat (allComplexity 𝕜 (F p.1.1) (D p.1.1) (μ p.1.1) p.1.2)) 1 : ℕ) : ℝ) /
          ((p.1.1 : ℝ) ^ α + (1 + Real.log p.1.2⁻¹) ^ β))
      tractabilityFilter (nhds 0)) :
    ∃ b : ℕ, 1 ≤ b ∧
      ∀ h ∈ Set.Ioc (0 : ℝ) (1 / 16), ∃ v₀ : ℝ, 1 < v₀ ∧ Real.log 2 < h * v₀ ∧
        ∀ d : ℕ, 1 ≤ d → ∀ n : ℕ,
          Real.exp (h * (v₀ + 2 * (d : ℝ) ^ α + 2)) ≤ (n : ℝ) →
            linearSamplingWidth 𝕜 (F d) (D d) (μ d) (b * n) ≤
              2 * Real.exp 1 *
                Real.exp (-(1 / 2) * ((Real.log n / h - (d : ℝ) ^ α) ^ (1 / β))) := by
  obtain ⟨b, hb1, hDKU⟩ := exists_nat_linearSamplingWidth_le_tsum_div
  refine ⟨b, hb1, fun h hh ↦ ?_⟩
  obtain ⟨v₀, hv₀_gt_one, hv₀_log2, hv₀⟩ := exists_v0_log_allComplexity_le hα1 hβ1 htend hh.1
  refine ⟨v₀, hv₀_gt_one, hv₀_log2, fun d hd n hn ↦ ?_⟩
  have hn2 : 2 ≤ n := two_le_of_exp_threshold_le hh.1 hv₀_log2 hd hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    exact_mod_cast Nat.lt_of_lt_of_le (by decide : 0 < 2) hn2
  have hsum : Summable (linearWidth 𝕜 (F d) (D d) (μ d)) :=
    summable_linearWidth_of_v0 hα0 hβ0 hβ1 hh.1 hh.2 hv₀_gt_one hv₀_log2 hfin hv₀ hd
  have hsum_shift : Summable (fun j : ℕ ↦ linearWidth 𝕜 (F d) (D d) (μ d) (n + j)) := by
    have heq : (fun j : ℕ ↦ linearWidth 𝕜 (F d) (D d) (μ d) (j + n)) =
        fun j : ℕ ↦ linearWidth 𝕜 (F d) (D d) (μ d) (n + j) := by ext j; rw [add_comm]
    exact heq ▸ (_root_.summable_nat_add_iff n).mpr hsum
  set zn : ℝ := (Real.log n / h - (d : ℝ) ^ α) ^ (1 / β)
  set C : ℝ := 2 * Real.exp 1 * Real.exp (-(1 / 2) * zn)
  have hC_nn : 0 ≤ C := by positivity
  have hterm_le : ∀ j : ℕ,
      linearWidth 𝕜 (F d) (D d) (μ d) (n + j) ≤ C * (1 / ((n + j : ℕ) : ℝ) ^ 2) := by
    intro j
    have hnj : Real.exp (h * (v₀ + 2 * (d : ℝ) ^ α + 2)) ≤ ((n + j : ℕ) : ℝ) :=
      hn.trans (by exact_mod_cast Nat.le_add_right n j)
    have hlin := linearWidth_le_two_exp_mul_one_div_sq hα0 hβ0 hβ1 hh.1 hh.2
      hv₀_gt_one hv₀_log2 hfin hv₀ hd hnj
    have hzn_le : zn ≤ (Real.log (n + j : ℕ) / h - (d : ℝ) ^ α) ^ (1 / β) := by
      have hlog_ge : h * (v₀ + 2 * (d : ℝ) ^ α + 2) ≤ Real.log n := by
        rw [← Real.log_exp (h * (v₀ + 2 * (d : ℝ) ^ α + 2))]
        exact Real.log_le_log (Real.exp_pos _) hn
      have hX_ge : v₀ + 2 * (d : ℝ) ^ α + 2 ≤ Real.log n / h := (le_div_iff₀' hh.1).mpr hlog_ge
      have hd_nn : 0 ≤ (d : ℝ) ^ α := Real.rpow_nonneg (Nat.cast_nonneg d) α
      have hlog_mono : Real.log n ≤ Real.log (n + j : ℕ) :=
        Real.log_le_log hn_pos (by exact_mod_cast Nat.le_add_right n j)
      have hdiv_mono : Real.log n / h ≤ Real.log (n + j : ℕ) / h :=
        div_le_div_of_nonneg_right hlog_mono hh.1.le
      exact Real.rpow_le_rpow (by linarith) (by linarith) (one_div_nonneg.mpr hβ0.le)
    have hexp_le :
        Real.exp (-(1 / 2) * ((Real.log (n + j : ℕ) / h - (d : ℝ) ^ α) ^ (1 / β))) ≤
          Real.exp (-(1 / 2) * zn) :=
      Real.exp_le_exp.mpr (by linarith)
    exact hlin.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hexp_le (by positivity)) (by positivity))
  have htsum_le : (∑' j : ℕ, linearWidth 𝕜 (F d) (D d) (μ d) (n + j)) ≤ C := by
    calc (∑' j : ℕ, linearWidth 𝕜 (F d) (D d) (μ d) (n + j))
        ≤ ∑' j : ℕ, C * (1 / ((n + j : ℕ) : ℝ) ^ 2) :=
          hsum_shift.tsum_le_tsum hterm_le ((summable_one_div_add_sq hn2).mul_left C)
      _ = C * ∑' j : ℕ, 1 / ((n + j : ℕ) : ℝ) ^ 2 := tsum_mul_left
      _ ≤ C * 1 := mul_le_mul_of_nonneg_left (tsum_one_div_add_sq_le_one hn2) hC_nn
      _ = C := mul_one C
  have hinv_le_one : (n : ℝ)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (by exact_mod_cast (by omega : 1 ≤ n))
  have htsum_nn : 0 ≤ ∑' j : ℕ, linearWidth 𝕜 (F d) (D d) (μ d) (n + j) :=
    tsum_nonneg fun j ↦ linearWidth_nonneg (n + j)
  calc linearSamplingWidth 𝕜 (F d) (D d) (μ d) (b * n)
      ≤ (n : ℝ)⁻¹ * ∑' j : ℕ, linearWidth 𝕜 (F d) (D d) (μ d) (n + j) :=
        hDKU 𝕜 (F d) (D d) (μ d) n hn2 hsum
    _ ≤ 1 * ∑' j : ℕ, linearWidth 𝕜 (F d) (D d) (μ d) (n + j) :=
        mul_le_mul_of_nonneg_right hinv_le_one htsum_nn
    _ ≤ C := by rwa [one_mul]

/-- If $n^{\mathrm{all}}(\varepsilon, F_d)$ is finite for all $d \ge 1$ and $\varepsilon \in (0, 1)$
and satisfies
$\lim_{d + \varepsilon^{-1} \to \infty}
\frac{\ln \max(n^{\mathrm{all}}(\varepsilon, F_d), 1)}{d^\alpha +
(1 + \ln \varepsilon^{-1})^\beta} = 0$
for some $0 < \alpha \le 1$ and $0 < \beta \le 1$, then $n^{\mathrm{std\text{-}lin}}(\varepsilon,
F_d)$ is finite for every $d \ge 1$ and $\varepsilon \in (0, 1)$. -/
theorem stdLinComplexity_ne_top_of_tendsto_log_allComplexity {α β : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hfin : ∀ d : ℕ, 1 ≤ d → ∀ ε ∈ Set.Ioo (0 : ℝ) 1,
      allComplexity 𝕜 (F d) (D d) (μ d) ε ≠ ⊤)
    (htend : Filter.Tendsto
      (fun p : TractabilityIndex ↦
        Real.log
            ((max (ENat.toNat (allComplexity 𝕜 (F p.1.1) (D p.1.1) (μ p.1.1) p.1.2)) 1 : ℕ) : ℝ) /
          ((p.1.1 : ℝ) ^ α + (1 + Real.log p.1.2⁻¹) ^ β))
      tractabilityFilter (nhds 0))
    {d : ℕ} (hd : 1 ≤ d) {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) :
    stdLinComplexity 𝕜 (F d) (D d) (μ d) ε ≠ ⊤ := by
  obtain ⟨b, _, hmain⟩ :=
    exists_nat_linearSamplingWidth_le_two_exp hα0 hα1 hβ0 hβ1 hfin htend
  set h : ℝ := 1 / 16
  have hh_mem : h ∈ Set.Ioc (0 : ℝ) (1 / 16) := ⟨by norm_num, le_rfl⟩
  obtain ⟨v₀, _, _, hv₀⟩ := hmain h hh_mem
  have hexp1_ge : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp zero_le_one
  have hquot_gt : 1 < 2 * Real.exp 1 / ε := by
    rw [one_lt_div hε.1]
    linarith [hε.2]
  set Lε : ℝ := Real.log (2 * Real.exp 1 / ε)
  have hLε_pos : 0 < Lε := Real.log_pos hquot_gt
  set R_a : ℝ := max (Real.exp (h * (v₀ + 2 * (d : ℝ) ^ α + 2)))
    (Real.exp (h * ((d : ℝ) ^ α + (2 * Lε) ^ β)))
  set n : ℕ := ⌈R_a⌉₊
  have hn_thr : Real.exp (h * (v₀ + 2 * (d : ℝ) ^ α + 2)) ≤ (n : ℝ) :=
    (le_max_left _ _).trans (Nat.le_ceil R_a)
  have hn_err : Real.exp (h * ((d : ℝ) ^ α + (2 * Lε) ^ β)) ≤ (n : ℝ) :=
    (le_max_right _ _).trans (Nat.le_ceil R_a)
  have hn_pos : (0 : ℝ) < (n : ℝ) := (Real.exp_pos _).trans_le hn_thr
  have hlog_n : h * ((d : ℝ) ^ α + (2 * Lε) ^ β) ≤ Real.log n := by
    rw [← Real.log_exp (h * ((d : ℝ) ^ α + (2 * Lε) ^ β))]
    exact Real.log_le_log (Real.exp_pos _) hn_err
  have hsub_ge : (2 * Lε) ^ β ≤ Real.log n / h - (d : ℝ) ^ α := by
    have hdiv : (d : ℝ) ^ α + (2 * Lε) ^ β ≤ Real.log n / h :=
      (le_div_iff₀' hh_mem.1).mpr hlog_n
    linarith
  have hz_ge : 2 * Lε ≤ (Real.log n / h - (d : ℝ) ^ α) ^ (1 / β) := by
    calc 2 * Lε = ((2 * Lε) ^ β) ^ (1 / β) := by
          rw [← Real.rpow_mul (by positivity), mul_one_div_cancel hβ0.ne', Real.rpow_one]
      _ ≤ (Real.log n / h - (d : ℝ) ^ α) ^ (1 / β) :=
          Real.rpow_le_rpow (by positivity) hsub_ge (one_div_nonneg.mpr hβ0.le)
  have hwidth_le : linearSamplingWidth 𝕜 (F d) (D d) (μ d) (b * n) ≤ ε := by
    refine (hv₀ d hd n hn_thr).trans ?_
    calc 2 * Real.exp 1 * Real.exp (-(1 / 2) * ((Real.log n / h - (d : ℝ) ^ α) ^ (1 / β)))
        ≤ 2 * Real.exp 1 * Real.exp (-Lε) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity)
      _ = ε := by
          dsimp [Lε]
          rw [Real.exp_neg, Real.exp_log (zero_lt_one.trans hquot_gt), inv_div]
          exact mul_div_cancel₀ ε (by positivity)
  exact stdLinComplexity_ne_top_iff.mpr ⟨b * n, hwidth_le⟩

/-- If $n^{\mathrm{all}}(\varepsilon, F_d)$ is finite for all $d \ge 1$ and $\varepsilon \in (0, 1)$
and satisfies
$\lim_{d + \varepsilon^{-1} \to \infty}
\frac{\ln \max(n^{\mathrm{all}}(\varepsilon, F_d), 1)}{d^\alpha +
(1 + \ln \varepsilon^{-1})^\beta} = 0$
for some $0 < \alpha \le 1$ and $0 < \beta \le 1$, then $n^{\mathrm{std}}(\varepsilon, F_d)$ is
finite for every $d \ge 1$ and $\varepsilon \in (0, 1)$. -/
theorem stdComplexity_ne_top_of_tendsto_log_allComplexity {α β : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hfin : ∀ d : ℕ, 1 ≤ d → ∀ ε ∈ Set.Ioo (0 : ℝ) 1,
      allComplexity 𝕜 (F d) (D d) (μ d) ε ≠ ⊤)
    (htend : Filter.Tendsto
      (fun p : TractabilityIndex ↦
        Real.log
            ((max (ENat.toNat (allComplexity 𝕜 (F p.1.1) (D p.1.1) (μ p.1.1) p.1.2)) 1 : ℕ) : ℝ) /
          ((p.1.1 : ℝ) ^ α + (1 + Real.log p.1.2⁻¹) ^ β))
      tractabilityFilter (nhds 0))
    {d : ℕ} (hd : 1 ≤ d) {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) :
    stdComplexity 𝕜 (F d) (D d) (μ d) ε ≠ ⊤ :=
  ((stdComplexity_le_stdLinComplexity ε).trans_lt
    (stdLinComplexity_ne_top_of_tendsto_log_allComplexity
      hα0 hα1 hβ0 hβ1 hfin htend hd hε).lt_top).ne

/-- **Sublinear logarithmic limit transfer to linear standard information**: if
$n^{\mathrm{all}}(\varepsilon, F_d)$ is finite for all $d \ge 1$ and $\varepsilon \in (0, 1)$ and
$\lim_{d + \varepsilon^{-1} \to \infty}
\frac{\ln \max(n^{\mathrm{all}}(\varepsilon, F_d), 1)}{d^\alpha +
(1 + \ln \varepsilon^{-1})^\beta} = 0$
for $0 < \alpha \le 1$ and $0 < \beta \le 1$, then
$\lim_{d + \varepsilon^{-1} \to \infty}
\frac{\ln \max(n^{\mathrm{std\text{-}lin}}(\varepsilon, F_d), 1)}{d^\alpha +
(1 + \ln \varepsilon^{-1})^\beta} = 0$. -/
theorem tendsto_log_stdLinComplexity_of_tendsto_log_allComplexity {α β : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hfin : ∀ d : ℕ, 1 ≤ d → ∀ ε ∈ Set.Ioo (0 : ℝ) 1,
      allComplexity 𝕜 (F d) (D d) (μ d) ε ≠ ⊤)
    (htend : Filter.Tendsto
      (fun p : TractabilityIndex ↦
        Real.log
            ((max (ENat.toNat (allComplexity 𝕜 (F p.1.1) (D p.1.1) (μ p.1.1) p.1.2)) 1 : ℕ) : ℝ) /
          ((p.1.1 : ℝ) ^ α + (1 + Real.log p.1.2⁻¹) ^ β))
      tractabilityFilter (nhds 0)) :
    Filter.Tendsto
      (fun p : TractabilityIndex ↦
        Real.log
            ((max (ENat.toNat (stdLinComplexity 𝕜 (F p.1.1) (D p.1.1) (μ p.1.1) p.1.2)) 1 : ℕ) :
              ℝ) /
          ((p.1.1 : ℝ) ^ α + (1 + Real.log p.1.2⁻¹) ^ β))
      tractabilityFilter (nhds 0) := by
  obtain ⟨b, hb1, hmain⟩ :=
    exists_nat_linearSamplingWidth_le_two_exp hα0 hα1 hβ0 hβ1 hfin htend
  refine (tendsto_tractabilityFilter_nhds_zero_iff_le
    (fun d ε ↦
      Real.log ((max (ENat.toNat (stdLinComplexity 𝕜 (F d) (D d) (μ d) ε)) 1 : ℕ) : ℝ) /
        ((d : ℝ) ^ α + (1 + Real.log ε⁻¹) ^ β))
    (fun d hd ε hε ↦
      div_nonneg (log_max_one_nonneg _) (uwt_denom_pos hd hε α β).le)).mpr ?_
  intro η hη
  set h : ℝ := min (η / 5) (1 / 16)
  have hh0 : 0 < h := lt_min (by positivity) (by norm_num)
  have hh16 : h ≤ 1 / 16 := min_le_right _ _
  have h5h : 5 * h ≤ η := by
    have hle : h ≤ η / 5 := min_le_left _ _
    linarith
  obtain ⟨v₀, hv₀_gt_one, _, hv₀⟩ := hmain h ⟨hh0, hh16⟩
  have hb_cast : (1 : ℝ) ≤ (b : ℝ) := Nat.one_le_cast.mpr hb1
  have h2b_ge : (2 : ℝ) ≤ 2 * (b : ℝ) := by linarith
  have hlog2b_nn : 0 ≤ Real.log (2 * (b : ℝ)) := Real.log_nonneg (by linarith)
  set R_S : ℝ := max (v₀ + 2) (Real.log (2 * (b : ℝ)) / h + 1)
  have hR_S_pos : 0 < R_S := by
    have h1 : v₀ + 2 ≤ R_S := le_max_left _ _
    linarith
  set V : ℝ := 2 * max (R_S ^ (1 / α)) (Real.exp (R_S ^ (1 / β)))
  refine ⟨V, fun d hd ε hε hVle ↦ ?_⟩
  set S : ℝ := (d : ℝ) ^ α + (1 + Real.log ε⁻¹) ^ β
  have hS_pos : 0 < S := uwt_denom_pos hd hε α β
  have hR_le_S : R_S ≤ S := le_uwt_denom_of_two_mul_max_le hR_S_pos hα0 hβ0 hd hε hVle
  have hv₀2_le_S : v₀ + 2 ≤ S := (le_max_left _ _).trans hR_le_S
  set n : ℕ := ⌈Real.exp (4 * h * S)⌉₊
  have hn_ge_exp : Real.exp (4 * h * S) ≤ (n : ℝ) := Nat.le_ceil _
  have hn_pos : (0 : ℝ) < (n : ℝ) := (Real.exp_pos _).trans_le hn_ge_exp
  have hn_thr : Real.exp (h * (v₀ + 2 * (d : ℝ) ^ α + 2)) ≤ (n : ℝ) := by
    refine (Real.exp_le_exp.mpr ?_).trans hn_ge_exp
    have hL_nn : 0 ≤ (1 + Real.log ε⁻¹) ^ β :=
      Real.rpow_nonneg (zero_lt_one.trans (one_lt_one_add_log_inv hε)).le β
    have hd_le_S : (d : ℝ) ^ α ≤ S := by dsimp [S]; linarith
    have h4S : v₀ + 2 * (d : ℝ) ^ α + 2 ≤ 4 * S := by linarith
    exact (mul_le_mul_of_nonneg_left h4S hh0.le).trans_eq (by ring)
  have hlog_n : 4 * S ≤ Real.log n / h := by
    refine (le_div_iff₀' hh0).mpr ?_
    rw [show h * (4 * S) = 4 * h * S by ring, ← Real.log_exp (4 * h * S)]
    exact Real.log_le_log (Real.exp_pos _) hn_ge_exp
  have hL_gt : 1 < 1 + Real.log ε⁻¹ := one_lt_one_add_log_inv hε
  have h4L_pow : (4 * (1 + Real.log ε⁻¹)) ^ β ≤ Real.log n / h - (d : ℝ) ^ α := by
    have h4_pow : (4 : ℝ) ^ β ≤ 4 :=
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) hβ1).trans_eq (Real.rpow_one 4)
    have hmul : (4 * (1 + Real.log ε⁻¹)) ^ β ≤ 4 * (1 + Real.log ε⁻¹) ^ β := by
      rw [Real.mul_rpow (by norm_num) (zero_lt_one.trans hL_gt).le]
      exact mul_le_mul_of_nonneg_right h4_pow
        (Real.rpow_nonneg (zero_lt_one.trans hL_gt).le β)
    have hd_nn : 0 ≤ (d : ℝ) ^ α := Real.rpow_nonneg (Nat.cast_nonneg d) α
    dsimp [S] at hlog_n
    linarith
  have hz_ge : 4 * (1 + Real.log ε⁻¹) ≤ (Real.log n / h - (d : ℝ) ^ α) ^ (1 / β) := by
    calc 4 * (1 + Real.log ε⁻¹)
        = ((4 * (1 + Real.log ε⁻¹)) ^ β) ^ (1 / β) := by
            rw [← Real.rpow_mul (by positivity), mul_one_div_cancel hβ0.ne', Real.rpow_one]
      _ ≤ (Real.log n / h - (d : ℝ) ^ α) ^ (1 / β) :=
          Real.rpow_le_rpow (by positivity) h4L_pow (one_div_nonneg.mpr hβ0.le)
  have hwidth_le : linearSamplingWidth 𝕜 (F d) (D d) (μ d) (b * n) ≤ ε := by
    refine (hv₀ d hd n hn_thr).trans ?_
    have h2_le_e : (2 : ℝ) ≤ Real.exp 1 := by
      linarith [Real.add_one_le_exp (1 : ℝ)]
    have h2e_le : 2 * Real.exp 1 ≤ Real.exp 2 := by
      calc 2 * Real.exp 1 ≤ Real.exp 1 * Real.exp 1 :=
            mul_le_mul_of_nonneg_right h2_le_e (Real.exp_nonneg 1)
        _ = Real.exp 2 := by rw [← Real.exp_add]; norm_num
    have hlog_inv_pos : 0 < Real.log ε⁻¹ := Real.log_pos ((one_lt_inv₀ hε.1).mpr hε.2)
    have hexp_le : 2 - (1 / 2) * ((Real.log n / h - (d : ℝ) ^ α) ^ (1 / β)) ≤ Real.log ε := by
      rw [← neg_neg (Real.log ε), ← Real.log_inv]
      linarith
    calc 2 * Real.exp 1 * Real.exp (-(1 / 2) * ((Real.log n / h - (d : ℝ) ^ α) ^ (1 / β)))
        ≤ Real.exp 2 * Real.exp (-(1 / 2) * ((Real.log n / h - (d : ℝ) ^ α) ^ (1 / β))) :=
          mul_le_mul_of_nonneg_right h2e_le (Real.exp_nonneg _)
      _ = Real.exp (2 - (1 / 2) * ((Real.log n / h - (d : ℝ) ^ α) ^ (1 / β))) := by
          rw [← Real.exp_add]
          congr 1
          ring
      _ ≤ Real.exp (Real.log ε) := Real.exp_le_exp.mpr hexp_le
      _ = ε := Real.exp_log hε.1
  have hstd_le : stdLinComplexity 𝕜 (F d) (D d) (μ d) ε ≤ ((b * n : ℕ) : ℕ∞) :=
    stdLinComplexity_le_nat_of_linearSamplingWidth_le hwidth_le
  have hn_lt : (n : ℝ) ≤ 2 * Real.exp (4 * h * S) := by
    have h1 : (n : ℝ) < Real.exp (4 * h * S) + 1 := Nat.ceil_lt_add_one (by positivity)
    have h2 : (1 : ℝ) ≤ Real.exp (4 * h * S) := Real.one_le_exp (by positivity)
    linarith
  have hbn_le : ((b * n : ℕ) : ℝ) ≤ (2 * (b : ℝ)) * Real.exp (4 * h * S) := by
    push_cast
    calc (b : ℝ) * (n : ℝ) ≤ (b : ℝ) * (2 * Real.exp (4 * h * S)) :=
          mul_le_mul_of_nonneg_left hn_lt (Nat.cast_nonneg b)
      _ = (2 * (b : ℝ)) * Real.exp (4 * h * S) := by ring
  have hbn1 : 1 ≤ b * n := by
    have hn1 : 1 ≤ n := Nat.one_le_of_lt (by exact_mod_cast hn_pos)
    exact one_le_mul_of_one_le_of_one_le hb1 hn1
  have hlog_std :
      Real.log ((max (ENat.toNat (stdLinComplexity 𝕜 (F d) (D d) (μ d) ε)) 1 : ℕ) : ℝ) ≤
        Real.log (2 * (b : ℝ)) + 4 * h * S := by
    have h1 :
        Real.log ((max (ENat.toNat (stdLinComplexity 𝕜 (F d) (D d) (μ d) ε)) 1 : ℕ) : ℝ) ≤
          Real.log ((b * n : ℕ) : ℝ) := by
      have hmono := log_toNat_mono_of_ne_top hstd_le (ENat.natCast_lt_top (b * n)).ne
      rwa [ENat.toNat_natCast, max_eq_left hbn1] at hmono
    have hbn_pos : (0 : ℝ) < ((b * n : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hbn1)
    have h2 : Real.log ((b * n : ℕ) : ℝ) ≤ Real.log (2 * (b : ℝ)) + 4 * h * S := by
      calc Real.log ((b * n : ℕ) : ℝ)
          ≤ Real.log ((2 * (b : ℝ)) * Real.exp (4 * h * S)) := Real.log_le_log hbn_pos hbn_le
        _ = Real.log (2 * (b : ℝ)) + 4 * h * S := by
            rw [Real.log_mul (by linarith) (Real.exp_ne_zero _), Real.log_exp]
    exact h1.trans h2
  have hrem_le : Real.log (2 * (b : ℝ)) / S ≤ h := by
    have hdiv_le : Real.log (2 * (b : ℝ)) / h < S := by
      have h1 : Real.log (2 * (b : ℝ)) / h + 1 ≤ S := (le_max_right _ _).trans hR_le_S
      linarith
    exact (div_le_iff₀ hS_pos).mpr ((div_lt_iff₀' hh0).mp hdiv_le).le
  calc Real.log ((max (ENat.toNat (stdLinComplexity 𝕜 (F d) (D d) (μ d) ε)) 1 : ℕ) : ℝ) / S
      ≤ (Real.log (2 * (b : ℝ)) + 4 * h * S) / S :=
        div_le_div_of_nonneg_right hlog_std hS_pos.le
    _ = Real.log (2 * (b : ℝ)) / S + 4 * h := by
        rw [add_div, mul_div_cancel_right₀ _ hS_pos.ne']
    _ ≤ η := by linarith

/-- **Sublinear logarithmic limit transfer to nonlinear standard information**: if
$n^{\mathrm{all}}(\varepsilon, F_d)$ is finite for all $d \ge 1$ and $\varepsilon \in (0, 1)$ and
$\lim_{d + \varepsilon^{-1} \to \infty}
\frac{\ln \max(n^{\mathrm{all}}(\varepsilon, F_d), 1)}{d^\alpha +
(1 + \ln \varepsilon^{-1})^\beta} = 0$
for $0 < \alpha \le 1$ and $0 < \beta \le 1$, then
$\lim_{d + \varepsilon^{-1} \to \infty}
\frac{\ln \max(n^{\mathrm{std}}(\varepsilon, F_d), 1)}{d^\alpha +
(1 + \ln \varepsilon^{-1})^\beta} = 0$. -/
theorem tendsto_log_stdComplexity_of_tendsto_log_allComplexity {α β : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hfin : ∀ d : ℕ, 1 ≤ d → ∀ ε ∈ Set.Ioo (0 : ℝ) 1,
      allComplexity 𝕜 (F d) (D d) (μ d) ε ≠ ⊤)
    (htend : Filter.Tendsto
      (fun p : TractabilityIndex ↦
        Real.log
            ((max (ENat.toNat (allComplexity 𝕜 (F p.1.1) (D p.1.1) (μ p.1.1) p.1.2)) 1 : ℕ) : ℝ) /
          ((p.1.1 : ℝ) ^ α + (1 + Real.log p.1.2⁻¹) ^ β))
      tractabilityFilter (nhds 0)) :
    Filter.Tendsto
      (fun p : TractabilityIndex ↦
        Real.log
            ((max (ENat.toNat (stdComplexity 𝕜 (F p.1.1) (D p.1.1) (μ p.1.1) p.1.2)) 1 : ℕ) : ℝ) /
          ((p.1.1 : ℝ) ^ α + (1 + Real.log p.1.2⁻¹) ^ β))
      tractabilityFilter (nhds 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_log_stdLinComplexity_of_tendsto_log_allComplexity hα0 hα1 hβ0 hβ1 hfin htend)
    (fun p ↦ div_nonneg (log_max_one_nonneg _) (uwt_denom_pos p.2.1 p.2.2 α β).le)
    (fun p ↦ div_le_div_of_nonneg_right
      (log_toNat_mono_of_ne_top (stdComplexity_le_stdLinComplexity p.1.2)
        (stdLinComplexity_ne_top_of_tendsto_log_allComplexity
          hα0 hα1 hβ0 hβ1 hfin htend p.2.1 p.2.2))
      (uwt_denom_pos p.2.1 p.2.2 α β).le)

/-! ### 3. Equivalences for Exponential Uniform Weak and Weak Tractability -/

/-- **Exponential uniform weak tractability transfer to linear standard information**: if a
multivariate $L_2$-approximation problem on separable Banach function spaces is exponentially
uniformly weakly tractable under $\Lambda^{\mathrm{all}}$, then it is exponentially uniformly
weakly tractable under $\Lambda^{\mathrm{std\text{-}lin}}$. -/
theorem IsExpUWTAll.isExpUWTStdLin (h : IsExpUWTAll 𝕜 F D μ) : IsExpUWTStdLin 𝕜 F D μ := by
  rw [isExpUWTAll_def, isExpUWTComplexity_def] at h
  rw [isExpUWTStdLin_def, isExpUWTComplexity_def]
  refine ⟨fun d hd ε hε ↦ stdLinComplexity_ne_top_of_tendsto_log_allComplexity
    zero_lt_one le_rfl zero_lt_one le_rfl h.1 (h.2 1 zero_lt_one 1 zero_lt_one) hd hε,
    fun α hα β hβ ↦ ?_⟩
  set α' : ℝ := min α 1
  set β' : ℝ := min β 1
  have hα'0 : 0 < α' := lt_min hα zero_lt_one
  have hα'1 : α' ≤ 1 := min_le_right α 1
  have hβ'0 : 0 < β' := lt_min hβ zero_lt_one
  have hβ'1 : β' ≤ 1 := min_le_right β 1
  have htend' := tendsto_log_stdLinComplexity_of_tendsto_log_allComplexity
    hα'0 hα'1 hβ'0 hβ'1 h.1 (h.2 α' hα'0 β' hβ'0)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htend'
    (fun p ↦ div_nonneg (log_max_one_nonneg _) (uwt_denom_pos p.2.1 p.2.2 α β).le)
    (fun p ↦ ?_)
  have hd_mono : (p.1.1 : ℝ) ^ α' ≤ (p.1.1 : ℝ) ^ α :=
    Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr p.2.1) (min_le_left α 1)
  have hL_mono : (1 + Real.log p.1.2⁻¹) ^ β' ≤ (1 + Real.log p.1.2⁻¹) ^ β :=
    Real.rpow_le_rpow_of_exponent_le (one_lt_one_add_log_inv p.2.2).le (min_le_left β 1)
  exact div_le_div_of_nonneg_left (log_max_one_nonneg _)
    (uwt_denom_pos p.2.1 p.2.2 α' β') (add_le_add hd_mono hL_mono)

/-- **Exponential uniform weak tractability transfer to standard information**: if a multivariate
$L_2$-approximation problem on separable Banach function spaces is exponentially uniformly weakly
tractable under $\Lambda^{\mathrm{all}}$, then it is exponentially uniformly weakly tractable under
$\Lambda^{\mathrm{std}}$. -/
theorem IsExpUWTAll.isExpUWTStd (h : IsExpUWTAll 𝕜 F D μ) : IsExpUWTStd 𝕜 F D μ :=
  h.isExpUWTStdLin.isExpUWTStd

/-- **Exponential weak tractability transfer to linear standard information**: if a multivariate
$L_2$-approximation problem on separable Banach function spaces is exponentially weakly tractable
under $\Lambda^{\mathrm{all}}$, then it is exponentially weakly tractable under
$\Lambda^{\mathrm{std\text{-}lin}}$. -/
theorem IsExpWTAll.isExpWTStdLin (h : IsExpWTAll 𝕜 F D μ) : IsExpWTStdLin 𝕜 F D μ := by
  rw [isExpWTAll_def, isExpWTComplexity_def] at h
  rw [isExpWTStdLin_def, isExpWTComplexity_def]
  have htend1 : Filter.Tendsto
      (fun p : TractabilityIndex ↦
        Real.log
            ((max (ENat.toNat (allComplexity 𝕜 (F p.1.1) (D p.1.1) (μ p.1.1) p.1.2)) 1 : ℕ) : ℝ) /
          ((p.1.1 : ℝ) ^ (1 : ℝ) + (1 + Real.log p.1.2⁻¹) ^ (1 : ℝ)))
      tractabilityFilter (nhds 0) := by
    simpa only [Real.rpow_one] using h.2
  refine ⟨fun d hd ε hε ↦ stdLinComplexity_ne_top_of_tendsto_log_allComplexity
    zero_lt_one le_rfl zero_lt_one le_rfl h.1 htend1 hd hε, ?_⟩
  simpa only [Real.rpow_one] using
    tendsto_log_stdLinComplexity_of_tendsto_log_allComplexity
      zero_lt_one le_rfl zero_lt_one le_rfl h.1 htend1

/-- **Exponential weak tractability transfer to standard information**: if a multivariate
$L_2$-approximation problem on separable Banach function spaces is exponentially weakly tractable
under $\Lambda^{\mathrm{all}}$, then it is exponentially weakly tractable under
$\Lambda^{\mathrm{std}}$. -/
theorem IsExpWTAll.isExpWTStd (h : IsExpWTAll 𝕜 F D μ) : IsExpWTStd 𝕜 F D μ :=
  h.isExpWTStdLin.isExpWTStd

/-- On separable Banach function spaces over nonempty measurable domains, exponential uniform weak
tractability for $\Lambda^{\mathrm{all}}$ is equivalent to exponential uniform weak tractability
for $\Lambda^{\mathrm{std}}$. -/
theorem isExpUWTAll_iff_isExpUWTStd :
    IsExpUWTAll 𝕜 F D μ ↔ IsExpUWTStd 𝕜 F D μ :=
  ⟨IsExpUWTAll.isExpUWTStd, IsExpUWTStd.isExpUWTAll⟩

/-- On separable Banach function spaces over nonempty measurable domains, exponential uniform weak
tractability for $\Lambda^{\mathrm{all}}$ is equivalent to exponential uniform weak tractability
for $\Lambda^{\mathrm{std\text{-}lin}}$. -/
theorem isExpUWTAll_iff_isExpUWTStdLin :
    IsExpUWTAll 𝕜 F D μ ↔ IsExpUWTStdLin 𝕜 F D μ :=
  ⟨IsExpUWTAll.isExpUWTStdLin, IsExpUWTStdLin.isExpUWTAll⟩

/-- On separable Banach function spaces over nonempty measurable domains, exponential uniform weak
tractability for $\Lambda^{\mathrm{std}}$ is equivalent to exponential uniform weak tractability
for $\Lambda^{\mathrm{std\text{-}lin}}$. -/
theorem isExpUWTStd_iff_isExpUWTStdLin :
    IsExpUWTStd 𝕜 F D μ ↔ IsExpUWTStdLin 𝕜 F D μ :=
  ⟨fun h ↦ h.isExpUWTAll.isExpUWTStdLin, IsExpUWTStdLin.isExpUWTStd⟩

/-- On separable Banach function spaces over nonempty measurable domains, exponential weak
tractability for $\Lambda^{\mathrm{all}}$ is equivalent to exponential weak tractability for
$\Lambda^{\mathrm{std}}$. -/
theorem isExpWTAll_iff_isExpWTStd :
    IsExpWTAll 𝕜 F D μ ↔ IsExpWTStd 𝕜 F D μ :=
  ⟨IsExpWTAll.isExpWTStd, IsExpWTStd.isExpWTAll⟩

/-- On separable Banach function spaces over nonempty measurable domains, exponential weak
tractability for $\Lambda^{\mathrm{all}}$ is equivalent to exponential weak tractability for
$\Lambda^{\mathrm{std\text{-}lin}}$. -/
theorem isExpWTAll_iff_isExpWTStdLin :
    IsExpWTAll 𝕜 F D μ ↔ IsExpWTStdLin 𝕜 F D μ :=
  ⟨IsExpWTAll.isExpWTStdLin, IsExpWTStdLin.isExpWTAll⟩

/-- On separable Banach function spaces over nonempty measurable domains, exponential weak
tractability for $\Lambda^{\mathrm{std}}$ is equivalent to exponential weak tractability for
$\Lambda^{\mathrm{std\text{-}lin}}$. -/
theorem isExpWTStd_iff_isExpWTStdLin :
    IsExpWTStd 𝕜 F D μ ↔ IsExpWTStdLin 𝕜 F D μ :=
  ⟨fun h ↦ h.isExpWTAll.isExpWTStdLin, IsExpWTStdLin.isExpWTStd⟩

end WeakLimitTransfer

end Papers.arxiv_2205_04141
