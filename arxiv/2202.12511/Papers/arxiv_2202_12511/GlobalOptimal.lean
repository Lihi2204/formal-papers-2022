module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harrison H. Li, Art B. Owen, "A general
   characterization of optimal tie-breaker designs", arXiv:2202.12511 (v1),
   https://arxiv.org/abs/2202.12511. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_12511.GlobalOptimalUniqueness
public import Papers.arxiv_2202_12511.ShortTermGainAndInfo
public import PaperLib.Statistics.HypothesisTesting.GeneralizedNeymanPearson

import Mathlib.Topology.Order.IntermediateValue

/-!
# Globally Optimal Tie-Breaker Designs

Generalized Neyman–Pearson specialization (Lemma 3), interiority of moment images for `m = 2`
and `m = 3`, existence, characterization, optimality, and almost-everywhere uniqueness of the
extremal unconstrained designs `pMaxAll` and `pMinAll` (Proposition 1; see also
`GlobalOptimalUniqueness.lean` for Appendix B), and the three-root alternating characterization
of globally optimal unconstrained designs (Theorem 1) under standard Lean axioms.

## Source correspondence

From `rev2.tex`:

- `\label{lemma:np}`, `\label{eq:np_constraints}`, `\label{eq:np_um}` (`rev2.tex:1073-1097`):
  `lemma_np`, `lemma_np_iff`, `allDesigns_momentGraph_isClosed`, `allDesigns_momentGraph_convex`,
  `monotoneDesigns_momentGraph_isClosed`, `monotoneDesigns_momentGraph_convex`,
  `lemma_np_allDesigns`, `lemma_np_allDesigns_iff`, `lemma_np_monotoneDesigns`,
  `lemma_np_monotoneDesigns_iff`.
- Interiors of moment images (`rev2.tex:1179-1184`, `rev2.tex:1348-1356`):
  `phi1_mem_interior_momentImage_all`, `phi2_mem_interior_momentImage_all`.
- `\label{prop:pmax_pmin}`, `\label{eq:gen_p_max_min}` (`rev2.tex:1148-1269`): `pMaxAll`, `pMinAll`,
  `IAllMax`, `IAllMin`, `pMaxAll_isFeasibleFor`, `pMinAll_isFeasibleFor`,
  `pMaxAll_isTwoRootComplForm`, `pMinAll_isIntervalForm`, `pMaxAll_isMax`, `pMinAll_isMin`,
  `pMaxAll_finite_roots`, `pMinAll_finite_roots`, `pMaxAll_unique_ae_of_isMax`,
  `pMaxAll_unique_ae_of_isTwoRootComplForm`, `isMax_ex2z_allDesigns_iff`,
  `pMinAll_unique_ae_of_isMin`, `pMinAll_unique_ae_of_isIntervalForm`, `isMin_ex2z_allDesigns_iff`,
  `IAllMin_le_IAllMax`, `attainableX2Z_allDesigns_eq_Icc`.
- `\label{thm:alt_pmax_pmin}`, `\label{eq:p_opt}` (`rev2.tex:1308-1372`):
  `IsThreeRootAltForm`, `isThreeRootAltForm_def`, `isThreeRootAltForm_iff`,
  `exists_isMaxOn_attainableX2Z_allDesigns`, `thm_alt_pmax_pmin_of_aStarOpt`, `thm_alt_pmax_pmin`.
-/

public section

namespace Papers.arxiv_2202_12511

open MeasureTheory ProbabilityTheory Set
open scoped Topology

/-! ### 1. Generalized Neyman–Pearson Specialization (Lemma 3) -/

section Lemma3

/-- **Lemma 3 (`\label{lemma:np}`, part 1, `rev2.tex:1073-1097`)**: existence of an undetermined
multiplier maximizer over a class `F` of randomized tests with closed, convex moment graph when
`c ∈ interior (momentImage μ F h)`. -/
theorem lemma_np {μ : Measure ℝ} {m : ℕ} {F : Set (ℝ → ℝ)} {h : Fin m → ℝ → ℝ} {g : ℝ → ℝ}
    (hF : ∀ φ ∈ F, IsRandomizedTest φ) (hh : ∀ i, Integrable (h i) μ) (hg : Integrable g μ)
    (hclosed : IsClosed (momentGraph μ F h g)) (hconv : Convex ℝ (momentGraph μ F h g))
    {c : Fin m → ℝ} (hc : c ∈ interior (momentImage μ F h)) :
    ∃ pStar ∈ F, ∃ k : Fin m → ℝ, momentVec μ h pStar = c ∧
      ∀ q ∈ F, ∫ x, q x * (g x - ∑ i, k i * h i x) ∂μ ≤
        ∫ x, pStar x * (g x - ∑ i, k i * h i x) ∂μ :=
  generalizedNeymanPearson_exists hF hh hg hclosed hconv hc

/-- **Lemma 3 (`\label{lemma:np}`, part 2, `rev2.tex:1073-1097`)**: necessity and sufficiency of
undetermined multipliers for constrained maximization over `{q ∈ F | momentVec μ h q = c}`. -/
theorem lemma_np_iff {μ : Measure ℝ} {m : ℕ} {F : Set (ℝ → ℝ)} {h : Fin m → ℝ → ℝ} {g : ℝ → ℝ}
    (hF : ∀ φ ∈ F, IsRandomizedTest φ) (hh : ∀ i, Integrable (h i) μ) (hg : Integrable g μ)
    (hconv : Convex ℝ (momentGraph μ F h g))
    {c : Fin m → ℝ} (hc : c ∈ interior (momentImage μ F h))
    {pStar : ℝ → ℝ} (hpStar : pStar ∈ F) (hpc : momentVec μ h pStar = c) :
    (∀ q ∈ F, momentVec μ h q = c → ∫ x, q x * g x ∂μ ≤ ∫ x, pStar x * g x ∂μ) ↔
      ∃ k : Fin m → ℝ, ∀ q ∈ F,
        ∫ x, q x * (g x - ∑ i, k i * h i x) ∂μ ≤
          ∫ x, pStar x * (g x - ∑ i, k i * h i x) ∂μ :=
  isMaxOn_momentObjective_iff_exists_multipliers hF hh hg hconv hc hpStar hpc

/-- Closedness of the `(h, g)`-moment graph for `allDesigns`. -/
theorem allDesigns_momentGraph_isClosed {μ : Measure ℝ} [IsFiniteMeasure μ] {m : ℕ}
    {h : Fin m → ℝ → ℝ} {g : ℝ → ℝ} (hh : ∀ i, Integrable (h i) μ) (hg : Integrable g μ) :
    IsClosed (momentGraph μ allDesigns h g) := by
  rw [allDesigns_def]
  exact isClosed_momentGraph_isRandomizedTest hh hg

/-- Convexity of the `(h, g)`-moment graph for `allDesigns`. -/
theorem allDesigns_momentGraph_convex {μ : Measure ℝ} {m : ℕ} {h : Fin m → ℝ → ℝ} {g : ℝ → ℝ}
    (hh : ∀ i, Integrable (h i) μ) (hg : Integrable g μ) :
    Convex ℝ (momentGraph μ allDesigns h g) :=
  convex_momentGraph_of_convex (fun _ hp ↦ mem_allDesigns_iff.mp hp) convex_allDesigns hh hg

/-- Closedness of the `(h, g)`-moment graph for `monotoneDesigns`. -/
theorem monotoneDesigns_momentGraph_isClosed {μ : Measure ℝ} {m : ℕ} {h : Fin m → ℝ → ℝ}
    {g : ℝ → ℝ} (hh : ∀ i, Integrable (h i) μ) (hg : Integrable g μ) :
    IsClosed (momentGraph μ monotoneDesigns h g) := by
  rw [monotoneDesigns_def]
  exact isClosed_momentGraph_isMonotoneRandomizedTest hh hg

/-- Convexity of the `(h, g)`-moment graph for `monotoneDesigns`. -/
theorem monotoneDesigns_momentGraph_convex {μ : Measure ℝ} {m : ℕ} {h : Fin m → ℝ → ℝ}
    {g : ℝ → ℝ} (hh : ∀ i, Integrable (h i) μ) (hg : Integrable g μ) :
    Convex ℝ (momentGraph μ monotoneDesigns h g) :=
  convex_momentGraph_of_convex (fun _ hp ↦ (mem_monotoneDesigns_iff.mp hp).isRandomizedTest)
    convex_monotoneDesigns hh hg

/-- Lemma 3 (existence) specialized to `allDesigns`. -/
theorem lemma_np_allDesigns {μ : Measure ℝ} [IsFiniteMeasure μ] {m : ℕ}
    {h : Fin m → ℝ → ℝ} {g : ℝ → ℝ} (hh : ∀ i, Integrable (h i) μ) (hg : Integrable g μ)
    {c : Fin m → ℝ} (hc : c ∈ interior (momentImage μ allDesigns h)) :
    ∃ pStar ∈ allDesigns, ∃ k : Fin m → ℝ, momentVec μ h pStar = c ∧
      ∀ q ∈ allDesigns, ∫ x, q x * (g x - ∑ i, k i * h i x) ∂μ ≤
        ∫ x, pStar x * (g x - ∑ i, k i * h i x) ∂μ :=
  lemma_np (fun _ hp ↦ mem_allDesigns_iff.mp hp) hh hg (allDesigns_momentGraph_isClosed hh hg)
    (allDesigns_momentGraph_convex hh hg) hc

/-- Lemma 3 (multiplier characterization) specialized to `allDesigns`. -/
theorem lemma_np_allDesigns_iff {μ : Measure ℝ} {m : ℕ} {h : Fin m → ℝ → ℝ} {g : ℝ → ℝ}
    (hh : ∀ i, Integrable (h i) μ) (hg : Integrable g μ)
    {c : Fin m → ℝ} (hc : c ∈ interior (momentImage μ allDesigns h))
    {pStar : ℝ → ℝ} (hpStar : pStar ∈ allDesigns) (hpc : momentVec μ h pStar = c) :
    (∀ q ∈ allDesigns, momentVec μ h q = c → ∫ x, q x * g x ∂μ ≤ ∫ x, pStar x * g x ∂μ) ↔
      ∃ k : Fin m → ℝ, ∀ q ∈ allDesigns,
        ∫ x, q x * (g x - ∑ i, k i * h i x) ∂μ ≤
          ∫ x, pStar x * (g x - ∑ i, k i * h i x) ∂μ :=
  lemma_np_iff (fun _ hp ↦ mem_allDesigns_iff.mp hp) hh hg (allDesigns_momentGraph_convex hh hg)
    hc hpStar hpc

/-- Lemma 3 (existence) specialized to `monotoneDesigns`. -/
theorem lemma_np_monotoneDesigns {μ : Measure ℝ} {m : ℕ} {h : Fin m → ℝ → ℝ} {g : ℝ → ℝ}
    (hh : ∀ i, Integrable (h i) μ) (hg : Integrable g μ)
    {c : Fin m → ℝ} (hc : c ∈ interior (momentImage μ monotoneDesigns h)) :
    ∃ pStar ∈ monotoneDesigns, ∃ k : Fin m → ℝ, momentVec μ h pStar = c ∧
      ∀ q ∈ monotoneDesigns, ∫ x, q x * (g x - ∑ i, k i * h i x) ∂μ ≤
        ∫ x, pStar x * (g x - ∑ i, k i * h i x) ∂μ :=
  lemma_np (fun _ hp ↦ (mem_monotoneDesigns_iff.mp hp).isRandomizedTest) hh hg
    (monotoneDesigns_momentGraph_isClosed hh hg) (monotoneDesigns_momentGraph_convex hh hg) hc

/-- Lemma 3 (multiplier characterization) specialized to `monotoneDesigns`. -/
theorem lemma_np_monotoneDesigns_iff {μ : Measure ℝ} {m : ℕ} {h : Fin m → ℝ → ℝ} {g : ℝ → ℝ}
    (hh : ∀ i, Integrable (h i) μ) (hg : Integrable g μ)
    {c : Fin m → ℝ} (hc : c ∈ interior (momentImage μ monotoneDesigns h))
    {pStar : ℝ → ℝ} (hpStar : pStar ∈ monotoneDesigns) (hpc : momentVec μ h pStar = c) :
    (∀ q ∈ monotoneDesigns,
        momentVec μ h q = c → ∫ x, q x * g x ∂μ ≤ ∫ x, pStar x * g x ∂μ) ↔
      ∃ k : Fin m → ℝ, ∀ q ∈ monotoneDesigns,
        ∫ x, q x * (g x - ∑ i, k i * h i x) ∂μ ≤
          ∫ x, pStar x * (g x - ∑ i, k i * h i x) ∂μ :=
  lemma_np_iff (fun _ hp ↦ (mem_monotoneDesigns_iff.mp hp).isRandomizedTest) hh hg
    (monotoneDesigns_momentGraph_convex hh hg) hc hpStar hpc

end Lemma3

/-! ### 2. Interiors of Moment Images (`m = 2` and `m = 3`) -/

section MomentImageInteriors

private lemma convexComb4_mem_allDesigns {p₁ p₂ p₃ p₄ : ℝ → ℝ}
    (hp₁ : p₁ ∈ allDesigns) (hp₂ : p₂ ∈ allDesigns) (hp₃ : p₃ ∈ allDesigns)
    (hp₄ : p₄ ∈ allDesigns) {c₁ c₂ c₃ c₄ : ℝ}
    (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hc₃ : 0 ≤ c₃) (hc₄ : 0 ≤ c₄)
    (hsum : c₁ + c₂ + c₃ + c₄ = 1) :
    (fun x ↦ c₁ * p₁ x + c₂ * p₂ x + c₃ * p₃ x + c₄ * p₄ x) ∈ allDesigns := by
  have hr₁ := mem_allDesigns_iff.mp hp₁
  have hr₂ := mem_allDesigns_iff.mp hp₂
  have hr₃ := mem_allDesigns_iff.mp hp₃
  have hr₄ := mem_allDesigns_iff.mp hp₄
  refine mem_allDesigns_iff.mpr (isRandomizedTest_iff.mpr ⟨?_, fun x ↦ ⟨?_, ?_⟩⟩)
  · exact (((hr₁.measurable.const_mul c₁).add (hr₂.measurable.const_mul c₂)).add
      (hr₃.measurable.const_mul c₃)).add (hr₄.measurable.const_mul c₄)
  · exact add_nonneg (add_nonneg (add_nonneg (mul_nonneg hc₁ (hr₁.nonneg x))
      (mul_nonneg hc₂ (hr₂.nonneg x))) (mul_nonneg hc₃ (hr₃.nonneg x)))
      (mul_nonneg hc₄ (hr₄.nonneg x))
  · calc c₁ * p₁ x + c₂ * p₂ x + c₃ * p₃ x + c₄ * p₄ x
        ≤ c₁ * 1 + c₂ * 1 + c₃ * 1 + c₄ * 1 :=
          add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (hr₁.le_one x) hc₁)
            (mul_le_mul_of_nonneg_left (hr₂.le_one x) hc₂))
            (mul_le_mul_of_nonneg_left (hr₃.le_one x) hc₃))
            (mul_le_mul_of_nonneg_left (hr₄.le_one x) hc₄)
      _ = 1 := by linarith

private lemma ez_convexComb4 {μ : Measure ℝ} [IsProbabilityMeasure μ] {p₁ p₂ p₃ p₄ : ℝ → ℝ}
    (hp₁ : p₁ ∈ allDesigns) (hp₂ : p₂ ∈ allDesigns) (hp₃ : p₃ ∈ allDesigns)
    (hp₄ : p₄ ∈ allDesigns) {c₁ c₂ c₃ c₄ : ℝ} (hsum : c₁ + c₂ + c₃ + c₄ = 1) :
    ez μ (fun x ↦ c₁ * p₁ x + c₂ * p₂ x + c₃ * p₃ x + c₄ * p₄ x) =
      c₁ * ez μ p₁ + c₂ * ez μ p₂ + c₃ * ez μ p₃ + c₄ * ez μ p₄ := by
  have hi (p : ℝ → ℝ) (hp : p ∈ allDesigns) (c : ℝ) : Integrable (fun x ↦ c * p x) μ :=
    ((mem_allDesigns_iff.mp hp).integrable μ).const_mul c
  have h12 : Integrable (fun x ↦ c₁ * p₁ x + c₂ * p₂ x) μ := (hi p₁ hp₁ c₁).add (hi p₂ hp₂ c₂)
  have h123 : Integrable (fun x ↦ c₁ * p₁ x + c₂ * p₂ x + c₃ * p₃ x) μ :=
    h12.add (hi p₃ hp₃ c₃)
  have hint : ∫ x, (c₁ * p₁ x + c₂ * p₂ x + c₃ * p₃ x + c₄ * p₄ x) ∂μ =
      c₁ * ∫ x, p₁ x ∂μ + c₂ * ∫ x, p₂ x ∂μ + c₃ * ∫ x, p₃ x ∂μ + c₄ * ∫ x, p₄ x ∂μ := by
    rw [integral_add h123 (hi p₄ hp₄ c₄), integral_add h12 (hi p₃ hp₃ c₃),
      integral_add (hi p₁ hp₁ c₁) (hi p₂ hp₂ c₂),
      integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul]
  rw [ez_def, ez_def, ez_def, ez_def, ez_def, hint]
  calc 2 * (c₁ * ∫ x, p₁ x ∂μ + c₂ * ∫ x, p₂ x ∂μ + c₃ * ∫ x, p₃ x ∂μ + c₄ * ∫ x, p₄ x ∂μ) - 1
      = 2 * (c₁ * ∫ x, p₁ x ∂μ + c₂ * ∫ x, p₂ x ∂μ + c₃ * ∫ x, p₃ x ∂μ + c₄ * ∫ x, p₄ x ∂μ) -
          (c₁ + c₂ + c₃ + c₄) := by rw [hsum]
    _ = _ := by ring

private lemma exPowZ_convexComb4 {μ : Measure ℝ} {k : ℕ} {p₁ p₂ p₃ p₄ : ℝ → ℝ}
    (hp₁ : Integrable (fun x ↦ x ^ k * p₁ x) μ) (hp₂ : Integrable (fun x ↦ x ^ k * p₂ x) μ)
    (hp₃ : Integrable (fun x ↦ x ^ k * p₃ x) μ) (hp₄ : Integrable (fun x ↦ x ^ k * p₄ x) μ)
    {c₁ c₂ c₃ c₄ : ℝ} (hsum : c₁ + c₂ + c₃ + c₄ = 1) :
    exPowZ μ k (fun x ↦ c₁ * p₁ x + c₂ * p₂ x + c₃ * p₃ x + c₄ * p₄ x) =
      c₁ * exPowZ μ k p₁ + c₂ * exPowZ μ k p₂ + c₃ * exPowZ μ k p₃ + c₄ * exPowZ μ k p₄ := by
  have hrew : (fun x : ℝ ↦ x ^ k * (c₁ * p₁ x + c₂ * p₂ x + c₃ * p₃ x + c₄ * p₄ x)) =
      fun x ↦ c₁ * (x ^ k * p₁ x) + c₂ * (x ^ k * p₂ x) + c₃ * (x ^ k * p₃ x) +
        c₄ * (x ^ k * p₄ x) := by ext x; ring
  have hq₁ : Integrable (fun x ↦ c₁ * (x ^ k * p₁ x)) μ := hp₁.const_mul c₁
  have hq₂ : Integrable (fun x ↦ c₂ * (x ^ k * p₂ x)) μ := hp₂.const_mul c₂
  have hq₃ : Integrable (fun x ↦ c₃ * (x ^ k * p₃ x)) μ := hp₃.const_mul c₃
  have hq₄ : Integrable (fun x ↦ c₄ * (x ^ k * p₄ x)) μ := hp₄.const_mul c₄
  have h12 : Integrable (fun x ↦ c₁ * (x ^ k * p₁ x) + c₂ * (x ^ k * p₂ x)) μ := hq₁.add hq₂
  have h123 : Integrable
      (fun x ↦ c₁ * (x ^ k * p₁ x) + c₂ * (x ^ k * p₂ x) + c₃ * (x ^ k * p₃ x)) μ := h12.add hq₃
  have hint : ∫ x, x ^ k * (c₁ * p₁ x + c₂ * p₂ x + c₃ * p₃ x + c₄ * p₄ x) ∂μ =
      c₁ * ∫ x, x ^ k * p₁ x ∂μ + c₂ * ∫ x, x ^ k * p₂ x ∂μ +
        c₃ * ∫ x, x ^ k * p₃ x ∂μ + c₄ * ∫ x, x ^ k * p₄ x ∂μ := by
    rw [hrew, integral_add h123 hq₄, integral_add h12 hq₃, integral_add hq₁ hq₂,
      integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul]
  rw [exPowZ_def, exPowZ_def, exPowZ_def, exPowZ_def, exPowZ_def, hint]
  calc 2 * (c₁ * ∫ x, x ^ k * p₁ x ∂μ + c₂ * ∫ x, x ^ k * p₂ x ∂μ +
          c₃ * ∫ x, x ^ k * p₃ x ∂μ + c₄ * ∫ x, x ^ k * p₄ x ∂μ) - ∫ x, x ^ k ∂μ
      = 2 * (c₁ * ∫ x, x ^ k * p₁ x ∂μ + c₂ * ∫ x, x ^ k * p₂ x ∂μ +
          c₃ * ∫ x, x ^ k * p₃ x ∂μ + c₄ * ∫ x, x ^ k * p₄ x ∂μ) -
          (c₁ + c₂ + c₃ + c₄) * ∫ x, x ^ k ∂μ := by rw [hsum, one_mul]
    _ = _ := by ring

private lemma exz_convexComb4 {μ : Measure ℝ} (hμ : IsCenteredFiniteVar μ) {p₁ p₂ p₃ p₄ : ℝ → ℝ}
    (hp₁ : p₁ ∈ allDesigns) (hp₂ : p₂ ∈ allDesigns) (hp₃ : p₃ ∈ allDesigns)
    (hp₄ : p₄ ∈ allDesigns) {c₁ c₂ c₃ c₄ : ℝ} (hsum : c₁ + c₂ + c₃ + c₄ = 1) :
    exz μ (fun x ↦ c₁ * p₁ x + c₂ * p₂ x + c₃ * p₃ x + c₄ * p₄ x) =
      c₁ * exz μ p₁ + c₂ * exz μ p₂ + c₃ * exz μ p₃ + c₄ * exz μ p₄ := by
  simpa only [exPowZ_one] using exPowZ_convexComb4 (k := 1)
    (by simpa only [pow_one] using exz_integrable hμ (mem_allDesigns_iff.mp hp₁))
    (by simpa only [pow_one] using exz_integrable hμ (mem_allDesigns_iff.mp hp₂))
    (by simpa only [pow_one] using exz_integrable hμ (mem_allDesigns_iff.mp hp₃))
    (by simpa only [pow_one] using exz_integrable hμ (mem_allDesigns_iff.mp hp₄)) hsum

private lemma ex2z_convexComb4 {μ : Measure ℝ} (hμ : IsCenteredFiniteVar μ) {p₁ p₂ p₃ p₄ : ℝ → ℝ}
    (hp₁ : p₁ ∈ allDesigns) (hp₂ : p₂ ∈ allDesigns) (hp₃ : p₃ ∈ allDesigns)
    (hp₄ : p₄ ∈ allDesigns) {c₁ c₂ c₃ c₄ : ℝ} (hsum : c₁ + c₂ + c₃ + c₄ = 1) :
    ex2z μ (fun x ↦ c₁ * p₁ x + c₂ * p₂ x + c₃ * p₃ x + c₄ * p₄ x) =
      c₁ * ex2z μ p₁ + c₂ * ex2z μ p₂ + c₃ * ex2z μ p₃ + c₄ * ex2z μ p₄ := by
  simpa only [exPowZ_two] using exPowZ_convexComb4 (k := 2)
    (ex2z_integrable hμ (mem_allDesigns_iff.mp hp₁))
    (ex2z_integrable hμ (mem_allDesigns_iff.mp hp₂))
    (ex2z_integrable hμ (mem_allDesigns_iff.mp hp₃))
    (ex2z_integrable hμ (mem_allDesigns_iff.mp hp₄)) hsum

/-- **Interior of 2-moment image (`rev2.tex:1179-1184`)**: for `zBar ∈ (-1, 1)` and
`exzMin μ zBar < xzBar < exzMax μ zBar`, `phi1Homeo μ (zBar, xzBar)` lies in the interior of
`momentImage μ allDesigns ![fun _ ↦ 1, id]`. -/
theorem phi1_mem_interior_momentImage_all {μ : Measure ℝ} (hμ : IsCenteredFiniteVar μ)
    {zBar xzBar : ℝ} (hz : zBar ∈ Ioo (-1 : ℝ) 1)
    (hxz : xzBar ∈ Ioo (exzMin μ zBar) (exzMax μ zBar)) :
    phi1Homeo μ (zBar, xzBar) ∈
      interior (momentImage μ allDesigns ![fun _ : ℝ ↦ (1 : ℝ), id]) := by
  have _ := hμ.isProbabilityMeasure
  let m := exzMin μ zBar
  let M := exzMax μ zBar
  obtain ⟨hm_neg, hM_pos⟩ := exzMin_lt_zero_lt_exzMax hμ hz
  have hm_neg' : m < 0 := hm_neg
  have hM_pos' : 0 < M := hM_pos
  have hz_abs : |zBar| < 1 := abs_lt.mpr hz
  let bLo : ℝ := (xzBar - m) / (2 * (-m))
  let bHi : ℝ := (M - xzBar) / (2 * M)
  let ε : ℝ := (1 / 2) * min (1 / 2) (min bLo bHi)
  have hbLo_pos : 0 < bLo := div_pos (sub_pos.mpr hxz.1) (mul_pos two_pos (neg_pos.mpr hm_neg'))
  have hbHi_pos : 0 < bHi := div_pos (sub_pos.mpr hxz.2) (mul_pos two_pos hM_pos')
  have hε_pos : 0 < ε := by
    have hmin : 0 < min (1 / 2) (min bLo bHi) := lt_min (by norm_num) (lt_min hbLo_pos hbHi_pos)
    positivity
  have hε_le_quarter : ε ≤ 1 / 4 := by
    have h1 : min (1 / 2) (min bLo bHi) ≤ 1 / 2 := min_le_left _ _
    dsimp [ε]; linarith
  let a : ℝ := 1 - 2 * ε
  have ha_pos : 0 < a := by dsimp [a]; linarith
  have hm_lt_div : m < xzBar / a := by
    rw [lt_div_iff₀ ha_pos]
    have hle1 : 2 * ε ≤ bLo := by
      have h1 : min (1 / 2) (min bLo bHi) ≤ bLo := (min_le_right _ _).trans (min_le_left _ _)
      dsimp [ε]; linarith
    have hden_pos : 0 < 2 * (-m) := mul_pos two_pos (neg_pos.mpr hm_neg')
    have hmul : 2 * ε * (2 * (-m)) ≤ xzBar - m := (le_div_iff₀ hden_pos).mp hle1
    have hpos : 0 < xzBar - m := sub_pos.mpr hxz.1
    dsimp [a]; linarith
  have hdiv_lt_M : xzBar / a < M := by
    rw [div_lt_iff₀ ha_pos]
    have hle2 : 2 * ε ≤ bHi := by
      have h1 : min (1 / 2) (min bLo bHi) ≤ bHi := (min_le_right _ _).trans (min_le_right _ _)
      dsimp [ε]; linarith
    have hden_pos : 0 < 2 * M := mul_pos two_pos hM_pos'
    have hmul : 2 * ε * (2 * M) ≤ M - xzBar := (le_div_iff₀ hden_pos).mp hle2
    have hpos : 0 < M - xzBar := sub_pos.mpr hxz.2
    dsimp [a]; linarith
  let δ₁ : ℝ := 2 * ε * (1 - |zBar|)
  let δ₂ : ℝ := a * min (xzBar / a - m) (M - xzBar / a)
  have hδ₁_pos : 0 < δ₁ := mul_pos (mul_pos two_pos hε_pos) (sub_pos.mpr hz_abs)
  have hδ₂_pos : 0 < δ₂ :=
    mul_pos ha_pos (lt_min (sub_pos.mpr hm_lt_div) (sub_pos.mpr hdiv_lt_M))
  let r : ℝ := min δ₁ δ₂
  have hr_pos : 0 < r := lt_min hδ₁_pos hδ₂_pos
  let pLo : ℝ → ℝ := fun x ↦ 1 - genRdd μ (-zBar) x
  let pHi : ℝ → ℝ := genRdd μ zBar
  have hpLo_mem : pLo ∈ allDesigns := by
    have hr := genRdd_isRandomizedTest μ (-zBar)
    exact mem_allDesigns_iff.mpr (isRandomizedTest_iff.mpr
      ⟨measurable_const.sub hr.measurable,
        fun x ↦ ⟨sub_nonneg.mpr (hr.le_one x), by linarith [hr.nonneg x]⟩⟩)
  have hpHi_mem : pHi ∈ allDesigns := mem_allDesigns_iff.mpr (genRdd_isRandomizedTest μ zBar)
  have hpLo_ez : ez μ pLo = zBar := by
    dsimp [pLo]
    rw [ez_one_sub (genRdd_isRandomizedTest μ (-zBar)),
      ez_genRdd μ ⟨by linarith [hz.2], by linarith [hz.1]⟩, neg_neg]
  have hpHi_ez : ez μ pHi = zBar := ez_genRdd μ ⟨hz.1.le, hz.2.le⟩
  have hpLo_exz : exz μ pLo = m := (exzMin_eq_exz hμ zBar).symm
  have hpHi_exz : exz μ pHi = M := (exzMax_def μ zBar).symm
  have hp0_mem : (0 : ℝ → ℝ) ∈ allDesigns :=
    mem_allDesigns_iff.mpr (isRandomizedTest_const ⟨le_rfl, zero_le_one⟩)
  have hp1_mem : (1 : ℝ → ℝ) ∈ allDesigns :=
    mem_allDesigns_iff.mpr (isRandomizedTest_const ⟨zero_le_one, le_rfl⟩)
  have hball_sub : Metric.ball (zBar, xzBar) r ⊆
      (phi1Homeo μ) ⁻¹' momentImage μ allDesigns ![fun _ : ℝ ↦ (1 : ℝ), id] := by
    rintro ⟨z, w⟩ hzw
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq] at hzw
    have hw_div : |w / a - xzBar / a| < min (xzBar / a - m) (M - xzBar / a) := by
      have h1 : |w - xzBar| < δ₂ := hzw.2.trans_le (min_le_right _ _)
      dsimp [δ₂] at h1
      rw [show w / a - xzBar / a = (w - xzBar) / a by ring, abs_div, abs_of_pos ha_pos,
        div_lt_iff₀ ha_pos]
      linarith
    have hw_lo : m ≤ w / a := by
      linarith [(abs_lt.mp hw_div).1, min_le_left (xzBar / a - m) (M - xzBar / a)]
    have hw_hi : w / a ≤ M := by
      linarith [(abs_lt.mp hw_div).2, min_le_right (xzBar / a - m) (M - xzBar / a)]
    let t : ℝ := (M - w / a) / (M - m)
    have hMm_pos : 0 < M - m := by linarith [hm_neg', hM_pos']
    have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hw_hi) hMm_pos.le
    have h1t0 : 0 ≤ 1 - t := sub_nonneg.mpr ((div_le_one hMm_pos).mpr (by linarith))
    let q : ℝ → ℝ := fun x ↦ t * pLo x + (1 - t) * pHi x
    have hq_mem : q ∈ allDesigns := by
      change t • pLo + (1 - t) • pHi ∈ allDesigns
      exact convex_allDesigns hpLo_mem hpHi_mem ht0 h1t0 (add_sub_cancel t 1)
    have hq_ez : ez μ q = zBar := by
      dsimp [q]
      rw [ez_add_mix ((mem_allDesigns_iff.mp hpLo_mem).integrable μ)
        ((mem_allDesigns_iff.mp hpHi_mem).integrable μ) (add_sub_cancel t 1),
        hpLo_ez, hpHi_ez]
      ring
    have hq_exz : exz μ q = w / a := by
      dsimp [q]
      rw [exz_add_mix (exz_integrable hμ (mem_allDesigns_iff.mp hpLo_mem))
        (exz_integrable hμ (mem_allDesigns_iff.mp hpHi_mem)) (add_sub_cancel t 1),
        hpLo_exz, hpHi_exz]
      dsimp [t]; field_simp [hMm_pos.ne']; ring
    let bNeg : ℝ := ε + (a * zBar - z) / 2
    let bPos : ℝ := ε - (a * zBar - z) / 2
    have hdiff_bd : |a * zBar - z| ≤ 2 * ε := by
      have hz1 : |z - zBar| < δ₁ := hzw.1.trans_le (min_le_left _ _)
      have htri : |a * zBar - z| ≤ |zBar - z| + 2 * ε * |zBar| := by
        have hrew : a * zBar - z = (zBar - z) + (-(2 * ε) * zBar) := by dsimp [a]; ring
        rw [hrew]
        refine (abs_add_le _ _).trans_eq ?_
        rw [abs_mul, abs_neg, abs_of_pos (mul_pos two_pos hε_pos)]
      rw [abs_sub_comm] at hz1
      dsimp [δ₁] at hz1
      linarith
    have hbNeg0 : 0 ≤ bNeg := by dsimp [bNeg]; linarith [(abs_le.mp hdiff_bd).1]
    have hbPos0 : 0 ≤ bPos := by dsimp [bNeg, bPos]; linarith [(abs_le.mp hdiff_bd).2]
    have hsum4 : a + bNeg + bPos + 0 = 1 := by dsimp [a, bNeg, bPos]; ring
    let p : ℝ → ℝ := fun x ↦
      a * q x + bNeg * (0 : ℝ → ℝ) x + bPos * (1 : ℝ → ℝ) x + 0 * (0 : ℝ → ℝ) x
    have hp_mem : p ∈ allDesigns := convexComb4_mem_allDesigns hq_mem hp0_mem hp1_mem hp0_mem
      ha_pos.le hbNeg0 hbPos0 le_rfl hsum4
    have hp_ez : ez μ p = z := by
      change ez μ (fun x ↦
        a * q x + bNeg * (0 : ℝ → ℝ) x + bPos * (1 : ℝ → ℝ) x + 0 * (0 : ℝ → ℝ) x) = z
      rw [ez_convexComb4 hq_mem hp0_mem hp1_mem hp0_mem hsum4, hq_ez, ez_zero, ez_one]
      dsimp [a, bNeg, bPos]; ring
    have hp_exz : exz μ p = w := by
      change exz μ (fun x ↦
        a * q x + bNeg * (0 : ℝ → ℝ) x + bPos * (1 : ℝ → ℝ) x + 0 * (0 : ℝ → ℝ) x) = w
      rw [exz_convexComb4 hμ hq_mem hp0_mem hp1_mem hp0_mem hsum4, hq_exz, exz_zero, exz_one,
        hμ.integral_id_eq_zero, neg_zero]
      have ha_ne : 1 - 2 * ε ≠ 0 := by dsimp [a] at ha_pos; exact ha_pos.ne'
      dsimp [a]; field_simp [ha_ne]; ring
    rw [mem_preimage, mem_momentImage_iff]
    refine ⟨p, hp_mem, ?_⟩
    rw [← hp_ez, ← hp_exz]
    exact (phi1Homeo_moments μ p).symm
  have hmem_int : (zBar, xzBar) ∈ interior
      ((phi1Homeo μ) ⁻¹' momentImage μ allDesigns ![fun _ : ℝ ↦ (1 : ℝ), id]) :=
    mem_interior.mpr ⟨Metric.ball (zBar, xzBar) r, hball_sub, Metric.isOpen_ball,
      Metric.mem_ball_self hr_pos⟩
  rw [← Homeomorph.preimage_interior] at hmem_int
  exact hmem_int

/-- **Interior of 3-moment image (`rev2.tex:1348-1356`)**: if `zBar ∈ (-1, 1)`,
`exzMin μ zBar < xzBar < exzMax μ zBar`, and `a ∈ (ex2z μ p_lo, ex2z μ p_hi)` for two
`(zBar, xzBar)`-feasible designs `p_lo, p_hi ∈ allDesigns`, then `phi2Homeo μ (zBar, xzBar, a)`
lies in the interior of `momentImage μ allDesigns ![fun _ ↦ 1, id, fun x ↦ x ^ 2]`. -/
theorem phi2_mem_interior_momentImage_all {μ : Measure ℝ} (hμ : IsCenteredFiniteVar μ)
    {zBar xzBar a : ℝ} (hz : zBar ∈ Ioo (-1 : ℝ) 1)
    (hxz : xzBar ∈ Ioo (exzMin μ zBar) (exzMax μ zBar))
    {p_lo p_hi : ℝ → ℝ} (hp_lo : IsFeasibleFor μ allDesigns zBar xzBar p_lo)
    (hp_hi : IsFeasibleFor μ allDesigns zBar xzBar p_hi)
    (ha : a ∈ Ioo (ex2z μ p_lo) (ex2z μ p_hi)) :
    phi2Homeo μ (zBar, xzBar, a) ∈
      interior (momentImage μ allDesigns ![fun _ : ℝ ↦ (1 : ℝ), id, fun x : ℝ ↦ x ^ 2]) := by
  have _ := hμ.isProbabilityMeasure
  have h2_int : (zBar, xzBar) ∈
      (phi1Homeo μ) ⁻¹' interior (momentImage μ allDesigns ![fun _ : ℝ ↦ (1 : ℝ), id]) :=
    phi1_mem_interior_momentImage_all hμ hz hxz
  rw [Homeomorph.preimage_interior] at h2_int
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h2_int)
  let δ : ℝ := r / 3
  have hδ_pos : 0 < δ := by dsimp [δ]; positivity
  let v₀ : ℝ × ℝ := (zBar + δ, xzBar)
  let v₁ : ℝ × ℝ := (zBar - δ / 2, xzBar + δ)
  let v₂ : ℝ × ℝ := (zBar - δ / 2, xzBar - δ)
  have hv₀_mem : v₀ ∈ Metric.ball (zBar, xzBar) r := by
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
    dsimp [v₀]
    refine ⟨?_, ?_⟩
    · rw [add_sub_cancel_left, abs_of_pos hδ_pos]; dsimp [δ]; linarith
    · rw [sub_self, abs_zero]; exact hr_pos
  have hv₁_mem : v₁ ∈ Metric.ball (zBar, xzBar) r := by
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
    dsimp [v₁]
    refine ⟨?_, ?_⟩
    · rw [show zBar - δ / 2 - zBar = -(δ / 2) by ring, abs_neg,
        abs_of_pos (half_pos hδ_pos)]; dsimp [δ]; linarith
    · rw [show xzBar + δ - xzBar = δ by ring, abs_of_pos hδ_pos]; dsimp [δ]; linarith
  have hv₂_mem : v₂ ∈ Metric.ball (zBar, xzBar) r := by
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
    dsimp [v₂]
    refine ⟨?_, ?_⟩
    · rw [show zBar - δ / 2 - zBar = -(δ / 2) by ring, abs_neg,
        abs_of_pos (half_pos hδ_pos)]; dsimp [δ]; linarith
    · rw [show xzBar - δ - xzBar = -δ by ring, abs_neg, abs_of_pos hδ_pos]; dsimp [δ]; linarith
  have extract_q : ∀ v ∈ Metric.ball (zBar, xzBar) r,
      ∃ q ∈ allDesigns, ez μ q = v.1 ∧ exz μ q = v.2 := by
    intro v hv
    obtain ⟨q, hq_mem, hq_mom⟩ := mem_momentImage_iff.mp (hr_sub hv)
    have hq_mom' : momentVec μ ![fun _ : ℝ ↦ (1 : ℝ), fun x : ℝ ↦ x] q = phi1Homeo μ v := hq_mom
    rw [← phi1Homeo_moments] at hq_mom'
    have hinj := (phi1Homeo μ).injective hq_mom'
    exact ⟨q, hq_mem, congrArg Prod.fst hinj, congrArg Prod.snd hinj⟩
  obtain ⟨q₀, hq₀_mem, hq₀_ez, hq₀_exz⟩ := extract_q v₀ hv₀_mem
  obtain ⟨q₁, hq₁_mem, hq₁_ez, hq₁_exz⟩ := extract_q v₁ hv₁_mem
  obtain ⟨q₂, hq₂_mem, hq₂_ez, hq₂_exz⟩ := extract_q v₂ hv₂_mem
  let γ₀ := ex2z μ q₀
  let γ₁ := ex2z μ q₁
  let γ₂ := ex2z μ q₂
  let d : ℝ := min (a - ex2z μ p_lo) (ex2z μ p_hi - a)
  have hd_pos : 0 < d := lt_min (sub_pos.mpr ha.1) (sub_pos.mpr ha.2)
  let M : ℝ := max |γ₀| (max |γ₁| |γ₂|) + |a| + 1
  have hM_pos : 0 < M := by positivity
  let t : ℝ := min (1 / 2) (d / (4 * M))
  have ht_pos : 0 < t := lt_min (by norm_num) (div_pos hd_pos (by positivity))
  have ht_le_half : t ≤ 1 / 2 := min_le_left _ _
  have ht_le_d : t ≤ d / (4 * M) := min_le_right _ _
  have h1t_half : 1 / 2 ≤ 1 - t := by linarith
  let ρ : ℝ := min (t * δ / 4) (d / 4)
  have hρ_pos : 0 < ρ := lt_min (by positivity) (by positivity)
  have hball_sub : Metric.ball (zBar, xzBar, a) ρ ⊆
      (phi2Homeo μ) ⁻¹' momentImage μ allDesigns
        ![fun _ : ℝ ↦ (1 : ℝ), id, fun x : ℝ ↦ x ^ 2] := by
    rintro ⟨z, w, y⟩ hzwy
    rw [Metric.mem_ball, Prod.dist_eq, Prod.dist_eq, max_lt_iff, max_lt_iff,
      Real.dist_eq, Real.dist_eq, Real.dist_eq] at hzwy
    rcases hzwy with ⟨hz_lt, hw_lt, hy_lt⟩
    let Δz : ℝ := (z - zBar) / t
    let Δw : ℝ := (w - xzBar) / t
    have hΔz_bd : |Δz / δ| < 1 / 4 := by
      have hz' : |z - zBar| < t * δ / 4 := hz_lt.trans_le (min_le_left _ _)
      rw [show Δz / δ = (z - zBar) / (t * δ) by dsimp [Δz]; ring,
        abs_div, abs_of_pos (mul_pos ht_pos hδ_pos), div_lt_iff₀ (mul_pos ht_pos hδ_pos)]
      linarith
    have hΔw_bd : |Δw / δ| < 1 / 4 := by
      have hw' : |w - xzBar| < t * δ / 4 := hw_lt.trans_le (min_le_left _ _)
      rw [show Δw / δ = (w - xzBar) / (t * δ) by dsimp [Δw]; ring,
        abs_div, abs_of_pos (mul_pos ht_pos hδ_pos), div_lt_iff₀ (mul_pos ht_pos hδ_pos)]
      linarith
    let c₀ : ℝ := 1 / 3 + (2 / 3) * (Δz / δ)
    let c₁ : ℝ := 1 / 3 - (1 / 3) * (Δz / δ) + (1 / 2) * (Δw / δ)
    let c₂ : ℝ := 1 / 3 - (1 / 3) * (Δz / δ) - (1 / 2) * (Δw / δ)
    have hc₀ : 0 ≤ c₀ := by dsimp [c₀]; linarith [(abs_lt.mp hΔz_bd).1]
    have hc₁ : 0 ≤ c₁ := by
      dsimp [c₁]; linarith [(abs_lt.mp hΔz_bd).2, (abs_lt.mp hΔw_bd).1]
    have hc₂ : 0 ≤ c₂ := by
      dsimp [c₂]; linarith [(abs_lt.mp hΔz_bd).2, (abs_lt.mp hΔw_bd).2]
    have hc_sum : c₀ + c₁ + c₂ = 1 := by dsimp [c₀, c₁, c₂]; ring
    let γMix : ℝ := c₀ * γ₀ + c₁ * γ₁ + c₂ * γ₂
    have hγMix_bd : |γMix - a| < M := by
      have h1 : |γMix| ≤ max |γ₀| (max |γ₁| |γ₂|) := by
        have htri : |γMix| ≤ |c₀ * γ₀| + |c₁ * γ₁| + |c₂ * γ₂| :=
          (abs_add_le (c₀ * γ₀ + c₁ * γ₁) (c₂ * γ₂)).trans
            (add_le_add_left (abs_add_le (c₀ * γ₀) (c₁ * γ₁)) _)
        rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hc₀, abs_of_nonneg hc₁,
          abs_of_nonneg hc₂] at htri
        have hb0 : |γ₀| ≤ max |γ₀| (max |γ₁| |γ₂|) := le_max_left _ _
        have hb1 : |γ₁| ≤ max |γ₀| (max |γ₁| |γ₂|) := (le_max_left _ _).trans (le_max_right _ _)
        have hb2 : |γ₂| ≤ max |γ₀| (max |γ₁| |γ₂|) := (le_max_right _ _).trans (le_max_right _ _)
        calc |γMix| ≤ c₀ * |γ₀| + c₁ * |γ₁| + c₂ * |γ₂| := htri
          _ ≤ c₀ * max |γ₀| (max |γ₁| |γ₂|) + c₁ * max |γ₀| (max |γ₁| |γ₂|) +
                c₂ * max |γ₀| (max |γ₁| |γ₂|) := by
              gcongr
          _ = (c₀ + c₁ + c₂) * max |γ₀| (max |γ₁| |γ₂|) := by ring
          _ = max |γ₀| (max |γ₁| |γ₂|) := by rw [hc_sum, one_mul]
      calc |γMix - a| ≤ |γMix| + |a| := abs_sub _ _
        _ < M := by dsimp [M]; linarith
    let u : ℝ := (y - t * γMix) / (1 - t)
    have h1t_pos : 0 < 1 - t := by linarith
    have hu_bd : |u - a| ≤ d := by
      have hu_rew : u - a = ((y - a) - t * (γMix - a)) / (1 - t) := by
        dsimp [u]; field_simp [h1t_pos.ne']; ring
      have hy' : |y - a| < d / 4 := hy_lt.trans_le (min_le_right _ _)
      have htM : t * |γMix - a| ≤ d / 4 := by
        calc t * |γMix - a| ≤ (d / (4 * M)) * M :=
              mul_le_mul ht_le_d hγMix_bd.le (abs_nonneg _) (by positivity)
          _ = d / 4 := by field_simp [hM_pos.ne']
      rw [hu_rew, abs_div, abs_of_pos h1t_pos, div_le_iff₀ h1t_pos]
      calc |(y - a) - t * (γMix - a)| ≤ |y - a| + |t * (γMix - a)| := abs_sub _ _
        _ = |y - a| + t * |γMix - a| := by rw [abs_mul, abs_of_pos ht_pos]
        _ ≤ d / 4 + d / 4 := add_le_add hy'.le htM
        _ = d * (1 / 2) := by ring
        _ ≤ d * (1 - t) := mul_le_mul_of_nonneg_left h1t_half hd_pos.le
    have hu_lo : ex2z μ p_lo ≤ u := by
      dsimp [d] at hu_bd
      linarith [(abs_le.mp hu_bd).1, min_le_left (a - ex2z μ p_lo) (ex2z μ p_hi - a)]
    have hu_hi : u ≤ ex2z μ p_hi := by
      dsimp [d] at hu_bd
      linarith [(abs_le.mp hu_bd).2, min_le_right (a - ex2z μ p_lo) (ex2z μ p_hi - a)]
    obtain ⟨pu, hpu_feas, hpu_ex2z⟩ :=
      lemma_convex_combinations hμ (fun _ h ↦ h) convex_allDesigns hp_lo hp_hi hu_lo hu_hi
    have hsum4 : (1 - t) + t * c₀ + t * c₁ + t * c₂ = 1 := by
      calc (1 - t) + t * c₀ + t * c₁ + t * c₂ = (1 - t) + t * (c₀ + c₁ + c₂) := by ring
        _ = 1 := by rw [hc_sum]; ring
    let p : ℝ → ℝ := fun x ↦ (1 - t) * pu x + (t * c₀) * q₀ x + (t * c₁) * q₁ x + (t * c₂) * q₂ x
    have hp_mem : p ∈ allDesigns := convexComb4_mem_allDesigns hpu_feas.mem hq₀_mem hq₁_mem hq₂_mem
      h1t_pos.le (mul_nonneg ht_pos.le hc₀) (mul_nonneg ht_pos.le hc₁)
      (mul_nonneg ht_pos.le hc₂) hsum4
    have hp_ez : ez μ p = z := by
      dsimp [p]
      rw [ez_convexComb4 hpu_feas.mem hq₀_mem hq₁_mem hq₂_mem hsum4,
        hpu_feas.ez_eq, hq₀_ez, hq₁_ez, hq₂_ez]
      dsimp [v₀, v₁, v₂, c₀, c₁, c₂, Δz]
      field_simp [ht_pos.ne', hδ_pos.ne']; ring
    have hp_exz : exz μ p = w := by
      dsimp [p]
      rw [exz_convexComb4 hμ hpu_feas.mem hq₀_mem hq₁_mem hq₂_mem hsum4,
        hpu_feas.exz_eq, hq₀_exz, hq₁_exz, hq₂_exz]
      dsimp [v₀, v₁, v₂, c₀, c₁, c₂, Δw]
      field_simp [ht_pos.ne', hδ_pos.ne']; ring
    have hp_ex2z : ex2z μ p = y := by
      dsimp [p]
      rw [ex2z_convexComb4 hμ hpu_feas.mem hq₀_mem hq₁_mem hq₂_mem hsum4, hpu_ex2z]
      dsimp [γ₀, γ₁, γ₂, u, γMix]
      field_simp [h1t_pos.ne']; ring
    rw [mem_preimage, mem_momentImage_iff]
    refine ⟨p, hp_mem, ?_⟩
    rw [← hp_ez, ← hp_exz, ← hp_ex2z]
    exact (phi2Homeo_moments μ p).symm
  have hmem_int : (zBar, xzBar, a) ∈ interior ((phi2Homeo μ) ⁻¹' momentImage μ allDesigns
      ![fun _ : ℝ ↦ (1 : ℝ), id, fun x : ℝ ↦ x ^ 2]) :=
    mem_interior.mpr ⟨Metric.ball (zBar, xzBar, a) ρ, hball_sub, Metric.isOpen_ball,
      Metric.mem_ball_self hρ_pos⟩
  rw [← Homeomorph.preimage_interior] at hmem_int
  exact hmem_int

end MomentImageInteriors

/-! ### 3. Extremal Unconstrained Designs: Existence and Characterization (Proposition 1) -/

section Proposition1

private lemma twoRootComplForm_coe_of_real {μ : Measure ℝ} {p : ℝ → ℝ} {a₁ a₂ : ℝ}
    (hle : a₁ ≤ a₂)
    (hae : ∀ᵐ x : ℝ ∂μ, (x < a₁ ∨ a₂ < x → p x = 1) ∧ (a₁ < x ∧ x < a₂ → p x = 0)) :
    IsTwoRootComplForm μ p := by
  refine isTwoRootComplForm_iff.mpr ⟨(a₁ : EReal), (a₂ : EReal), EReal.coe_le_coe_iff.mpr hle, ?_⟩
  filter_upwards [hae] with x ⟨h1, h0⟩
  simp only [EReal.coe_lt_coe_iff]
  exact ⟨h1, h0⟩

private lemma intervalForm_coe_of_real {μ : Measure ℝ} {p : ℝ → ℝ} {b₁ b₂ : ℝ}
    (hle : b₁ ≤ b₂)
    (hae : ∀ᵐ x : ℝ ∂μ, (b₁ < x ∧ x < b₂ → p x = 1) ∧ (x < b₁ ∨ b₂ < x → p x = 0)) :
    IsIntervalForm μ p := by
  refine isIntervalForm_iff.mpr ⟨(b₁ : EReal), (b₂ : EReal), EReal.coe_le_coe_iff.mpr hle, ?_⟩
  filter_upwards [hae] with x ⟨h1, h0⟩
  simp only [EReal.coe_lt_coe_iff]
  exact ⟨h1, h0⟩

private lemma twoRootComplForm_of_quad_max {μ : Measure ℝ} (hμ : IsCenteredFiniteVar μ)
    {p : ℝ → ℝ} (hp : p ∈ allDesigns) (hz : ez μ p < 1) (k : Fin 2 → ℝ)
    (hmax : ∀ q ∈ allDesigns,
      ∫ x, q x * (x ^ 2 - ∑ i : Fin 2, k i * ![fun _ : ℝ ↦ (1 : ℝ), id] i x) ∂μ ≤
        ∫ x, p x * (x ^ 2 - ∑ i : Fin 2, k i * ![fun _ : ℝ ↦ (1 : ℝ), id] i x) ∂μ) :
    ∃ a₁ a₂ : ℝ, a₁ ≤ a₂ ∧
      ∀ᵐ x : ℝ ∂μ, (x < a₁ ∨ a₂ < x → p x = 1) ∧ (a₁ < x ∧ x < a₂ → p x = 0) := by
  have _ := hμ.isProbabilityMeasure
  let w : ℝ → ℝ := fun x ↦ x ^ 2 - k 1 * x - k 0
  have hw_eq : ∀ x : ℝ, x ^ 2 - ∑ i : Fin 2, k i * ![fun _ : ℝ ↦ (1 : ℝ), id] i x = w x :=
    fun x ↦ by dsimp [w]; simp [Fin.sum_univ_two]; ring
  have hw_int : Integrable w μ :=
    (hμ.integrable_sq.sub (hμ.integrable_id.const_mul (k 1))).sub (integrable_const (k 0))
  have hmax' : ∀ q : ℝ → ℝ, IsRandomizedTest q →
      ∫ x, q x * w x ∂μ ≤ ∫ x, p x * w x ∂μ := fun q hq ↦ by
    have hq' := hmax q (mem_allDesigns_iff.mpr hq)
    simpa only [hw_eq] using hq'
  have hae :=
    (isMaxOn_integral_mul_isRandomizedTest_iff hw_int (mem_allDesigns_iff.mp hp)).mp hmax'
  let D : ℝ := k 1 ^ 2 / 4 + k 0
  by_cases hD : 0 ≤ D
  · let r := Real.sqrt D
    let a₁ := k 1 / 2 - r
    let a₂ := k 1 / 2 + r
    have ha₁₂ : a₁ ≤ a₂ := by dsimp [a₁, a₂]; linarith [Real.sqrt_nonneg D]
    have hw_fact : ∀ x : ℝ, w x = (x - a₁) * (x - a₂) := fun x ↦ by
      have hsq : r ^ 2 = D := Real.sq_sqrt hD
      calc w x = (x - k 1 / 2) ^ 2 - D := by dsimp [w, D]; ring
        _ = (x - k 1 / 2) ^ 2 - r ^ 2 := by rw [hsq]
        _ = (x - a₁) * (x - a₂) := by dsimp [a₁, a₂]; ring
    refine ⟨a₁, a₂, ha₁₂, ?_⟩
    filter_upwards [hae] with x ⟨h1, h0⟩
    refine ⟨fun hx ↦ h1 ?_, fun hx ↦ h0 ?_⟩
    · rw [hw_fact x]
      rcases hx with hlt | hgt
      · exact mul_pos_of_neg_of_neg (sub_neg.mpr hlt) (sub_neg.mpr (hlt.trans_le ha₁₂))
      · exact mul_pos (sub_pos.mpr (ha₁₂.trans_lt hgt)) (sub_pos.mpr hgt)
    · rw [hw_fact x]
      exact mul_neg_of_pos_of_neg (sub_pos.mpr hx.1) (sub_neg.mpr hx.2)
  · exfalso
    have hD_neg : D < 0 := lt_of_not_ge hD
    have hw_pos : ∀ x : ℝ, 0 < w x := fun x ↦ by
      have hsq : 0 ≤ (x - k 1 / 2) ^ 2 := sq_nonneg _
      have hrew : w x = (x - k 1 / 2) ^ 2 - D := by dsimp [w, D]; ring
      linarith
    have hp1 : p =ᵐ[μ] 1 := hae.mono fun x ⟨h1, _⟩ ↦ h1 (hw_pos x)
    exact hz.ne (by rw [ez_ae_eq hp1, ez_one])

private lemma intervalForm_of_quad_min {μ : Measure ℝ} (hμ : IsCenteredFiniteVar μ)
    {p : ℝ → ℝ} (hp : p ∈ allDesigns) (hz : -1 < ez μ p) (k : Fin 2 → ℝ)
    (hmax : ∀ q ∈ allDesigns,
      ∫ x, q x * (-(x ^ 2) - ∑ i : Fin 2, k i * ![fun _ : ℝ ↦ (1 : ℝ), id] i x) ∂μ ≤
        ∫ x, p x * (-(x ^ 2) - ∑ i : Fin 2, k i * ![fun _ : ℝ ↦ (1 : ℝ), id] i x) ∂μ) :
    ∃ b₁ b₂ : ℝ, b₁ ≤ b₂ ∧
      ∀ᵐ x : ℝ ∂μ, (b₁ < x ∧ x < b₂ → p x = 1) ∧ (x < b₁ ∨ b₂ < x → p x = 0) := by
  have _ := hμ.isProbabilityMeasure
  let w : ℝ → ℝ := fun x ↦ -(x ^ 2 + k 1 * x + k 0)
  have hw_eq : ∀ x : ℝ, -(x ^ 2) - ∑ i : Fin 2, k i * ![fun _ : ℝ ↦ (1 : ℝ), id] i x = w x :=
    fun x ↦ by dsimp [w]; simp [Fin.sum_univ_two]; ring
  have hw_int : Integrable w μ :=
    (hμ.integrable_sq.add (hμ.integrable_id.const_mul (k 1))).add (integrable_const (k 0)) |>.neg
  have hmax' : ∀ q : ℝ → ℝ, IsRandomizedTest q →
      ∫ x, q x * w x ∂μ ≤ ∫ x, p x * w x ∂μ := fun q hq ↦ by
    have hq' := hmax q (mem_allDesigns_iff.mpr hq)
    simpa only [hw_eq] using hq'
  have hae :=
    (isMaxOn_integral_mul_isRandomizedTest_iff hw_int (mem_allDesigns_iff.mp hp)).mp hmax'
  let D : ℝ := k 1 ^ 2 / 4 - k 0
  by_cases hD : 0 ≤ D
  · let r := Real.sqrt D
    let b₁ := -(k 1 / 2) - r
    let b₂ := -(k 1 / 2) + r
    have hb₁₂ : b₁ ≤ b₂ := by dsimp [b₁, b₂]; linarith [Real.sqrt_nonneg D]
    have hw_fact : ∀ x : ℝ, w x = -((x - b₁) * (x - b₂)) := fun x ↦ by
      have hsq : r ^ 2 = D := Real.sq_sqrt hD
      calc w x = -((x + k 1 / 2) ^ 2 - D) := by dsimp [w, D]; ring
        _ = -((x + k 1 / 2) ^ 2 - r ^ 2) := by rw [hsq]
        _ = -((x - b₁) * (x - b₂)) := by dsimp [b₁, b₂]; ring
    refine ⟨b₁, b₂, hb₁₂, ?_⟩
    filter_upwards [hae] with x ⟨h1, h0⟩
    refine ⟨fun hx ↦ h1 ?_, fun hx ↦ h0 ?_⟩
    · rw [hw_fact x]
      exact neg_pos.mpr (mul_neg_of_pos_of_neg (sub_pos.mpr hx.1) (sub_neg.mpr hx.2))
    · rw [hw_fact x]
      refine neg_lt_zero.mpr ?_
      rcases hx with hlt | hgt
      · exact mul_pos_of_neg_of_neg (sub_neg.mpr hlt) (sub_neg.mpr (hlt.trans_le hb₁₂))
      · exact mul_pos (sub_pos.mpr (hb₁₂.trans_lt hgt)) (sub_pos.mpr hgt)
  · exfalso
    have hD_neg : D < 0 := lt_of_not_ge hD
    have hw_neg : ∀ x : ℝ, w x < 0 := fun x ↦ by
      have hsq : 0 ≤ (x + k 1 / 2) ^ 2 := sq_nonneg _
      have hrew : w x = -((x + k 1 / 2) ^ 2 - D) := by dsimp [w, D]; ring
      linarith
    have hp0 : p =ᵐ[μ] 0 := hae.mono fun x ⟨_, h0⟩ ↦ h0 (hw_neg x)
    exact hz.ne' (by rw [ez_ae_eq hp0, ez_zero])

private lemma isTwoRootComplForm_genRdd {μ : Measure ℝ} {zBar : ℝ} (hz : zBar ∈ Ioo (-1 : ℝ) 1) :
    IsTwoRootComplForm μ (genRdd μ zBar) := by
  obtain ⟨_, hgt, hlt⟩ := genRdd_threshold_finite_of_Ioo μ hz
  refine isTwoRootComplForm_iff.mpr ⟨⊥, (μ.quantile ((1 - zBar) / 2) : EReal), bot_le, ?_⟩
  refine ae_of_all _ fun x ↦ ⟨fun hx ↦ ?_, fun hx ↦ hlt x (EReal.coe_lt_coe_iff.mp hx.2)⟩
  rcases hx with hbot | htop
  · exact absurd hbot not_lt_bot
  · exact hgt x (EReal.coe_lt_coe_iff.mp htop)

private lemma isIntervalForm_genRdd {μ : Measure ℝ} {zBar : ℝ} (hz : zBar ∈ Ioo (-1 : ℝ) 1) :
    IsIntervalForm μ (genRdd μ zBar) := by
  obtain ⟨_, hgt, hlt⟩ := genRdd_threshold_finite_of_Ioo μ hz
  refine isIntervalForm_iff.mpr ⟨(μ.quantile ((1 - zBar) / 2) : EReal), ⊤, le_top, ?_⟩
  refine ae_of_all _ fun x ↦ ⟨fun hx ↦ hgt x (EReal.coe_lt_coe_iff.mp hx.1), fun hx ↦ ?_⟩
  rcases hx with hlt' | htop
  · exact hlt x (EReal.coe_lt_coe_iff.mp hlt')
  · exact absurd htop not_top_lt

private lemma basis2_integrable {μ : Measure ℝ} (hμ : IsCenteredFiniteVar μ) :
    ∀ i : Fin 2, Integrable (![fun _ : ℝ ↦ (1 : ℝ), id] i) μ := fun i ↦ by
  have _ := hμ.isProbabilityMeasure
  fin_cases i
  · exact integrable_const 1
  · exact hμ.integrable_id

private lemma feasible_of_momentVec_phi1 {μ : Measure ℝ} {zBar xzBar : ℝ} {q : ℝ → ℝ}
    (hqm : q ∈ allDesigns)
    (hm : momentVec μ ![fun _ : ℝ ↦ (1 : ℝ), id] q = phi1Homeo μ (zBar, xzBar)) :
    IsFeasibleFor μ allDesigns zBar xzBar q := by
  have hm' : momentVec μ ![fun _ : ℝ ↦ (1 : ℝ), fun x : ℝ ↦ x] q =
      phi1Homeo μ (zBar, xzBar) := hm
  rw [← phi1Homeo_moments μ q] at hm'
  have hinj := (phi1Homeo μ).injective hm'
  exact isFeasibleFor_iff.mpr ⟨hqm, congrArg Prod.fst hinj, congrArg Prod.snd hinj⟩

private lemma momentVec_phi1_of_feasible {μ : Measure ℝ} {zBar xzBar : ℝ} {q : ℝ → ℝ}
    (hqf : IsFeasibleFor μ allDesigns zBar xzBar q) :
    momentVec μ ![fun _ : ℝ ↦ (1 : ℝ), id] q = phi1Homeo μ (zBar, xzBar) := by
  change momentVec μ ![fun _ : ℝ ↦ (1 : ℝ), fun x : ℝ ↦ x] q = phi1Homeo μ (zBar, xzBar)
  rw [← phi1Homeo_moments μ q, hqf.ez_eq, hqf.exz_eq]

private lemma mem_feasibleInputSpace_unpack {μ : Measure ℝ} {zBar xzBar : ℝ}
    (hq : (zBar, xzBar) ∈ feasibleInputSpace μ) :
    -1 < zBar ∧ zBar < 1 ∧ 0 ≤ xzBar ∧ xzBar ≤ exzMax μ zBar :=
  mem_feasibleInputSpace_iff.mp hq

/-- **Proposition 1 (existence, `pMax`)**: for every `(zBar, xzBar) ∈ feasibleInputSpace μ`,
there exists a feasible design in `IsTwoRootComplForm` maximizing `ex2z` over `allDesigns`. -/
theorem exists_pMaxAll {μ : Measure ℝ} (hμ : IsCenteredFiniteVar μ)
    {zBar xzBar : ℝ} (hq : (zBar, xzBar) ∈ feasibleInputSpace μ) :
    ∃ p : ℝ → ℝ, IsFeasibleFor μ allDesigns zBar xzBar p ∧ IsTwoRootComplForm μ p ∧
      ∀ q, IsFeasibleFor μ allDesigns zBar xzBar q → ex2z μ q ≤ ex2z μ p := by
  have _ := hμ.isProbabilityMeasure
  rcases mem_feasibleInputSpace_unpack hq with ⟨hz1, hz2, hxz0, hxz_max⟩
  rcases eq_or_lt_of_le hxz_max with h_eq | h_lt
  · refine ⟨genRdd μ zBar, ?_, isTwoRootComplForm_genRdd ⟨hz1, hz2⟩, fun q hqf ↦ ?_⟩
    · refine isFeasibleFor_iff.mpr ⟨mem_allDesigns_iff.mpr (genRdd_isRandomizedTest μ zBar),
        ez_genRdd μ ⟨hz1.le, hz2.le⟩, ?_⟩
      rw [← exzMax_def, h_eq]
    · exact (ex2z_ae_eq ((exz_le_exzMax hμ ⟨hz1.le, hz2.le⟩ hqf.mem hqf.ez_eq).2.mp
        (hqf.exz_eq.trans h_eq))).le
  · obtain ⟨hmin_neg, _⟩ := exzMin_lt_zero_lt_exzMax hμ ⟨hz1, hz2⟩
    have hint := phi1_mem_interior_momentImage_all hμ ⟨hz1, hz2⟩ ⟨hmin_neg.trans_le hxz0, h_lt⟩
    obtain ⟨pStar, hpStar_mem, k, hmom, hk⟩ :=
      lemma_np_allDesigns (basis2_integrable hμ) hμ.integrable_sq hint
    have hpStar_feas := feasible_of_momentVec_phi1 hpStar_mem hmom
    obtain ⟨a₁, a₂, ha₁₂, hae⟩ :=
      twoRootComplForm_of_quad_max hμ hpStar_mem (by rw [hpStar_feas.ez_eq]; exact hz2) k hk
    refine ⟨pStar, hpStar_feas, twoRootComplForm_coe_of_real ha₁₂ hae, fun q hqf ↦ ?_⟩
    have hq_le := (lemma_np_allDesigns_iff (basis2_integrable hμ) hμ.integrable_sq hint
      hpStar_mem hmom).mpr ⟨k, hk⟩ q hqf.mem (momentVec_phi1_of_feasible hqf)
    have hmul_le : ∫ x, x ^ 2 * q x ∂μ ≤ ∫ x, x ^ 2 * pStar x ∂μ := by
      simpa [mul_comm] using hq_le
    rw [ex2z_def, ex2z_def]; linarith

/-- **Proposition 1 (existence, `pMin`)**: for every `(zBar, xzBar) ∈ feasibleInputSpace μ`,
there exists a feasible design in `IsIntervalForm` minimizing `ex2z` over `allDesigns`. -/
theorem exists_pMinAll {μ : Measure ℝ} (hμ : IsCenteredFiniteVar μ)
    {zBar xzBar : ℝ} (hq : (zBar, xzBar) ∈ feasibleInputSpace μ) :
    ∃ p : ℝ → ℝ, IsFeasibleFor μ allDesigns zBar xzBar p ∧ IsIntervalForm μ p ∧
      ∀ q, IsFeasibleFor μ allDesigns zBar xzBar q → ex2z μ p ≤ ex2z μ q := by
  have _ := hμ.isProbabilityMeasure
  rcases mem_feasibleInputSpace_unpack hq with ⟨hz1, hz2, hxz0, hxz_max⟩
  rcases eq_or_lt_of_le hxz_max with h_eq | h_lt
  · refine ⟨genRdd μ zBar, ?_, isIntervalForm_genRdd ⟨hz1, hz2⟩, fun q hqf ↦ ?_⟩
    · refine isFeasibleFor_iff.mpr ⟨mem_allDesigns_iff.mpr (genRdd_isRandomizedTest μ zBar),
        ez_genRdd μ ⟨hz1.le, hz2.le⟩, ?_⟩
      rw [← exzMax_def, h_eq]
    · exact (ex2z_ae_eq ((exz_le_exzMax hμ ⟨hz1.le, hz2.le⟩ hqf.mem hqf.ez_eq).2.mp
        (hqf.exz_eq.trans h_eq))).symm.le
  · obtain ⟨hmin_neg, _⟩ := exzMin_lt_zero_lt_exzMax hμ ⟨hz1, hz2⟩
    have hint := phi1_mem_interior_momentImage_all hμ ⟨hz1, hz2⟩ ⟨hmin_neg.trans_le hxz0, h_lt⟩
    let g : ℝ → ℝ := fun x ↦ -(x ^ 2)
    have hg : Integrable g μ := hμ.integrable_sq.neg
    obtain ⟨pStar, hpStar_mem, k, hmom, hk⟩ :=
      lemma_np_allDesigns (basis2_integrable hμ) hg hint
    have hpStar_feas := feasible_of_momentVec_phi1 hpStar_mem hmom
    obtain ⟨b₁, b₂, hb₁₂, hae⟩ :=
      intervalForm_of_quad_min hμ hpStar_mem (by rw [hpStar_feas.ez_eq]; exact hz1) k hk
    refine ⟨pStar, hpStar_feas, intervalForm_coe_of_real hb₁₂ hae, fun q hqf ↦ ?_⟩
    have hq_le := (lemma_np_allDesigns_iff (basis2_integrable hμ) hg hint
      hpStar_mem hmom).mpr ⟨k, hk⟩ q hqf.mem (momentVec_phi1_of_feasible hqf)
    have hrew : ∀ r : ℝ → ℝ, (fun x ↦ r x * g x) = fun x ↦ -(x ^ 2 * r x) :=
      fun r ↦ funext fun x ↦ by dsimp [g]; ring
    have hq_neg : ∫ x, q x * g x ∂μ = -(∫ x, x ^ 2 * q x ∂μ) := by rw [hrew q, integral_neg]
    have hp_neg : ∫ x, pStar x * g x ∂μ = -(∫ x, x ^ 2 * pStar x ∂μ) := by
      rw [hrew pStar, integral_neg]
    rw [ex2z_def, ex2z_def]; linarith

/-- Canonical upper extremal unconstrained design `pMax` solving Proposition 1
(`\label{prop:pmax_pmin}`, `\label{eq:gen_p_max_min}`, `rev2.tex:1148-1166`). -/
noncomputable def pMaxAll (μ : Measure ℝ) (zBar xzBar : ℝ) : ℝ → ℝ :=
  @dite (ℝ → ℝ) (IsCenteredFiniteVar μ ∧ (zBar, xzBar) ∈ feasibleInputSpace μ)
    (Classical.propDecidable _) (fun h ↦ (exists_pMaxAll h.1 h.2).choose) (fun _ ↦ 0)

theorem pMaxAll_def (μ : Measure ℝ) (zBar xzBar : ℝ) :
    pMaxAll μ zBar xzBar =
      @dite (ℝ → ℝ) (IsCenteredFiniteVar μ ∧ (zBar, xzBar) ∈ feasibleInputSpace μ)
        (Classical.propDecidable _) (fun h ↦ (exists_pMaxAll h.1 h.2).choose) (fun _ ↦ 0) :=
  by rfl

/-- Canonical lower extremal unconstrained design `pMin` solving Proposition 1
(`\label{prop:pmax_pmin}`, `\label{eq:gen_p_max_min}`, `rev2.tex:1148-1166`). -/
noncomputable def pMinAll (μ : Measure ℝ) (zBar xzBar : ℝ) : ℝ → ℝ :=
  @dite (ℝ → ℝ) (IsCenteredFiniteVar μ ∧ (zBar, xzBar) ∈ feasibleInputSpace μ)
    (Classical.propDecidable _) (fun h ↦ (exists_pMinAll h.1 h.2).choose) (fun _ ↦ 0)

theorem pMinAll_def (μ : Measure ℝ) (zBar xzBar : ℝ) :
    pMinAll μ zBar xzBar =
      @dite (ℝ → ℝ) (IsCenteredFiniteVar μ ∧ (zBar, xzBar) ∈ feasibleInputSpace μ)
        (Classical.propDecidable _) (fun h ↦ (exists_pMinAll h.1 h.2).choose) (fun _ ↦ 0) :=
  by rfl

/-- Maximum attainable second moment `E[x^2 z]` over `allDesigns` at `(zBar, xzBar)`. -/
noncomputable def IAllMax (μ : Measure ℝ) (zBar xzBar : ℝ) : ℝ :=
  ex2z μ (pMaxAll μ zBar xzBar)

theorem IAllMax_def (μ : Measure ℝ) (zBar xzBar : ℝ) :
    IAllMax μ zBar xzBar = ex2z μ (pMaxAll μ zBar xzBar) := by rfl

/-- Minimum attainable second moment `E[x^2 z]` over `allDesigns` at `(zBar, xzBar)`. -/
noncomputable def IAllMin (μ : Measure ℝ) (zBar xzBar : ℝ) : ℝ :=
  ex2z μ (pMinAll μ zBar xzBar)

theorem IAllMin_def (μ : Measure ℝ) (zBar xzBar : ℝ) :
    IAllMin μ zBar xzBar = ex2z μ (pMinAll μ zBar xzBar) := by rfl

theorem pMaxAll_isFeasibleFor {μ : Measure ℝ} (hμ : IsCenteredFiniteVar μ)
    {zBar xzBar : ℝ} (hq : (zBar, xzBar) ∈ feasibleInputSpace μ) :
    IsFeasibleFor μ allDesigns zBar xzBar (pMaxAll μ zBar xzBar) := by
  rw [pMaxAll_def, dite_eq_left ⟨hμ, hq⟩]; exact (exists_pMaxAll hμ hq).choose_spec.1

theorem pMinAll_isFeasibleFor {μ : Measure ℝ} (hμ : IsCenteredFiniteVar μ)
    {zBar xzBar : ℝ} (hq : (zBar, xzBar) ∈ feasibleInputSpace μ) :
    IsFeasibleFor μ allDesigns zBar xzBar (pMinAll μ zBar xzBar) := by
  rw [pMinAll_def, dite_eq_left ⟨hμ, hq⟩]; exact (exists_pMinAll hμ hq).choose_spec.1

theorem pMaxAll_isTwoRootComplForm {μ : Measure ℝ} (hμ : IsCenteredFiniteVar μ)
    {zBar xzBar : ℝ} (hq : (zBar, xzBar) ∈ feasibleInputSpace μ) :
    IsTwoRootComplForm μ (pMaxAll μ zBar xzBar) := by
  rw [pMaxAll_def, dite_eq_left ⟨hμ, hq⟩]; exact (exists_pMaxAll hμ hq).choose_spec.2.1

theorem pMinAll_isIntervalForm {μ : Measure ℝ} (hμ : IsCenteredFiniteVar μ)
    {zBar xzBar : ℝ} (hq : (zBar, xzBar) ∈ feasibleInputSpace μ) :
    IsIntervalForm μ (pMinAll μ zBar xzBar) := by
  rw [pMinAll_def, dite_eq_left ⟨hμ, hq⟩]; exact (exists_pMinAll hμ hq).choose_spec.2.1

theorem pMaxAll_isMax {μ : Measure ℝ} (hμ : IsCenteredFiniteVar μ)
    {zBar xzBar : ℝ} (hq : (zBar, xzBar) ∈ feasibleInputSpace μ)
    {q : ℝ → ℝ} (hqf : IsFeasibleFor μ allDesigns zBar xzBar q) :
    ex2z μ q ≤ ex2z μ (pMaxAll μ zBar xzBar) := by
  rw [pMaxAll_def, dite_eq_left ⟨hμ, hq⟩]; exact (exists_pMaxAll hμ hq).choose_spec.2.2 q hqf

theorem pMinAll_isMin {μ : Measure ℝ} (hμ : IsCenteredFiniteVar μ)
    {zBar xzBar : ℝ} (hq : (zBar, xzBar) ∈ feasibleInputSpace μ)
    {q : ℝ → ℝ} (hqf : IsFeasibleFor μ allDesigns zBar xzBar q) :
    ex2z μ (pMinAll μ zBar xzBar) ≤ ex2z μ q := by
  rw [pMinAll_def, dite_eq_left ⟨hμ, hq⟩]; exact (exists_pMinAll hμ hq).choose_spec.2.2 q hqf

/-- **Proposition 1 (a.e. uniqueness from optimality, `pMax`)**: any feasible design maximizing
`ex2z` over `allDesigns` agrees `μ`-almost everywhere with `pMaxAll μ zBar xzBar`. -/
theorem pMaxAll_unique_ae_of_isMax {μ : Measure ℝ} (hμ : IsCenteredFiniteVar μ)
    {zBar xzBar : ℝ} (hq : (zBar, xzBar) ∈ feasibleInputSpace μ)
    {p : ℝ → ℝ} (hpf : IsFeasibleFor μ allDesigns zBar xzBar p)
    (hp_max : ∀ q, IsFeasibleFor μ allDesigns zBar xzBar q → ex2z μ q ≤ ex2z μ p) :
    p =ᵐ[μ] pMaxAll μ zBar xzBar := by
  have _ := hμ.isProbabilityMeasure
  rcases mem_feasibleInputSpace_unpack hq with ⟨hz1, hz2, hxz0, hxz_max⟩
  rcases eq_or_lt_of_le hxz_max with h_eq | h_lt
  · have h1 := (exz_le_exzMax hμ ⟨hz1.le, hz2.le⟩ hpf.mem hpf.ez_eq).2.mp (hpf.exz_eq.trans h_eq)
    have hpf' := pMaxAll_isFeasibleFor hμ hq
    have h2 := (exz_le_exzMax hμ ⟨hz1.le, hz2.le⟩ hpf'.mem hpf'.ez_eq).2.mp
      (hpf'.exz_eq.trans h_eq)
    exact h1.trans h2.symm
  · obtain ⟨hmin_neg, _⟩ := exzMin_lt_zero_lt_exzMax hμ ⟨hz1, hz2⟩
    have hint := phi1_mem_interior_momentImage_all hμ ⟨hz1, hz2⟩ ⟨hmin_neg.trans_le hxz0, h_lt⟩
    have hmom := momentVec_phi1_of_feasible hpf
    have hslice : ∀ q ∈ allDesigns, momentVec μ ![fun _ : ℝ ↦ (1 : ℝ), id] q =
        phi1Homeo μ (zBar, xzBar) → ∫ x, q x * x ^ 2 ∂μ ≤ ∫ x, p x * x ^ 2 ∂μ := by
      intro q hqm hqc
      have hex := hp_max q (feasible_of_momentVec_phi1 hqm hqc)
      rw [ex2z_def, ex2z_def] at hex
      have hle : ∫ x, x ^ 2 * q x ∂μ ≤ ∫ x, x ^ 2 * p x ∂μ := by linarith
      simpa [mul_comm] using hle
    obtain ⟨k, hk⟩ := (lemma_np_allDesigns_iff (basis2_integrable hμ) hμ.integrable_sq hint
      hpf.mem hmom).mp hslice
    obtain ⟨a₁, a₂, ha₁₂, hae⟩ :=
      twoRootComplForm_of_quad_max hμ hpf.mem (by rw [hpf.ez_eq]; exact hz2) k hk
    have hpMax_feas := pMaxAll_isFeasibleFor hμ hq
    exact ae_eq_of_isTwoRootComplForm hμ hpf.mem hpMax_feas.mem
      (by rw [hpf.ez_eq]; exact ⟨hz1, hz2⟩) (hpf.ez_eq.trans hpMax_feas.ez_eq.symm)
      (hpf.exz_eq.trans hpMax_feas.exz_eq.symm)
      (twoRootComplForm_coe_of_real ha₁₂ hae) (pMaxAll_isTwoRootComplForm hμ hq)

/-- **Proposition 1 (a.e. uniqueness from form, `pMax`)**: any feasible design satisfying
`IsTwoRootComplForm μ p` agrees `μ`-almost everywhere with `pMaxAll μ zBar xzBar`. -/
theorem pMaxAll_unique_ae_of_isTwoRootComplForm {μ : Measure ℝ} (hμ : IsCenteredFiniteVar μ)
    {zBar xzBar : ℝ} (hq : (zBar, xzBar) ∈ feasibleInputSpace μ)
    {p : ℝ → ℝ} (hpf : IsFeasibleFor μ allDesigns zBar xzBar p)
    (hp_form : IsTwoRootComplForm μ p) : p =ᵐ[μ] pMaxAll μ zBar xzBar := by
  rcases mem_feasibleInputSpace_unpack hq with ⟨hz1, hz2, _, _⟩
  have hpMax_feas := pMaxAll_isFeasibleFor hμ hq
  exact ae_eq_of_isTwoRootComplForm hμ hpf.mem hpMax_feas.mem
    (by rw [hpf.ez_eq]; exact ⟨hz1, hz2⟩) (hpf.ez_eq.trans hpMax_feas.ez_eq.symm)
    (hpf.exz_eq.trans hpMax_feas.exz_eq.symm) hp_form (pMaxAll_isTwoRootComplForm hμ hq)

/-- **Proposition 1 (characterization of `pMax`)**: a feasible design maximizes `ex2z` over
`allDesigns` if and only if it satisfies `IsTwoRootComplForm μ p`. -/
theorem isMax_ex2z_allDesigns_iff {μ : Measure ℝ} (hμ : IsCenteredFiniteVar μ)
    {zBar xzBar : ℝ} (hq : (zBar, xzBar) ∈ feasibleInputSpace μ)
    {p : ℝ → ℝ} (hpf : IsFeasibleFor μ allDesigns zBar xzBar p) :
    (∀ q, IsFeasibleFor μ allDesigns zBar xzBar q → ex2z μ q ≤ ex2z μ p) ↔
      IsTwoRootComplForm μ p := by
  constructor
  · intro hp_max
    exact (isTwoRootComplForm_ae_eq (pMaxAll_unique_ae_of_isMax hμ hq hpf hp_max)).mpr
      (pMaxAll_isTwoRootComplForm hμ hq)
  · intro hp_form q hqf
    rw [ex2z_ae_eq (pMaxAll_unique_ae_of_isTwoRootComplForm hμ hq hpf hp_form)]
    exact pMaxAll_isMax hμ hq hqf

/-- **Proposition 1 (a.e. uniqueness from optimality, `pMin`)**: any feasible design minimizing
`ex2z` over `allDesigns` agrees `μ`-almost everywhere with `pMinAll μ zBar xzBar`. -/
theorem pMinAll_unique_ae_of_isMin {μ : Measure ℝ} (hμ : IsCenteredFiniteVar μ)
    {zBar xzBar : ℝ} (hq : (zBar, xzBar) ∈ feasibleInputSpace μ)
    {p : ℝ → ℝ} (hpf : IsFeasibleFor μ allDesigns zBar xzBar p)
    (hp_min : ∀ q, IsFeasibleFor μ allDesigns zBar xzBar q → ex2z μ p ≤ ex2z μ q) :
    p =ᵐ[μ] pMinAll μ zBar xzBar := by
  have _ := hμ.isProbabilityMeasure
  rcases mem_feasibleInputSpace_unpack hq with ⟨hz1, hz2, hxz0, hxz_max⟩
  rcases eq_or_lt_of_le hxz_max with h_eq | h_lt
  · have h1 := (exz_le_exzMax hμ ⟨hz1.le, hz2.le⟩ hpf.mem hpf.ez_eq).2.mp (hpf.exz_eq.trans h_eq)
    have hpf' := pMinAll_isFeasibleFor hμ hq
    have h2 := (exz_le_exzMax hμ ⟨hz1.le, hz2.le⟩ hpf'.mem hpf'.ez_eq).2.mp
      (hpf'.exz_eq.trans h_eq)
    exact h1.trans h2.symm
  · obtain ⟨hmin_neg, _⟩ := exzMin_lt_zero_lt_exzMax hμ ⟨hz1, hz2⟩
    have hint := phi1_mem_interior_momentImage_all hμ ⟨hz1, hz2⟩ ⟨hmin_neg.trans_le hxz0, h_lt⟩
    let g : ℝ → ℝ := fun x ↦ -(x ^ 2)
    have hmom := momentVec_phi1_of_feasible hpf
    have hslice : ∀ q ∈ allDesigns, momentVec μ ![fun _ : ℝ ↦ (1 : ℝ), id] q =
        phi1Homeo μ (zBar, xzBar) → ∫ x, q x * g x ∂μ ≤ ∫ x, p x * g x ∂μ := by
      intro q hqm hqc
      have hex := hp_min q (feasible_of_momentVec_phi1 hqm hqc)
      have hrew : ∀ r : ℝ → ℝ, (fun x ↦ r x * g x) = fun x ↦ -(x ^ 2 * r x) :=
        fun r ↦ funext fun x ↦ by dsimp [g]; ring
      have hq_neg : ∫ x, q x * g x ∂μ = -(∫ x, x ^ 2 * q x ∂μ) := by rw [hrew q, integral_neg]
      have hp_neg : ∫ x, p x * g x ∂μ = -(∫ x, x ^ 2 * p x ∂μ) := by rw [hrew p, integral_neg]
      rw [ex2z_def, ex2z_def] at hex; linarith
    obtain ⟨k, hk⟩ := (lemma_np_allDesigns_iff (basis2_integrable hμ) hμ.integrable_sq.neg hint
      hpf.mem hmom).mp hslice
    obtain ⟨b₁, b₂, hb₁₂, hae⟩ :=
      intervalForm_of_quad_min hμ hpf.mem (by rw [hpf.ez_eq]; exact hz1) k hk
    have hpMin_feas := pMinAll_isFeasibleFor hμ hq
    exact ae_eq_of_isIntervalForm hμ hpf.mem hpMin_feas.mem
      (by rw [hpf.ez_eq]; exact ⟨hz1, hz2⟩) (hpf.ez_eq.trans hpMin_feas.ez_eq.symm)
      (hpf.exz_eq.trans hpMin_feas.exz_eq.symm)
      (intervalForm_coe_of_real hb₁₂ hae) (pMinAll_isIntervalForm hμ hq)

/-- **Proposition 1 (a.e. uniqueness from form, `pMin`)**: any feasible design satisfying
`IsIntervalForm μ p` agrees `μ`-almost everywhere with `pMinAll μ zBar xzBar`. -/
theorem pMinAll_unique_ae_of_isIntervalForm {μ : Measure ℝ} (hμ : IsCenteredFiniteVar μ)
    {zBar xzBar : ℝ} (hq : (zBar, xzBar) ∈ feasibleInputSpace μ)
    {p : ℝ → ℝ} (hpf : IsFeasibleFor μ allDesigns zBar xzBar p)
    (hp_form : IsIntervalForm μ p) : p =ᵐ[μ] pMinAll μ zBar xzBar := by
  rcases mem_feasibleInputSpace_unpack hq with ⟨hz1, hz2, _, _⟩
  have hpMin_feas := pMinAll_isFeasibleFor hμ hq
  exact ae_eq_of_isIntervalForm hμ hpf.mem hpMin_feas.mem
    (by rw [hpf.ez_eq]; exact ⟨hz1, hz2⟩) (hpf.ez_eq.trans hpMin_feas.ez_eq.symm)
    (hpf.exz_eq.trans hpMin_feas.exz_eq.symm) hp_form (pMinAll_isIntervalForm hμ hq)

/-- **Proposition 1 (characterization of `pMin`)**: a feasible design minimizes `ex2z` over
`allDesigns` if and only if it satisfies `IsIntervalForm μ p`. -/
theorem isMin_ex2z_allDesigns_iff {μ : Measure ℝ} (hμ : IsCenteredFiniteVar μ)
    {zBar xzBar : ℝ} (hq : (zBar, xzBar) ∈ feasibleInputSpace μ)
    {p : ℝ → ℝ} (hpf : IsFeasibleFor μ allDesigns zBar xzBar p) :
    (∀ q, IsFeasibleFor μ allDesigns zBar xzBar q → ex2z μ p ≤ ex2z μ q) ↔
      IsIntervalForm μ p := by
  constructor
  · intro hp_min
    exact (isIntervalForm_ae_eq (pMinAll_unique_ae_of_isMin hμ hq hpf hp_min)).mpr
      (pMinAll_isIntervalForm hμ hq)
  · intro hp_form q hqf
    rw [ex2z_ae_eq (pMinAll_unique_ae_of_isIntervalForm hμ hq hpf hp_form)]
    exact pMinAll_isMin hμ hq hqf

/-- When `xzBar < exzMax μ zBar`, `pMaxAll μ zBar xzBar` admits finite real cutoffs `a₁ ≤ a₂`. -/
theorem pMaxAll_finite_roots {μ : Measure ℝ} (hμ : IsCenteredFiniteVar μ)
    {zBar xzBar : ℝ} (hq : (zBar, xzBar) ∈ feasibleInputSpace μ)
    (hlt : xzBar < exzMax μ zBar) :
    ∃ a₁ a₂ : ℝ, a₁ ≤ a₂ ∧
      ∀ᵐ x : ℝ ∂μ, (x < a₁ ∨ a₂ < x → pMaxAll μ zBar xzBar x = 1) ∧
        (a₁ < x ∧ x < a₂ → pMaxAll μ zBar xzBar x = 0) := by
  have hp_feas := pMaxAll_isFeasibleFor hμ hq
  rcases mem_feasibleInputSpace_unpack hq with ⟨hz1, hz2, hxz0, _⟩
  have hz : ez μ (pMaxAll μ zBar xzBar) ∈ Ioo (-1 : ℝ) 1 := by
    rw [hp_feas.ez_eq]; exact ⟨hz1, hz2⟩
  rcases twoRootComplForm_finite_or_extremal hμ hp_feas.mem hz
      (pMaxAll_isTwoRootComplForm hμ hq) with h1 | h2 | hfin
  · rw [hp_feas.ez_eq, hp_feas.exz_eq] at h1; exact absurd h1 hlt.ne
  · have hmin_neg := (exzMin_lt_zero_lt_exzMax hμ ⟨hz1, hz2⟩).1
    rw [hp_feas.ez_eq, hp_feas.exz_eq] at h2; linarith
  · exact hfin

/-- When `xzBar < exzMax μ zBar`, `pMinAll μ zBar xzBar` admits finite real cutoffs `b₁ ≤ b₂`. -/
theorem pMinAll_finite_roots {μ : Measure ℝ} (hμ : IsCenteredFiniteVar μ)
    {zBar xzBar : ℝ} (hq : (zBar, xzBar) ∈ feasibleInputSpace μ)
    (hlt : xzBar < exzMax μ zBar) :
    ∃ b₁ b₂ : ℝ, b₁ ≤ b₂ ∧
      ∀ᵐ x : ℝ ∂μ, (b₁ < x ∧ x < b₂ → pMinAll μ zBar xzBar x = 1) ∧
        (x < b₁ ∨ b₂ < x → pMinAll μ zBar xzBar x = 0) := by
  have hp_feas := pMinAll_isFeasibleFor hμ hq
  rcases mem_feasibleInputSpace_unpack hq with ⟨hz1, hz2, hxz0, _⟩
  have hz : ez μ (pMinAll μ zBar xzBar) ∈ Ioo (-1 : ℝ) 1 := by
    rw [hp_feas.ez_eq]; exact ⟨hz1, hz2⟩
  rcases intervalForm_finite_or_extremal hμ hp_feas.mem hz
      (pMinAll_isIntervalForm hμ hq) with h1 | h2 | hfin
  · have hmin_neg := (exzMin_lt_zero_lt_exzMax hμ ⟨hz1, hz2⟩).1
    rw [hp_feas.ez_eq, hp_feas.exz_eq] at h1; linarith
  · rw [hp_feas.ez_eq, hp_feas.exz_eq] at h2; exact absurd h2 hlt.ne
  · exact hfin

theorem IAllMin_le_IAllMax {μ : Measure ℝ} (hμ : IsCenteredFiniteVar μ)
    {zBar xzBar : ℝ} (hq : (zBar, xzBar) ∈ feasibleInputSpace μ) :
    IAllMin μ zBar xzBar ≤ IAllMax μ zBar xzBar := by
  rw [IAllMin_def, IAllMax_def]
  exact pMaxAll_isMax hμ hq (pMinAll_isFeasibleFor hμ hq)

/-- **Interval characterization of `attainableX2Z μ allDesigns zBar xzBar`** (`rev2.tex:1006`,
`rev2.tex:1151`): on `feasibleInputSpace μ`, `attainableX2Z μ allDesigns zBar xzBar =
Icc (IAllMin μ zBar xzBar) (IAllMax μ zBar xzBar)`. -/
theorem attainableX2Z_allDesigns_eq_Icc {μ : Measure ℝ} (hμ : IsCenteredFiniteVar μ)
    {zBar xzBar : ℝ} (hq : (zBar, xzBar) ∈ feasibleInputSpace μ) :
    attainableX2Z μ allDesigns zBar xzBar =
      Icc (IAllMin μ zBar xzBar) (IAllMax μ zBar xzBar) := by
  ext γ
  rw [mem_attainableX2Z_iff, mem_Icc, IAllMin_def, IAllMax_def]
  constructor
  · rintro ⟨p, hpf, rfl⟩
    exact ⟨pMinAll_isMin hμ hq hpf, pMaxAll_isMax hμ hq hpf⟩
  · rintro ⟨hlo, hhi⟩
    exact lemma_convex_combinations hμ (fun _ h ↦ h) convex_allDesigns
      (pMinAll_isFeasibleFor hμ hq) (pMaxAll_isFeasibleFor hμ hq) hlo hhi

end Proposition1

/-! ### 4. Globally Optimal Three-Root Alternating Designs (Theorem 1) -/

section Theorem1

/-- Three-root alternating design form (`\label{eq:p_opt}`, `rev2.tex:1317-1324`):
`p x = 1` on `(-∞, a₁) ∪ (a₂, a₃)` and `p x = 0` on `(a₁, a₂) ∪ (a₃, ∞)` `μ`-a.e. -/
def IsThreeRootAltForm (μ : Measure ℝ) (p : ℝ → ℝ) : Prop :=
  ∃ a₁ a₂ a₃ : EReal, a₁ ≤ a₂ ∧ a₂ ≤ a₃ ∧
    ∀ᵐ x : ℝ ∂μ,
      (((x : EReal) < a₁ ∨ (a₂ < (x : EReal) ∧ (x : EReal) < a₃)) → p x = 1) ∧
      (((a₁ < (x : EReal) ∧ (x : EReal) < a₂) ∨ a₃ < (x : EReal)) → p x = 0)

theorem isThreeRootAltForm_def (μ : Measure ℝ) (p : ℝ → ℝ) :
    IsThreeRootAltForm μ p =
      (∃ a₁ a₂ a₃ : EReal, a₁ ≤ a₂ ∧ a₂ ≤ a₃ ∧
        ∀ᵐ x : ℝ ∂μ,
          (((x : EReal) < a₁ ∨ (a₂ < (x : EReal) ∧ (x : EReal) < a₃)) → p x = 1) ∧
          (((a₁ < (x : EReal) ∧ (x : EReal) < a₂) ∨ a₃ < (x : EReal)) → p x = 0)) := by rfl

@[simp, grind =]
theorem isThreeRootAltForm_iff {μ : Measure ℝ} {p : ℝ → ℝ} :
    IsThreeRootAltForm μ p ↔
      ∃ a₁ a₂ a₃ : EReal, a₁ ≤ a₂ ∧ a₂ ≤ a₃ ∧
        ∀ᵐ x : ℝ ∂μ,
          (((x : EReal) < a₁ ∨ (a₂ < (x : EReal) ∧ (x : EReal) < a₃)) → p x = 1) ∧
          (((a₁ < (x : EReal) ∧ (x : EReal) < a₂) ∨ a₃ < (x : EReal)) → p x = 0) := by rfl

theorem isThreeRootAltForm_of_finite {μ : Measure ℝ} {p : ℝ → ℝ} {a₁ a₂ a₃ : ℝ}
    (h12 : a₁ ≤ a₂) (h23 : a₂ ≤ a₃)
    (hae : ∀ᵐ x : ℝ ∂μ, ((x < a₁ ∨ (a₂ < x ∧ x < a₃)) → p x = 1) ∧
      (((a₁ < x ∧ x < a₂) ∨ a₃ < x) → p x = 0)) : IsThreeRootAltForm μ p := by
  refine isThreeRootAltForm_iff.mpr ⟨(a₁ : EReal), (a₂ : EReal), (a₃ : EReal),
    EReal.coe_le_coe_iff.mpr h12, EReal.coe_le_coe_iff.mpr h23, ?_⟩
  filter_upwards [hae] with x ⟨h1, h0⟩
  simp only [EReal.coe_lt_coe_iff]
  exact ⟨h1, h0⟩

theorem isThreeRootAltForm_of_isIntervalForm {μ : Measure ℝ} {p : ℝ → ℝ}
    (h : IsIntervalForm μ p) : IsThreeRootAltForm μ p := by
  obtain ⟨b₁, b₂, hle, hae⟩ := isIntervalForm_iff.mp h
  refine isThreeRootAltForm_iff.mpr ⟨⊥, b₁, b₂, bot_le, hle, ?_⟩
  filter_upwards [hae] with x ⟨h1, h0⟩
  refine ⟨fun hx ↦ h1 (hx.elim (fun hb ↦ absurd hb not_lt_bot) id), fun hx ↦ h0 ?_⟩
  rcases hx with ⟨_, hlt⟩ | hgt
  · exact Or.inl hlt
  · exact Or.inr hgt

theorem isThreeRootAltForm_of_isTwoRootComplForm {μ : Measure ℝ} {p : ℝ → ℝ}
    (h : IsTwoRootComplForm μ p) : IsThreeRootAltForm μ p := by
  obtain ⟨a₁, a₂, hle, hae⟩ := isTwoRootComplForm_iff.mp h
  refine isThreeRootAltForm_iff.mpr ⟨a₁, a₂, ⊤, hle, le_top, ?_⟩
  filter_upwards [hae] with x ⟨h1, h0⟩
  refine ⟨fun hx ↦ h1 ?_, fun hx ↦ h0 (hx.elim id (fun ht ↦ absurd ht not_top_lt))⟩
  rcases hx with hlt | ⟨hgt, _⟩
  · exact Or.inl hlt
  · exact Or.inr hgt

private lemma exists_root_cubic (k₀ k₁ k₂ : ℝ) :
    ∃ r₀ : ℝ, -(r₀ ^ 3) - k₂ * r₀ ^ 2 - k₁ * r₀ - k₀ = 0 := by
  let g : ℝ → ℝ := fun x ↦ x ^ 3 + k₂ * x ^ 2 + k₁ * x + k₀
  let R : ℝ := max 1 (|k₂| + |k₁| + |k₀| + 1)
  have hR1 : 1 ≤ R := le_max_left _ _
  have hRbd : |k₂| + |k₁| + |k₀| + 1 ≤ R := le_max_right _ _
  have hR2 : R ≤ R ^ 2 := by nlinarith
  have h1R2 : 1 ≤ R ^ 2 := by nlinarith
  have hR2_pos : 0 < R ^ 2 := by positivity
  have hsum_lt : |k₂| * R ^ 2 + |k₁| * R + |k₀| < R ^ 3 := by
    have h1 : |k₁| * R ≤ |k₁| * R ^ 2 := mul_le_mul_of_nonneg_left hR2 (abs_nonneg _)
    have h2 : |k₀| ≤ |k₀| * R ^ 2 := le_mul_of_one_le_right (abs_nonneg _) h1R2
    have h3 : (|k₂| + |k₁| + |k₀| + 1) * R ^ 2 ≤ R * R ^ 2 :=
      mul_le_mul_of_nonneg_right hRbd hR2_pos.le
    nlinarith
  have hg_neg : g (-R) ≤ 0 := by
    have h1 : k₂ * (-R) ^ 2 ≤ |k₂| * R ^ 2 := by
      rw [neg_sq]; exact mul_le_mul_of_nonneg_right (le_abs_self _) hR2_pos.le
    have h2 : k₁ * (-R) ≤ |k₁| * R := by
      calc k₁ * (-R) = (-k₁) * R := by ring
        _ ≤ |k₁| * R := mul_le_mul_of_nonneg_right (neg_le_abs _) (by positivity)
    have h3 : k₀ ≤ |k₀| := le_abs_self _
    dsimp [g]
    nlinarith
  have hg_pos : 0 ≤ g R := by
    have h1 : -(|k₂| * R ^ 2) ≤ k₂ * R ^ 2 := by
      rw [← neg_mul]; exact mul_le_mul_of_nonneg_right (neg_abs_le _) hR2_pos.le
    have h2 : -(|k₁| * R) ≤ k₁ * R := by
      rw [← neg_mul]; exact mul_le_mul_of_nonneg_right (neg_abs_le _) (by positivity)
    have h3 : -|k₀| ≤ k₀ := neg_abs_le _
    dsimp [g]
    nlinarith
  have hIcc : (-R : ℝ) ≤ R := by linarith
  have hg_cont : Continuous g := by dsimp [g]; fun_prop
  obtain ⟨r₀, _, hr₀⟩ :=
    intermediate_value_Icc hIcc hg_cont.continuousOn ⟨hg_neg, hg_pos⟩
  exact ⟨r₀, by dsimp [g] at hr₀; linarith⟩

private lemma threeRoot_of_factor {μ : Measure ℝ} {p w : ℝ → ℝ} {a₁ a₂ a₃ : ℝ}
    (h12 : a₁ ≤ a₂) (h23 : a₂ ≤ a₃)
    (hw_fact : ∀ x : ℝ, w x = -((x - a₁) * (x - a₂) * (x - a₃)))
    (hae : ∀ᵐ x : ℝ ∂μ, (0 < w x → p x = 1) ∧ (w x < 0 → p x = 0)) :
    ∃ b₁ b₂ b₃ : ℝ, b₁ ≤ b₂ ∧ b₂ ≤ b₃ ∧
      ∀ᵐ x : ℝ ∂μ, ((x < b₁ ∨ (b₂ < x ∧ x < b₃)) → p x = 1) ∧
        (((b₁ < x ∧ x < b₂) ∨ b₃ < x) → p x = 0) := by
  refine ⟨a₁, a₂, a₃, h12, h23, ?_⟩
  filter_upwards [hae] with x ⟨h1, h0⟩
  refine ⟨fun hx ↦ h1 ?_, fun hx ↦ h0 ?_⟩
  · rw [hw_fact x, neg_pos]
    rcases hx with hlt | ⟨hgt2, hlt3⟩
    · have h1' : x - a₁ < 0 := sub_neg.mpr hlt
      have h2' : x - a₂ < 0 := sub_neg.mpr (hlt.trans_le h12)
      have h3' : x - a₃ < 0 := sub_neg.mpr (hlt.trans_le (h12.trans h23))
      exact mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg h1' h2') h3'
    · have h1' : 0 < x - a₁ := sub_pos.mpr (h12.trans_lt hgt2)
      have h2' : 0 < x - a₂ := sub_pos.mpr hgt2
      have h3' : x - a₃ < 0 := sub_neg.mpr hlt3
      exact mul_neg_of_pos_of_neg (mul_pos h1' h2') h3'
  · rw [hw_fact x, neg_lt_zero]
    rcases hx with ⟨hgt1, hlt2⟩ | hgt
    · have h1' : 0 < x - a₁ := sub_pos.mpr hgt1
      have h2' : x - a₂ < 0 := sub_neg.mpr hlt2
      have h3' : x - a₃ < 0 := sub_neg.mpr (hlt2.trans_le h23)
      exact mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg h1' h2') h3'
    · have h1' : 0 < x - a₁ := sub_pos.mpr ((h12.trans h23).trans_lt hgt)
      have h2' : 0 < x - a₂ := sub_pos.mpr (h23.trans_lt hgt)
      have h3' : 0 < x - a₃ := sub_pos.mpr hgt
      exact mul_pos (mul_pos h1' h2') h3'

private lemma threeRootAltForm_of_cubic_max {μ : Measure ℝ} (hμ : IsCenteredFiniteVar μ)
    (h3 : Integrable (fun x : ℝ ↦ |x| ^ 3) μ)
    {zBar xzBar : ℝ} (hq : (zBar, xzBar) ∈ feasibleInputSpace μ)
    {pOpt : ℝ → ℝ} (hp_feas : IsFeasibleFor μ allDesigns zBar xzBar pOpt) (k : Fin 3 → ℝ)
    (hmax : ∀ q ∈ allDesigns,
      ∫ x, q x * (-(x ^ 3) - ∑ i : Fin 3,
          k i * ![fun _ : ℝ ↦ (1 : ℝ), fun x : ℝ ↦ x, fun x : ℝ ↦ x ^ 2] i x) ∂μ ≤
        ∫ x, pOpt x * (-(x ^ 3) - ∑ i : Fin 3,
          k i * ![fun _ : ℝ ↦ (1 : ℝ), fun x : ℝ ↦ x, fun x : ℝ ↦ x ^ 2] i x) ∂μ) :
    ∃ a₁ a₂ a₃ : ℝ, a₁ ≤ a₂ ∧ a₂ ≤ a₃ ∧
      ∀ᵐ x : ℝ ∂μ, ((x < a₁ ∨ (a₂ < x ∧ x < a₃)) → pOpt x = 1) ∧
        (((a₁ < x ∧ x < a₂) ∨ a₃ < x) → pOpt x = 0) := by
  have _ := hμ.isProbabilityMeasure
  have hpR := mem_allDesigns_iff.mp hp_feas.mem
  have hq' := mem_feasibleInputSpace_iff.mp hq
  dsimp only at hq'
  rcases hq' with ⟨hz1, hz2, hxz0, _⟩
  let w : ℝ → ℝ := fun x ↦ -(x ^ 3) - k 2 * x ^ 2 - k 1 * x - k 0
  have hw_eq : ∀ x : ℝ, -(x ^ 3) - ∑ i : Fin 3,
      k i * ![fun _ : ℝ ↦ (1 : ℝ), fun x : ℝ ↦ x, fun x : ℝ ↦ x ^ 2] i x = w x :=
    fun x ↦ by dsimp [w]; simp [Fin.sum_univ_three]; ring
  have hw_int : Integrable w μ :=
    (((integrable_pow_of_integrable_abs_pow h3).neg.sub
      (hμ.integrable_sq.const_mul (k 2))).sub
      (hμ.integrable_id.const_mul (k 1))).sub (integrable_const (k 0))
  have hmax' : ∀ q : ℝ → ℝ, IsRandomizedTest q →
      ∫ x, q x * w x ∂μ ≤ ∫ x, pOpt x * w x ∂μ := fun q hq ↦ by
    have hq' := hmax q (mem_allDesigns_iff.mpr hq)
    simpa only [hw_eq] using hq'
  have hae := (isMaxOn_integral_mul_isRandomizedTest_iff hw_int hpR).mp hmax'
  obtain ⟨r₀, hr₀⟩ := exists_root_cubic (k 0) (k 1) (k 2)
  let B : ℝ := r₀ + k 2
  let C : ℝ := r₀ ^ 2 + k 2 * r₀ + k 1
  have hw_fact1 : ∀ x : ℝ, w x = -(x - r₀) * (x ^ 2 + B * x + C) := fun x ↦ by
    have hk0 : k 0 = -(r₀ ^ 3) - k 2 * r₀ ^ 2 - k 1 * r₀ := by linarith
    dsimp [w, B, C]; rw [hk0]; ring
  let D : ℝ := B ^ 2 / 4 - C
  by_cases hD : 0 ≤ D
  · let s := Real.sqrt D
    let u₁ := -(B / 2) - s
    let u₂ := -(B / 2) + s
    have hu₁₂ : u₁ ≤ u₂ := by dsimp [u₁, u₂]; linarith [Real.sqrt_nonneg D]
    have hw_fact : ∀ x : ℝ, w x = -((x - r₀) * (x - u₁) * (x - u₂)) := fun x ↦ by
      have hsq : s ^ 2 = D := Real.sq_sqrt hD
      have hq : x ^ 2 + B * x + C = (x - u₁) * (x - u₂) := by
        calc x ^ 2 + B * x + C = (x + B / 2) ^ 2 - D := by dsimp [D]; ring
          _ = (x + B / 2) ^ 2 - s ^ 2 := by rw [hsq]
          _ = (x - u₁) * (x - u₂) := by dsimp [u₁, u₂]; ring
      rw [hw_fact1 x, hq]; ring
    rcases le_or_gt r₀ u₁ with hr1 | hr1
    · exact threeRoot_of_factor hr1 hu₁₂ hw_fact hae
    · rcases le_or_gt r₀ u₂ with hr2 | hr2
      · exact threeRoot_of_factor hr1.le hr2 (fun x ↦ by rw [hw_fact x]; ring) hae
      · exact threeRoot_of_factor hu₁₂ hr2.le (fun x ↦ by rw [hw_fact x]; ring) hae
  · exfalso
    have hD_neg : D < 0 := lt_of_not_ge hD
    have hquad_pos : ∀ x : ℝ, 0 < x ^ 2 + B * x + C := fun x ↦ by
      have hsq : 0 ≤ (x + B / 2) ^ 2 := sq_nonneg _
      have hrew : x ^ 2 + B * x + C = (x + B / 2) ^ 2 - D := by dsimp [D]; ring
      linarith
    have hae_step : ∀ᵐ x : ℝ ∂μ, (x < r₀ → pOpt x = 1) ∧ (r₀ < x → pOpt x = 0) := by
      filter_upwards [hae] with x ⟨h1, h0⟩
      refine ⟨fun hx ↦ h1 ?_, fun hx ↦ h0 ?_⟩
      · rw [hw_fact1 x]; exact mul_pos (neg_pos.mpr (sub_neg.mpr hx)) (hquad_pos x)
      · rw [hw_fact1 x]
        exact mul_neg_of_neg_of_pos (neg_neg_iff_pos.mpr (sub_pos.mpr hx)) (hquad_pos x)
    let c : ℝ := (1 + zBar) / 2
    have hc0 : 0 < c := by dsimp [c]; linarith
    have hc1 : c < 1 := by dsimp [c]; linarith
    let f : ℝ → ℝ := fun x ↦ (r₀ - x) * (pOpt x - c)
    have hf_ae_nn : 0 ≤ᵐ[μ] f := by
      filter_upwards [hae_step] with x ⟨h1, h0⟩
      dsimp [f]
      rcases lt_trichotomy x r₀ with hx | rfl | hx
      · rw [h1 hx]; exact mul_nonneg (sub_nonneg.mpr hx.le) (sub_nonneg.mpr hc1.le)
      · simp
      · rw [h0 hx, zero_sub]
        exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hx.le) (neg_nonpos.mpr hc0.le)
    have hf_rew : f = fun x ↦ (r₀ * pOpt x - r₀ * c) - x * pOpt x + c * x := by
      ext x; dsimp [f]; ring
    have hi_p : Integrable pOpt μ := hpR.integrable μ
    have hi_xp : Integrable (fun x ↦ x * pOpt x) μ := exz_integrable hμ hpR
    have hi12 : Integrable (fun x ↦ r₀ * pOpt x - r₀ * c) μ :=
      (hi_p.const_mul r₀).sub (integrable_const (r₀ * c))
    have hi123 : Integrable (fun x ↦ (r₀ * pOpt x - r₀ * c) - x * pOpt x) μ := hi12.sub hi_xp
    have hic : Integrable (fun x : ℝ ↦ c * x) μ := hμ.integrable_id.const_mul c
    have hf_int : Integrable f μ := by rw [hf_rew]; exact hi123.add hic
    have hf_int_eq : ∫ x, f x ∂μ = -(xzBar / 2) := by
      have hp_int : ∫ x, pOpt x ∂μ = c := by
        have hez := hp_feas.ez_eq; rw [ez_def] at hez; dsimp [c]; linarith
      have hxp_int : ∫ x, x * pOpt x ∂μ = xzBar / 2 := by
        have hexz := hp_feas.exz_eq; rw [exz_eq_two_mul_integral hμ] at hexz; linarith
      have h12 : ∫ x, (r₀ * pOpt x - r₀ * c) ∂μ = 0 := by
        rw [integral_sub (hi_p.const_mul r₀) (integrable_const (r₀ * c)), integral_const_mul,
          hp_int, integral_const, probReal_univ, smul_eq_mul, one_mul, sub_self]
      have h123 : ∫ x, ((r₀ * pOpt x - r₀ * c) - x * pOpt x) ∂μ = -(xzBar / 2) := by
        rw [integral_sub hi12 hi_xp, h12, hxp_int, zero_sub]
      rw [hf_rew, integral_add hi123 hic, h123, integral_const_mul,
        show ∫ x : ℝ, x ∂μ = 0 from hμ.integral_id_eq_zero, mul_zero, add_zero]
    have hf_int_zero : ∫ x, f x ∂μ = 0 :=
      le_antisymm (by rw [hf_int_eq]; linarith) (integral_nonneg_of_ae hf_ae_nn)
    have hf_ae_zero : f =ᵐ[μ] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae hf_ae_nn hf_int).mp hf_int_zero
    have hx_eq : ∀ᵐ x : ℝ ∂μ, x = r₀ := by
      filter_upwards [hae_step, hf_ae_zero] with x ⟨h1, h0⟩ hfx
      dsimp only [Pi.zero_apply, f] at hfx
      rcases lt_trichotomy x r₀ with hx | rfl | hx
      · rw [h1 hx] at hfx; linarith [(mul_eq_zero.mp hfx).resolve_left (sub_ne_zero.mpr hx.ne')]
      · rfl
      · rw [h0 hx] at hfx; linarith [(mul_eq_zero.mp hfx).resolve_left (sub_ne_zero.mpr hx.ne)]
    have hr0_eq0 : r₀ = 0 := by
      have hint_eq := integral_congr_ae hx_eq
      rw [show ∫ x : ℝ, x ∂μ = 0 from hμ.integral_id_eq_zero, integral_const, probReal_univ,
        smul_eq_mul, one_mul] at hint_eq
      exact hint_eq.symm
    have hsq0 : ∫ x : ℝ, x ^ 2 ∂μ = 0 :=
      integral_eq_zero_of_ae (hx_eq.mono fun x hx ↦ by simp [hx, hr0_eq0])
    exact hμ.integral_sq_pos.ne' hsq0

/-- Existence of a maximizer `aStarOpt ∈ attainableX2Z μ allDesigns zBar xzBar` of the reduced
objective `a ↦ Ψ (infoMatrixFromMoments μ zBar xzBar a)` when `Ψ` is continuous (`rev2.tex:993`,
`rev2.tex:1335-1338`). -/
theorem exists_isMaxOn_attainableX2Z_allDesigns {μ : Measure ℝ} (hμ : IsCenteredFiniteVar μ)
    {Ψ : Matrix (Fin 4) (Fin 4) ℝ → ℝ} (hΨ : Continuous Ψ)
    {zBar xzBar : ℝ} (hq : (zBar, xzBar) ∈ feasibleInputSpace μ) :
    ∃ aStarOpt ∈ attainableX2Z μ allDesigns zBar xzBar,
      ∀ a ∈ attainableX2Z μ allDesigns zBar xzBar,
        Ψ (infoMatrixFromMoments μ zBar xzBar a) ≤
          Ψ (infoMatrixFromMoments μ zBar xzBar aStarOpt) := by
  rw [attainableX2Z_allDesigns_eq_Icc hμ hq]
  have hne : (Icc (IAllMin μ zBar xzBar) (IAllMax μ zBar xzBar)).Nonempty :=
    ⟨IAllMin μ zBar xzBar, left_mem_Icc.mpr (IAllMin_le_IAllMax hμ hq)⟩
  have hmat : Continuous (fun a : ℝ ↦ infoMatrixFromMoments μ zBar xzBar a) := by
    refine continuous_matrix fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;> simp only [infoMatrixFromMoments_apply] <;>
      split_ifs <;> fun_prop
  exact isCompact_Icc.exists_isMaxOn hne (hΨ.comp hmat).continuousOn

/-- **Theorem 1 (from a fixed `aStarOpt`, `\label{thm:alt_pmax_pmin}`, `\label{eq:p_opt}`,
`rev2.tex:1308-1372`)**: given `Integrable (fun x ↦ |x| ^ 3) μ`, `(zBar, xzBar) ∈ feasibleInputSpace
μ`, and any maximizer `aStarOpt` of `Ψ (infoMatrixFromMoments μ zBar xzBar ·)` on
`attainableX2Z μ allDesigns zBar xzBar`, there exists an optimal design `pOpt ∈ allDesigns` in
`IsThreeRootAltForm μ pOpt` with finite cutoffs unless `pOpt` is `pMinAll` or `pMaxAll`. -/
theorem thm_alt_pmax_pmin_of_aStarOpt {μ : Measure ℝ} (hμ : IsCenteredFiniteVar μ)
    (h3 : Integrable (fun x : ℝ ↦ |x| ^ 3) μ)
    {Ψ : Matrix (Fin 4) (Fin 4) ℝ → ℝ} {zBar xzBar aStarOpt : ℝ}
    (hq : (zBar, xzBar) ∈ feasibleInputSpace μ)
    (haStar_mem : aStarOpt ∈ attainableX2Z μ allDesigns zBar xzBar)
    (haStar_max : ∀ a ∈ attainableX2Z μ allDesigns zBar xzBar,
      Ψ (infoMatrixFromMoments μ zBar xzBar a) ≤ Ψ (infoMatrixFromMoments μ zBar xzBar aStarOpt)) :
    ∃ pOpt ∈ allDesigns, IsOptimalDesign μ allDesigns Ψ zBar xzBar pOpt ∧
      IsThreeRootAltForm μ pOpt ∧
      ((∃ a₁ a₂ a₃ : ℝ, a₁ ≤ a₂ ∧ a₂ ≤ a₃ ∧
        ∀ᵐ x : ℝ ∂μ, ((x < a₁ ∨ (a₂ < x ∧ x < a₃)) → pOpt x = 1) ∧
          (((a₁ < x ∧ x < a₂) ∨ a₃ < x) → pOpt x = 0)) ∨
        pOpt = pMinAll μ zBar xzBar ∨ pOpt = pMaxAll μ zBar xzBar) := by
  have _ := hμ.isProbabilityMeasure
  have ha_icc : aStarOpt ∈ Icc (IAllMin μ zBar xzBar) (IAllMax μ zBar xzBar) := by
    rwa [← attainableX2Z_allDesigns_eq_Icc hμ hq]
  rcases eq_or_lt_of_le ha_icc.1 with h_lo | h_lo
  · have hp_feas := pMinAll_isFeasibleFor hμ hq
    refine ⟨pMinAll μ zBar xzBar, hp_feas.mem, isOptimalDesign_iff.mpr ⟨hp_feas, fun q hqf ↦ ?_⟩,
      isThreeRootAltForm_of_isIntervalForm (pMinAll_isIntervalForm hμ hq), Or.inr (Or.inl rfl)⟩
    rw [infoMatrix_eq_infoMatrixFromMoments μ q,
      infoMatrix_eq_infoMatrixFromMoments μ (pMinAll μ zBar xzBar),
      hqf.ez_eq, hqf.exz_eq, hp_feas.ez_eq, hp_feas.exz_eq, ← IAllMin_def, h_lo]
    exact haStar_max (ex2z μ q) (mem_attainableX2Z_iff.mpr ⟨q, hqf, rfl⟩)
  · rcases eq_or_lt_of_le ha_icc.2 with h_hi | h_hi
    · have hp_feas := pMaxAll_isFeasibleFor hμ hq
      refine ⟨pMaxAll μ zBar xzBar, hp_feas.mem, isOptimalDesign_iff.mpr ⟨hp_feas, fun q hqf ↦ ?_⟩,
        isThreeRootAltForm_of_isTwoRootComplForm (pMaxAll_isTwoRootComplForm hμ hq),
        Or.inr (Or.inr rfl)⟩
      rw [infoMatrix_eq_infoMatrixFromMoments μ q,
        infoMatrix_eq_infoMatrixFromMoments μ (pMaxAll μ zBar xzBar),
        hqf.ez_eq, hqf.exz_eq, hp_feas.ez_eq, hp_feas.exz_eq, ← IAllMax_def, ← h_hi]
      exact haStar_max (ex2z μ q) (mem_attainableX2Z_iff.mpr ⟨q, hqf, rfl⟩)
    · rcases mem_feasibleInputSpace_unpack hq with ⟨hz1, hz2, hxz0, hxz_max⟩
      have hxz_lt : xzBar < exzMax μ zBar := by
        refine lt_of_le_of_ne hxz_max fun h_eq ↦ ?_
        have hp_min_f := pMinAll_isFeasibleFor hμ hq
        have hp_max_f := pMaxAll_isFeasibleFor hμ hq
        have h1 := (exz_le_exzMax hμ ⟨hz1.le, hz2.le⟩ hp_min_f.mem hp_min_f.ez_eq).2.mp
          (hp_min_f.exz_eq.trans h_eq)
        have h2 := (exz_le_exzMax hμ ⟨hz1.le, hz2.le⟩ hp_max_f.mem hp_max_f.ez_eq).2.mp
          (hp_max_f.exz_eq.trans h_eq)
        have heq_I : IAllMin μ zBar xzBar = IAllMax μ zBar xzBar := by
          rw [IAllMin_def, IAllMax_def, ex2z_ae_eq (h1.trans h2.symm)]
        linarith
      obtain ⟨hmin_neg, _⟩ := exzMin_lt_zero_lt_exzMax hμ ⟨hz1, hz2⟩
      have hxz : xzBar ∈ Ioo (exzMin μ zBar) (exzMax μ zBar) := ⟨hmin_neg.trans_le hxz0, hxz_lt⟩
      have ha_ioo : aStarOpt ∈
          Ioo (ex2z μ (pMinAll μ zBar xzBar)) (ex2z μ (pMaxAll μ zBar xzBar)) := by
        rw [← IAllMin_def, ← IAllMax_def]; exact ⟨h_lo, h_hi⟩
      let h : Fin 3 → ℝ → ℝ := ![fun _ : ℝ ↦ (1 : ℝ), fun x : ℝ ↦ x, fun x : ℝ ↦ x ^ 2]
      have hint : phi2Homeo μ (zBar, xzBar, aStarOpt) ∈ interior (momentImage μ allDesigns h) :=
        phi2_mem_interior_momentImage_all hμ ⟨hz1, hz2⟩ hxz
          (pMinAll_isFeasibleFor hμ hq) (pMaxAll_isFeasibleFor hμ hq) ha_ioo
      have hh : ∀ i : Fin 3, Integrable (h i) μ := fun i ↦ by
        fin_cases i
        · exact integrable_const 1
        · exact hμ.integrable_id
        · exact hμ.integrable_sq
      let g : ℝ → ℝ := fun x ↦ -(x ^ 3)
      have hg : Integrable g μ := (integrable_pow_of_integrable_abs_pow h3).neg
      obtain ⟨pOpt, hpOpt_mem, k, hmom, hk⟩ := lemma_np_allDesigns hh hg hint
      have hmom' : momentVec μ ![fun _ : ℝ ↦ (1 : ℝ), fun x : ℝ ↦ x, fun x : ℝ ↦ x ^ 2] pOpt =
          phi2Homeo μ (zBar, xzBar, aStarOpt) := hmom
      rw [← phi2Homeo_moments μ pOpt] at hmom'
      have hinj := (phi2Homeo μ).injective hmom'
      have hpOpt_ez : ez μ pOpt = zBar := congrArg Prod.fst hinj
      have hpOpt_exz : exz μ pOpt = xzBar := congrArg (fun t ↦ t.2.1) hinj
      have hpOpt_ex2z : ex2z μ pOpt = aStarOpt := congrArg (fun t ↦ t.2.2) hinj
      have hpOpt_feas : IsFeasibleFor μ allDesigns zBar xzBar pOpt :=
        isFeasibleFor_iff.mpr ⟨hpOpt_mem, hpOpt_ez, hpOpt_exz⟩
      obtain ⟨a₁, a₂, a₃, h12, h23, hae⟩ :=
        threeRootAltForm_of_cubic_max hμ h3 hq hpOpt_feas k hk
      refine ⟨pOpt, hpOpt_mem, isOptimalDesign_iff.mpr ⟨hpOpt_feas, fun q hqf ↦ ?_⟩,
        isThreeRootAltForm_of_finite h12 h23 hae, Or.inl ⟨a₁, a₂, a₃, h12, h23, hae⟩⟩
      rw [infoMatrix_eq_infoMatrixFromMoments μ q, infoMatrix_eq_infoMatrixFromMoments μ pOpt,
        hqf.ez_eq, hqf.exz_eq, hpOpt_ez, hpOpt_exz, hpOpt_ex2z]
      exact haStar_max (ex2z μ q) (mem_attainableX2Z_iff.mpr ⟨q, hqf, rfl⟩)

/-- **Theorem 1 (`\label{thm:alt_pmax_pmin}`, `\label{eq:p_opt}`, `rev2.tex:1308-1372`)**:
assuming `IsCenteredFiniteVar μ`, `Integrable (fun x ↦ |x| ^ 3) μ`, and `Continuous Ψ`, for
every `(zBar, xzBar) ∈ feasibleInputSpace μ` there exists an optimal design `pOpt ∈ allDesigns`
satisfying `IsThreeRootAltForm μ pOpt` with finite cutoffs unless `pOpt` is `pMinAll` or
`pMaxAll`. -/
theorem thm_alt_pmax_pmin {μ : Measure ℝ} (hμ : IsCenteredFiniteVar μ)
    (h3 : Integrable (fun x : ℝ ↦ |x| ^ 3) μ)
    {Ψ : Matrix (Fin 4) (Fin 4) ℝ → ℝ} (hΨ : Continuous Ψ)
    {zBar xzBar : ℝ} (hq : (zBar, xzBar) ∈ feasibleInputSpace μ) :
    ∃ pOpt ∈ allDesigns, IsOptimalDesign μ allDesigns Ψ zBar xzBar pOpt ∧
      IsThreeRootAltForm μ pOpt ∧
      ((∃ a₁ a₂ a₃ : ℝ, a₁ ≤ a₂ ∧ a₂ ≤ a₃ ∧
        ∀ᵐ x : ℝ ∂μ, ((x < a₁ ∨ (a₂ < x ∧ x < a₃)) → pOpt x = 1) ∧
          (((a₁ < x ∧ x < a₂) ∨ a₃ < x) → pOpt x = 0)) ∨
        pOpt = pMinAll μ zBar xzBar ∨ pOpt = pMaxAll μ zBar xzBar) := by
  obtain ⟨aStarOpt, haStar_mem, haStar_max⟩ := exists_isMaxOn_attainableX2Z_allDesigns hμ hΨ hq
  exact thm_alt_pmax_pmin_of_aStarOpt hμ h3 hq haStar_mem haStar_max

end Theorem1

end Papers.arxiv_2202_12511
