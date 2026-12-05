module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessandro Calamai, Gennaro Infante, "On
   fourth order retarded equations with functional boundary conditions: a unified approach",
   arXiv:2209.04619, https://arxiv.org/abs/2209.04619, DOI:
   https://doi.org/10.3934/dcdss.2023006. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_04619.Setting

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Three-Lag Carathéodory DDE Reduction and Example 4.1 Data

Formalizes Section 4 of A. Calamai and G. Infante,
*On fourth order retarded equations with functional boundary conditions: a unified approach*
(`arXiv:2209.04619`), covering the three-lag Carathéodory reduction on
$C^2([-r, 0], \mathbb{R})$ ($r = \max\{r_0, r_1, r_2\}$) and Example 4.1.

## Main declarations

* `threeLagMaxDelay`, `IsThreeLagCaratheodoryMap`,
  `isThreeLagCaratheodoryMap_of_continuous`, `threeLagNonlinearity`,
  `threeLagNonlinearity_apply_of_nonneg`,
  `threeLagNonlinearity_retardedSegment_apply_of_nonneg`,
  `IsThreeLagCaratheodoryMap.isCaratheodoryNonlinearity`,
  `continuous_uncurry_threeLagNonlinearity_of_continuous`: maximal delay $r$, three-lag
  Carathéodory maps, clamping reduction to $C^2([-r, 0], \mathbb{R})$, and Carathéodory /
  continuity transfer.
* `exampleInitialDatum`, `norm_exampleInitialDatum_eq_one`,
  `isAdmissibleInitialDatum_exampleInitialDatum`: Example 4.1 initial datum
  $\psi(t) = 1 - \cos t$ on $[-1/2, 0]$, derivatives, norm $1$, and admissibility.
* `exampleNonlinearity`, `isCaratheodoryNonlinearity_exampleNonlinearity`,
  `exampleNonlinearity_ge_mul_exp_neg`, `exampleNonlinearity_ge_of_nonneg`,
  `exampleNonlinearity_retardedSegment_apply`: Example 4.1 nonlinearity, regularity,
  global/nonnegative lower bounds, and retarded evaluation.
* `exampleBoundaryFunctional`, `exampleBoundaryFunctional_eq_add_split`,
  `continuous_exampleBoundaryFunctional`, `isBounded_image_exampleBoundaryFunctional`,
  `exampleRepairedBoundaryFunctional`, `continuous_exampleRepairedBoundaryFunctional`,
  `isBounded_image_exampleRepairedBoundaryFunctional`,
  `one_div_one_add_sq_le_exampleRepairedBoundaryFunctional`,
  `exampleRepairedBoundaryFunctional_pos`: Example 4.1 boundary functional,
  integral split at $0$, continuity, boundedness, and repaired $|t|^3$ variant.

## Source correspondence

Corresponds to `main.tex`, Section 4 (lines 554–623):
* **Three-lag reduction** (lines 556–580, ): `threeLagMaxDelay`,
  `threeLagMaxDelay_def`, `threeLagMaxDelay_pos`, `le_threeLagMaxDelay_zero`,
  `le_threeLagMaxDelay_one`, `le_threeLagMaxDelay_two`, `IsThreeLagCaratheodoryMap`,
  `isThreeLagCaratheodoryMap_def`, `isThreeLagCaratheodoryMap_iff`,
  `IsThreeLagCaratheodoryMap.nonneg`, `IsThreeLagCaratheodoryMap.measurable`,
  `IsThreeLagCaratheodoryMap.ae_continuousOn`,
  `IsThreeLagCaratheodoryMap.exists_memLp_top_bound`,
  `isThreeLagCaratheodoryMap_of_continuous`, `threeLagNonlinearity`,
  `threeLagNonlinearity_def`, `threeLagNonlinearity_apply_of_nonneg`,
  `threeLagNonlinearity_apply_of_forall_nonneg`,
  `threeLagNonlinearity_retardedSegment_apply_of_nonneg`,
  `IsThreeLagCaratheodoryMap.isCaratheodoryNonlinearity`,
  `continuous_uncurry_threeLagNonlinearity_of_continuous`.
* **Example 4.1** (lines 584–615, , , ,
  , ): `exampleInitialDatum`, `exampleInitialDatum_apply`,
  `exampleInitialDatum_derivMap_one_apply`, `exampleInitialDatum_derivMap_two_apply`,
  `exampleInitialDatum_zero`, `exampleInitialDatum_derivMap_one_zero`,
  `exampleInitialDatum_derivMap_two_zero`, `norm_exampleInitialDatum_eq_one`,
  `isAdmissibleInitialDatum_exampleInitialDatum`, `exampleNonlinearity`,
  `exampleNonlinearity_def`, `exampleNonlinearity_nonneg`,
  `continuous_uncurry_exampleNonlinearity`,
  `isCaratheodoryNonlinearity_exampleNonlinearity`, `exampleNonlinearity_ge_mul_exp_neg`,
  `exampleNonlinearity_ge_of_nonneg`, `exampleNonlinearity_retardedSegment_apply`,
  `exampleBoundaryFunctional`, `exampleBoundaryFunctional_def`,
  `exampleBoundaryFunctional_eq_add_split`, `continuous_exampleBoundaryFunctional`,
  `isBounded_image_exampleBoundaryFunctional`, `exampleRepairedBoundaryFunctional`,
  `exampleRepairedBoundaryFunctional_def`, `continuous_exampleRepairedBoundaryFunctional`,
  `isBounded_image_exampleRepairedBoundaryFunctional`,
  `one_div_one_add_sq_le_exampleRepairedBoundaryFunctional`,
  `exampleRepairedBoundaryFunctional_pos`.

## Formalization Notes

*  (line 587) omits `= 0` and uses two second-derivative delays ($1/3, 1/4$).
* Line 613 claims $\underline{\delta}_\rho(t) = t$ on $\|\phi\| \le \rho + \|\widehat\psi\|$;
  globally on $\|\phi\| \le R$ one has $t e^{-R} \le F(t, \phi)$
  (`exampleNonlinearity_ge_mul_exp_neg`), while $t \le F(t, \phi)$ holds for $\phi(0) \ge 0$
  (`exampleNonlinearity_ge_of_nonneg`).
*  (line 602) uses $t^3 (u''(t))^2$ on $[-1/2, 1]$, which is negative on
  $[-1/2, 0)$ and can violate $B[u] \ge 1 / (1 + \rho^2)$ and nonnegativity;
  `exampleRepairedBoundaryFunctional` replaces $t^3$ with $|t|^3$.
-/

public section

open Filter MeasureTheory Metric Set Topology

namespace Papers.arxiv_2209_04619

/-! ### Common continuous-evaluation helpers -/

private lemma continuous_eval_derivMap {k : ℕ} {a b : ℝ} (j : Fin (k + 1)) (x : Set.Icc a b) :
    Continuous (fun u : ContDiffIcc k a b ℝ ↦ u.derivMap j x) :=
  (continuous_eval_const x).comp (ContDiffIcc.derivMapCLM j).continuous

private lemma continuous_eval_apply {k : ℕ} {a b : ℝ} (x : Set.Icc a b) :
    Continuous (fun u : ContDiffIcc k a b ℝ ↦ u x) := by
  simpa only [ContDiffIcc.derivMap_zero_apply] using continuous_eval_derivMap (k := k) 0 x

private lemma abs_apply_le_norm {k : ℕ} {a b : ℝ} (u : ContDiffIcc k a b ℝ) (x : Set.Icc a b) :
    |u x| ≤ ‖u‖ := by
  simpa only [Real.norm_eq_abs] using ContDiffIcc.norm_apply_le u x

private lemma abs_derivMap_apply_le_norm {k : ℕ} {a b : ℝ} (u : ContDiffIcc k a b ℝ)
    (j : Fin (k + 1)) (x : Set.Icc a b) :
    |u.derivMap j x| ≤ ‖u‖ := by
  simpa only [Real.norm_eq_abs] using ContDiffIcc.norm_derivMap_apply_le u j x

private lemma apply_sq_le_sq_of_norm_le {k : ℕ} {a b R : ℝ} {u : ContDiffIcc k a b ℝ}
    (hu : ‖u‖ ≤ R) (x : Set.Icc a b) : (u x) ^ 2 ≤ R ^ 2 := by
  have hle : |u x| ≤ R := (abs_apply_le_norm u x).trans hu
  nlinarith [abs_nonneg (u x), neg_abs_le (u x), le_abs_self (u x)]

private lemma derivMap_apply_sq_le_sq_of_norm_le {k : ℕ} {a b R : ℝ} {u : ContDiffIcc k a b ℝ}
    (hu : ‖u‖ ≤ R) (j : Fin (k + 1)) (x : Set.Icc a b) : (u.derivMap j x) ^ 2 ≤ R ^ 2 := by
  have hle : |u.derivMap j x| ≤ R := (abs_derivMap_apply_le_norm u j x).trans hu
  nlinarith [abs_nonneg (u.derivMap j x), neg_abs_le (u.derivMap j x),
    le_abs_self (u.derivMap j x)]

/-! ### Three-lag Carathéodory DDE reduction -/

section ThreeLagReduction

/-- Maximal time-lag $r = \max\{r_0, r_1, r_2\}$ for a fourth-order delay equation with three
delays $r_0, r_1, r_2$. -/
def threeLagMaxDelay (r₀ r₁ r₂ : ℝ) : ℝ :=
  max (max r₀ r₁) r₂

/-- Definitional unfolding of `threeLagMaxDelay`. -/
theorem threeLagMaxDelay_def (r₀ r₁ r₂ : ℝ) :
    threeLagMaxDelay r₀ r₁ r₂ = max (max r₀ r₁) r₂ := by rfl

/-- Positivity of `threeLagMaxDelay` whenever the first delay $r_0$ is positive. -/
theorem threeLagMaxDelay_pos {r₀ r₁ r₂ : ℝ} (hr₀ : 0 < r₀) :
    0 < threeLagMaxDelay r₀ r₁ r₂ := lt_max_of_lt_left (lt_max_of_lt_left hr₀)

/-- Lower bound $r_0 \le \max\{r_0, r_1, r_2\}$. -/
theorem le_threeLagMaxDelay_zero (r₀ r₁ r₂ : ℝ) :
    r₀ ≤ threeLagMaxDelay r₀ r₁ r₂ := le_trans (le_max_left r₀ r₁) (le_max_left _ r₂)

/-- Lower bound $r_1 \le \max\{r_0, r_1, r_2\}$. -/
theorem le_threeLagMaxDelay_one (r₀ r₁ r₂ : ℝ) :
    r₁ ≤ threeLagMaxDelay r₀ r₁ r₂ := le_trans (le_max_right r₀ r₁) (le_max_left _ r₂)

/-- Lower bound $r_2 \le \max\{r_0, r_1, r_2\}$. -/
theorem le_threeLagMaxDelay_two (r₀ r₁ r₂ : ℝ) :
    r₂ ≤ threeLagMaxDelay r₀ r₁ r₂ := le_max_right _ r₂

/-- Nonnegative $L^\infty$-Carathéodory conditions for a three-lag map
$f : [0, 1] \times \mathbb{R}_+ \times \mathbb{R}^2 \times \mathbb{R}_+ \times \mathbb{R}^2
\to [0, \infty)$: nonnegativity for $u, \xi \ge 0$, measurability in $t \in [0, 1]$, a.e.
continuity on $\{u \ge 0, \xi \ge 0\}$, and $L^\infty([0, 1])$ bounds on bounded boxes
$0 \le u, \xi \le R$, $|v|, |w|, |\eta|, |\zeta| \le R$. -/
def IsThreeLagCaratheodoryMap (f : Set.Icc (0 : ℝ) 1 → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) : Prop :=
  (∀ (t : Set.Icc (0 : ℝ) 1) (u v w ξ η ζ : ℝ), 0 ≤ u → 0 ≤ ξ → 0 ≤ f t u v w ξ η ζ) ∧
    (∀ u v w ξ η ζ : ℝ, 0 ≤ u → 0 ≤ ξ →
      Measurable (fun t : Set.Icc (0 : ℝ) 1 ↦ f t u v w ξ η ζ)) ∧
    (∀ᵐ t : Set.Icc (0 : ℝ) 1,
      ContinuousOn
        (fun p : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ ↦
          f t p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2)
        {p | 0 ≤ p.1 ∧ 0 ≤ p.2.2.2.1}) ∧
    (∀ R : ℝ, 0 < R → ∃ φ : Set.Icc (0 : ℝ) 1 → ℝ,
      MeasureTheory.MemLp φ ⊤
        (MeasureTheory.volume : MeasureTheory.Measure (Set.Icc (0 : ℝ) 1)) ∧
        ∀ᵐ t : Set.Icc (0 : ℝ) 1, ∀ u v w ξ η ζ : ℝ, 0 ≤ u → u ≤ R → 0 ≤ ξ → ξ ≤ R →
          |v| ≤ R → |w| ≤ R → |η| ≤ R → |ζ| ≤ R → f t u v w ξ η ζ ≤ φ t)

/-- Definitional unfolding of `IsThreeLagCaratheodoryMap`. -/
theorem isThreeLagCaratheodoryMap_def
    (f : Set.Icc (0 : ℝ) 1 → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) :
    IsThreeLagCaratheodoryMap f =
      ((∀ (t : Set.Icc (0 : ℝ) 1) (u v w ξ η ζ : ℝ), 0 ≤ u → 0 ≤ ξ → 0 ≤ f t u v w ξ η ζ) ∧
        (∀ u v w ξ η ζ : ℝ, 0 ≤ u → 0 ≤ ξ →
          Measurable (fun t : Set.Icc (0 : ℝ) 1 ↦ f t u v w ξ η ζ)) ∧
        (∀ᵐ t : Set.Icc (0 : ℝ) 1, ContinuousOn (fun p : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ ↦
          f t p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2)
          {p | 0 ≤ p.1 ∧ 0 ≤ p.2.2.2.1}) ∧
        (∀ R : ℝ, 0 < R → ∃ φ : Set.Icc (0 : ℝ) 1 → ℝ, MeasureTheory.MemLp φ ⊤
          (MeasureTheory.volume : MeasureTheory.Measure (Set.Icc (0 : ℝ) 1)) ∧
          ∀ᵐ t : Set.Icc (0 : ℝ) 1, ∀ u v w ξ η ζ : ℝ, 0 ≤ u → u ≤ R → 0 ≤ ξ → ξ ≤ R →
            |v| ≤ R → |w| ≤ R → |η| ≤ R → |ζ| ≤ R → f t u v w ξ η ζ ≤ φ t)) := by rfl

@[simp, grind =]
theorem isThreeLagCaratheodoryMap_iff
    {f : Set.Icc (0 : ℝ) 1 → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ} :
    IsThreeLagCaratheodoryMap f ↔
      (∀ (t : Set.Icc (0 : ℝ) 1) (u v w ξ η ζ : ℝ), 0 ≤ u → 0 ≤ ξ → 0 ≤ f t u v w ξ η ζ) ∧
        (∀ u v w ξ η ζ : ℝ, 0 ≤ u → 0 ≤ ξ →
          Measurable (fun t : Set.Icc (0 : ℝ) 1 ↦ f t u v w ξ η ζ)) ∧
        (∀ᵐ t : Set.Icc (0 : ℝ) 1, ContinuousOn (fun p : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ ↦
          f t p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2)
          {p | 0 ≤ p.1 ∧ 0 ≤ p.2.2.2.1}) ∧
        (∀ R : ℝ, 0 < R → ∃ φ : Set.Icc (0 : ℝ) 1 → ℝ, MeasureTheory.MemLp φ ⊤
          (MeasureTheory.volume : MeasureTheory.Measure (Set.Icc (0 : ℝ) 1)) ∧
          ∀ᵐ t : Set.Icc (0 : ℝ) 1, ∀ u v w ξ η ζ : ℝ, 0 ≤ u → u ≤ R → 0 ≤ ξ → ξ ≤ R →
            |v| ≤ R → |w| ≤ R → |η| ≤ R → |ζ| ≤ R → f t u v w ξ η ζ ≤ φ t) := by rfl

/-- Pointwise nonnegativity $f(t, u, v, w, \xi, \eta, \zeta) \ge 0$ for $u, \xi \ge 0$. -/
theorem IsThreeLagCaratheodoryMap.nonneg
    {f : Set.Icc (0 : ℝ) 1 → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ}
    (hf : IsThreeLagCaratheodoryMap f) (t : Set.Icc (0 : ℝ) 1)
    {u : ℝ} (v w : ℝ) {ξ : ℝ} (η ζ : ℝ) (hu : 0 ≤ u) (hξ : 0 ≤ ξ) :
    0 ≤ f t u v w ξ η ζ :=
  hf.1 t u v w ξ η ζ hu hξ

/-- Measurability of $t \mapsto f(t, u, v, w, \xi, \eta, \zeta)$ on $[0, 1]$ for fixed
$u, \xi \ge 0$. -/
theorem IsThreeLagCaratheodoryMap.measurable
    {f : Set.Icc (0 : ℝ) 1 → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ}
    (hf : IsThreeLagCaratheodoryMap f) {u : ℝ} (v w : ℝ) {ξ : ℝ} (η ζ : ℝ)
    (hu : 0 ≤ u) (hξ : 0 ≤ ξ) :
    Measurable (fun t : Set.Icc (0 : ℝ) 1 ↦ f t u v w ξ η ζ) :=
  hf.2.1 u v w ξ η ζ hu hξ

/-- Almost-everywhere continuity in the state variables on $\{u \ge 0, \xi \ge 0\}$. -/
theorem IsThreeLagCaratheodoryMap.ae_continuousOn
    {f : Set.Icc (0 : ℝ) 1 → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ}
    (hf : IsThreeLagCaratheodoryMap f) :
    ∀ᵐ t : Set.Icc (0 : ℝ) 1,
      ContinuousOn
        (fun p : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ ↦
          f t p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2)
        {p | 0 ≤ p.1 ∧ 0 ≤ p.2.2.2.1} :=
  hf.2.2.1

/-- Existence of an $L^\infty([0, 1])$ majorant $\varphi_R$ on the bounded box
$0 \le u, \xi \le R$, $|v|, |w|, |\eta|, |\zeta| \le R$ for $R > 0$. -/
theorem IsThreeLagCaratheodoryMap.exists_memLp_top_bound
    {f : Set.Icc (0 : ℝ) 1 → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ}
    (hf : IsThreeLagCaratheodoryMap f) {R : ℝ} (hR : 0 < R) :
    ∃ φ : Set.Icc (0 : ℝ) 1 → ℝ,
      MeasureTheory.MemLp φ ⊤
        (MeasureTheory.volume : MeasureTheory.Measure (Set.Icc (0 : ℝ) 1)) ∧
        ∀ᵐ t : Set.Icc (0 : ℝ) 1, ∀ u v w ξ η ζ : ℝ, 0 ≤ u → u ≤ R → 0 ≤ ξ → ξ ≤ R →
          |v| ≤ R → |w| ≤ R → |η| ≤ R → |ζ| ≤ R → f t u v w ξ η ζ ≤ φ t :=
  hf.2.2.2 R hR

/-- Any jointly continuous nonnegative map
$f : [0, 1] \times \mathbb{R}_+ \times \mathbb{R}^2 \times \mathbb{R}_+ \times \mathbb{R}^2
\to [0, \infty)$ satisfies `IsThreeLagCaratheodoryMap`, since compact boxes in
$[0, 1] \times \mathbb{R}^6$ carry continuous maps to bounded sets. -/
theorem isThreeLagCaratheodoryMap_of_continuous
    {f : Set.Icc (0 : ℝ) 1 → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ}
    (hnonneg : ∀ (t : Set.Icc (0 : ℝ) 1) (u v w ξ η ζ : ℝ),
      0 ≤ u → 0 ≤ ξ → 0 ≤ f t u v w ξ η ζ)
    (hcont : ContinuousOn
      (fun q : Set.Icc (0 : ℝ) 1 × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ ↦
        f q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2.1 q.2.2.2.2.2.1 q.2.2.2.2.2.2)
      {q | 0 ≤ q.2.1 ∧ 0 ≤ q.2.2.2.2.1}) :
    IsThreeLagCaratheodoryMap f := by
  refine ⟨hnonneg, fun u v w ξ η ζ hu hξ ↦ ?_, Eventually.of_forall fun t ↦ ?_, fun R _ ↦ ?_⟩
  · let slice : Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1 × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ :=
      fun t ↦ (t, u, v, w, ξ, η, ζ)
    have hslice : Continuous slice := continuous_id.prodMk continuous_const
    exact (hcont.comp_continuous hslice fun _ ↦ ⟨hu, hξ⟩).measurable
  · exact hcont.comp (continuous_const.prodMk continuous_id).continuousOn fun _ hp ↦ hp
  · let box : Set (Set.Icc (0 : ℝ) 1 × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ) :=
      Set.univ ×ˢ (Set.Icc 0 R ×ˢ Set.Icc (-R) R ×ˢ Set.Icc (-R) R ×ˢ
        Set.Icc 0 R ×ˢ Set.Icc (-R) R ×ˢ Set.Icc (-R) R)
    have hbox_cpt : IsCompact box :=
      isCompact_univ.prod (isCompact_Icc.prod (isCompact_Icc.prod
        (isCompact_Icc.prod (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)))))
    have hbox_sub : box ⊆ {q | 0 ≤ q.2.1 ∧ 0 ≤ q.2.2.2.2.1} := by
      rintro q ⟨_, hq1, _, _, hq4, _, _⟩
      exact ⟨hq1.1, hq4.1⟩
    obtain ⟨M, hM⟩ := (hbox_cpt.image_of_continuousOn (hcont.mono hbox_sub)).bddAbove
    refine ⟨fun _ ↦ M, MeasureTheory.memLp_const M,
      Eventually.of_forall fun t u v w ξ η ζ hu huR hξ hξR hv hw hη hζ ↦ ?_⟩
    exact hM ⟨(t, u, v, w, ξ, η, ζ), ⟨Set.mem_univ t, ⟨hu, huR⟩, abs_le.mp hv, abs_le.mp hw,
      ⟨hξ, hξR⟩, abs_le.mp hη, abs_le.mp hζ⟩, rfl⟩

/-- Reduction of a three-lag map $f(t, u, v, w, \xi, \eta, \zeta)$ to a functional operator
$F(t, \phi) = f(t, \max(\phi(0), 0), \phi'(0), \phi''(0), \max(\phi(-r_0), 0),
\phi'(-r_1), \phi''(-r_2))$ on $C^2([-r, 0], \mathbb{R})$ with $r = \max\{r_0, r_1, r_2\}$. -/
noncomputable def threeLagNonlinearity {r₀ r₁ r₂ : ℝ} (hr₀ : 0 < r₀) (hr₁ : 0 < r₁)
    (hr₂ : 0 < r₂) (f : Set.Icc (0 : ℝ) 1 → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ)
    (t : Set.Icc (0 : ℝ) 1) (ϕ : ContDiffIcc 2 (-threeLagMaxDelay r₀ r₁ r₂) 0 ℝ) : ℝ :=
  f t
    (max (ϕ ⟨0, ⟨by linarith [hr₀, le_threeLagMaxDelay_zero r₀ r₁ r₂], le_rfl⟩⟩) 0)
    (ϕ.derivMap 1 ⟨0, ⟨by linarith [hr₀, le_threeLagMaxDelay_zero r₀ r₁ r₂], le_rfl⟩⟩)
    (ϕ.derivMap 2 ⟨0, ⟨by linarith [hr₀, le_threeLagMaxDelay_zero r₀ r₁ r₂], le_rfl⟩⟩)
    (max (ϕ ⟨-r₀, ⟨neg_le_neg (le_threeLagMaxDelay_zero r₀ r₁ r₂), by linarith [hr₀]⟩⟩) 0)
    (ϕ.derivMap 1 ⟨-r₁, ⟨neg_le_neg (le_threeLagMaxDelay_one r₀ r₁ r₂), by linarith [hr₁]⟩⟩)
    (ϕ.derivMap 2 ⟨-r₂, ⟨neg_le_neg (le_threeLagMaxDelay_two r₀ r₁ r₂), by linarith [hr₂]⟩⟩)

/-- Definitional unfolding of `threeLagNonlinearity`. -/
theorem threeLagNonlinearity_def {r₀ r₁ r₂ : ℝ} (hr₀ : 0 < r₀) (hr₁ : 0 < r₁)
    (hr₂ : 0 < r₂) (f : Set.Icc (0 : ℝ) 1 → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ)
    (t : Set.Icc (0 : ℝ) 1) (ϕ : ContDiffIcc 2 (-threeLagMaxDelay r₀ r₁ r₂) 0 ℝ) :
    threeLagNonlinearity hr₀ hr₁ hr₂ f t ϕ =
      f t
        (max (ϕ ⟨0, ⟨by linarith [hr₀, le_threeLagMaxDelay_zero r₀ r₁ r₂], le_rfl⟩⟩) 0)
        (ϕ.derivMap 1 ⟨0, ⟨by linarith [hr₀, le_threeLagMaxDelay_zero r₀ r₁ r₂], le_rfl⟩⟩)
        (ϕ.derivMap 2 ⟨0, ⟨by linarith [hr₀, le_threeLagMaxDelay_zero r₀ r₁ r₂], le_rfl⟩⟩)
        (max (ϕ ⟨-r₀, ⟨neg_le_neg (le_threeLagMaxDelay_zero r₀ r₁ r₂), by linarith [hr₀]⟩⟩) 0)
        (ϕ.derivMap 1 ⟨-r₁, ⟨neg_le_neg (le_threeLagMaxDelay_one r₀ r₁ r₂), by linarith [hr₁]⟩⟩)
        (ϕ.derivMap 2
          ⟨-r₂, ⟨neg_le_neg (le_threeLagMaxDelay_two r₀ r₁ r₂), by linarith [hr₂]⟩⟩) := by rfl

/-- Whenever $\phi(0) \ge 0$ and $\phi(-r_0) \ge 0$, `threeLagNonlinearity` agrees identically
with $f(t, \phi(0), \phi'(0), \phi''(0), \phi(-r_0), \phi'(-r_1), \phi''(-r_2))$. -/
theorem threeLagNonlinearity_apply_of_nonneg {r₀ r₁ r₂ : ℝ} (hr₀ : 0 < r₀) (hr₁ : 0 < r₁)
    (hr₂ : 0 < r₂) (f : Set.Icc (0 : ℝ) 1 → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ)
    (t : Set.Icc (0 : ℝ) 1) {ϕ : ContDiffIcc 2 (-threeLagMaxDelay r₀ r₁ r₂) 0 ℝ}
    (h0 : 0 ≤ ϕ ⟨0, ⟨by linarith [hr₀, le_threeLagMaxDelay_zero r₀ r₁ r₂], le_rfl⟩⟩)
    (hdelay : 0 ≤ ϕ ⟨-r₀, ⟨neg_le_neg (le_threeLagMaxDelay_zero r₀ r₁ r₂), by linarith [hr₀]⟩⟩) :
    threeLagNonlinearity hr₀ hr₁ hr₂ f t ϕ =
      f t
        (ϕ ⟨0, ⟨by linarith [hr₀, le_threeLagMaxDelay_zero r₀ r₁ r₂], le_rfl⟩⟩)
        (ϕ.derivMap 1 ⟨0, ⟨by linarith [hr₀, le_threeLagMaxDelay_zero r₀ r₁ r₂], le_rfl⟩⟩)
        (ϕ.derivMap 2 ⟨0, ⟨by linarith [hr₀, le_threeLagMaxDelay_zero r₀ r₁ r₂], le_rfl⟩⟩)
        (ϕ ⟨-r₀, ⟨neg_le_neg (le_threeLagMaxDelay_zero r₀ r₁ r₂), by linarith [hr₀]⟩⟩)
        (ϕ.derivMap 1 ⟨-r₁, ⟨neg_le_neg (le_threeLagMaxDelay_one r₀ r₁ r₂), by linarith [hr₁]⟩⟩)
        (ϕ.derivMap 2
          ⟨-r₂, ⟨neg_le_neg (le_threeLagMaxDelay_two r₀ r₁ r₂), by linarith [hr₂]⟩⟩) := by
  rw [threeLagNonlinearity_def, max_eq_left h0, max_eq_left hdelay]

/-- Whenever $\phi \ge 0$ everywhere on $[-r, 0]$, `threeLagNonlinearity` evaluates without
clamping. -/
theorem threeLagNonlinearity_apply_of_forall_nonneg {r₀ r₁ r₂ : ℝ} (hr₀ : 0 < r₀) (hr₁ : 0 < r₁)
    (hr₂ : 0 < r₂) (f : Set.Icc (0 : ℝ) 1 → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ)
    (t : Set.Icc (0 : ℝ) 1) {ϕ : ContDiffIcc 2 (-threeLagMaxDelay r₀ r₁ r₂) 0 ℝ}
    (hϕ : ∀ θ : Set.Icc (-threeLagMaxDelay r₀ r₁ r₂) 0, 0 ≤ ϕ θ) :
    threeLagNonlinearity hr₀ hr₁ hr₂ f t ϕ =
      f t
        (ϕ ⟨0, ⟨by linarith [hr₀, le_threeLagMaxDelay_zero r₀ r₁ r₂], le_rfl⟩⟩)
        (ϕ.derivMap 1 ⟨0, ⟨by linarith [hr₀, le_threeLagMaxDelay_zero r₀ r₁ r₂], le_rfl⟩⟩)
        (ϕ.derivMap 2 ⟨0, ⟨by linarith [hr₀, le_threeLagMaxDelay_zero r₀ r₁ r₂], le_rfl⟩⟩)
        (ϕ ⟨-r₀, ⟨neg_le_neg (le_threeLagMaxDelay_zero r₀ r₁ r₂), by linarith [hr₀]⟩⟩)
        (ϕ.derivMap 1 ⟨-r₁, ⟨neg_le_neg (le_threeLagMaxDelay_one r₀ r₁ r₂), by linarith [hr₁]⟩⟩)
        (ϕ.derivMap 2 ⟨-r₂, ⟨neg_le_neg (le_threeLagMaxDelay_two r₀ r₁ r₂), by linarith [hr₂]⟩⟩) :=
  threeLagNonlinearity_apply_of_nonneg hr₀ hr₁ hr₂ f t (hϕ _) (hϕ _)

/-- Along any nonnegative $u \in C^2([-r, 1], \mathbb{R})$, evaluating `threeLagNonlinearity` on
the history segment `retardedSegment hrmax u t` recovers
$f(t, u(t), u'(t), u''(t), u(t - r_0), u'(t - r_1), u''(t - r_2))$. -/
theorem threeLagNonlinearity_retardedSegment_apply_of_nonneg {r₀ r₁ r₂ : ℝ}
    (hr₀ : 0 < r₀) (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (hrmax : 0 < threeLagMaxDelay r₀ r₁ r₂)
    (f : Set.Icc (0 : ℝ) 1 → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ)
    {u : ContDiffIcc 2 (-threeLagMaxDelay r₀ r₁ r₂) 1 ℝ}
    (hu : ∀ x : Set.Icc (-threeLagMaxDelay r₀ r₁ r₂) 1, 0 ≤ u x)
    (t : Set.Icc (0 : ℝ) 1) :
    threeLagNonlinearity hr₀ hr₁ hr₂ f t (retardedSegment hrmax u t) =
      f t
        (u ⟨t.1, ⟨by linarith [hrmax, t.2.1], t.2.2⟩⟩)
        (u.derivMap 1 ⟨t.1, ⟨by linarith [hrmax, t.2.1], t.2.2⟩⟩)
        (u.derivMap 2 ⟨t.1, ⟨by linarith [hrmax, t.2.1], t.2.2⟩⟩)
        (u ⟨t.1 - r₀, ⟨by linarith [t.2.1, le_threeLagMaxDelay_zero r₀ r₁ r₂],
          by linarith [t.2.2, hr₀]⟩⟩)
        (u.derivMap 1 ⟨t.1 - r₁, ⟨by linarith [t.2.1, le_threeLagMaxDelay_one r₀ r₁ r₂],
          by linarith [t.2.2, hr₁]⟩⟩)
        (u.derivMap 2 ⟨t.1 - r₂, ⟨by linarith [t.2.1, le_threeLagMaxDelay_two r₀ r₁ r₂],
          by linarith [t.2.2, hr₂]⟩⟩) := by
  rw [threeLagNonlinearity_apply_of_forall_nonneg hr₀ hr₁ hr₂ f t
    (fun θ ↦ by rw [retardedSegment_apply]; exact hu _)]
  simp only [retardedSegment_apply, retardedSegment_derivMap_apply, add_zero, ← sub_eq_add_neg]

private noncomputable def threeLagEval {r₀ r₁ r₂ : ℝ} (hr₀ : 0 < r₀) (hr₁ : 0 < r₁)
    (hr₂ : 0 < r₂) (ϕ : ContDiffIcc 2 (-threeLagMaxDelay r₀ r₁ r₂) 0 ℝ) :
    ℝ × ℝ × ℝ × ℝ × ℝ × ℝ :=
  (max (ϕ ⟨0, ⟨by linarith [hr₀, le_threeLagMaxDelay_zero r₀ r₁ r₂], le_rfl⟩⟩) 0,
    ϕ.derivMap 1 ⟨0, ⟨by linarith [hr₀, le_threeLagMaxDelay_zero r₀ r₁ r₂], le_rfl⟩⟩,
    ϕ.derivMap 2 ⟨0, ⟨by linarith [hr₀, le_threeLagMaxDelay_zero r₀ r₁ r₂], le_rfl⟩⟩,
    max (ϕ ⟨-r₀, ⟨neg_le_neg (le_threeLagMaxDelay_zero r₀ r₁ r₂), by linarith [hr₀]⟩⟩) 0,
    ϕ.derivMap 1 ⟨-r₁, ⟨neg_le_neg (le_threeLagMaxDelay_one r₀ r₁ r₂), by linarith [hr₁]⟩⟩,
    ϕ.derivMap 2 ⟨-r₂, ⟨neg_le_neg (le_threeLagMaxDelay_two r₀ r₁ r₂), by linarith [hr₂]⟩⟩)

private lemma continuous_threeLagEval {r₀ r₁ r₂ : ℝ} (hr₀ : 0 < r₀) (hr₁ : 0 < r₁)
    (hr₂ : 0 < r₂) : Continuous (threeLagEval hr₀ hr₁ hr₂) :=
  ((continuous_eval_apply _).max continuous_const).prodMk
    ((continuous_eval_derivMap 1 _).prodMk
      ((continuous_eval_derivMap 2 _).prodMk
        (((continuous_eval_apply _).max continuous_const).prodMk
          ((continuous_eval_derivMap 1 _).prodMk (continuous_eval_derivMap 2 _)))))

private lemma threeLagEval_mem {r₀ r₁ r₂ : ℝ} (hr₀ : 0 < r₀) (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (ϕ : ContDiffIcc 2 (-threeLagMaxDelay r₀ r₁ r₂) 0 ℝ) :
    threeLagEval hr₀ hr₁ hr₂ ϕ ∈ {p : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2.2.2.1} :=
  ⟨le_max_right _ 0, le_max_right _ 0⟩

/-- Every three-lag $L^\infty$-Carathéodory map induces a functional $L^\infty$-Carathéodory
nonlinearity `IsCaratheodoryNonlinearity (threeLagMaxDelay r₀ r₁ r₂)`. -/
theorem IsThreeLagCaratheodoryMap.isCaratheodoryNonlinearity {r₀ r₁ r₂ : ℝ}
    (hr₀ : 0 < r₀) (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    {f : Set.Icc (0 : ℝ) 1 → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ} (hf : IsThreeLagCaratheodoryMap f) :
    IsCaratheodoryNonlinearity (threeLagMaxDelay r₀ r₁ r₂)
      (threeLagNonlinearity hr₀ hr₁ hr₂ f) := by
  rw [isCaratheodoryNonlinearity_iff]
  refine ⟨fun t ϕ ↦ ?_, fun ϕ ↦ ?_, ?_, fun R hR ↦ ?_⟩
  · rw [threeLagNonlinearity_def]
    exact hf.nonneg t _ _ _ _ (le_max_right _ 0) (le_max_right _ 0)
  · simp only [threeLagNonlinearity_def]
    exact hf.measurable _ _ _ _ (le_max_right _ 0) (le_max_right _ 0)
  · filter_upwards [hf.ae_continuousOn] with t ht
    simpa only [Function.comp_def, threeLagEval, threeLagNonlinearity_def] using
      ht.comp_continuous (continuous_threeLagEval hr₀ hr₁ hr₂) (threeLagEval_mem hr₀ hr₁ hr₂)
  · obtain ⟨φ, hφ_lp, hφ_le⟩ := hf.exists_memLp_top_bound hR
    refine ⟨φ, hφ_lp, ?_⟩
    filter_upwards [hφ_le] with t ht ϕ hϕ
    rw [threeLagNonlinearity_def]
    have h0_le :
        max (ϕ ⟨0, ⟨by linarith [hr₀, le_threeLagMaxDelay_zero r₀ r₁ r₂], le_rfl⟩⟩) 0 ≤ R :=
      max_le ((le_abs_self _).trans ((abs_apply_le_norm ϕ _).trans hϕ)) hR.le
    have hr0_le :
        max (ϕ ⟨-r₀, ⟨neg_le_neg (le_threeLagMaxDelay_zero r₀ r₁ r₂), by linarith [hr₀]⟩⟩) 0 ≤ R :=
      max_le ((le_abs_self _).trans ((abs_apply_le_norm ϕ _).trans hϕ)) hR.le
    exact ht _ _ _ _ _ _ (le_max_right _ 0) h0_le (le_max_right _ 0) hr0_le
      ((abs_derivMap_apply_le_norm ϕ 1 _).trans hϕ) ((abs_derivMap_apply_le_norm ϕ 2 _).trans hϕ)
      ((abs_derivMap_apply_le_norm ϕ 1 _).trans hϕ) ((abs_derivMap_apply_le_norm ϕ 2 _).trans hϕ)

/-- Joint continuity on $[0, 1] \times C^2([-r, 0], \mathbb{R})$ of the three-lag functional
reduction `threeLagNonlinearity` whenever $f$ is jointly continuous on
$[0, 1] \times \mathbb{R}_+ \times \mathbb{R}^2 \times \mathbb{R}_+ \times \mathbb{R}^2$. -/
theorem continuous_uncurry_threeLagNonlinearity_of_continuous {r₀ r₁ r₂ : ℝ}
    (hr₀ : 0 < r₀) (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    {f : Set.Icc (0 : ℝ) 1 → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ}
    (hcont : ContinuousOn
      (fun q : Set.Icc (0 : ℝ) 1 × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ ↦
        f q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2.1 q.2.2.2.2.2.1 q.2.2.2.2.2.2)
      {q | 0 ≤ q.2.1 ∧ 0 ≤ q.2.2.2.2.1}) :
    Continuous (Function.uncurry (threeLagNonlinearity hr₀ hr₁ hr₂ f)) := by
  have heq : Function.uncurry (threeLagNonlinearity hr₀ hr₁ hr₂ f) =
      (fun q : Set.Icc (0 : ℝ) 1 × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ ↦
        f q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2.1 q.2.2.2.2.2.1 q.2.2.2.2.2.2) ∘
        (fun p : Set.Icc (0 : ℝ) 1 × ContDiffIcc 2 (-threeLagMaxDelay r₀ r₁ r₂) 0 ℝ ↦
          (p.1, threeLagEval hr₀ hr₁ hr₂ p.2)) := by
    ext ⟨t, ϕ⟩
    simp [threeLagNonlinearity_def, threeLagEval]
  rw [heq]
  exact hcont.comp_continuous (continuous_fst.prodMk ((continuous_threeLagEval hr₀ hr₁ hr₂).comp
    continuous_snd)) fun p ↦ threeLagEval_mem hr₀ hr₁ hr₂ p.2

end ThreeLagReduction

/-! ### Concrete Example 4.1 data, regularity, and bounds -/

section ExampleData

/-- Initial history datum $\psi(t) = H(-t)(1 - \cos t) = 1 - \cos t$ on $[-1/2, 0]$ from
Example 4.1. -/
noncomputable def exampleInitialDatum : ContDiffIcc 2 (-(1 / 2 : ℝ)) 0 ℝ :=
  ContDiffIcc.ofContDiffOn (fun t : ℝ ↦ 1 - Real.cos t)
    ((contDiff_const.sub Real.contDiff_cos).contDiffOn)

@[simp, grind =]
theorem exampleInitialDatum_apply (θ : Set.Icc (-(1 / 2 : ℝ)) 0) :
    exampleInitialDatum θ = 1 - Real.cos θ.1 := by
  rw [exampleInitialDatum, ContDiffIcc.ofContDiffOn_apply]

private lemma deriv_one_sub_cos : deriv (fun t : ℝ ↦ 1 - Real.cos t) = Real.sin := by
  ext t
  exact (((hasDerivAt_const t (1 : ℝ)).sub (Real.hasDerivAt_cos t)).congr_deriv (by ring)).deriv

/-- First derivative of `exampleInitialDatum` on $[-1/2, 0]$: $\psi'(\theta) = \sin \theta$. -/
theorem exampleInitialDatum_derivMap_one_apply (θ : Set.Icc (-(1 / 2 : ℝ)) 0) :
    exampleInitialDatum.derivMap 1 θ = Real.sin θ.1 := by
  rw [exampleInitialDatum, ContDiffIcc.ofContDiffOn_derivMap_apply,
    iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc (by norm_num : (-(1 / 2 : ℝ)) < 0))
      ((contDiff_const.sub Real.contDiff_cos).contDiffAt.of_le le_top) θ.2]
  simp only [Fin.val_one, iteratedDeriv_one, deriv_one_sub_cos]

/-- Second derivative of `exampleInitialDatum` on $[-1/2, 0]$:
$\psi''(\theta) = \cos \theta$. -/
theorem exampleInitialDatum_derivMap_two_apply (θ : Set.Icc (-(1 / 2 : ℝ)) 0) :
    exampleInitialDatum.derivMap 2 θ = Real.cos θ.1 := by
  rw [exampleInitialDatum, ContDiffIcc.ofContDiffOn_derivMap_apply,
    iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc (by norm_num : (-(1 / 2 : ℝ)) < 0))
      ((contDiff_const.sub Real.contDiff_cos).contDiffAt.of_le le_top) θ.2]
  simp only [Fin.val_two, iteratedDeriv_succ, iteratedDeriv_zero, deriv_one_sub_cos]
  exact (Real.hasDerivAt_sin θ.1).deriv

/-- Endpoint value $\psi(0) = 0$ of `exampleInitialDatum`. -/
theorem exampleInitialDatum_zero : exampleInitialDatum ⟨0, ⟨by norm_num, le_rfl⟩⟩ = 0 := by simp

/-- Endpoint first derivative $\psi'(0) = 0$ of `exampleInitialDatum`. -/
theorem exampleInitialDatum_derivMap_one_zero :
    exampleInitialDatum.derivMap 1 ⟨0, ⟨by norm_num, le_rfl⟩⟩ = 0 := by
  rw [exampleInitialDatum_derivMap_one_apply]; simp

/-- Endpoint second derivative $\psi''(0) = 1$ of `exampleInitialDatum`. -/
theorem exampleInitialDatum_derivMap_two_zero :
    exampleInitialDatum.derivMap 2 ⟨0, ⟨by norm_num, le_rfl⟩⟩ = 1 := by
  rw [exampleInitialDatum_derivMap_two_apply]; simp

/-- The $C^2([-1/2, 0], \mathbb{R})$ norm of `exampleInitialDatum` equals $1$. -/
theorem norm_exampleInitialDatum_eq_one :
    ‖exampleInitialDatum‖ = 1 := by
  refine le_antisymm ?_ ?_
  · rw [ContDiffIcc.norm_two_eq_max]
    refine max_le (max_le ?_ ?_) ?_
    · rw [ContinuousMap.norm_le _ zero_le_one]
      intro θ
      rw [ContDiffIcc.derivMap_zero_apply, exampleInitialDatum_apply, Real.norm_eq_abs]
      have hmem : θ.1 ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
        ⟨by linarith [Real.two_le_pi, θ.2.1], by linarith [Real.two_le_pi, θ.2.2]⟩
      have hcos_pos : 0 < Real.cos θ.1 := Real.cos_pos_of_mem_Ioo hmem
      have hcos_le : Real.cos θ.1 ≤ 1 := Real.cos_le_one θ.1
      rw [abs_of_nonneg (by linarith)]
      linarith
    · rw [ContinuousMap.norm_le _ zero_le_one]
      intro θ
      rw [exampleInitialDatum_derivMap_one_apply, Real.norm_eq_abs]
      exact Real.abs_sin_le_one θ.1
    · rw [ContinuousMap.norm_le _ zero_le_one]
      intro θ
      rw [exampleInitialDatum_derivMap_two_apply, Real.norm_eq_abs]
      exact Real.abs_cos_le_one θ.1
  · have hle := ContDiffIcc.norm_derivMap_apply_le exampleInitialDatum 2 ⟨0, ⟨by norm_num, le_rfl⟩⟩
    rwa [exampleInitialDatum_derivMap_two_zero, norm_one] at hle

/-- `exampleInitialDatum` is admissible (`IsAdmissibleInitialDatum`) on $[-1/2, 0]$. -/
theorem isAdmissibleInitialDatum_exampleInitialDatum :
    IsAdmissibleInitialDatum (by norm_num : (0 : ℝ) < 1 / 2) exampleInitialDatum := by
  rw [isAdmissibleInitialDatum_iff]
  refine ⟨fun θ ↦ ?_, ?_, ?_⟩
  · rw [exampleInitialDatum_apply]
    linarith [Real.cos_le_one θ.1]
  · rw [exampleInitialDatum_derivMap_one_zero]
  · rw [exampleInitialDatum_derivMap_two_zero]
    norm_num

/-- Delay-differential nonlinearity from Example 4.1:
$F(t, \phi) = t e^{\phi(0) + (\phi''(-1/3))^2}
(1 + (\phi'(0))^2 + (\phi(-1/2))^2 + (\phi''(-1/4))^2)$
on $[0, 1] \times C^2([-1/2, 0], \mathbb{R})$. -/
noncomputable def exampleNonlinearity (t : Set.Icc (0 : ℝ) 1)
    (ϕ : ContDiffIcc 2 (-(1 / 2 : ℝ)) 0 ℝ) : ℝ :=
  t.1 * Real.exp (ϕ ⟨0, ⟨by norm_num, le_rfl⟩⟩ +
    (ϕ.derivMap 2 ⟨-(1 / 3 : ℝ), ⟨by norm_num, by norm_num⟩⟩) ^ 2) *
    (1 + (ϕ.derivMap 1 ⟨0, ⟨by norm_num, le_rfl⟩⟩) ^ 2 +
      (ϕ ⟨-(1 / 2 : ℝ), ⟨le_rfl, by norm_num⟩⟩) ^ 2 +
      (ϕ.derivMap 2 ⟨-(1 / 4 : ℝ), ⟨by norm_num, by norm_num⟩⟩) ^ 2)

/-- Definitional unfolding of `exampleNonlinearity`. -/
theorem exampleNonlinearity_def (t : Set.Icc (0 : ℝ) 1)
    (ϕ : ContDiffIcc 2 (-(1 / 2 : ℝ)) 0 ℝ) :
    exampleNonlinearity t ϕ =
      t.1 * Real.exp (ϕ ⟨0, ⟨by norm_num, le_rfl⟩⟩ +
        (ϕ.derivMap 2 ⟨-(1 / 3 : ℝ), ⟨by norm_num, by norm_num⟩⟩) ^ 2) *
        (1 + (ϕ.derivMap 1 ⟨0, ⟨by norm_num, le_rfl⟩⟩) ^ 2 +
          (ϕ ⟨-(1 / 2 : ℝ), ⟨le_rfl, by norm_num⟩⟩) ^ 2 +
          (ϕ.derivMap 2 ⟨-(1 / 4 : ℝ), ⟨by norm_num, by norm_num⟩⟩) ^ 2) := by
  rfl

/-- Pointwise nonnegativity $F(t, \phi) \ge 0$ of `exampleNonlinearity`. -/
theorem exampleNonlinearity_nonneg (t : Set.Icc (0 : ℝ) 1)
    (ϕ : ContDiffIcc 2 (-(1 / 2 : ℝ)) 0 ℝ) :
    0 ≤ exampleNonlinearity t ϕ := by
  rw [exampleNonlinearity_def]
  have hfac : 0 ≤ 1 + (ϕ.derivMap 1 ⟨0, ⟨by norm_num, le_rfl⟩⟩) ^ 2 +
      (ϕ ⟨-(1 / 2 : ℝ), ⟨le_rfl, by norm_num⟩⟩) ^ 2 +
      (ϕ.derivMap 2 ⟨-(1 / 4 : ℝ), ⟨by norm_num, by norm_num⟩⟩) ^ 2 := by
    positivity
  exact mul_nonneg (mul_nonneg t.2.1 (Real.exp_pos _).le) hfac

/-- Joint continuity of `Function.uncurry ODE.exampleNonlinearity` on
$[0, 1] \times C^2([-1/2, 0], \mathbb{R})$. -/
theorem continuous_uncurry_exampleNonlinearity :
    Continuous (Function.uncurry exampleNonlinearity) := by
  rw [show Function.uncurry exampleNonlinearity =
      fun q : Set.Icc (0 : ℝ) 1 × ContDiffIcc 2 (-(1 / 2 : ℝ)) 0 ℝ ↦
        q.1.1 * Real.exp (q.2 ⟨0, ⟨by norm_num, le_rfl⟩⟩ +
          (q.2.derivMap 2 ⟨-(1 / 3 : ℝ), ⟨by norm_num, by norm_num⟩⟩) ^ 2) *
          (1 + (q.2.derivMap 1 ⟨0, ⟨by norm_num, le_rfl⟩⟩) ^ 2 +
            (q.2 ⟨-(1 / 2 : ℝ), ⟨le_rfl, by norm_num⟩⟩) ^ 2 +
            (q.2.derivMap 2 ⟨-(1 / 4 : ℝ), ⟨by norm_num, by norm_num⟩⟩) ^ 2)
      from funext fun ⟨t, ϕ⟩ ↦ exampleNonlinearity_def t ϕ]
  refine ((continuous_subtype_val.comp continuous_fst).mul (Real.continuous_exp.comp
    (((continuous_eval_apply _).comp continuous_snd).add
      (((continuous_eval_derivMap 2 _).comp continuous_snd).pow 2)))).mul ?_
  exact ((continuous_const.add (((continuous_eval_derivMap 1 _).comp continuous_snd).pow 2)).add
    (((continuous_eval_apply _).comp continuous_snd).pow 2)).add
    (((continuous_eval_derivMap 2 _).comp continuous_snd).pow 2)

/-- `exampleNonlinearity` satisfies `IsCaratheodoryNonlinearity (1 / 2)`. -/
theorem isCaratheodoryNonlinearity_exampleNonlinearity :
    IsCaratheodoryNonlinearity (1 / 2 : ℝ) exampleNonlinearity := by
  refine isCaratheodoryNonlinearity_of_continuous exampleNonlinearity_nonneg
    continuous_uncurry_exampleNonlinearity fun R _ ↦ ?_
  refine ⟨Real.exp (R + R ^ 2) * (1 + 3 * R ^ 2), fun t ϕ hϕ ↦ ?_⟩
  rw [exampleNonlinearity_def]
  have h0 : ϕ ⟨0, ⟨by norm_num, le_rfl⟩⟩ ≤ R :=
    (le_abs_self _).trans ((abs_apply_le_norm ϕ _).trans hϕ)
  have h2_3 := derivMap_apply_sq_le_sq_of_norm_le hϕ 2 ⟨-(1 / 3 : ℝ), ⟨by norm_num, by norm_num⟩⟩
  have h1_0 := derivMap_apply_sq_le_sq_of_norm_le hϕ 1 ⟨0, ⟨by norm_num, le_rfl⟩⟩
  have h_half := apply_sq_le_sq_of_norm_le hϕ ⟨-(1 / 2 : ℝ), ⟨le_rfl, by norm_num⟩⟩
  have h2_4 := derivMap_apply_sq_le_sq_of_norm_le hϕ 2 ⟨-(1 / 4 : ℝ), ⟨by norm_num, by norm_num⟩⟩
  have hexp : Real.exp (ϕ ⟨0, ⟨by norm_num, le_rfl⟩⟩ +
      (ϕ.derivMap 2 ⟨-(1 / 3 : ℝ), ⟨by norm_num, by norm_num⟩⟩) ^ 2) ≤ Real.exp (R + R ^ 2) :=
    Real.exp_le_exp.mpr (add_le_add h0 h2_3)
  have hmul1 : t.1 * Real.exp (ϕ ⟨0, ⟨by norm_num, le_rfl⟩⟩ +
      (ϕ.derivMap 2 ⟨-(1 / 3 : ℝ), ⟨by norm_num, by norm_num⟩⟩) ^ 2) ≤
      Real.exp (R + R ^ 2) := by
    simpa only [one_mul] using mul_le_mul t.2.2 hexp (Real.exp_pos _).le zero_le_one
  exact mul_le_mul hmul1 (by linarith) (by positivity) (Real.exp_pos _).le

private lemma one_le_exampleNonlinearity_factor (ϕ : ContDiffIcc 2 (-(1 / 2 : ℝ)) 0 ℝ) :
    1 ≤ 1 + (ϕ.derivMap 1 ⟨0, ⟨by norm_num, le_rfl⟩⟩) ^ 2 +
      (ϕ ⟨-(1 / 2 : ℝ), ⟨le_rfl, by norm_num⟩⟩) ^ 2 +
      (ϕ.derivMap 2 ⟨-(1 / 4 : ℝ), ⟨by norm_num, by norm_num⟩⟩) ^ 2 := by
  have h1 : 0 ≤ (ϕ.derivMap 1 ⟨0, ⟨by norm_num, le_rfl⟩⟩) ^ 2 := sq_nonneg _
  have h2 : 0 ≤ (ϕ ⟨-(1 / 2 : ℝ), ⟨le_rfl, by norm_num⟩⟩) ^ 2 := sq_nonneg _
  have h3 : 0 ≤ (ϕ.derivMap 2 ⟨-(1 / 4 : ℝ), ⟨by norm_num, by norm_num⟩⟩) ^ 2 := sq_nonneg _
  linarith

/-- Global lower estimate $t e^{-R} \le F(t, \phi)$ on any norm ball $\|\phi\| \le R$. -/
theorem exampleNonlinearity_ge_mul_exp_neg (R : ℝ) (t : Set.Icc (0 : ℝ) 1)
    (ϕ : ContDiffIcc 2 (-(1 / 2 : ℝ)) 0 ℝ) (hϕ : ‖ϕ‖ ≤ R) :
    t.1 * Real.exp (-R) ≤ exampleNonlinearity t ϕ := by
  rw [exampleNonlinearity_def]
  have hneg : -R ≤ ϕ ⟨0, ⟨by norm_num, le_rfl⟩⟩ :=
    (abs_le.mp ((abs_apply_le_norm ϕ _).trans hϕ)).1
  have hsq : 0 ≤ (ϕ.derivMap 2 ⟨-(1 / 3 : ℝ), ⟨by norm_num, by norm_num⟩⟩) ^ 2 := sq_nonneg _
  have hexp : Real.exp (-R) ≤ Real.exp (ϕ ⟨0, ⟨by norm_num, le_rfl⟩⟩ +
      (ϕ.derivMap 2 ⟨-(1 / 3 : ℝ), ⟨by norm_num, by norm_num⟩⟩) ^ 2) :=
    Real.exp_le_exp.mpr (by linarith)
  have hmul1 : t.1 * Real.exp (-R) ≤ t.1 * Real.exp (ϕ ⟨0, ⟨by norm_num, le_rfl⟩⟩ +
      (ϕ.derivMap 2 ⟨-(1 / 3 : ℝ), ⟨by norm_num, by norm_num⟩⟩) ^ 2) :=
    mul_le_mul_of_nonneg_left hexp t.2.1
  exact hmul1.trans (le_mul_of_one_le_right (mul_nonneg t.2.1 (Real.exp_pos _).le)
    (one_le_exampleNonlinearity_factor ϕ))

/-- Sharp lower estimate $t \le F(t, \phi)$ whenever $\phi(0) \ge 0$. -/
theorem exampleNonlinearity_ge_of_nonneg (t : Set.Icc (0 : ℝ) 1)
    (ϕ : ContDiffIcc 2 (-(1 / 2 : ℝ)) 0 ℝ)
    (h0 : 0 ≤ ϕ ⟨0, ⟨by norm_num, le_rfl⟩⟩) :
    t.1 ≤ exampleNonlinearity t ϕ := by
  rw [exampleNonlinearity_def]
  have hsq : 0 ≤ (ϕ.derivMap 2 ⟨-(1 / 3 : ℝ), ⟨by norm_num, by norm_num⟩⟩) ^ 2 := sq_nonneg _
  have hexp : 1 ≤ Real.exp (ϕ ⟨0, ⟨by norm_num, le_rfl⟩⟩ +
      (ϕ.derivMap 2 ⟨-(1 / 3 : ℝ), ⟨by norm_num, by norm_num⟩⟩) ^ 2) :=
    Real.one_le_exp (by linarith)
  have hmul1 : t.1 ≤ t.1 * Real.exp (ϕ ⟨0, ⟨by norm_num, le_rfl⟩⟩ +
      (ϕ.derivMap 2 ⟨-(1 / 3 : ℝ), ⟨by norm_num, by norm_num⟩⟩) ^ 2) :=
    le_mul_of_one_le_right t.2.1 hexp
  exact hmul1.trans (le_mul_of_one_le_right (mul_nonneg t.2.1 (Real.exp_pos _).le)
    (one_le_exampleNonlinearity_factor ϕ))

/-- Evaluation of `exampleNonlinearity` along the retarded history segment
`retardedSegment hrmax u t`, recovering the delayed derivatives of . -/
theorem exampleNonlinearity_retardedSegment_apply
    (hrmax : 0 < (1 / 2 : ℝ)) (u : ContDiffIcc 2 (-(1 / 2 : ℝ)) 1 ℝ)
    (t : Set.Icc (0 : ℝ) 1) :
    exampleNonlinearity t (retardedSegment hrmax u t) =
      t.1 * Real.exp (u ⟨t.1, ⟨by linarith [t.2.1], t.2.2⟩⟩ +
        (u.derivMap 2 ⟨t.1 - 1 / 3, ⟨by linarith [t.2.1], by linarith [t.2.2]⟩⟩) ^ 2) *
        (1 + (u.derivMap 1 ⟨t.1, ⟨by linarith [t.2.1], t.2.2⟩⟩) ^ 2 +
          (u ⟨t.1 - 1 / 2, ⟨by linarith [t.2.1], by linarith [t.2.2]⟩⟩) ^ 2 +
          (u.derivMap 2 ⟨t.1 - 1 / 4, ⟨by linarith [t.2.1], by linarith [t.2.2]⟩⟩) ^ 2) := by
  rw [exampleNonlinearity_def]
  simp only [retardedSegment_apply, retardedSegment_derivMap_apply, add_zero, ← sub_eq_add_neg]

/-! ### Example 4.1 boundary functional and its repaired $|t|^3$ variant -/

private lemma continuous_boundaryFunctional_of_continuous (w : ℝ → ℝ) (hw : Continuous w) :
    Continuous (fun u : ContDiffIcc 2 (-(1 / 2 : ℝ)) 1 ℝ ↦
      1 / (1 + (u ⟨1 / 2, ⟨by norm_num, by norm_num⟩⟩) ^ 2) +
        ∫ t in (-(1 / 2 : ℝ))..1,
          w t * (u.derivMap 2 (Set.projIcc (-(1 / 2 : ℝ)) 1 (by norm_num) t)) ^ 2) := by
  refine (continuous_const.div (continuous_const.add ((continuous_eval_apply _).pow 2))
    fun u ↦ (add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg _)).ne').add ?_
  obtain ⟨M_raw, hM_raw⟩ := (isCompact_Icc.image hw.abs).bddAbove
  let M : ℝ := max M_raw 0
  have hM_nonneg : 0 ≤ M := le_max_right M_raw 0
  rw [Metric.continuous_iff]
  intro u₀ ε hε
  let C : ℝ := M * (2 * ‖u₀‖ + 1) * (3 / 2) + 1
  have hC_pos : 0 < C := by positivity
  refine ⟨min 1 (ε / C), lt_min zero_lt_one (div_pos hε hC_pos), fun u hu ↦ ?_⟩
  have hdist_lt_one : ‖u - u₀‖ < 1 := (dist_eq_norm u u₀ ▸ hu).trans_le (min_le_left _ _)
  have hdist_lt_eps : ‖u - u₀‖ < ε / C := (dist_eq_norm u u₀ ▸ hu).trans_le (min_le_right _ _)
  have hcont_fn (v : ContDiffIcc 2 (-(1 / 2 : ℝ)) 1 ℝ) : Continuous (fun t : ℝ ↦
      w t * (v.derivMap 2 (Set.projIcc (-(1 / 2 : ℝ)) 1 (by norm_num) t)) ^ 2) :=
    hw.mul (((v.derivMap 2).continuous.comp continuous_projIcc).pow 2)
  rw [Real.dist_eq, ← intervalIntegral.integral_sub
    ((hcont_fn u).intervalIntegrable _ _) ((hcont_fn u₀).intervalIntegrable _ _)]
  have hpt : ∀ t ∈ Set.uIoc (-(1 / 2 : ℝ)) 1,
      ‖w t * (u.derivMap 2 (Set.projIcc (-(1 / 2 : ℝ)) 1 (by norm_num) t)) ^ 2 -
        w t * (u₀.derivMap 2 (Set.projIcc (-(1 / 2 : ℝ)) 1 (by norm_num) t)) ^ 2‖ ≤
        M * (2 * ‖u₀‖ + 1) * ‖u - u₀‖ := by
    intro t ht
    have ht_icc : t ∈ Set.Icc (-(1 / 2 : ℝ)) 1 :=
      Set.Ioc_subset_Icc_self (by rwa [Set.uIoc_of_le (by norm_num)] at ht)
    have hw_le : |w t| ≤ M := (hM_raw ⟨t, ht_icc, rfl⟩).trans (le_max_left M_raw 0)
    let x := Set.projIcc (-(1 / 2 : ℝ)) 1 (by norm_num) t
    have hdiff : |u.derivMap 2 x - u₀.derivMap 2 x| ≤ ‖u - u₀‖ := by
      simpa only [ContDiffIcc.derivMap_sub, ContinuousMap.sub_apply] using
        abs_derivMap_apply_le_norm (u - u₀) 2 x
    have hsum : |u.derivMap 2 x + u₀.derivMap 2 x| ≤ 2 * ‖u₀‖ + 1 :=
      (abs_add_le _ _).trans (by
        linarith [(abs_derivMap_apply_le_norm u 2 x).trans (norm_le_norm_sub_add u u₀),
          abs_derivMap_apply_le_norm u₀ 2 x])
    rw [Real.norm_eq_abs, show w t * (u.derivMap 2 x) ^ 2 - w t * (u₀.derivMap 2 x) ^ 2 =
        w t * ((u.derivMap 2 x - u₀.derivMap 2 x) * (u.derivMap 2 x + u₀.derivMap 2 x)) by ring,
      abs_mul, abs_mul]
    calc |w t| * (|u.derivMap 2 x - u₀.derivMap 2 x| * |u.derivMap 2 x + u₀.derivMap 2 x|)
        ≤ M * (‖u - u₀‖ * (2 * ‖u₀‖ + 1)) :=
          mul_le_mul hw_le (mul_le_mul hdiff hsum (abs_nonneg _) (norm_nonneg (u - u₀)))
            (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hM_nonneg
      _ = M * (2 * ‖u₀‖ + 1) * ‖u - u₀‖ := by ring
  have hint_le := intervalIntegral.norm_integral_le_of_norm_le_const hpt
  rw [Real.norm_eq_abs, show |(1 : ℝ) - (-(1 / 2 : ℝ))| = 3 / 2 by norm_num] at hint_le
  calc |∫ t in (-(1 / 2 : ℝ))..1,
          (w t * (u.derivMap 2 (Set.projIcc (-(1 / 2 : ℝ)) 1 (by norm_num) t)) ^ 2 -
            w t * (u₀.derivMap 2 (Set.projIcc (-(1 / 2 : ℝ)) 1 (by norm_num) t)) ^ 2)|
      ≤ M * (2 * ‖u₀‖ + 1) * (3 / 2) * ‖u - u₀‖ := by linarith
    _ ≤ C * ‖u - u₀‖ := mul_le_mul_of_nonneg_right (by dsimp only [C]; linarith) (norm_nonneg _)
    _ < C * (ε / C) := mul_lt_mul_of_pos_left hdist_lt_eps hC_pos
    _ = ε := mul_div_cancel₀ ε hC_pos.ne'

private lemma isBounded_image_boundaryFunctional_of_continuous (w : ℝ → ℝ) (hw : Continuous w)
    {S : Set (ContDiffIcc 2 (-(1 / 2 : ℝ)) 1 ℝ)} (hS : Bornology.IsBounded S) :
    Bornology.IsBounded ((fun u : ContDiffIcc 2 (-(1 / 2 : ℝ)) 1 ℝ ↦
      1 / (1 + (u ⟨1 / 2, ⟨by norm_num, by norm_num⟩⟩) ^ 2) +
        ∫ t in (-(1 / 2 : ℝ))..1,
          w t * (u.derivMap 2 (Set.projIcc (-(1 / 2 : ℝ)) 1 (by norm_num) t)) ^ 2) '' S) := by
  obtain ⟨R_raw, hR_raw⟩ := isBounded_iff_forall_norm_le.mp hS
  let R : ℝ := max R_raw 0
  obtain ⟨M_raw, hM_raw⟩ := (isCompact_Icc.image hw.abs).bddAbove
  let M : ℝ := max M_raw 0
  have hM_nonneg : 0 ≤ M := le_max_right M_raw 0
  rw [isBounded_iff_forall_norm_le]
  refine ⟨1 + M * R ^ 2 * (3 / 2), ?_⟩
  rintro _ ⟨u, huS, rfl⟩
  have huR : ‖u‖ ≤ R := (hR_raw u huS).trans (le_max_left R_raw 0)
  have hterm1 : |1 / (1 + (u ⟨1 / 2, ⟨by norm_num, by norm_num⟩⟩) ^ 2)| ≤ 1 := by
    have hpos : 0 < 1 + (u ⟨1 / 2, ⟨by norm_num, by norm_num⟩⟩) ^ 2 := by positivity
    rw [abs_of_nonneg (div_nonneg zero_le_one hpos.le), div_le_one hpos]
    linarith [sq_nonneg (u ⟨1 / 2, ⟨by norm_num, by norm_num⟩⟩)]
  have hpt : ∀ t ∈ Set.uIoc (-(1 / 2 : ℝ)) 1,
      ‖w t * (u.derivMap 2 (Set.projIcc (-(1 / 2 : ℝ)) 1 (by norm_num) t)) ^ 2‖ ≤ M * R ^ 2 := by
    intro t ht
    have ht_icc : t ∈ Set.Icc (-(1 / 2 : ℝ)) 1 :=
      Set.Ioc_subset_Icc_self (by rwa [Set.uIoc_of_le (by norm_num)] at ht)
    have hw_le : |w t| ≤ M := (hM_raw ⟨t, ht_icc, rfl⟩).trans (le_max_left M_raw 0)
    let x := Set.projIcc (-(1 / 2 : ℝ)) 1 (by norm_num) t
    have hsq_nn : 0 ≤ (u.derivMap 2 x) ^ 2 := sq_nonneg _
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hsq_nn]
    exact mul_le_mul hw_le (derivMap_apply_sq_le_sq_of_norm_le huR 2 x) hsq_nn hM_nonneg
  have hterm2 := intervalIntegral.norm_integral_le_of_norm_le_const hpt
  rw [Real.norm_eq_abs, show |(1 : ℝ) - (-(1 / 2 : ℝ))| = 3 / 2 by norm_num] at hterm2
  rw [Real.norm_eq_abs]
  exact (abs_add_le _ _).trans (add_le_add hterm1 hterm2)

/-- Functional boundary operator $B[u]$ from Example 4.1:
$B[u] = \frac{1}{1 + (u(1/2))^2} + \int_{-1/2}^1 t^3 (u''(t))^2 \, dt$. -/
noncomputable def exampleBoundaryFunctional (u : ContDiffIcc 2 (-(1 / 2 : ℝ)) 1 ℝ) : ℝ :=
  1 / (1 + (u ⟨1 / 2, ⟨by norm_num, by norm_num⟩⟩) ^ 2) +
    ∫ t in (-(1 / 2 : ℝ))..1,
      t ^ 3 * (u.derivMap 2 (Set.projIcc (-(1 / 2 : ℝ)) 1 (by norm_num) t)) ^ 2

/-- Definitional unfolding of `exampleBoundaryFunctional`. -/
theorem exampleBoundaryFunctional_def (u : ContDiffIcc 2 (-(1 / 2 : ℝ)) 1 ℝ) :
    exampleBoundaryFunctional u =
      1 / (1 + (u ⟨1 / 2, ⟨by norm_num, by norm_num⟩⟩) ^ 2) +
        ∫ t in (-(1 / 2 : ℝ))..1,
          t ^ 3 * (u.derivMap 2 (Set.projIcc (-(1 / 2 : ℝ)) 1 (by norm_num) t)) ^ 2 := by rfl

/-- Splitting `exampleBoundaryFunctional` at $t = 0$ into the initial-history integral on
$[-1/2, 0]$ and the forward integral on $[0, 1]$. -/
theorem exampleBoundaryFunctional_eq_add_split (u : ContDiffIcc 2 (-(1 / 2 : ℝ)) 1 ℝ) :
    exampleBoundaryFunctional u =
      1 / (1 + (u ⟨1 / 2, ⟨by norm_num, by norm_num⟩⟩) ^ 2) +
        ((∫ t in (-(1 / 2 : ℝ))..0,
          t ^ 3 * (u.derivMap 2 (Set.projIcc (-(1 / 2 : ℝ)) 1 (by norm_num) t)) ^ 2) +
          ∫ t in (0 : ℝ)..1,
            t ^ 3 * (u.derivMap 2 (Set.projIcc (-(1 / 2 : ℝ)) 1 (by norm_num) t)) ^ 2) := by
  rw [exampleBoundaryFunctional_def]
  congr 1
  have hcont : Continuous (fun t : ℝ ↦
      t ^ 3 * (u.derivMap 2 (Set.projIcc (-(1 / 2 : ℝ)) 1 (by norm_num) t)) ^ 2) :=
    (continuous_pow 3).mul (((u.derivMap 2).continuous.comp continuous_projIcc).pow 2)
  exact (intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)).symm

/-- Continuity of `exampleBoundaryFunctional` on $C^2([-1/2, 1], \mathbb{R})$. -/
theorem continuous_exampleBoundaryFunctional : Continuous exampleBoundaryFunctional := by
  rw [show exampleBoundaryFunctional = _ from funext exampleBoundaryFunctional_def]
  exact continuous_boundaryFunctional_of_continuous _ (continuous_pow 3)

/-- Boundedness of the image of any bounded subset of $C^2([-1/2, 1], \mathbb{R})$ under
`exampleBoundaryFunctional`. -/
theorem isBounded_image_exampleBoundaryFunctional
    {S : Set (ContDiffIcc 2 (-(1 / 2 : ℝ)) 1 ℝ)} (hS : Bornology.IsBounded S) :
    Bornology.IsBounded (exampleBoundaryFunctional '' S) := by
  rw [show exampleBoundaryFunctional = _ from funext exampleBoundaryFunctional_def]
  exact isBounded_image_boundaryFunctional_of_continuous _ (continuous_pow 3) hS

/-- Repaired nonnegative boundary functional from Example 4.1 with $|t|^3$ in place of $t^3$:
$B_{\mathrm{rep}}[u] = \frac{1}{1 + (u(1/2))^2} + \int_{-1/2}^1 |t|^3 (u''(t))^2 \, dt$. -/
noncomputable def exampleRepairedBoundaryFunctional
    (u : ContDiffIcc 2 (-(1 / 2 : ℝ)) 1 ℝ) : ℝ :=
  1 / (1 + (u ⟨1 / 2, ⟨by norm_num, by norm_num⟩⟩) ^ 2) +
    ∫ t in (-(1 / 2 : ℝ))..1,
      |t| ^ 3 * (u.derivMap 2 (Set.projIcc (-(1 / 2 : ℝ)) 1 (by norm_num) t)) ^ 2

/-- Definitional unfolding of `exampleRepairedBoundaryFunctional`. -/
theorem exampleRepairedBoundaryFunctional_def (u : ContDiffIcc 2 (-(1 / 2 : ℝ)) 1 ℝ) :
    exampleRepairedBoundaryFunctional u =
      1 / (1 + (u ⟨1 / 2, ⟨by norm_num, by norm_num⟩⟩) ^ 2) +
        ∫ t in (-(1 / 2 : ℝ))..1,
          |t| ^ 3 * (u.derivMap 2 (Set.projIcc (-(1 / 2 : ℝ)) 1 (by norm_num) t)) ^ 2 := by rfl

/-- Continuity of `exampleRepairedBoundaryFunctional` on $C^2([-1/2, 1], \mathbb{R})$. -/
theorem continuous_exampleRepairedBoundaryFunctional :
    Continuous exampleRepairedBoundaryFunctional := by
  rw [show exampleRepairedBoundaryFunctional = _ from funext exampleRepairedBoundaryFunctional_def]
  exact continuous_boundaryFunctional_of_continuous _ (continuous_abs.pow 3)

/-- Boundedness of the image of any bounded subset of $C^2([-1/2, 1], \mathbb{R})$ under
`exampleRepairedBoundaryFunctional`. -/
theorem isBounded_image_exampleRepairedBoundaryFunctional
    {S : Set (ContDiffIcc 2 (-(1 / 2 : ℝ)) 1 ℝ)} (hS : Bornology.IsBounded S) :
    Bornology.IsBounded (exampleRepairedBoundaryFunctional '' S) := by
  rw [show exampleRepairedBoundaryFunctional = _ from funext exampleRepairedBoundaryFunctional_def]
  exact isBounded_image_boundaryFunctional_of_continuous _ (continuous_abs.pow 3) hS

/-- Unconditional lower bound $\frac{1}{1 + (u(1/2))^2} \le B_{\mathrm{rep}}[u]$ for all
$u \in C^2([-1/2, 1], \mathbb{R})$. -/
theorem one_div_one_add_sq_le_exampleRepairedBoundaryFunctional
    (u : ContDiffIcc 2 (-(1 / 2 : ℝ)) 1 ℝ) :
    1 / (1 + (u ⟨1 / 2, ⟨by norm_num, by norm_num⟩⟩) ^ 2) ≤
      exampleRepairedBoundaryFunctional u := by
  rw [exampleRepairedBoundaryFunctional_def]
  have hint_nonneg : 0 ≤ ∫ t in (-(1 / 2 : ℝ))..1,
      |t| ^ 3 * (u.derivMap 2 (Set.projIcc (-(1 / 2 : ℝ)) 1 (by norm_num) t)) ^ 2 :=
    intervalIntegral.integral_nonneg (by norm_num) fun t _ ↦
      mul_nonneg (pow_nonneg (abs_nonneg t) 3) (sq_nonneg _)
  linarith

/-- Strict positivity $0 < B_{\mathrm{rep}}[u]$ for all $u \in C^2([-1/2, 1], \mathbb{R})$. -/
theorem exampleRepairedBoundaryFunctional_pos (u : ContDiffIcc 2 (-(1 / 2 : ℝ)) 1 ℝ) :
    0 < exampleRepairedBoundaryFunctional u := by
  have hpos : 0 < 1 / (1 + (u ⟨1 / 2, ⟨by norm_num, by norm_num⟩⟩) ^ 2) := by positivity
  exact hpos.trans_le (one_div_one_add_sq_le_exampleRepairedBoundaryFunctional u)

end ExampleData

end Papers.arxiv_2209_04619
