module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Fominyh, "The Subdifferential
   Descent Method in a Nonsmooth Variational Problem", arXiv:2205.01093,
   https://arxiv.org/abs/2205.01093. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_01093.IntegralSubdiff

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Analytical `Example 1` and `Example 2`

Formalization of `Example 1` and `Example 2` (Section 6, lines 523–532) of A. V. Fominyh,
*The Subdifferential Descent Method in a Nonsmooth Variational Problem* (`arXiv:2205.01093`):

1. **`Example 1` (lines 523–527)**: $\overline{J}(x) = \int_0^1 |x(t)|\,dt$, $x(0) = 0$; unique
   global minimizer $x^*(t) = 0$ (`example_one_global_min`), subdifferentials along
   $x_{(1)}(t) = 2t - 1$ with one-step exact descent (`example_one_subdiff_points`), and
   functional subdifferentiability via `theorem_two_integral_subdiff_of_locallyLipschitz`
   (`example_one_funcSubdiff`).
2. **`Example 2` (lines 528–532)**: $\overline{J}(x) = \int_0^1 |x(t) - \max\{t - 1/2, 0\}|\,dt$,
   $x(0) = 0$; unique global minimizer $x^*(t) = \max\{t - 1/2, 0\}$ in $C_1[0, 1]$ and initial
   value $\overline{J}(2t - 1) = 3/8$ (`example_two_global_min_and_initial`).

## Main declarations

* `Papers.arxiv_2205_01093.exampleOneIntegrand`,
  `Papers.arxiv_2205_01093.exampleOneIntegrand_def`,
  `Papers.arxiv_2205_01093.example_one_global_min`,
  `Papers.arxiv_2205_01093.example_one_subdiff_points`,
  `Papers.arxiv_2205_01093.example_one_funcSubdiff`.
* `Papers.arxiv_2205_01093.exampleTwoIntegrand`,
  `Papers.arxiv_2205_01093.exampleTwoIntegrand_def`,
  `Papers.arxiv_2205_01093.example_two_global_min_and_initial`.

## Source correspondence

* `nonsmooth_variational_problem.tex` (`arXiv:2205.01093`):
  - Section 6, `Example 1` (lines 523–527): `exampleOneIntegrand`, `example_one_global_min`,
    `example_one_subdiff_points`, `example_one_funcSubdiff`.
  - Section 6, `Example 2` (lines 528–532): `exampleTwoIntegrand`,
    `example_two_global_min_and_initial`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal InnerProductSpace

namespace Papers.arxiv_2205_01093

private noncomputable def eucl1 (a : ℝ) : Eucl 1 :=
  WithLp.toLp 2 (fun _ : Fin 1 ↦ a)

@[simp]
private lemma eucl1_apply (a : ℝ) (i : Fin 1) : WithLp.ofLp (eucl1 a) i = a :=
  rfl

private lemma eucl1_ofLp_zero (x : Eucl 1) : eucl1 (WithLp.ofLp x 0) = x := by
  ext i
  fin_cases i
  rfl

private lemma inner_eucl1 (a b : ℝ) : ⟪eucl1 a, eucl1 b⟫_ℝ = a * b := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]

private lemma inner_eucl1_left (a : ℝ) (x : Eucl 1) :
    ⟪eucl1 a, x⟫_ℝ = a * WithLp.ofLp x 0 := by
  rw [← eucl1_ofLp_zero x, inner_eucl1, eucl1_apply]

private lemma statePart_add_smul_eucl1 (a b α : ℝ) (g : StateDeriv 1) :
    WithLp.ofLp (statePart (pairStateDeriv (eucl1 a) (eucl1 b) + α • g)) 0 =
      a + α * WithLp.ofLp (statePart g) 0 := by
  have hg : g = pairStateDeriv (statePart g) (derivPart g) :=
    (pairStateDeriv_statePart_derivPart g).symm
  rw [hg, ← pairStateDeriv_smul, ← pairStateDeriv_add, statePart_pairStateDeriv]
  rfl

private lemma integral_eq_zero_of_continuousOn_nonneg {T : ℝ} (hT : 0 < T) {g : ℝ → ℝ}
    (hg_cont : ContinuousOn g (Set.Icc 0 T)) (hg_nn : ∀ t ∈ Set.Icc 0 T, 0 ≤ g t)
    (hint_zero : ∫ t in (0 : ℝ)..T, g t = 0) :
    ∀ t ∈ Set.Icc 0 T, g t = 0 := by
  have hint : IntervalIntegrable g volume 0 T :=
    (hg_cont.mono (by rw [Set.uIcc_of_le hT.le])).intervalIntegrable
  have hae : ∀ᵐ t ∂volume.restrict (Set.Ioc 0 T ∪ Set.Ioc T 0), 0 ≤ g t := by
    rw [← Set.uIoc_eq_union, Set.uIoc_of_le hT.le, ae_restrict_iff' measurableSet_Ioc]
    exact Filter.Eventually.of_forall fun t ht ↦ hg_nn t (Set.Ioc_subset_Icc_self ht)
  rw [intervalIntegral.integral_eq_zero_iff_of_nonneg_ae hae hint] at hint_zero
  intro t ht
  by_contra hne
  have hpos : 0 < g t := lt_of_le_of_ne (hg_nn t ht) (Ne.symm hne)
  have hnhds : ∀ᶠ s in 𝓝[Set.Icc 0 T] t, 0 < g s :=
    (hg_cont t ht).eventually (lt_mem_nhds hpos)
  change {s | 0 < g s} ∈ 𝓝[Set.Icc 0 T] t at hnhds
  rw [Metric.mem_nhdsWithin_iff] at hnhds
  obtain ⟨δ, hδ_pos, hδ_spec⟩ := hnhds
  let a : ℝ := max 0 (t - δ / 2)
  let b : ℝ := min T (t + δ / 2)
  have hab : a < b := by
    dsimp only [a, b]
    have ht0 : 0 ≤ t := ht.1
    have htT : t ≤ T := ht.2
    have hlt1 : 0 < min T (t + δ / 2) := lt_min hT (by linarith)
    have hlt2 : t - δ / 2 < T := by linarith
    have hlt3 : t - δ / 2 < t + δ / 2 := by linarith
    exact max_lt hlt1 (lt_min hlt2 hlt3)
  have hsub_Ioc : Set.Ioc a b ⊆ Set.Ioc 0 T :=
    Set.Ioc_subset_Ioc (le_max_left 0 _) (min_le_left T _)
  have hsub_pos : Set.Ioc a b ⊆ {s | g s ≠ 0} := by
    intro s hs
    have hs_Icc : s ∈ Set.Icc 0 T := Set.Ioc_subset_Icc_self (hsub_Ioc hs)
    have hs_dist : s ∈ Metric.ball t δ := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      have hs1 : t - δ / 2 < s := lt_of_le_of_lt (le_max_right 0 _) hs.1
      have hs2 : s ≤ t + δ / 2 := hs.2.trans (min_le_right T _)
      constructor <;> linarith
    exact ne_of_gt (hδ_spec ⟨hs_dist, hs_Icc⟩)
  have hmeas_pos : 0 < volume (Set.Ioc a b) := by
    rw [Real.volume_Ioc]
    exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)
  have hmeas_le : volume (Set.Ioc a b) ≤ volume (Set.Ioc 0 T ∩ {s | g s ≠ 0}) :=
    measure_mono (Set.subset_inter hsub_Ioc hsub_pos)
  have h_ae_zero : volume (Set.Ioc 0 T ∩ {s | g s ≠ 0}) = 0 := by
    rw [Filter.EventuallyEq, ae_iff] at hint_zero
    simpa [Measure.restrict_apply' measurableSet_Ioc, Set.inter_comm,
      min_eq_left hT.le, max_eq_right hT.le] using hint_zero
  rw [h_ae_zero] at hmeas_le
  exact not_lt_of_ge hmeas_le hmeas_pos

/-! ### `Example 1` (lines 523–527) -/

/-- Integrand $f_1(x, y, t) = |x_0|$ of `Example 1` (line 525). -/
noncomputable def exampleOneIntegrand (w : StateDeriv 1) (_t : ℝ) : ℝ :=
  |WithLp.ofLp (statePart w) 0|

/-- Definitional characterization of `exampleOneIntegrand`. -/
lemma exampleOneIntegrand_def (w : StateDeriv 1) (t : ℝ) :
    exampleOneIntegrand w t = |WithLp.ofLp (statePart w) 0| := by
  unfold exampleOneIntegrand
  rfl

/-- **`Example 1` global minimum (line 526)**: for $\overline{J}(x) = \int_0^1 |x(t)|\,dt$ with
$x(0) = 0$, the zero trajectory $x^*(t) = 0$ achieves $\overline{J}(x^*) = 0$, and every
$x \in C_1[0, 1]$ satisfies $\overline{J}(x) \ge 0$ with equality if and only if $x(t) = 0$ for all
$t \in [0, 1]$. -/
theorem example_one_global_min :
    bolzaFunctional 1 exampleOneIntegrand (fun _ ↦ 0) (fun _ ↦ 0) = 0 ∧
    (∀ x : ℝ → Eucl 1, TauCeti.IsPiecewiseC1On x 0 1 →
      0 ≤ bolzaFunctional 1 exampleOneIntegrand x (deriv x)) ∧
    (∀ x : ℝ → Eucl 1, TauCeti.IsPiecewiseC1On x 0 1 →
      (bolzaFunctional 1 exampleOneIntegrand x (deriv x) = 0 ↔
        ∀ t ∈ Set.Icc (0 : ℝ) 1, x t = 0)) := by
  refine ⟨?_, ?_, ?_⟩
  · simp [bolzaFunctional_def, exampleOneIntegrand_def]
  · intro x _
    rw [bolzaFunctional_def]
    refine intervalIntegral.integral_nonneg zero_le_one fun t _ ↦ ?_
    simp [exampleOneIntegrand_def]
  · intro x hx
    constructor
    · intro hzero t ht
      have hx_cont : ContinuousOn x (Set.Icc (0 : ℝ) 1) :=
        hx.continuousOn.mono Set.Icc_subset_uIcc
      have hcont : ContinuousOn (fun s ↦ |WithLp.ofLp (x s) 0|) (Set.Icc (0 : ℝ) 1) :=
        continuous_abs.comp_continuousOn
          ((continuous_apply 0).comp_continuousOn ((PiLp.continuous_ofLp 2 _).comp_continuousOn
            hx_cont))
      have hint0 : ∫ s in (0 : ℝ)..1, |WithLp.ofLp (x s) 0| = 0 := by
        simpa [bolzaFunctional_def, exampleOneIntegrand_def] using hzero
      have h0 := integral_eq_zero_of_continuousOn_nonneg zero_lt_one hcont
        (fun s _ ↦ abs_nonneg _) hint0 t ht
      ext i
      fin_cases i
      exact abs_eq_zero.mp h0
    · intro hall
      rw [bolzaFunctional_def]
      have hcongr : (∫ t in (0 : ℝ)..1, exampleOneIntegrand (pairStateDeriv (x t) (deriv x t)) t) =
          ∫ _t in (0 : ℝ)..1, (0 : ℝ) := by
        refine intervalIntegral.integral_congr fun t ht ↦ ?_
        rw [Set.uIcc_of_le zero_le_one] at ht
        simp [exampleOneIntegrand_def, hall t ht]
      rw [hcongr, intervalIntegral.integral_zero]

/-- **`Example 1` subdifferentials & one-step exact descent (line 526)**: along
$x_{(1)}(t) = 2t - 1$, the subdifferentials at $t = 0, 1/2, 1$ are $\{(-1, 0)\}$,
$[-1, 1] \times \{0\}$, and $\{(1, 0)\}$, and the interpolated descent direction
$G(t) = -2t + 1$ with step $\gamma_{(1)} = 1$ yields $x_{(2)} = x_{(1)} + G = 0$. -/
theorem example_one_subdiff_points :
    let x₁ : ℝ → Eucl 1 := fun t ↦ WithLp.toLp 2 ![2 * t - 1]
    let G : ℝ → Eucl 1 := fun t ↦ WithLp.toLp 2 ![-2 * t + 1]
    IsSubdiffAt (fun w ↦ exampleOneIntegrand w 0)
      (pairStateDeriv (x₁ 0) (WithLp.toLp 2 ![2]))
      {pairStateDeriv (WithLp.toLp 2 ![-1]) 0} ∧
    IsSubdiffAt (fun w ↦ exampleOneIntegrand w (1 / 2))
      (pairStateDeriv (x₁ (1 / 2)) (WithLp.toLp 2 ![2]))
      {v : StateDeriv 1 | WithLp.ofLp (statePart v) 0 ∈ Set.Icc (-1 : ℝ) 1 ∧ derivPart v = 0} ∧
    IsSubdiffAt (fun w ↦ exampleOneIntegrand w 1)
      (pairStateDeriv (x₁ 1) (WithLp.toLp 2 ![2]))
      {pairStateDeriv (WithLp.toLp 2 ![1]) 0} ∧
    (∀ t : ℝ, x₁ t + (1 : ℝ) • G t = 0) := by
  dsimp only
  have heq_e : ∀ a : ℝ, (WithLp.toLp 2 ![a] : Eucl 1) = eucl1 a := fun a ↦ by
    ext i
    fin_cases i
    rfl
  simp only [heq_e]
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨singleton_nonempty _, isCompact_singleton, convex_singleton _, fun g ↦ ?_⟩
    have hsup :
        sSup ((fun v ↦ ⟪v, g⟫_ℝ) '' ({pairStateDeriv (eucl1 (-1)) 0} : Set (StateDeriv 1))) =
          -WithLp.ofLp (statePart g) 0 := by
      rw [Set.image_singleton, csSup_singleton]
      conv_lhs => rw [← pairStateDeriv_statePart_derivPart g]
      rw [inner_pairStateDeriv, inner_eucl1_left, inner_zero_left, add_zero]
      ring
    rw [hsup, hasDirDerivRight_def, Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    let g₀ : ℝ := WithLp.ofLp (statePart g) 0
    refine ⟨1 / (|g₀| + 1), by positivity, fun α hα_pos hdist ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_pos hα_pos] at hdist
    have hneg : -1 + α * g₀ ≤ 0 := by
      have hα0 : 0 < α := hα_pos
      have hlt : α * (|g₀| + 1) < 1 := (lt_div_iff₀ (by positivity)).mp hdist
      have h2 : g₀ ≤ |g₀| := le_abs_self g₀
      nlinarith
    have h0 : 2 * (0 : ℝ) - 1 = -1 := by norm_num
    have hval : (exampleOneIntegrand (pairStateDeriv (eucl1 (-1)) (eucl1 2) + α • g) 0 -
        exampleOneIntegrand (pairStateDeriv (eucl1 (-1)) (eucl1 2)) 0) / α = -g₀ := by
      simp only [exampleOneIntegrand_def, statePart_add_smul_eucl1, statePart_pairStateDeriv,
        eucl1_apply, g₀]
      rw [abs_of_nonpos hneg, abs_of_nonpos (by norm_num)]
      field_simp [hα_pos.ne']
      ring
    rw [h0, hval, Real.dist_eq, sub_self, abs_zero]
    exact hε
  · let D₀ : Set (StateDeriv 1) :=
      {v : StateDeriv 1 | WithLp.ofLp (statePart v) 0 ∈ Set.Icc (-1 : ℝ) 1 ∧ derivPart v = 0}
    let emb : ℝ → StateDeriv 1 := fun s ↦ pairStateDeriv (eucl1 s) 0
    have hemb_cont : Continuous emb :=
      continuous_pairStateDeriv.comp
        (((PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ ↦ continuous_id)).prodMk
          continuous_const)
    have hD₀_eq : D₀ = emb '' Set.Icc (-1 : ℝ) 1 := by
      ext v
      simp only [D₀, emb, Set.mem_ofPred_eq, Set.mem_image]
      constructor
      · rintro ⟨hs, hz⟩
        refine ⟨WithLp.ofLp (statePart v) 0, hs, ?_⟩
        rw [← pairStateDeriv_statePart_derivPart v, hz]
        congr 1
        ext i
        fin_cases i
        rfl
      · rintro ⟨s, hs, rfl⟩
        simp [hs]
    have hcomp_D₀ : IsCompact D₀ := by
      rw [hD₀_eq]
      exact isCompact_Icc.image hemb_cont
    have hconv_D₀ : Convex ℝ D₀ := by
      rw [hD₀_eq]
      refine (convex_Icc (-1 : ℝ) 1).linear_image
        { toFun := emb
          map_add' := fun a b ↦ by
            have ha : eucl1 (a + b) = eucl1 a + eucl1 b := by ext i; rfl
            dsimp only [emb]
            rw [ha, ← add_zero (0 : Eucl 1), pairStateDeriv_add, add_zero]
          map_smul' := fun c a ↦ by
            have ha : eucl1 (c * a) = c • eucl1 a := by ext i; rfl
            dsimp only [emb, RingHom.id_apply, smul_eq_mul]
            rw [ha, ← smul_zero c, pairStateDeriv_smul, smul_zero] }
    have hmem0 : emb 0 ∈ D₀ := by
      simp only [D₀, emb, Set.mem_ofPred_eq, statePart_pairStateDeriv, derivPart_pairStateDeriv,
        eucl1_apply, Set.mem_Icc, and_true]
      norm_num
    refine ⟨⟨emb 0, hmem0⟩, hcomp_D₀, hconv_D₀, fun g ↦ ?_⟩
    let g₀ : ℝ := WithLp.ofLp (statePart g) 0
    have hsup : sSup ((fun v ↦ ⟪v, g⟫_ℝ) '' D₀) = |g₀| := by
      rw [hD₀_eq, ← Set.image_comp]
      apply le_antisymm
      · refine csSup_le ((Set.nonempty_Icc.mpr (by norm_num)).image _) ?_
        rintro _ ⟨s, hs, rfl⟩
        simp only [Function.comp_apply]
        have hinner : ⟪emb s, g⟫_ℝ = s * g₀ := by
          dsimp only [emb, g₀]
          conv_lhs => rw [← pairStateDeriv_statePart_derivPart g]
          rw [inner_pairStateDeriv, inner_eucl1_left, inner_zero_left, add_zero]
        rw [hinner]
        calc
          s * g₀ ≤ |s * g₀| := le_abs_self _
          _ = |s| * |g₀| := abs_mul s g₀
          _ ≤ 1 * |g₀| := mul_le_mul_of_nonneg_right (abs_le.mpr hs) (abs_nonneg g₀)
          _ = |g₀| := one_mul _
      · rcases le_total 0 g₀ with hg0 | hg0
        · refine le_csSup ?_ ⟨1, ⟨by norm_num, le_rfl⟩, ?_⟩
          · exact (isCompact_Icc.image
              ((continuous_id.comp hemb_cont).inner continuous_const)).bddAbove
          · simp only [Function.comp_apply]
            dsimp only [emb, g₀]
            conv_lhs => rw [← pairStateDeriv_statePart_derivPart g]
            rw [inner_pairStateDeriv, inner_eucl1_left, inner_zero_left, add_zero, one_mul,
              abs_of_nonneg hg0]
        · refine le_csSup ?_ ⟨-1, ⟨le_rfl, by norm_num⟩, ?_⟩
          · exact (isCompact_Icc.image
              ((continuous_id.comp hemb_cont).inner continuous_const)).bddAbove
          · simp only [Function.comp_apply]
            dsimp only [emb, g₀]
            conv_lhs => rw [← pairStateDeriv_statePart_derivPart g]
            rw [inner_pairStateDeriv, inner_eucl1_left, inner_zero_left, add_zero,
              abs_of_nonpos hg0]
            ring
    rw [hsup, hasDirDerivRight_def]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with α hα
    have hzero : 2 * (1 / 2 : ℝ) - 1 = 0 := by norm_num
    simp only [exampleOneIntegrand_def, hzero, statePart_add_smul_eucl1,
      statePart_pairStateDeriv, eucl1_apply, zero_add, abs_zero, sub_zero, g₀]
    rw [abs_mul, abs_of_pos hα, mul_div_cancel_left₀ _ hα.ne']
  · refine ⟨singleton_nonempty _, isCompact_singleton, convex_singleton _, fun g ↦ ?_⟩
    have hsup :
        sSup ((fun v ↦ ⟪v, g⟫_ℝ) '' ({pairStateDeriv (eucl1 1) 0} : Set (StateDeriv 1))) =
          WithLp.ofLp (statePart g) 0 := by
      rw [Set.image_singleton, csSup_singleton]
      conv_lhs => rw [← pairStateDeriv_statePart_derivPart g]
      rw [inner_pairStateDeriv, inner_eucl1_left, inner_zero_left, add_zero, one_mul]
    rw [hsup, hasDirDerivRight_def, Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    let g₀ : ℝ := WithLp.ofLp (statePart g) 0
    refine ⟨1 / (|g₀| + 1), by positivity, fun α hα_pos hdist ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_pos hα_pos] at hdist
    have hpos : 0 ≤ 1 + α * g₀ := by
      have hα0 : 0 < α := hα_pos
      have hlt : α * (|g₀| + 1) < 1 := (lt_div_iff₀ (by positivity)).mp hdist
      have h2 : -|g₀| ≤ g₀ := neg_abs_le g₀
      nlinarith
    have hval : (exampleOneIntegrand (pairStateDeriv (eucl1 (2 * 1 - 1)) (eucl1 2) + α • g) 1 -
        exampleOneIntegrand (pairStateDeriv (eucl1 (2 * 1 - 1)) (eucl1 2)) 1) / α = g₀ := by
      have hone : 2 * (1 : ℝ) - 1 = 1 := by norm_num
      simp only [exampleOneIntegrand_def, hone, statePart_add_smul_eucl1,
        statePart_pairStateDeriv, eucl1_apply, g₀]
      rw [abs_of_nonneg hpos, abs_of_nonneg zero_le_one]
      field_simp [hα_pos.ne']
      ring
    rw [hval, Real.dist_eq, sub_self, abs_zero]
    exact hε
  · intro t
    ext i
    fin_cases i
    simp [eucl1]

/-- **`Example 1` functional subdifferentiability via `Theorem 2`**: at $x^*(t) = 0, z^*(t) = 0$,
`integralFunctional 1 exampleOneIntegrand` is subdifferentiable via
`theorem_two_integral_subdiff_of_locallyLipschitz`. -/
theorem example_one_funcSubdiff :
    let subdiffF : StateDeriv 1 → ℝ → Set (StateDeriv 1) := fun _ _ ↦
      {v : StateDeriv 1 | WithLp.ofLp (statePart v) 0 ∈ Set.Icc (-1 : ℝ) 1 ∧ derivPart v = 0}
    IsFuncSubdiffAt 1 (integralFunctional 1 exampleOneIntegrand)
      (fun _ ↦ pairStateDeriv (0 : Eucl 1) (0 : Eucl 1))
      (integralSubdiff 1 subdiffF (fun _ ↦ pairStateDeriv (0 : Eucl 1) (0 : Eucl 1))) := by
  dsimp only
  refine theorem_two_integral_subdiff_of_locallyLipschitz zero_lt_one (L := 1) (r := 1) zero_lt_one
    (isPiecewiseC1On_zero 1) (isPiecewiseContinuousOn_zero 1) ?_ ?_ ?_ ?_
  · have hstate_cont : Continuous (statePart (n := 1)) :=
      (PiLp.continuous_toLp 2 (fun _ : Fin 1 ↦ ℝ)).comp
        (continuous_pi fun i ↦ (continuous_apply (Fin.castAdd 1 i)).comp
          (PiLp.continuous_ofLp 2 _))
    exact continuous_abs.comp ((continuous_apply 0).comp
      ((PiLp.continuous_ofLp 2 _).comp (hstate_cont.comp continuous_fst)))
  · intro t _
    obtain ⟨hne, hcomp, hconv, hdir⟩ := example_one_subdiff_points.2.1
    refine ⟨hne, hcomp, hconv, fun g ↦ ?_⟩
    have h0_eq : (0 : Eucl 1) = eucl1 0 := by ext i; fin_cases i; rfl
    have hmid_eq : (WithLp.toLp 2 ![2 * (1 / 2 : ℝ) - 1] : Eucl 1) = eucl1 0 := by
      ext i; fin_cases i; norm_num
    have h2_eq : (WithLp.toLp 2 ![2] : Eucl 1) = eucl1 2 := by
      ext i; fin_cases i; rfl
    have hfun :
        (fun α : ℝ ↦ (exampleOneIntegrand (pairStateDeriv (0 : Eucl 1) (0 : Eucl 1) + α • g) t -
          exampleOneIntegrand (pairStateDeriv (0 : Eucl 1) (0 : Eucl 1)) t) / α) =
        (fun α : ℝ ↦
          (exampleOneIntegrand
              (pairStateDeriv (WithLp.toLp 2 ![2 * (1 / 2 : ℝ) - 1]) (WithLp.toLp 2 ![2]) + α • g)
              (1 / 2) -
            exampleOneIntegrand
              (pairStateDeriv (WithLp.toLp 2 ![2 * (1 / 2 : ℝ) - 1]) (WithLp.toLp 2 ![2]))
              (1 / 2)) / α) := by
      ext α
      rw [h0_eq, hmid_eq, h2_eq]
      simp only [exampleOneIntegrand_def, statePart_add_smul_eucl1, statePart_pairStateDeriv,
        eucl1_apply]
    rw [hasDirDerivRight_def, hfun]
    exact hdir g
  · intro t _
    refine LipschitzOnWith.of_dist_le_mul fun w₁ _ w₂ _ ↦ ?_
    simp only [NNReal.coe_one, one_mul, Real.dist_eq, exampleOneIntegrand_def]
    calc
      abs (|WithLp.ofLp (statePart w₁) 0| - |WithLp.ofLp (statePart w₂) 0|) ≤
          |WithLp.ofLp (statePart w₁) 0 - WithLp.ofLp (statePart w₂) 0| :=
        abs_abs_sub_abs_le _ _
      _ ≤ ‖w₁ - w₂‖ := by
        have hdecomp : pairStateDeriv (statePart w₁ - statePart w₂)
            (derivPart w₁ - derivPart w₂) = w₁ - w₂ := by
          rw [sub_eq_add_neg, sub_eq_add_neg, ← neg_one_smul ℝ (statePart w₂),
            ← neg_one_smul ℝ (derivPart w₂), pairStateDeriv_add, pairStateDeriv_smul,
            pairStateDeriv_statePart_derivPart, pairStateDeriv_statePart_derivPart,
            neg_one_smul, ← sub_eq_add_neg]
        have hcoord : (WithLp.ofLp (statePart w₁) 0 - WithLp.ofLp (statePart w₂) 0) ^ 2 =
            ‖statePart w₁ - statePart w₂‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, PiLp.sub_apply, Real.norm_eq_abs,
            sq_abs]
        have hsq : (WithLp.ofLp (statePart w₁) 0 - WithLp.ofLp (statePart w₂) 0) ^ 2 ≤
            ‖w₁ - w₂‖ ^ 2 := by
          rw [hcoord, ← hdecomp, norm_sq_pairStateDeriv]
          exact le_add_of_nonneg_right (sq_nonneg _)
        rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq (norm_nonneg (w₁ - w₂))]
        exact Real.sqrt_le_sqrt hsq
  · exact fun _ _ hU ↦ Filter.Eventually.of_forall fun _ ↦ hU

/-! ### `Example 2` (lines 528–532) -/

/-- Integrand $f_2(x, y, t) = |x_0 - \max\{t - 1/2, 0\}|$ of `Example 2` (line 530). -/
noncomputable def exampleTwoIntegrand (w : StateDeriv 1) (t : ℝ) : ℝ :=
  |WithLp.ofLp (statePart w) 0 - max (t - 1 / 2) 0|

/-- Definitional characterization of `exampleTwoIntegrand`. -/
lemma exampleTwoIntegrand_def (w : StateDeriv 1) (t : ℝ) :
    exampleTwoIntegrand w t = |WithLp.ofLp (statePart w) 0 - max (t - 1 / 2) 0| := by
  unfold exampleTwoIntegrand
  rfl

/-- **`Example 2` global minimum, uniqueness, and initial value (lines 530–532)**:
$x^*(t) = \max\{t - 1/2, 0\}$ belongs to $C_1[0, 1]$, satisfies $x^*(0) = 0$, achieves
$\overline{J}(x^*) = 0$, is the unique global minimizer on $C_1[0, 1]$, and at
$x_{(1)}(t) = 2t - 1$ we have $\overline{J}(x_{(1)}) = 3/8$. -/
theorem example_two_global_min_and_initial :
    let xStar : ℝ → Eucl 1 := fun t ↦ WithLp.toLp 2 ![max (t - 1 / 2) 0]
    let x₁ : ℝ → Eucl 1 := fun t ↦ WithLp.toLp 2 ![2 * t - 1]
    TauCeti.IsPiecewiseC1On xStar 0 1 ∧
    xStar 0 = 0 ∧
    bolzaFunctional 1 exampleTwoIntegrand xStar (deriv xStar) = 0 ∧
    (∀ x : ℝ → Eucl 1, TauCeti.IsPiecewiseC1On x 0 1 →
      0 ≤ bolzaFunctional 1 exampleTwoIntegrand x (deriv x)) ∧
    (∀ x : ℝ → Eucl 1, TauCeti.IsPiecewiseC1On x 0 1 →
      (bolzaFunctional 1 exampleTwoIntegrand x (deriv x) = 0 ↔
        ∀ t ∈ Set.Icc (0 : ℝ) 1, x t = xStar t)) ∧
    bolzaFunctional 1 exampleTwoIntegrand x₁ (fun _ ↦ WithLp.toLp 2 ![2]) = 3 / 8 := by
  dsimp only
  have heq_e : ∀ a : ℝ, (WithLp.toLp 2 ![a] : Eucl 1) = eucl1 a := fun a ↦ by
    ext i
    fin_cases i
    rfl
  simp only [heq_e]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h1 : TauCeti.IsPiecewiseC1On (fun _ : ℝ ↦ (0 : Eucl 1)) 0 (1 / 2) :=
      isPiecewiseC1On_zero (1 / 2)
    have h2 : TauCeti.IsPiecewiseC1On (fun t : ℝ ↦ (t - 1 / 2) • eucl1 1) (1 / 2) 1 :=
      TauCeti.IsPiecewiseC1On.of_contDiffOn
        (((contDiff_id.sub contDiff_const).smul contDiff_const).contDiffOn)
    have hb : (0 : Eucl 1) = ((1 / 2 : ℝ) - 1 / 2) • eucl1 1 := by simp
    refine (TauCeti.IsPiecewiseC1On.if_le h1 h2 (by norm_num) (by norm_num) hb).congr fun t _ ↦ ?_
    ext i
    fin_cases i
    dsimp only
    split_ifs with ht
    · rw [max_eq_right (sub_nonpos.mpr ht)]
      simp [eucl1]
    · rw [max_eq_left (sub_nonneg.mpr (le_of_not_ge ht))]
      simp [eucl1]
  · ext i
    fin_cases i
    simp [eucl1]
  · rw [bolzaFunctional_def, intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ))
      (fun t _ ↦ by simp [exampleTwoIntegrand_def]), intervalIntegral.integral_zero]
  · intro x _
    rw [bolzaFunctional_def]
    refine intervalIntegral.integral_nonneg zero_le_one fun t _ ↦ ?_
    simp [exampleTwoIntegrand_def]
  · intro x hx
    constructor
    · intro hzero t ht
      have hx_cont : ContinuousOn x (Set.Icc (0 : ℝ) 1) :=
        hx.continuousOn.mono Set.Icc_subset_uIcc
      have hx0_cont : ContinuousOn (fun s ↦ WithLp.ofLp (x s) 0) (Set.Icc (0 : ℝ) 1) :=
        (continuous_apply 0).comp_continuousOn
          ((PiLp.continuous_ofLp 2 _).comp_continuousOn hx_cont)
      have hcont :
          ContinuousOn (fun s ↦ |WithLp.ofLp (x s) 0 - max (s - 1 / 2) 0|) (Set.Icc (0 : ℝ) 1) :=
        continuous_abs.comp_continuousOn
          (hx0_cont.sub (((continuous_id.sub continuous_const).max continuous_const).continuousOn))
      have hint0 : ∫ s in (0 : ℝ)..1, |WithLp.ofLp (x s) 0 - max (s - 1 / 2) 0| = 0 := by
        simpa [bolzaFunctional_def, exampleTwoIntegrand_def] using hzero
      have h0 := integral_eq_zero_of_continuousOn_nonneg zero_lt_one hcont
        (fun s _ ↦ abs_nonneg _) hint0 t ht
      ext i
      fin_cases i
      simpa using sub_eq_zero.mp (abs_eq_zero.mp h0)
    · intro hall
      rw [bolzaFunctional_def]
      have hcongr :
          (∫ t in (0 : ℝ)..1, exampleTwoIntegrand (pairStateDeriv (x t) (deriv x t)) t) =
            ∫ _t in (0 : ℝ)..1, (0 : ℝ) := by
        refine intervalIntegral.integral_congr fun t ht ↦ ?_
        rw [Set.uIcc_of_le zero_le_one] at ht
        simp [exampleTwoIntegrand_def, hall t ht]
      rw [hcongr, intervalIntegral.integral_zero]
  · rw [bolzaFunctional_def]
    have hsplit := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (f := fun t ↦ exampleTwoIntegrand (pairStateDeriv (eucl1 (2 * t - 1)) (eucl1 2)) t)
      (a := 0) (b := 1 / 2) (c := 1) ?_ ?_
    · rw [← hsplit]
      have h1 : (∫ t in (0 : ℝ)..(1 / 2),
          exampleTwoIntegrand (pairStateDeriv (eucl1 (2 * t - 1)) (eucl1 2)) t) = 1 / 4 := by
        calc
          (∫ t in (0 : ℝ)..(1 / 2),
              exampleTwoIntegrand (pairStateDeriv (eucl1 (2 * t - 1)) (eucl1 2)) t) =
              ∫ t in (0 : ℝ)..(1 / 2), (1 - 2 * t) := by
            refine intervalIntegral.integral_congr fun t ht ↦ ?_
            rw [Set.uIcc_of_le (by norm_num)] at ht
            simp only [exampleTwoIntegrand_def, statePart_pairStateDeriv, eucl1_apply]
            rw [max_eq_right (by linarith [ht.2]), sub_zero, abs_of_nonpos (by linarith [ht.2])]
            ring
          _ = 1 / 4 := by
            have hlin1 : IntervalIntegrable (fun t : ℝ ↦ 2 * t) volume 0 (1 / 2) :=
              Continuous.intervalIntegrable (by fun_prop) 0 (1 / 2)
            rw [intervalIntegral.integral_sub intervalIntegrable_const hlin1,
              intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_id]
            norm_num
      have h2 : (∫ t in (1 / 2 : ℝ)..1,
          exampleTwoIntegrand (pairStateDeriv (eucl1 (2 * t - 1)) (eucl1 2)) t) = 1 / 8 := by
        calc
          (∫ t in (1 / 2 : ℝ)..1,
              exampleTwoIntegrand (pairStateDeriv (eucl1 (2 * t - 1)) (eucl1 2)) t) =
              ∫ t in (1 / 2 : ℝ)..1, (t - 1 / 2) := by
            refine intervalIntegral.integral_congr fun t ht ↦ ?_
            rw [Set.uIcc_of_le (by norm_num)] at ht
            simp only [exampleTwoIntegrand_def, statePart_pairStateDeriv, eucl1_apply]
            rw [max_eq_left (by linarith [ht.1]), abs_of_nonneg (by linarith [ht.1])]
            ring
          _ = 1 / 8 := by
            have hlin2 : IntervalIntegrable (fun t : ℝ ↦ t) volume (1 / 2) 1 :=
              Continuous.intervalIntegrable (by fun_prop) (1 / 2) 1
            rw [intervalIntegral.integral_sub hlin2 intervalIntegrable_const,
              integral_id, intervalIntegral.integral_const]
            norm_num
      rw [h1, h2]
      norm_num
    · exact (continuous_abs.comp
        (((continuous_const.mul continuous_id).sub continuous_const).sub
          ((continuous_id.sub continuous_const).max continuous_const))).intervalIntegrable
        0 (1 / 2)
    · exact (continuous_abs.comp
        (((continuous_const.mul continuous_id).sub continuous_const).sub
          ((continuous_id.sub continuous_const).max continuous_const))).intervalIntegrable
        (1 / 2) 1

end Papers.arxiv_2205_01093
