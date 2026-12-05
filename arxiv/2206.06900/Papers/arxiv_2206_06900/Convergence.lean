module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aaron Defazio, Baoyu Zhou, Lin Xiao,
   "Grad-GradaGrad? A Non-Monotone Adaptive Stochastic Gradient Method", arXiv:2206.06900 (v1),
   https://arxiv.org/abs/2206.06900. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_06900.GradientError
public import Mathlib.Analysis.Convex.Continuous

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.Tactic.Positivity

/-!
# Main `O(1 / √n)` Convergence Theorem and 2D Non-Vacuity Witness for GradaGrad

Formalizes the main expected-suboptimality convergence theorem (`thm:main`) from Defazio, Zhou,
and Xiao (*Grad-GradaGrad? A Non-Monotone Adaptive Stochastic Gradient Method*,
`arXiv:2206.06900v1`), together with concrete 2D intended-domain non-vacuity witnesses:

1. **General `O(1 / √n)` convergence theorem** (`main_convergence_bound_of_alpha_le`,
   `main_convergence_bound`): Theorem 3 (`thm:main`) on coordinatewise separable closed convex
   domains `X = Optimization.productSet Ω` with `0 < γ₀ ≤ D_∞`, `0 < ρ`, `0 < G_∞`, and
   `0 ≤ β < 1`.
2. **Exact paper constant `3 √(2 + ρ)` under `α_{i,n+1} ≤ (n + 1) G_∞²`**
   (`main_convergence_bound_paper_const`): Theorem 3 (`thm:main`) matching the paper constant.
3. **Concrete 2D intended-domain non-vacuity witness** (`convergence_nonvacuity_witness`):
   joint satisfaction of all hypotheses of `main_convergence_bound` on `Optimization.unitBox`.

## Main declarations

- `Papers.arxiv_2206_06900.main_convergence_bound_of_alpha_le`,
  `Papers.arxiv_2206_06900.main_convergence_bound`,
  `Papers.arxiv_2206_06900.main_convergence_bound_paper_const`,
  `Papers.arxiv_2206_06900.convergence_nonvacuity_witness`,
  `Papers.arxiv_2206_06900.alpha_paper_bound_counterexample`

## Source correspondence

- Theorem 3 (`thm:main`, `adaptive2022.tex:432–440`, Appendix A.3 `adaptive2022.tex:764–803`) →
  `main_convergence_bound_of_alpha_le`, `main_convergence_bound`,
  `main_convergence_bound_paper_const`.

## Formalization notes

- Appendix A.3 (`adaptive2022.tex:783`) claims `α_{i,n+1} ≤ (n + 1) G_∞²`, which fails when
  consecutive gradients have opposite signs (`alpha_paper_bound_counterexample`). Using the
  repaired linear growth bound `α_{i,n+1} ≤ C_α (n + 1) G_∞²` yields `main_convergence_bound`,
  while `main_convergence_bound_paper_const` recovers the exact `3 √(2 + ρ)` paper constant
  whenever `α_{i,n+1} ≤ (n + 1) G_∞²` holds.
-/

@[expose] public section

open MeasureTheory Filter Finset Set
open scoped ENNReal
open scoped InnerProductSpace BigOperators MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2206_06900

/-! ### Main `O(1 / √n)` convergence theorem (Theorem 3) and 2D non-vacuity witness -/

section MainConvergence

private lemma integrable_sum_apply {Ω₀ : Type*} {mΩ : MeasurableSpace Ω₀} {μ : Measure Ω₀}
    {ι : Type*} (s : Finset ι) (f : ι → Ω₀ → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    have h1 := hf a (Finset.mem_insert_self a t)
    have h2 := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    convert h1.add h2 using 1
    ext ω
    exact Finset.sum_insert ha

private lemma integral_sum_apply {Ω₀ : Type*} {mΩ : MeasurableSpace Ω₀} {μ : Measure Ω₀}
    {ι : Type*} (s : Finset ι) (f : ι → Ω₀ → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ ω, (∑ i ∈ s, f i ω) ∂μ = ∑ i ∈ s, ∫ ω, f i ω ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    have h1 := hf a (Finset.mem_insert_self a t)
    have h2 : Integrable (fun ω ↦ ∑ i ∈ t, f i ω) μ :=
      integrable_sum_apply t f fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have heq : (fun ω ↦ ∑ i ∈ insert a t, f i ω) = fun ω ↦ f a ω + ∑ i ∈ t, f i ω := by
      ext ω; exact Finset.sum_insert ha
    rw [heq, integral_add h1 h2, ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi),
      Finset.sum_insert ha]

private lemma diagGradaGrad_stronglyMeasurable {Ω₀ : Type*} {mΩ : MeasurableSpace Ω₀}
    {ℱ : Filtration ℕ mΩ} {d : ℕ} (useCapBranch : Bool)
    (X : Set (EuclideanSpace ℝ (Fin d))) (γ₀ ρ β Ginf Dinf : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (g : ℕ → Ω₀ → EuclideanSpace ℝ (Fin d))
    (hg_meas : ∀ k, StronglyMeasurable[ℱ (k + 1)] (g k)) (k : ℕ) :
    (∀ i, StronglyMeasurable[ℱ k] (fun ω ↦
      (diagGradaGradGenTraj useCapBranch X γ₀ ρ β Ginf Dinf x₀ (fun t ↦ g t ω) k).alpha i)) ∧
    (∀ i, StronglyMeasurable[ℱ k] (fun ω ↦
      (diagGradaGradGenTraj useCapBranch X γ₀ ρ β Ginf Dinf x₀ (fun t ↦ g t ω) k).gamma i)) ∧
    StronglyMeasurable[ℱ k]
      (fun ω ↦ (diagGradaGradGenTraj useCapBranch X γ₀ ρ β Ginf Dinf x₀ (fun t ↦ g t ω) k).z) ∧
    StronglyMeasurable[ℱ k]
      (fun ω ↦ (diagGradaGradGenTraj useCapBranch X γ₀ ρ β Ginf Dinf x₀ (fun t ↦ g t ω) k).x) ∧
    StronglyMeasurable[ℱ k]
      (fun ω ↦ (diagGradaGradGenTraj useCapBranch X γ₀ ρ β Ginf Dinf x₀ (fun t ↦ g t ω) k).m) := by
  classical
  induction k with
  | zero =>
    refine ⟨fun _ ↦ stronglyMeasurable_const, fun _ ↦ stronglyMeasurable_const,
      stronglyMeasurable_const, stronglyMeasurable_const, stronglyMeasurable_const⟩
  | succ m ih =>
    rcases ih with ⟨hα_m, hγ_m, hz_m, hx_m, hm_m⟩
    have hle : ℱ m ≤ ℱ (m + 1) := ℱ.mono (Nat.le_succ m)
    have hα_s : ∀ i, StronglyMeasurable[ℱ (m + 1)] (fun ω ↦
        (diagGradaGradGenTraj useCapBranch X γ₀ ρ β Ginf Dinf x₀ (fun t ↦ g t ω) m).alpha i) :=
      fun i ↦ (hα_m i).mono hle
    have hγ_s : ∀ i, StronglyMeasurable[ℱ (m + 1)] (fun ω ↦
        (diagGradaGradGenTraj useCapBranch X γ₀ ρ β Ginf Dinf x₀ (fun t ↦ g t ω) m).gamma i) :=
      fun i ↦ (hγ_m i).mono hle
    have hz_s : StronglyMeasurable[ℱ (m + 1)] (fun ω ↦
        (diagGradaGradGenTraj useCapBranch X γ₀ ρ β Ginf Dinf x₀ (fun t ↦ g t ω) m).z) :=
      hz_m.mono hle
    have hx_s : StronglyMeasurable[ℱ (m + 1)] (fun ω ↦
        (diagGradaGradGenTraj useCapBranch X γ₀ ρ β Ginf Dinf x₀ (fun t ↦ g t ω) m).x) :=
      hx_m.mono hle
    have hm_s : StronglyMeasurable[ℱ (m + 1)] (fun ω ↦
        (diagGradaGradGenTraj useCapBranch X γ₀ ρ β Ginf Dinf x₀ (fun t ↦ g t ω) m).m) :=
      hm_m.mono hle
    have hg_coord : ∀ i, StronglyMeasurable[ℱ (m + 1)] (fun ω ↦ g m ω i) := fun i ↦
      (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).comp_stronglyMeasurable (hg_meas m)
    have hm_coord : ∀ i, StronglyMeasurable[ℱ (m + 1)] (fun ω ↦
        (diagGradaGradGenTraj useCapBranch X γ₀ ρ β Ginf Dinf x₀ (fun t ↦ g t ω) m).m i) :=
      fun i ↦ (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).comp_stronglyMeasurable hm_s
    have hraw_s : ∀ i, StronglyMeasurable[ℱ (m + 1)] (fun ω ↦
        diagGradaGradRawV useCapBranch ρ Dinf Ginf m
          ((diagGradaGradGenTraj useCapBranch X γ₀ ρ β Ginf Dinf x₀ (fun t ↦ g t ω) m).gamma i)
          (g m ω i)
          ((diagGradaGradGenTraj useCapBranch X γ₀ ρ β Ginf Dinf x₀ (fun t ↦ g t ω) m).m i)) := by
      intro i
      by_cases hm0 : m = 0
      · subst hm0
        simp only [diagGradaGradGenTraj_zero, PiLp.zero_apply]
        exact stronglyMeasurable_const
      · by_cases hcap : useCapBranch
        · have hset : @MeasurableSet Ω₀ (ℱ (m + 1)) {ω |
              (diagGradaGradGenTraj useCapBranch X γ₀ ρ β Ginf Dinf x₀
                (fun t ↦ g t ω) m).gamma i = Dinf} :=
            (hγ_s i).measurable (measurableSet_singleton Dinf)
          have h1 : StronglyMeasurable[ℱ (m + 1)] (fun ω ↦ g m ω i ^ 2) :=
            (hg_coord i).pow 2
          have h2 : StronglyMeasurable[ℱ (m + 1)]
              (fun ω ↦ g m ω i ^ 2 - ρ * g m ω i *
                (diagGradaGradGenTraj useCapBranch X γ₀ ρ β Ginf Dinf x₀
                  (fun t ↦ g t ω) m).m i) :=
            ((hg_coord i).pow 2).sub
              ((stronglyMeasurable_const.mul (hg_coord i)).mul (hm_coord i))
          have hite : StronglyMeasurable[ℱ (m + 1)] (fun ω ↦
              if (diagGradaGradGenTraj useCapBranch X γ₀ ρ β Ginf Dinf x₀
                  (fun t ↦ g t ω) m).gamma i = Dinf
              then g m ω i ^ 2
              else g m ω i ^ 2 - ρ * g m ω i *
                (diagGradaGradGenTraj useCapBranch X γ₀ ρ β Ginf Dinf x₀
                  (fun t ↦ g t ω) m).m i) :=
            StronglyMeasurable.ite hset h1 h2
          convert hite using 1
          ext ω
          by_cases hγ : (diagGradaGradGenTraj useCapBranch X γ₀ ρ β Ginf Dinf x₀
              (fun t ↦ g t ω) m).gamma i = Dinf
          · simp [diagGradaGradRawV_def, hm0, hcap]
          · simp [diagGradaGradRawV_def, hm0, hcap]
        · have hsub : StronglyMeasurable[ℱ (m + 1)]
              (fun ω ↦ g m ω i ^ 2 - ρ * g m ω i *
                (diagGradaGradGenTraj useCapBranch X γ₀ ρ β Ginf Dinf x₀
                  (fun t ↦ g t ω) m).m i) :=
            ((hg_coord i).pow 2).sub
              ((stronglyMeasurable_const.mul (hg_coord i)).mul (hm_coord i))
          convert hsub using 1
          ext ω
          simp [diagGradaGradRawV_def, hm0, hcap]
    have hclip_s : ∀ i, StronglyMeasurable[ℱ (m + 1)] (fun ω ↦
        diagGradaGradClipV useCapBranch ρ Dinf Ginf m
          ((diagGradaGradGenTraj useCapBranch X γ₀ ρ β Ginf Dinf x₀ (fun t ↦ g t ω) m).alpha i)
          ((diagGradaGradGenTraj useCapBranch X γ₀ ρ β Ginf Dinf x₀ (fun t ↦ g t ω) m).gamma i)
          (g m ω i)
          ((diagGradaGradGenTraj useCapBranch X γ₀ ρ β Ginf Dinf x₀ (fun t ↦ g t ω) m).m i)) := by
      intro i
      have hset : @MeasurableSet Ω₀ (ℱ (m + 1)) {ω | 0 ≤
          diagGradaGradRawV useCapBranch ρ Dinf Ginf m
            ((diagGradaGradGenTraj useCapBranch X γ₀ ρ β Ginf Dinf x₀ (fun t ↦ g t ω) m).gamma i)
            (g m ω i)
            ((diagGradaGradGenTraj useCapBranch X γ₀ ρ β Ginf Dinf x₀ (fun t ↦ g t ω) m).m i)} :=
        (hraw_s i).measurable (measurableSet_Ici : MeasurableSet (Set.Ici (0 : ℝ)))
      have hg_inv_m : @Measurable Ω₀ ℝ (ℱ (m + 1)) _ (fun ω ↦ (g m ω i)⁻¹) :=
        Measurable.inv (hg_coord i).measurable
      have hg_inv : StronglyMeasurable[ℱ (m + 1)] (fun ω ↦ (g m ω i)⁻¹) :=
        hg_inv_m.stronglyMeasurable
      have hr : StronglyMeasurable[ℱ (m + 1)] (fun ω ↦
          -((ρ * (diagGradaGradGenTraj useCapBranch X γ₀ ρ β Ginf Dinf x₀
            (fun t ↦ g t ω) m).m i / g m ω i) ^ 2 - 1) *
            (diagGradaGradGenTraj useCapBranch X γ₀ ρ β Ginf Dinf x₀
              (fun t ↦ g t ω) m).alpha i) := by
        have h1 : StronglyMeasurable[ℱ (m + 1)] (fun ω ↦
            -((ρ * (diagGradaGradGenTraj useCapBranch X γ₀ ρ β Ginf Dinf x₀
              (fun t ↦ g t ω) m).m i * (g m ω i)⁻¹) ^ 2 - 1) *
              (diagGradaGradGenTraj useCapBranch X γ₀ ρ β Ginf Dinf x₀
                (fun t ↦ g t ω) m).alpha i) :=
          ((((stronglyMeasurable_const.mul (hm_coord i)).mul hg_inv).pow 2).sub
            stronglyMeasurable_const).neg.mul (hα_s i)
        convert h1 using 1
        ext ω
        simp [div_eq_mul_inv]
      have hsup_m : @Measurable Ω₀ ℝ (ℱ (m + 1)) _ (fun ω ↦
          max (diagGradaGradRawV useCapBranch ρ Dinf Ginf m
            ((diagGradaGradGenTraj useCapBranch X γ₀ ρ β Ginf Dinf x₀ (fun t ↦ g t ω) m).gamma i)
            (g m ω i)
            ((diagGradaGradGenTraj useCapBranch X γ₀ ρ β Ginf Dinf x₀ (fun t ↦ g t ω) m).m i))
            (-((ρ * (diagGradaGradGenTraj useCapBranch X γ₀ ρ β Ginf Dinf x₀
              (fun t ↦ g t ω) m).m i / g m ω i) ^ 2 - 1) *
              (diagGradaGradGenTraj useCapBranch X γ₀ ρ β Ginf Dinf x₀
                (fun t ↦ g t ω) m).alpha i)) :=
        Measurable.sup (hraw_s i).measurable hr.measurable
      have hite_m : @Measurable Ω₀ ℝ (ℱ (m + 1)) _ (fun ω ↦
          if 0 ≤ diagGradaGradRawV useCapBranch ρ Dinf Ginf m
            ((diagGradaGradGenTraj useCapBranch X γ₀ ρ β Ginf Dinf x₀ (fun t ↦ g t ω) m).gamma i)
            (g m ω i)
            ((diagGradaGradGenTraj useCapBranch X γ₀ ρ β Ginf Dinf x₀ (fun t ↦ g t ω) m).m i)
          then diagGradaGradRawV useCapBranch ρ Dinf Ginf m
            ((diagGradaGradGenTraj useCapBranch X γ₀ ρ β Ginf Dinf x₀ (fun t ↦ g t ω) m).gamma i)
            (g m ω i)
            ((diagGradaGradGenTraj useCapBranch X γ₀ ρ β Ginf Dinf x₀ (fun t ↦ g t ω) m).m i)
          else max (diagGradaGradRawV useCapBranch ρ Dinf Ginf m
            ((diagGradaGradGenTraj useCapBranch X γ₀ ρ β Ginf Dinf x₀ (fun t ↦ g t ω) m).gamma i)
            (g m ω i)
            ((diagGradaGradGenTraj useCapBranch X γ₀ ρ β Ginf Dinf x₀ (fun t ↦ g t ω) m).m i))
            (-((ρ * (diagGradaGradGenTraj useCapBranch X γ₀ ρ β Ginf Dinf x₀
              (fun t ↦ g t ω) m).m i / g m ω i) ^ 2 - 1) *
              (diagGradaGradGenTraj useCapBranch X γ₀ ρ β Ginf Dinf x₀
                (fun t ↦ g t ω) m).alpha i)) :=
        Measurable.ite hset (hraw_s i).measurable hsup_m
      exact hite_m.stronglyMeasurable
    have hα_next : ∀ i, StronglyMeasurable[ℱ (m + 1)] (fun ω ↦
        (diagGradaGradGenTraj useCapBranch X γ₀ ρ β Ginf Dinf x₀
          (fun t ↦ g t ω) (m + 1)).alpha i) := by
      intro i
      have hset : @MeasurableSet Ω₀ (ℱ (m + 1)) {ω | 0 ≤
          diagGradaGradRawV useCapBranch ρ Dinf Ginf m
            ((diagGradaGradGenTraj useCapBranch X γ₀ ρ β Ginf Dinf x₀ (fun t ↦ g t ω) m).gamma i)
            (g m ω i)
            ((diagGradaGradGenTraj useCapBranch X γ₀ ρ β Ginf Dinf x₀ (fun t ↦ g t ω) m).m i)} :=
        (hraw_s i).measurable (measurableSet_Ici : MeasurableSet (Set.Ici (0 : ℝ)))
      exact StronglyMeasurable.ite hset ((hα_s i).add (hraw_s i)) (hα_s i)
    have hγ_next : ∀ i, StronglyMeasurable[ℱ (m + 1)] (fun ω ↦
        (diagGradaGradGenTraj useCapBranch X γ₀ ρ β Ginf Dinf x₀
          (fun t ↦ g t ω) (m + 1)).gamma i) := by
      intro i
      have hset : @MeasurableSet Ω₀ (ℱ (m + 1)) {ω | 0 ≤
          diagGradaGradRawV useCapBranch ρ Dinf Ginf m
            ((diagGradaGradGenTraj useCapBranch X γ₀ ρ β Ginf Dinf x₀ (fun t ↦ g t ω) m).gamma i)
            (g m ω i)
            ((diagGradaGradGenTraj useCapBranch X γ₀ ρ β Ginf Dinf x₀ (fun t ↦ g t ω) m).m i)} :=
        (hraw_s i).measurable (measurableSet_Ici : MeasurableSet (Set.Ici (0 : ℝ)))
      have hα_inv_m : @Measurable Ω₀ ℝ (ℱ (m + 1)) _ (fun ω ↦
          ((diagGradaGradGenTraj useCapBranch X γ₀ ρ β Ginf Dinf x₀
            (fun t ↦ g t ω) m).alpha i)⁻¹) :=
        Measurable.inv (hα_s i).measurable
      have hα_inv : StronglyMeasurable[ℱ (m + 1)] (fun ω ↦
          ((diagGradaGradGenTraj useCapBranch X γ₀ ρ β Ginf Dinf x₀
            (fun t ↦ g t ω) m).alpha i)⁻¹) :=
        hα_inv_m.stronglyMeasurable
      have hsqrt : StronglyMeasurable[ℱ (m + 1)] (fun ω ↦
          Real.sqrt (1 - diagGradaGradClipV useCapBranch ρ Dinf Ginf m
            ((diagGradaGradGenTraj useCapBranch X γ₀ ρ β Ginf Dinf x₀ (fun t ↦ g t ω) m).alpha i)
            ((diagGradaGradGenTraj useCapBranch X γ₀ ρ β Ginf Dinf x₀ (fun t ↦ g t ω) m).gamma i)
            (g m ω i)
            ((diagGradaGradGenTraj useCapBranch X γ₀ ρ β Ginf Dinf x₀ (fun t ↦ g t ω) m).m i) /
            (diagGradaGradGenTraj useCapBranch X γ₀ ρ β Ginf Dinf x₀
              (fun t ↦ g t ω) m).alpha i)) := by
        have h1 : StronglyMeasurable[ℱ (m + 1)] (fun ω ↦
            Real.sqrt (1 - diagGradaGradClipV useCapBranch ρ Dinf Ginf m
              ((diagGradaGradGenTraj useCapBranch X γ₀ ρ β Ginf Dinf x₀ (fun t ↦ g t ω) m).alpha i)
              ((diagGradaGradGenTraj useCapBranch X γ₀ ρ β Ginf Dinf x₀ (fun t ↦ g t ω) m).gamma i)
              (g m ω i)
              ((diagGradaGradGenTraj useCapBranch X γ₀ ρ β Ginf Dinf x₀ (fun t ↦ g t ω) m).m i) *
              ((diagGradaGradGenTraj useCapBranch X γ₀ ρ β Ginf Dinf x₀
                (fun t ↦ g t ω) m).alpha i)⁻¹)) :=
          Real.continuous_sqrt.comp_stronglyMeasurable
            (stronglyMeasurable_const.sub ((hclip_s i).mul hα_inv))
        convert h1 using 1
        ext ω
        simp [div_eq_mul_inv]
      have hmin_m : @Measurable Ω₀ ℝ (ℱ (m + 1)) _ (fun ω ↦
          min ((diagGradaGradGenTraj useCapBranch X γ₀ ρ β Ginf Dinf x₀
            (fun t ↦ g t ω) m).gamma i *
            Real.sqrt (1 - diagGradaGradClipV useCapBranch ρ Dinf Ginf m
              ((diagGradaGradGenTraj useCapBranch X γ₀ ρ β Ginf Dinf x₀ (fun t ↦ g t ω) m).alpha i)
              ((diagGradaGradGenTraj useCapBranch X γ₀ ρ β Ginf Dinf x₀ (fun t ↦ g t ω) m).gamma i)
              (g m ω i)
              ((diagGradaGradGenTraj useCapBranch X γ₀ ρ β Ginf Dinf x₀ (fun t ↦ g t ω) m).m i) /
              (diagGradaGradGenTraj useCapBranch X γ₀ ρ β Ginf Dinf x₀
                (fun t ↦ g t ω) m).alpha i)) Dinf) :=
        Measurable.inf ((hγ_s i).measurable.mul hsqrt.measurable) measurable_const
      have hite_m : @Measurable Ω₀ ℝ (ℱ (m + 1)) _ (fun ω ↦
          if 0 ≤ diagGradaGradRawV useCapBranch ρ Dinf Ginf m
            ((diagGradaGradGenTraj useCapBranch X γ₀ ρ β Ginf Dinf x₀ (fun t ↦ g t ω) m).gamma i)
            (g m ω i)
            ((diagGradaGradGenTraj useCapBranch X γ₀ ρ β Ginf Dinf x₀ (fun t ↦ g t ω) m).m i)
          then (diagGradaGradGenTraj useCapBranch X γ₀ ρ β Ginf Dinf x₀
            (fun t ↦ g t ω) m).gamma i
          else min ((diagGradaGradGenTraj useCapBranch X γ₀ ρ β Ginf Dinf x₀
            (fun t ↦ g t ω) m).gamma i *
            Real.sqrt (1 - diagGradaGradClipV useCapBranch ρ Dinf Ginf m
              ((diagGradaGradGenTraj useCapBranch X γ₀ ρ β Ginf Dinf x₀ (fun t ↦ g t ω) m).alpha i)
              ((diagGradaGradGenTraj useCapBranch X γ₀ ρ β Ginf Dinf x₀ (fun t ↦ g t ω) m).gamma i)
              (g m ω i)
              ((diagGradaGradGenTraj useCapBranch X γ₀ ρ β Ginf Dinf x₀ (fun t ↦ g t ω) m).m i) /
              (diagGradaGradGenTraj useCapBranch X γ₀ ρ β Ginf Dinf x₀
                (fun t ↦ g t ω) m).alpha i)) Dinf) :=
        Measurable.ite hset (hγ_s i).measurable hmin_m
      exact hite_m.stronglyMeasurable
    have hA_next : ∀ i, StronglyMeasurable[ℱ (m + 1)] (fun ω ↦
        diagGradaGradA useCapBranch X γ₀ ρ β Ginf Dinf x₀ (fun t ↦ g t ω) m i) := by
      intro i
      have hγ_inv_m : @Measurable Ω₀ ℝ (ℱ (m + 1)) _ (fun ω ↦
          ((diagGradaGradGenTraj useCapBranch X γ₀ ρ β Ginf Dinf x₀
            (fun t ↦ g t ω) (m + 1)).gamma i)⁻¹) :=
        Measurable.inv (hγ_next i).measurable
      have hγ_inv : StronglyMeasurable[ℱ (m + 1)] (fun ω ↦
          ((diagGradaGradGenTraj useCapBranch X γ₀ ρ β Ginf Dinf x₀
            (fun t ↦ g t ω) (m + 1)).gamma i)⁻¹) :=
        hγ_inv_m.stronglyMeasurable
      have h1 : StronglyMeasurable[ℱ (m + 1)] (fun ω ↦
          Real.sqrt ((diagGradaGradGenTraj useCapBranch X γ₀ ρ β Ginf Dinf x₀
            (fun t ↦ g t ω) (m + 1)).alpha i) *
            ((diagGradaGradGenTraj useCapBranch X γ₀ ρ β Ginf Dinf x₀
              (fun t ↦ g t ω) (m + 1)).gamma i)⁻¹) :=
        (Real.continuous_sqrt.comp_stronglyMeasurable (hα_next i)).mul hγ_inv
      convert h1 using 1
      ext ω
      simp [diagGradaGradA_def, div_eq_mul_inv]
    have hstep_vec : StronglyMeasurable[ℱ (m + 1)] (fun ω ↦
        diagMul (diagInv (diagGradaGradA useCapBranch X γ₀ ρ β Ginf Dinf x₀ (fun t ↦ g t ω) m))
          (g m ω)) := by
      have hpi_meas : @Measurable Ω₀ (Fin d → ℝ) (ℱ (m + 1)) _ (fun ω (i : Fin d) ↦
          (diagGradaGradA useCapBranch X γ₀ ρ β Ginf Dinf x₀ (fun t ↦ g t ω) m i)⁻¹ * g m ω i) :=
        @measurable_pi_iff Ω₀ (Fin d) (fun _ ↦ ℝ) (ℱ (m + 1)) _ _ |>.mpr fun i ↦
          (hA_next i).measurable.inv.mul (hg_coord i).measurable
      have hpi : StronglyMeasurable[ℱ (m + 1)] (fun ω (i : Fin d) ↦
          (diagGradaGradA useCapBranch X γ₀ ρ β Ginf Dinf x₀ (fun t ↦ g t ω) m i)⁻¹ * g m ω i) :=
        Measurable.stronglyMeasurable hpi_meas
      exact (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).comp_stronglyMeasurable hpi
    have hz_next : StronglyMeasurable[ℱ (m + 1)] (fun ω ↦
        (diagGradaGradGenTraj useCapBranch X γ₀ ρ β Ginf Dinf x₀
          (fun t ↦ g t ω) (m + 1)).z) :=
      (Optimization.continuous_metricProj X).comp_stronglyMeasurable (hz_s.sub hstep_vec)
    have hx_next : StronglyMeasurable[ℱ (m + 1)] (fun ω ↦
        (diagGradaGradGenTraj useCapBranch X γ₀ ρ β Ginf Dinf x₀
          (fun t ↦ g t ω) (m + 1)).x) :=
      (hx_s.const_smul β).add (hz_next.const_smul (1 - β))
    have hm_next : StronglyMeasurable[ℱ (m + 1)] (fun ω ↦
        (diagGradaGradGenTraj useCapBranch X γ₀ ρ β Ginf Dinf x₀
          (fun t ↦ g t ω) (m + 1)).m) := by
      have hdiff_coord : ∀ i, StronglyMeasurable[ℱ (m + 1)] (fun ω ↦
          ((diagGradaGradGenTraj useCapBranch X γ₀ ρ β Ginf Dinf x₀ (fun t ↦ g t ω) m).x -
            (diagGradaGradGenTraj useCapBranch X γ₀ ρ β Ginf Dinf x₀
              (fun t ↦ g t ω) (m + 1)).x) i) :=
        fun i ↦ (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).comp_stronglyMeasurable
          (hx_s.sub hx_next)
      have hpi_meas : @Measurable Ω₀ (Fin d → ℝ) (ℱ (m + 1)) _ (fun ω (i : Fin d) ↦
          diagGradaGradA useCapBranch X γ₀ ρ β Ginf Dinf x₀ (fun t ↦ g t ω) m i *
            ((diagGradaGradGenTraj useCapBranch X γ₀ ρ β Ginf Dinf x₀ (fun t ↦ g t ω) m).x -
              (diagGradaGradGenTraj useCapBranch X γ₀ ρ β Ginf Dinf x₀
                (fun t ↦ g t ω) (m + 1)).x) i) :=
        @measurable_pi_iff Ω₀ (Fin d) (fun _ ↦ ℝ) (ℱ (m + 1)) _ _ |>.mpr fun i ↦
          (hA_next i).measurable.mul (hdiff_coord i).measurable
      have hpi : StronglyMeasurable[ℱ (m + 1)] (fun ω (i : Fin d) ↦
          diagGradaGradA useCapBranch X γ₀ ρ β Ginf Dinf x₀ (fun t ↦ g t ω) m i *
            ((diagGradaGradGenTraj useCapBranch X γ₀ ρ β Ginf Dinf x₀ (fun t ↦ g t ω) m).x -
              (diagGradaGradGenTraj useCapBranch X γ₀ ρ β Ginf Dinf x₀
                (fun t ↦ g t ω) (m + 1)).x) i) :=
        Measurable.stronglyMeasurable hpi_meas
      exact (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).comp_stronglyMeasurable hpi
    exact ⟨hα_next, hγ_next, hz_next, hx_next, hm_next⟩

/-- General `O(1 / √n)` convergence bound parameterized by any accumulator growth factor
`C_α ≥ 0` satisfying `α_{i,n+1} ≤ C_α (n + 1) G_∞²`. -/
theorem main_convergence_bound_of_alpha_le
    {Ω₀ : Type*} {mΩ : MeasurableSpace Ω₀} {μ : Measure Ω₀} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ mΩ} {d : ℕ}
    {Ω : Fin d → Set ℝ} (hne : ∀ i, (Ω i).Nonempty) (hclosed : ∀ i, IsClosed (Ω i))
    (hconv : ∀ i, Convex ℝ (Ω i))
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hconv_f : ConvexOn ℝ Set.univ f)
    {γ₀ ρ β Dinf Ginf : ℝ} (hγ₀ : 0 < γ₀) (hγD : γ₀ ≤ Dinf) (hρ : 0 < ρ) (hG : 0 < Ginf)
    (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    {x₀ xStar : EuclideanSpace ℝ (Fin d)}
    (hx₀ : x₀ ∈ Optimization.productSet Ω) (hxStar : xStar ∈ Optimization.productSet Ω)
    (hX_bound : ∀ x ∈ Optimization.productSet Ω, ∀ i : Fin d, |x i - xStar i| ≤ Dinf)
    (hf_min : ∀ x ∈ Optimization.productSet Ω, f xStar ≤ f x)
    (g : ℕ → Ω₀ → EuclideanSpace ℝ (Fin d))
    (hg_meas : ∀ k, StronglyMeasurable[ℱ (k + 1)] (g k))
    (hg_bound : ∀ k ω, ∀ i : Fin d, |g k ω i| ≤ Ginf)
    (hunbiased : ∀ k, ∀ᵐ ω ∂μ, μ[g k | ℱ k] ω ∈ Optimization.hilbertSubdiff f
      ((diagGradaGradTraj (Optimization.productSet Ω) γ₀ ρ β Ginf Dinf x₀
        (fun t ↦ g t ω) k).x))
    (n : ℕ) {C_α : ℝ} (hC_α_nn : 0 ≤ C_α)
    (hα_bound : ∀ ω, ∀ i : Fin d,
      (diagGradaGradTraj (Optimization.productSet Ω) γ₀ ρ β Ginf Dinf x₀
        (fun t ↦ g t ω) (n + 1)).alpha i ≤ C_α * ((n : ℝ) + 1) * Ginf ^ 2) :
    let X := Optimization.productSet Ω
    let traj := fun ω ↦ diagGradaGradTraj X γ₀ ρ β Ginf Dinf x₀ (fun t ↦ g t ω)
    let xBar := fun ω ↦ ergodicIterate (fun k ↦ (traj ω k).x) n
    let constFactor :=
      (Dinf ^ 2 / 2 + Real.sqrt (2 + ρ) * Dinf ^ 2) * Real.sqrt C_α +
        Real.sqrt (2 + ρ) * Dinf ^ 2
    ∫ ω, (f (xBar ω) - f xStar) ∂μ ≤
      (1 / (2 * ((n : ℝ) + 1))) * (2 * β / (1 - β) + ρ) * (f x₀ - f xStar) +
        constFactor * ((d : ℝ) * Ginf / (γ₀ * Real.sqrt ((n : ℝ) + 1))) := by
  dsimp only
  set X := Optimization.productSet Ω
  set traj : Ω₀ → ℕ → DiagGradaGradState d :=
    fun ω ↦ diagGradaGradTraj X γ₀ ρ β Ginf Dinf x₀ (fun t ↦ g t ω)
  set A : ℕ → Ω₀ → Fin d → ℝ :=
    fun k ω ↦ if k = 0 then fun _ ↦ 1 else
      diagGradaGradA false X γ₀ ρ β Ginf Dinf x₀ (fun t ↦ g t ω) (k - 1)
  set z : ℕ → Ω₀ → EuclideanSpace ℝ (Fin d) := fun k ω ↦ (traj ω k).z
  set x : ℕ → Ω₀ → EuclideanSpace ℝ (Fin d) := fun k ω ↦ (traj ω k).x
  set m : ℕ → Ω₀ → EuclideanSpace ℝ (Fin d) := fun k ω ↦ (traj ω k).m
  have hX_ne : X.Nonempty := Optimization.nonempty_productSet_iff.mpr hne
  have hX_closed : IsClosed X := Optimization.isClosed_productSet hclosed
  have hX_conv : Convex ℝ X := Optimization.convex_productSet hconv
  have hD_nn : 0 ≤ Dinf := hγ₀.le.trans hγD
  have h1β_pos : 0 < 1 - β := sub_pos.mpr hβ1
  have hf_cont : Continuous f := continuousOn_univ.mp (hconv_f.continuousOn isOpen_univ)
  have hX_bdd : Bornology.IsBounded X := by
    rw [Metric.isBounded_iff_subset_closedBall xStar]
    refine ⟨Real.sqrt d * Dinf, fun v hv ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_eq_norm, PiLp.norm_eq_of_L2]
    have hsum : ∑ i : Fin d, ‖v i - xStar i‖ ^ 2 ≤ d * Dinf ^ 2 := by
      have h1 : ∑ i : Fin d, ‖v i - xStar i‖ ^ 2 ≤ ∑ _i : Fin d, Dinf ^ 2 :=
        Finset.sum_le_sum fun i _ ↦ by
          rw [Real.norm_eq_abs]
          exact sq_le_sq.mpr (by simpa [abs_of_nonneg hD_nn] using hX_bound v hv i)
      simpa using h1
    calc Real.sqrt (∑ i : Fin d, ‖v i - xStar i‖ ^ 2)
        ≤ Real.sqrt (d * Dinf ^ 2) := Real.sqrt_le_sqrt hsum
      _ = Real.sqrt d * Dinf := by
          rw [Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq hD_nn]
  have hX_compact : IsCompact X := Metric.isCompact_of_isClosed_isBounded hX_closed hX_bdd
  have hf_bdd : ∃ Mf : ℝ, ∀ v ∈ X, f v ≤ Mf := by
    obtain ⟨Mf, hMf⟩ := (hX_compact.image_of_continuousOn hf_cont.continuousOn).bddAbove
    exact ⟨Mf, fun v hv ↦ hMf ⟨v, hv, rfl⟩⟩
  obtain ⟨Mf, hMf⟩ := hf_bdd
  have hmeas : ∀ k, (∀ i, StronglyMeasurable[ℱ k] (fun ω ↦ (traj ω k).alpha i)) ∧
      (∀ i, StronglyMeasurable[ℱ k] (fun ω ↦ (traj ω k).gamma i)) ∧
      StronglyMeasurable[ℱ k] (z k) ∧ StronglyMeasurable[ℱ k] (x k) ∧
      StronglyMeasurable[ℱ k] (m k) :=
    fun k ↦ diagGradaGrad_stronglyMeasurable false X γ₀ ρ β Ginf Dinf x₀ g hg_meas k
  have hA_meas : ∀ k, StronglyMeasurable[ℱ k] (A k) := by
    intro k
    by_cases hk0 : k = 0
    · subst hk0; simp only [A, ↓reduceIte]; exact stronglyMeasurable_const
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
      simp only [A, Nat.succ_ne_zero, ↓reduceIte]
      have hpi_meas : @Measurable Ω₀ (Fin d → ℝ) (ℱ (j + 1)) _
          (fun ω i ↦ Real.sqrt ((traj ω (j + 1)).alpha i) / (traj ω (j + 1)).gamma i) := by
        refine @measurable_pi_iff Ω₀ (Fin d) (fun _ ↦ ℝ) (ℱ (j + 1)) _ _ |>.mpr fun i ↦ ?_
        have hγ_inv_m : @Measurable Ω₀ ℝ (ℱ (j + 1)) _ (fun ω ↦ ((traj ω (j + 1)).gamma i)⁻¹) :=
          Measurable.inv ((hmeas (j + 1)).2.1 i).measurable
        have h1 : StronglyMeasurable[ℱ (j + 1)] (fun ω ↦
            Real.sqrt ((traj ω (j + 1)).alpha i) * ((traj ω (j + 1)).gamma i)⁻¹) :=
          (Real.continuous_sqrt.comp_stronglyMeasurable ((hmeas (j + 1)).1 i)).mul
            hγ_inv_m.stronglyMeasurable
        convert h1.measurable using 1
        ext ω
        simp [div_eq_mul_inv]
      exact Measurable.stronglyMeasurable hpi_meas
  have hA_pos : ∀ k ω i, 0 < A k ω i := by
    intro k ω i
    by_cases hk0 : k = 0
    · subst hk0; simp [A]
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
      simp only [A, Nat.succ_ne_zero, ↓reduceIte]
      exact diagGradaGrad_A_pos false X β hγ₀ hγD hρ hG x₀ (fun t ↦ g t ω) j i
  have hA_upper : ∀ k : ℕ, ∃ CA : ℝ, ∀ ω i, A k ω i ≤ CA := by
    intro k
    by_cases hk0 : k = 0
    · subst hk0; exact ⟨1, fun _ _ ↦ by simp [A]⟩
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
      set C_m := 1 + ρ * ((1 + β * ρ / 2) / (1 - β))
      refine ⟨Real.sqrt (C_m * (j + 1)) * Ginf / γ₀, fun ω i ↦ ?_⟩
      simp only [A, Nat.succ_ne_zero, ↓reduceIte]
      have hα_le := diagGradaGrad_alpha_le_of_not_cap hne hclosed hconv hγ₀ hγD hρ hG
        hβ0 hβ1 hx₀ (fun t ↦ g t ω) j i (fun t _ ↦ hg_bound t ω i)
      have hC_nn : 0 ≤ C_m * (j + 1) := by positivity
      have hsq_le : Real.sqrt ((traj ω (j + 1)).alpha i) ≤ Real.sqrt (C_m * (j + 1)) * Ginf := by
        calc Real.sqrt ((traj ω (j + 1)).alpha i)
            ≤ Real.sqrt (C_m * (j + 1) * Ginf ^ 2) := Real.sqrt_le_sqrt hα_le
          _ = Real.sqrt (C_m * (j + 1)) * Ginf := by
              rw [Real.sqrt_mul hC_nn, Real.sqrt_sq hG.le]
      have hγ_ge : γ₀ ≤ (traj ω (j + 1)).gamma i :=
        (diagGradaGrad_gamma_pos_and_le_Dinf false X β hγ₀ hγD hρ hG x₀
          (fun t ↦ g t ω) (j + 1) i).1
      have h1 : Real.sqrt ((traj ω (j + 1)).alpha i) / (traj ω (j + 1)).gamma i ≤
          Real.sqrt ((traj ω (j + 1)).alpha i) / γ₀ :=
        div_le_div_of_nonneg_left (Real.sqrt_nonneg _) hγ₀ hγ_ge
      have h2 : Real.sqrt ((traj ω (j + 1)).alpha i) / γ₀ ≤
          Real.sqrt (C_m * (j + 1)) * Ginf / γ₀ :=
        div_le_div_of_nonneg_right hsq_le hγ₀.le
      exact h1.trans h2
  have hA_lower : ∀ k ω i, min 1 (Ginf / Dinf) ≤ A k ω i := by
    intro k ω i
    by_cases hk0 : k = 0
    · subst hk0; simp [A]
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
      simp only [A, Nat.succ_ne_zero, ↓reduceIte]
      have hG_le : Ginf ≤ Real.sqrt ((traj ω (j + 1)).alpha i) :=
        Real.le_sqrt_of_sq_le
          (diagGradaGrad_Ginf_sq_le_alpha_succ false X γ₀ ρ β Ginf Dinf x₀
            (fun t ↦ g t ω) j i)
      have hγ_le : (traj ω (j + 1)).gamma i ≤ Dinf :=
        (diagGradaGrad_gamma_pos_and_le_Dinf false X β hγ₀ hγD hρ hG x₀
          (fun t ↦ g t ω) (j + 1) i).2.1
      have hγ_pos : 0 < (traj ω (j + 1)).gamma i :=
        hγ₀.trans_le (diagGradaGrad_gamma_pos_and_le_Dinf false X β hγ₀ hγD hρ hG x₀
          (fun t ↦ g t ω) (j + 1) i).1
      have hdiv : Ginf / Dinf ≤ Real.sqrt ((traj ω (j + 1)).alpha i) / (traj ω (j + 1)).gamma i :=
        div_le_div₀ (Real.sqrt_nonneg _) hG_le hγ_pos hγ_le
      exact (min_le_right _ _).trans hdiv
  have hz_mem : ∀ k ω, z k ω ∈ X := fun k ω ↦
    diagGradaGrad_z_mem false hX_ne hX_closed hX_conv γ₀ ρ hβ0 hβ1 Ginf Dinf hx₀
      (fun t ↦ g t ω) k
  have hx_mem : ∀ k ω, x k ω ∈ X := fun k ω ↦
    diagGradaGrad_x_mem false hX_ne hX_closed hX_conv γ₀ ρ hβ0 hβ1 Ginf Dinf hx₀
      (fun t ↦ g t ω) k
  have hg_int : ∀ k, Integrable (g k) μ := by
    intro k
    refine Integrable.of_bound ((hg_meas k).mono (ℱ.le (k + 1))).aestronglyMeasurable
      (Real.sqrt d * Ginf) (ae_of_all _ fun ω ↦ ?_)
    rw [PiLp.norm_eq_of_L2]
    have hsum : ∑ i : Fin d, ‖g k ω i‖ ^ 2 ≤ d * Ginf ^ 2 := by
      have h1 : ∑ i : Fin d, ‖g k ω i‖ ^ 2 ≤ ∑ _i : Fin d, Ginf ^ 2 :=
        Finset.sum_le_sum fun i _ ↦ by
          rw [Real.norm_eq_abs]
          exact sq_le_sq.mpr (by simpa [abs_of_pos hG] using hg_bound k ω i)
      simpa using h1
    calc Real.sqrt (∑ i : Fin d, ‖g k ω i‖ ^ 2)
        ≤ Real.sqrt (d * Ginf ^ 2) := Real.sqrt_le_sqrt hsum
      _ = Real.sqrt d * Ginf := by
          rw [Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq hG.le]
  have hinner_z_int : ∀ k, Integrable (fun ω ↦ ⟪g k ω, z k ω - xStar⟫_ℝ) μ := by
    intro k
    have hm_sm : StronglyMeasurable[ℱ (k + 1)] (fun ω ↦ ⟪g k ω, z k ω - xStar⟫_ℝ) :=
      (hg_meas k).inner (((hmeas k).2.2.1.mono (ℱ.mono (Nat.le_succ k))).sub
        stronglyMeasurable_const)
    refine Integrable.of_bound (hm_sm.mono (ℱ.le (k + 1))).aestronglyMeasurable
      ((Real.sqrt d * Ginf) * (Real.sqrt d * Dinf)) (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_eq_abs]
    have h1 := abs_real_inner_le_norm (g k ω) (z k ω - xStar)
    have hg_n : ‖g k ω‖ ≤ Real.sqrt d * Ginf := by
      rw [PiLp.norm_eq_of_L2]
      have hsum : ∑ i : Fin d, ‖g k ω i‖ ^ 2 ≤ d * Ginf ^ 2 := by
        have hs : ∑ i : Fin d, ‖g k ω i‖ ^ 2 ≤ ∑ _i : Fin d, Ginf ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ by
            rw [Real.norm_eq_abs]
            exact sq_le_sq.mpr (by simpa [abs_of_pos hG] using hg_bound k ω i)
        simpa using hs
      calc Real.sqrt (∑ i : Fin d, ‖g k ω i‖ ^ 2)
          ≤ Real.sqrt (d * Ginf ^ 2) := Real.sqrt_le_sqrt hsum
        _ = Real.sqrt d * Ginf := by
            rw [Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq hG.le]
    have hz_n : ‖z k ω - xStar‖ ≤ Real.sqrt d * Dinf := by
      rw [PiLp.norm_eq_of_L2]
      have hsum : ∑ i : Fin d, ‖z k ω i - xStar i‖ ^ 2 ≤ d * Dinf ^ 2 := by
        have hs : ∑ i : Fin d, ‖z k ω i - xStar i‖ ^ 2 ≤ ∑ _i : Fin d, Dinf ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ by
            rw [Real.norm_eq_abs]
            exact sq_le_sq.mpr (by simpa [abs_of_nonneg hD_nn] using hX_bound _ (hz_mem k ω) i)
        simpa using hs
      calc Real.sqrt (∑ i : Fin d, ‖z k ω i - xStar i‖ ^ 2)
          ≤ Real.sqrt (d * Dinf ^ 2) := Real.sqrt_le_sqrt hsum
        _ = Real.sqrt d * Dinf := by
            rw [Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq hD_nn]
    exact h1.trans (mul_le_mul hg_n hz_n (norm_nonneg _) (by positivity))
  have hinner_m_int : ∀ k, Integrable (fun ω ↦ diagInner (diagInv (A k ω)) (g k ω) (m k ω)) μ := by
    intro k
    have hsm : StronglyMeasurable[ℱ (k + 1)]
        (fun ω ↦ diagInner (diagInv (A k ω)) (g k ω) (m k ω)) := by
      simp only [diagInner_def, diagInv_apply]
      have hsum : StronglyMeasurable[ℱ (k + 1)]
          (∑ i ∈ Finset.univ, fun ω ↦ (A k ω i)⁻¹ * g k ω i * m k ω i) := by
        refine Finset.stronglyMeasurable_sum (m := ℱ (k + 1)) Finset.univ fun i _ ↦ ?_
        have hAi : StronglyMeasurable[ℱ (k + 1)] (fun ω ↦ A k ω i) :=
          ((continuous_apply i).comp_stronglyMeasurable (hA_meas k)).mono (ℱ.mono (Nat.le_succ k))
        have hAi_inv_m : @Measurable Ω₀ ℝ (ℱ (k + 1)) _ (fun ω ↦ (A k ω i)⁻¹) :=
          Measurable.inv hAi.measurable
        have hgi : StronglyMeasurable[ℱ (k + 1)] (fun ω ↦ g k ω i) :=
          (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).comp_stronglyMeasurable (hg_meas k)
        have hmi : StronglyMeasurable[ℱ (k + 1)] (fun ω ↦ m k ω i) :=
          ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).comp_stronglyMeasurable
            (hmeas k).2.2.2.2).mono (ℱ.mono (Nat.le_succ k))
        exact (hAi_inv_m.stronglyMeasurable.mul hgi).mul hmi
      convert hsum using 1
      ext ω
      simp only [Finset.sum_apply]
    obtain ⟨CA_k, hCA_k⟩ := hA_upper k
    set cmin := min 1 (Ginf / Dinf)
    have hcmin_pos : 0 < cmin := lt_min zero_lt_one (div_pos hG (hγ₀.trans_le hγD))
    refine Integrable.of_bound (hsm.mono (ℱ.le (k + 1))).aestronglyMeasurable
      (d * (cmin⁻¹ * Ginf * (Real.sqrt (CA_k * 1) + 1 + ((1 + β * ρ / 2) / (1 - β)) * Ginf)))
      (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_eq_abs, diagInner_def]
    calc |∑ i : Fin d, diagInv (A k ω) i * g k ω i * m k ω i|
        ≤ ∑ i : Fin d, |diagInv (A k ω) i * g k ω i * m k ω i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin d,
          cmin⁻¹ * Ginf * (Real.sqrt (CA_k * 1) + 1 + ((1 + β * ρ / 2) / (1 - β)) * Ginf) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [abs_mul, abs_mul, diagInv_apply, abs_inv, abs_of_pos (hA_pos k ω i)]
          have hinv_le : (A k ω i)⁻¹ ≤ cmin⁻¹ := inv_anti₀ hcmin_pos (hA_lower k ω i)
          have hm_le : |m k ω i| ≤
              Real.sqrt (CA_k * 1) + 1 + ((1 + β * ρ / 2) / (1 - β)) * Ginf := by
            by_cases hk0 : k = 0
            · subst hk0
              have hm0 : m 0 ω i = 0 := by simp [m, traj]
              rw [hm0, abs_zero]
              positivity
            · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
              have hm_b := diagGradaGrad_abs_m_le_of_not_cap hne hclosed hconv hγ₀ hγD hρ hG
                hβ0 hβ1 hx₀ (fun t ↦ g t ω) j i (fun t _ ↦ hg_bound t ω i)
              have hnn : 0 ≤ Real.sqrt (CA_k * 1) + 1 := by positivity
              exact hm_b.trans (by linarith)
          exact mul_le_mul (mul_le_mul hinv_le (hg_bound k ω i) (abs_nonneg _)
            (inv_nonneg.mpr hcmin_pos.le)) hm_le (abs_nonneg _) (by positivity)
      _ = d * (cmin⁻¹ * Ginf *
            (Real.sqrt (CA_k * 1) + 1 + ((1 + β * ρ / 2) / (1 - β)) * Ginf)) := by
          simp
  have hnorm_z_int : ∀ k₁ k₂, Integrable (fun ω ↦ diagNormSq (A k₁ ω) (z k₂ ω - xStar)) μ := by
    intro k₁ k₂
    have hsm : StronglyMeasurable[ℱ (max k₁ k₂)]
        (fun ω ↦ diagNormSq (A k₁ ω) (z k₂ ω - xStar)) := by
      simp only [diagNormSq_def]
      have hsum : StronglyMeasurable[ℱ (max k₁ k₂)]
          (∑ i ∈ Finset.univ, fun ω ↦ A k₁ ω i * (z k₂ ω i - xStar i) ^ 2) := by
        refine Finset.stronglyMeasurable_sum (m := ℱ (max k₁ k₂)) Finset.univ fun i _ ↦ ?_
        have hAi : StronglyMeasurable[ℱ (max k₁ k₂)] (fun ω ↦ A k₁ ω i) :=
          ((continuous_apply i).comp_stronglyMeasurable (hA_meas k₁)).mono
            (ℱ.mono (le_max_left k₁ k₂))
        have hzi : StronglyMeasurable[ℱ (max k₁ k₂)] (fun ω ↦ (z k₂ ω - xStar) i) :=
          ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).comp_stronglyMeasurable
            ((hmeas k₂).2.2.1.sub stronglyMeasurable_const)).mono (ℱ.mono (le_max_right k₁ k₂))
        exact hAi.mul (hzi.pow 2)
      convert hsum using 1
      ext ω
      simp only [Finset.sum_apply, PiLp.sub_apply]
    obtain ⟨CA, hCA⟩ := hA_upper k₁
    have hCA_nn : 0 ≤ max CA 0 := le_max_right _ _
    refine Integrable.of_bound (hsm.mono (ℱ.le (max k₁ k₂))).aestronglyMeasurable
      (d * (max CA 0 * Dinf ^ 2)) (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_eq_abs, diagNormSq_def]
    calc |∑ i : Fin d, A k₁ ω i * (z k₂ ω i - xStar i) ^ 2|
        ≤ ∑ i : Fin d, |A k₁ ω i * (z k₂ ω i - xStar i) ^ 2| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin d, max CA 0 * Dinf ^ 2 := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [abs_mul, abs_of_pos (hA_pos k₁ ω i), abs_sq]
          exact mul_le_mul ((hCA ω i).trans (le_max_left _ _))
            (sq_le_sq.mpr (by simpa [abs_of_nonneg hD_nn] using hX_bound _ (hz_mem k₂ ω) i))
            (sq_nonneg _) hCA_nn
      _ = d * (max CA 0 * Dinf ^ 2) := by simp
  have hnorm_g_int : ∀ k, Integrable (fun ω ↦ diagNormSq (diagInv (A (k + 1) ω)) (g k ω)) μ := by
    intro k
    have hsm : StronglyMeasurable[ℱ (k + 1)]
        (fun ω ↦ diagNormSq (diagInv (A (k + 1) ω)) (g k ω)) := by
      simp only [diagNormSq_def, diagInv_apply]
      have hsum : StronglyMeasurable[ℱ (k + 1)]
          (∑ i ∈ Finset.univ, fun ω ↦ (A (k + 1) ω i)⁻¹ * g k ω i ^ 2) := by
        refine Finset.stronglyMeasurable_sum (m := ℱ (k + 1)) Finset.univ fun i _ ↦ ?_
        have hAi : StronglyMeasurable[ℱ (k + 1)] (fun ω ↦ A (k + 1) ω i) :=
          (continuous_apply i).comp_stronglyMeasurable (hA_meas (k + 1))
        have hAi_inv_m : @Measurable Ω₀ ℝ (ℱ (k + 1)) _ (fun ω ↦ (A (k + 1) ω i)⁻¹) :=
          Measurable.inv hAi.measurable
        have hgi : StronglyMeasurable[ℱ (k + 1)] (fun ω ↦ g k ω i) :=
          (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).comp_stronglyMeasurable (hg_meas k)
        exact hAi_inv_m.stronglyMeasurable.mul (hgi.pow 2)
      convert hsum using 1
      ext ω
      simp only [Finset.sum_apply]
    set cmin := min 1 (Ginf / Dinf)
    have hcmin_pos : 0 < cmin := lt_min zero_lt_one (div_pos hG (hγ₀.trans_le hγD))
    refine Integrable.of_bound (hsm.mono (ℱ.le (k + 1))).aestronglyMeasurable
      (d * (cmin⁻¹ * Ginf ^ 2)) (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_eq_abs, diagNormSq_def]
    calc |∑ i : Fin d, diagInv (A (k + 1) ω) i * g k ω i ^ 2|
        ≤ ∑ i : Fin d, |diagInv (A (k + 1) ω) i * g k ω i ^ 2| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin d, cmin⁻¹ * Ginf ^ 2 := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [abs_mul, diagInv_apply, abs_inv, abs_of_pos (hA_pos (k + 1) ω i), abs_sq]
          exact mul_le_mul (inv_anti₀ hcmin_pos (hA_lower (k + 1) ω i))
            (sq_le_sq.mpr (by simpa [abs_of_pos hG] using hg_bound k ω i))
            (sq_nonneg _) (inv_nonneg.mpr hcmin_pos.le)
      _ = d * (cmin⁻¹ * Ginf ^ 2) := by simp
  have hf_int : ∀ k, Integrable (fun ω ↦ f (x k ω) - f xStar) μ := by
    intro k
    have hsm : StronglyMeasurable[ℱ k] (fun ω ↦ f (x k ω) - f xStar) :=
      (hf_cont.comp_stronglyMeasurable (hmeas k).2.2.2.1).sub stronglyMeasurable_const
    refine Integrable.of_bound (hsm.mono (ℱ.le k)).aestronglyMeasurable
      (Mf - f xStar) (ae_of_all _ fun ω ↦ ?_)
    have h1 : 0 ≤ f (x k ω) - f xStar := sub_nonneg.mpr (hf_min _ (hx_mem k ω))
    have h2 : f (x k ω) - f xStar ≤ Mf - f xStar := sub_le_sub_right (hMf _ (hx_mem k ω)) _
    rw [Real.norm_eq_abs, abs_of_nonneg h1]
    exact h2
  have htele := telescoped_bound_projected hne hclosed hconv A z x g m
    hβ0 hβ1 hρ.le hxStar n hA_pos
    (fun k ω ↦ by
      simp only [z, traj, A, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      exact diagGradaGrad_z_succ false X γ₀ ρ β Ginf Dinf x₀ (fun t ↦ g t ω) k)
    (fun _ ↦ rfl)
    (fun k ω ↦ diagGradaGrad_x_succ false X γ₀ ρ β Ginf Dinf x₀ (fun t ↦ g t ω) k)
    (fun _ ↦ rfl)
    (fun k ω ↦ by
      have hm := diagGradaGrad_m_succ false X γ₀ ρ β Ginf Dinf x₀ (fun t ↦ g t ω) k
      ext i
      have hmi : (traj ω (k + 1)).m i =
          diagGradaGradA false X γ₀ ρ β Ginf Dinf x₀ (fun t ↦ g t ω) k i *
            ((traj ω k).x i - (traj ω (k + 1)).x i) := by
        simpa [diagMul_apply] using congr_arg (fun v : EuclideanSpace ℝ (Fin d) ↦ v i) hm
      have hAi_ne : A (k + 1) ω i ≠ 0 := (hA_pos (k + 1) ω i).ne'
      have hAi_ne' : diagGradaGradA false X γ₀ ρ β Ginf Dinf x₀ (fun t ↦ g t ω) k i ≠ 0 := by
        simpa only [A, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel] using hAi_ne
      dsimp only [m, x, traj]
      simp only [A, Nat.succ_ne_zero, ↓reduceIte, diagMul_apply, diagInv_apply, PiLp.sub_apply]
      rw [Nat.add_sub_cancel, hmi]
      field_simp [hAi_ne']
      rfl)
    (fun k _ ↦ (hmeas k).2.2.2.1)
    (fun k _ ↦ hg_int k)
    (fun k _ ↦ hinner_z_int k)
    (fun k _ ↦ hinner_m_int k)
    (fun k _ ↦ hnorm_z_int (k + 1) k)
    (fun k _ ↦ hnorm_z_int k k)
    (fun k _ ↦ hnorm_g_int k)
    (fun k _ ↦ hf_int k)
    (fun k _ ω ↦ hf_min _ (hx_mem k ω))
    (fun k _ ↦ hunbiased k)
  set q : ℝ := 2 * Real.sqrt (2 + ρ) * Dinf ^ 2
  have hpath_bound : ∀ ω,
      (diagNormSq (A 1 ω) (z 0 ω - xStar) +
        ∑ k ∈ Finset.Icc 1 n,
          diagNormSq (fun i ↦ A (k + 1) ω i - A k ω i) (z k ω - xStar)) +
      ∑ k ∈ Finset.range (n + 1),
        (diagNormSq (diagInv (A (k + 1) ω)) (g k ω) -
          ρ * diagInner (diagInv (A k ω)) (g k ω) (m k ω)) ≤
      2 * ((Dinf ^ 2 / 2 + Real.sqrt (2 + ρ) * Dinf ^ 2) * Real.sqrt C_α +
        Real.sqrt (2 + ρ) * Dinf ^ 2) * ((d : ℝ) * Ginf / γ₀) *
        Real.sqrt ((n : ℝ) + 1) := by
    intro ω
    have hit := iterate_bound_pathwise false hX_ne hX_closed hX_conv hγ₀ hγD hρ hG
      hβ0 hβ1 hx₀ hX_bound (fun t ↦ g t ω) n
    have hge := gradient_error_sum_bound hne hclosed hconv hγ₀ hγD hρ hG
      hβ0 hβ1 hx₀ (fun t ↦ g t ω) n (fun t _ i ↦ hg_bound t ω i)
    have hA0_sum : ∑ i : Fin d,
        diagGradaGradA false X γ₀ ρ β Ginf Dinf x₀ (fun t ↦ g t ω) 0 i =
        (d : ℝ) * Ginf / γ₀ := by
      have h1 : ∀ i : Fin d,
          diagGradaGradA false X γ₀ ρ β Ginf Dinf x₀ (fun t ↦ g t ω) 0 i = Ginf / γ₀ := by
        intro i
        have hdef : diagGradaGradA false X γ₀ ρ β Ginf Dinf x₀ (fun t ↦ g t ω) 0 i =
            Real.sqrt ((traj ω 1).alpha i) / (traj ω 1).gamma i := rfl
        rw [hdef, diagGradaGrad_alpha_one, diagGradaGrad_gamma_one, Real.sqrt_sq hG.le]
      simp [Finset.sum_congr rfl fun i _ ↦ h1 i, mul_div_assoc]
    have hsqrt_sum : ∑ i : Fin d, Real.sqrt ((traj ω (n + 1)).alpha i) ≤
        (d : ℝ) * Real.sqrt C_α * Ginf * Real.sqrt ((n : ℝ) + 1) := by
      have h1 : ∀ i : Fin d, Real.sqrt ((traj ω (n + 1)).alpha i) ≤
          Real.sqrt C_α * Ginf * Real.sqrt ((n : ℝ) + 1) := by
        intro i
        have hα_le := hα_bound ω i
        calc Real.sqrt ((traj ω (n + 1)).alpha i)
            ≤ Real.sqrt (C_α * ((n : ℝ) + 1) * Ginf ^ 2) := Real.sqrt_le_sqrt hα_le
          _ = Real.sqrt C_α * Ginf * Real.sqrt ((n : ℝ) + 1) := by
              rw [Real.sqrt_mul (by positivity), Real.sqrt_mul hC_α_nn, Real.sqrt_sq hG.le]
              ring
      calc ∑ i : Fin d, Real.sqrt ((traj ω (n + 1)).alpha i)
          ≤ ∑ _i : Fin d, Real.sqrt C_α * Ginf * Real.sqrt ((n : ℝ) + 1) :=
            Finset.sum_le_sum fun i _ ↦ h1 i
        _ = (d : ℝ) * Real.sqrt C_α * Ginf * Real.sqrt ((n : ℝ) + 1) := by
            simp [mul_assoc]
    have hsq_n_ge : 1 ≤ Real.sqrt ((n : ℝ) + 1) :=
      Real.one_le_sqrt.mpr (le_add_of_nonneg_left (Nat.cast_nonneg n))
    have hcoeff_nn : 0 ≤ Dinf ^ 2 / γ₀ + q / γ₀ := by positivity
    have hcomb1 : (Dinf ^ 2 / γ₀ + q / γ₀) * ∑ i : Fin d, Real.sqrt ((traj ω (n + 1)).alpha i) ≤
        (Dinf ^ 2 / γ₀ + q / γ₀) * ((d : ℝ) * Real.sqrt C_α * Ginf * Real.sqrt ((n : ℝ) + 1)) :=
      mul_le_mul_of_nonneg_left hsqrt_sum hcoeff_nn
    have hcomb2 : q * ((d : ℝ) * Ginf / γ₀) ≤
        q * ((d : ℝ) * Ginf / γ₀) * Real.sqrt ((n : ℝ) + 1) :=
      le_mul_of_one_le_right (by positivity) hsq_n_ge
    have hit' : diagNormSq (A 1 ω) (z 0 ω - xStar) +
        ∑ k ∈ Finset.Icc 1 n,
          diagNormSq (fun i ↦ A (k + 1) ω i - A k ω i) (z k ω - xStar) ≤
        (Dinf ^ 2 / γ₀) * ∑ i : Fin d, Real.sqrt ((traj ω (n + 1)).alpha i) := by
      convert hit using 1
      congr 1
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk0 : k ≠ 0 := Nat.ne_of_gt (Finset.mem_Icc.mp hk).1
      simp [hk0, A, z, traj, diagGradaGradTraj_def]
    have hge' : ∑ k ∈ Finset.range (n + 1),
        (diagNormSq (diagInv (A (k + 1) ω)) (g k ω) -
          ρ * diagInner (diagInv (A k ω)) (g k ω) (m k ω)) ≤
        q * ((d : ℝ) * Ginf / γ₀) +
          (q / γ₀) * ∑ i : Fin d, Real.sqrt ((traj ω (n + 1)).alpha i) := by
      simpa only [A, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, hA0_sum, m, traj, X, q]
        using hge
    calc (diagNormSq (A 1 ω) (z 0 ω - xStar) +
          ∑ k ∈ Finset.Icc 1 n,
            diagNormSq (fun i ↦ A (k + 1) ω i - A k ω i) (z k ω - xStar)) +
          ∑ k ∈ Finset.range (n + 1),
            (diagNormSq (diagInv (A (k + 1) ω)) (g k ω) -
              ρ * diagInner (diagInv (A k ω)) (g k ω) (m k ω))
        ≤ (Dinf ^ 2 / γ₀ + q / γ₀) * ∑ i : Fin d, Real.sqrt ((traj ω (n + 1)).alpha i) +
            q * ((d : ℝ) * Ginf / γ₀) := by linarith
      _ ≤ (Dinf ^ 2 / γ₀ + q / γ₀) * ((d : ℝ) * Real.sqrt C_α * Ginf * Real.sqrt ((n : ℝ) + 1)) +
            q * ((d : ℝ) * Ginf / γ₀) * Real.sqrt ((n : ℝ) + 1) := by linarith
      _ = 2 * ((Dinf ^ 2 / 2 + Real.sqrt (2 + ρ) * Dinf ^ 2) * Real.sqrt C_α +
            Real.sqrt (2 + ρ) * Dinf ^ 2) * ((d : ℝ) * Ginf / γ₀) *
            Real.sqrt ((n : ℝ) + 1) := by
          dsimp only [q]
          ring
  have hint_lhs1 : Integrable (fun ω ↦
      diagNormSq (A 1 ω) (z 0 ω - xStar) +
        ∑ k ∈ Finset.Icc 1 n,
          diagNormSq (fun i ↦ A (k + 1) ω i - A k ω i) (z k ω - xStar)) μ :=
    (hnorm_z_int 1 0).add (integrable_sum_apply _ _ fun k _ ↦ by
      have heq : (fun ω ↦ diagNormSq (fun i ↦ A (k + 1) ω i - A k ω i) (z k ω - xStar)) =
          fun ω ↦ diagNormSq (A (k + 1) ω) (z k ω - xStar) -
            diagNormSq (A k ω) (z k ω - xStar) := by
        ext ω; exact diagNormSq_sub_weights (A k ω) (A (k + 1) ω) (z k ω - xStar)
      rw [heq]
      exact (hnorm_z_int (k + 1) k).sub (hnorm_z_int k k))
  have hint_lhs2 : Integrable (fun ω ↦
      ∑ k ∈ Finset.range (n + 1),
        (diagNormSq (diagInv (A (k + 1) ω)) (g k ω) -
          ρ * diagInner (diagInv (A k ω)) (g k ω) (m k ω))) μ :=
    integrable_sum_apply _ _ fun k _ ↦ (hnorm_g_int k).sub ((hinner_m_int k).const_mul ρ)
  have hint_lhs : Integrable (fun ω ↦
      (diagNormSq (A 1 ω) (z 0 ω - xStar) +
        ∑ k ∈ Finset.Icc 1 n,
          diagNormSq (fun i ↦ A (k + 1) ω i - A k ω i) (z k ω - xStar)) +
      ∑ k ∈ Finset.range (n + 1),
        (diagNormSq (diagInv (A (k + 1) ω)) (g k ω) -
          ρ * diagInner (diagInv (A k ω)) (g k ω) (m k ω))) μ :=
    hint_lhs1.add hint_lhs2
  have hint_path := integral_mono hint_lhs (integrable_const _) hpath_bound
  have hconst_int :
      ∫ _ : Ω₀, 2 * ((Dinf ^ 2 / 2 + Real.sqrt (2 + ρ) * Dinf ^ 2) * Real.sqrt C_α +
        Real.sqrt (2 + ρ) * Dinf ^ 2) * ((d : ℝ) * Ginf / γ₀) *
        Real.sqrt ((n : ℝ) + 1) ∂μ =
      2 * ((Dinf ^ 2 / 2 + Real.sqrt (2 + ρ) * Dinf ^ 2) * Real.sqrt C_α +
        Real.sqrt (2 + ρ) * Dinf ^ 2) * ((d : ℝ) * Ginf / γ₀) *
        Real.sqrt ((n : ℝ) + 1) := by simp [Measure.real]
  rw [integral_add hint_lhs1 hint_lhs2, hconst_int] at hint_path
  have hint_z_sum :
      ∫ ω, (diagNormSq (A 1 ω) (z 0 ω - xStar) +
        ∑ k ∈ Finset.Icc 1 n,
          diagNormSq (fun i ↦ A (k + 1) ω i - A k ω i) (z k ω - xStar)) ∂μ =
      ∫ ω, diagNormSq (A 1 ω) (z 0 ω - xStar) ∂μ +
        ∑ k ∈ Finset.Icc 1 n,
          ∫ ω, diagNormSq (fun i ↦ A (k + 1) ω i - A k ω i) (z k ω - xStar) ∂μ := by
    rw [integral_add (hnorm_z_int 1 0) (integrable_sum_apply _ _ fun k _ ↦ by
      have heq : (fun ω ↦ diagNormSq (fun i ↦ A (k + 1) ω i - A k ω i) (z k ω - xStar)) =
          fun ω ↦ diagNormSq (A (k + 1) ω) (z k ω - xStar) -
            diagNormSq (A k ω) (z k ω - xStar) := by
        ext ω; exact diagNormSq_sub_weights (A k ω) (A (k + 1) ω) (z k ω - xStar)
      rw [heq]
      exact (hnorm_z_int (k + 1) k).sub (hnorm_z_int k k)),
      integral_sum_apply _ _ fun k _ ↦ by
        have heq : (fun ω ↦ diagNormSq (fun i ↦ A (k + 1) ω i - A k ω i) (z k ω - xStar)) =
            fun ω ↦ diagNormSq (A (k + 1) ω) (z k ω - xStar) -
              diagNormSq (A k ω) (z k ω - xStar) := by
          ext ω; exact diagNormSq_sub_weights (A k ω) (A (k + 1) ω) (z k ω - xStar)
        rw [heq]
        exact (hnorm_z_int (k + 1) k).sub (hnorm_z_int k k)]
  have hint_g_sum :
      ∫ ω, (∑ k ∈ Finset.range (n + 1),
        (diagNormSq (diagInv (A (k + 1) ω)) (g k ω) -
          ρ * diagInner (diagInv (A k ω)) (g k ω) (m k ω))) ∂μ =
      ∑ k ∈ Finset.range (n + 1),
        ∫ ω, (diagNormSq (diagInv (A (k + 1) ω)) (g k ω) -
          ρ * diagInner (diagInv (A k ω)) (g k ω) (m k ω)) ∂μ :=
    integral_sum_apply _ _ fun k _ ↦ (hnorm_g_int k).sub ((hinner_m_int k).const_mul ρ)
  have hf0_const : ∫ ω, (f (x 0 ω) - f xStar) ∂μ = f x₀ - f xStar := by
    have hx0_eq : ∀ ω, x 0 ω = x₀ := fun _ ↦ rfl
    simp [hx0_eq]
  have hsum_f_le :
      2 * ∑ k ∈ Finset.range (n + 1), ∫ ω, (f (x k ω) - f xStar) ∂μ ≤
        (2 * β / (1 - β) + ρ) * (f x₀ - f xStar) +
          2 * ((Dinf ^ 2 / 2 + Real.sqrt (2 + ρ) * Dinf ^ 2) * Real.sqrt C_α +
            Real.sqrt (2 + ρ) * Dinf ^ 2) * ((d : ℝ) * Ginf / γ₀) *
            Real.sqrt ((n : ℝ) + 1) := by
    rw [hint_z_sum, hint_g_sum] at hint_path
    rw [hf0_const] at htele
    linarith
  have hjensen : ∀ ω, f (ergodicIterate (fun k ↦ x k ω) n) - f xStar ≤
      ((n : ℝ) + 1)⁻¹ * ∑ k ∈ Finset.range (n + 1), (f (x k ω) - f xStar) := by
    intro ω
    have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hconv_sum := ConvexOn.map_sum_le hconv_f (t := Finset.range (n + 1))
      (w := fun _ ↦ ((n : ℝ) + 1)⁻¹) (p := fun k ↦ x k ω)
      (fun _ _ ↦ by positivity)
      (by simp [hn1_pos.ne'])
      (fun _ _ ↦ Set.mem_univ _)
    have hxbar_eq :
        ∑ k ∈ Finset.range (n + 1), ((n : ℝ) + 1)⁻¹ • x k ω =
          ergodicIterate (fun k ↦ x k ω) n := by
      simp [ergodicIterate_def, Finset.smul_sum]
    rw [hxbar_eq] at hconv_sum
    simp only [smul_eq_mul] at hconv_sum
    have hconst_sum : ∑ _k ∈ Finset.range (n + 1), ((n : ℝ) + 1)⁻¹ * f xStar = f xStar := by
      simp [hn1_pos.ne']
    calc f (ergodicIterate (fun k ↦ x k ω) n) - f xStar
        ≤ (∑ k ∈ Finset.range (n + 1), ((n : ℝ) + 1)⁻¹ * f (x k ω)) -
            ∑ _k ∈ Finset.range (n + 1), ((n : ℝ) + 1)⁻¹ * f xStar := by
          linarith
      _ = ((n : ℝ) + 1)⁻¹ * ∑ k ∈ Finset.range (n + 1), (f (x k ω) - f xStar) := by
          rw [← Finset.sum_sub_distrib, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          ring
  have hxbar_meas : StronglyMeasurable[ℱ n] (fun ω ↦ ergodicIterate (fun k ↦ x k ω) n) := by
    have hsum : StronglyMeasurable[ℱ n] (∑ k ∈ Finset.range (n + 1), fun ω ↦ x k ω) :=
      Finset.stronglyMeasurable_sum (m := ℱ n) (Finset.range (n + 1)) fun k hk ↦
        (hmeas k).2.2.2.1.mono (ℱ.mono (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))
    have hsmul : StronglyMeasurable[ℱ n]
        (((n : ℝ) + 1)⁻¹ • ∑ k ∈ Finset.range (n + 1), fun ω ↦ x k ω) :=
      hsum.const_smul ((n : ℝ) + 1)⁻¹
    convert hsmul using 1
    ext ω
    simp [ergodicIterate_def, Finset.sum_apply]
  have hxbar_mem : ∀ ω, ergodicIterate (fun k ↦ x k ω) n ∈ X := by
    intro ω
    have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hsum_w : 0 < ∑ _k ∈ Finset.range (n + 1), ((n : ℝ) + 1)⁻¹ := by
      simp [hn1_pos]
    have hcm := hX_conv.centerMass_mem (t := Finset.range (n + 1))
      (w := fun _ ↦ ((n : ℝ) + 1)⁻¹) (z := fun k ↦ x k ω)
      (fun _ _ ↦ by positivity) hsum_w (fun k _ ↦ hx_mem k ω)
    have hxbar_eq :
        (Finset.range (n + 1)).centerMass (fun _ ↦ ((n : ℝ) + 1)⁻¹) (fun k ↦ x k ω) =
          ergodicIterate (fun k ↦ x k ω) n := by
      have hsum_eq : ∑ _k ∈ Finset.range (n + 1), ((n : ℝ) + 1)⁻¹ = 1 := by
        simp [hn1_pos.ne']
      simp only [Finset.centerMass, hsum_eq, inv_one, one_smul, ergodicIterate_def,
        Finset.smul_sum]
    rwa [← hxbar_eq]
  have hxbar_int : Integrable (fun ω ↦ f (ergodicIterate (fun k ↦ x k ω) n) - f xStar) μ := by
    refine Integrable.of_bound
      (((hf_cont.comp_stronglyMeasurable hxbar_meas).sub stronglyMeasurable_const).mono
        (ℱ.le n)).aestronglyMeasurable
      (Mf - f xStar) (ae_of_all _ fun ω ↦ ?_)
    have h1 : 0 ≤ f (ergodicIterate (fun k ↦ x k ω) n) - f xStar :=
      sub_nonneg.mpr (hf_min _ (hxbar_mem ω))
    have h2 : f (ergodicIterate (fun k ↦ x k ω) n) - f xStar ≤ Mf - f xStar :=
      sub_le_sub_right (hMf _ (hxbar_mem ω)) _
    rw [Real.norm_eq_abs, abs_of_nonneg h1]
    exact h2
  have hint_jensen :
      ∫ ω, (f (ergodicIterate (fun k ↦ x k ω) n) - f xStar) ∂μ ≤
        ((n : ℝ) + 1)⁻¹ * ∑ k ∈ Finset.range (n + 1), ∫ ω, (f (x k ω) - f xStar) ∂μ := by
    have h1 := integral_mono hxbar_int
      ((integrable_sum_apply _ _ fun k _ ↦ hf_int k).const_mul ((n : ℝ) + 1)⁻¹) hjensen
    rw [integral_const_mul, integral_sum_apply _ _ fun k _ ↦ hf_int k] at h1
    exact h1
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hsq_n_pos : 0 < Real.sqrt ((n : ℝ) + 1) := Real.sqrt_pos.mpr hn1_pos
  have htail_eq :
      (1 / (2 * ((n : ℝ) + 1))) *
          (2 * ((Dinf ^ 2 / 2 + Real.sqrt (2 + ρ) * Dinf ^ 2) * Real.sqrt C_α +
            Real.sqrt (2 + ρ) * Dinf ^ 2) * ((d : ℝ) * Ginf / γ₀) *
            Real.sqrt ((n : ℝ) + 1)) =
        ((Dinf ^ 2 / 2 + Real.sqrt (2 + ρ) * Dinf ^ 2) * Real.sqrt C_α +
          Real.sqrt (2 + ρ) * Dinf ^ 2) *
          ((d : ℝ) * Ginf / (γ₀ * Real.sqrt ((n : ℝ) + 1))) := by
    field_simp [hn1_pos.ne', hsq_n_pos.ne', hγ₀.ne']
    rw [Real.sq_sqrt hn1_pos.le]
    ring
  calc ∫ ω, (f (ergodicIterate (fun k ↦ x k ω) n) - f xStar) ∂μ
      ≤ ((n : ℝ) + 1)⁻¹ * ∑ k ∈ Finset.range (n + 1), ∫ ω, (f (x k ω) - f xStar) ∂μ :=
        hint_jensen
    _ = (1 / (2 * ((n : ℝ) + 1))) *
          (2 * ∑ k ∈ Finset.range (n + 1), ∫ ω, (f (x k ω) - f xStar) ∂μ) := by
        field_simp [hn1_pos.ne']
    _ ≤ (1 / (2 * ((n : ℝ) + 1))) *
          ((2 * β / (1 - β) + ρ) * (f x₀ - f xStar) +
            2 * ((Dinf ^ 2 / 2 + Real.sqrt (2 + ρ) * Dinf ^ 2) * Real.sqrt C_α +
              Real.sqrt (2 + ρ) * Dinf ^ 2) * ((d : ℝ) * Ginf / γ₀) *
              Real.sqrt ((n : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_left hsum_f_le (by positivity)
    _ = (1 / (2 * ((n : ℝ) + 1))) * (2 * β / (1 - β) + ρ) * (f x₀ - f xStar) +
          ((Dinf ^ 2 / 2 + Real.sqrt (2 + ρ) * Dinf ^ 2) * Real.sqrt C_α +
            Real.sqrt (2 + ρ) * Dinf ^ 2) * ((d : ℝ) * Ginf / (γ₀ * Real.sqrt ((n : ℝ) + 1))) := by
        rw [mul_add, ← mul_assoc, htail_eq]

/-- **Theorem 3 (`thm:main`, repaired `O(1 / √(n + 1))` convergence bound)**:
on any coordinatewise separable closed convex set `X = Optimization.productSet Ω` in
`EuclideanSpace ℝ (Fin d)` with `|x_i - x_{*,i}| ≤ D_∞` for all `x ∈ X`, initial point
`x_0 ∈ X`, `x_* ∈ X`, `0 < γ_0 ≤ D_∞`, `ρ > 0`, `G_∞ > 0`, `β ∈ [0, 1)`, convex objective `f`
minimized on `X` at `x_*`, and adapted unbiased stochastic subgradients `g_k` (`‖g_k‖_∞ ≤ G_∞`),
the ergodic average `x̄_{n+1} = (1 / (n + 1)) ∑_{k=0}^n x_k` of `diagGradaGradTraj` satisfies an
explicit `O(1 / √(n + 1))` expected suboptimality bound without assuming
`α_{i,n+1} ≤ (n + 1) G_∞²`. -/
theorem main_convergence_bound
    {Ω₀ : Type*} {mΩ : MeasurableSpace Ω₀} {μ : Measure Ω₀} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ mΩ} {d : ℕ}
    {Ω : Fin d → Set ℝ} (hne : ∀ i, (Ω i).Nonempty) (hclosed : ∀ i, IsClosed (Ω i))
    (hconv : ∀ i, Convex ℝ (Ω i))
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hconv_f : ConvexOn ℝ Set.univ f)
    {γ₀ ρ β Dinf Ginf : ℝ} (hγ₀ : 0 < γ₀) (hγD : γ₀ ≤ Dinf) (hρ : 0 < ρ) (hG : 0 < Ginf)
    (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    {x₀ xStar : EuclideanSpace ℝ (Fin d)}
    (hx₀ : x₀ ∈ Optimization.productSet Ω) (hxStar : xStar ∈ Optimization.productSet Ω)
    (hX_bound : ∀ x ∈ Optimization.productSet Ω, ∀ i : Fin d, |x i - xStar i| ≤ Dinf)
    (hf_min : ∀ x ∈ Optimization.productSet Ω, f xStar ≤ f x)
    (g : ℕ → Ω₀ → EuclideanSpace ℝ (Fin d))
    (hg_meas : ∀ k, StronglyMeasurable[ℱ (k + 1)] (g k))
    (hg_bound : ∀ k ω, ∀ i : Fin d, |g k ω i| ≤ Ginf)
    (hunbiased : ∀ k, ∀ᵐ ω ∂μ, μ[g k | ℱ k] ω ∈ Optimization.hilbertSubdiff f
      ((diagGradaGradTraj (Optimization.productSet Ω) γ₀ ρ β Ginf Dinf x₀
        (fun t ↦ g t ω) k).x))
    (n : ℕ) :
    let X := Optimization.productSet Ω
    let traj := fun ω ↦ diagGradaGradTraj X γ₀ ρ β Ginf Dinf x₀ (fun t ↦ g t ω)
    let xBar := fun ω ↦ ergodicIterate (fun k ↦ (traj ω k).x) n
    let C_α := 1 + ρ * ((1 + β * ρ / 2) / (1 - β))
    let constFactor :=
      (Dinf ^ 2 / 2 + Real.sqrt (2 + ρ) * Dinf ^ 2) * Real.sqrt C_α +
        Real.sqrt (2 + ρ) * Dinf ^ 2
    ∫ ω, (f (xBar ω) - f xStar) ∂μ ≤
      (1 / (2 * ((n : ℝ) + 1))) * (2 * β / (1 - β) + ρ) * (f x₀ - f xStar) +
        constFactor * ((d : ℝ) * Ginf / (γ₀ * Real.sqrt ((n : ℝ) + 1))) :=
  main_convergence_bound_of_alpha_le hne hclosed hconv hconv_f hγ₀ hγD hρ hG hβ0 hβ1
    hx₀ hxStar hX_bound hf_min g hg_meas hg_bound hunbiased n (by positivity)
    fun ω i ↦ diagGradaGrad_alpha_le_of_not_cap hne hclosed hconv hγ₀ hγD hρ hG
      hβ0 hβ1 hx₀ (fun t ↦ g t ω) n i (fun t _ ↦ hg_bound t ω i)

/-- **Theorem 3 (`thm:main`, exact `3 √(2 + ρ)` constant under `α_{i,n+1} ≤ (n + 1) G_∞²`)**:
when the accumulator satisfies `α_{i,n+1} ≤ (n + 1) G_∞²` (as assumed in Equation `L783` of
Appendix A.3), the exact constant `3 √(2 + ρ)` of `thm:main` holds. -/
theorem main_convergence_bound_paper_const
    {Ω₀ : Type*} {mΩ : MeasurableSpace Ω₀} {μ : Measure Ω₀} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ mΩ} {d : ℕ}
    {Ω : Fin d → Set ℝ} (hne : ∀ i, (Ω i).Nonempty) (hclosed : ∀ i, IsClosed (Ω i))
    (hconv : ∀ i, Convex ℝ (Ω i))
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hconv_f : ConvexOn ℝ Set.univ f)
    {γ₀ ρ β Dinf Ginf : ℝ} (hγ₀ : 0 < γ₀) (hγD : γ₀ ≤ Dinf) (hρ : 0 < ρ) (hG : 0 < Ginf)
    (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    {x₀ xStar : EuclideanSpace ℝ (Fin d)}
    (hx₀ : x₀ ∈ Optimization.productSet Ω) (hxStar : xStar ∈ Optimization.productSet Ω)
    (hX_bound : ∀ x ∈ Optimization.productSet Ω, ∀ i : Fin d, |x i - xStar i| ≤ Dinf)
    (hf_min : ∀ x ∈ Optimization.productSet Ω, f xStar ≤ f x)
    (g : ℕ → Ω₀ → EuclideanSpace ℝ (Fin d))
    (hg_meas : ∀ k, StronglyMeasurable[ℱ (k + 1)] (g k))
    (hg_bound : ∀ k ω, ∀ i : Fin d, |g k ω i| ≤ Ginf)
    (hunbiased : ∀ k, ∀ᵐ ω ∂μ, μ[g k | ℱ k] ω ∈ Optimization.hilbertSubdiff f
      ((diagGradaGradTraj (Optimization.productSet Ω) γ₀ ρ β Ginf Dinf x₀
        (fun t ↦ g t ω) k).x))
    (n : ℕ)
    (hα_paper : ∀ ω, ∀ i : Fin d,
      (diagGradaGradTraj (Optimization.productSet Ω) γ₀ ρ β Ginf Dinf x₀
        (fun t ↦ g t ω) (n + 1)).alpha i ≤ ((n : ℝ) + 1) * Ginf ^ 2) :
    let X := Optimization.productSet Ω
    let traj := fun ω ↦ diagGradaGradTraj X γ₀ ρ β Ginf Dinf x₀ (fun t ↦ g t ω)
    let xBar := fun ω ↦ ergodicIterate (fun k ↦ (traj ω k).x) n
    ∫ ω, (f (xBar ω) - f xStar) ∂μ ≤
      (1 / (2 * ((n : ℝ) + 1))) * (2 * β / (1 - β) + ρ) * (f x₀ - f xStar) +
        3 * Real.sqrt (2 + ρ) * ((d : ℝ) * Ginf * Dinf ^ 2 / (γ₀ * Real.sqrt ((n : ℝ) + 1))) := by
  have hmain := main_convergence_bound_of_alpha_le hne hclosed hconv hconv_f hγ₀ hγD hρ hG
    hβ0 hβ1 hx₀ hxStar hX_bound hf_min g hg_meas hg_bound hunbiased n zero_le_one
    (fun ω i ↦ by simpa using hα_paper ω i)
  dsimp only at hmain ⊢
  rw [Real.sqrt_one, mul_one] at hmain
  have hsqrt_ge : 1 ≤ Real.sqrt (2 + ρ) := Real.one_le_sqrt.mpr (by linarith)
  have hD_sq : 0 ≤ Dinf ^ 2 := sq_nonneg Dinf
  have hconst : Dinf ^ 2 / 2 + Real.sqrt (2 + ρ) * Dinf ^ 2 + Real.sqrt (2 + ρ) * Dinf ^ 2 ≤
      3 * Real.sqrt (2 + ρ) * Dinf ^ 2 := by nlinarith
  have htail_nn : 0 ≤ (d : ℝ) * Ginf / (γ₀ * Real.sqrt ((n : ℝ) + 1)) := by positivity
  have hmul := mul_le_mul_of_nonneg_right hconst htail_nn
  have hrew : 3 * Real.sqrt (2 + ρ) * Dinf ^ 2 * ((d : ℝ) * Ginf / (γ₀ * Real.sqrt ((n : ℝ) + 1))) =
      3 * Real.sqrt (2 + ρ) * ((d : ℝ) * Ginf * Dinf ^ 2 / (γ₀ * Real.sqrt ((n : ℝ) + 1))) := by
    ring
  linarith

/-- Concrete non-degenerate stochastic 2D intended-domain witness verifying that all hypotheses
of `main_convergence_bound` (and `telescoped_bound_projected`, `iterate_bound_lemma`,
`gradient_error_sum_bound`) are jointly inhabited on `Optimization.unitBox` (`[0, 1]²`) in
`EuclideanSpace ℝ (Fin 2)` over a non-trivial probability space (`Bool` with uniform coin-flip
measure `μ` and non-constant filtration `ℱ 0 = ⊥`, `ℱ (k + 1) = ⊤`), positive momentum `β = 1/2`,
`ρ = 1`, `γ₀ = 1/2`, `D_∞ = 1`, `G_∞ = 2`, convex objective `f(x) = (1/2) (x₀² + x₁²)` with
`f(x_*) < f(x_0)`, and genuinely noisy conditionally unbiased stochastic gradients `g_0(true) ≠
g_0(false)`, yielding the `O(1 / √(n + 1))` expected suboptimality bound for every `n : ℕ`. -/
theorem convergence_nonvacuity_witness :
    ∃ (μ : Measure Bool) (_ : IsProbabilityMeasure μ)
      (ℱ : Filtration ℕ (⊤ : MeasurableSpace Bool))
      (f : EuclideanSpace ℝ (Fin 2) → ℝ) (x₀ xStar : EuclideanSpace ℝ (Fin 2))
      (g : ℕ → Bool → EuclideanSpace ℝ (Fin 2)),
      ConvexOn ℝ Set.univ f ∧
      x₀ ∈ Optimization.unitBox ∧
      xStar ∈ Optimization.unitBox ∧
      f xStar < f x₀ ∧
      (∀ x ∈ Optimization.unitBox, ∀ i : Fin 2, |x i - xStar i| ≤ (1 : ℝ)) ∧
      (∀ x ∈ Optimization.unitBox, f xStar ≤ f x) ∧
      (∃ ω₁ ω₂ : Bool, g 0 ω₁ ≠ g 0 ω₂) ∧
      (∀ k, StronglyMeasurable[ℱ (k + 1)] (g k)) ∧
      (∀ k ω, ∀ i : Fin 2, |g k ω i| ≤ (2 : ℝ)) ∧
      (∀ k, ∀ᵐ ω ∂μ, μ[g k | ℱ k] ω ∈ Optimization.hilbertSubdiff f
        ((diagGradaGradTraj Optimization.unitBox (1 / 2) 1 (1 / 2) 2 1 x₀
          (fun t ↦ g t ω) k).x)) ∧
      (∀ n : ℕ,
        let traj := fun ω ↦
          diagGradaGradTraj Optimization.unitBox (1 / 2) 1 (1 / 2) 2 1 x₀ (fun t ↦ g t ω)
        let xBar := fun ω ↦ ergodicIterate (fun k ↦ (traj ω k).x) n
        let C_α : ℝ := 1 + 1 * ((1 + (1 / 2) * 1 / 2) / (1 - (1 / 2)))
        let constFactor : ℝ :=
          ((1 : ℝ) ^ 2 / 2 + Real.sqrt (2 + 1) * (1 : ℝ) ^ 2) * Real.sqrt C_α +
            Real.sqrt (2 + 1) * (1 : ℝ) ^ 2
        ∫ ω, (f (xBar ω) - f xStar) ∂μ ≤
          (1 / (2 * ((n : ℝ) + 1))) * (2 * (1 / 2) / (1 - (1 / 2)) + 1) * (f x₀ - f xStar) +
            constFactor * ((2 : ℝ) * 2 / ((1 / 2) * Real.sqrt ((n : ℝ) + 1)))) := by
  let μ : Measure Bool :=
    (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false
  have hμ : IsProbabilityMeasure μ := by
    refine ⟨?_⟩
    simp only [μ, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.mem_univ, Set.indicator_of_mem,
      Pi.one_apply, smul_eq_mul, mul_one]
    simpa using ENNReal.inv_two_add_inv_two
  let ℱ : Filtration ℕ (⊤ : MeasurableSpace Bool) :=
    { seq := fun k ↦ if k = 0 then ⊥ else ⊤
      mono' := fun i j hij ↦ by
        by_cases hi : i = 0
        · simp [hi]
        · have hj : j ≠ 0 := by omega
          simp [hi, hj]
      le' := fun i ↦ by
        by_cases hi : i = 0 <;> simp [hi] }
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (1 / 2 : ℝ) * (x 0 ^ 2 + x 1 ^ 2)
  let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 2, 1 / 2]
  let xStar : EuclideanSpace ℝ (Fin 2) := 0
  let noise : Bool → EuclideanSpace ℝ (Fin 2) := fun ω ↦
    if ω then WithLp.toLp 2 ![1 / 4, -1 / 4] else WithLp.toLp 2 ![-1 / 4, 1 / 4]
  let trajRec : Bool → ℕ → DiagGradaGradState 2 := fun ω k ↦
    Nat.rec { alpha := fun _ ↦ 0, gamma := fun _ ↦ 1 / 2, z := x₀, x := x₀, m := 0 }
      (fun j st ↦
        diagGradaGradStep false Optimization.unitBox 1 (1 / 2) 2 1 j
          (if j = 0 then x₀ + noise ω else st.x) st) k
  let g : ℕ → Bool → EuclideanSpace ℝ (Fin 2) := fun k ω ↦
    if k = 0 then x₀ + noise ω else (trajRec ω k).x
  have hconv_f : ConvexOn ℝ Set.univ f := by
    rw [convexOn_iff_forall_pos]
    refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
    simp only [f, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have hsq0 : (a * u 0 + b * v 0) ^ 2 ≤ a * u 0 ^ 2 + b * v 0 ^ 2 := by
      have hdiff : a * u 0 ^ 2 + b * v 0 ^ 2 - (a * u 0 + b * v 0) ^ 2 =
          a * b * (u 0 - v 0) ^ 2 := by
        calc a * u 0 ^ 2 + b * v 0 ^ 2 - (a * u 0 + b * v 0) ^ 2
            = (a * (1 - a)) * u 0 ^ 2 + (b * (1 - b)) * v 0 ^ 2 - 2 * a * b * u 0 * v 0 := by
              ring
          _ = (a * b) * u 0 ^ 2 + (b * a) * v 0 ^ 2 - 2 * a * b * u 0 * v 0 := by
              rw [show (1 : ℝ) - a = b by linarith, show (1 : ℝ) - b = a by linarith]
          _ = a * b * (u 0 - v 0) ^ 2 := by ring
      have hnn : 0 ≤ a * b * (u 0 - v 0) ^ 2 :=
        mul_nonneg (mul_nonneg ha.le hb.le) (sq_nonneg _)
      linarith
    have hsq1 : (a * u 1 + b * v 1) ^ 2 ≤ a * u 1 ^ 2 + b * v 1 ^ 2 := by
      have hdiff : a * u 1 ^ 2 + b * v 1 ^ 2 - (a * u 1 + b * v 1) ^ 2 =
          a * b * (u 1 - v 1) ^ 2 := by
        calc a * u 1 ^ 2 + b * v 1 ^ 2 - (a * u 1 + b * v 1) ^ 2
            = (a * (1 - a)) * u 1 ^ 2 + (b * (1 - b)) * v 1 ^ 2 - 2 * a * b * u 1 * v 1 := by
              ring
          _ = (a * b) * u 1 ^ 2 + (b * a) * v 1 ^ 2 - 2 * a * b * u 1 * v 1 := by
              rw [show (1 : ℝ) - a = b by linarith, show (1 : ℝ) - b = a by linarith]
          _ = a * b * (u 1 - v 1) ^ 2 := by ring
      have hnn : 0 ≤ a * b * (u 1 - v 1) ^ 2 :=
        mul_nonneg (mul_nonneg ha.le hb.le) (sq_nonneg _)
      linarith
    linarith
  have hx₀ : x₀ ∈ Optimization.unitBox := fun i ↦ by fin_cases i <;> norm_num [x₀]
  have hxStar : xStar ∈ Optimization.unitBox := fun i ↦ by fin_cases i <;> simp [xStar]
  have hf_strict : f xStar < f x₀ := by
    norm_num [f, x₀, xStar]
  have hX_bound : ∀ x ∈ Optimization.unitBox, ∀ i : Fin 2, |x i - xStar i| ≤ (1 : ℝ) := by
    intro x hx i
    fin_cases i
    · have h0 := (hx 0).1
      have h1 := (hx 0).2
      change |x 0 - 0| ≤ 1
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    · have h0 := (hx 1).1
      have h1 := (hx 1).2
      change |x 1 - 0| ≤ 1
      exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hf_min : ∀ x ∈ Optimization.unitBox, f xStar ≤ f x := by
    intro x _
    have hstar : f xStar = 0 := by simp [f, xStar]
    rw [hstar]
    positivity
  have hnoisy : ∃ ω₁ ω₂ : Bool, g 0 ω₁ ≠ g 0 ω₂ := by
    refine ⟨true, false, fun h ↦ ?_⟩
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    norm_num [g, x₀, noise] at h0
  have hg_meas : ∀ k, StronglyMeasurable[ℱ (k + 1)] (g k) := by
    intro k
    have htop : ℱ (k + 1) = ⊤ := by simp [ℱ]
    rw [htop]
    exact StronglyMeasurable.of_discrete
  have htraj_eq : ∀ ω k,
      diagGradaGradTraj Optimization.unitBox (1 / 2) 1 (1 / 2) 2 1 x₀ (fun t ↦ g t ω) k =
        trajRec ω k := by
    intro ω k
    induction k with
    | zero => rfl
    | succ j ih =>
      have ih' : diagGradaGradGenTraj false Optimization.unitBox (1 / 2) 1 (1 / 2) 2 1 x₀
          (fun t ↦ g t ω) j = trajRec ω j := ih
      change diagGradaGradGenTraj false Optimization.unitBox (1 / 2) 1 (1 / 2) 2 1 x₀
          (fun t ↦ g t ω) (j + 1) =
        diagGradaGradStep false Optimization.unitBox 1 (1 / 2) 2 1 j
          (if j = 0 then x₀ + noise ω else (trajRec ω j).x) (trajRec ω j)
      rw [diagGradaGradGenTraj_succ, ih']
  have htraj_mem : ∀ ω k, (trajRec ω k).x ∈ Optimization.unitBox := by
    intro ω k
    rw [← htraj_eq ω k]
    exact diagGradaGrad_x_mem false
      (Optimization.nonempty_productSet_iff.mpr fun _ ↦ ⟨0, by norm_num⟩)
      (Optimization.isClosed_productSet fun _ ↦ isClosed_Icc)
      (Optimization.convex_productSet fun _ ↦ convex_Icc (0 : ℝ) 1)
      (1 / 2) 1 (by norm_num) (by norm_num) 2 1 hx₀ (fun t ↦ g t ω) k
  have hg_bound : ∀ k ω, ∀ i : Fin 2, |g k ω i| ≤ (2 : ℝ) := by
    intro k ω i
    cases k with
    | zero =>
      cases ω <;> fin_cases i <;> norm_num [g, x₀, noise]
    | succ j =>
      have hmem := htraj_mem ω (j + 1)
      fin_cases i
      · have h0 := (hmem 0).1
        have h1 := (hmem 0).2
        change |(trajRec ω (j + 1)).x 0| ≤ 2
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      · have h0 := (hmem 1).1
        have h1 := (hmem 1).2
        change |(trajRec ω (j + 1)).x 1| ≤ 2
        exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hsubgrad : ∀ x : EuclideanSpace ℝ (Fin 2), x ∈ Optimization.hilbertSubdiff f x := by
    intro x
    rw [Optimization.mem_hilbertSubdiff_iff]
    intro y
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp only [RCLike.inner_apply, conj_trivial, f, PiLp.sub_apply]
    nlinarith [sq_nonneg (y 0 - x 0), sq_nonneg (y 1 - x 1)]
  have hunbiased : ∀ k, ∀ᵐ ω ∂μ, μ[g k | ℱ k] ω ∈ Optimization.hilbertSubdiff f
      ((diagGradaGradTraj Optimization.unitBox (1 / 2) 1 (1 / 2) 2 1 x₀
        (fun t ↦ g t ω) k).x) := by
    intro k
    cases k with
    | zero =>
      have hbot : ℱ 0 = ⊥ := by simp [ℱ]
      have hint_g0 : Integrable (g 0) μ := Integrable.of_finite
      have hint_dirac : ∀ b : Bool, Integrable (g 0) (Measure.dirac b) :=
        fun _ ↦ Integrable.of_finite
      have hint_eq : ∫ ω', g 0 ω' ∂μ = x₀ := by
        dsimp only [μ]
        rw [integral_add_measure (hint_dirac true |>.smul_measure (by norm_num))
              (hint_dirac false |>.smul_measure (by norm_num)),
            integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
        ext i
        fin_cases i <;> norm_num [g, x₀, noise]
      filter_upwards with ω
      rw [hbot, condExp_bot, hint_eq]
      exact hsubgrad x₀
    | succ j =>
      have htop : ℱ (j + 1) = ⊤ := by simp [ℱ]
      have hce : μ[g (j + 1) | ℱ (j + 1)] = g (j + 1) := by
        rw [htop]
        exact condExp_of_stronglyMeasurable le_rfl StronglyMeasurable.of_discrete
          Integrable.of_finite
      filter_upwards with ω
      rw [hce, htraj_eq ω (j + 1)]
      exact hsubgrad (trajRec ω (j + 1)).x
  refine ⟨μ, hμ, ℱ, f, x₀, xStar, g, hconv_f, hx₀, hxStar, hf_strict, hX_bound, hf_min,
    hnoisy, hg_meas, hg_bound, hunbiased, fun n ↦ ?_⟩
  exact main_convergence_bound (Ω := fun _ : Fin 2 ↦ Set.Icc (0 : ℝ) 1)
    (fun _ ↦ ⟨0, by norm_num⟩) (fun _ ↦ isClosed_Icc) (fun _ ↦ convex_Icc (0 : ℝ) 1)
    hconv_f (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hx₀ hxStar hX_bound hf_min g hg_meas hg_bound hunbiased n

/-- **Counterexample to the Appendix A.3 inequality `α_{i,n+1} ≤ (n + 1) G_∞²` (`L783`)**:
on `X = [-1, 1] ⊆ ℝ¹` with convex objective `f(x) = |x_0|`, `x₀ = 1/4`, `x_* = 0`, `γ₀ = 1/2`,
`D_∞ = 2`, `G_∞ = 1`, `β = 0`, `ρ = 2`, and closed-loop subgradients `g_t = sign(x_t) ∈ ∂f(x_t)`
(`g₀ = 1`, `g₁ = -1`), all standing and local hypotheses of `main_convergence_bound` hold
(`0 < γ₀ ≤ D_∞`, `ρ > 0`, `G_∞ > 0`, `β ∈ [0, 1)`, `x₀, x_* ∈ X`, `|x - x_*| ≤ D_∞` on `X`,
`f(x_*) ≤ f(x)` on `X`, `|g_t| ≤ G_∞`, and `g_t ∈ ∂f(x_t)` for all `t`), yet at `n = 1` both
`diagGradaGradTraj` and `diagGradaGradPaperTraj` satisfy `α_{1,2} = 4 > 2 = (1 + 1) G_∞²`. -/
theorem alpha_paper_bound_counterexample :
    ∃ (f : EuclideanSpace ℝ (Fin 1) → ℝ) (g : Bool → ℕ → EuclideanSpace ℝ (Fin 1)),
      let X : Set (EuclideanSpace ℝ (Fin 1)) :=
        Optimization.productSet (fun _ ↦ Set.Icc (-1 : ℝ) 1)
      let γ₀ : ℝ := 1 / 2
      let Dinf : ℝ := 2
      let Ginf : ℝ := 1
      let β : ℝ := 0
      let ρ : ℝ := 2
      let x₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1 / 4]
      let xStar : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![0]
      ConvexOn ℝ Set.univ f ∧
      (0 < γ₀ ∧ γ₀ ≤ Dinf ∧ 0 < ρ ∧ 0 < Ginf ∧ 0 ≤ β ∧ β < 1) ∧
      (x₀ ∈ X ∧ xStar ∈ X ∧ (∀ x ∈ X, ∀ i : Fin 1, |x i - xStar i| ≤ Dinf)) ∧
      (∀ x ∈ X, f xStar ≤ f x) ∧
      (∀ b : Bool, ∀ t (i : Fin 1), |g b t i| ≤ Ginf) ∧
      (∀ b : Bool, ∀ t, g b t ∈ Optimization.hilbertSubdiff f
        ((diagGradaGradGenTraj b X γ₀ ρ β Ginf Dinf x₀ (g b) t).x)) ∧
      ¬ ((diagGradaGradTraj X γ₀ ρ β Ginf Dinf x₀ (g false) 2).alpha 0 ≤
        ((1 : ℝ) + 1) * Ginf ^ 2) ∧
      ¬ ((diagGradaGradPaperTraj X γ₀ ρ β Ginf Dinf x₀ (g true) 2).alpha 0 ≤
        ((1 : ℝ) + 1) * Ginf ^ 2) := by
  let X : Set (EuclideanSpace ℝ (Fin 1)) :=
    Optimization.productSet (fun _ ↦ Set.Icc (-1 : ℝ) 1)
  let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ |x 0|
  let x₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1 / 4]
  let xStar : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![0]
  let subgradAbs : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
    fun x ↦ WithLp.toLp 2 ![if 0 ≤ x 0 then (1 : ℝ) else -1]
  let trajRec : Bool → ℕ → DiagGradaGradState 1 := fun b k ↦
    Nat.rec { alpha := fun _ ↦ 0, gamma := fun _ ↦ 1 / 2, z := x₀, x := x₀, m := 0 }
      (fun j st ↦ diagGradaGradStep b X 2 0 1 2 j (subgradAbs st.x) st) k
  let g : Bool → ℕ → EuclideanSpace ℝ (Fin 1) := fun b k ↦ subgradAbs (trajRec b k).x
  refine ⟨f, g, ?_⟩
  dsimp only
  have htraj_eq : ∀ (b : Bool) k,
      diagGradaGradGenTraj b X (1 / 2) 2 0 1 2 x₀ (g b) k = trajRec b k := by
    intro b k
    induction k with
    | zero => rfl
    | succ j ih =>
      rw [diagGradaGradGenTraj_succ, ih]
  have hconv_f : ConvexOn ℝ Set.univ f := by
    rw [convexOn_iff_forall_pos]
    refine ⟨convex_univ, fun u _ v _ a b ha hb _ ↦ ?_⟩
    simp only [f, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    calc |a * u 0 + b * v 0| ≤ |a * u 0| + |b * v 0| := abs_add_le _ _
      _ = a * |u 0| + b * |v 0| := by
          rw [abs_mul, abs_mul, abs_of_pos ha, abs_of_pos hb]
  have hx₀ : x₀ ∈ X := fun i ↦ by fin_cases i; norm_num [x₀]
  have hxStar : xStar ∈ X := fun i ↦ by fin_cases i; norm_num [xStar]
  have hX_bdd : ∀ x ∈ X, ∀ i : Fin 1, |x i - xStar i| ≤ (2 : ℝ) := by
    intro x hx i
    fin_cases i
    have h1 := (hx 0).1
    have h2 := (hx 0).2
    change |x 0 - 0| ≤ 2
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hf_min : ∀ x ∈ X, f xStar ≤ f x := by
    intro x _
    simp [f, xStar]
  have hg_bdd : ∀ (b : Bool) t (i : Fin 1), |g b t i| ≤ (1 : ℝ) := by
    intro b t i
    fin_cases i
    simp only [g, subgradAbs]
    split_ifs <;> norm_num
  have hg_subgrad : ∀ (b : Bool) t, g b t ∈ Optimization.hilbertSubdiff f
      ((diagGradaGradGenTraj b X (1 / 2) 2 0 1 2 x₀ (g b) t).x) := by
    intro b t
    rw [htraj_eq b t, Optimization.mem_hilbertSubdiff_iff]
    intro y
    rw [PiLp.inner_apply, Fin.sum_univ_one]
    simp only [RCLike.inner_apply, conj_trivial, f, g, subgradAbs, Matrix.cons_val_zero,
      PiLp.sub_apply]
    split_ifs with hx0
    · rw [abs_of_nonneg hx0]
      linarith [le_abs_self (y 0)]
    · have hx0' : (trajRec b t).x 0 ≤ 0 := le_of_not_ge hx0
      rw [abs_of_nonpos hx0']
      linarith [neg_le_abs (y 0)]
  have hgen : ∀ b : Bool, (diagGradaGradGenTraj b X (1 / 2) 2 0 1 2 x₀ (g b) 2).alpha 0 = 4 := by
    intro b
    set traj := diagGradaGradGenTraj b X (1 / 2) 2 0 1 2 x₀ (g b)
    have hg0 : g b 0 = WithLp.toLp 2 ![1] := by
      ext i
      fin_cases i
      simp [g, trajRec, subgradAbs, x₀]
    have hα1 : (traj 1).alpha 0 = 1 := by simp [traj]
    have hγ1 : (traj 1).gamma 0 = 1 / 2 := by simp [traj]
    have hz1_mem : (WithLp.toLp 2 ![-1 / 4] : EuclideanSpace ℝ (Fin 1)) ∈ X :=
      fun i ↦ by fin_cases i; norm_num
    have hz1 : (traj 1).z = WithLp.toLp 2 ![-1 / 4] := by
      rw [diagGradaGrad_z_succ]
      have hin : (traj 0).z -
          diagMul (diagInv (diagGradaGradA b X (1 / 2) 2 0 1 2 x₀ (g b) 0)) (g b 0) =
          WithLp.toLp 2 ![-1 / 4] := by
        ext i
        fin_cases i
        simp [traj, diagGradaGradA_def, x₀, hg0]
        norm_num
      rw [hin, Optimization.metricProj_eq_self hz1_mem]
    have hx1 : (traj 1).x = WithLp.toLp 2 ![-1 / 4] := by
      rw [diagGradaGrad_x_succ, hz1]
      ext i
      fin_cases i
      simp
    have hg1 : g b 1 = WithLp.toLp 2 ![-1] := by
      have htx1 : (trajRec b 1).x = WithLp.toLp 2 ![-1 / 4] := by rw [← htraj_eq b 1, hx1]
      ext i
      fin_cases i
      simp only [g, htx1, subgradAbs, Matrix.cons_val_zero]
      norm_num
    have hm1 : (traj 1).m 0 = 1 := by
      rw [diagGradaGrad_m_succ, hx1]
      simp [diagGradaGradA_def, x₀]
      norm_num
    have hraw1 :
        diagGradaGradRawV b 2 2 1 1 ((traj 1).gamma 0) (g b 1 0) ((traj 1).m 0) = 3 := by
      have hne : (traj 1).gamma 0 ≠ 2 := by rw [hγ1]; norm_num
      simp [diagGradaGradRawV_def, hne, hg1, hm1]
      norm_num
    dsimp only [traj]
    rw [diagGradaGradGenTraj_succ, diagGradaGradStep_alpha,
      diagGradaGradNextAlpha_of_nonneg (by linarith)]
    linarith
  refine ⟨hconv_f, by norm_num, ⟨hx₀, hxStar, hX_bdd⟩, hf_min, hg_bdd, hg_subgrad, ?_, ?_⟩
  · rw [diagGradaGradTraj_def, hgen false]
    norm_num
  · rw [diagGradaGradPaperTraj_def, hgen true]
    norm_num

end MainConvergence

end Papers.arxiv_2206_06900
