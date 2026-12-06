module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yurii Averboukh, Aleksei Volkov, "Planning
   problem for continuous-time finite state mean field game with compact action space",
   arXiv:2204.08736v1, https://arxiv.org/abs/2204.08736v1. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2204_08736.ContinuousDependence

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Probability.Kernel.Disintegration.Unique
import Mathlib.Probability.Kernel.MeasurableIntegral

/-!
# Control Equivalence and Minimal-Regret Solutions (`§5–§6`)

This module formalizes Sections 5 and 6 of
`PPMarkovMFG_a_arxiv.tex` (`arXiv:2204.08736v1`):

- Integration-by-parts representation and nonnegativity of the weighted regret functional `J`.
- Reduction of admissible control tuples to `(kolmogorovAt, bellmanAt, linearKolmogorovAt)` and
  equivalence between weakly measurable strategies (`§3`) and `YoungStrategy`.
- Theorem 5.1 (`PPMarkovMFG_a_arxiv.tex:454-473`): equivalence between classical planning
  solutions and zero-regret optimal control tuples when `μ₀` has strictly positive coordinates.
- Remark 5.3 (`PPMarkovMFG_a_arxiv.tex:478-479`): counterexample showing strict positivity of
  `μ₀` is essential for Theorem 5.1.
- Existence of minimizers for the `α`-bounded optimal control problems and all three statements of
  Theorem 6.2 (`PPMarkovMFG_a_arxiv.tex:583-590`) (existence of `μ₀`-minimal regret solutions,
  closedness of `μ₀-𝐌𝐑`, and `cl(𝐂) = μ₀-𝐌𝐑` whenever `𝐂 ≠ ∅`).

## Main declarations

- `Papers.arxiv_2204_08736.FiniteStateMFG.regretFunctional_eq_integral_of_continuousOn`
- `Papers.arxiv_2204_08736.FiniteStateMFG.regret_nonneg`
- `Papers.arxiv_2204_08736.FiniteStateMFG.regretFunctional_eq_integral`
- `Papers.arxiv_2204_08736.FiniteStateMFG.regret_nonneg_of_admissible`
- `Papers.arxiv_2204_08736.FiniteStateMFG.regret_eq_zero_of_isClassicalSolutionWith`
- `Papers.arxiv_2204_08736.FiniteStateMFG.isClassicalSolution_ofWeaklyMeasurable_iff`
- `Papers.arxiv_2204_08736.FiniteStateMFG.isReachable_iff_exists_weaklyMeasurable`
- `Papers.arxiv_2204_08736.FiniteStateMFG.isClassicalSolution_iff_exists_isOptimalControlTuple`
- `Papers.arxiv_2204_08736.not_th_equivalent_without_isStrictlyPositive`
- `Papers.arxiv_2204_08736.FiniteStateMFG.exists_isBoundedOptimalControlTuple`
- `Papers.arxiv_2204_08736.FiniteStateMFG.minimalRegretSolutionSet_nonempty`
- `Papers.arxiv_2204_08736.FiniteStateMFG.isClosed_minimalRegretSolutionSet`
- `Papers.arxiv_2204_08736.FiniteStateMFG.classicalSolutionSet_subset_minimalRegret`
- `Papers.arxiv_2204_08736.FiniteStateMFG.closure_classicalSolutionSet_eq_minimalRegret`
- `Papers.arxiv_2204_08736.FiniteStateMFG.link_minimal_regret`

## Source correspondence

Corresponds to `PPMarkovMFG_a_arxiv.tex` (`arXiv:2204.08736v1`),
Sections 3, 5, and 6 (Theorem 5.1, Remark 5.3, Theorem 6.2).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal Matrix NNReal

namespace Papers.arxiv_2204_08736

noncomputable section

namespace FiniteStateMFG

/-! ### 1. Integration-by-Parts Regret Identity and Nonnegativity (`§5`) -/

section RegretIdentity

private theorem intervalIntegrable_relaxedG_dot {T : ℝ} {U : Type*} {d : ℕ}
    [MetricSpace U] [CompactSpace U] [MeasurableSpace U] [Nonempty U] [BorelSpace U] [NeZero d]
    (G : FiniteStateMFG T U d) (hT : 0 < T) {m : ℝ → Convexity.StdSimplex ℝ (Fin d)}
    (hm : ContinuousOn m (Set.Icc 0 T)) {μ : ℝ → Fin d → ℝ} (hμ : ContinuousOn μ (Set.Icc 0 T))
    {ν : ℝ → Fin d → ProbabilityMeasure U} (hν : IsWeaklyMeasurableStrategy ν) :
    IntervalIntegrable (fun t ↦ μ t ⬝ᵥ G.relaxedG t (m t) (ν t)) volume 0 T := by
  obtain ⟨M_g, _, hMg⟩ := G.exists_bound_g hT.le
  have hm_proj : Continuous (fun t : ℝ ↦ m (Set.projIcc 0 T hT.le t)) :=
    hm.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
      fun t ↦ (Set.projIcc 0 T hT.le t).2
  have hcoord (i : Fin d) : IntervalIntegrable
      (fun t ↦ μ t i * G.relaxedG t (m t) (ν t) i) volume 0 T := by
    let F : ℝ → U → ℝ := fun t u ↦
      G.g (Set.projIcc 0 T hT.le t) (m (Set.projIcc 0 T hT.le t)) u i
    have hF_cont : Continuous (Function.uncurry F) := (G.continuous_g_entry i).comp
      (((continuous_projIcc (h := hT.le)).comp continuous_fst).prodMk
        ((hm_proj.comp continuous_fst).prodMk continuous_snd))
    have hcar : MeasureTheory.IsCaratheodoryIntegrand F :=
      MeasureTheory.isCaratheodoryIntegrand_iff.2
        ⟨fun u ↦ (hF_cont.comp (continuous_id.prodMk continuous_const)).measurable,
          fun t ↦ hF_cont.comp (continuous_const.prodMk continuous_id)⟩
    have hmeas : Measurable (fun t ↦ ∫ u, F t u ∂(ν t i : Measure U)) := by
      simpa [MeasureTheory.youngPairing_apply] using
        ((isWeaklyMeasurableStrategy_iff_isYoungMeasure ν).mp
          hν i).measurable_youngPairing_caratheodory hcar
    have hint_F : IntervalIntegrable (fun t ↦ ∫ u, F t u ∂(ν t i : Measure U)) volume 0 T :=
      IntervalIntegrable.mono_fun' (intervalIntegrable_const (c := M_g))
        hmeas.aestronglyMeasurable (Eventually.of_forall fun t ↦ by
          have hint_u : Integrable (F t) (ν t i : Measure U) :=
            (hF_cont.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
              (.of_compactSpace _)
          dsimp only
          rw [Real.norm_eq_abs]
          exact abs_integral_le_integral_abs.trans ((integral_mono
            hint_u.abs (integrable_const M_g) fun u ↦
            hMg _ (Set.projIcc 0 T hT.le t).2 _ u i).trans_eq (by simp [measureReal_def])))
    have hint_g : IntervalIntegrable (fun t ↦ G.relaxedG t (m t) (ν t) i) volume 0 T :=
      hint_F.congr_ae (by
        rw [Set.uIoc_of_le hT.le]
        refine ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦ ?_
        dsimp only; rw [FiniteStateMFG.relaxedG_apply]
        congr 1; ext u; simp [F, Set.projIcc_of_mem hT.le ⟨ht.1.le, ht.2⟩])
    exact hint_g.continuousOn_mul (by
      rw [Set.uIcc_of_le hT.le]
      exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ)
        i).continuous.comp_continuousOn hμ)
  convert IntervalIntegrable.sum Finset.univ fun i _ ↦ hcoord i using 1; ext t; simp [dotProduct]

/-- Integration-by-parts formula expressing `regretFunctional` as the `μ`-weighted Hamiltonian
optimality gap (`Eq. (24)`) for any continuous distribution curve `m`, Bellman
solution `φ`, weakly measurable strategy `ν`, and linear Kolmogorov solution `μ` (without requiring
`m` to solve the Kolmogorov ODE or satisfy `m(T) = m_T`). -/
theorem regretFunctional_eq_integral_of_continuousOn {T : ℝ} {U : Type*} {d : ℕ}
    [MetricSpace U] [CompactSpace U] [MeasurableSpace U] [Nonempty U] [BorelSpace U] [NeZero d]
    (G : FiniteStateMFG T U d) (hT : 0 < T) {μ₀ : Convexity.StdSimplex ℝ (Fin d)}
    {m : ℝ → Convexity.StdSimplex ℝ (Fin d)} (hm : ContinuousOn m (Set.Icc 0 T))
    {ν : ℝ → Fin d → ProbabilityMeasure U} (hν : IsWeaklyMeasurableStrategy ν)
    {φ μ : ℝ → Fin d → ℝ} (hφ : G.IsBellmanSolution m φ)
    (hμ : G.IsLinearKolmogorovSolution μ₀ m ν μ) :
    IntervalIntegrable (fun t ↦ μ t ⬝ᵥ (G.hamiltonian t (m t) (φ t) -
        (G.relaxedQ t (m t) (ν t) *ᵥ φ t + G.relaxedG t (m t) (ν t))))
      volume 0 T ∧
    G.regretFunctional T μ₀ m φ μ ν = ∫ t in (0 : ℝ)..T,
      μ t ⬝ᵥ (G.hamiltonian t (m t) (φ t) -
        (G.relaxedQ t (m t) (ν t) *ᵥ φ t + G.relaxedG t (m t) (ν t))) := by
  rw [FiniteStateMFG.isBellmanSolution_iff] at hφ
  rw [FiniteStateMFG.isLinearKolmogorovSolution_iff] at hμ
  let p : Fin d → (Fin d → ℝ) →L[ℝ] ℝ := fun i ↦ ContinuousLinearMap.proj i
  have hμ_cont : ContinuousOn μ (Set.Icc 0 T) := by
    simpa [Set.uIcc_of_le hT.le] using hμ.1.continuousOn
  have hμ_ac (i : Fin d) := (p i).lipschitzWith.comp_absolutelyContinuousOnInterval hμ.1
  have hφ_ac (i : Fin d) := (p i).lipschitzWith.comp_absolutelyContinuousOnInterval hφ.1
  have hμ_d (i : Fin d) : ∀ᵐ t, t ∈ Set.uIoc 0 T →
      HasDerivAt (fun s ↦ μ s i) ((μ t ᵥ* G.relaxedQ t (m t) (ν t)) i) t := by
    rw [← ae_restrict_iff' measurableSet_uIoc, Set.uIoc_of_le hT.le]
    filter_upwards [hμ.2.2] with t ht; exact (p i).hasFDerivAt.comp_hasDerivAt t ht
  have hφ_d (i : Fin d) : ∀ᵐ t, t ∈ Set.uIoc 0 T →
      HasDerivAt (fun s ↦ φ s i) (-G.hamiltonian t (m t) (φ t) i) t := by
    rw [← ae_restrict_iff' measurableSet_uIoc, Set.uIoc_of_le hT.le]
    filter_upwards [hφ.2] with t ht; exact (p i).hasFDerivAt.comp_hasDerivAt t ht
  have hint_H (i : Fin d) :
      IntervalIntegrable (fun t ↦ μ t i * G.hamiltonian t (m t) (φ t) i) volume 0 T := by
    convert (((hφ_ac i).intervalIntegrable_of_ae_hasDerivAt (hφ_d i)).continuousOn_mul
      (hμ_ac i).continuousOn).neg using 1; ext t; dsimp [p]; ring
  have hint_Q (i : Fin d) : IntervalIntegrable
      (fun t ↦ (μ t ᵥ* G.relaxedQ t (m t) (ν t)) i * φ t i) volume 0 T :=
    ((hμ_ac i).intervalIntegrable_of_ae_hasDerivAt (hμ_d i)).mul_continuousOn
      (hφ_ac i).continuousOn
  have hcoord (i : Fin d) : μ₀.weights i * φ 0 i - μ T i * φ T i =
      ∫ t in (0 : ℝ)..T, (μ t i * G.hamiltonian t (m t) (φ t) i -
        (μ t ᵥ* G.relaxedQ t (m t) (ν t)) i * φ t i) := by
    have hibp := (hμ_ac i).integral_mul_deriv_eq_deriv_mul_of_ae_hasDerivAt
      (hφ_ac i) (hμ_d i) (hφ_d i)
    simp only [Function.comp_apply, p, ContinuousLinearMap.proj_apply, hμ.2.1] at hibp
    simp_rw [mul_neg, intervalIntegral.integral_neg] at hibp
    rw [intervalIntegral.integral_sub (hint_H i) (hint_Q i)]; linarith
  have hint_HQ : IntervalIntegrable (fun t ↦ ∑ i : Fin d,
      (μ t i * G.hamiltonian t (m t) (φ t) i -
        (μ t ᵥ* G.relaxedQ t (m t) (ν t)) i * φ t i)) volume 0 T := by
    convert IntervalIntegrable.sum Finset.univ fun i _ ↦ (hint_H i).sub (hint_Q i) using 1
    ext t; simp
  have hint_G := intervalIntegrable_relaxedG_dot G hT hm hμ_cont hν
  have heq_integrand : (fun t ↦ (∑ i : Fin d, (μ t i * G.hamiltonian t (m t) (φ t) i -
        (μ t ᵥ* G.relaxedQ t (m t) (ν t)) i * φ t i)) -
        μ t ⬝ᵥ G.relaxedG t (m t) (ν t)) =
      fun t ↦ μ t ⬝ᵥ (G.hamiltonian t (m t) (φ t) -
        (G.relaxedQ t (m t) (ν t) *ᵥ φ t + G.relaxedG t (m t) (ν t))) := by
    ext t
    have hvm := Matrix.dotProduct_mulVec (μ t) (G.relaxedQ t (m t) (ν t)) (φ t)
    simp only [dotProduct, Pi.sub_apply, Pi.add_apply, mul_sub, mul_add,
      Finset.sum_sub_distrib, Finset.sum_add_distrib] at hvm ⊢
    linarith
  refine ⟨heq_integrand ▸ hint_HQ.sub hint_G, ?_⟩
  have hsum_eq : (⇑μ₀.weights) ⬝ᵥ φ 0 - μ T ⬝ᵥ φ T = ∫ t in (0 : ℝ)..T, ∑ i : Fin d,
      (μ t i * G.hamiltonian t (m t) (φ t) i -
        (μ t ᵥ* G.relaxedQ t (m t) (ν t)) i * φ t i) := by
    rw [show (⇑μ₀.weights) ⬝ᵥ φ 0 - μ T ⬝ᵥ φ T = ∑ i : Fin d, (μ₀.weights i * φ 0 i -
      μ T i * φ T i) from by simp [dotProduct, Finset.sum_sub_distrib]]
    simp_rw [hcoord]
    rw [← intervalIntegral.integral_finsetSum fun i _ ↦ (hint_H i).sub (hint_Q i)]
  rw [FiniteStateMFG.regretFunctional_def, hsum_eq,
    ← intervalIntegral.integral_sub hint_HQ hint_G, heq_integrand]

/-- General nonnegativity of the weighted regret functional `J(m, φ, μ, ν) ≥ 0` for any
continuous simplex-valued curve `m`, Bellman solution `φ`, weakly measurable strategy `ν`, and
linear Kolmogorov solution `μ`. -/
theorem regret_nonneg {T : ℝ} {U : Type*} {d : ℕ}
    [MetricSpace U] [CompactSpace U] [MeasurableSpace U] [Nonempty U] [BorelSpace U] [NeZero d]
    (G : FiniteStateMFG T U d) (hT : 0 < T) {μ₀ : Convexity.StdSimplex ℝ (Fin d)}
    {m : ℝ → Convexity.StdSimplex ℝ (Fin d)} (hm : ContinuousOn m (Set.Icc 0 T))
    {ν : ℝ → Fin d → ProbabilityMeasure U} (hν : IsWeaklyMeasurableStrategy ν)
    {φ μ : ℝ → Fin d → ℝ} (hφ : G.IsBellmanSolution m φ)
    (hμ : G.IsLinearKolmogorovSolution μ₀ m ν μ) :
    0 ≤ G.regretFunctional T μ₀ m φ μ ν := by
  rw [(regretFunctional_eq_integral_of_continuousOn G hT hm hν hφ hμ).2]
  refine intervalIntegral.integral_nonneg hT.le fun t ht ↦ Finset.sum_nonneg fun i _ ↦
    mul_nonneg (G.nonneg_of_isLinearKolmogorovSolution hT hμ ht i)
      (sub_nonneg.mpr (G.relaxedPayoff_le_hamiltonian ht (m t) (φ t) (ν t) i))

/-- Integrability and integration-by-parts formula expressing `regretFunctional` as the
`μ`-weighted Hamiltonian optimality gap (`Eq. (24)`). -/
theorem regretFunctional_eq_integral {T : ℝ} {U : Type*} {d : ℕ}
    [MetricSpace U] [CompactSpace U] [MeasurableSpace U] [Nonempty U] [BorelSpace U] [NeZero d]
    (G : FiniteStateMFG T U d) (hT : 0 < T) {m₀ mT μ₀ : Convexity.StdSimplex ℝ (Fin d)}
    {m : ℝ → Convexity.StdSimplex ℝ (Fin d)} {φ μ : ℝ → Fin d → ℝ} {η : YoungStrategy T hT U d}
    (hadm : G.IsAdmissibleControlTuple hT m₀ mT μ₀ m φ μ η) :
    IntervalIntegrable (fun t ↦ μ t ⬝ᵥ (G.hamiltonian t (m t) (φ t) -
        (G.relaxedQ t (m t) (η.kernel t) *ᵥ φ t + G.relaxedG t (m t) (η.kernel t))))
      volume 0 T ∧
    G.regretFunctional T μ₀ m φ μ η.kernel = ∫ t in (0 : ℝ)..T,
      μ t ⬝ᵥ (G.hamiltonian t (m t) (φ t) -
        (G.relaxedQ t (m t) (η.kernel t) *ᵥ φ t + G.relaxedG t (m t) (η.kernel t))) := by
  obtain ⟨hm, _, hφ, hμ⟩ := (G.isAdmissibleControlTuple_iff hT m₀ mT μ₀ m φ μ η).mp hadm
  have hm_w : ContinuousOn (fun t ↦ (⇑(m t).weights : Fin d → ℝ)) (Set.Icc 0 T) := by
    simpa [Set.uIcc_of_le hT.le] using ((G.isKolmogorovSolution_iff).mp hm).1.continuousOn
  have hm_cont : ContinuousOn m (Set.Icc 0 T) :=
    (Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin d)).continuousOn_iff.mpr hm_w
  exact regretFunctional_eq_integral_of_continuousOn G hT hm_cont
    η.isWeaklyMeasurableStrategy_kernel hφ hμ

/-- Every admissible 4-tuple has nonnegative weighted regret `J(m, φ, μ, η) ≥ 0`. -/
theorem regret_nonneg_of_admissible {T : ℝ} {U : Type*} {d : ℕ}
    [MetricSpace U] [CompactSpace U] [MeasurableSpace U] [Nonempty U] [BorelSpace U] [NeZero d]
    (G : FiniteStateMFG T U d) (hT : 0 < T) {m₀ mT μ₀ : Convexity.StdSimplex ℝ (Fin d)}
    {m : ℝ → Convexity.StdSimplex ℝ (Fin d)} {φ μ : ℝ → Fin d → ℝ} {η : YoungStrategy T hT U d}
    (hadm : G.IsAdmissibleControlTuple hT m₀ mT μ₀ m φ μ η) :
    0 ≤ G.regretFunctional T μ₀ m φ μ η.kernel := by
  obtain ⟨hm, _, hφ, hμ⟩ := (G.isAdmissibleControlTuple_iff hT m₀ mT μ₀ m φ μ η).mp hadm
  have hm_w : ContinuousOn (fun t ↦ (⇑(m t).weights : Fin d → ℝ)) (Set.Icc 0 T) := by
    simpa [Set.uIcc_of_le hT.le] using ((G.isKolmogorovSolution_iff).mp hm).1.continuousOn
  have hm_cont : ContinuousOn m (Set.Icc 0 T) :=
    (Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin d)).continuousOn_iff.mpr hm_w
  exact regret_nonneg G hT hm_cont η.isWeaklyMeasurableStrategy_kernel hφ hμ

/-- Every classical planning solution achieves zero weighted regret `J(m, φ, μ, η) = 0`. -/
theorem regret_eq_zero_of_isClassicalSolutionWith {T : ℝ} {U : Type*} {d : ℕ}
    [MetricSpace U] [CompactSpace U] [MeasurableSpace U] [Nonempty U] [BorelSpace U] [NeZero d]
    (G : FiniteStateMFG T U d) (hT : 0 < T) {m₀ mT μ₀ : Convexity.StdSimplex ℝ (Fin d)}
    {m : ℝ → Convexity.StdSimplex ℝ (Fin d)} {φ μ : ℝ → Fin d → ℝ} {η : YoungStrategy T hT U d}
    (hsol : G.IsClassicalSolutionWith hT m₀ mT η m φ)
    (hμ : G.IsLinearKolmogorovSolution μ₀ m η.kernel μ) :
    G.regretFunctional T μ₀ m φ μ η.kernel = 0 := by
  have hsol' := (G.isClassicalSolutionWith_iff hT m₀ mT η m φ).mp hsol
  have hadm : G.IsAdmissibleControlTuple hT m₀ mT μ₀ m φ μ η :=
    (G.isAdmissibleControlTuple_iff hT m₀ mT μ₀ m φ μ η).2
      ⟨hsol'.1, hsol'.2.1, hsol'.2.2.1, hμ⟩
  rw [(regretFunctional_eq_integral G hT hadm).2, intervalIntegral.integral_of_le hT.le]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [hsol'.2.2.2] with t hopt
  rw [FiniteStateMFG.isOptimalControl_iff] at hopt
  simp [hopt]

end RegretIdentity

/-! ### 2. Reduction to Canonical Solution Maps and Weakly Measurable Bridge (`§3`, `§6`) -/

section CanonicalReduction

variable {T : ℝ} {U : Type*} {d : ℕ}
  [MetricSpace U] [CompactSpace U] [MeasurableSpace U] [Nonempty U] [BorelSpace U] [NeZero d]

/-- Any admissible tuple `(m, φ, μ, η)` agrees on `[0, T]` with the canonical ODE solution maps
`kolmogorovAt`, `bellmanAt`, and `linearKolmogorovAt`, and has `regretFunctional = regretAt`. -/
theorem eqOn_and_regretAt_of_isAdmissibleControlTuple (G : FiniteStateMFG T U d) (hT : 0 < T)
    {m₀ mT μ₀ : Convexity.StdSimplex ℝ (Fin d)}
    {m : ℝ → Convexity.StdSimplex ℝ (Fin d)} {φ μ : ℝ → Fin d → ℝ} {η : YoungStrategy T hT U d}
    (hadm : G.IsAdmissibleControlTuple hT m₀ mT μ₀ m φ μ η) :
    Set.EqOn m (G.kolmogorovAt hT m₀ η) (Set.Icc 0 T) ∧
      G.kolmogorovAt hT m₀ η T = mT ∧
      Set.EqOn φ (G.bellmanAt hT m₀ η (φ T)) (Set.Icc 0 T) ∧
      Set.EqOn μ (G.linearKolmogorovAt hT m₀ μ₀ η) (Set.Icc 0 T) ∧
      G.regretFunctional T μ₀ m φ μ η.kernel = G.regretAt hT m₀ μ₀ (η, φ T) := by
  obtain ⟨hm, hmT, hφ, hμ⟩ := (G.isAdmissibleControlTuple_iff hT m₀ mT μ₀ m φ μ η).mp hadm
  have hm_eq : Set.EqOn m (G.kolmogorovAt hT m₀ η) (Set.Icc 0 T) := by
    intro t ht
    simpa only [kolmogorovAt_def] using
      G.eqOn_kolmogorovSol hT η.isWeaklyMeasurableStrategy_kernel hm ht
  have hmT_at : G.kolmogorovAt hT m₀ η T = mT :=
    (hm_eq ⟨hT.le, le_rfl⟩).symm.trans hmT
  have hm_ae_Ioc : ∀ᵐ t ∂(volume.restrict (Set.Ioc (0 : ℝ) T)),
      m t = G.kolmogorovAt hT m₀ η t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact hm_eq (Set.Ioc_subset_Icc_self ht)
  have hφ_at : G.IsBellmanSolution (G.kolmogorovAt hT m₀ η) φ := by
    rw [FiniteStateMFG.isBellmanSolution_iff] at hφ ⊢
    refine ⟨hφ.1, ?_⟩
    filter_upwards [hφ.2, hm_ae_Ioc] with t ht hm_t
    simpa [hm_t] using ht
  have hφ_eq : Set.EqOn φ (G.bellmanAt hT m₀ η (φ T)) (Set.Icc 0 T) := by
    intro t ht
    simpa only [bellmanAt_def] using
      G.eqOn_bellmanSol hT (G.continuousOn_kolmogorovAt hT m₀ η) hφ_at rfl ht
  have hμ_at : G.IsLinearKolmogorovSolution μ₀ (G.kolmogorovAt hT m₀ η) η.kernel μ := by
    rw [FiniteStateMFG.isLinearKolmogorovSolution_iff] at hμ ⊢
    refine ⟨hμ.1, hμ.2.1, ?_⟩
    filter_upwards [hμ.2.2, hm_ae_Ioc] with t ht hm_t
    simpa [hm_t] using ht
  have hμ_eq : Set.EqOn μ (G.linearKolmogorovAt hT m₀ μ₀ η) (Set.Icc 0 T) := by
    intro t ht
    simpa only [linearKolmogorovAt_def] using
      G.eqOn_linearKolmogorovSol hT (G.continuousOn_kolmogorovAt hT m₀ η)
        η.isWeaklyMeasurableStrategy_kernel hμ_at ht
  refine ⟨hm_eq, hmT_at, hφ_eq, hμ_eq, ?_⟩
  rw [FiniteStateMFG.regretFunctional_def, FiniteStateMFG.regretAt_def,
    FiniteStateMFG.regretFunctional_def]
  have h0 : φ 0 = G.bellmanAt hT m₀ η (φ T) 0 := hφ_eq ⟨le_rfl, hT.le⟩
  have hT_μ : μ T = G.linearKolmogorovAt hT m₀ μ₀ η T := hμ_eq ⟨hT.le, le_rfl⟩
  have hint :
      (∫ t in (0 : ℝ)..T, μ t ⬝ᵥ G.relaxedG t (m t) (η.kernel t)) =
        ∫ t in (0 : ℝ)..T, G.linearKolmogorovAt hT m₀ μ₀ η t ⬝ᵥ
          G.relaxedG t (G.kolmogorovAt hT m₀ η t) (η.kernel t) := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le hT.le] at ht
    rw [hμ_eq ht, hm_eq ht]
  rw [h0, hT_μ, hint, bellmanAt_terminal]

/-- Any pair `(η, φT)` satisfying the terminal condition `kolmogorovAt hT m₀ η T = mT` gives an
admissible control tuple `(kolmogorovAt, bellmanAt, linearKolmogorovAt, η)`. -/
theorem isAdmissibleControlTuple_at (G : FiniteStateMFG T U d) (hT : 0 < T)
    (m₀ mT μ₀ : Convexity.StdSimplex ℝ (Fin d)) (η : YoungStrategy T hT U d)
    (hT_eq : G.kolmogorovAt hT m₀ η T = mT) (φT : Fin d → ℝ) :
    G.IsAdmissibleControlTuple hT m₀ mT μ₀ (G.kolmogorovAt hT m₀ η)
      (G.bellmanAt hT m₀ η φT) (G.linearKolmogorovAt hT m₀ μ₀ η) η := by
  rw [FiniteStateMFG.isAdmissibleControlTuple_iff]
  refine ⟨?_, hT_eq, ?_, ?_⟩
  · simpa only [kolmogorovAt_eq] using
      G.isKolmogorovSolution_kolmogorovSol hT m₀ η.kernel η.isWeaklyMeasurableStrategy_kernel
  · simpa only [bellmanAt_eq] using
      G.isBellmanSolution_bellmanSol hT (G.kolmogorovAt hT m₀ η)
        (G.continuousOn_kolmogorovAt hT m₀ η) φT
  · simpa only [linearKolmogorovAt_eq] using
      G.isLinearKolmogorovSolution_linearKolmogorovSol hT μ₀ (G.kolmogorovAt hT m₀ η)
        (G.continuousOn_kolmogorovAt hT m₀ η) η.kernel η.isWeaklyMeasurableStrategy_kernel

omit [NeZero d] in
private lemma kernel_ae_eq_of_weaklyMeasurable (hT : 0 < T)
    {ν : ℝ → Fin d → ProbabilityMeasure U} (hν : IsWeaklyMeasurableStrategy ν) :
    ∀ᵐ t ∂(volume.restrict (Set.Ioc (0 : ℝ) T)),
      (YoungStrategy.ofWeaklyMeasurable hT ν hν).kernel t = ν t := by
  have hae (i : Fin d) : ∀ᵐ t ∂(volume.restrict (Set.Ioc (0 : ℝ) T)),
      (YoungStrategy.ofWeaklyMeasurable hT ν hν).kernel t i = ν t i :=
    ae_mono (Measure.restrict_mono Set.Ioc_subset_Icc_self le_rfl)
      (YoungStrategy.ofWeaklyMeasurable_kernel_ae hT ν hν i)
  filter_upwards [ae_all_iff.mpr hae] with t ht
  exact funext ht

omit [NeZero d] in
/-- Kolmogorov trajectory bridge between a weakly measurable strategy `ν` and its associated
Young measure `YoungStrategy.ofWeaklyMeasurable hT ν hν`. -/
theorem isKolmogorovSolution_ofWeaklyMeasurable_iff (G : FiniteStateMFG T U d) (hT : 0 < T)
    (m₀ : Convexity.StdSimplex ℝ (Fin d)) {ν : ℝ → Fin d → ProbabilityMeasure U}
    (hν : IsWeaklyMeasurableStrategy ν) (m : ℝ → Convexity.StdSimplex ℝ (Fin d)) :
    G.IsKolmogorovSolution m₀ (YoungStrategy.ofWeaklyMeasurable hT ν hν).kernel m ↔
      G.IsKolmogorovSolution m₀ ν m := by
  rw [FiniteStateMFG.isKolmogorovSolution_iff, FiniteStateMFG.isKolmogorovSolution_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  have hae := kernel_ae_eq_of_weaklyMeasurable (T := T) (U := U) (d := d) hT hν
  constructor
  · intro h
    filter_upwards [h, hae] with t ht hkt
    rwa [← hkt]
  · intro h
    filter_upwards [h, hae] with t ht hkt
    rwa [hkt]

omit [NeZero d] in
/-- Classical planning solution bridge between a weakly measurable strategy `ν` and its
associated Young measure `YoungStrategy.ofWeaklyMeasurable hT ν hν` (`§3`). -/
theorem isClassicalSolution_ofWeaklyMeasurable_iff (G : FiniteStateMFG T U d) (hT : 0 < T)
    (m₀ mT : Convexity.StdSimplex ℝ (Fin d)) {ν : ℝ → Fin d → ProbabilityMeasure U}
    (hν : IsWeaklyMeasurableStrategy ν) :
    G.IsClassicalSolution hT m₀ mT (YoungStrategy.ofWeaklyMeasurable hT ν hν) ↔
      ∃ (m : ℝ → Convexity.StdSimplex ℝ (Fin d)) (φ : ℝ → Fin d → ℝ),
        G.IsKolmogorovSolution m₀ ν m ∧ m T = mT ∧ G.IsBellmanSolution m φ ∧
        ∀ᵐ t ∂(volume.restrict (Set.Ioc (0 : ℝ) T)), G.IsOptimalControl t (m t) (φ t) (ν t) := by
  have hae := kernel_ae_eq_of_weaklyMeasurable (T := T) (U := U) (d := d) hT hν
  rw [FiniteStateMFG.isClassicalSolution_iff_exists_with]
  refine exists₂_congr fun m φ ↦ ?_
  rw [FiniteStateMFG.isClassicalSolutionWith_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨hm, hmT, hφ, hopt⟩
    refine ⟨(G.isKolmogorovSolution_ofWeaklyMeasurable_iff hT m₀ hν m).mp hm, hmT, hφ, ?_⟩
    filter_upwards [hopt, hae] with t ht hkt
    rwa [← hkt]
  · rintro ⟨hm, hmT, hφ, hopt⟩
    refine ⟨(G.isKolmogorovSolution_ofWeaklyMeasurable_iff hT m₀ hν m).mpr hm, hmT, hφ, ?_⟩
    filter_upwards [hopt, hae] with t ht hkt
    rwa [hkt]

omit [NeZero d] in
/-- Reachability condition `(C4)` holds for `YoungStrategy` iff it holds for some weakly
measurable randomized feedback strategy `ν : ℝ → Fin d → 𝒫(U)`. -/
theorem isReachable_iff_exists_weaklyMeasurable (G : FiniteStateMFG T U d) (hT : 0 < T)
    (m₀ mT : Convexity.StdSimplex ℝ (Fin d)) :
    G.IsReachable hT m₀ mT ↔
      ∃ (ν : ℝ → Fin d → ProbabilityMeasure U) (m : ℝ → Convexity.StdSimplex ℝ (Fin d)),
        IsWeaklyMeasurableStrategy ν ∧ G.IsKolmogorovSolution m₀ ν m ∧ m T = mT := by
  rw [FiniteStateMFG.isReachable_iff]
  constructor
  · rintro ⟨η, m, hm, hmT⟩
    exact ⟨η.kernel, m, η.isWeaklyMeasurableStrategy_kernel, hm, hmT⟩
  · rintro ⟨ν, m, hν, hm, hmT⟩
    exact ⟨YoungStrategy.ofWeaklyMeasurable hT ν hν, m,
      (G.isKolmogorovSolution_ofWeaklyMeasurable_iff hT m₀ hν m).2 hm, hmT⟩

end CanonicalReduction

/-! ### 3. Equivalent Optimal Control Reformulation (Theorem 5.1) -/

section EquivalentControl

variable {T : ℝ} {U : Type*} {d : ℕ}
  [MetricSpace U] [CompactSpace U] [MeasurableSpace U] [Nonempty U] [BorelSpace U] [NeZero d]

/-- Forward implication of Theorem 5.1: every classical planning solution lifts to an optimal
control tuple with zero weighted regret. -/
theorem isOptimalControlTuple_of_isClassicalSolution (G : FiniteStateMFG T U d) (hT : 0 < T)
    {m₀ mT μ₀ : Convexity.StdSimplex ℝ (Fin d)} {η : YoungStrategy T hT U d}
    (hsol : G.IsClassicalSolution hT m₀ mT η) :
    ∃ (m : ℝ → Convexity.StdSimplex ℝ (Fin d)) (φ μ : ℝ → Fin d → ℝ),
      G.IsOptimalControlTuple hT m₀ mT μ₀ m φ μ η ∧
        G.regretFunctional T μ₀ m φ μ η.kernel = 0 := by
  obtain ⟨m, φ, hwith⟩ := (G.isClassicalSolution_iff_exists_with hT m₀ mT η).mp hsol
  have hwith' := (G.isClassicalSolutionWith_iff hT m₀ mT η m φ).mp hwith
  have hm_c : ContinuousOn m (Set.Icc 0 T) := by
    have hm_w : ContinuousOn (fun t ↦ (⇑(m t).weights : Fin d → ℝ)) (Set.Icc 0 T) := by
      simpa [Set.uIcc_of_le hT.le] using ((G.isKolmogorovSolution_iff).mp hwith'.1).1.continuousOn
    exact (Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin d)).continuousOn_iff.mpr hm_w
  let μ := G.linearKolmogorovSol hT μ₀ m hm_c η.kernel η.isWeaklyMeasurableStrategy_kernel
  have hμ : G.IsLinearKolmogorovSolution μ₀ m η.kernel μ :=
    G.isLinearKolmogorovSolution_linearKolmogorovSol hT μ₀ m hm_c η.kernel
      η.isWeaklyMeasurableStrategy_kernel
  have hzero := G.regret_eq_zero_of_isClassicalSolutionWith hT hwith hμ
  refine ⟨m, φ, μ, (G.isOptimalControlTuple_iff hT m₀ mT μ₀ m φ μ η).2
    ⟨(G.isAdmissibleControlTuple_iff hT m₀ mT μ₀ m φ μ η).2
      ⟨hwith'.1, hwith'.2.1, hwith'.2.2.1, hμ⟩, fun m' φ' μ' η' hadm' ↦ ?_⟩, hzero⟩
  rw [hzero]
  exact G.regret_nonneg_of_admissible hT hadm'

/-- Backward implication of Theorem 5.1: any admissible control tuple with zero weighted regret
induces a classical planning solution when `μ₀` is strictly positive. -/
theorem isClassicalSolutionWith_of_admissible_regret_eq_zero (G : FiniteStateMFG T U d)
    (hT : 0 < T) {m₀ mT μ₀ : Convexity.StdSimplex ℝ (Fin d)} (hμ₀ : IsStrictlyPositive μ₀)
    {m : ℝ → Convexity.StdSimplex ℝ (Fin d)} {φ μ : ℝ → Fin d → ℝ} {η : YoungStrategy T hT U d}
    (hadm : G.IsAdmissibleControlTuple hT m₀ mT μ₀ m φ μ η)
    (hzero : G.regretFunctional T μ₀ m φ μ η.kernel = 0) :
    G.IsClassicalSolutionWith hT m₀ mT η m φ := by
  obtain ⟨hint, heq⟩ := G.regretFunctional_eq_integral hT hadm
  rw [hzero] at heq
  let F : ℝ → ℝ := fun t ↦ μ t ⬝ᵥ (G.hamiltonian t (m t) (φ t) -
    (G.relaxedQ t (m t) (η.kernel t) *ᵥ φ t + G.relaxedG t (m t) (η.kernel t)))
  obtain ⟨hm, hmT, hφ, hμ⟩ := (G.isAdmissibleControlTuple_iff hT m₀ mT μ₀ m φ μ η).mp hadm
  have hF_nn : 0 ≤ᵐ[volume.restrict (Set.Ioc (0 : ℝ) T)] F := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have ht_Icc : t ∈ Set.Icc (0 : ℝ) T := Set.Ioc_subset_Icc_self ht
    exact Finset.sum_nonneg fun i _ ↦
      mul_nonneg (G.nonneg_of_isLinearKolmogorovSolution hT hμ ht_Icc i)
        (sub_nonneg.mpr (G.relaxedPayoff_le_hamiltonian ht_Icc (m t) (φ t) (η.kernel t) i))
  have hae_zero : F =ᵐ[volume.restrict (Set.Ioc (0 : ℝ) T)] 0 :=
    (intervalIntegral.integral_eq_zero_iff_of_le_of_nonneg_ae hT.le hF_nn hint).mp heq.symm
  rw [FiniteStateMFG.isClassicalSolutionWith_iff]
  refine ⟨hm, hmT, hφ, ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioc, hae_zero] with t ht hFt
  have ht_Icc : t ∈ Set.Icc (0 : ℝ) T := Set.Ioc_subset_Icc_self ht
  rw [FiniteStateMFG.isOptimalControl_iff_forall]
  have hsum : ∑ i : Fin d, μ t i * (G.hamiltonian t (m t) (φ t) i -
      (G.relaxedQ t (m t) (η.kernel t) *ᵥ φ t + G.relaxedG t (m t) (η.kernel t)) i) = 0 := hFt
  have hterm_nn : ∀ i ∈ Finset.univ, 0 ≤ μ t i * (G.hamiltonian t (m t) (φ t) i -
      (G.relaxedQ t (m t) (η.kernel t) *ᵥ φ t + G.relaxedG t (m t) (η.kernel t)) i) :=
    fun i _ ↦ mul_nonneg (G.nonneg_of_isLinearKolmogorovSolution hT hμ ht_Icc i)
      (sub_nonneg.mpr (G.relaxedPayoff_le_hamiltonian ht_Icc (m t) (φ t) (η.kernel t) i))
  have hzero_each := (Finset.sum_eq_zero_iff_of_nonneg hterm_nn).mp hsum
  intro i
  have hpos : 0 < μ t i :=
    G.pos_of_isLinearKolmogorovSolution_of_isStrictlyPositive hT hμ₀ hμ ht_Icc i
  have hi := (mul_eq_zero.mp (hzero_each i (Finset.mem_univ i))).resolve_left hpos.ne'
  exact (sub_eq_zero.mp hi).symm

/-- **Theorem 5.1 (`§5`):** for any `μ₀ ∈ Σ^d` with strictly positive
coordinates, `η` is a classical planning solution if and only if it extends to an optimal
control tuple `(m, φ, μ, η)` minimizing `J` with `J(m, φ, μ, η) = 0`. -/
theorem isClassicalSolution_iff_exists_isOptimalControlTuple
    (G : FiniteStateMFG T U d) (hT : 0 < T) {m₀ mT μ₀ : Convexity.StdSimplex ℝ (Fin d)}
    (hμ₀ : IsStrictlyPositive μ₀) (η : YoungStrategy T hT U d) :
    G.IsClassicalSolution hT m₀ mT η ↔
      ∃ (m : ℝ → Convexity.StdSimplex ℝ (Fin d)) (φ μ : ℝ → Fin d → ℝ),
        G.IsOptimalControlTuple hT m₀ mT μ₀ m φ μ η ∧
          G.regretFunctional T μ₀ m φ μ η.kernel = 0 := by
  constructor
  · exact G.isOptimalControlTuple_of_isClassicalSolution hT
  · rintro ⟨m, φ, μ, hopt, hzero⟩
    have hadm := ((G.isOptimalControlTuple_iff hT m₀ mT μ₀ m φ μ η).mp hopt).1
    exact (G.isClassicalSolution_iff_exists_with hT m₀ mT η).2
      ⟨m, φ, G.isClassicalSolutionWith_of_admissible_regret_eq_zero hT hμ₀ hadm hzero⟩

end EquivalentControl

end FiniteStateMFG

/-! ### 4. Counterexample for Non-Positive `μ₀` (Remark 5.3) -/

section RemarkNonzero

private abbrev remNonzeroU : Type := Set.Icc (0 : ℝ) 1

private def remNonzeroQ (_t : ℝ) (_m : Convexity.StdSimplex ℝ (Fin 2)) (_u : remNonzeroU) :
    Matrix (Fin 2) (Fin 2) ℝ := 0

private def remNonzeroG (_t : ℝ) (_m : Convexity.StdSimplex ℝ (Fin 2)) (u : remNonzeroU) :
    Fin 2 → ℝ := ![u.1, 0]

private def remNonzeroGame : FiniteStateMFG 1 remNonzeroU 2 where
  Q := remNonzeroQ
  g := remNonzeroG
  kolmogorov _ _ _ _ := by
    rw [Matrix.isKolmogorov_iff]
    refine ⟨Matrix.isMetzler_iff.2 fun i j _ ↦ ?_, fun j ↦ ?_⟩ <;> simp [remNonzeroQ]
  continuous_Q := by
    rw [show (fun p : Set.Icc (0 : ℝ) 1 × Convexity.StdSimplex ℝ (Fin 2) × remNonzeroU ↦
        remNonzeroQ p.1.1 p.2.1 p.2.2) = 0 from funext fun _ ↦ rfl]
    exact continuous_const
  continuous_g := by
    have hu : Continuous (fun p : Set.Icc (0 : ℝ) 1 × Convexity.StdSimplex ℝ (Fin 2) ×
        remNonzeroU ↦ p.2.2.1) := continuous_subtype_val.comp continuous_snd.snd
    refine continuous_pi fun i ↦ ?_
    fin_cases i <;> simp only [remNonzeroG]
    · exact hu
    · exact continuous_const
  lipschitz_Q := ⟨0, fun _ _ _ _ _ _ _ ↦ by simp [remNonzeroQ]⟩

@[simp] private theorem remNonzeroGame_Q : remNonzeroGame.Q = remNonzeroQ := by rw [remNonzeroGame]
@[simp] private theorem remNonzeroGame_g : remNonzeroGame.g = remNonzeroG := by rw [remNonzeroGame]

private def remNonzeroM0 : Convexity.StdSimplex ℝ (Fin 2) :=
  simplexOfVec ![1 / 2, 1 / 2] (fun i ↦ by fin_cases i <;> norm_num)
    (by simp [Fin.sum_univ_two]; norm_num)

private def remNonzeroMu0 : Convexity.StdSimplex ℝ (Fin 2) :=
  simplexOfVec ![0, 1] (fun i ↦ by fin_cases i <;> norm_num) (by simp [Fin.sum_univ_two])

private def remNonzeroEta0 : YoungStrategy 1 zero_lt_one remNonzeroU 2 where
  measure _ := (timeProb 1 zero_lt_one).map
    fun t ↦ (t, (⟨0, le_rfl, zero_le_one⟩ : remNonzeroU))
  fst_eq _ := by
    apply ProbabilityMeasure.toMeasure_injective
    simp only [ProbabilityMeasure.toMeasure_map, toMeasure_timeProb]
    have hg : Measurable (fun t : Set.Icc (0 : ℝ) 1 ↦
        (t, (⟨0, le_rfl, zero_le_one⟩ : remNonzeroU))) :=
      measurable_id.prodMk measurable_const
    rw [Measure.map_map measurable_fst hg]; simp [Function.comp_def]

private theorem remNonzeroEta0_kernel_ae (i : Fin 2) :
    ∀ᵐ t ∂(volume.restrict (Set.Ioc (0 : ℝ) 1)),
      (remNonzeroEta0.kernel t i : Measure remNonzeroU) =
        Measure.dirac (⟨0, le_rfl, zero_le_one⟩ : remNonzeroU) := by
  have : IsProbabilityMeasure (timeMeasure 1) := isProbabilityMeasure_timeMeasure zero_lt_one
  let u₀ : Set.Icc (0 : ℝ) 1 → remNonzeroU := fun _ ↦ ⟨0, le_rfl, zero_le_one⟩
  let ρ : Measure (Set.Icc (0 : ℝ) 1 × remNonzeroU) :=
    (remNonzeroEta0.measure i : Measure (Set.Icc (0 : ℝ) 1 × remNonzeroU))
  have hρ_fst : ρ.fst = timeMeasure 1 := by
    have hfst := congrArg ProbabilityMeasure.toMeasure (remNonzeroEta0.fst_eq i)
    simp only [ProbabilityMeasure.toMeasure_map, toMeasure_timeProb] at hfst
    exact hfst
  have hρ_eq : ρ = ρ.fst ⊗ₘ Kernel.deterministic u₀ measurable_const := by
    rw [hρ_fst, Measure.compProd_deterministic measurable_const]
    dsimp only [ρ, remNonzeroEta0, u₀]; simp
  have hcond := ProbabilityTheory.eq_condKernel_of_measure_eq_compProd
    (Kernel.deterministic u₀ measurable_const) hρ_eq
  rw [hρ_fst] at hcond
  rw [ae_iff] at hcond ⊢
  have hem := MeasurableEmbedding.subtype_coe (measurableSet_Icc (a := (0 : ℝ)) (b := 1))
  have h1 : timeMeasure 1 {t : Set.Icc (0 : ℝ) 1 |
      ¬((remNonzeroEta0.kernel t.1 i : Measure remNonzeroU) =
        Measure.dirac (⟨0, le_rfl, zero_le_one⟩ : remNonzeroU))} = 0 := by
    convert hcond using 2; ext t
    dsimp only [ρ]
    simp only [Set.mem_ofPred_eq, YoungStrategy.kernel_apply_of_mem _ t.2 i,
      Kernel.deterministic_apply measurable_const t, u₀, eq_comm]
  rw [timeMeasure_def, hem.comap_apply, TauCeti.Probability.uniformMeasure_apply] at h1
  norm_num at h1
  have himg : (Subtype.val '' {t : Set.Icc (0 : ℝ) 1 |
        ¬((remNonzeroEta0.kernel t.1 i : Measure remNonzeroU) =
          Measure.dirac (0 : remNonzeroU))}) ∩ Set.Ioc (0 : ℝ) 1 =
      {x : ℝ | ¬((remNonzeroEta0.kernel x i : Measure remNonzeroU) =
        Measure.dirac (0 : remNonzeroU))} ∩ Set.Ioc (0 : ℝ) 1 := by
    ext x; simp only [Set.mem_inter_iff, Set.mem_image, Set.mem_ofPred_eq, Subtype.exists]
    exact ⟨fun ⟨⟨_, _, hy, heq⟩, hx⟩ ↦ ⟨heq ▸ hy, hx⟩,
      fun ⟨hxP, hx⟩ ↦ ⟨⟨x, Set.Ioc_subset_Icc_self hx, hxP, rfl⟩, hx⟩⟩
  rw [himg, ← Measure.restrict_apply' measurableSet_Ioc] at h1
  exact h1

private theorem remNonzeroGame_hamiltonian (t : ℝ) (m : Convexity.StdSimplex ℝ (Fin 2))
    (φ : Fin 2 → ℝ) : remNonzeroGame.hamiltonian t m φ = ![1, 0] := by
  ext i; rw [FiniteStateMFG.hamiltonian_apply]; fin_cases i
  · dsimp only
    refine le_antisymm (ciSup_le fun u ↦ by simp [remNonzeroQ, remNonzeroG, u.2.2]) ?_
    have hbd : BddAbove (Set.range fun u : remNonzeroU ↦
        ∑ j : Fin 2, remNonzeroGame.Q t m u 0 j * φ j + remNonzeroGame.g t m u 0) :=
      ⟨1, by rintro _ ⟨u, rfl⟩; simp [remNonzeroQ, remNonzeroG, u.2.2]⟩
    exact le_trans (by simp [remNonzeroQ, remNonzeroG])
      (le_ciSup hbd (⟨1, zero_le_one, le_rfl⟩ : remNonzeroU))
  · dsimp only; simp [remNonzeroQ, remNonzeroG]

/-- **Remark 5.3 (`§5`):** the strict positivity hypothesis `IsStrictlyPositive μ₀` is essential
for Theorem 5.1: even when `(C1)–(C4)` hold and `m₀` is strictly positive, taking `μ₀ = (0, 1)`
yields a zero-regret optimal control tuple whose strategy fails to be a classical planning
solution. -/
theorem not_th_equivalent_without_isStrictlyPositive :
    ∃ (T : ℝ) (hT : 0 < T) (U : Type) (_ : MetricSpace U) (_ : CompactSpace U) (_ : Nonempty U)
      (_ : MeasurableSpace U) (_ : BorelSpace U) (d : ℕ) (_ : NeZero d)
      (G : FiniteStateMFG T U d) (m₀ mT μ₀ : Convexity.StdSimplex ℝ (Fin d)),
      G.IsReachable hT m₀ mT ∧ ¬ IsStrictlyPositive μ₀ ∧
        ∃ (m : ℝ → Convexity.StdSimplex ℝ (Fin d)) (φ μ : ℝ → Fin d → ℝ)
          (η : YoungStrategy T hT U d),
          G.IsOptimalControlTuple hT m₀ mT μ₀ m φ μ η ∧
            G.regretFunctional T μ₀ m φ μ η.kernel = 0 ∧
            ¬ G.IsClassicalSolution hT m₀ mT η := by
  let m : ℝ → Convexity.StdSimplex ℝ (Fin 2) := fun _ ↦ remNonzeroM0
  let φ : ℝ → Fin 2 → ℝ := fun t ↦ ![1 - t, 0]
  let μ : ℝ → Fin 2 → ℝ := fun _ ↦ ⇑remNonzeroMu0.weights
  have hm : remNonzeroGame.IsKolmogorovSolution remNonzeroM0 remNonzeroEta0.kernel m := by
    rw [FiniteStateMFG.isKolmogorovSolution_iff]
    refine ⟨(LipschitzWith.const (⇑remNonzeroM0.weights : Fin 2 → ℝ)).lipschitzOnWith
        |>.absolutelyContinuousOnInterval, rfl, Eventually.of_forall fun t ↦ ?_⟩
    have hvec : (⇑remNonzeroM0.weights) ᵥ*
        remNonzeroGame.relaxedQ t remNonzeroM0 (remNonzeroEta0.kernel t) = 0 := by
      ext j; simp [Matrix.vecMul, dotProduct, FiniteStateMFG.relaxedQ_apply, remNonzeroQ]
    simpa [m, hvec] using hasDerivAt_const t (⇑remNonzeroM0.weights : Fin 2 → ℝ)
  have hφ : remNonzeroGame.IsBellmanSolution m φ := by
    rw [FiniteStateMFG.isBellmanSolution_iff]
    have hφ_cd : ContDiff ℝ 1 φ := contDiff_pi.2 fun i ↦ by
      fin_cases i
      · exact contDiff_const.sub contDiff_id
      · exact contDiff_const
    refine ⟨hφ_cd.contDiffOn.absolutelyContinuousOnInterval, Eventually.of_forall fun t ↦ ?_⟩
    rw [remNonzeroGame_hamiltonian, hasDerivAt_pi]
    intro i; fin_cases i
    · dsimp only
      convert (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t) using 1
      · rfl
      · simp
    · simpa [φ] using hasDerivAt_const t (0 : ℝ)
  have hμ : remNonzeroGame.IsLinearKolmogorovSolution remNonzeroMu0 m remNonzeroEta0.kernel μ := by
    rw [FiniteStateMFG.isLinearKolmogorovSolution_iff]
    refine ⟨(LipschitzWith.const (⇑remNonzeroMu0.weights : Fin 2 → ℝ)).lipschitzOnWith
        |>.absolutelyContinuousOnInterval, rfl, Eventually.of_forall fun t ↦ ?_⟩
    have hvec : μ t ᵥ* remNonzeroGame.relaxedQ t (m t) (remNonzeroEta0.kernel t) = 0 := by
      ext j; simp [Matrix.vecMul, dotProduct, FiniteStateMFG.relaxedQ_apply, remNonzeroQ]
    simpa [μ, hvec] using hasDerivAt_const t (⇑remNonzeroMu0.weights : Fin 2 → ℝ)
  have hadm : remNonzeroGame.IsAdmissibleControlTuple zero_lt_one remNonzeroM0 remNonzeroM0
      remNonzeroMu0 m φ μ remNonzeroEta0 :=
    (remNonzeroGame.isAdmissibleControlTuple_iff zero_lt_one remNonzeroM0 remNonzeroM0
      remNonzeroMu0 m φ μ remNonzeroEta0).2 ⟨hm, rfl, hφ, hμ⟩
  have hzero : remNonzeroGame.regretFunctional 1 remNonzeroMu0 m φ μ remNonzeroEta0.kernel = 0 := by
    rw [FiniteStateMFG.regretFunctional_def]
    have h0 : (⇑remNonzeroMu0.weights) ⬝ᵥ φ 0 = 0 := by
      simp [dotProduct, Fin.sum_univ_two, remNonzeroMu0, φ]
    have h1 : μ 1 ⬝ᵥ φ 1 = 0 := by
      simp [dotProduct, Fin.sum_univ_two, μ, remNonzeroMu0, φ]
    have hint : ∫ t in (0 : ℝ)..1,
        μ t ⬝ᵥ remNonzeroGame.relaxedG t (m t) (remNonzeroEta0.kernel t) = 0 := by
      have hfn : (fun t ↦ μ t ⬝ᵥ remNonzeroGame.relaxedG t (m t) (remNonzeroEta0.kernel t)) =
          0 := by
        ext t
        simp [dotProduct, Fin.sum_univ_two, μ, remNonzeroMu0, FiniteStateMFG.relaxedG_apply,
          remNonzeroG]
      rw [hfn]; exact intervalIntegral.integral_zero
    rw [h0, h1, hint]; norm_num
  refine ⟨1, zero_lt_one, remNonzeroU, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, 2, inferInstance, remNonzeroGame, remNonzeroM0, remNonzeroM0, remNonzeroMu0,
    (remNonzeroGame.isReachable_iff zero_lt_one remNonzeroM0 remNonzeroM0).2
      ⟨remNonzeroEta0, m, hm, rfl⟩,
    ?_, m, φ, μ, remNonzeroEta0,
    (remNonzeroGame.isOptimalControlTuple_iff zero_lt_one remNonzeroM0 remNonzeroM0
      remNonzeroMu0 m φ μ remNonzeroEta0).2 ⟨hadm, fun _ _ _ _ hadm' ↦ by
        rw [hzero]; exact remNonzeroGame.regret_nonneg_of_admissible zero_lt_one hadm'⟩,
    hzero, ?_⟩
  · intro hpos
    have h0 := (isStrictlyPositive_iff.mp hpos) 0
    simp [remNonzeroMu0] at h0
  · rw [FiniteStateMFG.isClassicalSolution_iff]
    rintro ⟨m', φ', _, _, _, hopt⟩
    have hae : ∀ᵐ t ∂(volume.restrict (Set.Ioc (0 : ℝ) 1)),
        (remNonzeroEta0.kernel t 0 : Measure remNonzeroU) =
          Measure.dirac (⟨0, le_rfl, zero_le_one⟩ : remNonzeroU) ∧
        remNonzeroGame.IsOptimalControl t (m' t) (φ' t) (remNonzeroEta0.kernel t) := by
      filter_upwards [remNonzeroEta0_kernel_ae 0, hopt] with t hk ho; exact ⟨hk, ho⟩
    have _ : (ae (volume.restrict (Set.Ioc (0 : ℝ) 1))).NeBot := ae_neBot.2 fun h ↦ by
      have hu := congrArg (fun ν : Measure ℝ ↦ ν Set.univ) h; simp [Real.volume_Ioc] at hu
    obtain ⟨t, hk0, ho⟩ := hae.exists
    have h0 := (FiniteStateMFG.isOptimalControl_iff_forall _ _ _ _ _).mp ho 0
    simp only [Pi.add_apply, Matrix.mulVec, dotProduct, FiniteStateMFG.relaxedQ_apply,
      FiniteStateMFG.relaxedG_apply, remNonzeroGame_Q, remNonzeroGame_g, remNonzeroQ, remNonzeroG,
      remNonzeroGame_hamiltonian, Matrix.cons_val_zero] at h0
    rw [hk0, integral_dirac] at h0
    norm_num at h0

end RemarkNonzero

/-! ### 5. Bounded Regret Minimizers and Theorem 6.2 (`§6`) -/

namespace FiniteStateMFG

section MinimalRegretTheorems

variable {T : ℝ} {U : Type*} {d : ℕ}
  [MetricSpace U] [CompactSpace U] [MeasurableSpace U] [Nonempty U] [BorelSpace U] [NeZero d]

/-- For every reachability problem `(C4)` and terminal bound `α ≥ 0`, the `α`-bounded optimal
control problem admits a minimizer (`§6`, proof of Theorem 6.2). -/
theorem exists_isBoundedOptimalControlTuple (G : FiniteStateMFG T U d) (hT : 0 < T)
    (m₀ mT μ₀ : Convexity.StdSimplex ℝ (Fin d)) (hreach : G.IsReachable hT m₀ mT)
    {α : ℝ} (hα : 0 ≤ α) :
    ∃ (m : ℝ → Convexity.StdSimplex ℝ (Fin d)) (φ μ : ℝ → Fin d → ℝ)
      (η : YoungStrategy T hT U d),
      G.IsBoundedOptimalControlTuple hT m₀ mT μ₀ α m φ μ η := by
  let S : Set (YoungStrategy T hT U d × (Fin d → ℝ)) :=
    { p | G.kolmogorovAt hT m₀ p.1 T = mT ∧ ‖p.2‖ ≤ α }
  have hS_comp : IsCompact S := G.isCompact_boundedAdmissibleSlice hT m₀ mT α
  have hS_ne : S.Nonempty := by
    obtain ⟨η₀, m₀', hm₀', hmT₀'⟩ := (G.isReachable_iff hT m₀ mT).mp hreach
    have hm_eq := G.eqOn_kolmogorovSol hT η₀.isWeaklyMeasurableStrategy_kernel hm₀'
    have hT_eq : G.kolmogorovAt hT m₀ η₀ T = mT := by
      simpa only [kolmogorovAt_def] using (hm_eq ⟨hT.le, le_rfl⟩).symm.trans hmT₀'
    exact ⟨(η₀, 0), hT_eq, by simpa using hα⟩
  obtain ⟨⟨η, φT⟩, hmem, hmin⟩ :=
    hS_comp.exists_isMinOn hS_ne (G.continuous_regretAt hT m₀ μ₀).continuousOn
  refine ⟨G.kolmogorovAt hT m₀ η, G.bellmanAt hT m₀ η φT, G.linearKolmogorovAt hT m₀ μ₀ η, η, ?_⟩
  rw [FiniteStateMFG.isBoundedOptimalControlTuple_iff]
  refine ⟨G.isAdmissibleControlTuple_at hT m₀ mT μ₀ η hmem.1 φT, ?_,
    fun m' φ' μ' η' hadm' hφ' ↦ ?_⟩
  · simpa [bellmanAt_terminal] using hmem.2
  · obtain ⟨_, hmT', _, _, hJ'⟩ :=
      G.eqOn_and_regretAt_of_isAdmissibleControlTuple hT hadm'
    rw [hJ', (G.eqOn_and_regretAt_of_isAdmissibleControlTuple hT
      (G.isAdmissibleControlTuple_at hT m₀ mT μ₀ η hmem.1 φT)).2.2.2.2, bellmanAt_terminal]
    exact hmin ⟨hmT', hφ'⟩

omit [NeZero d] in
private lemma youngStrategy_exists_subseq_tendsto (hT : 0 < T)
    (η : ℕ → YoungStrategy T hT U d) :
    ∃ (γ : YoungStrategy T hT U d) (s : ℕ → ℕ),
      StrictMono s ∧ Tendsto (η ∘ s) atTop (𝓝 γ) := by
  obtain ⟨γ, _, hcl⟩ :=
    (isCompact_univ : IsCompact (Set.univ : Set (YoungStrategy T hT U d))).exists_clusterPt
      (f := Filter.map η atTop) (Filter.le_principal_iff.mpr Filter.univ_mem)
  obtain ⟨ψ, hψ_norm, hψ_dense⟩ := exists_dense_unit_continuousMap (U := U) hT
  have hdist_nhds : Tendsto (fun x ↦ strategyDist ψ x γ) (𝓝 γ) (𝓝 0) :=
    (tendsto_iff_strategyDist_tendsto (fun l ↦ (hψ_norm l).le) hψ_dense).mp tendsto_id
  have hfreq (k : ℕ) : ∀ N : ℕ, ∃ n ≥ N, strategyDist ψ (η n) γ < (2 : ℝ)⁻¹ ^ (k + 1) := by
    have hmem : { x : YoungStrategy T hT U d | strategyDist ψ x γ < (2 : ℝ)⁻¹ ^ (k + 1) } ∈ 𝓝 γ :=
      hdist_nhds (Iio_mem_nhds (pow_pos (by norm_num) _))
    exact Filter.frequently_atTop.mp (hcl.frequently hmem)
  let s : ℕ → ℕ := Nat.rec
    ((hfreq 0 0).choose)
    (fun k prev ↦ (hfreq (k + 1) (prev + 1)).choose)
  have hs_mono : StrictMono s := strictMono_nat_of_lt_succ fun k ↦ by
    change s k < (hfreq (k + 1) (s k + 1)).choose
    exact Nat.lt_of_succ_le (hfreq (k + 1) (s k + 1)).choose_spec.1
  have hs_dist (k : ℕ) : strategyDist ψ (η (s k)) γ < (2 : ℝ)⁻¹ ^ (k + 1) := by
    cases k with
    | zero => exact (hfreq 0 0).choose_spec.2
    | succ k => exact (hfreq (k + 1) (s k + 1)).choose_spec.2
  have hlim_dist : Tendsto (fun k ↦ strategyDist ψ (η (s k)) γ) atTop (𝓝 0) :=
    squeeze_zero (fun k ↦ strategyDist_nonneg ψ (η (s k)) γ) (fun k ↦ (hs_dist k).le)
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
        (tendsto_add_atTop_nat 1))
  exact ⟨γ, s, hs_mono,
    (tendsto_iff_strategyDist_tendsto (fun l ↦ (hψ_norm l).le) hψ_dense).mpr hlim_dist⟩

/-- **Theorem 6.2(1) (`§6`):** under `(C1)–(C4)`, the set `μ₀-𝐌𝐑`
of `μ₀`-minimal regret solutions is nonempty. -/
theorem minimalRegretSolutionSet_nonempty (G : FiniteStateMFG T U d) (hT : 0 < T)
    (m₀ mT μ₀ : Convexity.StdSimplex ℝ (Fin d)) (hreach : G.IsReachable hT m₀ mT) :
    (G.minimalRegretSolutionSet hT m₀ mT μ₀).Nonempty := by
  have hstep (n : ℕ) := G.exists_isBoundedOptimalControlTuple hT m₀ mT μ₀ hreach (Nat.cast_nonneg n)
  let m : ℕ → ℝ → Convexity.StdSimplex ℝ (Fin d) := fun n ↦ (hstep n).choose
  let φ : ℕ → ℝ → Fin d → ℝ := fun n ↦ (hstep n).choose_spec.choose
  let μ : ℕ → ℝ → Fin d → ℝ := fun n ↦ (hstep n).choose_spec.choose_spec.choose
  let η : ℕ → YoungStrategy T hT U d := fun n ↦ (hstep n).choose_spec.choose_spec.choose_spec.choose
  have hopt (n : ℕ) :
      G.IsBoundedOptimalControlTuple hT m₀ mT μ₀ (n : ℝ) (m n) (φ n) (μ n) (η n) :=
    (hstep n).choose_spec.choose_spec.choose_spec.choose_spec
  obtain ⟨γ, s, hs_mono, hs_lim⟩ := youngStrategy_exists_subseq_tendsto hT η
  refine ⟨γ, (G.mem_minimalRegretSolutionSet_iff hT m₀ mT μ₀ γ).2
    ((G.isMinimalRegretSolution_iff hT m₀ mT μ₀ γ).2
      ⟨fun k ↦ (s k : ℝ), m ∘ s, φ ∘ s, μ ∘ s, η ∘ s, fun k ↦ hopt (s k), ?_, ?_, hs_lim⟩)⟩
  · intro a b hab; exact Nat.cast_lt.mpr (hs_mono hab)
  · exact tendsto_natCast_atTop_atTop.comp hs_mono.tendsto_atTop

omit [NeZero d] in
/-- **Theorem 6.2(2) (`§6`):** the set `μ₀-𝐌𝐑` of `μ₀`-minimal
regret solutions is closed in `YoungStrategy`. -/
theorem isClosed_minimalRegretSolutionSet (G : FiniteStateMFG T U d) (hT : 0 < T)
    (m₀ mT μ₀ : Convexity.StdSimplex ℝ (Fin d)) :
    IsClosed (G.minimalRegretSolutionSet hT m₀ mT μ₀) := by
  rw [isClosed_iff_clusterPt]
  intro γ hcl
  obtain ⟨ψ, hψ_norm, hψ_dense⟩ := exists_dense_unit_continuousMap (U := U) hT
  have hdist_nhds : Tendsto (fun x ↦ strategyDist ψ x γ) (𝓝 γ) (𝓝 0) :=
    (tendsto_iff_strategyDist_tendsto (fun l ↦ (hψ_norm l).le) hψ_dense).mp tendsto_id
  have hnear (k : ℕ) : ∃ γ' ∈ G.minimalRegretSolutionSet hT m₀ mT μ₀,
      strategyDist ψ γ' γ < (2 : ℝ)⁻¹ ^ (k + 1) := by
    have hmem : { x : YoungStrategy T hT U d | strategyDist ψ x γ < (2 : ℝ)⁻¹ ^ (k + 1) } ∈ 𝓝 γ :=
      hdist_nhds (Iio_mem_nhds (pow_pos (by norm_num) _))
    exact Filter.frequently_principal.mp (hcl.frequently hmem)
  let γSeq : ℕ → YoungStrategy T hT U d := fun k ↦ (hnear k).choose
  have hγSeq_mem (k : ℕ) : γSeq k ∈ G.minimalRegretSolutionSet hT m₀ mT μ₀ :=
    (hnear k).choose_spec.1
  have hγSeq_dist (k : ℕ) : strategyDist ψ (γSeq k) γ < (2 : ℝ)⁻¹ ^ (k + 1) :=
    (hnear k).choose_spec.2
  have hpick (k : ℕ) (B : ℝ) : ∃ (α' : ℝ) (m' : ℝ → Convexity.StdSimplex ℝ (Fin d))
      (φ' μ' : ℝ → Fin d → ℝ) (η' : YoungStrategy T hT U d),
      G.IsBoundedOptimalControlTuple hT m₀ mT μ₀ α' m' φ' μ' η' ∧
        B ≤ α' ∧ strategyDist ψ η' (γSeq k) < (2 : ℝ)⁻¹ ^ (k + 1) := by
    have hk_mem := (G.isMinimalRegretSolution_iff hT m₀ mT μ₀ (γSeq k)).mp
      ((G.mem_minimalRegretSolutionSet_iff hT m₀ mT μ₀ (γSeq k)).mp (hγSeq_mem k))
    obtain ⟨αk, mk, φk, μk, ηk, hoptk, _, hαk, hηk⟩ := hk_mem
    have hd := (tendsto_iff_strategyDist_tendsto (fun l ↦ (hψ_norm l).le) hψ_dense).mp hηk
    have hev1 : ∀ᶠ n in atTop, B ≤ αk n := hαk (Filter.mem_atTop B)
    have hev2 : ∀ᶠ n in atTop, strategyDist ψ (ηk n) (γSeq k) < (2 : ℝ)⁻¹ ^ (k + 1) :=
      hd (Iio_mem_nhds (pow_pos (by norm_num) _))
    obtain ⟨n, hn1, hn2⟩ := (hev1.and hev2).exists
    exact ⟨αk n, mk n, φk n, μk n, ηk n, hoptk n, hn1, hn2⟩
  let seq : ℕ → Σ' (_ : ℝ) (_ : ℝ → Convexity.StdSimplex ℝ (Fin d)) (_ : ℝ → Fin d → ℝ)
      (_ : ℝ → Fin d → ℝ), YoungStrategy T hT U d :=
    Nat.rec
      ⟨(hpick 0 0).choose, (hpick 0 0).choose_spec.choose,
        (hpick 0 0).choose_spec.choose_spec.choose,
        (hpick 0 0).choose_spec.choose_spec.choose_spec.choose,
        (hpick 0 0).choose_spec.choose_spec.choose_spec.choose_spec.choose⟩
      (fun k prev ↦
        let B := max ((k + 1 : ℕ) : ℝ) (prev.1 + 1)
        ⟨(hpick (k + 1) B).choose, (hpick (k + 1) B).choose_spec.choose,
          (hpick (k + 1) B).choose_spec.choose_spec.choose,
          (hpick (k + 1) B).choose_spec.choose_spec.choose_spec.choose,
          (hpick (k + 1) B).choose_spec.choose_spec.choose_spec.choose_spec.choose⟩)
  have hseq_prop (k : ℕ) :
      G.IsBoundedOptimalControlTuple hT m₀ mT μ₀ (seq k).1 (seq k).2.1 (seq k).2.2.1
          (seq k).2.2.2.1 (seq k).2.2.2.2 ∧
        (k : ℝ) ≤ (seq k).1 ∧
        strategyDist ψ (seq k).2.2.2.2 (γSeq k) < (2 : ℝ)⁻¹ ^ (k + 1) := by
    cases k with
    | zero =>
      dsimp only [seq]
      have hs := (hpick 0 0).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec
      exact ⟨hs.1, (Nat.cast_zero (R := ℝ)).symm ▸ hs.2.1, hs.2.2⟩
    | succ k =>
      dsimp only [seq]
      let B := max ((k + 1 : ℕ) : ℝ) ((seq k).1 + 1)
      have hs := (hpick (k + 1) B).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec
      exact ⟨hs.1, (le_max_left _ _).trans hs.2.1, hs.2.2⟩
  have hα_mono : StrictMono (fun k ↦ (seq k).1) := strictMono_nat_of_lt_succ fun k ↦ by
    let B := max ((k + 1 : ℕ) : ℝ) ((seq k).1 + 1)
    have hs := (hpick (k + 1) B).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec
    have hle : (seq k).1 + 1 ≤ (seq (k + 1)).1 := (le_max_right _ _).trans hs.2.1
    linarith
  have hα_top : Tendsto (fun k ↦ (seq k).1) atTop atTop :=
    tendsto_atTop_mono (fun k ↦ (hseq_prop k).2.1) tendsto_natCast_atTop_atTop
  have hdist_lim : Tendsto (fun k ↦ strategyDist ψ (seq k).2.2.2.2 γ) atTop (𝓝 0) := by
    refine squeeze_zero (fun k ↦ strategyDist_nonneg ψ _ γ) (fun k ↦ ?_)
      (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2 : ℝ)⁻¹) (by norm_num) (by norm_num))
    calc strategyDist ψ (seq k).2.2.2.2 γ
        ≤ strategyDist ψ (seq k).2.2.2.2 (γSeq k) + strategyDist ψ (γSeq k) γ :=
          strategyDist_triangle (fun l ↦ (hψ_norm l).le) _ _ _
      _ ≤ (2 : ℝ)⁻¹ ^ (k + 1) + (2 : ℝ)⁻¹ ^ (k + 1) :=
          add_le_add (hseq_prop k).2.2.le (hγSeq_dist k).le
      _ = (2 : ℝ)⁻¹ ^ k := by rw [pow_succ]; ring
  rw [FiniteStateMFG.mem_minimalRegretSolutionSet_iff,
    FiniteStateMFG.isMinimalRegretSolution_iff]
  exact ⟨fun k ↦ (seq k).1, fun k ↦ (seq k).2.1, fun k ↦ (seq k).2.2.1, fun k ↦ (seq k).2.2.2.1,
    fun k ↦ (seq k).2.2.2.2, fun k ↦ (hseq_prop k).1, hα_mono, hα_top,
    (tendsto_iff_strategyDist_tendsto (fun l ↦ (hψ_norm l).le) hψ_dense).mpr hdist_lim⟩

/-- Every classical planning solution is a `μ₀`-minimal regret solution
(Eq. (27)). -/
theorem classicalSolutionSet_subset_minimalRegret (G : FiniteStateMFG T U d)
    (hT : 0 < T) (m₀ mT μ₀ : Convexity.StdSimplex ℝ (Fin d)) :
    G.classicalSolutionSet hT m₀ mT ⊆ G.minimalRegretSolutionSet hT m₀ mT μ₀ := by
  intro η hη
  rw [FiniteStateMFG.mem_classicalSolutionSet_iff] at hη
  obtain ⟨m, φ, hwith⟩ := (G.isClassicalSolution_iff_exists_with hT m₀ mT η).mp hη
  have hwith' := (G.isClassicalSolutionWith_iff hT m₀ mT η m φ).mp hwith
  have hm_c : ContinuousOn m (Set.Icc 0 T) := by
    have hm_w : ContinuousOn (fun t ↦ (⇑(m t).weights : Fin d → ℝ)) (Set.Icc 0 T) := by
      simpa [Set.uIcc_of_le hT.le] using ((G.isKolmogorovSolution_iff).mp hwith'.1).1.continuousOn
    exact (Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin d)).continuousOn_iff.mpr hm_w
  let μ := G.linearKolmogorovSol hT μ₀ m hm_c η.kernel η.isWeaklyMeasurableStrategy_kernel
  have hμ : G.IsLinearKolmogorovSolution μ₀ m η.kernel μ :=
    G.isLinearKolmogorovSolution_linearKolmogorovSol hT μ₀ m hm_c η.kernel
      η.isWeaklyMeasurableStrategy_kernel
  have hadm : G.IsAdmissibleControlTuple hT m₀ mT μ₀ m φ μ η :=
    (G.isAdmissibleControlTuple_iff hT m₀ mT μ₀ m φ μ η).2 ⟨hwith'.1, hwith'.2.1, hwith'.2.2.1, hμ⟩
  have hzero := G.regret_eq_zero_of_isClassicalSolutionWith hT hwith hμ
  rw [FiniteStateMFG.mem_minimalRegretSolutionSet_iff,
    FiniteStateMFG.isMinimalRegretSolution_iff]
  refine ⟨fun n : ℕ ↦ (n : ℝ) + ‖φ T‖, fun _ ↦ m, fun _ ↦ φ, fun _ ↦ μ, fun _ ↦ η,
    fun n ↦ (G.isBoundedOptimalControlTuple_iff hT m₀ mT μ₀ _ m φ μ η).2
      ⟨hadm, le_add_of_nonneg_left (Nat.cast_nonneg n), fun _ _ _ _ hadm' _ ↦ ?_⟩,
    fun a b hab ↦ add_lt_add_of_lt_of_le (Nat.cast_lt (α := ℝ).mpr hab) le_rfl,
    (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds), tendsto_const_nhds⟩
  rw [hzero]
  exact G.regret_nonneg_of_admissible hT hadm'

/-- **Theorem 6.2(3) (`§6`):** whenever `μ₀` has strictly positive
coordinates and the classical solution set `𝐂` is nonempty, `cl(𝐂) = μ₀-𝐌𝐑`. -/
theorem closure_classicalSolutionSet_eq_minimalRegret (G : FiniteStateMFG T U d)
    (hT : 0 < T) {m₀ mT μ₀ : Convexity.StdSimplex ℝ (Fin d)} (hμ₀ : IsStrictlyPositive μ₀)
    (hne : (G.classicalSolutionSet hT m₀ mT).Nonempty) :
    closure (G.classicalSolutionSet hT m₀ mT) = G.minimalRegretSolutionSet hT m₀ mT μ₀ := by
  refine Set.Subset.antisymm ?_ ?_
  · exact closure_minimal (G.classicalSolutionSet_subset_minimalRegret hT m₀ mT μ₀)
      (G.isClosed_minimalRegretSolutionSet hT m₀ mT μ₀)
  · intro γ hγ
    rw [FiniteStateMFG.mem_minimalRegretSolutionSet_iff,
      FiniteStateMFG.isMinimalRegretSolution_iff] at hγ
    obtain ⟨α, m, φ, μ, η, hopt, _, hα_top, hη_lim⟩ := hγ
    obtain ⟨ηStar, hηStar⟩ := hne
    obtain ⟨mStar, φStar, μStar, hoptStar, hzeroStar⟩ :=
      G.isOptimalControlTuple_of_isClassicalSolution hT (μ₀ := μ₀)
        ((G.mem_classicalSolutionSet_iff hT m₀ mT ηStar).mp hηStar)
    have hoptStar' := (G.isOptimalControlTuple_iff hT m₀ mT μ₀ mStar φStar μStar ηStar).mp hoptStar
    have hev_bound : ∀ᶠ n in atTop, ‖φStar T‖ ≤ α n :=
      hα_top (Filter.mem_atTop ‖φStar T‖)
    have hev_mem : ∀ᶠ n in atTop, η n ∈ G.classicalSolutionSet hT m₀ mT := by
      filter_upwards [hev_bound] with n hn
      have hoptn :=
        (G.isBoundedOptimalControlTuple_iff hT m₀ mT μ₀ (α n) (m n) (φ n) (μ n) (η n)).mp
          (hopt n)
      have hmin_n := hoptn.2.2 mStar φStar μStar ηStar hoptStar'.1 hn
      have hnn_n := G.regret_nonneg_of_admissible hT hoptn.1
      have hzero_n : G.regretFunctional T μ₀ (m n) (φ n) (μ n) (η n).kernel = 0 :=
        le_antisymm (hmin_n.trans_eq hzeroStar) hnn_n
      rw [FiniteStateMFG.mem_classicalSolutionSet_iff,
        FiniteStateMFG.isClassicalSolution_iff_exists_with]
      exact ⟨m n, φ n,
        G.isClassicalSolutionWith_of_admissible_regret_eq_zero hT hμ₀ hoptn.1 hzero_n⟩
    exact mem_closure_of_tendsto hη_lim hev_mem

/-- **Theorem 6.2 (`§6`):** bundled statement combining all three
properties of `μ₀-𝐌𝐑`: nonemptiness under `(C4)`, closedness, and `cl(𝐂) = μ₀-𝐌𝐑` when `𝐂 ≠ ∅`. -/
theorem link_minimal_regret (G : FiniteStateMFG T U d) (hT : 0 < T)
    {m₀ mT μ₀ : Convexity.StdSimplex ℝ (Fin d)} (hμ₀ : IsStrictlyPositive μ₀)
    (hreach : G.IsReachable hT m₀ mT) :
    (G.minimalRegretSolutionSet hT m₀ mT μ₀).Nonempty ∧
      IsClosed (G.minimalRegretSolutionSet hT m₀ mT μ₀) ∧
      ((G.classicalSolutionSet hT m₀ mT).Nonempty →
        closure (G.classicalSolutionSet hT m₀ mT) = G.minimalRegretSolutionSet hT m₀ mT μ₀) :=
  ⟨G.minimalRegretSolutionSet_nonempty hT m₀ mT μ₀ hreach,
   G.isClosed_minimalRegretSolutionSet hT m₀ mT μ₀,
   fun hne ↦ G.closure_classicalSolutionSet_eq_minimalRegret hT hμ₀ hne⟩

end MinimalRegretTheorems

end FiniteStateMFG

end

end Papers.arxiv_2204_08736
