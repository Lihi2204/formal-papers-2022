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

public import Papers.arxiv_2204_08736.YoungCompactness
public import Papers.arxiv_2204_08736.CaratheodoryODE

import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.MetricSpace.UniformConvergence
import TauCeti.Analysis.ODE.Gronwall

/-!
# Continuous Dependence of Trajectories and Regret Functional (`§6`)

Uniform continuous dependence on `[0, T]` of `kolmogorovAt`, `bellmanAt`, and `linearKolmogorovAt`,
continuity of `regretAt`, and compactness of bounded admissible slices from Section 6 of
`PPMarkovMFG_a_arxiv.tex` (`arXiv:2204.08736v1`).

## Main declarations

- `kolmogorovAt`, `tendsto_kolmogorovAt_uniform`, `continuous_kolmogorovAt_eval`,
  `isClosed_terminal_eq`
- `bellmanAt`, `bellmanAt_terminal`, `tendsto_bellmanAt_uniform`, `continuous_bellmanAt_eval`,
  `continuous_bellmanAt_zero`
- `linearKolmogorovAt`, `tendsto_linearKolmogorovAt_uniform`,
  `continuous_linearKolmogorovAt_eval`, `continuous_linearKolmogorovAt_terminal`
- `regretAt`, `continuous_regretAt`, `isCompact_boundedAdmissibleSlice`
-/

public section

open Filter MeasureTheory Set Topology
open scoped Matrix NNReal

namespace Papers.arxiv_2204_08736

noncomputable section

namespace FiniteStateMFG

section BasicBounds

private lemma abs_apply_le_norm {d : ℕ} (v : Fin d → ℝ) (i : Fin d) : |v i| ≤ ‖v‖ := by
  simpa [Real.norm_eq_abs] using norm_le_pi_norm v i

private lemma norm_simplex_weights_le_one {d : ℕ} (m : Convexity.StdSimplex ℝ (Fin d)) :
    ‖(⇑m.weights : Fin d → ℝ)‖ ≤ 1 :=
  (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (m.nonneg i)]; exact m.weights_apply_le_one i

private lemma norm_vecMul_le_of_bound {d : ℕ} (v : Fin d → ℝ) (Q : Matrix (Fin d) (Fin d) ℝ)
    {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ i j : Fin d, |Q i j| ≤ M) :
    ‖v ᵥ* Q‖ ≤ (d : ℝ) * M * ‖v‖ :=
  (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j ↦ by
    rw [Real.norm_eq_abs, Matrix.vecMul, dotProduct]
    exact (Finset.abs_sum_le_sum_abs _ _).trans <| (Finset.sum_le_sum fun i _ ↦
      (abs_mul _ _).trans_le (mul_le_mul (abs_apply_le_norm v i) (hM i j) (abs_nonneg _)
        (norm_nonneg _))).trans_eq (by simp; ring)

private lemma abs_integral_prob_le {U : Type*} [MeasurableSpace U] (ν : ProbabilityMeasure U)
    {f : U → ℝ} {M : ℝ} (hf : ∀ u : U, |f u| ≤ M) : |∫ u, f u ∂(ν : Measure U)| ≤ M := by
  rw [← Real.norm_eq_abs]
  exact (norm_integral_le_of_norm_le (integrable_const M) (Eventually.of_forall fun u ↦ by
    simpa [Real.norm_eq_abs] using hf u)).trans_eq (by simp [measureReal_def])

private lemma abs_integral_prob_sub_le {U : Type*} [TopologicalSpace U] [CompactSpace U]
    [MeasurableSpace U] [BorelSpace U] (ν : ProbabilityMeasure U) {f₁ f₂ : U → ℝ}
    (hf₁ : Continuous f₁) (hf₂ : Continuous f₂) {B : ℝ} (hB : ∀ u : U, |f₁ u - f₂ u| ≤ B) :
    |∫ u, f₁ u ∂(ν : Measure U) - ∫ u, f₂ u ∂(ν : Measure U)| ≤ B := by
  rw [← integral_sub (hf₁.integrable_of_hasCompactSupport (.of_compactSpace _))
    (hf₂.integrable_of_hasCompactSupport (.of_compactSpace _))]
  exact abs_integral_prob_le ν hB

private lemma exp_gronwall_lt_half {ε K T t : ℝ} (hK0 : 0 ≤ K) (ht : t ≤ T) (hε : 0 < ε) :
    ((ε / 2) * Real.exp (-K * T)) * Real.exp (K * (t - 0)) < ε := by
  have hexp : Real.exp (-K * T) * Real.exp (K * (t - 0)) ≤ 1 := by
    rw [← Real.exp_add]
    exact Real.exp_le_one_iff.mpr (by nlinarith)
  rw [mul_assoc]
  exact (mul_le_of_le_one_right (by positivity) hexp).trans_lt (half_lt_self hε)

variable {T : ℝ} {U : Type*} {d : ℕ} [MetricSpace U] [CompactSpace U] [MeasurableSpace U]

omit [CompactSpace U] [MeasurableSpace U] in
private lemma continuous_u_slice {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T)
    (m : Convexity.StdSimplex ℝ (Fin d)) (f : ℝ → Convexity.StdSimplex ℝ (Fin d) → U → ℝ)
    (hf : Continuous fun p : Set.Icc (0 : ℝ) T × Convexity.StdSimplex ℝ (Fin d) × U ↦
      f p.1.1 p.2.1 p.2.2) : Continuous (fun u : U ↦ f t m u) :=
  hf.comp ((continuous_const (y := (⟨t, ht⟩ : Set.Icc (0 : ℝ) T))).prodMk
    (continuous_const.prodMk continuous_id))

private lemma abs_relaxedQ_le (G : FiniteStateMFG T U d) {t : ℝ}
    {m : Convexity.StdSimplex ℝ (Fin d)} (ν : Fin d → ProbabilityMeasure U) {M : ℝ}
    (hM : ∀ u : U, ∀ i j : Fin d, |G.Q t m u i j| ≤ M) (i j : Fin d) :
    |G.relaxedQ t m ν i j| ≤ M := by
  rw [FiniteStateMFG.relaxedQ_apply]; exact abs_integral_prob_le (ν i) fun u ↦ hM u i j

private lemma norm_vecMul_relaxedQ_diff_le [BorelSpace U] (G : FiniteStateMFG T U d) {s : ℝ}
    (hs : s ∈ Set.Icc 0 T) (v : Fin d → ℝ) (m₁ m₂ : Convexity.StdSimplex ℝ (Fin d))
    (ν : Fin d → ProbabilityMeasure U) {L : ℝ≥0}
    (hL : ∀ u : U, ∀ i j : Fin d,
      |G.Q s m₁ u i j - G.Q s m₂ u i j| ≤ (L : ℝ) * dist (⇑m₁.weights) (⇑m₂.weights)) :
    ‖v ᵥ* (G.relaxedQ s m₁ ν - G.relaxedQ s m₂ ν)‖ ≤
      (d : ℝ) * (L : ℝ) * ‖(⇑m₁.weights : Fin d → ℝ) - ⇑m₂.weights‖ * ‖v‖ := by
  have hb := norm_vecMul_le_of_bound v (G.relaxedQ s m₁ ν - G.relaxedQ s m₂ ν)
    (M := (L : ℝ) * dist (⇑m₁.weights) (⇑m₂.weights)) (mul_nonneg L.coe_nonneg dist_nonneg)
    fun i j ↦ by
      simp only [Matrix.sub_apply, FiniteStateMFG.relaxedQ_apply]
      exact abs_integral_prob_sub_le (ν i)
        (continuous_u_slice hs m₁ (fun t m u ↦ G.Q t m u i j) (G.continuous_Q_entry i j))
        (continuous_u_slice hs m₂ (fun t m u ↦ G.Q t m u i j) (G.continuous_Q_entry i j))
        fun u ↦ hL u i j
  rw [dist_eq_norm] at hb; exact hb.trans_eq (by ring)

private lemma exists_delta_g_sub [NeZero d] (G : FiniteStateMFG T U d) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ m₁ m₂ : Convexity.StdSimplex ℝ (Fin d),
      ‖(⇑m₁.weights : Fin d → ℝ) - ⇑m₂.weights‖ < δ →
      ∀ u : U, ∀ i : Fin d, |G.g t m₁ u i - G.g t m₂ u i| < ε := by
  let F : Set.Icc (0 : ℝ) T × (Fin d → ℝ) × U → Fin d → ℝ :=
    fun p ↦ G.g p.1.1 (simplexProj p.2.1) p.2.2
  have hF : Continuous F := G.continuous_g.comp (continuous_fst.prodMk
    ((continuous_simplexProj.comp (continuous_fst.comp continuous_snd)).prodMk
      (continuous_snd.comp continuous_snd)))
  let K : Set (Set.Icc (0 : ℝ) T × (Fin d → ℝ) × U) :=
    Set.univ ×ˢ Metric.closedBall (0 : Fin d → ℝ) 1 ×ˢ Set.univ
  have hK : IsCompact K := isCompact_univ.prod ((isCompact_closedBall 0 1).prod isCompact_univ)
  obtain ⟨δ, hδ, huc⟩ := Metric.uniformContinuousOn_iff.mp
    (hK.uniformContinuousOn_of_continuous hF.continuousOn) ε hε
  refine ⟨δ, hδ, fun t ht m₁ m₂ hm u i ↦ ?_⟩
  have hFu := huc (⟨t, ht⟩, ⇑m₁.weights, u)
    ⟨trivial, mem_closedBall_zero_iff.mpr (norm_simplex_weights_le_one m₁), trivial⟩
    (⟨t, ht⟩, ⇑m₂.weights, u)
    ⟨trivial, mem_closedBall_zero_iff.mpr (norm_simplex_weights_le_one m₂), trivial⟩
    (by simpa [Prod.dist_eq, dist_eq_norm] using hm)
  simpa [F, simplexProj_eq_self] using
    (abs_apply_le_norm (F (⟨t, ht⟩, ⇑m₁.weights, u) - F (⟨t, ht⟩, ⇑m₂.weights, u)) i).trans_lt
      (by simpa [dist_eq_norm] using hFu)

end BasicBounds

section YoungHelpers

variable {T : ℝ} {U : Type*} {d : ℕ}
  [MetricSpace U] [CompactSpace U] [MeasurableSpace U] [Nonempty U] [BorelSpace U]

omit [CompactSpace U] [MeasurableSpace U] [Nonempty U] [BorelSpace U] in
private lemma continuous_mul_entry {v : ℝ → Fin d → ℝ} (hv : ContinuousOn v (Set.Icc 0 T))
    {m : ℝ → Convexity.StdSimplex ℝ (Fin d)} (hm : ContinuousOn m (Set.Icc 0 T))
    (g : ℝ → Convexity.StdSimplex ℝ (Fin d) → U → ℝ)
    (hg : Continuous fun p : Set.Icc (0 : ℝ) T × Convexity.StdSimplex ℝ (Fin d) × U ↦
      g p.1.1 p.2.1 p.2.2) (i : Fin d) :
    Continuous (Function.uncurry fun (s : Set.Icc (0 : ℝ) T) (u : U) ↦
      v s.1 i * g s.1 (m s.1) u) :=
  ((continuous_apply i).comp ((continuousOn_iff_continuous_domRestrict.mp hv).comp continuous_fst))
    |>.mul (hg.comp (continuous_fst.prodMk
      (((continuousOn_iff_continuous_domRestrict.mp hm).comp continuous_fst).prodMk
        continuous_snd)))

private lemma integrableOn_young_pair (hT : 0 < T) (γ : YoungStrategy T hT U d) (i : Fin d)
    (f : Set.Icc (0 : ℝ) T → U → ℝ) (hf : Continuous (Function.uncurry f)) :
    IntegrableOn
      (fun s ↦ ∫ u, f (Set.projIcc 0 T hT.le s) u ∂(γ.kernel s i : Measure U)) (Set.Icc 0 T) := by
  let fc : C(Set.Icc (0 : ℝ) T × U, ℝ) := ⟨Function.uncurry f, hf⟩
  have hcont : Continuous (fun p : ℝ × U ↦ f (Set.projIcc 0 T hT.le p.1) p.2) :=
    hf.comp ((continuous_projIcc (a := (0 : ℝ)) (b := T) (h := hT.le)).prodMap continuous_id)
  have hcar : MeasureTheory.IsCaratheodoryIntegrand
      (fun (s : ℝ) (u : U) ↦ f (Set.projIcc 0 T hT.le s) u) :=
    MeasureTheory.isCaratheodoryIntegrand_iff.2
      ⟨fun _ ↦ (hcont.comp (continuous_id.prodMk continuous_const)).measurable,
        fun _ ↦ hcont.comp (continuous_const.prodMk continuous_id)⟩
  have hm : Measurable
      (fun s ↦ ∫ u, f (Set.projIcc 0 T hT.le s) u ∂(γ.kernel s i : Measure U)) := by
    have hy := (isWeaklyMeasurableStrategy_iff_isYoungMeasure γ.kernel).mp
      γ.isWeaklyMeasurableStrategy_kernel i
    simpa [MeasureTheory.youngPairing_apply] using hy.measurable_youngPairing_caratheodory hcar
  refine (integrableOn_const (C := ‖fc‖) (hs := measure_Icc_lt_top.ne)).mono'
    hm.aestronglyMeasurable (Eventually.of_forall fun s ↦ ?_)
  have hint : Integrable (fun u ↦ f (Set.projIcc 0 T hT.le s) u) (γ.kernel s i : Measure U) :=
    (hf.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  rw [Real.norm_eq_abs]
  refine abs_integral_le_integral_abs.trans <| (integral_mono hint.abs (integrable_const ‖fc‖)
    fun u ↦ ?_).trans_eq (by simp [measureReal_def])
  exact show |f (Set.projIcc 0 T hT.le s) u| ≤ ‖fc‖ from
    by simpa [fc, Real.norm_eq_abs] using fc.norm_coe_le_norm (Set.projIcc 0 T hT.le s, u)

private lemma integrableOn_young_sum (hT : 0 < T) (γ : YoungStrategy T hT U d)
    {v : ℝ → Fin d → ℝ} (hv : ContinuousOn v (Set.Icc 0 T))
    {m : ℝ → Convexity.StdSimplex ℝ (Fin d)} (hm : ContinuousOn m (Set.Icc 0 T))
    (g : ℝ → Convexity.StdSimplex ℝ (Fin d) → U → Fin d → ℝ)
    (hg : ∀ i : Fin d, Continuous fun p : Set.Icc (0 : ℝ) T × Convexity.StdSimplex ℝ (Fin d) × U ↦
      g p.1.1 p.2.1 p.2.2 i) :
    IntegrableOn (fun s ↦ ∑ i : Fin d, v s i * ∫ u, g s (m s) u i ∂(γ.kernel s i : Measure U))
      (Set.Icc 0 T) :=
  IntegrableOn.congr_fun (integrable_finsetSum Finset.univ fun i _ ↦ integrableOn_young_pair hT γ i
    _ (continuous_mul_entry hv hm (fun t m u ↦ g t m u i) (hg i) i)) (fun s hs ↦
    Finset.sum_congr rfl fun i _ ↦ by rw [← integral_const_mul, Set.projIcc_of_mem hT.le hs])
    measurableSet_Icc

private lemma intervalIntegral_young_sum (hT : 0 < T) (γ : YoungStrategy T hT U d)
    {v : ℝ → Fin d → ℝ} (hv : ContinuousOn v (Set.Icc 0 T))
    {m : ℝ → Convexity.StdSimplex ℝ (Fin d)} (hm : ContinuousOn m (Set.Icc 0 T))
    (g : ℝ → Convexity.StdSimplex ℝ (Fin d) → U → Fin d → ℝ)
    (hg : ∀ i : Fin d, Continuous fun p : Set.Icc (0 : ℝ) T × Convexity.StdSimplex ℝ (Fin d) × U ↦
      g p.1.1 p.2.1 p.2.2 i) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    (∫ s in (0 : ℝ)..t, ∑ i : Fin d, v s i * ∫ u, g s (m s) u i ∂(γ.kernel s i : Measure U)) =
      ∑ i : Fin d, ∫ s in (0 : ℝ)..t, ∫ u, v (Set.projIcc 0 T hT.le s).1 i *
        g (Set.projIcc 0 T hT.le s).1 (m (Set.projIcc 0 T hT.le s).1) u i
        ∂(γ.kernel s i : Measure U) := by
  have hFi (i : Fin d) : IntervalIntegrable (fun s ↦ ∫ u, v (Set.projIcc 0 T hT.le s).1 i *
      g (Set.projIcc 0 T hT.le s).1 (m (Set.projIcc 0 T hT.le s).1) u i
      ∂(γ.kernel s i : Measure U)) volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
      ((integrableOn_young_pair hT γ i _ (continuous_mul_entry hv hm (fun t m u ↦ g t m u i)
        (hg i) i)).mono_set (Set.Icc_subset_Icc_right ht.2))
  rw [← intervalIntegral.integral_finsetSum fun i _ ↦ hFi i]
  refine intervalIntegral.integral_congr fun s hs ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Set.uIcc_of_le ht.1] at hs
  rw [← integral_const_mul, Set.projIcc_of_mem hT.le ⟨hs.1, hs.2.trans ht.2⟩]

private lemma intervalIntegrable_vecMul_relaxedQ (G : FiniteStateMFG T U d) (hT : 0 < T)
    {v : ℝ → Fin d → ℝ} (hv : ContinuousOn v (Set.Icc 0 T))
    {m : ℝ → Convexity.StdSimplex ℝ (Fin d)} (hm : ContinuousOn m (Set.Icc 0 T))
    (γ : YoungStrategy T hT U d) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    IntervalIntegrable (fun s ↦ v s ᵥ* G.relaxedQ s (m s) (γ.kernel s)) volume 0 t := by
  have hsum : IntegrableOn (fun s ↦ ∑ j : Fin d,
      (v s ᵥ* G.relaxedQ s (m s) (γ.kernel s)) j • (Pi.single j 1 : Fin d → ℝ)) (Set.Icc 0 T) :=
    integrable_finsetSum Finset.univ fun j _ ↦ by
      simpa only [Matrix.vecMul, dotProduct, FiniteStateMFG.relaxedQ_apply] using
        (integrableOn_young_sum hT γ hv hm (fun t m u i ↦ G.Q t m u i j)
          (fun i ↦ G.continuous_Q_entry i j)).smul_const (Pi.single j 1 : Fin d → ℝ)
  have heq : (fun s ↦ ∑ j : Fin d,
      (v s ᵥ* G.relaxedQ s (m s) (γ.kernel s)) j • (Pi.single j 1 : Fin d → ℝ)) =
      fun s ↦ v s ᵥ* G.relaxedQ s (m s) (γ.kernel s) := by
    funext s; ext k; simp [Finset.sum_apply, Pi.single_apply]
  rw [← heq]
  exact (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
    (hsum.mono_set (Set.Icc_subset_Icc_right ht.2))

private lemma norm_integral_sub_vecMul_relaxedQ_le (G : FiniteStateMFG T U d) (hT : 0 < T)
    {v₁ v₂ : ℝ → Fin d → ℝ} (hv₁ : ContinuousOn v₁ (Set.Icc 0 T))
    (hv₂ : ContinuousOn v₂ (Set.Icc 0 T)) {m : ℝ → Convexity.StdSimplex ℝ (Fin d)}
    (hm : ContinuousOn m (Set.Icc 0 T)) (γ : YoungStrategy T hT U d) {M_Q : ℝ} (hMQ0 : 0 ≤ M_Q)
    (hMQ : ∀ s ∈ Set.Icc 0 T, ∀ u : U, ∀ i j : Fin d, |G.Q s (m s) u i j| ≤ M_Q)
    {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) T) :
    ‖(∫ s in (0 : ℝ)..r, v₁ s ᵥ* G.relaxedQ s (m s) (γ.kernel s)) -
      (∫ s in (0 : ℝ)..r, v₂ s ᵥ* G.relaxedQ s (m s) (γ.kernel s))‖ ≤
      (d : ℝ) * M_Q * ∫ s in (0 : ℝ)..r, ‖v₁ s - v₂ s‖ := by
  rw [← intervalIntegral.integral_sub (intervalIntegrable_vecMul_relaxedQ G hT hv₁ hm γ hr)
    (intervalIntegrable_vecMul_relaxedQ G hT hv₂ hm γ hr), ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.norm_integral_le_of_norm_le hr.1 (Eventually.of_forall fun s hs ↦ ?_)
    (((continuousOn_const.mul (hv₁.sub hv₂).norm).mono
      (Set.Icc_subset_Icc_right hr.2)).intervalIntegrable_of_Icc hr.1)
  have hsT : s ∈ Set.Icc 0 T := ⟨hs.1.le, hs.2.trans hr.2⟩
  rw [← Matrix.sub_vecMul]
  exact norm_vecMul_le_of_bound (v₁ s - v₂ s) (G.relaxedQ s (m s) (γ.kernel s)) hMQ0
    (abs_relaxedQ_le G (γ.kernel s) (hMQ s hsT))

private lemma norm_integral_vecMul_relaxedQ_diff_le (G : FiniteStateMFG T U d) (hT : 0 < T)
    {v : ℝ → Fin d → ℝ} (hv : ContinuousOn v (Set.Icc 0 T))
    (hv1 : ∀ s ∈ Set.Icc (0 : ℝ) T, ‖v s‖ ≤ 1) {m₁ m₂ : ℝ → Convexity.StdSimplex ℝ (Fin d)}
    (hm₁ : ContinuousOn m₁ (Set.Icc 0 T)) (hm₂ : ContinuousOn m₂ (Set.Icc 0 T))
    (hm₁_w : ContinuousOn (fun s ↦ (⇑(m₁ s).weights : Fin d → ℝ)) (Set.Icc 0 T))
    (hm₂_w : ContinuousOn (fun s ↦ (⇑(m₂ s).weights : Fin d → ℝ)) (Set.Icc 0 T))
    (γ : YoungStrategy T hT U d) {L : ℝ≥0}
    (hL : ∀ s ∈ Set.Icc 0 T, ∀ u : U, ∀ i j : Fin d,
      |G.Q s (m₁ s) u i j - G.Q s (m₂ s) u i j| ≤
        (L : ℝ) * dist (⇑(m₁ s).weights) (⇑(m₂ s).weights))
    {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) T) :
    ‖(∫ s in (0 : ℝ)..r, v s ᵥ* G.relaxedQ s (m₁ s) (γ.kernel s)) -
      (∫ s in (0 : ℝ)..r, v s ᵥ* G.relaxedQ s (m₂ s) (γ.kernel s))‖ ≤
      (d : ℝ) * (L : ℝ) * ∫ s in (0 : ℝ)..r, ‖(⇑(m₁ s).weights : Fin d → ℝ) - ⇑(m₂ s).weights‖ := by
  rw [← intervalIntegral.integral_sub (intervalIntegrable_vecMul_relaxedQ G hT hv hm₁ γ hr)
    (intervalIntegrable_vecMul_relaxedQ G hT hv hm₂ γ hr), ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.norm_integral_le_of_norm_le hr.1 (Eventually.of_forall fun s hs ↦ ?_)
    (((continuousOn_const.mul (hm₁_w.sub hm₂_w).norm).mono
      (Set.Icc_subset_Icc_right hr.2)).intervalIntegrable_of_Icc hr.1)
  have hsT : s ∈ Set.Icc 0 T := ⟨hs.1.le, hs.2.trans hr.2⟩
  rw [← Matrix.vecMul_sub]
  exact (norm_vecMul_relaxedQ_diff_le G hsT (v s) (m₁ s) (m₂ s) (γ.kernel s) (hL s hsT)).trans
    (mul_le_of_le_one_right (by positivity) (hv1 s hsT))

private lemma tendsto_sup_intervalIntegral_vecMul_relaxedQ [NeZero d] (G : FiniteStateMFG T U d)
    (hT : 0 < T) {v : ℝ → Fin d → ℝ} (hv : ContinuousOn v (Set.Icc 0 T))
    {m : ℝ → Convexity.StdSimplex ℝ (Fin d)} (hm : ContinuousOn m (Set.Icc 0 T))
    {ι : Type*} {F : Filter ι} {ηs : ι → YoungStrategy T hT U d} {η : YoungStrategy T hT U d}
    (hη : Tendsto ηs F (𝓝 η)) :
    ∀ ε > 0, ∀ᶠ n in F, ∀ t ∈ Set.Icc (0 : ℝ) T,
      ‖(∫ s in (0 : ℝ)..t, v s ᵥ* G.relaxedQ s (m s) ((ηs n).kernel s)) -
        (∫ s in (0 : ℝ)..t, v s ᵥ* G.relaxedQ s (m s) (η.kernel s))‖ < ε := by
  intro ε hε
  have hd : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
  have hall := Filter.eventually_all.mpr fun i : Fin d ↦ Filter.eventually_all.mpr fun j : Fin d ↦
    tendsto_sup_intervalIntegral_young hη i
      (continuous_mul_entry hv hm (fun t m u ↦ G.Q t m u i j) (G.continuous_Q_entry i j) i)
      (ε / (2 * (d : ℝ))) (by positivity)
  filter_upwards [hall] with n hn t ht
  refine ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun j ↦ ?_).trans_lt (half_lt_self hε)
  have hcoord (γ : YoungStrategy T hT U d) :
      (∫ s in (0 : ℝ)..t, v s ᵥ* G.relaxedQ s (m s) (γ.kernel s)) j =
        ∫ s in (0 : ℝ)..t, (v s ᵥ* G.relaxedQ s (m s) (γ.kernel s)) j := by
    simpa using ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) j)
      |>.intervalIntegral_comp_comm (intervalIntegrable_vecMul_relaxedQ G hT hv hm γ ht)).symm
  rw [Pi.sub_apply, Real.norm_eq_abs, hcoord (ηs n), hcoord η]
  simp only [Matrix.vecMul, dotProduct, FiniteStateMFG.relaxedQ_apply]
  rw [intervalIntegral_young_sum hT (ηs n) hv hm (fun t m u i ↦ G.Q t m u i j)
      (fun i ↦ G.continuous_Q_entry i j) ht,
    intervalIntegral_young_sum hT η hv hm (fun t m u i ↦ G.Q t m u i j)
      (fun i ↦ G.continuous_Q_entry i j) ht, ← Finset.sum_sub_distrib]
  exact (Finset.abs_sum_le_sum_abs _ _).trans <|
    (Finset.sum_le_sum (f := fun i ↦ |(∫ s in (0 : ℝ)..t, _) - ∫ s in (0 : ℝ)..t, _|)
      (g := fun _ ↦ ε / (2 * (d : ℝ))) fun i _ ↦ (hn i j t ht).le).trans_eq <| by
      simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; field_simp [hd.ne']

end YoungHelpers

/-! ### 1. Continuous Dependence of the Forward Kolmogorov Trajectory -/

section KolmogorovDependence

variable {T : ℝ} {U : Type*} {d : ℕ}
  [MetricSpace U] [CompactSpace U] [MeasurableSpace U] [Nonempty U] [BorelSpace U] [NeZero d]

/-- The forward nonlinear Kolmogorov trajectory `m(t)` associated with a `YoungStrategy` `η`. -/
@[nolint defsWithUnderscore]
def kolmogorovAt (G : FiniteStateMFG T U d) (hT : 0 < T)
    (m₀ : Convexity.StdSimplex ℝ (Fin d)) (η : YoungStrategy T hT U d) (t : ℝ) :
    Convexity.StdSimplex ℝ (Fin d) :=
  G.kolmogorovSol hT m₀ η.kernel η.isWeaklyMeasurableStrategy_kernel t

theorem kolmogorovAt_eq (G : FiniteStateMFG T U d) (hT : 0 < T)
    (m₀ : Convexity.StdSimplex ℝ (Fin d)) (η : YoungStrategy T hT U d) :
    G.kolmogorovAt hT m₀ η =
      G.kolmogorovSol hT m₀ η.kernel η.isWeaklyMeasurableStrategy_kernel := by
  ext t i; rw [kolmogorovAt]

@[simp]
theorem kolmogorovAt_def (G : FiniteStateMFG T U d) (hT : 0 < T)
    (m₀ : Convexity.StdSimplex ℝ (Fin d)) (η : YoungStrategy T hT U d) (t : ℝ) :
    G.kolmogorovAt hT m₀ η t =
      G.kolmogorovSol hT m₀ η.kernel η.isWeaklyMeasurableStrategy_kernel t := by rw [kolmogorovAt]

theorem continuousOn_kolmogorovAt (G : FiniteStateMFG T U d) (hT : 0 < T)
    (m₀ : Convexity.StdSimplex ℝ (Fin d)) (η : YoungStrategy T hT U d) :
    ContinuousOn (G.kolmogorovAt hT m₀ η) (Set.Icc 0 T) :=
  G.continuousOn_kolmogorovSol hT m₀ η.kernel η.isWeaklyMeasurableStrategy_kernel

private lemma continuousOn_kolmogorovAt_weights (G : FiniteStateMFG T U d) (hT : 0 < T)
    (m₀ : Convexity.StdSimplex ℝ (Fin d)) (η : YoungStrategy T hT U d) :
    ContinuousOn (fun t ↦ (⇑(G.kolmogorovAt hT m₀ η t).weights : Fin d → ℝ)) (Set.Icc 0 T) := by
  simpa only [kolmogorovAt_def] using
    G.continuousOn_kolmogorovSol_weights hT m₀ η.kernel η.isWeaklyMeasurableStrategy_kernel

private lemma kolmogorovAt_eq_add_intervalIntegral (G : FiniteStateMFG T U d) (hT : 0 < T)
    (m₀ : Convexity.StdSimplex ℝ (Fin d)) (η : YoungStrategy T hT U d)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) :
    (⇑(G.kolmogorovAt hT m₀ η t).weights : Fin d → ℝ) = ⇑m₀.weights +
      ∫ s in (0 : ℝ)..t, (⇑(G.kolmogorovAt hT m₀ η s).weights) ᵥ*
        G.relaxedQ s (G.kolmogorovAt hT m₀ η s) (η.kernel s) := by
  simpa only [kolmogorovAt_def] using
    G.kolmogorovSol_eq_add_intervalIntegral hT m₀ η.kernel η.isWeaklyMeasurableStrategy_kernel ht

/-- Uniform convergence of `kolmogorovAt` on `[0, T]` under narrow convergence in `YoungStrategy`
(`§6`). -/
theorem tendsto_kolmogorovAt_uniform (G : FiniteStateMFG T U d) (hT : 0 < T)
    (m₀ : Convexity.StdSimplex ℝ (Fin d)) {ι : Type*} {F : Filter ι}
    {ηs : ι → YoungStrategy T hT U d} {η : YoungStrategy T hT U d}
    (hη : Tendsto ηs F (𝓝 η)) :
    ∀ ε > 0, ∀ᶠ n in F, ∀ t ∈ Set.Icc (0 : ℝ) T,
      ‖(⇑(G.kolmogorovAt hT m₀ (ηs n) t).weights : Fin d → ℝ) -
        ⇑(G.kolmogorovAt hT m₀ η t).weights‖ < ε := by
  intro ε hε
  obtain ⟨M_Q, hMQ0, hMQ⟩ := G.exists_bound_Q hT.le
  obtain ⟨L, hL⟩ := G.lipschitz_Q
  let K : ℝ := (d : ℝ) * (M_Q + (L : ℝ))
  have hK0 : 0 ≤ K := by positivity
  let δ : ℝ := (ε / 2) * Real.exp (-K * T)
  let m := G.kolmogorovAt hT m₀ η
  let mv : ℝ → Fin d → ℝ := fun s ↦ ⇑(m s).weights
  have hmv_c := G.continuousOn_kolmogorovAt_weights hT m₀ η
  have hm_c := G.continuousOn_kolmogorovAt hT m₀ η
  filter_upwards [tendsto_sup_intervalIntegral_vecMul_relaxedQ G hT hmv_c hm_c hη δ
    (by positivity)] with n hn t ht
  let m_n := G.kolmogorovAt hT m₀ (ηs n)
  let m_nv : ℝ → Fin d → ℝ := fun s ↦ ⇑(m_n s).weights
  have hm_nv_c := G.continuousOn_kolmogorovAt_weights hT m₀ (ηs n)
  have hm_n_c := G.continuousOn_kolmogorovAt hT m₀ (ηs n)
  have hgr : ∀ r ∈ Set.Icc 0 T,
      ‖m_nv r - mv r‖ ≤ δ + K * ∫ s in (0 : ℝ)..r, ‖m_nv s - mv s‖ := by
    intro r hr
    let I₁ := ∫ s in (0 : ℝ)..r, m_nv s ᵥ* G.relaxedQ s (m_n s) ((ηs n).kernel s)
    let I₂ := ∫ s in (0 : ℝ)..r, mv s ᵥ* G.relaxedQ s (m_n s) ((ηs n).kernel s)
    let I₃ := ∫ s in (0 : ℝ)..r, mv s ᵥ* G.relaxedQ s (m s) ((ηs n).kernel s)
    let I₄ := ∫ s in (0 : ℝ)..r, mv s ᵥ* G.relaxedQ s (m s) (η.kernel s)
    have hsplit : m_nv r - mv r = (I₁ - I₂) + ((I₂ - I₃) + (I₃ - I₄)) := by
      dsimp only [m_nv, mv, m_n, m]
      rw [G.kolmogorovAt_eq_add_intervalIntegral hT m₀ (ηs n) hr,
        G.kolmogorovAt_eq_add_intervalIntegral hT m₀ η hr]; abel
    have h1 := norm_integral_sub_vecMul_relaxedQ_le G hT hm_nv_c hmv_c hm_n_c (ηs n) hMQ0
      (fun s hs u ↦ hMQ s hs (m_n s) u) hr
    have h2 := norm_integral_vecMul_relaxedQ_diff_le G hT hmv_c
      (fun s _ ↦ norm_simplex_weights_le_one (m s)) hm_n_c hm_c hm_nv_c hmv_c (ηs n)
      (fun s hs u ↦ hL s hs u (m_n s) (m s)) hr
    calc ‖m_nv r - mv r‖ = ‖(I₁ - I₂) + ((I₂ - I₃) + (I₃ - I₄))‖ := congr_arg norm hsplit
      _ ≤ (d : ℝ) * M_Q * (∫ s in (0 : ℝ)..r, ‖m_nv s - mv s‖) +
          ((d : ℝ) * (L : ℝ) * (∫ s in (0 : ℝ)..r, ‖m_nv s - mv s‖) + δ) :=
          (norm_add_le _ _).trans (add_le_add h1
            ((norm_add_le _ _).trans (add_le_add h2 (hn r hr).le)))
      _ = δ + K * ∫ s in (0 : ℝ)..r, ‖m_nv s - mv s‖ := by simp only [K]; ring
  exact (TauCeti.le_mul_exp_of_le_add_mul_integral (hm_nv_c.sub hmv_c).norm hK0 hgr t ht).trans_lt
    (exp_gronwall_lt_half hK0 ht.2 hε)

/-- Pointwise evaluation `η ↦ G.kolmogorovAt hT m₀ η t` is continuous for each `t ∈ [0, T]`. -/
theorem continuous_kolmogorovAt_eval (G : FiniteStateMFG T U d) (hT : 0 < T)
    (m₀ : Convexity.StdSimplex ℝ (Fin d)) (t : Set.Icc (0 : ℝ) T) :
    Continuous (fun η : YoungStrategy T hT U d ↦ G.kolmogorovAt hT m₀ η t.1) := by
  rw [(Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin d)).continuous_iff]
  refine continuous_iff_continuousAt.mpr fun η ↦ Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  filter_upwards [G.tendsto_kolmogorovAt_uniform hT m₀ (ηs := id) tendsto_id ε hε] with η' hη'
  simpa [dist_eq_norm] using hη' t.1 t.2

/-- The terminal constraint `{η | m(T) = mT}` is closed in `YoungStrategy`. -/
theorem isClosed_terminal_eq (G : FiniteStateMFG T U d) (hT : 0 < T)
    (m₀ mT : Convexity.StdSimplex ℝ (Fin d)) :
    IsClosed { η : YoungStrategy T hT U d | G.kolmogorovAt hT m₀ η T = mT } := by
  rw [show { η : YoungStrategy T hT U d | G.kolmogorovAt hT m₀ η T = mT } =
      (fun η : YoungStrategy T hT U d ↦
        (⇑(G.kolmogorovAt hT m₀ η T).weights : Fin d → ℝ)) ⁻¹' {⇑mT.weights} by
    ext η; simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff]
    exact ⟨fun h ↦ by rw [h], fun h ↦ by ext i; exact congrFun h i⟩]
  exact isClosed_singleton.preimage
    ((Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin d)).continuous.comp
      (G.continuous_kolmogorovAt_eval hT m₀ ⟨T, hT.le, le_rfl⟩))

end KolmogorovDependence

/-! ### 2. Continuous Dependence of the Backward Bellman Trajectory -/

section BellmanDependence

variable {T : ℝ} {U : Type*} {d : ℕ}
  [MetricSpace U] [CompactSpace U] [MeasurableSpace U] [Nonempty U] [BorelSpace U] [NeZero d]

/-- The backward Bellman value function `φ(t)` associated with `(η, φT)`. -/
@[nolint defsWithUnderscore]
def bellmanAt (G : FiniteStateMFG T U d) (hT : 0 < T)
    (m₀ : Convexity.StdSimplex ℝ (Fin d)) (η : YoungStrategy T hT U d)
    (φT : Fin d → ℝ) (t : ℝ) : Fin d → ℝ :=
  G.bellmanSol hT (G.kolmogorovAt hT m₀ η) (G.continuousOn_kolmogorovAt hT m₀ η) φT t

theorem bellmanAt_eq (G : FiniteStateMFG T U d) (hT : 0 < T)
    (m₀ : Convexity.StdSimplex ℝ (Fin d)) (η : YoungStrategy T hT U d) (φT : Fin d → ℝ) :
    G.bellmanAt hT m₀ η φT =
      G.bellmanSol hT (G.kolmogorovAt hT m₀ η) (G.continuousOn_kolmogorovAt hT m₀ η) φT := by
  ext t i; show G.bellmanAt hT m₀ η φT t i = _; rw [bellmanAt]

@[simp]
theorem bellmanAt_def (G : FiniteStateMFG T U d) (hT : 0 < T)
    (m₀ : Convexity.StdSimplex ℝ (Fin d)) (η : YoungStrategy T hT U d)
    (φT : Fin d → ℝ) (t : ℝ) :
    G.bellmanAt hT m₀ η φT t =
      G.bellmanSol hT (G.kolmogorovAt hT m₀ η) (G.continuousOn_kolmogorovAt hT m₀ η) φT t := by
  show G.bellmanAt hT m₀ η φT t = _; rw [bellmanAt]

theorem bellmanAt_terminal (G : FiniteStateMFG T U d) (hT : 0 < T)
    (m₀ : Convexity.StdSimplex ℝ (Fin d)) (η : YoungStrategy T hT U d) (φT : Fin d → ℝ) :
    G.bellmanAt hT m₀ η φT T = φT := by
  rw [G.bellmanAt_def, bellmanSol_terminal]

private lemma continuousOn_bellmanAt (G : FiniteStateMFG T U d) (hT : 0 < T)
    (m₀ : Convexity.StdSimplex ℝ (Fin d)) (η : YoungStrategy T hT U d) (φT : Fin d → ℝ) :
    ContinuousOn (G.bellmanAt hT m₀ η φT) (Set.Icc 0 T) := by
  simpa only [bellmanAt_eq] using
    G.continuousOn_bellmanSol hT (G.kolmogorovAt hT m₀ η) (G.continuousOn_kolmogorovAt hT m₀ η) φT

private lemma bellmanAt_eq_add_intervalIntegral (G : FiniteStateMFG T U d) (hT : 0 < T)
    (m₀ : Convexity.StdSimplex ℝ (Fin d)) (η : YoungStrategy T hT U d) (φT : Fin d → ℝ)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) :
    G.bellmanAt hT m₀ η φT t = φT + ∫ s in t..T,
      G.hamiltonian s (G.kolmogorovAt hT m₀ η s) (G.bellmanAt hT m₀ η φT s) := by
  simpa only [bellmanAt_def] using G.bellmanSol_eq_add_intervalIntegral hT
    (G.kolmogorovAt hT m₀ η) (G.continuousOn_kolmogorovAt hT m₀ η) φT ht

omit [BorelSpace U] [NeZero d] in
private lemma abs_hamiltonian_sub_le (G : FiniteStateMFG T U d) {t₁ t₂ : ℝ}
    (ht₁ : t₁ ∈ Set.Icc (0 : ℝ) T) (ht₂ : t₂ ∈ Set.Icc (0 : ℝ) T)
    (m₁ m₂ : Convexity.StdSimplex ℝ (Fin d)) (φ₁ φ₂ : Fin d → ℝ) (i : Fin d) {B : ℝ}
    (hB : ∀ u : U,
      |(∑ j : Fin d, G.Q t₁ m₁ u i j * φ₁ j + G.g t₁ m₁ u i) -
        (∑ j : Fin d, G.Q t₂ m₂ u i j * φ₂ j + G.g t₂ m₂ u i)| ≤ B) :
    |G.hamiltonian t₁ m₁ φ₁ i - G.hamiltonian t₂ m₂ φ₂ i| ≤ B := by
  obtain ⟨u₁, _⟩ := G.exists_maximizer_hamiltonian ht₁ m₁ φ₁ i
  obtain ⟨u₂, _⟩ := G.exists_maximizer_hamiltonian ht₂ m₂ φ₂ i
  exact abs_le.mpr
    ⟨by linarith [G.purePayoff_le_hamiltonian ht₁ m₁ φ₁ i u₂, (abs_le.mp (hB u₂)).1],
     by linarith [G.purePayoff_le_hamiltonian ht₂ m₂ φ₂ i u₁, (abs_le.mp (hB u₁)).2]⟩

omit [BorelSpace U] in
private lemma norm_hamiltonian_sub_phi_le (G : FiniteStateMFG T U d) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) T) (m : Convexity.StdSimplex ℝ (Fin d)) {M_Q : ℝ}
    (hMQ : ∀ u : U, ∀ i j : Fin d, |G.Q t m u i j| ≤ M_Q) (φ₁ φ₂ : Fin d → ℝ) :
    ‖G.hamiltonian t m φ₁ - G.hamiltonian t m φ₂‖ ≤ (d : ℝ) * M_Q * ‖φ₁ - φ₂‖ := by
  have hMQ0 : 0 ≤ M_Q := (abs_nonneg _).trans (hMQ (Classical.arbitrary U) 0 0)
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i ↦
    abs_hamiltonian_sub_le G ht ht m m φ₁ φ₂ i fun u ↦ ?_
  have h1 : (∑ j, G.Q t m u i j * φ₁ j + G.g t m u i) -
      (∑ j, G.Q t m u i j * φ₂ j + G.g t m u i) = ∑ j : Fin d, G.Q t m u i j * (φ₁ j - φ₂ j) := by
    simp_rw [add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib, mul_sub]
  have hterm (j : Fin d) : |G.Q t m u i j * (φ₁ j - φ₂ j)| ≤ M_Q * ‖φ₁ - φ₂‖ := by
    rw [abs_mul]; exact mul_le_mul (hMQ u i j) (abs_apply_le_norm (φ₁ - φ₂) j) (abs_nonneg _) hMQ0
  rw [h1]
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum fun j _ ↦ hterm j).trans_eq (by simp [mul_assoc]))

omit [BorelSpace U] [NeZero d] in
private lemma continuousOn_hamiltonian_comp (G : FiniteStateMFG T U d)
    {m : ℝ → Convexity.StdSimplex ℝ (Fin d)} (hm : ContinuousOn m (Set.Icc 0 T))
    {φ : ℝ → Fin d → ℝ} (hφ : ContinuousOn φ (Set.Icc 0 T)) :
    ContinuousOn (fun s ↦ G.hamiltonian s (m s) (φ s)) (Set.Icc 0 T) := by
  rw [continuousOn_iff_continuous_domRestrict]
  refine continuous_pi fun i ↦ Metric.continuous_iff.mpr fun t₀ ε hε ↦ ?_
  let F : Set.Icc (0 : ℝ) T × U → ℝ := fun q ↦
    (∑ j : Fin d, G.Q q.1.1 (m q.1.1) q.2 i j * φ q.1.1 j) + G.g q.1.1 (m q.1.1) q.2 i
  have hF : Continuous F := by
    have hp : Continuous fun q : Set.Icc (0 : ℝ) T × U ↦ (q.1, (m q.1.1, q.2)) :=
      continuous_fst.prodMk
        (((continuousOn_iff_continuous_domRestrict.mp hm).comp continuous_fst).prodMk
          continuous_snd)
    refine (continuous_finsetSum _ fun j _ ↦ ((G.continuous_Q_entry i j).comp hp).mul
      ((continuous_apply j).comp ((continuousOn_iff_continuous_domRestrict.mp hφ).comp
        continuous_fst))).add ((G.continuous_g_entry i).comp hp)
  obtain ⟨δ, hδ, huc⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous hF) (ε / 2) (by positivity)
  refine ⟨δ, hδ, fun t ht ↦ ?_⟩
  rw [Real.dist_eq]
  refine (abs_hamiltonian_sub_le G t.2 t₀.2 (m t.1) (m t₀.1) (φ t.1) (φ t₀.1) i fun u ↦ ?_)
    |>.trans_lt (half_lt_self hε)
  have hdist : dist (t, u) (t₀, u) < δ := by simpa [Prod.dist_eq] using max_lt ht hδ
  simpa [F, Real.dist_eq] using (huc hdist).le

/-- Uniform convergence of `bellmanAt` on `[0, T]` under joint convergence of `(η, φT)` (`§6`). -/
theorem tendsto_bellmanAt_uniform (G : FiniteStateMFG T U d) (hT : 0 < T)
    (m₀ : Convexity.StdSimplex ℝ (Fin d)) {ι : Type*} {F : Filter ι}
    {ηs : ι → YoungStrategy T hT U d} {φTs : ι → Fin d → ℝ}
    {η : YoungStrategy T hT U d} {φT : Fin d → ℝ}
    (h : Tendsto (fun n ↦ (ηs n, φTs n)) F (𝓝 (η, φT))) :
    ∀ ε > 0, ∀ᶠ n in F, ∀ t ∈ Set.Icc (0 : ℝ) T,
      ‖G.bellmanAt hT m₀ (ηs n) (φTs n) t - G.bellmanAt hT m₀ η φT t‖ < ε := by
  intro ε hε
  obtain ⟨M_Q, _, hMQ⟩ := G.exists_bound_Q hT.le
  obtain ⟨L, hL⟩ := G.lipschitz_Q
  let C_H : ℝ := (d : ℝ) * M_Q
  have hCH0 : 0 ≤ C_H := by positivity
  let δ₀ : ℝ := (ε / 2) * Real.exp (-C_H * T)
  let δ_H : ℝ := (ε / (3 * T)) * Real.exp (-C_H * T)
  have hδH : 0 < δ_H := by positivity
  let m := G.kolmogorovAt hT m₀ η
  let φ := G.bellmanAt hT m₀ η φT
  have hm_c := G.continuousOn_kolmogorovAt hT m₀ η
  have hφ_c := G.continuousOn_bellmanAt hT m₀ η φT
  obtain ⟨M_φ0, hMφ0⟩ := isCompact_Icc.exists_bound_of_continuousOn hφ_c
  let M_φ : ℝ := max M_φ0 0
  have hMφ : ∀ s ∈ Set.Icc 0 T, ‖φ s‖ ≤ M_φ := fun s hs ↦ (hMφ0 s hs).trans (le_max_left _ _)
  obtain ⟨δ_g, hδg, hg_uc⟩ := exists_delta_g_sub G (ε := δ_H / 2) (by positivity)
  let δ_Q : ℝ := (δ_H / 2) / ((d : ℝ) * (L : ℝ) * M_φ + 1)
  filter_upwards [G.tendsto_kolmogorovAt_uniform hT m₀
      (continuous_fst.continuousAt.tendsto.comp h) (min δ_g δ_Q) (lt_min hδg (by positivity)),
    (Metric.tendsto_nhds.mp (continuous_snd.continuousAt.tendsto.comp h)) δ₀ (by positivity)]
    with n hmn hφn t ht
  let m_n := G.kolmogorovAt hT m₀ (ηs n)
  let φ_n := G.bellmanAt hT m₀ (ηs n) (φTs n)
  have hm_n_c := G.continuousOn_kolmogorovAt hT m₀ (ηs n)
  have hφ_n_c := G.continuousOn_bellmanAt hT m₀ (ηs n) (φTs n)
  have hH_m (s : ℝ) (hs : s ∈ Set.Icc 0 T) :
      ‖G.hamiltonian s (m_n s) (φ s) - G.hamiltonian s (m s) (φ s)‖ ≤ δ_H := by
    refine (pi_norm_le_iff_of_nonneg hδH.le).2 fun i ↦
      abs_hamiltonian_sub_le G hs hs (m_n s) (m s) (φ s) (φ s) i fun u ↦ ?_
    have hterm (j : Fin d) : |(G.Q s (m_n s) u i j - G.Q s (m s) u i j) * φ s j| ≤
        (L : ℝ) * ‖(⇑(m_n s).weights : Fin d → ℝ) - ⇑(m s).weights‖ * M_φ := by
      have hL' := hL s hs u (m_n s) (m s) i j; rw [dist_eq_norm] at hL'; rw [abs_mul]
      exact mul_le_mul hL' ((abs_apply_le_norm (φ s) j).trans (hMφ s hs)) (abs_nonneg _)
        (by positivity)
    have hQ : |∑ j : Fin d, (G.Q s (m_n s) u i j - G.Q s (m s) u i j) * φ s j| ≤
        (d : ℝ) * (L : ℝ) * M_φ * ‖(⇑(m_n s).weights : Fin d → ℝ) - ⇑(m s).weights‖ :=
      (Finset.abs_sum_le_sum_abs _ _).trans <|
        (Finset.sum_le_sum fun j _ ↦ hterm j).trans_eq (by simp; ring)
    have hlt : ((d : ℝ) * (L : ℝ) * M_φ + 1) *
        ‖(⇑(m_n s).weights : Fin d → ℝ) - ⇑(m s).weights‖ < δ_H / 2 :=
      (mul_lt_mul_of_pos_left ((hmn s hs).trans_le (min_le_right _ _)) (by positivity)).trans_eq
        (mul_div_cancel₀ _ (by positivity))
    have h1 : |∑ j : Fin d, (G.Q s (m_n s) u i j - G.Q s (m s) u i j) * φ s j| ≤ δ_H / 2 := by
      nlinarith [norm_nonneg ((⇑(m_n s).weights : Fin d → ℝ) - ⇑(m s).weights)]
    have h2 := (hg_uc s hs (m_n s) (m s) ((hmn s hs).trans_le (min_le_left _ _)) u i).le
    rw [show (∑ j, G.Q s (m_n s) u i j * φ s j + G.g s (m_n s) u i) -
        (∑ j, G.Q s (m s) u i j * φ s j + G.g s (m s) u i) =
        (∑ j, (G.Q s (m_n s) u i j - G.Q s (m s) u i j) * φ s j) +
        (G.g s (m_n s) u i - G.g s (m s) u i) by simp [sub_mul, Finset.sum_sub_distrib]; ring]
    exact (abs_add_le _ _).trans (by linarith)
  have hgr : ∀ r ∈ Set.Icc 0 T,
      ‖φ_n r - φ r‖ ≤ (δ₀ + T * δ_H) + ∫ s in r..T, C_H * ‖φ_n s - φ s‖ := by
    intro r hr
    have hi_n : IntervalIntegrable (fun s ↦ G.hamiltonian s (m_n s) (φ_n s)) volume r T :=
      ((continuousOn_hamiltonian_comp G hm_n_c hφ_n_c).mono
        (Set.Icc_subset_Icc_left hr.1)).intervalIntegrable_of_Icc hr.2
    have hi : IntervalIntegrable (fun s ↦ G.hamiltonian s (m s) (φ s)) volume r T :=
      ((continuousOn_hamiltonian_comp G hm_c hφ_c).mono
        (Set.Icc_subset_Icc_left hr.1)).intervalIntegrable_of_Icc hr.2
    have hi_c : IntervalIntegrable (fun s ↦ C_H * ‖φ_n s - φ s‖) volume r T :=
      ((continuousOn_const.mul (hφ_n_c.sub hφ_c).norm).mono
        (Set.Icc_subset_Icc_left hr.1)).intervalIntegrable_of_Icc hr.2
    have hdiff : φ_n r - φ r = (φTs n - φT) +
        ∫ s in r..T, (G.hamiltonian s (m_n s) (φ_n s) - G.hamiltonian s (m s) (φ s)) := by
      dsimp only [φ_n, φ]
      rw [G.bellmanAt_eq_add_intervalIntegral hT m₀ (ηs n) (φTs n) hr,
        G.bellmanAt_eq_add_intervalIntegral hT m₀ η φT hr,
        add_sub_add_comm, ← intervalIntegral.integral_sub hi_n hi]
    have hnorm_int : ‖∫ s in r..T, (G.hamiltonian s (m_n s) (φ_n s) -
          G.hamiltonian s (m s) (φ s))‖ ≤ (∫ s in r..T, C_H * ‖φ_n s - φ s‖) + (T - r) * δ_H := by
      refine (intervalIntegral.norm_integral_le_of_norm_le hr.2 (Eventually.of_forall fun s hs ↦ ?_)
        (hi_c.add (intervalIntegrable_const (c := δ_H)))).trans_eq ?_
      · have hsT : s ∈ Set.Icc 0 T := ⟨hr.1.trans hs.1.le, hs.2⟩
        exact (norm_sub_le_norm_sub_add_norm_sub _ (G.hamiltonian s (m_n s) (φ s)) _).trans
          (add_le_add (norm_hamiltonian_sub_phi_le G hsT (m_n s)
            (fun u ↦ hMQ s hsT (m_n s) u) (φ_n s) (φ s)) (hH_m s hsT))
      · rw [intervalIntegral.integral_add hi_c (intervalIntegrable_const (c := δ_H)),
          intervalIntegral.integral_const, smul_eq_mul]
    simp only [Function.comp_apply, dist_eq_norm] at hφn
    have hsum := (norm_add_le (φTs n - φT) _).trans (add_le_add hφn.le hnorm_int)
    rw [← hdiff] at hsum; nlinarith [hr.1, hδH.le]
  have hres := ODE.le_mul_exp_integral_of_le_add_integral_mul_l1_right
    (hφ_n_c.sub hφ_c).norm (integrableOn_const (hs := measure_Icc_lt_top.ne))
    (Eventually.of_forall fun _ ↦ hCH0) hgr t ht
  rw [intervalIntegral.integral_const, smul_eq_mul] at hres
  have hexp : (δ₀ + T * δ_H) * Real.exp ((T - t) * C_H) ≤ 5 / 6 * ε := by
    have h1 : (δ₀ + T * δ_H) * Real.exp ((T - t) * C_H) ≤
        (δ₀ + T * δ_H) * Real.exp (C_H * T) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [ht.1, hCH0])) (by positivity)
    refine h1.trans_eq ?_
    simp only [δ₀, δ_H, add_mul, mul_assoc, ← Real.exp_add]
    rw [show -C_H * T + C_H * T = 0 by ring, Real.exp_zero, mul_one]
    field_simp [hT.ne']; ring
  exact (show ‖φ_n t - φ t‖ ≤ _ from hres).trans_lt (hexp.trans_lt (by linarith))

/-- Pointwise evaluation `(η, φT) ↦ G.bellmanAt hT m₀ η φT t` is continuous for `t ∈ [0, T]`. -/
theorem continuous_bellmanAt_eval (G : FiniteStateMFG T U d) (hT : 0 < T)
    (m₀ : Convexity.StdSimplex ℝ (Fin d)) (t : Set.Icc (0 : ℝ) T) :
    Continuous (fun p : YoungStrategy T hT U d × (Fin d → ℝ) ↦
      G.bellmanAt hT m₀ p.1 p.2 t.1) := by
  refine continuous_iff_continuousAt.mpr fun p ↦ Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  filter_upwards [G.tendsto_bellmanAt_uniform hT m₀ (ηs := Prod.fst) (φTs := Prod.snd)
    tendsto_id ε hε] with q hq
  simpa [dist_eq_norm] using hq t.1 t.2

/-- Continuity of the initial Bellman value `(η, φT) ↦ φ(0)`. -/
theorem continuous_bellmanAt_zero (G : FiniteStateMFG T U d) (hT : 0 < T)
    (m₀ : Convexity.StdSimplex ℝ (Fin d)) :
    Continuous (fun p : YoungStrategy T hT U d × (Fin d → ℝ) ↦
      G.bellmanAt hT m₀ p.1 p.2 0) :=
  G.continuous_bellmanAt_eval hT m₀ ⟨0, le_rfl, hT.le⟩

end BellmanDependence

/-! ### 3. Continuous Dependence of the Linear Kolmogorov Trajectory -/

section LinearKolmogorovDependence

variable {T : ℝ} {U : Type*} {d : ℕ}
  [MetricSpace U] [CompactSpace U] [MeasurableSpace U] [Nonempty U] [BorelSpace U] [NeZero d]

/-- The forward linear Kolmogorov trajectory `μ(t)` associated with `η`. -/
@[nolint defsWithUnderscore]
def linearKolmogorovAt (G : FiniteStateMFG T U d) (hT : 0 < T)
    (m₀ μ₀ : Convexity.StdSimplex ℝ (Fin d)) (η : YoungStrategy T hT U d) (t : ℝ) : Fin d → ℝ :=
  G.linearKolmogorovSol hT μ₀ (G.kolmogorovAt hT m₀ η)
    (G.continuousOn_kolmogorovAt hT m₀ η) η.kernel η.isWeaklyMeasurableStrategy_kernel t

theorem linearKolmogorovAt_eq (G : FiniteStateMFG T U d) (hT : 0 < T)
    (m₀ μ₀ : Convexity.StdSimplex ℝ (Fin d)) (η : YoungStrategy T hT U d) :
    G.linearKolmogorovAt hT m₀ μ₀ η =
      G.linearKolmogorovSol hT μ₀ (G.kolmogorovAt hT m₀ η)
        (G.continuousOn_kolmogorovAt hT m₀ η) η.kernel η.isWeaklyMeasurableStrategy_kernel := by
  funext t; rw [linearKolmogorovAt]

@[simp]
theorem linearKolmogorovAt_def (G : FiniteStateMFG T U d) (hT : 0 < T)
    (m₀ μ₀ : Convexity.StdSimplex ℝ (Fin d)) (η : YoungStrategy T hT U d) (t : ℝ) :
    G.linearKolmogorovAt hT m₀ μ₀ η t =
      G.linearKolmogorovSol hT μ₀ (G.kolmogorovAt hT m₀ η)
        (G.continuousOn_kolmogorovAt hT m₀ η) η.kernel η.isWeaklyMeasurableStrategy_kernel t := by
  rw [linearKolmogorovAt]

private lemma continuousOn_linearKolmogorovAt (G : FiniteStateMFG T U d) (hT : 0 < T)
    (m₀ μ₀ : Convexity.StdSimplex ℝ (Fin d)) (η : YoungStrategy T hT U d) :
    ContinuousOn (G.linearKolmogorovAt hT m₀ μ₀ η) (Set.Icc 0 T) := by
  simpa only [linearKolmogorovAt_eq] using G.continuousOn_linearKolmogorovSol hT μ₀
    (G.kolmogorovAt hT m₀ η) (G.continuousOn_kolmogorovAt hT m₀ η) η.kernel
    η.isWeaklyMeasurableStrategy_kernel

private lemma norm_linearKolmogorovAt_le_one (G : FiniteStateMFG T U d) (hT : 0 < T)
    (m₀ μ₀ : Convexity.StdSimplex ℝ (Fin d)) (η : YoungStrategy T hT U d)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) :
    ‖G.linearKolmogorovAt hT m₀ μ₀ η t‖ ≤ 1 := by
  refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i ↦ ?_
  have hnn : ∀ j, 0 ≤ G.linearKolmogorovAt hT m₀ μ₀ η t j :=
    fun j ↦ G.linearKolmogorovSol_nonneg hT μ₀ _ _ η.kernel _ ht j
  rw [Real.norm_eq_abs, abs_of_nonneg (hnn i)]
  exact (Finset.single_le_sum (fun j _ ↦ hnn j) (Finset.mem_univ i)).trans_eq
    (G.sum_linearKolmogorovSol_eq_one hT μ₀ _ _ η.kernel _ ht)

/-- Uniform convergence of `linearKolmogorovAt` on `[0, T]` under narrow convergence in
`YoungStrategy` (`§6`). -/
theorem tendsto_linearKolmogorovAt_uniform (G : FiniteStateMFG T U d) (hT : 0 < T)
    (m₀ μ₀ : Convexity.StdSimplex ℝ (Fin d)) {ι : Type*} {F : Filter ι}
    {ηs : ι → YoungStrategy T hT U d} {η : YoungStrategy T hT U d}
    (hη : Tendsto ηs F (𝓝 η)) :
    ∀ ε > 0, ∀ᶠ n in F, ∀ t ∈ Set.Icc (0 : ℝ) T,
      ‖G.linearKolmogorovAt hT m₀ μ₀ (ηs n) t - G.linearKolmogorovAt hT m₀ μ₀ η t‖ < ε := by
  intro ε hε
  obtain ⟨M_Q, hMQ0, hMQ⟩ := G.exists_bound_Q hT.le
  obtain ⟨L, hL⟩ := G.lipschitz_Q
  let K : ℝ := (d : ℝ) * M_Q
  have hK0 : 0 ≤ K := by positivity
  let δ : ℝ := (ε / 2) * Real.exp (-K * T)
  let δ_m : ℝ := (δ / 2) / (T * ((d : ℝ) * (L : ℝ) + 1))
  let m := G.kolmogorovAt hT m₀ η
  let μ := G.linearKolmogorovAt hT m₀ μ₀ η
  have hm_c := G.continuousOn_kolmogorovAt hT m₀ η
  have hm_w := G.continuousOn_kolmogorovAt_weights hT m₀ η
  have hμ_c := G.continuousOn_linearKolmogorovAt hT m₀ μ₀ η
  filter_upwards [tendsto_sup_intervalIntegral_vecMul_relaxedQ G hT hμ_c hm_c hη (δ / 2)
      (by positivity),
    G.tendsto_kolmogorovAt_uniform hT m₀ hη δ_m (by positivity)] with n hn_y hn_m t ht
  let m_n := G.kolmogorovAt hT m₀ (ηs n)
  let μ_n := G.linearKolmogorovAt hT m₀ μ₀ (ηs n)
  have hm_n_c := G.continuousOn_kolmogorovAt hT m₀ (ηs n)
  have hm_n_w := G.continuousOn_kolmogorovAt_weights hT m₀ (ηs n)
  have hμ_n_c := G.continuousOn_linearKolmogorovAt hT m₀ μ₀ (ηs n)
  have hgr : ∀ r ∈ Set.Icc 0 T,
      ‖μ_n r - μ r‖ ≤ δ + K * ∫ s in (0 : ℝ)..r, ‖μ_n s - μ s‖ := by
    intro r hr
    let I₁ := ∫ s in (0 : ℝ)..r, μ_n s ᵥ* G.relaxedQ s (m_n s) ((ηs n).kernel s)
    let I₂ := ∫ s in (0 : ℝ)..r, μ s ᵥ* G.relaxedQ s (m_n s) ((ηs n).kernel s)
    let I₃ := ∫ s in (0 : ℝ)..r, μ s ᵥ* G.relaxedQ s (m s) ((ηs n).kernel s)
    let I₄ := ∫ s in (0 : ℝ)..r, μ s ᵥ* G.relaxedQ s (m s) (η.kernel s)
    have hsplit : μ_n r - μ r = (I₁ - I₂) + ((I₂ - I₃) + (I₃ - I₄)) := by
      simp only [μ_n, μ, linearKolmogorovAt_def]
      rw [G.linearKolmogorovSol_eq_add_intervalIntegral hT μ₀ m_n hm_n_c (ηs n).kernel
          (ηs n).isWeaklyMeasurableStrategy_kernel hr,
        G.linearKolmogorovSol_eq_add_intervalIntegral hT μ₀ m hm_c η.kernel
          η.isWeaklyMeasurableStrategy_kernel hr]; abel
    have h1 := norm_integral_sub_vecMul_relaxedQ_le G hT hμ_n_c hμ_c hm_n_c (ηs n) hMQ0
      (fun s hs u ↦ hMQ s hs (m_n s) u) hr
    have h2 : ‖I₂ - I₃‖ ≤ δ / 2 := by
      have hi_diff :
          IntervalIntegrable (fun s ↦ ‖(⇑(m_n s).weights : Fin d → ℝ) - ⇑(m s).weights‖)
            volume 0 r :=
        ((hm_n_w.sub hm_w).norm.mono
          (Set.Icc_subset_Icc_right hr.2)).intervalIntegrable_of_Icc hr.1
      have hint_le : (∫ s in (0 : ℝ)..r,
          ‖(⇑(m_n s).weights : Fin d → ℝ) - ⇑(m s).weights‖) ≤ r * δ_m :=
        (intervalIntegral.integral_mono_on hr.1 hi_diff intervalIntegrable_const fun s hs ↦
          (hn_m s ⟨hs.1, hs.2.trans hr.2⟩).le).trans_eq
          (by rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero])
      refine (norm_integral_vecMul_relaxedQ_diff_le G hT hμ_c
        (fun s hs ↦ norm_linearKolmogorovAt_le_one G hT m₀ μ₀ η hs) hm_n_c hm_c hm_n_w hm_w
        (ηs n) (fun s hs u ↦ hL s hs u (m_n s) (m s)) hr).trans ?_
      have hmul := mul_le_mul_of_nonneg_left hint_le (show 0 ≤ (d : ℝ) * (L : ℝ) by positivity)
      have hbd : (d : ℝ) * (L : ℝ) * (r * δ_m) ≤ T * ((d : ℝ) * (L : ℝ) + 1) * δ_m := by
        have hδm0 : 0 ≤ δ_m := by positivity
        calc (d : ℝ) * (L : ℝ) * (r * δ_m)
            ≤ (d : ℝ) * (L : ℝ) * (T * δ_m) := by gcongr; exact hr.2
          _ ≤ T * ((d : ℝ) * (L : ℝ) + 1) * δ_m := by
              rw [show T * ((d : ℝ) * (L : ℝ) + 1) * δ_m =
                (d : ℝ) * (L : ℝ) * (T * δ_m) + T * δ_m by ring]
              exact le_add_of_nonneg_right (mul_nonneg hT.le hδm0)
      exact hmul.trans (hbd.trans_eq (by simp only [δ_m]; field_simp [hT.ne']))
    calc ‖μ_n r - μ r‖ = ‖(I₁ - I₂) + ((I₂ - I₃) + (I₃ - I₄))‖ := congr_arg norm hsplit
      _ ≤ K * (∫ s in (0 : ℝ)..r, ‖μ_n s - μ s‖) + (δ / 2 + δ / 2) :=
          (norm_add_le _ _).trans (add_le_add h1
            ((norm_add_le _ _).trans (add_le_add h2 (hn_y r hr).le)))
      _ = δ + K * ∫ s in (0 : ℝ)..r, ‖μ_n s - μ s‖ := by ring
  exact (TauCeti.le_mul_exp_of_le_add_mul_integral (hμ_n_c.sub hμ_c).norm hK0 hgr t ht).trans_lt
    (exp_gronwall_lt_half hK0 ht.2 hε)

/-- Pointwise evaluation `η ↦ G.linearKolmogorovAt hT m₀ μ₀ η t` is continuous for `t ∈ [0, T]`. -/
theorem continuous_linearKolmogorovAt_eval (G : FiniteStateMFG T U d) (hT : 0 < T)
    (m₀ μ₀ : Convexity.StdSimplex ℝ (Fin d)) (t : Set.Icc (0 : ℝ) T) :
    Continuous (fun η : YoungStrategy T hT U d ↦ G.linearKolmogorovAt hT m₀ μ₀ η t.1) := by
  refine continuous_iff_continuousAt.mpr fun η ↦ Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  filter_upwards [G.tendsto_linearKolmogorovAt_uniform hT m₀ μ₀ (ηs := id) tendsto_id ε hε]
    with η' hη'
  simpa [dist_eq_norm] using hη' t.1 t.2

/-- Continuity of the terminal distribution `η ↦ μ(T)` in `YoungStrategy`. -/
theorem continuous_linearKolmogorovAt_terminal (G : FiniteStateMFG T U d) (hT : 0 < T)
    (m₀ μ₀ : Convexity.StdSimplex ℝ (Fin d)) :
    Continuous (fun η : YoungStrategy T hT U d ↦ G.linearKolmogorovAt hT m₀ μ₀ η T) :=
  G.continuous_linearKolmogorovAt_eval hT m₀ μ₀ ⟨T, hT.le, le_rfl⟩

end LinearKolmogorovDependence

/-! ### 4. Continuity of `regretAt` and Compactness of Bounded Admissible Slices -/

section RegretAndCompactness

variable {T : ℝ} {U : Type*} {d : ℕ}
  [MetricSpace U] [CompactSpace U] [MeasurableSpace U] [Nonempty U] [BorelSpace U] [NeZero d]

/-- The regret functional `J` evaluated on `(η, φT)` along `(kolmogorovAt, bellmanAt,
linearKolmogorovAt)`. -/
@[nolint defsWithUnderscore]
def regretAt (G : FiniteStateMFG T U d) (hT : 0 < T)
    (m₀ μ₀ : Convexity.StdSimplex ℝ (Fin d))
    (p : YoungStrategy T hT U d × (Fin d → ℝ)) : ℝ :=
  G.regretFunctional T μ₀ (G.kolmogorovAt hT m₀ p.1) (G.bellmanAt hT m₀ p.1 p.2)
    (G.linearKolmogorovAt hT m₀ μ₀ p.1) p.1.kernel

@[simp]
theorem regretAt_def (G : FiniteStateMFG T U d) (hT : 0 < T)
    (m₀ μ₀ : Convexity.StdSimplex ℝ (Fin d))
    (p : YoungStrategy T hT U d × (Fin d → ℝ)) :
    G.regretAt hT m₀ μ₀ p = G.regretFunctional T μ₀ (G.kolmogorovAt hT m₀ p.1)
      (G.bellmanAt hT m₀ p.1 p.2) (G.linearKolmogorovAt hT m₀ μ₀ p.1) p.1.kernel := by
  show G.regretAt hT m₀ μ₀ p = _; rw [regretAt]

private lemma continuous_runningCostIntegral (G : FiniteStateMFG T U d) (hT : 0 < T)
    (m₀ μ₀ : Convexity.StdSimplex ℝ (Fin d)) :
    Continuous (fun η : YoungStrategy T hT U d ↦
      ∫ t in (0 : ℝ)..T, G.linearKolmogorovAt hT m₀ μ₀ η t ⬝ᵥ
        G.relaxedG t (G.kolmogorovAt hT m₀ η t) (η.kernel t)) := by
  refine continuous_iff_continuousAt.mpr fun η ↦ Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  obtain ⟨M_g, _, hMg⟩ := G.exists_bound_g hT.le
  let m := G.kolmogorovAt hT m₀ η
  let μ := G.linearKolmogorovAt hT m₀ μ₀ η
  have hm_c := G.continuousOn_kolmogorovAt hT m₀ η
  have hμ_c := G.continuousOn_linearKolmogorovAt hT m₀ μ₀ η
  have hT_mem : T ∈ Set.Icc (0 : ℝ) T := ⟨hT.le, le_rfl⟩
  have hd : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
  let δ_μ : ℝ := (ε / 3) / (T * ((d : ℝ) * M_g + 1))
  have hδμ : 0 < δ_μ := by positivity
  obtain ⟨δ_g, hδg, hg_uc⟩ := exists_delta_g_sub G (ε := ε / (3 * T)) (by positivity)
  have hy_all : ∀ᶠ η' in 𝓝 η, ∀ i : Fin d,
      |(∫ t in (0 : ℝ)..T, ∫ u, μ (Set.projIcc 0 T hT.le t).1 i *
          G.g (Set.projIcc 0 T hT.le t).1 (m (Set.projIcc 0 T hT.le t).1) u i
          ∂(η'.kernel t i : Measure U)) -
        (∫ t in (0 : ℝ)..T, ∫ u, μ (Set.projIcc 0 T hT.le t).1 i *
          G.g (Set.projIcc 0 T hT.le t).1 (m (Set.projIcc 0 T hT.le t).1) u i
          ∂(η.kernel t i : Measure U))| < (ε / 3) / (d : ℝ) :=
    Filter.eventually_all.mpr fun i ↦ by
      filter_upwards [tendsto_sup_intervalIntegral_young (ηs := id) tendsto_id i
        (continuous_mul_entry hμ_c hm_c (fun t m u ↦ G.g t m u i) (G.continuous_g_entry i) i)
        ((ε / 3) / (d : ℝ)) (by positivity)] with η' hη'
      exact hη' T hT_mem
  filter_upwards [G.tendsto_linearKolmogorovAt_uniform hT m₀ μ₀ (ηs := id) tendsto_id δ_μ hδμ,
    G.tendsto_kolmogorovAt_uniform hT m₀ (ηs := id) tendsto_id δ_g hδg, hy_all]
    with η' hμ' hm' hy'
  let m' := G.kolmogorovAt hT m₀ η'
  let μ' := G.linearKolmogorovAt hT m₀ μ₀ η'
  have hm'_c2 := G.continuousOn_kolmogorovAt hT m₀ η'
  have hμ'_c2 := G.continuousOn_linearKolmogorovAt hT m₀ μ₀ η'
  have hdot {v : ℝ → Fin d → ℝ} (hv : ContinuousOn v (Set.Icc 0 T))
      {m₁ : ℝ → Convexity.StdSimplex ℝ (Fin d)} (hm₁ : ContinuousOn m₁ (Set.Icc 0 T))
      (γ : YoungStrategy T hT U d) :
      IntervalIntegrable (fun t ↦ v t ⬝ᵥ G.relaxedG t (m₁ t) (γ.kernel t)) volume 0 T := by
    simpa only [dotProduct, FiniteStateMFG.relaxedG_apply] using
      (intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).mpr
        (integrableOn_young_sum hT γ hv hm₁ G.g G.continuous_g_entry)
  let I₁ := ∫ t in (0 : ℝ)..T, μ' t ⬝ᵥ G.relaxedG t (m' t) (η'.kernel t)
  let I₂ := ∫ t in (0 : ℝ)..T, μ t ⬝ᵥ G.relaxedG t (m' t) (η'.kernel t)
  let I₃ := ∫ t in (0 : ℝ)..T, μ t ⬝ᵥ G.relaxedG t (m t) (η'.kernel t)
  let I₄ := ∫ t in (0 : ℝ)..T, μ t ⬝ᵥ G.relaxedG t (m t) (η.kernel t)
  have h1 : |I₁ - I₂| < ε / 3 := by
    dsimp only [I₁, I₂]
    rw [← intervalIntegral.integral_sub (hdot hμ'_c2 hm'_c2 η') (hdot hμ_c hm'_c2 η'),
      ← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_of_norm_le hT.le (Eventually.of_forall fun t ht ↦ ?_)
      (intervalIntegrable_const (c := (d : ℝ) * M_g * δ_μ))).trans_lt ?_
    · have htT : t ∈ Set.Icc 0 T := ⟨ht.1.le, ht.2⟩
      have hterm (i : Fin d) :
          |(μ' t - μ t) i * G.relaxedG t (m' t) (η'.kernel t) i| ≤ δ_μ * M_g := by
        rw [abs_mul, Pi.sub_apply]
        exact mul_le_mul ((abs_apply_le_norm (μ' t - μ t) i).trans (hμ' t htT).le)
          (by simpa only [FiniteStateMFG.relaxedG_apply] using
            abs_integral_prob_le (η'.kernel t i) fun u ↦ hMg t htT (m' t) u i)
          (abs_nonneg _) (by positivity)
      rw [← sub_dotProduct, Real.norm_eq_abs, dotProduct]
      exact (Finset.abs_sum_le_sum_abs _ _).trans <|
        (Finset.sum_le_sum fun i _ ↦ hterm i).trans_eq (by simp; ring)
    · rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
      exact (show T * ((d : ℝ) * M_g * δ_μ) < T * (((d : ℝ) * M_g + 1) * δ_μ) by
        nlinarith [hT, hδμ]).trans_eq (by simp only [δ_μ]; field_simp [hT.ne'])
  have h2 : |I₂ - I₃| ≤ ε / 3 := by
    dsimp only [I₂, I₃]
    rw [← intervalIntegral.integral_sub (hdot hμ_c hm'_c2 η') (hdot hμ_c hm_c η'),
      ← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_of_norm_le hT.le (Eventually.of_forall fun t ht ↦ ?_)
      (intervalIntegrable_const (c := ε / (3 * T)))).trans_eq ?_
    · have htT : t ∈ Set.Icc 0 T := ⟨ht.1.le, ht.2⟩
      have hsum_μ : ∑ i : Fin d, |μ t i| = 1 := by
        have hnn : ∀ i, 0 ≤ μ t i := fun i ↦ G.linearKolmogorovSol_nonneg hT μ₀ m hm_c η.kernel
          η.isWeaklyMeasurableStrategy_kernel htT i
        simp_rw [fun i ↦ abs_of_nonneg (hnn i)]
        exact G.sum_linearKolmogorovSol_eq_one hT μ₀ m hm_c η.kernel
          η.isWeaklyMeasurableStrategy_kernel htT
      have hterm (i : Fin d) :
          |μ t i * (G.relaxedG t (m' t) (η'.kernel t) - G.relaxedG t (m t) (η'.kernel t)) i| ≤
            |μ t i| * (ε / (3 * T)) := by
        rw [abs_mul, Pi.sub_apply]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        simpa only [FiniteStateMFG.relaxedG_apply] using abs_integral_prob_sub_le (η'.kernel t i)
          (continuous_u_slice htT (m' t) (fun t m u ↦ G.g t m u i) (G.continuous_g_entry i))
          (continuous_u_slice htT (m t) (fun t m u ↦ G.g t m u i) (G.continuous_g_entry i))
          fun u ↦ (hg_uc t htT (m' t) (m t) (hm' t htT) u i).le
      rw [← dotProduct_sub, Real.norm_eq_abs, dotProduct]
      exact (Finset.abs_sum_le_sum_abs _ _).trans <| (Finset.sum_le_sum fun i _ ↦
        hterm i).trans_eq (by rw [← Finset.sum_mul, hsum_μ, one_mul])
    · rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]; field_simp [hT.ne']
  have h3 : |I₃ - I₄| < ε / 3 := by
    dsimp only [I₃, I₄]; simp only [dotProduct, FiniteStateMFG.relaxedG_apply]
    rw [intervalIntegral_young_sum hT η' hμ_c hm_c G.g G.continuous_g_entry hT_mem,
      intervalIntegral_young_sum hT η hμ_c hm_c G.g G.continuous_g_entry hT_mem,
      ← Finset.sum_sub_distrib]
    exact (Finset.abs_sum_le_sum_abs _ _).trans_lt
      ((Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦ hy' i).trans_eq
        (by simp [mul_div_cancel₀ _ hd.ne']))
  rw [Real.dist_eq]
  linarith [abs_sub_le I₁ I₂ I₄, abs_sub_le I₂ I₃ I₄]

/-- Continuity of `G.regretAt hT m₀ μ₀` on `YoungStrategy T hT U d × (Fin d → ℝ)` (`§6`). -/
theorem continuous_regretAt (G : FiniteStateMFG T U d) (hT : 0 < T)
    (m₀ μ₀ : Convexity.StdSimplex ℝ (Fin d)) :
    Continuous (G.regretAt hT m₀ μ₀) := by
  have hcont_eq : G.regretAt hT m₀ μ₀ = fun p : YoungStrategy T hT U d × (Fin d → ℝ) ↦
      (∑ i : Fin d, μ₀.weights i * G.bellmanAt hT m₀ p.1 p.2 0 i) -
      (∑ i : Fin d, G.linearKolmogorovAt hT m₀ μ₀ p.1 T i * p.2 i) -
      ∫ t in (0 : ℝ)..T, G.linearKolmogorovAt hT m₀ μ₀ p.1 t ⬝ᵥ
        G.relaxedG t (G.kolmogorovAt hT m₀ p.1 t) (p.1.kernel t) := by
    ext p; rw [regretAt_def, regretFunctional_def]; simp [dotProduct]
  rw [hcont_eq]
  have h1 : Continuous fun p : YoungStrategy T hT U d × (Fin d → ℝ) ↦
      ∑ i : Fin d, μ₀.weights i * G.bellmanAt hT m₀ p.1 p.2 0 i :=
    continuous_finsetSum _ fun i _ ↦
      continuous_const.mul ((continuous_apply i).comp (G.continuous_bellmanAt_zero hT m₀))
  have h2 : Continuous fun p : YoungStrategy T hT U d × (Fin d → ℝ) ↦
      ∑ i : Fin d, G.linearKolmogorovAt hT m₀ μ₀ p.1 T i * p.2 i :=
    continuous_finsetSum _ fun i _ ↦
      ((continuous_apply i).comp
        ((G.continuous_linearKolmogorovAt_terminal hT m₀ μ₀).comp continuous_fst)).mul
        ((continuous_apply i).comp continuous_snd)
  exact (h1.sub h2).sub ((continuous_runningCostIntegral G hT m₀ μ₀).comp continuous_fst)

/-- Compactness of the bounded admissible slice `{ (η, φT) | m(T) = mT ∧ ‖φT‖ ≤ α }` (`§6`). -/
theorem isCompact_boundedAdmissibleSlice (G : FiniteStateMFG T U d) (hT : 0 < T)
    (m₀ mT : Convexity.StdSimplex ℝ (Fin d)) (α : ℝ) :
    IsCompact { p : YoungStrategy T hT U d × (Fin d → ℝ) |
      G.kolmogorovAt hT m₀ p.1 T = mT ∧ ‖p.2‖ ≤ α } := by
  rw [show { p : YoungStrategy T hT U d × (Fin d → ℝ) |
        G.kolmogorovAt hT m₀ p.1 T = mT ∧ ‖p.2‖ ≤ α } =
      { η : YoungStrategy T hT U d | G.kolmogorovAt hT m₀ η T = mT } ×ˢ
        Metric.closedBall (0 : Fin d → ℝ) α by ext p; simp]
  exact (G.isClosed_terminal_eq hT m₀ mT).isCompact.prod (isCompact_closedBall 0 α)

end RegretAndCompactness

end FiniteStateMFG

end

end Papers.arxiv_2204_08736
