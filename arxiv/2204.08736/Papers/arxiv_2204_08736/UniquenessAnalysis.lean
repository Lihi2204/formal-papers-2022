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

public import Papers.arxiv_2204_08736.PlanningDefs
public import Mathlib.Analysis.Convex.Function

import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Probability.Kernel.MeasurableIntegral

/-!
# Section 7 Uniqueness Analysis and `(U3)(ii)` Impossibility

This module proves the sound Section 7 uniqueness results and establishes the impossibility of
condition `(U3)(ii)` from `PPMarkovMFG_a_arxiv.tex`
(`arXiv:2204.08736v1`):

- The Lasry–Lions monotonicity identity (`Eq. (30)`) for pairs of
  classical planning solutions under `(U1)` and `(U2)`.
- Uniqueness of the population distribution flow `m₁ = m₂` on `[0, T]` under `(U1)`, `(U2)`, and
  strict Lasry–Lions monotonicity `(U3)(i)`.
- Convexity of `hamiltonian0 Q₀ g₀ t i` and the impossibility of strict concavity `(U3)(ii)`
  (and of strict convexity under the Kolmogorov row-sum condition) for any `d ≥ 1` and compact
  nonempty action space `U`.

## Main declarations

- `Papers.arxiv_2204_08736.IsStrictLasryLionsMonotone.isLasryLionsMonotone`
- `Papers.arxiv_2204_08736.FiniteStateMFG.lasryLions_integral_identity`
- `Papers.arxiv_2204_08736.FiniteStateMFG.lasryLions_terms_integral_eq_zero`
- `Papers.arxiv_2204_08736.FiniteStateMFG.integral_monotonePayoff_eq_zero`
- `Papers.arxiv_2204_08736.FiniteStateMFG.eqOn_m_of_isStrictLasryLionsMonotone`
- `Papers.arxiv_2204_08736.convexOn_hamiltonian0`
- `Papers.arxiv_2204_08736.not_strictConcaveOn_hamiltonian0`
- `Papers.arxiv_2204_08736.not_strictConvexOn_hamiltonian0_of_kolmogorov`
- `Papers.arxiv_2204_08736.FiniteStateMFG.not_U3ii_strictConcaveOn`
- `Papers.arxiv_2204_08736.FiniteStateMFG.not_U3ii_strictConvexOn`

## Source correspondence

Corresponds to `PPMarkovMFG_a_arxiv.tex` (`arXiv:2204.08736v1`),
Section 7 (`(U1)–(U3)`, `Eq. (30)`, and Proposition 7.1 at `PPMarkovMFG_a_arxiv.tex:662-697`).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped Matrix NNReal

namespace Papers.arxiv_2204_08736

noncomputable section

/-! ### 1. Monotonicity Helpers and `(U1)/(U2)` Algebraic Identities -/

section MonotonicityAndAlgebra

/-- Strict Lasry–Lions monotonicity `(U3)(i)` implies nonstrict Lasry–Lions monotonicity. -/
theorem IsStrictLasryLionsMonotone.isLasryLionsMonotone {d : ℕ} {T : ℝ}
    {g₁ : ℝ → Convexity.StdSimplex ℝ (Fin d) → Fin d → ℝ}
    (h : IsStrictLasryLionsMonotone T g₁) :
    IsLasryLionsMonotone T g₁ := by
  rw [isLasryLionsMonotone_iff]
  rw [isStrictLasryLionsMonotone_iff] at h
  intro t ht m₁ m₂
  by_cases heq : m₁ = m₂
  · subst heq
    simp
  · exact (h t ht m₁ m₂ heq).le

namespace FiniteStateMFG

variable {T : ℝ} {U : Type*} {d : ℕ} [MetricSpace U] [CompactSpace U] [MeasurableSpace U]

/-- Under `(U1)`, `G.relaxedQ t m ν` is independent of `m` for `t ∈ [0, T]`. -/
theorem relaxedQ_eq_of_isStateIndependentQ (G : FiniteStateMFG T U d)
    (hU1 : G.IsStateIndependentQ) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T)
    (m₁ m₂ : Convexity.StdSimplex ℝ (Fin d)) (ν : Fin d → ProbabilityMeasure U) :
    G.relaxedQ t m₁ ν = G.relaxedQ t m₂ ν := by
  rw [isStateIndependentQ_iff] at hU1
  ext i j
  simp only [relaxedQ_apply]
  exact integral_congr_ae
    (Eventually.of_forall fun u ↦ congr_fun (congr_fun (hU1 t ht m₁ m₂ u) i) j)

private theorem continuous_g_u' (G : FiniteStateMFG T U d) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T)
    (m : Convexity.StdSimplex ℝ (Fin d)) (i : Fin d) :
    Continuous (fun u : U ↦ G.g t m u i) :=
  (G.continuous_g_entry i).comp
    ((continuous_const (y := (⟨t, ht⟩ : Set.Icc (0 : ℝ) T))).prodMk
      (continuous_const.prodMk continuous_id))

/-- Under `(U2)`, differences in `G.relaxedG t · ν` eliminate `g₀` and reduce to `g₁`. -/
theorem relaxedG_sub_eq_of_isSeparablePayoff [BorelSpace U] (G : FiniteStateMFG T U d)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T)
    {g₀ : ℝ → U → Fin d → ℝ} {g₁ : ℝ → Convexity.StdSimplex ℝ (Fin d) → Fin d → ℝ}
    (hU2 : G.IsSeparablePayoff g₀ g₁) (m₁ m₂ : Convexity.StdSimplex ℝ (Fin d))
    (ν : Fin d → ProbabilityMeasure U) :
    G.relaxedG t m₁ ν - G.relaxedG t m₂ ν = g₁ t m₁ - g₁ t m₂ := by
  rw [isSeparablePayoff_iff] at hU2
  ext i
  have hint (m : Convexity.StdSimplex ℝ (Fin d)) :
      Integrable (fun u : U ↦ G.g t m u i) (ν i : Measure U) :=
    (G.continuous_g_u' ht m i).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  simp only [Pi.sub_apply, relaxedG_apply]
  rw [← integral_sub (hint m₁) (hint m₂)]
  have heq : (fun u : U ↦ G.g t m₁ u i - G.g t m₂ u i) = fun _ ↦ g₁ t m₁ i - g₁ t m₂ i := by
    funext u
    have h1 := congr_fun (hU2 t ht m₁ u) i
    have h2 := congr_fun (hU2 t ht m₂ u) i
    simp only [Pi.add_apply] at h1 h2
    linarith
  rw [heq]
  simp [measureReal_def]

end FiniteStateMFG

end MonotonicityAndAlgebra

/-! ### 2. Measurability, Integrability, and Lasry–Lions Identity (`§7`) -/

section LasryLionsIdentity

private theorem continuousOn_simplex_of_ac {d : ℕ} {T : ℝ} (hT : 0 ≤ T)
    {m : ℝ → Convexity.StdSimplex ℝ (Fin d)}
    (hm : AbsolutelyContinuousOnInterval (fun t ↦ (⇑(m t).weights : Fin d → ℝ)) 0 T) :
    ContinuousOn m (Set.Icc 0 T) :=
  (Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin d)).continuousOn_iff.mpr
    (by simpa [Function.comp_def, Set.uIcc_of_le hT] using hm.continuousOn)

private theorem ac_dotProduct {d : ℕ} {a b : ℝ} {f g : ℝ → Fin d → ℝ}
    (hf : AbsolutelyContinuousOnInterval f a b)
    (hg : AbsolutelyContinuousOnInterval g a b) :
    AbsolutelyContinuousOnInterval (fun t ↦ f t ⬝ᵥ g t) a b := by
  have hcoord (i : Fin d) : AbsolutelyContinuousOnInterval (fun t ↦ f t i * g t i) a b := by
    let L : (Fin d → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) i
    exact (L.lipschitzWith.comp_absolutelyContinuousOnInterval hf).mul
      (L.lipschitzWith.comp_absolutelyContinuousOnInterval hg)
  have hsum : ∀ s : Finset (Fin d),
      AbsolutelyContinuousOnInterval (fun t ↦ ∑ i ∈ s, f t i * g t i) a b := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty =>
      simpa using (LipschitzWith.const (0 : ℝ)).lipschitzOnWith.absolutelyContinuousOnInterval
        (a := a) (b := b)
    | @insert i s hi ih =>
      have hfun : (fun t ↦ ∑ j ∈ insert i s, f t j * g t j) =
          (fun t ↦ f t i * g t i) + fun t ↦ ∑ j ∈ s, f t j * g t j := by
        funext t
        simp [Finset.sum_insert hi]
      rw [hfun]
      exact (hcoord i).add ih
  simpa [dotProduct] using hsum Finset.univ

private theorem hasDerivAt_dotProduct {d : ℕ} {f g : ℝ → Fin d → ℝ} {v w : Fin d → ℝ} {t : ℝ}
    (hf : HasDerivAt f v t) (hg : HasDerivAt g w t) :
    HasDerivAt (fun s ↦ f s ⬝ᵥ g s) (v ⬝ᵥ g t + f t ⬝ᵥ w) t := by
  have hterm (i : Fin d) :
      HasDerivAt (fun s ↦ f s i * g s i) (v i * g t i + f t i * w i) t := by
    let L : (Fin d → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) i
    exact (L.hasFDerivAt.comp_hasDerivAt t hf).mul (L.hasFDerivAt.comp_hasDerivAt t hg)
  simpa [dotProduct, Finset.sum_add_distrib] using HasDerivAt.fun_sum fun i _ ↦ hterm i

private theorem intervalIntegrable_finset_sum {ι : Type*} (s : Finset ι)
    {f : ι → ℝ → ℝ} {a b : ℝ} (h : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun t ↦ ∑ i ∈ s, f i t) volume a b := by
  have hfn : (∑ i ∈ s, f i) = fun t ↦ ∑ i ∈ s, f i t := by
    funext t
    simp
  exact hfn ▸ IntervalIntegrable.sum s h

private theorem intervalIntegrable_kernel_continuous {T : ℝ} {U : Type*} {d : ℕ}
    [MetricSpace U] [CompactSpace U] [MeasurableSpace U] [Nonempty U] [BorelSpace U]
    {hT : 0 < T} (η : YoungStrategy T hT U d)
    {m : ℝ → Convexity.StdSimplex ℝ (Fin d)} (hm : ContinuousOn m (Set.Icc 0 T)) (i : Fin d)
    {f : ℝ → Convexity.StdSimplex ℝ (Fin d) → U → ℝ}
    (hf : Continuous (fun p : Set.Icc (0 : ℝ) T × Convexity.StdSimplex ℝ (Fin d) × U ↦
      f p.1.1 p.2.1 p.2.2)) :
    IntervalIntegrable (fun t ↦ ∫ u, f t (m t) u ∂(η.kernel t i : Measure U)) volume 0 T := by
  let Gf : Set.Icc (0 : ℝ) T × U → ℝ := fun p ↦ f p.1.1 (m p.1.1) p.2
  have hGf_cont : Continuous Gf :=
    hf.comp (continuous_fst.prodMk ((hm.domRestrict.comp continuous_fst).prodMk continuous_snd))
  let κ : ProbabilityTheory.Kernel (Set.Icc (0 : ℝ) T) U :=
    (η.measure i : Measure (Set.Icc (0 : ℝ) T × U)).condKernel
  let q : Set.Icc (0 : ℝ) T → ℝ := fun s ↦ ∫ u, Gf (s, u) ∂(κ s)
  have hq_meas : StronglyMeasurable q := hGf_cont.stronglyMeasurable.integral_kernel_prod_right'
  have h_ae : AEStronglyMeasurable
      (fun t ↦ ∫ u, f t (m t) u ∂(η.kernel t i : Measure U))
      (volume.restrict (Set.Icc 0 T)) := by
    refine (hq_meas.comp_measurable
      (continuous_projIcc (h := hT.le)).measurable).aestronglyMeasurable.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    simp only [Function.comp_apply, q, Gf]
    rw [Set.projIcc_of_mem hT.le ht, η.kernel_apply_of_mem ht i]
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  have hint_Icc : IntegrableOn
      (fun t ↦ ∫ u, f t (m t) u ∂(η.kernel t i : Measure U)) (Set.Icc 0 T) := by
    refine (integrableOn_const (C := M) (hs := measure_Icc_lt_top.ne)).mono' h_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact (norm_integral_le_of_norm_le (integrable_const M) (Eventually.of_forall fun u ↦
      hM (⟨t, ht⟩, m t, u) (Set.mem_univ _))).trans_eq (by simp [measureReal_def])
  exact (intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).mpr hint_Icc

private theorem intervalIntegrable_crossTerm {T : ℝ} {U : Type*} {d : ℕ}
    [MetricSpace U] [CompactSpace U] [MeasurableSpace U] [Nonempty U] [BorelSpace U]
    (G : FiniteStateMFG T U d) {hT : 0 < T}
    {m₀ mT : Convexity.StdSimplex ℝ (Fin d)} {ν₁ ν₂ : YoungStrategy T hT U d}
    {m₁ m₂ : ℝ → Convexity.StdSimplex ℝ (Fin d)} {φ₁ φ₂ : ℝ → Fin d → ℝ}
    (hsol₁ : G.IsClassicalSolutionWith hT m₀ mT ν₁ m₁ φ₁)
    (hsol₂ : G.IsClassicalSolutionWith hT m₀ mT ν₂ m₂ φ₂) :
    IntervalIntegrable (fun t ↦ (⇑(m₁ t).weights) ⬝ᵥ
      (G.hamiltonian t (m₂ t) (φ₂ t) -
        (G.relaxedQ t (m₂ t) (ν₁.kernel t) *ᵥ φ₂ t + G.relaxedG t (m₂ t) (ν₁.kernel t))))
      volume 0 T := by
  rw [FiniteStateMFG.isClassicalSolutionWith_iff, FiniteStateMFG.isKolmogorovSolution_iff,
    FiniteStateMFG.isBellmanSolution_iff] at hsol₁ hsol₂
  have hm₁_cont := continuousOn_simplex_of_ac hT.le hsol₁.1.1
  have hm₂_cont := continuousOn_simplex_of_ac hT.le hsol₂.1.1
  have hφ₂_cont : ContinuousOn φ₂ (Set.Icc 0 T) := by
    simpa [Set.uIcc_of_le hT.le] using hsol₂.2.2.1.1.continuousOn
  have hm₁_w (i : Fin d) : ContinuousOn (fun t ↦ (m₁ t).weights i) (Set.uIcc 0 T) := by
    rw [Set.uIcc_of_le hT.le]
    exact (continuous_apply i).comp_continuousOn
      ((Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin d)).continuous.comp_continuousOn
        hm₁_cont)
  have hφ₂_w (j : Fin d) : ContinuousOn (fun t ↦ φ₂ t j) (Set.uIcc 0 T) := by
    rw [Set.uIcc_of_le hT.le]
    exact (continuous_apply j).comp_continuousOn hφ₂_cont
  have hderiv_int : IntervalIntegrable (deriv φ₂) volume 0 T :=
    hsol₂.2.2.1.1.intervalIntegrable_deriv_of_finiteDimensional
  have hH_coord (i : Fin d) :
      IntervalIntegrable (fun t ↦ (m₁ t).weights i * G.hamiltonian t (m₂ t) (φ₂ t) i)
        volume 0 T := by
    let L : (Fin d → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) i
    have hL_int : IntervalIntegrable (fun t ↦ -L (deriv φ₂ t)) volume 0 T :=
      ⟨(L.integrable_comp hderiv_int.1).neg, (L.integrable_comp hderiv_int.2).neg⟩
    have hprod_int := hL_int.continuousOn_mul (hm₁_w i)
    refine hprod_int.congr_ae ?_
    rw [Set.uIoc_of_le hT.le]
    filter_upwards [hsol₂.2.2.1.2] with t ht
    have hH : G.hamiltonian t (m₂ t) (φ₂ t) = -deriv φ₂ t := by rw [ht.deriv, neg_neg]
    simp only [L, ContinuousLinearMap.proj_apply, hH, Pi.neg_apply]
  have hQ_coord (i j : Fin d) :
      IntervalIntegrable
        (fun t ↦ (m₁ t).weights i * (G.relaxedQ t (m₂ t) (ν₁.kernel t) i j * φ₂ t j))
        volume 0 T := by
    have hQ_int :
        IntervalIntegrable (fun t ↦ G.relaxedQ t (m₂ t) (ν₁.kernel t) i j) volume 0 T := by
      simpa only [FiniteStateMFG.relaxedQ_apply] using
        intervalIntegrable_kernel_continuous ν₁ hm₂_cont i
          (f := fun t m u ↦ G.Q t m u i j) (G.continuous_Q_entry i j)
    exact (hQ_int.mul_continuousOn (hφ₂_w j)).continuousOn_mul (hm₁_w i)
  have hG_coord (i : Fin d) :
      IntervalIntegrable (fun t ↦ (m₁ t).weights i * G.relaxedG t (m₂ t) (ν₁.kernel t) i)
        volume 0 T := by
    have hG_int : IntervalIntegrable (fun t ↦ G.relaxedG t (m₂ t) (ν₁.kernel t) i) volume 0 T := by
      simpa only [FiniteStateMFG.relaxedG_apply] using
        intervalIntegrable_kernel_continuous ν₁ hm₂_cont i
          (f := fun t m u ↦ G.g t m u i) (G.continuous_g_entry i)
    exact hG_int.continuousOn_mul (hm₁_w i)
  have hterm (i : Fin d) :
      IntervalIntegrable (fun t ↦ (m₁ t).weights i *
        (G.hamiltonian t (m₂ t) (φ₂ t) -
          (G.relaxedQ t (m₂ t) (ν₁.kernel t) *ᵥ φ₂ t + G.relaxedG t (m₂ t) (ν₁.kernel t))) i)
        volume 0 T := by
    have hmulVec := intervalIntegrable_finset_sum Finset.univ fun j _ ↦ hQ_coord i j
    have hcongr :
        (fun t ↦ (m₁ t).weights i *
          (G.hamiltonian t (m₂ t) (φ₂ t) -
            (G.relaxedQ t (m₂ t) (ν₁.kernel t) *ᵥ φ₂ t +
              G.relaxedG t (m₂ t) (ν₁.kernel t))) i) =
        fun t ↦ (m₁ t).weights i * G.hamiltonian t (m₂ t) (φ₂ t) i -
          ((∑ j : Fin d, (m₁ t).weights i *
            (G.relaxedQ t (m₂ t) (ν₁.kernel t) i j * φ₂ t j)) +
            (m₁ t).weights i * G.relaxedG t (m₂ t) (ν₁.kernel t) i) := by
      funext t
      simp only [Pi.sub_apply, Pi.add_apply, Matrix.mulVec, dotProduct,
        mul_sub, mul_add, Finset.mul_sum]
    rw [hcongr]
    exact (hH_coord i).sub (hmulVec.add (hG_coord i))
  simpa only [dotProduct] using intervalIntegrable_finset_sum Finset.univ fun i _ ↦ hterm i

private theorem continuousOn_g₁Diff {T : ℝ} {U : Type*} {d : ℕ}
    [MetricSpace U] [CompactSpace U] [MeasurableSpace U] [Nonempty U] [BorelSpace U]
    (G : FiniteStateMFG T U d) {hT : 0 < T}
    {m₀ mT : Convexity.StdSimplex ℝ (Fin d)}
    {g₀ : ℝ → U → Fin d → ℝ} {g₁ : ℝ → Convexity.StdSimplex ℝ (Fin d) → Fin d → ℝ}
    (hU2 : G.IsSeparablePayoff g₀ g₁)
    {ν₁ ν₂ : YoungStrategy T hT U d}
    {m₁ m₂ : ℝ → Convexity.StdSimplex ℝ (Fin d)} {φ₁ φ₂ : ℝ → Fin d → ℝ}
    (hsol₁ : G.IsClassicalSolutionWith hT m₀ mT ν₁ m₁ φ₁)
    (hsol₂ : G.IsClassicalSolutionWith hT m₀ mT ν₂ m₂ φ₂) :
    ContinuousOn (fun t ↦
      (⇑(m₁ t).weights - ⇑(m₂ t).weights) ⬝ᵥ (g₁ t (m₂ t) - g₁ t (m₁ t))) (Set.Icc 0 T) := by
  rw [FiniteStateMFG.isClassicalSolutionWith_iff, FiniteStateMFG.isKolmogorovSolution_iff]
    at hsol₁ hsol₂
  rw [FiniteStateMFG.isSeparablePayoff_iff] at hU2
  have hm₁_cont := continuousOn_simplex_of_ac hT.le hsol₁.1.1
  have hm₂_cont := continuousOn_simplex_of_ac hT.le hsol₂.1.1
  let u₀ : U := Classical.arbitrary U
  let F : ℝ → ℝ := fun t ↦
    (⇑(m₁ t).weights - ⇑(m₂ t).weights) ⬝ᵥ (G.g t (m₂ t) u₀ - G.g t (m₁ t) u₀)
  have hF_cont : ContinuousOn F (Set.Icc 0 T) := by
    have hw (m : ℝ → Convexity.StdSimplex ℝ (Fin d)) (hm : ContinuousOn m (Set.Icc 0 T)) :
        ContinuousOn (fun t ↦ (⇑(m t).weights : Fin d → ℝ)) (Set.Icc 0 T) :=
      (Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin d)).continuous.comp_continuousOn
        hm
    have hg_cont (m : ℝ → Convexity.StdSimplex ℝ (Fin d)) (hm : ContinuousOn m (Set.Icc 0 T))
        (i : Fin d) : ContinuousOn (fun t ↦ G.g t (m t) u₀ i) (Set.Icc 0 T) :=
      continuousOn_iff_continuous_domRestrict.mpr ((G.continuous_g_entry i).comp
        (continuous_id.prodMk (hm.domRestrict.prodMk continuous_const)))
    have hterm (i : Fin d) : ContinuousOn
        (fun t ↦ ((m₁ t).weights i - (m₂ t).weights i) *
          (G.g t (m₂ t) u₀ i - G.g t (m₁ t) u₀ i)) (Set.Icc 0 T) :=
      (((continuous_apply i).comp_continuousOn (hw m₁ hm₁_cont)).sub
        ((continuous_apply i).comp_continuousOn (hw m₂ hm₂_cont))).mul
        ((hg_cont m₂ hm₂_cont i).sub (hg_cont m₁ hm₁_cont i))
    have hsum : ∀ s : Finset (Fin d), ContinuousOn
        (fun t ↦ ∑ i ∈ s, ((m₁ t).weights i - (m₂ t).weights i) *
          (G.g t (m₂ t) u₀ i - G.g t (m₁ t) u₀ i)) (Set.Icc 0 T) := by
      intro s
      classical
      induction s using Finset.induction_on with
      | empty => simpa using continuousOn_const
      | @insert i s hi ih =>
        have hfn : (fun t ↦ ∑ j ∈ insert i s, ((m₁ t).weights j - (m₂ t).weights j) *
            (G.g t (m₂ t) u₀ j - G.g t (m₁ t) u₀ j)) =
            fun t ↦ ((m₁ t).weights i - (m₂ t).weights i) *
              (G.g t (m₂ t) u₀ i - G.g t (m₁ t) u₀ i) +
              ∑ j ∈ s, ((m₁ t).weights j - (m₂ t).weights j) *
                (G.g t (m₂ t) u₀ j - G.g t (m₁ t) u₀ j) := by
          funext t
          simp [Finset.sum_insert hi]
        rw [hfn]
        exact (hterm i).add ih
    simpa only [F, dotProduct, Pi.sub_apply] using hsum Finset.univ
  refine hF_cont.congr fun t ht ↦ ?_
  dsimp only [F]
  have heq : G.g t (m₂ t) u₀ - G.g t (m₁ t) u₀ = g₁ t (m₂ t) - g₁ t (m₁ t) := by
    ext i
    have h2 := congr_fun (hU2 t ht (m₂ t) u₀) i
    have h1 := congr_fun (hU2 t ht (m₁ t) u₀) i
    simp only [Pi.add_apply] at h1 h2
    simp only [Pi.sub_apply]
    linarith
  rw [heq]

namespace FiniteStateMFG

/-- **Lasry–Lions Monotonicity Identity (Eq. (30)):**
for any two classical planning solutions `(ν₁, m₁, φ₁)` and `(ν₂, m₂, φ₂)` under `(U1)` and `(U2)`,
the sum of the two optimality gaps and the Lasry–Lions monotonicity term integrates to zero over
`[0, T]`. -/
theorem lasryLions_integral_identity {T : ℝ} {U : Type*} {d : ℕ}
    [MetricSpace U] [CompactSpace U] [MeasurableSpace U] [Nonempty U] [BorelSpace U]
    (G : FiniteStateMFG T U d) {hT : 0 < T}
    {m₀ mT : Convexity.StdSimplex ℝ (Fin d)}
    {g₀ : ℝ → U → Fin d → ℝ} {g₁ : ℝ → Convexity.StdSimplex ℝ (Fin d) → Fin d → ℝ}
    (hU1 : G.IsStateIndependentQ) (hU2 : G.IsSeparablePayoff g₀ g₁)
    {ν₁ ν₂ : YoungStrategy T hT U d}
    {m₁ m₂ : ℝ → Convexity.StdSimplex ℝ (Fin d)} {φ₁ φ₂ : ℝ → Fin d → ℝ}
    (hsol₁ : G.IsClassicalSolutionWith hT m₀ mT ν₁ m₁ φ₁)
    (hsol₂ : G.IsClassicalSolutionWith hT m₀ mT ν₂ m₂ φ₂) :
    ∫ t in (0 : ℝ)..T,
      ((⇑(m₁ t).weights) ⬝ᵥ
        (G.hamiltonian t (m₂ t) (φ₂ t) -
          (G.relaxedQ t (m₂ t) (ν₁.kernel t) *ᵥ φ₂ t +
            G.relaxedG t (m₂ t) (ν₁.kernel t))) +
       (⇑(m₂ t).weights) ⬝ᵥ
        (G.hamiltonian t (m₁ t) (φ₁ t) -
          (G.relaxedQ t (m₁ t) (ν₂.kernel t) *ᵥ φ₁ t +
            G.relaxedG t (m₁ t) (ν₂.kernel t))) +
       (⇑(m₁ t).weights - ⇑(m₂ t).weights) ⬝ᵥ (g₁ t (m₂ t) - g₁ t (m₁ t))) = 0 := by
  rw [isClassicalSolutionWith_iff, isKolmogorovSolution_iff, isBellmanSolution_iff] at hsol₁ hsol₂
  let dm : ℝ → Fin d → ℝ := fun t ↦ ⇑(m₁ t).weights - ⇑(m₂ t).weights
  let dφ : ℝ → Fin d → ℝ := fun t ↦ φ₁ t - φ₂ t
  let W : ℝ → ℝ := fun t ↦ dm t ⬝ᵥ dφ t
  have hW_ac : AbsolutelyContinuousOnInterval W 0 T :=
    ac_dotProduct (hsol₁.1.1.sub hsol₂.1.1) (hsol₁.2.2.1.1.sub hsol₂.2.2.1.1)
  have hm₁_d := (ae_restrict_iff' measurableSet_Ioc).mp hsol₁.1.2.2
  have hm₂_d := (ae_restrict_iff' measurableSet_Ioc).mp hsol₂.1.2.2
  have hφ₁_d := (ae_restrict_iff' measurableSet_Ioc).mp hsol₁.2.2.1.2
  have hφ₂_d := (ae_restrict_iff' measurableSet_Ioc).mp hsol₂.2.2.1.2
  have hopt₁ := (ae_restrict_iff' measurableSet_Ioc).mp hsol₁.2.2.2
  have hopt₂ := (ae_restrict_iff' measurableSet_Ioc).mp hsol₂.2.2.2
  have hder : ∀ᵐ t, t ∈ Set.uIoc 0 T →
      HasDerivAt W
        ((⇑(m₁ t).weights) ⬝ᵥ
          (G.hamiltonian t (m₂ t) (φ₂ t) -
            (G.relaxedQ t (m₂ t) (ν₁.kernel t) *ᵥ φ₂ t +
              G.relaxedG t (m₂ t) (ν₁.kernel t))) +
         (⇑(m₂ t).weights) ⬝ᵥ
          (G.hamiltonian t (m₁ t) (φ₁ t) -
            (G.relaxedQ t (m₁ t) (ν₂.kernel t) *ᵥ φ₁ t +
              G.relaxedG t (m₁ t) (ν₂.kernel t))) +
         (⇑(m₁ t).weights - ⇑(m₂ t).weights) ⬝ᵥ (g₁ t (m₂ t) - g₁ t (m₁ t))) t := by
    rw [Set.uIoc_of_le hT.le]
    filter_upwards [hm₁_d, hm₂_d, hφ₁_d, hφ₂_d, hopt₁, hopt₂] with t hm₁ hm₂ hφ₁ hφ₂ ho₁ ho₂ hmem
    have ht_icc : t ∈ Set.Icc (0 : ℝ) T := Set.Ioc_subset_Icc_self hmem
    have hW_t := hasDerivAt_dotProduct ((hm₁ hmem).fun_sub (hm₂ hmem))
      ((hφ₁ hmem).fun_sub (hφ₂ hmem))
    have hQ₁ := G.relaxedQ_eq_of_isStateIndependentQ hU1 ht_icc (m₁ t) (m₂ t) (ν₁.kernel t)
    have hQ₂ := G.relaxedQ_eq_of_isStateIndependentQ hU1 ht_icc (m₂ t) (m₁ t) (ν₂.kernel t)
    have hG₁ := G.relaxedG_sub_eq_of_isSeparablePayoff ht_icc hU2 (m₁ t) (m₂ t) (ν₁.kernel t)
    have hG₂ := G.relaxedG_sub_eq_of_isSeparablePayoff ht_icc hU2 (m₂ t) (m₁ t) (ν₂.kernel t)
    have ho₁' : G.hamiltonian t (m₁ t) (φ₁ t) =
        G.relaxedQ t (m₂ t) (ν₁.kernel t) *ᵥ φ₁ t + G.relaxedG t (m₁ t) (ν₁.kernel t) := by
      rw [← hQ₁, (G.isOptimalControl_iff _ _ _ _).mp (ho₁ hmem)]
    have ho₂' : G.hamiltonian t (m₂ t) (φ₂ t) =
        G.relaxedQ t (m₁ t) (ν₂.kernel t) *ᵥ φ₂ t + G.relaxedG t (m₂ t) (ν₂.kernel t) := by
      rw [← hQ₂, (G.isOptimalControl_iff _ _ _ _).mp (ho₂ hmem)]
    have halg :
        (((⇑(m₁ t).weights) ᵥ* G.relaxedQ t (m₁ t) (ν₁.kernel t) -
          (⇑(m₂ t).weights) ᵥ* G.relaxedQ t (m₂ t) (ν₂.kernel t)) ⬝ᵥ (φ₁ t - φ₂ t) +
          (⇑(m₁ t).weights - ⇑(m₂ t).weights) ⬝ᵥ
            (-G.hamiltonian t (m₁ t) (φ₁ t) - -G.hamiltonian t (m₂ t) (φ₂ t))) =
        (⇑(m₁ t).weights) ⬝ᵥ
          (G.hamiltonian t (m₂ t) (φ₂ t) -
            (G.relaxedQ t (m₂ t) (ν₁.kernel t) *ᵥ φ₂ t +
              G.relaxedG t (m₂ t) (ν₁.kernel t))) +
        (⇑(m₂ t).weights) ⬝ᵥ
          (G.hamiltonian t (m₁ t) (φ₁ t) -
            (G.relaxedQ t (m₁ t) (ν₂.kernel t) *ᵥ φ₁ t +
              G.relaxedG t (m₁ t) (ν₂.kernel t))) +
        (⇑(m₁ t).weights - ⇑(m₂ t).weights) ⬝ᵥ (g₁ t (m₂ t) - g₁ t (m₁ t)) := by
      rw [sub_dotProduct, ← Matrix.dotProduct_mulVec, ← Matrix.dotProduct_mulVec, hQ₁, hQ₂]
      simp only [dotProduct, Pi.sub_apply, Pi.add_apply, Pi.neg_apply, Matrix.mulVec_sub]
      rw [← Finset.sum_sub_distrib]
      simp only [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have h1 := congr_fun ho₁' i
      have h2 := congr_fun ho₂' i
      have hg1 := congr_fun hG₁ i
      have hg2 := congr_fun hG₂ i
      simp only [Pi.add_apply, Pi.sub_apply] at h1 h2 hg1 hg2
      linear_combination -(⇑(m₁ t).weights i) * (h1 + hg1) - (⇑(m₂ t).weights i) * (h2 + hg2)
    rw [← halg]
    exact hW_t
  have hFTC := hW_ac.integral_eq_sub_of_ae_hasDerivAt hder
  have hW0 : W 0 = 0 := by simp [W, dm, hsol₁.1.2.1, hsol₂.1.2.1]
  have hWT : W T = 0 := by simp [W, dm, hsol₁.2.1, hsol₂.2.1]
  rw [hW0, hWT, sub_zero] at hFTC
  exact hFTC

/-- Under `(U1)`, `(U2)`, and nonstrict Lasry–Lions monotonicity, all three nonnegative terms in
`lasryLions_integral_identity` have zero integral over `[0, T]`. -/
theorem lasryLions_terms_integral_eq_zero {T : ℝ} {U : Type*} {d : ℕ}
    [MetricSpace U] [CompactSpace U] [MeasurableSpace U] [Nonempty U] [BorelSpace U]
    (G : FiniteStateMFG T U d) {hT : 0 < T}
    {m₀ mT : Convexity.StdSimplex ℝ (Fin d)}
    {g₀ : ℝ → U → Fin d → ℝ} {g₁ : ℝ → Convexity.StdSimplex ℝ (Fin d) → Fin d → ℝ}
    (hU1 : G.IsStateIndependentQ) (hU2 : G.IsSeparablePayoff g₀ g₁)
    (hmono : IsLasryLionsMonotone T g₁)
    {ν₁ ν₂ : YoungStrategy T hT U d}
    {m₁ m₂ : ℝ → Convexity.StdSimplex ℝ (Fin d)} {φ₁ φ₂ : ℝ → Fin d → ℝ}
    (hsol₁ : G.IsClassicalSolutionWith hT m₀ mT ν₁ m₁ φ₁)
    (hsol₂ : G.IsClassicalSolutionWith hT m₀ mT ν₂ m₂ φ₂) :
    (∫ t in (0 : ℝ)..T, (⇑(m₁ t).weights) ⬝ᵥ
      (G.hamiltonian t (m₂ t) (φ₂ t) -
        (G.relaxedQ t (m₂ t) (ν₁.kernel t) *ᵥ φ₂ t +
          G.relaxedG t (m₂ t) (ν₁.kernel t)))) = 0 ∧
    (∫ t in (0 : ℝ)..T, (⇑(m₂ t).weights) ⬝ᵥ
      (G.hamiltonian t (m₁ t) (φ₁ t) -
        (G.relaxedQ t (m₁ t) (ν₂.kernel t) *ᵥ φ₁ t +
          G.relaxedG t (m₁ t) (ν₂.kernel t)))) = 0 ∧
    (∫ t in (0 : ℝ)..T,
      (⇑(m₁ t).weights - ⇑(m₂ t).weights) ⬝ᵥ (g₁ t (m₁ t) - g₁ t (m₂ t))) = 0 := by
  let A : ℝ → ℝ := fun t ↦ (⇑(m₁ t).weights) ⬝ᵥ
    (G.hamiltonian t (m₂ t) (φ₂ t) -
      (G.relaxedQ t (m₂ t) (ν₁.kernel t) *ᵥ φ₂ t + G.relaxedG t (m₂ t) (ν₁.kernel t)))
  let B : ℝ → ℝ := fun t ↦ (⇑(m₂ t).weights) ⬝ᵥ
    (G.hamiltonian t (m₁ t) (φ₁ t) -
      (G.relaxedQ t (m₁ t) (ν₂.kernel t) *ᵥ φ₁ t + G.relaxedG t (m₁ t) (ν₂.kernel t)))
  let C : ℝ → ℝ := fun t ↦ (⇑(m₁ t).weights - ⇑(m₂ t).weights) ⬝ᵥ (g₁ t (m₂ t) - g₁ t (m₁ t))
  have hA_int := intervalIntegrable_crossTerm G hsol₁ hsol₂
  have hB_int := intervalIntegrable_crossTerm G hsol₂ hsol₁
  have hC_int : IntervalIntegrable C volume 0 T :=
    (continuousOn_g₁Diff G hU2 hsol₁ hsol₂).intervalIntegrable_of_Icc hT.le
  have h_gap_nn (m' m'' : Convexity.StdSimplex ℝ (Fin d)) (φ'' : Fin d → ℝ)
      (ν' : Fin d → ProbabilityMeasure U) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) :
      0 ≤ (⇑m'.weights) ⬝ᵥ
        (G.hamiltonian t m'' φ'' - (G.relaxedQ t m'' ν' *ᵥ φ'' + G.relaxedG t m'' ν')) :=
    Finset.sum_nonneg fun i _ ↦
      mul_nonneg (m'.nonneg i) (sub_nonneg.mpr (G.relaxedPayoff_le_hamiltonian ht m'' φ'' ν' i))
  have hA_nn : 0 ≤ ∫ t in (0 : ℝ)..T, A t :=
    intervalIntegral.integral_nonneg hT.le fun t ht ↦ h_gap_nn (m₁ t) (m₂ t) (φ₂ t) (ν₁.kernel t) ht
  have hB_nn : 0 ≤ ∫ t in (0 : ℝ)..T, B t :=
    intervalIntegral.integral_nonneg hT.le fun t ht ↦ h_gap_nn (m₂ t) (m₁ t) (φ₁ t) (ν₂.kernel t) ht
  have hC_nn : 0 ≤ ∫ t in (0 : ℝ)..T, C t := by
    refine intervalIntegral.integral_nonneg hT.le fun t ht ↦ ?_
    have hm := (isLasryLionsMonotone_iff T g₁).mp hmono t ht (m₁ t) (m₂ t)
    rw [show C t = -((⇑(m₁ t).weights - ⇑(m₂ t).weights) ⬝ᵥ (g₁ t (m₁ t) - g₁ t (m₂ t))) by
      simp [C, neg_sub]]
    linarith
  have hsum := G.lasryLions_integral_identity hU1 hU2 hsol₁ hsol₂
  change ∫ t in (0 : ℝ)..T, (A t + B t + C t) = 0 at hsum
  rw [intervalIntegral.integral_add (hA_int.add hB_int) hC_int,
    intervalIntegral.integral_add hA_int hB_int] at hsum
  have hA0 : ∫ t in (0 : ℝ)..T, A t = 0 := by linarith
  have hB0 : ∫ t in (0 : ℝ)..T, B t = 0 := by linarith
  have hC0 : ∫ t in (0 : ℝ)..T, C t = 0 := by linarith
  refine ⟨hA0, hB0, ?_⟩
  rw [show (fun t ↦ (⇑(m₁ t).weights - ⇑(m₂ t).weights) ⬝ᵥ (g₁ t (m₁ t) - g₁ t (m₂ t))) =
      fun t ↦ -C t by
    funext t
    simp [C, neg_sub],
    intervalIntegral.integral_neg, hC0, neg_zero]

/-- Specialization of `lasryLions_terms_integral_eq_zero` to the Lasry–Lions monotonicity
integral. -/
theorem integral_monotonePayoff_eq_zero {T : ℝ} {U : Type*} {d : ℕ}
    [MetricSpace U] [CompactSpace U] [MeasurableSpace U] [Nonempty U] [BorelSpace U]
    (G : FiniteStateMFG T U d) {hT : 0 < T}
    {m₀ mT : Convexity.StdSimplex ℝ (Fin d)}
    {g₀ : ℝ → U → Fin d → ℝ} {g₁ : ℝ → Convexity.StdSimplex ℝ (Fin d) → Fin d → ℝ}
    (hU1 : G.IsStateIndependentQ) (hU2 : G.IsSeparablePayoff g₀ g₁)
    (hmono : IsLasryLionsMonotone T g₁)
    {ν₁ ν₂ : YoungStrategy T hT U d}
    {m₁ m₂ : ℝ → Convexity.StdSimplex ℝ (Fin d)} {φ₁ φ₂ : ℝ → Fin d → ℝ}
    (hsol₁ : G.IsClassicalSolutionWith hT m₀ mT ν₁ m₁ φ₁)
    (hsol₂ : G.IsClassicalSolutionWith hT m₀ mT ν₂ m₂ φ₂) :
    ∫ t in (0 : ℝ)..T, (⇑(m₁ t).weights - ⇑(m₂ t).weights) ⬝ᵥ (g₁ t (m₁ t) - g₁ t (m₂ t)) = 0 :=
  (G.lasryLions_terms_integral_eq_zero hU1 hU2 hmono hsol₁ hsol₂).2.2

end FiniteStateMFG

end LasryLionsIdentity

/-! ### 3. Sound Uniqueness of Distribution Flow `m₁ = m₂` under `(U1) + (U2) + (U3)(i)` -/

section UniqueDistribution

namespace FiniteStateMFG

/-- **Sound Section 7 Partial Uniqueness Theorem (`(U1) + (U2) + (U3)(i)`):**
any two classical planning solutions share the same population distribution trajectory
`m₁ = m₂` on `[0, T]`. (Equality of value functions `φ₁ = φ₂` claimed in Proposition 7.1 does
not follow and is refuted separately.) -/
theorem eqOn_m_of_isStrictLasryLionsMonotone {T : ℝ} {U : Type*} {d : ℕ}
    [MetricSpace U] [CompactSpace U] [MeasurableSpace U] [Nonempty U] [BorelSpace U]
    (G : FiniteStateMFG T U d) {hT : 0 < T}
    {m₀ mT : Convexity.StdSimplex ℝ (Fin d)}
    {g₀ : ℝ → U → Fin d → ℝ} {g₁ : ℝ → Convexity.StdSimplex ℝ (Fin d) → Fin d → ℝ}
    (hU1 : G.IsStateIndependentQ) (hU2 : G.IsSeparablePayoff g₀ g₁)
    (hU3i : IsStrictLasryLionsMonotone T g₁)
    {ν₁ ν₂ : YoungStrategy T hT U d}
    {m₁ m₂ : ℝ → Convexity.StdSimplex ℝ (Fin d)} {φ₁ φ₂ : ℝ → Fin d → ℝ}
    (hsol₁ : G.IsClassicalSolutionWith hT m₀ mT ν₁ m₁ φ₁)
    (hsol₂ : G.IsClassicalSolutionWith hT m₀ mT ν₂ m₂ φ₂) :
    Set.EqOn m₁ m₂ (Set.Icc 0 T) := by
  let f : ℝ → ℝ := fun t ↦ (⇑(m₁ t).weights - ⇑(m₂ t).weights) ⬝ᵥ (g₁ t (m₂ t) - g₁ t (m₁ t))
  have hmono := hU3i.isLasryLionsMonotone
  have hf_cont : ContinuousOn f (Set.Icc 0 T) := continuousOn_g₁Diff G hU2 hsol₁ hsol₂
  have hf_int : IntervalIntegrable f volume 0 T := hf_cont.intervalIntegrable_of_Icc hT.le
  have hf_zero : ∫ t in (0 : ℝ)..T, f t = 0 := by
    have h0 := G.integral_monotonePayoff_eq_zero hU1 hU2 hmono hsol₁ hsol₂
    rw [show f = fun t ↦ -((⇑(m₁ t).weights - ⇑(m₂ t).weights) ⬝ᵥ (g₁ t (m₁ t) - g₁ t (m₂ t))) by
      funext t
      simp [f, neg_sub],
      intervalIntegral.integral_neg, h0, neg_zero]
  have hf_nn : 0 ≤ᵐ[volume.restrict (Set.Ioc 0 T)] f := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    dsimp only [Pi.zero_apply]
    have hm := (isLasryLionsMonotone_iff T g₁).mp hmono t (Set.Ioc_subset_Icc_self ht) (m₁ t) (m₂ t)
    rw [show f t = -((⇑(m₁ t).weights - ⇑(m₂ t).weights) ⬝ᵥ (g₁ t (m₁ t) - g₁ t (m₂ t))) by
      simp [f, neg_sub]]
    linarith
  have hae_ioc : f =ᵐ[volume.restrict (Set.Ioc 0 T)] 0 :=
    (intervalIntegral.integral_eq_zero_iff_of_le_of_nonneg_ae hT.le hf_nn hf_int).mp hf_zero
  rw [Measure.restrict_congr_set Ioc_ae_eq_Icc] at hae_ioc
  have heq_Icc := Measure.eqOn_Icc_of_ae_eq volume hT.ne hae_ioc hf_cont continuousOn_const
  rw [isStrictLasryLionsMonotone_iff] at hU3i
  intro t ht
  by_contra hne
  have hlt := hU3i t ht (m₁ t) (m₂ t) hne
  have hft : f t = 0 := heq_Icc ht
  rw [show f t = -((⇑(m₁ t).weights - ⇑(m₂ t).weights) ⬝ᵥ (g₁ t (m₁ t) - g₁ t (m₂ t))) by
    simp [f, neg_sub]] at hft
  linarith

end FiniteStateMFG

end UniqueDistribution

/-! ### 4. Impossibility of Condition `(U3)(ii)` (`hamiltonian0` Concavity/Convexity) -/

section U3iiImpossibility

/-- For any compact nonempty action space `U` and continuous `(Q₀ t, g₀ t)`, the reduced
Hamiltonian `φ ↦ hamiltonian0 Q₀ g₀ t i φ` is convex on `ℝ^d` (as a supremum of affine
functions). -/
theorem convexOn_hamiltonian0 {U : Type*} {d : ℕ}
    [TopologicalSpace U] [CompactSpace U] [Nonempty U]
    (Q₀ : ℝ → U → Matrix (Fin d) (Fin d) ℝ) (g₀ : ℝ → U → Fin d → ℝ) (t : ℝ) (i : Fin d)
    (hQ : Continuous (fun u : U ↦ Q₀ t u)) (hg : Continuous (fun u : U ↦ g₀ t u)) :
    ConvexOn ℝ Set.univ (hamiltonian0 Q₀ g₀ t i) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  let f : (Fin d → ℝ) → U → ℝ := fun φ u ↦ (∑ j : Fin d, Q₀ t u i j * φ j) + g₀ t u i
  have hf_cont (φ : Fin d → ℝ) : Continuous (f φ) := by
    have hQ_entry (j : Fin d) : Continuous (fun u : U ↦ Q₀ t u i j) := hQ.matrix_elem i j
    have hg_entry : Continuous (fun u : U ↦ g₀ t u i) := (continuous_apply i).comp hg
    dsimp only [f]
    fun_prop
  have hbdd (φ : Fin d → ℝ) : BddAbove (Set.range (f φ)) := (isCompact_range (hf_cont φ)).bddAbove
  have hne : (Set.range (f (a • x + b • y))).Nonempty :=
    ⟨f (a • x + b • y) (Classical.arbitrary U), Classical.arbitrary U, rfl⟩
  rw [hamiltonian0_def]
  refine csSup_le hne ?_
  rintro _ ⟨u, rfl⟩
  have haff : f (a • x + b • y) u = a * f x u + b * f y u := by
    dsimp only [f]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    calc (∑ j : Fin d, Q₀ t u i j * (a * x j + b * y j)) + g₀ t u i
        = (∑ j : Fin d, (a * (Q₀ t u i j * x j) + b * (Q₀ t u i j * y j))) +
            (a + b) * g₀ t u i := by
          rw [hab, one_mul]
          congr 1
          refine Finset.sum_congr rfl fun j _ ↦ by ring
      _ = a * ((∑ j : Fin d, Q₀ t u i j * x j) + g₀ t u i) +
            b * ((∑ j : Fin d, Q₀ t u i j * y j) + g₀ t u i) := by
          rw [Finset.sum_add_distrib, mul_add, mul_add, Finset.mul_sum, Finset.mul_sum]
          ring
  have hx_le : f x u ≤ hamiltonian0 Q₀ g₀ t i x :=
    hamiltonian0_def Q₀ g₀ t i x ▸ le_ciSup (hbdd x) u
  have hy_le : f y u ≤ hamiltonian0 Q₀ g₀ t i y :=
    hamiltonian0_def Q₀ g₀ t i y ▸ le_ciSup (hbdd y) u
  change f (a • x + b • y) u ≤ a • hamiltonian0 Q₀ g₀ t i x + b • hamiltonian0 Q₀ g₀ t i y
  rw [haff, smul_eq_mul, smul_eq_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left hx_le ha) (mul_le_mul_of_nonneg_left hy_le hb)

/-- Since `hamiltonian0 Q₀ g₀ t i` is convex on `ℝ^d` and `d ≥ 1`, it can never be strictly
concave on `ℝ^d`. -/
theorem not_strictConcaveOn_hamiltonian0 {U : Type*} {d : ℕ}
    [TopologicalSpace U] [CompactSpace U] [Nonempty U] [NeZero d]
    (Q₀ : ℝ → U → Matrix (Fin d) (Fin d) ℝ) (g₀ : ℝ → U → Fin d → ℝ) (t : ℝ) (i : Fin d)
    (hQ : Continuous (fun u : U ↦ Q₀ t u)) (hg : Continuous (fun u : U ↦ g₀ t u)) :
    ¬ StrictConcaveOn ℝ Set.univ (hamiltonian0 Q₀ g₀ t i) := by
  intro hsc
  have hconv := convexOn_hamiltonian0 Q₀ g₀ t i hQ hg
  let x : Fin d → ℝ := 0
  let y : Fin d → ℝ := fun _ ↦ 1
  have hxy : x ≠ y := fun h ↦ by simpa [x, y] using congr_fun h 0
  have h1 := hconv.2 (Set.mem_univ x) (Set.mem_univ y) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have h2 := hsc.2 (Set.mem_univ x) (Set.mem_univ y) hxy (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at h1 h2
  linarith

/-- If every `Q₀ t u` is row-Kolmogorov, shifting `φ` by a constant vector leaves
`hamiltonian0 Q₀ g₀ t i` invariant. -/
theorem hamiltonian0_add_const_of_kolmogorov {U : Type*} {d : ℕ}
    (Q₀ : ℝ → U → Matrix (Fin d) (Fin d) ℝ) (g₀ : ℝ → U → Fin d → ℝ)
    (t : ℝ) (i : Fin d) (hQ_kolm : ∀ u : U, (Q₀ t u)ᵀ.IsKolmogorov)
    (φ : Fin d → ℝ) (c : ℝ) :
    hamiltonian0 Q₀ g₀ t i (φ + fun _ ↦ c) = hamiltonian0 Q₀ g₀ t i φ := by
  simp only [hamiltonian0_def, Pi.add_apply]
  refine congr_arg sSup (congr_arg Set.range (funext fun u ↦ ?_))
  congr 1
  calc ∑ j : Fin d, Q₀ t u i j * (φ j + c)
      = (∑ j : Fin d, Q₀ t u i j * φ j) + (∑ j : Fin d, Q₀ t u i j) * c := by
        simp [mul_add, Finset.sum_add_distrib, Finset.sum_mul]
    _ = ∑ j : Fin d, Q₀ t u i j * φ j := by
        have hrow : ∑ j : Fin d, Q₀ t u i j = 0 := by simpa using (hQ_kolm u).colSum_eq_zero i
        rw [hrow, zero_mul, add_zero]

/-- If every `Q₀ t u` is row-Kolmogorov and `d ≥ 1`, then `hamiltonian0 Q₀ g₀ t i` is constant
along `fun _ ↦ c`, so it cannot even be strictly convex on `ℝ^d`. -/
theorem not_strictConvexOn_hamiltonian0_of_kolmogorov {U : Type*} {d : ℕ} [NeZero d]
    (Q₀ : ℝ → U → Matrix (Fin d) (Fin d) ℝ) (g₀ : ℝ → U → Fin d → ℝ)
    (t : ℝ) (i : Fin d) (hQ_kolm : ∀ u : U, (Q₀ t u)ᵀ.IsKolmogorov) :
    ¬ StrictConvexOn ℝ Set.univ (hamiltonian0 Q₀ g₀ t i) := by
  intro hsc
  let x : Fin d → ℝ := 0
  let y : Fin d → ℝ := fun _ ↦ 1
  have hxy : x ≠ y := fun h ↦ by simpa [x, y] using congr_fun h 0
  have hy_val : hamiltonian0 Q₀ g₀ t i y = hamiltonian0 Q₀ g₀ t i x := by
    simpa [x, y] using hamiltonian0_add_const_of_kolmogorov Q₀ g₀ t i hQ_kolm 0 1
  have hmid_eq : ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y) = 0 + fun _ ↦ (1 / 2 : ℝ) := by
    ext j
    simp [x, y]
  have hmid_val :
      hamiltonian0 Q₀ g₀ t i ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y) = hamiltonian0 Q₀ g₀ t i x := by
    rw [hmid_eq]
    exact hamiltonian0_add_const_of_kolmogorov Q₀ g₀ t i hQ_kolm 0 (1 / 2)
  have hlt := hsc.2 (Set.mem_univ x) (Set.mem_univ y) hxy (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hlt
  rw [hmid_val, hy_val] at hlt
  linarith

namespace FiniteStateMFG

/-- For any `FiniteStateMFG` satisfying `(U2)` whose transition rates `Q(t, m, u) = Q₀(t, u)`
are state-independent at `t ∈ [0, T]`, condition `(U3)(ii)` (strict concavity of
`hamiltonian0 Q₀ g₀ t i`) is impossible. -/
theorem not_U3ii_strictConcaveOn {T : ℝ} {U : Type*} {d : ℕ}
    [MetricSpace U] [CompactSpace U] [MeasurableSpace U] [Nonempty U] [NeZero d]
    (G : FiniteStateMFG T U d) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T)
    {Q₀ : ℝ → U → Matrix (Fin d) (Fin d) ℝ}
    (hQ₀ : ∀ m : Convexity.StdSimplex ℝ (Fin d), ∀ u : U, G.Q t m u = Q₀ t u)
    {g₀ : ℝ → U → Fin d → ℝ} {g₁ : ℝ → Convexity.StdSimplex ℝ (Fin d) → Fin d → ℝ}
    (hU2 : G.IsSeparablePayoff g₀ g₁) (i : Fin d) :
    ¬ StrictConcaveOn ℝ Set.univ (hamiltonian0 Q₀ g₀ t i) := by
  let m₀ : Convexity.StdSimplex ℝ (Fin d) := Convexity.StdSimplex.single 0
  have hQ_cont : Continuous (fun u : U ↦ Q₀ t u) := by
    have hcont : Continuous (fun u : U ↦ G.Q t m₀ u) :=
      G.continuous_Q.comp
        ((continuous_const (y := (⟨t, ht⟩ : Set.Icc (0 : ℝ) T))).prodMk
          (continuous_const.prodMk continuous_id))
    simpa [hQ₀ m₀] using hcont
  have hg_cont : Continuous (fun u : U ↦ g₀ t u) := by
    have hcont : Continuous (fun u : U ↦ G.g t m₀ u - g₁ t m₀) :=
      (G.continuous_g.comp
        ((continuous_const (y := (⟨t, ht⟩ : Set.Icc (0 : ℝ) T))).prodMk
          (continuous_const.prodMk continuous_id))).sub continuous_const
    have heq : (fun u : U ↦ g₀ t u) = fun u : U ↦ G.g t m₀ u - g₁ t m₀ := by
      rw [isSeparablePayoff_iff] at hU2
      funext u
      rw [hU2 t ht m₀ u]
      abel
    rw [heq]
    exact hcont
  exact not_strictConcaveOn_hamiltonian0 Q₀ g₀ t i hQ_cont hg_cont

/-- Packaged version of `not_U3ii_strictConcaveOn` using `G.IsStateIndependentQ` directly with
a reference distribution `m₀`. -/
theorem not_U3ii_strictConcaveOn_of_stateIndependent {T : ℝ} {U : Type*} {d : ℕ}
    [MetricSpace U] [CompactSpace U] [MeasurableSpace U] [Nonempty U] [NeZero d]
    (G : FiniteStateMFG T U d) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T)
    (hU1 : G.IsStateIndependentQ)
    {g₀ : ℝ → U → Fin d → ℝ} {g₁ : ℝ → Convexity.StdSimplex ℝ (Fin d) → Fin d → ℝ}
    (hU2 : G.IsSeparablePayoff g₀ g₁) (m₀ : Convexity.StdSimplex ℝ (Fin d)) (i : Fin d) :
    ¬ StrictConcaveOn ℝ Set.univ (hamiltonian0 (fun s u ↦ G.Q s m₀ u) g₀ t i) := by
  rw [isStateIndependentQ_iff] at hU1
  exact G.not_U3ii_strictConcaveOn ht (fun m u ↦ hU1 t ht m m₀ u) hU2 i

/-- For any `FiniteStateMFG` whose transition rates `Q(t, m, u) = Q₀(t, u)` are
state-independent at `t ∈ [0, T]`, `hamiltonian0 Q₀ g₀ t i` is never strictly convex either. -/
theorem not_U3ii_strictConvexOn {T : ℝ} {U : Type*} {d : ℕ}
    [MetricSpace U] [CompactSpace U] [MeasurableSpace U] [NeZero d]
    (G : FiniteStateMFG T U d) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T)
    {Q₀ : ℝ → U → Matrix (Fin d) (Fin d) ℝ}
    (hQ₀ : ∀ m : Convexity.StdSimplex ℝ (Fin d), ∀ u : U, G.Q t m u = Q₀ t u)
    (g₀ : ℝ → U → Fin d → ℝ) (i : Fin d) :
    ¬ StrictConvexOn ℝ Set.univ (hamiltonian0 Q₀ g₀ t i) := by
  let m₀ : Convexity.StdSimplex ℝ (Fin d) := Convexity.StdSimplex.single 0
  refine not_strictConvexOn_hamiltonian0_of_kolmogorov Q₀ g₀ t i fun u ↦ ?_
  rw [← hQ₀ m₀ u]
  exact G.isKolmogorov_Q ht m₀ u

/-- Packaged version of `not_U3ii_strictConvexOn` using `G.IsStateIndependentQ` directly with
a reference distribution `m₀`. -/
theorem not_U3ii_strictConvexOn_of_stateIndependent {T : ℝ} {U : Type*} {d : ℕ}
    [MetricSpace U] [CompactSpace U] [MeasurableSpace U] [NeZero d]
    (G : FiniteStateMFG T U d) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T)
    (hU1 : G.IsStateIndependentQ) (m₀ : Convexity.StdSimplex ℝ (Fin d))
    (g₀ : ℝ → U → Fin d → ℝ) (i : Fin d) :
    ¬ StrictConvexOn ℝ Set.univ (hamiltonian0 (fun s u ↦ G.Q s m₀ u) g₀ t i) := by
  rw [isStateIndependentQ_iff] at hU1
  exact G.not_U3ii_strictConvexOn ht (fun m u ↦ hU1 t ht m m₀ u) g₀ i

end FiniteStateMFG

end U3iiImpossibility

end

end Papers.arxiv_2204_08736
