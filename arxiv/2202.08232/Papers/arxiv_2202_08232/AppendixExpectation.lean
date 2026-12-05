module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erfan Abedi, Salman Beigi, Leila Taghavi,
   "Quantum Lazy Training", arXiv:2202.08232, https://arxiv.org/abs/2202.08232, DOI:
   https://doi.org/10.22331/q-2023-04-27-989. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2202_08232.AppendixLocalModel
public import Papers.arxiv_2202_08232.Concentration
public import Papers.arxiv_2202_08232.LazyTraining
public import TauCeti.Probability.Distributions.Uniform.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Appendix A: Exact Tangent Kernel Expectation and Non-Vacuity Witnesses

This module completes Appendix A (`app:AnalaticalComputation`) and Section 5 (`sec:simulations`) of
Abedi, Beigi, and Taghavi, *Quantum Lazy Training* (`arXiv:2202.08232`), and establishes
unconditional non-degenerate joint-hypothesis witnesses for Theorems 1 and 2:

* Exact partial derivatives of `f_k(Θ, x)` for the `L = 2` cycle PQC (`m ≥ 3`).
* `lemma_fk_partial_expect_neighbors` and `lemma_fk_partial_expect_center` (Lemma 4, `lem:fkfk'`):
  exact pairwise expectations under i.i.d. uniform parameters in `[-2π, 2π]`.
* `expect_partial_fk_mul_partial_fk'_eq_zero` (`main.tex` L853): exact vanishing of all cross-terms
  `k ≠ k'` for every `m ≥ 3`.
* `expect_twoLayerCycle_tangentKernel` (`main.tex` L658–661, L859–862): exact analytical closed
  form for `E[K_Θ(x, x')]`.
* `nonvacuity_theorem_concentration` and `nonvacuity_theorem_lazy`: unconditional non-degenerate
  witnesses (`m = 3, p = 6`, `E[K] = 3/4 > 0`, `L(Θ₀) > 0`, `∇L(Θ₀) ≠ 0`, `K(Θ₀) > 0`) verifying
  joint satisfiability of Theorems 1 and 2.
-/

public section

namespace Papers.arxiv_2202_08232

open MeasureTheory ProbabilityTheory Finset
open scoped Real

/-! ### Trigonometric expectations under `Uniform[-2π, 2π]` -/

section UniformTrigIntegrals

/-- The uniform probability distribution on `(-2π, 2π]` used in Section 5 and Appendix A. -/
noncomputable def uniformTwoPi : Measure ℝ :=
  TauCeti.Probability.uniformMeasure (-2 * Real.pi) (2 * Real.pi)

instance instIsProbabilityMeasureUniformTwoPi : IsProbabilityMeasure uniformTwoPi :=
  TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by linarith [Real.pi_pos])

private theorem integral_uniformTwoPi_eq (g : ℝ → ℝ) :
    ∫ θ, g θ ∂uniformTwoPi = (4 * Real.pi)⁻¹ * ∫ θ in (-2 * Real.pi)..(2 * Real.pi), g θ := by
  unfold uniformTwoPi
  rw [TauCeti.Probability.integral_uniformMeasure (by linarith [Real.pi_pos]), smul_eq_mul]
  congr 1
  ring

theorem integral_cos_uniformTwoPi : ∫ θ, Real.cos θ ∂uniformTwoPi = 0 := by
  rw [integral_uniformTwoPi_eq, integral_cos, neg_mul, Real.sin_neg, Real.sin_two_pi]
  ring

theorem integral_sin_uniformTwoPi : ∫ θ, Real.sin θ ∂uniformTwoPi = 0 := by
  rw [integral_uniformTwoPi_eq, integral_sin, neg_mul, Real.cos_neg]
  ring

theorem integral_cos_sq_uniformTwoPi : ∫ θ, Real.cos θ ^ 2 ∂uniformTwoPi = 1 / 2 := by
  rw [integral_uniformTwoPi_eq, integral_cos_sq, neg_mul, Real.sin_neg, Real.sin_two_pi]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp
  ring

theorem integral_sin_sq_uniformTwoPi : ∫ θ, Real.sin θ ^ 2 ∂uniformTwoPi = 1 / 2 := by
  have heq : (fun θ => Real.sin θ ^ 2) = fun θ => 1 - Real.cos θ ^ 2 :=
    funext fun θ => Real.sin_sq θ
  rw [heq, integral_sub (integrable_const 1)]
  · rw [integral_const, probReal_univ, one_smul, integral_cos_sq_uniformTwoPi]
    norm_num
  · exact TauCeti.Probability.integrable_uniformMeasure
      ((Real.continuous_cos.pow 2).continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)

theorem integral_sin_mul_cos_uniformTwoPi :
    ∫ θ, Real.sin θ * Real.cos θ ∂uniformTwoPi = 0 := by
  rw [integral_uniformTwoPi_eq]
  have hderiv : ∀ x ∈ Set.uIcc (-2 * Real.pi) (2 * Real.pi),
      HasDerivAt (fun θ => -(1 / 2 : ℝ) * Real.cos θ ^ 2) (Real.sin x * Real.cos x) x := by
    intro x _
    have h1 := ((Real.hasDerivAt_cos x).pow 2).const_mul (-(1 / 2 : ℝ))
    convert h1 using 1
    ring
  have hint : IntervalIntegrable (fun θ => Real.sin θ * Real.cos θ) volume
      (-2 * Real.pi) (2 * Real.pi) :=
    (Real.continuous_sin.mul Real.continuous_cos).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint,
    show (-2 * Real.pi : ℝ) = -(2 * Real.pi) by ring, Real.cos_neg]
  ring

end UniformTrigIntegrals

/-! ### Independence factorization helpers -/

section IndepHelpers

/-- Expectation of a finite product of continuous coordinate functions under i.i.d. law `μ`. -/
private theorem integral_finset_prod_comp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {p : ℕ} {Θ : Fin p → Ω → ℝ} {μ : Measure ℝ}
    (hindep : iIndepFun Θ P) (hlaw : ∀ j, HasLaw (Θ j) μ P)
    (s : Finset (Fin p)) (g : Fin p → ℝ → ℝ) (hg : ∀ j ∈ s, Continuous (g j)) :
    ∫ ω, (∏ j ∈ s, g j (Θ j ω)) ∂P = ∏ j ∈ s, ∫ x, g j x ∂μ := by
  let G : Fin p → ℝ → ℝ := fun j x => if j ∈ s then g j x else 1
  have hG_cont (j : Fin p) : Continuous (G j) := by
    by_cases hj : j ∈ s
    · simpa only [G, hj, ↓reduceIte] using hg j hj
    · simpa only [G, hj, ↓reduceIte] using continuous_const
  have hprod_eq (ω : Ω) : (∏ j ∈ s, g j (Θ j ω)) = (∏ j : Fin p, fun ω' => G j (Θ j ω')) ω := by
    rw [Finset.prod_apply]
    calc
      ∏ j ∈ s, g j (Θ j ω) = ∏ j ∈ s, G j (Θ j ω) :=
        Finset.prod_congr rfl fun j hj => by simp [G, hj]
      _ = ∏ j : Fin p, G j (Θ j ω) :=
        Finset.prod_subset (Finset.subset_univ s) fun j _ hj => by simp [G, hj]
  simp_rw [hprod_eq]
  have hindepG : iIndepFun (fun j ω => G j (Θ j ω)) P :=
    hindep.comp G fun j => (hG_cont j).measurable
  have hmeasG (j : Fin p) : AEStronglyMeasurable (fun ω => G j (Θ j ω)) P :=
    ((hG_cont j).measurable.comp_aemeasurable (hlaw j).aemeasurable).aestronglyMeasurable
  rw [hindepG.integral_prod_eq_prod_integral hmeasG]
  symm
  calc
    ∏ j ∈ s, ∫ x, g j x ∂μ = ∏ j ∈ s, ∫ ω, G j (Θ j ω) ∂P := by
      refine Finset.prod_congr rfl fun j hj => ?_
      simp only [G, hj, ↓reduceIte]
      exact ((hlaw j).integral_comp (hg j hj).aestronglyMeasurable).symm
    _ = ∏ j : Fin p, ∫ ω, G j (Θ j ω) ∂P :=
      Finset.prod_subset (Finset.subset_univ s) fun j _ hj => by
        simp [G, hj]

/-- Expectation of `h(Θ j₀) * F(Θ)` vanishes whenever `E[h(Θ j₀)] = 0` and `F` does not depend on
coordinate `j₀`. -/
private theorem integral_mul_eq_zero_of_indep_coord {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {p : ℕ} {Θ : Fin p → Ω → ℝ} {μ : Measure ℝ}
    (hindep : iIndepFun Θ P) (hlaw : ∀ j, HasLaw (Θ j) μ P) (j₀ : Fin p)
    (h : ℝ → ℝ) (hh : Continuous h) (hzero : ∫ x, h x ∂μ = 0)
    (F : (Fin p → ℝ) → ℝ) (hF : Continuous F)
    (hindep_F : ∀ v : Fin p → ℝ, F (Function.update v j₀ 0) = F v) :
    ∫ ω, h (Θ j₀ ω) * F (fun l => Θ l ω) ∂P = 0 := by
  let S : Finset (Fin p) := {j₀}
  let T : Finset (Fin p) := Finset.univ.erase j₀
  have hST : Disjoint S T := Finset.disjoint_singleton_left.mpr (Finset.notMem_erase j₀ _)
  have hindepST := hindep.indepFun_finset₀ S T hST fun l => (hlaw l).aemeasurable
  let φ : (S → ℝ) → ℝ := fun v => h (v ⟨j₀, Finset.mem_singleton_self j₀⟩)
  let ψ : (T → ℝ) → ℝ := fun w =>
    F fun l => if hl : l = j₀ then 0 else w ⟨l, Finset.mem_erase.mpr ⟨hl, Finset.mem_univ l⟩⟩
  have hφ_cont : Continuous φ :=
    hh.comp (continuous_apply (⟨j₀, Finset.mem_singleton_self j₀⟩ : S))
  have hψ_cont : Continuous ψ := by
    refine hF.comp (continuous_pi fun l => ?_)
    by_cases hl : l = j₀
    · simp only [hl, ↓reduceDIte]
      exact continuous_const
    · simp only [hl, ↓reduceDIte]
      exact continuous_apply (⟨l, Finset.mem_erase.mpr ⟨hl, Finset.mem_univ l⟩⟩ : T)
  have hindep_comp : IndepFun (fun ω => h (Θ j₀ ω))
      (fun ω => F (Function.update (fun l => Θ l ω) j₀ 0)) P := by
    have h1 := hindepST.comp hφ_cont.measurable hψ_cont.measurable
    have heq1 : (φ ∘ fun ω (i : S) => Θ i.1 ω) = fun ω => h (Θ j₀ ω) := rfl
    have heq2 : (ψ ∘ fun ω (i : T) => Θ i.1 ω) =
        fun ω => F (Function.update (fun l => Θ l ω) j₀ 0) := by
      ext ω
      simp only [Function.comp_apply, ψ]
      congr 1
      funext l
      by_cases hl : l = j₀
      · subst hl; simp
      · simp [hl]
    rwa [heq1, heq2] at h1
  have hFeq (ω : Ω) : F (fun l => Θ l ω) = F (Function.update (fun l => Θ l ω) j₀ 0) :=
    (hindep_F (fun l => Θ l ω)).symm
  simp_rw [hFeq]
  have hm1 : AEStronglyMeasurable (fun ω => h (Θ j₀ ω)) P :=
    (hh.measurable.comp_aemeasurable (hlaw j₀).aemeasurable).aestronglyMeasurable
  have hm2 : AEStronglyMeasurable (fun ω => F (Function.update (fun l => Θ l ω) j₀ 0)) P := by
    have hcont_upd : Continuous (fun v : Fin p → ℝ => F (Function.update v j₀ 0)) := by
      refine hF.comp (continuous_pi fun l => ?_)
      by_cases hl : l = j₀
      · subst hl; simp only [Function.update_self]; exact continuous_const
      · simp only [Function.update_of_ne hl]; exact continuous_apply l
    exact (hcont_upd.measurable.comp_aemeasurable
      (AEMeasurable.of_eval fun l => (hlaw l).aemeasurable)).aestronglyMeasurable
  have h0 : ∫ ω, h (Θ j₀ ω) ∂P = 0 := by
    change ∫ ω, (h ∘ Θ j₀) ω ∂P = 0
    rw [(hlaw j₀).integral_comp hh.aestronglyMeasurable, hzero]
  rw [hindep_comp.integral_fun_mul_eq_mul_integral hm1 hm2, h0, zero_mul]

/-- Bounded continuous functions of coordinate random variables are integrable on a probability
space. -/
private theorem integrable_of_bounded_cont {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {p : ℕ} {Θ : Fin p → Ω → ℝ} {μ : Measure ℝ}
    (hlaw : ∀ j, HasLaw (Θ j) μ P) {F : (Fin p → ℝ) → ℝ} (hF : Continuous F)
    {B : ℝ} (hB : ∀ v, |F v| ≤ B) :
    Integrable (fun ω => F (fun j => Θ j ω)) P := by
  have hm : AEStronglyMeasurable (fun ω => F (fun j => Θ j ω)) P :=
    (hF.measurable.comp_aemeasurable
      (AEMeasurable.of_eval fun j => (hlaw j).aemeasurable)).aestronglyMeasurable
  refine Integrable.of_bound hm B (Filter.Eventually.of_forall fun ω => ?_)
  rw [Real.norm_eq_abs]
  exact hB _

end IndepHelpers

/-! ### Exact partial derivatives of `f_k(Θ, x)` for the `L = 2` cycle PQC -/

section CyclePartials

variable {m : ℕ} (hm : 3 ≤ m) {X : Type*} (enc : X → Fin m → ℝ)

/-- Exact partial derivative `∂_{θ_{k-1}} f_k(Θ, x)`. -/
theorem partialDeriv_twoLayerCycle_param1_prev (k : Fin m)
    (Θ : EuclideanSpace ℝ (Fin (2 * m))) (x : X) :
    partialDeriv (param1 m (cycPrev hm k))
      (fun θ => (twoLayerCyclePQC m hm enc).localModelFn k θ x) Θ =
      Real.cos (enc x (cycPrev hm k)) * Real.cos (enc x k) * Real.cos (enc x (cycNext hm k)) *
        Real.sin (Θ.ofLp (param1 m (cycPrev hm k))) *
        Real.cos (Θ.ofLp (param1 m (cycNext hm k))) *
        Real.sin (Θ.ofLp (param1 m k)) * Real.sin (Θ.ofLp (param2 m k)) := by
  let kp := cycPrev hm k
  let kn := cycNext hm k
  have h1 : param1 m k ≠ param1 m kp := fun h => cycPrev_ne_self hm k (param1_injective m h).symm
  have h2 : param1 m kn ≠ param1 m kp :=
    fun h => cycPrev_ne_cycNext hm k (param1_injective m h).symm
  have h3 : param2 m k ≠ param1 m kp := (param1_ne_param2 m kp k).symm
  have hfun : (fun s => (twoLayerCyclePQC m hm enc).localModelFn k
      (updateCoord Θ (param1 m kp) s) x) = fun s =>
      Real.cos (enc x k) * Real.cos (Θ.ofLp (param2 m k)) * Real.cos (Θ.ofLp (param1 m k)) -
        Real.cos (enc x kp) * Real.cos (enc x k) * Real.cos (enc x kn) * Real.cos s *
          Real.cos (Θ.ofLp (param1 m kn)) *
          Real.sin (Θ.ofLp (param1 m k)) * Real.sin (Θ.ofLp (param2 m k)) := by
    ext s
    rw [lemma_compute_fk]
    simp only [kp, kn, updateCoord_ofLp_same, updateCoord_ofLp_ne _ h1, updateCoord_ofLp_ne _ h2,
      updateCoord_ofLp_ne _ h3]
  apply partialDeriv_eq_of_hasDerivAt
  rw [hfun]
  have hd := (((((hasDerivAt_const (Θ.ofLp (param1 m kp))
      (Real.cos (enc x kp) * Real.cos (enc x k) * Real.cos (enc x kn))).fun_mul
      (Real.hasDerivAt_cos (Θ.ofLp (param1 m kp)))).mul_const
        (Real.cos (Θ.ofLp (param1 m kn)))).mul_const
      (Real.sin (Θ.ofLp (param1 m k)))).mul_const
    (Real.sin (Θ.ofLp (param2 m k))))
  have hsub := (hasDerivAt_const (Θ.ofLp (param1 m kp))
    (Real.cos (enc x k) * Real.cos (Θ.ofLp (param2 m k)) * Real.cos (Θ.ofLp (param1 m k)))).sub hd
  convert hsub using 1
  ring

/-- Exact partial derivative `∂_{θ_{k+1}} f_k(Θ, x)`. -/
theorem partialDeriv_twoLayerCycle_param1_next (k : Fin m)
    (Θ : EuclideanSpace ℝ (Fin (2 * m))) (x : X) :
    partialDeriv (param1 m (cycNext hm k))
      (fun θ => (twoLayerCyclePQC m hm enc).localModelFn k θ x) Θ =
      Real.cos (enc x (cycPrev hm k)) * Real.cos (enc x k) * Real.cos (enc x (cycNext hm k)) *
        Real.cos (Θ.ofLp (param1 m (cycPrev hm k))) *
        Real.sin (Θ.ofLp (param1 m (cycNext hm k))) *
        Real.sin (Θ.ofLp (param1 m k)) * Real.sin (Θ.ofLp (param2 m k)) := by
  let kp := cycPrev hm k
  let kn := cycNext hm k
  have h1 : param1 m k ≠ param1 m kn := fun h => cycNext_ne_self hm k (param1_injective m h).symm
  have h2 : param1 m kp ≠ param1 m kn := fun h => cycPrev_ne_cycNext hm k (param1_injective m h)
  have h3 : param2 m k ≠ param1 m kn := (param1_ne_param2 m kn k).symm
  have hfun : (fun s => (twoLayerCyclePQC m hm enc).localModelFn k
      (updateCoord Θ (param1 m kn) s) x) = fun s =>
      Real.cos (enc x k) * Real.cos (Θ.ofLp (param2 m k)) * Real.cos (Θ.ofLp (param1 m k)) -
        Real.cos (enc x kp) * Real.cos (enc x k) * Real.cos (enc x kn) *
          Real.cos (Θ.ofLp (param1 m kp)) * Real.cos s *
          Real.sin (Θ.ofLp (param1 m k)) * Real.sin (Θ.ofLp (param2 m k)) := by
    ext s
    rw [lemma_compute_fk]
    simp only [kp, kn, updateCoord_ofLp_same, updateCoord_ofLp_ne _ h1, updateCoord_ofLp_ne _ h2,
      updateCoord_ofLp_ne _ h3]
  apply partialDeriv_eq_of_hasDerivAt
  rw [hfun]
  have hd := ((((hasDerivAt_const (Θ.ofLp (param1 m kn))
      (Real.cos (enc x kp) * Real.cos (enc x k) * Real.cos (enc x kn) *
        Real.cos (Θ.ofLp (param1 m kp)))).fun_mul
      (Real.hasDerivAt_cos (Θ.ofLp (param1 m kn)))).mul_const
        (Real.sin (Θ.ofLp (param1 m k)))).mul_const
      (Real.sin (Θ.ofLp (param2 m k))))
  have hsub := (hasDerivAt_const (Θ.ofLp (param1 m kn))
    (Real.cos (enc x k) * Real.cos (Θ.ofLp (param2 m k)) * Real.cos (Θ.ofLp (param1 m k)))).sub hd
  convert hsub using 1
  ring

/-- Exact partial derivative `∂_{θ_k} f_k(Θ, x)`. -/
theorem partialDeriv_twoLayerCycle_param1_self (k : Fin m)
    (Θ : EuclideanSpace ℝ (Fin (2 * m))) (x : X) :
    partialDeriv (param1 m k)
      (fun θ => (twoLayerCyclePQC m hm enc).localModelFn k θ x) Θ =
      -(Real.cos (enc x k) * Real.cos (Θ.ofLp (param2 m k)) * Real.sin (Θ.ofLp (param1 m k))) -
        Real.cos (enc x (cycPrev hm k)) * Real.cos (enc x k) * Real.cos (enc x (cycNext hm k)) *
          Real.cos (Θ.ofLp (param1 m (cycPrev hm k))) *
          Real.cos (Θ.ofLp (param1 m (cycNext hm k))) *
          Real.cos (Θ.ofLp (param1 m k)) * Real.sin (Θ.ofLp (param2 m k)) := by
  let kp := cycPrev hm k
  let kn := cycNext hm k
  have h1 : param1 m kp ≠ param1 m k := fun h => cycPrev_ne_self hm k (param1_injective m h)
  have h2 : param1 m kn ≠ param1 m k := fun h => cycNext_ne_self hm k (param1_injective m h)
  have h3 : param2 m k ≠ param1 m k := (param1_ne_param2 m k k).symm
  have hfun : (fun s => (twoLayerCyclePQC m hm enc).localModelFn k
      (updateCoord Θ (param1 m k) s) x) = fun s =>
      Real.cos (enc x k) * Real.cos (Θ.ofLp (param2 m k)) * Real.cos s -
        Real.cos (enc x kp) * Real.cos (enc x k) * Real.cos (enc x kn) *
          Real.cos (Θ.ofLp (param1 m kp)) * Real.cos (Θ.ofLp (param1 m kn)) *
          Real.sin s * Real.sin (Θ.ofLp (param2 m k)) := by
    ext s
    rw [lemma_compute_fk]
    simp only [kp, kn, updateCoord_ofLp_same, updateCoord_ofLp_ne _ h1, updateCoord_ofLp_ne _ h2,
      updateCoord_ofLp_ne _ h3]
  apply partialDeriv_eq_of_hasDerivAt
  rw [hfun]
  have hd1 := (hasDerivAt_const (Θ.ofLp (param1 m k))
    (Real.cos (enc x k) * Real.cos (Θ.ofLp (param2 m k)))).fun_mul
    (Real.hasDerivAt_cos (Θ.ofLp (param1 m k)))
  have hd2 := ((hasDerivAt_const (Θ.ofLp (param1 m k))
    (Real.cos (enc x kp) * Real.cos (enc x k) * Real.cos (enc x kn) *
      Real.cos (Θ.ofLp (param1 m kp)) * Real.cos (Θ.ofLp (param1 m kn)))).fun_mul
    (Real.hasDerivAt_sin (Θ.ofLp (param1 m k)))).mul_const (Real.sin (Θ.ofLp (param2 m k)))
  convert hd1.sub hd2 using 1
  ring

/-- Exact partial derivative `∂_{θ_{m+k}} f_k(Θ, x)`. -/
theorem partialDeriv_twoLayerCycle_param2_self (k : Fin m)
    (Θ : EuclideanSpace ℝ (Fin (2 * m))) (x : X) :
    partialDeriv (param2 m k)
      (fun θ => (twoLayerCyclePQC m hm enc).localModelFn k θ x) Θ =
      -(Real.cos (enc x k) * Real.sin (Θ.ofLp (param2 m k)) * Real.cos (Θ.ofLp (param1 m k))) -
        Real.cos (enc x (cycPrev hm k)) * Real.cos (enc x k) * Real.cos (enc x (cycNext hm k)) *
          Real.cos (Θ.ofLp (param1 m (cycPrev hm k))) *
          Real.cos (Θ.ofLp (param1 m (cycNext hm k))) *
          Real.sin (Θ.ofLp (param1 m k)) * Real.cos (Θ.ofLp (param2 m k)) := by
  let kp := cycPrev hm k
  let kn := cycNext hm k
  have h1 : param1 m kp ≠ param2 m k := param1_ne_param2 m kp k
  have h2 : param1 m k ≠ param2 m k := param1_ne_param2 m k k
  have h3 : param1 m kn ≠ param2 m k := param1_ne_param2 m kn k
  have hfun : (fun s => (twoLayerCyclePQC m hm enc).localModelFn k
      (updateCoord Θ (param2 m k) s) x) = fun s =>
      Real.cos (enc x k) * Real.cos s * Real.cos (Θ.ofLp (param1 m k)) -
        Real.cos (enc x kp) * Real.cos (enc x k) * Real.cos (enc x kn) *
          Real.cos (Θ.ofLp (param1 m kp)) * Real.cos (Θ.ofLp (param1 m kn)) *
          Real.sin (Θ.ofLp (param1 m k)) * Real.sin s := by
    ext s
    rw [lemma_compute_fk]
    simp only [kp, kn, updateCoord_ofLp_same, updateCoord_ofLp_ne _ h1, updateCoord_ofLp_ne _ h2,
      updateCoord_ofLp_ne _ h3]
  apply partialDeriv_eq_of_hasDerivAt
  rw [hfun]
  have hd1 := ((hasDerivAt_const (Θ.ofLp (param2 m k)) (Real.cos (enc x k))).fun_mul
    (Real.hasDerivAt_cos (Θ.ofLp (param2 m k)))).mul_const (Real.cos (Θ.ofLp (param1 m k)))
  have hd2 := (hasDerivAt_const (Θ.ofLp (param2 m k))
    (Real.cos (enc x kp) * Real.cos (enc x k) * Real.cos (enc x kn) *
      Real.cos (Θ.ofLp (param1 m kp)) * Real.cos (Θ.ofLp (param1 m kn)) *
      Real.sin (Θ.ofLp (param1 m k)))).fun_mul
    (Real.hasDerivAt_sin (Θ.ofLp (param2 m k)))
  convert hd1.sub hd2 using 1
  ring

/-- Vanishing of `∂_j f_k(Θ, x)` for every parameter `j` outside `{θ_{k-1}, θ_k, θ_{k+1}, θ_{m+k}}`.
-/
theorem partialDeriv_twoLayerCycle_eq_zero_of_notMem (k : Fin m) {j : Fin (2 * m)}
    (hj1 : j ≠ param1 m (cycPrev hm k)) (hj2 : j ≠ param1 m k)
    (hj3 : j ≠ param1 m (cycNext hm k)) (hj4 : j ≠ param2 m k)
    (Θ : EuclideanSpace ℝ (Fin (2 * m))) (x : X) :
    partialDeriv j (fun θ => (twoLayerCyclePQC m hm enc).localModelFn k θ x) Θ = 0 := by
  apply partialDeriv_eq_zero_of_const_coord
  intro s
  rw [lemma_compute_fk, lemma_compute_fk]
  simp only [updateCoord_ofLp_ne _ hj1.symm, updateCoord_ofLp_ne _ hj2.symm,
    updateCoord_ofLp_ne _ hj3.symm, updateCoord_ofLp_ne _ hj4.symm]

/-- Any partial derivative `∂_j f_k(Θ, x)` decomposes linearly in `cos(θ_{m+k})` and `sin(θ_{m+k})`
with continuous coefficients independent of `param2 m k`. -/
private theorem partialDeriv_twoLayerCycle_decomp_param2 (k : Fin m) (j : Fin (2 * m)) (x : X) :
    ∃ A B : (Fin (2 * m) → ℝ) → ℝ,
      Continuous A ∧ Continuous B ∧
      (∀ v, A (Function.update v (param2 m k) 0) = A v) ∧
      (∀ v, B (Function.update v (param2 m k) 0) = B v) ∧
      ∀ v : Fin (2 * m) → ℝ,
        partialDeriv j (fun θ => (twoLayerCyclePQC m hm enc).localModelFn k θ x)
            (WithLp.toLp 2 v) =
          Real.cos (v (param2 m k)) * A v + Real.sin (v (param2 m k)) * B v := by
  let kp := cycPrev hm k
  let kn := cycNext hm k
  let C₁ := Real.cos (enc x k)
  let C₃ := Real.cos (enc x kp) * Real.cos (enc x k) * Real.cos (enc x kn)
  have hne1 : param1 m kp ≠ param2 m k := param1_ne_param2 m kp k
  have hne2 : param1 m k ≠ param2 m k := param1_ne_param2 m k k
  have hne3 : param1 m kn ≠ param2 m k := param1_ne_param2 m kn k
  by_cases hj1 : j = param1 m kp
  · subst hj1
    refine ⟨fun _ => 0, fun v => C₃ * Real.sin (v (param1 m kp)) * Real.cos (v (param1 m kn)) *
        Real.sin (v (param1 m k)), continuous_const, by fun_prop, fun _ => rfl,
      fun v => by simp [Function.update_of_ne hne1, Function.update_of_ne hne2,
        Function.update_of_ne hne3], fun v => ?_⟩
    rw [partialDeriv_twoLayerCycle_param1_prev]
    simp only [C₃, kp, kn]
    ring
  · by_cases hj2 : j = param1 m kn
    · subst hj2
      refine ⟨fun _ => 0, fun v => C₃ * Real.cos (v (param1 m kp)) * Real.sin (v (param1 m kn)) *
          Real.sin (v (param1 m k)), continuous_const, by fun_prop, fun _ => rfl,
        fun v => by simp [Function.update_of_ne hne1, Function.update_of_ne hne2,
          Function.update_of_ne hne3], fun v => ?_⟩
      rw [partialDeriv_twoLayerCycle_param1_next]
      simp only [C₃, kp, kn]
      ring
    · by_cases hj3 : j = param1 m k
      · subst hj3
        refine ⟨fun v => -(C₁ * Real.sin (v (param1 m k))),
          fun v => -(C₃ * Real.cos (v (param1 m kp)) * Real.cos (v (param1 m kn)) *
            Real.cos (v (param1 m k))),
          by fun_prop, by fun_prop,
          fun v => by simp [Function.update_of_ne hne2],
          fun v => by simp [Function.update_of_ne hne1, Function.update_of_ne hne2,
            Function.update_of_ne hne3], fun v => ?_⟩
        rw [partialDeriv_twoLayerCycle_param1_self]
        simp only [C₁, C₃, kp, kn]
        ring
      · by_cases hj4 : j = param2 m k
        · subst hj4
          refine ⟨fun v => -(C₃ * Real.cos (v (param1 m kp)) * Real.cos (v (param1 m kn)) *
              Real.sin (v (param1 m k))),
            fun v => -(C₁ * Real.cos (v (param1 m k))),
            by fun_prop, by fun_prop,
            fun v => by simp [Function.update_of_ne hne1, Function.update_of_ne hne2,
              Function.update_of_ne hne3],
            fun v => by simp [Function.update_of_ne hne2], fun v => ?_⟩
          rw [partialDeriv_twoLayerCycle_param2_self]
          simp only [C₁, C₃, kp, kn]
          ring
        · refine ⟨fun _ => 0, fun _ => 0, continuous_const, continuous_const,
            fun _ => rfl, fun _ => rfl, fun v => ?_⟩
          rw [partialDeriv_twoLayerCycle_eq_zero_of_notMem hm enc k hj1 hj3 hj2 hj4]
          ring

/-- For `k ≠ k'`, `∂_j f_{k'}(Θ, x')` is continuous and does not depend on coordinate `param2 m k`.
-/
private theorem partialDeriv_twoLayerCycle_indep_param2_ne {k k' : Fin m} (hne : k ≠ k')
    (j : Fin (2 * m)) (x' : X) :
    Continuous (fun v : Fin (2 * m) → ℝ =>
      partialDeriv j (fun θ => (twoLayerCyclePQC m hm enc).localModelFn k' θ x')
        (WithLp.toLp 2 v)) ∧
    ∀ v : Fin (2 * m) → ℝ,
      partialDeriv j (fun θ => (twoLayerCyclePQC m hm enc).localModelFn k' θ x')
          (WithLp.toLp 2 (Function.update v (param2 m k) 0)) =
        partialDeriv j (fun θ => (twoLayerCyclePQC m hm enc).localModelFn k' θ x')
          (WithLp.toLp 2 v) := by
  have hcont : Continuous (fun v : Fin (2 * m) → ℝ =>
      partialDeriv j (fun θ => (twoLayerCyclePQC m hm enc).localModelFn k' θ x')
        (WithLp.toLp 2 v)) := by
    have h1 := ((contDiff_partialDeriv
      ((twoLayerCyclePQC m hm enc).contDiff_localModelFn k' x') (m := 1) (by decide) j).continuous)
    exact h1.comp (PiLp.continuous_toLp 2 (fun _ : Fin (2 * m) => ℝ))
  refine ⟨hcont, fun v => ?_⟩
  have hkp' : param1 m (cycPrev hm k') ≠ param2 m k := param1_ne_param2 m _ _
  have hk' : param1 m k' ≠ param2 m k := param1_ne_param2 m _ _
  have hkn' : param1 m (cycNext hm k') ≠ param2 m k := param1_ne_param2 m _ _
  have hp2' : param2 m k' ≠ param2 m k := fun h => hne (param2_injective m h).symm
  by_cases hj1 : j = param1 m (cycPrev hm k')
  · subst hj1
    rw [partialDeriv_twoLayerCycle_param1_prev, partialDeriv_twoLayerCycle_param1_prev]
    simp [Function.update_of_ne hkp', Function.update_of_ne hk', Function.update_of_ne hkn',
      Function.update_of_ne hp2']
  · by_cases hj2 : j = param1 m (cycNext hm k')
    · subst hj2
      rw [partialDeriv_twoLayerCycle_param1_next, partialDeriv_twoLayerCycle_param1_next]
      simp [Function.update_of_ne hkp', Function.update_of_ne hk', Function.update_of_ne hkn',
        Function.update_of_ne hp2']
    · by_cases hj3 : j = param1 m k'
      · subst hj3
        rw [partialDeriv_twoLayerCycle_param1_self, partialDeriv_twoLayerCycle_param1_self]
        simp [Function.update_of_ne hkp', Function.update_of_ne hk', Function.update_of_ne hkn',
          Function.update_of_ne hp2']
      · by_cases hj4 : j = param2 m k'
        · subst hj4
          rw [partialDeriv_twoLayerCycle_param2_self, partialDeriv_twoLayerCycle_param2_self]
          simp [Function.update_of_ne hkp', Function.update_of_ne hk', Function.update_of_ne hkn',
            Function.update_of_ne hp2']
        · rw [partialDeriv_twoLayerCycle_eq_zero_of_notMem hm enc k' hj1 hj3 hj2 hj4,
            partialDeriv_twoLayerCycle_eq_zero_of_notMem hm enc k' hj1 hj3 hj2 hj4]

end CyclePartials

/-! ### Lemma 4 (`lem:fkfk'`), cross-term vanishing (`L853`), and exact `E[K_Θ(x, x')]` -/

section AppendixExpectation

variable {m : ℕ} (hm : 3 ≤ m) {X : Type*} (enc : X → Fin m → ℝ)
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- The four light-cone parameter indices `{θ_{k-1}, θ_{k+1}, θ_k, θ_{m+k}}` are pairwise distinct
for every qubit `k` on a cycle of length `m ≥ 3`. -/
private theorem cycleParam4_pairwise_ne {m : ℕ} (hm : 3 ≤ m) (k : Fin m) :
    param1 m (cycPrev hm k) ≠ param1 m (cycNext hm k) ∧
    param1 m (cycPrev hm k) ≠ param1 m k ∧
    param1 m (cycPrev hm k) ≠ param2 m k ∧
    param1 m (cycNext hm k) ≠ param1 m k ∧
    param1 m (cycNext hm k) ≠ param2 m k ∧
    param1 m k ≠ param2 m k :=
  ⟨fun h => cycPrev_ne_cycNext hm k (param1_injective m h),
   fun h => cycPrev_ne_self hm k (param1_injective m h),
   param1_ne_param2 m (cycPrev hm k) k,
   fun h => cycNext_ne_self hm k (param1_injective m h),
   param1_ne_param2 m (cycNext hm k) k,
   param1_ne_param2 m k k⟩

private def cycleParam4 {m : ℕ} (hm : 3 ≤ m) (k : Fin m) : Finset (Fin (2 * m)) :=
  {param1 m (cycPrev hm k), param1 m (cycNext hm k), param1 m k, param2 m k}

private theorem sum_cycleParam4 {m : ℕ} (hm : 3 ≤ m) (k : Fin m) (f : Fin (2 * m) → ℝ) :
    ∑ j ∈ cycleParam4 hm k, f j =
      f (param1 m (cycPrev hm k)) + f (param1 m (cycNext hm k)) +
        f (param1 m k) + f (param2 m k) := by
  obtain ⟨h12, h13, h14, h23, h24, h34⟩ := cycleParam4_pairwise_ne hm k
  simp only [cycleParam4, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, h12, h13,
    h14, h23, h24, h34, or_self, not_false_eq_true, Finset.sum_singleton]
  ring

/-- **Lemma 4, first identity (`lem:fkfk'`, `main.tex` L948–951)**:
For i.i.d. uniform parameters in `[-2π, 2π]` on the `m`-qubit (`m ≥ 3`) `L = 2` cycle PQC,
`E[∂_{θ_{k-1}} f_k(Θ, x) ∂_{θ_{k-1}} f_k(Θ, x')] = E[∂_{θ_{k+1}} f_k(Θ, x) ∂_{θ_{k+1}} f_k(Θ, x')]`
`= (1 / 16) cos(x̂_{k-1}) cos(x̂_k) cos(x̂_{k+1}) cos(x̂'_{k-1}) cos(x̂'_k) cos(x̂'_{k+1})`. -/
theorem lemma_fk_partial_expect_neighbors {Θ : Fin (2 * m) → Ω → ℝ}
    (hindep : iIndepFun Θ P) (hlaw : ∀ j, HasLaw (Θ j) uniformTwoPi P)
    (k : Fin m) (x x' : X) :
    let f_k := (twoLayerCyclePQC m hm enc).localModelFn k
    let C3 := Real.cos (enc x (cycPrev hm k)) * Real.cos (enc x k) * Real.cos (enc x (cycNext hm k))
    let C3' :=
      Real.cos (enc x' (cycPrev hm k)) * Real.cos (enc x' k) * Real.cos (enc x' (cycNext hm k))
    (∫ ω, partialDeriv (param1 m (cycPrev hm k)) (fun θ => f_k θ x)
            (WithLp.toLp 2 fun l => Θ l ω) *
          partialDeriv (param1 m (cycPrev hm k)) (fun θ => f_k θ x')
            (WithLp.toLp 2 fun l => Θ l ω) ∂P = (1 / 16 : ℝ) * (C3 * C3')) ∧
    (∫ ω, partialDeriv (param1 m (cycNext hm k)) (fun θ => f_k θ x)
            (WithLp.toLp 2 fun l => Θ l ω) *
          partialDeriv (param1 m (cycNext hm k)) (fun θ => f_k θ x')
            (WithLp.toLp 2 fun l => Θ l ω) ∂P = (1 / 16 : ℝ) * (C3 * C3')) := by
  intro f_k C3 C3'
  let kp := cycPrev hm k
  let kn := cycNext hm k
  let i1 := param1 m kp
  let i2 := param1 m kn
  let i3 := param1 m k
  let i4 := param2 m k
  obtain ⟨(h12 : i1 ≠ i2), (h13 : i1 ≠ i3), (h14 : i1 ≠ i4),
    (h23 : i2 ≠ i3), (h24 : i2 ≠ i4), (h34 : i3 ≠ i4)⟩ := cycleParam4_pairwise_ne hm k
  let s4 : Finset (Fin (2 * m)) := {i1, i2, i3, i4}
  constructor
  · let g : Fin (2 * m) → ℝ → ℝ := fun j θ =>
      if j = i2 then Real.cos θ ^ 2 else Real.sin θ ^ 2
    have hprod (ω : Ω) :
        partialDeriv i1 (fun θ => f_k θ x) (WithLp.toLp 2 fun l => Θ l ω) *
          partialDeriv i1 (fun θ => f_k θ x') (WithLp.toLp 2 fun l => Θ l ω) =
          (C3 * C3') * ∏ j ∈ s4, g j (Θ j ω) := by
      rw [partialDeriv_twoLayerCycle_param1_prev, partialDeriv_twoLayerCycle_param1_prev]
      have hfin : ∏ j ∈ s4, g j (Θ j ω) =
          Real.sin (Θ i1 ω) ^ 2 * Real.cos (Θ i2 ω) ^ 2 *
            Real.sin (Θ i3 ω) ^ 2 * Real.sin (Θ i4 ω) ^ 2 := by
        simp only [s4, Finset.prod_insert, Finset.mem_insert, Finset.mem_singleton, h12, h13, h14,
          h23, h24, h34, or_self, not_false_eq_true, Finset.prod_singleton, g, h23.symm, h24.symm,
          ↓reduceIte]
        ring
      rw [hfin]
      simp only [C3, C3', i1, i2, i3, i4, kp, kn]
      ring
    rw [integral_congr_ae (Filter.Eventually.of_forall hprod), integral_const_mul,
      integral_finset_prod_comp hindep hlaw s4 g
        (fun j _ => by dsimp only [g]; split_ifs <;> fun_prop)]
    simp only [s4, Finset.prod_insert, Finset.mem_insert, Finset.mem_singleton, h12, h13, h14,
      h23, h24, h34, or_self, not_false_eq_true, Finset.prod_singleton, g, h23.symm, h24.symm,
      ↓reduceIte, integral_cos_sq_uniformTwoPi, integral_sin_sq_uniformTwoPi]
    ring
  · let g : Fin (2 * m) → ℝ → ℝ := fun j θ =>
      if j = i1 then Real.cos θ ^ 2 else Real.sin θ ^ 2
    have hprod (ω : Ω) :
        partialDeriv i2 (fun θ => f_k θ x) (WithLp.toLp 2 fun l => Θ l ω) *
          partialDeriv i2 (fun θ => f_k θ x') (WithLp.toLp 2 fun l => Θ l ω) =
          (C3 * C3') * ∏ j ∈ s4, g j (Θ j ω) := by
      rw [partialDeriv_twoLayerCycle_param1_next, partialDeriv_twoLayerCycle_param1_next]
      have hfin : ∏ j ∈ s4, g j (Θ j ω) =
          Real.cos (Θ i1 ω) ^ 2 * Real.sin (Θ i2 ω) ^ 2 *
            Real.sin (Θ i3 ω) ^ 2 * Real.sin (Θ i4 ω) ^ 2 := by
        simp only [s4, Finset.prod_insert, Finset.mem_insert, Finset.mem_singleton, h12, h13, h14,
          h23, h24, h34, or_self, not_false_eq_true, Finset.prod_singleton, g, h12.symm, h13.symm,
          h14.symm, ↓reduceIte]
        ring
      rw [hfin]
      simp only [C3, C3', i1, i2, i3, i4, kp, kn]
      ring
    rw [integral_congr_ae (Filter.Eventually.of_forall hprod), integral_const_mul,
      integral_finset_prod_comp hindep hlaw s4 g
        (fun j _ => by dsimp only [g]; split_ifs <;> fun_prop)]
    simp only [s4, Finset.prod_insert, Finset.mem_insert, Finset.mem_singleton, h12, h13, h14,
      h23, h24, h34, or_self, not_false_eq_true, Finset.prod_singleton, g, h12.symm, h13.symm,
      h14.symm, ↓reduceIte, integral_cos_sq_uniformTwoPi, integral_sin_sq_uniformTwoPi]
    ring

/-- **Lemma 4, second identity (`lem:fkfk'`, `main.tex` L953–957)**:
For i.i.d. uniform parameters in `[-2π, 2π]` on the `m`-qubit (`m ≥ 3`) `L = 2` cycle PQC,
`E[∂_{θ_k} f_k(Θ, x) ∂_{θ_k} f_k(Θ, x')] = E[∂_{θ_{m+k}} f_k(Θ, x) ∂_{θ_{m+k}} f_k(Θ, x')]`
`= (1 / 4) cos(x̂_k) cos(x̂'_k) +`
`  (1 / 16) cos(x̂_{k-1}) cos(x̂_k) cos(x̂_{k+1}) cos(x̂'_{k-1}) cos(x̂'_k) cos(x̂'_{k+1})`. -/
theorem lemma_fk_partial_expect_center {Θ : Fin (2 * m) → Ω → ℝ}
    (hindep : iIndepFun Θ P) (hlaw : ∀ j, HasLaw (Θ j) uniformTwoPi P)
    (k : Fin m) (x x' : X) :
    let f_k := (twoLayerCyclePQC m hm enc).localModelFn k
    let C1 := Real.cos (enc x k)
    let C1' := Real.cos (enc x' k)
    let C3 := Real.cos (enc x (cycPrev hm k)) * Real.cos (enc x k) * Real.cos (enc x (cycNext hm k))
    let C3' :=
      Real.cos (enc x' (cycPrev hm k)) * Real.cos (enc x' k) * Real.cos (enc x' (cycNext hm k))
    (∫ ω, partialDeriv (param1 m k) (fun θ => f_k θ x) (WithLp.toLp 2 fun l => Θ l ω) *
          partialDeriv (param1 m k) (fun θ => f_k θ x') (WithLp.toLp 2 fun l => Θ l ω) ∂P =
        (1 / 4 : ℝ) * (C1 * C1') + (1 / 16 : ℝ) * (C3 * C3')) ∧
    (∫ ω, partialDeriv (param2 m k) (fun θ => f_k θ x) (WithLp.toLp 2 fun l => Θ l ω) *
          partialDeriv (param2 m k) (fun θ => f_k θ x') (WithLp.toLp 2 fun l => Θ l ω) ∂P =
        (1 / 4 : ℝ) * (C1 * C1') + (1 / 16 : ℝ) * (C3 * C3')) := by
  intro f_k C1 C1' C3 C3'
  let kp := cycPrev hm k
  let kn := cycNext hm k
  let i1 := param1 m kp
  let i2 := param1 m kn
  let i3 := param1 m k
  let i4 := param2 m k
  obtain ⟨(h12 : i1 ≠ i2), (h13 : i1 ≠ i3), (h14 : i1 ≠ i4),
    (h23 : i2 ≠ i3), (h24 : i2 ≠ i4), (h34 : i3 ≠ i4)⟩ := cycleParam4_pairwise_ne hm k
  let s2 : Finset (Fin (2 * m)) := {i3, i4}
  let s4 : Finset (Fin (2 * m)) := {i1, i2, i3, i4}
  -- Shared cross-term integral vanishes under `Uniform[-2π, 2π]`.
  have hcross_zero :
      ∫ ω, Real.cos (Θ i1 ω) * Real.cos (Θ i2 ω) * (Real.sin (Θ i3 ω) * Real.cos (Θ i3 ω)) *
          (Real.sin (Θ i4 ω) * Real.cos (Θ i4 ω)) ∂P = 0 := by
    let gc : Fin (2 * m) → ℝ → ℝ := fun j θ =>
      if j = i1 ∨ j = i2 then Real.cos θ else Real.sin θ * Real.cos θ
    have hpeq (ω : Ω) :
        Real.cos (Θ i1 ω) * Real.cos (Θ i2 ω) * (Real.sin (Θ i3 ω) * Real.cos (Θ i3 ω)) *
            (Real.sin (Θ i4 ω) * Real.cos (Θ i4 ω)) = ∏ j ∈ s4, gc j (Θ j ω) := by
      simp only [s4, Finset.prod_insert, Finset.mem_insert, Finset.mem_singleton, h12, h13, h14,
        h23, h24, h34, or_self, not_false_eq_true, Finset.prod_singleton, gc, h13.symm, h23.symm,
        h14.symm, h24.symm, true_or, or_true, ↓reduceIte]
      ring
    simp_rw [hpeq]
    rw [integral_finset_prod_comp hindep hlaw s4 gc
      (fun j _ => by dsimp only [gc]; split_ifs <;> fun_prop)]
    simp only [s4, Finset.prod_insert, Finset.mem_insert, Finset.mem_singleton, h12, h13, h14,
      h23, h24, h34, or_self, not_false_eq_true, Finset.prod_singleton, gc, h13.symm, h23.symm,
      h14.symm, h24.symm, true_or, or_true, ↓reduceIte, integral_cos_uniformTwoPi,
      integral_sin_mul_cos_uniformTwoPi]
    ring
  have hint_cross : Integrable (fun ω =>
      Real.cos (Θ i1 ω) * Real.cos (Θ i2 ω) * (Real.sin (Θ i3 ω) * Real.cos (Θ i3 ω)) *
        (Real.sin (Θ i4 ω) * Real.cos (Θ i4 ω))) P :=
    integrable_of_bounded_cont hlaw (F := fun v =>
      Real.cos (v i1) * Real.cos (v i2) * (Real.sin (v i3) * Real.cos (v i3)) *
        (Real.sin (v i4) * Real.cos (v i4))) (by fun_prop) (B := 1) fun v => by
      simp only [abs_mul]
      calc
        |Real.cos (v i1)| * |Real.cos (v i2)| * (|Real.sin (v i3)| * |Real.cos (v i3)|) *
            (|Real.sin (v i4)| * |Real.cos (v i4)|)
          ≤ 1 * 1 * (1 * 1) * (1 * 1) := by
            gcongr <;> first | exact Real.abs_cos_le_one _ | exact Real.abs_sin_le_one _
        _ = 1 := by norm_num
  constructor
  · -- `j = param1 m k`
    let g1 : Fin (2 * m) → ℝ → ℝ := fun j θ =>
      if j = i3 then Real.sin θ ^ 2 else Real.cos θ ^ 2
    let g2 : Fin (2 * m) → ℝ → ℝ := fun j θ =>
      if j = i4 then Real.sin θ ^ 2 else Real.cos θ ^ 2
    have hp1 (v : Fin (2 * m) → ℝ) :
        ∏ j ∈ s2, g1 j (v j) = Real.sin (v i3) ^ 2 * Real.cos (v i4) ^ 2 := by
      simp only [s2, Finset.prod_insert, Finset.mem_singleton, h34, not_false_eq_true,
        Finset.prod_singleton, g1, h34.symm, ↓reduceIte]
    have hp2 (v : Fin (2 * m) → ℝ) :
        ∏ j ∈ s4, g2 j (v j) =
          Real.cos (v i1) ^ 2 * Real.cos (v i2) ^ 2 *
            Real.cos (v i3) ^ 2 * Real.sin (v i4) ^ 2 := by
      simp only [s4, Finset.prod_insert, Finset.mem_insert, Finset.mem_singleton, h12, h13, h14,
        h23, h24, h34, or_self, not_false_eq_true, Finset.prod_singleton, g2, ↓reduceIte]
      ring
    have h1_int : Integrable (fun ω => (C1 * C1') * ∏ j ∈ s2, g1 j (Θ j ω)) P := by
      rw [show (fun ω => (C1 * C1') * ∏ j ∈ s2, g1 j (Θ j ω)) =
          fun ω => (C1 * C1') * (Real.sin (Θ i3 ω) ^ 2 * Real.cos (Θ i4 ω) ^ 2) by
        ext ω; rw [hp1]]
      exact (integrable_of_bounded_cont hlaw
        (F := fun v => Real.sin (v i3) ^ 2 * Real.cos (v i4) ^ 2) (by fun_prop) (B := 1) fun v => by
          rw [abs_mul, abs_pow, abs_pow]
          have h1 : |Real.sin (v i3)| ^ 2 ≤ 1 := pow_le_one₀ (abs_nonneg _) (Real.abs_sin_le_one _)
          have h2 : |Real.cos (v i4)| ^ 2 ≤ 1 := pow_le_one₀ (abs_nonneg _) (Real.abs_cos_le_one _)
          nlinarith [sq_nonneg |Real.sin (v i3)|, sq_nonneg |Real.cos (v i4)|]).const_mul _
    have h2_int : Integrable (fun ω => (C3 * C3') * ∏ j ∈ s4, g2 j (Θ j ω)) P := by
      rw [show (fun ω => (C3 * C3') * ∏ j ∈ s4, g2 j (Θ j ω)) =
          fun ω => (C3 * C3') *
            (Real.cos (Θ i1 ω) ^ 2 * Real.cos (Θ i2 ω) ^ 2 *
              Real.cos (Θ i3 ω) ^ 2 * Real.sin (Θ i4 ω) ^ 2) by ext ω; rw [hp2]]
      exact (integrable_of_bounded_cont hlaw
        (F := fun v => Real.cos (v i1) ^ 2 * Real.cos (v i2) ^ 2 *
          Real.cos (v i3) ^ 2 * Real.sin (v i4) ^ 2) (by fun_prop) (B := 1) fun v => by
          simp only [abs_mul, abs_pow]
          calc
            |Real.cos (v i1)| ^ 2 * |Real.cos (v i2)| ^ 2 *
                |Real.cos (v i3)| ^ 2 * |Real.sin (v i4)| ^ 2
              ≤ 1 * 1 * 1 * 1 := by
                gcongr
                · exact pow_le_one₀ (abs_nonneg _) (Real.abs_cos_le_one _)
                · exact pow_le_one₀ (abs_nonneg _) (Real.abs_cos_le_one _)
                · exact pow_le_one₀ (abs_nonneg _) (Real.abs_cos_le_one _)
                · exact pow_le_one₀ (abs_nonneg _) (Real.abs_sin_le_one _)
            _ = 1 := by norm_num).const_mul _
    have hexpand (ω : Ω) :
        partialDeriv i3 (fun θ => f_k θ x) (WithLp.toLp 2 fun l => Θ l ω) *
          partialDeriv i3 (fun θ => f_k θ x') (WithLp.toLp 2 fun l => Θ l ω) =
          ((C1 * C1') * ∏ j ∈ s2, g1 j (Θ j ω) + (C3 * C3') * ∏ j ∈ s4, g2 j (Θ j ω)) +
            (C1 * C3' + C3 * C1') *
              (Real.cos (Θ i1 ω) * Real.cos (Θ i2 ω) * (Real.sin (Θ i3 ω) * Real.cos (Θ i3 ω)) *
                (Real.sin (Θ i4 ω) * Real.cos (Θ i4 ω))) := by
      rw [partialDeriv_twoLayerCycle_param1_self, partialDeriv_twoLayerCycle_param1_self, hp1, hp2]
      simp only [C1, C1', C3, C3', i1, i2, i3, i4, kp, kn]
      ring
    have h12_int : Integrable (fun ω =>
        (C1 * C1') * ∏ j ∈ s2, g1 j (Θ j ω) + (C3 * C3') * ∏ j ∈ s4, g2 j (Θ j ω)) P :=
      h1_int.add h2_int
    rw [integral_congr_ae (Filter.Eventually.of_forall hexpand),
      integral_add h12_int (hint_cross.const_mul _),
      integral_add h1_int h2_int, integral_const_mul, integral_const_mul, integral_const_mul,
      hcross_zero, mul_zero, add_zero,
      integral_finset_prod_comp hindep hlaw s2 g1
        (fun j _ => by dsimp only [g1]; split_ifs <;> fun_prop),
      integral_finset_prod_comp hindep hlaw s4 g2
        (fun j _ => by dsimp only [g2]; split_ifs <;> fun_prop)]
    simp only [s2, s4, Finset.prod_insert, Finset.mem_insert, Finset.mem_singleton, h12, h13, h14,
      h23, h24, h34, h34.symm, or_self, not_false_eq_true, Finset.prod_singleton, g1, g2,
      ↓reduceIte, integral_cos_sq_uniformTwoPi, integral_sin_sq_uniformTwoPi]
    ring
  · -- `j = param2 m k`
    let g1 : Fin (2 * m) → ℝ → ℝ := fun j θ =>
      if j = i4 then Real.sin θ ^ 2 else Real.cos θ ^ 2
    let g2 : Fin (2 * m) → ℝ → ℝ := fun j θ =>
      if j = i3 then Real.sin θ ^ 2 else Real.cos θ ^ 2
    have hp1 (v : Fin (2 * m) → ℝ) :
        ∏ j ∈ s2, g1 j (v j) = Real.cos (v i3) ^ 2 * Real.sin (v i4) ^ 2 := by
      simp only [s2, Finset.prod_insert, Finset.mem_singleton, h34, not_false_eq_true,
        Finset.prod_singleton, g1, ↓reduceIte]
    have hp2 (v : Fin (2 * m) → ℝ) :
        ∏ j ∈ s4, g2 j (v j) =
          Real.cos (v i1) ^ 2 * Real.cos (v i2) ^ 2 *
            Real.sin (v i3) ^ 2 * Real.cos (v i4) ^ 2 := by
      simp only [s4, Finset.prod_insert, Finset.mem_insert, Finset.mem_singleton, h12, h13, h14,
        h23, h24, h34, h34.symm, or_self, not_false_eq_true, Finset.prod_singleton, g2,
        ↓reduceIte]
      ring
    have h1_int : Integrable (fun ω => (C1 * C1') * ∏ j ∈ s2, g1 j (Θ j ω)) P := by
      rw [show (fun ω => (C1 * C1') * ∏ j ∈ s2, g1 j (Θ j ω)) =
          fun ω => (C1 * C1') * (Real.cos (Θ i3 ω) ^ 2 * Real.sin (Θ i4 ω) ^ 2) by
        ext ω; rw [hp1]]
      exact (integrable_of_bounded_cont hlaw
        (F := fun v => Real.cos (v i3) ^ 2 * Real.sin (v i4) ^ 2) (by fun_prop) (B := 1) fun v => by
          rw [abs_mul, abs_pow, abs_pow]
          have h1 : |Real.cos (v i3)| ^ 2 ≤ 1 := pow_le_one₀ (abs_nonneg _) (Real.abs_cos_le_one _)
          have h2 : |Real.sin (v i4)| ^ 2 ≤ 1 := pow_le_one₀ (abs_nonneg _) (Real.abs_sin_le_one _)
          nlinarith [sq_nonneg |Real.cos (v i3)|, sq_nonneg |Real.sin (v i4)|]).const_mul _
    have h2_int : Integrable (fun ω => (C3 * C3') * ∏ j ∈ s4, g2 j (Θ j ω)) P := by
      rw [show (fun ω => (C3 * C3') * ∏ j ∈ s4, g2 j (Θ j ω)) =
          fun ω => (C3 * C3') *
            (Real.cos (Θ i1 ω) ^ 2 * Real.cos (Θ i2 ω) ^ 2 *
              Real.sin (Θ i3 ω) ^ 2 * Real.cos (Θ i4 ω) ^ 2) by ext ω; rw [hp2]]
      exact (integrable_of_bounded_cont hlaw
        (F := fun v => Real.cos (v i1) ^ 2 * Real.cos (v i2) ^ 2 *
          Real.sin (v i3) ^ 2 * Real.cos (v i4) ^ 2) (by fun_prop) (B := 1) fun v => by
          simp only [abs_mul, abs_pow]
          calc
            |Real.cos (v i1)| ^ 2 * |Real.cos (v i2)| ^ 2 *
                |Real.sin (v i3)| ^ 2 * |Real.cos (v i4)| ^ 2
              ≤ 1 * 1 * 1 * 1 := by
                gcongr
                · exact pow_le_one₀ (abs_nonneg _) (Real.abs_cos_le_one _)
                · exact pow_le_one₀ (abs_nonneg _) (Real.abs_cos_le_one _)
                · exact pow_le_one₀ (abs_nonneg _) (Real.abs_sin_le_one _)
                · exact pow_le_one₀ (abs_nonneg _) (Real.abs_cos_le_one _)
            _ = 1 := by norm_num).const_mul _
    have hexpand (ω : Ω) :
        partialDeriv i4 (fun θ => f_k θ x) (WithLp.toLp 2 fun l => Θ l ω) *
          partialDeriv i4 (fun θ => f_k θ x') (WithLp.toLp 2 fun l => Θ l ω) =
          ((C1 * C1') * ∏ j ∈ s2, g1 j (Θ j ω) + (C3 * C3') * ∏ j ∈ s4, g2 j (Θ j ω)) +
            (C1 * C3' + C3 * C1') *
              (Real.cos (Θ i1 ω) * Real.cos (Θ i2 ω) * (Real.sin (Θ i3 ω) * Real.cos (Θ i3 ω)) *
                (Real.sin (Θ i4 ω) * Real.cos (Θ i4 ω))) := by
      rw [partialDeriv_twoLayerCycle_param2_self, partialDeriv_twoLayerCycle_param2_self, hp1, hp2]
      simp only [C1, C1', C3, C3', i1, i2, i3, i4, kp, kn]
      ring
    have h12_int : Integrable (fun ω =>
        (C1 * C1') * ∏ j ∈ s2, g1 j (Θ j ω) + (C3 * C3') * ∏ j ∈ s4, g2 j (Θ j ω)) P :=
      h1_int.add h2_int
    rw [integral_congr_ae (Filter.Eventually.of_forall hexpand),
      integral_add h12_int (hint_cross.const_mul _),
      integral_add h1_int h2_int, integral_const_mul, integral_const_mul, integral_const_mul,
      hcross_zero, mul_zero, add_zero,
      integral_finset_prod_comp hindep hlaw s2 g1
        (fun j _ => by dsimp only [g1]; split_ifs <;> fun_prop),
      integral_finset_prod_comp hindep hlaw s4 g2
        (fun j _ => by dsimp only [g2]; split_ifs <;> fun_prop)]
    simp only [s2, s4, Finset.prod_insert, Finset.mem_insert, Finset.mem_singleton, h12, h13, h14,
      h23, h24, h34, h34.symm, or_self, not_false_eq_true, Finset.prod_singleton, g1, g2,
      ↓reduceIte, integral_cos_sq_uniformTwoPi, integral_sin_sq_uniformTwoPi]
    ring

/-- **Cross-term vanishing (`main.tex` L853)**:
For every `m ≥ 3`, every `k ≠ k'`, and every parameter `j : Fin (2 * m)`,
`E[∂_j f_k(Θ, x) · ∂_j f_{k'}(Θ, x')] = 0` under i.i.d. `Uniform[-2π, 2π]` parameters. -/
theorem expect_partial_fk_mul_partial_fk'_eq_zero {Θ : Fin (2 * m) → Ω → ℝ}
    (hindep : iIndepFun Θ P) (hlaw : ∀ j, HasLaw (Θ j) uniformTwoPi P)
    {k k' : Fin m} (hne : k ≠ k') (j : Fin (2 * m)) (x x' : X) :
    ∫ ω, partialDeriv j (fun θ => (twoLayerCyclePQC m hm enc).localModelFn k θ x)
            (WithLp.toLp 2 fun l => Θ l ω) *
          partialDeriv j (fun θ => (twoLayerCyclePQC m hm enc).localModelFn k' θ x')
            (WithLp.toLp 2 fun l => Θ l ω) ∂P = 0 := by
  obtain ⟨A, B, hA_cont, hB_cont, hA_indep, hB_indep, hdecomp⟩ :=
    partialDeriv_twoLayerCycle_decomp_param2 hm enc k j x
  obtain ⟨hF'_cont, hF'_indep⟩ := partialDeriv_twoLayerCycle_indep_param2_ne hm enc hne j x'
  let F' : (Fin (2 * m) → ℝ) → ℝ := fun v =>
    partialDeriv j (fun θ => (twoLayerCyclePQC m hm enc).localModelFn k' θ x') (WithLp.toLp 2 v)
  have hsplit (ω : Ω) :
      partialDeriv j (fun θ => (twoLayerCyclePQC m hm enc).localModelFn k θ x)
          (WithLp.toLp 2 fun l => Θ l ω) * F' (fun l => Θ l ω) =
        Real.cos (Θ (param2 m k) ω) * (A (fun l => Θ l ω) * F' (fun l => Θ l ω)) +
        Real.sin (Θ (param2 m k) ω) * (B (fun l => Θ l ω) * F' (fun l => Θ l ω)) := by
    rw [hdecomp]
    ring
  change ∫ ω, partialDeriv j (fun θ => (twoLayerCyclePQC m hm enc).localModelFn k θ x)
      (WithLp.toLp 2 fun l => Θ l ω) * F' (fun l => Θ l ω) ∂P = 0
  simp_rw [hsplit]
  -- Bound `A`, `B`, `F'` uniformly to apply `integral_add` cleanly.
  have hF'_bd (v : Fin (2 * m) → ℝ) : |F' v| ≤ 1 := by
    have h := (twoLayerCyclePQC m hm enc).abs_partialDeriv_localModelFn_le k' j (WithLp.toLp 2 v) x'
    have hc : (twoLayerCyclePQC m hm enc).derivBound = 1 / 2 := twoLayerCyclePQC_derivBound m hm enc
    linarith
  have hA_bd : ∃ M : ℝ, ∀ v : Fin (2 * m) → ℝ, |A v| ≤ M := by
    refine ⟨2, fun v => ?_⟩
    have h0 := hdecomp (Function.update v (param2 m k) 0)
    have h1 := (twoLayerCyclePQC m hm enc).abs_partialDeriv_localModelFn_le k j
      (WithLp.toLp 2 (Function.update v (param2 m k) 0)) x
    have hc : (twoLayerCyclePQC m hm enc).derivBound = 1 / 2 := twoLayerCyclePQC_derivBound m hm enc
    simp only [Function.update_self, Real.cos_zero, Real.sin_zero, one_mul, zero_mul, add_zero,
      hA_indep] at h0
    rw [← h0]
    linarith
  have hB_bd : ∃ M : ℝ, ∀ v : Fin (2 * m) → ℝ, |B v| ≤ M := by
    refine ⟨2, fun v => ?_⟩
    have h0 := hdecomp (Function.update v (param2 m k) (Real.pi / 2))
    have h1 := (twoLayerCyclePQC m hm enc).abs_partialDeriv_localModelFn_le k j
      (WithLp.toLp 2 (Function.update v (param2 m k) (Real.pi / 2))) x
    have hc : (twoLayerCyclePQC m hm enc).derivBound = 1 / 2 := twoLayerCyclePQC_derivBound m hm enc
    have hB_pi : B (Function.update v (param2 m k) (Real.pi / 2)) = B v := by
      have := hB_indep (Function.update v (param2 m k) (Real.pi / 2))
      rw [Function.update_idem] at this
      exact this.symm.trans (hB_indep v)
    simp only [Function.update_self, Real.cos_pi_div_two, Real.sin_pi_div_two, zero_mul, one_mul,
      zero_add, hB_pi] at h0
    rw [← h0]
    linarith
  obtain ⟨MA, hMA⟩ := hA_bd
  obtain ⟨MB, hMB⟩ := hB_bd
  have hint1 : Integrable (fun ω =>
      Real.cos (Θ (param2 m k) ω) * (A (fun l => Θ l ω) * F' (fun l => Θ l ω))) P :=
    integrable_of_bounded_cont hlaw
      (F := fun v => Real.cos (v (param2 m k)) * (A v * F' v))
      ((Real.continuous_cos.comp (continuous_apply _)).mul (hA_cont.mul hF'_cont))
      (B := max MA 0) fun v => by
        rw [abs_mul, abs_mul]
        calc
          |Real.cos (v (param2 m k))| * (|A v| * |F' v|)
            ≤ 1 * (max MA 0 * 1) := by
              gcongr
              · exact Real.abs_cos_le_one _
              · exact (hMA v).trans (le_max_left MA 0)
              · exact hF'_bd v
          _ = max MA 0 := by ring
  have hint2 : Integrable (fun ω =>
      Real.sin (Θ (param2 m k) ω) * (B (fun l => Θ l ω) * F' (fun l => Θ l ω))) P :=
    integrable_of_bounded_cont hlaw
      (F := fun v => Real.sin (v (param2 m k)) * (B v * F' v))
      ((Real.continuous_sin.comp (continuous_apply _)).mul (hB_cont.mul hF'_cont))
      (B := max MB 0) fun v => by
        rw [abs_mul, abs_mul]
        calc
          |Real.sin (v (param2 m k))| * (|B v| * |F' v|)
            ≤ 1 * (max MB 0 * 1) := by
              gcongr
              · exact Real.abs_sin_le_one _
              · exact (hMB v).trans (le_max_left MB 0)
              · exact hF'_bd v
          _ = max MB 0 := by ring
  rw [integral_add hint1 hint2]
  have hz1 : ∫ ω, Real.cos (Θ (param2 m k) ω) * (A (fun l => Θ l ω) * F' (fun l => Θ l ω)) ∂P = 0 :=
    integral_mul_eq_zero_of_indep_coord hindep hlaw (param2 m k) Real.cos Real.continuous_cos
      integral_cos_uniformTwoPi (fun v => A v * F' v) (hA_cont.mul hF'_cont)
      fun v => by dsimp only [F']; rw [hA_indep v, hF'_indep v]
  have hz2 : ∫ ω, Real.sin (Θ (param2 m k) ω) * (B (fun l => Θ l ω) * F' (fun l => Θ l ω)) ∂P = 0 :=
    integral_mul_eq_zero_of_indep_coord hindep hlaw (param2 m k) Real.sin Real.continuous_sin
      integral_sin_uniformTwoPi (fun v => B v * F' v) (hB_cont.mul hF'_cont)
      fun v => by dsimp only [F']; rw [hB_indep v, hF'_indep v]
  rw [hz1, hz2, add_zero]

/-- **Analytical Expectation of `K_Θ(x, x')` (`main.tex` L658–661 and L859–862)**:
For the `m`-qubit (`m ≥ 3`) `L = 2` cycle PQC with i.i.d. uniform parameters in `[-2π, 2π]`,
`E[K_Θ(x, x')] = (1 / (4 m)) ∑_{k=1}^m (2 cos(x̂_k) cos(x̂'_k) +`
`  cos(x̂_{k-1}) cos(x̂_k) cos(x̂_{k+1}) cos(x̂'_{k-1}) cos(x̂'_k) cos(x̂'_{k+1}))`.
-/
theorem expect_twoLayerCycle_tangentKernel {Θ : Fin (2 * m) → Ω → ℝ}
    (hindep : iIndepFun Θ P) (hlaw : ∀ j, HasLaw (Θ j) uniformTwoPi P)
    (x x' : X) :
    ∫ ω, tangentKernel (twoLayerCyclePQC m hm enc).modelFn (WithLp.toLp 2 fun l => Θ l ω) x x' ∂P =
      (1 / (4 * (m : ℝ))) * ∑ k : Fin m,
        (2 * Real.cos (enc x k) * Real.cos (enc x' k) +
          Real.cos (enc x (cycPrev hm k)) * Real.cos (enc x k) * Real.cos (enc x (cycNext hm k)) *
          Real.cos (enc x' (cycPrev hm k)) * Real.cos (enc x' k) *
          Real.cos (enc x' (cycNext hm k))) := by
  let C := twoLayerCyclePQC m hm enc
  -- Expand `K_Θ(x, x') = (1 / m) ∑_j ∑_k ∑_{k'} ∂_j f_k · ∂_j f_{k'}`.
  have hexpand (ω : Ω) :
      tangentKernel C.modelFn (WithLp.toLp 2 fun l => Θ l ω) x x' =
        (1 / (m : ℝ)) * ∑ j : Fin (2 * m), ∑ k : Fin m, ∑ k' : Fin m,
          partialDeriv j (fun θ => C.localModelFn k θ x) (WithLp.toLp 2 fun l => Θ l ω) *
            partialDeriv j (fun θ => C.localModelFn k' θ x') (WithLp.toLp 2 fun l => Θ l ω) := by
    rw [tangentKernel_eq_sum_partialDeriv
      ((C.contDiff_modelFn x).differentiable (by decide) _)
      ((C.contDiff_modelFn x').differentiable (by decide) _)]
    have hpd (j : Fin (2 * m)) (y : X) :
        partialDeriv j (fun θ => C.modelFn θ y) (WithLp.toLp 2 fun l => Θ l ω) =
          (1 / Real.sqrt m) * ∑ k : Fin m,
            partialDeriv j (fun θ => C.localModelFn k θ y) (WithLp.toLp 2 fun l => Θ l ω) := by
      have hfun : (fun θ => C.modelFn θ y) =
          fun θ => (1 / Real.sqrt m) • ∑ k : Fin m, C.localModelFn k θ y :=
        funext fun θ => by simpa only [smul_eq_mul] using C.modelFn_eq_sum_localModelFn θ y
      rw [hfun,
        partialDeriv_const_smul _ (DifferentiableAt.fun_sum fun k _ =>
          (C.contDiff_localModelFn k y).differentiable (by decide) _),
        partialDeriv_sum _ _ (fun k _ =>
          (C.contDiff_localModelFn k y).differentiable (by decide) _),
        smul_eq_mul]
    simp_rw [hpd]
    have hsqrt_sq : (1 / Real.sqrt m) * (1 / Real.sqrt m) = 1 / (m : ℝ) := by
      rw [one_div_mul_one_div, Real.mul_self_sqrt (Nat.cast_nonneg m)]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    calc
      ((1 / Real.sqrt m) * ∑ k : Fin m,
            partialDeriv j (fun θ => C.localModelFn k θ x) (WithLp.toLp 2 fun l => Θ l ω)) *
          ((1 / Real.sqrt m) * ∑ k' : Fin m,
            partialDeriv j (fun θ => C.localModelFn k' θ x') (WithLp.toLp 2 fun l => Θ l ω))
        = ((1 / Real.sqrt m) * (1 / Real.sqrt m)) *
            ((∑ k : Fin m,
              partialDeriv j (fun θ => C.localModelFn k θ x) (WithLp.toLp 2 fun l => Θ l ω)) *
            (∑ k' : Fin m,
              partialDeriv j (fun θ => C.localModelFn k' θ x') (WithLp.toLp 2 fun l => Θ l ω))) :=
          by ring
      _ = (1 / (m : ℝ)) * ∑ k : Fin m, ∑ k' : Fin m,
            partialDeriv j (fun θ => C.localModelFn k θ x) (WithLp.toLp 2 fun l => Θ l ω) *
              partialDeriv j (fun θ => C.localModelFn k' θ x') (WithLp.toLp 2 fun l => Θ l ω) := by
          rw [hsqrt_sq]
          congr 1
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ => Finset.mul_sum _ _ _
  change ∫ ω, tangentKernel C.modelFn (WithLp.toLp 2 fun l => Θ l ω) x x' ∂P = _
  simp_rw [hexpand]
  have hint_term (j : Fin (2 * m)) (k k' : Fin m) :
      Integrable (fun ω =>
        partialDeriv j (fun θ => C.localModelFn k θ x) (WithLp.toLp 2 fun l => Θ l ω) *
          partialDeriv j (fun θ => C.localModelFn k' θ x') (WithLp.toLp 2 fun l => Θ l ω)) P := by
    have hc1 : Continuous (fun v : Fin (2 * m) → ℝ =>
        partialDeriv j (fun θ => C.localModelFn k θ x) (WithLp.toLp 2 v)) :=
      ((contDiff_partialDeriv (C.contDiff_localModelFn k x) (m := 1) (by decide) j).continuous).comp
        (PiLp.continuous_toLp 2 (fun _ : Fin (2 * m) => ℝ))
    have hc2 : Continuous (fun v : Fin (2 * m) → ℝ =>
        partialDeriv j (fun θ => C.localModelFn k' θ x') (WithLp.toLp 2 v)) :=
      (contDiff_partialDeriv (C.contDiff_localModelFn k' x') (m := 1) (by decide) j).continuous.comp
        (PiLp.continuous_toLp 2 (fun _ : Fin (2 * m) => ℝ))
    refine integrable_of_bounded_cont hlaw
      (F := fun v =>
        partialDeriv j (fun θ => C.localModelFn k θ x) (WithLp.toLp 2 v) *
          partialDeriv j (fun θ => C.localModelFn k' θ x') (WithLp.toLp 2 v))
      (hc1.mul hc2) (B := 1) fun v => by
        rw [abs_mul]
        have hb1 := C.abs_partialDeriv_localModelFn_le k j (WithLp.toLp 2 v) x
        have hb2 := C.abs_partialDeriv_localModelFn_le k' j (WithLp.toLp 2 v) x'
        have hc : C.derivBound = 1 / 2 := twoLayerCyclePQC_derivBound m hm enc
        rw [hc] at hb1 hb2
        nlinarith [abs_nonneg (partialDeriv j (fun θ => C.localModelFn k θ x) (WithLp.toLp 2 v)),
          abs_nonneg (partialDeriv j (fun θ => C.localModelFn k' θ x') (WithLp.toLp 2 v))]
  rw [integral_const_mul,
    integral_finsetSum _ fun j _ =>
      integrable_finsetSum _ fun k _ => integrable_finsetSum _ fun k' _ => hint_term j k k']
  have hinner_sum (j : Fin (2 * m)) :
      ∫ ω, (∑ k : Fin m, ∑ k' : Fin m,
          partialDeriv j (fun θ => C.localModelFn k θ x) (WithLp.toLp 2 fun l => Θ l ω) *
            partialDeriv j (fun θ => C.localModelFn k' θ x') (WithLp.toLp 2 fun l => Θ l ω)) ∂P =
        ∑ k : Fin m, ∫ ω,
          partialDeriv j (fun θ => C.localModelFn k θ x) (WithLp.toLp 2 fun l => Θ l ω) *
            partialDeriv j (fun θ => C.localModelFn k θ x') (WithLp.toLp 2 fun l => Θ l ω) ∂P := by
    rw [integral_finsetSum _ fun k _ => integrable_finsetSum _ fun k' _ => hint_term j k k']
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [integral_finsetSum _ fun k' _ => hint_term j k k', Finset.sum_eq_single k]
    · intro k' _ hk'
      exact expect_partial_fk_mul_partial_fk'_eq_zero hm enc hindep hlaw hk'.symm j x x'
    · intro h; exact absurd (Finset.mem_univ k) h
  simp_rw [hinner_sum]
  rw [Finset.sum_comm]
  have hper_k (k : Fin m) :
      ∑ j : Fin (2 * m), ∫ ω,
          partialDeriv j (fun θ => C.localModelFn k θ x) (WithLp.toLp 2 fun l => Θ l ω) *
            partialDeriv j (fun θ => C.localModelFn k θ x') (WithLp.toLp 2 fun l => Θ l ω) ∂P =
        (1 / 4 : ℝ) *
          (2 * Real.cos (enc x k) * Real.cos (enc x' k) +
            Real.cos (enc x (cycPrev hm k)) * Real.cos (enc x k) * Real.cos (enc x (cycNext hm k)) *
            Real.cos (enc x' (cycPrev hm k)) * Real.cos (enc x' k) *
            Real.cos (enc x' (cycNext hm k))) := by
    have hrestrict :
        ∑ j : Fin (2 * m), ∫ ω,
            partialDeriv j (fun θ => C.localModelFn k θ x) (WithLp.toLp 2 fun l => Θ l ω) *
              partialDeriv j (fun θ => C.localModelFn k θ x') (WithLp.toLp 2 fun l => Θ l ω) ∂P =
          ∑ j ∈ cycleParam4 hm k, ∫ ω,
            partialDeriv j (fun θ => C.localModelFn k θ x) (WithLp.toLp 2 fun l => Θ l ω) *
              partialDeriv j (fun θ => C.localModelFn k θ x')
                (WithLp.toLp 2 fun l => Θ l ω) ∂P := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj => ?_
      simp only [cycleParam4, Finset.mem_insert, Finset.mem_singleton, not_or] at hj
      have hzero (ω : Ω) :
          partialDeriv j (fun θ => C.localModelFn k θ x) (WithLp.toLp 2 fun l => Θ l ω) = 0 :=
        partialDeriv_twoLayerCycle_eq_zero_of_notMem hm enc k hj.1 hj.2.2.1 hj.2.1 hj.2.2.2 _ x
      simp [hzero]
    rw [hrestrict, sum_cycleParam4 hm k]
    obtain ⟨hnb1, hnb2⟩ := lemma_fk_partial_expect_neighbors hm enc hindep hlaw k x x'
    obtain ⟨hct1, hct2⟩ := lemma_fk_partial_expect_center hm enc hindep hlaw k x x'
    dsimp only [C]
    rw [hnb1, hnb2, hct1, hct2]
    ring
  simp_rw [hper_k, ← Finset.mul_sum]
  ring

end AppendixExpectation

/-! ### Unconditional non-degenerate joint-hypothesis witnesses for Theorems 1 and 2 -/

section NonVacuityWitnesses

/-- Unconditional non-degenerate joint-hypothesis witness for **Theorem 1 (`thm:concentration`)**:
on the `3`-qubit (`6`-parameter) `L = 2` cycle PQC under i.i.d. `Uniform[-2π, 2π]` parameters,
the expected tangent kernel at `(0, 0)` is strictly positive (`E[K_Θ(0, 0)] = 3 / 4 ≠ 0`) and
Theorem 1 yields a concrete concentration bound. -/
theorem nonvacuity_theorem_concentration :
    let C := twoLayerCyclePQC 3 (by decide) (fun x : Fin 3 → ℝ => x)
    let P : Measure (Fin 6 → ℝ) := Measure.pi (fun _ : Fin 6 => uniformTwoPi)
    let Θ : Fin 6 → (Fin 6 → ℝ) → ℝ := fun j ω => ω j
    let x₀ : Fin 3 → ℝ := fun _ => 0
    IsProbabilityMeasure P ∧
      iIndepFun Θ P ∧
      (∫ ω, tangentKernel C.modelFn (WithLp.toLp 2 fun j => Θ j ω) x₀ x₀ ∂P = 3 / 4) ∧
      P.real {ω | (1 / 4 : ℝ) ≤
        |tangentKernel C.modelFn (WithLp.toLp 2 fun j => Θ j ω) x₀ x₀ - (3 / 4 : ℝ)|} ≤
        2 * Real.exp (-(2 * (3 : ℝ) ^ 2 * (1 / 4 : ℝ) ^ 2) /
          ((6 : ℝ) * (C.concentrationCoeff : ℝ) ^ 2 * C.derivBound ^ 4)) := by
  intro C P Θ x₀
  have hP : IsProbabilityMeasure P := inferInstance
  have hindep : iIndepFun Θ P :=
    ProbabilityTheory.iIndepFun_pi fun _ => aemeasurable_id
  have hlaw (j : Fin 6) : HasLaw (Θ j) uniformTwoPi P :=
    (MeasureTheory.measurePreserving_eval (fun _ : Fin 6 => uniformTwoPi) j).hasLaw
  have hexpect :
      ∫ ω, tangentKernel C.modelFn (WithLp.toLp 2 fun j => Θ j ω) x₀ x₀ ∂P = 3 / 4 := by
    rw [expect_twoLayerCycle_tangentKernel (by decide) (fun x : Fin 3 → ℝ => x) hindep hlaw x₀ x₀]
    simp only [x₀, Real.cos_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    norm_num
  have hthm := C.theorem_concentration hindep (fun j => (hlaw j).aemeasurable) x₀ x₀
    (ε := 1 / 4) (by norm_num)
  rw [hexpect] at hthm
  exact ⟨hP, hindep, hexpect, hthm⟩

/-- Unconditional non-degenerate joint-hypothesis witness for **Theorem 2 (`thm:lazy`)**:
on the `3`-qubit (`6`-parameter) `L = 2` cycle PQC with a `2`-point dataset `D` and initialization
`Θ₀ = (π/4, …, π/4)`, both global gradient flows `Θ` and `Θbar` exist, the initial loss, initial
loss gradient, and initial tangent kernel are all strictly non-zero (`L(Θ₀) > 0`, `∇L(Θ₀) ≠ 0`,
`K_{Θ₀}(0, 0) > 0`), and all four lazy-training bounds of Theorem 2 hold for every `t ≥ 0`. -/
theorem nonvacuity_theorem_lazy :
    let C := twoLayerCyclePQC 3 (by decide) (fun x : Fin 3 → ℝ => x)
    let D : Fin 2 → (Fin 3 → ℝ) × ℝ :=
      fun i => if i = 0 then (fun _ => 0, 1) else (fun _ => Real.pi, -1)
    let Θ₀ : EuclideanSpace ℝ (Fin 6) := WithLp.toLp 2 fun _ => Real.pi / 4
    ∃ Θ Θbar : ℝ → EuclideanSpace ℝ (Fin 6),
      Θ 0 = Θ₀ ∧
      Θbar 0 = Θ₀ ∧
      IsGradientFlow (mseLoss C.modelFn D) Θ ∧
      IsGradientFlow (mseLoss (linearizedModel C.modelFn (Θ 0)) D) Θbar ∧
      0 < mseLoss C.modelFn D (Θ 0) ∧
      gradient (mseLoss C.modelFn D) (Θ 0) ≠ 0 ∧
      0 < tangentKernel C.modelFn (Θ 0) (D 0).1 (D 0).1 ∧
      (∀ t : ℝ, 0 ≤ t → ∀ j : Fin 6,
        |deriv (fun s => (Θ s).ofLp j) t| ≤
          C.lazyParamCoeff * Real.sqrt (mseLoss C.modelFn D (Θ 0) / (3 : ℝ))) ∧
      (∀ t : ℝ, 0 ≤ t → ∀ x x' : Fin 3 → ℝ,
        |deriv (fun s => tangentKernel C.modelFn (Θ s) x x') t| ≤
          C.lazyKernelCoeff * Real.sqrt (mseLoss C.modelFn D (Θ 0) / (3 : ℝ))) ∧
      (∀ t : ℝ, 0 ≤ t →
        trainingDiscrepancy C.modelFn Θ Θbar D t ≤
          C.lazyDiscrepancyCoeff * (mseLoss C.modelFn D (Θ 0) * t ^ 2 / Real.sqrt 3)) ∧
      (∀ t : ℝ, 0 ≤ t →
        |mseLoss C.modelFn D (Θ t) - mseLoss (linearizedModel C.modelFn (Θ 0)) D (Θbar t)| ≤
          C.lazyKernelCoeff *
            (mseLoss C.modelFn D (Θ 0) ^ (3 / 2 : ℝ) * t ^ 2 / Real.sqrt 3)) := by
  intro C D Θ₀
  obtain ⟨Θ, hΘ0, hflow⟩ := C.exists_gradientFlow D Θ₀
  obtain ⟨Θbar, hΘbar0, hflowBar⟩ :=
    GeometricallyLocalPQC.exists_linearizedGradientFlow C.modelFn D Θ₀
  have hinit : Θbar 0 = Θ 0 := hΘbar0.trans hΘ0.symm
  have hflowBar' : IsGradientFlow (mseLoss (linearizedModel C.modelFn (Θ 0)) D) Θbar := by
    rwa [hΘ0]
  -- Evaluate `f_k(Θ₀, 0)` and `f_k(Θ₀, π)` via Lemma 2.
  have hfk0 (k : Fin 3) : C.localModelFn k Θ₀ (fun _ => 0) = 1 / 4 := by
    rw [lemma_compute_fk]
    simp only [Θ₀, Real.cos_zero, Real.cos_pi_div_four, Real.sin_pi_div_four]
    have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    calc
      1 * (Real.sqrt 2 / 2) * (Real.sqrt 2 / 2) -
          1 * 1 * 1 * (Real.sqrt 2 / 2) * (Real.sqrt 2 / 2) *
            (Real.sqrt 2 / 2) * (Real.sqrt 2 / 2)
        = (Real.sqrt 2 * Real.sqrt 2) / 4 -
            ((Real.sqrt 2 * Real.sqrt 2) * (Real.sqrt 2 * Real.sqrt 2)) / 16 := by ring
      _ = 1 / 4 := by rw [h2]; norm_num
  have hfkpi (k : Fin 3) : C.localModelFn k Θ₀ (fun _ => Real.pi) = -(1 / 4) := by
    rw [lemma_compute_fk]
    simp only [Θ₀, Real.cos_pi, Real.cos_pi_div_four, Real.sin_pi_div_four]
    have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    calc
      -1 * (Real.sqrt 2 / 2) * (Real.sqrt 2 / 2) -
          -1 * -1 * -1 * (Real.sqrt 2 / 2) * (Real.sqrt 2 / 2) *
            (Real.sqrt 2 / 2) * (Real.sqrt 2 / 2)
        = -(Real.sqrt 2 * Real.sqrt 2) / 4 +
            ((Real.sqrt 2 * Real.sqrt 2) * (Real.sqrt 2 * Real.sqrt 2)) / 16 := by ring
      _ = -(1 / 4) := by rw [h2]; norm_num
  have hf0 : C.modelFn Θ₀ (fun _ => 0) = Real.sqrt 3 / 4 := by
    rw [C.modelFn_eq_sum_localModelFn]
    simp only [hfk0, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_ofNat]
    have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
    have h3ne : Real.sqrt 3 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
    field_simp
    nlinarith
  have hfpi : C.modelFn Θ₀ (fun _ => Real.pi) = -(Real.sqrt 3 / 4) := by
    rw [C.modelFn_eq_sum_localModelFn]
    simp only [hfkpi, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_ofNat]
    have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
    have h3ne : Real.sqrt 3 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
    field_simp
    nlinarith
  have hsqrt3_lt : Real.sqrt 3 < 4 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hloss_pos : 0 < mseLoss C.modelFn D (Θ 0) := by
    rw [hΘ0, mseLoss_eq, Fin.sum_univ_two]
    simp only [D, ↓reduceIte, Fin.one_eq_zero_iff, Nat.reduceEqDiff, hf0, hfpi, Nat.cast_ofNat]
    have hsq : 0 < (Real.sqrt 3 / 4 - 1) ^ 2 := sq_pos_of_ne_zero (by linarith)
    nlinarith [sq_nonneg (-(Real.sqrt 3 / 4) - -1)]
  -- Evaluate `∂_{θ_0} f(Θ₀, 0)` and `∂_{θ_0} f(Θ₀, π)` to show `∇L(Θ₀) ≠ 0` and `K_{Θ₀}(0, 0) > 0`.
  have hpd_model (y : Fin 3 → ℝ) :
      partialDeriv (param1 3 0) (fun θ => C.modelFn θ y) Θ₀ =
        (1 / Real.sqrt 3) * ∑ k : Fin 3,
          partialDeriv (param1 3 0) (fun θ => C.localModelFn k θ y) Θ₀ := by
    have hfun : (fun θ => C.modelFn θ y) =
        fun θ => (1 / Real.sqrt 3) • ∑ k : Fin 3, C.localModelFn k θ y :=
      funext fun θ => by
        simpa only [smul_eq_mul, Nat.cast_ofNat] using C.modelFn_eq_sum_localModelFn θ y
    rw [hfun,
      partialDeriv_const_smul _ (DifferentiableAt.fun_sum fun k _ =>
        (C.contDiff_localModelFn k y).differentiable (by decide) Θ₀),
      partialDeriv_sum _ _ (fun k _ =>
        (C.contDiff_localModelFn k y).differentiable (by decide) Θ₀),
      smul_eq_mul]
  have hprev1 : cycPrev (by decide : 3 ≤ 3) (1 : Fin 3) = 0 := by
    apply Fin.ext; rw [cycPrev_val]; decide
  have hnext2 : cycNext (by decide : 3 ≤ 3) (2 : Fin 3) = 0 := by
    apply Fin.ext; rw [cycNext_val]; decide
  have hpd0_val : partialDeriv (param1 3 0) (fun θ => C.modelFn θ (fun _ => 0)) Θ₀ =
      -(1 / (4 * Real.sqrt 3)) := by
    rw [hpd_model, Fin.sum_univ_three]
    have h0 : partialDeriv (param1 3 0) (fun θ => C.localModelFn 0 θ (fun _ => 0)) Θ₀ =
        -(3 / 4) := by
      rw [partialDeriv_twoLayerCycle_param1_self]
      simp only [Θ₀, Real.cos_zero, Real.cos_pi_div_four, Real.sin_pi_div_four]
      have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      calc
        -(1 * (Real.sqrt 2 / 2) * (Real.sqrt 2 / 2)) -
            1 * 1 * 1 * (Real.sqrt 2 / 2) * (Real.sqrt 2 / 2) *
              (Real.sqrt 2 / 2) * (Real.sqrt 2 / 2)
          = -(Real.sqrt 2 * Real.sqrt 2) / 4 -
              ((Real.sqrt 2 * Real.sqrt 2) * (Real.sqrt 2 * Real.sqrt 2)) / 16 := by ring
        _ = -(3 / 4) := by rw [h2]; norm_num
    have h1 : partialDeriv (param1 3 0) (fun θ => C.localModelFn 1 θ (fun _ => 0)) Θ₀ = 1 / 4 := by
      rw [← hprev1, partialDeriv_twoLayerCycle_param1_prev]
      simp only [Θ₀, Real.cos_zero, Real.cos_pi_div_four, Real.sin_pi_div_four]
      have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      calc
        1 * 1 * 1 * (Real.sqrt 2 / 2) * (Real.sqrt 2 / 2) *
            (Real.sqrt 2 / 2) * (Real.sqrt 2 / 2)
          = ((Real.sqrt 2 * Real.sqrt 2) * (Real.sqrt 2 * Real.sqrt 2)) / 16 := by ring
        _ = 1 / 4 := by rw [h2]; norm_num
    have h2' : partialDeriv (param1 3 0) (fun θ => C.localModelFn 2 θ (fun _ => 0)) Θ₀ = 1 / 4 := by
      rw [← hnext2, partialDeriv_twoLayerCycle_param1_next]
      simp only [Θ₀, Real.cos_zero, Real.cos_pi_div_four, Real.sin_pi_div_four]
      have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      calc
        1 * 1 * 1 * (Real.sqrt 2 / 2) * (Real.sqrt 2 / 2) *
            (Real.sqrt 2 / 2) * (Real.sqrt 2 / 2)
          = ((Real.sqrt 2 * Real.sqrt 2) * (Real.sqrt 2 * Real.sqrt 2)) / 16 := by ring
        _ = 1 / 4 := by rw [h2]; norm_num
    rw [h0, h1, h2']
    ring
  have hpdpi_val : partialDeriv (param1 3 0) (fun θ => C.modelFn θ (fun _ => Real.pi)) Θ₀ =
      1 / (4 * Real.sqrt 3) := by
    rw [hpd_model, Fin.sum_univ_three]
    have h0 : partialDeriv (param1 3 0) (fun θ => C.localModelFn 0 θ (fun _ => Real.pi)) Θ₀ =
        3 / 4 := by
      rw [partialDeriv_twoLayerCycle_param1_self]
      simp only [Θ₀, Real.cos_pi, Real.cos_pi_div_four, Real.sin_pi_div_four]
      have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      calc
        -(-1 * (Real.sqrt 2 / 2) * (Real.sqrt 2 / 2)) -
            -1 * -1 * -1 * (Real.sqrt 2 / 2) * (Real.sqrt 2 / 2) *
              (Real.sqrt 2 / 2) * (Real.sqrt 2 / 2)
          = (Real.sqrt 2 * Real.sqrt 2) / 4 +
              ((Real.sqrt 2 * Real.sqrt 2) * (Real.sqrt 2 * Real.sqrt 2)) / 16 := by ring
        _ = 3 / 4 := by rw [h2]; norm_num
    have h1 : partialDeriv (param1 3 0) (fun θ => C.localModelFn 1 θ (fun _ => Real.pi)) Θ₀ =
        -(1 / 4) := by
      rw [← hprev1, partialDeriv_twoLayerCycle_param1_prev]
      simp only [Θ₀, Real.cos_pi, Real.cos_pi_div_four, Real.sin_pi_div_four]
      have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      calc
        -1 * -1 * -1 * (Real.sqrt 2 / 2) * (Real.sqrt 2 / 2) *
            (Real.sqrt 2 / 2) * (Real.sqrt 2 / 2)
          = -((Real.sqrt 2 * Real.sqrt 2) * (Real.sqrt 2 * Real.sqrt 2)) / 16 := by ring
        _ = -(1 / 4) := by rw [h2]; norm_num
    have h2' : partialDeriv (param1 3 0) (fun θ => C.localModelFn 2 θ (fun _ => Real.pi)) Θ₀ =
        -(1 / 4) := by
      rw [← hnext2, partialDeriv_twoLayerCycle_param1_next]
      simp only [Θ₀, Real.cos_pi, Real.cos_pi_div_four, Real.sin_pi_div_four]
      have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      calc
        -1 * -1 * -1 * (Real.sqrt 2 / 2) * (Real.sqrt 2 / 2) *
            (Real.sqrt 2 / 2) * (Real.sqrt 2 / 2)
          = -((Real.sqrt 2 * Real.sqrt 2) * (Real.sqrt 2 * Real.sqrt 2)) / 16 := by ring
        _ = -(1 / 4) := by rw [h2]; norm_num
    rw [h0, h1, h2']
    ring
  have hgrad_ne : gradient (mseLoss C.modelFn D) (Θ 0) ≠ 0 := by
    intro hzero
    have hcoord := congrArg (fun v : EuclideanSpace ℝ (Fin 6) => v.ofLp (param1 3 0)) hzero
    rw [hΘ0, gradient_mseLoss D
      (fun i => (C.contDiff_modelFn (D i).1).differentiable (by decide) Θ₀)] at hcoord
    simp only [WithLp.ofLp_smul, WithLp.ofLp_add, WithLp.ofLp_zero, Pi.smul_apply, Pi.add_apply,
      Pi.zero_apply, smul_eq_mul, Fin.sum_univ_two, Nat.cast_ofNat] at hcoord
    rw [gradient_ofLp_eq_partialDeriv ((C.contDiff_modelFn (D 0).1).differentiable (by decide) Θ₀),
      gradient_ofLp_eq_partialDeriv ((C.contDiff_modelFn (D 1).1).differentiable (by decide) Θ₀)]
      at hcoord
    simp only [D, ↓reduceIte, Fin.one_eq_zero_iff, Nat.reduceEqDiff, hf0, hfpi, hpd0_val,
      hpdpi_val] at hcoord
    have hpos_val : 0 < (1 / 2 : ℝ) *
        ((Real.sqrt 3 / 4 - 1) * -(1 / (4 * Real.sqrt 3)) +
          (-(Real.sqrt 3 / 4) - -1) * (1 / (4 * Real.sqrt 3))) := by
      have h3pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
      have hterm : 0 < (1 - Real.sqrt 3 / 4) / (4 * Real.sqrt 3) := by
        apply div_pos <;> linarith
      convert hterm using 1
      ring
    linarith
  have hkern_pos : 0 < tangentKernel C.modelFn (Θ 0) (D 0).1 (D 0).1 := by
    rw [hΘ0, tangentKernel_eq_sum_partialDeriv
      ((C.contDiff_modelFn (D 0).1).differentiable (by decide) Θ₀)
      ((C.contDiff_modelFn (D 0).1).differentiable (by decide) Θ₀)]
    have hsingle := Finset.single_le_sum
      (f := fun j : Fin 6 =>
        partialDeriv j (fun θ => C.modelFn θ (D 0).1) Θ₀ *
          partialDeriv j (fun θ => C.modelFn θ (D 0).1) Θ₀)
      (fun j _ => mul_self_nonneg _) (Finset.mem_univ (param1 3 0))
    refine lt_of_lt_of_le ?_ hsingle
    simp only [D, ↓reduceIte, hpd0_val, neg_mul_neg]
    have h3pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    positivity
  refine ⟨Θ, Θbar, hΘ0, hΘbar0, hflow, hflowBar', hloss_pos, hgrad_ne, hkern_pos, ?_, ?_, ?_, ?_⟩
  · intro t ht j
    exact C.theorem_lazy_param_deriv_bound (by decide) D hflow ht j
  · intro t ht x x'
    exact C.theorem_lazy_kernel_deriv_bound (by decide) D hflow ht x x'
  · intro t ht
    exact C.theorem_lazy_discrepancy_bound (by decide) D hflow hflowBar' hinit ht
  · intro t ht
    exact C.theorem_lazy_loss_diff_bound (by decide) D hflow hflowBar' hinit ht

end NonVacuityWitnesses

end Papers.arxiv_2202_08232
