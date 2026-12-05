module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomasz R. Bielecki, Igor Cialenco, and
   Andrzej Ruszczyński, "Risk Filtering and Risk-Averse Control of Markovian Systems Subject to
   Model Uncertainty", arXiv:2206.09235 (v1), https://arxiv.org/abs/2206.09235. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import TauCeti.Probability.Kernel.Disintegration.Countable
public import Papers.arxiv_2206_09235.Defs

import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-!
# Parameter Disintegration, Atomic Supports, and Slice Probability Laws

Joint tail-parameter probability spaces, countable parameter disintegration kernels, semidirect
product measures $\mu \circledast \kappa$, atomic support projections, and conditioned next-step
slice laws $\mu(\cdot \Vert x)$ for uncertain MDPs (`arXiv:2206.09235v1`, under standard Lean
axioms).

## Main declarations

* `Papers.arxiv_2206_09235.TailJointProb`, `Papers.arxiv_2206_09235.diracProb`,
  `Papers.arxiv_2206_09235.marginalTheta`, `Papers.arxiv_2206_09235.condKernelTheta`,
  `Papers.arxiv_2206_09235.condProbTheta`, `Papers.arxiv_2206_09235.semidirectProb`,
  `Papers.arxiv_2206_09235.diracSemidirectProb`, `Papers.arxiv_2206_09235.tailZeroProbEquiv`.
* `Papers.arxiv_2206_09235.atomSupp`, `Papers.arxiv_2206_09235.suppProj`,
  `Papers.arxiv_2206_09235.restrictSeqToSupp`.
* `Papers.arxiv_2206_09235.firstStepCondProb`, `Papers.arxiv_2206_09235.sliceProb`,
  `Papers.arxiv_2206_09235.condSliceTailProb`, `Papers.arxiv_2206_09235.sliceTailProb`.

## Source correspondence

* Section 3.1 (`\label{s:filters}`, Definition `\label{basic-prop-pomdp}`): $\mathcal{P}_{t+1,T}$
  and $\mathrm{supp}_s(P_{t+1,T})$.
* Section 3.2 (`\label{s:param-consist}`, `\label{eq:ker}`–`\label{eq:delta}`,
  Remark `\label{rem:formal}`): $P_\Theta$, $P_{\cdot \mid \Theta}$, $\mu \circledast \kappa$,
  $\delta_\theta \circledast \kappa$, and
  $\mathcal{P}_{T+1,T} \simeq \mathcal{P}(\boldsymbol{\Theta})$.
* Section 3.3 (`\label{s:time-consist}`, Definition `\label{def:wr}`): slice probability
  measures $\mu_{t+1}(\cdot \Vert x)$.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace Papers.arxiv_2206_09235

/-- Joint probability measure space on future tail paths `TailPath X t T` and parameters `Θ`. -/
abbrev TailJointProb (X Θ : Type*) [MeasurableSpace X] [MeasurableSpace Θ] (t T : ℕ) : Type _ :=
  ProbabilityMeasure (TailPath X t T × Θ)

section DiracProb

variable {α : Type*} [MeasurableSpace α]

/-- Dirac delta probability measure concentrated at a point `a : α`. -/
def diracProb (a : α) : ProbabilityMeasure α :=
  ⟨Measure.dirac a, Measure.dirac.isProbabilityMeasure⟩

theorem diracProb_def (a : α) :
    diracProb a = ⟨Measure.dirac a, Measure.dirac.isProbabilityMeasure⟩ := (rfl)

@[simp, grind =] theorem diracProb_toMeasure (a : α) :
    (diracProb a : Measure α) = Measure.dirac a := (rfl)

@[simp, grind =] theorem diracProb_apply_of_mem {a : α} {s : Set α} (ha : a ∈ s) :
    diracProb a s = 1 := by simp [ProbabilityMeasure.coeFn_def, Measure.dirac_apply_of_mem ha]

theorem diracProb_apply' (a : α) {s : Set α} (hs : MeasurableSet s) :
    diracProb a s = s.indicator 1 a := by
  by_cases ha : a ∈ s <;> simp [ProbabilityMeasure.coeFn_def, Measure.dirac_apply' a hs, ha]

@[simp, grind =] theorem diracProb_apply [MeasurableSingletonClass α] (a : α) (s : Set α) :
    diracProb a s = s.indicator 1 a := by
  by_cases ha : a ∈ s <;> simp [ProbabilityMeasure.coeFn_def, Measure.dirac_apply, ha]

@[simp, grind =] theorem diracProb_inj [MeasurableSingletonClass α] {a b : α} :
    diracProb a = diracProb b ↔ a = b := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩
  by_contra hab
  have h1 := congrArg (fun μ : ProbabilityMeasure α ↦ μ {a}) h
  rw [diracProb_apply_of_mem (Set.mem_singleton a), diracProb_apply,
    Set.indicator_of_notMem (by simp [Ne.symm hab])] at h1
  exact one_ne_zero h1

end DiracProb

section Disintegration

variable {Y Θ : Type*} [MeasurableSpace Y] [MeasurableSpace Θ]

/-- Second-coordinate marginal probability measure `P_Θ` on `Θ` of a joint probability measure
`P` on `Y × Θ`. -/
def marginalTheta (P : ProbabilityMeasure (Y × Θ)) : ProbabilityMeasure Θ :=
  ⟨(P : Measure (Y × Θ)).snd, inferInstance⟩

theorem marginalTheta_def (P : ProbabilityMeasure (Y × Θ)) :
    marginalTheta P = ⟨(P : Measure (Y × Θ)).snd, inferInstance⟩ := (rfl)

@[simp, grind =] theorem marginalTheta_toMeasure (P : ProbabilityMeasure (Y × Θ)) :
    (marginalTheta P : Measure Θ) = (P : Measure (Y × Θ)).snd := (rfl)

theorem marginalTheta_apply (P : ProbabilityMeasure (Y × Θ)) {D : Set Θ} (hD : MeasurableSet D) :
    (marginalTheta P : Measure Θ) D = (P : Measure (Y × Θ)) (Set.univ ×ˢ D) := by
  rw [marginalTheta_toMeasure, Measure.snd_apply hD, ← Set.univ_prod]

private theorem fst_map_swap_eq_snd (μ : Measure (Y × Θ)) : (μ.map Prod.swap).fst = μ.snd := by
  rw [Measure.fst, Measure.map_map measurable_fst measurable_swap]; rfl

/-- Countable-parameter conditional Markov kernel `P_{· | Θ} : Kernel Θ Y` disintegrating a joint
probability measure `P` on `Y × Θ` over its parameter marginal. -/
def condKernelTheta [Countable Θ] [MeasurableSingletonClass Θ] [Nonempty Y]
    (P : ProbabilityMeasure (Y × Θ)) : Kernel Θ Y :=
  Measure.countableCondKernel ((P : Measure (Y × Θ)).map Prod.swap)

theorem condKernelTheta_def [Countable Θ] [MeasurableSingletonClass Θ] [Nonempty Y]
    (P : ProbabilityMeasure (Y × Θ)) :
    condKernelTheta P = Measure.countableCondKernel ((P : Measure (Y × Θ)).map Prod.swap) := (rfl)

/-- The conditional parameter kernel `condKernelTheta P` is a Markov kernel. -/
instance instIsMarkovKernelCondKernelTheta [Countable Θ] [MeasurableSingletonClass Θ] [Nonempty Y]
    (P : ProbabilityMeasure (Y × Θ)) : IsMarkovKernel (condKernelTheta P) := by
  rw [condKernelTheta_def]; infer_instance

/-- Fiber conditional probability measure `P_{· | θ}` on `Y` given parameter `θ : Θ`. -/
def condProbTheta [Countable Θ] [MeasurableSingletonClass Θ] [Nonempty Y]
    (P : ProbabilityMeasure (Y × Θ)) (θ : Θ) : ProbabilityMeasure Y :=
  ⟨condKernelTheta P θ, inferInstance⟩

theorem condProbTheta_def [Countable Θ] [MeasurableSingletonClass Θ] [Nonempty Y]
    (P : ProbabilityMeasure (Y × Θ)) (θ : Θ) :
    condProbTheta P θ = ⟨condKernelTheta P θ, inferInstance⟩ := (rfl)

@[simp, grind =] theorem condProbTheta_toMeasure [Countable Θ] [MeasurableSingletonClass Θ]
    [Nonempty Y] (P : ProbabilityMeasure (Y × Θ)) (θ : Θ) :
    (condProbTheta P θ : Measure Y) = condKernelTheta P θ := (rfl)

/-- Semidirect product probability measure `μ ⊛ κ` on `Y × Θ` built from a parameter distribution
`μ : ProbabilityMeasure Θ` and a Markov kernel `κ : Kernel Θ Y`. -/
def semidirectProb (μ : ProbabilityMeasure Θ) (κ : Kernel Θ Y) [IsMarkovKernel κ] :
    ProbabilityMeasure (Y × Θ) :=
  ⟨((μ : Measure Θ) ⊗ₘ κ).map Prod.swap, inferInstance⟩

theorem semidirectProb_def (μ : ProbabilityMeasure Θ) (κ : Kernel Θ Y) [IsMarkovKernel κ] :
    semidirectProb μ κ = ⟨((μ : Measure Θ) ⊗ₘ κ).map Prod.swap, inferInstance⟩ := (rfl)

theorem semidirectProb_toMeasure (μ : ProbabilityMeasure Θ) (κ : Kernel Θ Y) [IsMarkovKernel κ] :
    (semidirectProb μ κ : Measure (Y × Θ)) = ((μ : Measure Θ) ⊗ₘ κ).map Prod.swap := (rfl)

/-- Dirac semidirect product probability measure `δ_θ ⊛ κ` concentrating the parameter marginal at
`θ : Θ`. -/
def diracSemidirectProb (θ : Θ) (κ : Kernel Θ Y) [IsMarkovKernel κ] :
    ProbabilityMeasure (Y × Θ) := semidirectProb (diracProb θ) κ

theorem diracSemidirectProb_def (θ : Θ) (κ : Kernel Θ Y) [IsMarkovKernel κ] :
    diracSemidirectProb θ κ = semidirectProb (diracProb θ) κ := (rfl)

/-- On any parameter atom `θ` of nonzero marginal mass, `condProbTheta P θ` is given by the Bayes
quotient `((marginalTheta P) {θ})⁻¹ * P (A ×ˢ {θ})`. -/
theorem condProbTheta_apply_of_ne_zero [Countable Θ] [MeasurableSingletonClass Θ] [Nonempty Y]
    {P : ProbabilityMeasure (Y × Θ)} {θ : Θ}
    (hθ : (marginalTheta P : Measure Θ) {θ} ≠ 0) (A : Set Y) :
    (condProbTheta P θ : Measure Y) A =
      ((marginalTheta P : Measure Θ) {θ})⁻¹ * (P : Measure (Y × Θ)) (A ×ˢ {θ}) := by
  have hfst : (((P : Measure (Y × Θ)).map Prod.swap).fst) {θ} ≠ 0 := by rwa [fst_map_swap_eq_snd]
  have hswap : ((P : Measure (Y × Θ)).map Prod.swap) ({θ} ×ˢ A) =
      (P : Measure (Y × Θ)) (A ×ˢ {θ}) := by
    change ((P : Measure (Y × Θ)).map MeasurableEquiv.prodComm) ({θ} ×ˢ A) = _
    rw [MeasurableEquiv.prodComm.map_apply]
    exact congrArg _ (by ext ⟨y, θ'⟩; simp [MeasurableEquiv.prodComm, and_comm])
  rw [condProbTheta_toMeasure, condKernelTheta_def,
    Measure.countableCondKernel_apply_of_ne_zero hfst, fst_map_swap_eq_snd, marginalTheta_toMeasure,
    hswap]

theorem condProbTheta_eq_of_eq_zero [Countable Θ] [MeasurableSingletonClass Θ] [Nonempty Y]
    {P : ProbabilityMeasure (Y × Θ)} {θ : Θ} (hθ : (marginalTheta P : Measure Θ) {θ} = 0) :
    condProbTheta P θ = diracProb (Classical.arbitrary Y) := by
  apply ProbabilityMeasure.toMeasure_injective
  have hfst : (((P : Measure (Y × Θ)).map Prod.swap).fst) {θ} = 0 := by rwa [fst_map_swap_eq_snd]
  rw [condProbTheta_toMeasure, condKernelTheta_def,
    Measure.countableCondKernel_apply_of_eq_zero hfst, diracProb_toMeasure]

theorem condProbTheta_real_apply_of_ne_zero [Countable Θ] [MeasurableSingletonClass Θ] [Nonempty Y]
    {P : ProbabilityMeasure (Y × Θ)} {θ : Θ}
    (hθ : (marginalTheta P : Measure Θ) {θ} ≠ 0) (A : Set Y) :
    (condProbTheta P θ : Measure Y).real A =
      ((marginalTheta P : Measure Θ).real {θ})⁻¹ * (P : Measure (Y × Θ)).real (A ×ˢ {θ}) := by
  rw [Measure.real, condProbTheta_apply_of_ne_zero hθ A, ENNReal.toReal_mul, ENNReal.toReal_inv,
    Measure.real, Measure.real]

theorem semidirectProb_apply_prod (μ : ProbabilityMeasure Θ) (κ : Kernel Θ Y) [IsMarkovKernel κ]
    {A : Set Y} (hA : MeasurableSet A) {B : Set Θ} (hB : MeasurableSet B) :
    (semidirectProb μ κ : Measure (Y × Θ)) (A ×ˢ B) = ∫⁻ θ in B, κ θ A ∂(μ : Measure Θ) := by
  rw [semidirectProb_toMeasure, Measure.map_apply measurable_swap (hA.prod hB),
    Set.preimage_swap_prod, Measure.compProd_apply_prod hB hA]

/-- Every joint probability measure `P` on `Y × Θ` over a countable parameter space with measurable
singletons disintegrates as `semidirectProb (marginalTheta P) (condKernelTheta P) = P`. -/
@[simp, grind =] theorem semidirectProb_marginalTheta_condKernelTheta [Countable Θ]
    [MeasurableSingletonClass Θ] [Nonempty Y] (P : ProbabilityMeasure (Y × Θ)) :
    semidirectProb (marginalTheta P) (condKernelTheta P) = P := by
  apply ProbabilityMeasure.toMeasure_injective
  rw [semidirectProb_toMeasure, marginalTheta_toMeasure, condKernelTheta_def,
    ← fst_map_swap_eq_snd, Measure.compProd_countableCondKernel,
    Measure.map_map measurable_swap measurable_swap]
  simp

/-- The parameter marginal of `semidirectProb μ κ` recovers `μ`. -/
@[simp, grind =] theorem marginalTheta_semidirectProb (μ : ProbabilityMeasure Θ) (κ : Kernel Θ Y)
    [IsMarkovKernel κ] : marginalTheta (semidirectProb μ κ) = μ := by
  ext B hB
  rw [marginalTheta_apply _ hB, semidirectProb_apply_prod μ κ MeasurableSet.univ hB]; simp

@[simp, grind =] theorem marginalTheta_diracSemidirectProb (θ : Θ) (κ : Kernel Θ Y)
    [IsMarkovKernel κ] : marginalTheta (diracSemidirectProb θ κ) = diracProb θ :=
  marginalTheta_semidirectProb (diracProb θ) κ

/-- The underlying measure of `diracSemidirectProb θ κ` is the product `(κ θ).prod (dirac θ)`. -/
theorem diracSemidirectProb_toMeasure (θ : Θ) (κ : Kernel Θ Y) [IsMarkovKernel κ] :
    (diracSemidirectProb θ κ : Measure (Y × Θ)) = (κ θ).prod (Measure.dirac θ) := by
  symm; refine Measure.prod_eq fun A B hA hB ↦ ?_
  rw [diracSemidirectProb_def, semidirectProb_apply_prod _ _ hA hB, diracProb_toMeasure,
    ← lintegral_indicator hB, lintegral_dirac' θ ((Kernel.measurable_coe κ hA).indicator hB)]
  by_cases hθ : θ ∈ B <;> simp [hθ, Measure.dirac_apply' θ hB]

theorem diracSemidirectProb_apply_prod (θ : Θ) (κ : Kernel Θ Y) [IsMarkovKernel κ]
    (A : Set Y) (B : Set Θ) :
    (diracSemidirectProb θ κ : Measure (Y × Θ)) (A ×ˢ B) = κ θ A * Measure.dirac θ B := by
  rw [diracSemidirectProb_toMeasure, Measure.prod_prod]

theorem diracSemidirectProb_congr {θ : Θ} {κ₁ κ₂ : Kernel Θ Y} [IsMarkovKernel κ₁]
    [IsMarkovKernel κ₂] (h : κ₁ θ = κ₂ θ) :
    diracSemidirectProb θ κ₁ = diracSemidirectProb θ κ₂ := by
  apply ProbabilityMeasure.toMeasure_injective
  rw [diracSemidirectProb_toMeasure, diracSemidirectProb_toMeasure, h]

/-- At any parameter atom `θ` of positive mass under `μ`, the conditional probability of
`semidirectProb μ κ` given `θ` recovers `κ θ`. -/
theorem condProbTheta_semidirectProb_of_ne_zero [Countable Θ] [MeasurableSingletonClass Θ]
    [Nonempty Y] {μ : ProbabilityMeasure Θ} (κ : Kernel Θ Y) [IsMarkovKernel κ] {θ : Θ}
    (hθ : (μ : Measure Θ) {θ} ≠ 0) :
    condProbTheta (semidirectProb μ κ) θ = ⟨κ θ, inferInstance⟩ := by
  apply ProbabilityMeasure.toMeasure_injective
  have hswap : ((semidirectProb μ κ : Measure (Y × Θ)).map Prod.swap) = (μ : Measure Θ) ⊗ₘ κ := by
    rw [semidirectProb_toMeasure, Measure.map_map measurable_swap measurable_swap]; simp
  have hμ : ((μ : Measure Θ) ⊗ₘ κ).fst = (μ : Measure Θ) := by
    rw [← hswap, fst_map_swap_eq_snd, ← marginalTheta_toMeasure, marginalTheta_semidirectProb]
  have hfst : (((μ : Measure Θ) ⊗ₘ κ).fst) {θ} ≠ 0 := by rwa [hμ]
  have : ((μ : Measure Θ) ⊗ₘ κ).IsCondKernel κ := ⟨by rw [hμ]⟩
  rw [condProbTheta_toMeasure, condKernelTheta_def, hswap,
    ← Measure.eq_countableCondKernel_of_ne_zero ((μ : Measure Θ) ⊗ₘ κ) κ hfst,
    ProbabilityMeasure.coe_mk]

theorem condKernelTheta_semidirectProb_of_ne_zero [Countable Θ] [MeasurableSingletonClass Θ]
    [Nonempty Y] {μ : ProbabilityMeasure Θ} (κ : Kernel Θ Y) [IsMarkovKernel κ] {θ : Θ}
    (hθ : (μ : Measure Θ) {θ} ≠ 0) : condKernelTheta (semidirectProb μ κ) θ = κ θ :=
  congrArg ProbabilityMeasure.toMeasure (condProbTheta_semidirectProb_of_ne_zero κ hθ)

@[simp, grind =] theorem condProbTheta_diracSemidirectProb [Countable Θ]
    [MeasurableSingletonClass Θ] [Nonempty Y] (θ : Θ) (κ : Kernel Θ Y) [IsMarkovKernel κ] :
    condProbTheta (diracSemidirectProb θ κ) θ = ⟨κ θ, inferInstance⟩ :=
  condProbTheta_semidirectProb_of_ne_zero κ (by simp)

@[simp, grind =] theorem condKernelTheta_diracSemidirectProb [Countable Θ]
    [MeasurableSingletonClass Θ] [Nonempty Y] (θ : Θ) (κ : Kernel Θ Y) [IsMarkovKernel κ] :
    condKernelTheta (diracSemidirectProb θ κ) θ = κ θ :=
  congrArg ProbabilityMeasure.toMeasure (condProbTheta_diracSemidirectProb θ κ)

@[simp, grind =] theorem diracSemidirectProb_condKernelTheta_self [Countable Θ]
    [MeasurableSingletonClass Θ] [Nonempty Y] (θ : Θ) (κ : Kernel Θ Y) [IsMarkovKernel κ] :
    diracSemidirectProb θ (condKernelTheta (diracSemidirectProb θ κ)) = diracSemidirectProb θ κ :=
  diracSemidirectProb_congr (condKernelTheta_diracSemidirectProb θ κ)

theorem diracSemidirectProb_condKernelTheta_semidirectProb_of_ne_zero [Countable Θ]
    [MeasurableSingletonClass Θ] [Nonempty Y] {μ : ProbabilityMeasure Θ} (κ : Kernel Θ Y)
    [IsMarkovKernel κ] {θ : Θ} (hθ : (μ : Measure Θ) {θ} ≠ 0) :
    diracSemidirectProb θ (condKernelTheta (semidirectProb μ κ)) = diracSemidirectProb θ κ :=
  diracSemidirectProb_congr (condKernelTheta_semidirectProb_of_ne_zero κ hθ)

/-- Bochner integral against `semidirectProb μ κ` iterated over `Θ` and `Y`. -/
theorem integral_semidirectProb (μ : ProbabilityMeasure Θ) (κ : Kernel Θ Y) [IsMarkovKernel κ]
    {f : Y × Θ → ℝ} (hf : Integrable f (semidirectProb μ κ : Measure (Y × Θ))) :
    ∫ p, f p ∂(semidirectProb μ κ : Measure (Y × Θ)) =
      ∫ θ, ∫ y, f (y, θ) ∂(κ θ) ∂(μ : Measure Θ) := by
  have hswap_eq : (semidirectProb μ κ : Measure (Y × Θ)) =
      ((μ : Measure Θ) ⊗ₘ κ).map MeasurableEquiv.prodComm := semidirectProb_toMeasure μ κ
  have hf' : Integrable (fun p : Θ × Y ↦ f (MeasurableEquiv.prodComm p)) ((μ : Measure Θ) ⊗ₘ κ) :=
    (MeasureTheory.integrable_map_equiv MeasurableEquiv.prodComm f).mp (hswap_eq ▸ hf)
  rw [hswap_eq, MeasureTheory.integral_map_equiv MeasurableEquiv.prodComm f]
  exact Measure.integral_compProd hf'

/-- Bochner integral against `diracSemidirectProb θ κ` reduces to integrating at `θ` against
`κ θ`. -/
theorem integral_diracSemidirectProb [MeasurableSingletonClass Θ] (θ : Θ) (κ : Kernel Θ Y)
    [IsMarkovKernel κ] {f : Y × Θ → ℝ}
    (hf : Integrable f (diracSemidirectProb θ κ : Measure (Y × Θ))) :
    ∫ p, f p ∂(diracSemidirectProb θ κ : Measure (Y × Θ)) = ∫ y, f (y, θ) ∂(κ θ) := by
  rw [diracSemidirectProb_def] at hf ⊢
  rw [integral_semidirectProb (diracProb θ) κ hf, diracProb_toMeasure, integral_dirac]

end Disintegration

section TerminalEquiv

/-- Canonical identification `TailJointProb X Θ T T ≃ ProbabilityMeasure Θ` at the terminal
horizon `t = T`, where `TailPath X T T` is a singleton. -/
def tailZeroProbEquiv (X Θ : Type*) [MeasurableSpace X] [MeasurableSpace Θ] (T : ℕ) :
    TailJointProb X Θ T T ≃ ProbabilityMeasure Θ where
  toFun := marginalTheta
  invFun μ := ((Measure.dirac (default : TailPath X T T)).prod (μ : Measure Θ)).toProbabilityMeasure
  left_inv P := by
    ext s hs
    have hs_eq : s = Set.univ ×ˢ (Prod.mk (default : TailPath X T T) ⁻¹' s) := by
      ext ⟨xs, θ⟩; obtain rfl : xs = default := Subsingleton.elim _ _; simp
    rw [Measure.coe_toProbabilityMeasure, hs_eq, Measure.prod_prod, measure_univ, one_mul,
      marginalTheta_toMeasure, Measure.snd_apply (measurable_prodMk_left hs), ← Set.univ_prod]
  right_inv μ := by
    apply ProbabilityMeasure.toMeasure_injective
    rw [marginalTheta_toMeasure, Measure.coe_toProbabilityMeasure, Measure.snd_prod]

variable {X Θ : Type*} [MeasurableSpace X] [MeasurableSpace Θ]

@[simp, grind =] theorem tailZeroProbEquiv_apply (T : ℕ) (P : TailJointProb X Θ T T) :
    tailZeroProbEquiv X Θ T P = marginalTheta P := (rfl)

@[simp, grind =] theorem tailZeroProbEquiv_symm_toMeasure (T : ℕ) (μ : ProbabilityMeasure Θ) :
    ((tailZeroProbEquiv X Θ T).symm μ : Measure (TailPath X T T × Θ)) =
      (Measure.dirac (default : TailPath X T T)).prod (μ : Measure Θ) := (rfl)

@[simp, grind =] theorem marginalTheta_tailZeroProbEquiv_symm (T : ℕ) (μ : ProbabilityMeasure Θ) :
    marginalTheta ((tailZeroProbEquiv X Θ T).symm μ) = μ := (tailZeroProbEquiv X Θ T).right_inv μ

@[simp, grind =] theorem tailZeroProbEquiv_symm_marginalTheta (T : ℕ) (P : TailJointProb X Θ T T) :
    (tailZeroProbEquiv X Θ T).symm (marginalTheta P) = P := (tailZeroProbEquiv X Θ T).left_inv P

theorem marginalTheta_injective_terminal {T : ℕ} {P Q : TailJointProb X Θ T T}
    (h : marginalTheta P = marginalTheta Q) : P = Q := (tailZeroProbEquiv X Θ T).injective h

@[simp, grind =] theorem diracSemidirectProb_terminal_eq (T : ℕ) (θ : Θ)
    (κ : Kernel Θ (TailPath X T T)) [IsMarkovKernel κ] :
    diracSemidirectProb θ κ = (tailZeroProbEquiv X Θ T).symm (diracProb θ) :=
  marginalTheta_injective_terminal (by simp)

end TerminalEquiv

section SupportProjections

/-- Atomic support `{a | P {a} ≠ 0}` of a probability measure `P`. -/
def atomSupp {α : Type*} [MeasurableSpace α] (P : ProbabilityMeasure α) : Set α :=
  {a | (P : Measure α) {a} ≠ 0}

theorem atomSupp_def {α : Type*} [MeasurableSpace α] (P : ProbabilityMeasure α) :
    atomSupp P = {a | (P : Measure α) {a} ≠ 0} := (rfl)

@[simp, grind =] theorem mem_atomSupp_iff {α : Type*} [MeasurableSpace α]
    (P : ProbabilityMeasure α) (a : α) : a ∈ atomSupp P ↔ (P : Measure α) {a} ≠ 0 := Iff.rfl

theorem mem_atomSupp_iff_real_pos {α : Type*} [MeasurableSpace α] (P : ProbabilityMeasure α)
    (a : α) : a ∈ atomSupp P ↔ 0 < (P : Measure α).real {a} := by
  rw [mem_atomSupp_iff, Measure.real, ENNReal.toReal_pos_iff]
  exact ⟨fun h ↦ ⟨pos_iff_ne_zero.mpr h, measure_lt_top _ _⟩, fun h ↦ h.1.ne'⟩

@[simp, grind =] theorem atomSupp_diracProb {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] (a : α) : atomSupp (diracProb a) = {a} := by
  ext b; rw [mem_atomSupp_iff, diracProb_toMeasure, Measure.dirac_apply, Set.mem_singleton_iff]
  by_cases h : b = a
  · subst h; simp
  · simp [h, Ne.symm h]

@[grind =] theorem mem_atomSupp_diracSemidirectProb_iff {Y Θ : Type*} [MeasurableSpace Y]
    [MeasurableSpace Θ] [MeasurableSingletonClass Θ] (θ : Θ) (κ : Kernel Θ Y) [IsMarkovKernel κ]
    (p : Y × Θ) : p ∈ atomSupp (diracSemidirectProb θ κ) ↔ p.2 = θ ∧ κ θ {p.1} ≠ 0 := by
  rcases p with ⟨y, θ'⟩
  rw [mem_atomSupp_iff, ← Set.singleton_prod_singleton, diracSemidirectProb_toMeasure,
    Measure.prod_prod]
  by_cases hθ : θ' = θ
  · obtain rfl : θ = θ' := hθ.symm; simp
  · have h0 : Measure.dirac θ ({θ'} : Set Θ) = 0 := by
      rw [Measure.dirac_apply' θ (measurableSet_singleton θ')]
      exact Set.indicator_of_notMem (by simp [Ne.symm hθ]) _
    simp [h0, hθ]

variable {X Θ : Type*} [MeasurableSpace X] [MeasurableSpace Θ]

/-- Projection `supp_s(P)` of the atomic support of `P : TailJointProb X Θ t T` onto the stage-`s`
prefix space `TailPath X t s.val × Θ`. -/
def suppProj {t T : ℕ} (P : TailJointProb X Θ t T) (s : Set.Icc t T) :
    Set (TailPath X t s.val × Θ) :=
  (fun p : TailPath X t T × Θ ↦ (tailPrefixIoc s.2.2 p.1, p.2)) '' atomSupp P

theorem suppProj_def {t T : ℕ} (P : TailJointProb X Θ t T) (s : Set.Icc t T) :
    suppProj P s =
      (fun p : TailPath X t T × Θ ↦ (tailPrefixIoc s.2.2 p.1, p.2)) '' atomSupp P := (rfl)

/-- Multiply each component `Z s` of a conditional cost sequence by the indicator of
`suppProj P s`. -/
def restrictSeqToSupp {t T : ℕ} (P : TailJointProb X Θ t T) (Z : CondCostSeq X Θ t T) :
    CondCostSeq X Θ t T := fun s ↦ (suppProj P s).indicator (Z s)

theorem restrictSeqToSupp_def {t T : ℕ} (P : TailJointProb X Θ t T) (Z : CondCostSeq X Θ t T) :
    restrictSeqToSupp P Z = fun s ↦ (suppProj P s).indicator (Z s) := (rfl)

@[grind =] theorem restrictSeqToSupp_apply {t T : ℕ} (P : TailJointProb X Θ t T)
    (Z : CondCostSeq X Θ t T) (s : Set.Icc t T) (p : TailPath X t s.val × Θ) :
    restrictSeqToSupp P Z s p = (suppProj P s).indicator (Z s) p := (rfl)

@[simp, grind =] theorem mem_suppProj_self_iff [Countable X] [MeasurableSingletonClass Θ] {t T : ℕ}
    (ht : t ≤ T) (P : TailJointProb X Θ t T) (θ : Θ) :
    ((default : TailPath X t t), θ) ∈ suppProj P ⟨t, ⟨le_rfl, ht⟩⟩ ↔
      θ ∈ atomSupp (marginalTheta P) := by
  rw [suppProj_def]
  constructor
  · rintro ⟨⟨xs, θ'⟩, hmem, heq⟩
    obtain rfl : θ = θ' := (Prod.mk.injEq .. ▸ heq).2.symm
    rw [mem_atomSupp_iff, marginalTheta_apply P (measurableSet_singleton θ)]
    exact fun h0 ↦ hmem (measure_mono_null (fun p hp ↦ by simp [Set.mem_singleton_iff.mp hp]) h0)
  · intro hθ
    rw [mem_atomSupp_iff, marginalTheta_apply P (measurableSet_singleton θ)] at hθ
    have hcov : (Set.univ : Set (TailPath X t T)) ×ˢ ({θ} : Set Θ) =
        ⋃ xs : TailPath X t T, ({(xs, θ)} : Set (TailPath X t T × Θ)) := by
      ext ⟨xs, θ'⟩; simp [eq_comm]
    have hex : ∃ xs : TailPath X t T, (P : Measure (TailPath X t T × Θ)) {(xs, θ)} ≠ 0 := by
      by_contra hall; push Not at hall; exact hθ (hcov ▸ measure_iUnion_null hall)
    rcases hex with ⟨xs, hxs⟩
    exact ⟨(xs, θ), hxs, Prod.ext (Subsingleton.elim _ _) rfl⟩

@[simp, grind =] theorem suppProj_diracSemidirectProb_self [Countable X]
    [MeasurableSingletonClass Θ] {t T : ℕ} (ht : t ≤ T) (θ : Θ)
    (κ : Kernel Θ (TailPath X t T)) [IsMarkovKernel κ] :
    suppProj (diracSemidirectProb θ κ) ⟨t, ⟨le_rfl, ht⟩⟩ = {((default : TailPath X t t), θ)} := by
  ext ⟨u, θ'⟩; obtain rfl : u = default := Subsingleton.elim _ _
  rw [mem_suppProj_self_iff ht]; simp

theorem snd_eq_of_mem_suppProj_diracSemidirectProb [MeasurableSingletonClass Θ] {t T : ℕ} {θ : Θ}
    {κ : Kernel Θ (TailPath X t T)} [IsMarkovKernel κ] {s : Set.Icc t T}
    {p : TailPath X t s.val × Θ} (hp : p ∈ suppProj (diracSemidirectProb θ κ) s) : p.2 = θ := by
  rcases hp with ⟨q, hq, rfl⟩
  exact (mem_atomSupp_diracSemidirectProb_iff θ κ q).mp hq |>.1

@[simp, grind =] theorem restrictSeqToSupp_zero {t T : ℕ} (P : TailJointProb X Θ t T) :
    restrictSeqToSupp P 0 = 0 := funext fun _ ↦ funext fun _ ↦ by simp [restrictSeqToSupp_def]

@[simp, grind =] theorem restrictSeqToSupp_idem {t T : ℕ} (P : TailJointProb X Θ t T)
    (Z : CondCostSeq X Θ t T) :
    restrictSeqToSupp P (restrictSeqToSupp P Z) = restrictSeqToSupp P Z := by
  funext s p; by_cases hp : p ∈ suppProj P s <;> simp [restrictSeqToSupp_def, hp]

theorem restrictSeqToSupp_mono {t T : ℕ} (P : TailJointProb X Θ t T)
    {Z W : CondCostSeq X Θ t T} (hZW : Z ≤ W) : restrictSeqToSupp P Z ≤ restrictSeqToSupp P W :=
  fun s p ↦ by by_cases hp : p ∈ suppProj P s <;> simp [restrictSeqToSupp_def, hp, hZW s p]

theorem restrictSeqToSupp_eq_of_eq_on_suppProj {t T : ℕ} {P : TailJointProb X Θ t T}
    {Z W : CondCostSeq X Θ t T} (h : ∀ s : Set.Icc t T, Set.EqOn (Z s) (W s) (suppProj P s)) :
    restrictSeqToSupp P Z = restrictSeqToSupp P W := funext fun s ↦ Set.indicator_congr (h s)

theorem restrictSeqToSupp_diracSemidirectProb_congr_theta [MeasurableSingletonClass Θ] {t T : ℕ}
    (θ : Θ) (κ : Kernel Θ (TailPath X t T)) [IsMarkovKernel κ] {Z W : CondCostSeq X Θ t T}
    (h : ∀ (s : Set.Icc t T) (xs : TailPath X t s.val), Z s (xs, θ) = W s (xs, θ)) :
    restrictSeqToSupp (diracSemidirectProb θ κ) Z =
      restrictSeqToSupp (diracSemidirectProb θ κ) W :=
  restrictSeqToSupp_eq_of_eq_on_suppProj fun s ⟨xs, θ'⟩ hp ↦
    (show θ' = θ from snd_eq_of_mem_suppProj_diracSemidirectProb hp) ▸ h s xs

@[simp, grind =] theorem restrictSeqToSupp_liftInitCost [Countable X] [MeasurableSingletonClass Θ]
    {t T : ℕ} (ht : t ≤ T) (P : TailJointProb X Θ t T) (U : Θ → ℝ) :
    restrictSeqToSupp P (liftInitCost t T U) =
      liftInitCost t T ((atomSupp (marginalTheta P)).indicator U) := by
  funext s ⟨xs, θ⟩
  by_cases hs : s.val = t
  · have hse : s = ⟨t, Set.mem_Icc.mpr ⟨le_rfl, ht⟩⟩ := Subtype.ext hs
    subst hse; obtain rfl : xs = default := Subsingleton.elim _ _
    rw [restrictSeqToSupp_apply, liftInitCost_apply_self ht]
    by_cases hθ : θ ∈ atomSupp (marginalTheta P)
    · rw [Set.indicator_of_mem ((mem_suppProj_self_iff ht P θ).mpr hθ),
        liftInitCost_apply_self ht, Set.indicator_of_mem hθ]
    · rw [Set.indicator_of_notMem (mt (mem_suppProj_self_iff ht P θ).mp hθ),
        Set.indicator_of_notMem hθ]
  · simp [restrictSeqToSupp_def, hs]

end SupportProjections

section FirstStepAndSliceProb

private theorem isProbabilityMeasure_inv_smul_restrict {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] {s : Set α} (hs : μ s ≠ 0) :
    IsProbabilityMeasure ((μ s)⁻¹ • μ.restrict s) :=
  ⟨by rw [smul_apply, Measure.restrict_apply .univ, Set.univ_inter, smul_eq_mul,
        ENNReal.inv_mul_cancel hs (measure_ne_top μ s)]⟩

variable {X Θ : Type*} [MeasurableSpace X] [MeasurableSpace Θ] [Nonempty X]

/-- First-step conditional state probability measure `P_{t+1,t+1 | θ}` on `X`, obtained as the
pushforward of `condProbTheta P θ` along `headIoc ht : TailPath X t T → X`. -/
def firstStepCondProb [Countable Θ] [MeasurableSingletonClass Θ] {t T : ℕ} (ht : t < T)
    (P : TailJointProb X Θ t T) (θ : Θ) : ProbabilityMeasure X :=
  ⟨(condProbTheta P θ : Measure (TailPath X t T)).map (headIoc ht), inferInstance⟩

theorem firstStepCondProb_def [Countable Θ] [MeasurableSingletonClass Θ] {t T : ℕ} (ht : t < T)
    (P : TailJointProb X Θ t T) (θ : Θ) : firstStepCondProb ht P θ =
      ⟨(condProbTheta P θ : Measure (TailPath X t T)).map (headIoc ht), inferInstance⟩ := (rfl)

theorem firstStepCondProb_toMeasure [Countable Θ] [MeasurableSingletonClass Θ] {t T : ℕ}
    (ht : t < T) (P : TailJointProb X Θ t T) (θ : Θ) :
    (firstStepCondProb ht P θ : Measure X) =
      (condProbTheta P θ : Measure (TailPath X t T)).map (headIoc ht) := (rfl)

theorem firstStepCondProb_apply [Countable Θ] [MeasurableSingletonClass Θ] {t T : ℕ} (ht : t < T)
    (P : TailJointProb X Θ t T) (θ : Θ) {B : Set X} (hB : MeasurableSet B) :
    (firstStepCondProb ht P θ : Measure X) B =
      (condProbTheta P θ : Measure (TailPath X t T)) {xs | headIoc ht xs ∈ B} := by
  rw [firstStepCondProb_toMeasure, Measure.map_apply (measurable_headIoc ht) hB]; rfl

@[simp, grind =] theorem firstStepCondProb_apply_singleton [MeasurableSingletonClass X]
    [Countable Θ] [MeasurableSingletonClass Θ] {t T : ℕ} (ht : t < T) (P : TailJointProb X Θ t T)
    (θ : Θ) (x : X) : (firstStepCondProb ht P θ : Measure X) {x} =
      (condProbTheta P θ : Measure (TailPath X t T)) {xs | headIoc ht xs = x} :=
  firstStepCondProb_apply ht P θ (measurableSet_singleton x)

theorem firstStepCondProb_semidirectProb_of_ne_zero [Countable Θ] [MeasurableSingletonClass Θ]
    {t T : ℕ} (ht : t < T) {μ : ProbabilityMeasure Θ} (κ : Kernel Θ (TailPath X t T))
    [IsMarkovKernel κ] {θ : Θ} (hθ : (μ : Measure Θ) {θ} ≠ 0) :
    firstStepCondProb ht (semidirectProb μ κ) θ = ⟨(κ θ).map (headIoc ht), inferInstance⟩ := by
  apply ProbabilityMeasure.toMeasure_injective
  rw [firstStepCondProb_toMeasure, condProbTheta_toMeasure,
    condKernelTheta_semidirectProb_of_ne_zero κ hθ, ProbabilityMeasure.coe_mk]

@[simp, grind =] theorem firstStepCondProb_diracSemidirectProb [Countable Θ]
    [MeasurableSingletonClass Θ] {t T : ℕ} (ht : t < T) (θ : Θ) (κ : Kernel Θ (TailPath X t T))
    [IsMarkovKernel κ] :
    firstStepCondProb ht (diracSemidirectProb θ κ) θ = ⟨(κ θ).map (headIoc ht), inferInstance⟩ :=
  firstStepCondProb_semidirectProb_of_ne_zero ht κ (by simp)

/-- The first-step conditional marginal of `δ_θ ⊛ P_{· | Θ}` at `θ` agrees with `P_{t+1,t+1|θ}`. -/
@[grind =] theorem firstStepCondProb_diracSemidirectProb_condKernelTheta_self [Countable Θ]
    [MeasurableSingletonClass Θ] {t T : ℕ} (ht : t < T) (P : TailJointProb X Θ t T) (θ : Θ) :
    firstStepCondProb ht (diracSemidirectProb θ (condKernelTheta P)) θ =
      firstStepCondProb ht P θ := by rw [firstStepCondProb_diracSemidirectProb]; rfl

/-- Conditioned tail probability measure on `TailPath X (t + 1) T` given `headIoc ht = x` for a
single path probability measure `ν : ProbabilityMeasure (TailPath X t T)`, defaulting to a Dirac
mass when the fiber `{xs | headIoc ht xs = x}` has measure zero. -/
def sliceProb {t T : ℕ} (ht : t < T) (ν : ProbabilityMeasure (TailPath X t T)) (x : X) :
    ProbabilityMeasure (TailPath X (t + 1) T) :=
  if hx : (ν : Measure (TailPath X t T)) {xs | headIoc ht xs = x} = 0 then
    diracProb (Classical.arbitrary (TailPath X (t + 1) T))
  else
    @Measure.toProbabilityMeasure _ _
      ((((ν : Measure (TailPath X t T)) {xs | headIoc ht xs = x})⁻¹ •
          (ν : Measure (TailPath X t T)).restrict {xs | headIoc ht xs = x}).map tailIoc)
      (by
        have := isProbabilityMeasure_inv_smul_restrict (ν : Measure (TailPath X t T)) hx
        infer_instance)

theorem sliceProb_eq_of_eq_zero {t T : ℕ} (ht : t < T) {ν : ProbabilityMeasure (TailPath X t T)}
    {x : X} (hx : (ν : Measure (TailPath X t T)) {xs | headIoc ht xs = x} = 0) :
    sliceProb ht ν x = diracProb (Classical.arbitrary (TailPath X (t + 1) T)) := by
  rw [sliceProb, dite_eq_left hx]

theorem sliceProb_toMeasure_of_ne_zero {t T : ℕ} (ht : t < T)
    {ν : ProbabilityMeasure (TailPath X t T)} {x : X}
    (hx : (ν : Measure (TailPath X t T)) {xs | headIoc ht xs = x} ≠ 0) :
    (sliceProb ht ν x : Measure (TailPath X (t + 1) T)) =
      ((((ν : Measure (TailPath X t T)) {xs | headIoc ht xs = x})⁻¹ •
          (ν : Measure (TailPath X t T)).restrict {xs | headIoc ht xs = x}).map tailIoc) := by
  rw [sliceProb, dite_eq_right hx]; rfl

theorem sliceProb_apply_of_ne_zero {t T : ℕ} (ht : t < T)
    {ν : ProbabilityMeasure (TailPath X t T)} {x : X}
    (hx : (ν : Measure (TailPath X t T)) {xs | headIoc ht xs = x} ≠ 0)
    {A : Set (TailPath X (t + 1) T)} (hA : MeasurableSet A) :
    (sliceProb ht ν x : Measure (TailPath X (t + 1) T)) A =
      ((ν : Measure (TailPath X t T)) {xs | headIoc ht xs = x})⁻¹ *
        (ν : Measure (TailPath X t T)) (consIoc x '' A) := by
  rw [sliceProb_toMeasure_of_ne_zero ht hx, Measure.map_apply measurable_tailIoc hA, smul_apply,
    Measure.restrict_apply (measurable_tailIoc hA), smul_eq_mul, image_consIoc_eq ht x A]
  exact congrArg _ (congrArg _ (by ext xs; simp [and_comm]))

theorem mul_sliceProb_apply {t T : ℕ} (ht : t < T) (ν : ProbabilityMeasure (TailPath X t T))
    (x : X) {A : Set (TailPath X (t + 1) T)} (hA : MeasurableSet A) :
    (ν : Measure (TailPath X t T)) {xs | headIoc ht xs = x} *
        (sliceProb ht ν x : Measure (TailPath X (t + 1) T)) A =
      (ν : Measure (TailPath X t T)) (consIoc x '' A) := by
  by_cases hx : (ν : Measure (TailPath X t T)) {xs | headIoc ht xs = x} = 0
  · rw [hx, zero_mul]
    exact (measure_mono_null (image_consIoc_eq ht x A ▸ fun _ hxs ↦ hxs.1) hx).symm
  · rw [sliceProb_apply_of_ne_zero ht hx hA, ← mul_assoc,
      ENNReal.mul_inv_cancel hx (measure_ne_top _ _), one_mul]

/-- Parameter-conditioned tail slice probability measure `P̃_{t+1,T | θ}(· ‖ x)` on
`TailPath X (t + 1) T`. -/
def condSliceTailProb [Countable Θ] [MeasurableSingletonClass Θ] {t T : ℕ} (ht : t < T)
    (P : TailJointProb X Θ t T) (θ : Θ) (x : X) : ProbabilityMeasure (TailPath X (t + 1) T) :=
  sliceProb ht (condProbTheta P θ) x

theorem condSliceTailProb_def [Countable Θ] [MeasurableSingletonClass Θ] {t T : ℕ} (ht : t < T)
    (P : TailJointProb X Θ t T) (θ : Θ) (x : X) :
    condSliceTailProb ht P θ x = sliceProb ht (condProbTheta P θ) x := (rfl)

theorem mul_condSliceTailProb_apply [MeasurableSingletonClass X] [Countable Θ]
    [MeasurableSingletonClass Θ] {t T : ℕ} (ht : t < T) (P : TailJointProb X Θ t T) (θ : Θ)
    (x : X) {A : Set (TailPath X (t + 1) T)} (hA : MeasurableSet A) :
    (firstStepCondProb ht P θ : Measure X) {x} *
        (condSliceTailProb ht P θ x : Measure (TailPath X (t + 1) T)) A =
      (condProbTheta P θ : Measure (TailPath X t T)) (consIoc x '' A) := by
  rw [firstStepCondProb_apply_singleton, condSliceTailProb_def, mul_sliceProb_apply ht _ x hA]

/-- Conditioned joint tail-parameter slice probability measure `μ(· ‖ x)` on
`TailPath X (t + 1) T × Θ` given `headIoc ht = x`, defaulting on zero-mass fibers to the product
of a Dirac tail mass with `marginalTheta μ` so the parameter marginal is preserved everywhere. -/
def sliceTailProb {t T : ℕ} (ht : t < T) (μ : TailJointProb X Θ t T) (x : X) :
    TailJointProb X Θ (t + 1) T :=
  if hx : (μ : Measure (TailPath X t T × Θ)) {p | headIoc ht p.1 = x} = 0 then
    ((Measure.dirac (Classical.arbitrary (TailPath X (t + 1) T))).prod
      (marginalTheta μ : Measure Θ)).toProbabilityMeasure
  else
    @Measure.toProbabilityMeasure _ _
      ((((μ : Measure (TailPath X t T × Θ)) {p | headIoc ht p.1 = x})⁻¹ •
          (μ : Measure (TailPath X t T × Θ)).restrict {p | headIoc ht p.1 = x}).map
        fun p ↦ (tailIoc p.1, p.2))
      (by
        have := isProbabilityMeasure_inv_smul_restrict (μ : Measure (TailPath X t T × Θ)) hx
        infer_instance)

theorem sliceTailProb_toMeasure_of_eq_zero {t T : ℕ} (ht : t < T) {μ : TailJointProb X Θ t T}
    {x : X} (hx : (μ : Measure (TailPath X t T × Θ)) {p | headIoc ht p.1 = x} = 0) :
    (sliceTailProb ht μ x : Measure (TailPath X (t + 1) T × Θ)) =
      (Measure.dirac (Classical.arbitrary (TailPath X (t + 1) T))).prod
        (marginalTheta μ : Measure Θ) := by rw [sliceTailProb, dite_eq_left hx]; rfl

theorem sliceTailProb_toMeasure_of_ne_zero {t T : ℕ} (ht : t < T) {μ : TailJointProb X Θ t T}
    {x : X} (hx : (μ : Measure (TailPath X t T × Θ)) {p | headIoc ht p.1 = x} ≠ 0) :
    (sliceTailProb ht μ x : Measure (TailPath X (t + 1) T × Θ)) =
      ((((μ : Measure (TailPath X t T × Θ)) {p | headIoc ht p.1 = x})⁻¹ •
          (μ : Measure (TailPath X t T × Θ)).restrict {p | headIoc ht p.1 = x}).map
        fun p ↦ (tailIoc p.1, p.2)) := by rw [sliceTailProb, dite_eq_right hx]; rfl

/-- Exact Bayes quotient formula for `sliceTailProb ht μ x` on measurable product events `A ×ˢ B`
whenever `{p | headIoc ht p.1 = x}` has nonzero `μ`-measure. -/
theorem sliceTailProb_apply_prod_of_ne_zero {t T : ℕ} (ht : t < T) {μ : TailJointProb X Θ t T}
    {x : X} (hx : (μ : Measure (TailPath X t T × Θ)) {p | headIoc ht p.1 = x} ≠ 0)
    {A : Set (TailPath X (t + 1) T)} (hA : MeasurableSet A) {B : Set Θ} (hB : MeasurableSet B) :
    (sliceTailProb ht μ x : Measure (TailPath X (t + 1) T × Θ)) (A ×ˢ B) =
      ((μ : Measure (TailPath X t T × Θ)) {p | headIoc ht p.1 = x})⁻¹ *
        (μ : Measure (TailPath X t T × Θ)) ((consIoc x '' A) ×ˢ B) := by
  have hmap : Measurable fun p : TailPath X t T × Θ ↦ (tailIoc p.1, p.2) :=
    (measurable_tailIoc.comp measurable_fst).prodMk measurable_snd
  rw [sliceTailProb_toMeasure_of_ne_zero ht hx, Measure.map_apply hmap (hA.prod hB), smul_apply,
    Measure.restrict_apply (hmap (hA.prod hB)), smul_eq_mul, image_consIoc_eq ht x A]
  congr 2; ext ⟨xs, θ⟩
  simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_prod, Set.mem_ofPred_eq]; tauto

/-- On any `diracSemidirectProb θ κ`, `sliceTailProb ht (diracSemidirectProb θ κ) x` factors as the
product of `sliceProb ht (κ θ).toProbabilityMeasure x` on `TailPath X (t + 1) T` with
`Measure.dirac θ`. -/
theorem sliceTailProb_diracSemidirectProb_toMeasure {t T : ℕ} (ht : t < T) (θ : Θ)
    (κ : Kernel Θ (TailPath X t T)) [IsMarkovKernel κ] (x : X) :
    (sliceTailProb ht (diracSemidirectProb θ κ) x : Measure (TailPath X (t + 1) T × Θ)) =
      (sliceProb ht (κ θ).toProbabilityMeasure x : Measure (TailPath X (t + 1) T)).prod
        (Measure.dirac θ) := by
  let ν : ProbabilityMeasure (TailPath X t T) := (κ θ).toProbabilityMeasure
  have hmass : (diracSemidirectProb θ κ : Measure (TailPath X t T × Θ)) {p | headIoc ht p.1 = x} =
      (ν : Measure (TailPath X t T)) {xs | headIoc ht xs = x} := by
    rw [show ({p : TailPath X t T × Θ | headIoc ht p.1 = x}) =
        ({xs : TailPath X t T | headIoc ht xs = x}) ×ˢ (Set.univ : Set Θ) by ext ⟨_, _⟩; simp,
      diracSemidirectProb_toMeasure, Measure.prod_prod, measure_univ, mul_one]; rfl
  by_cases hx : (ν : Measure (TailPath X t T)) {xs | headIoc ht xs = x} = 0
  · rw [sliceTailProb_toMeasure_of_eq_zero ht (hmass.trans hx), sliceProb_eq_of_eq_zero ht hx,
      diracProb_toMeasure, marginalTheta_diracSemidirectProb, diracProb_toMeasure]
  · have hx' :
        (diracSemidirectProb θ κ : Measure (TailPath X t T × Θ)) {p | headIoc ht p.1 = x} ≠ 0 := by
      rwa [hmass]
    symm; refine Measure.prod_eq fun A B hA hB ↦ ?_
    rw [sliceTailProb_apply_prod_of_ne_zero ht hx' hA hB, hmass, diracSemidirectProb_toMeasure,
      Measure.prod_prod]
    change ((ν : Measure (TailPath X t T)) {xs | headIoc ht xs = x})⁻¹ *
        ((ν : Measure (TailPath X t T)) (consIoc x '' A) * Measure.dirac θ B) =
      (sliceProb ht ν x : Measure (TailPath X (t + 1) T)) A * Measure.dirac θ B
    rw [← mul_assoc, ← sliceProb_apply_of_ne_zero ht hx hA]

/-- Slicing `diracSemidirectProb θ κ` at any state `x` preserves the Dirac parameter marginal
`diracProb θ` unconditionally. -/
@[simp, grind =] theorem marginalTheta_sliceTailProb_diracSemidirectProb {t T : ℕ} (ht : t < T)
    (θ : Θ) (κ : Kernel Θ (TailPath X t T)) [IsMarkovKernel κ] (x : X) :
    marginalTheta (sliceTailProb ht (diracSemidirectProb θ κ) x) = diracProb θ := by
  apply ProbabilityMeasure.toMeasure_injective
  rw [marginalTheta_toMeasure, sliceTailProb_diracSemidirectProb_toMeasure, Measure.snd_prod,
    diracProb_toMeasure]

/-- Product decomposition of the parameter-disintegrated slice probability measure
`(δ_θ ⊛ P_{· | Θ})(· ‖ x)` into `condSliceTailProb ht P θ x` and `Measure.dirac θ`. -/
theorem sliceTailProb_diracSemidirectProb_eq [Countable Θ] [MeasurableSingletonClass Θ] {t T : ℕ}
    (ht : t < T) (P : TailJointProb X Θ t T) (θ : Θ) (x : X) :
    (sliceTailProb ht (diracSemidirectProb θ (condKernelTheta P)) x :
        Measure (TailPath X (t + 1) T × Θ)) =
      (condSliceTailProb ht P θ x : Measure (TailPath X (t + 1) T)).prod (Measure.dirac θ) :=
  sliceTailProb_diracSemidirectProb_toMeasure ht θ (condKernelTheta P) x

/-- Exact atomic-support characterization of
`sliceTailProb ht (diracSemidirectProb θ (condKernelTheta P)) x` whenever `θ` is in the parameter
support of `P` and `x` is in the first-step conditional support given `θ`. -/
theorem mem_atomSupp_sliceTailProb_diracSemidirectProb_iff [MeasurableSingletonClass X]
    [Countable Θ] [MeasurableSingletonClass Θ] {t T : ℕ} (ht : t < T) {P : TailJointProb X Θ t T}
    {θ : Θ} {x : X} (hθ : θ ∈ atomSupp (marginalTheta P))
    (hx : x ∈ atomSupp (firstStepCondProb ht P θ)) (p : TailPath X (t + 1) T × Θ) :
    p ∈ atomSupp (sliceTailProb ht (diracSemidirectProb θ (condKernelTheta P)) x) ↔
      p.2 = θ ∧ (consIoc x p.1, θ) ∈ atomSupp P := by
  rcases p with ⟨zs, θ'⟩
  rw [mem_atomSupp_iff, ← Set.singleton_prod_singleton, sliceTailProb_diracSemidirectProb_eq,
    Measure.prod_prod]
  by_cases hθ' : θ' = θ
  · obtain rfl : θ = θ' := hθ'.symm
    simp only [Measure.dirac_apply_of_mem (Set.mem_singleton θ), mul_one, true_and]
    have hx0 : (condProbTheta P θ : Measure (TailPath X t T)) {xs | headIoc ht xs = x} ≠ 0 := by
      simpa [mem_atomSupp_iff] using hx
    rw [condSliceTailProb_def, sliceProb_apply_of_ne_zero ht hx0 (measurableSet_singleton zs),
      Set.image_singleton, condProbTheta_apply_of_ne_zero hθ {consIoc x zs},
      Set.singleton_prod_singleton, ← mul_assoc]
    have hinv_ne :
        ((condProbTheta P θ : Measure (TailPath X t T)) {xs | headIoc ht xs = x})⁻¹ *
          ((marginalTheta P : Measure Θ) {θ})⁻¹ ≠ 0 :=
      mul_ne_zero (ENNReal.inv_ne_zero.mpr (measure_ne_top _ _))
        (ENNReal.inv_ne_zero.mpr (measure_ne_top _ _))
    exact ⟨fun h ↦ right_ne_zero_of_mul h, fun h ↦ mul_ne_zero hinv_ne h⟩
  · have h0 : Measure.dirac θ ({θ'} : Set Θ) = 0 := by
      rw [Measure.dirac_apply' θ (measurableSet_singleton θ')]
      exact Set.indicator_of_notMem (by simp [Ne.symm hθ']) _
    simp [h0, hθ']

/-- Exact stage-`s` support-projection characterization of
`sliceTailProb ht (diracSemidirectProb θ (condKernelTheta P)) x`: for
`θ ∈ atomSupp (marginalTheta P)` and `x ∈ atomSupp (firstStepCondProb ht P θ)`, a pair `(ys, θ')`
lies in `suppProj` of the sliced measure iff `θ' = θ` and `(consIoc x ys, θ)` lies in
`suppProj P`. -/
theorem mem_suppProj_sliceTailProb_diracSemidirectProb_iff [MeasurableSingletonClass X]
    [Countable Θ] [MeasurableSingletonClass Θ] {t T : ℕ} (ht : t < T) {P : TailJointProb X Θ t T}
    {θ : Θ} {x : X} (hθ : θ ∈ atomSupp (marginalTheta P))
    (hx : x ∈ atomSupp (firstStepCondProb ht P θ)) (s : Set.Icc (t + 1) T)
    (p : TailPath X (t + 1) s.val × Θ) :
    p ∈ suppProj (sliceTailProb ht (diracSemidirectProb θ (condKernelTheta P)) x) s ↔
      p.2 = θ ∧
        (consIoc x p.1, θ) ∈ suppProj P ⟨s.val, ⟨(Nat.le_succ t).trans s.2.1, s.2.2⟩⟩ := by
  rcases p with ⟨ys, θ'⟩
  rw [suppProj_def, suppProj_def]
  constructor
  · rintro ⟨⟨zs, θ₁⟩, hmem, heq⟩
    obtain ⟨rfl, rfl⟩ : tailPrefixIoc s.2.2 zs = ys ∧ θ₁ = θ' := Prod.mk.injEq .. ▸ heq
    obtain ⟨hθeq, hP⟩ :=
      (mem_atomSupp_sliceTailProb_diracSemidirectProb_iff ht hθ hx (zs, θ₁)).mp hmem
    obtain rfl : θ = θ₁ := hθeq.symm
    exact ⟨rfl, ⟨(consIoc x zs, θ), hP, by simp [tailPrefixIoc_consIoc]⟩⟩
  · rintro ⟨hθeq, ⟨⟨xs, θ₁⟩, hP, heq⟩⟩
    obtain rfl : θ = θ' := hθeq.symm
    obtain ⟨hpref, hθ₁⟩ : tailPrefixIoc s.2.2 xs = consIoc x ys ∧ θ₁ = θ := Prod.mk.injEq .. ▸ heq
    obtain rfl : θ = θ₁ := hθ₁.symm
    have hhead : headIoc ht xs = x := by
      simpa [headIoc_tailPrefixIoc, headIoc_consIoc] using congrArg (headIoc s.2.1) hpref
    have htail : tailPrefixIoc s.2.2 (tailIoc xs) = ys := by
      simpa [tailIoc_tailPrefixIoc, tailIoc_consIoc] using congrArg tailIoc hpref
    refine ⟨(tailIoc xs, θ), ?_, Prod.ext htail rfl⟩
    rw [mem_atomSupp_sliceTailProb_diracSemidirectProb_iff ht hθ hx]
    exact ⟨rfl, by rwa [← hhead, consIoc_headIoc_tailIoc ht xs]⟩

/-- Support-restriction compatibility under slicing: on active `(θ, x)` fibers, slicing
`restrictSeqToSupp P Z` and restricting to the support of the sliced measure agrees with slicing
`Z` directly and restricting to the support of the sliced measure. -/
theorem restrictSeqToSupp_sliceCostSeq_restrictSeqToSupp [MeasurableSingletonClass X]
    [Countable Θ] [MeasurableSingletonClass Θ] {t T : ℕ} (ht : t < T) {P : TailJointProb X Θ t T}
    {θ : Θ} {x : X} (hθ : θ ∈ atomSupp (marginalTheta P))
    (hx : x ∈ atomSupp (firstStepCondProb ht P θ)) (Z : CondCostSeq X Θ t T) :
    restrictSeqToSupp (sliceTailProb ht (diracSemidirectProb θ (condKernelTheta P)) x)
        (sliceCostSeq (restrictSeqToSupp P Z) x) =
      restrictSeqToSupp (sliceTailProb ht (diracSemidirectProb θ (condKernelTheta P)) x)
        (sliceCostSeq Z x) := by
  refine restrictSeqToSupp_eq_of_eq_on_suppProj fun s ⟨ys, θ'⟩ hp ↦ ?_
  obtain ⟨hθeq, hp'⟩ :=
    (mem_suppProj_sliceTailProb_diracSemidirectProb_iff ht hθ hx s (ys, θ')).mp hp
  obtain rfl : θ = θ' := hθeq.symm
  simp [sliceCostSeq_def, restrictSeqToSupp_def, Set.indicator_of_mem hp']

end FirstStepAndSliceProb

end Papers.arxiv_2206_09235
