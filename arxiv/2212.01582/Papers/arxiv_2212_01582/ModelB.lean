module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Tiskin, "The Chv\'atal-Sankoff
   problem: Understanding random string comparison through stochastic processes",
   arXiv:2212.01582, https://arxiv.org/abs/2212.01582. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2212_01582.ScalingLimits
public import Mathlib.Probability.Independence.Conditional
public import Mathlib.Probability.Kernel.Defs
public import Mathlib.Probability.Kernel.Composition.MeasureComp
public import Mathlib.Probability.Kernel.Composition.CompMap

import Mathlib.Analysis.Real.Sqrt
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import Mathlib.Probability.ProductMeasure
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Generalized Model B, Alternating and AB Sequences, and the Arratia–Steele Conjecture

Formalizes Section 7 of Alexander Tiskin's *The Chvátal–Sankoff problem: Understanding random
string comparison through stochastic processes* (`arXiv:2212.01582`, lines 881–1121) under
standard Lean axioms:

- **Exclusive dependence**: formalization of `DependsExclusively` via
  `ProbabilityTheory.CondIndepFun` and proof that under the generalized Model $B$ cell kernel
  `ν ⊗ₘ modelBCellsKernel`, cell $m$ depends exclusively on its entry site pair $\{2m - 1, 2m\}$.
- **Generalized Model $B$ & pseudo-rate invariance**: entry-conditioned cell-type rates
  $p_0, p_1, p_2, p_3 \in [0, 1]$, duality symmetry $p_0 = p_3$, infinite cell-array and
  diagonal half-step / full-step Markov kernels (`modelBCellsKernel`, `modelBCellsOddKernel`,
  `modelBHalfEvenKernel`, `modelBHalfOddKernel`, `modelBDiagStepKernel`), and invariance of cell
  exit distributions, Markov kernels, and cell flux under varying pseudo-rates $(p_0, p_1, p_3)$.
- **Alternating sequences & Proposition 3**: `IsAlternatingSeq` (`def-alt`), invariance under
  arbitrary parity-preserving or parity-exchanging shifts and reversals (`shiftParityConfig`,
  `revParityConfig`), marginal site probabilities Eq. (2) (`eq-u`), and Proposition 3
  ($\bar{f}^X = 2u$, $f^X = 1 - 2u$) on general stationary probability spaces and on Model $B$.
- **AB sequences, Theorem 1 (`th-b-inv`), and $B(1/2)$**: `IsABSeq` (`def-ab`), canonical product
  measure `abMeasure u`, characterization of `IsABSeq` as `abMeasure`, exact time-invariance
  equivalence for half-steps and diagonal steps with Eq. (3)
  (`eq-BI`: $u^2 = \bar{u}^2 \bar{p}_2$), and the Arratia–Steele $B(1/2)$ stationary solution
  $u = \sqrt{2} - 1$, $\bar{f}^{B(1/2)} = 2(\sqrt{2} - 1) \in (0.828427, 0.828428) > 0.826280$.

## Source correspondence

- `arXiv:2212.01582` (`cs-problem_jms.tex`, Section 7,
  lines 881–1121).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2212_01582

open MeasureTheory ProbabilityTheory

/-! ### Section 7.1: Exclusive dependence (`DependsExclusively`) -/

/-- A cell's type `C` **depends exclusively** on the site values `ξ|_S` under probability measure
`μ` if, conditioned on `σ(ξ|_S)`, `C` is conditionally independent of all remaining site values
`ξ|_{Sᶜ}` (`cs-problem_jms.tex:934–939`). -/
def DependsExclusively {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (ξ : Ω → SiteConfig) (C : Ω → Bool)
    (S : Set ℤ) : Prop :=
  ∃ hmS : MeasurableSpace.comap (fun ω (s : S) ↦ ξ ω s.1) inferInstance ≤ ‹MeasurableSpace Ω›,
    ProbabilityTheory.CondIndepFun
      (MeasurableSpace.comap (fun ω (s : S) ↦ ξ ω s.1) inferInstance)
      hmS C (fun ω (k : {k : ℤ // k ∉ S}) ↦ ξ ω k.1) μ

lemma dependsExclusively_def {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (ξ : Ω → SiteConfig) (C : Ω → Bool) (S : Set ℤ) :
    DependsExclusively μ ξ C S ↔
      ∃ hmS : MeasurableSpace.comap (fun ω (s : S) ↦ ξ ω s.1) inferInstance ≤
          ‹MeasurableSpace Ω›,
        ProbabilityTheory.CondIndepFun
          (MeasurableSpace.comap (fun ω (s : S) ↦ ξ ω s.1) inferInstance)
          hmS C (fun ω (k : {k : ℤ // k ∉ S}) ↦ ξ ω k.1) μ := Iff.rfl

/-- Conditional independence of `C` and an `mξ`-measurable variable `Y` given `mS ≤ mξ ≤ mΩ`
follows whenever `E[1_{C ∈ s} | mξ]` has an `mS`-strongly-measurable representative for every
measurable set `s`. -/
lemma condIndepFun_of_condExp_eq {Ω β γ : Type*} {mS mξ : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableSpace β] [MeasurableSpace γ]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (hmS : mS ≤ mξ) (hmξ : mξ ≤ mΩ)
    {C : Ω → β} (hC : Measurable C) {Y : Ω → γ} (hY : @Measurable Ω γ mξ inferInstance Y)
    (hcond : ∀ s : Set β, MeasurableSet s → ∃ g : Ω → ℝ,
      StronglyMeasurable[mS] g ∧ μ[(C ⁻¹' s).indicator (fun _ ↦ (1 : ℝ)) | mξ] =ᵐ[μ] g) :
    ProbabilityTheory.CondIndepFun mS (hmS.trans hmξ) C Y μ := by
  have hmS_Ω : mS ≤ mΩ := hmS.trans hmξ
  have hY_Ω : Measurable Y := hY.mono hmξ le_rfl
  rw [ProbabilityTheory.condIndepFun_iff_condExp_inter_preimage_eq_mul hC hY_Ω]
  intro s t hs ht
  obtain ⟨g, hg_sm, hg_ae⟩ := hcond s hs
  let f : Ω → ℝ := (C ⁻¹' s).indicator (fun _ ↦ (1 : ℝ))
  let h : Ω → ℝ := (Y ⁻¹' t).indicator (fun _ ↦ (1 : ℝ))
  have hf_int : Integrable f μ := (integrable_const (1 : ℝ)).indicator (hC hs)
  have hh_sm_ξ : StronglyMeasurable[mξ] h :=
    (measurable_const.indicator (ht.preimage hY)).stronglyMeasurable
  have hh_int : Integrable h μ := (integrable_const (1 : ℝ)).indicator (hY_Ω ht)
  have hg_int : Integrable g μ := integrable_condExp.congr hg_ae
  have hfh_eq : (C ⁻¹' s ∩ Y ⁻¹' t).indicator (fun _ ↦ (1 : ℝ)) = f * h := by
    ext ω; by_cases h1 : ω ∈ C ⁻¹' s <;> by_cases h2 : ω ∈ Y ⁻¹' t <;> simp [f, h, h1, h2]
  have hfh_int : Integrable (f * h) μ :=
    hfh_eq ▸ (integrable_const (1 : ℝ)).indicator ((hC hs).inter (hY_Ω ht))
  have hgh_int : Integrable (g * h) μ := by
    refine Integrable.bdd_mul (c := 1) hh_int (hg_sm.mono hmS_Ω).aestronglyMeasurable ?_
    have h0 : (0 : Ω → ℝ) ≤ᵐ[μ] μ[f | mξ] := condExp_nonneg <|
      Filter.Eventually.of_forall fun ω ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω
    have h1 : μ[f | mξ] ≤ᵐ[μ] (fun _ ↦ (1 : ℝ)) :=
      (condExp_mono hf_int (integrable_const 1) <| Filter.Eventually.of_forall fun ω ↦ by
        by_cases hω : ω ∈ C ⁻¹' s <;> simp [f, hω]).trans_eq (condExp_const hmξ 1).eventuallyEq
    filter_upwards [hg_ae, h0, h1] with ω hω hω0 hω1
    rw [← hω, Real.norm_of_nonneg hω0]; exact hω1
  have hcond_f : μ[f | mS] =ᵐ[μ] g := by
    have hc : μ[μ[f | mξ] | mS] =ᵐ[μ] μ[g | mS] := condExp_congr_ae hg_ae
    rw [condExp_of_stronglyMeasurable hmS_Ω hg_sm hg_int] at hc
    exact (condExp_condExp_of_le (f := f) (μ := μ) hmS hmξ).symm.trans hc
  have hmul_ξ : μ[f * h | mξ] =ᵐ[μ] g * h := by
    filter_upwards [condExp_mul_of_stronglyMeasurable_right hh_sm_ξ hfh_int hf_int, hg_ae]
    intro ω h1 h2; simp only [Pi.mul_apply] at h1 ⊢; rw [h1, h2]
  have hcond_fh : μ[f * h | mS] =ᵐ[μ] g * μ[h | mS] :=
    (condExp_condExp_of_le (f := f * h) (μ := μ) hmS hmξ).symm.trans
      ((condExp_congr_ae hmul_ξ (m := mS)).trans
        (condExp_mul_of_stronglyMeasurable_left hg_sm hgh_int hh_int))
  rw [hfh_eq]; filter_upwards [hcond_fh, hcond_f]
  intro ω h1 h2; simp only [Pi.mul_apply] at h1; rw [h1, ← h2]

/-- Exclusive dependence on `S` implies conditional independence from the site restriction to any
set `T` disjoint from `S` given `ξ|_S`. -/
theorem DependsExclusively.condIndepFun_disjoint {Ω : Type*} [MeasurableSpace Ω]
    [StandardBorelSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {ξ : Ω → SiteConfig}
    {C : Ω → Bool} {S : Set ℤ} (h : DependsExclusively μ ξ C S) {T : Set ℤ} (hST : Disjoint S T) :
    ∃ hmS : MeasurableSpace.comap (fun ω (s : S) ↦ ξ ω s.1) inferInstance ≤ ‹MeasurableSpace Ω›,
      ProbabilityTheory.CondIndepFun
        (MeasurableSpace.comap (fun ω (s : S) ↦ ξ ω s.1) inferInstance)
        hmS C (fun ω (k : T) ↦ ξ ω k.1) μ := by
  obtain ⟨hmS, hci⟩ := h
  exact ⟨hmS, hci.comp measurable_id (measurable_pi_iff.mpr fun (k : T) ↦
    measurable_pi_apply (⟨k.1, Set.disjoint_left.mp hST.symm k.2⟩ : {k : ℤ // k ∉ S}))⟩

/-! ### Section 7.2: Generalized Model B, Markov kernels, and pseudo-rate invariance -/

/-- Bernoulli distribution on `Bool` parameterized by `p ∈ [0, 1]`. -/
noncomputable def bernoulliBoolMeasure_of_Icc (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    Measure Bool :=
  bernoulliBoolMeasure ⟨p, hp.1⟩ (NNReal.coe_le_coe.mp hp.2)

lemma bernoulliBoolMeasure_of_Icc_def (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    bernoulliBoolMeasure_of_Icc p hp =
      bernoulliBoolMeasure ⟨p, hp.1⟩ (NNReal.coe_le_coe.mp hp.2) := by rfl

instance instIsProbabilityMeasure_bernoulliBoolMeasure_of_Icc (p : ℝ)
    (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    IsProbabilityMeasure (bernoulliBoolMeasure_of_Icc p hp) := by
  rw [bernoulliBoolMeasure_of_Icc_def]; exact instIsProbabilityMeasure_bernoulliBoolMeasure _ _

@[simp, grind =] lemma bernoulliBoolMeasure_of_Icc_singleton_true (p : ℝ)
    (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    bernoulliBoolMeasure_of_Icc p hp {true} = ENNReal.ofReal p := by
  rw [bernoulliBoolMeasure_of_Icc_def]
  exact (bernoulliBoolMeasure_singleton_true _ _).trans (ENNReal.ofReal_eq_coe_nnreal hp.1).symm

@[simp, grind =] lemma bernoulliBoolMeasure_of_Icc_singleton_false (p : ℝ)
    (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    bernoulliBoolMeasure_of_Icc p hp {false} = ENNReal.ofReal (probCompl p) := by
  rw [bernoulliBoolMeasure_of_Icc_def]
  refine (bernoulliBoolMeasure_singleton_false ⟨p, hp.1⟩ (NNReal.coe_le_coe.mp hp.2)).trans ?_
  rw [probCompl_def, ← ENNReal.ofReal_coe_nnreal]
  exact congrArg ENNReal.ofReal (NNReal.coe_sub (NNReal.coe_le_coe.mp hp.2))

@[simp, grind =] lemma bernoulliBoolMeasure_of_Icc_real_singleton_true (p : ℝ)
    (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    (bernoulliBoolMeasure_of_Icc p hp).real {true} = p := by
  rw [Measure.real_def, bernoulliBoolMeasure_of_Icc_singleton_true, ENNReal.toReal_ofReal hp.1]

@[simp, grind =] lemma bernoulliBoolMeasure_of_Icc_real_singleton_false (p : ℝ)
    (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    (bernoulliBoolMeasure_of_Icc p hp).real {false} = probCompl p := by
  rw [Measure.real_def, bernoulliBoolMeasure_of_Icc_singleton_false,
    ENNReal.toReal_ofReal (probCompl_nonneg hp.2)]

lemma map_not_bernoulliBoolMeasure_of_Icc (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    (bernoulliBoolMeasure_of_Icc p hp).map Bool.not =
      bernoulliBoolMeasure_of_Icc (probCompl p) (probCompl_mem_Icc hp) := by
  refine Measure.ext_of_singleton fun b ↦ ?_
  rw [Measure.map_apply (measurable_of_finite Bool.not) (measurableSet_singleton b)]
  cases b
  · rw [show Bool.not ⁻¹' {false} = ({true} : Set Bool) by ext x; cases x <;> simp]; simp
  · rw [show Bool.not ⁻¹' {true} = ({false} : Set Bool) by ext x; cases x <;> simp]; simp

/-- Conditional mismatch probability $p_{\mathrm{LT}} \in \{p_0, p_1, p_2, p_3\}$ of a Model $B$
cell given entry pair `(L, T)` (`cs-problem_jms.tex:945–955`). -/
def modelBCellRate (p₀ p₁ p₂ p₃ : ℝ) : Bool → Bool → ℝ
  | false, false => p₀
  | false, true => p₁
  | true, false => p₂
  | true, true => p₃

lemma modelBCellRate_def (p₀ p₁ p₂ p₃ : ℝ) (L T : Bool) :
    modelBCellRate p₀ p₁ p₂ p₃ L T = match L, T with
      | false, false => p₀ | false, true => p₁ | true, false => p₂ | true, true => p₃ := by
  cases L <;> cases T <;> rfl

@[simp, grind =] lemma modelBCellRate_false_false (p₀ p₁ p₂ p₃ : ℝ) :
    modelBCellRate p₀ p₁ p₂ p₃ false false = p₀ := by rfl

@[simp, grind =] lemma modelBCellRate_false_true (p₀ p₁ p₂ p₃ : ℝ) :
    modelBCellRate p₀ p₁ p₂ p₃ false true = p₁ := by rfl

@[simp, grind =] lemma modelBCellRate_true_false (p₀ p₁ p₂ p₃ : ℝ) :
    modelBCellRate p₀ p₁ p₂ p₃ true false = p₂ := by rfl

@[simp, grind =] lemma modelBCellRate_true_true (p₀ p₁ p₂ p₃ : ℝ) :
    modelBCellRate p₀ p₁ p₂ p₃ true true = p₃ := by rfl

lemma modelBCellRate_mem_Icc {p₀ p₁ p₂ p₃ : ℝ} (h₀ : p₀ ∈ Set.Icc (0 : ℝ) 1)
    (h₁ : p₁ ∈ Set.Icc (0 : ℝ) 1) (h₂ : p₂ ∈ Set.Icc (0 : ℝ) 1) (h₃ : p₃ ∈ Set.Icc (0 : ℝ) 1)
    (L T : Bool) : modelBCellRate p₀ p₁ p₂ p₃ L T ∈ Set.Icc (0 : ℝ) 1 := by
  cases L <;> cases T <;> assumption

/-- Duality symmetry of generalized Model $B$ cell rates when $p_3 = p_0$
(`cs-problem_jms.tex:941, 947–957`). -/
theorem modelBCellRate_dual (p₀ p₁ p₂ : ℝ) (L T : Bool) :
    modelBCellRate p₀ p₁ p₂ p₀ (!T) (!L) = modelBCellRate p₀ p₁ p₂ p₀ L T := by
  cases L <;> cases T <;> rfl

/-- Constant rates recover the original ungeneralized Model $B(p)$. -/
theorem modelBCellRate_const (p : ℝ) (L T : Bool) : modelBCellRate p p p p L T = p := by
  cases L <;> cases T <;> rfl

/-- Single-cell conditional law on cell type `Bool` given entry pair `(L, T)` in generalized
Model $B$. -/
noncomputable def modelBCellMeasure (p₀ p₁ p₂ p₃ : ℝ) (h₀ : p₀ ∈ Set.Icc (0 : ℝ) 1)
    (h₁ : p₁ ∈ Set.Icc (0 : ℝ) 1) (h₂ : p₂ ∈ Set.Icc (0 : ℝ) 1) (h₃ : p₃ ∈ Set.Icc (0 : ℝ) 1)
    (L T : Bool) : Measure Bool :=
  bernoulliBoolMeasure_of_Icc (modelBCellRate p₀ p₁ p₂ p₃ L T)
    (modelBCellRate_mem_Icc h₀ h₁ h₂ h₃ L T)

lemma modelBCellMeasure_def (p₀ p₁ p₂ p₃ : ℝ) (h₀ : p₀ ∈ Set.Icc (0 : ℝ) 1)
    (h₁ : p₁ ∈ Set.Icc (0 : ℝ) 1) (h₂ : p₂ ∈ Set.Icc (0 : ℝ) 1) (h₃ : p₃ ∈ Set.Icc (0 : ℝ) 1)
    (L T : Bool) :
    modelBCellMeasure p₀ p₁ p₂ p₃ h₀ h₁ h₂ h₃ L T =
      bernoulliBoolMeasure_of_Icc (modelBCellRate p₀ p₁ p₂ p₃ L T)
        (modelBCellRate_mem_Icc h₀ h₁ h₂ h₃ L T) := by rfl

instance instIsProbabilityMeasure_modelBCellMeasure (p₀ p₁ p₂ p₃ : ℝ)
    (h₀ : p₀ ∈ Set.Icc (0 : ℝ) 1) (h₁ : p₁ ∈ Set.Icc (0 : ℝ) 1)
    (h₂ : p₂ ∈ Set.Icc (0 : ℝ) 1) (h₃ : p₃ ∈ Set.Icc (0 : ℝ) 1) (L T : Bool) :
    IsProbabilityMeasure (modelBCellMeasure p₀ p₁ p₂ p₃ h₀ h₁ h₂ h₃ L T) := by
  rw [modelBCellMeasure_def]; infer_instance

@[simp, grind =] lemma modelBCellMeasure_singleton_true (p₀ p₁ p₂ p₃ : ℝ)
    (h₀ : p₀ ∈ Set.Icc (0 : ℝ) 1) (h₁ : p₁ ∈ Set.Icc (0 : ℝ) 1)
    (h₂ : p₂ ∈ Set.Icc (0 : ℝ) 1) (h₃ : p₃ ∈ Set.Icc (0 : ℝ) 1) (L T : Bool) :
    modelBCellMeasure p₀ p₁ p₂ p₃ h₀ h₁ h₂ h₃ L T {true} =
      ENNReal.ofReal (modelBCellRate p₀ p₁ p₂ p₃ L T) := by
  rw [modelBCellMeasure_def, bernoulliBoolMeasure_of_Icc_singleton_true]

@[simp, grind =] lemma modelBCellMeasure_singleton_false (p₀ p₁ p₂ p₃ : ℝ)
    (h₀ : p₀ ∈ Set.Icc (0 : ℝ) 1) (h₁ : p₁ ∈ Set.Icc (0 : ℝ) 1)
    (h₂ : p₂ ∈ Set.Icc (0 : ℝ) 1) (h₃ : p₃ ∈ Set.Icc (0 : ℝ) 1) (L T : Bool) :
    modelBCellMeasure p₀ p₁ p₂ p₃ h₀ h₁ h₂ h₃ L T {false} =
      ENNReal.ofReal (probCompl (modelBCellRate p₀ p₁ p₂ p₃ L T)) := by
  rw [modelBCellMeasure_def, bernoulliBoolMeasure_of_Icc_singleton_false]

/-- Single-cell exit distribution on `(bottomExit, rightExit) : Bool × Bool` induced by pushing
`modelBCellMeasure` along `c ↦ cellStep c L T`. -/
noncomputable def modelBExitMeasure (p₀ p₁ p₂ p₃ : ℝ) (h₀ : p₀ ∈ Set.Icc (0 : ℝ) 1)
    (h₁ : p₁ ∈ Set.Icc (0 : ℝ) 1) (h₂ : p₂ ∈ Set.Icc (0 : ℝ) 1) (h₃ : p₃ ∈ Set.Icc (0 : ℝ) 1)
    (L T : Bool) : Measure (Bool × Bool) :=
  (modelBCellMeasure p₀ p₁ p₂ p₃ h₀ h₁ h₂ h₃ L T).map (fun c ↦ cellStep c L T)

lemma modelBExitMeasure_def (p₀ p₁ p₂ p₃ : ℝ) (h₀ : p₀ ∈ Set.Icc (0 : ℝ) 1)
    (h₁ : p₁ ∈ Set.Icc (0 : ℝ) 1) (h₂ : p₂ ∈ Set.Icc (0 : ℝ) 1) (h₃ : p₃ ∈ Set.Icc (0 : ℝ) 1)
    (L T : Bool) :
    modelBExitMeasure p₀ p₁ p₂ p₃ h₀ h₁ h₂ h₃ L T =
      (modelBCellMeasure p₀ p₁ p₂ p₃ h₀ h₁ h₂ h₃ L T).map (fun c ↦ cellStep c L T) := by rfl

instance instIsProbabilityMeasure_modelBExitMeasure (p₀ p₁ p₂ p₃ : ℝ)
    (h₀ : p₀ ∈ Set.Icc (0 : ℝ) 1) (h₁ : p₁ ∈ Set.Icc (0 : ℝ) 1)
    (h₂ : p₂ ∈ Set.Icc (0 : ℝ) 1) (h₃ : p₃ ∈ Set.Icc (0 : ℝ) 1) (L T : Bool) :
    IsProbabilityMeasure (modelBExitMeasure p₀ p₁ p₂ p₃ h₀ h₁ h₂ h₃ L T) := by
  rw [modelBExitMeasure_def]
  exact (Measure.isProbabilityMeasure_map_iff
    (measurable_of_finite fun c ↦ cellStep c L T).aemeasurable).mpr inferInstance

lemma modelBExitMeasure_false_false (p₀ p₁ p₂ p₃ : ℝ) (h₀ : p₀ ∈ Set.Icc (0 : ℝ) 1)
    (h₁ : p₁ ∈ Set.Icc (0 : ℝ) 1) (h₂ : p₂ ∈ Set.Icc (0 : ℝ) 1) (h₃ : p₃ ∈ Set.Icc (0 : ℝ) 1) :
    modelBExitMeasure p₀ p₁ p₂ p₃ h₀ h₁ h₂ h₃ false false = Measure.dirac (false, false) := by
  simp only [modelBExitMeasure_def, cellStep_false_false, Measure.map_const, measure_univ,
    one_smul]

lemma modelBExitMeasure_false_true (p₀ p₁ p₂ p₃ : ℝ) (h₀ : p₀ ∈ Set.Icc (0 : ℝ) 1)
    (h₁ : p₁ ∈ Set.Icc (0 : ℝ) 1) (h₂ : p₂ ∈ Set.Icc (0 : ℝ) 1) (h₃ : p₃ ∈ Set.Icc (0 : ℝ) 1) :
    modelBExitMeasure p₀ p₁ p₂ p₃ h₀ h₁ h₂ h₃ false true = Measure.dirac (false, true) := by
  simp only [modelBExitMeasure_def, cellStep_false_true, Measure.map_const, measure_univ,
    one_smul]

lemma modelBExitMeasure_true_true (p₀ p₁ p₂ p₃ : ℝ) (h₀ : p₀ ∈ Set.Icc (0 : ℝ) 1)
    (h₁ : p₁ ∈ Set.Icc (0 : ℝ) 1) (h₂ : p₂ ∈ Set.Icc (0 : ℝ) 1) (h₃ : p₃ ∈ Set.Icc (0 : ℝ) 1) :
    modelBExitMeasure p₀ p₁ p₂ p₃ h₀ h₁ h₂ h₃ true true = Measure.dirac (true, true) := by
  simp only [modelBExitMeasure_def, cellStep_true_true, Measure.map_const, measure_univ,
    one_smul]

lemma modelBExitMeasure_true_false (p₀ p₁ p₂ p₃ : ℝ) (h₀ : p₀ ∈ Set.Icc (0 : ℝ) 1)
    (h₁ : p₁ ∈ Set.Icc (0 : ℝ) 1) (h₂ : p₂ ∈ Set.Icc (0 : ℝ) 1) (h₃ : p₃ ∈ Set.Icc (0 : ℝ) 1) :
    modelBExitMeasure p₀ p₁ p₂ p₃ h₀ h₁ h₂ h₃ true false =
      ENNReal.ofReal p₂ • Measure.dirac (false, true) +
        ENNReal.ofReal (probCompl p₂) • Measure.dirac (true, false) := by
  refine Measure.ext_of_singleton fun ⟨b, r⟩ ↦ ?_
  rw [modelBExitMeasure_def,
    Measure.map_apply (measurable_of_finite _) (measurableSet_singleton _),
    show (fun c ↦ cellStep c true false) ⁻¹' {(b, r)} = if b = false ∧ r = true then {true}
      else if b = true ∧ r = false then {false} else ∅ by
      ext c; cases c <;> cases b <;> cases r <;> simp]
  cases b <;> cases r <;> simp

/-- **Pseudo-rate invariance of cell exits (`cs-problem_jms.tex:922–930, 961–968`)**:
`modelBExitMeasure` depends solely on `p₂` and is independent of `(p₀, p₁, p₃)`. -/
theorem modelBExitMeasure_eq_of_rate_eq {p₀ p₁ p₂ p₃ p₀' p₁' p₂' p₃' : ℝ}
    (h₀ : p₀ ∈ Set.Icc (0 : ℝ) 1) (h₁ : p₁ ∈ Set.Icc (0 : ℝ) 1)
    (h₂ : p₂ ∈ Set.Icc (0 : ℝ) 1) (h₃ : p₃ ∈ Set.Icc (0 : ℝ) 1)
    (h₀' : p₀' ∈ Set.Icc (0 : ℝ) 1) (h₁' : p₁' ∈ Set.Icc (0 : ℝ) 1)
    (h₂' : p₂' ∈ Set.Icc (0 : ℝ) 1) (h₃' : p₃' ∈ Set.Icc (0 : ℝ) 1)
    (hp₂ : p₂ = p₂') (L T : Bool) :
    modelBExitMeasure p₀ p₁ p₂ p₃ h₀ h₁ h₂ h₃ L T =
      modelBExitMeasure p₀' p₁' p₂' p₃' h₀' h₁' h₂' h₃' L T := by
  subst hp₂; cases L <;> cases T <;>
    simp only [modelBExitMeasure_false_false, modelBExitMeasure_false_true,
      modelBExitMeasure_true_false, modelBExitMeasure_true_true]

private lemma measurable_infinitePi_indexed {ι Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁]
    [MeasurableSpace Ω₂] (κ : ι → Ω₁ → Measure Ω₂) [∀ i ω₁, IsProbabilityMeasure (κ i ω₁)]
    (hκ : ∀ i (s : Set Ω₂), MeasurableSet s → Measurable (fun ω₁ ↦ κ i ω₁ s)) :
    Measurable (fun ω₁ ↦ Measure.infinitePi (fun i ↦ κ i ω₁)) := by
  refine Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
    generateFrom_squareCylinders.symm
    (isPiSystem_squareCylinders (fun _ ↦ MeasurableSpace.isPiSystem_measurableSet) (by simp)) ?_
  rintro S ⟨s, t, ht, rfl⟩
  simp only [Set.mem_univ_pi, Set.mem_ofPred_eq] at ht
  rw [show (fun ω₁ ↦ Measure.infinitePi (fun i ↦ κ i ω₁) ((s : Set ι).pi t)) =
      fun ω₁ ↦ ∏ i ∈ s, κ i ω₁ (t i) from
    funext fun ω₁ ↦ Measure.infinitePi_pi (fun i ↦ κ i ω₁) (fun i _ ↦ ht i)]
  exact Finset.measurable_prod s (fun i _ ↦ hκ i (t i) (ht i))

private lemma measurable_pair_coord_measure {α : Type*} [MeasurableSpace α]
    (μ : Bool → Bool → Measure α) (i j : ℤ) {s : Set α} :
    Measurable (fun ξ : SiteConfig ↦ μ (ξ i) (ξ j) s) := by
  have h : Measurable (fun ξ : SiteConfig ↦ (ξ i, ξ j)) :=
    (measurable_pi_apply i).prodMk (measurable_pi_apply j)
  exact (measurable_of_finite fun ab : Bool × Bool ↦ μ ab.1 ab.2 s).comp h

/-- Even-half-step Markov kernel assigning independent cell types on `(2 * m - 1, 2 * m)` for
each `m ∈ ℤ`. -/
noncomputable def modelBCellsKernel (p₀ p₁ p₂ p₃ : ℝ) (h₀ : p₀ ∈ Set.Icc (0 : ℝ) 1)
    (h₁ : p₁ ∈ Set.Icc (0 : ℝ) 1) (h₂ : p₂ ∈ Set.Icc (0 : ℝ) 1) (h₃ : p₃ ∈ Set.Icc (0 : ℝ) 1) :
    Kernel SiteConfig (ℤ → Bool) where
  toFun ξ := Measure.infinitePi
    (fun m : ℤ ↦ modelBCellMeasure p₀ p₁ p₂ p₃ h₀ h₁ h₂ h₃ (ξ (2 * m - 1)) (ξ (2 * m)))
  measurable' := measurable_infinitePi_indexed _ fun m _ _ ↦
    measurable_pair_coord_measure (modelBCellMeasure p₀ p₁ p₂ p₃ h₀ h₁ h₂ h₃) (2 * m - 1) (2 * m)

@[simp, grind =] lemma modelBCellsKernel_apply (p₀ p₁ p₂ p₃ : ℝ) (h₀ : p₀ ∈ Set.Icc (0 : ℝ) 1)
    (h₁ : p₁ ∈ Set.Icc (0 : ℝ) 1) (h₂ : p₂ ∈ Set.Icc (0 : ℝ) 1) (h₃ : p₃ ∈ Set.Icc (0 : ℝ) 1)
    (ξ : SiteConfig) :
    modelBCellsKernel p₀ p₁ p₂ p₃ h₀ h₁ h₂ h₃ ξ = Measure.infinitePi
      (fun m : ℤ ↦
        modelBCellMeasure p₀ p₁ p₂ p₃ h₀ h₁ h₂ h₃ (ξ (2 * m - 1)) (ξ (2 * m))) := by rfl

instance instIsMarkovKernel_modelBCellsKernel (p₀ p₁ p₂ p₃ : ℝ) (h₀ : p₀ ∈ Set.Icc (0 : ℝ) 1)
    (h₁ : p₁ ∈ Set.Icc (0 : ℝ) 1) (h₂ : p₂ ∈ Set.Icc (0 : ℝ) 1) (h₃ : p₃ ∈ Set.Icc (0 : ℝ) 1) :
    IsMarkovKernel (modelBCellsKernel p₀ p₁ p₂ p₃ h₀ h₁ h₂ h₃) :=
  ⟨fun ξ ↦ by rw [modelBCellsKernel_apply]; infer_instance⟩

/-- Odd-half-step Markov kernel assigning independent cell types on `(2 * m, 2 * m + 1)` for
each `m ∈ ℤ`. -/
noncomputable def modelBCellsOddKernel (p₀ p₁ p₂ p₃ : ℝ) (h₀ : p₀ ∈ Set.Icc (0 : ℝ) 1)
    (h₁ : p₁ ∈ Set.Icc (0 : ℝ) 1) (h₂ : p₂ ∈ Set.Icc (0 : ℝ) 1) (h₃ : p₃ ∈ Set.Icc (0 : ℝ) 1) :
    Kernel SiteConfig (ℤ → Bool) where
  toFun ξ := Measure.infinitePi
    (fun m : ℤ ↦ modelBCellMeasure p₀ p₁ p₂ p₃ h₀ h₁ h₂ h₃ (ξ (2 * m)) (ξ (2 * m + 1)))
  measurable' := measurable_infinitePi_indexed _ fun m _ _ ↦
    measurable_pair_coord_measure (modelBCellMeasure p₀ p₁ p₂ p₃ h₀ h₁ h₂ h₃) (2 * m) (2 * m + 1)

@[simp, grind =] lemma modelBCellsOddKernel_apply (p₀ p₁ p₂ p₃ : ℝ)
    (h₀ : p₀ ∈ Set.Icc (0 : ℝ) 1) (h₁ : p₁ ∈ Set.Icc (0 : ℝ) 1)
    (h₂ : p₂ ∈ Set.Icc (0 : ℝ) 1) (h₃ : p₃ ∈ Set.Icc (0 : ℝ) 1) (ξ : SiteConfig) :
    modelBCellsOddKernel p₀ p₁ p₂ p₃ h₀ h₁ h₂ h₃ ξ = Measure.infinitePi
      (fun m : ℤ ↦
        modelBCellMeasure p₀ p₁ p₂ p₃ h₀ h₁ h₂ h₃ (ξ (2 * m)) (ξ (2 * m + 1))) := by rfl

instance instIsMarkovKernel_modelBCellsOddKernel (p₀ p₁ p₂ p₃ : ℝ)
    (h₀ : p₀ ∈ Set.Icc (0 : ℝ) 1) (h₁ : p₁ ∈ Set.Icc (0 : ℝ) 1)
    (h₂ : p₂ ∈ Set.Icc (0 : ℝ) 1) (h₃ : p₃ ∈ Set.Icc (0 : ℝ) 1) :
    IsMarkovKernel (modelBCellsOddKernel p₀ p₁ p₂ p₃ h₀ h₁ h₂ h₃) :=
  ⟨fun ξ ↦ by rw [modelBCellsOddKernel_apply]; infer_instance⟩

private lemma measurable_cellStep_eval {α : Type*} [MeasurableSpace α] {c x y : α → Bool}
    (hc : Measurable c) (hx : Measurable x) (hy : Measurable y) :
    Measurable (fun a ↦ cellStep (c a) (x a) (y a)) :=
  (measurable_of_finite fun t : Bool × Bool × Bool ↦ cellStep t.1 t.2.1 t.2.2).comp
    (hc.prodMk (hx.prodMk hy))

private lemma measurable_fst_eval (k : ℤ) :
    Measurable (fun p : SiteConfig × (ℤ → Bool) ↦ p.1 k) :=
  (measurable_pi_apply k).comp measurable_fst

private lemma measurable_snd_eval (k : ℤ) :
    Measurable (fun p : SiteConfig × (ℤ → Bool) ↦ p.2 k) :=
  (measurable_pi_apply k).comp measurable_snd

private lemma measurable_halfStepEven :
    Measurable (fun p : SiteConfig × (ℤ → Bool) ↦ halfStepEven p.2 p.1) := by
  refine Measurable.of_eval fun s ↦ ?_; simp_rw [halfStepEven_def]; split_ifs
  · exact measurable_snd.comp <| measurable_cellStep_eval (measurable_snd_eval _)
      (measurable_fst_eval _) (measurable_fst_eval _)
  · exact measurable_fst.comp <| measurable_cellStep_eval (measurable_snd_eval _)
      (measurable_fst_eval _) (measurable_fst_eval _)

private lemma measurable_halfStepOdd :
    Measurable (fun p : SiteConfig × (ℤ → Bool) ↦ halfStepOdd p.2 p.1) := by
  refine Measurable.of_eval fun s ↦ ?_; simp_rw [halfStepOdd_def]; split_ifs
  · exact measurable_fst.comp <| measurable_cellStep_eval (measurable_snd_eval _)
      (measurable_fst_eval _) (measurable_fst_eval _)
  · exact measurable_snd.comp <| measurable_cellStep_eval (measurable_snd_eval _)
      (measurable_fst_eval _) (measurable_fst_eval _)

/-- Even half-step Markov kernel of generalized Model $B$ on `SiteConfig`. -/
noncomputable def modelBHalfEvenKernel (p₀ p₁ p₂ p₃ : ℝ) (h₀ : p₀ ∈ Set.Icc (0 : ℝ) 1)
    (h₁ : p₁ ∈ Set.Icc (0 : ℝ) 1) (h₂ : p₂ ∈ Set.Icc (0 : ℝ) 1) (h₃ : p₃ ∈ Set.Icc (0 : ℝ) 1) :
    Kernel SiteConfig SiteConfig :=
  (Kernel.id ×ₖ modelBCellsKernel p₀ p₁ p₂ p₃ h₀ h₁ h₂ h₃).map
    (fun p : SiteConfig × (ℤ → Bool) ↦ halfStepEven p.2 p.1)

lemma modelBHalfEvenKernel_def (p₀ p₁ p₂ p₃ : ℝ) (h₀ : p₀ ∈ Set.Icc (0 : ℝ) 1)
    (h₁ : p₁ ∈ Set.Icc (0 : ℝ) 1) (h₂ : p₂ ∈ Set.Icc (0 : ℝ) 1) (h₃ : p₃ ∈ Set.Icc (0 : ℝ) 1) :
    modelBHalfEvenKernel p₀ p₁ p₂ p₃ h₀ h₁ h₂ h₃ =
      (Kernel.id ×ₖ modelBCellsKernel p₀ p₁ p₂ p₃ h₀ h₁ h₂ h₃).map
        (fun p : SiteConfig × (ℤ → Bool) ↦ halfStepEven p.2 p.1) := by rfl

instance instIsMarkovKernel_modelBHalfEvenKernel (p₀ p₁ p₂ p₃ : ℝ)
    (h₀ : p₀ ∈ Set.Icc (0 : ℝ) 1) (h₁ : p₁ ∈ Set.Icc (0 : ℝ) 1)
    (h₂ : p₂ ∈ Set.Icc (0 : ℝ) 1) (h₃ : p₃ ∈ Set.Icc (0 : ℝ) 1) :
    IsMarkovKernel (modelBHalfEvenKernel p₀ p₁ p₂ p₃ h₀ h₁ h₂ h₃) := by
  rw [modelBHalfEvenKernel_def]; exact Kernel.IsMarkovKernel.map _ measurable_halfStepEven

lemma modelBHalfEvenKernel_apply (p₀ p₁ p₂ p₃ : ℝ) (h₀ : p₀ ∈ Set.Icc (0 : ℝ) 1)
    (h₁ : p₁ ∈ Set.Icc (0 : ℝ) 1) (h₂ : p₂ ∈ Set.Icc (0 : ℝ) 1) (h₃ : p₃ ∈ Set.Icc (0 : ℝ) 1)
    (ξ : SiteConfig) :
    modelBHalfEvenKernel p₀ p₁ p₂ p₃ h₀ h₁ h₂ h₃ ξ =
      (modelBCellsKernel p₀ p₁ p₂ p₃ h₀ h₁ h₂ h₃ ξ).map (fun c ↦ halfStepEven c ξ) := by
  rw [modelBHalfEvenKernel_def, Kernel.map_apply _ measurable_halfStepEven, Kernel.prod_apply,
    Kernel.id_apply, Measure.dirac_prod,
    Measure.map_map measurable_halfStepEven measurable_prodMk_left]; rfl

/-- Odd half-step Markov kernel of generalized Model $B$ on `SiteConfig`. -/
noncomputable def modelBHalfOddKernel (p₀ p₁ p₂ p₃ : ℝ) (h₀ : p₀ ∈ Set.Icc (0 : ℝ) 1)
    (h₁ : p₁ ∈ Set.Icc (0 : ℝ) 1) (h₂ : p₂ ∈ Set.Icc (0 : ℝ) 1) (h₃ : p₃ ∈ Set.Icc (0 : ℝ) 1) :
    Kernel SiteConfig SiteConfig :=
  (Kernel.id ×ₖ modelBCellsOddKernel p₀ p₁ p₂ p₃ h₀ h₁ h₂ h₃).map
    (fun p : SiteConfig × (ℤ → Bool) ↦ halfStepOdd p.2 p.1)

lemma modelBHalfOddKernel_def (p₀ p₁ p₂ p₃ : ℝ) (h₀ : p₀ ∈ Set.Icc (0 : ℝ) 1)
    (h₁ : p₁ ∈ Set.Icc (0 : ℝ) 1) (h₂ : p₂ ∈ Set.Icc (0 : ℝ) 1) (h₃ : p₃ ∈ Set.Icc (0 : ℝ) 1) :
    modelBHalfOddKernel p₀ p₁ p₂ p₃ h₀ h₁ h₂ h₃ =
      (Kernel.id ×ₖ modelBCellsOddKernel p₀ p₁ p₂ p₃ h₀ h₁ h₂ h₃).map
        (fun p : SiteConfig × (ℤ → Bool) ↦ halfStepOdd p.2 p.1) := by rfl

instance instIsMarkovKernel_modelBHalfOddKernel (p₀ p₁ p₂ p₃ : ℝ)
    (h₀ : p₀ ∈ Set.Icc (0 : ℝ) 1) (h₁ : p₁ ∈ Set.Icc (0 : ℝ) 1)
    (h₂ : p₂ ∈ Set.Icc (0 : ℝ) 1) (h₃ : p₃ ∈ Set.Icc (0 : ℝ) 1) :
    IsMarkovKernel (modelBHalfOddKernel p₀ p₁ p₂ p₃ h₀ h₁ h₂ h₃) := by
  rw [modelBHalfOddKernel_def]; exact Kernel.IsMarkovKernel.map _ measurable_halfStepOdd

lemma modelBHalfOddKernel_apply (p₀ p₁ p₂ p₃ : ℝ) (h₀ : p₀ ∈ Set.Icc (0 : ℝ) 1)
    (h₁ : p₁ ∈ Set.Icc (0 : ℝ) 1) (h₂ : p₂ ∈ Set.Icc (0 : ℝ) 1) (h₃ : p₃ ∈ Set.Icc (0 : ℝ) 1)
    (ξ : SiteConfig) :
    modelBHalfOddKernel p₀ p₁ p₂ p₃ h₀ h₁ h₂ h₃ ξ =
      (modelBCellsOddKernel p₀ p₁ p₂ p₃ h₀ h₁ h₂ h₃ ξ).map (fun c ↦ halfStepOdd c ξ) := by
  rw [modelBHalfOddKernel_def, Kernel.map_apply _ measurable_halfStepOdd, Kernel.prod_apply,
    Kernel.id_apply, Measure.dirac_prod,
    Measure.map_map measurable_halfStepOdd measurable_prodMk_left]; rfl

/-- Full diagonal time-step Markov kernel of generalized Model $B$ (`modelBHalfOddKernel`
composed after `modelBHalfEvenKernel`). -/
noncomputable def modelBDiagStepKernel (p₀ p₁ p₂ p₃ : ℝ) (h₀ : p₀ ∈ Set.Icc (0 : ℝ) 1)
    (h₁ : p₁ ∈ Set.Icc (0 : ℝ) 1) (h₂ : p₂ ∈ Set.Icc (0 : ℝ) 1) (h₃ : p₃ ∈ Set.Icc (0 : ℝ) 1) :
    Kernel SiteConfig SiteConfig :=
  modelBHalfOddKernel p₀ p₁ p₂ p₃ h₀ h₁ h₂ h₃ ∘ₖ modelBHalfEvenKernel p₀ p₁ p₂ p₃ h₀ h₁ h₂ h₃

lemma modelBDiagStepKernel_def (p₀ p₁ p₂ p₃ : ℝ) (h₀ : p₀ ∈ Set.Icc (0 : ℝ) 1)
    (h₁ : p₁ ∈ Set.Icc (0 : ℝ) 1) (h₂ : p₂ ∈ Set.Icc (0 : ℝ) 1) (h₃ : p₃ ∈ Set.Icc (0 : ℝ) 1) :
    modelBDiagStepKernel p₀ p₁ p₂ p₃ h₀ h₁ h₂ h₃ =
      modelBHalfOddKernel p₀ p₁ p₂ p₃ h₀ h₁ h₂ h₃ ∘ₖ
        modelBHalfEvenKernel p₀ p₁ p₂ p₃ h₀ h₁ h₂ h₃ := by rfl

instance instIsMarkovKernel_modelBDiagStepKernel (p₀ p₁ p₂ p₃ : ℝ)
    (h₀ : p₀ ∈ Set.Icc (0 : ℝ) 1) (h₁ : p₁ ∈ Set.Icc (0 : ℝ) 1)
    (h₂ : p₂ ∈ Set.Icc (0 : ℝ) 1) (h₃ : p₃ ∈ Set.Icc (0 : ℝ) 1) :
    IsMarkovKernel (modelBDiagStepKernel p₀ p₁ p₂ p₃ h₀ h₁ h₂ h₃) := by
  rw [modelBDiagStepKernel_def]; infer_instance

private lemma compProd_modelBCellsKernel_dependsExclusively_aux (ν : Measure SiteConfig)
    [IsProbabilityMeasure ν] (κ : Kernel SiteConfig (ℤ → Bool)) [IsMarkovKernel κ]
    {p₀ p₁ p₂ p₃ : ℝ} {h₀ : p₀ ∈ Set.Icc (0 : ℝ) 1} {h₁ : p₁ ∈ Set.Icc (0 : ℝ) 1}
    {h₂ : p₂ ∈ Set.Icc (0 : ℝ) 1} {h₃ : p₃ ∈ Set.Icc (0 : ℝ) 1} {S : Set ℤ} {m i j : ℤ}
    (hκ : ∀ ξ s, MeasurableSet s → (κ ξ) {c : ℤ → Bool | c m ∈ s} =
      modelBCellMeasure p₀ p₁ p₂ p₃ h₀ h₁ h₂ h₃ (ξ i) (ξ j) s)
    (hi : i ∈ S) (hj : j ∈ S) :
    DependsExclusively (ν ⊗ₘ κ) Prod.fst (fun ω ↦ ω.2 m) S := by
  let projS : SiteConfig × (ℤ → Bool) → (S → Bool) := fun ω s ↦ ω.1 s.1
  have hmξ : MeasurableSpace.comap (Prod.fst : SiteConfig × (ℤ → Bool) → SiteConfig)
      inferInstance ≤ (inferInstance : MeasurableSpace (SiteConfig × (ℤ → Bool))) :=
    measurable_fst.comap_le
  have hm_fst : @Measurable (SiteConfig × (ℤ → Bool)) SiteConfig
      (MeasurableSpace.comap Prod.fst inferInstance) inferInstance Prod.fst :=
    measurable_iff_comap_le.mpr le_rfl
  have hmS_ξ : MeasurableSpace.comap projS inferInstance ≤
      MeasurableSpace.comap (Prod.fst : SiteConfig × (ℤ → Bool) → SiteConfig) inferInstance :=
    (@Measurable.comp _ _ _ (MeasurableSpace.comap Prod.fst inferInstance) inferInstance
      inferInstance _ _ (Measurable.of_eval fun (s : S) ↦ measurable_pi_apply s.1)
      hm_fst).comap_le
  refine ⟨hmS_ξ.trans hmξ, ?_⟩
  have hC : Measurable (fun ω : SiteConfig × (ℤ → Bool) ↦ ω.2 m) :=
    (measurable_pi_apply m).comp measurable_snd
  have hY : @Measurable (SiteConfig × (ℤ → Bool)) ({k : ℤ // k ∉ S} → Bool)
      (MeasurableSpace.comap (Prod.fst : SiteConfig × (ℤ → Bool) → SiteConfig) inferInstance)
      inferInstance (fun ω k ↦ ω.1 k.1) :=
    (Measurable.of_eval fun (k : {k : ℤ // k ∉ S}) ↦ measurable_pi_apply k.1).comp hm_fst
  refine condIndepFun_of_condExp_eq (ν ⊗ₘ κ) hmS_ξ hmξ hC hY fun s hs ↦ ?_
  let pairS : (S → Bool) → Bool × Bool := fun f ↦ (f ⟨i, hi⟩, f ⟨j, hj⟩)
  let ψ : Bool × Bool → ℝ := fun ab ↦
    (modelBCellMeasure p₀ p₁ p₂ p₃ h₀ h₁ h₂ h₃ ab.1 ab.2).real s
  let φ : (S → Bool) → ℝ := ψ ∘ pairS
  let g : SiteConfig × (ℤ → Bool) → ℝ := φ ∘ projS
  have hpairS : Measurable pairS :=
    (measurable_pi_apply (⟨i, hi⟩ : S)).prodMk (measurable_pi_apply (⟨j, hj⟩ : S))
  have hφ : Measurable φ := (measurable_of_finite ψ).comp hpairS
  have hg_sm : StronglyMeasurable[MeasurableSpace.comap projS inferInstance] g :=
    (@Measurable.comp _ _ _ (MeasurableSpace.comap projS inferInstance) inferInstance
      inferInstance _ _ hφ (measurable_iff_comap_le.mpr le_rfl)).stronglyMeasurable
  have hg_int : Integrable g (ν ⊗ₘ κ) :=
    Integrable.of_bound (hg_sm.mono (hmS_ξ.trans hmξ)).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun ω ↦ by
        dsimp only [g, φ, ψ, pairS, projS, Function.comp_apply]
        rw [Real.norm_of_nonneg measureReal_nonneg]; exact measureReal_le_one)
  refine ⟨g, hg_sm, (ae_eq_condExp_of_forall_setIntegral_eq (μ := ν ⊗ₘ κ) hmξ
    ((integrable_const (1 : ℝ)).indicator (hC hs)) (fun _ _ _ ↦ hg_int.integrableOn) ?_
    (hg_sm.mono hmS_ξ).aestronglyMeasurable).symm⟩
  rintro A ⟨B, hB, rfl⟩ _
  rw [show (Prod.fst ⁻¹' B : Set (SiteConfig × (ℤ → Bool))) = B ×ˢ Set.univ by ext ω; simp]
  have hm_ofReal : Measurable (fun ω : SiteConfig × (ℤ → Bool) ↦ ENNReal.ofReal (g ω)) :=
    ENNReal.measurable_ofReal.comp
      (hφ.comp (Measurable.of_eval fun (s : S) ↦ (measurable_pi_apply s.1).comp measurable_fst))
  have hlhs : ∫ ω in B ×ˢ Set.univ, g ω ∂(ν ⊗ₘ κ) =
      (∫⁻ ξ in B, modelBCellMeasure p₀ p₁ p₂ p₃ h₀ h₁ h₂ h₃ (ξ i) (ξ j) s ∂ν).toReal := by
    have hgnn : (0 : SiteConfig × (ℤ → Bool) → ℝ) ≤ᵐ[(ν ⊗ₘ κ).restrict (B ×ˢ Set.univ)] g :=
      Filter.Eventually.of_forall fun _ ↦ measureReal_nonneg
    rw [integral_eq_lintegral_of_nonneg_ae hgnn
        ((hg_sm.mono (hmS_ξ.trans hmξ)).aestronglyMeasurable.restrict),
      Measure.setLIntegral_compProd hm_ofReal hB MeasurableSet.univ]
    congr 1; refine setLIntegral_congr_fun hB fun ξ _ ↦ ?_
    rw [show (fun c : ℤ → Bool ↦ ENNReal.ofReal (g (ξ, c))) =
        fun _ ↦ modelBCellMeasure p₀ p₁ p₂ p₃ h₀ h₁ h₂ h₃ (ξ i) (ξ j) s from funext fun c ↦ by
      simp [g, φ, ψ, pairS, projS, Measure.real_def,
        ENNReal.ofReal_toReal (measure_ne_top _ s)],
      setLIntegral_const, measure_univ, mul_one]
  have hrhs : ∫ ω in B ×ˢ Set.univ,
      ((fun ω : SiteConfig × (ℤ → Bool) ↦ ω.2 m) ⁻¹' s).indicator
        (fun _ ↦ (1 : ℝ)) ω ∂(ν ⊗ₘ κ) =
      (∫⁻ ξ in B, modelBCellMeasure p₀ p₁ p₂ p₃ h₀ h₁ h₂ h₃ (ξ i) (ξ j) s ∂ν).toReal := by
    have hs' : MeasurableSet {c : ℤ → Bool | c m ∈ s} := (measurable_pi_apply m) hs
    rw [setIntegral_indicator (hC hs), setIntegral_const, smul_eq_mul, mul_one,
      show (B ×ˢ Set.univ) ∩ ((fun ω : SiteConfig × (ℤ → Bool) ↦ ω.2 m) ⁻¹' s) =
        B ×ˢ {c : ℤ → Bool | c m ∈ s} by ext ω; simp [Set.mem_inter_iff],
      Measure.real_def, Measure.compProd_apply_prod hB hs']
    exact congrArg ENNReal.toReal (setLIntegral_congr_fun hB (fun ξ _ ↦ hκ ξ s hs))
  exact hlhs.trans hrhs.symm

/-- **Exclusive dependence (`cs-problem_jms.tex:934–939`)**: under the generalized Model $B$
even-step joint distribution `ν ⊗ₘ modelBCellsKernel`, cell `m` depends exclusively on its entry
site pair `{2 * m - 1, 2 * m}`. -/
theorem dependsExclusively_modelBCellsKernel (ν : Measure SiteConfig) [IsProbabilityMeasure ν]
    (p₀ p₁ p₂ p₃ : ℝ) (h₀ : p₀ ∈ Set.Icc (0 : ℝ) 1) (h₁ : p₁ ∈ Set.Icc (0 : ℝ) 1)
    (h₂ : p₂ ∈ Set.Icc (0 : ℝ) 1) (h₃ : p₃ ∈ Set.Icc (0 : ℝ) 1) (m : ℤ) :
    DependsExclusively (ν ⊗ₘ modelBCellsKernel p₀ p₁ p₂ p₃ h₀ h₁ h₂ h₃)
      Prod.fst (fun ω ↦ ω.2 m) {2 * m - 1, 2 * m} :=
  compProd_modelBCellsKernel_dependsExclusively_aux ν _ (i := 2 * m - 1) (j := 2 * m)
    (fun ξ s hs ↦ by
      rw [modelBCellsKernel_apply,
        show {c : ℤ → Bool | c m ∈ s} = (Function.eval m : (ℤ → Bool) → Bool) ⁻¹' s from rfl,
        ← Measure.map_apply (measurable_pi_apply m) hs, Measure.infinitePi_map_eval])
    (by simp) (by simp)

/-- Odd-half-step exclusive dependence: under `ν ⊗ₘ modelBCellsOddKernel`, cell `m` depends
exclusively on `{2 * m, 2 * m + 1}`. -/
theorem dependsExclusively_modelBCellsOddKernel (ν : Measure SiteConfig) [IsProbabilityMeasure ν]
    (p₀ p₁ p₂ p₃ : ℝ) (h₀ : p₀ ∈ Set.Icc (0 : ℝ) 1) (h₁ : p₁ ∈ Set.Icc (0 : ℝ) 1)
    (h₂ : p₂ ∈ Set.Icc (0 : ℝ) 1) (h₃ : p₃ ∈ Set.Icc (0 : ℝ) 1) (m : ℤ) :
    DependsExclusively (ν ⊗ₘ modelBCellsOddKernel p₀ p₁ p₂ p₃ h₀ h₁ h₂ h₃)
      Prod.fst (fun ω ↦ ω.2 m) {2 * m, 2 * m + 1} :=
  compProd_modelBCellsKernel_dependsExclusively_aux ν _ (i := 2 * m) (j := 2 * m + 1)
    (fun ξ s hs ↦ by
      rw [modelBCellsOddKernel_apply,
        show {c : ℤ → Bool | c m ∈ s} = (Function.eval m : (ℤ → Bool) → Bool) ⁻¹' s from rfl,
        ← Measure.map_apply (measurable_pi_apply m) hs, Measure.infinitePi_map_eval])
    (by simp) (by simp)

private def evenPairPack (ξ : SiteConfig) : ℤ → Bool × Bool := fun m ↦ (ξ (2 * m - 1), ξ (2 * m))

private def evenPairUnpack (y : ℤ → Bool × Bool) : SiteConfig :=
  fun s ↦ if Even s then (y (s / 2)).2 else (y ((s + 1) / 2)).1

private lemma measurable_evenPairPack : Measurable evenPairPack :=
  Measurable.of_eval fun m ↦
    (measurable_pi_apply (2 * m - 1)).prodMk (measurable_pi_apply (2 * m))

private lemma measurable_evenPairUnpack : Measurable evenPairUnpack := by
  refine Measurable.of_eval fun s ↦ ?_; simp only [evenPairUnpack]; split_ifs
  · exact measurable_snd.comp (measurable_pi_apply (s / 2))
  · exact measurable_fst.comp (measurable_pi_apply ((s + 1) / 2))

private lemma evenPairUnpack_evenPairPack (ξ : SiteConfig) :
    evenPairUnpack (evenPairPack ξ) = ξ := by
  ext s; rcases Int.even_or_odd s with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · simp [evenPairUnpack, evenPairPack, show (m + m) / 2 = m by omega, two_mul]
  · have hodd : ¬ Even (2 * m + 1) := by rintro ⟨k, hk⟩; omega
    simp [evenPairUnpack, evenPairPack, hodd, show (2 * m + 1 + 1) / 2 = m + 1 by omega]; ring_nf

private lemma evenPairPack_evenPairUnpack (y : ℤ → Bool × Bool) :
    evenPairPack (evenPairUnpack y) = y := by
  ext m
  · have hodd : ¬ Even (2 * m - 1) := by rintro ⟨k, hk⟩; omega
    simp [evenPairPack, evenPairUnpack, hodd]
  · simp [evenPairPack, evenPairUnpack, show 2 * m / 2 = m by omega]

private lemma halfStepEven_eq_evenPairUnpack (c : ℤ → Bool) (ξ : SiteConfig) :
    halfStepEven c ξ = evenPairUnpack (fun m ↦ cellStep (c m) (ξ (2 * m - 1)) (ξ (2 * m))) := by
  ext s; rcases Int.even_or_odd s with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · rw [show m + m = 2 * m by ring, halfStepEven_even]
    simp [evenPairUnpack, show 2 * m / 2 = m by omega]
  · rw [show 2 * m + 1 = 2 * (m + 1) - 1 by ring, halfStepEven_odd]; simp [evenPairUnpack]

private lemma modelBHalfEvenKernel_eq_map_exit (p₀ p₁ p₂ p₃ : ℝ)
    (h₀ : p₀ ∈ Set.Icc (0 : ℝ) 1) (h₁ : p₁ ∈ Set.Icc (0 : ℝ) 1)
    (h₂ : p₂ ∈ Set.Icc (0 : ℝ) 1) (h₃ : p₃ ∈ Set.Icc (0 : ℝ) 1) (ξ : SiteConfig) :
    modelBHalfEvenKernel p₀ p₁ p₂ p₃ h₀ h₁ h₂ h₃ ξ =
      (Measure.infinitePi (fun m : ℤ ↦
        modelBExitMeasure p₀ p₁ p₂ p₃ h₀ h₁ h₂ h₃ (ξ (2 * m - 1)) (ξ (2 * m)))).map
          evenPairUnpack := by
  rw [modelBHalfEvenKernel_apply, modelBCellsKernel_apply]
  have hcm : Measurable (fun (c : ℤ → Bool) m ↦ cellStep (c m) (ξ (2 * m - 1)) (ξ (2 * m))) :=
    measurable_pi_iff.mpr fun m ↦ (measurable_of_finite fun x : Bool ↦
      cellStep x (ξ (2 * m - 1)) (ξ (2 * m))).comp (measurable_pi_apply m)
  rw [show (fun c : ℤ → Bool ↦ halfStepEven c ξ) =
      evenPairUnpack ∘ (fun c m ↦ cellStep (c m) (ξ (2 * m - 1)) (ξ (2 * m))) from
      funext fun c ↦ halfStepEven_eq_evenPairUnpack c ξ,
    ← Measure.map_map measurable_evenPairUnpack hcm,
    Measure.infinitePi_map_pi (f := fun m x ↦ cellStep x (ξ (2 * m - 1)) (ξ (2 * m)))
      _ fun m ↦ measurable_of_finite _]; rfl

private lemma halfStepOdd_eq_shiftRight_halfStepEven_shiftLeft (c : ℤ → Bool) (ξ : SiteConfig) :
    halfStepOdd c ξ = fun s ↦ (halfStepEven c (fun k ↦ ξ (k + 1))) (s - 1) := by
  ext s; rcases Int.even_or_odd s with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · rw [show m + m = 2 * m by ring, halfStepOdd_even, halfStepEven_odd]
    simp [show 2 * m - 1 + 1 = 2 * m by ring]
  · rw [halfStepOdd_odd, show 2 * m + 1 - 1 = 2 * m by ring, halfStepEven_even]; simp

private lemma modelBHalfOddKernel_eq_map_halfStepEven (p₀ p₁ p₂ p₃ : ℝ)
    (h₀ : p₀ ∈ Set.Icc (0 : ℝ) 1) (h₁ : p₁ ∈ Set.Icc (0 : ℝ) 1)
    (h₂ : p₂ ∈ Set.Icc (0 : ℝ) 1) (h₃ : p₃ ∈ Set.Icc (0 : ℝ) 1) (ξ : SiteConfig) :
    modelBHalfOddKernel p₀ p₁ p₂ p₃ h₀ h₁ h₂ h₃ ξ =
      (modelBHalfEvenKernel p₀ p₁ p₂ p₃ h₀ h₁ h₂ h₃ (fun k ↦ ξ (k + 1))).map
        (fun η s ↦ η (s - 1)) := by
  have hmE : Measurable (fun c ↦ halfStepEven c fun k ↦ ξ (k + 1)) :=
    measurable_halfStepEven.comp (measurable_const.prodMk measurable_id)
  rw [modelBHalfOddKernel_apply, modelBHalfEvenKernel_apply,
    Measure.map_map (Measurable.of_eval fun s ↦ measurable_pi_apply (s - 1)) hmE,
    show modelBCellsOddKernel p₀ p₁ p₂ p₃ h₀ h₁ h₂ h₃ ξ =
        modelBCellsKernel p₀ p₁ p₂ p₃ h₀ h₁ h₂ h₃ (fun k ↦ ξ (k + 1)) by
      rw [modelBCellsOddKernel_apply, modelBCellsKernel_apply]
      exact congrArg Measure.infinitePi
        (funext fun m ↦ by simp [show 2 * m - 1 + 1 = 2 * m by ring])]
  exact congrArg (Measure.map · _)
    (funext fun c ↦ halfStepOdd_eq_shiftRight_halfStepEven_shiftLeft c ξ)

/-- **Pseudo-rate invariance of `modelBHalfEvenKernel`**: independent of `(p₀, p₁, p₃)`. -/
theorem modelBHalfEvenKernel_eq_of_rate_eq {p₀ p₁ p₂ p₃ p₀' p₁' p₂' p₃' : ℝ}
    (h₀ : p₀ ∈ Set.Icc (0 : ℝ) 1) (h₁ : p₁ ∈ Set.Icc (0 : ℝ) 1)
    (h₂ : p₂ ∈ Set.Icc (0 : ℝ) 1) (h₃ : p₃ ∈ Set.Icc (0 : ℝ) 1)
    (h₀' : p₀' ∈ Set.Icc (0 : ℝ) 1) (h₁' : p₁' ∈ Set.Icc (0 : ℝ) 1)
    (h₂' : p₂' ∈ Set.Icc (0 : ℝ) 1) (h₃' : p₃' ∈ Set.Icc (0 : ℝ) 1) (hp₂ : p₂ = p₂') :
    modelBHalfEvenKernel p₀ p₁ p₂ p₃ h₀ h₁ h₂ h₃ =
      modelBHalfEvenKernel p₀' p₁' p₂' p₃' h₀' h₁' h₂' h₃' := by
  ext ξ : 1
  rw [modelBHalfEvenKernel_eq_map_exit, modelBHalfEvenKernel_eq_map_exit]
  exact congrArg (Measure.map evenPairUnpack) (congrArg Measure.infinitePi (funext fun m ↦
    modelBExitMeasure_eq_of_rate_eq h₀ h₁ h₂ h₃ h₀' h₁' h₂' h₃' hp₂ _ _))

/-- **Pseudo-rate invariance of `modelBHalfOddKernel`**: independent of `(p₀, p₁, p₃)`. -/
theorem modelBHalfOddKernel_eq_of_rate_eq {p₀ p₁ p₂ p₃ p₀' p₁' p₂' p₃' : ℝ}
    (h₀ : p₀ ∈ Set.Icc (0 : ℝ) 1) (h₁ : p₁ ∈ Set.Icc (0 : ℝ) 1)
    (h₂ : p₂ ∈ Set.Icc (0 : ℝ) 1) (h₃ : p₃ ∈ Set.Icc (0 : ℝ) 1)
    (h₀' : p₀' ∈ Set.Icc (0 : ℝ) 1) (h₁' : p₁' ∈ Set.Icc (0 : ℝ) 1)
    (h₂' : p₂' ∈ Set.Icc (0 : ℝ) 1) (h₃' : p₃' ∈ Set.Icc (0 : ℝ) 1) (hp₂ : p₂ = p₂') :
    modelBHalfOddKernel p₀ p₁ p₂ p₃ h₀ h₁ h₂ h₃ =
      modelBHalfOddKernel p₀' p₁' p₂' p₃' h₀' h₁' h₂' h₃' := by
  ext ξ : 1
  rw [modelBHalfOddKernel_eq_map_halfStepEven, modelBHalfOddKernel_eq_map_halfStepEven,
    modelBHalfEvenKernel_eq_of_rate_eq h₀ h₁ h₂ h₃ h₀' h₁' h₂' h₃' hp₂]

/-- **Pseudo-rate invariance of `modelBDiagStepKernel`**: full-step dynamics depend solely on
`p₂`. -/
theorem modelBDiagStepKernel_eq_of_rate_eq {p₀ p₁ p₂ p₃ p₀' p₁' p₂' p₃' : ℝ}
    (h₀ : p₀ ∈ Set.Icc (0 : ℝ) 1) (h₁ : p₁ ∈ Set.Icc (0 : ℝ) 1)
    (h₂ : p₂ ∈ Set.Icc (0 : ℝ) 1) (h₃ : p₃ ∈ Set.Icc (0 : ℝ) 1)
    (h₀' : p₀' ∈ Set.Icc (0 : ℝ) 1) (h₁' : p₁' ∈ Set.Icc (0 : ℝ) 1)
    (h₂' : p₂' ∈ Set.Icc (0 : ℝ) 1) (h₃' : p₃' ∈ Set.Icc (0 : ℝ) 1) (hp₂ : p₂ = p₂') :
    modelBDiagStepKernel p₀ p₁ p₂ p₃ h₀ h₁ h₂ h₃ =
      modelBDiagStepKernel p₀' p₁' p₂' p₃' h₀' h₁' h₂' h₃' := by
  rw [modelBDiagStepKernel_def, modelBDiagStepKernel_def,
    modelBHalfEvenKernel_eq_of_rate_eq h₀ h₁ h₂ h₃ h₀' h₁' h₂' h₃' hp₂,
    modelBHalfOddKernel_eq_of_rate_eq h₀ h₁ h₂ h₃ h₀' h₁' h₂' h₃' hp₂]

/-- Exact formula for `cellFlux` at cell `m` under `ν ⊗ₘ modelBCellsKernel`: it equals
`ν.real {ξ | ξ (2 * m - 1) = true ∧ ξ (2 * m) = false} * p₂`. -/
theorem modelB_cellFlux_eq (ν : Measure SiteConfig) [IsProbabilityMeasure ν] (p₀ p₁ p₂ p₃ : ℝ)
    (h₀ : p₀ ∈ Set.Icc (0 : ℝ) 1) (h₁ : p₁ ∈ Set.Icc (0 : ℝ) 1)
    (h₂ : p₂ ∈ Set.Icc (0 : ℝ) 1) (h₃ : p₃ ∈ Set.Icc (0 : ℝ) 1) (m : ℤ) :
    cellFlux (ν ⊗ₘ modelBCellsKernel p₀ p₁ p₂ p₃ h₀ h₁ h₂ h₃)
        (fun ω ↦ ω.1 (2 * m - 1)) (fun ω ↦ ω.1 (2 * m)) (fun ω ↦ ω.2 m) =
      ν.real {ξ : SiteConfig | ξ (2 * m - 1) = true ∧ ξ (2 * m) = false} * p₂ := by
  let A : Set SiteConfig := {ξ | ξ (2 * m - 1) = true ∧ ξ (2 * m) = false}
  let B : Set (ℤ → Bool) := {c | c m = true}
  have hA : MeasurableSet A :=
    ((measurableSet_singleton true).preimage (measurable_pi_apply (2 * m - 1))).inter
      ((measurableSet_singleton false).preimage (measurable_pi_apply (2 * m)))
  have hB : MeasurableSet B := (measurableSet_singleton true).preimage (measurable_pi_apply m)
  rw [cellFlux_def, show {ω : SiteConfig × (ℤ → Bool) |
      ω.1 (2 * m - 1) = true ∧ ω.1 (2 * m) = false ∧ ω.2 m = true} = A ×ˢ B by
      ext ⟨ξ, c⟩; simp [A, B, and_assoc],
    Measure.real_def, Measure.compProd_apply_prod hA hB,
    setLIntegral_congr_fun hA fun ξ hξ ↦ by
      rw [modelBCellsKernel_apply,
        show B = (Function.eval m : (ℤ → Bool) → Bool) ⁻¹' {true} from rfl,
        ← Measure.map_apply (measurable_pi_apply m) (measurableSet_singleton true),
        Measure.infinitePi_map_eval, hξ.1, hξ.2, modelBCellMeasure_singleton_true,
        modelBCellRate_true_false],
    setLIntegral_const, ENNReal.toReal_mul, ENNReal.toReal_ofReal h₂.1, mul_comm,
    Measure.real_def]

/-- **Pseudo-rate invariance of cell flux**: `cellFlux` is independent of `(p₀, p₁, p₃)`. -/
theorem modelB_cellFlux_eq_of_rate_eq (ν : Measure SiteConfig) [IsProbabilityMeasure ν]
    {p₀ p₁ p₂ p₃ p₀' p₁' p₂' p₃' : ℝ}
    (h₀ : p₀ ∈ Set.Icc (0 : ℝ) 1) (h₁ : p₁ ∈ Set.Icc (0 : ℝ) 1)
    (h₂ : p₂ ∈ Set.Icc (0 : ℝ) 1) (h₃ : p₃ ∈ Set.Icc (0 : ℝ) 1)
    (h₀' : p₀' ∈ Set.Icc (0 : ℝ) 1) (h₁' : p₁' ∈ Set.Icc (0 : ℝ) 1)
    (h₂' : p₂' ∈ Set.Icc (0 : ℝ) 1) (h₃' : p₃' ∈ Set.Icc (0 : ℝ) 1) (hp₂ : p₂ = p₂') (m : ℤ) :
    cellFlux (ν ⊗ₘ modelBCellsKernel p₀ p₁ p₂ p₃ h₀ h₁ h₂ h₃)
        (fun ω ↦ ω.1 (2 * m - 1)) (fun ω ↦ ω.1 (2 * m)) (fun ω ↦ ω.2 m) =
      cellFlux (ν ⊗ₘ modelBCellsKernel p₀' p₁' p₂' p₃' h₀' h₁' h₂' h₃')
        (fun ω ↦ ω.1 (2 * m - 1)) (fun ω ↦ ω.1 (2 * m)) (fun ω ↦ ω.2 m) := by
  rw [modelB_cellFlux_eq, modelB_cellFlux_eq, hp₂]

/-- **Pseudo-rate invariance of cell flux complement**: `cellFluxCompl` is independent of
`(p₀, p₁, p₃)`. -/
theorem modelB_cellFluxCompl_eq_of_rate_eq (ν : Measure SiteConfig) [IsProbabilityMeasure ν]
    {p₀ p₁ p₂ p₃ p₀' p₁' p₂' p₃' : ℝ}
    (h₀ : p₀ ∈ Set.Icc (0 : ℝ) 1) (h₁ : p₁ ∈ Set.Icc (0 : ℝ) 1)
    (h₂ : p₂ ∈ Set.Icc (0 : ℝ) 1) (h₃ : p₃ ∈ Set.Icc (0 : ℝ) 1)
    (h₀' : p₀' ∈ Set.Icc (0 : ℝ) 1) (h₁' : p₁' ∈ Set.Icc (0 : ℝ) 1)
    (h₂' : p₂' ∈ Set.Icc (0 : ℝ) 1) (h₃' : p₃' ∈ Set.Icc (0 : ℝ) 1) (hp₂ : p₂ = p₂') (m : ℤ) :
    cellFluxCompl (ν ⊗ₘ modelBCellsKernel p₀ p₁ p₂ p₃ h₀ h₁ h₂ h₃)
        (fun ω ↦ ω.1 (2 * m - 1)) (fun ω ↦ ω.1 (2 * m)) (fun ω ↦ ω.2 m) =
      cellFluxCompl (ν ⊗ₘ modelBCellsKernel p₀' p₁' p₂' p₃' h₀' h₁' h₂' h₃')
        (fun ω ↦ ω.1 (2 * m - 1)) (fun ω ↦ ω.1 (2 * m)) (fun ω ↦ ω.2 m) := by
  rw [cellFluxCompl_def, cellFluxCompl_def,
    modelB_cellFlux_eq_of_rate_eq ν h₀ h₁ h₂ h₃ h₀' h₁' h₂' h₃' hp₂ m]

/-! ### Section 7.3: Alternating sequences (`def-alt`), Eq. (2), and Proposition 3 -/

/-- An **alternating sequence** (`def-alt`, `cs-problem_jms.tex:975–988`): a probability measure
on `SiteConfig` invariant under unit shift with particle-hole flip (`shiftFlipConfig`) and under
reversal about `1 / 2` with particle-hole flip (`revFlipConfig`). -/
def IsAlternatingSeq (ν : Measure SiteConfig) : Prop :=
  IsProbabilityMeasure ν ∧ Measure.map shiftFlipConfig ν = ν ∧ Measure.map revFlipConfig ν = ν

lemma isAlternatingSeq_def (ν : Measure SiteConfig) :
    IsAlternatingSeq ν ↔
      IsProbabilityMeasure ν ∧ Measure.map shiftFlipConfig ν = ν ∧
        Measure.map revFlipConfig ν = ν := Iff.rfl

lemma IsAlternatingSeq.isProbabilityMeasure {ν : Measure SiteConfig} (hν : IsAlternatingSeq ν) :
    IsProbabilityMeasure ν := hν.1

/-- Shift by `k : ℤ` on `SiteConfig`, exchanging particles and holes iff `k` is odd. -/
def shiftParityConfig (k : ℤ) (ξ : SiteConfig) : SiteConfig :=
  fun s ↦ if Even k then ξ (s + k) else !(ξ (s + k))

lemma shiftParityConfig_def (k : ℤ) (ξ : SiteConfig) :
    shiftParityConfig k ξ = fun s ↦ if Even k then ξ (s + k) else !(ξ (s + k)) := by rfl

@[simp, grind =] lemma shiftParityConfig_apply (k : ℤ) (ξ : SiteConfig) (s : ℤ) :
    shiftParityConfig k ξ s = if Even k then ξ (s + k) else !(ξ (s + k)) := by rfl

/-- Reversal about `c / 2` on `SiteConfig`, exchanging particles and holes iff `c` is odd
(i.e. iff index parity flips). -/
def revParityConfig (c : ℤ) (ξ : SiteConfig) : SiteConfig :=
  fun s ↦ if Odd c then !(ξ (c - s)) else ξ (c - s)

lemma revParityConfig_def (c : ℤ) (ξ : SiteConfig) :
    revParityConfig c ξ = fun s ↦ if Odd c then !(ξ (c - s)) else ξ (c - s) := by rfl

@[simp, grind =] lemma revParityConfig_apply (c : ℤ) (ξ : SiteConfig) (s : ℤ) :
    revParityConfig c ξ s = if Odd c then !(ξ (c - s)) else ξ (c - s) := by rfl

lemma measurable_shiftFlipConfig : Measurable shiftFlipConfig :=
  Measurable.of_eval fun s ↦ by
    simp_rw [shiftFlipConfig_apply]
    exact (measurable_of_finite Bool.not).comp (measurable_pi_apply _)

lemma measurable_revFlipConfig : Measurable revFlipConfig :=
  Measurable.of_eval fun s ↦ by
    simp_rw [revFlipConfig_apply]
    exact (measurable_of_finite Bool.not).comp (measurable_pi_apply _)

lemma measurable_shiftParityConfig (k : ℤ) : Measurable (shiftParityConfig k) := by
  refine Measurable.of_eval fun s ↦ ?_; simp only [shiftParityConfig_apply]; split_ifs
  · exact measurable_pi_apply (s + k)
  · exact (measurable_of_finite Bool.not).comp (measurable_pi_apply (s + k))

lemma measurable_revParityConfig (c : ℤ) : Measurable (revParityConfig c) := by
  refine Measurable.of_eval fun s ↦ ?_; simp only [revParityConfig_apply]; split_ifs
  · exact (measurable_of_finite Bool.not).comp (measurable_pi_apply (c - s))
  · exact measurable_pi_apply (c - s)

private lemma shiftParityConfig_zero : shiftParityConfig 0 = id := by ext ξ s; simp

private lemma shiftParityConfig_one : shiftParityConfig 1 = shiftFlipConfig := by
  ext ξ s; simp [shiftFlipConfig_apply]

private lemma shiftParityConfig_add (a b : ℤ) :
    shiftParityConfig (a + b) = shiftParityConfig a ∘ shiftParityConfig b := by
  ext ξ s; simp only [Function.comp_apply, shiftParityConfig_apply, add_assoc]
  by_cases ha : Even a <;> by_cases hb : Even b
  · simp [ha, hb, ha.add hb]
  · simp [ha, hb, show ¬ Even (a + b) from fun h ↦ hb ((Int.even_add.mp h).mp ha)]
  · simp [ha, hb, show ¬ Even (a + b) from fun h ↦ ha ((Int.even_add.mp h).mpr hb)]
  · simp [ha, hb, Int.even_add.mpr (iff_of_false ha hb)]

private lemma revParityConfig_eq_comp (c : ℤ) :
    revParityConfig c = shiftParityConfig (1 - c) ∘ revFlipConfig := by
  ext ξ s
  have hev : Even (1 - c) ↔ Odd c := by rw [Int.even_sub]; simp [Int.not_even_iff_odd]
  by_cases hc : Odd c <;> simp [hc, hev, show 1 - (s + (1 - c)) = c - s by ring]

/-- **Arbitrary shift invariance (`cs-problem_jms.tex:990–993`)**: an alternating sequence is
invariant under `shiftParityConfig k` for every `k : ℤ`. -/
theorem IsAlternatingSeq.map_shiftParityConfig {ν : Measure SiteConfig}
    (hν : IsAlternatingSeq ν) (k : ℤ) : Measure.map (shiftParityConfig k) ν = ν := by
  have h1 : Measure.map (shiftParityConfig 1) ν = ν := by rw [shiftParityConfig_one]; exact hν.2.1
  have hm1 : Measure.map (shiftParityConfig (-1)) ν = ν := by
    nth_rw 1 [← h1]
    rw [Measure.map_map (measurable_shiftParityConfig (-1)) (measurable_shiftParityConfig 1),
      ← shiftParityConfig_add, neg_add_cancel, shiftParityConfig_zero, Measure.map_id]
  refine Int.induction_on k ?_ (fun i hi ↦ ?_) (fun i hi ↦ ?_)
  · rw [shiftParityConfig_zero, Measure.map_id]
  · rw [add_comm (i : ℤ) 1, shiftParityConfig_add,
      ← Measure.map_map (measurable_shiftParityConfig 1) (measurable_shiftParityConfig i), hi, h1]
  · rw [sub_eq_add_neg, add_comm (-(i : ℤ)) (-1), shiftParityConfig_add,
      ← Measure.map_map (measurable_shiftParityConfig (-1)) (measurable_shiftParityConfig (-i)),
      hi, hm1]

/-- **Arbitrary reversal invariance (`cs-problem_jms.tex:990–993`)**: an alternating sequence is
invariant under `revParityConfig c` for every `c : ℤ`. -/
theorem IsAlternatingSeq.map_revParityConfig {ν : Measure SiteConfig}
    (hν : IsAlternatingSeq ν) (c : ℤ) : Measure.map (revParityConfig c) ν = ν := by
  rw [revParityConfig_eq_comp,
    ← Measure.map_map (measurable_shiftParityConfig (1 - c)) measurable_revFlipConfig,
    hν.2.2, hν.map_shiftParityConfig]

/-- Every alternating sequence is invariant under main-diagonal duality `dualSiteConfig`. -/
theorem IsAlternatingSeq.map_dualSiteConfig {ν : Measure SiteConfig} (hν : IsAlternatingSeq ν) :
    Measure.map dualSiteConfig ν = ν := by
  rw [show dualSiteConfig = revParityConfig (-1) from
    funext fun ξ ↦ funext fun s ↦ by simp [dualSiteConfig_apply]]
  exact hν.map_revParityConfig (-1)

/-- Marginal probability $u = \nu(\{\xi_{-1} = \circ\})$ of a hole at a vertical edge site
(`eq-u`, `cs-problem_jms.tex:1010–1011`). -/
noncomputable def altHoleProb (ν : Measure SiteConfig) : ℝ :=
  ν.real {ξ : SiteConfig | ξ (-1) = false}

lemma altHoleProb_def (ν : Measure SiteConfig) :
    altHoleProb ν = ν.real {ξ : SiteConfig | ξ (-1) = false} := by rfl

lemma altHoleProb_mem_Icc (ν : Measure SiteConfig) [IsProbabilityMeasure ν] :
    altHoleProb ν ∈ Set.Icc (0 : ℝ) 1 := ⟨measureReal_nonneg, measureReal_le_one⟩

private lemma IsAlternatingSeq.real_shift_neg_one {ν : Measure SiteConfig}
    (hν : IsAlternatingSeq ν) (k s : ℤ) (b : Bool)
    (hb : b = if Even k then false else true) (hs : s = -1 + k) :
    ν.real {ξ : SiteConfig | ξ s = b} = altHoleProb ν := by
  have hpre : {ξ : SiteConfig | ξ s = b} =
      shiftParityConfig k ⁻¹' {ξ : SiteConfig | ξ (-1) = false} := by
    ext ξ; subst hb hs; simp only [Set.mem_ofPred_eq, Set.mem_preimage, shiftParityConfig_apply]
    split_ifs <;> cases ξ (-1 + k) <;> simp
  have hs1 : MeasurableSet {ξ : SiteConfig | ξ (-1) = false} :=
    (measurableSet_singleton false).preimage (measurable_pi_apply (-1))
  rw [hpre, ← map_measureReal_apply (measurable_shiftParityConfig k) hs1,
    hν.map_shiftParityConfig k, altHoleProb_def]

private lemma real_site_compl (ν : Measure SiteConfig) [IsProbabilityMeasure ν] (s : ℤ)
    (b : Bool) :
    ν.real {ξ : SiteConfig | ξ s = !b} = probCompl (ν.real {ξ : SiteConfig | ξ s = b}) := by
  have hm : MeasurableSet {ξ : SiteConfig | ξ s = b} :=
    (measurableSet_singleton b).preimage (measurable_pi_apply s)
  rw [show {ξ : SiteConfig | ξ s = !b} = {ξ : SiteConfig | ξ s = b}ᶜ by
      ext ξ; cases ξ s <;> cases b <;> simp,
    probReal_compl_eq_one_sub hm, probCompl_def]

/-- **Eq. (2), vertical hole (`eq-u`, `cs-problem_jms.tex:1010`)**:
$P(\xi_{2m-1} = \circ) = u$. -/
theorem IsAlternatingSeq.real_odd_false {ν : Measure SiteConfig}
    (hν : IsAlternatingSeq ν) (m : ℤ) :
    ν.real {ξ : SiteConfig | ξ (2 * m - 1) = false} = altHoleProb ν :=
  hν.real_shift_neg_one (2 * m) (2 * m - 1) false (by simp) (by ring)

/-- **Eq. (2), horizontal particle (`eq-u`, `cs-problem_jms.tex:1010`)**:
$P(\xi_{2m} = \bullet) = u$. -/
theorem IsAlternatingSeq.real_even_true {ν : Measure SiteConfig}
    (hν : IsAlternatingSeq ν) (m : ℤ) :
    ν.real {ξ : SiteConfig | ξ (2 * m) = true} = altHoleProb ν :=
  hν.real_shift_neg_one (2 * m + 1) (2 * m) true
    (by simp [show ¬ Even (2 * m + 1) from fun ⟨k, hk⟩ ↦ by omega]) (by ring)

/-- **Eq. (2), vertical particle (`eq-u`, `cs-problem_jms.tex:1011`)**:
$P(\xi_{2m-1} = \bullet) = \bar{u}$. -/
theorem IsAlternatingSeq.real_odd_true {ν : Measure SiteConfig} (hν : IsAlternatingSeq ν)
    (m : ℤ) :
    ν.real {ξ : SiteConfig | ξ (2 * m - 1) = true} = probCompl (altHoleProb ν) := by
  have : IsProbabilityMeasure ν := hν.1
  simpa using (real_site_compl ν (2 * m - 1) false).trans
    (congrArg probCompl (hν.real_odd_false m))

/-- **Eq. (2), horizontal hole (`eq-u`, `cs-problem_jms.tex:1011`)**:
$P(\xi_{2m} = \circ) = \bar{u}$. -/
theorem IsAlternatingSeq.real_even_false {ν : Measure SiteConfig}
    (hν : IsAlternatingSeq ν) (m : ℤ) :
    ν.real {ξ : SiteConfig | ξ (2 * m) = false} = probCompl (altHoleProb ν) := by
  have : IsProbabilityMeasure ν := hν.1
  simpa using (real_site_compl ν (2 * m) true).trans (congrArg probCompl (hν.real_even_true m))

/-- **Proposition 3 (`cs-problem_jms.tex:1018–1030`, general probability space)**: for any
stationary cell distribution with alternating marginals `P(L = false) = u` and `P(B = true) = u`,
the peak flux complement equals `2 * u`. -/
theorem cellFluxCompl_eq_two_mul_of_stationary {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {L T C : Ω → Bool} (hL : Measurable L) (hT : Measurable T)
    (hC : Measurable C) {u : ℝ} (hL0 : μ.real {ω | L ω = false} = u)
    (hB1 : μ.real {ω | (cellStep (C ω) (L ω) (T ω)).1 = true} = u) :
    cellFluxCompl μ L T C = 2 * u := by
  rw [cellFluxCompl_eq_bot_true_add_left_false μ hL hT hC, hB1, hL0]; ring

/-- **Proposition 3 (`cs-problem_jms.tex:1018–1030`, general probability space)**: corresponding
cell flux `cellFlux = 1 - 2 * u`. -/
theorem cellFlux_eq_one_sub_two_mul_of_stationary {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {L T C : Ω → Bool} (hL : Measurable L) (hT : Measurable T)
    (hC : Measurable C) {u : ℝ} (hL0 : μ.real {ω | L ω = false} = u)
    (hB1 : μ.real {ω | (cellStep (C ω) (L ω) (T ω)).1 = true} = u) :
    cellFlux μ L T C = 1 - 2 * u := by
  have hc := cellFluxCompl_eq_two_mul_of_stationary μ hL hT hC hL0 hB1
  rw [cellFluxCompl_def, probCompl_def] at hc; linarith

/-- **Proposition 3 (`cs-problem_jms.tex:1018–1030`, Model $B$ specialization)**: when an
alternating sequence `ν` satisfies half-step stationarity
`(modelBHalfEvenKernel ∘ₘ ν) = Measure.map (fun ξ s ↦ ξ (s + 1)) ν`, the cell flux complement is
`2 * altHoleProb ν`. -/
theorem modelB_cellFluxCompl_eq_two_mul_of_stationary {ν : Measure SiteConfig}
    (hν : IsAlternatingSeq ν) {p₀ p₁ p₂ p₃ : ℝ} (h₀ : p₀ ∈ Set.Icc (0 : ℝ) 1)
    (h₁ : p₁ ∈ Set.Icc (0 : ℝ) 1) (h₂ : p₂ ∈ Set.Icc (0 : ℝ) 1) (h₃ : p₃ ∈ Set.Icc (0 : ℝ) 1)
    (hstat : (modelBHalfEvenKernel p₀ p₁ p₂ p₃ h₀ h₁ h₂ h₃ ∘ₘ ν) =
      Measure.map (fun ξ s ↦ ξ (s + 1)) ν) (m : ℤ) :
    cellFluxCompl (ν ⊗ₘ modelBCellsKernel p₀ p₁ p₂ p₃ h₀ h₁ h₂ h₃)
        (fun ω ↦ ω.1 (2 * m - 1)) (fun ω ↦ ω.1 (2 * m)) (fun ω ↦ ω.2 m) =
      2 * altHoleProb ν := by
  have : IsProbabilityMeasure ν := hν.1
  let μ := ν ⊗ₘ modelBCellsKernel p₀ p₁ p₂ p₃ h₀ h₁ h₂ h₃
  have hL0 : μ.real {ω | ω.1 (2 * m - 1) = false} = altHoleProb ν := by
    have hs0 : MeasurableSet {ξ : SiteConfig | ξ (2 * m - 1) = false} :=
      (measurableSet_singleton false).preimage (measurable_pi_apply (2 * m - 1))
    rw [show {ω : SiteConfig × (ℤ → Bool) | ω.1 (2 * m - 1) = false} =
        Prod.fst ⁻¹' {ξ : SiteConfig | ξ (2 * m - 1) = false} from rfl,
      ← map_measureReal_apply measurable_fst hs0]
    change μ.fst.real _ = _; rw [Measure.fst_compProd]; exact hν.real_odd_false m
  have hB1 : μ.real {ω | (cellStep (ω.2 m) (ω.1 (2 * m - 1)) (ω.1 (2 * m))).1 = true} =
      altHoleProb ν := by
    let f : SiteConfig × (ℤ → Bool) → SiteConfig := fun ω ↦ halfStepEven ω.2 ω.1
    have hmap_f : μ.map f = modelBHalfEvenKernel p₀ p₁ p₂ p₃ h₀ h₁ h₂ h₃ ∘ₘ ν := by
      dsimp only [μ]
      rw [Measure.compProd_eq_comp_prod, Measure.map_comp ν _ measurable_halfStepEven]; rfl
    have hs1 : MeasurableSet {ξ : SiteConfig | ξ (2 * m - 1) = true} :=
      (measurableSet_singleton true).preimage (measurable_pi_apply (2 * m - 1))
    rw [show {ω : SiteConfig × (ℤ → Bool) |
        (cellStep (ω.2 m) (ω.1 (2 * m - 1)) (ω.1 (2 * m))).1 = true} =
        f ⁻¹' {ξ : SiteConfig | ξ (2 * m - 1) = true} by ext ω; simp [f, halfStepEven_odd],
      ← map_measureReal_apply measurable_halfStepEven hs1, hmap_f, hstat,
      map_measureReal_apply (Measurable.of_eval fun s ↦ measurable_pi_apply (s + 1)) hs1,
      show (fun (ξ : SiteConfig) s ↦ ξ (s + 1)) ⁻¹' {ξ : SiteConfig | ξ (2 * m - 1) = true} =
        {ξ : SiteConfig | ξ (2 * m) = true} by ext ξ; simp [show 2 * m - 1 + 1 = 2 * m by ring]]
    exact hν.real_even_true m
  exact cellFluxCompl_eq_two_mul_of_stationary μ ((measurable_pi_apply (2 * m - 1)).comp
    measurable_fst) ((measurable_pi_apply (2 * m)).comp measurable_fst)
    ((measurable_pi_apply m).comp measurable_snd) hL0 hB1

/-- **Proposition 3 (`cs-problem_jms.tex:1018–1030`, Model $B$ flux)**: corresponding cell flux
`cellFlux = 1 - 2 * altHoleProb ν`. -/
theorem modelB_cellFlux_eq_one_sub_two_mul_of_stationary {ν : Measure SiteConfig}
    (hν : IsAlternatingSeq ν) {p₀ p₁ p₂ p₃ : ℝ} (h₀ : p₀ ∈ Set.Icc (0 : ℝ) 1)
    (h₁ : p₁ ∈ Set.Icc (0 : ℝ) 1) (h₂ : p₂ ∈ Set.Icc (0 : ℝ) 1) (h₃ : p₃ ∈ Set.Icc (0 : ℝ) 1)
    (hstat : (modelBHalfEvenKernel p₀ p₁ p₂ p₃ h₀ h₁ h₂ h₃ ∘ₘ ν) =
      Measure.map (fun ξ s ↦ ξ (s + 1)) ν) (m : ℤ) :
    cellFlux (ν ⊗ₘ modelBCellsKernel p₀ p₁ p₂ p₃ h₀ h₁ h₂ h₃)
        (fun ω ↦ ω.1 (2 * m - 1)) (fun ω ↦ ω.1 (2 * m)) (fun ω ↦ ω.2 m) =
      1 - 2 * altHoleProb ν := by
  have hc := modelB_cellFluxCompl_eq_two_mul_of_stationary hν h₀ h₁ h₂ h₃ hstat m
  rw [cellFluxCompl_def, probCompl_def] at hc; linarith

/-! ### Section 7.4: AB sequences (`def-ab`), Theorem 1 (`th-b-inv`), and B(1/2) -/

/-- An **AB (alternating Bernoulli) sequence** (`def-ab`, `cs-problem_jms.tex:1045–1051`): an
alternating sequence whose site random variables `ξ s` (`s ∈ ℤ`) are mutually independent. -/
def IsABSeq (ν : Measure SiteConfig) : Prop :=
  IsAlternatingSeq ν ∧ ProbabilityTheory.iIndepFun (fun (s : ℤ) (ξ : SiteConfig) ↦ ξ s) ν

lemma isABSeq_def (ν : Measure SiteConfig) :
    IsABSeq ν ↔
      IsAlternatingSeq ν ∧ ProbabilityTheory.iIndepFun (fun (s : ℤ) (ξ : SiteConfig) ↦ ξ s) ν :=
  Iff.rfl

lemma IsABSeq.isAlternatingSeq {ν : Measure SiteConfig} (hν : IsABSeq ν) :
    IsAlternatingSeq ν := hν.1

/-- Canonical AB product measure with hole probability `u ∈ [0, 1]` at odd (vertical) sites and
particle probability `u` at even (horizontal) sites. -/
noncomputable def abMeasure (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) 1) : Measure SiteConfig :=
  Measure.infinitePi fun s : ℤ ↦
    if Even s then bernoulliBoolMeasure_of_Icc u hu
    else bernoulliBoolMeasure_of_Icc (probCompl u) (probCompl_mem_Icc hu)

lemma abMeasure_def (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    abMeasure u hu = Measure.infinitePi fun s : ℤ ↦
      if Even s then bernoulliBoolMeasure_of_Icc u hu
      else bernoulliBoolMeasure_of_Icc (probCompl u) (probCompl_mem_Icc hu) := by rfl

instance instIsProbabilityMeasure_abMeasure (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    IsProbabilityMeasure (abMeasure u hu) := by rw [abMeasure_def]; infer_instance

private lemma infinitePi_map_perm_flip {σ : ℤ ≃ ℤ} (g : ℤ → Bool → Bool)
    (hg : ∀ s, Measurable (g s)) (μ ν : ℤ → Measure Bool) [∀ s, IsProbabilityMeasure (μ s)]
    (hstep : ∀ s, (μ (σ s)).map (g s) = ν s) :
    (Measure.infinitePi μ).map (fun ξ s ↦ g s (ξ (σ s))) = Measure.infinitePi ν := by
  let e := MeasurableEquiv.piCongrLeft (fun _ : ℤ ↦ Bool) σ.symm
  have he (ξ : SiteConfig) (s : ℤ) : e ξ s = ξ (σ s) := by
    simpa [e, MeasurableEquiv.coe_piCongrLeft] using
      Equiv.piCongrLeft_apply_apply (fun _ : ℤ ↦ Bool) σ.symm ξ (σ s)
  have h1 : (fun ξ : SiteConfig ↦ fun s ↦ g s (ξ (σ s))) = (fun ξ s ↦ g s (ξ s)) ∘ e := by
    ext ξ s; exact (congrArg (g s) (he ξ s)).symm
  have hpi : (Measure.infinitePi μ).map e = Measure.infinitePi (fun s ↦ μ (σ s)) := by
    simpa [show (fun i ↦ μ (σ (σ.symm i))) = μ by ext1 i; simp] using
      Measure.infinitePi_map_piCongrLeft (fun s ↦ μ (σ s)) σ.symm
  have hm_g : Measurable (fun (ξ : SiteConfig) s ↦ g s (ξ s)) :=
    Measurable.of_eval fun s ↦ (hg s).comp (measurable_pi_apply s)
  rw [h1, ← Measure.map_map hm_g e.measurable, hpi, Measure.infinitePi_map_pi _ hg]
  exact congrArg Measure.infinitePi (funext hstep)

private lemma abMeasure_map_shift {σ : ℤ ≃ ℤ} (hσ : ∀ s, Even (σ s) ↔ ¬ Even s)
    (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    (abMeasure u hu).map (fun ξ s ↦ ξ (σ s)) =
      abMeasure (probCompl u) (probCompl_mem_Icc hu) := by
  rw [abMeasure_def, abMeasure_def]
  refine infinitePi_map_perm_flip (σ := σ) (fun _ ↦ id) (fun _ ↦ measurable_id) _ _ fun s ↦ ?_
  rw [Measure.map_id]; by_cases hs : Even s <;> simp [hs, hσ s]

private lemma abMeasure_map_flip {σ : ℤ ≃ ℤ} (hσ : ∀ s, Even (σ s) ↔ ¬ Even s)
    (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    (abMeasure u hu).map (fun ξ s ↦ !(ξ (σ s))) = abMeasure u hu := by
  rw [abMeasure_def]
  refine infinitePi_map_perm_flip (σ := σ) (fun _ ↦ Bool.not)
    (fun _ ↦ measurable_of_finite Bool.not) _ _ fun s ↦ ?_
  by_cases hs : Even s <;> simp [hs, hσ s, map_not_bernoulliBoolMeasure_of_Icc]

lemma abMeasure_map_shiftLeft (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    (abMeasure u hu).map (fun ξ s ↦ ξ (s + 1)) =
      abMeasure (probCompl u) (probCompl_mem_Icc hu) :=
  abMeasure_map_shift (σ := Equiv.addRight (1 : ℤ)) (fun s ↦ by simp) u hu

lemma abMeasure_map_shiftRight (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    (abMeasure u hu).map (fun ξ s ↦ ξ (s - 1)) =
      abMeasure (probCompl u) (probCompl_mem_Icc hu) :=
  abMeasure_map_shift (σ := Equiv.subRight (1 : ℤ)) (fun s ↦ by simp) u hu

lemma abMeasure_map_shiftFlip (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    Measure.map shiftFlipConfig (abMeasure u hu) = abMeasure u hu := by
  rw [show shiftFlipConfig = fun (ξ : SiteConfig) s ↦ !(ξ (s + 1)) from
    funext fun ξ ↦ funext (shiftFlipConfig_apply ξ)]
  exact abMeasure_map_flip (σ := Equiv.addRight (1 : ℤ)) (fun s ↦ by simp) u hu

lemma abMeasure_map_revFlip (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    Measure.map revFlipConfig (abMeasure u hu) = abMeasure u hu := by
  let σ : ℤ ≃ ℤ := ⟨fun s ↦ 1 - s, fun s ↦ 1 - s, fun s ↦ by ring, fun s ↦ by ring⟩
  rw [show revFlipConfig = fun (ξ : SiteConfig) s ↦ !(ξ (σ s)) from
    funext fun ξ ↦ funext (revFlipConfig_apply ξ)]
  exact abMeasure_map_flip (σ := σ) (fun s ↦ by simp [σ, Int.even_sub]) u hu

theorem isAlternatingSeq_abMeasure (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    IsAlternatingSeq (abMeasure u hu) :=
  ⟨inferInstance, abMeasure_map_shiftFlip u hu, abMeasure_map_revFlip u hu⟩

/-- The canonical product measure `abMeasure u hu` is an AB sequence. -/
theorem isABSeq_abMeasure (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) 1) : IsABSeq (abMeasure u hu) :=
  ⟨isAlternatingSeq_abMeasure u hu,
    by rw [abMeasure_def]; exact iIndepFun_infinitePi (fun _ ↦ measurable_id)⟩

/-- The hole marginal parameter of `abMeasure u hu` is `u`. -/
@[simp] theorem altHoleProb_abMeasure (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    altHoleProb (abMeasure u hu) = u := by
  rw [altHoleProb_def, abMeasure_def,
    show {ξ : SiteConfig | ξ (-1) = false} = (Function.eval (-1) : SiteConfig → Bool) ⁻¹' {false}
      from rfl,
    ← map_measureReal_apply (measurable_pi_apply (-1)) (measurableSet_singleton false),
    Measure.infinitePi_map_eval]
  simp [show ¬ Even (-1 : ℤ) by rintro ⟨k, hk⟩; omega]

/-- **Characterization of AB sequences (`cs-problem_jms.tex:1053–1054`)**: every AB sequence `ν`
coincides with `abMeasure (altHoleProb ν)`. -/
theorem eq_abMeasure_of_isABSeq {ν : Measure SiteConfig} (hν : IsABSeq ν) :
    ν = abMeasure (altHoleProb ν)
      (@altHoleProb_mem_Icc ν hν.isAlternatingSeq.isProbabilityMeasure) := by
  have : IsProbabilityMeasure ν := hν.1.1
  have hpi := hν.2.map_fun_eq_infinitePi_map (fun s ↦ measurable_pi_apply s)
  rw [show (fun (ξ : SiteConfig) s ↦ ξ s) = id from rfl, Measure.map_id] at hpi
  nth_rw 1 [hpi]; rw [abMeasure_def]
  refine congrArg Measure.infinitePi (funext fun s ↦ Measure.ext_of_singleton fun b ↦ ?_)
  refine (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp ?_
  rw [← Measure.real_def, ← Measure.real_def,
    map_measureReal_apply (measurable_pi_apply s) (measurableSet_singleton b)]
  change ν.real {ξ : SiteConfig | ξ s = b} = _
  rcases Int.even_or_odd s with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · rw [show m + m = 2 * m by ring, ite_eq_left_iff.mpr fun h ↦ absurd ⟨m, by ring⟩ h]
    cases b <;> simp [hν.1.real_even_false m, hν.1.real_even_true m]
  · have hnev : ¬ Even (2 * m + 1) := by rintro ⟨k, hk⟩; omega
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnev, show 2 * m + 1 = 2 * (m + 1) - 1 by ring]
    cases b <;> simp [hν.1.real_odd_false (m + 1), hν.1.real_odd_true (m + 1),
      probCompl_probCompl]

private noncomputable def abEvenPairMeasure (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    Measure (Bool × Bool) :=
  (bernoulliBoolMeasure_of_Icc (probCompl u) (probCompl_mem_Icc hu)).prod
    (bernoulliBoolMeasure_of_Icc u hu)

private instance instIsProbabilityMeasure_abEvenPairMeasure (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    IsProbabilityMeasure (abEvenPairMeasure u hu) := by
  dsimp only [abEvenPairMeasure]; infer_instance

private lemma abEvenPairMeasure_real_singleton (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) 1) (a b : Bool) :
    (abEvenPairMeasure u hu).real {(a, b)} =
      (if a then probCompl u else u) * (if b then u else probCompl u) := by
  rw [abEvenPairMeasure, Measure.real_def, ← Set.singleton_prod_singleton, Measure.prod_prod,
    ENNReal.toReal_mul, ← Measure.real_def, ← Measure.real_def]
  cases a <;> cases b <;> simp

private def eEven : ℤ × Bool ≃ ℤ where
  toFun p := if p.2 then 2 * p.1 else 2 * p.1 - 1
  invFun s := if Even s then (s / 2, true) else ((s + 1) / 2, false)
  left_inv := fun ⟨m, b⟩ ↦ by
    cases b
    · simp [show ¬ Even (2 * m - 1) by rintro ⟨k, hk⟩; omega]
    · simp [show 2 * m / 2 = m by omega]
  right_inv s := by
    rcases Int.even_or_odd s with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · simp [show (m + m) / 2 = m by omega, two_mul]
    · simp [show ¬ Even (2 * m + 1) by rintro ⟨k, hk⟩; omega,
        show (2 * m + 1 + 1) / 2 = m + 1 by omega]; ring

private lemma even_eEven_iff (m : ℤ) (b : Bool) : Even (eEven (m, b)) ↔ b = true := by
  cases b
  · exact ⟨fun ⟨k, hk⟩ ↦ by simp [eEven] at hk; omega, fun h ↦ Bool.false_ne_true h |>.elim⟩
  · exact ⟨fun _ ↦ rfl, fun _ ↦ ⟨m, by simp [eEven]; ring⟩⟩

private lemma abMeasure_map_evenPairPack (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    (abMeasure u hu).map evenPairPack =
      Measure.infinitePi (fun _ : ℤ ↦ abEvenPairMeasure u hu) := by
  let μs : ℤ → Measure Bool := fun s ↦
    if Even s then bernoulliBoolMeasure_of_Icc u hu
    else bernoulliBoolMeasure_of_Icc (probCompl u) (probCompl_mem_Icc hu)
  let μp : ℤ → Bool → Measure Bool := fun _ b ↦
    if b = true then bernoulliBoolMeasure_of_Icc u hu
    else bernoulliBoolMeasure_of_Icc (probCompl u) (probCompl_mem_Icc hu)
  let e := MeasurableEquiv.piCongrLeft (fun _ : ℤ × Bool ↦ Bool) eEven.symm
  have he (ξ : SiteConfig) (p : ℤ × Bool) : e ξ p = ξ (eEven p) := by
    simpa [e, MeasurableEquiv.coe_piCongrLeft] using
      Equiv.piCongrLeft_apply_apply (fun _ : ℤ × Bool ↦ Bool) eEven.symm ξ (eEven p)
  have hpi : (abMeasure u hu).map e = Measure.infinitePi (fun p : ℤ × Bool ↦ μp p.1 p.2) := by
    rw [abMeasure_def, ← show (fun p : ℤ × Bool ↦ μs (eEven p)) = fun p : ℤ × Bool ↦ μp p.1 p.2 by
      ext1 ⟨m, b⟩; cases b <;> simp [μs, μp, even_eEven_iff]]
    simpa [show (fun i ↦ μs (eEven (eEven.symm i))) = μs by ext1 i; simp] using
      Measure.infinitePi_map_piCongrLeft (fun p ↦ μs (eEven p)) eEven.symm
  let pairOfFun : (Bool → Bool) → Bool × Bool := fun f ↦ (f false, f true)
  have hpair_meas : Measurable pairOfFun :=
    (measurable_pi_apply false).prodMk (measurable_pi_apply true)
  have hm_pf : Measurable (fun (y : ℤ → Bool → Bool) m ↦ pairOfFun (y m)) :=
    measurable_pi_iff.mpr fun m ↦ hpair_meas.comp (measurable_pi_apply m)
  have hcomp_fn : evenPairPack = (fun (y : ℤ → Bool → Bool) m ↦ pairOfFun (y m)) ∘
      (MeasurableEquiv.curry ℤ Bool Bool ∘ e) := by
    ext ξ m : 2; change (ξ (2 * m - 1), ξ (2 * m)) = (e ξ (m, false), e ξ (m, true))
    rw [he, he]; simp [eEven]
  rw [hcomp_fn, ← Measure.map_map hm_pf
      ((MeasurableEquiv.curry ℤ Bool Bool).measurable.comp e.measurable),
    ← Measure.map_map (MeasurableEquiv.curry ℤ Bool Bool).measurable e.measurable,
    hpi, Measure.infinitePi_map_curry μp, Measure.infinitePi_map_pi _ fun _ ↦ hpair_meas]
  refine congrArg Measure.infinitePi (funext fun _ ↦ Measure.ext_of_singleton fun ⟨a, b⟩ ↦ ?_)
  rw [Measure.map_apply hpair_meas (measurableSet_singleton (a, b)),
    show pairOfFun ⁻¹' {(a, b)} =
      ((Finset.univ : Finset Bool) : Set Bool).pi (fun c ↦ if c then {b} else {a}) by
      ext f; simp [pairOfFun, Prod.ext_iff, and_comm],
    Measure.infinitePi_pi _ (fun _ _ ↦ by split_ifs <;> exact measurableSet_singleton _),
    Fintype.prod_bool, abEvenPairMeasure, ← Set.singleton_prod_singleton, Measure.prod_prod,
    mul_comm]; simp [μp]

private noncomputable def modelBExitPi (p₀ p₁ p₂ p₃ : ℝ) (h₀ : p₀ ∈ Set.Icc (0 : ℝ) 1)
    (h₁ : p₁ ∈ Set.Icc (0 : ℝ) 1) (h₂ : p₂ ∈ Set.Icc (0 : ℝ) 1) (h₃ : p₃ ∈ Set.Icc (0 : ℝ) 1)
    (y : ℤ → Bool × Bool) : Measure (ℤ → Bool × Bool) :=
  Measure.infinitePi fun m : ℤ ↦ modelBExitMeasure p₀ p₁ p₂ p₃ h₀ h₁ h₂ h₃ (y m).1 (y m).2

private lemma measurable_modelBExitPi (p₀ p₁ p₂ p₃ : ℝ) (h₀ : p₀ ∈ Set.Icc (0 : ℝ) 1)
    (h₁ : p₁ ∈ Set.Icc (0 : ℝ) 1) (h₂ : p₂ ∈ Set.Icc (0 : ℝ) 1) (h₃ : p₃ ∈ Set.Icc (0 : ℝ) 1) :
    Measurable (modelBExitPi p₀ p₁ p₂ p₃ h₀ h₁ h₂ h₃) :=
  measurable_infinitePi_indexed _ fun m s _ ↦ (measurable_of_finite fun ab : Bool × Bool ↦
    modelBExitMeasure p₀ p₁ p₂ p₃ h₀ h₁ h₂ h₃ ab.1 ab.2 s).comp (measurable_pi_apply m)

private lemma modelBHalfEvenKernel_comp_eq (ν : Measure SiteConfig)
    (p₀ p₁ p₂ p₃ : ℝ) (h₀ : p₀ ∈ Set.Icc (0 : ℝ) 1) (h₁ : p₁ ∈ Set.Icc (0 : ℝ) 1)
    (h₂ : p₂ ∈ Set.Icc (0 : ℝ) 1) (h₃ : p₃ ∈ Set.Icc (0 : ℝ) 1) :
    (modelBHalfEvenKernel p₀ p₁ p₂ p₃ h₀ h₁ h₂ h₃ ∘ₘ ν) =
      ((ν.map evenPairPack).bind (modelBExitPi p₀ p₁ p₂ p₃ h₀ h₁ h₂ h₃)).map evenPairUnpack := by
  have hker : ⇑(modelBHalfEvenKernel p₀ p₁ p₂ p₃ h₀ h₁ h₂ h₃) =
      fun ξ ↦ (modelBExitPi p₀ p₁ p₂ p₃ h₀ h₁ h₂ h₃ (evenPairPack ξ)).map evenPairUnpack :=
    funext (modelBHalfEvenKernel_eq_map_exit p₀ p₁ p₂ p₃ h₀ h₁ h₂ h₃)
  have hf : Measurable (fun ξ ↦ modelBExitPi p₀ p₁ p₂ p₃ h₀ h₁ h₂ h₃ (evenPairPack ξ)) :=
    (measurable_modelBExitPi p₀ p₁ p₂ p₃ h₀ h₁ h₂ h₃).comp measurable_evenPairPack
  change ν.bind ⇑(modelBHalfEvenKernel p₀ p₁ p₂ p₃ h₀ h₁ h₂ h₃) = _
  rw [hker, ← Measure.map_bind hf.aemeasurable measurable_evenPairUnpack.aemeasurable,
    Measure.bind_map measurable_evenPairPack.aemeasurable
      (measurable_modelBExitPi p₀ p₁ p₂ p₃ h₀ h₁ h₂ h₃).aemeasurable]

private lemma infinitePi_bind_modelBExitPi (μ : Measure (Bool × Bool)) [IsProbabilityMeasure μ]
    (p₀ p₁ p₂ p₃ : ℝ) (h₀ : p₀ ∈ Set.Icc (0 : ℝ) 1) (h₁ : p₁ ∈ Set.Icc (0 : ℝ) 1)
    (h₂ : p₂ ∈ Set.Icc (0 : ℝ) 1) (h₃ : p₃ ∈ Set.Icc (0 : ℝ) 1) :
    (Measure.infinitePi (fun _ : ℤ ↦ μ)).bind (modelBExitPi p₀ p₁ p₂ p₃ h₀ h₁ h₂ h₃) =
      Measure.infinitePi fun _ : ℤ ↦
        μ.bind fun ab ↦ modelBExitMeasure p₀ p₁ p₂ p₃ h₀ h₁ h₂ h₃ ab.1 ab.2 := by
  let Q := μ.bind fun ab ↦ modelBExitMeasure p₀ p₁ p₂ p₃ h₀ h₁ h₂ h₃ ab.1 ab.2
  have hQ : IsProbabilityMeasure Q :=
    ⟨by rw [Measure.bind_apply MeasurableSet.univ (measurable_of_finite _).aemeasurable]; simp⟩
  refine Measure.eq_infinitePi (fun _ : ℤ ↦ Q) fun s t ht ↦ ?_
  rw [Measure.bind_apply (MeasurableSet.pi s.countable_toSet fun _ _ ↦ ht _)
    (measurable_modelBExitPi p₀ p₁ p₂ p₃ h₀ h₁ h₂ h₃).aemeasurable]
  simp_rw [show ∀ y : ℤ → Bool × Bool, modelBExitPi p₀ p₁ p₂ p₃ h₀ h₁ h₂ h₃ y ((s : Set ℤ).pi t) =
      ∏ m ∈ s, modelBExitMeasure p₀ p₁ p₂ p₃ h₀ h₁ h₂ h₃ (y m).1 (y m).2 (t m)
    from fun y ↦ Measure.infinitePi_pi _ (fun m _ ↦ ht m)]
  let g : ℤ → Bool × Bool → ENNReal :=
    fun m ab ↦ modelBExitMeasure p₀ p₁ p₂ p₃ h₀ h₁ h₂ h₃ ab.1 ab.2 (t m)
  have hl := lintegral_prod_eq_prod_lintegral_of_indepFun s
    (fun m (ω : ℤ → Bool × Bool) ↦ g m (ω m))
    (iIndepFun_infinitePi (P := fun _ : ℤ ↦ μ) fun m ↦ measurable_of_finite (g m))
    (fun m ↦ (measurable_of_finite (g m)).comp (measurable_pi_apply m))
  refine hl.trans (Finset.prod_congr rfl fun m _ ↦ ?_)
  rw [← lintegral_map (measurable_of_finite (g m)) (measurable_pi_apply m),
    Measure.infinitePi_map_eval, Measure.bind_apply (ht m) (measurable_of_finite _).aemeasurable]

private lemma abEvenPairMeasure_bind_exit_eq_iff (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) 1)
    (p₀ p₁ p₂ p₃ : ℝ) (h₀ : p₀ ∈ Set.Icc (0 : ℝ) 1) (h₁ : p₁ ∈ Set.Icc (0 : ℝ) 1)
    (h₂ : p₂ ∈ Set.Icc (0 : ℝ) 1) (h₃ : p₃ ∈ Set.Icc (0 : ℝ) 1) :
    (abEvenPairMeasure u hu).bind
        (fun ab ↦ modelBExitMeasure p₀ p₁ p₂ p₃ h₀ h₁ h₂ h₃ ab.1 ab.2) =
      abEvenPairMeasure (probCompl u) (probCompl_mem_Icc hu) ↔
      u ^ 2 = (probCompl u) ^ 2 * probCompl p₂ := by
  let Q := (abEvenPairMeasure u hu).bind
    fun ab ↦ modelBExitMeasure p₀ p₁ p₂ p₃ h₀ h₁ h₂ h₃ ab.1 ab.2
  let R := abEvenPairMeasure (probCompl u) (probCompl_mem_Icc hu)
  have hQ : IsProbabilityMeasure Q :=
    ⟨by rw [Measure.bind_apply MeasurableSet.univ (measurable_of_finite _).aemeasurable]; simp⟩
  have hcalc (x y : Bool) : Q.real {(x, y)} = ∑ a : Bool, ∑ b : Bool,
      (modelBExitMeasure p₀ p₁ p₂ p₃ h₀ h₁ h₂ h₃ a b).real {(x, y)} *
        (abEvenPairMeasure u hu).real {(a, b)} := by
    rw [Measure.real_def, Measure.bind_apply (measurableSet_singleton (x, y))
        (measurable_of_finite _).aemeasurable, lintegral_fintype, Fintype.sum_prod_type,
      ENNReal.toReal_sum fun _ _ ↦ ENNReal.sum_ne_top.mpr fun _ _ ↦
        ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [ENNReal.toReal_sum fun _ _ ↦
      ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)]
    simp_rw [ENNReal.toReal_mul, ← Measure.real_def]
  have hex (a b x y : Bool) : (modelBExitMeasure p₀ p₁ p₂ p₃ h₀ h₁ h₂ h₃ a b).real {(x, y)} =
      match a, b, x, y with
      | false, false, false, false => 1 | false, true, false, true => 1
      | true, true, true, true => 1 | true, false, false, true => p₂
      | true, false, true, false => probCompl p₂ | _, _, _, _ => 0 := by
    cases a <;> cases b <;> cases x <;> cases y <;>
      simp [modelBExitMeasure_false_false, modelBExitMeasure_false_true,
        modelBExitMeasure_true_false, modelBExitMeasure_true_true, Measure.real_def,
        ENNReal.toReal_ofReal h₂.1, ENNReal.toReal_ofReal (probCompl_nonneg h₂.2)]
  have hQxy (x y : Bool) : Q.real {(x, y)} = match x, y with
      | false, false => u * probCompl u | false, true => u ^ 2 + (probCompl u) ^ 2 * p₂
      | true, false => (probCompl u) ^ 2 * probCompl p₂ | true, true => probCompl u * u := by
    rw [hcalc, Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
    simp only [hex, abEvenPairMeasure_real_singleton]; cases x <;> cases y <;> simp <;> ring
  have hRxy (x y : Bool) : R.real {(x, y)} = match x, y with
      | false, false => probCompl u * u | false, true => (probCompl u) ^ 2
      | true, false => u ^ 2 | true, true => u * probCompl u := by
    rw [abEvenPairMeasure_real_singleton]; cases x <;> cases y <;> simp <;> ring
  rw [show Q = R ↔ ∀ x y : Bool, Q.real {(x, y)} = R.real {(x, y)} from
    ⟨fun h x y ↦ by rw [h], fun h ↦ Measure.ext_of_singleton fun ⟨x, y⟩ ↦
      (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp (h x y)⟩]
  refine ⟨fun h ↦ by have ht := h true false; rw [hQxy, hRxy] at ht; exact ht.symm,
    fun h x y ↦ ?_⟩
  cases x <;> cases y <;> rw [hQxy, hRxy] <;> simp only [h, probCompl_def] <;> ring

/-- **Theorem 1 (`th-b-inv`, `cs-problem_jms.tex:1072–1091`), even half-step**: the even half-step
of generalized Model $B$ maps `abMeasure u` to `abMeasure (probCompl u)` (its unit shift) iff
Eq. (3) (`eq-BI`: $u^2 = \bar{u}^2 \bar{p}_2$) holds. -/
theorem halfStepEvenKernel_comp_abMeasure_iff (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) 1)
    (p₀ p₁ p₂ p₃ : ℝ) (h₀ : p₀ ∈ Set.Icc (0 : ℝ) 1) (h₁ : p₁ ∈ Set.Icc (0 : ℝ) 1)
    (h₂ : p₂ ∈ Set.Icc (0 : ℝ) 1) (h₃ : p₃ ∈ Set.Icc (0 : ℝ) 1) :
    (modelBHalfEvenKernel p₀ p₁ p₂ p₃ h₀ h₁ h₂ h₃ ∘ₘ abMeasure u hu) =
        abMeasure (probCompl u) (probCompl_mem_Icc hu) ↔
      u ^ 2 = (probCompl u) ^ 2 * probCompl p₂ := by
  rw [modelBHalfEvenKernel_comp_eq, abMeasure_map_evenPairPack, infinitePi_bind_modelBExitPi]
  let Q := (abEvenPairMeasure u hu).bind
    fun ab ↦ modelBExitMeasure p₀ p₁ p₂ p₃ h₀ h₁ h₂ h₃ ab.1 ab.2
  let R := abEvenPairMeasure (probCompl u) (probCompl_mem_Icc hu)
  have hQ : IsProbabilityMeasure Q :=
    ⟨by rw [Measure.bind_apply MeasurableSet.univ (measurable_of_finite _).aemeasurable]; simp⟩
  have hR : abMeasure (probCompl u) (probCompl_mem_Icc hu) =
      (Measure.infinitePi (fun _ : ℤ ↦ R)).map evenPairUnpack := by
    rw [← abMeasure_map_evenPairPack (probCompl u) (probCompl_mem_Icc hu),
      Measure.map_map measurable_evenPairUnpack measurable_evenPairPack,
      show evenPairUnpack ∘ evenPairPack = id from funext evenPairUnpack_evenPairPack,
      Measure.map_id]
  have hiff : (Measure.infinitePi (fun _ : ℤ ↦ Q)).map evenPairUnpack =
        (Measure.infinitePi (fun _ : ℤ ↦ R)).map evenPairUnpack ↔ Q = R := by
    refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩
    have hm := congrArg (fun m ↦ (m.map evenPairPack).map (Function.eval 0)) h
    simpa [Measure.map_map measurable_evenPairPack measurable_evenPairUnpack,
      show evenPairPack ∘ evenPairUnpack = id from funext evenPairPack_evenPairUnpack,
      Measure.infinitePi_map_eval] using hm
  change (Measure.infinitePi (fun _ : ℤ ↦ Q)).map evenPairUnpack = _ ↔ _
  rw [hR, hiff]
  exact abEvenPairMeasure_bind_exit_eq_iff u hu p₀ p₁ p₂ p₃ h₀ h₁ h₂ h₃

/-- **Theorem 1 (`th-b-inv`)**, odd half-step: the odd half-step maps
`abMeasure (probCompl u)` back to `abMeasure u` iff Eq. (3) holds. -/
theorem halfStepOddKernel_comp_abMeasure_compl_iff (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) 1)
    (p₀ p₁ p₂ p₃ : ℝ) (h₀ : p₀ ∈ Set.Icc (0 : ℝ) 1) (h₁ : p₁ ∈ Set.Icc (0 : ℝ) 1)
    (h₂ : p₂ ∈ Set.Icc (0 : ℝ) 1) (h₃ : p₃ ∈ Set.Icc (0 : ℝ) 1) :
    (modelBHalfOddKernel p₀ p₁ p₂ p₃ h₀ h₁ h₂ h₃ ∘ₘ
        abMeasure (probCompl u) (probCompl_mem_Icc hu)) = abMeasure u hu ↔
      u ^ 2 = (probCompl u) ^ 2 * probCompl p₂ := by
  let shiftL : SiteConfig → SiteConfig := fun ξ s ↦ ξ (s + 1)
  let shiftR : SiteConfig → SiteConfig := fun ξ s ↦ ξ (s - 1)
  let K := modelBHalfEvenKernel p₀ p₁ p₂ p₃ h₀ h₁ h₂ h₃
  have hmL : Measurable shiftL := Measurable.of_eval fun s ↦ measurable_pi_apply (s + 1)
  have hmR : Measurable shiftR := Measurable.of_eval fun s ↦ measurable_pi_apply (s - 1)
  have hmKL : Measurable (fun ξ ↦ K (shiftL ξ)) := K.measurable.comp hmL
  have hker : ⇑(modelBHalfOddKernel p₀ p₁ p₂ p₃ h₀ h₁ h₂ h₃) =
      fun ξ ↦ (K (shiftL ξ)).map shiftR :=
    funext (modelBHalfOddKernel_eq_map_halfStepEven p₀ p₁ p₂ p₃ h₀ h₁ h₂ h₃)
  have hbind : (modelBHalfOddKernel p₀ p₁ p₂ p₃ h₀ h₁ h₂ h₃ ∘ₘ
        abMeasure (probCompl u) (probCompl_mem_Icc hu)) =
      (K ∘ₘ abMeasure u hu).map shiftR := by
    rw [hker, ← Measure.map_bind hmKL.aemeasurable hmR.aemeasurable,
      ← Measure.bind_map hmL.aemeasurable K.measurable.aemeasurable, abMeasure_map_shiftLeft]
    simp only [probCompl_probCompl]
  have hinv_iff : (K ∘ₘ abMeasure u hu).map shiftR = abMeasure u hu ↔
      (K ∘ₘ abMeasure u hu) = abMeasure (probCompl u) (probCompl_mem_Icc hu) := by
    refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, abMeasure_map_shiftRight]; simp⟩
    have h1 := congrArg (Measure.map shiftL) h
    rwa [Measure.map_map hmL hmR,
      show shiftL ∘ shiftR = id from funext fun ξ ↦ funext fun s ↦ by simp [shiftL, shiftR],
      Measure.map_id, abMeasure_map_shiftLeft] at h1
  rw [hbind, hinv_iff]
  exact halfStepEvenKernel_comp_abMeasure_iff u hu p₀ p₁ p₂ p₃ h₀ h₁ h₂ h₃

/-- **Theorem 1 (`th-b-inv`, `cs-problem_jms.tex:1072–1091`), full diagonal step**:
under Eq. (3) ($u^2 = \bar{u}^2 \bar{p}_2$), `abMeasure u hu` is a time-invariant distribution for
`modelBDiagStepKernel`. -/
theorem diagStepKernel_comp_abMeasure {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1)
    {p₀ p₁ p₂ p₃ : ℝ} (h₀ : p₀ ∈ Set.Icc (0 : ℝ) 1) (h₁ : p₁ ∈ Set.Icc (0 : ℝ) 1)
    (h₂ : p₂ ∈ Set.Icc (0 : ℝ) 1) (h₃ : p₃ ∈ Set.Icc (0 : ℝ) 1)
    (hBI : u ^ 2 = (probCompl u) ^ 2 * probCompl p₂) :
    (modelBDiagStepKernel p₀ p₁ p₂ p₃ h₀ h₁ h₂ h₃ ∘ₘ abMeasure u hu) = abMeasure u hu := by
  rw [modelBDiagStepKernel_def, ← Measure.comp_assoc,
    (halfStepEvenKernel_comp_abMeasure_iff u hu p₀ p₁ p₂ p₃ h₀ h₁ h₂ h₃).mpr hBI,
    (halfStepOddKernel_comp_abMeasure_compl_iff u hu p₀ p₁ p₂ p₃ h₀ h₁ h₂ h₃).mpr hBI]

/-- The Arratia–Steele marginal probability $\sqrt{2} - 1$ lies in $[0, 1]$. -/
lemma sqrt2_sub_one_mem_Icc : Real.sqrt 2 - 1 ∈ Set.Icc (0 : ℝ) 1 := by
  have h1 : (1 : ℝ) ≤ Real.sqrt 2 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
  have h2 : Real.sqrt 2 ≤ 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]; exact Real.sqrt_le_sqrt (by norm_num)
  exact ⟨sub_nonneg.mpr h1, by linarith⟩

/-- **Arratia–Steele equation (`cs-problem_jms.tex:1101–1109`)**: for $u \in [0, 1]$ and rate
$p_2 = 1 / 2$, Eq. (3) holds iff $u = \sqrt{2} - 1$. -/
theorem arratiaSteele_eq_BI_iff {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    u ^ 2 = (probCompl u) ^ 2 * probCompl (1 / 2 : ℝ) ↔ u = Real.sqrt 2 - 1 := by
  have hsq : u ^ 2 = (1 - u) ^ 2 * (1 - 1 / 2) ↔ (u + 1) ^ 2 = (Real.sqrt 2) ^ 2 := by
    rw [Real.sq_sqrt (by norm_num)]; constructor <;> intro h <;> linarith
  rw [probCompl_def, probCompl_def, hsq]
  refine ⟨fun h ↦ by linarith [(sq_eq_sq₀ (by linarith [hu.1]) (Real.sqrt_nonneg 2)).mp h],
    fun h ↦ by rw [show u + 1 = Real.sqrt 2 by linarith]⟩

/-- `abMeasure (Real.sqrt 2 - 1)` is a stationary distribution of Model $B(1/2)$. -/
theorem arratiaSteele_diagStep_invariant {p₀ p₁ p₃ : ℝ}
    (h₀ : p₀ ∈ Set.Icc (0 : ℝ) 1) (h₁ : p₁ ∈ Set.Icc (0 : ℝ) 1) (h₃ : p₃ ∈ Set.Icc (0 : ℝ) 1) :
    (modelBDiagStepKernel p₀ p₁ (1 / 2) p₃ h₀ h₁ (by norm_num) h₃ ∘ₘ
        abMeasure (Real.sqrt 2 - 1) sqrt2_sub_one_mem_Icc) =
      abMeasure (Real.sqrt 2 - 1) sqrt2_sub_one_mem_Icc :=
  diagStepKernel_comp_abMeasure sqrt2_sub_one_mem_Icc h₀ h₁ (by norm_num) h₃
    ((arratiaSteele_eq_BI_iff sqrt2_sub_one_mem_Icc).mpr rfl)

/-- **Arratia–Steele numerical bound & Lueker refutation (`cs-problem_jms.tex:1107–1114`)**:
$\bar{f}^{B(1/2)} = 2(\sqrt{2} - 1) \in (0.828427, 0.828428)$, strictly exceeding Lueker's upper
bound `0.826280` on $\gamma$. -/
theorem arratiaSteele_fluxCompl :
    2 * (Real.sqrt 2 - 1) ∈ Set.Ioo (0.828427 : ℝ) 0.828428 ∧
      (0.826280 : ℝ) < 2 * (Real.sqrt 2 - 1) := by
  have hlo : (1.4142135 : ℝ) < Real.sqrt 2 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hhi : Real.sqrt 2 < 1.414214 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  exact ⟨⟨by linarith, by linarith⟩, by linarith⟩

/-- Cell flux complement of Model $B(1/2)$ in its stationary AB state equals $2(\sqrt{2} - 1)$. -/
theorem modelB_arratiaSteele_cellFluxCompl {p₀ p₁ p₃ : ℝ}
    (h₀ : p₀ ∈ Set.Icc (0 : ℝ) 1) (h₁ : p₁ ∈ Set.Icc (0 : ℝ) 1) (h₃ : p₃ ∈ Set.Icc (0 : ℝ) 1)
    (m : ℤ) :
    cellFluxCompl (abMeasure (Real.sqrt 2 - 1) sqrt2_sub_one_mem_Icc ⊗ₘ
          modelBCellsKernel p₀ p₁ (1 / 2) p₃ h₀ h₁ (by norm_num) h₃)
        (fun ω ↦ ω.1 (2 * m - 1)) (fun ω ↦ ω.1 (2 * m)) (fun ω ↦ ω.2 m) =
      2 * (Real.sqrt 2 - 1) := by
  have hstat : (modelBHalfEvenKernel p₀ p₁ (1 / 2) p₃ h₀ h₁ (by norm_num) h₃ ∘ₘ
      abMeasure (Real.sqrt 2 - 1) sqrt2_sub_one_mem_Icc) =
      Measure.map (fun ξ s ↦ ξ (s + 1)) (abMeasure (Real.sqrt 2 - 1) sqrt2_sub_one_mem_Icc) := by
    rw [abMeasure_map_shiftLeft, (halfStepEvenKernel_comp_abMeasure_iff _
      sqrt2_sub_one_mem_Icc p₀ p₁ (1 / 2) p₃ h₀ h₁ (by norm_num) h₃).mpr
      ((arratiaSteele_eq_BI_iff sqrt2_sub_one_mem_Icc).mpr rfl)]
  rw [modelB_cellFluxCompl_eq_two_mul_of_stationary
      (isAlternatingSeq_abMeasure _ sqrt2_sub_one_mem_Icc) h₀ h₁ (by norm_num) h₃ hstat m,
    altHoleProb_abMeasure]

end Papers.arxiv_2212_01582
