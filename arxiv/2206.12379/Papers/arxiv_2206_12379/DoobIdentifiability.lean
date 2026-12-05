module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Agustin G. Nogales, "The Bayes Estimator of
   a Conditional Density: Consistency", arXiv:2206.12379 (v1), https://arxiv.org/abs/2206.12379.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.Kernel.Basic
public import Mathlib.Probability.Process.Filtration

import PaperLib.Probability.Coupling.PseudoMinorization
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Measure.TotalVariation.Basic
import Mathlib.Probability.Martingale.Convergence
import Mathlib.Probability.StrongLaw
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Coding

/-!
# Standard Borel Factor Spaces, Doob Posterior Consistency, and Scheffé Total-Variation Calculus

Formalizes under standard Lean axioms the measure-theoretic and probabilistic prerequisites
invoked in Section 3 of A. G. Nogales, *The Bayes Estimator of a Conditional Density:
Consistency* (`arXiv:2206.12379v1`):

1. **Standard Borel factor extraction from product spaces**: deducing `StandardBorelSpace Ω₁`
   and `StandardBorelSpace Ω₂` from `StandardBorelSpace (Ω₁ × Ω₂)` when the complementary factor
   is nonempty.
2. **Doob's identifiability and posterior consistency theorem**: constructing a measurable
   strongly consistent parameter estimator `θHat : (ℕ → 𝓧) → Θ` for any injective Markov kernel
   `R : Kernel Θ 𝓧` on a nonempty standard Borel parameter space `Θ` via countable generating
   algebra coding, the strong law of large numbers, and Lusin–Suslin measurable embeddings,
   together with Lévy's upward conditional expectation convergence along sample-prefix
   filtrations (cf. Ghosal & van der Vaart 2017, Chapter 6).
3. **Reduction from $\sigma$-finite measures to probability measures**: constructing a strictly
   positive normalized integrable density on any nonzero $\sigma$-finite space and proving mutual
   absolute continuity, product almost-everywhere invariance, and $L^1$ scaling invariance of
   divided densities.
4. **Scheffé's $L^1$–total-variation identity and bounded $L^1 \implies L^2$ convergence**:
   equating total variation distance and eventwise supremum distance of density-defined
   probability measures with the $L^1$ distance of their densities, and upgrading bounded $L^1$
   convergence to $L^2$ convergence.

## Main declarations

* `Papers.arxiv_2206_12379.standardBorelSpace_of_measurableEquiv`,
  `Papers.arxiv_2206_12379.standardBorelSpace_of_measurableEmbedding`,
  `Papers.arxiv_2206_12379.standardBorelSpace_left_of_prod`,
  `Papers.arxiv_2206_12379.standardBorelSpace_right_of_prod`.
* `Papers.arxiv_2206_12379.exists_measurable_consistentEstimator_of_countablyGenerated`,
  `Papers.arxiv_2206_12379.exists_measurable_consistentEstimator`,
  `Papers.arxiv_2206_12379.ae_consistentEstimator_of_setLIntegral`,
  `Papers.arxiv_2206_12379.samplePrefixFiltration`,
  `Papers.arxiv_2206_12379.iSup_samplePrefixFiltration`,
  `Papers.arxiv_2206_12379.doob_condExp_ae_tendsto`,
  `Papers.arxiv_2206_12379.doob_condExp_L1_tendsto`.
* `Papers.arxiv_2206_12379.exists_pos_density_isProbabilityMeasure`,
  `Papers.arxiv_2206_12379.withDensity_ofReal_absolutelyContinuous`,
  `Papers.arxiv_2206_12379.absolutelyContinuous_withDensity_ofReal_of_pos`,
  `Papers.arxiv_2206_12379.ae_eq_withDensity_ofReal_of_pos`,
  `Papers.arxiv_2206_12379.prod_ae_eq_withDensity_ofReal_left`,
  `Papers.arxiv_2206_12379.prod_ae_eq_withDensity_ofReal_right`,
  `Papers.arxiv_2206_12379.withDensity_prod_withDensity_right_div`,
  `Papers.arxiv_2206_12379.integral_abs_div_sub_div_withDensity`,
  `Papers.arxiv_2206_12379.integrable_div_sub_div_withDensity_iff`.
* `Papers.arxiv_2206_12379.isProbabilityMeasure_withDensity_ofReal`,
  `Papers.arxiv_2206_12379.tvDist_withDensity_ofReal_eq_integral_abs_sub`,
  `Papers.arxiv_2206_12379.iSup_abs_withDensity_ofReal_sub_eq_half_integral`,
  `Papers.arxiv_2206_12379.scheffe_tvDist_and_iSup_withDensity`,
  `Papers.arxiv_2206_12379.integrable_sq_of_integrable_of_ae_abs_le`,
  `Papers.arxiv_2206_12379.tendsto_integral_sq_of_tendsto_integral_abs`.

## Source correspondence

* Section 3, line 237: $\sigma$-finite-to-probability measure reduction
  (`exists_pos_density_isProbabilityMeasure`, `withDensity_prod_withDensity_right_div`,
  `integral_abs_div_sub_div_withDensity`).
* Section 3, lines 241–245 and line 343: standard Borel factor extraction from a standard Borel
  product space (`standardBorelSpace_left_of_prod`, `standardBorelSpace_right_of_prod`).
* Section 3, lines 277–318: sample-prefix filtration, Lévy's upward martingale convergence, and
  Doob's posterior consistency theorem (`exists_measurable_consistentEstimator`,
  `samplePrefixFiltration`, `iSup_samplePrefixFiltration`, `doob_condExp_ae_tendsto`).
* Section 3, lines 324–335: Scheffé's identity between eventwise total variation and $L^1$
  density distance (`scheffe_tvDist_and_iSup_withDensity`) and bounded $L^1 \implies L^2$
  convergence (`tendsto_integral_sq_of_tendsto_integral_abs`).

## Formalization Notes

None in the measure-theoretic and probabilistic prerequisites formalized in this module.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set MeasurableSpace
open scoped ENNReal NNReal Topology ProbabilityTheory Function

namespace Papers.arxiv_2206_12379

/-! ### 1. Standard Borel Factor Spaces from Product Spaces -/

/-- A measurable equivalence with a standard Borel space endows the domain with a standard Borel
structure. -/
theorem standardBorelSpace_of_measurableEquiv {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [StandardBorelSpace β] (e : α ≃ᵐ β) :
    StandardBorelSpace α := by
  let _ := upgradeStandardBorel β
  let τ : TopologicalSpace α := TopologicalSpace.induced e.toEquiv inferInstance
  have hpol : @PolishSpace α τ := Equiv.polishSpace_induced e.toEquiv
  have hbor : @BorelSpace α τ _ := by
    refine ⟨?_⟩
    have h1 : @borel α τ = MeasurableSpace.comap e (@borel β inferInstance) :=
      @borel_comap α β e inferInstance
    rw [h1, ← eq_borel_upgradeStandardBorel β]
    exact e.measurableEmbedding.comap_eq.symm
  exact ⟨τ, hbor, hpol⟩

/-- A measurable embedding into a standard Borel space endows the domain with a standard Borel
structure. -/
theorem standardBorelSpace_of_measurableEmbedding {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [StandardBorelSpace β] {f : α → β}
    (hf : MeasurableEmbedding f) : StandardBorelSpace α := by
  have : StandardBorelSpace (Set.range f) := hf.measurableSet_range.standardBorel
  exact standardBorelSpace_of_measurableEquiv hf.equivRange

/-- If a product measurable space `Ω₁ × Ω₂` is standard Borel and `Ω₂` is nonempty, then the left
factor `Ω₁` is a standard Borel space. -/
theorem standardBorelSpace_left_of_prod {Ω₁ Ω₂ : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] [StandardBorelSpace (Ω₁ × Ω₂)] [Nonempty Ω₂] :
    StandardBorelSpace Ω₁ := by
  by_cases h₁ : Nonempty Ω₁
  · obtain ⟨a⟩ := h₁
    obtain ⟨b⟩ := ‹Nonempty Ω₂›
    have hb : MeasurableSet ({b} : Set Ω₂) := by
      have hab : MeasurableSet ({(a, b)} : Set (Ω₁ × Ω₂)) := measurableSet_singleton (a, b)
      have hpre : (Prod.mk a) ⁻¹' ({(a, b)} : Set (Ω₁ × Ω₂)) = {b} := by
        ext y
        simp
      rw [← hpre]
      exact measurable_prodMk_left hab
    have hi : MeasurableEmbedding (fun x : Ω₁ ↦ (x, b)) :=
      { injective := fun x₁ x₂ h ↦ (Prod.mk.inj h).1
        measurable := measurable_prodMk_right
        measurableSet_image' := fun s hs ↦ by
          have himg : (fun x : Ω₁ ↦ (x, b)) '' s = s ×ˢ ({b} : Set Ω₂) := by
            ext ⟨x, y⟩
            simp [and_comm, eq_comm]
          rw [himg]
          exact hs.prod hb }
    exact standardBorelSpace_of_measurableEmbedding hi
  · have : IsEmpty Ω₁ := not_nonempty_iff.mp h₁
    have : DiscreteMeasurableSpace Ω₁ := ⟨fun s ↦ by
      rw [Set.eq_empty_of_isEmpty s]
      exact MeasurableSet.empty⟩
    infer_instance

/-- If a product measurable space `Ω₁ × Ω₂` is standard Borel and `Ω₁` is nonempty, then the
right factor `Ω₂` is a standard Borel space. -/
theorem standardBorelSpace_right_of_prod {Ω₁ Ω₂ : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] [StandardBorelSpace (Ω₁ × Ω₂)] [Nonempty Ω₁] :
    StandardBorelSpace Ω₂ := by
  have : StandardBorelSpace (Ω₂ × Ω₁) :=
    standardBorelSpace_of_measurableEquiv MeasurableEquiv.prodComm
  exact standardBorelSpace_left_of_prod (Ω₁ := Ω₂) (Ω₂ := Ω₁)

/-! ### 2. Doob's Identifiability, Measurable Consistent Estimator, and Martingale Consistency -/

/-- Empirical asymptotic frequency of a measurable set `s : Set 𝓧` along an infinite sample
`x' : ℕ → 𝓧`, evaluated via `limUnder Filter.atTop`. -/
private def empiricalFreq {𝓧 : Type*} (s : Set 𝓧) (x' : ℕ → 𝓧) : ℝ :=
  limUnder atTop fun n : ℕ ↦ (∑ i ∈ Finset.range n, s.indicator (1 : 𝓧 → ℝ) (x' i)) / (n : ℝ)

private lemma measurable_empiricalFreq {𝓧 : Type*} [MeasurableSpace 𝓧] {s : Set 𝓧}
    (hs : MeasurableSet s) : Measurable (empiricalFreq s) := by
  have hstep : ∀ n : ℕ, StronglyMeasurable fun x' : ℕ → 𝓧 ↦
      (∑ i ∈ Finset.range n, s.indicator (1 : 𝓧 → ℝ) (x' i)) / (n : ℝ) := by
    intro n
    refine Measurable.stronglyMeasurable ?_
    refine (Finset.measurable_sum (Finset.range n) fun i _ ↦ ?_).div_const (n : ℝ)
    exact (measurable_const.indicator hs).comp (measurable_pi_apply i)
  exact (StronglyMeasurable.limUnder hstep).measurable

private lemma ae_empiricalFreq_eq_measureReal {𝓧 : Type*} [MeasurableSpace 𝓧] (P : Measure 𝓧)
    [IsProbabilityMeasure P] {s : Set 𝓧} (hs : MeasurableSet s) :
    ∀ᵐ x' ∂(Measure.infinitePi fun _ : ℕ ↦ P), empiricalFreq s x' = P.real s := by
  let μInf : Measure (ℕ → 𝓧) := Measure.infinitePi fun _ : ℕ ↦ P
  let Z : ℕ → (ℕ → 𝓧) → ℝ := fun i x' ↦ s.indicator (1 : 𝓧 → ℝ) (x' i)
  have hZ_meas : ∀ i, Measurable (Z i) := fun i ↦
    (measurable_const.indicator hs).comp (measurable_pi_apply i)
  have hZ0_int : Integrable (Z 0) μInf := by
    refine Integrable.of_bound (hZ_meas 0).aestronglyMeasurable 1 (ae_of_all _ fun x' ↦ ?_)
    by_cases hx : x' 0 ∈ s <;> simp [Z, hx]
  have hindep : Pairwise ((· ⟂ᵢ[μInf] ·) on Z) := by
    have hiid : iIndepFun Z μInf :=
      iIndepFun_infinitePi (P := fun _ : ℕ ↦ P)
        (X := fun _ x ↦ s.indicator (1 : 𝓧 → ℝ) x) (fun _ ↦ measurable_const.indicator hs)
    exact fun i j hij ↦ hiid.indepFun hij
  have hident : ∀ i, IdentDistrib (Z i) (Z 0) μInf μInf := by
    intro i
    have heval : IdentDistrib (fun x' : ℕ → 𝓧 ↦ x' i) (fun x' : ℕ → 𝓧 ↦ x' 0) μInf μInf :=
      { aemeasurable_fst := (measurable_pi_apply i).aemeasurable
        aemeasurable_snd := (measurable_pi_apply 0).aemeasurable
        map_eq := by simp [μInf, Measure.infinitePi_map_eval] }
    exact heval.comp (measurable_const.indicator hs)
  have hint_eq : μInf[Z 0] = P.real s := by
    have hm0 : Measurable (fun x' : ℕ → 𝓧 ↦ x' 0) := measurable_pi_apply 0
    have hmap : μInf.map (fun x' : ℕ → 𝓧 ↦ x' 0) = P :=
      Measure.infinitePi_map_eval (fun _ : ℕ ↦ P) 0
    have hZ0 : Z 0 = ((fun x' : ℕ → 𝓧 ↦ x' 0) ⁻¹' s).indicator (fun _ ↦ (1 : ℝ)) := by
      ext x'
      by_cases hx : x' 0 ∈ s <;> simp [Z, hx]
    have hpre : MeasurableSet ((fun x' : ℕ → 𝓧 ↦ x' 0) ⁻¹' s) := hm0 hs
    have hmeas_eq : μInf ((fun x' : ℕ → 𝓧 ↦ x' 0) ⁻¹' s) = P s := by
      rw [← Measure.map_apply hm0 hs, hmap]
    rw [hZ0, integral_indicator hpre, setIntegral_one_eq_measureReal]
    simp only [Measure.real, hmeas_eq]
  filter_upwards [strong_law_ae_real Z hZ0_int hindep hident] with x' hx'
  rw [hint_eq] at hx'
  exact hx'.limUnder_eq

/-- **Doob's measurable consistent estimator theorem** (countably generated observation space):
for any injective Markov kernel `R : Kernel Θ 𝓧` from a nonempty standard Borel parameter space
`Θ` into a countably generated measurable space `𝓧`, there exists a measurable estimator
`θHat : (ℕ → 𝓧) → Θ` recovering `θ` almost everywhere under the infinite product law
`Measure.infinitePi (fun _ : ℕ ↦ R θ)` for every `θ : Θ`. -/
theorem exists_measurable_consistentEstimator_of_countablyGenerated
    {Θ 𝓧 : Type*} [MeasurableSpace Θ] [StandardBorelSpace Θ] [Nonempty Θ]
    [MeasurableSpace 𝓧] [MeasurableSpace.CountablyGenerated 𝓧]
    (R : Kernel Θ 𝓧) [IsMarkovKernel R] (h_ident : Function.Injective R) :
    ∃ θHat : (ℕ → 𝓧) → Θ, Measurable θHat ∧
      ∀ θ : Θ, ∀ᵐ x' ∂(Measure.infinitePi fun _ : ℕ ↦ R θ), θHat x' = θ := by
  let Idx := TauCeti.MeasureTheory.ProbabilityMeasureCodeIndex 𝓧
  let Φ : Θ → (Idx → ℝ) := fun θ s ↦ (R θ).real s.1
  have hΦ_meas : Measurable Φ :=
    measurable_pi_iff.mpr fun s ↦ by
      simpa only [Φ, Measure.real] using
        (Kernel.measurable_coe R
          (TauCeti.MeasureTheory.measurableSet_probabilityMeasureCodeIndex s)).ennreal_toReal
  have hΦ_inj : Function.Injective Φ := by
    intro θ₁ θ₂ h₁₂
    apply h_ident
    let P₁ : ProbabilityMeasure 𝓧 := ⟨R θ₁, inferInstance⟩
    let P₂ : ProbabilityMeasure 𝓧 := ⟨R θ₂, inferInstance⟩
    have hcode :
        TauCeti.MeasureTheory.probabilityMeasureCode P₁ =
          TauCeti.MeasureTheory.probabilityMeasureCode P₂ := by
      ext s
      have hs : (R θ₁).real s.1 = (R θ₂).real s.1 := congrFun h₁₂ s
      rw [TauCeti.MeasureTheory.probabilityMeasureCode_apply,
        TauCeti.MeasureTheory.probabilityMeasureCode_apply]
      change R θ₁ s.1 = R θ₂ s.1
      rw [← ofReal_measureReal (measure_ne_top (R θ₁) s.1), hs,
        ofReal_measureReal (measure_ne_top (R θ₂) s.1)]
    exact congrArg ProbabilityMeasure.toMeasure
      (TauCeti.MeasureTheory.probabilityMeasureCode_injective hcode)
  have hΦ_emb : MeasurableEmbedding Φ := hΦ_meas.measurableEmbedding hΦ_inj
  let empLim : (ℕ → 𝓧) → (Idx → ℝ) := fun x' s ↦ empiricalFreq s.1 x'
  have hemp_meas : Measurable empLim :=
    measurable_pi_iff.mpr fun s ↦
      measurable_empiricalFreq (TauCeti.MeasureTheory.measurableSet_probabilityMeasureCodeIndex s)
  refine ⟨hΦ_emb.invFun ∘ empLim, hΦ_emb.measurable_invFun.comp hemp_meas, fun θ ↦ ?_⟩
  have hall : ∀ᵐ x' ∂(Measure.infinitePi fun _ : ℕ ↦ R θ), ∀ s : Idx, empLim x' s = Φ θ s :=
    ae_all_iff.mpr fun s ↦
      ae_empiricalFreq_eq_measureReal (R θ)
        (TauCeti.MeasureTheory.measurableSet_probabilityMeasureCodeIndex s)
  filter_upwards [hall] with x' hx'
  have hemp_eq : empLim x' = Φ θ := funext hx'
  simp [Function.comp_apply, hemp_eq, hΦ_emb.leftInverse_invFun θ]

/-- **Doob's measurable consistent estimator theorem**: for any injective Markov kernel
`R : Kernel Θ 𝓧` between standard Borel spaces with `Θ` nonempty, there exists a measurable
estimator `θHat : (ℕ → 𝓧) → Θ` that equals `θ` almost surely under the i.i.d. infinite product
measure `Measure.infinitePi (fun _ : ℕ ↦ R θ)` for every `θ : Θ`. -/
theorem exists_measurable_consistentEstimator
    {Θ 𝓧 : Type*} [MeasurableSpace Θ] [StandardBorelSpace Θ] [Nonempty Θ]
    [MeasurableSpace 𝓧] [StandardBorelSpace 𝓧]
    (R : ProbabilityTheory.Kernel Θ 𝓧) [ProbabilityTheory.IsMarkovKernel R]
    (h_ident : Function.Injective R) :
    ∃ θHat : (ℕ → 𝓧) → Θ, Measurable θHat ∧
      ∀ θ : Θ, ∀ᵐ x' ∂(Measure.infinitePi fun _ : ℕ ↦ R θ), θHat x' = θ :=
  exists_measurable_consistentEstimator_of_countablyGenerated R h_ident

/-- Upgrades fibrewise almost-sure consistency under `Measure.infinitePi (fun _ : ℕ ↦ R θ)` (for
`Q`-almost every `θ`) to joint almost-everywhere equality `θHat ∘ X' =ᵐ[μ₀] J` on any ambient
space `(Ω₀, μ₀)` whose joint law of `(J, X')` integrates measurable events via `Q` and the
infinite product kernels. -/
theorem ae_consistentEstimator_of_setLIntegral
    {Ω₀ Θ 𝓧 : Type*} [MeasurableSpace Ω₀] [MeasurableSpace Θ] [StandardBorelSpace Θ]
    [MeasurableSpace 𝓧] {μ₀ : Measure Ω₀} {Q : Measure Θ}
    (R : Kernel Θ 𝓧) {X' : Ω₀ → ℕ → 𝓧} {J : Ω₀ → Θ} {θHat : (ℕ → 𝓧) → Θ}
    (hθHat : Measurable θHat)
    (h_disint : ∀ s : Set (Θ × (ℕ → 𝓧)), MeasurableSet s →
      μ₀ ((fun ω ↦ (J ω, X' ω)) ⁻¹' s) =
        ∫⁻ θ, (Measure.infinitePi fun _ : ℕ ↦ R θ) (Prod.mk θ ⁻¹' s) ∂Q)
    (h_cons : ∀ᵐ θ ∂Q, ∀ᵐ x' ∂(Measure.infinitePi fun _ : ℕ ↦ R θ), θHat x' = θ) :
    (fun ω ↦ θHat (X' ω)) =ᵐ[μ₀] J := by
  rw [Filter.EventuallyEq, ae_iff]
  let S : Set (Θ × (ℕ → 𝓧)) := {p | θHat p.2 ≠ p.1}
  have hS : MeasurableSet S :=
    (measurableSet_eq_fun (hθHat.comp measurable_snd) measurable_fst).compl
  have hpre : {ω : Ω₀ | ¬ θHat (X' ω) = J ω} = (fun ω ↦ (J ω, X' ω)) ⁻¹' S := rfl
  rw [hpre, h_disint S hS]
  have hzero :
      (fun θ ↦ (Measure.infinitePi fun _ : ℕ ↦ R θ) (Prod.mk θ ⁻¹' S)) =ᵐ[Q] 0 := by
    filter_upwards [h_cons] with θ hθ
    exact ae_iff.mp hθ
  simpa using lintegral_congr_ae hzero

/-- The filtration generated by an auxiliary measurable observable `W : Ω₀ → β` and the first `n`
coordinates `(X' · 0, …, X' · (n - 1))` of a sequence of sample random variables `X' : Ω₀ → ℕ → 𝓧`.
-/
def samplePrefixFiltration {Ω₀ β 𝓧 : Type*} [mΩ₀ : MeasurableSpace Ω₀]
    [MeasurableSpace β] [MeasurableSpace 𝓧]
    (W : Ω₀ → β) (X' : Ω₀ → ℕ → 𝓧) (hW : Measurable W) (hX' : Measurable X') :
    Filtration ℕ mΩ₀ where
  seq n := MeasurableSpace.comap (fun ω ↦ (W ω, fun i : Fin n ↦ X' ω i)) inferInstance
  mono' m n hmn := by
    dsimp only
    have hcomp :
        (fun ω ↦ (W ω, fun i : Fin m ↦ X' ω i)) =
          (fun p : β × (Fin n → 𝓧) ↦ (p.1, fun i : Fin m ↦ p.2 (Fin.castLE hmn i))) ∘
            (fun ω ↦ (W ω, fun j : Fin n ↦ X' ω j)) := rfl
    rw [hcomp, ← MeasurableSpace.comap_comp]
    refine MeasurableSpace.comap_mono ?_
    exact (measurable_fst.prodMk
      (measurable_pi_iff.mpr fun i ↦
        (measurable_pi_apply (Fin.castLE hmn i)).comp measurable_snd)).comap_le
  le' n := by
    have hm : Measurable (fun ω ↦ (W ω, fun i : Fin n ↦ X' ω i)) :=
      hW.prodMk (measurable_pi_iff.mpr fun i : Fin n ↦
        (measurable_pi_apply (i : ℕ)).comp hX')
    exact hm.comap_le

/-- Definitional unfolding of `samplePrefixFiltration` at level `n`. -/
theorem samplePrefixFiltration_def {Ω₀ β 𝓧 : Type*} [mΩ₀ : MeasurableSpace Ω₀]
    [MeasurableSpace β] [MeasurableSpace 𝓧]
    (W : Ω₀ → β) (X' : Ω₀ → ℕ → 𝓧) (hW : Measurable W) (hX' : Measurable X') (n : ℕ) :
    samplePrefixFiltration W X' hW hX' n =
      MeasurableSpace.comap (fun ω ↦ (W ω, fun i : Fin n ↦ X' ω i)) inferInstance := rfl

@[simp, grind =]
theorem samplePrefixFiltration_apply {Ω₀ β 𝓧 : Type*} [mΩ₀ : MeasurableSpace Ω₀]
    [MeasurableSpace β] [MeasurableSpace 𝓧]
    (W : Ω₀ → β) (X' : Ω₀ → ℕ → 𝓧) (hW : Measurable W) (hX' : Measurable X') (n : ℕ) :
    samplePrefixFiltration W X' hW hX' n =
      MeasurableSpace.comap (fun ω ↦ (W ω, fun i : Fin n ↦ X' ω i)) inferInstance := rfl

/-- The supremum of `samplePrefixFiltration W X' hW hX'` equals the $\sigma$-algebra generated by
the full pair `(W, X')`. -/
theorem iSup_samplePrefixFiltration {Ω₀ β 𝓧 : Type*} [mΩ₀ : MeasurableSpace Ω₀]
    [MeasurableSpace β] [MeasurableSpace 𝓧]
    (W : Ω₀ → β) (X' : Ω₀ → ℕ → 𝓧) (hW : Measurable W) (hX' : Measurable X') :
    (⨆ n, samplePrefixFiltration W X' hW hX' n) =
      MeasurableSpace.comap (fun ω ↦ (W ω, X' ω)) inferInstance := by
  refine le_antisymm (iSup_le fun n ↦ ?_) ?_
  · rw [samplePrefixFiltration_apply]
    have hcomp :
        (fun ω ↦ (W ω, fun i : Fin n ↦ X' ω i)) =
          (fun p : β × (ℕ → 𝓧) ↦ (p.1, fun i : Fin n ↦ p.2 i)) ∘
            (fun ω ↦ (W ω, X' ω)) := rfl
    rw [hcomp, ← MeasurableSpace.comap_comp]
    refine MeasurableSpace.comap_mono ?_
    have hm : Measurable (fun p : β × (ℕ → 𝓧) ↦ (p.1, fun i : Fin n ↦ p.2 i)) :=
      measurable_fst.prodMk (measurable_pi_iff.mpr fun i : Fin n ↦
        (measurable_pi_apply (X := fun _ : ℕ ↦ 𝓧) (i : ℕ)).comp measurable_snd)
    exact hm.comap_le
  · have hprod :
        (inferInstance : MeasurableSpace (β × (ℕ → 𝓧))) =
          MeasurableSpace.comap Prod.fst ‹MeasurableSpace β› ⊔
            MeasurableSpace.comap Prod.snd
              (⨆ k : ℕ, MeasurableSpace.comap (fun f : ℕ → 𝓧 ↦ f k) ‹MeasurableSpace 𝓧›) := rfl
    rw [hprod, MeasurableSpace.comap_sup, MeasurableSpace.comap_comp,
      MeasurableSpace.comap_iSup, MeasurableSpace.comap_iSup]
    refine sup_le ?_ (iSup_le fun k ↦ ?_)
    · refine le_trans ?_ (le_iSup (fun n ↦ samplePrefixFiltration W X' hW hX' n) 0)
      rw [samplePrefixFiltration_apply]
      have hW0 :
          Prod.fst ∘ (fun ω ↦ (W ω, X' ω)) =
            Prod.fst ∘ (fun ω ↦ (W ω, fun i : Fin 0 ↦ X' ω i)) := rfl
      rw [hW0, ← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono measurable_fst.comap_le
    · rw [MeasurableSpace.comap_comp, MeasurableSpace.comap_comp]
      refine le_trans ?_ (le_iSup (fun n ↦ samplePrefixFiltration W X' hW hX' n) (k + 1))
      rw [samplePrefixFiltration_apply]
      let idx : Fin (k + 1) := ⟨k, Nat.lt_succ_self k⟩
      have hk :
          (fun f : ℕ → 𝓧 ↦ f k) ∘ (Prod.snd ∘ fun ω ↦ (W ω, X' ω)) =
            (fun p : β × (Fin (k + 1) → 𝓧) ↦ p.2 idx) ∘
              (fun ω ↦ (W ω, fun i : Fin (k + 1) ↦ X' ω i)) := rfl
      rw [hk, ← MeasurableSpace.comap_comp]
      have hproj : Measurable (fun p : β × (Fin (k + 1) → 𝓧) ↦ p.2 idx) :=
        (measurable_pi_apply (X := fun _ : Fin (k + 1) ↦ 𝓧) idx).comp measurable_snd
      exact MeasurableSpace.comap_mono hproj.comap_le

/-- **Doob's conditional expectation consistency theorem** (almost-everywhere and $L^1$ forms):
if `θHat ∘ X' =ᵐ[μ₀] J` on a finite measure space `(Ω₀, μ₀)` and `Y =ᵐ[μ₀] fun ω ↦ g (W ω, J ω)`
is integrable with `g : β × Θ → ℝ` measurable, then `Y =ᵐ[μ₀] fun ω ↦ g (W ω, θHat (X' ω))`,
the limiting conditional expectation `μ₀[Y | ⨆ n, ℱ n]` equals `Y` almost everywhere, and
`μ₀[Y | ℱ n]` converges to `Y` both `μ₀`-almost everywhere and in `eLpNorm · 1 μ₀`. -/
theorem doob_condExp_ae_tendsto
    {Ω₀ β Θ 𝓧 : Type*} [mΩ₀ : MeasurableSpace Ω₀] [MeasurableSpace β]
    [MeasurableSpace Θ] [MeasurableSpace 𝓧] {μ₀ : Measure Ω₀} [IsFiniteMeasure μ₀]
    {W : Ω₀ → β} {X' : Ω₀ → ℕ → 𝓧} {J : Ω₀ → Θ} {θHat : (ℕ → 𝓧) → Θ}
    (hW : Measurable W) (hX' : Measurable X') (hθHat : Measurable θHat)
    (h_cons : (fun ω ↦ θHat (X' ω)) =ᵐ[μ₀] J)
    {g : β × Θ → ℝ} (hg : Measurable g) {Y : Ω₀ → ℝ} (hY_int : Integrable Y μ₀)
    (hY_eq : Y =ᵐ[μ₀] fun ω ↦ g (W ω, J ω)) :
    let ℱ := samplePrefixFiltration W X' hW hX'
    Y =ᵐ[μ₀] (fun ω ↦ g (W ω, θHat (X' ω))) ∧
      μ₀[Y | ⨆ n, ℱ n] =ᵐ[μ₀] Y ∧
      (∀ᵐ ω ∂μ₀, Tendsto (fun n ↦ μ₀[Y | ℱ n] ω) atTop (𝓝 (Y ω))) ∧
      Tendsto (fun n ↦ eLpNorm (μ₀[Y | ℱ n] - Y) 1 μ₀) atTop (𝓝 0) := by
  intro ℱ
  let Z : Ω₀ → ℝ := fun ω ↦ g (W ω, θHat (X' ω))
  have hYZ : Y =ᵐ[μ₀] Z := by
    filter_upwards [hY_eq, h_cons] with ω hY hθ
    rw [hY, ← hθ]
  have hZ_int : Integrable Z μ₀ := hY_int.congr hYZ
  have hZ_meas_comap :
      Measurable[MeasurableSpace.comap (fun ω ↦ (W ω, X' ω)) inferInstance] Z := by
    have hcomp :
        Z = (fun p : β × (ℕ → 𝓧) ↦ g (p.1, θHat p.2)) ∘ (fun ω ↦ (W ω, X' ω)) := rfl
    rw [hcomp]
    exact (hg.comp (measurable_fst.prodMk (hθHat.comp measurable_snd))).comp
      (Measurable.of_comap_le le_rfl)
  have hZ_smeas : StronglyMeasurable[⨆ n, ℱ n] Z := by
    rw [iSup_samplePrefixFiltration W X' hW hX']
    exact hZ_meas_comap.stronglyMeasurable
  have hiSup_le : (⨆ n, ℱ n) ≤ mΩ₀ := iSup_le fun n ↦ ℱ.le n
  have hcond_Z : μ₀[Z | ⨆ n, ℱ n] = Z := condExp_of_stronglyMeasurable hiSup_le hZ_smeas hZ_int
  have hcond_Y : μ₀[Y | ⨆ n, ℱ n] =ᵐ[μ₀] Y := by
    calc
      μ₀[Y | ⨆ n, ℱ n] =ᵐ[μ₀] μ₀[Z | ⨆ n, ℱ n] := condExp_congr_ae hYZ
      _ =ᵐ[μ₀] Z := Filter.EventuallyEq.of_eq hcond_Z
      _ =ᵐ[μ₀] Y := hYZ.symm
  have hae : ∀ᵐ ω ∂μ₀, Tendsto (fun n ↦ μ₀[Y | ℱ n] ω) atTop (𝓝 (Y ω)) := by
    filter_upwards [tendsto_ae_condExp (ℱ := ℱ) Y, hcond_Y] with ω hω hYω
    rwa [hYω] at hω
  have hLp : Tendsto (fun n ↦ eLpNorm (μ₀[Y | ℱ n] - Y) 1 μ₀) atTop (𝓝 0) := by
    refine (tendsto_eLpNorm_condExp (ℱ := ℱ) Y).congr fun n ↦ eLpNorm_congr_ae ?_
    filter_upwards [hcond_Y] with ω hYω
    simp [hYω]
  exact ⟨hYZ, hcond_Y, hae, hLp⟩

/-- Bochner-$L^1$ integral form of `doob_condExp_ae_tendsto`: `∫ ω, |μ₀[Y | ℱ n] ω - Y ω| ∂μ₀`
converges to `0` as `n → ∞`. -/
theorem doob_condExp_L1_tendsto
    {Ω₀ β Θ 𝓧 : Type*} [MeasurableSpace Ω₀] [MeasurableSpace β]
    [MeasurableSpace Θ] [MeasurableSpace 𝓧] {μ₀ : Measure Ω₀} [IsFiniteMeasure μ₀]
    {W : Ω₀ → β} {X' : Ω₀ → ℕ → 𝓧} {J : Ω₀ → Θ} {θHat : (ℕ → 𝓧) → Θ}
    (hW : Measurable W) (hX' : Measurable X') (hθHat : Measurable θHat)
    (h_cons : (fun ω ↦ θHat (X' ω)) =ᵐ[μ₀] J)
    {g : β × Θ → ℝ} (hg : Measurable g) {Y : Ω₀ → ℝ} (hY_int : Integrable Y μ₀)
    (hY_eq : Y =ᵐ[μ₀] fun ω ↦ g (W ω, J ω)) :
    let ℱ := samplePrefixFiltration W X' hW hX'
    Tendsto (fun n ↦ ∫ ω, |μ₀[Y | ℱ n] ω - Y ω| ∂μ₀) atTop (𝓝 0) := by
  intro ℱ
  have hLp : Tendsto (fun n ↦ eLpNorm (μ₀[Y | ℱ n] - Y) 1 μ₀) atTop (𝓝 0) :=
    (doob_condExp_ae_tendsto hW hX' hθHat h_cons hg hY_int hY_eq).2.2.2
  have htoReal :
      Tendsto (fun n ↦ (eLpNorm (μ₀[Y | ℱ n] - Y) 1 μ₀).toReal) atTop (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.toReal_zero] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hLp
  refine htoReal.congr fun n ↦ ?_
  have hint_n : Integrable (μ₀[Y | ℱ n] - Y) μ₀ := integrable_condExp.sub hY_int
  calc
    (eLpNorm (μ₀[Y | ℱ n] - Y) 1 μ₀).toReal
      = (∫⁻ ω, ‖(μ₀[Y | ℱ n] - Y) ω‖ₑ ∂μ₀).toReal := by
        rw [eLpNorm_one_eq_lintegral_eNorm hint_n.aestronglyMeasurable]
    _ = ∫ ω, ‖(μ₀[Y | ℱ n] - Y) ω‖ ∂μ₀ :=
        (integral_norm_eq_lintegral_eNorm hint_n.aestronglyMeasurable).symm
    _ = ∫ ω, |μ₀[Y | ℱ n] ω - Y ω| ∂μ₀ := by simp only [Pi.sub_apply, Real.norm_eq_abs]

/-! ### 3. Reduction from $\sigma$-Finite Measures to Probability Measures -/

/-- Every nonzero $\sigma$-finite measure `μ` admits a strictly positive measurable integrable
density `w : α → ℝ` with `∫ x, w x ∂μ = 1`, making `μ.withDensity (fun x ↦ ENNReal.ofReal (w x))`
a probability measure equivalent to `μ`. -/
theorem exists_pos_density_isProbabilityMeasure {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [SigmaFinite μ] [NeZero μ] :
    ∃ w : α → ℝ, Measurable w ∧ (∀ x, 0 < w x) ∧ Integrable w μ ∧ ∫ x, w x ∂μ = 1 ∧
      IsProbabilityMeasure (μ.withDensity fun x ↦ ENNReal.ofReal (w x)) := by
  obtain ⟨g, hg_pos, hg_meas, hg_lt⟩ := exists_pos_lintegral_lt_of_sigmaFinite μ one_ne_zero
  let I : ℝ≥0∞ := ∫⁻ x, (g x : ℝ≥0∞) ∂μ
  have hI_lt_top : I < ∞ := hg_lt.trans ENNReal.one_lt_top
  have hI_ne_zero : I ≠ 0 := by
    intro h0
    have hae : (fun x ↦ (g x : ℝ≥0∞)) =ᵐ[μ] 0 :=
      (lintegral_eq_zero_iff hg_meas.coe_nnreal_ennreal).mp h0
    have huniv : μ Set.univ = 0 := by
      have hset : {x : α | ¬ (g x : ℝ≥0∞) = 0} = Set.univ :=
        Set.eq_univ_of_forall fun x ↦ ENNReal.coe_ne_zero.mpr (hg_pos x).ne'
      rw [← hset, ← ae_iff]
      exact hae
    exact NeZero.ne μ (Measure.measure_univ_eq_zero.mp huniv)
  let c : ℝ := I.toReal
  have hc_pos : 0 < c := ENNReal.toReal_pos hI_ne_zero hI_lt_top.ne
  let w : α → ℝ := fun x ↦ (g x : ℝ) / c
  have hw_meas : Measurable w := hg_meas.coe_nnreal_real.div_const c
  have hw_pos : ∀ x, 0 < w x := fun x ↦ div_pos (NNReal.coe_pos.mpr (hg_pos x)) hc_pos
  have hg_int : Integrable (fun x ↦ (g x : ℝ)) μ := by
    refine ⟨hg_meas.coe_nnreal_real.aestronglyMeasurable, ?_⟩
    simpa [HasFiniteIntegral, I] using hI_lt_top
  have hw_int : Integrable w μ := hg_int.div_const c
  have hg_integral : ∫ x, (g x : ℝ) ∂μ = c := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun x ↦ (g x).coe_nonneg)
      hg_int.aestronglyMeasurable]
    simp [I, c]
  have hw_integral : ∫ x, w x ∂μ = 1 := by
    simp only [w, integral_div, hg_integral]
    exact div_self hc_pos.ne'
  have hw_prob : IsProbabilityMeasure (μ.withDensity fun x ↦ ENNReal.ofReal (w x)) := by
    refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hw_int (ae_of_all _ fun x ↦ (hw_pos x).le),
      hw_integral, ENNReal.ofReal_one]
  exact ⟨w, hw_meas, hw_pos, hw_int, hw_integral, hw_prob⟩

/-- `μ.withDensity (fun x ↦ ENNReal.ofReal (w x))` is always absolutely continuous with respect
to `μ`. -/
theorem withDensity_ofReal_absolutelyContinuous {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (w : α → ℝ) :
    μ.withDensity (fun x ↦ ENNReal.ofReal (w x)) ≪ μ :=
  withDensity_absolutelyContinuous μ _

/-- If `w : α → ℝ` is measurable and strictly positive everywhere, then `μ` is absolutely
continuous with respect to `μ.withDensity (fun x ↦ ENNReal.ofReal (w x))`. -/
theorem absolutelyContinuous_withDensity_ofReal_of_pos {α : Type*} [MeasurableSpace α]
    (μ : Measure α) {w : α → ℝ} (hw_meas : Measurable w) (hw_pos : ∀ x, 0 < w x) :
    μ ≪ μ.withDensity (fun x ↦ ENNReal.ofReal (w x)) := by
  let μ' := μ.withDensity (fun x ↦ ENNReal.ofReal (w x))
  refine Measure.AbsolutelyContinuous.mk fun s hs hμ's ↦ ?_
  rw [withDensity_apply _ hs] at hμ's
  have hae : (fun x ↦ ENNReal.ofReal (w x)) =ᵐ[μ.restrict s] 0 :=
    (lintegral_eq_zero_iff hw_meas.ennreal_ofReal).mp hμ's
  have huniv : (μ.restrict s) Set.univ = 0 := by
    have hset : {x : α | ¬ ENNReal.ofReal (w x) = 0} = Set.univ :=
      Set.eq_univ_of_forall fun x ↦ (ENNReal.ofReal_pos.mpr (hw_pos x)).ne'
    rw [← hset, ← ae_iff]
    exact hae
  simpa using huniv

/-- Strictly positive measurable densities preserve the almost-everywhere filter `ae μ`. -/
theorem ae_eq_withDensity_ofReal_of_pos {α : Type*} [MeasurableSpace α]
    (μ : Measure α) {w : α → ℝ} (hw_meas : Measurable w) (hw_pos : ∀ x, 0 < w x) :
    ae (μ.withDensity fun x ↦ ENNReal.ofReal (w x)) = ae μ := by
  ext s
  simp only [mem_ae_iff]
  exact ⟨fun h ↦ absolutelyContinuous_withDensity_ofReal_of_pos μ hw_meas hw_pos h,
    fun h ↦ withDensity_ofReal_absolutelyContinuous μ w h⟩

/-- Replacing the left factor `μ` of a product measure `μ.prod ν` by `μ.withDensity (ofReal ∘ w)`
with `w > 0` measurable preserves the product almost-everywhere filter. -/
theorem prod_ae_eq_withDensity_ofReal_left {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [SFinite ν]
    {w : α → ℝ} (hw_meas : Measurable w) (hw_pos : ∀ x, 0 < w x) :
    ae ((μ.withDensity fun x ↦ ENNReal.ofReal (w x)).prod ν) = ae (μ.prod ν) := by
  let μ' := μ.withDensity fun x ↦ ENNReal.ofReal (w x)
  have h1 : μ'.prod ν ≪ μ.prod ν :=
    (withDensity_ofReal_absolutelyContinuous μ w).prod Measure.AbsolutelyContinuous.rfl
  have h2 : μ.prod ν ≪ μ'.prod ν :=
    (absolutelyContinuous_withDensity_ofReal_of_pos μ hw_meas hw_pos).prod
      Measure.AbsolutelyContinuous.rfl
  ext s
  simp only [mem_ae_iff]
  exact ⟨fun h ↦ h2 h, fun h ↦ h1 h⟩

/-- Replacing the right factor `μ` of a product measure `ν.prod μ` by `μ.withDensity (ofReal ∘ w)`
with `w > 0` measurable preserves the product almost-everywhere filter. -/
theorem prod_ae_eq_withDensity_ofReal_right {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (ν : Measure β) (μ : Measure α) [SigmaFinite μ]
    {w : α → ℝ} (hw_meas : Measurable w) (hw_pos : ∀ x, 0 < w x) :
    ae (ν.prod (μ.withDensity fun x ↦ ENNReal.ofReal (w x))) = ae (ν.prod μ) := by
  let μ' := μ.withDensity fun x ↦ ENNReal.ofReal (w x)
  have h1 : ν.prod μ' ≪ ν.prod μ :=
    Measure.AbsolutelyContinuous.rfl.prod (withDensity_ofReal_absolutelyContinuous μ w)
  have h2 : ν.prod μ ≪ ν.prod μ' :=
    Measure.AbsolutelyContinuous.rfl.prod
      (absolutelyContinuous_withDensity_ofReal_of_pos μ hw_meas hw_pos)
  ext s
  simp only [mem_ae_iff]
  exact ⟨fun h ↦ h2 h, fun h ↦ h1 h⟩

/-- Rescaling a joint density `f : β × α → ℝ` by a strictly positive measurable right-factor
density `w : α → ℝ` leaves the resulting measure `(ν.prod μ).withDensity (ofReal ∘ f)` unchanged. -/
theorem withDensity_prod_withDensity_right_div {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β]
    (ν : Measure β) (μ : Measure α) [SigmaFinite μ]
    {w : α → ℝ} (hw_meas : Measurable w) (hw_pos : ∀ x, 0 < w x)
    {f : β × α → ℝ} (hf_meas : Measurable f) :
    (ν.prod (μ.withDensity fun x ↦ ENNReal.ofReal (w x))).withDensity
        (fun z ↦ ENNReal.ofReal (f z / w z.2)) =
      (ν.prod μ).withDensity (fun z ↦ ENNReal.ofReal (f z)) := by
  have hm₁ : Measurable (fun z : β × α ↦ ENNReal.ofReal (w z.2)) :=
    (hw_meas.comp measurable_snd).ennreal_ofReal
  have hm₂ : Measurable (fun z : β × α ↦ ENNReal.ofReal (f z / w z.2)) :=
    (hf_meas.div (hw_meas.comp measurable_snd)).ennreal_ofReal
  rw [prod_withDensity_right hw_meas.ennreal_ofReal, ← withDensity_mul (ν.prod μ) hm₁ hm₂]
  congr 1 with z
  simp only [Pi.mul_apply, ← ENNReal.ofReal_mul (hw_pos z.2).le,
    mul_div_cancel₀ (f z) (hw_pos z.2).ne']

/-- Integrability of `(f - g) / w` under `μ.withDensity (ofReal ∘ w)` is equivalent to
integrability of `f - g` under `μ` whenever `w > 0` is measurable. -/
theorem integrable_div_sub_div_withDensity_iff {α : Type*} [MeasurableSpace α]
    (μ : Measure α) {w : α → ℝ} (hw_meas : Measurable w) (hw_pos : ∀ x, 0 < w x)
    (f g : α → ℝ) :
    Integrable (fun x ↦ f x / w x - g x / w x)
        (μ.withDensity fun x ↦ ENNReal.ofReal (w x)) ↔
      Integrable (fun x ↦ f x - g x) μ := by
  rw [integrable_withDensity_iff_integrable_smul₀' hw_meas.ennreal_ofReal.aemeasurable
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integrable_congr (ae_of_all _ fun x ↦ ?_)
  simp only [ENNReal.toReal_ofReal (hw_pos x).le, smul_eq_mul, ← sub_div,
    mul_div_cancel₀ _ (hw_pos x).ne']

/-- Scaling invariance of the $L^1$ distance of densities under replacing `μ` by
`μ.withDensity (fun x ↦ ENNReal.ofReal (w x))` with `w > 0` measurable:
`∫ x, |f x / w x - g x / w x| ∂μ' = ∫ x, |f x - g x| ∂μ`. -/
theorem integral_abs_div_sub_div_withDensity {α : Type*} [MeasurableSpace α]
    (μ : Measure α) {w : α → ℝ} (hw_meas : Measurable w) (hw_pos : ∀ x, 0 < w x)
    (f g : α → ℝ) :
    ∫ x, |f x / w x - g x / w x| ∂(μ.withDensity fun x ↦ ENNReal.ofReal (w x)) =
      ∫ x, |f x - g x| ∂μ := by
  rw [integral_withDensity_eq_integral_toReal_smul hw_meas.ennreal_ofReal
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  have hw0 : 0 ≤ w x := (hw_pos x).le
  calc
    (ENNReal.ofReal (w x)).toReal • |f x / w x - g x / w x|
      = |w x| * |(f x - g x) / w x| := by
        rw [ENNReal.toReal_ofReal hw0, smul_eq_mul, abs_of_nonneg hw0, sub_div]
    _ = |w x * ((f x - g x) / w x)| := (abs_mul _ _).symm
    _ = |f x - g x| := by rw [mul_div_cancel₀ _ (hw_pos x).ne']

/-! ### 4. Scheffé's Total-Variation / $L^1$ Identity and Bounded $L^1 \implies L^2$ Convergence -/

/-- A nonnegative integrable function `f : α → ℝ` with `∫ x, f x ∂μ = 1` defines a probability
measure `μ.withDensity (fun x ↦ ENNReal.ofReal (f x))`. -/
theorem isProbabilityMeasure_withDensity_ofReal {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f : α → ℝ} (hf_nonneg : ∀ x, 0 ≤ f x) (hf_int : Integrable f μ)
    (hf_one : ∫ x, f x ∂μ = 1) :
    IsProbabilityMeasure (μ.withDensity fun x ↦ ENNReal.ofReal (f x)) := by
  refine ⟨?_⟩
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hf_int (ae_of_all _ hf_nonneg), hf_one,
    ENNReal.ofReal_one]

/-- **Scheffé's $L^1$–total-variation identity** (finite-measure form): for any measure `μ` and
any nonnegative `μ`-integrable functions `f, g : α → ℝ`, the total variation distance `tvDist`
between `μ.withDensity (ofReal ∘ f)` and `μ.withDensity (ofReal ∘ g)` equals
`∫ x, |f x - g x| ∂μ`. -/
theorem tvDist_withDensity_ofReal_eq_integral_abs_sub {α : Type*} [MeasurableSpace α]
    (μ : Measure α) {f g : α → ℝ} (hf_nonneg : ∀ x, 0 ≤ f x) (hg_nonneg : ∀ x, 0 ≤ g x)
    (hf_int : Integrable f μ) (hg_int : Integrable g μ) :
    tvDist (μ.withDensity fun x ↦ ENNReal.ofReal (f x))
        (μ.withDensity fun x ↦ ENNReal.ofReal (g x)) =
      ∫ x, |f x - g x| ∂μ := by
  let F : α → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (f x)
  let G : α → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (g x)
  have hF_lt : ∫⁻ x, F x ∂μ < ∞ :=
    (lintegral_ofReal_le_lintegral_eNorm f).trans_lt hf_int.2
  have hG_lt : ∫⁻ x, G x ∂μ < ∞ :=
    (lintegral_ofReal_le_lintegral_eNorm g).trans_lt hg_int.2
  have : IsFiniteMeasure (μ.withDensity F) := isFiniteMeasure_withDensity hF_lt.ne
  have : IsFiniteMeasure (μ.withDensity G) := isFiniteMeasure_withDensity hG_lt.ne
  let s : Set α := {x | hf_int.aemeasurable.mk f x ≤ hg_int.aemeasurable.mk g x}
  have hs : MeasurableSet s :=
    measurableSet_le hf_int.aemeasurable.measurable_mk hg_int.aemeasurable.measurable_mk
  have hs_le : ∀ᵐ x ∂μ.restrict s, f x ≤ g x := by
    filter_upwards [ae_restrict_mem hs, ae_restrict_of_ae hf_int.aemeasurable.ae_eq_mk,
      ae_restrict_of_ae hg_int.aemeasurable.ae_eq_mk] with x hxs hfx hgx
    have hx0 : hf_int.aemeasurable.mk f x ≤ hg_int.aemeasurable.mk g x := hxs
    rwa [← hfx, ← hgx] at hx0
  have hs_ge : ∀ᵐ x ∂μ.restrict sᶜ, g x ≤ f x := by
    filter_upwards [ae_restrict_mem hs.compl, ae_restrict_of_ae hf_int.aemeasurable.ae_eq_mk,
      ae_restrict_of_ae hg_int.aemeasurable.ae_eq_mk] with x hxs hfx hgx
    have hx0 : ¬ hf_int.aemeasurable.mk f x ≤ hg_int.aemeasurable.mk g x := hxs
    rw [hfx, hgx]
    exact le_of_not_ge hx0
  have h_hahn : IsHahnDecomposition (μ.withDensity F) (μ.withDensity G) s :=
    { measurableSet := hs
      le_on := by
        rw [restrict_withDensity hs, restrict_withDensity hs]
        exact withDensity_mono (hs_le.mono fun _ h ↦ ENNReal.ofReal_le_ofReal h)
      ge_on_compl := by
        rw [restrict_withDensity hs.compl, restrict_withDensity hs.compl]
        exact withDensity_mono (hs_ge.mono fun _ h ↦ ENNReal.ofReal_le_ofReal h) }
  have hreal_F : ∀ {A : Set α}, MeasurableSet A → (μ.withDensity F).real A = ∫ x in A, f x ∂μ := by
    intro A hA
    rw [withDensity_real_apply F hA,
      integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hf_nonneg)
        hf_int.integrableOn.aestronglyMeasurable]
  have hreal_G : ∀ {A : Set α}, MeasurableSet A → (μ.withDensity G).real A = ∫ x in A, g x ∂μ := by
    intro A hA
    rw [withDensity_real_apply G hA,
      integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hg_nonneg)
        hg_int.integrableOn.aestronglyMeasurable]
  rw [h_hahn.tvDist_eq, hreal_G hs, hreal_F hs, hreal_F hs.compl, hreal_G hs.compl,
    ← integral_sub hg_int.integrableOn hf_int.integrableOn,
    ← integral_sub hf_int.integrableOn hg_int.integrableOn]
  have hpart1 : ∫ x in s, (g x - f x) ∂μ = ∫ x in s, |f x - g x| ∂μ := by
    refine integral_congr_ae (hs_le.mono fun x hx ↦ ?_)
    dsimp only
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hx)]
  have hpart2 : ∫ x in sᶜ, (f x - g x) ∂μ = ∫ x in sᶜ, |f x - g x| ∂μ := by
    refine integral_congr_ae (hs_ge.mono fun x hx ↦ ?_)
    dsimp only
    exact (abs_of_nonneg (sub_nonneg.mpr hx)).symm
  have habs_int : Integrable (fun x ↦ |f x - g x|) μ := (hf_int.sub hg_int).abs
  rw [hpart1, hpart2]
  exact integral_add_compl hs habs_int

/-- **Scheffé's eventwise supremum identity**: for probability densities `f, g : α → ℝ` (`0 ≤ f`,
`0 ≤ g`, `∫ f = 1`, `∫ g = 1`) with respect to `μ`, the supremum over measurable sets `A` of
`|P.real A - R.real A|` equals `(1 / 2) * ∫ x, |f x - g x| ∂μ`. -/
theorem iSup_abs_withDensity_ofReal_sub_eq_half_integral {α : Type*} [MeasurableSpace α]
    (μ : Measure α) {f g : α → ℝ} (hf_nonneg : ∀ x, 0 ≤ f x) (hg_nonneg : ∀ x, 0 ≤ g x)
    (hf_int : Integrable f μ) (hg_int : Integrable g μ)
    (hf_one : ∫ x, f x ∂μ = 1) (hg_one : ∫ x, g x ∂μ = 1) :
    (⨆ (A : Set α) (_ : MeasurableSet A),
      |(μ.withDensity fun x ↦ ENNReal.ofReal (f x)).real A -
        (μ.withDensity fun x ↦ ENNReal.ofReal (g x)).real A|) =
      (1 / 2 : ℝ) * ∫ x, |f x - g x| ∂μ := by
  let P := μ.withDensity fun x ↦ ENNReal.ofReal (f x)
  let R := μ.withDensity fun x ↦ ENNReal.ofReal (g x)
  have : IsProbabilityMeasure P := isProbabilityMeasure_withDensity_ofReal hf_nonneg hf_int hf_one
  have : IsProbabilityMeasure R := isProbabilityMeasure_withDensity_ofReal hg_nonneg hg_int hg_one
  have huniv : P Set.univ = R Set.univ := by simp
  rw [← ProbabilityTheory.tvDist_div_two_eq_iSup_abs huniv,
    tvDist_withDensity_ofReal_eq_integral_abs_sub μ hf_nonneg hg_nonneg hf_int hg_int,
    div_eq_inv_mul, one_div]

/-- Combined **Scheffé total-variation and eventwise-supremum theorem** for probability densities
`f, g : α → ℝ` with respect to `μ`. -/
theorem scheffe_tvDist_and_iSup_withDensity {α : Type*} [MeasurableSpace α]
    (μ : Measure α) {f g : α → ℝ} (hf_nonneg : ∀ x, 0 ≤ f x) (hg_nonneg : ∀ x, 0 ≤ g x)
    (hf_int : Integrable f μ) (hg_int : Integrable g μ)
    (hf_one : ∫ x, f x ∂μ = 1) (hg_one : ∫ x, g x ∂μ = 1) :
    let P := μ.withDensity fun x ↦ ENNReal.ofReal (f x)
    let R := μ.withDensity fun x ↦ ENNReal.ofReal (g x)
    IsProbabilityMeasure P ∧ IsProbabilityMeasure R ∧
      tvDist P R = ∫ x, |f x - g x| ∂μ ∧
      (⨆ (A : Set α) (_ : MeasurableSet A), |P.real A - R.real A|) =
        (1 / 2 : ℝ) * ∫ x, |f x - g x| ∂μ :=
  ⟨isProbabilityMeasure_withDensity_ofReal hf_nonneg hf_int hf_one,
    isProbabilityMeasure_withDensity_ofReal hg_nonneg hg_int hg_one,
    tvDist_withDensity_ofReal_eq_integral_abs_sub μ hf_nonneg hg_nonneg hf_int hg_int,
    iSup_abs_withDensity_ofReal_sub_eq_half_integral μ hf_nonneg hg_nonneg hf_int hg_int
      hf_one hg_one⟩

/-- If `u : Ω₀ → ℝ` is `μ₀`-integrable and bounded almost everywhere by `C`, then `u ^ 2` is
`μ₀`-integrable and `∫ ω, (u ω) ^ 2 ∂μ₀ ≤ C * ∫ ω, |u ω| ∂μ₀`. -/
theorem integrable_sq_of_integrable_of_ae_abs_le {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {μ₀ : Measure Ω₀} {u : Ω₀ → ℝ} {C : ℝ} (hu_int : Integrable u μ₀)
    (hu_bdd : ∀ᵐ ω ∂μ₀, |u ω| ≤ C) :
    Integrable (fun ω ↦ (u ω) ^ 2) μ₀ ∧
      ∫ ω, (u ω) ^ 2 ∂μ₀ ≤ C * ∫ ω, |u ω| ∂μ₀ := by
  have hdom_int : Integrable (fun ω ↦ C * |u ω|) μ₀ := hu_int.abs.const_mul C
  have hle_ae : ∀ᵐ ω ∂μ₀, (u ω) ^ 2 ≤ C * |u ω| := by
    filter_upwards [hu_bdd] with ω hω
    calc
      (u ω) ^ 2 = |u ω| ^ 2 := (sq_abs (u ω)).symm
      _ = |u ω| * |u ω| := sq |u ω|
      _ ≤ C * |u ω| := mul_le_mul_of_nonneg_right hω (abs_nonneg (u ω))
  have hsq_int : Integrable (fun ω ↦ (u ω) ^ 2) μ₀ := by
    refine hdom_int.mono' (hu_int.aestronglyMeasurable.pow 2) ?_
    filter_upwards [hle_ae] with ω hω
    simpa only [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (u ω))] using hω
  have hsq_le : ∫ ω, (u ω) ^ 2 ∂μ₀ ≤ C * ∫ ω, |u ω| ∂μ₀ := by
    rw [← integral_const_mul]
    exact integral_mono_ae hsq_int hdom_int hle_ae
  exact ⟨hsq_int, hsq_le⟩

/-- **Bounded $L^1 \implies L^2$ convergence**: if a sequence `u : ℕ → Ω₀ → ℝ` of `μ₀`-integrable
functions is uniformly bounded `μ₀`-almost everywhere by `C` and `∫ ω, |u n ω| ∂μ₀ → 0`, then
each `(u n) ^ 2` is `μ₀`-integrable and `∫ ω, (u n ω) ^ 2 ∂μ₀ → 0`. -/
theorem tendsto_integral_sq_of_tendsto_integral_abs {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {μ₀ : Measure Ω₀} {u : ℕ → Ω₀ → ℝ} {C : ℝ}
    (hu_int : ∀ n, Integrable (u n) μ₀)
    (hu_bdd : ∀ n, ∀ᵐ ω ∂μ₀, |u n ω| ≤ C)
    (hu_L1 : Tendsto (fun n ↦ ∫ ω, |u n ω| ∂μ₀) atTop (𝓝 0)) :
    (∀ n, Integrable (fun ω ↦ (u n ω) ^ 2) μ₀) ∧
      Tendsto (fun n ↦ ∫ ω, (u n ω) ^ 2 ∂μ₀) atTop (𝓝 0) := by
  have hstep := fun n ↦ integrable_sq_of_integrable_of_ae_abs_le (hu_int n) (hu_bdd n)
  refine ⟨fun n ↦ (hstep n).1, ?_⟩
  have hupper : Tendsto (fun n ↦ C * ∫ ω, |u n ω| ∂μ₀) atTop (𝓝 0) := by
    simpa using hu_L1.const_mul C
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
    (fun n ↦ integral_nonneg fun ω ↦ sq_nonneg (u n ω))
    (fun n ↦ (hstep n).2)

end Papers.arxiv_2206_12379

end
