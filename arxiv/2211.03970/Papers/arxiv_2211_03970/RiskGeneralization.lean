module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Han Nguyen, Hai Pham, Sashank J. Reddi,
   Barnabás Póczos, "On the Algorithmic Stability and Generalization of Adaptive Optimization
   Methods", arXiv:2211.03970 (v1), https://arxiv.org/abs/2211.03970. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.UniformOn

/-!
# Excess Risk Decomposition, Algorithmic Uniform Stability, and Generalization

Population risk, empirical risk, excess risk decomposition, and uniform-stability generalization
bounds for `arXiv:2211.03970v1` (*On the Algorithmic Stability and Generalization of Adaptive
Optimization Methods*, Nguyen, Pham, Reddi, and Póczos), proved under standard Lean axioms on
canonical `Mathlib` Euclidean and product-measure carriers.

## Main declarations

- **Empirical & population risk**: `empiricalRisk`, `populationRisk`, `excessRisk`, `sampleMeasure`,
  `expectedGenError`, `expectedOptError`, `integral_empiricalRisk_eq_populationRisk`,
  `expectedExcessRisk_le_add`.
- **Algorithmic stability & generalization**: `IsUniformlyStable`, `IsUniformlyStableInExpectation`,
  `expectedGenError_eq_sum_swap`, `abs_expectedGenError_le_of_isUniformlyStable`,
  `abs_expectedGenError_le_of_isUniformlyStableInExpectation`.
- **Non-vacuity witness**: `exists_excessRisk_and_uniformStability_witness`.

## Source correspondence

Read against `main.tex` (`arXiv:2211.03970v1`):
- Section 3.1 (`\label{sec:decomposition}`, Appendix A
  `\label{proof:decomposition}`): `populationRisk`, `empiricalRisk`, `excessRisk`,
  `expectedGenError`, `expectedOptError`, `expectedExcessRisk_le_add`.
- Section 3.2: `IsUniformlyStable`,
  `IsUniformlyStableInExpectation`, `abs_expectedGenError_le_of_isUniformlyStable`,
  `abs_expectedGenError_le_of_isUniformlyStableInExpectation`.

## Formalization Notes

None in Section 3.1 or Section 3.2.
-/

@[expose] public section

namespace Papers.arxiv_2211_03970

open MeasureTheory ProbabilityTheory Finset BigOperators

/-! ### Empirical risk and deterministic uniform stability -/

section SampleDefs

variable {Z : Type*} {d : ℕ}

/-- Empirical loss $F_S(x) = \frac{1}{n} \sum_{i=1}^n f(x; z_i)$ on a sample `S : Fin n → Z`. -/
noncomputable def empiricalRisk {n : ℕ} (f : EuclideanSpace ℝ (Fin d) → Z → ℝ) (S : Fin n → Z)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, f x (S i)

/-- Unfolding identity for `empiricalRisk`. -/
theorem empiricalRisk_def {n : ℕ} (f : EuclideanSpace ℝ (Fin d) → Z → ℝ) (S : Fin n → Z)
    (x : EuclideanSpace ℝ (Fin d)) :
    empiricalRisk f S x = (n : ℝ)⁻¹ * ∑ i : Fin n, f x (S i) := rfl

/-- Deterministic `τ`-uniform stability: replacing any single training example `S k` by `z'`
changes the loss `f(xHat S; z)` by at most `τ` uniformly over all `z`. -/
def IsUniformlyStable {n : ℕ} (f : EuclideanSpace ℝ (Fin d) → Z → ℝ) (τ : ℝ)
    (xHat : (Fin n → Z) → EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ (S : Fin n → Z) (k : Fin n) (z' z : Z),
    |f (xHat S) z - f (xHat (Function.update S k z')) z| ≤ τ

@[simp, grind =]
theorem isUniformlyStable_iff {n : ℕ} (f : EuclideanSpace ℝ (Fin d) → Z → ℝ) (τ : ℝ)
    (xHat : (Fin n → Z) → EuclideanSpace ℝ (Fin d)) :
    IsUniformlyStable f τ xHat ↔
      ∀ (S : Fin n → Z) (k : Fin n) (z' z : Z),
        |f (xHat S) z - f (xHat (Function.update S k z')) z| ≤ τ := Iff.rfl

/-- Randomized `τ`-uniform stability in expectation over an internal algorithm randomness space
`(Ω_alg, P_alg)`. -/
def IsUniformlyStableInExpectation {Ω_alg : Type*} [MeasurableSpace Ω_alg] (P_alg : Measure Ω_alg)
    {n : ℕ} (f : EuclideanSpace ℝ (Fin d) → Z → ℝ) (τ : ℝ)
    (xRand : Ω_alg → (Fin n → Z) → EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ (S : Fin n → Z) (k : Fin n) (z' z : Z),
    (∫ ω, |f (xRand ω S) z - f (xRand ω (Function.update S k z')) z| ∂P_alg) ≤ τ

@[simp, grind =]
theorem isUniformlyStableInExpectation_iff {Ω_alg : Type*} [MeasurableSpace Ω_alg]
    (P_alg : Measure Ω_alg) {n : ℕ} (f : EuclideanSpace ℝ (Fin d) → Z → ℝ) (τ : ℝ)
    (xRand : Ω_alg → (Fin n → Z) → EuclideanSpace ℝ (Fin d)) :
    IsUniformlyStableInExpectation P_alg f τ xRand ↔
      ∀ (S : Fin n → Z) (k : Fin n) (z' z : Z),
        (∫ ω, |f (xRand ω S) z - f (xRand ω (Function.update S k z')) z| ∂P_alg) ≤ τ := Iff.rfl

end SampleDefs

/-! ### Section 3.1 & Section 3.2: Excess risk decomposition and generalization bounds -/

section Risk

variable {Z : Type*} [MeasurableSpace Z] {d : ℕ}

/-- Population (expected) loss $F(x) = \int_{\mathcal{Z}} f(x, z)\, d\mathbb{P}(z)$ on
`EuclideanSpace ℝ (Fin d)`. -/
noncomputable def populationRisk (P : Measure Z) (f : EuclideanSpace ℝ (Fin d) → Z → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ z, f x z ∂P

/-- Unfolding identity for `populationRisk`. -/
theorem populationRisk_def (P : Measure Z) (f : EuclideanSpace ℝ (Fin d) → Z → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    populationRisk P f x = ∫ z, f x z ∂P := rfl

/-- Excess risk $\mathcal{R}(x) = F(x) - \inf_{y \in \Omega} F(y)$ over a parameter domain
`Ω ⊆ EuclideanSpace ℝ (Fin d)`. -/
noncomputable def excessRisk (P : Measure Z) (f : EuclideanSpace ℝ (Fin d) → Z → ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  populationRisk P f x - sInf (populationRisk P f '' Ω)

/-- Unfolding identity for `excessRisk`. -/
theorem excessRisk_def (P : Measure Z) (f : EuclideanSpace ℝ (Fin d) → Z → ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (x : EuclideanSpace ℝ (Fin d)) :
    excessRisk P f Ω x = populationRisk P f x - sInf (populationRisk P f '' Ω) := rfl

/-- Product law $\mathbb{P}^n$ of an i.i.d. sample `S : Fin n → Z` of size `n`. -/
noncomputable def sampleMeasure (P : Measure Z) (n : ℕ) : Measure (Fin n → Z) :=
  Measure.pi (fun _ : Fin n ↦ P)

/-- Unfolding identity for `sampleMeasure`. -/
theorem sampleMeasure_def (P : Measure Z) (n : ℕ) :
    sampleMeasure P n = Measure.pi (fun _ : Fin n ↦ P) := rfl

/-- Instance certifying that `sampleMeasure P n` is a probability measure whenever `P` is. -/
instance instIsProbabilityMeasureSampleMeasure (P : Measure Z) [IsProbabilityMeasure P] (n : ℕ) :
    IsProbabilityMeasure (sampleMeasure P n) := by
  rw [sampleMeasure_def]
  infer_instance

/-- Expected generalization error $\mathcal{E}_{\mathrm{gen}} = \mathbb{E}_S[F(x_S) - F_S(x_S)]$. -/
noncomputable def expectedGenError (P : Measure Z) {n : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → Z → ℝ)
    (xHat : (Fin n → Z) → EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ S, (populationRisk P f (xHat S) - empiricalRisk f S (xHat S)) ∂sampleMeasure P n

/-- Unfolding identity for `expectedGenError`. -/
theorem expectedGenError_def (P : Measure Z) {n : ℕ} (f : EuclideanSpace ℝ (Fin d) → Z → ℝ)
    (xHat : (Fin n → Z) → EuclideanSpace ℝ (Fin d)) :
    expectedGenError P f xHat =
      ∫ S, (populationRisk P f (xHat S) - empiricalRisk f S (xHat S)) ∂sampleMeasure P n := rfl

/-- Expected optimization error $\mathcal{E}_{\mathrm{opt}} = \mathbb{E}_S[F_S(x_S) - F_S(x_S^*)]$.
-/
noncomputable def expectedOptError (P : Measure Z) {n : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → Z → ℝ)
    (xHat xStar : (Fin n → Z) → EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ S, (empiricalRisk f S (xHat S) - empiricalRisk f S (xStar S)) ∂sampleMeasure P n

/-- Unfolding identity for `expectedOptError`. -/
theorem expectedOptError_def (P : Measure Z) {n : ℕ} (f : EuclideanSpace ℝ (Fin d) → Z → ℝ)
    (xHat xStar : (Fin n → Z) → EuclideanSpace ℝ (Fin d)) :
    expectedOptError P f xHat xStar =
      ∫ S, (empiricalRisk f S (xHat S) - empiricalRisk f S (xStar S)) ∂sampleMeasure P n := rfl

/-- At any fixed parameter `x`, the empirical risk under i.i.d. sampling is an unbiased estimator
of the population risk. -/
theorem integral_empiricalRisk_eq_populationRisk (P : Measure Z) [IsProbabilityMeasure P]
    {n : ℕ} (hn : 0 < n) {f : EuclideanSpace ℝ (Fin d) → Z → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hf : Integrable (f x) P) :
    ∫ S, empiricalRisk f S x ∂sampleMeasure P n = populationRisk P f x := by
  have hcoord : ∀ i : Fin n,
      Integrable (fun S : Fin n → Z ↦ f x (S i)) (sampleMeasure P n) := fun i ↦ by
    rw [sampleMeasure_def]
    exact (MeasureTheory.measurePreserving_eval (fun _ ↦ P) i).integrable_comp_of_integrable hf
  have hval : ∀ i : Fin n,
      (∫ S, f x (S i) ∂sampleMeasure P n) = populationRisk P f x := fun i ↦ by
    have hmp := MeasureTheory.measurePreserving_eval (fun _ : Fin n ↦ P) i
    have hae : AEStronglyMeasurable (f x) ((sampleMeasure P n).map (Function.eval i)) := by
      rw [sampleMeasure_def, hmp.map_eq]
      exact hf.aestronglyMeasurable
    calc (∫ S, f x (S i) ∂sampleMeasure P n)
      _ = ∫ z, f x z ∂((sampleMeasure P n).map (Function.eval i)) :=
          (integral_map (measurable_pi_apply i).aemeasurable hae).symm
      _ = populationRisk P f x := by rw [sampleMeasure_def, hmp.map_eq, populationRisk_def]
  simp only [empiricalRisk_def]
  rw [integral_const_mul, integral_finsetSum _ (fun i _ ↦ hcoord i)]
  simp only [hval, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  field_simp [hn']

/-- Excess risk decomposition: for any estimator `xHat` and empirical risk minimizer `xStar` over a
nonempty parameter set `Ω`, the expected excess risk is bounded by the sum of the expected
generalization error and the expected optimization error. -/
theorem expectedExcessRisk_le_add (P : Measure Z) [IsProbabilityMeasure P] {n : ℕ} (hn : 0 < n)
    {f : EuclideanSpace ℝ (Fin d) → Z → ℝ} {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : Ω.Nonempty)
    {xHat xStar : (Fin n → Z) → EuclideanSpace ℝ (Fin d)}
    (hf_int : ∀ x ∈ Ω, Integrable (f x) P)
    (hF_hat : Integrable (fun S ↦ populationRisk P f (xHat S)) (sampleMeasure P n))
    (hFS_hat : Integrable (fun S ↦ empiricalRisk f S (xHat S)) (sampleMeasure P n))
    (hFS_star : Integrable (fun S ↦ empiricalRisk f S (xStar S)) (sampleMeasure P n))
    (hStar_min : ∀ S, IsMinOn (empiricalRisk f S) Ω (xStar S)) :
    (∫ S, excessRisk P f Ω (xHat S) ∂sampleMeasure P n) ≤
      expectedGenError P f xHat + expectedOptError P f xHat xStar := by
  have hbound : ∀ x ∈ Ω,
      (∫ S, populationRisk P f (xHat S) ∂sampleMeasure P n) -
          (expectedGenError P f xHat + expectedOptError P f xHat xStar) ≤
        populationRisk P f x := by
    intro x hx
    have hFS_x : Integrable (fun S ↦ empiricalRisk f S x) (sampleMeasure P n) := by
      refine Integrable.const_mul (integrable_finsetSum _ fun i _ ↦ ?_) _
      rw [sampleMeasure_def]
      exact (MeasureTheory.measurePreserving_eval (fun _ ↦ P) i).integrable_comp_of_integrable
        (hf_int x hx)
    have hle : (∫ S, empiricalRisk f S (xStar S) ∂sampleMeasure P n) ≤
        ∫ S, empiricalRisk f S x ∂sampleMeasure P n :=
      integral_mono hFS_star hFS_x fun S ↦ hStar_min S hx
    rw [integral_empiricalRisk_eq_populationRisk P hn (hf_int x hx)] at hle
    rw [expectedGenError_def, expectedOptError_def, integral_sub hF_hat hFS_hat,
      integral_sub hFS_hat hFS_star]
    linarith
  have hinf : (∫ S, populationRisk P f (xHat S) ∂sampleMeasure P n) -
      (expectedGenError P f xHat + expectedOptError P f xHat xStar) ≤
      sInf (populationRisk P f '' Ω) :=
    le_csInf (hΩ.image _) (by rintro _ ⟨x, hx, rfl⟩; exact hbound x hx)
  have hex : (∫ S, excessRisk P f Ω (xHat S) ∂sampleMeasure P n) =
      (∫ S, populationRisk P f (xHat S) ∂sampleMeasure P n) - sInf (populationRisk P f '' Ω) := by
    simp only [excessRisk_def]
    rw [integral_sub hF_hat (integrable_const _), integral_const, probReal_univ, one_smul]
  linarith

/-- Coordinate-swap involution `(S, z') ↦ (Function.update S k z', S k)` on `(Fin n → Z) × Z`. -/
private def swapSampleCoord {n : ℕ} (k : Fin n) (p : (Fin n → Z) × Z) : (Fin n → Z) × Z :=
  (Function.update p.1 k p.2, p.1 k)

private lemma measurable_swapSampleCoord {n : ℕ} (k : Fin n) :
    Measurable (swapSampleCoord (Z := Z) k) := by
  refine Measurable.prodMk ?_ ((measurable_pi_apply k).comp measurable_fst)
  rw [measurable_pi_iff]
  intro j
  by_cases hjk : j = k
  · subst hjk
    change Measurable (fun p : (Fin n → Z) × Z ↦ Function.update p.1 j p.2 j)
    simp only [Function.update_self]
    exact measurable_snd
  · change Measurable (fun p : (Fin n → Z) × Z ↦ Function.update p.1 k p.2 j)
    simp only [Function.update_of_ne hjk]
    exact (measurable_pi_apply j).comp measurable_fst

private def swapSampleCoordEquiv {n : ℕ} (k : Fin n) :
    ((Fin n → Z) × Z) ≃ᵐ ((Fin n → Z) × Z) where
  toFun := swapSampleCoord k
  invFun := swapSampleCoord k
  left_inv := fun ⟨S, z'⟩ ↦ by
    ext1
    · ext j
      by_cases hjk : j = k
      · subst hjk; simp [swapSampleCoord]
      · simp [swapSampleCoord]
    · simp [swapSampleCoord]
  right_inv := fun ⟨S, z'⟩ ↦ by
    ext1
    · ext j
      by_cases hjk : j = k
      · subst hjk; simp [swapSampleCoord]
      · simp [swapSampleCoord]
    · simp [swapSampleCoord]
  measurable_toFun := measurable_swapSampleCoord k
  measurable_invFun := measurable_swapSampleCoord k

/-- Swapping `S k` with an independent fresh sample `z' ~ P` preserves `(sampleMeasure P n).prod P`.
-/
private lemma measurePreserving_swapSampleCoord (P : Measure Z) [IsProbabilityMeasure P] {n : ℕ}
    (k : Fin n) :
    MeasurePreserving (swapSampleCoordEquiv (Z := Z) k)
      ((sampleMeasure P n).prod P) ((sampleMeasure P n).prod P) := by
  let e : ((Fin n → Z) × Z) ≃ᵐ (Option (Fin n) → Z) :=
    { toFun := fun p o ↦ Option.casesOn o p.2 p.1
      invFun := fun g ↦ (fun i ↦ g (some i), g none)
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun g ↦ by ext (_ | _) <;> rfl
      measurable_toFun := measurable_pi_iff.mpr fun
        | none => measurable_snd
        | some i => (measurable_pi_apply i).comp measurable_fst
      measurable_invFun := Measurable.prodMk
        (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (some i))
        (measurable_pi_apply none) }
  have he_mp : MeasurePreserving e ((sampleMeasure P n).prod P)
      (Measure.pi (fun _ : Option (Fin n) ↦ P)) := by
    refine ⟨e.measurable, ?_⟩
    symm
    refine Measure.pi_eq fun s hs ↦ ?_
    have hpre : e ⁻¹' Set.univ.pi s = (Set.univ.pi fun i ↦ s (some i)) ×ˢ s none := by
      ext ⟨S, z'⟩
      constructor
      · intro h
        exact ⟨fun i _ ↦ h (some i) trivial, h none trivial⟩
      · rintro ⟨h1, h2⟩ (_ | i) _
        · exact h2
        · exact h1 i trivial
    rw [Measure.map_apply e.measurable (MeasurableSet.univ_pi hs), hpre, Measure.prod_prod,
      sampleMeasure_def, Measure.pi_pi]
    simp [Fintype.prod_option, mul_comm]
  let σ : Option (Fin n) ≃ Option (Fin n) := Equiv.swap (some k) none
  let πσ := (MeasurableEquiv.piCongrLeft (fun _ : Option (Fin n) ↦ Z) σ).symm
  have hσ_mp : MeasurePreserving πσ
      (Measure.pi (fun _ : Option (Fin n) ↦ P))
      (Measure.pi (fun _ : Option (Fin n) ↦ P)) :=
    (MeasureTheory.measurePreserving_piCongrLeft (fun _ : Option (Fin n) ↦ P) σ).symm
  have hcomp : (swapSampleCoordEquiv (Z := Z) k : ((Fin n → Z) × Z) → ((Fin n → Z) × Z)) =
      e.symm ∘ πσ ∘ e := by
    funext ⟨S, z'⟩
    have hsymm : ∀ g : Option (Fin n) → Z, e.symm g = (fun i ↦ g (some i), g none) :=
      fun _ ↦ rfl
    have hpi : ∀ (g : Option (Fin n) → Z) (o : Option (Fin n)), πσ g o = g (σ o) :=
      fun _ _ ↦ rfl
    simp only [Function.comp_apply, hsymm]
    ext1
    · ext j
      dsimp only
      rw [hpi]
      by_cases hjk : j = k
      · subst hjk
        simp [swapSampleCoordEquiv, swapSampleCoord, σ, e]
      · have hne1 : some j ≠ some k := by simp [hjk]
        have hne2 : some j ≠ (none : Option (Fin n)) := Option.some_ne_none j
        simp [swapSampleCoordEquiv, swapSampleCoord, hjk, σ,
          Equiv.swap_apply_of_ne_of_ne hne1 hne2, e]
    · rw [hpi]
      simp [swapSampleCoordEquiv, swapSampleCoord, σ, e]
  rw [hcomp]
  exact (he_mp.symm.comp hσ_mp).comp he_mp

/-- Leave-one-out symmetrization identity expressing expected generalization error as the average
over `k : Fin n` of single-coordinate replacement differences. -/
theorem expectedGenError_eq_sum_swap (P : Measure Z) [IsProbabilityMeasure P]
    {n : ℕ} (hn : 0 < n) {f : EuclideanSpace ℝ (Fin d) → Z → ℝ}
    {xHat : (Fin n → Z) → EuclideanSpace ℝ (Fin d)}
    (hf_eval : Integrable (fun p : (Fin n → Z) × Z ↦ f (xHat p.1) p.2)
      ((sampleMeasure P n).prod P))
    (hf_emp : ∀ k : Fin n, Integrable (fun S : Fin n → Z ↦ f (xHat S) (S k))
      (sampleMeasure P n)) :
    expectedGenError P f xHat =
      (n : ℝ)⁻¹ * ∑ k : Fin n,
        ∫ p, (f (xHat p.1) p.2 - f (xHat (Function.update p.1 k p.2)) p.2)
          ∂((sampleMeasure P n).prod P) := by
  let μprod := (sampleMeasure P n).prod P
  have hF_int : Integrable (fun S ↦ populationRisk P f (xHat S)) (sampleMeasure P n) := by
    simpa [populationRisk_def] using hf_eval.integral_prod_left
  have hFS_int : Integrable (fun S ↦ empiricalRisk f S (xHat S)) (sampleMeasure P n) :=
    Integrable.const_mul (integrable_finsetSum _ fun k _ ↦ hf_emp k) _
  have hswap_eq : ∀ k : Fin n,
      (∫ S, f (xHat S) (S k) ∂sampleMeasure P n) =
        ∫ p, f (xHat (Function.update p.1 k p.2)) p.2 ∂μprod := fun k ↦ by
    have hprod_k : Integrable (fun p : (Fin n → Z) × Z ↦ f (xHat p.1) (p.1 k)) μprod :=
      (hf_emp k).comp_fst P
    have h1 : (∫ S, f (xHat S) (S k) ∂sampleMeasure P n) =
        ∫ p, f (xHat p.1) (p.1 k) ∂μprod := by
      rw [integral_prod _ hprod_k]
      simp [integral_const, probReal_univ]
    have hmp := measurePreserving_swapSampleCoord P k
    have h2 : (∫ p, f (xHat (Function.update p.1 k p.2)) p.2 ∂μprod) =
        ∫ p, f (xHat p.1) (p.1 k) ∂μprod := by
      have hfun : (fun p : (Fin n → Z) × Z ↦ f (xHat (Function.update p.1 k p.2)) p.2) =
          fun p ↦ (fun q : (Fin n → Z) × Z ↦ f (xHat q.1) (q.1 k))
            (swapSampleCoordEquiv k p) := by
        funext ⟨S, z'⟩
        simp [swapSampleCoordEquiv, swapSampleCoord]
      rw [hfun]
      exact hmp.integral_comp' (fun q : (Fin n → Z) × Z ↦ f (xHat q.1) (q.1 k))
    exact h1.trans h2.symm
  have hswap_int : ∀ k : Fin n,
      Integrable (fun p : (Fin n → Z) × Z ↦ f (xHat (Function.update p.1 k p.2)) p.2) μprod :=
    fun k ↦ by
      have h1 := (measurePreserving_swapSampleCoord P k).integrable_comp_of_integrable
        (g := fun q : (Fin n → Z) × Z ↦ f (xHat q.1) (q.1 k)) ((hf_emp k).comp_fst P)
      refine h1.congr (ae_of_all _ fun ⟨S, z'⟩ ↦ ?_)
      simp [swapSampleCoordEquiv, swapSampleCoord]
  rw [expectedGenError_def, integral_sub hF_int hFS_int]
  have hpop : (∫ S, populationRisk P f (xHat S) ∂sampleMeasure P n) =
      ∫ p, f (xHat p.1) p.2 ∂μprod := by
    simpa [populationRisk_def] using (integral_prod _ hf_eval).symm
  have hemp : (∫ S, empiricalRisk f S (xHat S) ∂sampleMeasure P n) =
      (n : ℝ)⁻¹ * ∑ k : Fin n,
        ∫ p, f (xHat (Function.update p.1 k p.2)) p.2 ∂μprod := by
    simp only [empiricalRisk_def]
    rw [integral_const_mul, integral_finsetSum _ fun k _ ↦ hf_emp k]
    congr 1
    exact sum_congr rfl fun k _ ↦ hswap_eq k
  rw [hpop, hemp]
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hsum_pop : (∫ p, f (xHat p.1) p.2 ∂μprod) =
      (n : ℝ)⁻¹ * ∑ _k : Fin n, ∫ p, f (xHat p.1) p.2 ∂μprod := by
    simp [sum_const, nsmul_eq_mul, hn']
  rw [hsum_pop, ← mul_sub, ← sum_sub_distrib]
  congr 1
  exact sum_congr rfl fun k _ ↦ (integral_sub hf_eval (hswap_int k)).symm

/-- Deterministic `τ`-uniform stability implies expected generalization error bounded by `τ` in
absolute value. -/
theorem abs_expectedGenError_le_of_isUniformlyStable (P : Measure Z) [IsProbabilityMeasure P]
    {n : ℕ} (hn : 0 < n) {f : EuclideanSpace ℝ (Fin d) → Z → ℝ} {τ : ℝ}
    {xHat : (Fin n → Z) → EuclideanSpace ℝ (Fin d)} (hstab : IsUniformlyStable f τ xHat)
    (hf_eval : Integrable (fun p : (Fin n → Z) × Z ↦ f (xHat p.1) p.2)
      ((sampleMeasure P n).prod P))
    (hf_emp : ∀ k : Fin n, Integrable (fun S : Fin n → Z ↦ f (xHat S) (S k))
      (sampleMeasure P n)) :
    |expectedGenError P f xHat| ≤ τ := by
  let μprod := (sampleMeasure P n).prod P
  have hswap_int : ∀ k : Fin n,
      Integrable (fun p : (Fin n → Z) × Z ↦ f (xHat (Function.update p.1 k p.2)) p.2) μprod :=
    fun k ↦ by
      have h1 := (measurePreserving_swapSampleCoord P k).integrable_comp_of_integrable
        (g := fun q : (Fin n → Z) × Z ↦ f (xHat q.1) (q.1 k)) ((hf_emp k).comp_fst P)
      refine h1.congr (ae_of_all _ fun ⟨S, z'⟩ ↦ ?_)
      simp [swapSampleCoordEquiv, swapSampleCoord]
  rw [expectedGenError_eq_sum_swap P hn hf_eval hf_emp, abs_mul,
    abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))]
  have hterm : ∀ k : Fin n,
      |∫ p, (f (xHat p.1) p.2 - f (xHat (Function.update p.1 k p.2)) p.2) ∂μprod| ≤ τ := by
    intro k
    calc |∫ p, (f (xHat p.1) p.2 - f (xHat (Function.update p.1 k p.2)) p.2) ∂μprod|
      _ ≤ ∫ p, |f (xHat p.1) p.2 - f (xHat (Function.update p.1 k p.2)) p.2| ∂μprod :=
          abs_integral_le_integral_abs
      _ ≤ ∫ _p, τ ∂μprod :=
          integral_mono (hf_eval.sub (hswap_int k)).abs (integrable_const τ)
            fun p ↦ hstab p.1 k p.2 p.2
      _ = τ := by simp [integral_const, probReal_univ]
  calc (n : ℝ)⁻¹ * |∑ k : Fin n,
          ∫ p, (f (xHat p.1) p.2 - f (xHat (Function.update p.1 k p.2)) p.2) ∂μprod|
    _ ≤ (n : ℝ)⁻¹ * ∑ k : Fin n,
          |∫ p, (f (xHat p.1) p.2 - f (xHat (Function.update p.1 k p.2)) p.2) ∂μprod| :=
        mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (inv_nonneg.mpr (Nat.cast_nonneg n))
    _ ≤ (n : ℝ)⁻¹ * ∑ _k : Fin n, τ :=
        mul_le_mul_of_nonneg_left (sum_le_sum fun k _ ↦ hterm k)
          (inv_nonneg.mpr (Nat.cast_nonneg n))
    _ = τ := by
        have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
        simp [sum_const, nsmul_eq_mul, hn']

/-- Randomized `τ`-uniform stability in expectation implies expected generalization error bounded
by `τ` in absolute value. -/
theorem abs_expectedGenError_le_of_isUniformlyStableInExpectation
    {Ω_alg : Type*} [MeasurableSpace Ω_alg] (P_alg : Measure Ω_alg) [IsProbabilityMeasure P_alg]
    (P : Measure Z) [IsProbabilityMeasure P] {n : ℕ} (hn : 0 < n)
    {f : EuclideanSpace ℝ (Fin d) → Z → ℝ} {τ : ℝ}
    {xRand : Ω_alg → (Fin n → Z) → EuclideanSpace ℝ (Fin d)}
    (hstab : IsUniformlyStableInExpectation P_alg f τ xRand)
    (hf_joint : Integrable (fun q : Ω_alg × ((Fin n → Z) × Z) ↦ f (xRand q.1 q.2.1) q.2.2)
      (P_alg.prod ((sampleMeasure P n).prod P)))
    (hf_emp_joint : ∀ k : Fin n,
      Integrable (fun q : Ω_alg × (Fin n → Z) ↦ f (xRand q.1 q.2) (q.2 k))
        (P_alg.prod (sampleMeasure P n))) :
    |∫ ω, expectedGenError P f (xRand ω) ∂P_alg| ≤ τ := by
  let μprod := (sampleMeasure P n).prod P
  let proj : Ω_alg × ((Fin n → Z) × Z) → Ω_alg × (Fin n → Z) := fun q ↦ (q.1, q.2.1)
  have hproj_meas : Measurable proj :=
    Measurable.prodMk measurable_fst (measurable_fst.comp measurable_snd)
  have hmp_proj : MeasurePreserving proj (P_alg.prod μprod) (P_alg.prod (sampleMeasure P n)) :=
    ⟨hproj_meas, by
      symm
      refine Measure.prod_eq fun A B hA hB ↦ ?_
      have hpre : proj ⁻¹' (A ×ˢ B) = A ×ˢ (B ×ˢ Set.univ) := by ext ⟨_, _, _⟩; simp [proj]
      rw [Measure.map_apply hproj_meas (hA.prod hB), hpre, Measure.prod_prod, Measure.prod_prod,
        measure_univ, mul_one]⟩
  have hswap_int : ∀ k : Fin n,
      Integrable (fun q : Ω_alg × ((Fin n → Z) × Z) ↦
        f (xRand q.1 (Function.update q.2.1 k q.2.2)) q.2.2) (P_alg.prod μprod) := fun k ↦ by
    have hpk := hmp_proj.integrable_comp_of_integrable (hf_emp_joint k)
    have hsw := ((MeasurePreserving.id P_alg).prod
      (measurePreserving_swapSampleCoord P k)).integrable_comp_of_integrable hpk
    refine hsw.congr (ae_of_all _ fun ⟨ω, S, z'⟩ ↦ ?_)
    simp [proj, swapSampleCoordEquiv, swapSampleCoord]
  have hae_eval : ∀ᵐ ω ∂P_alg,
      Integrable (fun p : (Fin n → Z) × Z ↦ f (xRand ω p.1) p.2) μprod :=
    hf_joint.prod_right_ae
  have hae_emp : ∀ᵐ ω ∂P_alg, ∀ k : Fin n,
      Integrable (fun S : Fin n → Z ↦ f (xRand ω S) (S k)) (sampleMeasure P n) :=
    Filter.eventually_all.mpr fun k ↦ (hf_emp_joint k).prod_right_ae
  have hae_eq : ∀ᵐ ω ∂P_alg, expectedGenError P f (xRand ω) =
      (n : ℝ)⁻¹ * ∑ k : Fin n,
        ∫ p, (f (xRand ω p.1) p.2 - f (xRand ω (Function.update p.1 k p.2)) p.2) ∂μprod :=
    (hae_eval.and hae_emp).mono fun ω ⟨h1, h2⟩ ↦ expectedGenError_eq_sum_swap P hn h1 h2
  have hdiff_k : ∀ k : Fin n, Integrable (fun q : Ω_alg × ((Fin n → Z) × Z) ↦
      f (xRand q.1 q.2.1) q.2.2 - f (xRand q.1 (Function.update q.2.1 k q.2.2)) q.2.2)
      (P_alg.prod μprod) := fun k ↦ hf_joint.sub (hswap_int k)
  rw [integral_congr_ae hae_eq, integral_const_mul,
    integral_finsetSum _ fun k _ ↦ (hdiff_k k).integral_prod_left,
    abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))]
  have hterm : ∀ k : Fin n,
      |∫ ω, (∫ p, (f (xRand ω p.1) p.2 - f (xRand ω (Function.update p.1 k p.2)) p.2) ∂μprod)
        ∂P_alg| ≤ τ := by
    intro k
    have hsw_eq :
        (∫ ω, (∫ p, (f (xRand ω p.1) p.2 - f (xRand ω (Function.update p.1 k p.2)) p.2) ∂μprod)
          ∂P_alg) =
        ∫ p, (∫ ω, (f (xRand ω p.1) p.2 - f (xRand ω (Function.update p.1 k p.2)) p.2) ∂P_alg)
          ∂μprod := by
      rw [← integral_prod _ (hdiff_k k), integral_prod_symm _ (hdiff_k k)]
    rw [hsw_eq]
    calc |∫ p, (∫ ω, (f (xRand ω p.1) p.2 - f (xRand ω (Function.update p.1 k p.2)) p.2) ∂P_alg)
            ∂μprod|
      _ ≤ ∫ p, |∫ ω, (f (xRand ω p.1) p.2 - f (xRand ω (Function.update p.1 k p.2)) p.2) ∂P_alg|
            ∂μprod := abs_integral_le_integral_abs
      _ ≤ ∫ p, (∫ ω, |f (xRand ω p.1) p.2 - f (xRand ω (Function.update p.1 k p.2)) p.2| ∂P_alg)
            ∂μprod :=
          integral_mono (hdiff_k k).integral_prod_right.abs (hdiff_k k).abs.integral_prod_right
            fun _ ↦ abs_integral_le_integral_abs
      _ ≤ ∫ _p, τ ∂μprod :=
          integral_mono (hdiff_k k).abs.integral_prod_right (integrable_const τ)
            fun p ↦ hstab p.1 k p.2 p.2
      _ = τ := by simp [integral_const, probReal_univ]
  calc (n : ℝ)⁻¹ * |∑ k : Fin n,
          ∫ ω, (∫ p, (f (xRand ω p.1) p.2 - f (xRand ω (Function.update p.1 k p.2)) p.2) ∂μprod)
            ∂P_alg|
    _ ≤ (n : ℝ)⁻¹ * ∑ k : Fin n,
          |∫ ω, (∫ p, (f (xRand ω p.1) p.2 - f (xRand ω (Function.update p.1 k p.2)) p.2) ∂μprod)
            ∂P_alg| :=
        mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (inv_nonneg.mpr (Nat.cast_nonneg n))
    _ ≤ (n : ℝ)⁻¹ * ∑ _k : Fin n, τ :=
        mul_le_mul_of_nonneg_left (sum_le_sum fun k _ ↦ hterm k)
          (inv_nonneg.mpr (Nat.cast_nonneg n))
    _ = τ := by
        have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
        simp [sum_const, nsmul_eq_mul, hn']

end Risk

/-! ### Non-vacuity witness -/

section NonVacuity

private def witnessSign (b : Bool) : ℝ :=
  if b then 1 else -1

private lemma abs_witnessMean_le_one (a b : Bool) :
    |(witnessSign a + witnessSign b) / 2| ≤ 1 := by
  cases a <;> cases b <;> norm_num [witnessSign]

private lemma abs_witnessDiff_le (a b c z : Bool) :
    |((witnessSign a + witnessSign b) / 4 - witnessSign z) ^ 2 -
      ((witnessSign c + witnessSign b) / 4 - witnessSign z) ^ 2| ≤ 5 / 4 := by
  cases a <;> cases b <;> cases c <;> cases z <;> norm_num [witnessSign]

/-- Unconditional non-degenerate joint-hypothesis witness certifying simultaneously that the
excess-risk decomposition and deterministic uniform-stability generalization bound are satisfied
on `EuclideanSpace ℝ (Fin 2)` with sample size `2`, a nontrivial probability law on `Bool`, a
non-constant loss, a nonempty bounded parameter domain, an explicit empirical risk minimizer, and
a non-constant uniformly stable estimator. -/
theorem exists_excessRisk_and_uniformStability_witness :
    ∃ (P : Measure Bool) (f : EuclideanSpace ℝ (Fin 2) → Bool → ℝ)
      (Ω : Set (EuclideanSpace ℝ (Fin 2)))
      (xHat xStar : (Fin 2 → Bool) → EuclideanSpace ℝ (Fin 2)) (τ : ℝ),
      (∃ x₁ x₂ z, f x₁ z ≠ f x₂ z) ∧
      (∃ S₁ S₂, xHat S₁ ≠ xHat S₂) ∧
      IsProbabilityMeasure P ∧
      Ω.Nonempty ∧
      (∀ S, xStar S ∈ Ω ∧ IsMinOn (empiricalRisk f S) Ω (xStar S)) ∧
      0 < τ ∧
      IsUniformlyStable f τ xHat ∧
      (∫ S, excessRisk P f Ω (xHat S) ∂sampleMeasure P 2) ≤
        expectedGenError P f xHat + expectedOptError P f xHat xStar ∧
      |expectedGenError P f xHat| ≤ τ := by
  let P : Measure Bool := uniformOn (Set.univ : Set Bool)
  have hP : IsProbabilityMeasure P :=
    ⟨uniformOn_of_univ Set.finite_univ Set.univ_nonempty⟩
  let f : EuclideanSpace ℝ (Fin 2) → Bool → ℝ :=
    fun x b ↦ (x.ofLp 0 - witnessSign b) ^ 2
  let Ω : Set (EuclideanSpace ℝ (Fin 2)) := {x | ‖x‖ ≤ 1}
  let xStar : (Fin 2 → Bool) → EuclideanSpace ℝ (Fin 2) :=
    fun S ↦ EuclideanSpace.single (0 : Fin 2) ((witnessSign (S 0) + witnessSign (S 1)) / 2)
  let xHat : (Fin 2 → Bool) → EuclideanSpace ℝ (Fin 2) :=
    fun S ↦ (1 / 2 : ℝ) • xStar S
  let τ : ℝ := 5 / 4
  have hxStar_zero : ∀ S : Fin 2 → Bool,
      (xStar S).ofLp 0 = (witnessSign (S 0) + witnessSign (S 1)) / 2 := by
    intro S
    change (EuclideanSpace.single (0 : Fin 2)
      ((witnessSign (S 0) + witnessSign (S 1)) / 2)).ofLp 0 = _
    simp [EuclideanSpace.single]
  have hxHat_zero : ∀ S : Fin 2 → Bool,
      (xHat S).ofLp 0 = (witnessSign (S 0) + witnessSign (S 1)) / 4 := by
    intro S
    change ((1 / 2 : ℝ) • xStar S).ofLp 0 = _
    rw [PiLp.smul_apply, smul_eq_mul, hxStar_zero S]
    ring
  have hf_nonconst : ∃ x₁ x₂ z, f x₁ z ≠ f x₂ z := by
    refine ⟨0, EuclideanSpace.single (0 : Fin 2) 1, true, ?_⟩
    simp [f, witnessSign, EuclideanSpace.single]
  have hxHat_nonconst : ∃ S₁ S₂, xHat S₁ ≠ xHat S₂ := by
    refine ⟨fun _ ↦ true, fun _ ↦ false, fun h ↦ ?_⟩
    have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x.ofLp 0) h
    rw [hxHat_zero (fun _ ↦ true), hxHat_zero (fun _ ↦ false)] at h0
    norm_num [witnessSign] at h0
  have hΩ : Ω.Nonempty := ⟨0, by simp [Ω]⟩
  have hStar : ∀ S, xStar S ∈ Ω ∧ IsMinOn (empiricalRisk f S) Ω (xStar S) := by
    intro S
    refine ⟨?_, ?_⟩
    · change ‖EuclideanSpace.single (0 : Fin 2)
        ((witnessSign (S 0) + witnessSign (S 1)) / 2)‖ ≤ 1
      rw [EuclideanSpace.single, PiLp.norm_single, Real.norm_eq_abs]
      exact abs_witnessMean_le_one (S 0) (S 1)
    · intro x _hx
      change empiricalRisk f S (xStar S) ≤ empiricalRisk f S x
      rw [empiricalRisk_def, empiricalRisk_def]
      simp only [Fin.sum_univ_two, f, hxStar_zero S]
      nlinarith [sq_nonneg (x.ofLp 0 - (witnessSign (S 0) + witnessSign (S 1)) / 2)]
  have hτ : (0 : ℝ) < τ := by norm_num [τ]
  have hstab : IsUniformlyStable f τ xHat := by
    intro S k z' z
    simp only [f, hxHat_zero]
    fin_cases k
    · simpa [Function.update] using abs_witnessDiff_le (S 0) (S 1) z' z
    · simpa [Function.update, add_comm] using abs_witnessDiff_le (S 1) (S 0) z' z
  have hexcess :
      (∫ S, excessRisk P f Ω (xHat S) ∂sampleMeasure P 2) ≤
        expectedGenError P f xHat + expectedOptError P f xHat xStar :=
    expectedExcessRisk_le_add P (by norm_num : 0 < 2) hΩ
      (fun _ _ ↦ Integrable.of_finite) Integrable.of_finite
      Integrable.of_finite Integrable.of_finite (fun S ↦ (hStar S).2)
  have hgen : |expectedGenError P f xHat| ≤ τ :=
    abs_expectedGenError_le_of_isUniformlyStable P (by norm_num : 0 < 2) hstab
      Integrable.of_finite (fun _ ↦ Integrable.of_finite)
  exact ⟨P, f, Ω, xHat, xStar, τ, hf_nonconst, hxHat_nonconst, hP, hΩ, hStar, hτ, hstab,
    hexcess, hgen⟩

end NonVacuity

end Papers.arxiv_2211_03970
