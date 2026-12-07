module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yang Liu and Robert J. B. Goudie, "A General Framework for Cutting Feedback within Modularised
Bayesian Inference", arXiv:2211.03274 (v3), https://arxiv.org/abs/2211.03274 (published in J R Stat
Soc Series B Stat Methodol (2025) 87(4):1171-1199, https://doi.org/10.1093/jrsssb/qkaf012).
Original paper copyright (c) 2022-2025 Yang Liu and Robert J. B. Goudie, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2211_03274.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Marginal
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Factorized DAG Markov Density Models and Self-Contained Module Posteriors

This module formalizes the measure-theoretic Markov-factorized DAG density model (`\label{E8}`,
Section 2.1, Equation 1), slice marginalization, DAG factor-product normalization, and normalized
self-contained and conditional self-contained module posteriors of
Yang Liu and Robert J. B. Goudie, *"A General Framework for Cutting Feedback within Modularised
Bayesian Inference"* (`arXiv:2211.03274v3`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2211_03274.updateSlice`, `Papers.arxiv_2211_03274.DAGMarkovModel`,
  `Papers.arxiv_2211_03274.DAGMarkovModel.sliceMeasure`,
  `Papers.arxiv_2211_03274.DAGMarkovModel.marginalize`,
  `Papers.arxiv_2211_03274.DAGMarkovModel.marginalize_union`,
  `Papers.arxiv_2211_03274.DAGMarkovModel.lintegral_updateSlice_union`
- `Papers.arxiv_2211_03274.DAGMarkovModel.subFactorProd`,
  `Papers.arxiv_2211_03274.DAGMarkovModel.jointDensity`,
  `Papers.arxiv_2211_03274.DAGMarkovModel.marginalDensity`,
  `Papers.arxiv_2211_03274.DAGMarkovModel.marginalDensity_of_isAncestralSet`,
  `Papers.arxiv_2211_03274.DAGMarkovModel.condDensity`
- `Papers.arxiv_2211_03274.DAGMarkovModel.modulePosterior`,
  `Papers.arxiv_2211_03274.DAGMarkovModel.moduleCondPosterior`,
  `Papers.arxiv_2211_03274.DAGMarkovModel.selfContainedFullPosterior`,
  `Papers.arxiv_2211_03274.DAGMarkovModel.selfContainedSupportPosterior`,
  `Papers.arxiv_2211_03274.DAGMarkovModel.condDensity_eq_selfContainedFullPosterior`,
  `Papers.arxiv_2211_03274.DAGMarkovModel.condDensity_eq_selfContainedSupportPosterior`

## Source correspondence

- `\label{E8}` (Section 2.1, Equation 1): `DAGMarkovModel`, `DAGMarkovModel.subFactorProd`,
  `DAGMarkovModel.jointDensity`, `DAGMarkovModel.marginalize`,
  `DAGMarkovModel.marginalize_subFactorProd_eq_one`,
  `DAGMarkovModel.marginalize_jointDensity_univ_eq_one`.
- `\label{DE1}` (Section 2.2, Definition 2): `DAGMarkovModel.selfContainedFullPosterior`,
  `DAGMarkovModel.selfContainedSupportPosterior`,
  `DAGMarkovModel.selfContainedSupportPosterior_congr`,
  `DAGMarkovModel.marginalize_selfContainedSupportPosterior_eq`,
  `DAGMarkovModel.condDensity_eq_selfContainedFullPosterior`,
  `DAGMarkovModel.condDensity_eq_selfContainedSupportPosterior`.
- `\label{DE2}` (Section 2.3.4, Definition 4): `DAGMarkovModel.modulePosterior`,
  `DAGMarkovModel.moduleCondPosterior`, `DAGMarkovModel.marginalize_moduleCondPosterior_eq_one`,
  `DAGMarkovModel.moduleCondPosterior_congr`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2211_03274

open Finset Function MeasureTheory
open scoped ENNReal

-- Section 2.1: factorized DAG Markov density models
section MarkovDensityModel
variable {V : Type*}

/-- Coordinate slice update replacing coordinates in `S : Set V` of `x : ∀ v, Ω v` with `y`. -/
noncomputable def updateSlice {Ω : V → Type*} (S : Set V) (x : ∀ v, Ω v) (y : ∀ v : S, Ω v.1) :
    ∀ v, Ω v := fun v ↦ by classical exact if hv : v ∈ S then y ⟨v, hv⟩ else x v
lemma updateSlice_def {Ω : V → Type*} (S : Set V) [DecidablePred (· ∈ S)] (x : ∀ v, Ω v)
    (y : ∀ v : S, Ω v.1) : updateSlice S x y = fun v ↦ if hv : v ∈ S then y ⟨v, hv⟩ else x v := by
  ext v; unfold updateSlice; split_ifs <;> rfl
@[simp] lemma updateSlice_of_mem {Ω : V → Type*} {S : Set V} {x : ∀ v, Ω v}
    {y : ∀ v : S, Ω v.1} {v : V} (hv : v ∈ S) : updateSlice S x y v = y ⟨v, hv⟩ := by
  classical simp [updateSlice_def, hv]
@[simp] lemma updateSlice_of_notMem {Ω : V → Type*} {S : Set V} {x : ∀ v, Ω v}
    {y : ∀ v : S, Ω v.1} {v : V} (hv : v ∉ S) : updateSlice S x y v = x v := by
  classical simp [updateSlice_def, hv]
@[simp] lemma updateSlice_empty {Ω : V → Type*} (x : ∀ v, Ω v)
    (y : ∀ v : (∅ : Set V), Ω v.1) : updateSlice ∅ x y = x := by ext v; simp

/-- Measurability of `y ↦ updateSlice S x y` on `∀ v : S, Ω v.1`. -/
theorem measurable_updateSlice {Ω : V → Type*} [∀ v, MeasurableSpace (Ω v)] (S : Set V)
    (x : ∀ v, Ω v) : Measurable (updateSlice S x) := by
  rw [measurable_pi_iff]; intro v
  by_cases hv : v ∈ S
  · simpa [hv] using (measurable_pi_apply (⟨v, hv⟩ : S))
  · simp [hv]

/-- Factorized DAG Markov density model on heterogeneous coordinate spaces `Ω : V → Type*`,
assigning to each vertex `v : V` a σ-finite measure `μ v` and a measurable nonnegative local
conditional density factor $p(x_v \mid x_{\mathrm{pa}(v)})$ depending only on `x v` and parents in
`G.inNeighborSet v` and integrating to `1` under `μ v`. -/
@[ext]
structure DAGMarkovModel (G : Digraph V) (Ω : V → Type*) [∀ v, MeasurableSpace (Ω v)] where
  /-- Coordinate reference measure at vertex `v`. -/
  μ : ∀ v, Measure (Ω v)
  /-- Every coordinate reference measure `μ v` is σ-finite. -/
  sigmaFinite : ∀ v, SigmaFinite (μ v)
  /-- Local conditional probability density factor $p(\psi_v \mid \mathrm{pa}(\psi_v))$ at `v`. -/
  factor : V → (∀ v, Ω v) → ℝ
  /-- Joint measurability of each local conditional density factor. -/
  factor_measurable : ∀ v, Measurable (factor v)
  /-- Nonnegativity of each local conditional density factor. -/
  factor_nonneg : ∀ (v : V) (x : ∀ v, Ω v), 0 ≤ factor v x
  /-- Markov parent locality: `factor v` depends only on `v` and `G.inNeighborSet v`. -/
  factor_congr : ∀ (v : V) {x y : ∀ v, Ω v},
    x v = y v → (∀ u ∈ G.inNeighborSet v, x u = y u) → factor v x = factor v y
  /-- Conditional density normalization: `factor v` integrates to `1` over `Ω v`. -/
  factor_lintegral_eq_one : ∀ (v : V) (x : ∀ v, Ω v),
    ((by classical exact ∫⁻ t : Ω v, ENNReal.ofReal (factor v (Function.update x v t)) ∂(μ v)) :
      ℝ≥0∞) = 1

namespace DAGMarkovModel
variable {G : Digraph V} {Ω : V → Type*} [∀ v, MeasurableSpace (Ω v)]
private lemma factor_lintegral_eq_one' [DecidableEq V] (M : DAGMarkovModel G Ω) (v : V)
    (x : ∀ w, Ω w) :
    (∫⁻ t : Ω v, ENNReal.ofReal (M.factor v (Function.update x v t)) ∂(M.μ v)) = 1 := by
  have hlin := M.factor_lintegral_eq_one v x
  have hcongr : ∀ t : Ω v, @Function.update V Ω (Classical.decEq V) x v t = Function.update x v t :=
    fun _ ↦ by ext w; by_cases hw : w = v <;> simp [Function.update, hw]
  simpa [hcongr] using hlin

/-- `factor v` is integrable along coordinate `v` for every configuration `x`. -/
theorem factor_integrable [DecidableEq V] (M : DAGMarkovModel G Ω) (v : V) (x : ∀ w, Ω w) :
    Integrable (fun t : Ω v ↦ M.factor v (Function.update x v t)) (M.μ v) := by
  refine ⟨((M.factor_measurable v).comp (measurable_update x)).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun t ↦ M.factor_nonneg v _),
    M.factor_lintegral_eq_one' v x]; exact ENNReal.one_lt_top

/-- Bochner normalization `∫ t, M.factor v (Function.update x v t) ∂(M.μ v) = 1`. -/
theorem factor_integral_eq_one [DecidableEq V] (M : DAGMarkovModel G Ω) (v : V) (x : ∀ w, Ω w) :
    (∫ t : Ω v, M.factor v (Function.update x v t) ∂(M.μ v)) = 1 := by
  rw [integral_eq_lintegral_of_nonneg_ae
    (ae_of_all _ fun t ↦ M.factor_nonneg v (Function.update x v t))
    ((M.factor_measurable v).comp (measurable_update x)).aestronglyMeasurable,
    M.factor_lintegral_eq_one' v x, ENNReal.toReal_one]

private noncomputable def sliceUnionMeasurableEquiv {S T : Set V} (hST : Disjoint S T) :
    ((∀ v : S, Ω v.1) × (∀ v : T, Ω v.1)) ≃ᵐ (∀ v : ↥(S ∪ T), Ω v.1) := by
  classical
  exact (MeasurableEquiv.sumPiEquivProdPi
      (fun s : S ⊕ T ↦ Ω ((Equiv.Set.union hST).symm s).1)).symm.trans
    (MeasurableEquiv.piCongrLeft (fun v : ↥(S ∪ T) ↦ Ω v.1) (Equiv.Set.union hST).symm)
private lemma updateSlice_sliceUnionMeasurableEquiv {S T : Set V} (hST : Disjoint S T)
    (x : ∀ v, Ω v) (y : ∀ v : S, Ω v.1) (z : ∀ v : T, Ω v.1) :
    updateSlice (S ∪ T) x (sliceUnionMeasurableEquiv hST (y, z)) =
      updateSlice T (updateSlice S x y) z := by
  classical
  ext v; by_cases hvT : v ∈ T
  · rw [updateSlice_of_mem (Or.inr hvT), updateSlice_of_mem hvT]
    exact Equiv.piCongrLeft_sumInr (fun w : ↥(S ∪ T) ↦ Ω w.1) (Equiv.Set.union hST).symm y z
      ⟨v, hvT⟩
  · by_cases hvS : v ∈ S
    · rw [updateSlice_of_mem (Or.inl hvS), updateSlice_of_notMem hvT, updateSlice_of_mem hvS]
      exact Equiv.piCongrLeft_sumInl (fun w : ↥(S ∪ T) ↦ Ω w.1) (Equiv.Set.union hST).symm y z
        ⟨v, hvS⟩
    · simp [show v ∉ S ∪ T from fun h ↦ h.elim hvS hvT, hvT, hvS]

section FiniteVertices
variable [Fintype V]

/-- Product reference measure $\prod_{v \in S} \mu_v$ on coordinate configurations `∀ v : S, Ω v.1`
over a vertex subset `S : Set V`. -/
noncomputable def sliceMeasure (M : DAGMarkovModel G Ω) (S : Set V) : Measure (∀ v : S, Ω v.1) :=
  @Measure.pi ↥S (fun v ↦ Ω v.1) (Fintype.ofFinite ↥S) _ (fun v ↦ M.μ v.1)

/-- `M.sliceMeasure S` is σ-finite for every `S : Set V`. -/
instance instSigmaFiniteSliceMeasure (M : DAGMarkovModel G Ω) (S : Set V) :
    SigmaFinite (M.sliceMeasure S) := by
  let _ : Fintype ↥S := Fintype.ofFinite ↥S
  have := fun v : S ↦ M.sigmaFinite v.1; unfold sliceMeasure; infer_instance

/-- Real-valued slice marginalization $\int_S g(x[y_S]) \, d\mu_S(y_S)$ of `g : (∀ v, Ω v) → ℝ`
over coordinates in `S : Set V`. -/
noncomputable def marginalize (M : DAGMarkovModel G Ω) (S : Set V) (g : (∀ v, Ω v) → ℝ)
    (x : ∀ v, Ω v) : ℝ :=
  ∫ y : (∀ v : S, Ω v.1), g (updateSlice S x y) ∂(M.sliceMeasure S)
lemma marginalize_def (M : DAGMarkovModel G Ω) (S : Set V) (g : (∀ v, Ω v) → ℝ) (x : ∀ v, Ω v) :
    M.marginalize S g x = ∫ y : (∀ v : S, Ω v.1), g (updateSlice S x y) ∂(M.sliceMeasure S) := rfl
@[simp] lemma marginalize_empty (M : DAGMarkovModel G Ω) (g : (∀ v, Ω v) → ℝ) (x : ∀ v, Ω v) :
    M.marginalize ∅ g x = g x := by
  let _ : Fintype ↥(∅ : Set V) := Fintype.ofFinite _
  rw [marginalize_def]; unfold sliceMeasure; simp [Measure.real, Measure.pi_empty_univ]

/-- `M.marginalize S g x` depends only on coordinates of `x` outside `S`. -/
theorem marginalize_congr_coord (M : DAGMarkovModel G Ω) {S : Set V} (g : (∀ v, Ω v) → ℝ)
    {x x' : ∀ v, Ω v} (h : ∀ v ∉ S, x v = x' v) : M.marginalize S g x = M.marginalize S g x' := by
  rw [marginalize_def, marginalize_def]; congr 1; ext y; congr 1; ext v
  by_cases hv : v ∈ S <;> simp [hv, h v]

/-- Pointwise congruence of `M.marginalize S` along slice updates. -/
theorem marginalize_congr_fun (M : DAGMarkovModel G Ω) {S : Set V} {f g : (∀ v, Ω v) → ℝ}
    {x : ∀ v, Ω v} (h : ∀ y : (∀ v : S, Ω v.1), f (updateSlice S x y) = g (updateSlice S x y)) :
    M.marginalize S f x = M.marginalize S g x := by
  rw [marginalize_def, marginalize_def]; exact integral_congr_ae (ae_of_all _ h)

/-- Factors invariant under coordinates in `S` pull outside `M.marginalize S`. -/
theorem marginalize_mul_left (M : DAGMarkovModel G Ω) {S : Set V} {f g : (∀ v, Ω v) → ℝ}
    (hf : ∀ {x x' : ∀ v, Ω v}, (∀ v ∉ S, x v = x' v) → f x = f x') (x : ∀ v, Ω v) :
    M.marginalize S (fun z ↦ f z * g z) x = f x * M.marginalize S g x := by
  have hconst : ∀ y : (∀ v : S, Ω v.1), f (updateSlice S x y) = f x := fun _ ↦
    hf fun _ hv ↦ updateSlice_of_notMem hv
  rw [marginalize_def, show (fun y : (∀ v : S, Ω v.1) ↦
      f (updateSlice S x y) * g (updateSlice S x y)) =
      fun y ↦ f x * g (updateSlice S x y) from funext fun y ↦ by rw [hconst y],
    integral_const_mul, ← marginalize_def]

/-- Right-factor pull-out for `M.marginalize S`. -/
theorem marginalize_mul_right (M : DAGMarkovModel G Ω) {S : Set V} {f g : (∀ v, Ω v) → ℝ}
    (hg : ∀ {x x' : ∀ v, Ω v}, (∀ v ∉ S, x v = x' v) → g x = g x') (x : ∀ v, Ω v) :
    M.marginalize S (fun z ↦ f z * g z) x = M.marginalize S f x * g x := by
  rw [M.marginalize_congr_fun (g := fun z ↦ g z * f z) fun _ ↦ mul_comm _ _,
    M.marginalize_mul_left hg, mul_comm]

/-- Nonnegativity preservation of `M.marginalize S`. -/
theorem marginalize_nonneg (M : DAGMarkovModel G Ω) (S : Set V) {g : (∀ v, Ω v) → ℝ}
    (hg : ∀ z, 0 ≤ g z) (x : ∀ v, Ω v) : 0 ≤ M.marginalize S g x :=
  integral_nonneg fun y ↦ hg (updateSlice S x y)

private lemma measurePreserving_sliceUnionMeasurableEquiv (M : DAGMarkovModel G Ω)
    {S T : Set V} (hST : Disjoint S T) :
    MeasurePreserving (sliceUnionMeasurableEquiv (Ω := Ω) hST)
      ((M.sliceMeasure S).prod (M.sliceMeasure T)) (M.sliceMeasure (S ∪ T)) := by
  have := fun v ↦ M.sigmaFinite v
  let _ : Fintype ↥S := Fintype.ofFinite ↥S; let _ : Fintype ↥T := Fintype.ofFinite ↥T
  let _ : Fintype ↥(S ∪ T) := Fintype.ofFinite ↥(S ∪ T)
  let e : S ⊕ T ≃ ↥(S ∪ T) := (@Equiv.Set.union V S T (Classical.decPred _) hST).symm
  unfold sliceUnionMeasurableEquiv sliceMeasure
  exact (measurePreserving_piCongrLeft (fun v : ↥(S ∪ T) ↦ M.μ v.1) e).comp
    (measurePreserving_sumPiEquivProdPi_symm (fun s : S ⊕ T ↦ M.μ (e s).1))

/-- **Fubini's theorem for disjoint vertex-slice marginalizations**: when `S` and `T` are disjoint
and `g` is slice-integrable on `S ∪ T`, `M.marginalize (S ∪ T) g x` equals the iterated marginal
`M.marginalize S (M.marginalize T g) x`. -/
theorem marginalize_union (M : DAGMarkovModel G Ω) {S T : Set V} (hST : Disjoint S T)
    {g : (∀ v, Ω v) → ℝ} {x : ∀ v, Ω v}
    (hg : Integrable (fun u : (∀ v : ↥(S ∪ T), Ω v.1) ↦ g (updateSlice (S ∪ T) x u))
      (M.sliceMeasure (S ∪ T))) :
    M.marginalize (S ∪ T) g x = M.marginalize S (M.marginalize T g) x := by
  have hmp := M.measurePreserving_sliceUnionMeasurableEquiv hST
  rw [marginalize_def, ← hmp.integral_comp' (g := fun u ↦ g (updateSlice (S ∪ T) x u))]
  have hint : Integrable (fun p : (∀ v : S, Ω v.1) × (∀ v : T, Ω v.1) ↦
      g (updateSlice (S ∪ T) x (sliceUnionMeasurableEquiv hST p)))
      ((M.sliceMeasure S).prod (M.sliceMeasure T)) :=
    (hmp.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).mpr hg
  rw [integral_prod _ hint]; simp_rw [updateSlice_sliceUnionMeasurableEquiv hST]; rfl

/-- Tonelli's theorem (`lintegral`) for disjoint vertex slices `S` and `T`. -/
theorem lintegral_updateSlice_union (M : DAGMarkovModel G Ω) {S T : Set V} (hST : Disjoint S T)
    {F : (∀ v, Ω v) → ℝ≥0∞} (hF : Measurable F) (x : ∀ v, Ω v) :
    (∫⁻ u : (∀ v : ↥(S ∪ T), Ω v.1), F (updateSlice (S ∪ T) x u) ∂(M.sliceMeasure (S ∪ T))) =
      ∫⁻ y : (∀ v : S, Ω v.1),
        (∫⁻ z : (∀ v : T, Ω v.1), F (updateSlice T (updateSlice S x y) z) ∂(M.sliceMeasure T))
        ∂(M.sliceMeasure S) := by
  have hmp := M.measurePreserving_sliceUnionMeasurableEquiv hST
  rw [← hmp.lintegral_comp_emb (MeasurableEquiv.measurableEmbedding _)
    (fun u ↦ F (updateSlice (S ∪ T) x u))]
  have hm : Measurable (fun p : (∀ v : S, Ω v.1) × (∀ v : T, Ω v.1) ↦
      F (updateSlice (S ∪ T) x (sliceUnionMeasurableEquiv hST p))) :=
    hF.comp ((measurable_updateSlice (S ∪ T) x).comp (sliceUnionMeasurableEquiv hST).measurable)
  rw [lintegral_prod _ hm.aemeasurable]; simp_rw [updateSlice_sliceUnionMeasurableEquiv hST]

/-- The product $\prod_{v \in S} p(x_v \mid x_{\mathrm{pa}(v)})$ of local conditional density
factors over a vertex subset `S : Set V`. -/
noncomputable def subFactorProd (M : DAGMarkovModel G Ω) (S : Set V) (x : ∀ v, Ω v) : ℝ := by
  classical exact ∏ v ∈ S.toFinset, M.factor v x
lemma subFactorProd_def (M : DAGMarkovModel G Ω) (S : Set V) [DecidablePred (· ∈ S)]
    (x : ∀ v, Ω v) : M.subFactorProd S x = ∏ v ∈ S.toFinset, M.factor v x := by
  unfold subFactorProd; congr 1; ext; simp

/-- The factorized joint density $p(\Psi) = \prod_{v \in \Psi} p(x_v \mid x_{\mathrm{pa}(v)})$
over all vertices. -/
noncomputable def jointDensity (M : DAGMarkovModel G Ω) (x : ∀ v, Ω v) : ℝ :=
  M.subFactorProd Set.univ x
lemma jointDensity_def (M : DAGMarkovModel G Ω) (x : ∀ v, Ω v) :
    M.jointDensity x = M.subFactorProd Set.univ x := rfl

/-- Measurability of `M.subFactorProd S`. -/
@[fun_prop] theorem subFactorProd_measurable (M : DAGMarkovModel G Ω) (S : Set V) :
    Measurable (M.subFactorProd S) := by
  classical
  rw [show M.subFactorProd S = fun x ↦ ∏ v ∈ S.toFinset, M.factor v x from
    funext (M.subFactorProd_def S)]
  exact Finset.measurable_prod _ fun v _ ↦ M.factor_measurable v

/-- Measurability of `M.jointDensity`. -/
@[fun_prop] theorem jointDensity_measurable (M : DAGMarkovModel G Ω) :
    Measurable M.jointDensity := M.subFactorProd_measurable Set.univ

/-- Every sub-collection factor product `M.subFactorProd S x` is nonnegative. -/
theorem subFactorProd_nonneg (M : DAGMarkovModel G Ω) (S : Set V) (x : ∀ v, Ω v) :
    0 ≤ M.subFactorProd S x := by
  classical rw [subFactorProd_def]; exact Finset.prod_nonneg fun v _ ↦ M.factor_nonneg v x

/-- `M.jointDensity x` is everywhere nonnegative. -/
theorem jointDensity_nonneg (M : DAGMarkovModel G Ω) (x : ∀ v, Ω v) : 0 ≤ M.jointDensity x :=
  M.subFactorProd_nonneg Set.univ x

@[simp] lemma subFactorProd_empty (M : DAGMarkovModel G Ω) (x : ∀ v, Ω v) :
    M.subFactorProd ∅ x = 1 := by classical simp [subFactorProd_def]
@[simp] lemma subFactorProd_singleton (M : DAGMarkovModel G Ω) (v : V) (x : ∀ w, Ω w) :
    M.subFactorProd {v} x = M.factor v x := by classical simp [subFactorProd_def]

/-- Multiplicativity of `subFactorProd` over disjoint set unions. -/
theorem subFactorProd_union_of_disjoint (M : DAGMarkovModel G Ω) {S T : Set V}
    (hST : Disjoint S T) (x : ∀ v, Ω v) :
    M.subFactorProd (S ∪ T) x = M.subFactorProd S x * M.subFactorProd T x := by
  classical
  rw [subFactorProd_def, subFactorProd_def, subFactorProd_def, Set.toFinset_union]
  exact Finset.prod_union (Set.disjoint_toFinset.mpr hST)

/-- `M.jointDensity x` factorizes into the product over `X` times the product over `Xᶜ`. -/
theorem jointDensity_eq_obs_mul_params (M : DAGMarkovModel G Ω) (X : Set V) (x : ∀ v, Ω v) :
    M.jointDensity x = M.subFactorProd X x * M.subFactorProd Xᶜ x := by
  rw [jointDensity_def, ← Set.union_compl_self X]
  exact M.subFactorProd_union_of_disjoint disjoint_compl_right x

/-- **Locality of `subFactorProd`**: `M.subFactorProd S x` depends only on coordinates in `S` and
`dagParents G S`. -/
theorem subFactorProd_congr (M : DAGMarkovModel G Ω) {S : Set V} {x y : ∀ v, Ω v}
    (hS : ∀ v ∈ S, x v = y v) (hpa : ∀ u ∈ dagParents G S, x u = y u) :
    M.subFactorProd S x = M.subFactorProd S y := by
  classical
  rw [subFactorProd_def, subFactorProd_def]
  refine Finset.prod_congr rfl fun v hv ↦ ?_
  have hvS : v ∈ S := Set.mem_toFinset.mp hv
  refine M.factor_congr v (hS v hvS) fun u hu ↦ ?_
  by_cases huS : u ∈ S
  · exact hS u huS
  · exact hpa u ⟨huS, v, hvS, Digraph.mem_inNeighborSet_iff.mp hu⟩

private lemma lintegral_singleton_factor_eq_one (M : DAGMarkovModel G Ω) (s : V) (x : ∀ v, Ω v) :
    (∫⁻ z : (∀ v : ({s} : Set V), Ω v.1),
      ENNReal.ofReal (M.factor s (updateSlice {s} x z)) ∂(M.sliceMeasure {s})) = 1 := by
  let _ : DecidableEq V := Classical.decEq V
  have := M.sigmaFinite s
  let α : Type _ := ({s} : Set V)
  let _ : Fintype α := Fintype.ofFinite α
  have hmp : MeasurePreserving ((MeasurableEquiv.piUnique fun j : α ↦ Ω j.1).symm)
      (M.μ (default : α).1) (M.sliceMeasure {s}) := by
    unfold sliceMeasure; exact (measurePreserving_piUnique (fun j : α ↦ M.μ j.1)).symm
  rw [← hmp.lintegral_comp_emb (MeasurableEquiv.measurableEmbedding _)
    (fun z : (∀ v : α, Ω v.1) ↦ ENNReal.ofReal (M.factor s (updateSlice {s} x z)))]
  have hupd : ∀ t : Ω (default : α).1,
      updateSlice {s} x ((MeasurableEquiv.piUnique fun j : α ↦ Ω j.1).symm t) =
        Function.update x (default : α).1 t := fun t ↦ by
    ext w; by_cases hw : w = (default : α).1
    · subst hw
      change updateSlice {w} x ((MeasurableEquiv.piUnique fun j : α ↦ Ω j.1).symm t)
          (default : α).1 = Function.update x (default : α).1 t (default : α).1
      rw [updateSlice_of_mem (default : α).2, Function.update_self]
      exact (MeasurableEquiv.piUnique fun j : α ↦ Ω j.1).apply_symm_apply t
    · rw [updateSlice_of_notMem fun h ↦ hw (Set.mem_singleton_iff.mp h |>.trans
          (Set.mem_singleton_iff.mp (default : α).2).symm), Function.update_of_ne hw]
  simp_rw [hupd]; exact M.factor_lintegral_eq_one (default : α).1 x

/-- **DAG sub-factor `lintegral` normalization**: in any finite acyclic digraph `G`, the
nonnegative factor product `M.subFactorProd S` integrates to `1` (`ℝ≥0∞`) over `M.sliceMeasure S`
for every vertex subset `S : Set V`. -/
theorem lintegral_subFactorProd_eq_one (M : DAGMarkovModel G Ω) (hG : G.IsAcyclic)
    (S : Set V) (x : ∀ v, Ω v) :
    (∫⁻ y : (∀ v : S, Ω v.1),
      ENNReal.ofReal (M.subFactorProd S (updateSlice S x y)) ∂(M.sliceMeasure S)) = 1 := by
  classical
  suffices ∀ n : ℕ, ∀ (T : Set V) [Fintype T], T.toFinset.card = n → ∀ (x₀ : ∀ v, Ω v),
      (∫⁻ y : (∀ v : T, Ω v.1),
        ENNReal.ofReal (M.subFactorProd T (updateSlice T x₀ y)) ∂(M.sliceMeasure T)) = 1 from
    this S.toFinset.card S rfl x
  intro n; induction n with
  | zero =>
    intro T _ hcard x₀
    have hempty := Finset.card_eq_zero.mp hcard
    have hT : T = ∅ := Set.ext fun v ↦
      ⟨fun hv ↦ Finset.notMem_empty v (hempty ▸ Set.mem_toFinset.mpr hv), False.elim⟩
    subst hT; let _ : Fintype ↥(∅ : Set V) := Fintype.ofFinite _
    unfold sliceMeasure; simp [Measure.pi_empty_univ]
  | succ k ih =>
    intro T _ hcard x₀
    have : Nonempty T :=
      (Set.toFinset_nonempty.mp (Finset.card_pos.mp (hcard ▸ Nat.succ_pos k))).to_subtype
    obtain ⟨⟨s, hsT⟩, hsink⟩ := (hG.induce T).exists_isSink
    set T' : Set V := T \ {s}
    have hdisj : Disjoint T' {s} := disjoint_sdiff_self_left
    have hTU : T' ∪ {s} = T := Set.sdiff_union_of_subset (Set.singleton_subset_iff.mpr hsT)
    have hcard' : T'.toFinset.card = k := by
      have hfin : T'.toFinset = T.toFinset.erase s := by ext v; simp [T', and_comm]
      rw [hfin, Finset.card_erase_of_mem (Set.mem_toFinset.mpr hsT), hcard, Nat.succ_sub_one]
    rw [← hTU, M.lintegral_updateSlice_union hdisj (M.subFactorProd_measurable _).ennreal_ofReal]
    have hsplit : ∀ (y : ∀ v : T', Ω v.1) (z : ∀ v : ({s} : Set V), Ω v.1),
        ENNReal.ofReal (M.subFactorProd (T' ∪ {s}) (updateSlice {s} (updateSlice T' x₀ y) z)) =
          ENNReal.ofReal (M.subFactorProd T' (updateSlice T' x₀ y)) *
            ENNReal.ofReal (M.factor s (updateSlice {s} (updateSlice T' x₀ y) z)) := fun y z ↦ by
      rw [M.subFactorProd_union_of_disjoint hdisj, M.subFactorProd_singleton,
        ENNReal.ofReal_mul (M.subFactorProd_nonneg _ _)]; congr 2
      refine M.subFactorProd_congr (fun v hv ↦ updateSlice_of_notMem hv.2) fun u hu ↦
        updateSlice_of_notMem fun hus ↦ ?_
      obtain ⟨_, v, hvT', hsv⟩ := mem_dagParents_iff.mp (hus ▸ hu)
      exact hsink.not_adj ⟨v, hvT'.1⟩ (Digraph.induce_adj.mpr hsv)
    simp_rw [hsplit]
    have hinner : ∀ y : (∀ v : T', Ω v.1),
        (∫⁻ z : (∀ v : ({s} : Set V), Ω v.1),
          ENNReal.ofReal (M.subFactorProd T' (updateSlice T' x₀ y)) *
            ENNReal.ofReal (M.factor s (updateSlice {s} (updateSlice T' x₀ y) z))
          ∂(M.sliceMeasure {s})) =
        ENNReal.ofReal (M.subFactorProd T' (updateSlice T' x₀ y)) := fun y ↦ by
      have hm : Measurable (fun z : (∀ v : ({s} : Set V), Ω v.1) ↦
          ENNReal.ofReal (M.factor s (updateSlice {s} (updateSlice T' x₀ y) z))) :=
        ((M.factor_measurable s).comp (measurable_updateSlice {s} _)).ennreal_ofReal
      rw [lintegral_const_mul _ hm, M.lintegral_singleton_factor_eq_one s _, mul_one]
    simp_rw [hinner]; exact ih T' hcard' x₀

/-- **Integrability of `subFactorProd`** over `M.sliceMeasure S` in any finite acyclic `G`. -/
theorem integrable_subFactorProd (M : DAGMarkovModel G Ω) (hG : G.IsAcyclic) (S : Set V)
    (x : ∀ v, Ω v) : Integrable (fun y : (∀ v : S, Ω v.1) ↦ M.subFactorProd S (updateSlice S x y))
      (M.sliceMeasure S) := by
  refine ⟨((M.subFactorProd_measurable S).comp
    (measurable_updateSlice S x)).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun y ↦ M.subFactorProd_nonneg S _),
    M.lintegral_subFactorProd_eq_one hG S x]; exact ENNReal.one_lt_top

/-- **Bochner normalization of `subFactorProd`**: `M.marginalize S (M.subFactorProd S) x = 1`. -/
theorem marginalize_subFactorProd_eq_one (M : DAGMarkovModel G Ω) (hG : G.IsAcyclic)
    (S : Set V) (x : ∀ v, Ω v) : M.marginalize S (M.subFactorProd S) x = 1 := by
  rw [marginalize_def, integral_eq_lintegral_of_nonneg_ae
    (ae_of_all _ fun y ↦ M.subFactorProd_nonneg S _)
    ((M.subFactorProd_measurable S).comp (measurable_updateSlice S x)).aestronglyMeasurable,
    M.lintegral_subFactorProd_eq_one hG S x, ENNReal.toReal_one]

/-- **Normalization of the joint density**: `M.jointDensity` integrates to `1` over `Set.univ`. -/
theorem marginalize_jointDensity_univ_eq_one (M : DAGMarkovModel G Ω) (hG : G.IsAcyclic)
    (x : ∀ v, Ω v) : M.marginalize Set.univ M.jointDensity x = 1 :=
  M.marginalize_subFactorProd_eq_one hG Set.univ x

/-- Marginal density $p(W)(x) = \int_{W^\mathsf{c}} p(\Psi) \, d\Psi_{W^\mathsf{c}}$ of `W`. -/
noncomputable def marginalDensity (M : DAGMarkovModel G Ω) (W : Set V) (x : ∀ v, Ω v) : ℝ :=
  M.marginalize Wᶜ M.jointDensity x
lemma marginalDensity_def (M : DAGMarkovModel G Ω) (W : Set V) (x : ∀ v, Ω v) :
    M.marginalDensity W x = M.marginalize Wᶜ M.jointDensity x := rfl
@[simp] lemma marginalDensity_univ (M : DAGMarkovModel G Ω) (x : ∀ v, Ω v) :
    M.marginalDensity Set.univ x = M.jointDensity x := by simp [marginalDensity_def]

/-- `M.marginalDensity W x` depends only on coordinates in `W`. -/
theorem marginalDensity_congr (M : DAGMarkovModel G Ω) {W : Set V} {x y : ∀ v, Ω v}
    (h : ∀ v ∈ W, x v = y v) : M.marginalDensity W x = M.marginalDensity W y :=
  M.marginalize_congr_coord M.jointDensity fun v hv ↦ h v (not_not.mp hv)

private lemma lintegral_jointDensity_compl_of_isAncestralSet (M : DAGMarkovModel G Ω)
    (hG : G.IsAcyclic) {W : Set V} (hW : G.IsAncestralSet W) (x : ∀ v, Ω v) :
    (∫⁻ y : (∀ v : ↥Wᶜ, Ω v.1),
      ENNReal.ofReal (M.jointDensity (updateSlice Wᶜ x y)) ∂(M.sliceMeasure Wᶜ)) =
      ENNReal.ofReal (M.subFactorProd W x) := by
  have hsplit : ∀ y : (∀ v : ↥Wᶜ, Ω v.1),
      ENNReal.ofReal (M.jointDensity (updateSlice Wᶜ x y)) =
        ENNReal.ofReal (M.subFactorProd W x) *
          ENNReal.ofReal (M.subFactorProd Wᶜ (updateSlice Wᶜ x y)) := fun y ↦ by
    rw [M.jointDensity_eq_obs_mul_params W, M.subFactorProd_congr
      (fun v hv ↦ updateSlice_of_notMem (not_not.mpr hv))
      (fun u hu ↦ by obtain ⟨huW, v, hvW, huv⟩ := mem_dagParents_iff.mp hu
                     exact (huW (hW huv hvW)).elim),
      ENNReal.ofReal_mul (M.subFactorProd_nonneg W x)]
  have hm : Measurable (fun y : (∀ v : ↥Wᶜ, Ω v.1) ↦
      ENNReal.ofReal (M.subFactorProd Wᶜ (updateSlice Wᶜ x y))) :=
    ((M.subFactorProd_measurable Wᶜ).comp (measurable_updateSlice Wᶜ x)).ennreal_ofReal
  simp_rw [hsplit]; rw [lintegral_const_mul _ hm, M.lintegral_subFactorProd_eq_one hG Wᶜ x, mul_one]

/-- **Ancestral-set marginalization identity**: for any `G`-ancestral set `W` in a finite DAG `G`,
marginalizing out `Wᶜ` from `M.jointDensity` yields `M.subFactorProd W x` identically. -/
theorem marginalDensity_of_isAncestralSet (M : DAGMarkovModel G Ω) (hG : G.IsAcyclic)
    {W : Set V} (hW : G.IsAncestralSet W) (x : ∀ v, Ω v) :
    M.marginalDensity W x = M.subFactorProd W x := by
  rw [marginalDensity_def, marginalize_def, integral_eq_lintegral_of_nonneg_ae
    (ae_of_all _ fun _ ↦ M.jointDensity_nonneg _)
    (M.jointDensity_measurable.comp (measurable_updateSlice Wᶜ x)).aestronglyMeasurable,
    M.lintegral_jointDensity_compl_of_isAncestralSet hG hW x,
    ENNReal.toReal_ofReal (M.subFactorProd_nonneg W x)]

/-- Bayesian conditional density $p(U \mid C)(x) = p(U \cup C)(x) / p(C)(x)$. -/
noncomputable def condDensity (M : DAGMarkovModel G Ω) (U C : Set V) (x : ∀ v, Ω v) : ℝ :=
  M.marginalDensity (U ∪ C) x / M.marginalDensity C x
lemma condDensity_def (M : DAGMarkovModel G Ω) (U C : Set V) (x : ∀ v, Ω v) :
    M.condDensity U C x = M.marginalDensity (U ∪ C) x / M.marginalDensity C x := rfl

/-- Full-model posterior density $p(\Theta \mid X) = p(X, \Theta) / p(X)$. -/
theorem condDensity_compl_self (M : DAGMarkovModel G Ω) (X : Set V) (x : ∀ v, Ω v) :
    M.condDensity Xᶜ X x = M.jointDensity x / M.marginalDensity X x := by
  rw [condDensity_def, Set.compl_union_self, marginalDensity_univ]

-- Section 2.3.4 and Section 2.2: module posterior densities
/-- Normalizing integral $Z_A(X_A)$ for `ruleOneModule G X X_star`. -/
noncomputable def moduleNorm (M : DAGMarkovModel G Ω) (X X_star : Set V) (x : ∀ v, Ω v) : ℝ :=
  M.marginalize (ruleOneParams G X X_star) (M.subFactorProd (ruleOneCore G X X_star)) x
lemma moduleNorm_def (M : DAGMarkovModel G Ω) (X X_star : Set V) (x : ∀ v, Ω v) :
    M.moduleNorm X X_star x =
      M.marginalize (ruleOneParams G X X_star) (M.subFactorProd (ruleOneCore G X X_star)) x := rfl

/-- Normalized module posterior density $p_A(\Theta_A \mid X_A)$ on `ruleOneModule G X X_star`. -/
noncomputable def modulePosterior (M : DAGMarkovModel G Ω) (X X_star : Set V) (x : ∀ v, Ω v) : ℝ :=
  M.subFactorProd (ruleOneCore G X X_star) x / M.moduleNorm X X_star x
lemma modulePosterior_def (M : DAGMarkovModel G Ω) (X X_star : Set V) (x : ∀ v, Ω v) :
    M.modulePosterior X X_star x =
      M.subFactorProd (ruleOneCore G X X_star) x / M.moduleNorm X X_star x := rfl

/-- Normalizing integral $Z_{\mathrm{unfix}}(\Theta_{\mathrm{fix}}, X_B)$ for conditional module
inference on `ruleOneModule G X X_star` with fixed parameter subset `Θ_fix`. -/
noncomputable def moduleCondNorm (M : DAGMarkovModel G Ω) (X X_star Θ_fix : Set V)
    (x : ∀ v, Ω v) : ℝ :=
  M.marginalize (ruleOneParams G X X_star \ Θ_fix)
    (M.subFactorProd (ruleOneCore G X X_star \ Θ_fix)) x
lemma moduleCondNorm_def (M : DAGMarkovModel G Ω) (X X_star Θ_fix : Set V) (x : ∀ v, Ω v) :
    M.moduleCondNorm X X_star Θ_fix x = M.marginalize (ruleOneParams G X X_star \ Θ_fix)
      (M.subFactorProd (ruleOneCore G X X_star \ Θ_fix)) x := rfl

/-- Normalized conditional module posterior density
$p(\Theta_B \setminus \Theta_{\mathrm{fix}} \mid \Theta_{\mathrm{fix}}, X_B)$ on
`ruleOneModule G X X_star` with fixed parameter subset `Θ_fix`. -/
noncomputable def moduleCondPosterior (M : DAGMarkovModel G Ω) (X X_star Θ_fix : Set V)
    (x : ∀ v, Ω v) : ℝ :=
  M.subFactorProd (ruleOneCore G X X_star \ Θ_fix) x / M.moduleCondNorm X X_star Θ_fix x
lemma moduleCondPosterior_def (M : DAGMarkovModel G Ω) (X X_star Θ_fix : Set V) (x : ∀ v, Ω v) :
    M.moduleCondPosterior X X_star Θ_fix x =
      M.subFactorProd (ruleOneCore G X X_star \ Θ_fix) x / M.moduleCondNorm X X_star Θ_fix x := rfl
@[simp] lemma moduleCondPosterior_empty (M : DAGMarkovModel G Ω) (X X_star : Set V)
    (x : ∀ v, Ω v) : M.moduleCondPosterior X X_star ∅ x = M.modulePosterior X X_star x := by
  simp [moduleCondPosterior_def, moduleCondNorm_def, modulePosterior_def, moduleNorm_def]

/-- `M.moduleCondNorm X X_star Θ_fix` is invariant under `ruleOneParams G X X_star \ Θ_fix`. -/
theorem moduleCondNorm_congr_unfix (M : DAGMarkovModel G Ω) {X X_star Θ_fix : Set V}
    {x y : ∀ v, Ω v} (h : ∀ v ∉ ruleOneParams G X X_star \ Θ_fix, x v = y v) :
    M.moduleCondNorm X X_star Θ_fix x = M.moduleCondNorm X X_star Θ_fix y :=
  M.marginalize_congr_coord _ h

/-- `M.moduleCondPosterior X X_star Θ_fix` integrates to `1` when its normalizer is nonzero. -/
theorem marginalize_moduleCondPosterior_eq_one (M : DAGMarkovModel G Ω)
    {X X_star Θ_fix : Set V} {x : ∀ v, Ω v} (hZ : M.moduleCondNorm X X_star Θ_fix x ≠ 0) :
    M.marginalize (ruleOneParams G X X_star \ Θ_fix)
      (M.moduleCondPosterior X X_star Θ_fix) x = 1 := by
  rw [M.marginalize_congr_fun (g := fun z ↦ M.subFactorProd (ruleOneCore G X X_star \ Θ_fix) z *
      (M.moduleCondNorm X X_star Θ_fix z)⁻¹) (fun _ ↦ div_eq_mul_inv _ _),
    M.marginalize_mul_right (fun h ↦ congrArg Inv.inv (M.moduleCondNorm_congr_unfix h)),
    ← moduleCondNorm_def, mul_inv_cancel₀ hZ]

/-- `M.modulePosterior X X_star` integrates to `1` when `M.moduleNorm X X_star x ≠ 0`. -/
theorem marginalize_modulePosterior_eq_one (M : DAGMarkovModel G Ω)
    {X X_star : Set V} {x : ∀ v, Ω v} (hZ : M.moduleNorm X X_star x ≠ 0) :
    M.marginalize (ruleOneParams G X X_star) (M.modulePosterior X X_star) x = 1 := by
  have h := M.marginalize_moduleCondPosterior_eq_one (X := X) (X_star := X_star) (Θ_fix := ∅)
    (x := x) (by simpa [moduleCondNorm_def, moduleNorm_def] using hZ)
  rwa [Set.sdiff_empty, show M.moduleCondPosterior X X_star ∅ = M.modulePosterior X X_star from
    funext (M.moduleCondPosterior_empty X X_star)] at h

/-- `M.moduleNorm X X_star x` depends only on the module observables `ruleOneObs G X X_star`. -/
theorem moduleNorm_congr_obs (M : DAGMarkovModel G Ω) {X X_star : Set V} (hX : X_star ⊆ X)
    {x y : ∀ v, Ω v} (h : ∀ v ∈ ruleOneObs G X X_star, x v = y v) :
    M.moduleNorm X X_star x = M.moduleNorm X X_star y := by
  rw [moduleNorm_def, moduleNorm_def, marginalize_def, marginalize_def]
  refine integral_congr_ae (ae_of_all _ fun u ↦ M.subFactorProd_congr (fun v hv ↦ ?_) fun w hw ↦ ?_)
  · rcases (ruleOneCore_eq_params_union hX ▸ hv : v ∈ ruleOneParams G X X_star ∪ X_star) with
      hvP | hvS
    · simp [hvP]
    · have hvNotP : v ∉ ruleOneParams G X X_star := fun hp ↦ hp.2 (hX hvS)
      rw [updateSlice_of_notMem hvNotP, updateSlice_of_notMem hvNotP]
      exact h v (subset_ruleOneObs hX hvS)
  · have hw_obs : w ∈ ruleOneObs G X X_star \ X_star := by rwa [← dagParents_ruleOneCore_eq hX]
    have hwNotP : w ∉ ruleOneParams G X X_star := fun hp ↦ hp.2 hw_obs.1.2
    rw [updateSlice_of_notMem hwNotP, updateSlice_of_notMem hwNotP]; exact h w hw_obs.1

/-- `M.modulePosterior X X_star x` depends only on coordinates in `ruleOneModule G X X_star`. -/
theorem modulePosterior_congr (M : DAGMarkovModel G Ω) {X X_star : Set V} (hX : X_star ⊆ X)
    {x y : ∀ v, Ω v} (h : ∀ v ∈ ruleOneModule G X X_star, x v = y v) :
    M.modulePosterior X X_star x = M.modulePosterior X X_star y := by
  rw [modulePosterior_def, modulePosterior_def]; refine congrArg₂ (· / ·) ?_
    (M.moduleNorm_congr_obs hX fun v hv ↦ h v hv.1)
  refine M.subFactorProd_congr (fun v hv ↦ h v (ruleOneCore_subset_ruleOneModule hX hv))
    fun w hw ↦ h w ((ruleOneModule_eq_core_union_parents hX).symm ▸ Or.inr hw)

/-- `M.moduleCondPosterior X X_star Θ_fix x` depends only on `ruleOneModule G X X_star`. -/
theorem moduleCondPosterior_congr (M : DAGMarkovModel G Ω) {X X_star Θ_fix : Set V}
    (hX : X_star ⊆ X) {x y : ∀ v, Ω v} (h : ∀ v ∈ ruleOneModule G X X_star, x v = y v) :
    M.moduleCondPosterior X X_star Θ_fix x = M.moduleCondPosterior X X_star Θ_fix y := by
  have hcore : ∀ {a b : ∀ v, Ω v}, (∀ v ∈ ruleOneModule G X X_star, a v = b v) →
      M.subFactorProd (ruleOneCore G X X_star \ Θ_fix) a =
        M.subFactorProd (ruleOneCore G X X_star \ Θ_fix) b := fun hab ↦
    M.subFactorProd_congr (fun v hv ↦ hab v (ruleOneCore_subset_ruleOneModule hX hv.1)) fun w hw ↦
      by obtain ⟨_, v, hv, hwv⟩ := mem_dagParents_iff.mp hw
         exact hab w (mem_ruleOneModule_of_adj_mem_ruleOneCore hX hwv hv.1)
  rw [moduleCondPosterior_def, moduleCondPosterior_def, hcore h, moduleCondNorm_def,
    moduleCondNorm_def, marginalize_def, marginalize_def]
  refine congrArg _ (integral_congr_ae (ae_of_all _ fun u ↦ hcore fun v hv ↦ ?_))
  by_cases hvU : v ∈ ruleOneParams G X X_star \ Θ_fix <;> simp [hvU, h v hv]

/-- Full module posterior density $p(\Theta_{\mathrm{mod}} \mid X_{\mathrm{mod}})$ for a
self-contained module `Ψ_mod` with generative observable subset `X_gen ⊆ Ψ_mod ∩ X`. -/
noncomputable def selfContainedFullPosterior (M : DAGMarkovModel G Ω) (X X_gen Ψ_mod : Set V)
    (x : ∀ v, Ω v) : ℝ :=
  M.subFactorProd ((Ψ_mod ∩ Xᶜ) ∪ X_gen) x /
    M.marginalize (Ψ_mod ∩ Xᶜ) (M.subFactorProd ((Ψ_mod ∩ Xᶜ) ∪ X_gen)) x

/-- Marginal self-contained module posterior density obtained by integrating out support parameters
`Θ_supp ⊆ Ψ_mod ∩ Xᶜ` from `M.selfContainedFullPosterior X X_gen Ψ_mod`. -/
noncomputable def selfContainedSupportPosterior (M : DAGMarkovModel G Ω)
    (X X_gen Ψ_mod Θ_supp : Set V) (x : ∀ v, Ω v) : ℝ :=
  M.marginalize Θ_supp (M.selfContainedFullPosterior X X_gen Ψ_mod) x

/-- **Module locality of `selfContainedSupportPosterior`**: whenever `X_gen ⊆ Ψ_mod ∩ X` and all
external parents of `(Ψ_mod ∩ Xᶜ) ∪ X_gen` lie in `Ψ_mod ∩ X`, `M.selfContainedSupportPosterior`
depends solely on coordinates in `Ψ_mod \ Θ_supp`. -/
theorem selfContainedSupportPosterior_congr (M : DAGMarkovModel G Ω)
    {X X_gen Ψ_mod Θ_supp : Set V} (hgen : X_gen ⊆ Ψ_mod ∩ X)
    (hpa : dagParents G ((Ψ_mod ∩ Xᶜ) ∪ X_gen) ⊆ Ψ_mod ∩ X)
    {x y : ∀ v, Ω v} (h : ∀ v ∈ Ψ_mod \ Θ_supp, x v = y v) :
    M.selfContainedSupportPosterior X X_gen Ψ_mod Θ_supp x =
      M.selfContainedSupportPosterior X X_gen Ψ_mod Θ_supp y := by
  have hnum : ∀ {a b : ∀ v, Ω v}, (∀ v ∈ Ψ_mod, a v = b v) →
      M.subFactorProd ((Ψ_mod ∩ Xᶜ) ∪ X_gen) a =
        M.subFactorProd ((Ψ_mod ∩ Xᶜ) ∪ X_gen) b := fun hab ↦
    M.subFactorProd_congr (fun v hv ↦ hv.elim (fun hP ↦ hab v hP.1) fun hG ↦ hab v (hgen hG).1)
      (fun u hu ↦ hab u (hpa hu).1)
  unfold selfContainedSupportPosterior selfContainedFullPosterior
  rw [marginalize_def, marginalize_def]; refine integral_congr_ae (ae_of_all _ fun s ↦ ?_)
  have hmod : ∀ v ∈ Ψ_mod, updateSlice Θ_supp x s v = updateSlice Θ_supp y s v := fun v hv ↦ by
    by_cases hvS : v ∈ Θ_supp <;> simp [hvS, h v, hv]
  refine congrArg₂ (· / ·) (hnum hmod) ?_; rw [marginalize_def, marginalize_def]
  refine integral_congr_ae (ae_of_all _ fun p ↦ hnum fun v hv ↦ ?_)
  by_cases hvP : v ∈ Ψ_mod ∩ Xᶜ <;> simp [hvP, hmod v hv]

@[simp] lemma selfContainedSupportPosterior_empty (M : DAGMarkovModel G Ω)
    (X X_gen Ψ_mod : Set V) (x : ∀ v, Ω v) :
    M.selfContainedSupportPosterior X X_gen Ψ_mod ∅ x =
      M.selfContainedFullPosterior X X_gen Ψ_mod x := M.marginalize_empty _ x
private lemma selfContainedSupportPosterior_eq_div (M : DAGMarkovModel G Ω)
    {X X_gen Ψ_mod Θ_supp : Set V} (hsupp : Θ_supp ⊆ Ψ_mod ∩ Xᶜ) (x : ∀ v, Ω v) :
    M.selfContainedSupportPosterior X X_gen Ψ_mod Θ_supp x =
      M.marginalize Θ_supp (M.subFactorProd ((Ψ_mod ∩ Xᶜ) ∪ X_gen)) x /
        M.marginalize (Ψ_mod ∩ Xᶜ) (M.subFactorProd ((Ψ_mod ∩ Xᶜ) ∪ X_gen)) x := by
  unfold selfContainedSupportPosterior selfContainedFullPosterior
  rw [M.marginalize_congr_fun (g := fun z ↦ M.subFactorProd ((Ψ_mod ∩ Xᶜ) ∪ X_gen) z /
    M.marginalize (Ψ_mod ∩ Xᶜ) (M.subFactorProd ((Ψ_mod ∩ Xᶜ) ∪ X_gen)) x) fun _ ↦ congrArg _
    (M.marginalize_congr_coord _ fun _ hv ↦ updateSlice_of_notMem fun h ↦ hv (hsupp h)),
    marginalize_def, integral_div, ← marginalize_def]

/-- Integrating `selfContainedSupportPosterior` over the remaining focus parameters
`(Ψ_mod ∩ Xᶜ) \ Θ_supp` yields `1` whenever the module normalizing integral is nonzero. -/
theorem marginalize_selfContainedSupportPosterior_eq (M : DAGMarkovModel G Ω)
    {X X_gen Ψ_mod Θ_supp : Set V} (hsupp : Θ_supp ⊆ Ψ_mod ∩ Xᶜ) {x : ∀ v, Ω v}
    (hZ : M.marginalize (Ψ_mod ∩ Xᶜ) (M.subFactorProd ((Ψ_mod ∩ Xᶜ) ∪ X_gen)) x ≠ 0) :
    M.marginalize ((Ψ_mod ∩ Xᶜ) \ Θ_supp)
      (M.selfContainedSupportPosterior X X_gen Ψ_mod Θ_supp) x = 1 := by
  have hunion : ((Ψ_mod ∩ Xᶜ) \ Θ_supp) ∪ Θ_supp = Ψ_mod ∩ Xᶜ := Set.sdiff_union_of_subset hsupp
  have hF : Integrable (fun u : (∀ v : ↥(Ψ_mod ∩ Xᶜ), Ω v.1) ↦
      M.subFactorProd ((Ψ_mod ∩ Xᶜ) ∪ X_gen) (updateSlice (Ψ_mod ∩ Xᶜ) x u))
      (M.sliceMeasure (Ψ_mod ∩ Xᶜ)) := by_contra fun h ↦ hZ (integral_undef h)
  rw [M.marginalize_congr_fun (g := fun z ↦
      M.marginalize Θ_supp (M.subFactorProd ((Ψ_mod ∩ Xᶜ) ∪ X_gen)) z /
        M.marginalize (Ψ_mod ∩ Xᶜ) (M.subFactorProd ((Ψ_mod ∩ Xᶜ) ∪ X_gen)) x) fun _ ↦ by
      rw [M.selfContainedSupportPosterior_eq_div hsupp]
      exact congrArg _ (M.marginalize_congr_coord _ fun _ hv ↦
        updateSlice_of_notMem fun h ↦ hv h.1),
    marginalize_def, integral_div, ← marginalize_def,
    ← M.marginalize_union disjoint_sdiff_self_left (hunion.symm ▸ hF), hunion, div_self hZ]

private noncomputable def covariateLintegral (M : DAGMarkovModel G Ω) (X X_gen Ψ_mod : Set V)
    (x : ∀ v, Ω v) : ℝ≥0∞ :=
  let R := (Ψ_mod ∩ X) \ X_gen; let A := G.ancestorSet R
  ∫⁻ y : (∀ v : ↥(A \ R), Ω v.1),
    ENNReal.ofReal (M.subFactorProd A (updateSlice (A \ R) x y)) ∂(M.sliceMeasure (A \ R))

private lemma marginalDensity_sdiff_eq_mul_covariate (M : DAGMarkovModel G Ω) (hG : G.IsAcyclic)
    {X X_gen Ψ_mod S : Set V} (hgen : X_gen ⊆ Ψ_mod ∩ X)
    (hpa : dagParents G ((Ψ_mod ∩ Xᶜ) ∪ X_gen) ⊆ (Ψ_mod ∩ X) \ X_gen)
    (hdisj : Disjoint ((Ψ_mod ∩ Xᶜ) ∪ X_gen) (G.ancestorSet ((Ψ_mod ∩ X) \ X_gen)))
    (hS : S ⊆ Ψ_mod ∩ Xᶜ) (x : ∀ v, Ω v) :
    M.marginalDensity (Ψ_mod \ S) x =
      M.marginalize S (M.subFactorProd ((Ψ_mod ∩ Xᶜ) ∪ X_gen)) x *
        (M.covariateLintegral X X_gen Ψ_mod x).toReal := by
  classical
  set C := (Ψ_mod ∩ Xᶜ) ∪ X_gen; set R := (Ψ_mod ∩ X) \ X_gen; set A := G.ancestorSet R
  have hΨ : C ∪ R = Ψ_mod := Set.ext fun v ↦ by
    have hvG : v ∈ X_gen → v ∈ Ψ_mod ∩ X := fun hv ↦ hgen hv
    simp only [C, R, Set.mem_union, Set.mem_sdiff, Set.mem_inter_iff, Set.mem_compl_iff] at hvG ⊢
    tauto
  have hancA : G.IsAncestralSet A := G.isAncestralSet_ancestorSet R
  have hancCA : G.IsAncestralSet (C ∪ A) := fun u v huv hv ↦ hv.elim
    (fun hvC ↦ if huC : u ∈ C then .inl huC
      else .inr (G.subset_ancestorSet R (hpa ⟨huC, v, hvC, huv⟩)))
    (fun hvA ↦ .inr (hancA huv hvA))
  have hdisjΨ : Disjoint (A \ R) (C ∪ A)ᶜ := Set.disjoint_left.mpr fun _ hAR hCA ↦ hCA (.inr hAR.1)
  have hcomplΨ : (A \ R) ∪ (C ∪ A)ᶜ = Ψ_modᶜ := Set.ext fun v ↦ by
    rw [← hΨ]
    have hRA : v ∈ R → v ∈ A := fun hv ↦ G.subset_ancestorSet R hv
    have hCA : v ∈ C → v ∉ A := fun hv ↦ Set.disjoint_left.mp hdisj hv
    simp only [Set.mem_union, Set.mem_sdiff, Set.mem_compl_iff]; tauto
  have hmod : ∀ z : (∀ v, Ω v),
      (∫⁻ w : (∀ v : ↥Ψ_modᶜ, Ω v.1),
        ENNReal.ofReal (M.jointDensity (updateSlice Ψ_modᶜ z w)) ∂(M.sliceMeasure Ψ_modᶜ)) =
      ENNReal.ofReal (M.subFactorProd C z) * M.covariateLintegral X X_gen Ψ_mod z := fun z ↦ by
    rw [← hcomplΨ, M.lintegral_updateSlice_union hdisjΨ M.jointDensity_measurable.ennreal_ofReal z]
    have hin : ∀ y : (∀ v : ↥(A \ R), Ω v.1),
        (∫⁻ w : (∀ v : ↥(C ∪ A)ᶜ, Ω v.1),
          ENNReal.ofReal (M.jointDensity (updateSlice (C ∪ A)ᶜ (updateSlice (A \ R) z y) w))
          ∂(M.sliceMeasure (C ∪ A)ᶜ)) =
        ENNReal.ofReal (M.subFactorProd C z) *
          ENNReal.ofReal (M.subFactorProd A (updateSlice (A \ R) z y)) := fun y ↦ by
      rw [M.lintegral_jointDensity_compl_of_isAncestralSet hG hancCA,
        M.subFactorProd_union_of_disjoint hdisj, ENNReal.ofReal_mul (M.subFactorProd_nonneg C _)]
      refine congrArg (· * _) (congrArg ENNReal.ofReal (M.subFactorProd_congr
        (fun v hv ↦ updateSlice_of_notMem fun h ↦ Set.disjoint_left.mp hdisj hv h.1)
        (fun u hu ↦ updateSlice_of_notMem fun h ↦ h.2 (hpa hu))))
    simp_rw [hin]; exact lintegral_const_mul _
      (((M.subFactorProd_measurable A).comp (measurable_updateSlice (A \ R) z)).ennreal_ofReal)
  have hcov : ∀ p : (∀ v : S, Ω v.1),
      M.covariateLintegral X X_gen Ψ_mod (updateSlice S x p) =
        M.covariateLintegral X X_gen Ψ_mod x := fun p ↦ by
    unfold covariateLintegral; dsimp only
    refine lintegral_congr fun y ↦ congrArg ENNReal.ofReal (M.subFactorProd_congr (fun v hvA ↦ ?_)
      fun u hu ↦ by obtain ⟨huA, v, hvA, huv⟩ := mem_dagParents_iff.mp hu
                    exact (huA (hancA huv hvA)).elim)
    by_cases hvAR : v ∈ A \ R
    · rw [updateSlice_of_mem hvAR, updateSlice_of_mem hvAR]
    · rw [updateSlice_of_notMem hvAR, updateSlice_of_notMem hvAR]
      exact updateSlice_of_notMem fun hvS ↦ Set.disjoint_left.mp hdisj (.inl (hS hvS)) hvA
  have hS_sub : S ⊆ Ψ_mod := hS.trans Set.inter_subset_left
  have hdisjS : Disjoint S Ψ_modᶜ := Disjoint.mono_left hS_sub disjoint_compl_right
  have hcomplS : S ∪ Ψ_modᶜ = (Ψ_mod \ S)ᶜ := Set.ext fun v ↦ by
    have := @hS_sub v; simp only [Set.mem_union, Set.mem_compl_iff, Set.mem_sdiff]; tauto
  have hmC : Measurable (fun y : (∀ v : S, Ω v.1) ↦
      ENNReal.ofReal (M.subFactorProd C (updateSlice S x y))) :=
    ((M.subFactorProd_measurable C).comp (measurable_updateSlice S x)).ennreal_ofReal
  rw [marginalDensity_def, marginalize_def, integral_eq_lintegral_of_nonneg_ae
    (ae_of_all _ fun _ ↦ M.jointDensity_nonneg _)
    (M.jointDensity_measurable.comp (measurable_updateSlice _ x)).aestronglyMeasurable,
    ← hcomplS, M.lintegral_updateSlice_union hdisjS M.jointDensity_measurable.ennreal_ofReal x]
  simp_rw [hmod, hcov]
  rw [lintegral_mul_const _ hmC, ENNReal.toReal_mul, ← integral_eq_lintegral_of_nonneg_ae
    (ae_of_all _ fun _ ↦ M.subFactorProd_nonneg C _)
    ((M.subFactorProd_measurable C).comp (measurable_updateSlice S x)).aestronglyMeasurable,
    ← marginalize_def]

/-- **Conditional-density bridge for `selfContainedSupportPosterior`**: in a finite acyclic digraph
`G`, if `X_gen ⊆ Ψ_mod ∩ X`, `dagParents G ((Ψ_mod ∩ Xᶜ) ∪ X_gen) ⊆ (Ψ_mod ∩ X) \ X_gen`,
`(Ψ_mod ∩ Xᶜ) ∪ X_gen` has no directed paths into `(Ψ_mod ∩ X) \ X_gen`,
`Θ_supp ⊆ Ψ_mod ∩ Xᶜ`, and `M.marginalDensity (Ψ_mod ∩ X) x ≠ 0`, then
`M.condDensity ((Ψ_mod ∩ Xᶜ) \ Θ_supp) (Ψ_mod ∩ X) x` equals
`M.selfContainedSupportPosterior X X_gen Ψ_mod Θ_supp x`. -/
theorem condDensity_eq_selfContainedSupportPosterior (M : DAGMarkovModel G Ω)
    (hG : G.IsAcyclic) {X X_gen Ψ_mod Θ_supp : Set V} (hgen : X_gen ⊆ Ψ_mod ∩ X)
    (hpa : dagParents G ((Ψ_mod ∩ Xᶜ) ∪ X_gen) ⊆ (Ψ_mod ∩ X) \ X_gen)
    (hdisj : Disjoint ((Ψ_mod ∩ Xᶜ) ∪ X_gen) (G.ancestorSet ((Ψ_mod ∩ X) \ X_gen)))
    (hsupp : Θ_supp ⊆ Ψ_mod ∩ Xᶜ)
    {x : ∀ v, Ω v} (hden : M.marginalDensity (Ψ_mod ∩ X) x ≠ 0) :
    M.condDensity ((Ψ_mod ∩ Xᶜ) \ Θ_supp) (Ψ_mod ∩ X) x =
      M.selfContainedSupportPosterior X X_gen Ψ_mod Θ_supp x := by
  have hobs : Ψ_mod \ (Ψ_mod ∩ Xᶜ) = Ψ_mod ∩ X := by ext v; simp
  have hden_eq : M.marginalDensity (Ψ_mod ∩ X) x =
      M.marginalize (Ψ_mod ∩ Xᶜ) (M.subFactorProd ((Ψ_mod ∩ Xᶜ) ∪ X_gen)) x *
        (M.covariateLintegral X X_gen Ψ_mod x).toReal :=
    hobs ▸ M.marginalDensity_sdiff_eq_mul_covariate hG hgen hpa hdisj Set.Subset.rfl x
  have hL : (M.covariateLintegral X X_gen Ψ_mod x).toReal ≠ 0 :=
    right_ne_zero_of_mul (hden_eq ▸ hden)
  have hunion : ((Ψ_mod ∩ Xᶜ) \ Θ_supp) ∪ (Ψ_mod ∩ X) = Ψ_mod \ Θ_supp := Set.ext fun v ↦ by
    have hvS : v ∈ Θ_supp → v ∈ Ψ_mod ∩ Xᶜ := fun hv ↦ hsupp hv
    simp only [Set.mem_union, Set.mem_sdiff, Set.mem_inter_iff, Set.mem_compl_iff] at hvS ⊢
    classical tauto
  rw [condDensity_def, hunion, M.marginalDensity_sdiff_eq_mul_covariate hG hgen hpa hdisj hsupp x,
    hden_eq, mul_div_mul_right _ _ hL, ← M.selfContainedSupportPosterior_eq_div hsupp]

/-- **Conditional-density bridge for `selfContainedFullPosterior`**: in a finite acyclic digraph
`G`, if `X_gen ⊆ Ψ_mod ∩ X`, `dagParents G ((Ψ_mod ∩ Xᶜ) ∪ X_gen) ⊆ (Ψ_mod ∩ X) \ X_gen`,
`(Ψ_mod ∩ Xᶜ) ∪ X_gen` has no directed paths into `(Ψ_mod ∩ X) \ X_gen`, and
`M.marginalDensity (Ψ_mod ∩ X) x ≠ 0`, then `M.condDensity (Ψ_mod ∩ Xᶜ) (Ψ_mod ∩ X) x` equals
`M.selfContainedFullPosterior X X_gen Ψ_mod x`. -/
theorem condDensity_eq_selfContainedFullPosterior (M : DAGMarkovModel G Ω)
    (hG : G.IsAcyclic) {X X_gen Ψ_mod : Set V} (hgen : X_gen ⊆ Ψ_mod ∩ X)
    (hpa : dagParents G ((Ψ_mod ∩ Xᶜ) ∪ X_gen) ⊆ (Ψ_mod ∩ X) \ X_gen)
    (hdisj : Disjoint ((Ψ_mod ∩ Xᶜ) ∪ X_gen) (G.ancestorSet ((Ψ_mod ∩ X) \ X_gen)))
    {x : ∀ v, Ω v} (hden : M.marginalDensity (Ψ_mod ∩ X) x ≠ 0) :
    M.condDensity (Ψ_mod ∩ Xᶜ) (Ψ_mod ∩ X) x =
      M.selfContainedFullPosterior X X_gen Ψ_mod x := by
  simpa using M.condDensity_eq_selfContainedSupportPosterior hG hgen hpa hdisj
    (Set.empty_subset _) hden
end FiniteVertices
end DAGMarkovModel
end MarkovDensityModel
end Papers.arxiv_2211_03274
