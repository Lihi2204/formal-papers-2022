module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Polona Durcik and Mario Stipčić,
   "Quantitative bounds for products of simplices in subsets of the unit cube",
   arXiv:2206.10004 (2022-06-20), https://arxiv.org/abs/2206.10004. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.Average
public import Papers.arxiv_2206_10004.CountingForms
public import Papers.arxiv_2206_10004.Defs
public import Papers.arxiv_2206_10004.SimplexMeasure

import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.Mul
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.MeasureTheory.Measure.Lebesgue.DyadicCube

/-!
# Structured Part and Dyadic Cube Lower Bound

This module establishes the structured-part lower bound for the smoothed multilinear simplex
counting form `countingFormSmooth v 1 lam A` ($\mathcal{N}^1_\lambda(A)$) on measurable subsets
`A` of the product unit cube `unitCubeProd k` with Lebesgue measure at least `δ`.

## Main declarations

- `lower_bound_cube_prod`: inductive Fubini and Jensen lower bound on the average of
  `hypergraphProdInd A` over a Cartesian product of `(kᵢ + 1)`-fold powers of subsets `Qᵢ` of
  positive finite Lebesgue measure in terms of the `kappaCount k`-th power of the average of
  `1_A` over `∏ᵢ Qᵢ`.
- `structured_lemma`: uniform lower bound `C * δ ^ kappaCount k ≤ countingFormSmooth v 1 lam A`
  for `lam ∈ (0, 1]`, `δ ∈ (0, 1 / 2]`, and measurable `A ⊆ unitCubeProd k` with
  `δ ≤ volume.real A`, proved via dyadic cube decomposition at scale
  `2 ^ (-m) < lam ≤ 2 ^ (-m + 1)`.

## Source correspondence

Formalizes `\label{strlemma}` / `\label{lemma1}` (`main.tex:195-200`) and Section 3
(`\label{lowerbd}`, `main.tex:240-300`) of
`main.tex` (Polona Durcik and Mario Stipčić,
*Quantitative bounds for products of simplices in subsets of the unit cube*, arXiv:2206.10004).

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2206_10004

open MeasureTheory Real Set Filter
open scoped Topology BigOperators ENNReal

/-! ### Inductive Cube-Product Hypergraph Lower Bound -/

section CubeProdLowerBound

private def piSnocMeasurableEquiv {m : ℕ} (α : Fin (m + 1) → Type*)
    [∀ i, MeasurableSpace (α i)] :
    (((i : Fin m) → α i.castSucc) × α (Fin.last m)) ≃ᵐ ((i : Fin (m + 1)) → α i) where
  toFun p := Fin.snoc p.1 p.2
  invFun f := (fun i ↦ f i.castSucc, f (Fin.last m))
  left_inv := fun ⟨g, a⟩ ↦ by ext i <;> simp
  right_inv f := by ext i; induction i using Fin.lastCases <;> simp
  measurable_toFun := Measurable.of_eval fun i ↦ by
    induction i using Fin.lastCases with
    | last => simpa [Function.comp_def] using measurable_snd
    | cast j => simpa [Function.comp_def] using (measurable_pi_apply j).comp measurable_fst
  measurable_invFun :=
    (Measurable.of_eval fun i ↦ measurable_pi_apply i.castSucc).prodMk
      (measurable_pi_apply (Fin.last m))

private lemma measurePreserving_piSnocMeasurableEquiv {m : ℕ} {α : Fin (m + 1) → Type*}
    [∀ i, MeasurableSpace (α i)] (μ : (i : Fin (m + 1)) → Measure (α i))
    [∀ i, SigmaFinite (μ i)] :
    MeasurePreserving (piSnocMeasurableEquiv α)
      ((Measure.pi fun i : Fin m ↦ μ i.castSucc).prod (μ (Fin.last m))) (Measure.pi μ) := by
  refine ⟨(piSnocMeasurableEquiv α).measurable, (Measure.pi_eq fun s _ ↦ ?_).symm⟩
  rw [(piSnocMeasurableEquiv α).map_apply]
  have hpre : (piSnocMeasurableEquiv α) ⁻¹' Set.univ.pi s =
      (Set.univ.pi fun i : Fin m ↦ s i.castSucc) ×ˢ s (Fin.last m) := by
    ext ⟨g, a⟩
    simp only [mem_preimage, mem_univ_pi, mem_prod]
    refine ⟨fun h ↦ ⟨fun i ↦ by simpa [piSnocMeasurableEquiv] using h i.castSucc,
        by simpa [piSnocMeasurableEquiv] using h (Fin.last m)⟩, ?_⟩
    rintro ⟨h1, h2⟩ i
    induction i using Fin.lastCases with
    | last => simpa [piSnocMeasurableEquiv] using h2
    | cast j => simpa [piSnocMeasurableEquiv] using h1 j
  rw [hpre, Measure.prod_prod, Measure.pi_pi, Fin.prod_univ_castSucc]

private lemma integrable_of_unit_bound {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsFiniteMeasure μ] {f : α → ℝ} (hf_meas : Measurable f) (hf_nn : ∀ x, 0 ≤ f x)
    (hf_le : ∀ x, f x ≤ 1) : Integrable f μ :=
  (integrable_const (1 : ℝ)).mono' hf_meas.aestronglyMeasurable
    (Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hf_nn x)]; exact hf_le x)

private lemma integral_le_one_of_unit_bound {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] {f : α → ℝ} (hf_nn : ∀ x, 0 ≤ f x) (hf_le : ∀ x, f x ≤ 1) :
    ∫ x, f x ∂μ ≤ 1 :=
  (integral_mono_of_nonneg (Eventually.of_forall hf_nn) (integrable_const 1)
    (Eventually.of_forall hf_le)).trans_eq (by rw [integral_const, probReal_univ, one_smul])

private lemma pow_integral_le_integral_pow {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] {f : α → ℝ} (hf_meas : Measurable f) (hf_nn : ∀ x, 0 ≤ f x)
    (hf_le : ∀ x, f x ≤ 1) (d : ℕ) :
    (∫ x, f x ∂μ) ^ d ≤ ∫ x, (f x) ^ d ∂μ :=
  (convexOn_pow d).map_integral_le (continuous_pow d).continuousOn isClosed_Ici
    (Eventually.of_forall hf_nn) (integrable_of_unit_bound μ hf_meas hf_nn hf_le)
    (integrable_of_unit_bound μ ((continuous_pow d).measurable.comp hf_meas)
      (fun x ↦ pow_nonneg (hf_nn x) d) (fun x ↦ pow_le_one₀ (hf_nn x) (hf_le x)))

private lemma hypergraphProdInd_snoc {m : ℕ} (k : Fin (m + 1) → ℕ) (A : Set (TargetSpace k))
    (x' : ConfigSpace (k ∘ Fin.castSucc) (k ∘ Fin.castSucc))
    (z : Fin (k (Fin.last m) + 1) → EuclideanSpace ℝ (Fin (k (Fin.last m) + 1))) :
    hypergraphProdInd A
        (Fin.snoc (α := fun i ↦ Fin (k i + 1) → EuclideanSpace ℝ (Fin (k i + 1))) x' z) =
      ∏ a : Fin (k (Fin.last m) + 1),
        hypergraphProdInd {y' : TargetSpace (k ∘ Fin.castSucc) |
          Fin.snoc (α := fun i ↦ EuclideanSpace ℝ (Fin (k i + 1))) y' (z a) ∈ A} x' := by
  let e : (HypergraphIndex (k ∘ Fin.castSucc) × Fin (k (Fin.last m) + 1)) ≃ HypergraphIndex k :=
    (piSnocMeasurableEquiv (fun i : Fin (m + 1) ↦ Fin (k i + 1))).toEquiv
  rw [hypergraphProdInd_def, ← e.prod_comp, Fintype.prod_prod_type_right]
  refine Finset.prod_congr rfl fun a _ ↦ ?_
  rw [hypergraphProdInd_def]
  refine Finset.prod_congr rfl fun h' _ ↦ ?_
  have hproj : simplexProj (e (h', a))
      (Fin.snoc (α := fun i ↦ Fin (k i + 1) → EuclideanSpace ℝ (Fin (k i + 1))) x' z) =
      Fin.snoc (α := fun i ↦ EuclideanSpace ℝ (Fin (k i + 1))) (simplexProj h' x') (z a) := by
    ext i j
    induction i using Fin.lastCases <;> simp [e, piSnocMeasurableEquiv]
  rw [hproj]
  rfl

private lemma lower_bound_prob_pi :
    ∀ {n : ℕ} (k : Fin n → ℕ)
      (μ : (i : Fin n) → Measure (EuclideanSpace ℝ (Fin (k i + 1))))
      [∀ i, IsProbabilityMeasure (μ i)] {A : Set (TargetSpace k)}, MeasurableSet A →
      (∫ y, A.indicator (fun _ ↦ (1 : ℝ)) y ∂Measure.pi μ) ^ kappaCount k ≤
        ∫ x, hypergraphProdInd A x
          ∂Measure.pi (fun i ↦ Measure.pi fun _ : Fin (k i + 1) ↦ μ i)
  | 0, k, μ, _, A, _ => by
    rw [kappaCount_zero, pow_one]
    let y₀ : TargetSpace k := fun i ↦ Fin.elim0 i
    have hy : ∀ y : TargetSpace k, A.indicator (fun _ ↦ (1 : ℝ)) y =
        A.indicator (fun _ ↦ (1 : ℝ)) y₀ :=
      fun y ↦ congrArg (A.indicator _) (Subsingleton.elim y y₀)
    have hx : ∀ x : ConfigSpace k k, hypergraphProdInd A x =
        A.indicator (fun _ ↦ (1 : ℝ)) y₀ := fun x ↦ by
      rw [hypergraphProdInd_def, Fintype.prod_unique]
      exact congrArg (A.indicator _) (Subsingleton.elim _ y₀)
    simp_rw [hy, hx, integral_const, probReal_univ, one_smul]
    exact le_rfl
  | m + 1, k, μ, _, A, hAm => by
    let k' : Fin m → ℕ := k ∘ Fin.castSucc
    let μ' : (i : Fin m) → Measure (EuclideanSpace ℝ (Fin (k' i + 1))) := fun i ↦ μ i.castSucc
    let μL : Measure (EuclideanSpace ℝ (Fin (k (Fin.last m) + 1))) := μ (Fin.last m)
    let ν' : Measure (ConfigSpace k' k') :=
      Measure.pi fun i : Fin m ↦ Measure.pi fun _ : Fin (k' i + 1) ↦ μ' i
    let νL : Measure (Fin (k (Fin.last m) + 1) → EuclideanSpace ℝ (Fin (k (Fin.last m) + 1))) :=
      Measure.pi fun _ : Fin (k (Fin.last m) + 1) ↦ μL
    have hprobL : IsProbabilityMeasure μL := by dsimp [μL]; infer_instance
    have hprobν' : IsProbabilityMeasure ν' := by dsimp [ν']; infer_instance
    have hprobνL : IsProbabilityMeasure νL := by dsimp [νL]; infer_instance
    let slice : EuclideanSpace ℝ (Fin (k (Fin.last m) + 1)) → Set (TargetSpace k') :=
      fun w ↦ {y' : TargetSpace k' |
        Fin.snoc (α := fun i ↦ EuclideanSpace ℝ (Fin (k i + 1))) y' w ∈ A}
    have hsnoc_tgt_meas : Measurable (fun p : TargetSpace k' ×
        EuclideanSpace ℝ (Fin (k (Fin.last m) + 1)) ↦
        Fin.snoc (α := fun i ↦ EuclideanSpace ℝ (Fin (k i + 1))) p.1 p.2) :=
      (piSnocMeasurableEquiv (fun i : Fin (m + 1) ↦ EuclideanSpace ℝ (Fin (k i + 1)))).measurable
    have hslice_meas : ∀ w, MeasurableSet (slice w) := fun w ↦
      (hsnoc_tgt_meas.comp (measurable_id.prodMk measurable_const)) hAm
    have hjoint_meas : Measurable (fun p : ConfigSpace k' k' ×
        EuclideanSpace ℝ (Fin (k (Fin.last m) + 1)) ↦ hypergraphProdInd (slice p.2) p.1) := by
      have heq : (fun p : ConfigSpace k' k' × EuclideanSpace ℝ (Fin (k (Fin.last m) + 1)) ↦
          hypergraphProdInd (slice p.2) p.1) =
          fun p ↦ ∏ h' : HypergraphIndex k', A.indicator (fun _ ↦ (1 : ℝ))
            (Fin.snoc (α := fun i ↦ EuclideanSpace ℝ (Fin (k i + 1)))
              (simplexProj h' p.1) p.2) := by
        ext ⟨x', w⟩; rw [hypergraphProdInd_def]; rfl
      rw [heq]
      exact Finset.measurable_prod Finset.univ fun h' _ ↦
        (measurable_const.indicator hAm).comp
          (hsnoc_tgt_meas.comp (((measurable_simplexProj h').comp measurable_fst).prodMk
            measurable_snd))
    -- Step 1: Unfold the configuration-space integral via `piSnocMeasurableEquiv` and Fubini
    have hcfg_mp := measurePreserving_piSnocMeasurableEquiv
      (α := fun i : Fin (m + 1) ↦ Fin (k i + 1) → EuclideanSpace ℝ (Fin (k i + 1)))
      (fun i ↦ Measure.pi fun _ : Fin (k i + 1) ↦ μ i)
    have hcfg_int := integrable_of_unit_bound (ν'.prod νL)
      (f := fun p ↦ hypergraphProdInd A (piSnocMeasurableEquiv _ p))
      ((measurable_hypergraphProdInd hAm).comp hcfg_mp.measurable)
      (fun _ ↦ hypergraphProdInd_nonneg A _) (fun _ ↦ hypergraphProdInd_le_one A _)
    have hunifbd :
        ∫ x, hypergraphProdInd A x
            ∂Measure.pi (fun i ↦ Measure.pi fun _ : Fin (k i + 1) ↦ μ i) =
          ∫ x', (∫ w, hypergraphProdInd (slice w) x' ∂μL) ^ (k (Fin.last m) + 1) ∂ν' := by
      rw [← hcfg_mp.integral_comp' (hypergraphProdInd A)]
      change ∫ p, hypergraphProdInd A (piSnocMeasurableEquiv _ p) ∂(ν'.prod νL) = _
      rw [integral_prod _ hcfg_int]
      refine integral_congr_ae (Eventually.of_forall fun x' ↦ ?_)
      change ∫ z, hypergraphProdInd A
        (Fin.snoc (α := fun i ↦ Fin (k i + 1) → EuclideanSpace ℝ (Fin (k i + 1))) x' z) ∂νL = _
      simp_rw [hypergraphProdInd_snoc k A x']
      rw [show νL = Measure.pi fun _ : Fin (k (Fin.last m) + 1) ↦ μL from rfl,
        integral_fintype_prod_eq_prod (μ := fun _ : Fin (k (Fin.last m) + 1) ↦ μL)
          (fun _ w ↦ hypergraphProdInd (slice w) x')]
      simp only [Finset.prod_const, Finset.card_fin]
    -- Step 2: Apply Jensen over `x'` and swap `x'` with `w`
    let g : ConfigSpace k' k' → ℝ := fun x' ↦ ∫ w, hypergraphProdInd (slice w) x' ∂μL
    have hg_meas : Measurable g := hjoint_meas.stronglyMeasurable.integral_prod_right'.measurable
    have hg_nn : ∀ x', 0 ≤ g x' := fun x' ↦
      integral_nonneg fun w ↦ hypergraphProdInd_nonneg (slice w) x'
    have hg_le : ∀ x', g x' ≤ 1 := fun _ ↦
      integral_le_one_of_unit_bound μL (fun _ ↦ hypergraphProdInd_nonneg _ _)
        (fun _ ↦ hypergraphProdInd_le_one _ _)
    have hjensen1 := pow_integral_le_integral_pow ν' hg_meas hg_nn hg_le (k (Fin.last m) + 1)
    have hswap1 : ∫ x', g x' ∂ν' = ∫ w, (∫ x', hypergraphProdInd (slice w) x' ∂ν') ∂μL :=
      integral_integral_swap (integrable_of_unit_bound (ν'.prod μL) hjoint_meas
        (fun _ ↦ hypergraphProdInd_nonneg _ _) (fun _ ↦ hypergraphProdInd_le_one _ _))
    -- Step 3: Apply induction hypothesis to `slice w` for each `w`, then second Jensen over `w`
    let f : EuclideanSpace ℝ (Fin (k (Fin.last m) + 1)) → ℝ :=
      fun w ↦ ∫ y', (slice w).indicator (fun _ ↦ (1 : ℝ)) y' ∂Measure.pi μ'
    have hf_meas : Measurable f :=
      ((measurable_const.indicator hAm).comp hsnoc_tgt_meas
        |>.stronglyMeasurable.integral_prod_left'.measurable)
    have hf_nn : ∀ w, 0 ≤ f w := fun _ ↦
      integral_nonneg fun _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _
    have hf_le : ∀ w, f w ≤ 1 := fun _ ↦
      integral_le_one_of_unit_bound (Measure.pi μ')
        (fun _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
        (fun _ ↦ Set.indicator_apply_le' (fun _ ↦ le_rfl) (fun _ ↦ zero_le_one))
    have hih_int : ∫ w, (f w) ^ kappaCount k' ∂μL ≤
        ∫ w, (∫ x', hypergraphProdInd (slice w) x' ∂ν') ∂μL :=
      integral_mono_of_nonneg (Eventually.of_forall fun w ↦ pow_nonneg (hf_nn w) _)
        (integrable_of_unit_bound μL
          (hjoint_meas.stronglyMeasurable.integral_prod_left'.measurable)
          (fun _ ↦ integral_nonneg fun _ ↦ hypergraphProdInd_nonneg _ _)
          (fun _ ↦ integral_le_one_of_unit_bound ν'
            (fun _ ↦ hypergraphProdInd_nonneg _ _) (fun _ ↦ hypergraphProdInd_le_one _ _)))
        (Eventually.of_forall fun w ↦ lower_bound_prob_pi k' μ' (hslice_meas w))
    have hjensen2 := pow_integral_le_integral_pow μL hf_meas hf_nn hf_le (kappaCount k')
    -- Step 4: Identify `∫ w, f w ∂μL` with `∫ y, A.indicator 1 y ∂Measure.pi μ`
    have htgt_mp := measurePreserving_piSnocMeasurableEquiv
      (α := fun i : Fin (m + 1) ↦ EuclideanSpace ℝ (Fin (k i + 1))) μ
    have htgt_int := integrable_of_unit_bound ((Measure.pi μ').prod μL)
      (f := fun p ↦ A.indicator (fun _ ↦ (1 : ℝ)) (piSnocMeasurableEquiv _ p))
      ((measurable_const.indicator hAm).comp htgt_mp.measurable)
      (fun _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
      (fun _ ↦ Set.indicator_apply_le' (fun _ ↦ le_rfl) (fun _ ↦ zero_le_one))
    have htgt_eq : ∫ y, A.indicator (fun _ ↦ (1 : ℝ)) y ∂Measure.pi μ = ∫ w, f w ∂μL := by
      rw [← htgt_mp.integral_comp' (A.indicator fun _ ↦ (1 : ℝ))]
      change ∫ p, A.indicator (fun _ ↦ (1 : ℝ)) (piSnocMeasurableEquiv _ p)
        ∂((Measure.pi μ').prod μL) = _
      exact integral_prod_symm _ htgt_int
    have hkappa : kappaCount k = kappaCount k' * (k (Fin.last m) + 1) := by
      rw [kappaCount_def, kappaCount_def, Fin.prod_univ_castSucc]; rfl
    rw [hunifbd, hkappa, pow_mul, htgt_eq]
    refine le_trans ?_ hjensen1
    rw [hswap1]
    exact pow_le_pow_left₀ (pow_nonneg (integral_nonneg hf_nn) _)
      (hjensen2.trans hih_int) (k (Fin.last m) + 1)

private lemma ennreal_prod_inv {ι : Type*} (s : Finset ι) {f : ι → ℝ≥0∞}
    (hf0 : ∀ i ∈ s, f i ≠ 0) (hftop : ∀ i ∈ s, f i ≠ ∞) :
    ∏ i ∈ s, (f i)⁻¹ = (∏ i ∈ s, f i)⁻¹ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      ih (fun i hi ↦ hf0 i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hftop i (Finset.mem_insert_of_mem hi)),
      ENNReal.mul_inv (Or.inl (hf0 a (Finset.mem_insert_self a s)))
        (Or.inl (hftop a (Finset.mem_insert_self a s)))]

private lemma isProbabilityMeasure_normRestrict {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {S : Set α} (hS0 : μ S ≠ 0) (hStop : μ S ≠ ∞) :
    IsProbabilityMeasure ((μ S)⁻¹ • μ.restrict S) where
  measure_univ := by
    rw [smul_apply, Measure.restrict_apply_univ, smul_eq_mul,
      ENNReal.inv_mul_cancel hS0 hStop]

private lemma measure_pi_normRestrict_eq {ι : Type*} [Fintype ι] {α : ι → Type*}
    [∀ i, MeasureSpace (α i)] [∀ i, SigmaFinite (volume : Measure (α i))]
    {S : (i : ι) → Set (α i)} (hS0 : ∀ i, volume (S i) ≠ 0)
    (hStop : ∀ i, volume (S i) ≠ ∞) :
    Measure.pi (fun i ↦ (volume (S i))⁻¹ • volume.restrict (S i)) =
      (volume (Set.univ.pi S))⁻¹ • volume.restrict (Set.univ.pi S) := by
  let ν : (i : ι) → Measure (α i) := fun i ↦ (volume (S i))⁻¹ • volume.restrict (S i)
  have hν_prob : ∀ i, IsProbabilityMeasure (ν i) :=
    fun i ↦ isProbabilityMeasure_normRestrict (hS0 i) (hStop i)
  refine Measure.pi_eq (μ := ν) fun T hTm ↦ ?_
  rw [smul_apply, Measure.restrict_apply (MeasurableSet.univ_pi hTm),
    ← Set.pi_inter_distrib, volume_pi_pi, volume_pi_pi, smul_eq_mul,
    ← ennreal_prod_inv Finset.univ (fun i _ ↦ hS0 i) (fun i _ ↦ hStop i),
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [smul_apply, Measure.restrict_apply (hTm i), smul_eq_mul]

/-- **Cube-product hypergraph lower bound.** For subsets `Q i ⊆ ℝ^{kᵢ + 1}` of positive finite
Lebesgue measure and any measurable set `A ⊆ TargetSpace k`, the average of `hypergraphProdInd A`
over `∏ᵢ Qᵢ^{kᵢ + 1}` is at least the `kappaCount k`-th power of the average of `1_A` over
`∏ᵢ Qᵢ`. -/
theorem lower_bound_cube_prod {n : ℕ} {k : Fin n → ℕ}
    {Q : (i : Fin n) → Set (EuclideanSpace ℝ (Fin (k i + 1)))}
    (hQ0 : ∀ i, 0 < volume (Q i)) (hQtop : ∀ i, volume (Q i) < ∞)
    {A : Set (TargetSpace k)} (hAm : MeasurableSet A) :
    (⨍ y in Set.univ.pi Q, A.indicator (fun _ ↦ (1 : ℝ)) y ∂volume) ^ kappaCount k ≤
      ⨍ x in Set.univ.pi (fun i ↦ Set.univ.pi fun _ : Fin (k i + 1) ↦ Q i),
        hypergraphProdInd A x ∂volume := by
  have hQ0' : ∀ i, volume (Q i) ≠ 0 := fun i ↦ (hQ0 i).ne'
  have hQtop' : ∀ i, volume (Q i) ≠ ∞ := fun i ↦ (hQtop i).ne
  let ν : (i : Fin n) → Measure (EuclideanSpace ℝ (Fin (k i + 1))) :=
    fun i ↦ (volume (Q i))⁻¹ • volume.restrict (Q i)
  have hν_prob : ∀ i, IsProbabilityMeasure (ν i) :=
    fun i ↦ isProbabilityMeasure_normRestrict (hQ0' i) (hQtop' i)
  have hpi_tgt : (volume (Set.univ.pi Q))⁻¹ • volume.restrict (Set.univ.pi Q) = Measure.pi ν :=
    (measure_pi_normRestrict_eq hQ0' hQtop').symm
  let Qpow : (i : Fin n) → Set (Fin (k i + 1) → EuclideanSpace ℝ (Fin (k i + 1))) :=
    fun i ↦ Set.univ.pi fun _ : Fin (k i + 1) ↦ Q i
  have hQpow0 : ∀ i, volume (Qpow i) ≠ 0 := fun i ↦ by
    rw [show Qpow i = Set.univ.pi fun _ : Fin (k i + 1) ↦ Q i from rfl, volume_pi_pi]
    exact Finset.prod_ne_zero_iff.2 fun _ _ ↦ hQ0' i
  have hQpowtop : ∀ i, volume (Qpow i) ≠ ∞ := fun i ↦ by
    rw [show Qpow i = Set.univ.pi fun _ : Fin (k i + 1) ↦ Q i from rfl, volume_pi_pi]
    exact (ENNReal.prod_lt_top fun _ _ ↦ hQtop i).ne
  have hpi_inner : ∀ i, (volume (Qpow i))⁻¹ • volume.restrict (Qpow i) =
      Measure.pi (fun _ : Fin (k i + 1) ↦ ν i) := fun i ↦
    (measure_pi_normRestrict_eq (fun _ : Fin (k i + 1) ↦ hQ0' i)
      (fun _ : Fin (k i + 1) ↦ hQtop' i)).symm
  have hpi_cfg : (volume (Set.univ.pi Qpow))⁻¹ • volume.restrict (Set.univ.pi Qpow) =
      Measure.pi (fun i ↦ Measure.pi fun _ : Fin (k i + 1) ↦ ν i) := by
    rw [← measure_pi_normRestrict_eq hQpow0 hQpowtop]
    simp_rw [hpi_inner]
  rw [setAverage_eq', setAverage_eq', hpi_tgt, hpi_cfg]
  exact lower_bound_prob_pi k ν hAm

end CubeProdLowerBound

/-! ### Euclidean Dyadic Cubes and Simplex Convolution Lower Bound -/

section DyadicDecomposition

private lemma exists_dyadic_scale {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam ≤ 1) :
    ∃ m : ℕ, 1 ≤ m ∧ ((2 : ℝ) ^ m)⁻¹ < lam ∧ lam ≤ 2 * ((2 : ℝ) ^ m)⁻¹ := by
  classical
  have hex : ∃ N : ℕ, ((2 : ℝ) ^ N)⁻¹ < lam := by
    obtain ⟨N, hN⟩ := exists_nat_gt lam⁻¹
    refine ⟨N, ?_⟩
    have hN2 : (N : ℝ) < (2 : ℝ) ^ N := by exact_mod_cast Nat.lt_two_pow_self
    exact (inv_lt_comm₀ hlam0 (by positivity)).1 (hN.trans hN2)
  let m := Nat.find hex
  have hm_lt : ((2 : ℝ) ^ m)⁻¹ < lam := Nat.find_spec hex
  have hm_pos : 0 < m := by
    by_contra hm0
    rw [Nat.eq_zero_of_not_pos hm0, pow_zero, inv_one] at hm_lt
    linarith
  have hm_ge : lam ≤ ((2 : ℝ) ^ (m - 1))⁻¹ :=
    le_of_not_gt (Nat.find_min hex (Nat.sub_lt hm_pos zero_lt_one))
  refine ⟨m, hm_pos, hm_lt, hm_ge.trans_eq ?_⟩
  have hm_eq : m = (m - 1) + 1 := (Nat.sub_add_cancel hm_pos).symm
  conv_rhs => rw [hm_eq, pow_succ]
  field_simp

private def euclidDyadicCube (d m : ℕ) (c : Fin d → Fin (2 ^ m)) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  WithLp.ofLp ⁻¹' TauCeti.dyadicCube (-(m : ℤ)) (fun j ↦ ((c j : ℕ) : ℤ))

private lemma zpow_neg_natCast_two (m : ℕ) : (2 : ℝ) ^ (-(m : ℤ)) = ((2 : ℝ) ^ m)⁻¹ := by
  rw [zpow_neg, zpow_natCast]

private lemma mem_euclidDyadicCube_iff {d m : ℕ} {c : Fin d → Fin (2 ^ m)}
    {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ euclidDyadicCube d m c ↔
      ∀ j : Fin d, x j ∈ Set.Ico (((c j : ℕ) : ℝ) * ((2 : ℝ) ^ m)⁻¹)
        ((((c j : ℕ) : ℝ) + 1) * ((2 : ℝ) ^ m)⁻¹) := by
  simp only [euclidDyadicCube, mem_preimage, TauCeti.dyadicCube_eq_pi, mem_univ_pi,
    zpow_neg_natCast_two, Int.cast_natCast]

private lemma measurableSet_euclidDyadicCube (d m : ℕ) (c : Fin d → Fin (2 ^ m)) :
    MeasurableSet (euclidDyadicCube d m c) :=
  (PiLp.continuous_ofLp 2 (fun _ : Fin d ↦ ℝ)).measurable
    (TauCeti.measurableSet_dyadicCube (-(m : ℤ)) _)

private lemma volume_euclidDyadicCube (d m : ℕ) (c : Fin d → Fin (2 ^ m)) :
    volume (euclidDyadicCube d m c) = ENNReal.ofReal ((((2 : ℝ) ^ m)⁻¹) ^ d) := by
  have hmp : MeasurePreserving (@WithLp.ofLp 2 (Fin d → ℝ)) volume volume :=
    PiLp.volume_preserving_ofLp (ι := Fin d)
  rw [euclidDyadicCube,
    hmp.measure_preimage (TauCeti.measurableSet_dyadicCube _ _).nullMeasurableSet,
    TauCeti.volume_dyadicCube, Fintype.card_fin, zpow_neg_natCast_two]

private lemma volume_euclidDyadicCube_pos (d m : ℕ) (c : Fin d → Fin (2 ^ m)) :
    0 < volume (euclidDyadicCube d m c) := by
  rw [volume_euclidDyadicCube]
  exact ENNReal.ofReal_pos.2 (by positivity)

private lemma volume_euclidDyadicCube_lt_top (d m : ℕ) (c : Fin d → Fin (2 ^ m)) :
    volume (euclidDyadicCube d m c) < ∞ := by
  rw [volume_euclidDyadicCube]
  exact ENNReal.ofReal_lt_top

private lemma disjoint_euclidDyadicCube {d m : ℕ} {c₁ c₂ : Fin d → Fin (2 ^ m)}
    (hne : c₁ ≠ c₂) : Disjoint (euclidDyadicCube d m c₁) (euclidDyadicCube d m c₂) := by
  have hne' : (fun j ↦ ((c₁ j : ℕ) : ℤ)) ≠ (fun j ↦ ((c₂ j : ℕ) : ℤ)) := fun heq ↦
    hne (funext fun j ↦ Fin.ext (Nat.cast_injective (R := ℤ) (congrFun heq j)))
  exact (TauCeti.disjoint_dyadicCube.2 hne').preimage _

private lemma norm_sub_le_of_mem_euclidDyadicCube {d m : ℕ} {c : Fin d → Fin (2 ^ m)}
    {x y : EuclideanSpace ℝ (Fin d)} (hx : x ∈ euclidDyadicCube d m c)
    (hy : y ∈ euclidDyadicCube d m c) :
    ‖x - y‖ ≤ Real.sqrt d * ((2 : ℝ) ^ m)⁻¹ := by
  rw [mem_euclidDyadicCube_iff] at hx hy
  have hsq : ‖x - y‖ ^ 2 ≤ (Real.sqrt d * ((2 : ℝ) ^ m)⁻¹) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
    calc ∑ j : Fin d, ‖(x - y) j‖ ^ 2
        ≤ ∑ _j : Fin d, (((2 : ℝ) ^ m)⁻¹) ^ 2 := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          have hxj := hx j
          have hyj := hy j
          rw [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
          have habs : |x j - y j| ≤ ((2 : ℝ) ^ m)⁻¹ :=
            abs_le.2 ⟨by linarith [hxj.1, hyj.2], by linarith [hxj.2, hyj.1]⟩
          nlinarith [abs_nonneg (x j - y j), sq_abs (x j - y j)]
      _ = (d : ℝ) * (((2 : ℝ) ^ m)⁻¹) ^ 2 := by simp
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 hsq

private lemma iUnion_euclidDyadicCube_eq_Ico (d m : ℕ) :
    (⋃ c : Fin d → Fin (2 ^ m), euclidDyadicCube d m c) =
      WithLp.ofLp ⁻¹' (Set.univ.pi fun _ : Fin d ↦ Set.Ico (0 : ℝ) 1) := by
  ext x
  simp only [mem_iUnion, mem_euclidDyadicCube_iff, mem_preimage, mem_univ_pi, mem_Ico]
  constructor
  · rintro ⟨c, hc⟩ j
    have hj := hc j
    have h0 : (0 : ℝ) ≤ ((c j : ℕ) : ℝ) * ((2 : ℝ) ^ m)⁻¹ := by positivity
    have hle : ((c j : ℕ) : ℝ) + 1 ≤ (2 : ℝ) ^ m := by exact_mod_cast (c j).isLt
    have h1 : (((c j : ℕ) : ℝ) + 1) * ((2 : ℝ) ^ m)⁻¹ ≤ 1 :=
      (mul_le_mul_of_nonneg_right hle (by positivity)).trans_eq (mul_inv_cancel₀ (by positivity))
    exact ⟨h0.trans hj.1, hj.2.trans_le h1⟩
  · intro hx
    have hidx : ∀ j : Fin d,
        0 ≤ ⌊x j * (2 : ℝ) ^ m⌋ ∧ ⌊x j * (2 : ℝ) ^ m⌋ < (2 ^ m : ℕ) := fun j ↦ by
      refine ⟨Int.floor_nonneg.2 (mul_nonneg (hx j).1 (by positivity)), ?_⟩
      rw [Int.floor_lt, Int.cast_natCast, Nat.cast_pow, Nat.cast_ofNat]
      simpa using mul_lt_mul_of_pos_right (hx j).2 (show (0 : ℝ) < (2 : ℝ) ^ m by positivity)
    refine ⟨fun j ↦ ⟨(⌊x j * (2 : ℝ) ^ m⌋).toNat, by have := hidx j; omega⟩, fun j ↦ ?_⟩
    have hcast : (((⌊x j * (2 : ℝ) ^ m⌋).toNat : ℕ) : ℝ) = (⌊x j * (2 : ℝ) ^ m⌋ : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg (hidx j).1
    rw [hcast]
    have hpos : (0 : ℝ) < ((2 : ℝ) ^ m)⁻¹ := by positivity
    exact ⟨(mul_le_mul_of_nonneg_right (Int.floor_le _) hpos.le).trans_eq (by field_simp),
      (by field_simp : x j = (x j * (2 : ℝ) ^ m) * ((2 : ℝ) ^ m)⁻¹).trans_lt
        (mul_lt_mul_of_pos_right (Int.lt_floor_add_one _) hpos)⟩

private lemma iUnion_euclidDyadicCube_ae_eq_unitCube (d m : ℕ) :
    (⋃ c : Fin d → Fin (2 ^ m), euclidDyadicCube d m c) =ᵐ[volume] EuclideanSpace.unitCube d := by
  have hmp : MeasurePreserving (@WithLp.ofLp 2 (Fin d → ℝ)) volume volume :=
    PiLp.volume_preserving_ofLp (ι := Fin d)
  have hae_pi : (Set.univ.pi fun _ : Fin d ↦ Set.Ico (0 : ℝ) 1) =ᵐ[volume]
      (Set.univ.pi fun _ : Fin d ↦ Set.Icc (0 : ℝ) 1) := by
    rw [volume_pi]
    exact Measure.pi_Ico_ae_eq_pi_Icc
  have hunit : EuclideanSpace.unitCube d =
      WithLp.ofLp ⁻¹' (Set.univ.pi fun _ : Fin d ↦ Set.Icc (0 : ℝ) 1) := by
    ext x
    simp only [EuclideanSpace.mem_unitCube_iff, mem_preimage, mem_univ_pi, mem_Icc]
  rw [iUnion_euclidDyadicCube_eq_Ico, hunit]
  exact hmp.quasiMeasurePreserving.preimage_ae_eq hae_pi

private lemma exists_lower_bound_simplexMeasureConvGaussian {d : ℕ}
    {v : Fin d → EuclideanSpace ℝ (Fin d)} (hv : LinearIndependent ℝ v) {R : ℝ} (hR : 0 ≤ R) :
    ∃ γ > 0, ∀ {lam : ℝ}, 0 < lam → ∀ {m : ℕ}, lam ≤ 2 * ((2 : ℝ) ^ m)⁻¹ →
      ∀ {z : Fin d → EuclideanSpace ℝ (Fin (d + 1))}, (∀ r : Fin d, ‖z r‖ ≤ R * lam) →
        γ * (2 : ℝ) ^ (m * (d * (d + 1))) ≤
          simplexMeasureConvGaussian v lam (1 * lam) z := by
  obtain ⟨Cv, hCv0, hCv⟩ := ae_norm_le_diameter_simplexMeasure hv
  have hRCv : 0 ≤ R + Cv := add_nonneg hR hCv0.le
  let c0 : ℝ := (Real.exp (-Real.pi * (R + Cv) ^ 2)) ^ d
  let γ : ℝ := c0 * ((2 : ℝ) ^ (d * (d + 1)))⁻¹
  refine ⟨γ, by positivity, fun {lam} hlam {m} hm {z} hz ↦ ?_⟩
  rw [simplexMeasureConvGaussian_def, one_mul]
  have hae : ∀ᵐ p ∂simplexMeasure v lam,
      c0 * (lam ^ (d * (d + 1)))⁻¹ ≤
        prodRescaledGaussian (d + 1) d (fun _ ↦ 1) lam (z - p) := by
    filter_upwards [hCv lam hlam] with p hp
    rw [prodRescaledGaussian_apply]
    have hterm : ∀ r : Fin d,
        (lam ^ (d + 1))⁻¹ * Real.exp (-Real.pi * (R + Cv) ^ 2) ≤
          rescaledKernel (d + 1) (lam * 1) (unitGaussian (d + 1)) ((z - p) r) := fun r ↦ by
      rw [mul_one, rescaledKernel_apply, unitGaussian_apply, Pi.sub_apply,
        Real.rpow_neg hlam.le, Real.rpow_natCast]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
      have hnorm : ‖lam⁻¹ • (z r - p r)‖ ≤ R + Cv := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hlam)]
        have hzp : ‖z r - p r‖ ≤ (R + Cv) * lam := by
          calc ‖z r - p r‖ ≤ ‖z r‖ + ‖p r‖ := norm_sub_le _ _
            _ ≤ R * lam + lam * Cv := add_le_add (hz r) (hp.2 r)
            _ = (R + Cv) * lam := by ring
        exact (mul_le_mul_of_nonneg_left hzp (inv_nonneg.2 hlam.le)).trans_eq
          (by field_simp [hlam.ne'])
      have hsq : ‖lam⁻¹ • (z r - p r)‖ ^ 2 ≤ (R + Cv) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hnorm 2
      nlinarith [Real.pi_pos, hRCv]
    calc c0 * (lam ^ (d * (d + 1)))⁻¹
        = ∏ _r : Fin d, ((lam ^ (d + 1))⁻¹ * Real.exp (-Real.pi * (R + Cv) ^ 2)) := by
          rw [Finset.prod_const, Finset.card_fin, mul_pow, inv_pow, ← pow_mul,
            mul_comm (d + 1) d, mul_comm]
      _ ≤ ∏ r : Fin d, rescaledKernel (d + 1) (lam * 1) (unitGaussian (d + 1)) ((z - p) r) :=
          Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun r _ ↦ hterm r
  have hint_rhs : Integrable
      (fun p ↦ prodRescaledGaussian (d + 1) d (fun _ ↦ 1) lam (z - p))
      (simplexMeasure v lam) := by
    have hcont : Continuous
        (fun p : Fin d → EuclideanSpace ℝ (Fin (d + 1)) ↦
          prodRescaledGaussian (d + 1) d (fun _ ↦ 1) lam (z - p)) := by
      rw [prodRescaledGaussian_def]
      refine continuous_finsetProd Finset.univ fun r _ ↦ ?_
      have hr : Continuous (rescaledKernel (d + 1) (lam * 1) (unitGaussian (d + 1))) := by
        rw [rescaledKernel_def]
        exact continuous_const.mul
          ((continuous_unitGaussian (d + 1)).comp (continuous_const_smul _))
      exact hr.comp ((continuous_apply r).comp (continuous_const.sub continuous_id))
    refine (integrable_const ((lam ^ (d * (d + 1)))⁻¹)).mono' hcont.aestronglyMeasurable
      (Eventually.of_forall fun p ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg
      (prodRescaledGaussian_nonneg (fun _ ↦ zero_le_one) hlam.le (z - p)),
      prodRescaledGaussian_apply]
    calc ∏ r : Fin d, rescaledKernel (d + 1) (lam * 1) (unitGaussian (d + 1)) ((z - p) r)
        ≤ ∏ _r : Fin d, (lam ^ (d + 1))⁻¹ := by
          refine Finset.prod_le_prod₀
            (fun r _ ↦ rescaledKernel_nonneg (mul_nonneg hlam.le zero_le_one)
              unitGaussian_nonneg _) fun r _ ↦ ?_
          rw [mul_one, rescaledKernel_apply, Real.rpow_neg hlam.le, Real.rpow_natCast]
          exact mul_le_of_le_one_right (by positivity) (unitGaussian_le_one _)
      _ = (lam ^ (d * (d + 1)))⁻¹ := by
          rw [Finset.prod_const, Finset.card_fin, inv_pow, ← pow_mul, mul_comm (d + 1) d]
  have hint_le : c0 * (lam ^ (d * (d + 1)))⁻¹ ≤
      ∫ p, prodRescaledGaussian (d + 1) d (fun _ ↦ 1) lam (z - p) ∂simplexMeasure v lam :=
    (by simp : c0 * (lam ^ (d * (d + 1)))⁻¹ =
      ∫ _p, c0 * (lam ^ (d * (d + 1)))⁻¹ ∂simplexMeasure v lam).trans_le
      (integral_mono_ae (integrable_const _) hint_rhs hae)
  have hscale : ((2 : ℝ) ^ (d * (d + 1)))⁻¹ * (2 : ℝ) ^ (m * (d * (d + 1))) ≤
      (lam ^ (d * (d + 1)))⁻¹ := by
    have hlam_pow : lam ^ (d * (d + 1)) ≤
        (2 : ℝ) ^ (d * (d + 1)) * ((2 : ℝ) ^ (m * (d * (d + 1))))⁻¹ :=
      (pow_le_pow_left₀ hlam.le hm _).trans_eq (by rw [mul_pow, inv_pow, ← pow_mul])
    calc ((2 : ℝ) ^ (d * (d + 1)))⁻¹ * (2 : ℝ) ^ (m * (d * (d + 1)))
        = ((2 : ℝ) ^ (d * (d + 1)) * ((2 : ℝ) ^ (m * (d * (d + 1))))⁻¹)⁻¹ := by
          rw [mul_inv_rev, inv_inv, mul_comm]
      _ ≤ (lam ^ (d * (d + 1)))⁻¹ := inv_anti₀ (pow_pos hlam _) hlam_pow
  calc γ * (2 : ℝ) ^ (m * (d * (d + 1)))
      = c0 * (((2 : ℝ) ^ (d * (d + 1)))⁻¹ * (2 : ℝ) ^ (m * (d * (d + 1)))) := by
        dsimp only [γ]; ring
    _ ≤ c0 * (lam ^ (d * (d + 1)))⁻¹ := mul_le_mul_of_nonneg_left hscale (by positivity)
    _ ≤ ∫ p, prodRescaledGaussian (d + 1) d (fun _ ↦ 1) lam (z - p) ∂simplexMeasure v lam :=
        hint_le

end DyadicDecomposition

/-! ### Proof of the Structured Part Lemma -/

section StructuredLemma

private abbrev DyadicCubeTuple {n : ℕ} (k : Fin n → ℕ) (m : ℕ) : Type :=
  (i : Fin n) → Fin (k i + 1) → Fin (2 ^ m)

private def dyadicTargetCube {n : ℕ} {k : Fin n → ℕ} {m : ℕ}
    (c : DyadicCubeTuple k m) : Set (TargetSpace k) :=
  Set.univ.pi fun i ↦ euclidDyadicCube (k i + 1) m (c i)

private def dyadicConfigCube {n : ℕ} {k : Fin n → ℕ} {m : ℕ}
    (c : DyadicCubeTuple k m) : Set (ConfigSpace k k) :=
  Set.univ.pi fun i ↦ Set.univ.pi fun _ : Fin (k i + 1) ↦ euclidDyadicCube (k i + 1) m (c i)

private lemma pairwiseDisjoint_dyadicTargetCube {n : ℕ} (k : Fin n → ℕ) (m : ℕ) :
    Set.PairwiseDisjoint ((Finset.univ : Finset (DyadicCubeTuple k m)) :
      Set (DyadicCubeTuple k m)) dyadicTargetCube := by
  intro c₁ _ c₂ _ hne
  obtain ⟨i, hi⟩ : ∃ i : Fin n, c₁ i ≠ c₂ i := by by_contra! h; exact hne (funext h)
  exact Set.disjoint_left.2 fun y hy₁ hy₂ ↦
    Set.disjoint_left.1 (disjoint_euclidDyadicCube hi) (hy₁ i trivial) (hy₂ i trivial)

private lemma pairwiseDisjoint_dyadicConfigCube {n : ℕ} (k : Fin n → ℕ) (m : ℕ) :
    Set.PairwiseDisjoint ((Finset.univ : Finset (DyadicCubeTuple k m)) :
      Set (DyadicCubeTuple k m)) dyadicConfigCube := by
  intro c₁ _ c₂ _ hne
  obtain ⟨i, hi⟩ : ∃ i : Fin n, c₁ i ≠ c₂ i := by by_contra! h; exact hne (funext h)
  exact Set.disjoint_left.2 fun x hx₁ hx₂ ↦
    Set.disjoint_left.1 (disjoint_euclidDyadicCube hi)
      (hx₁ i trivial 0 trivial) (hx₂ i trivial 0 trivial)

private lemma dyadicConfigCube_scale {n : ℕ} {k : Fin n → ℕ} {m : ℕ}
    (c : DyadicCubeTuple k m) :
    (2 : ℝ) ^ (∑ i : Fin n, m * (k i * (k i + 1))) * volume.real (dyadicConfigCube c) =
      ((2 : ℝ) ^ (m * totalDim k))⁻¹ := by
  have hv_enn : volume (dyadicConfigCube c) =
      ENNReal.ofReal (((2 : ℝ) ^ (∑ i : Fin n, m * ((k i + 1) * (k i + 1))))⁻¹) := by
    rw [dyadicConfigCube, volume_pi_pi]
    have hfac : ∀ i : Fin n,
        volume (Set.univ.pi fun _ : Fin (k i + 1) ↦ euclidDyadicCube (k i + 1) m (c i)) =
          ENNReal.ofReal (((2 : ℝ) ^ (m * ((k i + 1) * (k i + 1))))⁻¹) := fun i ↦ by
      rw [volume_pi_pi, Finset.prod_const, Finset.card_fin, volume_euclidDyadicCube,
        ← ENNReal.ofReal_pow (by positivity), inv_pow, inv_pow, ← pow_mul, ← pow_mul]
    simp_rw [hfac]
    rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ by positivity),
      Finset.prod_inv_distrib, Finset.prod_pow_eq_pow_sum]
  have hexp_split : ∑ i : Fin n, m * ((k i + 1) * (k i + 1)) =
      (∑ i : Fin n, m * (k i * (k i + 1))) + m * totalDim k := by
    rw [totalDim_def, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [measureReal_def, hv_enn, ENNReal.toReal_ofReal (by positivity), hexp_split,
    pow_add, mul_inv_rev, mul_comm (((2 : ℝ) ^ (m * totalDim k))⁻¹), ← mul_assoc,
    mul_inv_cancel₀ (by positivity), one_mul]

private lemma sum_dyadicTargetCube_average_eq {n : ℕ} {k : Fin n → ℕ} (m : ℕ)
    {A : Set (TargetSpace k)} (hA : A ⊆ unitCubeProd k) (hAm : MeasurableSet A) :
    ∑ c : DyadicCubeTuple k m,
        ((2 : ℝ) ^ (m * totalDim k))⁻¹ *
          ⨍ y in dyadicTargetCube c, A.indicator (fun _ ↦ (1 : ℝ)) y ∂volume =
      volume.real A := by
  have hmeas : ∀ c : DyadicCubeTuple k m, MeasurableSet (dyadicTargetCube c) :=
    fun c ↦ MeasurableSet.univ_pi fun i ↦ measurableSet_euclidDyadicCube _ _ (c i)
  have hvol : ∀ c : DyadicCubeTuple k m,
      volume.real (dyadicTargetCube c) = ((2 : ℝ) ^ (m * totalDim k))⁻¹ := fun c ↦ by
    have hv_enn : volume (dyadicTargetCube c) =
        ENNReal.ofReal (((2 : ℝ) ^ (m * totalDim k))⁻¹) := by
      rw [dyadicTargetCube, volume_pi_pi]
      simp_rw [volume_euclidDyadicCube, inv_pow, ← pow_mul]
      rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ by positivity),
        Finset.prod_inv_distrib, Finset.prod_pow_eq_pow_sum, ← Finset.mul_sum, ← totalDim_def]
    rw [measureReal_def, hv_enn, ENNReal.toReal_ofReal (by positivity)]
  have hterm : ∀ c : DyadicCubeTuple k m,
      ((2 : ℝ) ^ (m * totalDim k))⁻¹ *
          ⨍ y in dyadicTargetCube c, A.indicator (fun _ ↦ (1 : ℝ)) y ∂volume =
        ∫ y in dyadicTargetCube c, A.indicator (fun _ ↦ (1 : ℝ)) y := fun c ↦ by
    have hne_top : volume (dyadicTargetCube c) ≠ ∞ := by
      rw [dyadicTargetCube, volume_pi_pi]
      exact (ENNReal.prod_lt_top fun _ _ ↦ volume_euclidDyadicCube_lt_top _ _ _).ne
    rw [← hvol c, ← smul_eq_mul, measure_smul_setAverage _ hne_top]
  have hu_ae : (⋃ c ∈ (Finset.univ : Finset (DyadicCubeTuple k m)), dyadicTargetCube c) =ᵐ[volume]
      unitCubeProd k := by
    have hu_eq : (⋃ c ∈ (Finset.univ : Finset (DyadicCubeTuple k m)), dyadicTargetCube c) =
        Set.univ.pi fun i : Fin n ↦ ⋃ c_i : Fin (k i + 1) → Fin (2 ^ m),
          euclidDyadicCube (k i + 1) m c_i := by
      ext y
      simp only [Finset.mem_univ, iUnion_true, mem_iUnion, dyadicTargetCube, mem_univ_pi]
      exact ⟨fun ⟨c, hc⟩ i ↦ ⟨c i, hc i⟩, fun h ↦
        ⟨fun i ↦ Classical.choose (h i), fun i ↦ Classical.choose_spec (h i)⟩⟩
    rw [hu_eq, unitCubeProd_def, volume_pi]
    exact Measure.ae_eq_set_pi fun i _ ↦ iUnion_euclidDyadicCube_ae_eq_unitCube (k i + 1) m
  have hindA_int : Integrable (A.indicator fun _ ↦ (1 : ℝ)) volume :=
    ((integrableOn_const (C := (1 : ℝ))
      (by rw [volume_unitCubeProd]; exact ENNReal.one_ne_top)).mono_set hA).integrable_indicator
      hAm
  simp_rw [hterm]
  rw [← integral_biUnion_finset Finset.univ (fun c _ ↦ hmeas c)
    (pairwiseDisjoint_dyadicTargetCube k m) (fun _ _ ↦ hindA_int.integrableOn),
    setIntegral_congr_set hu_ae, setIntegral_indicator hAm, inter_eq_right.2 hA,
    setIntegral_const, smul_eq_mul, mul_one]

/-- **Structured-part lower bound.** Given linearly independent families
`v i : Fin (k i) → ℝ^{kᵢ}`, there exists a constant `C > 0` such that for all `lam ∈ (0, 1]`,
`δ ∈ (0, 1 / 2]`, and every measurable subset `A ⊆ unitCubeProd k` with `δ ≤ volume.real A`,
`C * δ ^ kappaCount k ≤ countingFormSmooth v 1 lam A`. -/
theorem structured_lemma {n : ℕ} (k : Fin n → ℕ)
    (v : (i : Fin n) → Fin (k i) → EuclideanSpace ℝ (Fin (k i)))
    (hv : ∀ i, LinearIndependent ℝ (v i)) :
    ∃ C > 0, ∀ {lam δ : ℝ}, 0 < lam → lam ≤ 1 → 0 < δ → δ ≤ 1 / 2 →
      ∀ {A : Set (TargetSpace k)}, A ⊆ unitCubeProd k → MeasurableSet A →
        δ ≤ volume.real A →
        C * δ ^ kappaCount k ≤ countingFormSmooth v 1 lam A := by
  classical
  choose γ hγ_pos hγ_le using fun i : Fin n ↦
    exists_lower_bound_simplexMeasureConvGaussian (hv i)
      (R := Real.sqrt ((k i + 1 : ℕ) : ℝ)) (Real.sqrt_nonneg _)
  let C : ℝ := ∏ i : Fin n, γ i
  have hC_pos : 0 < C := Finset.prod_pos fun i _ ↦ hγ_pos i
  refine ⟨C, hC_pos, fun {lam δ} hlam0 hlam1 hδ0 _ {A} hA hAm hδA ↦ ?_⟩
  obtain ⟨m, -, hm_lt, hm_le⟩ := exists_dyadic_scale hlam0 hlam1
  let w : ℝ := ((2 : ℝ) ^ (m * totalDim k))⁻¹
  have hw_pos : 0 < w := by positivity
  have hQcfg_meas : ∀ c : DyadicCubeTuple k m, MeasurableSet (dyadicConfigCube c) :=
    fun c ↦ MeasurableSet.univ_pi fun i ↦ MeasurableSet.univ_pi fun _ ↦
      measurableSet_euclidDyadicCube _ _ (c i)
  have hQcfg_vol_ne_top : ∀ c : DyadicCubeTuple k m, volume (dyadicConfigCube c) ≠ ∞ := fun c ↦ by
    rw [dyadicConfigCube, volume_pi_pi]
    refine (ENNReal.prod_lt_top fun i _ ↦ ?_).ne
    rw [volume_pi_pi]
    exact ENNReal.prod_lt_top fun _ _ ↦ volume_euclidDyadicCube_lt_top _ _ _
  let F : ConfigSpace k k → ℝ := fun x ↦
    hypergraphProdInd A x *
      ∏ i : Fin n, simplexMeasureConvGaussian (v i) lam (1 * lam) (diffConfig x i)
  have hF_int : Integrable F volume := integrable_countingFormSmooth zero_lt_one hlam0 hA hAm
  have hF_nn : ∀ x : ConfigSpace k k, 0 ≤ F x := fun x ↦
    mul_nonneg (hypergraphProdInd_nonneg A x)
      (Finset.prod_nonneg fun i _ ↦
        simplexMeasureConvGaussian_nonneg (v i) lam (mul_pos zero_lt_one hlam0).le _)
  have hcube_lb : ∀ c : DyadicCubeTuple k m,
      C * w *
          (⨍ y in dyadicTargetCube c, A.indicator (fun _ ↦ (1 : ℝ)) y ∂volume) ^ kappaCount k ≤
        ∫ x in dyadicConfigCube c, F x := fun c ↦ by
    have hpt : ∀ x ∈ dyadicConfigCube c,
        C * (2 : ℝ) ^ (∑ i : Fin n, m * (k i * (k i + 1))) * hypergraphProdInd A x ≤ F x := by
      intro x hx
      have hconv : C * (2 : ℝ) ^ (∑ i : Fin n, m * (k i * (k i + 1))) ≤
          ∏ i : Fin n, simplexMeasureConvGaussian (v i) lam (1 * lam) (diffConfig x i) := by
        rw [show C * (2 : ℝ) ^ (∑ i : Fin n, m * (k i * (k i + 1))) =
          ∏ i : Fin n, (γ i * (2 : ℝ) ^ (m * (k i * (k i + 1)))) by
            rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]]
        refine Finset.prod_le_prod₀
          (fun i _ ↦ (mul_pos (hγ_pos i) (by positivity)).le) fun i _ ↦
            hγ_le i hlam0 hm_le fun r ↦ ?_
        rw [diffConfig_apply]
        exact (norm_sub_le_of_mem_euclidDyadicCube
          (hx i trivial r.succ trivial) (hx i trivial 0 trivial)).trans
          (mul_le_mul_of_nonneg_left hm_lt.le (Real.sqrt_nonneg _))
      simpa only [mul_comm _ (hypergraphProdInd A x)] using
        mul_le_mul_of_nonneg_left hconv (hypergraphProdInd_nonneg A x)
    have hhyp_int : IntegrableOn (hypergraphProdInd A) (dyadicConfigCube c) volume :=
      (integrableOn_const (C := (1 : ℝ)) (hQcfg_vol_ne_top c)).mono'
        (measurable_hypergraphProdInd hAm).aestronglyMeasurable
        (Eventually.of_forall fun x ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (hypergraphProdInd_nonneg A x)]
          exact hypergraphProdInd_le_one A x)
    have hint_mono := setIntegral_mono_on (hhyp_int.const_mul _) hF_int.integrableOn
      (hQcfg_meas c) hpt
    rw [integral_const_mul, ← measure_smul_setAverage _ (hQcfg_vol_ne_top c), smul_eq_mul,
      ← mul_assoc, mul_assoc C _ (volume.real (dyadicConfigCube c)),
      dyadicConfigCube_scale c] at hint_mono
    exact (mul_le_mul_of_nonneg_left
      (lower_bound_cube_prod (Q := fun i ↦ euclidDyadicCube (k i + 1) m (c i))
        (fun i ↦ volume_euclidDyadicCube_pos _ _ (c i))
        (fun i ↦ volume_euclidDyadicCube_lt_top _ _ (c i)) hAm)
      (mul_pos hC_pos hw_pos).le).trans hint_mono
  have hsum_le_form :
      ∑ c : DyadicCubeTuple k m, ∫ x in dyadicConfigCube c, F x ≤
        countingFormSmooth v 1 lam A := by
    rw [← integral_biUnion_finset Finset.univ (fun c _ ↦ hQcfg_meas c)
      (pairwiseDisjoint_dyadicConfigCube k m) (fun _ _ ↦ hF_int.integrableOn),
      countingFormSmooth_def]
    exact setIntegral_le_integral hF_int (Eventually.of_forall hF_nn)
  have hjensen_sum :
      (∑ c : DyadicCubeTuple k m,
          w * ⨍ y in dyadicTargetCube c, A.indicator (fun _ ↦ (1 : ℝ)) y ∂volume) ^
          kappaCount k ≤
        ∑ c : DyadicCubeTuple k m,
          w * (⨍ y in dyadicTargetCube c, A.indicator (fun _ ↦ (1 : ℝ)) y ∂volume) ^
            kappaCount k := by
    have hcard : Fintype.card (DyadicCubeTuple k m) = 2 ^ (m * totalDim k) := by
      rw [Fintype.card_pi]
      simp only [Fintype.card_fun, Fintype.card_fin, ← pow_mul, Finset.prod_pow_eq_pow_sum,
        ← Finset.mul_sum, totalDim_def]
    have hw_sum : ∑ _c : DyadicCubeTuple k m, w = 1 := by
      rw [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul, Nat.cast_pow,
        Nat.cast_ofNat, mul_inv_cancel₀ (by positivity)]
    simpa only [smul_eq_mul] using (convexOn_pow (kappaCount k)).map_sum_le
      (t := Finset.univ) (w := fun _ : DyadicCubeTuple k m ↦ w)
      (p := fun c : DyadicCubeTuple k m ↦
        ⨍ y in dyadicTargetCube c, A.indicator (fun _ ↦ (1 : ℝ)) y ∂volume)
      (fun _ _ ↦ hw_pos.le) hw_sum
      (fun _ _ ↦ average_nonneg fun _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
  calc C * δ ^ kappaCount k
      ≤ C * (volume.real A) ^ kappaCount k :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hδ0.le hδA _) hC_pos.le
    _ = C * (∑ c : DyadicCubeTuple k m,
          w * ⨍ y in dyadicTargetCube c, A.indicator (fun _ ↦ (1 : ℝ)) y ∂volume) ^
          kappaCount k := by dsimp only [w]; rw [sum_dyadicTargetCube_average_eq m hA hAm]
    _ ≤ C * ∑ c : DyadicCubeTuple k m, w *
          (⨍ y in dyadicTargetCube c, A.indicator (fun _ ↦ (1 : ℝ)) y ∂volume) ^ kappaCount k :=
        mul_le_mul_of_nonneg_left hjensen_sum hC_pos.le
    _ = ∑ c : DyadicCubeTuple k m,
          C * w * (⨍ y in dyadicTargetCube c, A.indicator (fun _ ↦ (1 : ℝ)) y ∂volume) ^
            kappaCount k := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ ≤ ∑ c : DyadicCubeTuple k m, ∫ x in dyadicConfigCube c, F x :=
        Finset.sum_le_sum fun c _ ↦ hcube_lb c
    _ ≤ countingFormSmooth v 1 lam A := hsum_le_form

end StructuredLemma

end Papers.arxiv_2206_10004

end
end
